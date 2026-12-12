"""Rebuild the Anchor2008 dependency chain on macOS arm64."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys


STUDY = Path(__file__).resolve().parent
LEAN_NAME = "lean-4.27.0-darwin_aarch64"
LEAN_SHA256 = "01e7d9130464bc7d847baece07dfb2c4f48dd02e71b4b9a77d484914ea594efb"
LEAN_REV = "db93fe1608548721853390a10cd40580fe7d22ae"
P287_REV = "2b2ecb1022cc3bfe249d9733003d3488f2d3027f"
MATHLIB_REV = "a3a10db0e9d66acbebf76c5e6a135066525ac900"
ARCHIVE_URL = f"https://github.com/leanprover/lean4/releases/download/v4.27.0/{LEAN_NAME}.tar.zst"
IMPORT_LINE = re.compile(r"^\s*(?:(?:public|private|meta)\s+)*import\s+([^\r\n]+)", re.M)


def run(args, **options):
    return subprocess.run([str(arg) for arg in args], check=True, **options)


def digest(path):
    sha = hashlib.sha256()
    with path.open("rb") as stream:
        for chunk in iter(lambda: stream.read(1024 * 1024), b""):
            sha.update(chunk)
    return sha.hexdigest()


def unpack(url, directory, strip=0):
    directory.mkdir(parents=True, exist_ok=True)
    import tempfile
    with tempfile.TemporaryDirectory(dir=directory.parent) as tmp:
        archive = Path(tmp) / "upstream.tgz"
        run(["curl", "-fsSL", "--retry", "6", "--retry-all-errors",
             "-o", archive, url])
        run(["tar", "xzf", archive, "--strip-components", strip, "-C", directory])


def repository(owner, repo, revision):
    return f"https://codeload.github.com/{owner}/{repo}/tar.gz/{revision}"


def prepare_sources(base):
    lean_dir = base / LEAN_NAME
    lean = lean_dir / "bin/lean"
    if not lean.is_file():
        archive = base / f"{LEAN_NAME}.tar.zst"
        if not archive.exists():
            run(["curl", "-fL", "--retry", 6, "--retry-all-errors", "-o", archive, ARCHIVE_URL])
        if digest(archive) != LEAN_SHA256:
            raise RuntimeError(f"Invalid SHA-256 for {archive}")
        if shutil.which("zstd"):
            with subprocess.Popen(["zstd", "-dc", archive], stdout=subprocess.PIPE) as stream:
                run(["tar", "xf", "-", "-C", base], stdin=stream.stdout)
                if stream.wait() != 0:
                    raise RuntimeError("Lean archive decompression failed.")
        else:
            import zstandard
            with archive.open("rb") as src, subprocess.Popen(
                ["tar", "xf", "-", "-C", base], stdin=subprocess.PIPE
            ) as stream:
                zstandard.ZstdDecompressor().copy_stream(src, stream.stdin)
                stream.stdin.close()
                if stream.wait() != 0:
                    raise RuntimeError("Lean archive extraction failed.")
    version = run([lean, "--version"], capture_output=True, text=True).stdout.strip()
    if LEAN_REV not in version:
        raise RuntimeError(f"Unexpected Lean version: {version}")
    print(version, flush=True)
    project = base / f"erdos-287-lean-{P287_REV}"
    if not (project / "lake-manifest.json").is_file():
        unpack(repository("Zed-Rez", "erdos-287-lean", P287_REV), base)
    mathlib = base / f"mathlib4-{MATHLIB_REV}"
    if not (mathlib / "lake-manifest.json").is_file():
        unpack(repository("leanprover-community", "mathlib4", MATHLIB_REV), base)
    packages = project / ".lake/packages"
    packages.mkdir(parents=True, exist_ok=True)
    mathlib_link = packages / "mathlib"
    if not mathlib_link.exists():
        mathlib_link.symlink_to(mathlib, target_is_directory=True)
    if mathlib_link.resolve() != mathlib:
        raise RuntimeError(f"Unexpected mathlib source at {mathlib_link}")
    manifest = json.loads((mathlib / "lake-manifest.json").read_text())
    for package in manifest["packages"]:
        location = packages / package["name"]
        if not (location / package["configFile"]).is_file():
            upstream = package["url"].removeprefix("https://github.com/")
            unpack(f"https://codeload.github.com/{upstream}/tar.gz/{package['rev']}", location, strip=1)
    return lean, project, packages, mathlib


def import_graph(targets, source_roots):
    seen = set()
    ordered = []

    def visit(module):
        if module in seen:
            return
        seen.add(module)
        relative = Path(*module.split(".")).with_suffix(".lean")
        for root in source_roots:
            source = root / relative
            if source.is_file():
                break
        else:
            return
        # Lean imports precede the first command. Ignore standalone and nested block comments.
        source_text = source.read_text(encoding="utf-8")
        comments = re.finditer(r"/-|-/", source_text)
        slices = []
        last = 0
        depth = 0
        for marker in comments:
            if marker.group() == "/-":
                if not depth:
                    slices.append(source_text[last:marker.start()])
                depth += 1
            elif depth:
                depth -= 1
                if not depth:
                    last = marker.end()
        slices.append(source_text[last:])
        for line in IMPORT_LINE.findall("\n".join(slices)):
            for imported in line.partition("--")[0].split():
                visit(imported)
        ordered.append((module, root, relative))

    for target in targets:
        visit(target)
    return ordered


def environment_for(lean, packages, build):
    library_paths = [path / ".lake/build/lib/lean" for path in sorted(packages.iterdir())]
    return dict(
        os.environ,
        PATH=f"{lean.parent}{os.pathsep}{os.environ['PATH']}",
        LEAN_PATH=os.pathsep.join(map(str, [build, *library_paths])),
        LEAN_SRC_PATH=os.pathsep.join(map(str, sorted(packages.iterdir()))),
    )


def restore_cache(base, lean, project, mathlib, env, roots):
    cache_build = base / "cache-build"
    (cache_build / "Cache").mkdir(parents=True, exist_ok=True)
    cache_env = dict(env, LEAN_PATH=f"{cache_build}:{env['LEAN_PATH']}")
    # Cache.Requests imports one Batteries module before the cache can be restored.
    batteries = project / ".lake/packages/batteries"
    module_path = Path("Batteries/Data/String/Matcher")
    matcher = batteries / ".lake/build/lib/lean" / module_path.with_suffix(".olean")
    if not matcher.is_file():
        for _, root, relative in import_graph(["Batteries.Data.String.Matcher"], [batteries]):
            output = root / ".lake/build/lib/lean" / relative.with_suffix(".olean")
            if not output.exists():
                output.parent.mkdir(parents=True, exist_ok=True)
                run([lean, f"--root={root}", "-o", output, root / relative], env=cache_env)
    for module in ["Lean", "IO", "Hashing", "Init", "Requests"]:
        output = cache_build / "Cache" / f"{module}.olean"
        run([lean, "-o", output, f"Cache/{module}.lean"], cwd=mathlib, env=cache_env)
    run(
        [lean, "--run", STUDY / "rebuild_anchor_2008_cache.lean", *roots],
        cwd=project,
        env=cache_env,
    )


def verify_generated(directory, count, expected):
    sources = sorted(directory.glob("*.lean"))
    h = hashlib.sha256()
    for src in sources:
        h.update(src.name.encode("ascii") + b"\0" + src.read_bytes() + b"\0")
    if len(sources) != count or h.hexdigest() != expected:
        raise RuntimeError(f"Unexpected generated sources in {directory}. Use a clean target.")
    print(f"{directory.name} ({count} files) SHA-256 {h.hexdigest()}", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("build_directory", type=Path)
    parser.add_argument("--workers", type=int, default=5)
    parser.add_argument("--ladder-only", action="store_true",
                        help="Build only the two finite ladders. Use --resume for the full theorem.")
    parser.add_argument("--resume", action="store_true", help="Reuse .olean files in this build directory.")
    args = parser.parse_args()
    if args.workers < 1:
        parser.error("--workers must be positive")
    for required in ("ecpp_s2110.json", "endpoints.json", "variable_cofactor.json",
                     "continuation_chain.json", "early_joins.json"):
        if not (STUDY / required).is_file():
            raise FileNotFoundError(STUDY / required)
    base = args.build_directory.resolve()
    base.mkdir(parents=True, exist_ok=True)
    lean, project, packages, mathlib = prepare_sources(base)
    build = base / "anchor-build"
    if build.exists() and not args.resume:
        parser.error("Build output exists. Use a new directory or pass --resume.")
    logs = build / "logs"
    logs.mkdir(parents=True, exist_ok=True)
    env = environment_for(lean, packages, build)
    public = base / "generated-public"
    early = base / "generated-early"
    if not (public / "PublicFiniteLadder.lean").exists():
        run([sys.executable, "-B", STUDY / "generate_public_finite_replay.py", public,
             "--workers", args.workers])
    if not (early / "EarlyElementaryLadder.lean").exists():
        run([sys.executable, "-B", STUDY / "generate_early_elementary_replay.py", early])

    verify_generated(public, 308, "02f300f1fa2de8e21677a45cbdb46dcdb9056a71cb6ec45788561e549796d350")
    verify_generated(early, 15, "97ce782b081eaa878129675685072ea9e80adea46f376438d6a9840855214a6c")
    ecpp_bases = ["EcppPointBound", "EcppChainNumbers", "EcppRowPoints", "EcppJacobianSteps",
                  "EcppJacobianRows", "EcppJacobianIntegers"]
    source_roots = [STUDY, project, public, early]
    project_graph = import_graph(["PrefixEndpoint", *ecpp_bases], source_roots)
    package_names = {"Mathlib", "Batteries", "Aesop", "Qq", "ProofWidgets", "Plausible",
                     "LeanSearchClient", "ImportGraph", "Cli"}
    external = set()
    for _, root, relative in project_graph:
        for line in IMPORT_LINE.findall((root / relative).read_text(encoding="utf-8")):
            external.update(name for name in line.partition("--")[0].split()
                            if name.split(".")[0] in package_names)
    restore_cache(base, lean, project, mathlib, env, sorted(external))
    lookup = {module: (root, relative) for module, root, relative in project_graph}

    def compile_module(module):
        root, relative = lookup[module]
        output = build / relative.with_suffix(".olean")
        if args.resume and output.is_file() and module not in {"Anchor2008", "PrefixEndpoint"}:
            return
        output.parent.mkdir(parents=True, exist_ok=True)
        log = logs / f"{module}.log"
        with log.open("w") as stream:
            try:
                run([lean, "-j1", "-s", "262144", f"--root={root}", "-o", output, root / relative],
                    cwd=project, env=env, stdout=stream, stderr=subprocess.STDOUT)
            except subprocess.CalledProcessError:
                output.unlink(missing_ok=True)
                print(log.read_text(), file=sys.stderr)
                raise
        print(f"{module} passed", flush=True)

    foundation = ["P287.LemAGenMod", "ScaleCover", "CertifiedMaximum"]
    for module in foundation:
        compile_module(module)

    def replay_ecpp():
        if args.resume and (build / "EcppCandidate2110.olean").is_file():
            return
        for module in ecpp_bases:
            compile_module(module)
        run([sys.executable, "-B", STUDY / "run_ecpp_kernel_2110.py",
             "--build", build, "--lean", lean], cwd=project, env=env)

    def replay_public():
        order = [name for name, _, _ in import_graph(
            ["PublicFiniteReplay", "EarlyElementaryReplay"], source_roots
        )]
        for module in order:
            if module not in foundation:
                compile_module(module)
        for prefix, ladder in [("PublicFiniteChunk", "PublicFiniteLadder"),
                               ("EarlyElementaryChunk", "EarlyElementaryLadder")]:
            chunks = [name for name in lookup if name.startswith(prefix)]
            with ThreadPoolExecutor(max_workers=args.workers) as pool:
                list(pool.map(compile_module, chunks))
            compile_module(ladder)

    if args.ladder_only:
        replay_public()
        print("Ladders complete. Anchor2008 has not yet been checked.")
        return

    with ThreadPoolExecutor(max_workers=2) as pool:
        ecpp = pool.submit(replay_ecpp)
        finite = pool.submit(replay_public)
        ecpp.result()
        finite.result()
    earlier = set(foundation + ecpp_bases + ["EcppCandidate2110"])
    earlier.update(name for name, _, _ in import_graph(
        ["PublicFiniteLadder", "EarlyElementaryLadder"], source_roots
    ))
    for module, _, _ in project_graph:
        if module not in earlier:
            compile_module(module)
    for module, theorem in [("Anchor2008", "through_3001q"),
                            ("PrefixEndpoint", "before_first")]:
        result = logs / f"{module}.log"
        print(result.read_text(), end="")
        expected = f"'Erdos287.{module}.{theorem}' depends on axioms: [propext, Classical.choice, Quot.sound]"
        if expected not in " ".join(result.read_text().split()):
            raise RuntimeError(f"Unexpected theorem or axiom dependencies in {result}")
        for path in [STUDY / f"{module}.lean", build / f"{module}.olean", result]:
            print(digest(path), path.name)


if __name__ == "__main__":
    main()
