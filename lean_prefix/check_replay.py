"""Audit the portable inputs or collect a local Lean build record. Python 3.12."""
import argparse
from hashlib import sha1, sha256
from pathlib import Path
import json
import re
import sys

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE/"src"), str(HERE/"inputs")]
from rebuild_anchor_2008 import (P287_REV, MATHLIB_REV, LEAN_REV, LEAN_SHA256,
                                 LEAN_NAME, digest, import_graph, verify_generated, run)
from generate_public_finite_replay import read_public_rows
from generate_early_elementary_replay import read_certificates
from verify_finite_coverage import read_inputs


def require(ok, context):
    if not ok:
        raise ValueError(context)


def local_inputs():
    pinned = json.loads((HERE/"UPSTREAM.lock.json").read_text())
    require(pinned["lean"]["commit"] == LEAN_REV and
            pinned["lean"]["sha256"] == LEAN_SHA256, "toolchain pin")
    require([p["commit"] for p in pinned["repositories"][:2]] == [P287_REV,MATHLIB_REV],
            "upstream pins")
    lean,rows,h1,h2 = read_inputs()
    receipt = json.loads((HERE/"inputs-verification.json").read_text())
    require(lean["commit"] == P287_REV and h1 == receipt["public_table_sha256"]
            and h2 == receipt["extracted_inputs_sha256"], "inputs")
    lo,public = read_public_rows()
    start,early = read_certificates()
    require(lo == 858988211239796718174213 and len(rows) == 1897, "initial group")
    require(len(public) == 339+1897+216 and len(early)==110, "row count")
    require(public[-1].end == start == int(receipt["verified_maximum_denominator_through"]),
            "two ladders must meet exactly")
    require(len(json.loads((HERE/"src/ecpp_s2110.json").read_text()))==115, "ECPP input")
    print("Pinned inputs agree. 339 + 1897 + 216 public rows, 110 bridge rows and 115 ECPP rows.")
    return pinned


def build_record(base, pinned):
    build = base/"anchor-build"
    logs = build/"logs"
    project = base/f"erdos-287-lean-{P287_REV}"
    public = base/"generated-public"
    early = base/"generated-early"
    verify_generated(public,308,"02f300f1fa2de8e21677a45cbdb46dcdb9056a71cb6ec45788561e549796d350")
    verify_generated(early,15,"97ce782b081eaa878129675685072ea9e80adea46f376438d6a9840855214a6c")
    version = run([base/LEAN_NAME/"bin/lean","--version"],capture_output=True,text=True).stdout.strip()
    require(LEAN_REV in version, "Lean version")
    seen = json.loads((HERE/"inputs/data/upstream_manifest.json").read_text())["blobs"]
    for name, expected in seen.items():
        data = (project/name).read_bytes()
        require(sha1(f"blob {len(data)}\0".encode()+data).hexdigest()==expected, name)
    mathlib = project/".lake/packages/mathlib"
    upstream = json.loads((mathlib/"lake-manifest.json").read_text())
    require([p["rev"] for p in upstream["packages"]] ==
            [p["commit"] for p in pinned["repositories"][2:]], "mathlib pins")
    # Include the dynamically generated ECPP modules as sources for import traversal.
    graph = import_graph(["PrefixEndpoint"],[HERE/"src",project,public,early,build])
    graph_names = {name for name,_,_ in graph}
    require(sum(n.startswith("EcppCertificateRows") for n in graph_names)==20,"ECPP batches")
    require(sum(n.startswith("PublicFiniteChunk") for n in graph_names)==307,"public chunks")
    require(sum(n.startswith("EarlyElementaryChunk") for n in graph_names)==14,"bridge chunks")
    require(len(graph_names) == 407, "project module count")
    require(len(seen) == 52, "upstream object count")
    warnings = {}
    for n, _, path in graph:
        require((build/path.with_suffix(".olean")).is_file(), f"missing compiled {n}")
        if not n.startswith("EcppCertificateRows") and n != "EcppCandidate2110":
            txt=(logs/(n+".log")).read_text()
            require("error:" not in txt and "sorryAx" not in txt and "declaration uses 'sorry'" not in txt, n)
            if "warning:" in txt:
                warnings[n] = txt.count("warning:")
    expected = {"Anchor2008":"through_3001q", "PrefixEndpoint":"before_first"}
    proof_logs = {}
    for module,theorem in expected.items():
        text=(logs/f"{module}.log").read_text()
        line = f"'Erdos287.{module}.{theorem}' depends on axioms: [propext, Classical.choice, Quot.sound]"
        require(line in " ".join(text.split()), module)
        proof_logs[module] = {
            "source_sha256":digest(HERE/"src"/(module+".lean")),
            "olean_sha256_local":digest(build/(module+".olean")),
            "log_sha256_local":digest(logs/(module+".log")),
            "target_output":line,
        }
    return {"lean":version,"matched_upstream_git_blobs":len(seen),
            "compiled_non_mathlib_modules_in_closure":len(graph_names),
            "public_chunks":307,"early_chunks":14,"ecpp_batches":20,
            "expected_boundary":"3001 * (7 * 2681322425 * 2^3309 + 1)",
            "warnings_in_module_logs":sum(warnings.values()),
            "warnings_by_module":dict(sorted(warnings.items())),
            "theorems":proof_logs}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check-receipts",action="store_true",
                        help="Check the packaged records and source hashes without running Lean.")
    parser.add_argument("--build-dir",type=Path)
    parser.add_argument("--output",type=Path)
    args = parser.parse_args()
    pins = local_inputs()
    if args.check_receipts:
        evidence = json.loads((HERE/"BUILD.json").read_text())
        require(evidence["compiled_non_mathlib_modules_in_closure"]==407, "recorded module count")
        require(evidence["matched_upstream_git_blobs"]==52, "recorded upstream checks")
        for mod, theorem in [("Anchor2008","through_3001q"), ("PrefixEndpoint","before_first")]:
            proof = evidence["theorems"][mod]
            run_log = HERE/"receipts"/(mod+".log")
            require(proof["source_sha256"]==digest(HERE/"src"/(mod+".lean")),mod+" source hash")
            require(proof["log_sha256_local"]==digest(run_log),mod+" receipt hash")
            line = f"'Erdos287.{mod}.{theorem}' depends on axioms: [propext, Classical.choice, Quot.sound]"
            require(proof["target_output"]==line and line in " ".join(run_log.read_text().split()),mod)
        print("Packaged sources and two theorem logs match BUILD.json. Lean was not invoked by this check.")
    if args.build_dir:
        record = build_record(args.build_dir.resolve(),pins)
        if args.output:
            args.output.write_text(json.dumps(record,indent=2)+"\n")
        print("Local theorem and endpoint restatement passed.")
    elif args.output:
        parser.error("--output needs --build-dir")
