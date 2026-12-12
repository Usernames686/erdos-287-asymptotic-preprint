"""Compile the 115 ECPP integer checks in bounded Lean processes and link the candidate theorem."""

import argparse
import os
import subprocess
import sys
from pathlib import Path


STUDY = Path(__file__).resolve().parent
ROW_COUNT = 115
ROWS_PER_MODULE = 6


def compile_module(lean, module_source, root, build, environment):
    destination = build / (module_source.stem + ".olean")
    command = [
        lean, "-j", "1", "-M", "8000", "-s", "65536", f"--root={root}",
        "-o", str(destination), str(module_source),
    ]
    subprocess.run(command, env=environment, check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", required=True, type=Path,
                        help="directory used for existing EcppJacobianIntegers.olean and new artifacts")
    parser.add_argument("--lean", default="lean")
    args = parser.parse_args()
    build = args.build.resolve()
    build.mkdir(parents=True, exist_ok=True)
    environment = dict(os.environ)
    environment["LEAN_PATH"] = os.pathsep.join([str(build), environment.get("LEAN_PATH", "")])
    for start in range(0, ROW_COUNT, ROWS_PER_MODULE):
        stop = min(start + ROWS_PER_MODULE, ROW_COUNT)
        module = build / f"EcppCertificateRows{start:03}.lean"
        lines = [
            "import EcppJacobianIntegers", "namespace Erdos287.EcppChainNumbers",
            "set_option maxRecDepth 200000", "set_option maxHeartbeats 0",
            "set_option exponentiation.threshold 5000", "",
        ]
        for row in range(start, stop):
            lines.append(f"theorem checked{row:03} : (rows[{row}]!).intEndpoints = true := by decide +kernel")
        lines.append("end Erdos287.EcppChainNumbers")
        module.write_text("\n".join(lines) + "\n")
        print(f"Checking certificate rows {start + 1}–{stop} with the Lean kernel", flush=True)
        compile_module(args.lean, module, build, build, environment)
    print("Assembling the candidate primality theorem", flush=True)
    compile_module(args.lean, STUDY / "EcppCandidate2110.lean", STUDY, build, environment)


if __name__ == "__main__":
    main()
