"""Generate Lean replay data for the elementary bridge from B to startG."""

import argparse
import hashlib
import json
from pathlib import Path



def read_certificates():
    directory = Path(__file__).resolve().parent
    previous = int(json.loads((directory / "endpoints.json").read_text())["B"])
    cofactor = json.loads((directory / "variable_cofactor.json").read_text())["chain"]
    continuation = json.loads((directory / "continuation_chain.json").read_text())["records"]
    rows = json.loads((directory / "early_joins.json").read_text())
    joins = [row for _, row in rows]
    return previous, cofactor + continuation + joins


def write_sources(output):
    previous, certificates = read_certificates()
    first = previous
    names = []
    digest = hashlib.sha256()
    for start in range(0, len(certificates), 8):
        name = f"EarlyElementaryChunk{start:03d}"
        names.append(name)
        rows = []
        lo = previous
        for exponent, odd, multiplier, pbase, qbase in certificates[start:start + 8]:
            n = multiplier * ((odd << exponent) + 1)
            hi = 27 * n // 10
            if not n <= previous < hi:
                raise ValueError(f"invalid overlap in {name}")
            previous = hi
            rows.append("  ⟨" + ", ".join(map(str, (exponent - 1, odd, multiplier, pbase, qbase))) + "⟩")
        row_source = ",\n".join(rows)
        text = f"""import EarlyElementaryReplay

namespace Erdos287.EarlyElementaryReplay.{name}
set_option exponentiation.threshold 10000
set_option maxRecDepth 250000
set_option maxHeartbeats 0

def lo : ℕ := {lo}
def hi : ℕ := {hi}

def rows : List Rung := [
{row_source}
]

private theorem valid : checkRows 3350 lo rows = true := by decide +kernel
private theorem end_eq : endOf lo rows = hi := rfl

theorem through (hlo : ∀ M ≤ lo, SixRung.GapAt M) : ∀ M ≤ hi, SixRung.GapAt M :=
  end_eq ▸ through_checked_rows hlo valid

end Erdos287.EarlyElementaryReplay.{name}
"""
        path = output / f"{name}.lean"
        path.write_text(text, encoding="utf-8")
        digest.update(path.name.encode("ascii") + b"\0" + path.read_bytes() + b"\0")
    assembled = "h"
    for name in names:
        assembled = f"{name}.through ({assembled})"
    imports = "\n".join(f"import {name}" for name in names)
    text = f"""{imports}

namespace Erdos287.EarlyElementaryReplay
set_option exponentiation.threshold 10000
set_option maxRecDepth 250000

theorem starts_at_B : {names[0]}.lo = {first} := rfl

theorem reaches_startG : {names[-1]}.hi = SixRung.startG := rfl

theorem through_startG (h : ∀ M ≤ {first}, SixRung.GapAt M) :
    ∀ M ≤ SixRung.startG, SixRung.GapAt M :=
  reaches_startG ▸ {assembled}

#print axioms through_startG
end Erdos287.EarlyElementaryReplay
"""
    path = output / "EarlyElementaryLadder.lean"
    path.write_text(text, encoding="utf-8")
    digest.update(path.name.encode("ascii") + b"\0" + path.read_bytes() + b"\0")
    print(f"{len(certificates)} rows, {len(names)} chunks")
    print(f"Generated source SHA-256 {digest.hexdigest()}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)
    write_sources(args.output)
