"""Generate kernel-checked Lean chunks from the archived public ladder."""

import argparse
from collections import namedtuple
from concurrent.futures import ProcessPoolExecutor
import hashlib
import importlib.util
from pathlib import Path


VERIFY_PATH = (Path(__file__).resolve().parent.parent / "inputs"
               / "verify_finite_coverage.py")
SPEC = importlib.util.spec_from_file_location("verify_finite_coverage", VERIFY_PATH)
VERIFY = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(VERIFY)
Rung = namedtuple("Rung", "end c i h e p q t")


def certify(row):
    bp, bq = VERIFY.check_prime_pair((row.p, row.q, False))
    values = row.end, row.i, row.h, row.e, row.t, bp, bq
    return "  ⟨" + ", ".join(map(str, values)) + "⟩"


def read_public_rows():
    lean, tabulated, _, _ = VERIFY.read_inputs()
    # Replace the large upstream Wide0--11 proof scripts by the same 339
    # interval statements checked by the generic Lean Rung.check theorem.
    groups = lean["early_groups"]
    wide = [g for g in groups if g["file"].startswith("P287/Wide")]
    VERIFY.require(wide == groups[6:] and len(wide) == 12, "wrong wide group order")
    previous = groups[5]["rows"][-1][0]
    VERIFY.require(previous == 858988211239796718174213, "Main2 endpoint mismatch")
    rows = []
    cursor = previous
    for group in wide:
        for raw in group["rows"]:
            end, n, p, q, t, tq, rule = raw
            VERIFY.require(rule == "StepA2" and tq == 2 and q == n+1, "wrong wide row")
            cursor = VERIFY.check_rung(cursor, raw, group["file"])
            c = n // p
            h = VERIFY.odd_part(p - 1)
            rows.append(Rung(end, c, c.bit_length()-1, h, ((p-1)//h).bit_length()-1, p, q, t))
    VERIFY.require(len(rows) == 339, "wide count")
    rows.extend(map(Rung._make, tabulated))
    for end, _ in lean["endpoints_after_table"]:
        _, n, p, q, t, _, _ = VERIFY.recover_from_endpoint(end)
        c = n // p
        h = VERIFY.odd_part(p - 1)
        rows.append(Rung(end, c, c.bit_length() - 1, h, ((p - 1) // h).bit_length() - 1, p, q, t))
    for row in rows:
        VERIFY.require(row.c == 1 << row.i and row.p == (row.h << row.e) + 1
                       and row.q == row.c * row.p + 1, "invalid archived prime data")
    VERIFY.require(lean["main28_upper_bound"] == rows[-1].end, "incorrect final endpoint")
    return previous, rows


def write_chunk(directory, name, previous, rows, textual_rows, fuel):
    end = rows[-1].end
    row_source = ",\n".join(textual_rows)
    text = f"""import PublicFiniteReplay

namespace Erdos287.PublicFiniteReplay.{name}
set_option exponentiation.threshold 10000
set_option maxRecDepth 250000
set_option maxHeartbeats 0

def lo : ℕ := {previous}
def hi : ℕ := {end}

def rows : List Rung := [
{row_source}
]

private theorem valid : checkRows {fuel} lo rows = true := by decide +kernel
private theorem end_eq : endOf lo rows = hi := rfl

theorem through (hlo : ∀ M ≤ lo, SixRung.GapAt M) : ∀ M ≤ hi, SixRung.GapAt M :=
  end_eq ▸ through_checked_rows hlo valid

end Erdos287.PublicFiniteReplay.{name}
"""
    path = directory / (name + ".lean")
    path.write_text(text, encoding="utf-8")
    return path


def write_assembly(directory, names, previous, first, last):
    full = previous == first
    theorem = ("theorem through_B : ∀ M ≤ " + names[-1] + ".hi, SixRung.GapAt M :="
               if full else
               "theorem through_B_of_prefix (h : ∀ M ≤ " + names[0]
               + ".lo, SixRung.GapAt M) : ∀ M ≤ " + names[-1] + ".hi, SixRung.GapAt M :=")
    current = "(fun _ hM => through_main2 hM)" if full else "h"
    calls = []
    for name in names:
        checkpoint = "stage" + name.removeprefix("PublicFiniteChunk")
        calls.append(f"  have {checkpoint} := {name}.through {current}")
        current = checkpoint
    assembled = "\n".join([*calls, f"  exact {current}"])
    statement = "through_B" if full else "through_B_of_prefix"
    text = "\n".join(f"import {name}" for name in names) + f"""

namespace Erdos287.PublicFiniteReplay
set_option maxRecDepth 250000

theorem exact_B : {names[-1]}.hi = {last} := rfl

{theorem} by
{assembled}

#print axioms exact_B
#print axioms {statement}
end Erdos287.PublicFiniteReplay
"""
    path = directory / "PublicFiniteLadder.lean"
    path.write_text(text, encoding="utf-8")
    return path


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path, help="directory for the generated Lean sources")
    parser.add_argument("--chunk-size", type=int, default=8)
    parser.add_argument("--workers", type=int, default=1)
    parser.add_argument("--from-row", type=int, default=0, help="zero-based index of the first rung")
    args = parser.parse_args()
    first, all_rows = read_public_rows()
    if not (0 <= args.from_row < len(all_rows)) or min(args.chunk_size, args.workers) < 1:
        parser.error("invalid starting row, chunk size, or worker count")
    selected = all_rows[args.from_row:]
    previous = all_rows[args.from_row - 1].end if args.from_row else first
    fuel = max(row.q.bit_length() for row in selected)
    if args.workers == 1:
        certificates = list(map(certify, selected))
    else:
        with ProcessPoolExecutor(max_workers=args.workers) as pool:
            certificates = list(pool.map(certify, selected, chunksize=4))
    args.output.mkdir(parents=True, exist_ok=True)
    names = []
    paths = []
    for off in range(0, len(selected), args.chunk_size):
        start = args.from_row + off
        name = f"PublicFiniteChunk{start:04d}"
        names.append(name)
        lo = selected[off - 1].end if off else previous
        stop = off + args.chunk_size
        paths.append(write_chunk(args.output, name, lo, selected[off:stop],
                                 certificates[off:stop], max(r.q.bit_length() for r in selected[off:stop])))
    paths.append(write_assembly(args.output, names, previous, first, all_rows[-1].end))
    digest = hashlib.sha256()
    for path in paths:
        digest.update(path.name.encode("ascii") + b"\0" + path.read_bytes() + b"\0")
    print(f"{len(selected)} rows, {len(names)} chunks, maximum exponent bit length {fuel}")
    print(f"Generated source SHA-256 {digest.hexdigest()}")


if __name__ == "__main__":
    main()
