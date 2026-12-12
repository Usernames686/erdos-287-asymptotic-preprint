"""Check the public finite coverage by exact integer arithmetic and Lucas witnesses."""

import argparse
from concurrent.futures import ProcessPoolExecutor
from functools import lru_cache
import gzip
import hashlib
import json
from math import factorial, isqrt
import os
from pathlib import Path


DATA = Path(__file__).resolve().parent / "data"


def require(condition, message):
    if not condition:
        raise ValueError(message)


@lru_cache(maxsize=8192)
def trial_prime(n):
    if n < 2 or n % 2 == 0:
        return n == 2
    return all(n % divisor != 0 for divisor in range(3, isqrt(n) + 1, 2))


def odd_part(n):
    require(n > 0, "Odd part requires a positive integer")
    return n // (n & -n)


def lucas_witness(n, odd_prime_divisor):
    """n-1 has distinct prime factors 2 and odd_prime_divisor."""
    for base in range(2, 256):
        half = pow(base, (n - 1) // 2, n)
        if half != 1 and half * half % n == 1:
            if pow(base, (n - 1) // odd_prime_divisor, n) != 1:
                return base
    raise ValueError(f"No Lucas witness among bases 2 through 255 for {n}")


def check_prime_pair(job):
    p, q, use_trial_division = job
    if use_trial_division:
        require(trial_prime(p) and trial_prime(q), f"Invalid trial-division pair: {p}, {q}")
        return None

    require(p > 3 and p % 2 == 1 and q > p and q % 2 == 1, "Invalid Lucas pair")
    h = odd_part(p - 1)
    require(trial_prime(h) and odd_part(q - 1) == p, "Wrong factorization for Lucas pair")
    return lucas_witness(p, h), lucas_witness(q, p)


@lru_cache(maxsize=None)
def cofactor_cutoff(t):
    return t * factorial(t)


def check_prime_exclusion(n, p, t, upper, label):
    require(p >= 2 and t >= 1 and n % p == 0, f"{label}: missing prime divisor")
    require(cofactor_cutoff(t) < p and upper < (t + 1) * p,
            f"{label}: prime-multiple exclusion fails at the upper endpoint")


def check_position(previous, upper, n, rule, label):
    require(upper > previous, f"{label}: upper endpoints must increase")
    require(n + 2 <= previous + 1, f"{label}: uncovered integer before this interval")
    if rule == "StepA":
        require(upper <= 2 * n + 1, f"{label}: pair starts too low for StepA")
    elif rule == "StepA2":
        require(2 * upper + 20 <= 5 * n, f"{label}: pair starts too low for StepA2")
    else:
        raise ValueError(f"{label}: unknown positional rule {rule}")


def check_rung(previous, row, label):
    upper, n, p, q, tp, tq, rule = row
    check_position(previous, upper, n, rule, label)
    check_prime_exclusion(n, p, tp, upper, label)
    check_prime_exclusion(n + 1, q, tq, upper, label)
    return upper


def check_small_cases():
    """The Base and LowLadder published cases, through maximum denominator 38."""
    prime_powers = [(4, 2, 2), (5, 5, 1), (7, 7, 1), (8, 2, 3)]
    covered = set()
    for maximum, prime, exponent in prime_powers:
        require(trial_prime(prime) and prime ** exponent == maximum,
                "Incorrect prime-power maximum")
        covered.add(maximum)
    # Each exclusion is (rule, prime, cofactor bound or prime-power exponent).
    low_rows = [
        (6, 6, 4, (False, 2, 2), (True, 5, 1)),
        (9, 15, 7, (True, 7, 2), (False, 2, 3)),
        (16, 20, 13, (True, 13, 2), (True, 7, 2)),
        (21, 31, 16, (False, 2, 4), (True, 17, 2)),
        (32, 38, 26, (True, 13, 2), (False, 3, 3)),
    ]
    for lower, upper, n, left, right in low_rows:
        label = f"small interval [{lower}, {upper}]"
        check_position(lower - 1, upper, n, "StepA", label)
        for omitted, (uses_cofactor, prime, parameter) in [(n, left), (n + 1, right)]:
            require(trial_prime(prime), f"{label}: nonprime exclusion input")
            if uses_cofactor:
                check_prime_exclusion(omitted, prime, parameter, upper, label)
            else:
                require(prime ** parameter == omitted and upper < 2 * omitted,
                        f"{label}: prime-power exclusion fails")
        covered.update(range(lower, upper + 1))
    last = low_rows[-1][1]
    require(covered == set(range(4, last + 1)), "Small intervals do not cover every maximum")
    return last


def recover_from_endpoint(upper):
    """Recover a candidate, then verify its conditions independently of the source."""
    n, remainder = divmod(2 * upper + 20, 5)
    require(remainder == 0 and n > 0 and n % 2 == 0, "Endpoint has the wrong form")
    cofactor = n & -n
    return upper, n, n // cofactor, n + 1, 3 * cofactor, 2, "StepA2"


def read_inputs():
    manifest = json.loads((DATA / "upstream_manifest.json").read_text(encoding="utf-8"))
    lean_bytes = (DATA / "lean_inputs.json").read_bytes()
    lean = json.loads(lean_bytes)
    raw_bytes = gzip.decompress((DATA / "rungs_extended.json.gz").read_bytes())
    table_hash = hashlib.sha256(raw_bytes).hexdigest()
    git_hash = hashlib.sha1(f"blob {len(raw_bytes)}\0".encode("ascii") + raw_bytes).hexdigest()
    require(lean["commit"] == manifest["commit"] and table_hash == lean["rung_table_sha256"],
            "Local inputs disagree about the source version")
    require(git_hash == manifest["blobs"]["data/rungs_extended.json"],
            "Raw rung table does not match its pinned Git blob")
    return lean, json.loads(raw_bytes), table_hash, hashlib.sha256(lean_bytes).hexdigest()


def verify(workers):
    lean, tabulated, table_hash, lean_hash = read_inputs()
    upper = check_small_cases()
    prime_pairs = {}
    early_count = 0
    for group in lean["early_groups"]:
        for index, row in enumerate(group["rows"], 1):
            upper = check_rung(upper, row, f"{group['file']} row {index}")
            use_trials = group["file"] == "P287/Ladder.lean"
            prime_pairs[(row[2], row[3], use_trials)] = None
            early_count += 1
    early_upper = upper

    for index, (end, c, i, h, e, p, q, tp) in enumerate(tabulated, 1):
        label = f"public table row {index}"
        require(i >= 1 and e >= 1 and c == 2 ** i and p == h * 2 ** e + 1 and q == c * p + 1,
                f"{label}: incorrect factorization")
        require(odd_part(p - 1) == h and 2 * end == 5 * c * p - 20,
                f"{label}: incorrect odd factor or endpoint")
        row = (end, c * p, p, q, tp, 2, "StepA2")
        upper = check_rung(upper, row, label)
        prime_pairs[(p, q, False)] = None
    tabulated_upper = upper

    for end, sources in lean["endpoints_after_table"]:
        row = recover_from_endpoint(end)
        upper = check_rung(upper, row, ", ".join(sources))
        prime_pairs[(row[2], row[3], False)] = None
    require(upper == lean["main28_upper_bound"], "Computed upper endpoint differs from Main28")

    jobs = list(prime_pairs)
    if workers == 1:
        witnesses = list(map(check_prime_pair, jobs))
    else:
        with ProcessPoolExecutor(max_workers=workers) as pool:
            witnesses = list(pool.map(check_prime_pair, jobs, chunksize=8))
    certified = sum(w is not None for w in witnesses)
    bases_hash = hashlib.sha256(json.dumps(witnesses, separators=(",", ":")).encode()).hexdigest()
    return {
        "upstream_commit": lean["commit"],
        "public_table_sha256": table_hash,
        "extracted_inputs_sha256": lean_hash,
        "lucas_witnesses_sha256": bases_hash,
        "verified_maximum_denominator_from": 4,
        "verified_maximum_denominator_through": str(upper),
        "first_integer_outside_verified_range": str(upper + 1),
        "early_intervals_after_38": early_count,
        "early_intervals_end": str(early_upper),
        "tabulated_intervals": len(tabulated),
        "tabulated_intervals_end": str(tabulated_upper),
        "reconstructed_endpoint_intervals": len(lean["endpoints_after_table"]),
        "distinct_lucas_pairs": certified,
        "distinct_trial_division_pairs": len(jobs) - certified,
        "match_main28_upper_bound": True,
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--workers", type=int, default=min(4, os.cpu_count() or 1))
    parser.add_argument("--report", type=Path, help="Write exact endpoints and verification metadata")
    args = parser.parse_args()
    if args.workers < 1:
        parser.error("--workers must be positive")
    result = verify(args.workers)
    if args.report:
        args.report.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    maximum = result["verified_maximum_denominator_through"]
    print(f"Verified {result['early_intervals_after_38']} early, "
          f"{result['tabulated_intervals']} tabulated and "
          f"{result['reconstructed_endpoint_intervals']} reconstructed intervals.")
    print(f"Lucas witnesses for {result['distinct_lucas_pairs']} distinct prime pairs. "
          f"Continuous coverage 4 through {maximum[0]}.{maximum[1:13]}e{len(maximum)-1}.")
