"""Read the revised TeX table directly. Only finite arithmetic is tested.

Run with Python 3.9+ from any directory. Optionally pass a path to the
revised erdos287_effective_main.tex. No original verifier is imported.
"""
from fractions import Fraction
from hashlib import sha256
from math import gcd, isqrt
from pathlib import Path
import argparse
import json
import re


def require(ok, message):
    if not ok:
        raise ValueError(message)


def e_bounds(terms=600):
    # e - sum_{j=0}^n 1/j! is strictly between 0 and 1/(n*n!).
    numerator = denominator = 1
    for j in range(1, terms + 1):
        numerator = j * numerator + 1
        denominator *= j
    return Fraction(numerator, denominator), Fraction(terms * numerator + 1, terms * denominator)


def read_rows(source):
    table = source.split(r"\label{tab:pocklington}", 1)[1].split(r"\bottomrule", 1)[0]
    pattern = re.compile(
        r"(\d+)\s*&\s*(\d+)\s*&\s*\$(\d+)\$\s*&\s*\$(\d)\.(\d{6})\\times10\^\{(\d+)\}\$"
    )
    rows = sorted(tuple(map(int, row)) for row in pattern.findall(table))
    require([row[0] for row in rows] == list(range(37)), "Table 4 row IDs or format changed")
    return rows


def compare_left_endpoint(source):
    area = source.split(r"\label{thm:lower}", 1)[1].split(r"\end{theorem}", 1)[0]
    cert = re.search(r"q_\{\\mathrm\{cert\}\}:=(\d+)\\cdot(\d+)\\cdot2\^\{(\d+)\}\+1", area)
    mult = re.search(r"M_0:=(\d+)q_\{\\mathrm\{cert\}\}", area)
    require(cert and mult, "Missing definition of M_0 in Theorem 1.2")
    a,b,e = map(int,cert.groups())
    m = int(mult.group(1))
    require((m,a,b,e)==(3001,7,2681322425,3309), "Changed left endpoint")
    root = Path(__file__).resolve().parent / "lean_prefix" / "src"
    q = (root/"IntegralWindow2110.lean").read_text()
    target = (root/"Anchor2008.lean").read_text()
    seam = (root/"PrefixEndpoint.lean").read_text()
    require(f"def q : ℕ := ({a} * {b}) * 2^{e} + 1" in q, "Lean q differs")
    require(f"(hM : M < {m} * q) : GapAt M" in target, "Lean strict endpoint differs")
    require(f"def M0 : ℕ := {m} * ({a} * {b} * 2 ^ {e} + 1)" in seam, "seam mismatch")
    print("Strict Lean endpoint and inclusive TeX start agree at M_0.")
    return m*(a*b*2**e+1)


def check_table(path):
    data = path.read_bytes()
    print("TeX SHA-256", sha256(data).hexdigest())
    rows = read_rows(data.decode("utf-8"))
    lower_e, upper_e = e_bounds()
    start = compare_left_endpoint(data.decode("utf-8"))
    previous = start - 1
    exact = []
    for j, r, q, leading, fraction, exponent in rows:
        require(r == (73 if j == 0 else 127), f"Exponent mismatch at {j}")
        require(q > 137 and all(q % d != 0 for d in range(2, isqrt(q) + 1)), f"Bad Q at {j}")
        power = q**r
        n = 2 * power
        p = n + 1
        # Each prime divisor of p has multiplicative order of 2 divisible by q**r.
        require(power**2 > p and pow(2, n, p) == 1
                and gcd(pow(2, n // q, p) - 1, p) == 1, f"Order check failed at {j}")
        endpoint = (n * lower_e) // 1
        require(endpoint == (n * upper_e) // 1, f"Floor unresolved at {j}")
        require(p <= previous + 1 and previous < endpoint, f"Gap or no advance at {j}")
        require(endpoint < 6 * power and endpoint < 3 * p, f"Window too long at {j}")
        require(sum(60 // h for h in range(1, 6)) < q and 3 < p, f"Omission failed at {j}")
        require(len(str(endpoint)) == exponent + 1 and
                endpoint // 10**(exponent - 6) == leading * 10**6 + fraction,
                f"Printed B_{j} does not match downward truncation")
        exact.append({"j":j, "Q":str(q), "r":r, "P":str(p),
                      "first_new_M":str(previous+1), "B":str(endpoint)})
        previous = endpoint
    require(rows[-1][2] == 116946569 and previous >= 2342799175 * 10**1016,
            "Wrong final bound")
    print("37/37 primes Q, Pocklington tests, printed endpoints and interval links passed.")
    for name, value in [("M_0", start), ("B_36", previous)]:
        digits = str(value)
        print(f"{name} = {digits[0]}.{digits[1:14]}... x 10^{len(digits)-1}")


    return {"source_sha256":sha256(data).hexdigest(), "M0":str(start),
            "B36":str(previous), "base":2, "e_series_order":600, "rows":exact}


def check_margins():
    # Exponents in the application of Lemma 6.4 on p. 42.
    f = Fraction
    require(2*f(".54")-f(".006") == f("1.074"), "2 S T")
    require(f(".335")+2*f(".54") == f("1.415"), "16 N R S^2")
    eps_t = f(1,10**6)
    root = max((-f(".006")+2*eps_t)/2,(-f(".01449")+4*eps_t)/2)
    require(root+3*eps_t <= -f(".003")+12*eps_t, "lift power")
    require((-f(".003")+12*eps_t)/2+f(".00051")==-f(".000984"), "row power")
    print("Lift and row exponent arithmetic passed, conditional on the size estimates.")
    # Paper 1, Section 9, after the moment inequalities have been assumed.
    eps = Fraction(1, 10**5)
    denom = Fraction(5003, 1350) + eps + (1 - eps) / 121
    occupancy = 26 * (1 - eps)**2 / denom
    require(occupancy > 7, "Occupancy threshold missed")
    print("Paper 1 occupancy lower bound minus 7 =", occupancy - 7)
    # Paper 2, Proposition 4.7. Charge 10^-8 for EACH coordinate.
    error = Fraction(1, 10**8)
    ratio = Fraction(249, 1000) * (1 - Fraction(1, 10**12)) * (1 - 10 * error)
    lower = ratio * (Fraction(201, 50) - 63 * 100 * error) - 63 * error
    upper = (1 + 10 * error) * (1 + 101 * error)
    require(lower - upper > Fraction(96, 100000), "Two-prime threshold missed")
    print("Paper 2 conservative moment margin =", lower - upper, "> 0.00096")


if __name__ == "__main__":
    default = Path(__file__).resolve().parent / "effective_main" / "erdos287_effective_main.tex"
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source",type=Path,nargs="?",default=default)
    parser.add_argument("--export",type=Path,help="write full decimal endpoints as JSON strings")
    args = parser.parse_args()
    record = check_table(args.source)
    check_margins()
    if args.export:
        args.export.write_text(json.dumps(record, indent=2)+"\n")
    elif args.source == default:
        reference = default.parent/"table4_exact.json"
        require(json.loads(reference.read_text())==record,"Full-precision table mismatch")
    print("These checks do not reprove analytic estimates or replay the Lean prefix.")
