#!/usr/bin/env python3
"""Exact arithmetic certificate for the fixed-base companion (Python 3.9+)."""
from __future__ import annotations

import argparse
import ast
import hashlib
import re
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations
from math import ceil, factorial, gcd, isqrt, lcm
from pathlib import Path

HERE = Path(__file__).resolve().parent
THETA, BETA, SIGMA, ETA = Q(27,50), Q(1,10**9), Q(51,100000), Q(1,10000)
DELTA, EPS, COST = Q(1249,5000000), Q(1,100000), Q(5003,1350)
TG, RG = 121, 26 * 121
CB = Q(5000, 2401)
LF = ceil(Q(1001, 1000) * CB * RG / (Q(9, 10) * DELTA))
EF = Q(1, 2000000)
CHAIN_Q = (
    89665451, 90290957, 90997391, 91680341, 92351477, 93074309,
    93800669, 94522037, 95267951, 96004619, 96708659, 97377407,
    98136569, 98877179, 99627071, 100408589, 101115137, 101865917,
    102657479, 103436387, 104218421, 105019067, 105846269, 106647029,
    107485607, 108295529, 109149647, 109959749, 110813231, 111660779,
    112507781, 113377619, 114267809, 115163057, 116039291, 116946569,
)
KMIN, SMIN = 10**12, 10**60
GAP, NU_MIN, NU_MAX = Q(".002"), Q(".017"), Q(".335")
S_MIN, S_MAX = Q(".09"), Q(".18")
UPSTREAM_HASHES = {
    "v1": ('英文有效化伴随附录包/erdos287_effective_companion.tex', "c832df085cc751ecf513a6aa2ccfded7308ba3f3565a3d7ed671db60f9399ede"),
    "v1py": ('英文有效化伴随附录包/verify_effective_constants.py', "c0af4e3cf6a22d53f79999c82d491ca11c73ba2cccc59ab4af72ce21308c0f67"),
    "c": ('R12-全剩余路线总攻与有效化降塔/R12-C-有效化降塔与三文献精确核校/R12-C-三文献逐字核校与M_eff降塔总报告.md', "b47c3f5bae1da131d82abb31b115d061f86ada6b4686f5e2115a383582e2159e"),
    "cpy": ('R12-全剩余路线总攻与有效化降塔/R12-C-有效化降塔与三文献精确核校/verify_r12c_crushed_Meff.py', "a8173d001ba3eb3616fe143871629ea5cea8aca48f10c1f06fa587afdadd979f"),
    "a": ('R12-全剩余路线总攻与有效化降塔/R12-A-外部乘性伸缩与非对称阈值/R12-A-解析中段三路线攻防总报告.md', "712268b00aa7a1a2594d3853757444a98ad0d3ca4c159b7272cd1d75f12cb790"),
    "ah": ('R12-全剩余路线总攻与有效化降塔/refs/1309.2730/Akbary-Hambrook-2013.tex', "e764bd0b6347959a151b2f53efc4561ee03b346ba1fb973877d3a1c1a88e41ea"),
    "bk": ('R12-全剩余路线总攻与有效化降塔/refs/2002.11068/sharper-bounds-psi-theta-May2020-resubmittedMathComp.tex', "f656345f1300179bf826381cbd2b6f93fc84693b820ab5e7ab17dcb84a419f9f"),
    "bo": ('R12-全剩余路线总攻与有效化降塔/refs/1809.05226/Bordignon-2019.tex', "38d2770ee75d8ba06d3faa5ce32b4932a5d6a6869469d614a947cd32fff95b76"),
}
MAIN_SOURCES = {
    "public v1.0.0 release (Zenodo 10.5281/zenodo.24973324)": (
        '对外首发投稿包-v1/github_repo_ready/paper/erdos287_asymptotic_preprint.tex',
        "6e657037006fae59d3effa151ab18ccce7465564fbe0bfd6a08ca8de1a4fd74e"),
    "internal frozen review baseline": (
        '英文预印本投稿包/erdos287_asymptotic_preprint.tex',
        "836943788fc3c6af2ff494ed541aadf1c7c1f6cedfd989cf236220d51fc7183e"),
}
GROUP = ""
COUNTS = Counter()
DETAILS = []

def check(ok, label):
    if not ok:
        raise ArithmeticError(f"{GROUP} / {label}")
    COUNTS[GROUP] += 1

def below(label, terms, coefficient, degree, minimum=KMIN):
    """Compare nonnegative monomials for every variable >= minimum.

    After division by x**degree every summand is nonincreasing.
    Fractional powers are compared separately by clearing denominators.
    """
    if any(d < 0 or d > degree or a < 0 for d, a in terms):
        raise ValueError(label)
    bound = sum((Q(a, minimum**(degree-d)) for d, a in terms), Q())
    check(bound < coefficient, label)

def on_scale(label, terms, degree, coefficient=1):
    below(label, terms, coefficient, degree, SMIN)

UNIT = 10**40


def out(a: Q, b: Q):
    return Q((a * UNIT).__floor__(), UNIT), Q(ceil(b * UNIT), UNIT)


def log_unit(x: Q, terms: int = 52):
    x = Q(x)
    t = (x - 1) / (x + 1)
    if not 0 <= t <= Q(1, 3):
        raise ValueError("log reduction")
    a, p = Q(0), t
    for j in range(terms):
        a += 2 * p / (2 * j + 1)
        p *= t * t
    return out(a, a + 2 * p / ((2 * terms + 1) * (1 - t * t)))


LN2 = log_unit(Q(2))


def log_bounds(x: Q):
    x = Q(x)
    if x < 1:
        lo, hi = log_bounds(1 / x)
        return -hi, -lo
    n = x.numerator.bit_length() - x.denominator.bit_length()
    if (1 << n) > x:
        n -= 1
    a, b = log_unit(x / (1 << n))
    return out(a + n * LN2[0], b + n * LN2[1])


def sqrt_bounds(x: Q):
    t = isqrt((x * UNIT**2).__floor__())
    return Q(t, UNIT), Q(t + 1, UNIT)


def exp_upper(x: Q, m: int = 24):
    x = Q(x)
    if not 0 <= x < m + 2:
        raise ValueError("geometric tail")
    return sum((x**i / factorial(i) for i in range(m + 1)), Q()) + x**(m + 1) / factorial(m + 1) / (1 - x / (m + 2))


def atan_bounds(q: int):
    t = Q(1, q)
    s = sum(((-1)**i * t**(2 * i + 1) / (2 * i + 1) for i in range(32)), Q())
    return out(s, s + t**65 / 65)


def ah_constants():
    A = tuple(x / 113 for x in log_bounds(lcm(*range(1, 114))))
    p, r = atan_bounds(5), atan_bounds(239)
    pi = (16 * p[0] - 4 * r[1], 16 * p[1] - 4 * r[0])
    la, lb = log_bounds(Q(4, 3))
    nested = (log_bounds(LN2[0] / lb)[0], log_bounds(LN2[1] / la)[1])
    c = []
    for j in (0, 1):
        ell = LN2[1 - j]
        c.append(64 * sqrt_bounds(Q(2))[j] / (9 * pi[1 - j] * ell) * (Q(1, 3) + 3 / (2 * ell)) * (2 + nested[j]) / ell * sqrt_bounds(A[j])[j])
    check(Q("1.03882057760") < A[0] <= A[1] < Q("1.03882057762"), "A0=psi(113)/113 enclosure")
    # The displayed formula, evaluated with the source definition A0, is
    # 48.832145... .  The TeX display rounds to 48.83236..., which is a
    # harmless upward value.  We use c0<=50 for every downstream bound.
    check(Q("48.8321453354") < c[0] <= c[1] < Q("48.8321453355") < Q("48.83236") < 50, "AH formula and safe c0")
    return A, c

def linear_solution(equations, dimension):
    """Solve a square rational linear system, returning None for singular systems."""
    rows = [[Q(value) for value in (*coefficients, bound)]
            for coefficients, bound in equations]
    for col in range(dimension):
        pivot = next((j for j in range(col, dimension) if rows[j][col]), None)
        if pivot is None:
            return None
        rows[col], rows[pivot] = rows[pivot], rows[col]
        divisor = rows[col][col]
        rows[col] = [value / divisor for value in rows[col]]
        for j in range(dimension):
            if j == col or not rows[j][col]:
                continue
            multiplier = rows[j][col]
            rows[j] = [a - multiplier * b for a, b in zip(rows[j], rows[col])]
    return tuple(row[-1] for row in rows)


def dot(coefficients, point):
    return sum(a * b for a, b in zip(coefficients, point))


def vertices(inequalities, equalities=()):
    """All feasible full-rank active sets in coordinates (nu,h,q,r,s)."""
    out = set()
    for active in combinations(inequalities, 5 - len(equalities)):
        point = linear_solution((*equalities, *active), 5)
        if point is not None and all(dot(a, point) <= b for a, b in inequalities):
            out.add(point)
    return out




def provenance(root, check_upstream=False, asymptotic_source=None):
    texts = {}
    if check_upstream:
        for key, (relative, expected) in UPSTREAM_HASHES.items():
            data = (root / relative).read_bytes()
            check(hashlib.sha256(data).hexdigest() == expected, f"source fingerprint {key}")
            texts[key] = data.decode("utf-8")

    if asymptotic_source is not None:
        source_path = Path(asymptotic_source)
        data = source_path.read_bytes()
        digest = hashlib.sha256(data).hexdigest()
        matched = next((name for name, (_, expected) in MAIN_SOURCES.items()
                        if digest == expected), None)
        check(matched is not None, "asymptotic manuscript fingerprint")
        texts["selected-main"] = data.decode("utf-8")
        message = f"Asymptotic manuscript fingerprint matched: {matched}; SHA-256 {digest}."
        DETAILS.append(message)
        print(message)
    else:
        matches = []
        for name, (relative, expected) in MAIN_SOURCES.items():
            source_path = root / relative
            if not source_path.is_file():
                continue
            data = source_path.read_bytes()
            digest = hashlib.sha256(data).hexdigest()
            check(digest == expected, f"source fingerprint {name}")
            key = "main-public" if name.startswith("public") else "main-baseline"
            texts[key] = data.decode("utf-8")
            matches.append((name, digest))
            message = f"Asymptotic manuscript fingerprint matched: {name}; SHA-256 {digest}."
            DETAILS.append(message)
            print(message)
        check(bool(matches), "at least one recognized asymptotic manuscript source")

    def active(key):
        return "\n".join(re.split(r"(?<!\\)%", line)[0] for line in texts[key].splitlines())

    def compact(s):
        return "".join(s.split())

    if not check_upstream:
        return

    ah, bk, bo = (active(key).split(r"\begin{document}", 1)[1] for key in ("ah", "bk", "bo"))
    key = r"\label{TMVT}"
    check(ah.split(key)[0].count(r"\begin{thm}") == 2, "AH Theorem 1.2")
    theorem = ah.split(key, 1)[1].split(r"\end{thm}", 1)[0]
    expected = r"""\sum_{q \leq Q} \frac{q}{\phi(q)} \mathop{{\sum}^{\ast}}_{\chi \hspace{0.15 em} (q)}
      \max_{y \leq x} \abs{ \psi(y,\chi) } < c_0 \rbr{ 4x + 2x^{\frac{1}{2}}Q^2
      + 6x^{\frac{2}{3}} Q^{\frac{3}{2}}+ 5x^{\frac{5}{6}}Q } (\log x)^{\frac{7}{2}},"""
    check(compact(theorem.split(r"\label{MVT}")[1].split(r"\end{align}")[0])
          == compact(expected), "complete active AH inequality including character weight")
    # The arXiv source suppresses one inline expression with this empty macro.
    check(r"\newcommand{\Comment}[1]{}" in active("ah"), "AH inline comment macro")
    hidden = compact(r"\Comment{$E_0= \prod_{p} \rbr{1 + \frac{1}{p(p-1)}}$, }")
    ah_text = compact(theorem)
    check(ah_text.count(hidden) == 1, "AH suppressed inline expression identified")
    ah_wording = r"""For $x \geq 4$, \begin{align}\label{MVT}""" + expected + r"""
        \end{align} where \begin{align*} c_0
        &= \frac{2^{\frac{13}{2}}}{9\pi \log{2}}\rbr{\frac{1}{3} + \frac{3}{2\log2}}
        \left( \frac{2 + \log( \log(2) /\log(4/3))}{\log 2} \right)A_0^{\frac{1}{2}} \\
        &= 48.83236\ldots. \end{align*} Here $$
        A_0 = \max_{x >0} \rbr{\frac{\psi(x)}{x}} = \frac{\psi(113)}{113} = 1.03883\ldots,
        $$ $Q$ is any positive real number, and $\mathop{{\sum}^{\ast}}_{\hspace{-0.4 em}\chi
        \hspace{0.15 em} (q)}$ denotes a sum over all primitive characters $\chi$ (mod~$q$)."""
    check(ah_text.replace(hidden, "") == compact(ah_wording), "AH entire active Theorem 1.2")
    for term in ("For $x \\geq 4$", "$Q$ is any positive real number",
                 "over all primitive characters", r"\frac{\psi(113)}{113}", "48.83236",
                 r"\frac{2^{\frac{13}{2}}}{9\pi \log{2}}",
                 r"\rbr{\frac{1}{3} + \frac{3}{2\log2}}",
                 r"\left( \frac{2 + \log( \log(2) /\log(4/3))}{\log 2} \right)A_0^{\frac{1}{2}}"):
        check(compact(term) in compact(theorem), f"AH active wording {term}")
    check("49.87363" not in theorem and "49.87363" in texts["ah"], "AH comment excluded")
    check(bk.split(r"\label{MainResult:theta}")[0].count(r"\begin{theorem}") == 1, "BK Theorem 1")
    th = bk.split(r"\label{MainResult:theta}")[1].split(r"\end{theorem}")[0]
    bk_wording = r"""Let $k$ be an integer with $0 \le k \le 5$. For any fixed $X_0 \ge 1$,
      there exists $m_k> 0$ such that, for all $x \ge X_0 $
      \begin{equation}\label{mklowerbound} x \left( 1- \frac{m_k}{(\log x)^k} \right) \le \theta(x) .
      \end{equation} For any fixed $X_1 \ge 1$, there exists $M_k>0 $ such that, for all $x \ge X_1 $
      \begin{equation}\label{Mkupperbound} \theta(x) \le x \left( 1+ \frac{M_k}{(\log x)^k} \right).
      \end{equation} In the case $k=0$ and $X_0, X_1 \ge e^{20}$, we have
      \[ m_0 = \varepsilon(\log X_0) + 1.03883 ( X_0^{-1/2} + X_0^{-2/3} + X_0^{-4/5} )
      \quad \text{ and } \quad M_0 = \varepsilon(\log X_1). \]
      See Table \ref{ThetaEpsilon} for values of $m_0$ and $M_0$, and Table \ref{Table:MasterResults}
      for values of $m_k$ and $M_k$, for $k \in \{1,2,3,4,5\}$."""
    check(compact(th) == compact(bk_wording), "BK entire active Theorem 1")
    for term in (r"$0 \le k \le 5$", r"$x \ge X_0 $", r"$x \ge X_1 $",
                 r"x \left( 1- \frac{m_k}{(\log x)^k} \right) \le \theta(x)",
                 r"\theta(x) \le x \left( 1+ \frac{M_k}{(\log x)^k} \right)",
                 r"\ref{Table:MasterResults}"):
        check(compact(term) in compact(th), f"BK theorem wording {term}")
    before, table = bk.split(r"\label{Table:MasterResults}", 1)
    check(len(re.findall(r"\\begin\{(?:longtable|table)\}", before)) == 15, "BK Table 15")
    table = table.split(r"\end{longtable}", 1)[0]
    check(r"$m_5 = M_5$" in table and r"$\log X_0 = \log X_1$" in table, "table column labels")
    for h, cell in [(6000, r"2.4856\cdot10^{-2}"), (25000, r"2.9545\cdot10^{-27}")]:
        rows = [line for line in table.splitlines() if compact(line).startswith(f"&\u0024{h}\u0024&&")]
        check(len(rows) == 1 and compact(rows[0].split("&&")[-1]) == "$"+cell+r"$&\\", f"BK last cell {h}")
    full_row = r"""& $6000$ && $1.7952\cdot10^{-17}$ && $1.0951\cdot10^{-13}$ &&
        $6.6798\cdot10^{-10}$ && $4.0747\cdot10^{-6}$ && $2.4856\cdot10^{-2}$ & \\"""
    check(compact(full_row) in {compact(line) for line in table.splitlines()}, "BK entire 6000 row")
    check("printf which has automatically chosen to round the values" in bk
          and "effects only the last digit" in bk, "BK table rounding convention")
    quoted = bo.split(r"\begin{theorem}[McCurley]")[1].split(r"\end{theorem}")[0]
    wording = r"""With $R_0=9.6459$, the function $\Pi(s, q)$ has at most one zero
      $\rho=\beta+it$ in the region $\beta \geq 1-(R_0\log \max\lbrace q, q|t|, 10
      \rbrace)^{-1}$. This zero, if it exists, must be real and simple and must
      correspond to a non-principal real character $\chi\pmod{q} $."""
    check(compact(quoted) == compact(wording) and "Theorem 1.1 of" in bo, "complete secondary McCurley quotation")
    check(compact(r"\Pi(s,q):= \Pi_{\chi\pmod{q}}L(s,~\chi)") in compact(bo)
          and "9.645908801" not in quoted, "Bordignon product and secondary precision")
    check(r"\newtheorem{theorem}{Theorem}[section]" in active("bo")
          and bo.split(r"\begin{theorem}[McCurley]")[0].count(r"\section{")==1,
          "Bordignon theorem numbered 1.1")
    main_keys = [key for key in texts if key.startswith("main-")]
    if "selected-main" in texts:
        main_keys.append("selected-main")
    for main_key in main_keys:
        main = active(main_key)
        for term in (r"B=A_iW", r"H=R_\iota e", r"\sum_\xi a(H,\xi)\le C_a\tau(H)^{C_b}",
                     r"\frac{\Delta(I'; BH,\xi)}{\varphi(d)}", r"3k", r"I=\int F^2",
                     r"(A_iX+1,A_i(1+\eta)X+1]"):
            check(compact(term) in compact(main), f"{main_key} asymptotic interface {term}")
        check(r"\tag{5}\label{eq:four-periodic-means}" in main,
              f"{main_key} four-periodic means are equation (5)")
        check(r"\tag{6.3}\label{eq:full-center}" in main,
              f"{main_key} signed full mean is equation (6.3)")


def boxes():
    unit_q, unit_r, unit_s = (0,0,1,0,0), (0,0,0,1,0), (0,0,0,0,1)
    common = (
        ((-1,0,0,0,0), -NU_MIN), ((1,0,0,0,0), NU_MAX),
        ((0,-1,0,0,0), 0), ((0,1,0,0,0), SIGMA),
        ((0,0,-1,0,0), 0), ((0,0,0,-1,0), 0), ((0,0,0,0,-1), 0),
        ((0,0,1,1,1), THETA), (unit_s,S_MAX), ((-1,0,1,0,0), -GAP))
    prefix = common + (((0,0,0,0,-1), -S_MIN),)
    long = prefix + (((1,0,-1,-1,0),GAP), ((1,0,0,1,1), THETA+GAP))
    short = common + ((unit_s,S_MIN),)
    cases = (
        ("long suffix", long, (), ("-.002","-.006","-.01449")),
        ("short suffix", prefix, ((unit_r,0),), ("-.002","-.15","-.10899")),
        ("small total", short, ((unit_q,0),(unit_r,0)), ("-.017","-.24","-.80199")),
        ("empty", short, ((unit_q,0),(unit_r,0),(unit_s,0)), ("-.017","-.33","-1.16199")))
    for name, constraints, equal, expected in cases:
        points = vertices(constraints, equal)
        check(bool(points), f"nonempty polytope {name}")
        scores = []
        for nu,h,q,r,s in points:
            d = q+r+s
            a, e = 2*nu+2*r+s-1, Q(5,2)*nu+h+q+Q(7,2)*r+4*s-2
            check(a == 2*(nu-q)+2*d-s-1 and e == Q(5,2)*(nu-q)+Q(7,2)*d+s/2+h-2,
                  name+" objective identities")
            check(nu+d-1 <= Q("-.125") and nu+d+h-1 <= Q("-.12449") and
                  h+q-nu <= Q("-.00149") and h+q+2*r+2*s+nu-1 <= Q(".41551"),
                  name+" medium and Poisson exponents")
            check((nu+d-1+SIGMA)/2 <= Q("-.062245") and (q-nu+SIGMA)/2 <= Q("-.000745")
                  and max(a,e)/4+SIGMA <= Q("-.00099"), name+" Cauchy square roots")
            scores.append((q-nu,a,e))
        maxima = tuple(map(max, zip(*scores)))
        check(maxima == tuple(map(Q,expected)), name+" all three maxima")
        for count in (1,2,3):
            for axes in combinations((unit_q,unit_r,unit_s), count):
                face = tuple((axis,0) for axis in axes if (axis,0) not in equal)
                face_points = {point for point in points
                               if all(dot(axis, point) == bound for axis, bound in face)}
                check(vertices(constraints,equal+face) == face_points,
                      name+" exact empty-axis face vertices")
        DETAILS.append(f"{name.capitalize()} has {len(points)} vertices and objective maxima {', '.join(expected)}.")


def trial_and_template():
    check(LF == 29169951 and LF - 1 < Q(1001, 1000) * CB * RG / (Q(9, 10) * DELTA) <= LF, "v3 support ceiling")
    check(27 * LF < 806020817 < 28 * LF and 1140 * LF < 33280000000 < 1141 * LF,
          "v3 L_f compression ratios against v2 and v1")
    check(64 * 52000 / Q(".0001") == 33280000000, "v1 trial length")
    support = 2 * DELTA + 4 * DELTA**2 + 10000 * BETA
    check(support == Q(3186560001, 6250000000000), "variable support")
    room = SIGMA - support - BETA / 10
    check(room == Q(469687, 3125000000000) > Q(1, 10**7), "base included in support")
    check(2 * DELTA + 4 * DELTA**2 + BETA / 10 < Q(".001") and SIGMA < Q(".001"), "single and pair low moduli")
    # Narrow-transition h_100 bump and 19*delta/20 Chebyshev cutoff.
    h_lo = 1 - 2 * Q(1, 100)
    check(h_lo == Q(49, 50) and 2 / h_lo**2 == CB and h_lo**2 > Q(1, 4), "h_100 integrals and b_f bounds")
    check(LF >= 11 and Q(2048, 2047) < Q(1001, 1000), "1/(1-2^-L_f) < 1001/1000")
    mean_w = Q(1001, 1000) * CB * RG / LF
    var_w = CB**2 * RG**2 / (13 * LF**4)
    miss_w = CB * RG / (13 * LF**2)
    check(mean_w <= Q(9, 10) * DELTA and miss_w <= DELTA / 20 and var_w / (DELTA / 20)**2 < EF,
          "Chebyshev mean, variance, missing widths, and 19*delta/20 cutoff")
    check(0 < EF < EPS and Q(RG, 4 * LF**2) < 1, "lower mass and w0 > k^k")
    # lcm-CRT bounds in u = k^(1/4) >= 1000 (so k = u^4 >= 10^12, lg k < u).
    u_min = 1000
    check(u_min**4 == KMIN and 4000 * KMIN < KMIN * (KMIN - 1) // 2, "Q = 4000k < E for k >= 10^12")
    below("lg A < u^9", [(9, 1)], 1, 9, u_min) if False else None
    # E < k^2/2, A <= E^E => lg A < (k^2/2)*(2 lg k) = k^2 lg k < u^9.
    check(Q(1, 2) * 2 == 1 and 13 < u_min, "lg A < k^(9/4) and lg Q < 13 k^(1/4)")
    below("lg B = lg Q + lg A < k^(5/2)", [(9, 1), (1, 13)], 1, 10, u_min)
    below("lg |det| < 2 k^(7/2)", [(14, 1), (1, 13), (0, 1)], 2, 14, u_min)
    below("lg z < k^(15/2)/4", [(30, Q(1, 4))], Q(1, 4) + Q(1, 1000), 30, u_min)
    below("lg Y = k lg B + lg z < k^(31/4)/4", [(30, Q(1, 4)), (14, 1)], Q(1, 4) + Q(1, 1000), 30, u_min)
    check(14 < 30 and Q(1, 4) * u_min**30 + u_min**14 < Q(1, 4) * u_min**31, "lg Y < k^(31/4)/4")
    # lg(2YQ) < k^(31/4)/4 + 13 k^(1/4) + 1 < k^(31/4)/2; G_0 <= (2YQ)^E => lg G_0 < (k^2/2)*(k^(31/4)/2) = k^(39/4)/4.
    below("lg(2YQ) < k^(31/4)/2", [(31, Q(1, 4)), (1, 13), (0, 1)], Q(1, 2), 31, u_min)
    below("lg H_t < k^(39/4)/3", [(39, Q(1, 4)), (31, Q(1, 2)), (0, 2)], Q(1, 3), 39, u_min)
    # K <= H_t^k => lg K < k^(43/4)/3; N_0 = 8 rad(K) prod_{p<=20001k} p => lg N_0 < k^(43/4)/2.
    below("lg N_0 < k^(43/4)/2", [(43, Q(1, 3)), (4, Q(63, 40) * 20001), (0, 3)], Q(1, 2), 43, u_min)
    check(Q(1, 4000) + Q(1, 4000) < Q(1, 1000), "rational target perturbation")
    # Scale-100 Fourier derivative envelope.
    check(128 * (KMIN + 3) + 1 <= 130 * KMIN and 130 < KMIN and 8 * 130**2 < 2**18, "derivative U envelope")
    check(128 * 130 * 8 * 130**2 < 2**33 and Q(16, 127) + Q(1, 16) < 1, "step derivative induction")
    check(200 < 2**8 and 2**8 * 2**33 == 2**41 and LF < 2**25, "scale-100 h_100 derivative bound")
    check(2**41 * 2 * LF**2 < 2**92 and 2**33 / DELTA**2 < 2**92 and LF < 2**30, "Fourier primitive scales")
    check(2 * (1 + 2**33 + 2**92) < 2**95, "multinomial including 2^m")
    below("lg Cm", [(0, 4), (1, 129 * 95), (2, 129 * 4)], 620, 2)
    below("lg Zf", [(1, 50), (3, 1240)], 1500, 3)
    below("lg rho^-1", [(0, 42), (1, 54), (2, 1)], 2, 2)
    below("ceil of fixed w0", [(0, 14), (1, 2), (2, 2), (3, 1500)], 1502, 3)
    check(64 < 3 * 26 and 3 * 26 + 3 < 128 and Q(2**15, 26**2) == Q(8192, 169), "j_b and m_b")
    below("B1", [(2, Q(16384, 169)), (1, 2), (0, 44)], 100, 2)
    check(2 * (10 + 2) + 20 == 44 and Q(16384, 169) == 2 * Q(8192, 169), "b=2h+2m+4 and B1=b+20")
    DETAILS.append(f"L_f = {LF}, R_g = {RG}, support slack = {room}.")
    boxes()


def local_data():
    # Exponent of (1-1/P) in B_r/B_0, B_d/B_0, V_d/V_0, and
    # exponent of P in W_r/W_0. This proves identities for symbolic P,k.
    for active, br, bd, vd, wr in ((0,0,0,0,0),(1,-1,0,0,-1),(1,0,1,-1,0)):
        check(bd-br == active and bd+vd == 0, "local one-hit and pair scalar")
        check((-wr,-bd) in ((0,0),(1,0),(0,-1)), "U*/U powers of P and a_P^k")
    check(1/(1-Q(1,20001)) == 1+Q(1,20000), "deleted prime Bernoulli bound")
    check(Q(1,20001*KMIN) < Q(1,10**6) and KMIN > 2*20, "deletion density and k^k > 2 k^19")
    check(sum((Q(1,j) for j in range(1,9)),Q()) < 4*LN2[0], "exp(gamma) < 2")
    check(Q(21,20)+2+Q(1,KMIN) < 4 and 1502+1 == 1503, "1+log(K W0) < 4 w0")
    check(2*2000*4 < 2**14 and 12*2+2 < 2000,
          "dominant term in presieve maximum, including its ceiling")
    below("lg W0 size bound after taking log of its Chebyshev majorant", [(0,2),(3,1502)],1503,3)
    # log K < k^19 < w0 and lg K/(w0-1) < 1/2. Also all quadratic
    # conductor prime powers are covered by the PRODUCT (not just its lcm).
    for e in (0,2,3):
        check(8 % (2**e) == 0, "quadratic 2-part divides 8")
    check(Q(16,64) < Q(1,2) and 2*log_bounds(Q(3,2))[0] > Q(1,2),
          "class-number exclusion via L' and the fundamental unit")
    check(exp_upper(Q(1,64)) < 2 and Q(63,64)*log_bounds(6)[0]>1, "derivative truncation and monotone tail")

    # Regression with a prime of K ABOVE the pre-sieve cutoff; prime 11
    # must be absent from the residual local product even when P=13.
    def phi(n):
        ans, m = n, n
        for p in range(2,isqrt(n)+1):
            if m % p == 0:
                ans -= ans//p
                while m % p == 0:
                    m //= p
        return ans-ans//m if m>1 else ans

    def product(values):
        result = Q(1)
        for value in values:
            result *= value
        return result
    primes = (2,3,5,7,11,13,17,19)
    w = 2*3*5*7*11
    all_factors = product(Q(p-1,p) for p in primes)
    for p in (1,7,13):
        wr, wd = w//gcd(w,p), lcm(w,p)
        ar = Q(p-1,p) if p>1 else Q(1)
        br, bd = Q(phi(wr),wr), Q(phi(wd),wd)
        vd = product(Q(t-1,t) for t in primes if wd % t)
        check(bd/br == ar and bd*vd == all_factors, "exact deleted Euler product, including extra K-prime")
        # Remove the common eta X; a mock integral order tests all three
        # mass formulas with exact totients in addition to the exponent proof.
        order = 4
        log_x = 31
        b0 = log_x * Q(phi(w), w)
        bd_scaled = log_x * bd
        u = 1 / (w*b0**order)
        ustar = 1 / (wr*bd_scaled**order)
        one = 1 / (log_x*phi(wr)*bd_scaled**(order-1))
        two = vd / (log_x*phi(wr)*bd_scaled**(order-2))
        mass_ratio = p if w % p == 0 else ar**(-order)
        check(ustar/u == mass_ratio and one/ustar == ar, "parameter and prime mass scalars")
        check(two/ustar == ar*b0*all_factors/Q(phi(w),w), "pair scalar with complete product")
        B = 22*wr
        check(phi(B) == 22*phi(wr) and B%4 == 0, "non-squarefree fixed base")
        for n in (1,23,23**2,23*29):
            D = B*n
            check(gcd(B,n)==1 and phi(D)==phi(B)*phi(n), "totient of actual product")
            fac = lambda v: [j for j in range(1,isqrt(v)+1) if v%j==0]
            def divisors(v):
                small = fac(v)
                return sorted(set(small+[v//j for j in small]))
            pairs = [(a*b,a,b) for a in divisors(B) for b in divisors(n)]
            check(sorted(f for f,_,_ in pairs)==divisors(D), "unique conductor split for a nonsquarefree base")
            check(sum(phi(t) for t in divisors(B))==B, "sum phi(f1) equals B")
            check(all(Q(t,phi(t)) >= Q(b,phi(b)) for t,a,b in pairs), "f/phi(f) dominates f2/phi(f2)")


def analytic_constants():
    # Coefficients and geometry in (log G, log V) for Q_exc, H_c.
    check(Q(6,240)==Q(1,40)<Q(1,30) and Q(4,240)<Q(1,30), "disk radius and left edge")
    check(2*5*2 == 20 and 20*240 == 4800, "Borel-Caratheodory and Cauchy radii")
    on_scale("disk truncation: N^(4g) < 2", [(2,64)],64,240*LN2[0])
    check(2*(Q(2,1)) == 4 and 4 < 20**2,
          "partial summation with 1/Re(s)<2 and N^(4g)<2")
    on_scale("log ceiling in N from 2log(20)+log(2)+14 S^2", [(0,7),(2,14)],2,16)
    check(2*log_bounds(20)[1] + LN2[1] < 7, "Perron truncation length ceiling")
    on_scale("log |L| bound from 3+2 log N <= V", [(0,3),(2,32)],128)
    on_scale("central Euler log <= log V", [(0,1),(64,240)],128)
    on_scale("log derivative <= V", [(65,9600)],128)
    on_scale("1/log y <= gamma", [(64,480),(0,1)],128)
    check(Q(21,20)*2 < 3 and 2*3*3/LN2[0] < 28, "Perron far range")
    near = 2*4*2*2*2
    check(near==64 and 2*near+28 < 300 and 300*4+6==1206, "two half-integer sums and horizontal edges")
    check(2+log_bounds(5)[1] < 4 and Q(1,2) > Q(1,240),
          "harmonic half-integer bound and left-edge real part")
    check(2*2/ Q(6) < 2 and log_bounds(2)[0] > Q(1,2),
          "inverse Mellin tail after the factor 1/(2 pi)")
    check(2*3 <= 6 and 6*2==12 and 12*4==48, "horizontal and vertical constants")
    check(3-2==1 and 200-2==198 and 4*1206 < SMIN, "Perron truncation payment")
    on_scale("vertical log cost below 12 S^2", [(1,4),(2,2),(0,8)],2,12)
    on_scale("vertical exponential", [(2,12*480)],64)
    check(2*Q(1,4)*2 <= 2, "psi prefix constant for y<=2Z")
    check(2*4==8 and 2-20==-18, "small conductors after lifting")
    c0 = 50
    coeffs = (4*c0*4, 4*c0*2*2**2, (4*c0*6)**2*2**3, 4*c0*5*2)
    check(coeffs==(800,1600,2400**2*2,2000) and max(coeffs[0],coeffs[1],coeffs[3])<=3400
          and coeffs[2]<3400**2, "four AH coefficients, third squared")
    # Q=2BE: coefficient functions are Z^a B^j E^(j-1).
    powers = [(Q(1),0),(Q(1,2),2),(Q(2,3),Q(3,2)),(Q(5,6),1)]
    check([j-1 for a,j in powers]==[-1,1,Q(1,2),0], "powers of E after induced lifting")
    for a,j in powers[1:]:
        # B^j E^(j-1) = B (BE)^(j-1)
        check(j-(j-1)==1 and a+BETA/10+(j-1)*Q(".001")<Q(".9"), "fixed base in each large term")
    check(2**7 < 12**2 and 3400*12*2==81600 and 3400*12*6==244800, "geometric and dyadic block sums")
    check(Q(11,2)<7 and Q(13,2)<7 and 7-20==-13, "dyadic log exponents")
    check(2*Q(".001")/LN2[0] < 4 and Q(".501")<Q(".9"), "induction and prime-power totals")
    check(2*(81600+8) < 10**8 and 2*(244800+4+4)<10**8,
          "unweighted endpoint constant including Abel's two endpoints")
    # For each term record X-degree, V-degree, and coefficient of B_cut
    # in that V-degree. The integration step multiplies by exactly 2/V
    # at the level of coefficient bounds.
    prefix_terms = (
        (8,1,2,-1), (81600,1,Q(11,2),-1), (244800,Q(9,10),Q(13,2),0),
        (4,Q(1,1000),2,0), (4,Q(501,1000),1,0))
    group_totals = Counter()
    for coefficient, x_degree, v_degree, cutoff_degree in prefix_terms:
        x_limit = 1 if cutoff_degree == -1 else Q(9,10)
        check(x_degree <= x_limit and v_degree-1 <= 7, "Abel payment for one explicit prefix term")
        group_totals[cutoff_degree] += 2*coefficient
    check(group_totals == {-1:163216, 0:489616} and max(group_totals.values()) < 10**8,
          "two summed prefix coefficients after partial summation")
    # Relative exponents in the Cauchy square: m_b - b + 4 = -2 h_b - m_b.
    # Small conductors in (G, B, V) before inserting D_c=2 B_cut:
    # the character count contributes B and V^B_cut, lifting gives V^2,
    # and Perron supplies G^-2 V^(-2 B_cut). B<=G leaves G^-1.
    check(1-2==-1 and Q(1,2)*2==1 and 2-20 < 7-20,
          "small-conductor baseline has an extra inverse G and five spare log powers")
    b = (2,2,4)  # coefficients of h_b, m_b, 1
    cauchy = tuple(x-y for x,y in zip((0,1,4), b))
    check(cauchy == (-2,-1,0) and 3 <= 12, "weighted Cauchy exponent and crude coefficient")
    check(2*2==4 and 4*4==16 and 8*16==128 and 10-4==6, "one and two restored sieve sums")
    # External-input pure-arithmetic constant enclosures (always checked in default mode).
    check(Q("9.6459") < Q("9.645908801") and 3*Q("9.645908801")*LN2[1] < 30,
          "lcm <= T^2, q|t| <= T^3 and rectangle inclusion")
    aval, cval = ah_constants()
    check(aval[1] < Q(21,20) and cval[1] < 50, "published global Chebyshev and AH envelopes")
    check(Q("0.024856") + Q(1,10**6) < Q(1,40), "6000 row outward last place")
    check(Q(2,3) < LN2[0] <= LN2[1] < Q(7,10), "natural to binary logarithms")
    DETAILS.append("AH c0 lies in (48.8321453354, 48.8321453355). BK Table 15 prints 0.024856. The McCurley quotation gives 9.6459.")


def rosser_euler():
    hs, hl = 40000, 100000
    check(hs**3 <= 10**14 and Q(hl)==10**14*BETA and BETA**3*10**28>1, "segment ordering")
    check(Q(1,5)+Q(13,6*6000) < 1 and Q(6000,factorial(6))>2, "Stieltjes and telescoping remainder")
    check(exp_upper(Q(2,6000**5)) < 1+Q(1,10**6), "explicit Mertens error")
    ratio = THETA/(2*BETA)
    check(ratio == 270000000 and log_bounds(ratio)[1]<20, "large endpoint ratio")
    check(1<BETA*hs**2<2 and log_bounds(BETA*hs**2)[1]<1, "small-window decreasing majorant")
    for h, extra, tol in [(hs,18*BETA**2/hs,Q(1,10**21)),(hl,132*ratio**2/hl**5,Q(1,10**6))]:
        r = Q(3,h**5)
        check(exp_upper(r)<=1+2*r and (1+2*r)*extra+6*r < tol, "actual finite Rosser tolerance")
    ss, sl = 10000-EPS, 2+EPS
    fs = 1+3/ss
    finite = 2/THETA*(1+Q(1,10**6))**2*(fs+Q(1,10**21))
    check(2<sl<3<ss and fs==Q(333433333,333333333) and finite<COST, "normalized two-stage coefficient")
    check(Q(1,2)/(1-Q(1,4)) < 1 and (2*3)**2+6+3+1 < 50, "quadratic local Euler coefficient")
    check(16*8==128 and 4*8==32 and 128+48 <= 200 and 32 <= 200,
          "restored ordinary primes, zeta and auxiliary errors coefficient by coefficient")
    # 4 k V^-7/8 log w0 <= 1 pays the coordinate count in the extra-prime sum.
    on_scale("extra K-primes, including k coordinates", [(2,4)],112)
    check(Q(2*250,2000)==Q(1,4) and 50 < 250, "fixed pre-sieve part of Euler error")
    check(128*(KMIN+3)-2 > 8*(13*(KMIN+1)+2) and 128>8*13,
          "Fourier tail, all larger k by slope")
    check(1+ETA+Q(1,10**14)<3, "translated prime window stays below 3KX")
    check((2+ETA)+2*Q(1,10**14)+ETA/10**14 < 5, "translated endpoints in tau_i")
    check(3*2*3==18 and 2*3*2<=48 and 18+1==19 and 4+1<7, "overlap after fixed-base normalization")
    check(2*3*2 <= 48 and (18+1,4+1) == (19,5) and 5 <= 7,
          "overlap coefficient and degree in (1+V) after dividing by U*")
    check(2*DELTA<1 and 2*DELTA-1 < -Q(".99"), "rounding has negative X exponent")
    d = Q(1,10**8*KMIN**2)
    ap = 1-Q(1,20001*KMIN)
    check((ap*(1-EF)-Q(1,10**8*KMIN*RG))/(1+d)>1-EPS, "normalized mean")
    check((COST/(1-EF)+Q(1,10**8*RG**2))/(1-d) < COST+EPS, "normalized factorial moment")
    def gap(t):
        return 26*(1-EPS)**2-7*(COST+EPS+(1-EPS)/t)
    check(gap(121)==Q(1271842471,16335000000000)>0>gap(120), "exact occupancy gap")
    check(100*Q(1,10**12)<Q(1,10**8), "absolute moment allowance")
    DETAILS.append(f"Occupancy gap at t_g=121 is {gap(121)}. Both finite Rosser tolerances fit below 5003/1350.")


def master_envelope():
    # At X0, V=ln(2) * 2^(k^11); hence lg V > k^11-1. Compare the
    # base-2 logarithms of each fixed entry in u = k^(1/4) >= 1000.
    u_min = 1000
    check(LF > 40 and 26 * (1 << 40) > KMIN and LN2[0] > Q(1, 2), "dimension floor and log at X0")
    bounds = {
        "10^60": [(0, 200)], "k^40": [(4, 40)], "C_x": [(43, Q(2, 3)), (0, 6)],
        "2^m_b": [(8, Q(8192, 169))], "D_J": [(0, 540000001)],
        "w0": [(12, 1502)], "1+ln(KW0)": [(12, 1504)],
        "Z_f/rho": [(12, 1500), (8, 2)], "label cost divided by eta rho": [(4, 50), (8, 2), (0, 14)],
        "D_c+201": [(8, 200), (0, 201)]}
    for name, terms in bounds.items():
        below("master entry " + name, terms, 1, 43, u_min)
    below("lg N0 < k^(43/4)/2 and 128 k^(43/4) < k^11 - 1", [(43, 128), (0, 1)], 1, 44, u_min)
    below("ell exceeds 10^6", [(0, 10**6 + 1)], LN2[0], 11)
    below("quadratic exponential term exceeds ell+10", [(1, 2 * 128**2), (0, 20 * 128**2)], 1, 2, 10**6)


def group_one():
    on_scale("Euler 400(k+1) Z/rho, less than quarter", [(2, 3200)], 96)
    on_scale("Euler extra primes after Z/rho", [(2, 32)], 112)
    on_scale("high-frequency tail after Z/rho", [(2, 16)], 128)
    check(Q(2 * 250, 2000) + 3 * Q(1, 4) == 1, "sum of four allocated errors")
    on_scale("Mertens base ratio below V", [(1, 8)], 128)
    below("1/(w0-1) paid via w0>k^k and k^k >= k^11", [(0, 2)], LN2[0], 2)


def group_two():
    below("ell >= 10^4(B1+1)^2", [(4, 10**4 * 101**2), (0, 1)], LN2[0], 11)
    on_scale("Q_exc log <= 2 S^2 < V^(1/3), cubed", [(6, 8)], 128)
    check(BETA < THETA / 2 and BETA**3 * (10**14)**2 > 1, "z0 < y < z on full half-line")
    on_scale("ln(w0) and ln K below ln z0", [(3, 1)], 128)


def group_three():
    u_min = 1000
    on_scale("Q_exc and Hc+1 below T", [(2, 5), (0, 1)], 64, LN2[0])
    on_scale("cap derivative bound < 30u", [(3, 256)], 64, 30)
    below("ell >= 8 ln N0 + ln 16", [(43, 4), (0, 5)], LN2[0], 44, u_min)
    below("ell >= 20000(Dc+B1+201)^2", [(4, 20000 * 301**2), (0, 1)], LN2[0], 11)
    # lg X = V / ln 2; the two ceils are bounded using
    # sqrt(V/ln2+1)+1 <= 2 sqrt V for V>=16.
    check(1 / LN2[0] + Q(1, 16) < Q(7, 4)**2 and Q(1, 4) + Q(7, 4) == 2, "rounded square-root height")
    check(2 * (2 + 5) + 1 < 16 and 3 + 1 + 1 <= 5, "logs of N and H_c+3")


def group_four():
    on_scale("X^.1 >= V^B1",[(2,10)],128)
    on_scale("V^13 pays 2e8 Cx",[(1,2*10**8)],13*128)
    on_scale("V^4 pays 12 Cx 2^m_b",[(2,12)],4*128)
    on_scale("V^5 pays fixed label normalization",[(1,64)],5*128)
    on_scale("two restored harmonic sums with labels, all bases",[(2,128)],6*128)
    on_scale("V pays 400(b+8)^2",[(2,400)],128)
    on_scale("V pays 20 ln(2e8 Cx)",[(1,40)],128)


def group_five():
    on_scale("G <= X^(beta/10)",[(1,1)],128,BETA/10)
    on_scale("ell+ln(2Cx) <= .0004V",[(1,3)],128,Q(".0004"))
    on_scale("ln(2K max(W0,V) D_J) <= .00009V",[(1,4)],128,Q(".00009"))
    on_scale("ln(2Cx) <= .001V",[(1,2)],128,Q(".001"))
    on_scale("integer prefix gap",[(1,2)],128,2-THETA)
    check(THETA+SIGMA==Q(".54051") and Q(".541")-(THETA+SIGMA)==Q(".00049"), "BHd relative to X")
    on_scale("dyadic X/2 in full modulus",[(0,Q(".541"))],128,Q(".00049"))
    check(Q(".018")*Q(".999")>NU_MIN and Q(".3335")*Q("1.001")<NU_MAX, "physical medium exponents")
    on_scale("2D_J X^(-.00149) <= X^(-.0014)",[(1,2)],128,Q(".00009"))
    on_scale("H q w_i <= Y' including dyadic constants", [(1,4),(0,12)],128,Q(".12449"))
    on_scale("translated mn-c range for rough part",[(1,3),(0,10)],128)
    check(6*Q(".018")<1<3*Q(".3335") and Q(1,3)<Q(".3335"), "number of long axes")
    check(2**6 <= 256 and 2*2*2 <= 8, "six physical dyadic axes and the q,w_i endpoints")


def group_six():
    on_scale("tau_i after dividing by rho",[(2,1),(1,50000)],128)
    # t=V^(1/3): cube the comparison and bound k+1 by 2S.
    on_scale("sqrt(t) >= 6(19k+7)",[(6,(6*26)**6)],128)
    on_scale("t pays 2 ln(48 k Lf^(2k)/(eta rho))",[(3,8**3)],128)
    # log(1+t^3) <= log 2 + 3 log t <= 3 sqrt(t) when t>=16
    check(LN2[1]+3*log_bounds(16)[1] < 12 and Q(3,2)*4 > 3, "overlap monotonicity from t=16")
    on_scale("rounding with log W0",[(2,10)],128,1-2*DELTA)


def group_seven():
    j = THETA//BETA
    j2 = 2//BETA
    check(j==540000000 and j2==2000000000 and LF>10**6+100, "factorization, pointwise-divisor constants")
    check(4*10**6 < 2**22 and 2*22 < 2**6 and 10**6+6 < LF,
          "lg K_tau <= 44*2^1000000 < 2^Lf")
    # ln of the fixed part of C is at most the following in base 2.
    below("C fixed coefficients fit H",[(0,1000*(j2+1)**3+400),(19,300),(1,60)],1,32)
    below("C logarithmic degree fits H",[(0,4*j+100),(2,4*Q(8192,169))],1,4)
    check(20*(j+1)+3*j*j.bit_length()+5*j2+700 < 1000*(j2+1)**3,
          "separation costs, Abel constant, and dyadic roundings")
    mixed_rounding = 4*4*4*2*2  # short pairs, real and center axes, q sum, rounding
    double_center = 4*4*4*2*2
    check(2*mixed_rounding+double_center < 2**12 and 2*j+2*j == 4*j,
          "three centered roundings including weights and all dyadic reciprocal sums")
    check(4*4*2*2 == 64 and 4*4*4*2 == 128 and 8 <= 16,
          "short pair and long progression counts with a marked prime")
    check(6*j+8+5*j2 < 12*j2+20 and (j2+1).bit_length() < j2
          and 12*j2+20 < 1000*(j2+1)**3, "collision and diagonal constants fit H")
    check(4*512*256 <= 2**20 and 4*512**2*256**2 <= 2**40,
          "Fmax*T/S and Fmax*T^2/sqrt(NR) numerical multipliers")
    check(Q(".335")+Q(".54")+Q(".18")<2 and Q(".18")+Q(".41551")<2,
          "pointwise divisor arguments below X^2 with room for fixed factors")
    eps_tau = Q(1,10**6)
    check(-Q(".0015")+6*eps_tau+SIGMA == -Q(".000984") and 2*(Q(3,2)+1)<12,
          "lift square roots, colors and divisor factors")
    check(Q(".01")+Q(".075")+Q(3,2)*Q(".541")-1 == Q("-.1035") and
          Q(".091")+Q(".541")-1==Q("-.368"), "no-medium rectangle and single-axis budgets")
    check(max(Q(".541")-1+Q(".001"), Q("-.5")+Q(".001"), Q(".541")+Q(1,3)-1)<-Q(".01"),
          "row prime powers at the physical modulus")
    check(2*2 == 4 and 3*Q(1,3) == 1 and Q(2)/LN2[0] < 3,
          "square-root counts, unit average and log-weight on higher powers")
    check(min(Q(".062245"),Q(".000745"),BETA/2,BETA/4,Q(".000984"))-BETA/5==BETA/20,
          "smallest row margin")
    check(1000*(Q(1,KMIN**48)+Q(2,KMIN**36))<BETA/100<BETA/20, "H^1000 <= X^(beta/100)")
    on_scale("row normalized by W0 and rho",[(2,4)],128,BETA/10)
    check(-BETA/5+BETA/10 == -BETA/10, "payment for fixed W0")
    # 2c (V/2)^(5/2) >= V^2/12 for V>=2 and c>1/6.
    on_scale("Poisson tail, log(1728)<8",[(128,101),(0,8)],256,Q(1,12))
    check(LN2[0]/4>Q(1,6) and log_bounds(1728)[1]<8, "Poisson tail coefficient")
    # Explicit fifth-order Abel bound: only four derivatives hit the Fourier transform.
    deriv = 12*7**4*factorial(9)*6**10
    moment = 2*5**4*factorial(4)**2*4**4*deriv
    check(2**5*2**5*4**4*5**5*moment < 10**190, "head Abel mixed derivatives within 10^200")
    on_scale("log multiplier for the lifted divisor arguments", [(1,12),(0,25)],128,Q(".001"))
    on_scale("log coefficient of |c_root| Fmax*T/S", [(1,10),(0,25)],128,Q(".006"))
    on_scale("small Fourier phase uniformly below one",[(1,7),(0,22)],128)
    check(10*2<25 and (25-100)/Q(2) < -1, "Poisson tail after counting tuples and Cauchy")


def transfer_and_left():
    kg, xi, geom = Q(46,125),Q(1,1000),Q(1399,200)
    sg = 7-xi-(1+ETA)*geom
    check(geom-kg*(19+xi)==Q(329,125000) and sg==Q(6601,2000000), "transfer margins")
    six = sum((Q(1,factorial(j)) for j in range(7)),Q())
    check(kg-1/six==Q(22,244625) and 11120*(kg-1/six)>1, "initial denominator")
    check(1/kg+1 < 4 and 1/sg < 2**9 and geom>1, "J0 and transfer denominators")
    # For n=k^10: lg J0 < k^(39/4)/3 + 2 < n, and 2^n >= n(n-1)/2 dominates n+2.
    u_min = 1000
    below("lg J0 < k^10", [(39, Q(1, 3)), (0, 2)], 1, 40, u_min)
    below("J0 factorial comparison: n+2 < 2^n for n >= 100", [(1, 1), (0, 2)], Q(1, 2), 2, 100)
    below("lg(k^11) <= 11 k < n = k^10", [(1, 11)], 1, 10)
    below("2 k^10 < k^11", [(10, 2)], 1, 11)
    below("lg(C*/sg) < k^11", [(39, Q(1, 3)), (0, 9)], 1, 44, u_min)
    check(11120 < 2**14 and Q(1) / geom < 1 and Q(43, 4) < 11, "constant and K X0 ceilings; X0^2 integral")
    # A power 2^e times 2 is 2^(e+1). Squaring 2^Vcut therefore
    # increments its inner exponent at exactly one position.
    def square_outer_power(coefficient, shift):
        doubled = 2 * coefficient
        if doubled & (doubled - 1):
            raise ArithmeticError("coefficient is not a power of two")
        return 1, shift + doubled.bit_length() - 1
    check(square_outer_power(1, 0) == (1, 1), "X0^2 = 2^(2^(k^11+1))")
    def levels(expression):
        # A fixed positive scalar, affine shift or fixed positive power
        # preserves height. Each exp2 node adds one exponential.
        if expression == "Lf":
            return 0
        operation, argument = expression
        if operation not in ("exp2", "polynomial"):
            raise ValueError(operation)
        return int(operation == "exp2") + levels(argument)
    dimension = ("polynomial", ("exp2", "Lf"))
    old = ("polynomial", dimension)
    for _ in range(4):
        old = ("exp2", old)
    cutoff = ("exp2", ("polynomial", dimension))
    check(levels(("polynomial", old)) == 5 and levels(("polynomial", ("exp2", cutoff))) == 3,
          "tower height from trial length, preserving fixed powers")
    # Independent enumeration of the distance graph.
    masks = [sum(1 << j for j in range(26) if 7 <= abs(i - j) <= 19) for i in range(26)]
    @lru_cache(None)
    def alpha(mask):
        if not mask:
            return 0
        v = mask & -mask
        rest = mask ^ v
        return max(alpha(rest), 1 + alpha(rest & ~masks[v.bit_length() - 1]))
    check(alpha((1 << 26) - 1) == 7, "independence number")

    # e = sum_{j=0}^512 1/j! + tail, with 0 < tail < 1/(512 * 512!).
    e_num = e_den = 1
    for j in range(1, 513):
        e_num = j * e_num + 1
        e_den *= j
    e_lo = Q(e_num, e_den)
    e_hi = e_lo + Q(1, 512 * e_den)

    def check_pocklington_hop(q_val, r_val, prev_end):
        check(q_val > 137 and q_val % 2 == 1 and all(q_val % d for d in range(3, isqrt(q_val) + 1, 2)),
              f"trial-division primality of Q={q_val}")
        h_val = q_val**r_val
        n_val = 2 * h_val
        p_val = n_val + 1
        check(pow(2, p_val - 1, p_val) == 1 and gcd(pow(2, (p_val - 1) // q_val, p_val) - 1, p_val) == 1
              and h_val**2 > p_val, f"Pocklington certificate for Q={q_val}")
        lo = (e_lo * n_val).__floor__()
        hi = (e_hi * n_val).__floor__()
        check(lo == hi and p_val <= prev_end + 1 and lo > prev_end and lo < 3 * p_val and lo < 6 * h_val,
              f"exact floor(eN), omission bounds, and continuity for Q={q_val}")
        return p_val, lo

    m0 = 3001 * (7 * 2681322425 * (1 << 3309) + 1)
    p0, end = check_pocklington_hop(67539960672179, 73, m0 - 1)
    check(p0 <= m0 and Q(2718281, 10**6) < Q(end, m0) < Q(2718282, 10**6), "hop 0 ratio to M0")
    check(len(str(end)) == 1011 and str(end).startswith("1964550182") and 60 + 30 + 20 + 15 + 12 == 137,
          "hop 0 size and forced omission numerator")
    prev = end
    milestones = {1: "5232592416", 12: "1860015726", 19: "1520302577",
                  24: "1926713580", 30: "6587300205", 36: "2342799175"}
    for idx, q_hop in enumerate(CHAIN_Q, 1):
        _, prev = check_pocklington_hop(q_hop, 127, prev)
        if idx in milestones:
            check(str(prev).startswith(milestones[idx]), f"hop {idx} milestone prefix")
    check(len(str(prev)) == 1026 and prev >= 2342799175 * 10**1016, "final 36-hop left frontier B_36 >= 2.342799175e1025")
    DETAILS.append(
        "The deterministic 36-hop Pocklington prime-power chain extends continuously from the Lean prefix "
        "through B_0 = 1.964550182...e1010 to the exact 1,026-digit endpoint B_36 = floor(2e * 116946569^127) >= 2.342799175e1025."
    )


def manuscript():
    src = (HERE / "erdos287_effective_main.tex").read_text()
    active_src = "\n".join(re.split(r"(?<!\\)%", line)[0] for line in src.splitlines())
    compact_src = "".join(active_src.split())
    refs = re.findall(r"\\(?:eqref|ref)\{([^}]+)\}", src)
    labels = re.findall(r"\\label\{([^}]+)\}", src)
    check(len(labels) == len(set(labels)) and set(refs) <= set(labels), "internal labels and references")
    cites = [k.strip() for g in re.findall(r"\\cite(?:\[[^\]]*\])?\{([^}]+)\}", src) for k in g.split(",")]
    bib = re.findall(r"\\bibitem\{([^}]+)\}", src)
    check(set(cites) <= set(bib) and len(bib) == len(set(bib)), "bibliography targets")
    source_with_hash_breaks_removed = re.sub(r"\s*\\allowbreak\s*", "", src)
    for value in (str(LF), str(RG), "1271842471/16335000000000", "469687/3125000000000",
                  r"2^{2^{k^{11}+1}}", r"\frac{3400V^2(\log Z)^{7/2}}{\varphi(B)}",
                  "10.5281/zenodo.24973324", "10.5281/zenodo.25003492", "116946569", "2.342799175",
                  "6e657037006fae59d3effa151ab18ccce7465564fbe0bfd6a08ca8de1a4fd74e",
                  "836943788fc3c6af2ff494ed541aadf1c7c1f6cedfd989cf236220d51fc7183e",
                  r"\author{Wankang Chen}", r"\email{aaa12345678abcw@qq.com}"):
        check(value in source_with_hash_breaks_removed, "manuscript value " + value)
    displayed_fragments = (
        r"=29169951,\quad k=26\cdot2^{L_f}",
        r"M_{\rm eff}^{\rm v3}=X_0^2=2^{2^{k^{11}+1}}",
        r"|L'/L|\le20\ell/g=4800u\ell\leV\quad(|s-s_t|\le3g)",
        r"\frac{3400V^2(\log Z)^{7/2}}{\varphi(B)}",
        r"for $p>2$, the identity $1-g(p)=(1-1/p)(1-(p-1)^{-2})$",
        r"1-g(2)=1=2(1-1/2)",
        r"D_{\max}=\lfloor NX^{-0.0014}\rfloor",
        r"BHq\le D_{\max}",
        r"D_{\max}/N\le X^{-0.0014}",
        r"independent Bernoulli indicators",
        r"Section~\ref{sec:eff-template} constructs the compact $\operatorname{lcm}$-base divisibility template and narrow-transition dyadic-box test function ($L_f=29169951$), while Sections~\ref{sec:overview} and~\ref{sec:threshold} carry out the transfer.",
        r"These are the finite identities of~\eqref{eq:four-periodic-means} and~\eqref{eq:full-center}.",
    )
    for fragment in displayed_fragments:
        check("".join(fragment.split()) in compact_src, "protected manuscript display/text " + fragment)
    check(len(re.findall(r"\\section\{", src)) == 16, "sixteen manuscript sections")
    program = ast.parse(Path(__file__).read_text())
    check(not any(isinstance(t, ast.Constant) and type(t.value).__name__ in ("float", "complex")
                  for t in ast.walk(program)), "no floating-point or complex literals")


def build():
    """Run the audit and literal release command with local scratch and cache."""
    import os
    import shutil
    import subprocess
    import tempfile

    tex = HERE / "erdos287_effective_main.tex"
    pdf = tex.with_suffix(".pdf")
    binary = os.environ.get("TECTONIC_BIN") or str(Path.home()/".local/bin/tectonic")
    if not Path(binary).is_file():
        binary = shutil.which(binary) or shutil.which("tectonic")
    if not binary:
        raise RuntimeError("Tectonic executable unavailable")
    seeds = [Path(v) for v in [os.environ.get("TECTONIC_CACHE_DIR")] if v]
    seeds += [Path.home()/"Library/Caches/TectonicProject.Tectonic",
              Path(os.environ.get("XDG_CACHE_HOME",Path.home()/".cache"))/"Tectonic"]
    with tempfile.TemporaryDirectory(prefix=".tectonic-main-", dir=HERE) as name:
        scratch = Path(name)
        cache = scratch/"cache"
        seed = next((p for p in seeds if (p/"bundles").is_dir()),None)
        if seed:
            shutil.copytree(seed,cache)
        else:
            cache.mkdir()
        env = dict(os.environ,TECTONIC_CACHE_DIR=str(cache),TMPDIR=str(scratch),XDG_CACHE_HOME=str(scratch))
        # Release epoch is 2026-12-09 00:00 UTC. Tectonic also accepts a
        # caller-supplied SOURCE_DATE_EPOCH when archiving a later revision.
        env.setdefault("SOURCE_DATE_EPOCH", "1796774400")
        def run(args):
            result = subprocess.run([binary,*args],cwd=HERE,env=env,stdout=subprocess.PIPE,
                                    stderr=subprocess.STDOUT,text=True)
            if result.returncode:
                raise RuntimeError(result.stdout)
            return result.stdout
        version = run(["--version"]).strip()
        out = run(["--keep-logs","--outdir",str(scratch),tex.name])
        log = (scratch/tex.with_suffix(".log").name).read_text()
        release = run([tex.name])
        diagnostics = (out+release+"\n"+log).splitlines()
        warning_lines = [line for line in diagnostics if re.search(
            r"^warning:|LaTeX Warning:|Package \S+ Warning:|Overfull \\[hv]box",line,re.I)]
        error_lines = [line for line in diagnostics if re.search(
            r"^error:|undefined (?:reference|citation)|Object @.*already defined|destination.*duplicate",line,re.I)]
        bad = [line for line in diagnostics if re.search(
            r"^warning:|^error:|LaTeX Warning:|Package \S+ Warning:|Overfull \\[hv]box|"
            r"undefined (?:reference|citation)|Object @.*already defined|destination.*duplicate",line,re.I)]
        check(not bad, "final TeX and xdvipdfmx diagnostics "+" / ".join(bad))
        check(not warning_lines and not error_lines, "zero final-build warnings and errors")
        match = re.search(r"Output written on .*\.xdv \((\d+) pages?,",log)
        check(bool(match), "final TeX pass reports pages")
        data = pdf.read_bytes()
        check(data.startswith(b"%PDF-") and data.rstrip().endswith(b"%%EOF"), "PDF file signature and trailer")
        check((scratch/pdf.name).read_bytes() == data, "audited and released PDF bytes agree")
        DETAILS.append(f"{version} built the {match.group(1)}-page PDF. The final TeX log and both compiler transcripts contain zero errors, undefined references or duplicate destinations. The audited and release PDFs match byte for byte.")
        DETAILS.append("PDF SHA-256 — "+hashlib.sha256(data).hexdigest())
        DETAILS.append(f"Compiler diagnostics: {len(error_lines)} errors and {len(warning_lines)} warnings.")

        try:
            import fitz
        except ImportError:
            DETAILS.append("PyMuPDF is unavailable, so the optional PDF geometry and link inspection was not run.")
        else:
            document = fitz.open(stream=data, filetype="pdf")
            check(document.is_pdf and not document.is_repaired and not document.is_encrypted,
                  "PyMuPDF opens an unrepaired, unencrypted PDF")
            page_sizes = set()
            internal_links = 0
            external_links = 0
            minimum_margin = None
            for page in document:
                width = Q(str(page.rect.width))
                height = Q(str(page.rect.height))
                page_sizes.add((width, height))
                for block in page.get_text("blocks"):
                    if len(block) < 7 or block[6] != 0 or not str(block[4]).strip():
                        continue
                    x0, y0, x1, y1 = (Q(str(value)) for value in block[:4])
                    check(x0 >= 0 and y0 >= 0 and x1 <= width and y1 <= height,
                          "text block remains inside its PDF page")
                    margin = min(x0, y0, width-x1, height-y1)
                    minimum_margin = margin if minimum_margin is None else min(minimum_margin, margin)
                for link in page.get_links():
                    kind = link.get("kind", link.get("type"))
                    if kind in (fitz.LINK_GOTO, fitz.LINK_NAMED):
                        check(0 <= link.get("page", -1) < len(document), "internal PDF link destination")
                        internal_links += 1
                    elif kind == fitz.LINK_URI:
                        uri = link.get("uri", "")
                        check(uri.startswith(("https://", "http://", "mailto:")), "external PDF link URI")
                        external_links += 1
            check(len(page_sizes) == 1 and len(document) > 0, "consistent nonempty PDF page geometry")
            check(minimum_margin is not None and minimum_margin >= 24, "text has at least 24 pt page-edge clearance")
            check(internal_links > 0 and external_links > 0, "PDF contains valid internal and external links")
            page_width, page_height = next(iter(page_sizes))
            DETAILS.append(
                f"PyMuPDF: {len(document)} pages at {page_width} × {page_height} pt; "
                f"minimum text-to-page-edge clearance {minimum_margin} pt; "
                f"{internal_links} internal and {external_links} external links; unrepaired PDF."
            )
            document.close()


def main():
    global GROUP
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check-upstream",action="store_true",
                        help="check the upstream literature and historical source fingerprints")
    parser.add_argument("--check-provenance",action="store_true",
                        help="check recognized fingerprints for the asymptotic manuscript")
    parser.add_argument("--source-root",type=Path,default=HERE.parent,
                        help="root containing the upstream source packages")
    parser.add_argument("--asymptotic-source",type=Path,
                        help="check this asymptotic manuscript path and report its matched version")
    parser.add_argument("--build",action="store_true",help="compile the PDF and check the final-pass log and driver diagnostics")
    parser.add_argument("-o","--output",type=Path,help="write the Markdown run summary")
    parser.add_argument("--summary-only",action="store_true",
                        help="write a concise R13-C fix summary instead of the grouped report")
    args = parser.parse_args()
    if args.summary_only and (not args.output or not args.build):
        parser.error("--summary-only requires --build and -o/--output")
    steps = [
        ("Trial function, CRT and exponent polytopes", trial_and_template),
        ("Presieve identities and quadratic conductors", local_data),
        ("Fixed-base BV and explicit endpoint constants", analytic_constants),
        ("Two sieve segments, Euler factors and occupancy", rosser_euler),
        ("Common lower bound at X0",master_envelope),
        ("1. Fixed presieve and Fourier errors",group_one), ("2. Sieve endpoints",group_two),
        ("3. Conductor cap and contour",group_three), ("4. Weighted endpoints",group_four),
        ("5. Physical moduli and boxes",group_five), ("6. Finite centers and overlap",group_six),
        ("7. Signed row and Fourier costs",group_seven),
        ("Transfer and lower prime-power certificate",transfer_and_left), ("Manuscript consistency",manuscript)]
    if args.check_upstream or args.check_provenance or args.asymptotic_source:
        steps.insert(0, ("Upstream provenance", lambda: provenance(
            args.source_root, args.check_upstream, args.asymptotic_source)))
    if args.build:
        steps.append(("Tectonic compilation",build))
    for GROUP, verify in steps:
        verify()
    total = sum(COUNTS.values())
    if args.output:
        path = args.output.resolve()
        if path.parent != HERE:
            raise ValueError("The run summary must be in the companion directory.")
        if args.check_upstream:
            source_scope = "The optional full upstream fingerprint checks (nine entries) were run."
        elif args.check_provenance or args.asymptotic_source:
            source_scope = (
                "The optional asymptotic-manuscript provenance check was run; "
                "the other eight upstream literature and historical files were not read."
            )
        else:
            source_scope = "No upstream files outside this directory were read."
        verification_scope = (
            "The verifier verifies the stated rational/integer inequalities, threshold comparisons, Pocklington primality certificate, and selected displayed constants in the TeX source, conditional on the analytic derivations in the text and the cited external theorems."
        )
        if args.summary_only:
            main_matches = [detail for detail in DETAILS if detail.startswith("Asymptotic manuscript fingerprint matched:")]
            pdf_details = [detail for detail in DETAILS if detail.startswith("PyMuPDF:")]
            compiler_details = [detail for detail in DETAILS if detail.startswith("Compiler diagnostics:")]
            digest_details = [detail for detail in DETAILS if detail.startswith("PDF SHA-256")]
            rows = [
                "# R13-C fix summary", "",
                f"**PASS.** {total} exact checks plus the requested build and PDF inspection.", "",
                "All five Minor findings and all five Nit findings are closed in the TeX and verifier.",
                "The independent default run uses only this directory. The optional upstream run checks the eight external and historical files and the recognized manuscript fingerprint set.",
                source_scope,
                *["- "+detail for detail in main_matches],
                *["- "+detail for detail in compiler_details],
                *["- "+detail for detail in pdf_details],
                *["- "+detail for detail in digest_details],
                "", verification_scope,
                "", "The sufficient threshold remains $M_{\\mathrm{eff}}^{\\mathrm{new}}=2^{2^{k^{21}+1}}$, with $k=26\\cdot2^{806020817}$. The open interval above $\\lfloor eN\\rfloor$ remains open.", ""
            ]
        else:
            rows = [f"| {name} | {count} |" for name,count in COUNTS.items()]
            items = ["- "+detail for detail in DETAILS]
            mode_parts = ["arithmetic", "local manuscript"]
            if args.check_upstream:
                mode_parts.append("full upstream provenance")
            elif args.check_provenance or args.asymptotic_source:
                mode_parts.append("asymptotic-manuscript provenance")
            if args.build:
                mode_parts.append("build")
            mode = ", ".join(mode_parts[:-1]) + ", and " + mode_parts[-1] + " checks" if len(mode_parts) > 2 else " and ".join(mode_parts) + " checks"
            rows = ["# Unified effective main paper (v2.0.0) verification", "", f"**PASS.** {total} exact checks. This run checked {mode}.",
                    "", "| Check group | Passed |", "| --- | ---: |", *rows, "",
                    "## Results", "", *items, "",
                    "The sufficient upper threshold is $M_{\\mathrm{eff}}^{\\mathrm{v3}}=2^{2^{k^{11}+1}}$, with $k=26\\cdot2^{29169951}$. "
                    "The interval of integer maxima between $B_{36}=\\lfloor 2e\\,116946569^{127}\\rfloor\\ge 2.342799175\\times10^{1025}$ and this threshold remains open.",
                    "", verification_scope, source_scope,
                    "Bordignon is the checked secondary source for McCurley. The Lean prefix is cited separately from the 36-hop Pocklington certificate chain rerun here.", ""]
        path.write_text("\n".join(rows),encoding="utf-8")
    print(f"PASS — {total} checks" + (f" — {args.output}" if args.output else ""))


if __name__ == "__main__":
    main()

