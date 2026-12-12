#!/usr/bin/env python3
"""Exact integer and rational verifier for the double-exponential level-1/2 density paper."""
from argparse import ArgumentParser
from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, product
from math import comb, factorial, gcd, lcm, prod
from pathlib import Path
import re


ROOT = Path(__file__).resolve().parent
PAPER = ROOT / "erdos287_double_exp_density1.tex"
PDF = ROOT / "erdos287_double_exp_density1.pdf"
ALPHA = Q(249, 1000)
ETA = Q(1, 10000)
WIDTH = 10**6
W_CUT = 10**12
BV_B = 10**7
PIVOT_TARGET = Q(201, 50)
K = 63
DEGREE = 14


@lru_cache(None)
def splits(labels):
    """Split a tuple of marked power sums, recording subset multiplicities."""
    counts = sorted(Counter(labels).items())
    rows = []
    for chosen in product(*(range(count + 1) for _, count in counts)):
        weight = 1
        degree = 0
        rest = []
        for (label, count), take in zip(counts, chosen):
            weight *= comb(count, take)
            degree += label * take
            rest.extend([label] * (count - take))
        rows.append((degree, tuple(rest), weight))
    return rows


@lru_cache(None)
def assignment(n, labels):
    if not labels:
        return 1
    if n == 0:
        return 0
    first, rest = labels[0], labels[1:]
    return n * sum(weight * factorial(first + degree) * assignment(n - 1, residual)
                   for degree, residual, weight in splits(rest))


@lru_cache(None)
def coefficient(n, degrees, counts):
    """Coefficient of (sum (sum(d*u_d))! / prod(u_d!) x^u)^n."""
    total = sum(counts)
    if not total:
        return 1
    value = 0
    for used in product(*(range(count + 1) for count in counts)):
        size = sum(used)
        if not size:
            continue
        scale = factorial(sum(d * u for d, u in zip(degrees, used)))
        for u in used:
            scale //= factorial(u)
        rest = tuple(count - u for count, u in zip(counts, used))
        value += ((n + 1) * size - total) * scale * coefficient(n, degrees, rest)
    integer, rem = divmod(value, total)
    assert rem == 0
    return integer


@lru_cache(None)
def integral(n, slack, labels):
    return Q(factorial(slack) * assignment(n, labels),
             factorial(n + slack + sum(labels)))


@lru_cache(None)
def marginal(slack, labels):
    terms = defaultdict(Q)
    for degree, rest, weight in splits(labels):
        terms[slack + degree + 1, rest] += Q(
            weight * factorial(slack) * factorial(degree),
            factorial(slack + degree + 1))
    return terms


@lru_cache(None)
def gram(n, left, right):
    a, p = left
    b, q = right
    i = integral(n, a + b, tuple(sorted(p + q)))
    j = sum(v * w * integral(n - 1, t + u, tuple(sorted(lab + other)))
            for (t, lab), v in marginal(a, p).items()
            for (u, other), w in marginal(b, q).items())
    return i, j


def basis(max_degree, max_power):
    rows = []
    for counts in product(*(range(max_degree // d + 1) for d in range(2, max_power + 1))):
        labels = tuple(d for d, count in enumerate(counts, 2) for _ in range(count))
        rows.extend((slack, labels) for slack in range(max_degree - sum(labels) + 1))
    return sorted(rows, key=lambda row: (row[0] + sum(row[1]), row[1], row[0]))


def gram_forms(n, space):
    return [[gram(n, left, right) for right in space[:i + 1]]
            for i, left in enumerate(space)]


def elimination(n, forms, target):
    """Signs of successive Schur pivots using fraction-free elimination."""
    data = [[target * i - n * j for i, j in row] for row in forms]
    denominator = lcm(*(v.denominator for row in data for v in row))
    data = [[v.numerator * (denominator // v.denominator) for v in row]
            for row in data]
    previous = 1
    for h, row in enumerate(data):
        pivot = row[h]
        if pivot <= 0:
            return data, h, pivot
        for i in range(h + 1, len(data)):
            for j in range(h + 1, i + 1):
                numerator = data[i][j] * pivot - data[i][h] * data[j][h]
                value, remainder = divmod(numerator, previous)
                assert remainder == 0
                data[i][j] = value
        previous = pivot
    return data, len(data), 1


def quadratic(forms, direction):
    i_total = j_total = Q(0)
    for h, row in enumerate(forms):
        for r, (i, j) in enumerate(row):
            factor = (1 + (h != r)) * direction[h] * direction[r]
            i_total += factor * i
            j_total += factor * j
    return i_total, j_total


def back_substitute(data, h):
    direction = [Q(0)] * len(data)
    direction[h] = Q(1)
    for i in range(h - 1, -1, -1):
        direction[i] = -sum(data[j][i] * direction[j]
                            for j in range(i + 1, h + 1)) / data[i][i]
    return direction


def round_direction(n, space, direction, forms, target):
    scales = [n ** (slack + sum(d - 1 for d in labels)) for slack, labels in space]
    ratios = [value / scale for value, scale in zip(direction, scales)]
    peak = max(map(abs, ratios))
    for digits in (10, 13, 16, 20, 30):
        coefficients = [round(r * 10**digits / peak) for r in ratios]
        i, j = quadratic(forms, [c * s for c, s in zip(coefficients, scales)])
        if i > 0 and n * j > target * i:
            return coefficients, n * j / i
    raise ArithmeticError("Increase exact rounding precision")


def try_spaces(dimensions, degree, max_power, target, detail=False):
    space = basis(degree, max_power)
    for n in dimensions:
        forms = gram_forms(n, space)
        data, h, pivot = elimination(n, forms, target)
        if h == len(space):
            print(f"k={n}, D={degree}, P_{max_power}, {len(space)} pivots: positive", flush=True)
        elif pivot == 0:
            print(f"k={n}, D={degree}, zero pivot at {h + 1}", flush=True)
        else:
            vals, ratio = round_direction(n, space, back_substitute(data, h), forms, target)
            print(f"k={n}, D={degree}, P_{max_power}: negative pivot {h + 1}, "
                  f"floor(10^8 M)={ratio * 10**8 // 1}", flush=True)
            if detail:
                print([(key, value) for key, value in zip(space, vals) if value], flush=True)
        gram.cache_clear()
        integral.cache_clear()
        assignment.cache_clear()


def certificate(detail):
    space = basis(DEGREE, 4)
    assert len(space) == 241
    forms = gram_forms(K, space)
    matrix, h, pivot = elimination(K, forms, PIVOT_TARGET)
    assert h == 217 and pivot < 0
    vector = back_substitute(matrix, h)
    i, j = quadratic(forms, vector)
    assert i > 0 and K*j > PIVOT_TARGET*i
    coefficients, ratio = round_direction(K, space, vector, forms, PIVOT_TARGET)
    values = [c*K**(a+sum(d-1 for d in labels))
              for c,(a,labels) in zip(coefficients,space)]
    norm = sum(map(abs,values))
    i, j = (v/(norm*norm) for v in quadratic(forms, values))
    assert i > Q(1,2**405) > Q(1,2**2100) and ratio == K*j/i
    assert Q(402004079,10**8) < ratio < Q(402004080,10**8)
    power_lists = {tuple(sorted(left[1]+right[1])) for left in space for right in space}
    for n in (K-1,K):
        for labels in power_lists:
            counts = tuple(labels.count(d) for d in (2,3,4))
            independent = prod(factorial(c) for c in counts) * coefficient(n,(2,3,4),counts)
            assert assignment(n,labels) == independent
    print(f"k={K}, degree={DEGREE}, pivot={h+1}, "
          f"{sum(c!=0 for c in coefficients)} terms, max |h|={max(map(abs,coefficients))}")
    print(f"{ratio*10**8//1} < 10^8 M(F) < {ratio*10**8//1+1}; I>2^-405")
    if detail:
        print(f"I={i}\nJ={j}\nM={ratio}")
        print([(key,v) for key,v in zip(space,coefficients) if v])
    return coefficients


def primes_upto(limit):
    composite = bytearray(limit + 1)
    for p in range(2, limit + 1):
        if not composite[p]:
            yield p
            for multiple in range(p * p, limit + 1, p):
                composite[multiple] = 1


def digit_moduli(k):
    edge_count = comb(k, 2)
    primes = list(primes_upto(edge_count))
    small = [(p, p ** (1 + (k - 1) // (p - 1))) for p in primes if p <= k]
    mid = [p for p in primes if p > k]
    return small, mid


def compressed_bounds(k, gap_coefficient):
    """Coefficients for log_2 K < slope*H + intercept."""
    e = comb(k, 2)
    pairs = comb(e, 2)
    a_bits = lcm(*range(1, e + 1)).bit_length()
    small, _ = digit_moduli(k)
    l_bits = prod(m for _, m in small).bit_length()
    slope = k * e * (gap_coefficient + 1 + pairs * (gap_coefficient + 5))
    intercept = k * (e * (a_bits + l_bits + pairs * (l_bits + 5) + 31) + 2)
    return slope, intercept, a_bits, l_bits


def power_base_bounds(k):
    e = comb(k, 2)
    pairs = comb(e, 2)
    a_bits = lcm(*range(1, e + 1)).bit_length()
    coeff = k + pairs * (k - 1)
    slope = k * e * (coeff * (e + 1) + pairs + 1)
    intercept = k * (e * (coeff * (a_bits + 2) + 23) + 2)
    return slope, intercept


def f_value(q, cap):
    return 4 * (4 * cap * cap * q * q + q**3)


def equal_bounds(k):
    e = comb(k, 2)
    small, mid = digit_moduli(k)
    modulus_l = prod(m for _, m in small)
    modulus_m = prod(mid)
    b_reduced = modulus_l * (f_value(k - 1, k) + 1)
    det_bits = b_reduced.bit_length() + k.bit_length()
    b_bits = (k - 1 + modulus_m * b_reduced).bit_length()
    t_bits = 1 + max(b_bits + WIDTH.bit_length(),
                     (modulus_m * modulus_l).bit_length() + comb(e, 2) * det_bits)
    z_bits = t_bits + k.bit_length() + 1
    c_bits = e * z_bits + 2
    return k * c_bits, c_bits, det_bits, t_bits, b_reduced.bit_length()


def prime_factors(value):
    """Exact trial division for the small CRT test instances."""
    assert value > 0
    p = 2
    while p * p <= value:
        if value % p == 0:
            yield p
            while value % p == 0:
                value //= p
        p = 3 if p == 2 else p + 2
    if value > 1:
        yield value


def merge(a, m, b, n):
    g = gcd(m, n)
    assert (b - a) % g == 0
    reduced = n // g
    x = a + m * (((b - a) // g) * pow(m // g, -1, reduced) % reduced)
    return x, m * reduced


def packed_offsets(points, cap, edges):
    k = len(points)
    small, mid = digit_moduli(k)
    difference_product = prod(points[j] - points[i] for i, j in edges)
    m0 = prod(p for p in mid if difference_product % p)
    moving_primes = [p for p in prime_factors(difference_product) if p > k]
    m1 = prod(moving_primes)
    digit_base = m1 * prod(modulus for _, modulus in small)
    offsets = []
    for i, q in enumerate(points):
        residue, period = 0, 1
        for p, modulus in small:
            j, unit = divmod(i, p - 1)
            tag = p**j * (unit + 1)
            r = (tag - q) * pow(m0, -1, modulus) % modulus
            residue, period = merge(residue, period, r, modulus)
        for p in moving_primes:
            r = (i + 1 - q) * pow(m0, -1, p) % p
            residue, period = merge(residue, period, r, p)
        assert period == digit_base
        offsets.append(q + m0 * (residue + digit_base * f_value(q, cap)))
    return offsets, m0 * digit_base, m0


def build_small_template(points, h, method):
    k = len(points)
    edges = list(combinations(range(k), 2))
    gaps = [points[j] - points[i] for i, j in edges]
    if method == "power":
        base = (1 << (h + 2)) * lcm(*range(1, len(edges) + 1)) * lcm(*gaps)
        offsets = [base**i for i in range(k)]
        t_period = base**k
        normalizer = 1
    else:
        cap = k if method == "equal" else (1 << h)
        offsets, t_period, normalizer = packed_offsets(points, cap, edges)
    changes = [offsets[j] - offsets[i] for i, j in edges]
    assert min(changes) > 0
    assert len(set(Q(v, u) for u, v in zip(gaps, changes))) == len(edges)
    banned = set()
    for u, v in combinations(zip(gaps, changes), 2):
        det = abs(u[0] * v[1] - v[0] * u[1])
        assert det % normalizer == 0
        det //= normalizer
        while (divisor := gcd(t_period, det)) > 1:
            det //= divisor
        banned.update(prime_factors(det))
    t_residue = 0
    for p in sorted(banned):
        assert p > len(edges) and all(u % p for u in gaps)
        roots = {-v * pow(u, -1, p) % p for u, v in zip(gaps, changes)}
        allowed = next(r for r in range(len(roots) + 1) if r not in roots)
        t_residue, t_period = merge(t_residue, t_period, allowed, p)
    limit = WIDTH * max(offsets)
    t = t_residue + ((limit - t_residue) // t_period + 1) * t_period
    raw = [t * q + b for q, b in zip(points, offsets)]
    shift, modulus = 0, 1
    for i, j in edges:
        shift, modulus = merge(shift, modulus, -raw[i], raw[j] - raw[i])
    values = [modulus + shift + value for value in raw]
    common = lcm(*values)
    for i, j in edges:
        delta = values[j] - values[i]
        assert values[i] % delta == values[j] % delta == common % delta == 0
        assert 0 < Q(delta, t) - (points[j] - points[i]) < Q(1, WIDTH)
    if method == "equal":
        exponent = equal_bounds(k)[0]
    elif method == "power":
        slope, intercept = power_base_bounds(k)
        exponent = slope * h + intercept
        for p in prime_factors(base):
            for i, j in edges:
                assert valuation(raw[i], p) == i * valuation(base, p)
                assert valuation(raw[j] - raw[i], p) == i * valuation(base, p)
    else:
        geometric = all(x > 0 and x & (x - 1) == 0 for x in points)
        slope, intercept, _, _ = compressed_bounds(k, k*k//4 if geometric else len(edges))
        exponent = slope * h + intercept
    assert common.bit_length() <= exponent
    return common, len(banned)


def valuation(n, p):
    value = 0
    while n % p == 0:
        value += 1
        n //= p
    return value


def crt_checks(k):
    cases = (
        ((1, 8, 16), 4, "power"), ((1, 2, 31), 5, "power"),
        ((1, 20, 64), 6, "packed"), ((1, 32, 1024), 10, "packed"),
        ((1, 6, 11, 16), 4, "packed"), ((0, 1, 2, 3), 2, "equal"),
        ((0, 1, 2, 3, 4), 3, "equal"),
    )
    for points, h, method in cases:
        common, banned = build_small_template(points, h, method)
        print(f"CRT {method} {points}: {banned} primes, K has {common.bit_length()} bits")
    e = comb(k, 2)
    assert e == 1953 and k*k//4 == 992
    assert max(i * (k - i) for i in range(1, k)) == k * k // 4
    for max_gap in (e, k * k // 4):
        d, b, a_bits, l_bits = compressed_bounds(k, max_gap)
        pairs = comb(e, 2)
        for h in (1, 5*k, 5*k + 1, 10**6):
            u_b = (max_gap + 4) * h + l_bits + 5
            u_det = h + u_b
            u_t = a_bits + max_gap*h + l_bits + pairs*u_det + 30
            assert u_t >= a_bits + u_b + WIDTH.bit_length() + 2
            assert d*h + b == k * (e*(u_t + h + 1) + 2)
    d, b = power_base_bounds(k)
    for h in (1, 5*k, 10**6):
        u_base = (e + 1)*h + lcm(*range(1, e + 1)).bit_length() + 2
        u_det = h + (k - 1) * u_base
        u_t = k*u_base + comb(e, 2)*u_det + 21
        assert d*h + b == k * (e*(u_t + h + 2) + 2)


def exp_lower(x, degree):
    return sum(Q(x)**j / factorial(j) for j in range(degree+1))


def log_bracket(x, terms=12):
    t = (Q(x) - 1) / (Q(x) + 1)
    lo = 2 * sum(t**(2*j+1)/(2*j+1) for j in range(terms))
    return lo, lo + 2*t**(2*terms+1)/((2*terms+1)*(1-t*t))


def power_budget(upper, terms):
    """Compare a sum of powers uniformly for real V >= 2^10000."""
    for value, exponent in terms:
        share = Q(value) * len(terms)
        gap = (10000 * (Q(upper) - exponent)) // 1
        assert share > 0 and gap >= 0
        if gap < share.numerator.bit_length():
            assert share.numerator <= share.denominator << gap


def input_constants():
    lower2, upper2 = log_bracket(2)
    assert Q(693,1000) < lower2 < upper2 < Q(694,1000)
    assert log_bracket(Q(4,3))[0] > Q(287,1000)
    assert exp_lower(Q(89,100), 6) > Q(694,287)
    # Machin's identity and alternating arctangent series.
    assert 4*(4*(Q(1,5)-Q(1,3*5**3))-Q(1,239)) > Q(314,100)
    assert exp_lower(113*Q(21,20), 230) > lcm(*range(1,114))
    log2_l = Q(693,1000)
    c0square = (Q(2**13)/(9*Q(314,100)*log2_l)**2 *
                (Q(1,3)+Q(3,2)/log2_l)**2 *
                ((2+Q(89,100))/log2_l)**2 * Q(21,20))
    assert c0square < 50**2
    assert 3*Q(9645908801,10**9) < 100
    assert Q(9645908801,10**9) < Q(9646,1000)
    assert (24*50)**2*8 < 3400**2
    assert max(16,32,40)*50 < 3400 and 2**7 < 12**2
    assert 3400*12*2 < 10**6
    assert Q(24856,10**6) < 1 and Q(21,20)/lower2 < 2
    assert Q(2,3) < lower2


def small_character_constants():
    ell_min = 10**12
    assert ell_min >= 8*10**10 and ell_min**2 > 20**4*24*10**15
    assert 10**10 > BV_B + 2 and ell_min**2 > 48*1000*10**12
    assert Q(1,1-Q(1,4))+4 <= 6
    assert 24*24 == 576 and 576*2//24 == 48
    assert (2*48+1152) < 2000 and Q(3,4)**4 > Q(1,4)
    assert 32*2000 < 2**16 and Q(5,32*2**32) > Q(1,2**35)
    assert Q(1280,1000)*2**35 < 10**15
    assert Q(10,1000*10**10) < Q(693,1000)
    assert Q(1,2)-Q(2,10) > Q(1,20)
    assert Q(10,1000) < Q(1,4)
    assert Q(6,8) == Q(3,4) and 8*3 == 24 and 3+2 <= 6
    assert 12*1000 < 2**14 and 1000 > 144+72+6
    assert Q(3,4)*Q(7,4) > 1
    assert Q(3,4)+Q(1,6) < 1
    assert log_bracket(6)[0] > Q(4,3)
    assert (1+200*BV_B) < 10**12
    power_budget(-100*BV_B, [(2000,2-10**12)])
    power_budget(-9*BV_B, [(5,-90*BV_B),(4,1-10*BV_B)])
    assert 10**12 > 100*BV_B + 10


def distribution_budgets(k):
    level = Q(499,1000)
    assert 2*ALPHA+Q(1,1000) == level
    power = 1-Q(1,1000)
    assert max(Q(1,2)+level, Q(2,3)+level/2, Q(5,6)) <= power
    assert 10**12 > BV_B + 2_000_000
    assert 5_000_000-1 >= 4_000_000
    multiplicity = 2*(3*k)**2
    assert multiplicity+2 <= 1_620_002
    assert Q(4_000_000-1_620_002,2) > 1_000_000
    assert 1_000_000-(2*k+6) >= 100
    assert 4*k+8+200 < 10**12
    z = Q(1,10)
    b = BV_B
    power_budget(-5_000_000, [
        (8,b+2+z-9*b),
        (2*10**6,7+z-b),
        (6*10**6,7+z-10**12),
        (48,2+z-10**12)])
    power_budget(-4_000_000, [(1,z-5_000_000)])
    power_budget(1_620_002, [(8,z+1+multiplicity)])
    assert level+Q(1,100) < 1
    assert z/10**10 < Q(1,10**7)
    power_budget(0, [(5*10**7/ETA,-5)])


def diagonal_budgets(k, degree):
    dim = k+1
    assert Q(dim,W_CUT) < Q(1,10)
    assert 2*(8+1) <= 20 and 2*k+3*k*k <= 8*dim*dim
    residual = Q(80*dim*dim,W_CUT-1)
    local_eps = Q(1,10**6)
    assert residual < Q(1,10**6)
    assert Q(1,10**10)+(1+Q(1,10**10))*residual < local_eps
    assert 4*2*2**16 < 2**20 and exp_lower(1,5) > 2
    assert dim*2**(dim-1)*(2*degree+6)*10**10*2**2100 < 2**5000
    power_budget(-Q(1,2), [(Q(2**21)/ALPHA, Q(1,10)-1)])
    power_budget(0, [(2/ALPHA,Q(1,10)-1)])
    assert 2*ALPHA < 1
    assert 1-2*ALPHA > Q(1,1000)
    power_budget(-100, [(1,4*k+6-10**12)])
    power_budget(-100, [(1,2*k+6-1_000_000)])
    power_budget(0, [(Q(2**2100*10**8)/ETA,Q(1,10)-100)])
    power_budget(0, [(Q(k*2**2100*10**8)/ETA,Q(1,10)-101)])
    assert PIVOT_TARGET/k > local_eps
    main = ALPHA*(1-Q(1,W_CUT))*(1-Q(1,10**7))*(PIVOT_TARGET-k*local_eps)
    assert main-Q(1,10**8) > (1+Q(1,10**7))*(1+local_eps+Q(1,10**8))


    # Also charge the looser per-coordinate error used in Proposition 4.7.
    charged = main-Q(k,10**8)-(1+Q(1,10**7))*(1+local_eps+Q(1,10**8))
    assert k == 63 and charged > Q(96,100000)


def revision_checks(text):
    diag = text[text.index("For fixed $R$, set"):text.index(r"\section{Quadratic-CRT")]
    assert diag.count(r"\prod_{p\in\mathcal P_R}") == 5
    assert r"\prod_{p\nmid W^*}" not in diag
    for token in (r"\mu_R([0,t])=\Sigma_0(\e^{L_Rt})", "for $0\\le t\\le1$",
                  r"S_{\rm tot}", r"\mathcal M_{\rm tot}", r"-k\cdot10^{-8}",
                  "0.00096", r"W_i R^2\le KW", r"\mathcal K_p^{(\rm tot)}"):
        assert token in diag, token
    assert all(x not in diag for x in ("S_0", r"\mathcal M_0", r"\mu_0", r"\mathcal K_p^{(0)}"))
    for ratio in ("1/2", "4/5"):
        assert "lower natural density exactly $" + ratio + "$" in text
    # An independent count of the integer endpoints, including the missing 1.
    for short, limit in ((False, Q(1,2)), (True, Q(4,5))):
        lost = 1
        previous = None
        for t in (4,16,256,65536):
            a = 2**t
            z = 5*a//4 if short else 2*a-1
            kept = a-1-lost
            lost += z-a+1
            assert kept == z-lost
            ratio = Q(kept,z)
            assert ratio < limit and (previous is None or previous < ratio)
            previous = ratio
    # Integer products encode sums of log-shifts without rounding.
    for R in (3,5,7,10):
        primes = (2,3,5,7,11)
        def pairs(ps):
            out = Counter()
            for states in product(range(4), repeat=len(ps)):
                a = prod(p for p,x in zip(ps,states) if x & 1)
                b = prod(p for p,x in zip(ps,states) if x & 2)
                if a<=R and b<=R:
                    out[(a,b)] += 1
            return out
        actual = pairs(primes)
        assert actual == pairs(tuple(p for p in primes if p<=R))
        if R in primes:
            assert actual[(R,R)] == 1


def verify_kernel():
    for p,n in ((11,4),(17,5)):
        h = Q(1,p-1)
        for prime_coord in (None,0):
            residues = [z for z in range(p) if z != prime_coord]
            def mean(i,j):
                def weight(z, index):
                    return Q(1) if index is None else h*(1-p*(z == index))
                return sum(weight(z,i)*weight(z,j) for z in residues)/len(residues)
            for i in range(n):
                one_side = 0 if prime_coord is None else (h if i == 0 else -h*h)
                assert mean(i,None) == mean(None,i) == one_side
                for j in range(n):
                    if prime_coord is None:
                        model = h if i == j else -h*h
                    elif i == j == 0:
                        model = h*h
                    elif i == 0 or j == 0:
                        model = -h**3
                    elif i == j:
                        model = h+h*h-h**3
                    else:
                        model = -h*h-2*h**3
                    assert mean(i,j) == model


def finite_weight_identity():
    """Compare direct divisor sums to their tensor product average."""
    primes = (5,7,11)
    slopes = (1,2)
    labels = list(product((-1,0,1),repeat=len(primes)))

    def test_value(row):
        u, v = (prod(p for p,j in zip(primes,row) if j == i) for i in range(2))
        return Q(u-2*v+4,1+u*v) if u*v <= 80 else Q(0)

    values = {row:test_value(row) for row in labels}
    phi = {row:prod(p-1 for p,j in zip(primes,row) if j >= 0) for row in labels}
    multipliers = {row:prod(-p for p,j in zip(primes,row) if j >= 0) for row in labels}
    lambdas = {
        d:multipliers[d]*sum(v/phi[u] for u,v in values.items()
                             if all(i < 0 or i == j for i,j in zip(d,u)))
        for d in labels
    }
    modulus = prod(primes)
    weights = []
    for r in range(modulus):
        divsum = sum(v for d,v in lambdas.items()
                     if all(j < 0 or (slopes[j]*r+1)%p == 0 for p,j in zip(primes,d)))
        weights.append(divsum**2)
    for coord in (None,0,1):
        residues = [r for r in range(modulus)
                    if coord is None or gcd(slopes[coord]*r+1,modulus)==1]
        actual = sum(weights[r] for r in residues)/len(residues)
        local = {}
        for p in primes:
            classes = [r for r in range(p) if coord is None or (slopes[coord]*r+1)%p]
            def weight(r,j):
                return Q(1) if j < 0 else Q(1-p*((slopes[j]*r+1)%p==0),p-1)
            for j,l in product((-1,0,1), repeat=2):
                local[p,j,l] = sum(weight(r,j)*weight(r,l) for r in classes)/len(classes)
        expected = sum(fu*fv*prod(local[p,j,l] for p,j,l in zip(primes,u,v))
                       for u,fu in values.items() for v,fv in values.items())
        assert expected == actual


def threshold_constants(k):
    geo, intercept, a_bits, l_bits = compressed_bounds(k,k*k//4)
    arbitrary, _, _, _ = compressed_bounds(k,comb(k,2))
    simple, simple_intercept = power_base_bounds(k)
    kbits, cbits, det_bits, t_bits, reduced_bits = equal_bounds(k)
    fixed = 2*(kbits+2*W_CUT)
    c0 = 10*fixed+2
    g = 40*geo
    c1 = 5*k*g
    c1prime = 2*c1+1
    dyad = 2*g*(5*k-1)+1
    log_density = dyad+2

    assert (geo,intercept,a_bits,l_bits) == (233824620920751,90997293124836,2812,383)
    assert arbitrary == 459206226916542
    assert (simple,simple_intercept) == (28412857872867825,40917667398878277)
    assert (kbits,cbits,det_bits,t_bits,reduced_bits) == (
        97798585507623,1552358500121,417,794858416,411)
    assert c0 == 1995971710152462 and c0 < 10**16
    assert g == 9352984836830040
    assert c1 == 2946190223601462600 and c1prime == 5892380447202925201
    assert dyad == 5873674477529265121 and log_density == 5873674477529265123
    assert (c0-2)//2 > 10**12 and (c1-2)//2 > 10**12
    assert 2*W_CUT >= 3
    assert kbits+3 <= fixed and kbits+2*W_CUT+3 <= fixed
    assert 2*(kbits+2*W_CUT) == fixed
    assert cbits+3+(cbits+4).bit_length() < c0-1
    assert c0-1 > 20
    # Tails hold for L >= C1 by checking affine differences at C1 and slopes.
    assert c1//g == 5*k
    assert Q(c1,2)+20*(intercept+2*W_CUT) <= c1-2
    assert c1 >= 2*5*k and g >= 2
    assert c1 >= 32 and Q(c1-2,20)+3 < Q(c1,2)-1
    assert c1//2-2 >= (c1//20+2).bit_length()
    assert c1prime > 2*c1
    return {
        "D_pow": simple, "B_pow": simple_intercept, "D_all": arbitrary,
        "D_geo": geo, "B_crt": intercept, "K_0": kbits, "C_0": c0,
        "G": g, "C_1": c1, "C_1'": c1prime, "C_dyad": dyad, "C_log": log_density,
    }


def geometry_checks(k):
    elo = exp_lower(1,12)
    ehi = elo + Q(14,13*factorial(13))
    assert Q(2718,1000) < elo < ehi < Q(2719,1000)
    assert ehi**8 < 2**16 and elo > 2
    assert ehi*(1+Q(1,10**4))+Q(1,10**4) < 4
    assert ehi**2 < 9
    lower = Q(7,8)/(1+Q(1,WIDTH))
    upper = (Q(7,8)*(1+ETA)+ETA)/Q(31,32)
    assert lower > Q(175,212) and upper < Q(46,47)
    assert elo*Q(175,212) > 2 and Q(46,47)+Q(1,2**14) < 1
    assert 2**14*Q(175,212) > 10**4
    assert Q(1,2**14) < ETA
    assert Q(7,8) > Q(1,2)
    d = (k-1)*(1+2*ETA)
    assert (1+ETA)*(k-1+Q(1,WIDTH))+ETA < d
    assert ehi*d+Q(4,10**5) < 169
    assert (elo-1)/169 > Q(1,99) > Q(1,165)
    assert exp_lower(6,12) > 283 > 169
    assert Q(9,10)-Q(6,1000) > Q(6,7)
    for b in (3,5,11,35,100,10001):
        end = -((-elo*(b+1))//1)
        assert end == -((-ehi*(b+1))//1)
        assert 2*b <= end < 4*b
        if b <= 100:
            assert sum(Q(1,j) for j in range(b+2,end+1) if j != 2*b) < 1


def density_checks():
    # Uniform bounds use u >= 32 and that 2^(u/2)/u is increasing there.
    assert 2*32 < 2**16 and 5*K < 2**16
    assert Q(2,3) > Q(2,32)
    assert Q(2,3) > Q(1,2)
    for width in (5*K,5*K+1,10*K-1,10*K,1000*K):
        length = width+1
        good_run = length//(5*K)
        assert (5*K)*(good_run-1)+5*K-1 < length
        assert good_run > Q(width,5*K)-1
        start = 1 << 37
        end = (start << good_run)-1
        assert Q(start-1,end) < Q(1,1<<good_run)
    toy_exponents = [2**(2**j) for j in range(1,5)]
    for a,b in zip(toy_exponents, toy_exponents[1:]):
        assert (b-a)**2 > b and a*a == b
    for t in toy_exponents[:3]:
        start = 1 << t
        assert t >= 4
        assert Q(start,2*start-1) > Q(1,2)
        assert Q(start//4+1,5*start//4) > Q(1,5)
    assert sum(Q(1,m) for m in range(8,16)) < 1
    assert 16-4 > 4
    assert Q(2,3)*16 > 2
    ehi = Q(2719,1000)
    assert Q(5,4)*ehi + 4 < 2**12
    assert ehi+(2*ehi+1)/10**5 < 169
    assert Q(5,4)*(ehi+(2*ehi+1)/10**5)*ehi+(ehi+1)/10**5 < 169


def verify_sources(refs_dir=None):
    refs = Path(refs_dir) if refs_dir is not None else ROOT / "refs"
    if not refs.is_dir():
        raise FileNotFoundError(
            f"External arXiv reference directory not found: {refs} "
            "(pass --refs-dir PATH to verify local arXiv TeX sources)."
        )
    def active(name):
        source = (refs/name).read_text(encoding="utf-8")
        return " ".join(" ".join(line.split("%",1)[0] for line in source.splitlines()).split())
    ah = active("1309.2730/Akbary-Hambrook-2013.tex")
    bk = active("2002.11068/sharper-bounds-psi-theta-May2020-resubmittedMathComp.tex")
    mc = active("1809.05226/Bordignon-2019.tex")
    assert r"4x + 2x^{\frac{1}{2}}Q^2 + 6x^{\frac{2}{3}} Q^{\frac{3}{2}}+ 5x^{\frac{5}{6}}Q" in ah
    assert r"(\log x)^{\frac{7}{2}}" in ah
    assert "R_0=9.6459" in mc and "real and simple" in mc
    assert re.search(r"\$ 6000 \$[^&]*(?:&& \$ [^$]+ \$ ){4}&& \$ 2\.4856 \\cdot10\^\{-2 \} \$",bk)
    assert "Table:MasterResults" in bk and "MainResult:theta" in bk


def coefficient_rows(coefficients):
    rows = []
    for (slack, labels), value in zip(basis(DEGREE, 4), coefficients):
        if not value:
            continue
        counts = tuple(labels.count(d) for d in (2, 3, 4))
        rows.append((len(rows) + 1, slack, *counts, value))
    return rows


def render_coefficient_table(coefficients):
    rendered = [
        rf"\CoeffRow{{{index}}}{{{slack}}}{{{m2}}}{{{m3}}}{{{m4}}}{{{value}}}"
        for index, slack, m2, m3, m4, value in coefficient_rows(coefficients)
    ]
    # Two balanced pages of paired rows, with a heading on each page.
    breaks = (110,)
    chunks = []
    start = 0
    for stop in (*breaks, len(rendered)):
        if start and start < len(rendered):
            chunks.append(r"\newpage" + "\n" + r"\CoeffHeading")
        chunks.extend(rendered[start:stop])
        start = stop
    return "\n".join(chunks)


def manuscript(constants, coefficients):
    text = PAPER.read_text(encoding="utf-8")
    revision_checks(text)
    required = {
        "theorem title": "Logarithmic density one and upper natural density one",
        "positive-density theorem title": "Positive natural and logarithmic density",
        "author": r"\author{Wankang Chen}",
        "email": r"\email{aaa12345678abcw@qq.com}",
        "MSC primary": "11D68",
        "classical distribution level": "level $1/2$",
        "Siegel-free lower bound": "2^{-35}f^{-2}",
        "large-sieve block constant": "3400V^2",
        "double-exponential scale": "2^{2^{C_0}}",
        "positive-density interval factor": "169Y",
        "natural-density barrier model": "t_j=2^{2^j}",
        "paper DOI": "10.5281/zenodo.25079899",
        "paper concept DOI": "10.5281/zenodo.25003490",
        "companion v2.3.0 DOI": "10.5281/zenodo.25079898",
        "companion v1.0.0 DOI": "10.5281/zenodo.24973324",
        "companion concept DOI": "10.5281/zenodo.24973323",
        "source repository": "github.com/Usernames686/erdos-287-asymptotic-preprint",
    }
    for label, needle in required.items():
        assert needle in text, label
    for key, value in constants.items():
        assert str(value) in text, key
    assert str(K) in text and str(DEGREE) in text
    assert "4.02004079<M(F)<4.02004080" in text
    assert "I(F)>2^{-405}>2^{-2100}" in text
    assert r"C_{\rm dyad}&=2G(5k-1)+1" in text
    assert r"C_{\rm log}&=C_{\rm dyad}+2" in text
    pattern = re.compile(
        r"\\CoeffRow\{(\d+)\}\{(\d+)\}\{(\d+)\}\{(\d+)\}\{(\d+)\}\{(-?\d+)\}"
    )
    start = text.index("% APPENDIX TABLE BEGIN")
    end = text.index("% APPENDIX TABLE END", start)
    rows = [tuple(map(int, match)) for match in pattern.findall(text[start:end])]
    expected = coefficient_rows(coefficients)
    assert len(expected) == 218
    assert rows == expected
    assert text[start+len("% APPENDIX TABLE BEGIN"):end].strip() == render_coefficient_table(coefficients)
    assert len(rows) == 218
    return len(rows)


def check_tex_only():
    revision_checks(PAPER.read_text(encoding="utf-8"))
    text = PAPER.read_text(encoding="utf-8")
    constants = threshold_constants(K)
    for key, value in constants.items():
        assert str(value) in text, key
    assert text.count("% APPENDIX TABLE BEGIN") == 1
    assert text.count("% APPENDIX TABLE END") == 1
    start = text.index("% APPENDIX TABLE BEGIN")
    end = text.index("% APPENDIX TABLE END", start)
    rows = re.findall(r"(?m)^\\CoeffRow\{", text[start:end])
    assert len(rows) == 218
    assert "4.02004079<M(F)<4.02004080" in text
    print("PASS — TeX structure, constants, and 218 appendix rows")


def build():
    import hashlib
    import os
    import shutil
    import subprocess
    import tempfile

    binary = os.environ.get("TECTONIC_BIN") or str(Path.home() / ".local/bin/tectonic")
    if not Path(binary).is_file():
        binary = shutil.which(binary) or shutil.which("tectonic")
    if not binary:
        raise RuntimeError("Tectonic executable unavailable")
    preexisting = {path.name for path in ROOT.iterdir()}
    seeds = [Path(value) for value in (os.environ.get("TECTONIC_CACHE_DIR"),) if value]
    seeds += [
        Path.home() / "Library/Caches/TectonicProject.Tectonic",
        Path(os.environ.get("XDG_CACHE_HOME", Path.home() / ".cache")) / "Tectonic",
    ]
    with tempfile.TemporaryDirectory(prefix=".tectonic-density1-", dir=ROOT) as name:
        scratch = Path(name)
        cache = scratch / "cache"
        seed = next((path for path in seeds if (path / "bundles").is_dir()), None)
        if seed:
            shutil.copytree(seed, cache)
        else:
            cache.mkdir()
        env = dict(
            os.environ,
            TECTONIC_CACHE_DIR=str(cache),
            TMPDIR=str(scratch),
            XDG_CACHE_HOME=str(scratch),
        )
        env.setdefault("SOURCE_DATE_EPOCH", "1797033600")

        def run(arguments):
            result = subprocess.run(
                [binary, *arguments],
                cwd=ROOT,
                env=env,
                stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT,
                text=True,
            )
            if result.returncode:
                raise RuntimeError(result.stdout)
            return result.stdout

        version = run(["--version"]).strip()
        audit_dir = scratch / "audit"
        audit_dir.mkdir()
        audited_output = run(["--keep-logs", "--outdir", str(audit_dir), PAPER.name])
        log_path = audit_dir / PAPER.with_suffix(".log").name
        log = log_path.read_text(encoding="utf-8") if log_path.exists() else ""
        release_output = run([PAPER.name])
        diagnostics = audited_output + "\n" + release_output + "\n" + log
        warning_lines = [
            line for line in diagnostics.splitlines()
            if re.search(
                r"^(?:warning:|LaTeX Warning:|Package \S+ Warning:|"
                r"Overfull \\[hv]box|Underfull \\[hv]box)",
                line,
                re.I,
            )
        ]
        error_lines = [
            line for line in diagnostics.splitlines()
            if re.search(
                r"^(?:error:)|undefined (?:reference|citation)|"
                r"Object @.*already defined|destination.*duplicate",
                line,
                re.I,
            )
        ]
        assert not warning_lines, "\n".join(warning_lines)
        assert not error_lines, "\n".join(error_lines)
        page_match = re.search(r"Output written on .*\.xdv \((\d+) pages?,", log)
        assert page_match, "Tectonic log does not report the page count"
        assert PDF.is_file(), "release PDF was not produced"
        data = PDF.read_bytes()
        assert data.startswith(b"%PDF-") and data.rstrip().endswith(b"%%EOF")
        audited_pdf = audit_dir / PDF.name
        assert audited_pdf.is_file() and audited_pdf.read_bytes() == data

        import pymupdf as fitz

        document = fitz.open(stream=data, filetype="pdf")
        assert document.is_pdf and not document.is_repaired and not document.is_encrypted
        page_sizes = set()
        internal_links = 0
        external_links = 0
        minimum_margin = None
        geometry_checks = 0
        for page in document:
            width = Q(str(page.rect.width))
            height = Q(str(page.rect.height))
            page_sizes.add((width, height))
            for block in page.get_text("blocks"):
                if len(block) < 7 or block[6] != 0 or not str(block[4]).strip():
                    continue
                x0, y0, x1, y1 = (Q(str(value)) for value in block[:4])
                assert x0 >= 0 and y0 >= 0 and x1 <= width and y1 <= height
                margin = min(x0, y0, width - x1, height - y1)
                minimum_margin = margin if minimum_margin is None else min(minimum_margin, margin)
                geometry_checks += 1
            for link in page.get_links():
                kind = link.get("kind", link.get("type"))
                if kind in (fitz.LINK_GOTO, fitz.LINK_NAMED):
                    assert 0 <= link.get("page", -1) < len(document)
                    internal_links += 1
                elif kind == fitz.LINK_URI:
                    assert link.get("uri", "").startswith(("https://", "http://", "mailto:"))
                    external_links += 1
        assert len(page_sizes) == 1 and len(document) > 0
        # Match the actual PDF row numbers and coefficients, including signs.
        matches = []
        for page in document:
            tokens = " ".join(page.get_text().replace("−", "-").split())
            rows = re.findall(r"(\d+)\s*\((\d+);\s*(\d+),\s*(\d+),\s*(\d+)\)\s*(-?\d+)", tokens)
            if rows:
                assert tokens.count("No.") == 2, "missing column headers"
                matches.append([tuple(map(int,row)) for row in rows])
        assert list(map(len,matches)) == [110,108], "unexpected split in typeset coefficients"
        expected = re.findall(r"\\CoeffRow\{(\d+)\}\{(\d+)\}\{(\d+)\}\{(\d+)\}\{(\d+)\}\{(-?\d+)\}", PAPER.read_text())
        assert sorted(sum(matches, [])) == [tuple(map(int,row)) for row in expected]
        assert minimum_margin is not None and minimum_margin >= 24
        assert internal_links > 0 and external_links > 0
        page_width, page_height = next(iter(page_sizes))
        pages = len(document)
        document.close()
        pdf_hash = hashlib.sha256(data).hexdigest()

    generated = (
        ".aux", ".log", ".out", ".toc", ".xdv", ".synctex.gz",
        ".fls", ".fdb_latexmk",
    )
    for suffix in generated:
        artifact = ROOT / (PAPER.stem + suffix)
        if artifact.name not in preexisting and artifact.exists():
            artifact.unlink()
    return {
        "compiler": version,
        "pages": pages,
        "pdf_hash": pdf_hash,
        "minimum_margin": str(minimum_margin),
        "page_width": str(page_width),
        "page_height": str(page_height),
        "text_blocks": geometry_checks,
        "internal_links": internal_links,
        "external_links": external_links,
        "warnings": len(warning_lines),
        "errors": len(error_lines),
    }


def write_report(path, constants, table_rows, source_checked, build_info):
    lines = [
        "# Double-Exponential Density-One Verification",
        "",
        "PASS. The complete integer/rational verifier and requested optional checks passed.",
        "",
        "| Verification item | Count or result |",
        "| --- | ---: |",
        "| Polynomial basis dimension | 241 |",
        "| Nonzero polynomial coefficients parsed and matched | "
        + str(table_rows) + " / 218 |",
        "| Exact geometry and threshold constants | 12 / 12 |",
        "| Explicit small CRT instances | 7 / 7 |",
        "| Independent coefficient recurrence | matched for all Gram labels |",
        "| Siegel-free, distribution, sieve, and density budgets | PASS |",
        "| TeX theorem and metadata consistency | PASS |",
        "| Finite local products, model endpoints and 63 error terms | PASS |",
        "| Optional arXiv source checks | "
        + ("3 / 3" if source_checked else "not requested") + " |",
    ]
    if build_info:
        lines.extend([
            "| Tectonic compiler | " + build_info["compiler"] + " |",
            "| PDF pages | " + str(build_info["pages"]) + " |",
            "| Typeset coefficients matched, both page headings present | 110 + 108 |",
            "| Compiler warnings / errors | "
            + str(build_info["warnings"]) + " / " + str(build_info["errors"]) + " |",
            "| PDF text blocks checked | " + str(build_info["text_blocks"]) + " |",
            "| Minimum text-to-page margin | " + build_info["minimum_margin"] + " pt |",
            "| Internal / external PDF links | "
            + str(build_info["internal_links"]) + " / " + str(build_info["external_links"]) + " |",
            "| PDF SHA-256 | " + build_info["pdf_hash"] + " |",
        ])
    repro_cmd = (
        "    python3 -B verify_double_exp_density1.py --check-sources --refs-dir PATH --build"
        if source_checked
        else "    python3 -B verify_double_exp_density1.py --build"
    )
    lines.extend([
        "",
        "## Reproduction",
        "",
        repro_cmd,
        "",
        "The default arithmetic run reads only this verifier and the adjacent TeX source. "
        "The optional source mode reads the three local arXiv TeX files. The build confines "
        "its Tectonic cache and scratch files to a temporary directory in this package.",
        "",
        "The verifier checks finite integer and rational consequences conditional on the "
        "analytic proofs in the paper and on the cited external theorems.",
        "",
        "## Exact constants",
        "",
        "| Name | Value |",
        "| --- | ---: |",
    ])
    lines.extend(f"| {key} | {value} |" for key, value in constants.items())
    lines.append("")
    path.write_text("\n".join(lines), encoding="utf-8")


def main():
    if not __debug__:
        raise SystemExit("Run without -O so every certificate is checked.")
    parser = ArgumentParser(
        description="Exact integer and rational checks for the double-exponential level-1/2 density paper."
    )
    parser.add_argument("-o", "--output", type=Path, help="write a Markdown verification report here")
    parser.add_argument("--check-sources", action="store_true",
                        help="check the three local arXiv TeX source files")
    parser.add_argument("--refs-dir", type=Path,
                        help="directory containing local arXiv TeX sources for --check-sources")
    parser.add_argument("--build", action="store_true",
                        help="compile the paper with Tectonic and inspect its PDF")
    parser.add_argument("--check-tex-only", action="store_true",
                        help="quickly check source constants and appendix row count")
    parser.add_argument("--write-appendix-table", action="store_true",
                        help="regenerate the TeX coefficient rows from the exact certificate")
    parser.add_argument("--search", type=int, nargs="+", help="explore other dimensions")
    parser.add_argument("--degree", type=int, default=10)
    parser.add_argument("--max-power", type=int, default=4)
    parser.add_argument("--target", type=Q, default=PIVOT_TARGET)
    parser.add_argument("--detail", action="store_true")
    args = parser.parse_args()
    if args.output and args.output.resolve().parent != ROOT:
        parser.error("the verification report must be written in this package directory")
    if args.check_tex_only:
        if args.check_sources or args.build or args.write_appendix_table or args.search:
            parser.error("--check-tex-only cannot be combined with other verification modes")
        check_tex_only()
        return
    if args.write_appendix_table:
        if args.check_sources or args.build or args.search:
            parser.error("--write-appendix-table cannot be combined with other modes")
        coefficients = certificate(False)
        text = PAPER.read_text(encoding="utf-8")
        start_marker = "% APPENDIX TABLE BEGIN"
        end_marker = "% APPENDIX TABLE END"
        if text.count(start_marker) != 1 or text.count(end_marker) != 1:
            raise ValueError("expected one appendix-table placeholder")
        start = text.index(start_marker) + len(start_marker)
        end = text.index(end_marker, start)
        table = render_coefficient_table(coefficients)
        PAPER.write_text(text[:start] + "\n" + table + "\n" + text[end:], encoding="utf-8")
        print("Wrote 218 exact coefficient rows to the local TeX source")
        return
    if args.search:
        if args.output or args.check_sources or args.build:
            parser.error("search mode cannot be combined with release verification")
        try_spaces(args.search,args.degree,args.max_power,args.target,args.detail)
        return
    coefficients = certificate(args.detail)
    crt_checks(K)
    constants = threshold_constants(K)
    input_constants()
    small_character_constants()
    distribution_budgets(K)
    diagonal_budgets(K,DEGREE)
    verify_kernel()
    finite_weight_identity()
    geometry_checks(K)
    density_checks()
    matched_rows = manuscript(constants, coefficients)
    if args.check_sources:
        verify_sources(args.refs_dir)
    for key,value in constants.items():
        print(f"{key}={value}")
    print("PASS — exact integrals, CRT, sieve budgets, density constants, and TeX comparison")
    build_info = build() if args.build else None
    if build_info:
        print(
            f"PDF PASS — {build_info['pages']} pages, "
            f"{build_info['warnings']} warnings, {build_info['errors']} errors, "
            f"SHA-256 {build_info['pdf_hash']}"
        )
    output = args.output
    if args.build and output is None:
        output = ROOT / "verification_report.md"
    if output:
        write_report(output, constants, matched_rows, args.check_sources, build_info)
        print(f"Report written — {output.name}")


if __name__ == "__main__":
    main()
