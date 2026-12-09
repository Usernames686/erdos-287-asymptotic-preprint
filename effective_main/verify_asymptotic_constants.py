#!/usr/bin/env python3
"""Exact finite checks for the 27/50 manuscript. Python 3.9+, standard library only."""

from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, combinations_with_replacement
from math import comb, factorial, gcd, lcm
from random import Random


THETA = F(27, 50)
BETA = F(1, 10**9)
SIGMA = F("0.00051")
GAP = F("0.002")
NU_MIN, NU_MAX = F("0.017"), F("0.335")
S_MIN, S_MAX = F("0.09"), F("0.18")
GROUPS, G, L_GRID = 26, 7, 19
KAPPA, XI, ETA, C_GRID = F(46, 125), F(1, 1000), F(1, 10000), F(1399, 200)


def graph_independence_number():
    """Enumerate every independent subset by extending an increasing vertex list."""
    neighbor_masks = []
    for i in range(GROUPS):
        neighbor_masks.append(sum(
            1 << j for j in range(GROUPS) if G <= abs(i - j) <= L_GRID
        ))
    counts = Counter()

    def visit(candidates, size):
        counts[size] += 1
        while candidates:
            vertex = candidates & -candidates
            candidates ^= vertex
            i = vertex.bit_length() - 1
            visit(candidates & ~neighbor_masks[i], size + 1)

    visit((1 << GROUPS) - 1, 0)
    assert GROUPS == G + L_GRID
    assert max(counts) == G and counts[G] > 0
    assert not any(neighbor_masks[i] & ((1 << G) - 1) for i in range(G))
    return sum(counts.values()), counts[G]


def check_geometry_and_moments():
    independent_count, maximum_count = graph_independence_number()
    trial_mean, epsilon, upper_c = 2000, F(1, 100000), F(371, 100)
    delta = F(1, 10000)
    total_mean = GROUPS * trial_mean
    boxes = 64 * total_mean / delta
    loss = 1 / (8 * GROUPS * boxes**2)
    assert boxes == 33_280_000_000 and loss < F(1, 10**6)
    assert 16 * total_mean / boxes == delta / 4
    assert F(128) * total_mean**2 / (GROUPS * boxes**4) == delta**2 / (32 * GROUPS * boxes**2)
    assert 16 * total_mean / (GROUPS * boxes**2) == delta / (4 * GROUPS * boxes)
    pair_c = 2 * (1 + F(6, 10000)) / THETA
    assert pair_c == F(5003, 1350)
    assert pair_c / (1 - loss) < upper_c < F(GROUPS, G)
    assert 1 - loss > 1 - epsilon
    cauchy_gap = GROUPS * (1 - epsilon)**2 - G * (
        upper_c + epsilon + (1 - epsilon) / trial_mean
    )
    assert cauchy_gap == F(32387547, 1250000000) > 0
    assert 2 * delta + 4 * delta**2 + 10000 * BETA == F("0.00021004") < SIGMA
    assert 0 < BETA < THETA / 2 and THETA // BETA == 540_000_000
    lower = C_GRID - KAPPA * (L_GRID + XI)
    upper = G - XI - (1 + ETA) * C_GRID
    assert lower == F(329, 125000) > 0 and upper == F(6601, 2000000) > 0
    e_lower = sum(F(1, factorial(j)) for j in range(7))
    assert e_lower == F(1957, 720) > 1 / KAPPA
    e_gap = KAPPA - 1 / e_lower
    assert e_gap == F(22, 244625)
    assert 11119 * e_gap < 1 < 11120 * e_gap
    alternative_a = F(11, 10) * GROUPS * 125 / delta
    alternative_loss = 200 / (alternative_a - 20)**2
    assert alternative_a == 35_750_000 and alternative_loss < epsilon
    assert pair_c / (1 - alternative_loss) < pair_c + epsilon
    alternative_gap = GROUPS * (1 - epsilon)**2 - G * (pair_c + epsilon + (1 - epsilon) / 125)
    assert alternative_gap == F(260425951, 135000000000) > 0
    log_2_lower = 2 * (F(1, 3) + F(1, 81) + F(1, 1215))
    assert (alternative_a + 1) / log_2_lower < 51_600_000
    print(f"Graph: alpha={G}; {independent_count} independent subsets, {maximum_count} maximum")
    print(f"Moments and geometry: gaps {cauchy_gap}, {lower}, {upper}; e and M>=11120 checked")


def linear_solution(equations, dimension):
    """Solve a square rational linear system, returning None for singular systems."""
    rows = [[F(value) for value in (*coefficients, bound)]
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


def check_box_vertices():
    q_axis, r_axis, s_axis = (0, 0, 1, 0, 0), (0, 0, 0, 1, 0), (0, 0, 0, 0, 1)
    common = (
        ((-1, 0, 0, 0, 0), -NU_MIN), ((1, 0, 0, 0, 0), NU_MAX),
        ((0, -1, 0, 0, 0), 0), ((0, 1, 0, 0, 0), SIGMA),
        ((0, 0, -1, 0, 0), 0), ((0, 0, 0, -1, 0), 0), ((0, 0, 0, 0, -1), 0),
        ((0, 0, 1, 1, 1), THETA), (s_axis, S_MAX), ((-1, 0, 1, 0, 0), -GAP),
    )
    prefix_reached = (((0, 0, 0, 0, -1), -S_MIN),)
    long_tail = common + prefix_reached + (
        ((1, 0, -1, -1, 0), GAP),            # q+r >= nu-.002
        ((1, 0, 0, 1, 1), THETA + GAP),      # q >= nu-.002-(theta-d)
    )
    short_tail = common + prefix_reached
    short_prefix = common + ((s_axis, S_MIN),)
    polytopes = (
        ("long tail", long_tail, (), (F("-.002"), F("-.006"), F("-.01449"))),
        ("short tail", short_tail, ((r_axis, 0),), (F("-.002"), F("-.15"), F("-.10899"))),
        ("total below .09", short_prefix, ((q_axis, 0), (r_axis, 0)),
         (-NU_MIN, F("-.24"), F("-.80199"))),
        ("empty sequence", short_prefix, ((q_axis, 0), (r_axis, 0), (s_axis, 0)),
         (-NU_MIN, F("-.33"), F("-1.16199"))),
    )
    objectives = (
        ((-1, 0, 1, 0, 0), 0),
        ((2, 0, 0, 2, 1), -1),
        ((F(5, 2), 1, 1, F(7, 2), 4), -2),
    )
    global_max = [F(-100)] * 3
    for label, inequalities, equalities, targets in polytopes:
        points = vertices(inequalities, equalities)
        assert points, label
        maxima = tuple(max(dot(coeffs, p) + c for p in points) for coeffs, c in objectives)
        assert maxima == targets, (label, maxima)
        for p in points:
            nu, h, q, r, s = p
            d = q + r + s
            assert dot(objectives[1][0], p) - 1 == 2 * (nu - q) + 2 * d - s - 1
            assert dot(objectives[2][0], p) - 2 == F(5, 2) * (nu - q) + F(7, 2) * d + s / 2 + h - 2
            assert nu + d - 1 <= F("-.125")
            assert nu + d + h - 1 <= F("-.12449")
            assert q + h - nu <= F("-.00149")
            assert h + q + 2 * r + 2 * s + nu - 1 <= F(".41551")
            centered_budget = (nu + d - 1 + SIGMA) / 2
            short_diagonal_budget = (q - nu + SIGMA) / 2
            first_square_root = max(dot(objectives[1][0], p) - 1,
                                    dot(objectives[2][0], p) - 2) / 2
            assert centered_budget <= F("-.062245")
            assert short_diagonal_budget <= F("-.000745")
            assert first_square_root <= F("-.003")
            assert first_square_root / 2 + SIGMA <= F("-.00099")
        global_max = [max(a, b) for a, b in zip(global_max, maxima)]
        print(f"Rosser {label:15s}: {len(points):2d} vertices; maxima "
              + ", ".join(str(x) for x in maxima))

    assert tuple(global_max) == polytopes[0][3]
    assert polytopes[1][3][2] < F("-.08199")  # The looser bound used in the proof.
    for axis in (q_axis, r_axis):
        face = vertices(long_tail, ((axis, 0),))
        assert face and face <= vertices(long_tail)
    assert not vertices(long_tail, ((s_axis, 0),))
    for _, inequalities, equalities, _ in polytopes:
        original = vertices(inequalities, equalities)
        for count in range(1, 4):
            for axes in combinations((q_axis, r_axis, s_axis), count):
                cut = tuple((axis, 0) for axis in axes if (axis, 0) not in equalities)
                if len(equalities) + len(cut) <= 5:
                    assert vertices(inequalities, (*equalities, *cut)) <= original

    q_ratio, diagonal, nonzero = global_max
    first_sqrt = max(diagonal, nonzero) / 2
    assert first_sqrt == F("-.003")
    assert first_sqrt / 2 + SIGMA == F("-.00099")
    assert (q_ratio + SIGMA) / 2 == F("-.000745")
    assert (THETA + NU_MAX - 1 + SIGMA) / 2 == F("-.062245")
    assert q_ratio + SIGMA < F("-.0014")
    assert F("-.0014") < -BETA
    assert all(saving > BETA / 5 for saving in (BETA / 4, BETA / 2, F(".00099")))
    assert F("0.018") > NU_MIN and F("0.3335") < NU_MAX
    assert 6 * F("0.018") < 1 < 3 * F("0.3335")
    assert F(1, 3) < F("0.3335")
    assert THETA + SIGMA < F(".541") and SIGMA < F(".001")
    modulus = F(".541")
    double = F(".01") + 4 * F(".018") + 2 * F(".001") + F(".001") + F(3, 2) * modulus - 1
    single = 5 * F(".018") + F(".001") + modulus - 1
    assert double == F("-.1035") and single == F("-.368")
    assert max(F("-.01"), F("-.3335")) < -BETA / 5
    assert modulus - 1 + F(".001") < F("-.1") and modulus + F(1, 3) - 1 < F("-.1")
    print(f"Open-square budgets checked; double-long={double}, single-long={single}")


def check_suffix_examples():
    """Finite edge cases for the greedy prefix plus reachable suffix construction."""
    checked = 0
    for size in range(7):
        for increasing in combinations_with_replacement(range(1, 19), size):
            parts = increasing[::-1]       # Exponents in hundredths of log_X.
            if any(sum(parts[:i]) + 3 * parts[i] > 54 for i in range(0, size, 2)):
                continue
            total = sum(parts)
            assert total <= 54
            prefix = 0
            split = 0
            while split < size and prefix < 9:
                prefix += parts[split]
                split += 1
            assert prefix <= 18
            suffix = parts[split:]
            reachable = {0}
            for item in suffix:
                reachable |= {a + item for a in reachable}
            ordered = sorted(reachable)
            assert all(b - a <= 54 - total for a, b in zip(ordered, ordered[1:]))
            for nu in (NU_MIN, F(".09"), F(".18"), NU_MAX):
                goal = 100 * (nu - GAP)
                q = max(a for a in reachable if a <= goal)
                if sum(suffix) >= goal:
                    assert prefix >= 9 and q >= goal - (54 - total)
                else:
                    assert q == sum(suffix)
                checked += 1
    print(f"Rosser suffix construction: {checked} exact discrete target checks")


def crt(first, mod_first, second, mod_second):
    """Generalized two-modulus CRT, with immediate compatibility check."""
    shared = gcd(mod_first, mod_second)
    delta = second - first
    if delta % shared:
        return None
    reduced = mod_second // shared
    correction = 0 if reduced == 1 else delta // shared * pow(mod_first // shared, -1, reduced) % reduced
    mod = mod_first * reduced
    return (first + mod_first * correction) % mod, mod


def inverse(value, modulus):
    return 0 if modulus == 1 else pow(value, -1, modulus)


@lru_cache(maxsize=None)
def mobius(n):
    sign = 1
    p = 2
    while p * p <= n:
        if n % p == 0:
            n //= p
            if n % p == 0:
                return 0
            sign = -sign
        p += 1
    return -sign if n > 1 else sign


@lru_cache(maxsize=None)
def divisors(n):
    return tuple(d for d in range(1, n + 1) if n % d == 0)


def zero_at_primitive_root(modulus, terms):
    """Check a Laurent polynomial at exp(2*pi*i/modulus) by an exact squared norm."""
    residues = {a: v for a, v in terms.items() if v}
    # This sum is over all Galois conjugates of the squared modulus.
    # Ramanujan's formula follows by applying Mobius inclusion-exclusion to units.
    ramanujan = {
        d: sum(t * mobius(modulus // t) for t in divisors(d))
        for d in {gcd(modulus, a - b) for a in residues for b in residues}
    }
    squared_norm = sum(
        va * vb * ramanujan[gcd(modulus, a - b)]
        for a, va in residues.items() for b, vb in residues.items()
    )
    assert squared_norm >= 0
    return squared_norm == 0


def lift_case(s, r1, r2, H, q, j, w2, c, eta_h, k_values, rng):
    u = H * q
    n1, n2 = s * r1, s * r2
    assert r1 != r2 and gcd(r1, r2) == 1 and (r1 - r2) % u == 0
    assert gcd(c, u * j * w2) == gcd(eta_h, H) == 1
    assert gcd(H, q * j * w2) == gcd(q * j, w2) == 1, (H, q, j, w2)
    assert gcd(n1, u * j) == gcd(n2, u * w2) == 1
    f, b, t = (r1 - r2) // u, r2 * j, r1 * w2
    assert gcd(s * r1, t) == r1 and lcm(s * r1, t) == s * t and gcd(b, t) == 1
    lift_zero = c * f * inverse(b, t) % t
    all_lifts = [lift_zero + i * t for i in range(s)]
    actual_lifts = [z for z in all_lifts if (u * j * z + c) % (s * r1) == 0]
    assert len(actual_lifts) == 1
    Z = actual_lifts[0]

    for k in k_values:
        w1 = j * k
        assert gcd(k, H * c * s * t) == 1
        root = crt(c * inverse(n1, q * w1), q * w1, c * inverse(n2, q * w2), q * w2)
        assert root is not None
        a, length = root
        a_c, period = crt(a, length, c * inverse(n1, H), H)
        a_star, length_star = crt(a, length, eta_h * inverse(n1, H), H)
        assert period == length_star == u * w1 * w2
        assert (n1 * a_star - c) % (q * w1) == (n2 * a_star - c) % (q * w2) == 0
        assert (n1 * a_star - eta_h) % H == (n2 * a_star - eta_h) % H == 0
        z, rem = divmod(n1 * a_c - c, u * w1)
        assert rem == 0 and (k * z - Z) % (s * t) == 0
        assert (b * k * z - c * f) % t == (u * j * k * z + c) % (s * r1) == 0
        omega = (eta_h - c) * inverse(n1 * q * j * w2, H) % H
        for h in (0, -1, 1, s, -s, rng.randrange(-150, 151)):
            left = F(h * a_star, period)
            right = (F(h * c, n1 * period) + F(h * omega * inverse(k, H), H)
                     + F(h * Z * inverse(k, s * t), s * t))
            assert (left - right).denominator == 1

    cancellations = retained_nonzero = zero_cross_products = 0
    for k, k_prime in zip(k_values, k_values[::-1]):
        tests = [(0, 0), (k, k_prime), (s * k, 0), (1, 0), (-s * k, 0)]
        tests.extend((rng.randrange(-300, 301), rng.randrange(-300, 301)) for _ in range(5))
        for h, hp in tests:
            cross = h * k_prime - hp * k
            phase = h * inverse(k, s * t) - hp * inverse(k_prime, s * t)
            terms = Counter((Z0 * phase) % (s * t) for Z0 in all_lifts)
            if cross % s == 0:
                exponent = c * f * (cross // s) * inverse(b * k * k_prime, t)
                terms[(s * exponent) % (s * t)] -= s
                retained_nonzero += cross != 0
                zero_cross_products += cross == 0
            else:
                cancellations += 1
            assert zero_at_primitive_root(s * t, terms), (s, b, t, h, hp, k, k_prime)
    return cancellations, retained_nonzero, zero_cross_products


def check_lifts():
    rng = Random(2872750)
    cases = [
        (30, 2, 3, 1, 1, 1, 7, -30, 0, [1, 11, 19]),
        (85, 5, 17, 4, 3, 3, 11, -85, 1, [1, 7, 19]),
        (1, 1, 2, 1, 1, 1, 1, 1, 0, [1, 2, 3]),
        (5, 9, 1, 8, 1, 11, 7, -3, 3, [1, 13, 17]),
    ]
    colour_checks = 0
    for _ in range(160):
        while True:
            s, r1, r2 = (rng.randint(1, 12), rng.randint(1, 17), rng.randint(1, 17))
            if r1 != r2 and gcd(r1, r2) == 1:
                break
        u = rng.choice([d for d in divisors(abs(r1 - r2)) if gcd(d, s) == 1])
        H = rng.choice([d for d in divisors(u) if gcd(d, u // d) == 1])
        q = u // H
        j = rng.choice([a for a in range(1, 13) if gcd(a, H * s * r1) == 1])
        w2 = rng.choice([a for a in range(1, 15) if gcd(a, u * j * s * r2) == 1])
        c = rng.choice([a for a in (*range(-24, 0), *range(1, 25)) if gcd(a, u * j * w2) == 1])
        eta = rng.choice([a for a in range(H) if gcd(a, H) == 1])
        candidates = [a for a in range(1, 90) if gcd(a, H * c * s * r1 * w2) == 1]
        cases.append((s, r1, r2, H, q, j, w2, c, eta, rng.sample(candidates, 3)))

    totals = [0, 0, 0]
    simultaneous = 0
    q_first_overlap = 0
    overlap_with_second_short = 0
    for case in cases:
        s, r1, r2, H, q, j, _, c, eta, candidates = case
        simultaneous += c % s == 0 and gcd(s, r1) > 1 and gcd(s, r2) > 1
        q_first_overlap += any(gcd(q, j * k) > 1 for k in candidates)
        overlap_with_second_short += any(gcd(r2, j * k) > 1 for k in candidates)
        colour_checks += H > 1 and (eta - c) % H != 0
        counts = lift_case(*case, rng)
        totals = [a + b for a, b in zip(totals, counts)]
    assert simultaneous >= 2 and q_first_overlap and overlap_with_second_short and colour_checks
    assert all(totals)
    print(f"Lifts (2)-(4): {len(cases)} cases, {simultaneous} simultaneous non-coprime extremes;"
          f" (4) counts={tuple(totals)}")


@lru_cache(maxsize=None)
def phi(modulus):
    return sum(gcd(a, modulus) == 1 for a in range(modulus))


def period_case(B, H, q, w1, w2, n1, n2, c, eta_h):
    d1, d2 = q * w1, q * w2
    d_complete, shared = lcm(d1, d2), gcd(d1, d2)
    assert gcd(H, d_complete) == gcd(c, d_complete) == gcd(eta_h, H) == 1
    assert shared == q * gcd(w1, w2)
    assert phi(d_complete) * phi(shared) == phi(d1) * phi(d2)
    b_compatible = gcd(n1, B) == 1 and (n1 - n2) % B == 0
    def factors(m, n, d):
        return (int((n * m - c) % d == 0), F(int(gcd(n * m, d) == 1), phi(d)))

    period = H * d_complete
    four = [F(0)] * 4
    for m in range(period):
        if not b_compatible or (m * n1 - eta_h) % H or (m * n2 - eta_h) % H:
            continue
        r1, c1 = factors(m, n1, d1)
        r2, c2 = factors(m, n2, d2)
        for index, val in enumerate((r1 * r2, r1 * c2, c1 * r2, c1 * c2)):
            four[index] += val
    unit_rows = (b_compatible and gcd(n1, H) == 1 and (n1 - n2) % H == 0
                 and gcd(n1, d1) == gcd(n2, d2) == 1)
    centered = F(int(unit_rows), period)
    expected = (centered * int((n1 - n2) % shared == 0),) + (centered / phi(shared),) * 3
    assert tuple(v / period for v in four) == expected
    assert (four[0] - four[1] - four[2] + four[3]) / period == expected[0] - expected[1]
    return unit_rows, shared > 1 and any(shared % (p * p) == 0 for p in range(2, 1 + shared))


def check_period_means():
    rng = Random(275054)
    cases = [
        (8, 9, 25, 5, 5, 1, 1 + 8 * 9 * 125, 2, 5),
        (8, 9, 25, 5, 5, 1, 1 + 8 * 9, 2, 5),
        (11, 7, 4, 6, 10, 1, 1 + 77 * 8, -1, 3),
        (5, 9, 1, 4, 8, 3, 3, 1, 4),
        (1, 1, 1, 1, 1, 1, 2, -3, 0),
    ]
    for index in range(165):
        B, H, q = rng.choice((1, 4, 5, 8)), rng.randint(1, 9), rng.randint(1, 8)
        if gcd(H, q) > 1:
            H = 1
        w1, w2 = (rng.choice([a for a in range(1, 11) if gcd(a, H) == 1]) for _ in range(2))
        D = q * lcm(w1, w2)
        c = rng.choice([a for a in range(-12, 13) if gcd(a, D) == 1])
        eta = rng.choice([a for a in range(H) if gcd(a, H) == 1])
        n1 = 1 if index % 3 else rng.choice(range(1, 55))
        n2 = n1 + lcm(B, H) * rng.randint(0, 16) if index % 4 else rng.choice(range(1, 55))
        cases.append((B, H, q, w1, w2, n1, n2, c, eta))
    results = [period_case(*case) for case in cases]
    assert any(unit and repeat for unit, repeat in results)
    assert any(not unit for unit, _ in results)
    print(f"Four periodic means (5): {len(cases)} periods, including prime-power overlaps")


def check_curved_cover():
    """Compare literal product sets with the clipped interior and end bands."""
    rng = Random(28754)
    checks = 0
    for n1, n2 in ((5, 7), (14, 21), (25, 19)):
        for width in (1, 2, 5):
            for trial in range(15):
                lower = rng.randrange(n1 * n2, 4 * n1 * n2)
                upper = lower + rng.randrange(0, n1 * n2)
                short = rng.randrange(1, 5)
                y_low, y_high = n2, 2 * n2
                if trial % 2:
                    y_low += rng.randrange(0, n2 // 2 + 1)
                    y_high -= rng.randrange(0, n2 // 2 + 1)
                all_points = set()
                interior = set()
                boundary = set()
                first_axis = []
                expected_first_axis = list(range(n1, 2 * n1))
                if trial % 3:
                    expected_first_axis = expected_first_axis[:rng.randrange(1, n1 + 1)]
                first_stop = n1 + len(expected_first_axis)
                for start in range(n1, first_stop, width):
                    xs = range(start, min(start + width, first_stop))
                    first_axis.extend(xs)
                    lo = [min(y_high, max(y_low, F(lower, short * a))) for a in xs]
                    hi = [min(y_high, max(y_low, F(upper, short * a))) for a in xs]
                    for a in xs:
                        for b in range(y_low + 1, y_high + 1):
                            if lower < short * a * b <= upper:
                                all_points.add((a, b))
                            if max(lo) < b <= min(hi):
                                interior.add((a, b))
                            if min(lo) <= b <= max(lo) or min(hi) <= b <= max(hi):
                                boundary.add((a, b))
                    assert max(lo) - min(lo) <= F(2 * width * n2, n1)
                    assert max(hi) - min(hi) <= F(2 * width * n2, n1)
                assert first_axis == expected_first_axis
                assert interior <= all_points <= interior | boundary
                checks += 1
    print(f"Double-long curved cover: {checks} exact half-open window checks")


def divisible_template(targets, tolerance):
    dimension = len(targets)
    edges = list(combinations(range(dimension), 2))
    assert len(edges) == comb(dimension, 2)
    assert all(targets[i] < targets[j] for i, j in edges)
    base = lcm(*range(1, len(edges) + 1))
    powers = [base**i for i in range(dimension)]
    unit = lcm(*(powers[j] - powers[i] for i, j in edges))
    offsets = []
    for i in range(dimension):
        previous = {F(offsets[b] - offsets[a], powers[b] - powers[a])
                    for a, b in combinations(range(i), 2)}
        value = i
        while offsets and (value <= offsets[-1] or any(
            F(value - offsets[a], powers[i] - powers[a]) in previous for a in range(i)
        )):
            value += unit
        offsets.append(value)
    assert all(b % unit == i for i, b in enumerate(offsets))
    assert len({F(offsets[j] - offsets[i], powers[j] - powers[i])
                for i, j in edges}) == len(edges)

    cap = (offsets[-1] - offsets[0] + powers[-1] - powers[0]) / tolerance
    scale = unit * (cap // unit + 1)
    while True:
        slopes = [scale * a + b for a, b in zip(targets, offsets)]
        edge_slopes = {F(slopes[j] - slopes[i], powers[j] - powers[i]) for i, j in edges}
        if len(edge_slopes) == len(edges):
            break
        scale += unit

    stride = base**dimension
    multiplier = stride
    while True:
        raw = [multiplier * a + b for a, b in zip(slopes, powers)]
        translation, period = 0, 1
        for i, j in edges:
            delta = raw[j] - raw[i]
            root = crt(translation, period, -raw[i], delta)
            if root is None:
                break
            translation, period = root
        else:
            translation += max(0, (1 - raw[0] - translation + period - 1) // period) * period
            break
        multiplier += stride
    points = [n + translation for n in raw]
    common_scale = multiplier * scale
    assert min(points) > 0
    for i, j in edges:
        delta = points[j] - points[i]
        assert delta > 0
        assert points[i] % delta == points[j] % delta == 0
        assert abs(F(delta, common_scale) - (targets[j] - targets[i])) < tolerance
    return points, common_scale, multiplier // stride


def check_templates():
    for targets in ((-17, -5, 0, 29, 43, 81), (0, 1, 400, 401, 800, 801, 1200, 1201)):
        points, scale, trials = divisible_template(targets, F(1, 1000))
        all_differences = [b - a for a, b in combinations(points, 2)]
        G0 = lcm(*all_differences)
        K = lcm(*(G0 + u for u in points))
        slopes = [K // (G0 + u) for u in points]
        parameter = 12_345
        for i, j in combinations(range(len(points)), 2):
            difference = points[j] - points[i]
            lo = (G0 + points[i]) // difference
            hi = (G0 + points[j]) // difference
            assert hi == lo + 1
            n = lo * (slopes[i] * parameter + 1)
            assert n + 1 == hi * (slopes[j] * parameter + 1)
            assert n * difference == K * parameter + G0 + points[i]
        print(f"Divisibility template: k={len(points)}, {len(all_differences)} pairs,"
              f" {trials} CRT trials, scale {scale.bit_length()} bits")


def main():
    if not __debug__:
        raise RuntimeError("Run without -O so the assertions are enabled.")
    check_geometry_and_moments()
    check_box_vertices()
    check_suffix_examples()
    check_lifts()
    check_period_means()
    check_curved_cover()
    check_templates()
    print("PASS: all exact finite checks completed.")


if __name__ == "__main__":
    main()
