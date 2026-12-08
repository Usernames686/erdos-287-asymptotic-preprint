#!/usr/bin/env python3
"""Exact rational certificates for the 3 log M and 3.1 log M seam bounds."""

from fractions import Fraction
from math import factorial, isqrt
from functools import lru_cache


LOG_TERMS = 26
LOG_WIDTH = Fraction(1, 10**19)
N_VALUES = (2, 4, 8, 16, 32, 52, 104, 208, 416, 832, 1664, 1856)


def floor_log2_ratio(value):
    exponent = value.numerator.bit_length() - value.denominator.bit_length()
    if exponent >= 0:
        if value < 2**exponent:
            exponent -= 1
    elif value < Fraction(1, 2 ** (-exponent)):
        exponent -= 1
    return exponent


@lru_cache(maxsize=None)
def log_bounds(value):
    """Rational bounds for ln(value), with a power-of-two reduction."""
    value = Fraction(value)
    if value <= 0:
        raise ValueError("logarithm input must be positive")
    exponent = floor_log2_ratio(value)
    reduced = value / (
        2**exponent if exponent >= 0 else Fraction(1, 2 ** (-exponent))
    )

    def unit_log(argument):
        z = (argument - 1) / (argument + 1)
        z_squared = z * z
        term = z
        partial = Fraction(0)
        for index in range(LOG_TERMS):
            partial += 2 * term / (2 * index + 1)
            term *= z_squared
        remainder = 2 * term / ((2 * LOG_TERMS + 1) * (1 - z_squared))
        return partial, partial + remainder

    log_two = unit_log(Fraction(2))
    log_reduced = unit_log(reduced)
    if exponent >= 0:
        lower = exponent * log_two[0] + log_reduced[0]
        upper = exponent * log_two[1] + log_reduced[1]
    else:
        lower = exponent * log_two[1] + log_reduced[0]
        upper = exponent * log_two[0] + log_reduced[1]
    assert upper - lower < LOG_WIDTH
    return lower, upper


def exact_subset_sum_counts(limit):
    sums = {Fraction(0)}
    counts = []
    for denominator in range(1, limit + 1):
        prior = tuple(sums)
        sums.update(value + Fraction(1, denominator) for value in prior)
        counts.append(len(sums))
    return counts


def primes_up_to(limit):
    flags = bytearray(b"\x01") * (limit + 1)
    flags[:2] = b"\x00\x00"
    for prime in range(2, isqrt(limit) + 1):
        if flags[prime]:
            start = prime * prime
            flags[start : limit + 1 : prime] = bytes(
                (limit - start) // prime + 1
            )
    return [value for value in range(2, limit + 1) if flags[value]]


def verify_high_prime_power_bound(start, endpoint):
    """Certify psi(y)-theta(y) < 1.3 sqrt(y) through endpoint."""
    events = {}
    for prime in primes_up_to(isqrt(endpoint)):
        power = prime * prime
        while power <= endpoint:
            events.setdefault(power, []).append(prime)
            power *= prime

    delta_upper = Fraction(0)
    for power in sorted(events):
        if power <= start:
            for prime in events[power]:
                delta_upper += log_bounds(Fraction(prime))[1]
    checks = 1
    assert delta_upper * delta_upper < Fraction(169 * start, 100)

    for power in sorted(events):
        if power <= start:
            continue
        for prime in events[power]:
            delta_upper += log_bounds(Fraction(prime))[1]
        assert delta_upper * delta_upper < Fraction(169 * power, 100)
        checks += 1

    return checks


def valid_layer_coefficients(c, t_min, counts):
    status = []
    for k in range(8, 13):
        left = log_bounds(Fraction(t_min, k))[0]
        right = log_bounds(Fraction(counts[k - 2]))[1]
        status.append((k, left > right))
    return status


def bound_with_negative_endpoint_discard(c, t_min, k, counts):
    d = [log_bounds(Fraction(value))[1] for value in counts]
    increments = [d[0]] + [d[index] - d[index - 1] for index in range(1, k - 1)]
    d_plus = sum((increments[index - 1] / index for index in range(1, k)), Fraction())
    layer_log_lower = log_bounds(Fraction(t_min, k))[0]
    additive = (
        log_bounds(Fraction(6))[1]
        + log_bounds(Fraction(1) + log_bounds(Fraction(t_min))[1])[1]
    )
    return (
        c * Fraction(1017, 1000) * d_plus / layer_log_lower
        + c * additive / t_min
        + c * Fraction(13, 10 * isqrt(t_min))
    )


def exponent_bound(c, t_min, k, counts, tail_constant):
    d = [log_bounds(Fraction(value))[1] for value in counts]
    d_k = sum(
        (d[index - 1] / (index * (index + 1)) for index in range(1, k)),
        Fraction(),
    )
    layer_log_lower = log_bounds(Fraction(t_min, k))[0]
    additive = (
        log_bounds(Fraction(6))[1]
        + log_bounds(Fraction(1) + log_bounds(Fraction(t_min))[1])[1]
    )
    return (
        c
        * Fraction(1017, 1000)
        * (Fraction(1, k) + d_k / layer_log_lower)
        + c * additive / t_min
        + c * tail_constant / isqrt(t_min)
    )


def main():
    counts = exact_subset_sum_counts(12)
    assert counts == list(N_VALUES)
    print("N_1..N_12 exact subset-sum counts: passed")

    log_two_lower = log_bounds(Fraction(2))[0]
    assert log_two_lower > Fraction(693, 1000)
    x_minimum = Fraction(2295)
    assert 3312 * Fraction(693, 1000) > x_minimum
    print("log M > 2295 for every M >= 2^3312: passed")

    t_three = 6885
    t_31 = 7114
    assert t_three > 12**2
    assert log_bounds(Fraction(7344))[1] < 9
    assert log_bounds(Fraction(6885))[1] < 9
    assert log_bounds(Fraction(6885))[0] > 8
    assert log_bounds(Fraction(9))[0] > 2
    assert 2295 - 9 > 11
    assert log_bounds(Fraction(1) + log_bounds(Fraction(7344))[1])[1] < Fraction(t_three, 1000)
    assert log_bounds(Fraction(6))[0] > 1
    assert 4 * (2295 - 9) > Fraction(104, 100) * Fraction(16, 5) * 2295
    assert Fraction(2295**2, 8) > Fraction(16, 5) * 2295
    assert sum((Fraction(10**index, factorial(index)) for index in range(11)), Fraction()) > 10372
    print("v <= 3, and all auxiliary-prime layers lie above sqrt(T): passed")
    finite_checks = verify_high_prime_power_bound(t_three, 100000)
    assert Fraction(1427, 1000) ** 2 / 100000 < Fraction(169, 100) / t_three
    print(
        "psi(T)-theta(T) < 13/10 sqrt(T) through 100000 at",
        finite_checks,
        "exact start/breakpoint checks: passed",
    )
    print("Rosser tail bound is dominated after T = 100000: passed")

    d = [log_bounds(Fraction(value))[1] for value in counts]
    d7 = sum((d[index - 1] / (index * (index + 1)) for index in range(1, 8)), Fraction())
    assert d7 < Fraction(1183, 1000)
    assert Fraction(t_three, 8) > counts[6]
    assert log_bounds(Fraction(t_three, 8))[0] > log_bounds(Fraction(counts[6]))[1]
    print("D_7 < 1183/1000 and the merged theta(T/8) coefficient is positive: passed")

    candidates = (
        (Fraction(3), t_three),
        (Fraction(31, 10), t_31),
        (Fraction(16, 5), 7344),
    )
    bounds = {}
    for c, t_min in candidates:
        status = valid_layer_coefficients(c, t_min, counts)
        assert tuple(positive for _, positive in status) == (True, True, True, False, False)
        print("c =", str(c), "positive merged coefficients k=8..12:", status)
        for k, positive in status:
            if not positive:
                continue
            bound = exponent_bound(
                c, t_min, k, counts, Fraction(13, 10)
            )
            bounds[(c, k)] = bound

    assert bounds[(Fraction(3), 8)] < Fraction(49, 50)
    assert bounds[(Fraction(3), 8)] < Fraction(965, 1000)
    assert bounds[(Fraction(31, 10), 8)] < Fraction(993, 1000)
    assert bounds[(Fraction(31, 10), 9)] < Fraction(994, 1000)
    assert bounds[(Fraction(31, 10), 10)] > 1
    assert bound_with_negative_endpoint_discard(
        Fraction(3), t_three, 11, counts
    ) < Fraction(995, 1000)
    assert bound_with_negative_endpoint_discard(Fraction(3), t_three, 12, counts) > 1
    for k in (11, 12):
        assert bound_with_negative_endpoint_discard(
            Fraction(31, 10), t_31, k, counts
        ) > 1
    for k in (8, 9, 10):
        assert bounds[(Fraction(16, 5), k)] > 1
    for k in (11, 12):
        assert bound_with_negative_endpoint_discard(
            Fraction(16, 5), 7344, k, counts
        ) > 1
    assert exponent_bound(
        Fraction(3), 100000, 8, counts, Fraction(1427, 1000)
    ) < Fraction(78, 100)
    assert exponent_bound(
        Fraction(31, 10), 100000, 8, counts, Fraction(1427, 1000)
    ) < Fraction(81, 100)
    assert exponent_bound(
        Fraction(31, 10), 100000, 9, counts, Fraction(1427, 1000)
    ) < Fraction(81, 100)
    print("c=3, k=8 gives E < M^(49/50): passed")
    print("c=3.1, k=8 gives E < M^(993/1000), k=9 gives E < M^(994/1000): passed")
    print("k=11 at c=3 has a weaker < 995/1000 bound after discarding its negative endpoint: passed")
    print("k=10..12 do not improve the c=3.1 endpoint bound: passed")
    print("c=3.2 is not closed by this uniform Rosser certificate: confirmed")

    assert log_bounds(Fraction(14228))[1] * Fraction(31, 10) / 7114 < Fraction(1, 200)
    assert log_bounds(Fraction(13770))[1] / 2295 < Fraction(1, 100)
    assert log_bounds(Fraction(14229))[1] < 10
    assert log_bounds(Fraction(14229))[0] > 1
    assert Fraction(10, 2295) < Fraction(1, 200)
    assert Fraction(993, 1000) + Fraction(1, 200) < 1
    assert Fraction(994, 1000) + Fraction(1, 200) < 1
    print("the Rosser tail and 2 T absorption leave positive exponents for c=3.1: passed")

    assert log_bounds(Fraction(6 * 2295))[1] < 20
    assert log_bounds(Fraction(6 * 2295))[0] > 1
    assert Fraction(49, 50) + Fraction(1, 100) == Fraction(99, 100)
    assert log_bounds(Fraction(7 * 2295))[1] < 10
    assert log_bounds(Fraction(7 * 2295))[0] > 1
    assert log_bounds(Fraction(13770))[0] > 1
    assert Fraction(993, 1000) + Fraction(1, 200) == Fraction(998, 1000)
    print("2 T E < M^(99/100) for c=3 and < M^(998/1000) via k=8 for c=3.1: passed")

    assert log_bounds(Fraction(1199, 1000))[0] > Fraction(9, 50)
    assert Fraction(3 * 2295, 1) / (Fraction(5, 2) * 2295 + 1) > Fraction(1199, 1000)
    assert Fraction(33553, 800000) + Fraction(5479, 1820000) < Fraction(9, 200)
    assert log_bounds(Fraction(6885))[1] < 10
    assert Fraction(10, 2295) < Fraction(1, 100)
    assert 1 + log_bounds(Fraction(6885))[1] < Fraction(2295, 100)
    assert Fraction(3, 6881) + Fraction(25, 9801) + Fraction(1, 200000) < Fraction(3, 1000)
    assert Fraction(45**16, factorial(16)) > 10**13
    assert Fraction(2295) > 100
    assert Fraction(9 * 2300**2, 10**13) < Fraction(1, 200000)
    exp_upper = sum((Fraction(1, factorial(index)) for index in range(6)), Fraction()) + Fraction(1, 600)
    assert exp_upper < 3
    assert Fraction(9, 50) - Fraction(3, 1000) - Fraction(9, 200) > Fraction(3, 25)
    print("monotonicity endpoint checks for all exponent and error terms: passed")
    print("new no-spacing lower bound improves the old six-window bound by > 0.12/log M: passed")
    print("All arithmetic checks passed; no floating-point operations were used.")


if __name__ == "__main__":
    main()
