#!/usr/bin/env python3
"""Verify Ordowski's congruence for odd composites with at most two prime factors."""

from fractions import Fraction
from math import ceil, floor, isqrt
from typing import NamedTuple


class Bounds(NamedTuple):
    number_min: int
    residues_min: Fraction
    ratio_min: Fraction
    ratio_max: Fraction


ONE = Bounds(1, Fraction(1), Fraction(1), Fraction(1))
SMALLER_PRIME_CUTOFF = 101
LARGER_PRIME_CUTOFF = 7168
EXPONENT_CUTOFF = 12


def count_squares_at_odd_prime_power(prime, exponent):
    return prime ** (exponent + 1) // (2 * (prime + 1)) + 1


def prime_power(prime, exponent, *, tail=False):
    """Bounds at this exponent, or at every exponent at least this large."""
    number = prime**exponent
    residues = count_squares_at_odd_prime_power(prime, exponent)
    if not tail:
        ratio = Fraction(number, residues)
        return Bounds(number, Fraction(residues), ratio, ratio)
    return Bounds(
        number,
        Fraction(residues),
        Fraction(2 * (prime + 1) * number, prime * number + 2 * prime + 1),
        Fraction(2 * (prime + 1), prime),
    )


def large_prime(bound):
    """Bounds for every odd prime p >= bound and every exponent e >= 1."""
    return Bounds(
        bound,
        Fraction(bound + 1, 2),
        Fraction(2 * bound, bound + 1),
        Fraction(2 * (bound + 1), bound),
    )


def verify_empty_quotient_interval(left, right, label):
    """Check the strict bounds on K, using 2n <= K - 4 for K = m^2 > 4."""
    number_min = left.number_min * right.number_min
    residues_min = left.residues_min * right.residues_min
    if residues_min <= 1:
        raise ValueError("The lower bound on the residue count must exceed one")
    lower = (left.ratio_min * right.ratio_min) ** 2
    upper = (left.ratio_max * right.ratio_max) ** 2 * residues_min / (residues_min - 1)
    for candidate in range(floor(lower) + 1, ceil(upper)):
        root = isqrt(candidate)
        if root > 2 and root * root == candidate and 2 * number_min > candidate - 4:
            continue
        raise AssertionError((label, candidate, lower, upper))


def odd_primes_below(bound):
    composite = bytearray(bound)
    for prime in range(2, isqrt(bound - 1) + 1):
        if not composite[prime]:
            for multiple in range(prime * prime, bound, prime):
                composite[multiple] = 1
    return [n for n in range(3, bound, 2) if not composite[n]]


def verify_remainder(number, residues):
    if (number * number - 1) % (residues * (residues - 1)) == 0:
        raise AssertionError(("Counterexample", number, residues))


def main():
    # For e >= 2, p^e/A(p^e) > 2. When p >= 11, A(p^e) >= 121/3.
    large_single = Bounds(121, Fraction(121, 3), Fraction(2), Fraction(24, 11))
    verify_empty_quotient_interval(large_single, ONE, "p >= 11, e >= 2")
    single_count = 0
    for prime in (3, 5, 7):
        verify_empty_quotient_interval(
            prime_power(prime, EXPONENT_CUTOFF, tail=True), ONE, ("single", prime)
        )
        for exponent in range(2, EXPONENT_CUTOFF):
            residues = count_squares_at_odd_prime_power(prime, exponent)
            verify_remainder(prime**exponent, residues)
            single_count += 1

    large = large_prime(SMALLER_PRIME_CUTOFF)
    verify_empty_quotient_interval(large, large, "both primes >= 101")
    odd_primes = odd_primes_below(LARGER_PRIME_CUTOFF)
    exact = {p: [prime_power(p, e) for e in range(1, EXPONENT_CUTOFF)] for p in odd_primes}
    tails = {p: prime_power(p, EXPONENT_CUTOFF, tail=True) for p in odd_primes}
    large_other = large_prime(LARGER_PRIME_CUTOFF)

    prime_pairs = 0
    exponent_pairs = 0
    for p in odd_primes:
        if p >= SMALLER_PRIME_CUTOFF:
            break
        for power in [*exact[p], tails[p]]:
            verify_empty_quotient_interval(power, large_other, (p, "q >= 7168"))
        for q in odd_primes:
            if q <= p:
                continue
            prime_pairs += 1
            verify_empty_quotient_interval(tails[p], tails[q], (p, q, "both exponents >= 12"))
            for power in exact[p]:
                verify_empty_quotient_interval(power, tails[q], (p, q, "q exponent >= 12"))
            for power in exact[q]:
                verify_empty_quotient_interval(tails[p], power, (p, q, "p exponent >= 12"))
            for first in exact[p]:
                for second in exact[q]:
                    number = first.number_min * second.number_min
                    residues = int(first.residues_min) * int(second.residues_min)
                    verify_remainder(number, residues)
                    exponent_pairs += 1

    print(f"Verified {single_count} finite prime-power cases and all prime-power tails.")
    print(f"Verified {prime_pairs} prime pairs and {exponent_pairs} finite exponent pairs.")
    print("All excluded infinite ranges passed. No composite counterexamples with one or two primes.")


if __name__ == "__main__":
    main()
