"""Finite experiment for Erdos385.erdos_385.parts.i.R1.H2.

The independent distance scan checks the least-prime-factor formulation.
It is an experiment, not the Lean proof of the eventual claim.
"""
from collections import Counter
from math import isqrt
import sys


def least_factors(limit: int) -> list[int]:
    factors = list(range(limit + 1))
    for p in range(2, isqrt(limit) + 1):
        if factors[p] == p:
            for j in range(p * p, limit + 1, p):
                if factors[j] == j:
                    factors[j] = p
    return factors


def check(limit: int) -> None:
    factors = least_factors(limit)
    primes = [p for p in range(11, isqrt(limit) + 1) if factors[p] == p]
    witnesses: Counter[int] = Counter()
    failures: list[int] = []
    for n in range(8, limit + 1, 6):
        if factors[n - 3] != n - 3 or factors[n - 1] != n - 1:
            continue

        witness = None
        for p in primes:
            if p * p >= n:
                break
            quotient, remainder = divmod(n, p)
            if remainder and factors[quotient] >= p:
                witness = p
                break
        if witness is None:
            failures.append(n)
            if any(
                factors[n - r] < n - r and factors[n - r] > r
                for r in range(1, min(n - 1, isqrt(n) + 1))
            ):
                raise AssertionError(f"independent witness missed at {n}")
        else:
            witnesses[witness] += 1

    print(f"bound={limit}, twin inputs={len(failures) + witnesses.total()}")
    print(f"exceptions ({len(failures)})={failures}")
    if witnesses:
        print(f"largest least witness={max(witnesses)}")
        print(f"witness counts={sorted(witnesses.items())}")


if __name__ == "__main__":
    check(int(sys.argv[1]) if len(sys.argv) > 1 else 1_000_000)
