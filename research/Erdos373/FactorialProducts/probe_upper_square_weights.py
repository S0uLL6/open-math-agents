"""Find residual seven-prime supports with a short weighted index route.

This script is exploratory. It uses exact integer comparisons up to 255.
A proof for larger indices and a Lean replay of the small comparisons are
required before using the reported supports in the registered problem.
"""
from math import factorial, isqrt, prod

CORES = (
    ((5, 7, 11, 13, 17, 19), 3, 61),
    ((5, 7, 11, 17, 19, 23), 2, 29),
    ((5, 7, 11, 13, 19, 23), 5, 61),
    ((5, 7, 11, 13, 17, 23), 4, 59),
)
EXACT = {
    (5, 7, 11, 13, 17, 19, 23), (5, 7, 11, 13, 17, 19, 29),
    (5, 7, 11, 13, 17, 23, 29), (5, 7, 11, 13, 19, 23, 29),
    (5, 7, 11, 13, 17, 19, 31), (5, 7, 11, 13, 17, 23, 31),
    (5, 7, 11, 13, 17, 29, 31),
}


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def valuation(n, p):
    count = 0
    while n:
        n //= p
        count += n
    return count


def weight(a, support):
    return prod(p ** valuation(a, p) for p in support)


def main():
    primes = [p for p in range(5, 83) if prime(p)]
    candidates = set(EXACT)
    feasible = set()
    for support, m, threshold in CORES:
        for p in primes:
            if p in support:
                continue
            extension = tuple(sorted((*support, p)))
            candidates.add(extension)
            if p >= threshold:
                feasible.add(extension)
        # If a<r the extra valuation is zero. Otherwise a<256<r^2, so
        # r^v_r(a!) <= a^floor(a/threshold), uniformly over r>=threshold.
        assert all(
            (weight(a, support) * a ** (a // threshold)) ** (m + 2)
            <= 2 ** (2 * m * valuation(a, 2)) * factorial(a)
            for a in range(2, 256)
        )
    assert len(candidates) == 54
    assert len(feasible) == 29
    print(f"{len(feasible)} short-weight candidates, {len(candidates - feasible)} other supports")
    for support in sorted(candidates - feasible):
        print(*support)


if __name__ == "__main__":
    main()
