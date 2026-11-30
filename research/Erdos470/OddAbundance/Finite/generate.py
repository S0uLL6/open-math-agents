"""Generate bounded kernel-checkable prime-pair blocks (requires SymPy)."""
import argparse
from functools import cache
from pathlib import Path

from sympy import factorint, isprime


@cache
def certificate(p):
    """Find the prime factors of p-1 and a Lucas witness for p."""
    factors = sorted((int(q), int(e)) for q, e in factorint(p - 1).items())
    a = next(a for a in range(2, p) if pow(a, p - 1, p) == 1 and
             all(pow(a, (p - 1) // q, p) != 1 for q, _ in factors))
    return a, factors


def pair(j):
    t = 2 * j + 3
    s = 2 * t * t - 1
    for d in range(1, s, 2):
        u = s - d
        v, remainder = divmod(s * s, u)
        p = s + u
        q = s + v
        if remainder and u < v and v % 2 == 0 and isprime(p) and isprime(q):
            return d, p, q
    raise ValueError(f"No candidate found for t={t}")


def join(terms):
    if len(terms) == 1:
        return terms[0]
    middle = len(terms) // 2
    return f"(join {join(terms[:middle])} {join(terms[middle:])})"


def write_block(directory, a, b):
    lines = ["module", "public import PairLucas", "", "public section",
             "namespace Erdos470PrimePairs.Finite", "",
             "set_option maxRecDepth 8192", "set_option maxHeartbeats 8000000", ""]
    known = set()

    def prove_prime(p):
        if not 1 < p < 2**40:
            raise ValueError(f'Prime {p} exceeds the supported certificate width')
        if p in known:
            return
        if p <= 97:
            lines.append(f"private theorem p{p} : Nat.Prime {p} := by norm_num")
        else:
            a, factors = certificate(p)
            for q, _ in factors:
                prove_prime(q)
            term = ".nil"
            for q, _ in reversed(factors):
                term = f"(.cons p{q} {term})"
            checker = ("certified_prime" if p < 2**32 else
                       f"certified_prime_with_fuel (fuel:={p.bit_length()})")
            lines.append(f"private theorem p{p} : Nat.Prime {p} :=\n"
                         f"  {checker} (a:={a}) (f:={factors}) {term} (by decide +kernel)")
        known.add(p)

    rows = []
    for j in range(a, b):
        d, p, q = pair(j)
        prove_prime(p)
        prove_prime(q)
        lines.append(f"private theorem row{j} : Covered {j} {j+1} :=\n"
                     f"  one (certified_pair (j:={j}) (d:={d}) p{p} p{q} (by decide +kernel))")
        rows.append(f"row{j}")
    name = f"PairBlock{a:05}"
    lines.extend(["", f"theorem block{a} : Covered {a} {b} :=", f"  {join(rows)}",
                  "", "end Erdos470PrimePairs.Finite", ""])
    (directory / (name + '.lean')).write_text('\n'.join(lines))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('count', type=int, help='number of odd centers, starting with t=3')
    parser.add_argument('out', type=Path)
    parser.add_argument('--start', type=int, default=0, help='first aligned block to regenerate')
    parser.add_argument('--size', type=int, default=128, help='maximum rows per block')
    args = parser.parse_args()
    if args.count <= 0 or args.size <= 0:
        parser.error('count and block size must be positive')
    if not 0 <= args.start < args.count or args.start % args.size:
        parser.error('start must be an aligned block boundary below count')
    args.out.mkdir(parents=True, exist_ok=True)
    for a in range(args.start, args.count, args.size):
        write_block(args.out, a, min(a + args.size, args.count))

    starts = list(range(0, args.count, args.size))
    names = [f"PairBlock{a:05}" for a in starts]
    aggregate = ["module", *[f"public import {name}" for name in names], "",
                 "public section", "namespace Erdos470PrimePairs.Finite", ""]
    aggregate.extend([
        f"theorem finite_centers : Covered 0 {args.count} :=",
        f"  {join([f'block{a}' for a in starts])}",
        "",
        f"theorem finite_odd_range {{t : ℕ}} (lower : 1<t) (odd : Odd t) (upper : t≤{2*args.count+1}) :",
        "    PairAt (2*t^2-1) := by",
        "  obtain ⟨k,hk⟩ := odd",
        f"  have bound : k-1<{args.count} := by omega",
        "  have pair := finite_centers (j:=k-1) (Nat.zero_le _) bound",
        "  have e : 2*(k-1)+3=t := by omega",
        "  simpa only [center,e] using pair",
        "",
        "#print axioms finite_odd_range",
        "",
        "end Erdos470PrimePairs.Finite",
        "",
    ])
    (args.out / 'FiniteRange.lean').write_text('\n'.join(aggregate))
