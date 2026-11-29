# Erdős 364, reduction R1 hypothesis H3

The Left to Solve step asks for exclusion of a triple starting at any
$n \equiv 7,27,35 \pmod{36}$. The merged proofs of R1.H1 and R1.H2
already rule out all other residue classes. Proving H3 would therefore
settle the original open Erdős–Mollin–Walsh conjecture.

## Bound for prime-power midpoints

Suppose $k>0$ and both $2^k-1$ and $2^k+1$ are powerful. If $k$
is odd, apply lifting the exponent to $(-2)^k-1$ at the prime $3$.
If $k$ is even, apply it to $4^{k/2}-1$ at $3$. In either case
$3\mid k$. Then the following simple prime factors force more
divisibility by the same lifting argument. For the negative base,
the difference at exponent $k$ is $2^k-1$ when $k$ is even and
$-(2^k+1)$ when $k$ is odd.

| Divisor of $k$ already forced | Difference | Prime of valuation one |
| --- | --- | --- |
| $3$ | $2^3-1$ | $7$ |
| $7$ | $(-2)^7-1$ | $43$ |
| $7$ | $2^7-1$ | $127$ |
| $21$ | $2^{21}-1$ | $337$ |
| $21$ | $(-2)^{21}-1$ | $5419$ |
| $127$ | $2^{127}-1$ | $2^{127}-1$ |

It follows that $3\cdot 7\cdot43\cdot127\cdot337\cdot5419\cdot(2^{127}-1)\mid k$.
This excludes every triple with midpoint $2^k$ for
$0<k<35632801824440578711277436434238343750272549113661$.
The Lean file `PowerOfTwo.lean` implements the argument with
Mathlib's lifting lemma and a Lucas primality certificate extracted
from the repository's accepted `proofs/oeis-a180710.lean`.
It compiled against the pinned versions with one worker and a hard
4 GiB address-space cap. The two headline theorems use only the
axioms listed in `AXIOMS.txt`.
The final corollary applies to any prime-power midpoint $p^k$ in
the exact H3 residue classes. These classes force $n+1$ even, so
$p=2$. The prime-divisor chain is adapted from the linked
MathOverflow discussion.

## Remaining problem

The exact H3 requires all starting points in the three residue classes.
The bound only applies to prime-power midpoints. Even for $2^k$,
the argument leaves multiples of the displayed product.
Primitive divisors supplied by Bang–Zsigmondy can have valuation
at least two, so their existence alone does not give further forced
prime divisors of the exponent.

In the general square-times-cube representation $n_i = u_i^2 v_i^3$,
the $v_i$ can be taken squarefree and pairwise coprime in these
residue classes. One concrete missing step is to exclude solutions of
$u_1^2v_1^3-u_0^2v_0^3=u_2^2v_2^3-u_1^2v_1^3=1$ uniformly over
all such kernels. A sieve using finitely many primes leaves candidates
in each H3 class. At each additional prime $p\ge 5$, prescribe
$n+1\equiv0\pmod{p^2}$ and combine these prescriptions with the
class modulo $36$ by the Chinese remainder theorem.

## Sources

- [Original problem #364](https://www.erdosproblems.com/364)
- [Exact Left to Solve step](https://lefttosolve.com/p/Erdos364.erdos_364.R1.H3)
- [MathOverflow discussion of the prime-divisor chain](https://mathoverflow.net/questions/395153/the-smallest-solution-to-22k-1-textpowerful)
- [Related work on primitive divisors and Wieferich primes](https://www.erdosproblemaday.com/report/936)
