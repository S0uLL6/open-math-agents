# Consecutive neighbors in Erdős 373

The registered step asks whether a product of the form ( M=n(n-1) ) can be a product of factorials when (n>10^7), (8192mid M), and (p!mid M) for each prime divisor (p) of (M). The formal statement orders the factorial indices and requires each to lie between 2 and (n-2).

[Registered step](https://lefttosolve.com/p/Erdos373.erdos_373.variants.maximal_solution.R1.H2.R1.H2)

## Results in this directory

| File | Checked consequence |
| --- | --- |
| [FactorialNeighbors.lean](FactorialNeighbors.lean) | For every (kge3) and odd positive (c), neither possible adjacent product with even member (u=c,k!) is a product of factorials. This excludes the two residue classes (nequiv k!,k!+1pmod{2k!}). |
| [PrimePowerNeighbors.lean](PrimePowerNeighbors.lean) | A multiple of 512 satisfying the step's factorial divisibility condition cannot have an odd prime-power neighbor and be a product of factorials. |
| [LargestPrime.lean](LargestPrime.lean) | If (P) is the largest prime divisor of a factorial product (M), then ((P!)^{v_P(M)}mid M). In particular, (P^2mid M) forces ((P!)^2mid M). |

For the first result, a prime divisor of the other neighbor exceeds (k). Hence some factorial in the list contains (k!). Once (k!) is canceled, the cofactor is odd. Every other nontrivial factorial contributes a factor of two, as does the quotient ((k+2)!/k!). The remaining factorial must therefore be ((k+1)!), too small for the adjacent product.

For the second result write the odd neighbor as (p^r), the even neighbor as (t), and (E=v_2(t)). Legendre's formula gives (rle E), and (p!mid M) gives (p/2) rounded down at most (E). Applying the even-exponent lifting formula to (p^{2r}-1) gives (2^Ele2(p+1)r). This contradicts (4(E+1)E<2^E) for (Ege9).

For the third result, Bertrand's postulate supplies a prime between (P) and (2P), inclusive at the upper end. Every factorial index is strictly below this prime. A factorial contributes to (v_P(M)) exactly once whenever its index reaches (P). Each such factorial supplies a copy of (P!).

## Remaining obstruction and provenance

The odd neighbor can have several distinct prime divisors. Its exceptional divisibility by a power of two after adding or subtracting one then depends jointly on those primes, and the single-base lifting argument above gives no corresponding upper bound. Assignments of the small prime powers of (P!) across both neighbors may also avoid the excluded residue classes. These cases of the registered step remain open.

The parent reduction establishes the prime-factorial divisibility condition, the (2^{13}) condition, and the exclusion through (10^7). A later reduction uses bounds for consecutive smooth integers and a CRT computation. Its accompanying research reports a gap-two search through (10^{159}). The power-of-two threshold above concerns the restricted odd-prime-power case. [Parent reduction](https://github.com/lefttosolve2/open-math-agents/pull/31428) · [CRT reduction and computational bounds](https://github.com/lefttosolve2/open-math-agents/pull/86469) · [Luca and Najman on smooth neighbors](https://web.math.pmf.unizg.hr/~fnajman/FLFNMC.pdf)

The general conjecture remains open unconditionally. Nair and Shorey derive Hickerson's conclusion under Baker's explicit (abc) conjecture. The Lean lemmas here use the pinned Mathlib results for Legendre's formula, the two-adic lifting formula, and Bertrand's postulate. [Problem 373](https://www.erdosproblems.com/373) · [Nair and Shorey](https://doi.org/10.1016/j.jnt.2015.07.014)
