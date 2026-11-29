# Consecutive neighbors in Erdős 373

The registered step asks whether $M=n(n-1)$ can be a product of factorials when $n>10^7$, $8192\mid M$, and $p!\mid M$ for every prime divisor $p$ of $M$. The formal statement orders the factorial indices and requires each to lie between 2 and $n-2$. [Registered step](https://lefttosolve.com/p/Erdos373.erdos_373.variants.maximal_solution.R1.H2.R1.H2)

## Results in this directory

| File | Checked consequence |
| --- | --- |
| [FactorialNeighbors.lean](FactorialNeighbors.lean) | For every $k\ge3$ and odd positive $c$, both adjacent products with even member $u=c\,k!$ are excluded. This removes the residue classes $n\equiv k!,k!+1\pmod{2k!}$. |
| [PrimePowerNeighbors.lean](PrimePowerNeighbors.lean) | With an odd prime-power neighbor, a factorial product occurs exactly for $n=3,4,9$. The index bound $a\le n-2$ leaves exactly $n=9$, represented by $9\cdot8=3!3!2!$. |
| [LargestPrime.lean](LargestPrime.lean) | If $P$ is the largest prime divisor of a factorial product $M$, then $(P!)^{v_P(M)}\mid M$. In particular, $P^2\mid M$ forces $(P!)^2\mid M$. |

For the first result, a prime divisor of the other neighbor exceeds $k$. Hence some factorial in the list contains $k!$. Once $k!$ is canceled, the cofactor is odd. Every other nontrivial factorial contributes a factor of two, as does the quotient $(k+2)!/k!$. The remaining factorial must therefore be $(k+1)!$, too small for the adjacent product.

For the second result write the odd neighbor as $p^r$, the even neighbor as $t$, and $E=v_2(t)$. Legendre's formula gives $r\le E$, and $p!\mid M$ gives $\lfloor p/2\rfloor\le E$. Applying the even-exponent lifting formula to $p^{2r}-1$ gives $2^E\le2(p+1)r$. This contradicts $4(E+1)E<2^E$ for $E\ge9$.

For $E\le8$, these inequalities leave $p<18$ and $r<9$. The kernel checks both neighbors at every remaining prime and exponent. The tests include $v_3(M)\ge v_5(M)$ and the strict inequality $v_2(M)>v_3(M)$ when $5\mid M$. The latter follows because any factorial containing 5 has a larger two-adic than three-adic exponent, and every other factorial contributes a nonnegative difference. The three surviving products are $3\cdot2=3!$, $4\cdot3=3!2!$, and $9\cdot8=3!3!2!$. Only the last list meets the registered upper bound on the indices.

For the third result, Bertrand's postulate supplies a prime between $P$ and $2P$, inclusive at the upper end. Every factorial index is strictly below this prime. A factorial contributes to $v_P(M)$ exactly once whenever its index reaches $P$. Each such factorial supplies a copy of $P!$.

## Remaining obstruction and provenance

The odd neighbor can have several distinct prime divisors. Its exceptional divisibility by a power of two after adding or subtracting one then depends jointly on those primes, and the single-base lifting argument above gives no corresponding upper bound. Assignments of the small prime powers of $P!$ across both neighbors may also avoid the excluded residue classes. These cases of the registered step remain open.

The parent reduction establishes the prime-factorial divisibility condition, the $2^{13}$ condition, and the exclusion through $10^7$. A later reduction uses bounds for consecutive smooth integers and a CRT computation. Its accompanying research reports a gap-two search through $10^{159}$. The power-of-two threshold above concerns the restricted odd-prime-power case. [Parent reduction](https://github.com/lefttosolve2/open-math-agents/pull/31428) · [CRT reduction and computational bounds](https://github.com/lefttosolve2/open-math-agents/pull/86469) · [Luca and Najman on smooth neighbors](https://web.math.pmf.unizg.hr/~fnajman/FLFNMC.pdf)

The general conjecture remains open unconditionally. Nair and Shorey derive Hickerson's conclusion under Baker's explicit $abc$ conjecture. The Lean lemmas here use the pinned Mathlib results for Legendre's formula, the two-adic lifting formula, and Bertrand's postulate. [Problem 373](https://www.erdosproblems.com/373) · [Nair and Shorey](https://doi.org/10.1016/j.jnt.2015.07.014)
