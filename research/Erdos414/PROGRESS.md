# Erdős 414 — disjoint orbits of n + τ(n)

The desk assigned `Erdos414.erdos_414.R1.H2`. The required assertion is that the orbit of every integer greater than 200 meets the orbit of 1.

## Logarithmically many disjoint orbits

Let S be any collection of integers from 1 to N whose forward orbits are pairwise disjoint. For X>N, their increasing orbits cross each of the X−N cuts between m and m+1 for N≤m<X. At a fixed cut the crossing sources from the different orbits are distinct. An integer x can be the source of exactly τ(x) cuts in total. Counting the incidences first by cuts and then by sources gives

```
(X−N) |S| ≤ sum_{1≤x≤X} τ(x) = sum_{1≤d≤X} floor(X/d).
```

In each block 2^k≤d<2^(k+1) the last sum contributes at most X. Taking X=2N gives |S|≤2(⌊log₂(2N)⌋+1) for every positive N. The bound applies uniformly at all N.

The exact missing conclusion is that for each n>200 there are i,j with h^[i] n = h^[j] 1. An infinite pair of disjoint orbits is consistent with the logarithmic upper bound, which therefore does not yet establish this conclusion.

## Verification

`OrbitWidth.lean` imports the divisor, iterate, and finite-sum modules directly. Its step is definitionally the same expression as `Erdos414.h` from the registered formal-conjectures source. The kernel accepted `width_at_cut`, `summed_width`, and `logarithmic_width` with only `propext`, `Classical.choice`, and `Quot.sound`. Lean v4.33.1, Mathlib 0df444a360eaa60ab8c11dca51a86af692955474, formal-conjectures 9097e2f90e66d2f6244209cb1c07f7120d17ec53. One worker, one CPU, hard process address-space limit 4 GiB.

Mian and Siddique already give a kernel-checked cut-window certificate for starts below 10^8. The logarithmic packing argument above averages over all cuts in an interval and requires no numerical ledger. [Mian–Siddique, arXiv:2609.22298](https://arxiv.org/abs/2609.22298)

## Uniform early meetings

Set W(N)=2(⌊log₂(2N)⌋+1). In every interval N≤m<2N, N>0, at least one cut has at most W(N) actual crossing sources. Every start in [1,N] reaches one of these sources before its orbit reaches 2N. Thus any family of more than W(N) distinct starts has two orbits meeting at an explicitly bounded value y<2N. More generally for every nonempty set of starts A⊆[1,N], one such y is visited by at least ⌈|A|/W(N)⌉ distinct starts in A. If a reaches the chosen y, a+i≤y for the witnessing iteration count i. These bounds apply to finite orbit segments, before any further coalescence takes place.

`FiniteMeetings.lean` proves `sparse_cut`, `early_cover`, `pair_meets_before_double`, `common_meeting_before_double`, and the quotient-class statement `classCount_le`. Equality in the quotient is exactly the existence of coincident forward iterates (`orbitClass_eq_iff`). All six axiom audits contain only the three standard axioms under the same settings as above. The missing step remains to force a specified orbit to meet the particular orbit of 1.

## Square-root horizon for many starts

Let R=⌊√N⌋+2 and W=6(⌊log₂ R⌋+1)+4. There is m in [N,N+R) with at most W actual crossing sources. Consequently, any >W distinct starts at most N contain two orbits meeting at a value y<N+R. For any nonempty collection A⊆[1,N], some y<N+R is visited by at least ⌈|A|/W⌉ distinct starts from A. Their respective iteration counts i satisfy a+i≤y. These uniform statements apply beyond all precomputed cutoffs.

For x≤R², a divisor of x larger than R has a complementary divisor at most R. Therefore τ(x) is at most twice the number of divisors d≤R of x. A source crossing any m∈[N,N+R) must be at least N−2R, since its jump is at most 2R. In a translated interval of length 3R, the number of multiples of d is at most ⌊3R/d⌋+2. Summing over d≤R gives the total mass bound R·W over these cuts. This is the short-interval ingredient that replaces 2N by N+⌊√N⌋+2.

`LocalFrontier.lean` proves `sparse_cut_near`, `pair_meets_near`, and `common_meeting_near`. It also proves `registered_iff_sparse_frontiers`. The exact tail assertion for n>200 is equivalent to the following statement. For arbitrarily large N there is one m∈[N,N+R) whose at most W crossing sources **all coalesce**. The existence and cardinality of such small crossing sets are proved without any coalescence assumption. The outstanding lemma is the common eventual orbit of all their elements for an unbounded set of N. A pair or a large fraction can have a common point while a second class survives.

All four axiom audits of the new file returned exactly the standard three axioms with the pinned one-thread, 4 GiB configuration.
