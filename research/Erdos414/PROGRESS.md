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

Eric Li's Lemma 3.3 already averages crossing counts over an interval, and his Theorem 3.4 gives the sharper asymptotic log(N)+2γ+O(N^(−1/4)) for the number of visible components. The code here provides a Lean proof with explicit elementary constants at every positive N. Mian and Siddique cite Li's result and independently kernel-check their specific cut-window certificates for all starts below 10^8. The finite meeting and square-root-window statements below formalize consequences of the same crossing principle. [Li, arXiv:2606.17926](https://arxiv.org/abs/2606.17926) · [Mian–Siddique, arXiv:2609.22298](https://arxiv.org/abs/2609.22298)

## Uniform early meetings

Set W(N)=2(⌊log₂(2N)⌋+1). In every interval N≤m<2N, N>0, at least one cut has at most W(N) actual crossing sources. Every start in [1,N] reaches one of these sources before its orbit reaches 2N. Thus any family of more than W(N) distinct starts has two orbits meeting at an explicitly bounded value y<2N. More generally for every nonempty set of starts A⊆[1,N], one such y is visited by at least ⌈|A|/W(N)⌉ distinct starts in A. If a reaches the chosen y, a+i≤y for the witnessing iteration count i. These bounds apply to finite orbit segments, before any further coalescence takes place.

`FiniteMeetings.lean` proves `sparse_cut`, `early_cover`, `pair_meets_before_double`, `common_meeting_before_double`, and the quotient-class statement `classCount_le`. Equality in the quotient is exactly the existence of coincident forward iterates (`orbitClass_eq_iff`). All six axiom audits contain only the three standard axioms under the same settings as above. The missing step remains to force a specified orbit to meet the particular orbit of 1.

## Square-root horizon for many starts

Let R=⌊√N⌋+2 and W=6(⌊log₂ R⌋+1)+4. There is m in [N,N+R) with at most W actual crossing sources. Consequently, any >W distinct starts at most N contain two orbits meeting at a value y<N+R. For any nonempty collection A⊆[1,N], some y<N+R is visited by at least ⌈|A|/W⌉ distinct starts from A. Their respective iteration counts i satisfy a+i≤y. These uniform statements apply beyond all precomputed cutoffs.

For x≤R², a divisor of x larger than R has a complementary divisor at most R. Therefore τ(x) is at most twice the number of divisors d≤R of x. A source crossing any m∈[N,N+R) must be at least N−2R, since its jump is at most 2R. In a translated interval of length 3R, the number of multiples of d is at most ⌊3R/d⌋+2. Summing over d≤R gives the total mass bound R·W over these cuts. This is the short-interval ingredient that replaces 2N by N+⌊√N⌋+2.

`LocalFrontier.lean` proves `sparse_cut_near`, `pair_meets_near`, and `common_meeting_near`. It also proves `registered_iff_sparse_frontiers`. The exact tail assertion for n>200 is equivalent to the following statement. For arbitrarily large N there is one m∈[N,N+R) whose at most W crossing sources **all coalesce**. The existence and cardinality of such small crossing sets are proved without any coalescence assumption. The outstanding lemma is the common eventual orbit of all their elements for an unbounded set of N. A pair or a large fraction can have a common point while a second class survives.

All four axiom audits of the new file returned exactly the standard three axioms with the pinned one-thread, 4 GiB configuration.


## Simultaneous large jumps and sparse frontiers

For every fixed K there is a residue class of cuts m such that every orbit crossing any sufficiently large cut in this class jumps by more than K on its crossing edge. Use the Chinese remainder theorem to make all the last K integers divisible by prescribed prime powers with more than K divisors. Any remaining crossing edge starts more than K positions back and therefore jumps by more than K as well.

It follows that every positive orbit has a jump larger than K within a bounded number C(K) of steps from *every* starting time; the source value of this jump is at most C(K) above the value at that time. Li's Theorem 10.3, Corollary 10.4 and their CRT lemma already prove quantitative versions of this property. `LargeJumps.lean` supplies a Lean formalization with an existential constant. [Li, §10](https://arxiv.org/abs/2606.17926)

The same file combines both constraints at one cut. Moving a cut to the right by d adds at most d new crossing sources. For every fixed K there is C such that every N≥K has a cut b in [N,N+⌊√N⌋+2+C) with at most W(N)+C sources, all of whose jumps exceed K. This joint estimate is proved by moving the sparse cut to the next allowed CRT residue. The exact registered problem is equivalent to testing only starts whose divisor count exceeds any prescribed fixed K. The remaining requirement is to make all relevant sources meet the orbit of 1; a large step alone supplies no such coincidence.

Five additional axiom audits cover `large_jump_progression`, `uniform_large_jump_wait`, `arbitrarily_large_jumps`, `sparse_high_jump_cut`, and `registered_iff_large_jumps`, all with the pinned one-thread, 4 GiB setup.

## A finite coverage criterion for the particular orbit of 1

Let U(X,Y) contain the integers 1≤a≤X for which the orbit of a and the orbit of 1 share no value at most Y. This is a finite, decidable set, since it is enough to check the first Y+1 terms of each orbit. Write L=⌊log₂ X⌋+1. Every positive unresolved start a satisfies

```
(X+1−a)² ≤ |U(X,Y)| · X · L³
```

with subtraction in the naturals. In particular, if 4L³·|U(X,Y)| < X, **every** positive start a≤X/2 has already met the orbit of 1 by value Y. Thus the required statement for n>200 is equivalent to finding arbitrarily large X admitting such a finite Y. This criterion concerns the specified orbit, and tolerates a positive number of missing witnesses in each finite test.

A path from a must cross every cut from a to X; an unresolved path uses only unresolved source vertices in [1,X]. Its sources must therefore carry at least X+1−a total divisor mass. Cauchy–Schwarz bounds their squared mass by |U| times the second moment of τ. The elementary finite estimate Σ_{x≤X}τ(x)² ≤ X L³ follows by encoding a pair of divisors d,e of x as (g,d/g,e/g) with g=gcd(d,e). The product is lcm(d,e), which divides x. Summing over multiples of this product and applying the dyadic harmonic bound three times gives the estimate. Both parts use only finite sums and natural-number arithmetic.

`DivisorSecondMoment.lean` and `MainBasin.lean` received six clean axiom audits on the pinned single-worker, 4 GiB setup. The remaining lemma for this route is an *upper* bound 4L³·|U(X,Y)|<X at an unbounded set of cutoffs. The presence of a large class somewhere among the starts does not give this estimate for the orbit of 1.

## Nearly complete adjacency certificates suffice, without identifying the main class in each pair

Suppose 1≤a≤X≤Y and the orbit of a has not reached the orbit of 1 by the value Y. Let E be any set of exceptions such that for all 1≤k<X outside E, the pair k,k+1 is certified to have a common iterate at most Y. Different pairs can have different meeting values and need not be supplied with a path to 1. Then

```
(X−a)² ≤ |E| · X · (⌊log₂ X⌋+1)³.
```

Consequently 4(⌊log₂ X⌋+1)³·|E|<X implies every positive start a≤X/2 reaches the orbit of 1 by value Y. This also gives the exact criterion `registered_iff_sparse_adjacent_failures` with arbitrarily large X and a finite Y≥X. Li's Proposition 11.1 already proves the qualitative equivalence using **every** adjacent pair; the quantitative finite criterion here allows unchecked pairs. [Li, §11](https://arxiv.org/abs/2606.17926)

Colour n by whether it has met the orbit of 1 by Y. The colour is constant on any run of consecutive checked adjacent pairs. Starting from each end of a gap in the checked data, take the orbit of 1 or a, whichever has the opposite colour to the following run. Its first step across this left endpoint must also cross all cuts in the run. One selected source per gap suffices. A gap strictly before a already exists because 1 and a have different colours, so the initial endpoint a can be charged to that gap. The resulting at most |E| source vertices in [1,X] have combined divisor mass at least X−a. The divisor second moment gives the stated bound.

`AdjacentBasin.lean` also proves a data-dependent version. Any D≥0 may be used. If D·|E|+Σ_{1≤x≤X}max(τ(x)−D,0)<X−a, the certificates outside E imply that a has met 1 by Y. Five clean axiom audits cover the charging argument, the two finite tests and the exact criterion. The open step is to certify sufficiently many adjacent pairs at unbounded X; finite cases, or estimates for the number of components, cannot supply this.

## Same-parity barrier inside a square annulus

For k>0 put s=k² and take Y≥s+2k. If every pair r,r+2 with s≤r and r+2≤s+2k meets by value Y, every positive start at most s meets 1 by Y. The two parity progressions each have a common component in this interval. The odd divisor count of s gives a step from s into the opposite progression, still inside the same interval. Every smaller orbit enters that interval. This uses only certified pairs at distance two, each free to have its own meeting point. It uses the whole annulus, while Li's §12 studies parity in its dynamically attained exit sets.

More generally, among M consecutive square annuli starting at K², fewer than M missing gap-two pairs guarantee a complete annulus and hence coverage through K². The kernel accepted `same_parity_square_barrier` and `few_gap_two_failures` with the standard axioms. A separate unconditional lemma `divisor_cube_bound` proves τ(n)³≤96n. Its proof bounds the local factors (e+1)³/p^e by 8,3,2,2 for p=2,3,5,7 and by 1 for larger primes.

A search above 10^12 found a candidate cut m=1000850180445 with a numerical common point 1000850181702. This numerical rung is not yet kernel-checked. The cubic bound supplies a window of 50,000 preceding values; these crossing decisions and the path ledger must still be certified before claiming the finite rung.

## All positive starting values through 1,000,850,180,445

The Lean kernel checked that every integer a with 1 ≤ a ≤ 1,000,850,180,445 reaches the explicit vertex 1,000,850,181,702 under h(n) = n + τ(n). In particular the orbit of every such a and the orbit of 1 meet at this same vertex. The theorems are `trillion_common_vertex` and `trillion_meets_one` in `Trillion/TrillionAll.lean`. Each axiom audit returned exactly `propext`, `Classical.choice` and `Quot.sound`. All modules were checked sequentially with one CPU, one Lean worker and a hard 4 GiB address-space limit.

Let m = 1,000,850,180,445. Every orbit starting at or below m crosses the cut between m and m+1. The proven inequality τ(x)³ ≤ 96x excludes all crossing edges starting at x ≤ m−50000. For each remaining x, `CoarseTau.lean` first removes small prime powers and bounds the divisor count of a remaining factor r by 2^⌊log₄₇(r)⌋ when its prime factors are at least 47. In 51 blocks of 1,000 offsets, the Lean kernel certified that this rules out every crossing except possibly 259 explicitly listed offsets. Exact divisor counts at these 259 starts give 29 actual crossing edges and 23 distinct endpoints. Certifying the forward paths through 156 vertices above the cut shows that every endpoint reaches 1,000,850,181,702. Altogether the certificate checks 415 factorizations and 944 distinct prime declarations, using Lucas certificates for the larger primes.

The checked `.lean` files contain all witnesses. The standalone command `python research/Erdos414/Trillion/verify.py /path/to/formal-conjectures` replays them against the versions pinned above from an empty build directory under the same resource limits. It also extracts the exact definition of `Erdos414.h` from the hash-checked official problem file and checks the result with that definition.

Mian and Siddique report kernel-checked coverage up to 10⁸. A separate computational report gives exact coverage through 10¹⁰. The original conjecture for arbitrarily large starts remains open. The precise remaining statement is that for every a > 1,000,850,180,445 there exist i and j with h^[i](a) = h^[j](1). A general way to complete this same method would be to prove that for arbitrarily large cuts m all of their crossing edges eventually share a common vertex. [Mian–Siddique](https://arxiv.org/abs/2609.22298) · [Computational report for 10¹⁰](https://www.erdosproblemaday.com/report/414)

The independent trillion-rung replay finished all 194 modules from an empty build directory. The three final axiom audits include `Erdos414.all_positive_through_trillion_meet_one` for the exact definition of the registered map.

## A single prescribed set of distance-two pairs with subpolynomial counting function

`SparseSquares.lean` proves that the full registered tail for n > 200 is equivalent to coalescence of the pairs (r,r+2) with r in one explicit set A. For every integer t ≥ 1, the number of r in A up to X satisfies |A ∩ [0,X]|ᵗ ≤ X for every sufficiently large X. The choices of r depend only on integer arithmetic, so they can be listed without computing any of the orbits.

For each b ≥ 1 put B = 4^(4^b), take the square S = B^b, and include the integers in [S, S + b^(2^b) B) in A. The b-th band has at most B² entries, and all bands through the b-th together have at most B³. The proof of `tested_below_power` transfers this bound to every cutoff X ≥ S at b = 3t+1. `registered_iff_diagonal_pairs` shows that this one family works for all t simultaneously.

The elementary bound τ(n)^b ≤ b^(b·2^b) n controls entry into each band. For a prime exponent e, use e+1 ≤ b(⌊e/b⌋+1) ≤ b·2^⌊e/b⌋, which yields (e+1)^b ≤ b^b p^e. For p ≥ 2^b, one can drop the factor b^b. At most 2^b distinct primes can require it. Consequently every orbit starting before S enters the displayed band or its right endpoint. If all its distance-two pairs coalesce, its two parity classes each lie in a single component. The odd divisor count at the square S supplies an edge between the two components. Finite certification can use a different meeting point for each pair.

Li establishes subpolynomial bounds for the dynamically attained exit sets and a qualitative adjacency reformulation. Here the specific inputs to test are predetermined distance-two pairs, with the stated counting bound at every cutoff. The precise missing lemma is that for all b ≥ 1 every listed r has iterates i,j with h^[i](r)=h^[j](r+2). The sparse reduction does not prove those pairwise meetings. Seven axiom audits in `SparseSquares.lean` accepted exactly the standard three axioms. The independent replay can be run with the same verifier and `--sparse`. [Li, arXiv:2606.17926](https://arxiv.org/abs/2606.17926)

## A logarithmic number of distance-two tests when finite orbit segments may be used

`CompressedSquares.lean` proves a stronger counting bound for a second computable set A. For every X ≥ 4, at most 24⌊log₂ X⌋ integers r ≤ X belong to this set. The full registered conjecture is equivalent to the assertion that the orbits of r and r+2 meet for every r in A. Selection in this construction uses finite orbit segments. The preceding arithmetic construction supplies a separate set whose membership can be decided without orbit segments.

For each square s = k² with k = 2^(2^j), find a cut m above its band with at most 2(⌊log₂(8s)⌋+1) crossing sources, using the divisor-mass bound. On the two lists s+b+2i, b=0 or 1 and 0≤i≤k, label each vertex by its first crossing source at m. Keep the incoming pair to a label only when that label appears for the first time after the initial vertex. Equal labels already give an unconditional meeting. Induction therefore shows that the retained pairs connect each parity list if they coalesce. The edge from s then connects the lists. This proves `selected_pairs_cover` with at most twice the number of crossing sources many selected pairs.

The geometric growth of log₂ s bounds the total number of retained pairs at all preceding stages, giving `logarithmic_pair_count` for every cutoff X. The remaining statement can be weakened to success at arbitrarily large stages, by `registered_iff_unbounded_selected_success`. A single start that never reaches the orbit of 1 would force at least one noncoalescing selected pair in every subsequent square band. No infinite arithmetic or probabilistic assumption about the orbits enters the selection.

The `--sparse` replay finished all 11 modules from an empty build directory. The five new audits and the two registered equivalences used only the standard three axioms. In particular `Erdos414.registered_tail_iff_logarithmic_pairs` uses the hash-checked registered definition of h. Li's crossing counts and square-annular arguments supply the established background for this selection. The shrinking test set still leaves open whether its pairs coalesce at arbitrarily late stages. [Li, arXiv:2606.17926](https://arxiv.org/abs/2606.17926)

## Obstruction to a periodic rule with logarithmically many exceptions

`PeriodicObstruction.lean` proves that if a colouring c of the positive integers is constant along the edges n → n+τ(n), and a fixed residue-class template f(n mod d) disagrees with c at only O(log X) integers up to X, then the template and the actual colouring are the same constant on all positive integers. This holds for every modulus d ≥ 1 and arbitrary colour space.

For each target residue b there is an integer L > 0 such that, for every R, the graph on integers up to 2^(L(R+1)) contains R² vertex-disjoint edges from a number congruent to 1 modulo d to a number congruent to b modulo d. Choose distinct primes p and q congruent to 1 modulo d. Put a = b+4d−2, u = a+d(R+i+1), and v = dj for 0 ≤ i,j < R. All R² sources n = p^u q^v are distinct, and τ(n) = (u+1)(v+1) ≡ b−1 modulo d. Every n is a multiple of p^(R+1). Choose p large enough, as a function only of d and b, that τ(n) < p^(R+1) throughout the array. The edges then lie in disjoint intervals. If the two residue colours differ, at least one endpoint of every edge disagrees with the template. This gives a quadratic lower bound in the logarithm of the cutoff on a geometric subsequence. If the template itself is constant, a single positive start with a different actual colour supplies R² distinct discrepancies along its own orbit within a comparable cutoff, using h^[i](a) ≤ (a+i)².

Applying the theorem to membership in the orbit component of 1 gives `registered_iff_periodic_off_selected`: the complete registered tail is equivalent to an eventual periodic rule for this membership that holds off *all* the previously selected logarithmic tests. The rule may discard those tests entirely. Thus a putative noncoalescing component cannot be separated by a fixed modulus even after logarithmically many corrections. What remains open is whether such a rule exists for the actual basin, or whether the selected pairs coalesce at arbitrarily late stages.

The independent `--sparse` replay finished 12 modules. The eight new axiom audits and the equivalence for the exact official h used only the three standard axioms.

## Polynomially many compulsory residue discrepancies

`PowerResidues.lean` strengthens the preceding logarithmic obstruction. For a period d ≥ 1 let w = max(d,2). Unless an invariant colouring and its proposed residue template are the same constant on the positive integers, there exists K > 0 such that their number of disagreements below K(R+1)^w is at least R for every R. In particular parity-based nonconstant models force discrepancies of order at least √X, and every fixed positive period forces a positive power of X.

For any desired target residue b, pick one prime p ≡ 1 modulo d and put e = b+4d−2. Take t = 1+dpi for i ≥ 0. The numbers n = p^e t^w are 1 modulo d. For d ≥ 2, every factor of the divisor-count product for t^d has the form d·v+1, so τ(t^d) ≡ 1 modulo d. Since t is coprime to p, this gives n+τ(n) ≡ b modulo d. The case d=1 is automatic. For w ≥ 2, the edge from C t^w stays strictly below C(t+1)^w for any positive C and t. To see it, write C t^w = U t², apply the elementary divisor bound to get h(U t²) ≤ U t²+2Ut < U(t+1)², and increase the remaining t factors. Thus these edges are disjoint and their endpoints are bounded by a fixed polynomial in i. A discrepancy must occur on each edge whenever the proposed residues have different colours.

The consequence `registered_iff_periodic_off_diagonal` allows discarding the entire earlier **arithmetic** family of prescribed square bands when establishing an eventual periodic law for membership in the component of 1. It uses the all-cutoff subpolynomial cardinality theorem, and membership in the discarded family needs no orbit computation. Proving existence of such a law remains open. The independent replay covered 13 modules; all five new checks and the equivalence for the official h passed with the three standard axioms.

## Failed leading-digit recodings for separate orbit components

`PrefixRecoding.lean` proves an obstruction to self-similarity. Let c be any colouring invariant under n → n+τ(n), and fix a prime p. On the exponent-e block, ask whether there exists a map G such that c(p^e+x) = G(c(x)) for every 0 ≤ x < p^e. The map may be chosen independently at every exponent. Suppose the palette is finite and each colour, including c(0), is attained at a positive start. If any positive start has colour different from c(0), then for every lower cutoff B there is A such that at **every** upper cutoff X the number D of impossible blocks e ∈ [B,X] satisfies

```
(X + 1 − A)² ≤ D · X · (1 + floor(log₂ X))³.
```

Failure has an explicit witness. Two low inputs have equal colours, while their copies after the same leading digit have different colours. The proof of `large_prefix_injective` uses τ(x) ≤ x to show that every orbit starting below p^e enters [p^e,2p^e). Thus all sufficiently large blocks contain every colour, and any successful recoding is a permutation. The prime-power edge p^e → p^e+e+1 then forces c(e+1)=c(0). Every point on an off-colour orbit, shifted down by one, gives a failed block. Applying the cut-coverage and divisor second-moment estimates gives the displayed lower bound. For a single fixed map G, `fixed_prefix_rigidity` proves constancy under eventual success even on an infinite palette with a many-to-one G.

With c(0) set to the colour of 1, `registered_iff_sparse_adaptive_blocks` is an exact equivalence for the registered tail. It suffices for fewer than X/[4(1+floor(log₂ X))³] exponent blocks to fail at arbitrarily large X above a fixed B. These statements use the actual basin colours. The outstanding condition is to establish such good scales for basin membership. The kernel does not establish their existence.

The independent single-CPU 4 GiB replay passed all 15 modules. It audited 11 new research declarations and two new exact registered wrappers for the hash-checked h. Every inspected declaration uses exactly the three standard axioms.

## Finite prime-block certificates and their necessary horizon

`FiniteRecoding.lean` replaces the actual basin colour by a decidable bit c_Y(x). It is true at zero and whenever x has met the orbit of 1 at a value ≤ Y. For each exponent e ≤ X, inspect prime bases p for which 2p^e ≤ Y. A base succeeds if the high word c_Y(p^e+x), 0 ≤ x < p^e, is obtained from the low word c_Y(x) by one of the four Boolean maps. An exponent fails when all its available bases fail, including when no prime base is available. Let D be the number of failed exponents from 0 through X.

The kernel theorem `synchronized_certificate_start` gives a finite implication. If 4(1+floor(log₂ X))³ D < X, then every start 3 ≤ a ≤ X/2 meets the orbit of 1 at a value ≤ Y. The exact registered tail for n > 200 is equivalent to existence of such finite certificates (X,Y) at arbitrarily large X. Each exponent may use its own prime and its own recoding. For fixed e and Y both the admissible primes and all comparisons are finite. A direct kernel evaluation also gives the first three binary exponent tests at Y=8, of which exactly e=2 fails.

If a start a remains unresolved at Y, let x be any subsequent point on its orbit up to X and take e=x−1. For every available base p at that exponent, the high block contains a vertex reached from 1 and another vertex reached from a. The time-limited bit at the former is true and at the latter false. Every valid Boolean recoding on that block must consequently be a permutation. The prime-power edge has both endpoints within Y. It forces the low bits at 0 and e+1 to agree, a contradiction. Hence every available prime fails simultaneously on that exponent. The strengthened all-cutoff lower bound reads (X+1−a)² ≤ D X(1+floor(log₂ X))³ for 3 ≤ a unresolved at horizon Y.

This criterion has a provable cost. `mixed_horizon_count` gives X+1 ≤ D+floor(log₂ Y), since even base 2 needs 2^(e+1) ≤ Y. Any passing certificate therefore satisfies 3X < 4 floor(log₂ Y). For a fixed base, inspecting high words lying entirely beyond Y would return spurious constant recodings. `above_horizon_recoding` verifies that behaviour explicitly. The missing lemma is the existence, for every T, of X ≥ T and Y with the displayed strict failure bound. No infinite sequence of passing certificates has been constructed.

The independent replay passed all 16 modules. The 11 new research declarations and both exact wrappers for the official h printed exactly the three standard axioms. The trillion-range computation was not rerun.

## Passing from even starts to the full registered tail

Szczupak's Lemma 2 proves h(2m)=2h(m) for odd m and identifies the dynamics in the residue class 2 modulo 4, following van der Sanden's OEIS tables. The same note reports an external computation through 10^16. The previously recorded kernel certificate at 1,000,850,180,445 is a formal verification at its stated cutoff. [Szczupak, Zenodo 22757690](https://doi.org/10.5281/zenodo.22757690)

`DyadicTrap.lean` derives two exact equivalences for the registered n > 200 tail.

- All positive even starts join 1, and the orbit of 1 visits multiples of four at arbitrarily large iteration indices.
- All positive multiples of four join 1, and each positive odd start reaches an even value.

Under full coalescence, every positive trajectory must visit multiples of four arbitrarily late. An always-odd trajectory and its doubled trajectory never meet. Conversely a trajectory that stays 2 modulo 4 forever is the double of an always-odd trajectory. If an even trajectory avoids multiples of four, its initial value is 2 modulo 4 and the one-step doubling identity keeps it in that residue class. These facts prove the necessity. If all even starts join 1, two permanently missing positive starts both have always-odd trajectories, while their doubles join each other through the main orbit. Halving their meeting shows that the two missing starts belong to a single exceptional component. Its doubled trajectory forces the orbit of 1 to remain 2 modulo 4 after their meeting. Arbitrarily late visits of 1 to multiples of four exclude that remaining possibility.

There is a finite form. At any vertex w of the main trajectory divisible by four, actual meetings by w of all positive even x ≤ w/2 certify actual meetings by w of every positive a ≤ w/4. Follow the doubled orbit of a from its certified meeting to w. Until the first even vertex of a's trajectory, both trajectories are related by doubling; at the first such vertex their values still have this relation. Its value is at most w/2 and the even-start hypothesis supplies the rest of the path. Formal statements are `even_exit_before_main_return` and `four_return_even_certificate`.

The exact open statements in the first equivalence are universal coalescence of the even starts and arbitrarily late four-divisible vertices on the orbit of 1. The second permits working only with multiples of four for the coalescence assertion, at the price of an escape assertion for every odd start. Neither equivalence establishes that the required returns occur.

A fresh one-CPU replay under the 4 GiB address-space limit passed all 17 modules. Seven declarations in the new module and both exact registered signatures passed the standard three-axiom check.

## Returns of orbit 1 reduced to a density-zero family of doubled-square tests

`ReturnArithmetic.lean`, `ReturnSeeds.lean` and `ReturnDensity.lean` give an exact criterion for the single-orbit condition of the preceding section. A source is either a multiple of four whose successor leaves that class, or an odd integer whose successor is two modulo four. Write y=h(w) for its successor. Test the starting integer z=2y when y is odd and z=y when y is even. Every test start is 2 modulo 4. Its target is the explicit set of twice odd squares. An iteration count k and odd integer s certify success by h^[k](z)=2s².

The orbit of 1 has four-divisible terms arbitrarily late **if and only if** every source that occurs on that orbit passes this test. To prove the reverse implication, start at a four-divisible vertex and suppose it has no later return. If the path enters the class 2 modulo 4, halving that entire tail gives an always-odd seed, by Szczupak's conjugacy. If it first enters the odd class, it either stays odd or enters 2 modulo 4 at its first even value. In each case an actual source supplies a seed that never reaches twice an odd square. At most these two transitions are needed to locate a failed test.

The candidates themselves can be enumerated without orbit computations. At a positive source w there are exactly three possibilities.

- w is an even square.
- w is divisible by four, τ(w) is 2 modulo 4, and w=p·s² for a prime p.
- w=s² for an odd s with an even number Ω(s) of prime factors counted with multiplicity.

In the last case the congruence τ(s²) ≡ 1+2Ω(s) modulo 4 puts the successor in 2 modulo 4. An odd square with odd Ω(s) instead returns immediately to zero modulo four. The prime-times-square condition follows by multiplying local prime-power contributions. For example each odd prime p gives a source w=4p and a possible test start 4p+6.

The entire prescribed family of candidate test starts has natural density zero. For every positive K, the number of candidate sources through X is at most sqrt(X)+K·π(X)+X/K. The first term counts squares. For w=p·s² split at s=K, using at most π(X) choices of p for each small root and at most floor(X/s²) for each large root. Their tail telescopes against floor(X/(s−1))−floor(X/s). Chebyshev's bound makes π(X)/X tend to zero, and K can be arbitrarily large. A test start is at least its source, so the same density conclusion holds for the distinct prescribed tests.

For full H2 there is an exact form with **all** these arithmetic tests, including sources whose membership in the main orbit is unknown. Full coalescence is equivalent to every positive even start meeting 1 and every prescribed test reaching twice an odd square. For the return condition on orbit 1 alone, universal success on its actual sources is necessary and sufficient. The outstanding assertion is that every actual such seed eventually reaches 2s²; the reductions and density estimate do not supply those hitting times. The doubling conjugacy and the exit through twice odd squares are due to Szczupak. [Szczupak, Lemmas 1–2](https://doi.org/10.5281/zenodo.22757690)

The independent replay passed all 20 modules from an empty build directory with one CPU and a hard 4 GiB address-space limit. The 16 new research audits and the two registered wrappers for the hash-checked h used exactly the standard three axioms.

## The arithmetic test list has order X/log X

Write D(X) for the number of distinct prescribed test starts up to X and L(X)=1+floor(log₂ X). `ReturnPrimeScale.lean` proves X ≤ 20 L(X)D(X) for every X ≥ 42. It also proves that L(X)D(X) ≤ C X for an absolute C at all sufficiently large X. Thus the unconditional list has exactly order X/log X. Restricting the tests to the actual trajectory of 1 can reduce their number further.

The upper bound retains π(X/s²) separately for each small square root s in the preceding counting argument. Put m=floor(log₂(X)/3). For s ≤ m, the argument X/s² exceeds 2^m, and Chebyshev's upper estimate gives mπ(X/s²) ≤ C floor(X/s²). The sum of the square-denominator quotients is at most 2X. For larger roots the previous telescoping estimate leaves X/m. For the lower bound, the different starts 4p+6 are all prescribed as p runs over the odd primes below (X−6)/4. The kernel verifies n ≤ 2L(n)π(n) for n ≥ 6 from Chebyshev's lower estimate, giving the stated constant 20.

The independent one-CPU, 4 GiB replay passed 21/21 modules with five additional clean axiom checks. The estimates count candidate test starts. They do not assert that any particular candidate source occurs on the orbit of 1.

## The last possible failed test and finite exceptions

For any trajectory write w_j=h^[j](a). A return source w_j either is divisible by four and its successor is outside that residue class, or is odd with successor 2 modulo 4. Its test begins at z_j=h(w_j) if that value is even, and at z_j=2h(w_j) otherwise. The target is an integer 2s² with s odd.

If j<k are sources on the same trajectory, the orbit from z_j reaches a target within k−j−1 iterations. The same certificate holds whenever w_k is divisible by four, whether or not it is a source. The finite predicate checks each iteration through this bound using the integer square root. Until a target occurs the normalized odd trajectory and its doubled trajectory remain synchronized, and the observed later source or four-divisible value contradicts that synchronization. Consequently at most one source on a given trajectory can fail its test. It must be the last source on that trajectory. On the orbit of 1, unbounded returns to multiples of four are equivalent to success only at a possible last source.

The global list of arithmetic tests behaves differently. Assume all positive even starts meet 1. If the orbit of 1 stops returning to multiples of four, every positive starting multiple a of four has a source on its own trajectory with a failed test at a value at least a. This follows by transporting unbounded visits across a meeting and applying the source criterion to that trajectory. Thus failure on the orbit of 1 would force arbitrarily large failures in the arithmetic list. The registered tail is equivalent to coalescence of positive even starts together with success of all the arithmetic tests beyond some finite cutoff. Any finite set of candidate exceptions can be omitted.

A transition from outside 0 modulo 4 into 0 modulo 4 occurs at precisely one of two forms of source: 2s² with s odd, or s² with s odd and Ω(s) odd. There are at most floor(sqrt(X))+floor(sqrt(X/2)) such source values through X. For a single trajectory, recurrent multiples of four are equivalent to an eventual all-four tail or arbitrarily late hits of these explicit quadratic forms. The argument uses the doubling identity from Szczupak cited above and the recorded divisor-count congruence for an odd square.

The unresolved arithmetic question on the main trajectory is whether the test at a possible final return source must reach twice an odd square. The equivalences and finite certificates do not guarantee any additional hit. Coalescence of all positive even starts is also open.

The independent pinned replay passed 22/22 symbolic modules on one CPU with one Lean worker and hard 4 GiB. The nine new research theorems and three new wrappers against the registered h all report exactly the three standard axioms.

## Odd-square cuts and the size of their crossing sets

For an odd root t, call n a bypass when n and h(n) are odd and n<t²<h(n). Every bypass has n+2d=t² for a unique positive offset d, with 2d<τ(n), τ(n) even and (2d+1)³≤96t². The last inequality uses the cubic divisor bound recorded above. Thus each set of bypasses can be enumerated in a short explicit interval.

Suppose every bypass of t² has an iterate equal to an odd square at a value at most Y, with t²≤Y. Then **every odd start a≤t²** has an iterate equal to an odd square at a value at most the same Y. Indeed, starting below t², either the next edge changes parity, its source already an odd square, or it stays odd. An odd edge landing below the cut moves closer to it. An edge landing on the cut succeeds immediately, and an edge going beyond it is one of the tested bypasses. The finite test bounds the iteration count automatically, since each positive edge increases the value by at least one.

Such finite certificates at arbitrarily large square cuts are equivalent to eventual parity change on every odd-started trajectory. Via Szczupak's doubling identity, this is equivalent to arbitrarily late visits to multiples of four on **every positive trajectory**, with no coalescence assumption. The exact registered H2 is equivalent to these square-cut certificates together with all positive multiples of four meeting 1. [Szczupak, Lemmas 1–2](https://doi.org/10.5281/zenodo.22757690)

An empty crossing set alone would give a certificate. For t≥7 this requires all three integers t−2, t+2 and t²−2 to be prime, and 3 divides t. Both t²−2 and t²−4 lie strictly between consecutive squares. To avoid odd jumps over t² their divisor counts must be at most two and four, respectively. The coprime factorization t²−4=(t−2)(t+2) forces the latter two factors to be prime. In particular, unbounded empty cuts would imply unbounded pairs of primes four apart.

Li already proves residue-universality of the overshoots at individual square cuts and uses CRT to create long intervals of large divisor counts. The following result concerns odd-to-odd edge sources at each of several consecutive odd square cuts. [Li, Theorems 7.2 and 10.2](https://arxiv.org/abs/2606.17926)

There is a stronger unconditional obstruction to a fixed bound on crossing-set size. Given L,K,H and any lower cutoff B, there is an odd t≥B such that every one of the L consecutive odd roots s=t,t+2,…,t+2(L−1) has at least K distinct bypasses n, each with h(n)>s²+H. The explicit sources are n=s²−(2j)² for 1≤j≤K. The Chinese remainder theorem forces every needed odd linear factor s−2j to be divisible by a prime power of exponent greater than 4K²+H. Its divisors all divide n. The starting root is chosen large enough that n lies strictly between (s−1)² and s², so its divisor count is even, and the jump is odd to odd. The edge sources are distinct at each square.

It remains to prove common success of the crossing-set tests at an unbounded sequence of roots, or to prove returns by another argument. Arbitrarily many available bypasses at each neighboring square do not show that one trajectory can follow them forever. The separate coalescence assertion for positive multiples of four also remains open.

The independent pinned build of all 24 symbolic modules passed on one CPU with one Lean worker under a hard 4 GiB limit. All ten new research audits and both additional wrappers for the registered h contain exactly the three standard axioms.

## Rationally related orbits and two omitted four-divisible residue classes

Szczupak's identity for doubling odd orbits is the case A=1, B=2 of the following relation. If τ(A)/A=τ(B)/B and u is coprime to both scales, then Ah(Bu)=Bh(Au). When h(Au)=Av, this gives h(Bu)=Bv. If a base trajectory stays in the form Au with u also coprime to a third equal-ratio scale C, the corresponding B and C trajectories have the same normalized sequence. They can never meet at even different indices when B≠C: an equality Bu=Cv with u and v coprime to both scales implies B divides C and C divides B. Any observed meeting of Bu₀ and Cu₀ at indices i,j certifies a failure of divisibility or coprimality on the base trajectory by index max(i,j). [Szczupak, Lemma 2](https://doi.org/10.5281/zenodo.22757690)

The scales 9,18,24 all have ratio 1/3. A forever-odd orbit from 9u which keeps exact 3-adic valuation two would produce two genuinely disjoint even orbits, from 18u and 24u. Therefore, under coalescence of positive even starts, every forever-odd trajectory visits values with 9 not dividing the value or 27 dividing the value at arbitrarily late indices. More generally every positive trajectory has arbitrarily late values outside the pair of residues 9 and 45 modulo 54. The pair of scales 8 and 12, both of ratio 1/2, similarly rules out an eventual orbit confined to 8 and 40 modulo 48 under even coalescence.

There is a direct reduction for the coalescence half of H2. Assume odd escape, equivalently the odd-square cut certificates proved above. Omit every starting value 24u with u coprime to six from the test on all positive multiples of four. These are exactly the residues 24 and 120 modulo 144, comprising two of the 36 four-divisible residues. While the trajectory from 24u remains in those two classes, its companion from 9u stays synchronized and odd. An even value on the companion by time K therefore certifies an exit of the original trajectory by time K. Each outgoing edge from a member of the two classes has a four-divisible endpoint because τ(24u)=8τ(u). In particular the first vertex outside the two classes is still a multiple of four. Coalescence verified on the complementary four-divisible starts covers the omitted classes.

The exact registered H2 is thus equivalent to the existence of finite odd-square cut certificates at arbitrarily large roots and to coalescence with 1 for the positive multiples of four outside 24 and 120 modulo 144. The outstanding conditions are to prove those certificates exist and to establish coalescence on that explicit complement.

The pinned clean build passed 26/26 symbolic modules on one CPU, one Lean worker and hard 4 GiB. Thirteen new research declarations and both new wrappers for the official h passed the axiom audit. The constructive two-residue classification uses propext and Quot.sound; each of the other new declarations uses precisely the three standard axioms.

## Ordered removal of two scale classes

`OrderedScaleReduction.lean` proves a general rule for two classes whose next vertices are divisible by four. Assume every orbit in either class eventually leaves that class, and no edge leads from the first class to the second. Then any orbit starting in their union must leave the union. If it stays in the union and ever visits the first class, it is trapped there. If it never visits the first class, it is trapped in the second. The first vertex outside the union is still divisible by four.

For the first class take the existing residues 24 and 120 modulo 144. Every successor of this class is divisible by eight. For the second take the integers 4500u with gcd(4500,u)=1. Since u is odd, these integers are 4 modulo 8. Consequently there is no transition from the first class to the second. The scales 4500 and 625 have the same divisor-count ratio, since τ(4500)=36 and τ(625)=5. As long as a trajectory stays in the second class, the matched companion from 625u stays odd. Odd escape supplies a deadline for leaving the class. Every outgoing edge from 4500u has a four-divisible endpoint by the multiplicative divisor formula.

The exact registered statement is equivalent to finite odd-square cut certificates at arbitrarily large roots and coalescence of all positive four-divisible starts outside **both** classes. It remains to find unbounded passing cuts and to establish coalescence on the complement. The proofs, including the registered wrapper with the hash-checked definition of h, admit only the three standard axioms.

The fresh symbolic replay checked 27 of 27 modules from an empty build directory under the pinned one-CPU, one-worker, hard 4 GiB settings.

## Removing a third class of four-divisible starts

Write τ(u) for the number of divisors of u. The new class contains the
values 9000u with gcd(9000,u)=1 and 3 dividing τ(u). The matching odd
companion is 1875u, since τ(9000)=48, τ(1875)=10 and their ratios agree.
A parity change on the companion forces the original trajectory to leave
the new class. Every successor from the new class is divisible by eight
and nine. Thus it cannot enter the class 4500u with gcd(4500,u)=1, which
is 4 modulo 8, or the class 24u with gcd(24,u)=1, whose members have exact
3-adic valuation one.

The general `exit_regular_scale` lemma permits additional constraints on
the quotient as long as it is coprime to both scales. The ordered-union
lemma makes the three exit arguments compatible. The new class is
infinite, for instance it includes 9000q² for every prime q outside
2, 3 and 5. The exact registered theorem now reduces to odd-square cut
certificates at unbounded roots and coalescence of positive multiples of
four outside all three classes. Both remaining assertions are open.

The pinned clean replay passed 28 modules, including the wrapper using
the exact registered definition of h, on one CPU with one Lean worker
and a hard 4 GiB address-space limit. The new audited declarations use
only the standard axioms.

## Two more removable scale classes

`MoreScaleReduction.lean` adds two classes to the exact coalescence
reduction. Each class contains infinitely many starts, including its
scale times each prime greater than seven.

- For n = 4860u, take gcd(4860,u) = 1 and require that τ(u) be
  divisible by three or coprime to five. The odd companion is 2025u,
  with τ(4860) = 36 and τ(2025) = 15. The next vertex is divisible
  by nine and by four. It is also divisible by 27 in the first case
  and coprime to five in the second. This excludes every earlier class
  whose members are either divisible by three exactly once or divisible
  by nine and five but not by 27.
- For n = 40824u, take gcd(40824,u) = 1. Require τ(u) to be odd,
  coprime to three, or divisible by 27. The companion is 6561u,
  with divisor counts 56 and 9 at the two
  scales. The next vertex is divisible by eight, excluding the 4860
  class. The three conditions respectively force divisibility by 16,
  nondivisibility by three, or divisibility by 27, each incompatible
  with the first three classes.

The odd-escape assertion forces each companion eventually to turn even.
Synchronization then forces the original trajectory to leave its scale
class. The modular rules permit stacking the two new classes above the
existing three without a cycle between classes. The first exit from all
five is still four-divisible.

It remains to obtain passing odd-square cut certificates at unbounded
roots and to prove coalescence with 1 for all positive multiples of four
outside the five explicit classes.

The clean symbolic replay checked all 29 modules on one CPU, with one
Lean worker and a hard 4 GiB address-space limit. The four new
declarations and the wrapper with the hash-checked registered map h
report exactly the three standard axioms.

## Prescribed odd cuts with subpolynomial windows

For every positive integer k, the k-th power of the distance from an
odd-to-odd bypass source n to its cut t², with one added, is at most
(k^k)^(2^k) t². This applies the divisor subpower bound to τ(n), which
strictly exceeds t²−n. The same estimate bounds the k-th power of the
number of bypass sources, by starting at the least source. In
particular, once t≥(k^k)^(2^k), that k-th power is at most t³.

The exact square-cut assertion can now use the predetermined odd roots
t=(2j+1)^k for any fixed k>0. Only possible sources in the interval
[t²−k^(2^k)(2j+1)², t²) need to be tested. At a cut of height X=t²,
the number of tested integer sources is at most k^(2^k) X^(1/k).
The test is decidable given a finite continuation bound Y.

The remaining odd-escape lemma is that for arbitrarily large j every
odd-to-odd strict bypass in this window reaches an odd square by some
common value Y. The other requirement of the exact registered H2 is
coalescence of positive multiples of four outside the five scale
classes.

The full 30-module sparse replay checked the seven short-cut theorems
and the wrapper with the hash-checked registered map h on one CPU and
one Lean worker under a hard 4 GiB address-space limit. The new
declarations use only the three standard axioms.
