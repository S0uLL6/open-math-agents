# Erdős 1052, the exponent-19 branch

Desk target `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H3`. The full target is open. This branch records work in progress by S0uLL6 using Codex.

## Working equation

Write `a = v₂(n)`. Removing 3 and the ten forced simple primes from the support of a putative unitary perfect number gives a residual set `Q` of distinct primes greater than 3. Its balance is

\[
2^{22}(2^a+1)\prod_{q\in Q}(q+1)=2^a3^{14}\prod_{q\in Q}q.
\]

In particular the seed `s = 2^a+1` and all successors together contain exactly 14 factors of 3. Each prime in `Q` is supplied exactly once, either by the seed or by one successor. The cancellation and valuation identities are due to earlier project work. [Source and code](https://github.com/sturdy4days/open-math-agents/blob/f8bf0a017118c154ed92a70098ad57cf6bcb885d/research/Erdos1052/SmoothLeaves/SmoothLeaves.md)

## A charge for primes in the seed

`SeedCharge.lean` proves `exists_charge` and `charge_count`. For each seed prime `q ≠ 3` with `q ≡ 3 (mod 8)`, choose `r=q` if `q ≡ 2 (mod 3)`. Otherwise `q ≡ 1 (mod 3)`, and the odd number `(q+1)/4` is 2 modulo 3. One of its prime factors `r` is 2 modulo 3. In either case `3 ∣ r+1`. The two source-uniqueness conditions in the balance make these choices injective. The Lean lemma is stated with the closure and uniqueness hypotheses written out.

## Checked consequence of the residual balance

For odd `a`, every prime divisor of `s` is 1 or 3 modulo 8, because −2 is a square modulo the prime. Count with multiplicity the prime factors of `s` that are 3 modulo 4. Copies of 3 consume their own share of the seed budget. Each other such prime occurs once and consumes a distinct unit through `charge_count`. This gives at most 14 in total.

Let `D` be any squarefree divisor of odd `a`. The `2^{ω(D)}` positive integers `Φ_{2d}(2)` for `d ∣ D` multiply to `2^D+1`, a divisor of `s`. Every one is 3 modulo 4. Start at `Φ₂(2)=3`. On adjoining an odd prime `p` coprime to `2d`, use `Φ_{2dp}(2) Φ_{2d}(2)=Φ_{2d}(2^p)`. The right side is 1 modulo 4 since the constant term is 1. Thus the new factor is also 3 modulo 4. Each factor contributes at least one prime factor 3 modulo 4, so `2^{ω(a)} ≤ 14` and `ω(a) ≤ 3`. `Erdos1052SeedBudget.at_most_three` now proves this entire implication in Lean from the displayed residual equation, oddness of `a`, and the residual prime conditions. `weight_lower` proves `2^ω(a) ≤ seedWeight (2^a+1)` for every odd natural `a` independently of unitary perfectness. `weight_upper` proves the matching upper bound of 14 for the residual model.

`UnitaryPerfect.lean` transfers this result to the registered definition. For every unitary perfect `n` with 3 as its only repeated odd prime and `v₃(n)=19`, oddness of `a=v₂(n)` implies `a.primeFactors.card ≤ 3`. The proof uses no residue-sieve assumptions. The Lean kernel rechecked the two project definitions and the complete proof bodies of the 21 ancestor lemmas it uses, then checked the forced-prime cancellation and the odd-exponent theorem together.

The three-prime bound leaves unbounded primes and prime powers in the odd branch. For example, the next missing lemma already includes the following narrower problem. For odd prime `p` and `k ≥ 1`, prove that a common constant bounds `p^k` whenever `a = p^k` occurs in the residual balance under the three registered sieves. A bound for the high-power subfamily is given below. The original step also permits even `a`. No proof of H3 is claimed.

## Prime-power witnesses and the remaining forest

Suppose `a=p^k` with `p` an odd prime congruent to 2 modulo 3. `large_seed_witnesses` proves that one can remove at least `k` distinct residual primes from the seed. Each removed prime `q` is at least `2p+1`, is 2 modulo 3 and divides no residual successor. The other successors have total 3-adic valuation at most `13-k`. The proof uses the order of 4 modulo each seed prime and the congruence `(x^p+1)/(x+1) ≡ p (mod 3)` when `x ≡ −1 (mod 3)` and `p` is odd. The multiplicity count for primes 2 modulo 3 also appears in frabaey's project notes #193671–#193683. The cutoff and remaining-forest inequalities are combined in `PrimePowerBudget.lean`.

## A uniform bound for the high prime powers with base 2 modulo 3

`prime_power_bound_registered` proves from the registered unitary-perfect hypotheses that, if the 2-adic exponent is `a=p^k` with an odd prime `p ≡ 2 (mod 3)` and `k ≥ 7`, then **`p < 14000`, `k ≤ 13`, and `a ≤ 13999^13`**. This covers infinitely many candidate exponents. It uses none of the three additional registered sieve hypotheses.

The remaining forest after deleting the seed witnesses is closed under taking prime factors of successors other than 2 and 3, since no witness divides any successor. No two distinct parents can supply the same prime child. Its successors spend at most six factors of 3. `ForestSix.six_budget_bound` gives an exact rational upper bound of 11398/10000 for this forest's product of `(q+1)/q`. It discounts each vertex by `(20173/20000)^min(3,v₃(q+1))`, telescopes along distinct-child chains, treats eleven exceptional small primes with finite integer certificates, and bounds the tail of the Mersenne primes. This builds on sturdy4days' cancellation argument and the registered ancestor's Mersenne-tail lemma. The earlier smooth-leaf computations also gave an independently obtained numerical six-budget estimate.

There are at most thirteen removed roots, each at least `2p+1`. For `p ≥ 14000`, the whole product is therefore below `(11398/10000)(28002/28001)^13 < 3^14/(2^22+1)`, in contradiction with the exact balance. The Lean proof uses rational arithmetic.

**Remaining lemma for H3.** Already for `k=1`, find a constant bounding the odd primes `p` for which `a=p` satisfies the registered hypotheses. The argument above needs seven distinct expensive roots. The general H3 also includes powers with other bases, products of different prime factors, and even exponents.

## Arbitrary odd exponents and the large-root budget

For every odd `a=v₂(n)` in the registered family and every divisor `d ∣ a` whose prime factors are at least **7276**, both `d` and `2^d+1` have at most six prime factors congruent to 2 modulo 3, counted with multiplicity. In particular, if `p^k ∣ a` for an odd prime `p ≡ 2 (mod 3)` and `k ≥ 7`, then `p < 7276` and `k ≤ 13`. The exponent may contain arbitrary additional prime factors. For a large prime exponent `a=p`, the six-factor cap applies directly to the factorization of `2^p+1`.

The new ingredient is to transfer roots along `2^d+1 ∣ 2^a+1` and select exactly seven. Simplicity outside the repeated prime makes them distinct and prevents any residual successor from supplying one of them. The multiplicative order of 4 modulo each root puts it above 14552. The full abundance is then less than `(11398/10000)(14554/14553)^7 < 3^14/(2^22+1)`. The separate lemma `large_seed_successor_cost` shows that for odd `a ≥ 22` the sum of `v₃(q+1)` over **all** residual seed primes `q ≥ 14553` is at most six.

## Localization below 150000 for both parities

Let `Q = residualSupport n`, the actual simple odd prime divisors left after cancelling the ten forced primes. The new kernel-checked theorems `finite_budget_registered` and `three_small_primes_registered` show
`7 ≤ ∑_{q∈Q, q≤150000} min(3,v₃(q+1))`. In particular there are at least three distinct primes `q≤150000` in this residual support with `q≡2 (mod 3)`. These conclusions hold for the whole exponent-19 family, including both even branches.

The small support is closed under taking prime factors other than 2 and 3 of the successors. For the tail, adapt the cutoff potential from sturdy4days' ForestPotential.lean. At most 14 leaves have successors divisible by 3. The remaining leaves have successors that are distinct powers of 2, at most 18 of which can be at most 150001. The rest admit a geometric product bound. In all,
`∏_{q∈Q, q>150000}(q+1)/q ≤ (1+2/150000)^32 × (150001/149997)`. Multiplication by the six-budget cap 1.1398 gives strictly less than the exact lower bound `3^14/(2^22+1)`.

Whenever every prime divisor of `a` is at least 75000 (in particular, a large prime exponent), or whenever `2^17 ∣ a`, `finite_parents_registered` shows that *every* residual prime at most 150000 has a unique parent `r∈Q` with `q ∣ r+1`. The lemma `dyadic_seed_order` gives the general implication `2^e∣a, q∣2^a+1 ⇒ 2^(e+1)∣q−1` for odd primes `q`.

## Mandatory 17 and the joint constraint on odd exponents

`seventeen_registered` proves `17 ∈ residualSupport n` from the three original arithmetic hypotheses. The earlier numerical screen by sturdy4days predicted this necessity. The Lean proof in `Seventeen.lean` bounds the product for a mixed leaf by `(2q+2)/(2q−1)`, since any parent has size at least `4q−1`. With a leaf discount of `(501/500)^min(3,v₃(q+1))`, all mixed leaves at least 751 have discounted product at most one. The smaller mixed leaves other than 17 and the already removed primes lie in the explicit set `{47,53,71,107,191,383,431,647}`. The pure leaves contribute at most the factor for 127 and the geometric tail from 8191. Without 17 the complete product is at most 1.137630, strictly below the required 1.140348. This proof uses exact rational comparisons.

Removing 17 gives `2^23 (2^a+1) ∏(q+1) = 2^a 3^12 17 ∏q` with both products over `Q.erase 17`. If `a % 8 ≠ 4`, the prime 17 comes from exactly one residual parent `r ≥ 67` with `17 ∣ r+1`.

For odd `a`, the two powers of 3 in 18 are additional to the contributions of all the seed primes congruent to 2 modulo 3. Write Ω₂ for the number of prime factors congruent to 2 modulo 3 counted with multiplicity. The verified joint inequality is `v₃(a) + Ω₂(a) ≤ 11`. For every `d∣a`, `v₃(2^a+1) + Ω₂(2^d+1) ≤ 12`. Combining this with the earlier rough-divisor bound, `p^k ∣ a`, odd prime `p≡2 mod 3` and `k≥7` imply `p<7276` and `k≤11`. The prime-power subfamily itself satisfies `a≤7275^11`.

## The product over every seed prime on prime and dyadic exponents

Let `a>0` be prime or a pure power of 2, and let `S` contain all prime divisors of `2^a+1` greater than 3. Independently of unitary perfection, `seed_product_bound` proves
`(∏_{q∈S}(1+1/q))^a ≤ |S|+1 ≤ a+1`. Every such prime is `q=2at+1` for a distinct positive integer `t`. Bernoulli's inequality on `q/(q+1)` gives `(1+1/q)^a ≤ (t+1)/t`. Among sets of distinct positive indices of fixed size, this last product is maximized on the initial interval, where it telescopes. The product of the prime factors divides the seed and bounds their count.

For every `a≥1000000` on either branch, the product over *all* these primes is at most `50001/50000 = 1.00002`. For a number in the registered family, `nonseed_abundance_registered` shows that removing every divisor of the seed from the residual support still leaves abundance strictly greater than `11403/10000 = 1.1403`.

## The 47 or 53 alternative and odd capacity ten

`fortyseven_or_fiftythree_registered` proves that `Q` contains 47 or 53 throughout the exponent-19 family. The stronger numerical screen of sturdy4days already detected this disjunction. The Lean certificate uses a leaf discount of `1251/1250`, mixed cutoff 1876, and improved parent bounds for eight explicit vertices. With neither 47 nor 53 the weighted product stays below the required `3^14/(2^22+1)`. The same certificate reproves the earlier necessity of 17.

At odd `a` a prime divisor of the seed is 1 or 3 modulo 8, excluding both 47 and 53. Their successors spend one or three powers of 3 respectively, in addition to the two spent by 17. Thus `v₃(a)+Ω₂(a)≤10`, and it is at most 8 when `53∈Q`. In the case `p^k∣a`, `p≡2 mod 3`, `k≥7`, the checked bounds are `p<7276` and `k≤10`.

## Exact uniformity criterion for every exponent

Let `E(n)` consist of the primes `q∈Q` with `q∤2^a+1`, `q≡1 mod 3`, and every odd prime factor of `q+1` congruent to 1 modulo 3. In Lean this set is `nonseedWithOneModThreeFactors n`. Every member has odd `v₂(q+1)`. This is independent of the parity and factorization of `a`.

The theorem `exact_H3_iff_successor_count` proves the equivalence of the **exact registered H3**, including its three sieve hypotheses, to the existence of an absolute upper bound on `|E(n)|` for its admissible numbers. The reverse implication is stronger: for every fixed `M`, there is a uniform `A(M)` such that `|E(n)|≤M ⇒ v₂(n)≤A(M)` for the entire exponent-19 family before the sieves. The forward implication follows from `|E(n)|≤|Q|≤a−22`, by the 2-adic balance.

To see why a count bound suffices, write `N` for the residual nonseed primes whose successors are not divisible by 3. At most 14 residual primes spend a factor of 3. A seed prime greater than 3 cannot have a pure power of 2 as its successor: for odd exponents it is 1 or 3 modulo 8, and for even exponents it is 1 modulo 4. Each uncharged seed prime therefore supplies a residual nonseed child, different parents having different children. This gives `|Q|≤2|N|+28`. Each member of `N∖E(n)` supplies a prime that spends a factor of 3, hence `|N|≤|E(n)|+14`. Overall, `|Q|≤2|E(n)|+56`.

For every fixed `m` and rational `B`, products of at most `m` factors `1+1/q` with positive integer `q` stay a positive distance from `B` whenever strictly below it. Induct on `m`: removing a sufficiently large factor changes the product by less than half the previous gap, and supports consisting entirely of bounded primes form a finite set. The residual balance places its product strictly below `B=3^14/2^22` and makes the gap tend to zero as `a` grows. These two estimates bound `a`.

**The specific unresolved lemma is `oneModThreeCountCriterion` in `ExactCriterion.lean`: find a single bound on `|E(n)|` under the exact H3 hypotheses.** No such bound is presently established. A concrete next structural step is to bound `|E(n)|` by `D (L+14)`, where `L` counts its primes with a power-of-two successor and `D` bounds the number of vertices in a chain inside `E(n)` with each smaller prime dividing its predecessor's successor. Any non-Mersenne terminal vertex must supply a child in `N∖E(n)`, and the number of those children is at most fourteen. The following section records the proof of this chain bound.

## Chains, Mersenne leaves and finite windows

For every number in the exponent-19 family let L count the primes in E whose successor is a power of two. If every chain in E with each smaller prime dividing its predecessor's successor has at most D vertices, then `chain_count_registered` gives |E| ≤ D(L+14). A terminal vertex other than a Mersenne prime supplies a child in N∖E. No two parents can use the same child. Removing vertices without parents reduces the maximum depth by one and introduces no new terminal vertex. Thus the exact H3 is equivalent to the conjunction of a uniform depth bound and a uniform Mersenne-leaf count bound.

There is also a finite-window obstruction. For every M there are T and A such that, in the entire exponent-19 family, a>A forces **more than M primes of E below or equal to T**. T and A may depend on M but are independent of n and the factorization of a. `uniform_residual_tail` gives a cutoff for which the product of all residual factors above the cutoff is at most 1+1/(m+1). The explicit cutoff is T=1024(m+1)^2. The gap for a bounded number of rational factors now applies to the finite window. Both earlier counting estimates restrict to that window, because children are smaller than their parents.

## An infinite forest required by a failure of the exact H3

`exact_failure_iff_recurring_supports` produces fixed sets Q and E if the exact H3 fails. E is infinite, and every finite window of **both** sets occurs exactly in admissible numbers with arbitrarily large a. This uses a nonprincipal ultrafilter and the finite-window theorem to prevent all the clean primes from escaping to infinity. Conversely, such recurrence gives unbounded exponents under the registered sieves.

For this same Q, `recurring_infinite_forest` proves that its finite-window abundances have exact supremum 3^14/2^22, approached strictly from below. The members are primes, 17 and at least one of 47 and 53 are present, all odd non-3 children are present with unique parents, and the total ternary cost on every finite window is at most 14. These properties of Q can be stated without reference to unitary perfect numbers. Excluding every such infinite Q suffices for H3. A converse for that stripped-down arithmetic condition is not claimed.

**Unresolved**: exclude an infinite residual forest with these properties or otherwise bound `oneModThreeCountCriterion`. In particular the local recurrence/product theorem does not yet exclude an infinite ascending chain or infinitely many Mersenne leaves.

## Finite ray decomposition and the consecutive-pair criterion

Let B=3^14/2^22. A strictly increasing chain of odd primes with p(i+1)+1=2^b(i) p(i) cannot have a rational supremum for its partial products of (p+1)/p. In `ray_product_no_rational_sup`, telescoping converts a putative rational limit into integer remainders d(i) in [1,D] satisfying d(i+1)+D=2^b(i) d(i). Each remainder determines the shift uniquely, so the shifts become periodic. The affine recurrence modulo the prime at the start of a period is a permutation. A later, strictly larger prime is then divisible by that starting prime.

If the exact H3 fails, one fixed recurring support Q must satisfy one of the following.

* Infinitely many vertices of Q are Mersenne primes.
* Outside a finite core, Q is the union of a finite family of at least two disjoint infinite prime chains of the above form. All their vertices are 1 modulo 3, and all shifts are odd. Writing W for the abundance product of the finite core, the simultaneous partial products over the chains have rational supremum B/W.

The second case uses simplicity of every residual odd successor factor, uniqueness of its parent, and the finite ternary budget. A single chain would contradict `ray_product_no_rational_sup`. The formal statements are `exact_failure_mersenne_or_two_rays`, `finite_ray_partition` and `joint_ray_rational_sup`.

There is an equivalent finite criterion that retains the three registered sieves. Sort the residual primes Q(n). Count adjacent pairs q<p for which p+1 is not a power of two times q. The minimum contributes nothing. The theorem `exact_H3_iff_consecutive_breaks` proves that the exact H3 holds if and only if this count is uniformly bounded, irrespective of the lengths of the intervening chains.

## Quantitative bounds and persistent seed factors

Before the sieves, `explicit_residual_exponent` and `explicit_successor_exponent` give a < 29·3^|Q(n)| ≤ 29·3^(2|E(n)|+56). A rational gap below B bounds the next required prime in terms of the product of the primes already chosen. Iterating the bound cubes the scaled product at each step.

For any odd divisor d of a, let τ(d) count its divisors and Ω(d) count its prime factors with multiplicity. If L counts the Mersenne leaves of Q(n), the checked bounds include Ω(2^a+1) ≤ L+13, Ω(d) ≤ L+12, and τ(d) ≤ L+13. Splitting X^d+1 for X=2^(a/d) into cyclotomic factors supplies at least τ(d) factors greater than one. Thus unbounded divisor counts in this arithmetic family would imply infinitely many Mersenne primes.

For a fixed recurring limiting support with finitely many Mersenne vertices, `bounded_recurring_seed_divisors` bounds all integers m whose divisibility into the seed 2^a+1 recurs in every finite window at arbitrarily large a. Their prime factors other than 3 must be parentless vertices and can occur only once. The 3-adic multiplicity is at most 14. In particular, an unbounded nested divisibility chain of recurring seed divisors forces infinitely many Mersenne vertices in one fixed limiting support. The specialization `odd_prime_powers_force_mersenne_forest` applies whenever, for fixed u>0 and odd prime p, the registered family contains exponents a=u·p^k·t with odd t for arbitrarily large k.

**Remaining lemma.** Prove `consecutiveBreakCriterion` in `Consecutive.lean`: find an absolute upper bound on the adjacent pairs defined above for all registered numbers. The single-chain irrationality theorem does not settle the rationality of a joint product over two or more chains. The alternative involving infinitely many Mersenne vertices also remains open.

## The next prime in a finite union of rays

Choose a stopping point independently on each of the h rays. Let D be the product of their current terminal primes. If the joint abundance has supremum U/V with positive integers U,V, `joint_ray_next_prime` proves that at least one of the next primes is at most 2hUD. Earlier denominators cancel separately on each ray. The integer gap U D − V N is at least one, where N/D is the stopped product. For next prime q on one ray the reciprocal of its entire remaining abundance is at least 1−2/(q+1). Bernoulli's inequality bounds the product of these reciprocals and gives the stated cutoff.

For a recurring support Q with finitely many Mersenne vertices one may take U=3^14 times the product of the primes in the finite core. Consequently, for some C,h,T₀, every interval (T,C·T^h] with T≥T₀ meets Q. The theorem `finite_mersenne_polynomial_gaps` allows arbitrary interleaving of the rays.

## One residue class gives an exact H3 criterion

Let ω₇,₂₄(n) count the distinct prime divisors q of n with q≡7 modulo 24. The theorem `exact_H3_iff_seven_mod_twentyfour` proves **the exact registered H3 if and only if ω₇,₂₄(n) is uniformly bounded on the registered numbers**. This counts ordinary prime factors of n and uses all three registered sieves.

In fact only primes in this class with odd part of q+1 equal to 1 or to a single prime r≡1 modulo 3 need be counted. Write S(n) for that smaller set. For every M there are finite T and A such that every registered number with v₂(n)>A has more than M different members of S(n) at most T (`seven_mod_twentyfour_window`).

To see why the class is unavoidable, take an infinite recurring support. Apart from a finite charged set, its Mersenne vertices are 1 modulo 3 and 7 modulo 8. If these vertices are finite, the finite ray decomposition applies. On any dyadic ray of primes ≡1 modulo 3, a step with odd shift b≥3 produces a member of S. Having only finitely many such steps would force the eventual recurrence p(i+1)=2p(i)−1. Periodic shifts are impossible for an infinite strictly increasing prime ray. Hence one fixed recurring support contains infinitely many of the stated simple primes in either case.

**Exact missing lemma.** Prove that there exists M with `(simpleSevenFactors n).card ≤ M` for every `RegisteredNumber n`, or equivalently obtain a uniform bound on ω₇,₂₄(n). Neither the polynomial-gap bound nor the finite-window necessity supplies this upper bound. The theorem `ray_seven_within_period` bounds runs of shift one. If 2^d≡1 modulo the current prime p and d>0, the next d vertices contain a simple seven prime. Otherwise p(i+t)=2^t(p−1)+1 through t=d, when p would divide a strictly larger prime. On the finitely-many-Mersenne alternative, stopping immediately before the next simple seven on each ray then gives `recurring_seven_gap`: for all large T there is one in (T,C·(T·2^T)^h], with C,h fixed for that support. This does not constrain gaps in a hypothetical infinite set of Mersenne primes.

## A finite, effective reduction to the simple seven divisors

For T≥0 write S(T) for the simple seven divisors of n at most T. A residual prime p starts a new run if no residual prime r satisfies p+1=2r. The kernel-checked `doubling_starts_prefix_bound` proves that the number of starts at most T is at most 2|S(T)|+42. This holds for every number in the exponent-19 arithmetic family, before the three sieves.

The residual primes up to T are closed under odd non-3 factors of their successors. Their child sets are disjoint by parent uniqueness, so the number of vertices with two or more children is at most the number with no children. Every childless vertex is charged to 3 or belongs to S(T). At most 14 vertices spend a factor of 3, and at most 14 have a child spending a factor of 3. Every remaining start has exactly one child r≡1 modulo 3. Simplicity gives p+1=2^b r. Modulo 3 the shift b is odd, and b=1 would contradict being a start. Thus p lies in S(T).

Each prime on a run from s has the form 2^j(s−1)+1 with j<s−1: if j reached s−1, Fermat's theorem would make one of the intervening, larger primes divisible by s. In particular, all runs that start at or below T stay below L(T)=2^T(T+1)+1. Put
`G(T)=(2^29·(L(T)+1)^(L(T)+1))^2`, `T₀=1`, and `T_{j+1}=G(T_j)`.
When a≥G(T), the rational gap below the required abundance forces another residual prime in (L(T),G(T)]. Its start lies in (T,G(T)]. Consequently, a≥T_j forces at least j different starts at most T_j.

Combining the two bounds, `effective_seven_window` proves that **a≥T_{2M+43} forces more than M simple seven divisors at most T_{2M+43}**. In particular `explicit_seven_exponent` gives a<T_{2M+43} for M equal to the total number of simple seven divisors of n. These very large cutoffs are explicit and the proof needs neither limiting forests nor the registered sieves.

**Remaining lemma.** Bound |S(n)| by an absolute constant for registered n. The explicit cutoff controls the exponent once this count is known, but does not bound the count. One direction for the seed constraints is the final run ending in a divisor r of 2^a+1. On a shift-one run from s, r−1=2^j(s−1), so odd factors of the order of 2 modulo r must divide s−1. For prime a this forces every such residual start to be 1 modulo 2a. Use this restriction together with the many simple seven divisors in fixed finite windows.

## Which marked primes can lead to a divisor of the seed?

Write a=v₂(n). Call s a terminal candidate if there exist a prime q other than 2 and 3 and an integer j<s such that q divides 2^a+1 and q−1=2^j(s−1). This arithmetic test allows missing intermediate primes. Every actual shift-one run ending at such a divisor passes the test, by the previously checked Fermat length bound. Write I(n) for the simple seven divisors that fail the test, and L(n) for the residual Mersenne leaves already defined in ForestChains.

**New exact criterion.** `exact_H3_iff_interior_and_mersenne` proves that the registered H3 is equivalent to the existence of one absolute M such that |I(n)|≤M and |L(n)|≤M for every registered n. Terminal candidates with a non-Mersenne start can be dropped from the old counting criterion. All three registered sieves are retained.

For a=u·v with v odd, a terminal candidate s either leads to a divisor of 2^u+1 or satisfies 2p∣s−1 for some prime p∣v. This follows by taking the order of −2^u modulo the final prime. For s≡7 modulo 24, v₂(s−1)=1; thus at a given endpoint the shift and start are unique. If every prime factor of v is at least T, at most ω(2^u+1) terminal candidates occur among the simple seven divisors up to T. Together with the earlier effective window, this bounds a or produces a small prime of v. Iterating gives the explicit recursive bound `peelBound M k u` for a whenever |I(n)|≤M and Ω(v)≤k. The dyadic part is controlled as well: 2^e∣a implies e<2T_{2M+43}, since all simple seven divisors in that window must be interior once e is that large. Finally Ω(v)≤|L(n)|+12 supplies the depth of the iteration.

For prime a every terminal candidate s that is an odd prime satisfies 2a∣s−1. For every a≥1,000,000, deleting *all* residual primes congruent to 1 modulo 2a leaves abundance greater than 1.1403 (`off_progression_abundance`). This includes all actual terminal runs for prime a.

## Mersenne starts in prime-power layers

Let a=p^k, where p is any odd prime. If a Mersenne prime s=2^t−1>3 is a terminal candidate, `mersenne_terminal_short_period` gives a layer i<k where the even positive number m=t−1 satisfies both
`p^(i+1) ∣ 2^m−1` and `m < p^i(p−1)`.
Take the first layer where q divides 2^(p^(i+1))+1. The previous seed does not contain q. The order of −2 modulo q is then exactly p^(i+1), which divides the odd part of s−1. The prime q also divides the quotient of this seed by the previous one. That quotient is at most 2^(p^i(p−1)), giving the strict upper bound on m.

Consequently, if 2 has full multiplicative order modulo each of p through p^k, every residual Mersenne leaf lies in I(n). In that subfamily `full_order_exponent_bound` gives a≤peelBound M (M+12) 1 whenever |I(n)|≤M, uniformly in both p and k.

The joint estimate `terminal_layer_budget` applies to every odd multiplier v>1. Assign distinct marked starts s to endpoints q dividing 2^(dv)+1 but not 2^d+1. If q−1=2^j(s−1) and 2^b≤s−1, then Σ(j+b)<d(v−1). Distinct starts have distinct endpoints, and the product of those primes divides the quotient of the two seeds.

For d=p^i and v=p, let D=lcm(2,ord_{p^(i+1)}(2)), let h count the distinct Mersenne starts on that layer, and let J be the sum of their shifts. Each positive Mersenne exponent minus one is a distinct multiple of D. The checked `mersenne_layer_count` therefore gives
`D·h(h+1)+2J < 2p^i(p−1)`.
In particular h≤1 whenever 3D≥p^i(p−1).

**Exact missing bound.** Find an absolute M bounding both |I(n)| and |L(n)| for every registered n. Even for prime a the lower bound on the abundance outside terminal runs supplies no upper bound on |I(n)|. For the remaining order cases the one-start-per-layer argument does not apply.

## Missing layers when the even order has index at most three

For each fixed prime p>3, `empty_mersenne_layers` constructs an arithmetic progression N+hP of layers. On this progression, if 3D≥p^i(p−1), no marked Mersenne prime can have an endpoint in that layer. The candidate exponent t would be prime and satisfy 6t=6+c·p^i(p−1) for one of 1≤c≤5. Euler's theorem gives a common progression on which each right-hand side retains its own fixed divisor greater than 6 and smaller than t.

If the order condition holds on all layers of p^k, every layer admits at most one terminal Mersenne start. Each of the missing layers therefore counts against k≤|L(n)|+12. The Lean theorem `third_order_height` bounds k for fixed p and |I|≤M. Using the finite window for prime divisors of a gives `third_order_exponent_bound`, a single bound on a in terms of M valid as p>3 and k both vary in this subfamily.

The remaining tower problem is to remove the order assumption. One route is to match every non-interior Mersenne leaf to a distinct prime of the full seed. The difference between the total prime multiplicity of the seed and the number of matched primes is then at most |I|+13. Missing layers can consume this difference even where neighboring layers support several Mersenne starts. For uniformly many missing layers at any fixed p, apply lifting the exponent to 2^m−1: p^(i+1) dividing it implies that all but a fixed power of p^i divides m. This leaves a finite list of coefficients in t=1+c·p^j. The universal bound on |I| and |L| remains open.

## Removing the order condition in every fixed tower

Call a prime q compatible if q−1=2^j(s−1) for some Mersenne prime s≡7 modulo 24. This test does not require s to divide n. Define U(z) as Ω(z) minus the number of distinct compatible prime divisors of z. The positive difference counts all prime factors with multiplicity, granting one rebate per compatible prime. Every non-interior residual Mersenne leaf maps to a distinct compatible prime divisor of the seed. Combining this injection with Ω(2^a+1)≤|L(n)|+13 gives
`U(2^a+1) ≤ |I(n)|+13` (`unmatched_seed_bound`). Also U is monotone on positive divisibility chains.

For any fixed u>0 and any odd prime p, write zᵢ=2^(u·p^i)+1. The theorem `unconditional_empty_layers` gives a full arithmetic progression of i for which no prime newly dividing zᵢ₊₁ is compatible, with no multiplicative-order assumption on p. Indeed, an endpoint coming from s=2^(m+1)−1 would force p^(i+1)∣2^m−1 by taking the order of −2^u modulo q. The seed quotient bounds m<u·p^i(p−1). Put C=vₚ(2^(p−1)−1). Lifting the exponent shows p^j∣m at i=C+j, so m=c·p^j for one of finitely many c. Since m+1 must be prime, the simultaneous congruence obstruction `affine_prime_gaps` excludes all the candidates on one progression.

Every excluded layer raises U strictly: the seed grows by a nontrivial factor and introduces no new compatible prime rebate. This works even when the quotient repeats an older prime. Thus `interior_tower_height` bounds k uniformly for all registered n with a=u·p^k·w, w odd, |I(n)|≤M, for each fixed u,p,M.

## Distinct odd divisors of the exponent

For fixed u>0, M and r, `interior_distinct_cofactor` bounds a throughout the family a=u·v, v odd, |I(n)|≤M and ω(v)≤r. The earlier small-prime alternative supplies a bounded p dividing v. Remove the *whole* p-primary part of v using the fixed-tower height bound. The new core has finitely many possibilities and the number of distinct primes remaining drops by one.

Two consequences refer to the exact registered family:
* `odd_interior_bound`: for all odd a, the interior count alone provides a uniform exponent bound, since ω(a)≤3 already holds. This includes arbitrary odd prime powers and mixed odd exponents.
* `exact_H3_iff_interior_and_distinct_even`: H3 is equivalent to one absolute M bounding |I(n)| for all registered n and bounding ω(v) when a=2^e·v is even and v odd. Indeed, bounded |I| already bounds e, leaving only finitely many initial cores 2^e. All three registered sieves are retained.

**Exact missing estimates.** Prove |I(n)|≤M for all registered n and ω(odd part of a)≤M for even a. No upper bound for either count follows from the new equivalence. A more focused first target is the even-exponent inequality with a bound depending on |I(n)|. If it fails at bounded |I|, the fixed-tower and finite-core arguments show that arbitrarily many *distinct* odd primes must enter the exponent. For fixed e, examine the cyclotomic factors of 2^(2^e·v)+1 for squarefree odd divisors of v. The unmatched-multiplicity estimate allows only |I|+13 unrebated prime factors in the whole seed. The corresponding odd-exponent problem is now exactly the uniform upper bound on the interior count.

## Small dyadic shifts forced by the squarefree divisor lattice

For a=2^e·v with v odd, put X=2^(2^e). For each squarefree d dividing v, the positive cell Φ_(2d)(X) is congruent to 1+X modulo 2X. The prime-adjoining cyclotomic identity works in the ring modulo 2X because X²=2X=0 there and (1+X)²=1. The product of the cells divides 2^a+1. Their total unmatched multiplicity U is at most |I(n)|+13. The more selective cost that rebates only compatible primes q with 2X dividing q−1 charges every cell at least once. Hence `bounded_shift_count` gives
`2^ω(v) ≤ |I(n)|+13 + #{compatible seed primes q : 2X does not divide q−1}`.

For such a compatible root q=1+2^j(s−1), with marked Mersenne prime s, the shift satisfies e≤j<2^e. The theorem `failure_forces_fixed_shift` proves that if H3 fails while the interior count stays bounded, infinitely many distinct such prime endpoints occur for one fixed positive e and one fixed j in this range, in actual registered seeds. For e=2 the only possible shift is j=3: q≡1 mod 8 makes 2 a quadratic residue modulo q. Applying Fermat to a square root shows that 16 divides q−1. The cell witness excludes divisibility by 32.

## Actual Mersenne runs

An arithmetic match alone allows composite or absent intermediate vertices. The theorem `exceptional_seed_runs` bounds by 2|I(n)|+55 the number of seed primes other than 3 that lack an entire consecutive run of residual primes starting at a residual Mersenne leaf. In the finite forest, the sum of the number of branching vertices and the number of roots is at most the number of leaves. Distinct simple seven primes outside I inject into seed roots, and every residual Mersenne leaf starts a doubling run. Together these facts leave at most 2|I|+55 starts which are not Mersenne leaves. Two seed roots cannot terminate runs from the same start, since the higher run would supply the lower root through its successor.

For a=4v with v odd, let C(n) count distinct seed roots q at the end of a four-prime run s, 2s−1, 4s−3, q=8s−7 where s is a residual Mersenne leaf and all four primes divide n. The kernel-checked `four_run_count` proves
`2^ω(v) ≤ 3|I(n)|+68+C(n)`.
Thus unbounded ω(v) at bounded |I| in this branch would require arbitrarily many such complete four-prime runs simultaneously in a single registered number. The estimate does not require any conjecture on simultaneous primality.

**Remaining lemma.** For all registered n, bound |I(n)| absolutely. For the even branch also bound ω(v) at bounded |I|. A concrete sufficient target when e=2 is a bound C(n)≤B(M) uniform for |I(n)|≤M. For e≥7 the bounded-shift estimate still applies. One possible approach is to remove whole Mersenne runs from the exact balance: a run of length j+1 from s=2^t−1 to q=2^j(s−1)+1 contributes exactly 2^(t+j)/q in abundance. Quantitative control of the complementary components or of the number of such runs remains missing.

## Removing complete runs from the balance

Write Q for the residual prime support and V for the union of the complete runs from Mersenne leaves to seed roots. If a run starts at s=2^t−1, its vertex of index i is x_i=2^i(s−1)+1. The exact abundance of its prefix through index j is 2^j(s+1)/x_j. Two different starts cannot share vertices, by the uniqueness of the odd part of s−1 and the mark s≡7 mod 24.

The theorem `registered_run_min_shift` proves j≥2 in every branch. A Mersenne prime above 3 cannot itself be a seed root. At index one the endpoint would be 5 mod 8. Odd a permits only 1 or 3 mod 8, the registered sieve excludes a≡2 mod 4, and a multiple of four forces every seed root to be 1 mod 8. The starts 7 and 31 are absent, and the first successor of 127 is composite. For each prime t from 13 through 127 a kernel-evaluated proper-divisor certificate eliminates one of the first three vertices. Hence every complete run has t≥128.

For a lower bound A≥4 on the starts, `complete_run_product` bounds their combined abundance by (A+1)/(A−3). A single run contributes at most (s+1)/(s−1), and two different Mersenne starts s<s' satisfy s'≥2s+1. Applying the bound with A=2^128−1 yields

`∏_{q∈V}(q+1)/q ≤ 2^128/(2^128−4)`,
`∏_{q∈Q∖V}(q+1)/q > 11403484/10000000`.

These bounds include every complete component at once and have no dependence on how many such components occur.

## Reducing the even cofactor to primes 1 modulo 15

Let a=v₂(n)=2^e v with v odd and e>0, and write I=|I(n)|. The exact registered sieves force e=2 or e≥7. For k=3 and k=5 separately, at most 2I+55 prime factors of v, **counting multiplicity**, have residues other than 0 and 1 modulo k. In fact the estimate applies to any list of factors in these residue classes whose product divides v.

To see what pays for a factor p, compare the seeds before and after adjoining it. Their quotient is an integer because p is odd. A multiplicative character that is one on every complete seed endpoint but differs between the two seeds forces the quotient to use an exceptional seed prime. The full even seed is prime to 3 and every other prime in it has multiplicity one by the balance. Thus all such steps together cost at most the 2I+55 exceptional roots of `exceptional_seed_runs`.

When 128 divides a, each complete run contains its first seven vertices. Testing the prime Mersenne exponent classes modulo 10 forces every vertex to be 1 modulo 11. The first three vertices also force t≡1 mod 4, and a fifth vertex forces t≡1 mod 12, so every vertex is 1 modulo 13. The residues of the seeds modulo 11 and 13 detect the changing factors for k=5 and k=3 respectively.

When a=4v, every complete run has j≥3. The character for k=3 uses moduli 9 and 13. The only possible classes of t modulo 12 are 1 and 5. The latter class stops before index four, where 13 divides the vertex. Its endpoint is 7 modulo 117. The former gives endpoint 1 modulo 117. On units modulo 9 and modulo 13, map the primitive root 2 to 2 in the group of order three modulo 7, and multiply the two values. This character is one at both endpoint residues and distinguishes 16^u+1 for u=1,2 mod 3.

For k=5 the modulus is 349525=25·11·31·41. The prime t is 1 mod 4 and different from 5. Of the possibilities 1,9,13,17 mod 20, the classes 9 and 17 hit multiples of 11 at or before the third successor. The class 13 hits a multiple of 11 at position six, leaving j=3,4,5. Thus every complete endpoint is congruent to one of 1, 65521, 131041, 262081 modulo 349525. The first character maps the primitive roots 2,2,3,6 in the four input groups to the powers 1,4,2,3 of 3 modulo 11, then multiplies the values. Pair this with the fifteenth power modulo 31. The pair equals one at all four endpoint residues. It distinguishes the four classes of 16^u+1 for u nonzero modulo 5. `RunCharacters.lean` checks the character tables, their multiplicativity, the possible endpoints and the separation of the seed residues in the kernel.

Consequently, if R₁₅(v) counts distinct prime divisors of v congruent to 1 modulo 15, then

`ω(v) ≤ R₁₅(v) + 4I + 112`.

The theorem `exact_H3_iff_interior_and_residue_fifteen` proves that the **exact registered H3** is equivalent to simultaneous uniform bounds on I for all registered n and R₁₅(v) in the even branches. The odd branch still requires only I. The two exceptions 3 and 5 in the distinct-prime inequality account for the additive two.

**Remaining lemma.** For each M, bound R₁₅(v) by some B(M) for all registered even exponents a=2^e v with I≤M. An independent absolute bound on I for all registered n is also still needed. Any fixed finite list of residue tests still allows prime divisors congruent to one modulo their common period. A sufficient stronger mechanism would charge every distinct prime outside 1 mod 3^b to the same bounded exceptional budget for arbitrarily large b, with a bound independent of b. The result here establishes the stated moduli 3 and 5.

## A joint exceptional budget modulo 45

In every registered even branch, let L be any list of factors of v whose product divides v. If every entry is coprime to 15 and is different from 1 modulo 45, then `even_joint_factor_budget` gives |L|≤2I+55, with repeated factors allowed. Each change in one of three characters consumes a prime from the same exceptional part of the seed. For the two earlier characters the argument works for any starting core 4·2^(e−2), since its odd multiplier modulo 3 or 5 is a unit.

The third character distinguishes adjoining 4 or 7 modulo 9. It uses the primes 19,37,73,109, all divisors of 2^36−1. In the residue classes t=5,17,29 modulo 36 the run hits 13 at index four, in class 25 it hits 37 at index one, and in class 13 it hits 37 at index seven. These small primes cannot themselves be run vertices since every start is at least 8191. The remaining exponent class 1 gives residue 1 at every index. The local cubic characters send primitive roots 2,2,5,6 respectively to powers 1,2,2,2 of 2 modulo 7. The product is one at every permitted complete endpoint. The finite character identities are verified after projecting to three cube roots of unity and zero.

Counting the two possible remaining primes 3 and 5 separately now gives

`ω(v) ≤ #{p prime : p|v, p≡1 mod 45} + 2I + 57`.

The exact registered theorem is equivalent to uniform bounds for I and this last prime count in even exponents (`exact_H3_iff_interior_and_residue_fortyfive`).

**New route to the remaining cofactor count.** Consider (2^(u·p)+1)/(2^u+1) for u=2^e and an odd prime p|v. If all its factors terminate complete runs, the product is close enough to a power of two that the sum of t+j equals u(p−1). Comparing the leading deficit on the two sides should force a starting exponent t=u+1. Different singleton prime layers are coprime in the squarefree even seed, whereas only one seed root can end a complete run from that particular start. The intended bound is at most one entirely complete singleton layer and at most 2I+55 other layers. The formal proof of this route and the absolute bound on I remain open at this checkpoint.

## Removing the even-cofactor condition entirely

The theorem `exact_H3_iff_interior_only` identifies the remaining lemma for the **exact** registered H3:

`∃ M : ℕ, ∀ n, RegisteredNumber n → (interiorFactors n).card ≤ M`.

No extra count of prime divisors of the exponent is needed in either parity. For every even u≥4 and every factorization a=u·v with v odd, `even_interior_cofactor_count` proves the unconditional inequality `ω(v) ≤ 2|I(n)|+56`. This includes the primes in the previously outstanding class 1 modulo 45.

For each odd prime p dividing v, write X=2^u and W=(X^p+1)/(X+1). The whole even seed is squarefree by the factorization coordinates, and 3 does not divide it. Thus every prime q dividing W is new relative to X+1. The multiplicative order of −X modulo q is precisely p, so different p cannot share a witness.

Suppose all prime factors of W terminate complete Mersenne runs. Label each by its initial Mersenne exponent t and final shift j. The t are distinct because one start can have only one seed endpoint. The root q=2^j(2^t−2)+1 satisfies

`1+2^(−t) < 2^(t+j)/q ≤ 2^t/(2^t−2)`.

Writing B=Σ(t+j), the product 2^B/W lies in [1,2). So does 2^{u(p−1)}/W, by the defining equation for W. The powers of two must coincide. Put x=2^u. The common ratio lies strictly between 1+3/(4x) and 1+1/x. The lower one-root estimate excludes every t≤u. If u+1 is absent, oddness of each t and evenness of u give t≥u+3 throughout. The product estimate over distinct Mersenne starts then gives an upper bound 8x/(8x−4), strictly below 1+3/(4x). This contradiction is `pure_layer_start`.

Consequently every W contains either an exceptional root or the endpoint from the single fixed start 2^{u+1}−1. There are at most 2|I|+55 exceptional roots and at most one endpoint at that start. Injecting the prime divisors of v by their orders gives the claimed count. Unlike the finite character restrictions, this argument does not require any residue condition on p.

**Remaining lemma.** Bound the cardinality of `interiorFactors n` absolutely over the registered family. An interior prime s is 7 mod 24, the odd part of s+1 is either 1 or one prime congruent to 1 mod 3, and there is no seed root q≠2,3 with q−1=2^j(s−1) for j<s. In particular the unconditional problem persists when the exponent a itself is an odd prime. There is no proof of the required absolute bound here.

A further structural target is to replace exceptional *runs* by seed-root tree components containing a vertex with 3 dividing h+1. There are at most fourteen such vertices by the registered balance. In a component without one, all leaves are Mersenne and the abundance telescopes to a power of two over its root, even when the tree branches. Extending the product bound and the forced-leaf argument to disjoint components would give an absolute bound for ω(v), independent of the interior count. This extension would still leave the absolute interior-count lemma open.

## Odd exponents are prime or semiprime

For every registered number whose exponent a is odd, `registered_odd_prime_or_semiprime` proves that a is prime or a product of two primes, including a prime square. Thus Ω(a) ≤ 2 with multiplicity. Sizes of the individual primes still need a uniform bound.

For any divisor d of the seed, take all residual primes whose unique highest ancestor divides d. Let B be the total 2-adic valuation of their successors and let C be the 3-adic valuation of d plus the total 3-adic valuation of those successors. Their exact abundance is 2^B 3^C/d, and C is additive when a product divides the seed. This includes every branch of every selected tree. Since the abundance is in [1,3^14/2^22), whenever d lies within a factor 33/32 of 2^m the only possible pairs (C,m−B) are (0,0), (2,3), (7,11), (12,19), and (14,22). For a subseed d=2^u+1 with u≥5 the first pair is excluded. If 2^(up)+1 also divides the seed, its quotient by 2^u+1 either has zero cost or the larger subseed uses all fourteen units.

A quotient of zero cost forces the actual residual prime 2^(u+1)−1 in its descendant trees, with u even. The abundance of those trees equals 2^{u(p−1)}/d and lies strictly between 1+3/(4·2^u) and 1+1/2^u for u≥3 and p≥2. All leaves are Mersenne primes. Their odd exponents are distinct, so successive values of leaf+1 grow at least fourfold. Bounding the forest by its leaf chain potentials gives at most 3A/(3A−8) if leaf+1≥A throughout. At A=2^(u+2) this is too small, while a leaf at or below 2^u is too large. The forced exponent u+1 is therefore odd. The fourfold geometric leaf estimate follows the Mersenne-tail argument of S. W. Graham, *Unitary Perfect Numbers with Squarefree Odd Part*, Fibonacci Quarterly 27 (1989), pp. 317–322. The application to arbitrary seed-divisor components and the restriction on the exponent are new here.

For an odd base u≥5 an extension by an odd factor greater than one must consequently exhaust all fourteen units. A second nontrivial extension would be free and force u times the first odd factor to be even. If a product of three odd factors greater than one contains none at least five, it is 27 and the first registered sieve excludes it.

**Remaining lemma.** A single upper bound for the cardinality of interiorFactors over all registered numbers is still needed. Even an arbitrarily large prime a is not yet excluded.

## An absolute bound on the number of distinct primes in the even cofactor

Write a = uv with u even, u ≥ 4 and v odd. The kernel-checked theorem `registered_even_cofactor_two` gives ω(v) ≤ 2, independent of the interior count and of u. Taking u to be the full power of two in a covers every registered even exponent by the dyadic sieve.

For every p dividing v, the cell w_p = (2^{up}+1)/(2^u+1) divides the full squarefree seed. Its prime divisors have order p for −2^u modulo the prime, so the cells are pairwise coprime and coprime to the base. Their total ternary cost plus the base cost is at most 14. Two cells of zero cost would contain the same Mersenne vertex 2^{u+1}−1. The prime at the root of its component would then give both orders, so at most one cell is free. When u ≥ 5, every positive cell already uses the entire budget left by the base, allowing at most one such cell. When u = 4, the base 17 has exact cost 2, every free cell would contain the excluded vertex 31, and each positive cell costs at least 5. The remaining 12 units allow at most two.

**Remaining lemma.** Bound |I(n)| by an absolute constant for all registered n. Neither the odd prime-or-semiprime result nor the even two-prime result bounds the sizes of the remaining prime factors.

## Descent for a seed with a single prime other than three

`exact_H3_iff_two_root_interior` reduces the exact H3 to an absolute bound on the interior count restricted to registered numbers for which the seed 2^a+1 has at least two distinct prime divisors other than 3. Equivalently, `exact_H3_iff_two_seed_roots` asks for an exponent bound on this same subfamily.

If a simple prime q≠2,3 divides n and (2^a+1)(q+1)=2^k(2^{a−k}+1)q, then dividing n by 2^k q preserves unitary perfectness, the unique repeated odd prime and its exponent 19. This follows by factoring the unitary divisor sum on coprime factors. For 2^a+1=q take k=1. For 2^a+1=3q take k=2. Short factor-chain certificates verify that the smaller number satisfies all 117 congruence exclusions from the registered ancestors. In the odd branch the smaller exponent is a−2, in the even branch it is a−1 and is odd. A multiple of three at least nine never admits either step, because its seed is the product of two factors each greater than three. Thus every odd registered exponent is within four of a registered exponent where descent stops. The gap is at most five for an even exponent.

For a≥72 divisible by three write a=3u. Both 2^u+1 and 2^{2u}−2^u+1 exceed 3^14, so each contains a non-3 prime. They divide the seed and cannot share a non-3 prime since those roots have multiplicity one. For a not divisible by three, the seed is squarefree also at three, by reduction modulo nine. If it has just one root q other than three it is q or 3q and the descent applies. This proves the reduction quantitatively. A bound B for the two-root exponents yields a bound max(B,71)+5 for the full family.

**Remaining lemma.** Prove there is M such that (interiorFactors n).card ≤ M for every registered n with at least two distinct prime factors other than three in 2^(v₂(n))+1. This includes prime exponents whose Wagstaff quotient is composite. There is no proof of this uniform M.

## The exact ternary cost of a proper odd subseed

`proper_odd_subseed_cost` proves that whenever a=ur with u odd, u ≥ 7 and r an odd integer >1, the components of 2^u+1 use exactly seven of the fourteen units of ternary valuation. More generally any seed divisor 2^u+1 with u≥6 costs either 7 or 14. A closed forest whose successor budget is at most two has abundance below 1.102. The previous six-unit certificate gives this by retaining its variable discount exponent. If such a divisor w had cost exactly two, its abundance numerator would be nine times a power of two. In the interval (3/4)2^t ≤ w ≤ (65/64)2^t the next possible numerator is at least (9/8)2^t, which is too large. Apply the exclusion both to 2^u+1 and to its quotient in the full seed. This removes costs 2 and 12, and cost 14 for a proper odd subseed was already impossible by the forced Mersenne vertex.

A specific remaining subfamily consists of a=pq with distinct large odd primes. Their separate subseeds both have cost seven and have disjoint residual components. For a prime exponent of a subseed, the required abundance is (3^7/2^11)/(1+2^(−p)); its successors have ternary budget at most six. At most one of the two components can contain 17. An exploratory dyadic search without 17 found no surviving prefix for that target by level 32, using both Fermat tests for primality and the global tail bound. That finite search is not yet a Lean certificate. The absolute interior bound for two-root seeds, including prime a, remains open.

## A finite test for two large distinct odd factors

`proper_odd_subseed_balance` proves the exact abundance formula above. `coprime_odd_components_disjoint` shows that coprime odd powers cannot have a seed component in common. The order of −2 modulo a shared non-3 root would divide their gcd, forcing that root to divide three.

`HalfForest.search_open_of_actual` proves that if a seven-cost odd subseed with u≥64 avoids 17, then `HalfForest.searchClosed k 4 ∅ = false` for every depth k. The search extends the support from p≤2^L to p≤2^(L+1). A candidate p+1 is a power of two times a power of three times a product of available smaller primes; each candidate's dyadic power is determined by the interval. The Fermat tests at 2 and 3 discard only composites. The search uses the exact rational tail bound and the prefix abundance. The remaining numerical statement for excluding two distinct odd factors both ≥64 is `HalfForest.searchClosed 29 4 ∅ = true`. The separate floating-point experiment suggests this equality; only a kernel evaluation or an independently certified finite proof would establish it. The full H3 still requires a uniform bound for the two-root case.

## A small prime in every odd exponent with two distinct prime factors

The finite test above now has a kernel proof. `finite_half_exclusion` proves `searchClosed 29 4 ∅ = true`. Its proof is divided into small modules so each kernel invocation fits the single-worker, 4 GiB address-space limit. The enumeration is checked with `decide +kernel`. `absent_seventeen_half_exclusion` then contradicts the exact balance of any proper odd subseed of exponent at least 64 whose residual component omits 17. Thus every such component contains 17.

For an odd registered exponent a=pq with distinct primes p and q, the two components are disjoint. Applying the preceding obstruction yields `odd_distinct_semiprime_has_small_factor`, namely min(p,q)<64. This bounds the smaller factor by 61. The axiom audit of the joined result reports only propext, Classical.choice and Quot.sound.

**Remaining lemma for H3.** Find an absolute bound on the number of interior vertices among all registered n whose seed has two distinct prime factors other than three. In particular, the larger prime in the odd distinct-semiprime case is unbounded by the present argument. Prime exponents and squares of primes are separate cases.

## Classification of all odd registered exponents

`odd_exponent_three_forms` proves that an odd registered exponent is prime, or is p² or 3p for a prime p≥67. Indeed `SmallFactor.only_three` shows that three is the only prime below 64 that can divide an odd registered exponent. The three sieves remove most of these primes. For d = 23,31,43,47,53,61, a factor of 2^d+1 leads by successive prime factors of q+1 to an excluded vertex. The largest root on these six paths is 768614336404564651. Its primality and the other large primality claims use Lucas certificates and kernel-evaluated modular powers. The dyadic certificate above excludes distinct prime factors both ≥64, and the third sieve excludes the exceptional square 9.

**Remaining lemma.** Bound the prime parameter in each of these three odd families and bound the even branch, or bound the interior count for all two-root seeds. For a=3p the complementary seed cell has a factor of 3, so its successors also have budget at most six. A two-sided version of the finite abundance exclusion could rule out unbounded p in this branch.

## A uniform bound for the entire odd exponent family 3p

`triple_factor_bound` proves p < 33·2³³+12 whenever the registered exponent is 3p and p is odd. No primality assumption on p is needed. `exact_H3_iff_even_prime_square` reduces exact H3 to bounding only two-root numbers whose exponents are even, prime or prime squares.

Set X=2^p and factor X³+1=(X+1)(X²−X+1). Each cell uses exactly seven units including its own factor of 3, leaving at most six for successors. Their forests are disjoint. For p≥64 the first forest must contain 17, so the second omits 17. If B denotes the second abundance, B·2048·(X³+1)=2187·X²·(X+1). Thus 2048B approaches 2187 from above. In `HalfGap.two_sided_exclusion` the original finite table also excludes a narrow interval on this side. Every examined prefix has odd denominator bounded by D=(2³³)!. A strict overshoot in its cross-multiplied numerator costs at least one, and oddness rules out equality. Since D≤2^(33·2³³), p≥33·2³³+12 gives a contradiction. The three main declarations passed the kernel and axiom checks under the one-worker, hard 4 GiB limit.

**Remaining lemma.** Bound the two-root family for even, prime and prime-square exponents. For odd a=p² with p≡2 mod 3, the complementary cell is 2 mod 3, so it has a large root r≡2 mod 3. Removing that unparented root saves one successor charge. Show the resulting forest still fits the two-sided window when p is sufficiently large. The p≡1 mod 3, prime and even cases require separate arguments.

## Squares with a complementary prime factor congruent to 2 modulo 3

For registered a=p², put W=(2^(p²)+1)/(2^p+1). If p≥33·2³³+12 then p and every prime factor of W are 1 modulo 3. In particular this bounds all p≡2 modulo 3 by 283467841548 (strict). The exact equivalence is exact_H3_iff_even_prime_pure_square in SquareFactor.lean.

The complementary component omits 17 and has cost seven. A prime r≡2 modulo 3 in W pays at least one unit and is unparented. Erasing r preserves closure and leaves at most six units. Write x=2^p, y=2^a. The complementary abundance B satisfies 2048 B x(y+1)=2187 y(x+1). For p≥33·2³³+12 and r≥2^64, B r/(r+1) falls in the forbidden two-sided interval. The order of −2 modulo any complementary root r≠2,3 is p²: disjointness excludes order dividing p. Thus r≥p²+1 exceeds the cutoff already at the stated bound. The lifting identity W≡p modulo 3 supplies the requisite root whenever p≡2 modulo 3. All six new declarations were kernel checked with one worker on one CPU, 4 GiB hard address-space limit, with only the three standard axioms.

**Remaining lemma for squares.** Bound p for the registered case p≡1 modulo 3 with every prime of W also 1 modulo 3. In this case W spends no unit at its own roots or in its factorization at 3. Its forest has seven successor units. Try the seven-unit variant of the exact HalfGap table, then exploit disjointness from the six-unit forest containing 17 if necessary. The prime and even branches remain open.

The integer exploration in seven_window.py (using the original lower cutoff) leaves eight prefixes at level 60 and zero at level 61. This computation is not yet Lean certified. To cover the slight overshoot of the complementary abundance, replace the prefix denominator cap in HalfGap by the one at level 61. For sufficiently large p the overshoot is below the resulting rational gap. The certificate still needs a seven-unit version of search coverage, with range (8-spent P), and a kernel proof of the finite table.

## Higher even exponents and the seven-unit certificate

Unconditionally, for a registered exponent a=2^e v with v odd and e≥3, either v=1 or v=p^k for a single prime p and 1≤k≤4 (higher_even_exponent_shape in DyadicCofactor.lean). In the exceptional a=4v branch the earlier limit of two distinct prime factors is supplemented by four_no_prime_ninth: every multiplicity is at most eight.

The new pure_layer_parent theorem forces both s=2^(u+1)−1 and 2s−1 into a zero-cost layer with u≥6. After removing s, every other Mersenne leaf has r+1≥4(s+1). At most one new bottom vertex comes from a multiple of s. If all such multiples are at least 8s, the geometric tail is too small: with x=2^u the difference between the required lower bound x(x+1)/(x²+1) and the upper bound is x(x²−42x+5)/((3x−1)(8x−5)(x²+1)), positive for x≥64. In a pure layer every vertex is 1 modulo 3; the only possible even multiplier of s below 8 is then 2.

Consequently a pure layer requires u+1 prime and 2^(u+2)−3 prime. These are impossible if u is 2 modulo 3, 4 modulo 5, or 6 modulo 10 (in the last case 11 divides the second number). Every u=2^e with e≥3 meets at least one obstruction. Its first odd-prime extension saturates the total budget of fourteen. Two such initial extensions cannot coexist, and all subsequent layers cost zero. For p>5 the same obstruction returns at u·p^4. For p=3 a residue 4 modulo 5 must appear at one of the next four layers, and for p=5 a residue 2 modulo 3 at one of the next two. At base 4 the two levels 4p^4 and 4p^8 are both obstructed for p≠5, or 4p and 4p³ for p=5. This gives the stated ninth-power exclusion.

SevenForest, SevenCoverage and SevenCertificate now prove candidate coverage with budget seven and the two-sided window up to L=61. SquareWindow proves that the single Boolean equality SevenWindow.searchClosed 57 4 ∅ = true suffices to bound all registered squares and reduce H3 to even and prime exponents. The same equality implies e≤66 for all mixed even exponents (v>1). **The equality is still pending.** The saved disjoint portions in SevenTableParts were kernel checked, while the full tree of 176414 live nodes currently has only an independent integer check. The remaining noncomputational bounds include the prime-exponent and pure dyadic families and the sizes of the possible odd primes in mixed cases. Each new theorem was checked with pinned Lean and Mathlib, one thread on one CPU and hard 4 GiB; only the three standard axioms appeared.

## Pending even-branch arguments and certificate checkpoint

The sequential certificate restarted at batch 58 after its last log stopped advancing. At this checkpoint the counter has reached 101 of 3005. The exported files in SevenTableParts are the kernel-checked prefix; internal retry splits can make the file count larger than the batch count. SevenWindow.searchClosed 57 4 ∅ = true still requires verification of the remaining batches.

Three drafts, not yet kernel checked, give proposed improvements to the even classification. Check them sequentially at the next idle Lean slot. They do not enter verify.py until accepted by the kernel.

* For a=4v, suppose p and q are distinct odd primes dividing v. The seed factors w_p=(2^(4p)+1)/17 and w_q are coprime (the order of −16 at a root is p or q, respectively). Their components are disjoint and disjoint from the component of 17. The latter costs two. Each 17w_p costs seven or fourteen, so each w_p costs five or twelve. The total budget forces both to cost five. With A_p the abundance of its component and x=2^(4p), 17w_p=x+1 gives A_p(x+1)=4131·2^b. Since A_p<2 and x≥4096, b+12≤4p; hence A_p≤4131/4096. The remaining seed divisor h=(2^a+1)/(w_p w_q) costs four. ForestSix.forest_budget_product and exceptional_product give A_h < (11398/10000)/(20173/20000)^2 < 11204/10000. The product A_p A_q A_h is now below 3^14/(2^22+1), contrary to the exact balance and a≥22. These two rational comparisons were evaluated with exact fractions. Drafts/FourDistinct.lean is the pending formalization of four_cofactor_at_most_one.
* For e≥3, obstruction_at_layer rules out p^(i+1) dividing v when u=2^e and u·p^i is 2 modulo 3 or ±1 modulo 5 (u is even, so 1 modulo 5 gives 6 modulo 10). The four possible residues u modulo 30 are 2,4,8,16. For each admissible odd prime residue p modulo 30, at least one of i=1,2 meets the obstruction. This finite arithmetic claim was independently checked. Drafts/NoCube.lean aims to remove k=3,4 from higher_even_exponent_shape; make obstruction_at_layer public or place the new theorem in DyadicCofactor before replay.
* In the exceptional case a=4v, for p≠5 both 4p² and 4p⁴ are ±1 modulo 5, because p² is ±1 modulo 5. For p=5 use indices 1 and 3 modulo 3. The two positive layers would each saturate the budget. Drafts/FourMultiplicity.lean uses this to target multiplicity ≤4 in place of ≤8.

The formal status of H3 and the outstanding prime-size bounds are unchanged by these drafts.

## A single odd prime in all mixed even cases

For every registered number with a = v₂(n) = 2^e v, v odd and e ≥ 2, the kernel-checked theorem `even_cofactor_shape` gives v = 1 or v = p^k for one prime p. For e = 2 the multiplicity satisfies 1 ≤ k ≤ 4. For e ≥ 3 it satisfies 1 ≤ k ≤ 2. These bounds are independent of the seven-unit table.

* `four_cofactor_at_most_one` excludes two distinct odd prime divisors of v when a = 4v. Their disjoint components would each have ternary cost five and abundance at most 4131/4096. The complementary component has cost four and abundance below 11204/10000. Multiplying the three upper bounds contradicts the required lower bound 3^14/(2^22+1).
* `dyadic_no_prime_cube` and `four_no_prime_fifth` exclude the higher multiplicities. In the former, an exact residue check modulo 30 produces a positive-cost layer at index 1 or 2 after the first layer has exhausted the budget. In the latter, two intermediate layers must both have strictly increasing cost and the first already reaches 14.
* The three lemmas and the combined statement passed pinned Lean 4.33.1 with one worker on one CPU and a hard 4294967296-byte address-space limit. Their axiom reports contain exactly propext, Classical.choice and Quot.sound. The combined statement used 1519184 KiB peak RSS. The proofs and their dependencies are included in verify.py.

The seven-unit calculation had kernel certificates through batch index 122 (123 of 3005) when these lemmas were checked. It resumed at index 123, subdividing large batches within the same memory cap. The exact pending table lemma is `SevenWindow.searchClosed 57 4 ∅ = true`. It bounds the entire prime-square subfamily and the height e when v > 1. Even with that lemma the unbounded parameters include prime exponents a, pure powers of two a = 2^e, and the size of p in the remaining mixed even cases. The uniform exponent bound in the exact H3 remains open.

## Forty additional impossible dyadic heights

Write a = v₂(n) = 2^e v with v odd. For each of forty heights in FermatHeight.lean, a certified prime divisor of the Fermat number 2^(2^e)+1 lies in the seed 2^a+1. A short chain of primes dividing successive values q+1 forces a forbidden residual prime. The computations certify the roots by modular exponentiation, their primality by Lucas certificates, and each edge by exact divisibility. The argument covers v=1 and every odd multiplier. For example at e=10 the root is 45592577 and 23 divides 45592578. For e=65 the root is 357393347081793620781479724788482049 and 5 divides its successor. Small roots were found by enumeration, additional candidates came from the FermatSearch factor list and the Silverman table in the rec.puzzles archive. Numerical inputs from both tables are verified inside Lean.

Together with the five registered exclusions, `dyadic_height_shortlist` proves that for 1 ≤ e ≤ 66 only 21 heights remain: 2, 14, 20, 24, 33, 34, 35, 41, 44, 45, 46, 47, 49, 50, 51, 53, 54, 56, 57, 59 and 60. `mixed_even_shortlist_of_table` removes the hypothesis e ≤ 66 for mixed cases assuming the still pending seven-unit table. The forty individual proofs and both conclusions were checked under the 4 GiB/one-worker limit with just the three standard axioms. See [FermatSearch](https://www.fermatsearch.org/factors/faclist.php) and [Silverman’s historical list](https://www.rec-puzzles.org/arithmetic/fermat.numbers.html).

One more candidate at height 14 is deliberately omitted from the theorem. The 54-digit root q = 116928085873074369829035993834596371340386703423373313 and the path through 77508526903108177, 38754263451554089, and 5 pass the independent integer checks. The direct combined Lean module in Drafts/FermatHeight14.lean exhausts memory. The arithmetic declarations through seed14 checked in isolation. The precise outstanding step is a kernel check of mem0, the membership of q in residualSupport n, followed by checked propagation of that membership along the three edges. The natural next attempt is to compile the primality and divisibility evidence as public declarations in a separate module. The forty accepted exclusions are independent of this draft.

Beyond this finite sieve the unresolved uniform bounds still concern prime a, pure a=2^e, and the prime p in the mixed even cases. The square certificate remains in progress.

## Height fourteen and square divisors in the mixed branches

For any registered number write a = v₂(n) = 2^e v with v odd. The kernel now also excludes e = 14, for every v including 1. The factor 116928085873074369829035993834596371340386703423373313 of 2^(2^14)+1 forces residual primes 77508526903108177, 38754263451554089 and finally 5, which the registered sieves exclude. The five Fermat14Prime modules certify primality. Fermat14Arithmetic supplies primality, the seed congruence and the divisibility of successive q+1 in one existential certificate. FermatHeight14 proves the contradiction symbolically before instantiating that certificate. All modules and the revised aggregate passed with the pinned versions, one Lean thread and a hard 4 GiB limit. The three aggregate axiom reports contain only propext, Classical.choice and Quot.sound.

This brings the number of additional excluded heights to 41. Together with the registered sieves, only 20 heights remain within 1 ≤ e ≤ 66. They are 2, 20, 24, 33, 34, 35, 41, 44, 45, 46, 47, 49, 50, 51, 53, 54, 56, 57, 59 and 60. In particular e = 2 is the sole possible height below 20 among positive heights. This last conclusion is unconditional.

Independently of this finite height calculation, `mixed_square_residues` proves a restriction for all heights e ≥ 3. If p > 5 is prime and p² divides v, then p is 7 or 13 modulo 30 when e is even, and 11 or 29 modulo 30 when e is odd. A second prime-power layer has zero remaining budget. Thus 2^e p cannot be 2 modulo 3, 4 modulo 5 or 6 modulo 10. Computing 2^e modulo 30 from the parity of e up to two choices, and exhausting invertible residue classes of p, gives the alternatives. This theorem passed its kernel and axiom checks separately under the same limits.

The committed seven-unit certificate covers the first 152 of 3005 batches. The precise finite lemma still needed is `SevenWindow.searchClosed 57 4 ∅ = true`. Even with this lemma a uniform bound for prime exponents, pure dyadic heights, and the odd prime in mixed cases is required to obtain exact H3.

## A standalone prime-count reduction

For the full exponent-19 H3, it suffices to bound two counts over admissible numbers. Count the prime divisors congruent to one modulo three for which q+1 is a power of two, and those in that residue class for which q+1 is not a power of two. Both bounds are uniform in n. SupportCountReduction.lean proves that a bound on each yields the registered conclusion. It uses the upstream singleton balance directly, and works for arbitrary sizes of the primes. At most 19 simple primes have 3 dividing q+1. A product of finitely many fixed-count factors (q+1)/q has a uniform positive gap below the rational 2·3^19/(1+3^19), whereas the balance forces it to approach that rational as a grows. The two count hypotheses remain open.

The standalone implication and its exact target passed a focused kernel check with one worker and hard 4 GiB. The independent full upstream dependency build faulted before reaching the submission. The first two direct reductions of H3 are in upstream main and another author's [PR 99259](https://github.com/lefttosolve2/open-math-agents/pull/99259) already submitted the third path. The proof is preserved here as research.

## Published reduction of the four-mod-eight child

[Upstream PR 109045](https://github.com/lefttosolve2/open-math-agents/pull/109045) was opened by S0uLL6 at 16:52:29 UTC on 29 November 2026. The [submission commit](https://github.com/S0uLL6/open-math-agents/commit/316394735948f24328ee24df65720e8c4153274b) adds exactly one Lean file. Both Git identities use 180216603+S0uLL6@users.noreply.github.com. The full registered H3 remains open.

The parent of this reduction is H3.R1.H2, where a is 4 modulo 8. Both count hypotheses retain the parent's numerical lower bound and its divisibility sieve. The focused kernel replay checked the exact text of the submitted proof, guarded by the parent proposition. It completed on one CPU and one Lean worker under RLIMIT_AS 4294967296 bytes, with 1545756 KiB peak RSS. The axiom report contains propext, Classical.choice and Quot.sound. The official static linter accepted the single file. The local attempt at the unrestricted parent import stopped during dependency loading. The upstream decision is pending as of this entry. The next milestone for the overall H3 is still a uniform bound for the outstanding exponents or the interior count.

The saved seven-unit table now includes the first 192 of 3005 batches.

## Every registered exponent is indivisible by nine

For every registered number, `registered_nine_excluded` proves that 9 does not divide the exponent of 2 in the number. This includes every even height, permits all odd cofactors, and uses no seven-unit table. In particular a mixed even exponent of height at least three cannot have an odd cofactor divisible by 9.

The main new observation is an exact description of the run forced by a free cubic layer. Write x = 2^u. The root product of the layer from u to 3u equals w = x(x−1)+1. Every component vertex exceeds x. Every odd prime dividing w or a successor of a component vertex belongs to the same union of components, by its exact balance and zero ternary cost. An odd integer at most x² whose prime factors belong to that union is itself prime, since its least prime factor otherwise has square at most the integer. Starting at w and using 1 + (1 + 2^(i+1)(x−1)) = 2(1 + 2^i(x−1)), descend to obtain every prime 1 + 2^i(x−1), 1 ≤ i ≤ u.

If u = hd with odd d ≥ 3, let r be a prime factor of 2^h+1. Modulo r one has x = −1 and 2^(2h) = 1. Thus r divides the forced vertex at i = 2h−1, but r ≤ x and that vertex is a prime larger than x. Together with the earlier dyadic obstruction this proves `cubic_layer_positive` for all u ≥ 8. A second factor 3 in the odd part at height at least three would create such a layer after the first cubic layer already used the entire budget. At heights zero, one and two the original registered sieves finish the proof.

The five declarations in `CubicLayer.lean` were checked with pinned Lean 4.33.1 on one worker and one CPU, hard address-space limit 4294967296 bytes, peak 1601604 KiB. Each reports only `propext`, `Classical.choice` and `Quot.sound`. The outstanding global lemma is still a uniform bound on the interior count for registered numbers with at least two seed primes other than 3. For mixed even squares the new obstruction rules out p = 3; for p ≥ 5 a free layer has root product of degree p−1 in x, so the above single-root argument no longer follows from the x² bound.

The [first fork run of the upstream checker](https://github.com/S0uLL6/open-math-agents/actions/runs/46286449704) returned a dependency-build fault while regenerating the previously merged reduction Erdos1052.R1 under 4 GiB. It exited before checking the submitted file. The isolated replay of the submitted proof passed. The project's own decision on [PR 109045](https://github.com/lefttosolve2/open-math-agents/pull/109045) remains pending at this checkpoint.

## The remaining shape when the exponent is a multiple of three

For every registered n put a = v₂(n). The unconditional theorem `three_divides_exponent_shape` proves that if 3 divides a, either a ≤ 850403524641 or a = 3·2^e with e ≥ 39. In the odd branch the existing bound for 3p applies. In the even branch at height at least three a second factor of 3 is impossible, and the only odd prime in the cofactor must be 3. The two low even heights are eliminated by the registered sieves. If the seven-unit certificate is completed, `three_divides_bound_of_table` gives a ≤ 3·2^60 throughout this subfamily. Its table hypothesis remains open.

`every_cubic_layer_positive` extends positive ternary cost for u → 3u to every u > 0. At u = 4 the forced run would include 121. The bound `pure_layer_leaf_budget` applies to every set of m Mersenne leaves in a free layer u → uk (u ≥ 3): m(u+m) ≤ u(k−1). It counts leaves even if several feed the same root. The total of the successor 2-adic valuations in the component is exactly u(k−1). Leaf exponents are distinct odd numbers greater than u, so their sum is at least m(u+m).

For a mixed square p² dividing v, a = 2^e v, e ≥ 3, let u = 2^e p. The formula `mixed_square_required_primes` forces u+1, 2^(u+1)−1 and 2^(u+2)−3 all to be prime. The first layer exhausts the ternary budget and the free second layer supplies its Mersenne vertex and its first doubling parent. The divisors 23, 37, 47 and 71 of the last number exclude respectively u ≡ 6 mod 11, 24 mod 36, 17 mod 23 and 14 mod 35. Both assertions are independent of the table. A finite search over additional primes for congruence obstructions still leaves allowed residues. Neither these obstructions nor the quadratic leaf budget currently bound p.

The four modules were checked sequentially in the pinned environment using one CPU and a hard 4 GiB limit. The six CubicLayer declarations peaked at 1605280 KiB, the two ThreeExponent declarations at 1564216 KiB, the two MixedSquarePrimes declarations at 1531312 KiB, and LayerLeaves at 1526308 KiB. All eleven axiom reports list only propext, Classical.choice and Quot.sound.

### Full audit of the submitted child reduction

The [second audit in the fork](https://github.com/S0uLL6/open-math-agents/actions/runs/46287707231) built the complete, unmodified ancestor chain and ran the project's `tools/check.sh` on the same reduction file. Its verdict artifact records `accepted` for the exact parent H3.R1.H2, with only the three standard axioms. One CPU, one Lean worker, the hard Linux cgroup ceiling of 4294967296 bytes and zero swap were enforced. Removing the optional second memory threshold inside Lean allowed the imported ancestors to compile under the same OS ceiling. [Upstream PR 109045](https://github.com/lefttosolve2/open-math-agents/pull/109045) still awaits the project's decision. The full H3 remains open.

The research branch also retains the exact fork checker output in `fourfold_reduction_verdict.json`. The table worker resumed from batch index 192; this checkpoint contains 198 complete batches out of 3005. For recovery, fork Git blob `af291869dc559fd798e5a41cd7ce6af0c324e5ba` contains the worker input archive (SHA-256 `ba002d5419c58cbb7b9d64e5ad62ec3eeea2d1c67a00207ae281ef082f7341ca`). It includes the search tree and the original generation, checking and export scripts. In a scratch research directory, `python gen-seven-certificate.py 7 24` reproduces all 3005 input modules and the manifest byte-for-byte. The terminal theorem is hc72113. These generated inputs are evidence only after Lean verifies them.

### Seven-unit certificate through batch 241

The sequential checker completed 241 of 3005 batches on 29 November. The exported prefix contains 518 Lean modules after subdivision and ends at `hc5783`. The export follows the import chain back to `SeedSevenSearch` and checks for a successful Lean process exit for every module. The worker retains its lock and continues with the following batch.

Full H3 still requires a uniform exponent bound in the prime and pure dyadic cases and a bound on the remaining mixed prime. The table also lacks its final theorem `SevenWindow.searchClosed 57 4 ∅ = true`. The existing [child reduction](https://github.com/lefttosolve2/open-math-agents/pull/109045) was still in the upstream runner queue when this prefix was exported.

### Branching and root multiplicity in seed components

For a divisor w of the seed 2^a+1, let S be its component and d(q) the odd part of q+1. Its leaves are the vertices with d(q)=1. Applying the prime-factor count Ω (with multiplicities) to the exact component balance gives

    Ω(w) + ∑ q ∈ S, (Ω(d(q)) − 1) = componentCost(n,w) + number of leaves,

where the difference in the sum is truncated at zero. The powers of two cancel on the two sides and every vertex in S is prime. This is the theorem `component_branch_count` in `ComponentBranches.lean`.

In a free component with w>1 and exactly one leaf, `single_leaf_no_branch` shows that w is prime and each d(q) is either 1 or prime. For every free layer u → uk with u≥3 and k≥2, `pure_layer_root_multiplicity` gives Ω(w)(u+Ω(w)) ≤ u(k−1). The three declarations passed pinned Lean on one CPU with one worker and a hard 4 GiB address-space limit. Peak RSS was 1521596 KiB and each axiom report contained only propext, Classical.choice and Quot.sound.

The next arithmetic step in the one-leaf case is to exclude a forced prime in the sequence 1+2^j D, where D=(w−1)/2^u. For a mixed square with u=hp and h=2^e, one candidate obstruction is a prime r dividing 2^h+1 with (p−1)2^j≡1 modulo r and 1≤j≤u. Multiple-leaf components and the uniform bounds for full H3 remain open.

The exported prefix of the seven-unit table now contains 252 of 3005 completed batches, 589 modules through `hc6047`. The sequential worker resumed after the separate check of the three declarations.

## Descent by two in the layer multiplier

In `SingleLeafDescent.lean`, `pure_layer_two_leaves` proves that a registered n with u≥3, odd k≥3, (2^u+1)w=2^(uk)+1, w dividing the seed, and componentCost(n,w)=0 has at least two leaves in that component. This applies to every free second layer in the mixed-square branch. The pinned one-CPU, one-worker kernel replay used 1569296 KiB peak RSS under the hard 4 GiB address-space limit and reported only propext, Classical.choice, and Quot.sound.

Write x=2^u, W_t=(x^t+1)/(x+1) for positive odd t, and S=seedComponent(n,w). The branch count rules out zero leaves because W_k=w>1. If there is one leaf, `single_leaf_no_branch` gives a prime w and says that each odd successor part in S is either 1 or prime. At zero cost, `seed_component_balance` shows that every odd prime divisor of w or of q+1 for q in S is itself in S. In particular W_k belongs to S.

For odd t≥3 put D=(x^(t−1)−1)/(x+1), which is a positive odd integer. The identities W_t=1+xD and D+1=xW_(t−2) follow by multiplication by x+1. Starting with W_t in S, the vertices 1+2^j D for j=u,u−1,…,1 all belong to S. Indeed, the successor of the vertex at j≥2 has odd part 1+2^(j−1)D>1, which is prime by the one-leaf hypothesis. The successor at j=1 has odd part W_(t−2), since it equals 2xW_(t−2) and W_(t−2) is odd. Thus if t≥5, W_(t−2)>1 is prime and belongs to S. Descent reaches W_3 and forces every 1+2^j(x−1), 1≤j≤u, into the original component S. This uses no assumption that W_3 divides the seed of n.

The dyadic case u=2^e with e≥3 is already impossible by `dyadic_layer_positive` for the original multiplier. At u=4 the forced vertex for j=3 is 121. At any remaining u write u=h d for h a power of two and d≥3 odd. A prime r dividing 2^h+1 satisfies r≤2^h+1≤x and divides the forced vertex with j=2h−1, because x≡−1 and 2^(j+1)≡1 modulo r. This contradicts the strict lower bound x on every vertex of S from `pure_layer_info`. The proof implements odd-prime closure in the original S and uses the modular calculation for its cubic quotient. The missing step in this approach is to control free layers with two or more distinct Mersenne leaves, where the odd part of q+1 can split or the seed cell can have several roots. The uniform exponent bound remains open.

In `InteriorOnly.lean`, `mixed_square_run_divides` proves that if a root q of W=(2^(up)+1)/(2^u+1), u=hp, is an endpoint of the distinguished doubling run from 2^(u+1)−1, then p divides 2^h−1. The existing layer-order theorem gives order p for −2^u at q, since registered even seeds are squarefree. This yields p dividing q−1. The endpoint formula gives q−1=2^(j+1)(2^u−1), and Fermat reduces 2^(hp)≡1 modulo p to 2^h≡1. By `actual_layer_root`, if all roots of W admitted complete Mersenne runs, one must have that distinguished endpoint. Thus `mixed_square_has_exceptional_root` proves that if p>2^(2^e)−1, the second cell contains a root without any complete Mersenne run. This applies independently of the ternary cost. The remaining mixed-square step is to bound p when this exceptional root occurs in the second cell. Both new declarations passed the pinned one-CPU, one-worker kernel replay with the three standard axioms and peak RSS 1541116 KiB under the hard 4 GiB address-space limit.

## Mixed squares with a small odd prime

`MixedSquareSmall.lean` proves `mixed_square_small_prime_shortlist` for a registered n with a=2^e v, v odd, 3≤e≤66, p prime, p≤113 and p² dividing v. The only surviving (e,p) are (20,7), (35,59), (44,73), (57,29) and (59,71). This excludes p=5, 11 and 13 throughout the bounded higher branch. The proof uses the existing Fermat-height shortlist, the exclusion of 9 dividing a, the mod-30 layer obstructions, and checked proper factors of u+1, 2^(u+1)−1 or 2^(u+2)−3 for u=2^e p. None of these factor witnesses needs to be prime. Modular powers use the checked binary residue function.

`mixed_square_small_prime_shortlist_of_table` derives the height restriction from the seven-unit Boolean equality. This is an explicit conditional theorem, since the full table is pending. The two new declarations passed pinned Lean using one CPU, one worker and a hard 4 GiB address-space limit. Peak RSS was 1650004 KiB and both axiom reports contained exactly the standard three axioms. No bound on the remaining large p is obtained.

The first surviving pair has a concrete candidate for the next Lean check. [PrimeNet](https://www.mersenne.org/report_exponent/?exp_lo=7340033&exp_hi=7340033) lists d=13715231989757446479963830927 for the exponent 7340033=7·2^20+1. An independent modular computation confirmed 2^7340033≡1 modulo d. This divisor has 94 bits. Increasing the factor-size bound in `checkedPower` from 80 to 100, and its lower exponent cutoff from 81 to 101, will allow a kernel check of this witness. A separate trial-factor search found d=6437186188255226593699423 for 2^(71·2^59+1)−1. The literal factor satisfies 1<d<2^100, and modular exponentiation gives remainder one. Both witnesses are staged in the scratch proof `MixedSquareSmallNext.lean` for the next available kernel replay. The published shortlist still has five pairs.

For the other three pairs the following paper argument gives a finite target for Lean. Write x=2^u, y=2^(u(k−1)) and r_j=2^(j+1)(x−1)+1, where the second layer is u→ku. The cost of the second layer is zero. The distinguished prime r₀ is forced. In each case the five odd exponents u+1+2i for 1≤i≤5 are composite, so every other Mersenne leaf has exponent at least u+13. Proper divisors of those five exponents in increasing order are:

| e | p | Divisors at offsets 2,4,6,8,10 | First composite required in the run |
| --- | --- | --- | --- |
| 35 | 59 | 5, 3, 73, 7, 3 | r₄ divisible by 13 |
| 44 | 73 | 83, 3, 5, 7, 3 | r₂ divisible by 3329 |
| 57 | 29 | 128452043, 3, 5, 139, 3 | r₂ divisible by 163 |

If r₀,…,rⱼ belong to the component, erase that prefix. In the reduced forest a bottom vertex is either a Mersenne leaf or the unique parent of rⱼ. Every earlier prefix vertex has its unique parent within the prefix. If rⱼ₊₁ is absent, oddness and the residues modulo three put the successor of any parent at least 8rⱼ. The existing bottom potential and sparse-leaf product estimate then bound the reduced abundance by geometric(8rⱼ−1)·3A₀/(3A₀−8), where A₀=2^(u+13). For j≤3 put K=2^(j+1). The prefix abundance is Kx/rⱼ, and the exact total abundance divided by it exceeds 1+1/(2Kx). Indeed its difference from one is (y(x+1−K)−Kx)/(Kx(xy+1)), with x≥64, y≥x² and K≤16. The bound for the reduced abundance is strictly below 1+1/(2Kx): the two factors are at most 1+1/(3Kx) and 1+1/(32Kx), respectively. This forces rⱼ₊₁ for j≤3, contradicting the indicated composite term. The divisibility arithmetic was confirmed independently. The generalized prefix erasure bound and the three applications still need Lean verification. The unrestricted mixed-square, prime-exponent and pure dyadic cases remain open.

## Seven-unit certificate, 29 November evening

The serial checker completed 364 of 3005 batches. The verified import chain includes 1456 modules through `hc8735`. All 63 modules added since the 361-batch checkpoint passed the pinned one-worker Lean replay within the hard 4 GiB address-space limit. The terminal equality `SevenWindow.searchClosed 57 4 ∅ = true` and the uniform exponent bound in the full H3 remain open.


### Streaming product coverage for the seven-unit table

Batch 363 (zero-based index) reproducibly failed at child `hc8712s0`, even with only `SeedSevenSearch` imported. This child has nine available factors and no eligible candidates. Building and deduplicating all products as a `Finset.image` during a single kernel reduction exhausted the address-space limit.

`SevenProductScan.lean` now proves that the recursive Boolean scan covers every subset product. It uses inclusion and exclusion of the head of a list, preserving a running product. `candidates_subset_productScan` converts a successful scan into an inclusion of `candidates` in a supplied cover. The unchanged `close_split` proof only needs a cover. For eight or more available factors, the generated Lean certificates divide the scan into subproblems with at most 64 subsets. Every subproblem is checked with `decide +kernel`. The generic lemma reports only `propext`, `Classical.choice`, and `Quot.sound`.

The exact formerly failing child passed at 855484 KiB peak RSS and 1.29 s with one worker and the hard 4 GiB address-space limit. The serial process completed the entire batch and advanced to index 364. The exported prefix has 22 modules using product coverage. The generator, worker and export changes are in the byte-verified scratch recovery archive `528f593f3aac352455e025d643c32ce294ca560c` (SHA-256 `3c9ac9dbb6af6a699eec2297d7f954b5728154df2430667a37b2afc122be9ab0`). It still generates all 3005 input files byte-for-byte. In a restored scratch environment compile the helper with `python research/check-seven.py SevenProductScan SeedSevenSearch SevenWindow.candidates_subset_productScan` under the worker lock before resuming with the augmented scripts. `verify.py` imports the helper explicitly for exported parts that use it.

### Serial recovery and smaller setup files

The serial worker was no longer running after finishing 367 batches. The checked restart now uses the shared pinned `SeedSevenSearch` setup plus explicit entries only for its direct proof imports. Lean resolves earlier public imports through the existing module path. A probe checked that the previously audited `hc8807` is still imported with this setup. For a live prefix with at least eight available factors, the worker now goes directly to the bounded product scan once the entry is isolated. This avoids repeatedly attempting the same expensive full powerset reduction. Every cover and terminal calculation still uses the kernel.

Under the worker lock, 1469 completed setup files were compressed losslessly, recovering 778684735 bytes. The runner can restore the exact original setup bytes on demand. The updated recovery archive is Git blob `e9ce0cf7d59344f4047903b863b5c5554934d23f`, SHA-256 `0978b20bceb6ca5a5562a76e78d186aab01eb2c49daf49fd5db898d3ffd5041c`. All 3005 generated input files still matched byte for byte.

The live checker advanced to 402 completed batches out of 3005. This checkpoint exports 1661 verified modules through `hc9647`. The full table identity and the full H3 remain open.

### Synchronous elaboration for table modules

At index 394 the asynchronous runner exhausted the 4 GiB address-space limit on the direct proof and on its first subdivision. The restarted runner disables asynchronous elaboration for table modules while keeping one CPU, one Lean worker and the same hard cap. Both batch 394 (35.30 seconds, 1531456 KiB peak RSS) and batch 395 (35.86 seconds, 1540048 KiB peak RSS) then passed as direct modules. The worker continued sequentially under its existing lock. The byte-verified scratch recovery archive is Git blob `25744e1a8e5ee9556b5bd1c298db24156701c871`, SHA-256 `c9de490e530459ee9900b8d66dd6e3ad80c41e209b9f4b9c8fa1088fb9f6b7db`. The generated inputs still match all 3005 original modules and the manifest byte for byte.

### Two additional mixed-square exclusions

The kernel now verifies the proper divisor certificates for the pairs
(e,p)=(20,7) and (59,71). With 3≤e≤66, p≤113 and p² dividing the odd
part of a, the only survivors are (35,59), (44,73) and (57,29). The
height bound supplied by the seven-unit table remains conditional.
Both declarations report only propext, Classical.choice and Quot.sound,
at 1643188 KiB peak RSS on one CPU and one Lean worker under 4 GiB.

### The higher even branch excludes every squared odd prime up to 113

The proof of the three remaining cases is now kernel checked.
`erased_component_cap` bounds the abundance after erasing any set
whose only possible edge back from the remaining component is to
one vertex. Its remaining bottoms are sparse Mersenne leaves and
at most one exceptional parent. `pure_layer_five_vertices` uses this
estimate and the telescoping abundance of the removed run to force
all five vertices when the five next odd Mersenne exponents are
composite, for u≥6 and multiplier k≥3. The forced vertices are
`2^(j+1)*(2^u−1)+1` for 0≤j≤4. This proof makes no bound on the
total number of vertices or the number of Mersenne leaves.

The proper factors in the table above exclude all three surviving
pairs. Hence `mixed_square_no_small_prime` proves that when
a=2^e v with v odd and 3≤e≤66, no prime p≤113 can satisfy p²∣v.
The companion theorem derives the height restriction conditionally
from `SevenWindow.searchClosed 57 4 ∅ = true`. The two new general
declarations and all four declarations in the small-square module
report only propext, Classical.choice and Quot.sound. Both replays
used one CPU, one Lean worker and a hard 4 GiB address-space limit.

The remaining higher mixed-square obstacle is a uniform bound on p
for p>113. One precise sufficient step, assuming the table and
3≤e≤66, is to force a bounded upper bound for p in these second
cells that admit an exceptional seed root. The next-five-exponents
condition is a finite obstruction and does not give such a uniform
bound. The first-power mixed branch, the prime-exponent branch and
pure dyadic exponents still require separate bounds.

Batch index 411 passed after splitting the hard search term hc9880
into explicit child checks and a bounded product-cover proof.
The serial worker resumed after the two proof replays. The full
table is still pending. The registered H3 remains open, and the
existing child [PR 109045](https://github.com/lefttosolve2/open-math-agents/pull/109045)
remains open with no upstream review yet.

### The table reduces every mixed even exponent to height two

For a seven-unit admissible forest, every prefix through level 61
contains at most 4148 vertices. Each edge from a vertex to an odd
prime factor of its successor decreases the vertex-minus-one
potential by at least a factor of two. Thus a path in the prefix
contains at most 61 vertices. A terminal vertex either consumes
one of the seven ternary units or has a power-of-two successor,
whose exponent lies between 1 and 61. Applying the existing
forest chain bound gives 61·68=4148. Therefore the prefix
denominator is at most 2^(61·4148)=2^253028.

This improves the common upper bound used in the two-sided
window lemma and leaves the Boolean search and its certificates
unchanged. If the table is complete, a seven-unit proper
subseed exponent must be less than 253040. Every positive
mixed height then satisfies e≤17. The sieve already excludes
every height in that range except 2. The sharper consequent
`mixed_even_only_four_of_table` and the exact equivalence
`exact_H3_iff_three_shapes_of_table` were checked in Lean.
The exact H3 then reduces to bounds for the three families
a prime, a a pure power of two, and a=4p^k with p odd prime and
1≤k≤4, in each case with at least two seed roots other than 3.
In particular, conditional on the table, the large branch of
`three_divides_exponent_shape` disappears and all 3|a satisfy
a≤850403524641.

The affected declarations were replayed with pinned Lean and
Mathlib on one CPU and one worker under a hard 4 GiB cap.
The new conclusions use only propext, Classical.choice and Quot.sound.
The export now preserves 420 of 3005 complete batches. The exact
missing table theorem remains `SevenWindow.searchClosed 57 4 ∅ = true`.
The remaining mathematical bounds are on prime a, the pure height e,
and the odd prime p for the height-two mixed exponents. No complete
H3 proof is available.

### Only the first two large-prime powers remain at height two

Suppose a=4v, p≥63260 is prime, and p² divides the odd cofactor v.
The subseed 2^(4p)+1 has cost seven or fourteen. The sharpened
seven-unit cutoff rules out seven when the table is complete,
since 4p≥253040 and this is a proper subseed. Every subsequent
layer starting from 4p^i (i≥1) therefore has cost zero. The checked
congruence obstruction then gives k≤2 for v=p^k. At i=2, 4p² is
1 or 4 modulo five, forcing a positive layer if k≥3. At i=1, the
same obstruction and the condition modulo three force
p≡7 or 13 modulo 30 whenever k=2.

`exact_H3_iff_large_shapes_of_table` keeps only the unbounded cases.
Conditional on the unchanged table equality, it suffices to bound
prime a, pure two-powers a, a=4p with odd prime p≥63260, and
a=4p² with prime p≥63260 in the two specified residue classes.
As before, only numbers with at least two seed roots other than
3 require these uniform bounds. The pinned replay checked all six
declarations in TableShapes with one CPU and one worker under the
hard 4 GiB cap and only the three standard axioms. The latest
export preserves 422 checked batches out of 3005.

### A large mixed square requires a nearby pair of Mersenne primes

The sparse-tail comparison now forces seven initial doubling
vertices in a free layer starting at u≥9 if it has no other Mersenne
leaf with odd exponent strictly between u+1 and u+9. The sharper
comparison uses the lower bound 3/(4Kx) on the excess after the
erased prefix, with x=2^u and K≤64. For u≡4 mod 8, the seventh
vertex 128(2^u−1)+1 is a proper multiple of 17. Therefore such a
free layer contains an actual additional Mersenne leaf with
exponent u+3, u+5 or u+7. This free-layer implication uses no table.

For a=4p² with p≥63260, the completed seven-unit table forces the
second cell to be free. Set u=4p. The previously verified residue
conditions and the prime-exponent test for Mersenne leaves remove
u+5 in both cases. For p≡7 mod 30, u+7 is divisible by five, so the
second exponent must be 4p+3. For p≡13 mod 30, u+3 is divisible by
five, so the second exponent must be 4p+7. In either case 4p+1 is
the first Mersenne exponent. Thus this outstanding square family
requires two Mersenne primes with exponents differing by two or six.
The exact H3 equivalence conditional on the unchanged table can now
filter the square branch by this paired-primality condition. It does
not supply a uniform bound on those p or on the other three families.

Pinned one-CPU and one-worker kernel replays under hard 4 GiB
checked the generalized prefix proof, the reusable free-layer
statement, and all three new nearby-Mersenne declarations. Only
propext, Classical.choice and Quot.sound occurred. The current
export preserves 433 of 3005 complete seven-unit batches. The
registered H3 remains open.

### A forced non-doubling supplier in the large mixed square

For a square-cell root on a doubling ray starting at the Mersenne
exponent h*p+d+1, the order of minus 2^(h*p) first gives p dividing
the root minus one. Fermat then gives p dividing 2^(h+d)−1.
`mixed_square_shifted_run_divides` proves this for arbitrary d.
In the height-two square cell, p>1023 excludes all such roots when
0≤d≤6, including the two nearby leaves already forced by the table.

In a free cell, the first missing doubling vertex therefore leaves
a vertex q with some parent r still in the cell. Both q and r are
one modulo three, so the absence of the doubling parent implies
q∣r+1 and r+1≥8q. The ray from a Mersenne prime 2^t−1 necessarily
has a missing vertex by index t, where its putative vertex is
(2^t−1)^2. These conclusions are independent of the table given
the free cell and the specified starting leaf.

For a=4p² with p≥63260 the completed table guarantees this free
cell. At the distinguished leaf 2^(4p+1)−1 the first doubling parent
is already forced. The vertex at index six is divisible by 17.
Hence `four_square_first_ray_supplier_of_table` forces an actual
non-doubling supplier at one of the five indices 1 through 5.
A remaining step in this branch is to use the resulting short
prefix and the other nearby leaf to control the cell abundance,
including the possibility of a shared higher parent.

Pinned replays checked the shifted order result, the existing
square-root criterion, and all three supplier declarations on one
CPU with one Lean worker and a hard 4 GiB limit. All axiom reports
contain only propext, Classical.choice and Quot.sound.

The table export currently preserves 442 of 3005 complete batches in 2081
checked modules. The full table and the exact H3 remain open.

### Root abundance is negligible in a large free square cell

Write x=2^(4p) and W=(2^(4p²)+1)/(2^(4p)+1). Every vertex q<x²
in the free cell has the affine form q+B=2^j x with 0<B<2^j.
Indeed, all vertices exceed x. Below x², two odd prime factors of
q+1, counted with multiplicity, would already exceed q+1. A
nonleaf thus has one odd prime child, and induction gives the
affine form from the pure Mersenne leaves.

For every root q dividing W the order of minus 16 modulo q is p²,
so p² divides q−1. In the affine form, Fermat reduces x to 16 modulo
p. This proves p(x−1)<16q. For q<p²(x−1) the coefficient 2^j is
strictly below p². Distinct roots in this range have distinct
coefficients, since the interval for each coefficient is shorter
than p². Summing the geometric tail over these coefficients gives
a scaled reciprocal contribution at most 32/p. The remaining roots
are at least p²(x−1), and W has fewer than p distinct prime factors.
Together this gives (x−1) times the sum of the root reciprocals at
most 33/p.

For p≥67 the root abundance alone is at most 1+66/(p(x−1)).
For p≥1024 the internal vertices left after deleting every root
still have product strictly above 1+1/(2x). The exact cell balance
gives the required full product, and the root estimate controls the
loss on deletion. These six declarations in SquareRootScale were
checked on the pinned toolchain with one CPU, one Lean worker and
the hard 4 GiB cap. They use only the three standard axioms. The
root and internal estimates require a free cell, so the existing
table condition is still needed to apply them to all large a=4p².

The next remaining step in that branch is an upper bound for the
internal abundance compatible with both nearby Mersenne leaves and
their non-doubling suppliers. The root estimates allow large seed
roots to be removed from this comparison. The prime, pure dyadic,
and mixed first-power branches of H3 still need separate bounds.

The current export preserves 458 of 3005 complete batches in 2483
checked modules. The full table and the exact H3 remain open.

## Verification

The pinned versions are Lean 4.33.1, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`, and formal-conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. Run `python verify.py /path/to/formal-conjectures` with Lake on PATH. The script checks the upstream definition file and the registered reduction file by SHA-256, includes the exact definitions and complete ancestor proof bodies required for the conclusion, and kernel-checks the combined source. This avoids loading the unrelated theorems in the project's umbrella import. `UnitaryPerfect.lean` is the entry point when the registered parent is present.

The direct check of `Erdos1052SeedBudget.unitaryPerfect_odd_at_most_three` took 5.53 seconds and used 1,584,344 KiB peak RSS with one worker, one CPU, `-M4096` and a 4 GiB hard address-space limit. Its axioms were `propext`, `Classical.choice`, and `Quot.sound`. The registered uniform-bound step H3 is still open.

The replay audits the arithmetic, numerical forest estimates, uniformity arguments and equivalences. It additionally checks the registered H3 source by SHA-256 and uses its verbatim definition in the criterion audit. The audited declarations report exactly the three standard axioms above.
