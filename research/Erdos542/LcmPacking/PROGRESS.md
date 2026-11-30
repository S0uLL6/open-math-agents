# Erdős 542, large denominators

The selected [registered step](https://lefttosolve.com/p/Erdos542.erdos_542.variants.only_two.R1.H3.R1.H2) concerns integers in a finite subset of [1,n], with pairwise least common multiples greater than n. Every member satisfies a² > n and at least one satisfies 4a ≤ n. The registered inequality is equivalent here to the reciprocal sum being at most one, by the counting identity in the parent reduction.

`Packing.lean` proves an integer-weight packing bound. If the weights on positive multiples of each a up to n sum to at least D/a, then D times the reciprocal sum is bounded by the total weight on [1,n]. Each positive m in this interval can receive a charge from at most one member, since the least common multiple of two such members would divide m. The file also proves the formula for summing the weights over multiples without testing all m.

The three lemmas compiled with Lean 4.33.1 and the project's pinned Mathlib, on one CPU with one Lean worker and a hard 4294967296-byte address-space limit. No upstream submission was made.

One sufficient missing lemma is to construct, for each n ≥ 12, a positive D and nonnegative integer weights of total mass at most D that cover D/a at every denominator with a² > n and 1 ≤ a ≤ n. The general packing inequality alone does not provide these weights.

## A checked range for the exact loss inequality

For each integer **12 ≤ n ≤ 256**, `Erdos542Packing.loss_12_256` proves the fractional-loss inequality from the registered step for every pairwise lcm-separated subset of [1,n] whose elements satisfy a² > n. The theorem also applies when no element is ≤ n/4. The companion `reciprocal_12_256` gives the sum of reciprocals at most one. One additional independent certificate, `window_511_522`, proves the reciprocal bound for **511 ≤ n ≤ 522**.

A single interval [b,B] uses integer weights on [1,B] with budget D = 1,000,000. For every possible denominator a with a² > b, the exact certificate checks that a times the weight on multiples through max(b,a) is at least D. An admissible value n is at least both b and a, so those multiples are available already at n. Two distinct denominators in the same admissible set cannot cover the same positive multiple m ≤ n. The tables cover [12,256] in 61 intervals. Each table works for every admissible set in its interval. The integer weights were found with linear programming and rounded upwards. Lean checks the integer inequalities independently of the optimizer.

`Loss.lean` proves the count of covered and uncovered integers and the transfer from reciprocal sums to the registered rational loss. `Blocks.lean` proves the interval certificate theorem and the rule for joining adjacent intervals. The modules named Table each contain one set of integer weights. With the pinned formal-conjectures checkout and Mathlib cache available, run `python verify.py /path/to/formal-conjectures` on Linux. The replay uses one CPU, one Lean worker and a hard 4 GiB address-space limit.

A complete proof still requires all n ≥ 257 outside [511,522]. A sufficient next lemma is the existence, for every such n, of nonnegative weights on [1,n] of total mass ≤ D covering D/a at each a² > n. The construction of such weights for arbitrarily large n is open.

## An infinite family above one sixth

For every n ≥ 20000, `sixth_reciprocal` and `sixth_loss` prove the reciprocal and fractional-loss bounds when every denominator exceeds n/6. The only arithmetic hypotheses are positivity, membership in [1,n] and pairwise least common multiples larger than n. The square-root condition and the existence of a member at most n/4 are unnecessary here. Consequently, `sixth_obstruction` forces every counterexample to the registered step above this cutoff to contain a denominator **√n < a ≤ n/6**.

The charge on m is c(j)/m for j = floor(n/m), with c(1) = 1, c(2) = 1/2, c(3) = c(4) = 1/6 and c(j) = 0 otherwise. A finite kernel computation verifies that the positive multiples of every a > n/6 carry at least 1/a in total. A partition at floor(i n/60) bounds the global charge by (1+60/n) C. The exact inequality 20060 C ≤ 20000 follows from sixty rational terms. The three declarations in `FiveLevels.lean` passed kernel and axiom checks under the same one-worker, 4 GiB limits.

## Parity extends the range to one eleventh

For every n ≥ 1000000, the same two inequalities hold when every member exceeds n/11. In particular, every counterexample to the registered step at these n must contain a denominator **√n < a ≤ n/11**. The previous n/6 result still applies starting at 20000. The cases with a denominator in the shorter interval remain open.

`TenLevels.lean` assigns a separate coefficient to each parity at each of the first ten values of floor(n/m). It checks coverage of every a > n/11 in twenty rational cases. For an upper bound on total mass, subdivide at floor(i n/210). In each part of either parity, the map m ↦ floor(m/2) is injective. Its image has cardinality at most floor(n/420)+2. The kernel checks which quotient levels can occur in each subdivision, and the exact global inequality 1000840 C ≤ 1000000. This yields the result on the entire infinite range. The declarations `eleventh_reciprocal`, `eleventh_loss` and `eleventh_obstruction` conform to the three-axiom limit.

## Counterexamples require many distinct small odd denominators

For n ≥ 1,000,000, let B consist of the odd members a of A with 11a ≤ n. The theorem `reciprocal_tail` in `OddTail.lean` bounds the reciprocal sum of every pairwise-separated set in [1,n] by

    ∑_{a ∈ A} 1/a ≤ 3999/4000 + (1/4) ∑_{a ∈ B} 1/a.

Consequently any counterexample to the registered fractional-loss inequality satisfies both ∑_{a ∈ B} 1/a > 1/1000 and 1000|B| > ⌊√n⌋ + 1. All these odd members exceed √n by the registered size hypothesis. Thus a fixed number of small odd denominators can only occur in counterexamples within a bounded range of n.

The existing parity-sensitive weights have total mass at most 3999/4000. For an even denominator a, the row with j = ⌊n/a⌋ only uses even multiples. Split the integers 1 ≤ h ≤ j at ⌊ij/24⌋. In subdivisions i = 12,…,23 the numerator coefficient is 4/3, and in i = 8,…,11 it is 1/3. Dividing by each subdivision’s upper endpoint gives a lower bound on its charge. When j increases by 24, every subdivision gains exactly one member. The resulting lower bound on j times the row charge increases by at least 24. Checking the initial values 19 ≤ j ≤ 42 and the direct rows 1 ≤ j ≤ 18 proves `even_rows` at every height. At every quotient and for either parity, the numerator coefficient is at least three quarters of its value on an even multiple. Thus every denominator is covered to at least three quarters of its target. The first ten levels already pay the full target, leaving only B in the bound.

The replay checked 69 modules and 13 axiom reports using the pinned Lean and Mathlib, one CPU, one Lean worker and a hard 4 GiB address-space limit.

The remaining large-n case is a separated set with 1000|B| > ⌊√n⌋ + 1 and reciprocal mass on B above 1/1000. The charge estimate does not settle those sets. The previously uncertified finite ranges also remain open.

## A quotient-count obstruction and explicit saturated families

Let T(j) be the reciprocal sum from ⌊j/2⌋+1 to j. Give each upper-half integer m the weight 1/m. Write U for upper-half integers not divisible by any member of A. Disjointness of the multiples gives the exact identity

    ∑_{a ∈ A} T(⌊n/a⌋)/a + ∑_{m ∈ U} 1/m = T(n).

The upper-half sum at every odd index j dominates all later values T(n). In particular, if every ⌊n/a⌋ is odd then the registered loss bound holds for every n, regardless of the parities and sizes of the denominators. On odd indices the difference from T(2k+1) to T(2k+3) is exactly 1/((2k+2)(2k+3)). Summing the first k+1 differences gives T(j) ≥ T(n)+1/(18j) for odd j with 2j+1 ≤ n. At even j < n, the next odd index instead gives T(n) ≤ T(j)+1/(j+1).

If every member of A is at least 3 and its reciprocal sum exceeds one, let O and E count denominators with odd and even quotient, respectively. The theorem `even_quotient_obstruction` in `QuotientProfile.lean` proves

    O + 18|U| < 18E.

Hence more than 1/19 of all the denominators have even quotient, and the number of unused upper-half integers is strictly smaller than E. These conclusions apply to every counterexample to the registered problem, since its hypotheses include n ≥ 12 and a² > n. Combining with the small-odd count gives the joint inequality ⌊√n⌋ + 1 + 18000|U| < 19000E at n ≥ 1,000,000.

There is no direct contradiction between this obstruction and the earlier positive mass of the small odd denominators. For every t ≥ 1, take n = 338t and start with all odd numbers in (26t,28t) and all integers in (140t,156t]. The respective quotients are 12 and 2. For distinct odd members, their greatest common divisor is bounded by their difference, giving least common multiple greater than n. A member b of the odd group cannot divide a middle member q, since 5b < q < 6b. It cannot divide 2q either. This excludes cross-group collisions up to n. Add every upper-half integer not already divisible by a member. The resulting admissible set has U empty, small odd reciprocal mass > 1/28, and O < 18E. Its total reciprocal sum is nevertheless strictly smaller than one. Both assertions are proved for the entire infinite family in `SaturatedBand.lean`.

A fresh run checked 72 modules and 25 axiom reports on the pinned Lean and Mathlib, with one worker, one CPU and a hard 4 GiB address-space limit.

The remaining difficulty is to couple the mass across quotient classes more tightly. Admissibility, positive small-odd mass, saturation of the upper half, and the even-quotient count inequality can all occur simultaneously. The signed contributions T(⌊n/a⌋)/a in the exact identity retain more information than the two counts.

## Multiple distinct quotient levels are necessary

For n ≥ 1,000,000, let H be the set of distinct integers j ≥ 3 occurring as ⌊n/a⌋ for a member of A. Under the registered size and separation assumptions, `reciprocal_by_levels` proves

    ∑_{a ∈ A} 1/a ≤ (699 + 205·𝟙{quotient 2 occurs} + 95|H|)/1000.

Every counterexample therefore requires at least two distinct quotients ≥ 3, regardless of their sizes or multiplicities. If quotient 2 is absent, it requires at least four. This excludes every set supported on quotient classes {1,2,j} for an arbitrary j. It also excludes the saturated family above by its quotient classes alone.

In the upper-half identity, the extra contribution of quotient j is (1−T(j)) times the reciprocal sum of the corresponding denominators. The term T(n) is at most 699/1000 by comparison to T(101). For j = 2 and j = 4, a subdivision into intervals with endpoints ⌊in/120⌋ bounds the extra contribution by 205/1000 and 95/1000, respectively. For any other nonempty class let b be its least member. The largest member is at most ⌊n/j⌋ and j(⌊n/j⌋−b) < b. Its reciprocal mass is therefore bounded by 1/j + 1/b ≤ 1/j + 1/1000. The kernel evaluates T(3), T(5) and T(6) exactly. For j ≥ 7 the upper half always gives T(j) ≥ 1/2. These estimates are uniform in the largest quotient.

The complete replay checked 73 modules and 27 axiom reports on the pinned Lean and Mathlib, with one CPU, one Lean worker and hard 4 GiB.

The remaining case must have nontrivial contributions from several different quotient classes. Comparing their total with the unoccupied upper-half weight still requires an arithmetic restriction on which classes can coexist and on how densely they can be represented.

## Collisions with quotient two and the odd denominators

Let B(j) be the harmonic sum over j/3 < h ≤ j/2, and let P(j) = T(j) + B(j)/2. Every occupied multiple of a in (n/3,n/2] removes one possible denominator of quotient two. Occupancies from different members are disjoint. Consequently

    ∑_{a ∈ A} B(⌊n/a⌋)/a ≤ B(n).

Combining this with the upper-half weights replaces T(j) by P(j) simultaneously for all quotient classes. In particular P(4) = 5/6 and P(5) = 31/30. Quotient five saves 1/30 of its reciprocal mass. The theorem `three_joint_levels` forces three distinct quotients outside {1,2,5} in any counterexample at n ≥ 1,000,000.

A stronger inequality uses the same candidate m in the test a ∣ 2m. Each 2m is at most n, so at most one a in A can pass this test. Set d=a for an odd a and d=a/2 for an even a. The test is equivalent to d ∣ m. The resulting charge on a equals T(⌊n/a⌋)/a + B(⌊n/d⌋)/(2d). Its total over A is at most P(n). Odd members receive P(⌊n/a⌋)/a. Every even member receives at least 1/a except possibly at quotients 4, 6 and 10. Their respective deficits are at most (1/6)/a, (1/60)/a and (1/50)/a. For the large indices this follows from monotonicity of T on even indices and a lower bound on the cardinality of (j/3,j/2]. The remaining 39 indices were checked exactly.

At a fixed parity and quotient j the reciprocal mass is at most 1/(2j)+1/1000 under the registered hypotheses and n ≥ 1,000,000. If b is the least element of this class, the map a ↦ ⌊(a−b)/2⌋ is injective, and j(⌊n/j⌋−b) < b. The exceptional even classes then contribute at most 24/1000 beyond their charges. For the odd classes, quotient three contributes at most 28/1000, and each other quotient outside {1,2,5} contributes at most 21/1000.

It follows from `four_odd_quotients` that every counterexample at n ≥ 1,000,000 must realise at least four distinct quotients j ≥ 3, j ≠ 5 **among odd denominators alone**. Let D consist of all odd members in these classes. The theorems `active_odd_mass` and `active_odd_card` prove

    ∑_{a ∈ D} 1/a > 36/125,         125|D| > 36(⌊√n⌋+1).

For all n, `parity_budget` preserves the actual masses. Write R₄, R₆ and R₁₀ for the reciprocal masses of even members in the indicated quotient classes. One sufficient remaining inequality is

    ∑_{a ∈ A odd} (1−P(⌊n/a⌋))/a + R₄/6 + R₆/60 + R₁₀/50 ≤ 1−P(n).

A fresh replay checked 76 modules and 39 axiom reports with the pinned Lean and Mathlib, one CPU, one worker and a hard 4 GiB address-space limit.

The current separate estimates do not give this bound when four or more effective odd classes coexist. A further common-multiple constraint must control their simultaneous occupancy or replace this sufficient inequality.

## Shared multiples force seven odd quotient classes

For n ≥ 1,000,000, every counterexample to the registered inequality must realise **at least seven distinct** quotients ⌊n/a⌋ ≥ 3 other than 5 among its odd denominators. **At least four** of these quotients must be ≥ 7. This follows from `SevenOdd.seven_odd_quotients`.

The direct conflict involves the odd parameters n/21 < t ≤ n/18. The candidate denominator 3t lies in quotient class 6, and 5t lies in class 3 or 4. Both divide 15t ≤ n. In fact, for any two such parameters t, u and any c,d ∈ {3,5}, `PairedLevels.window_collisions` proves

    lcm(ct,du) ≤ n  ↔  t = u.

Thus the conflict graph on the two images consists entirely of disjoint pairs. To see the converse exclusion for t ≠ u, a common multiple would be et = fu for e,f in {3,5,6,9,10,12,15,18,20}. The width of the interval and the oddness of t,u force e = f. Consequently each paired t contributes an identifiable omitted denominator. Independent choices of one member per pair are possible if one considers only these two images.

The odd-class excess coefficients at classes 3, 4, 6 are 1/6, 1/6, 13/60. If 3t is missing its weighted cost is 13/(180t). If 5t is missing it is 1/(30t). The lost capacity of these three classes jointly is therefore at least (1/30) times the reciprocal sum of the odd parameters in the stated interval, which is at least 23/10000. The estimate uses the cardinality of an explicit interval of integers mapped injectively by k ↦ 2k+1. This reduces the simultaneous capacity of the three classes from 673/10000 to 650/10000.

For the even denominators, the deficits at quotient 4 and 10 occur only at doubled quotients ⌊2n/a⌋ = 9 and 21. At the neighboring doubled quotients 8 and 20 the total charge already covers 1/a. Odd- and even-slice bounds applied to these narrower intervals, together with quotient 6, put the total even deficit at most 114/10000. The global charge is at most 901/1000. Each distinct odd quotient j ≥ 7 contributes at most 75/10000 to the uncovered share. With at most three such quotients the resulting reciprocal sum is at most (9124+650+225)/10000 < 1. If there are at least four large quotients but at most six effective quotients altogether, the separate upper bound 28/1000 per occurring class from {3,4,6} also gives a sum below one.

The same counterexample must have **reciprocal mass greater than 1/2** on odd members in the effective classes, up from 36/125. The odd members in classes j ≥ 7 alone have mass **greater than 339/2500**. The theorems are `OddMajority.active_odd_half` and `OddMajority.high_odd_mass`. For j ≥ 40 the upper-half sum T(j) is at least T(40) ≥ 17/25, and the cardinality of (j/3,j/2] gives B(j) ≥ 23/75. Thus P(j) ≥ 5/6 there. The same inequality holds at each index from 7 through 39 by exact evaluation. Quotient 6 is the only effective odd class with coefficient above 1/6, and its additional coefficient is 1/20. Its reciprocal mass is at most 1/12+1/1000, so odd effective mass at most one half would imply that the total reciprocal sum is strictly below one. The joint three-class obstruction gives the stated bound on the remaining high odd mass.

The outstanding inequality concerns sets with at least seven effective odd classes. The matching above gives the exact relations on its two images. Further progress requires a bound on the cumulative excess across additional quotient classes, or a stronger global charge that covers it. Finite n outside the previously certified windows remain open.

The complete replay checked 81 modules and 51 axiom reports with pinned Lean 4.33.1, pinned Mathlib, one CPU, one worker and a hard 4 GiB address-space limit.

## A certified obstruction to bounding the high odd mass alone

Take n = 1,000,000 and the integers a in [1001,100000] coprime to 316!. Every such integer is prime. Otherwise its least prime factor would be at most 316 and divide 316!. The 9424 members are odd and above √n. Every quotient ⌊n/a⌋ is at least 10, seven distinct quotients already occur at the seven primes 1009, 1013, 1019, 1021, 1031, 1033 and 1039, and the lcm of any two distinct members exceeds n.

The kernel checked the integer equalities

    |A| = 9424,       ∑_{a ∈ A} ⌊10,000,000/a⌋ = 5,067,213.

Thus the reciprocal mass of this admissible set lies strictly between 1/2 and 127/250. It satisfies simultaneously the distinct-class and mass requirements of the preceding section. Consequently a uniform upper bound of 1/2 for the odd mass alone, even after restricting all denominators to high quotient classes, is false. This example satisfies the original reciprocal bound of one. The missing obstruction has to use other information, such as the reciprocal capacity remaining for denominators outside those odd classes.

`PrimeSieve.lean` proves interval additivity for the integer calculation. Five small certificate modules check 25 disjoint intervals, and `PrimeTotals.checked_score` joins them. `PrimeExample.lean` derives primality, lcm separation, seven high quotients, the cardinality, the floor sum and the two rational mass bounds.

The full pinned replay checked 89 modules and 56 clean axiom reports on one CPU with one Lean worker and a hard 4 GiB address-space limit.

## The exact maximum over three shallow quotient classes

For fixed admissible B, write U₁(B) for upper-half integers divisible by no member of B. Write U₂(B) for m in (n/3,n/2] such that no b ∈ B divides 2m. Adding m from U₂(B) excludes the upper-half candidate 2m and earns twice its reciprocal weight. Distinct middle candidates have no common multiple ≤ n. Add every member of U₂(B), then all remaining free upper-half integers. The largest reciprocal sum of any admissible extension of B by denominators greater than n/3 is exactly

    V(n,B) = P(n) + ∑_{b ∈ B} (1/b − charge(n,b))
           = ∑_{b ∈ B} 1/b + ∑_{u ∈ U₁(B)} 1/u + (1/2)∑_{m ∈ U₂(B)} 1/m.

Here charge(n,b) = T(⌊n/b⌋)/b + B₀(⌊n/d⌋)/(2d), with d=b for odd b and d=b/2 for even b. B₀(j) is the harmonic sum on (j/3,j/2], and P(j)=T(j)+B₀(j)/2. The vacancy identity, the bound for every extension, and attainment by the explicit completion are proved in `VacantStrip.lean` and `OptimalTail.lean`.

The third quotient class can also be optimized exactly. A candidate m in (n/4,n/3] changes the optimized value by +1/(6m) if m is odd, and −1/(6m) if m is even. No two distinct members of this interval have a common multiple ≤ n. Let T₃(n,B) be the odd m in this interval such that no b ∈ B divides 2m or 3m. Add every member of T₃(n,B), then apply the preceding two-class completion. `ThirdLayer.attains` and `ThirdLayer.upper` prove that the maximum reciprocal sum over extensions by denominators greater than n/4 is exactly

    score(n,B) = V(n,B) + (1/6)∑_{m ∈ T₃(n,B)} 1/m.

For n ≥ 12 each newly added denominator also satisfies n < a². The registered witness 4b ≤ n belongs to the unchanged nonempty core. It follows that the selected H2 is equivalent to the following single inequality: for every n ≥ 12 and every nonempty separated B ⊆ [1,n/4] with b² > n, score(n,B) ≤ 1. The equivalence is `CoreCriterion.registered_iff_core`. The verifier also substitutes the registry source text for H2, IsLcmFree and uncovered to check it against the named proposition.

### Odd core members occupy potential third-class denominators

Put H(j) = ∑_{j/4 < k ≤ j/3, k odd} 1/k. For a separated odd core, the direct odd multiples of its members are pairwise disjoint and cannot occur in T₃(n,B). In particular

    ∑_{b ∈ B} H(⌊n/b⌋)/b + ∑_{m ∈ T₃(n,B)} 1/m ≤ H(n).

The resulting adjusted price P(j)+H(j)/6 is at least 7/8 for every j ≥ 7 except j=12. For j<100 this is checked with exact rationals. At higher j the proof separately counts all integers on (j/3,j/2], the shorter lower subinterval (j/3,5j/12], and odd integers on (j/4,j/3].

For n ≥ 1,000,000, any separated odd core B with ⌊n/b⌋ ≥ 7 and b² > n therefore satisfies

    score(n,B) ≤ 16753/18000 + (1/8)∑_{b ∈ B} 1/b.

This settles every admissible extension by arbitrary denominators greater than n/4 when the core reciprocal sum is at most 1247/2250. In particular, every such extension of the 9424-prime example has total reciprocal sum strictly below 2237/2250 even after including optimal choices from all three shallow classes.

For arbitrary mixed cores, write O and E for their odd and even members, and Rⱼ for the reciprocal mass of O in quotient class j. `MixedExtension.mixed_core` gives the unconditional bound for n ≥ 1,000,000

    score(n,B) ≤ 16753/18000 + (1/8)∑_{b ∈ O} 1/b + R₄/24 + 11R₆/120
                  + ∑_{b ∈ E} (1/b − charge(n,b)).

The full sharp core inequality remains open. The four-class optimization below accounts for the matching between quotients three and four. The shallow completions above do not yet control the signed surplus from arbitrary smaller denominators.

The fresh replay checked 98 modules, including the source-derived registered signature, and 74 clean axiom reports. It used the pinned compiler and Mathlib, one physical CPU, one Lean worker and a hard 4 GiB address-space limit.


## Exact optimization through the fourth quotient

Fix admissible B. For a candidate r with quotient four, write the net gain as the reciprocal 1/r less the two-class charge. This is +1/(6r) when r is odd or 9r≤2n, and −1/(6r) otherwise. A candidate is eligible when no member of B divides 2r, 3r or 4r. Among the positive eligible candidates, each conflicts with at most one positive quotient-three candidate a, and conversely. Indeed, the only cross-class collision of positive candidates is 3r=2a. No collisions are possible within either class. When there is a collision, r<a and its gain is larger.

Thus the maximum over all extensions of B using denominators greater than n/6 is exactly V(n,B) plus one sixth of the reciprocal mass of all positive eligible quotient-four candidates and all positive eligible quotient-three candidates that conflict with none of them. This computation is FourthLayer.attains and FourthLayer.upper. The upper bound maps any omitted positive third-class candidate in an arbitrary extension to its better fourth-class partner. The matching and separation make this map injective. The fifth quotient also lies in this extension range. Its gain is always negative by FourthLayer.fifth_paid, so selecting such a member cannot improve the optimum.

For n≥1,000,000, FourthCore.large_registered_iff_core gives the exact remaining condition. Every separated B of denominators at most n/6, all greater than √n and including at least one member at most n/11, must have optimized score at most one. The case where the original set has no member at most n/11 follows from TenLevels.eleventh_reciprocal. The full registered bound and the finite gaps outside the checked windows remain open. The new criterion calls for bounding the signed excess of the deep core jointly with the remaining third- and fourth-class vacancy.

The pinned replay checked 100 modules, including both source-derived registered signatures, and reported 81 standard-axiom checks with one CPU, one Lean worker and a hard 4 GiB address-space limit. After adding the fifth-quotient exclusion, the three changed modules were checked again, including both registered signatures and all nine axiom checks in those modules.

## Exact optimization through quotient six

A sixth-quotient denominator contributes a positive gain of 13/(60a) when a is odd and 1/(60a) when it is even. Any two distinct sixth-quotient denominators are separated. Its conflicts with a positive quotient-three denominator a are exactly 5r=3a. With a quotient-four denominator they are exactly 3r=2a, 4r=3a, 5r=3a or 5r=4a. For n=18d with d positive and odd, the sixth-quotient denominator 3d conflicts with both 4d and 5d, which are compatible and have a larger combined gain.

For a fixed separated core B, consider the positive candidates above n/7 that are separated from every member of B. Only quotient classes three, four and six can contribute. If two such denominators have lcm at most n, then a multiplier between one and six takes each denominator to the same common multiple. Those multipliers have prime factors in {2,3,5}. Therefore the two denominators have the same vector of prime valuations at all primes greater than five. SixthOptimum.score uses independent finite searches for each such profile. It adds the maximum gain of a separated subset in every profile to the exact two-class vacancy value of B. The upper theorem bounds all extensions above n/7 by this score, and attains assembles local maximizing subsets and completes the first two classes.

SixthCore.large_registered_iff_core reduces the exact registered statement for n≥1,000,000 to score(n,B)≤1 for all separated B with every b in (√n,n/7] and at least one b≤n/11. Outstanding work is to bound this sum of profile maxima jointly with the signed deep-core excess and to close the remaining finite ranges. The conflict equations give a concrete finite optimization within each profile. A uniform analytic bound on the resulting scores remains open.

The pinned incremental replay checked all three new modules and both source-derived registered signatures. Its eleven new axiom reports use only propext, Classical.choice and Quot.sound, with one CPU, one Lean worker and hard 4 GiB address-space limit.

## All values from 12 through 522

The earlier integer weights on the missing interval 257≤n≤510 have now passed the pinned Lean kernel check. The 25 blocks are batched into nine files. The checker verifies each integer packing table independently and then joins adjacent ranges. Together with the previously certified 12≤n≤256 and 511≤n≤522 ranges, FiniteExtension.reciprocal_12_522 and FiniteExtension.loss_12_522 cover every 12≤n≤522. The exact inequality remains open for n≥523 in general.

The clean replay of the quotient-six optimization passed all 103 modules and 93 axiom checks, including the registry-derived signatures. A separate replay checked all nine intervening packing modules and the two finite extension declarations. These runs used one CPU, one Lean worker and a hard 4 GiB address-space limit.

## All values from 12 through 1024

The integer certificates for 523≤n≤1024 were recovered and checked in 16 packing modules, including the separate last blocks 961–983, 984–1004 and 1005–1024. FiniteExtension1024.reciprocal_12_1024 and FiniteExtension1024.loss_12_1024 join this range to the prior finite proof. Every admissible set now satisfies the registered inequality throughout 12≤n≤1024, even without the extra witness 4b≤n. The two combined declarations admit only the three standard axioms. The replay used one CPU, one worker and a hard 4 GiB address-space limit. The remaining finite gap starts at 1025, and the unconditional large-core score bound remains open.

## Forest structure through quotient six

The conflict graph on the positive eligible candidates in `SixthOptimum` is a forest for every n and B. A third-quotient vertex has degree at most one. If a fourth-quotient vertex has two sixth-quotient neighbors, exactly one lies at or below 5n/32. The conflict equations place this smaller neighbor r in one of three disjoint classes. The first two have 20r≤3n and distinguish even from odd r. The third has 20r>3n. Within each class r determines the fourth-quotient vertex, so a smaller sixth-quotient vertex belongs to at most one such bridge.

In `SixthComponents`, ranks 0 through 4 correspond to third-quotient vertices, fourth-quotient vertices with fewer than two sixth-quotient neighbors, sixth-quotient vertices at or below 5n/32, fourth-quotient bridges, and sixth-quotient vertices above 5n/32. Adjacent ranks differ, and every vertex has at most one neighbor of higher rank. A cycle would have two higher neighbors at a vertex of minimum rank. A simple path consists of a rank ascent followed by a descent, so it has at most eight edges. These bounds continue to hold within each profile used in `SixthOptimum.score`.

Every edge satisfies ka=lb with 1≤k,l≤6. Multiplying the relations along a simple path places every vertex b connected to a in a fixed grid of ratios b=ka/l with 1≤k,l≤6⁸. The resulting uniform component cardinality bound is 6¹⁶, as checked by `reachable_component_card_le`.

This structure gives a route to score the shallow candidates by a weighted independent-set computation on trees. The remaining large-n lemma is `SixthCore.largeCoreBound`: for every separated B in (√n,n/7] containing a denominator at most n/11, bound the sum of the deep-core contribution and the shallow tree maxima by one. The finite gap still begins at 1025.

The incremental pinned replay checked seven declarations in `SixthComponents` on one CPU with one Lean worker and a hard 4 GiB address-space limit. All seven depend only on propext, Classical.choice and Quot.sound.

## Exact shallow optimization in components of at most thirteen vertices

Every fourth-quotient bridge has just two neighbors. Its two sixth-quotient edges force its denominator either to be odd or divisible by four. A third-quotient edge instead requires its denominator to be two modulo four. Below the high sixth quotient, every vertex has degree at most two. A high sixth-quotient vertex has at most three neighbors. For even sixth-quotient a, the potential fourth-quotient neighbors are 3a/2, 5a/4 and one of 4a/3 and 5a/3. The middle choice depends on the disjoint size ranges 20a>3n and 20a≤3n. For odd a the only possibilities are 4a/3 and 5a/3, including third-quotient neighbors.

Choose a maximum-rank vertex in a component. Every simple path from it strictly descends, since a turn toward higher rank would give a vertex two higher neighbors. The first edge chooses one of at most three branches. Every nonroot vertex has degree at most two and already uses an edge to its parent. Therefore the initial neighbor and the path length, from one through four, determine the endpoint. `reachable_component_card_le_thirteen` proves the resulting bound 1+3·4=13.

`SixthTreeScore.score_by_components` replaces each optimum over an entire prime-valuation profile by an exact sum over its connected components. `component_slice_weights_card` bounds the number of subsets needed for one local optimum by 8192. The pinned incremental replay checked the three changed modules, including the exact score identity and degree bounds, with one CPU, one Lean worker and hard 4 GiB address space. All 17 axiom reports list only propext, Classical.choice and Quot.sound. Peak RSS was below 1,870,000 KiB.

The remaining large-n lemma is the pointwise inequality that the signed deep-core surplus plus the sum of those local optimal gains, added to the two-class baseline, is at most one for every separated B in (√n,n/7] with a member at most n/11. The component size bound alone gives no bound on the aggregate of the positive gains. The finite gap still begins at 1025.

## Positive deep cores and the narrow even strip

The exact large-n criterion can omit all core denominators of nonpositive
gain (1/a-mathrm{charge}(n,a)). In `SixthPruning.large_core_iff_positive`,
an equivalent remaining condition tests only positive-gain core members.
Every retained even member lies in (n/11<ale 2n/21), with quotient ten
and doubled quotient twenty-one, and has exact gain (23/(1260a)).
Every potentially failing core has odd reciprocal mass greater than
(1/1000) at denominators at most (n/11). This necessity follows by
taking an optimal completion and applying the verified tail estimate.
The shallow completion cannot introduce any member at or below (n/11).

The new deletion inequality `score_le_after_deleting` bounds the old
optimal score by the smaller-core score plus the signed gains removed.
Deleting deep denominators can reopen shallow candidates. The total gain
of the retained even strip is at most (1/2000) for (nge 10^6), even
before imposing separation within that strip. To count its terms, map
(a) to (a/2) in the integer interval ((n/22,n/21]).
Consequently `large_of_odd_core_margin` gives a sufficient condition:
for all separated positive odd cores above (sqrt n) and at most
(n/7), with more than (1/1000) reciprocal mass at or below (n/11),
prove their optimized score is at most (1999/2000). The exact
positive-core inequality and the finite gap beginning at (n=1025)
remain open.

The pinned incremental replay checked the changed optimization, the
pruning module, the unchanged component modules, and the wrapper
generated from the registered source. All reported axioms are the
standard three. Each Lean check used one CPU, one worker and a hard
4 GiB address-space limit.

## An exact core criterion with forced odd blockers

Consider an even core member 2d with d odd and 21d ≤ n < 22d. Replacing
it by the odd quotient-three denominator 7d strictly increases the
gain. The gain changes from 23/(2520d) to 1/(42d). A different member c
that was compatible with 2d can block 7d only if lcm(7d,c) = 21d and
lcm(2d,c) = 42d. All blockers divide 21d ≤ n, so a separated selection
has at most one. If its gain is positive, the blocker is odd and
11c ≤ n. More precisely, c = 21g and d = gk with k coprime to 21.

Maximizing the gain over positive denominators whose square exceeds n
makes the swap mandatory whenever the blocker is absent. The exact
large-n equivalence `EvenSwap.large_registered_iff_blocked_core`
therefore requires a deep odd blocker in the core for each denominator
congruent to 2 modulo 4. If the core contains no odd multiple of 21 at
or below n/11, its even members are all divisible by 4.

The remaining inequality is `EvenSwap.blockedCoreBound`: show that the
signed gain of such a core plus the shallow component maxima and the
two-class baseline is at most one for each n ≥ 1000000. The odd-core
margin and the finite range 1025 ≤ n < 1000000 are still open.

The pinned incremental replay checked `EvenSwap` and the exact
registry-derived wrapper. All twelve axiom reports list only propext,
Classical.choice and Quot.sound. The run used CPU 4, one Lean worker
and a hard 4 GiB address-space cap, peaking below 1,000,000 KiB RSS.

The improvement is quantitative in the absence of deep odd multiples
of 21. In `fourfold_strip_total` the multiples of four map into
(n/44, n/42], giving a total gain at most 1/4000. Thus
`score_le_odd_core_without_blockers` needs only an odd-core reserve
of 1/4000 in this case, and suffices with odd-core score ≤3999/4000.
The two new declarations and the registry-derived wrapper pass the
incremental pinned replay under the same limits with standard axioms.

## Two forced odd blockers in the exact large core

For an even core member (2d) with (d) odd and (21d\le n<22d),
the odd quotient-four denominator (5d) also strictly improves the
gain. Its marginal is (1/(30d)). Any member that prevents this
replacement has least common multiple (15d) with (5d) and (30d)
with (2d). A positive blocker (e) is odd, divides (15d), and
satisfies (9e\le n). This places it in the same deep core as the
previous blocker (c) of the quotient-three replacement (7d).

The two blockers are distinct and their least common multiple is
exactly (105d). Indeed they both divide (105d). Separation and
oddness leave only the possibilities (105d) and (35d). In the
second case (c) divides both (21d) and (35d), hence (7d).
This contradicts `lcm(2d,c)=42d`.

`DoubleBlockers.large_registered_iff_double_blocked_core` gives the
exact large-n score criterion with these two blockers imposed on
every retained even denominator congruent to 2 modulo 4. The missing
step is the bound `DoubleBlockers.doubleBlockedCoreBound`. In
particular, a uniform estimate still has to control cores containing
the odd blocker pairs and the shallow maxima together. The remaining
finite range is (1025\le n<10^6).

The pinned incremental replay checked `EvenSwap`, `DoubleBlockers`,
and the wrapper generated from the registered signature. All reported
axioms are standard. It used one CPU, one Lean worker, and a hard
4 GiB address-space limit.

## Simultaneous swaps charge the union of odd blockers

If two multiples of bases in the strip 21d ≤ n < 22d have least
common multiple at most n, both bases coincide. In fact the
two coefficients of the common multiple are at most 21, and the
ratio of different coefficients in this range cannot fit inside
the strip ratio 22/21. When the bases coincide the least common
multiple of the original multipliers must also be at most 21.
This rules out a conflict even between 5d and 7d at the same base.

For any set S of odd bases d whose even originals 2d occur in a
maximizer, delete those originals and their distinct blockers.
All the replacements 5d and 7d can then be added at once. The
gain of each pair minus the original gain is 121/(2520d).
Consequently the sum of the gains of the union of blockers must
be at least Σ_{d in S} 121/(2520d). Every blocker in this
inequality is odd and at most n/9, so it is enough to check the
inequality from the deep core itself. In particular a blocker
shared by several replacements contributes only once.

`SwapGrid.large_registered_iff_paid_core` includes every such
subset inequality along with the two local blockers in the exact
large-n equivalence. The new remaining inequality is
`SwapGrid.paidCoreBound`. It still requires an upper bound on the
deep core plus the shallow component maxima. One specific next
step is to use the bound for overlapping families of blockers to
control the shallow vacancies remaining beside an odd core.
The unproved finite interval remains 1025 ≤ n < 1000000.

The pinned replay checked `SwapGrid` and the exact source-derived
registry wrapper on one CPU and one Lean worker under a hard
4 GiB cap. All axiom reports contain only the three standard axioms.
