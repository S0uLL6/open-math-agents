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
