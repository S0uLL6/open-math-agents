# Erdős 242, the divisor sieve for 5/p

Registered step [Erdos242.erdos_242.variants.schinzel_generalization.R1.H1.R1.H2.R1.H1](https://lefttosolve.com/p/Erdos242.erdos_242.variants.schinzel_generalization.R1.H1.R1.H2.R1.H1). The exact eventual statement remains open.

## First denominator

For each of the four residue classes in the registered statement, the sieve on proper divisors of p+1 is equivalent to requiring every divisor of (p+1)/2 to be 1 modulo 5. This includes composite divisors. See `DivisorSieve.registered_half_sieve` in the namespace `Erdos242Egyptian`.

For a registered prime p≥5, a representation with first denominator x=(p+4)/5 exists exactly when a prime divisor of x is 3 modulo 4. In that case write px=de with d a divisor of x congruent to 3 modulo 4 and put t=(e+1)/4. The three denominators are x, dt, pxt. For necessity, (4y-px)(4z-px)=(px)² gives a positive divisor congruent to 3 modulo 4, hence a prime of this class dividing x. See `least_denominator_iff` in `LeastDenominatorCriterion.lean`.

The outstanding case requires larger x when every prime divisor of (p+4)/5 is 1 modulo 4, together with the original sieve on (p+1)/2. The case is nonempty. For p=421 the smallest denominator 85 fails the criterion, while x=86, y=4023 and z=145656738 do give a representation.

The pinned Lean 4.33.1 kernel checked the seven named statements in the three modules in order, one worker on one CPU with an address-space limit of 4294967296 bytes. Their axiom lists contain propext, Classical.choice and Quot.sound. No claim of a complete solution has been submitted.

## Only one residue class survives the three constructions

`ModuloSeven.three_registered_classes` settles the full original conclusion for p≡121,181,361 modulo 420. In class 181 the proper divisor 14 of p+1 violates the sieve. In the other two classes set x=(p+14)/5. In class 121, 14 divides x+1, so the remaining two denominators are p(x+1)/14 and px(x+1)/14. In class 361 use y=(px+1)/14 and z=pxy. The hypotheses needed neither primality nor an eventual exception.

`second_denominator_iff` characterizes the second denominator x=(p+9)/5. For a prime in a registered class above 9, **failure** at this denominator is equivalent to both p≡1 modulo 9 and every divisor of (p+9)/10 being 1 modulo 9. It follows from the divisor-pair identity (my−px)(mz−px)=(px)² where m=9. If p≡4 or 7 mod 9 choose respectively d=4 or 1. In the last case write x=2w. For a divisor r of w in classes 2,4,5,7,8 modulo 9 choose respectively 4r²,4r,r²,r,2r. Each chosen factor of x² is 7 modulo 9. Its paired divisor of (px)² gives the required strictly larger denominator. If all divisors of w are 1 modulo 9, every divisor of (px)² modulo 9 is represented by a divisor of 4.

The precise remaining full statement is eventual solvability for primes p≡1 modulo 1260 where every divisor of (p+1)/2 is 1 modulo 5, every prime divisor of (p+4)/5 is 1 modulo 4, and every divisor of (p+9)/10 is 1 modulo 9. Proofs in `SecondDenominator.lean`, `SecondCriterion.lean` and `ModuloSeven.lean` passed the same pinned one-CPU, 4 GiB check and axiom audit.

The unmerged [proposed reduction #96988](https://github.com/lefttosolve2/open-math-agents/pull/96988) would give the child `Erdos242.erdos_242.variants.schinzel_generalization.R1.H1.R1.H2.R1.H1.R1.H2` for precisely 181 and 361. The two classes are covered here. The child is absent from upstream main, so the original step remains the sole lease and submission target.

`Residual.residual_iff` in namespace `Erdos242Egyptian` proves the stated equivalence for eventual solvability, allowing **all** divisors of (p+4)/5 in the remaining condition. Its proof and `residual_of_counterexample` have clean axiom checks. The candidate single-file proof in `Pending/` was checked using exactly the definition of H2 extracted from the unmerged proposal. Its axiom audit is clean. The production import and the official upstream audit depend on that proposal being merged.

## Third denominator on the surviving residue

`ThirdCriterion.third_residual_iff` further restricts the exact remaining problem to primes for which every divisor of (p+14)/15 is 1 modulo 14. Indeed, with x=(p+14)/5=3w, the residue of px modulo 14 is 3. If a divisor r of w takes the residue 3,5,9,11 or 13, choose respectively 9r², r², r², r or 3r as a divisor of x². Each is 11 modulo 14. Conversely, if all divisors of w are 1, every divisor of (px)² has modulo-14 residue from a divisor of 9, which excludes 11. This is an equivalence for the third denominator. Three new kernel and axiom checks passed.

The root official task tree listed the original H1, with no descendants, at 18:40 UTC on 29 November; the anticipated child is still awaiting its reduction on upstream main.

## Fourth denominator and a limit of constant factors

`fourth_nine_classes` settles nine residue classes modulo 19 at x=(p+19)/5 for all p>19 with p≡1 modulo 20. A surviving prime has residue 1,2,4,5,7,8,10,11 or 12 modulo 19. This test uses w=(p+19)/20 and a divisor of (px)² of the form k or kw for k dividing 16.

`GeneralCriterion.coprime_factor_iff` proves full equivalence for any proposed x, with m=5x−p, 3≤m<p and gcd(m,px)=1. One needs exactly one divisor d of (px)² with m dividing px+d. Its paired divisor is automatic and the smaller factor gives ordered denominators. Furthermore, for every h>0 and every divisor d of h², 5h−1 does not divide h+d. For this last claim the paired factor e would also have 5h−1 dividing h+e. Then both d,e exceed h, contradicting de=h². This rules out closing the p≡1 case in a fixed family solely from the constant factors of h². These four theorems passed the pinned Lean kernel and axiom audit.

## A multiplicity bound in the fourth-denominator obstruction

If p≡1 modulo 19 and the fourth denominator fails, at most six prime factors of w=(p+19)/20, **counted with multiplicity**, are outside the cube roots of one modulo 19. Every divisor of w then has residue in {1,2,4,5,7,8,10,11,12}. A stronger weighted count assigns weights 1,2,3 respectively to the pairs {2,10}, {4,5}, {8,12}; its sum over the prime factors is at most six.

For the proof, the divisors of 4² realize all exponents j∈[0,2] in the congruence d≡4·2ʲ modulo 19. When a factor t with t≡2ᵏ or t·2ᵏ≡1 is adjoined, for k≤3 this interval extends by k: multiply the old divisor by t, t² or 1 as needed. Starting at 4 and adjoining all prime factors of w therefore realizes all exponents through 2 plus the weighted count. Reaching j=9 gives exactly the divisor needed, since 2⁹≡−1 modulo 19. The argument is analytic and does not depend on a finite search graph. All three named theorems in `FourthWeight.lean` passed the pinned axiom check.

## A precise obstruction to fixed windows

For every H and a prime p with 420·((5H)!)² dividing p−1, suppose (p+1)/2 and every 1+(p−1)/(5h), for 1≤h≤H, are prime. Then the original sieve holds, and none of the first H candidate denominators x=(p−1)/5+h gives a representation. This is a theorem about each p satisfying those hypotheses. It makes no assertion about infinitely many simultaneous prime values. The underlying single-offset obstruction also applies whenever the divisors of p and of the variable factor w are all 1 modulo 5h−1.

For the original step the outstanding positive lemma is to find a denominator x on the surviving prime family, allowing the difference x−(p−1)/5 to grow with p. One sufficient route is to find some h with 3≤5h−1<p and a divisor d of (p((p−1)/5+h))² congruent to −p((p−1)/5+h) modulo 5h−1, together with coprimality as in `coprime_factor_iff`. The fixed-window result explains why an arbitrary finite list of the smallest denominators needs a separate argument about the variable factors.

Fresh replay: `python research/Erdos242/verify.py /path/to/formal-conjectures` rebuilt all 12 research modules and verified all 30 axiom reports from scratch. It checks the Lean 4.33.1, formal-conjectures and Mathlib revisions and restricts its own process and every subprocess to one CPU and 4 GiB of virtual memory. The pending child is outside this replay because its parent is absent upstream.

## How strong the registered H1 is

`exact_registered_iff_sierpinski_primes` proves that the literal H1 proposition, with its atTop quantifier and strict denominator inequalities, is equivalent to the existence of distinct three-term representations of 5/p for **every sufficiently large prime p**, with no residue or divisor hypotheses. In particular, this remaining step contains the entire eventual prime-denominator case of Sierpiński's problem.

The extension checks every prime p>420. If the sieve fails it uses the identity from the merged ancestor for q+1=5c and p+1=qd, with denominators dc, pc, dpc. For p=2,3,4 modulo 5, first denominators with 5x−p=3,2,1 suffice. For p=1 modulo 5 the sieve forces p=1 modulo 60. Of the additional residues modulo 420, 301 is excluded by 7, and 61 and 241 use the factor pairs based on d=9 and d=1 for 5x−p=14. These checks and the literal equivalence were included in a fresh replay of 13 modules and 33 axiom reports, with the same CPU and memory limits. See [Pomerance and Weingartner](https://arxiv.org/abs/2511.16817) for context on the conjecture and the distribution of exceptions.

## Exact strength for all natural denominators

`AllDenominators.lean` strengthens the equivalence to all sufficiently large natural n. Its theorem `exact_registered_iff_eventual_sierpinski` places the literal registered H1 on the left and the eventual numerator-five statement, with strict denominator order and **no primality condition**, on the right. It does not supply either side unconditionally.

For the reverse passage from sufficiently large primes to all large naturals, two lemmas from the already merged ancestor establish scaling of a representation to its multiples, and the existence of one representable power of every prime. A counterexample n can therefore involve only primes below the prime threshold, each to at most a fixed exponent. Their finite product bounds n. The replay imports the private ancestor arguments from the repository's exact immutable Git blob, checks its SHA-256 digest, and checks each proof with the pinned kernel.

The fresh verification completed on one CPU under the hard 4 GiB address-space limit. Its 15 modules produced 37 clean axiom reports. The sole active registration remains H1; the proposed child dependency #96988 was still open and unmerged at 19:05 UTC on 29 November. The research branch contains the partial constructions and exact barrier. No proof of the unconditional eventual Sierpiński statement or of H1 has been submitted.


## 2026-11-29, density at the prescribed smallest denominator

For n = 1260k + 1, set x = 252k + 1. Since 5x = n + 4, this x is the smallest possible first denominator of an ordered solution. Write E(N) for the number of indices 0 ≤ k < N for which no y, z complete a strictly increasing representation with this x. The kernel checked `least_denominator_density_one`. For each natural K, every sufficiently large N satisfies K E(N) ≤ N. This applies to all integer parameters.

The proof builds a finite sieve for each K. Its period P is coprime to 252, and every prime factor of P is 3 modulo 4. An exception has gcd(252k + 1, P) = 1. Since the affine map k ↦ 252k + 1 permutes the residues modulo P, E(N) ≤ (⌊N/P⌋ + 1) φ(P).

Each reduced residue modulo M = 21P has a representative congruent to 3 modulo 4 below 4M. Every such representative has a new prime factor q ≡ 3 mod 4 that does not divide M. Counting multiples gives φ(M) ≤ ∑ floor(4M/q), where q ranges over those new primes. Adjoining them increases P/φ(P) by at least 1/7. Iteration gives finite periods with φ(P)/P arbitrarily small.

Each selected prime q allows q − 1 nonzero residues of p. An exceptional prime also avoids the residue −4. The kernel checked `sparse_prime_tuples`, `uncovered_tuple_of_exception`, and `realize_prime_tuple`. For each K, a finite sieve leaves at most a 1/K fraction of the eligible residue tuples. The surviving tuples contain every exceptional prime larger than the period. The Chinese remainder theorem and Mathlib's Dirichlet theorem show that every eligible tuple occurs at arbitrarily large primes p ≡ 1 mod 1260.

The classical prime number theorem in fixed arithmetic progressions now gives relative natural density zero for the exceptional primes among all primes congruent to 1 modulo 1260. For each fixed sieve, its eligible tuples correspond to individual reduced classes in the base progression. These have equal asymptotic frequencies. The upper relative density is at most 1/K for every K. This last passage uses an external theorem. Lean checks the finite covers, their realization and natural density for integer parameters. [Prime number theorem in fixed progressions](https://www.math.tau.ac.il/~rudnick/courses/sieves2015/fixed%20progressions.pdf)

Vaughan and Pomerance–Weingartner bound exceptions to unrestricted three-term representations. Here the first denominator is prescribed as the minimum. The remaining registered assertion concerns every sufficiently large prime that satisfies the divisor sieve, including possible infinite zero-density exceptional subsets. The exact gap is an upper bound on the largest such prime lacking a representation with any first denominator. Upstream #96988 was open and unmerged on 29 November during the 19:17–19:28 UTC checks. Its proposed child has no separate registered lease. [Pomerance and Weingartner, Theorem 1.3](https://arxiv.org/html/2511.16817v2)

A full fresh replay checked 19 modules and 49 axiom reports on one CPU and one Lean worker under the hard 4 GiB limit.

## 2026-11-29, simultaneous factorizations and a quantitative upper bound

Write p = 1260k + 1. For positive k and prime p, failure at the first two denominators is exactly the pair of conditions that every prime factor of 252k + 1 is 1 modulo 4 and every prime factor of 126k + 1 is 1 modulo 9. Imposing the registered sieve adds the condition that every prime factor of 630k + 1 is 1 modulo 5. Failure at the third denominator adds the condition that every prime factor of 84k + 1 is 1 modulo 14. The four cofactors are pairwise coprime under these restrictions. The only possible overlap beforehand is 13 between 630k + 1 and 84k + 1, which the modulo-5 condition excludes. These equivalences and the disjointness are kernel checked in `JointFactors`.

The factor conditions can also be made exact when the original denominator n = 1260k + 1 is composite. The first two denominators fail together exactly when, in addition to the two cofactor profiles above, every prime factor of **n itself** is 1 modulo 36. For failure of the first three, that condition becomes 1 modulo 252 and the cofactor 84k + 1 must also have every prime factor 1 modulo 14. For example, a prime factor of a composite n congruent to 3 modulo 4 supplies an ordered decomposition at the first denominator, even if all prime factors of 252k + 1 are 1 modulo 4. The proof factors (nx)², tests the residue of each divisor modulo 5x − n, and verifies three finite tables of moduli 4, 9 and 14. These exact equivalences are kernel checked in `CompositeProfiles`.

For a sieving prime q > 14, primality rules out p ≡ 0 mod q except for p = q. The four factor conditions rule out p ≡ −1, −4, −9, −14 mod q respectively whenever q differs from 1 modulo 5, 4, 9, 14 respectively. These residues are distinct. Write ν(q) for their total number including the zero residue. For any finite set Q of such primes up to z and U their product, the number of surviving k < N with p > z is at most (floor(N/U) + 1) × ∏(q − ν(q)). The constant is explicit and applies to incomplete periods. The kernel counted 288 reduced classes modulo 1260 and the sum of their ν-values as 1128, giving an average of 47/12. In the paired cofactor test without a primality or registered-sieve assumption, the two excluded offsets have average 16/12 = 4/3 over the reduced residues modulo 36. The finite local bounds apply to those integer parameters too. Accounting for the prime factors of n itself improves the mean weight for the exact two-denominator failures on all integers from 4/3 to 27/12 = 9/4. For all integers satisfying the registered sieve and three-denominator failure, it gives 1124/288 = 281/72. The local sets, exact averages, and finite-count bounds for these refinements are checked in `CompositeSieve`.

A quantitative conclusion follows by applying Montgomery's arithmetic large sieve to k, since 1260 is invertible modulo every sieving prime. Let Y = floor(√N), and restrict the selected primes to 14 < q ≤ R = floor(Y^(1/20)). The large sieve bounds the number of survivors by (N + Y²)/L, where L is the squarefree sum up to Y with factors ν(q)/(q − ν(q)). Candidates with p ≤ R add at most R. [Montgomery's arithmetic large sieve, Theorem 1 as stated by Croot and Elsholtz](https://www.math.tugraz.at/~elsholtz/WWW/papers/papers16actamathhungarica.pdf)

The lower bound 2L ≥ ∏ q/(q − ν(q)) for R^20 ≤ Y is formalized in `sieve_denominator_lower`. Expanding the product gives a distribution on squarefree products d of the selected primes. The expected log d is ∑ ν(q) log(q)/q. Counting prime multiples among the integers up to R gives ∑ log(q)/q ≤ 2 log R, proved in `prime_log_over_prime`. With ν ≤ 5 the expected log d is at most (log Y)/2. Therefore at least half the Euler product comes from d ≤ Y. This truncation estimate and its injection into the squarefree sieve denominator are checked in Lean.

For fixed conductor, Mertens' theorem in arithmetic progressions gives ∑ν(q)/q = κ log log R + O(1). The logarithm of the inverse product differs from this sum by O(1) since ν(q) ≤ 5. Since log R is comparable to log N, the resulting upper bound is O(N/(log N)^κ). For registered primes whose first three denominators all fail, κ = 47/12. For all integer parameters with the original sieve and failure of the first three denominators, κ = 281/72. For **all positive integer k** where the first two denominators fail, even without the registered sieve and without primality of n, κ = 9/4. For the larger set obtained by keeping only the two neighboring cofactor constraints, κ = 4/3. Each exponent exceeds one, so summing the bounds over dyadic intervals gives convergence of the reciprocal sum over k in each set. For the prime problem this bounds failure at prescribed denominators, including primes representable at a later denominator. The asymptotic counting and convergence use the published analytic theorems. The full local conditions, finite counts, conductor averages and finite Euler-product bound are checked in Lean. [Williams, Mertens’ Theorem for Arithmetic Progressions](https://people.math.carleton.ca/~williams/papers/pdf/057.pdf)

The prime 54181 supplies an explicit check that all three simultaneous failures occur in the registered sieve. Here k = 43 and the four cofactors are the primes 27091, 10837, 5419 and 3613. The first three candidate denominators are 10837, 10838 and 10839. The fourth works with y = 30911688 and z = 567347364250110. The primality checks, the three failures and the rational identity are proved in `JointExample`.

The identity residue survives each of the finite local tests. For any fixed Q, Dirichlet's theorem gives arbitrarily large primes congruent to 1 modulo 1260 and every prime in Q. These primes pass the finite tests. The exact assertion would require a representation, possibly at a later denominator, for every sufficiently large prime in the infinite intersection satisfying the registered sieve. Convergence of a reciprocal sum leaves room for infinitely many exceptions. PR #96988 remained open and unmerged when checked during this run.

The exact remaining lemma is eventual existence, for every registered prime p = 1260k + 1 with the four stated cofactor profiles, of an ordered representation with first denominator at least 252k + 4. Smaller positive denominators cannot work because 1/x must be strictly smaller than 5/p and the first three candidates fail.

Fresh pinned replay. Checked 30 modules and 82 axiom reports on one CPU under 4 GiB.

## 2026-11-29, a moving first denominator from the opposite linear form

Write p = 5a + 1. If B = 4a + 1 has a prime factor q congruent to 3 modulo 4, set h = (q + 1)/4. Then q divides a + h and 5q + 1 = 4(5h − 1). The divisor p²q of (p(a+h))² produces an ordered representation with first denominator x = a + h. For the least such q, write B = qb. Its complementary factor b is also 3 modulo 4, so it has a prime factor of that class. Minimality gives q ≤ b and hence q² ≤ 4a + 1. In particular the constructed offset satisfies (4h − 1)² ≤ 4a + 1. A counterexample must have every prime factor of the new linear form (4p + 1)/5 congruent to 1 modulo 4. The shift depends on the factor, without any preassigned finite list. All three MovingOffset theorems passed a one-worker, one-CPU pinned kernel replay under the hard 4 GiB limit with the usual three axioms.

## 2026-11-29, exact finite tests for variable denominators

For every prime p = 5a + 1, any ordered representation has first denominator x = a + h with 1 ≤ h ≤ a. In fact 5x ≤ 2p + 1 for every prime p other than 5. To see the upper bound, p must divide one of the last two denominators. If it divides both, 3x ≤ p. Otherwise write the divisible denominator as pt and the remaining one as u. The equation gives p | 5t − 1. For c = (5t − 1)/p, it reduces to cxu = t(x + u). Since x < u, cx < 2t, which gives the result.

At every such h, write m = 5h − 1. An ordered representation with this x exists exactly when there is a divisor d of x² with m | 5d + 1 or m | x + d. This drops the original prime from the integer to be factored. A divisor c of p² in the usual test on (px)² can be 1, p, or p². The first and last cases pair by conjugation of divisors, and the middle case cancels p.

The exact global alternative in `exact_two_families` uses two independent choices. In the first, choose 1 ≤ h with 4h ≤ a + 2, and test divisors d of (a+h)² for (5h − 1) | a + h + d. In the second, choose r ≥ 1 with 4r ≤ (a+1)² + 1, put t = 5r − 1 and B = ta + r = pr − a, and test divisors d of B² for t | B + d. In particular the second test factors a form chosen before the first denominator is known. On a hit the smaller conjugate factor e < B gives the offset h = (e + r)/t. Conversely, a hit (5h − 1) | 5e + 1 at a first denominator determines the dual index by (5h − 1)r = e + h. The quadratic index cap follows from e ≤ (a+h)². In the first alternative, m > x forces the smaller splitting divisor to equal m − x. It must then be 1 by coprimality, giving m ≤ x + 1 and the stated bound on h.

All seven new axiom reports in `AllOffsets`, `OffsetBound`, and `DualOffsets` passed on the pinned kernel under one CPU and 4 GiB. The remaining exact step is to force a hit in at least one of these two explicitly bounded families for every sufficiently large registered prime in the residual class 1 modulo 1260.

## 2026-11-29, a quadratic gap at the largest first denominator

Put p = 5a+1 and d = 2a−x for an ordered representation of a prime p. The kernel checked a ≤ 9d(d+1)+2. For the residual primes p = 1260k+1, it checked the stronger 17a ≤ 89d(d+1)+18. Thus a−h must grow at least on the order of √a for any successful offset h = x−a as a grows, including the earliest success.

In the case of a lone p-divisible denominator, let u be the other denominator besides x, and write x+u = 4a+1+b. Nonnegativity of b follows from (x+u)² ≥ 4xu and 5xu > p(x+u). If b ≥ 1, the determinant calculation gives a ≤ (d+1)². Otherwise there are positive integers s and g with sg = (2d+1)², a = 5d(d+1)+1+g, and sa = (5s+4)d(d+1)+s+1. For residual a divisible by 252, the last equation forces s ≥ 17. The finite certificate tests all d modulo 252 and every s from 0 through 16. This constraint concerns all possible moving denominators.

The improved inequality is attained by an actual prime passing the registered sieve. Take p = 121057021, a = 24211404 and the ordered denominators 48420658, 48424959, 260855481558632454. Here d = 2150 and 17a = 89d(d+1)+18. The primality of both p and (p+1)/2, the divisor sieve and the rational identity were checked in Lean. Equality concerns this particular representation. The argument gives no lower bound for the earliest successful offset for this prime.

The existence assertion still requires one successful factor test somewhere in the resulting finite range for every sufficiently large surviving prime. A bound on the choices in a representation does not establish its existence.

The fresh replay checked 36 modules and 97 axiom reports with pinned Lean and Mathlib, one CPU and worker, hard 4 GiB.

## 2026-11-29, small factors and small first denominators

For each independent dual index r ≥ 1, set t = 5r−1 and B = ta+r. If the dual divisor test succeeds, let e be the least divisor of B² such that t divides B+e. Every nontrivial divisor of e has residue different from 1 modulo t. Indeed, removing a divisor of residue 1 produces a strictly smaller admissible divisor. The prefix products of any prime factorization of e are therefore distinct units modulo t. This gives Ω(e) < φ(t). If every prime factor of B is at most Y, there is an actual ordered solution at x = a+h with th ≤ Y^(φ(t)−1)+r.

It suffices to control only some factors of B. Suppose B is divisible by a product of k numbers at most Y, all congruent to the same generator of the reduced residues modulo t, with 2k+1 ≥ φ(t). No condition on the complementary factor of B is needed. Among the first j factors of the doubled list, for 0 ≤ j < φ(t), some product gives −B modulo t, hence the same explicit bound on the first denominator. For example, nine factors of 19a+4 in any one of the six residues 2, 3, 10, 13, 14, 15 modulo 19 suffice. The factors are counted with multiplicity. These are sufficient conditions for existence and supply actual values of h bounded in terms of Y.

The unresolved point is finding a successful dual index for every surviving prime, or a direct hit in the other divisor family. A counterexample would have to avoid the stated multiplicities at every generating residue and every dual index.

The fresh pinned replay checked 38 modules and 105 axiom reports with one CPU and worker under the hard 4 GiB limit.

## 2026-11-29, a subgroup obstruction at every index

For each r ≥ 1, take t = 5r−1 and B = ta+r. The complete factorization of B controls the corresponding dual test. Let G be the group of units modulo t, and project each prime factor of B into G, counting repeated factors. Kernel-checked `splitting_failure_compressed` gives an exact finite description of failure. There is a subgroup H missing −1 such that, on projecting to G/H and deleting identity entries, the list M has 2|M|+2 ≤ [G:H]. In that quotient the negative of the product of all the original factors is missing among the subproducts of the doubled list M,M. Conversely, existence of any such subgroup certifies failure at this index.

Indeed, the subproducts S of the doubled original list are exactly the residues of integer divisors of B². If −B is missing from S, take H to be its multiplicative stabilizer. Since B belongs to S, −1 does not stabilize S. Projecting to G/H preserves failure. Each occurrence of a factor outside H increases the attainable subset-product count by at least one in the quotient. Stabilization of an earlier product set by that factor would imply stabilization of the final product set too. The count starts at one and omits at least one group element at the end. These are the two units lost in the bound.

The restriction applies simultaneously to every r for any prime counterexample. For t=34 every nonidentity unit has a power equal to −1, so H must be trivial. Thus at most seven prime factors of 34a+7, with multiplicity, can be different from 1 modulo 34. In the residual class a=252k, the permanent factor 7 leaves at most six such factors in 1224k+1. The universal theorem and both concrete bounds were independently checked. The unresolved step is to exclude simultaneous compressed failures at all dual indices and failure in the first family. The subgroup is allowed to depend on the index and on the factorization of B.

The fresh pinned replay checked 42 modules and 115 axiom reports with one CPU and worker under the hard 4 GiB limit.

## 2026-11-29, infinitely many simultaneous sparse factor constraints

Fix any j and any cutoff. The kernel checked the existence of a prime t = 5r−1 above the cutoff, with t−1 = 2^j b, chosen independently of a. For every hypothetical exceptional prime p = 5a+1, all but at most (t−3)/2 of the prime factors of ta+r must satisfy q^b = 1 modulo t, counting multiplicity. The allowed classes occupy at most a fraction 1/2^j of the t−1 units. Both the cardinality bound and the infinitude of moduli use the pinned Mathlib.

To see the connection with the subgroup criterion, in a field an element whose square is 1 is either 1 or −1. Repeated squaring inside a subgroup missing −1 therefore shows that an element of 2-power order in that subgroup must be the identity. For w in the subgroup, w^b has 2-power order by Fermat's theorem. Thus w^b = 1. The count of roots is bounded by b in the cyclic unit group. Finally CRT gives a reduced class 4 modulo 5 and 1 modulo 2^j, and Dirichlet's theorem supplies arbitrarily large primes t in that class.

The bound on exceptional factors depends on the chosen t. This result imposes genuinely infinitely many constraints on a counterexample. It still allows all factors of a specific dual form to be in the restricted classes, and no contradiction across the forms has been proved.

The fresh pinned replay checked 44 modules and 119 axiom reports with one CPU and worker under the hard 4 GiB limit.

## 2026-11-29, a uniform quantitative bound for the earliest successful offset

For any A > 0 and 2 ≤ H ≤ X, the number of a in [X,2X) with p = 5a+1 prime and no ordered solution using 1 ≤ h ≤ H is O_A(X/(log X (log H)^A)). Thus for every fixed η between 0 and 1, restricting h to exp((log X)^η) leaves only O(X/(log X)^J) exceptions for every J. This controls the position of the first success uniformly in the cutoff.

The proof in [NearMinimum.md](NearMinimum.md) chooses finitely many independent dual moduli depending on A. Each missed short window permits only boundedly many small prime factors in each generating class. Their product D is small, so after conditioning on the CRT data modulo D, the surviving progression omits the corresponding classes at every other sieving prime. The average number of omitted classes can be made arbitrarily large. The local multiplicity bound, distinctness of the marked classes, and a general finite estimate for the large-sieve denominator allowing any fixed number of omitted classes are kernel checked. Montgomery's arithmetic large sieve and Mertens' theorem for fixed progressions are external inputs to the written proof. The resulting asymptotic is not asserted as a Lean theorem. The exact registered step still requires ruling out an unbounded sequence of individual exceptions.

The fresh pinned replay checked 45 modules and 124 axiom reports with one CPU and worker under the hard 4 GiB limit.

## 2026-11-29, a direct large-divisor construction and a conditional lower barrier

In every dual form B = (5r−1)a+r, a divisor q>1 with (5r−1) | q+1 gives the exact successful offset floor(a/q)+1. The complementary divisor e = B/q satisfies (5r−1) | B+e. Writing q+1 = (5r−1)u gives qh = a+ru with 0 < ru < q, proving the floor formula. In particular q may be composite. For prime q different from 5 it suffices that q divides (5r−1)p+1. Both constructions are checked.

The finite summation over the at most M exceptional primes in the uniform first-denominator estimate is now checked too. The kernel proved the bound (1+sum of the local weights)^M by induction on the set of sieving primes, and the modulus bound D ≤ Y^M. The external analytic inputs remain as documented in NearMinimum.md.

A conditional lower barrier goes in the other direction. For every prescribed H, let C = 504((5H+5)!)². Suppose 5Ck+1, 5(C/2)k+1 and all (C/h)k+1, 1 ≤ h ≤ H, are prime for one positive k. Then p = 5Ck+1 belongs to the registered residual progression 1 modulo 1260, passes the original divisor sieve, and every one of the H first offsets fails. In fact (C/h)k+1 is 1 modulo 5h−1. Its factors disappear from the divisor test, leaving divisors of h². No such divisor gives the required residual class. After conjugation a splitting divisor would be smaller than h, forcing 5h−1 < 2h.

The hypothesis that every finite collection of positive-slope forms ck+1 is prime simultaneously for arbitrarily large k would therefore imply that no constant offset bound suffices, even on the registered residual primes. Lean checks this implication with the hypothesis explicit. Dickson's prime-tuples conjecture implies the hypothesis because k=0 modulo each proposed local obstruction prime makes every form 1. The simultaneous primality assertion is open. [Ford, statement of the admissible linear-forms conjecture](https://academic.oup.com/imrn/article/2022/5/3561/5896974)

The exact remaining lemma is eventual existence of at least one successful test in the two families of `exact_two_families` for each registered p=1260k+1 passing the earlier constraints. Neither the unconditional analytic bound nor the conditional lower barrier settles this lemma.

The full pinned replay checked all 48 modules and 132 axiom reports on one CPU and one worker under the 4 GiB hard limit. Upstream #96988 remained open and the proposed child remained absent from the registered tree.

## 2026-11-30, restrictions from the fixed factor at four dual indices

If a=rb, t=5r−1 and W=tb+1, the dual form is B=rW. For every divisor q of W, each r^i q^j with 0≤i,j≤2 divides B². Whenever one of these divisors is −r modulo t, it gives an ordered representation for prime 5a+1. This applies at every r dividing 252 in the residual progression. In particular, a counterexample at p=1260k+1 would have all divisors of 1008k+1, 1134k+1 and 1176k+1 in the identity classes modulo 4, 9 and 14, respectively. All divisors of 1224k+1 must avoid 13, 21, 27, 29 and 33 modulo 34. The conditions cover composite divisors and can be combined with the original half-divisor sieve and the first three denominator tests.

For every sieving prime q>1260 different from p, the nine affine forms (including p itself) exclude distinct residue classes of k when active. Lean checks their cardinality, the corresponding finite CRT upper count, and the exact average local weight 29472/4608=307/48 over the reduced classes modulo 21420. This improves on the mean 47/12 of the earlier sieve using five affine forms. With Montgomery's large sieve and Mertens' theorem in fixed progressions, the same argument as for the earlier five-form sieve gives an upper bound O(N/(log N)^(307/48)) for genuine exceptional k≤N. In the denominator truncation lemma use the cap C=9 and restrict to q≤R with R^36≤floor(√N). The finite CRT bound and the exact mean are formalized. The analytic asymptotic uses the same published inputs as above. The separate variable-window argument already gives stronger qualitative log-power savings with constants depending on the desired saving.

The prime 589681 with k=468 passes the registered sieve, fails at the first three eligible denominators, and satisfies all four new divisor profiles. Its fourth denominator succeeds with ordered denominators 117940, 3661919010 and 8637734560788. The primality proofs, all profiles and the exact identity are in OppositeExample. Thus the combined profiles can survive even when a later representation exists.

The two lists of exact tests also have a joint conditional obstruction. When a=rb and the cofactor W has every prime factor congruent to 1 modulo t, a splitting divisor for (rW)² would induce one for r². The general bound t≤r+1 for that latter divisor test is impossible at t=5r−1. Under the common-constant-one consequence of Dickson's conjecture previously used for offsets, there are arbitrarily large registered primes missing both any fixed initial offset window and any fixed initial dual-index window. Choose a common multiple C of every tested r and use the additional prime forms (5r−1)(C/r)k+1. Lean verifies the joint implication with the prime-tuples hypothesis explicit.

The exact remaining implication still asks for a successful test in at least one unbounded family for all sufficiently large registered primes. The arithmetic and finite sieve lemmas, example and conditional implication passed pinned Lean and Mathlib on one CPU and one worker under the hard 4 GiB limit. All 14 new axiom reports use only the three standard axioms.

A fresh replay from an empty build directory at b8137a46 checked all 52 modules and 146 axiom reports. The subsequent isolated check of OppositeLocalSieve also verifies the bound ν(q)≤9 and period 21420, with the same pinned dependencies and resource limits. Those two declarations are included in the replay script's axiom scan.

## 2026-11-30, divisor tests on translated denominators

If a divisor `q > 1` of `p+j` is coprime to five and satisfies
`5j | q+j+1`, write `q+1 = j(5r−1)`. Then `q | (5r−1)p+1`, so
it divides the dual form `((5r−1)p+1)/5`. Since it is minus one modulo
`5r−1`, the dual criterion constructs a representation with first
denominator `a + floor(a/q) + 1`, where `p=5a+1`.

For a counterexample `p=1260k+1`, the tests at `j=2,3,6` give three
new constraints on all divisors of the following cofactors.

- Divisors of `420k+1 = (p+2)/3` are 1 modulo 10.
- Divisors of `315k+1 = (p+3)/4` lie in {1, 2, 4, 8} modulo 15.
- Divisors of `180k+1 = (p+6)/7` avoid {17, 23, 29} modulo 30.

For instance, the test at `j=2` forbids every divisor of `p+2` in
the class 7 modulo 10. Taking complementary divisors leaves only
1 and 3 modulo 10. Two factors in the class 3 would give a divisor in
class 9, so the factor 3 in `p+2 = 3(420k+1)` accounts for the only
possible prime factor in class 3. The other two profiles also exploit
both the fixed cofactor and complementary divisors.

Pinned Lean checked the four declarations in `ShiftedDualDivisors`
with one CPU, one Lean worker and a hard 4 GiB address-space limit.
All use only the three standard axioms. The remaining implication
is still eventual existence of a successful test in either family
of `exact_two_families` for every surviving registered prime.

The three extra profiles increase the local sieve from nine forms to
twelve. At each sieving prime q > 1260, distinct active forms give
distinct exclusions. The finite CRT estimate holds with the new
factors q−ν(q), where ν has period 21420 and is at most twelve. All
seven new sieve declarations passed the same pinned replay and axiom
audit. Lean also checks the precise count of 36960 exclusions across
the 4608 reduced residue classes of the period, with mean 385/48.
Each of the eight reduced residue classes modulo 30 has 576 reduced
lifts modulo 21420. Summing the three added weights on those fibers
adds 7488 exclusions to the previous count of 29472.

Using the same arithmetic large-sieve and fixed-progression Mertens
inputs as the nine-form bound gives O(N/(log N)^(385/48)) for genuine
exceptional k≤N. For denominator truncation take the new cap C=12 and
R^48≤floor(√N). The finite counts and mean weight were checked in Lean.
The analytic asymptotic follows from the published estimates as in
the existing argument. The remaining unbounded assertion is still
the existence of a hit in at least one family of `exact_two_families`.

## 2026-11-30, translated tests at every fixed scale dividing 252

Factor 5a=mb, where p=5a+1 is prime, m>1 and 5 does not divide m.
For every c dividing m and d dividing b+1, the congruence
5(m−1) | d+c gives an ordered representation. Indeed
q=(m/c)d divides p+(m−1), is coprime to five, and is greater than one.
It satisfies 5(m−1) | q+(m−1)+1, so the existing translated-divisor
criterion applies. The theorem also permits scales depending on p.
For example, the earlier profile example p=589681 admits a solution
at x=117943 by taking scale m=84 and q=17346.

In the residual class p=1260k+1, the thirteen previously unused
scales dividing 252 give thirteen new affine cofactors
(1260/m)k+1. The total finite CRT sieve now has twenty-five forms,
and all active exclusions are distinct at primes q>1260. The weight
has common period 60829483900185000, with no enumeration of that
period needed. For each new scale, the list of forbidden reduced
classes modulo 5(m−1) consists of the negatives of its divisors.
Lean checks each list and computes the sum of their reduced-residue
frequencies as 566539/492000. Its sum with the prior twelve-form
mean is 1504263/164000. To obtain the mean on the common period,
lift the individual counts through reduction on unit groups. The
maps are surjective and have fibers of equal size, so this lifting
preserves each individual frequency.

The same arithmetic large-sieve and fixed-progression Mertens
inputs as before give O(N/(log N)^(1504263/164000)) for genuine
exceptional k≤N. Apply denominator truncation with cap C=25 and
R^100≤floor(√N). The finite CRT count, the period, all individual
reduced-residue profiles and the rational sum are kernel checked.
The analytic asymptotic retains its external inputs. The missing
lemma for exact H1 remains that every sufficiently large residual
prime has a successful test in one of the two unbounded families.

The clean replay of this stage checked 58 modules and 174 axiom
reports on one CPU and one Lean worker under the hard 4 GiB limit.

### Multiplicity restriction at scale six

At m=6 the four forbidden classes modulo 25 are 19, 22, 23 and 24.
Suppose a prime factor of 210k+1 is not one modulo five. Then the
stabilizer of the set of divisor residues modulo 25 is trivial.
The finite orbit test checks that multiplying either the identity
or that prime factor by a power of any nonidentity unit hits one
of the four forbidden classes. The product-set growth theorem
therefore gives at most fifteen prime factors of 210k+1 outside
the identity modulo 25, counted with multiplicity. This supplies
an alternative for any residual counterexample. Either all prime
factors of 210k+1 are one modulo five or at most fifteen are
different from one modulo 25. The pinned one-CPU check under
4 GiB reports only the three standard axioms.

The new restriction still permits infinitely many candidate
factorizations for a single scale. A needed joint step is to
exclude simultaneous avoidance across suitably chosen scales,
allowing the scale to grow with p, or to force a hit in the
other family of `exact_two_families`.
