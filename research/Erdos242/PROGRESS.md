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
