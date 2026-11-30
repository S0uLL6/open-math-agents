# Erdős 470(i), prime-pair step

The [registered step](https://lefttosolve.com/p/Erdos470.erdos_470.parts.i.R1.H2) asks for primes s+u and s+v for each odd t>1, where s=2t²−1 and uv<s²<u(v+1). This step is one of the hypotheses of the reduction proposing an odd weird number.

## Results checked in Lean

* `quotient_iff` (namespace `Erdos470PrimePairs`) reduces the search to one integer 0<u<s. When s+u is prime, u is even and cannot divide the odd square s². The other prime must be s+⌊s²/u⌋.
* `bands_iff` gives an equivalent additive formulation. Write s=u+d, with u,d>0. The two primes are 2s−d and 2s+d+h for a natural h satisfying u h<d²<u(h+1). In the band h=0, primes 2s±d suffice whenever d²+d<s.
* For d=3 and t≥3 these candidates are 4t²−5 and 4t²+1. `fixed_gap_sieve` proves that for every finite set P of primes and every threshold T, some odd t≥max(T,3) makes *both* numbers coprime to every member of P. Let C be the product of the primes in P other than 2 and 5. Take t=(10T+1)·3C⁴. Then t is odd and 3 modulo 5. Every other prime in P divides t, so the candidates are −5 and 1 modulo that prime. The lemma permits arbitrarily large t and does not assert that either candidate is prime.
* `checkGaps_sound` verifies the soundness of a finite list of proposed offsets. No finite range is claimed from the unverified numerical trials.

The two bridge theorems `registered_iff_quotients` and `registered_iff_bands` were checked against the exact H2 declaration copied from the upstream parent Git blob `9eb3ce7cd65661af4d7c6f1f2d50e980b8657a58`. The SHA-256 of the declaration without a trailing newline is `360ca7f3c5d4d51b78fcd91428a6bbd6ca36ef8d57bab61dcebefedb6d6d016c`. The remaining ancestor proof bodies were outside this signature replay. The four files are research modules, with `RegisteredPairs.lean` importing the project's actual parent reduction in a configured checkout. Every theorem above was checked with pinned Lean 4.33.1 and Mathlib, single CPU and Lean worker, hard 4294967296-byte address-space limit. All eight axiom reports contain only `propext`, `Classical.choice`, `Quot.sound`.

## A finite sieve at every center

`UniformSieve.lean` treats every positive integer center s. Fix a finite set P of primes, let M be their product, and put a equal to the product of those primes in P that do not divide 2s. The offset a is positive, odd, and at most M. Both candidates 2s−d and 2s+d avoid every prime in P whenever d=a+2Mj and d≤2s. For a prime in P dividing 2s, the offset is nonzero modulo that prime. Every other prime in P divides the offset, while the center 2s is nonzero modulo that prime.

* `sieve_progression` proves these assertions for the full arithmetic progression.
* `rough_gap_count` gives at least ⌊D/(2M)⌋ distinct positive odd offsets d≤D whenever D²+D<s. The distinct pairs satisfy the geometric inequalities for band h=0 of the exact reduction. `sqrt_rough_gap_count` takes D=⌊√s⌋−1 and proves the same bound for every s>0.
* `every_large_t_survives` supplies a qualifying offset d≤M at **every** registered center s=2t²−1 with t≥max(2,M). The offset can vary with t. In `fixed_gap_sieve` the offset was fixed at three and the parameter t was chosen for each finite sieve.
* `registered_roughness_count` gives a simultaneous quantitative statement. For any prime cutoff B and any requested multiplicity k, let M be the product of all primes at most B. Every t≥max(2,2Mk) has at least k distinct admissible symmetric offsets d≤t for which both candidates have every prime divisor greater than B. The proof also works for even t.

The five theorems in this module passed their kernel and axiom checks with pinned Lean 4.33.1 and Mathlib, one CPU, one Lean worker, and a hard 4294967296-byte address-space limit.

## Inclusion–exclusion on a short interval

Let P consist of 2 and k distinct odd primes. For each p in P let ν(p)=1 when p divides 2s, and ν(p)=2 otherwise. Write N for the number of surviving symmetric offsets up to D, where D²+D<s. The new theorems give the two-sided estimate

```
|N − D · ∏(1−ν(p)/p)| ≤ ∏(1+ν(p)) ≤ 2·3^k.
```

`slice_discrepancy` in `InclusionSieve.lean`, in namespace `Erdos470PrimePairs.Sieve` proves the more general estimate for arbitrary forbidden residue classes and for offsets restricted to one extra congruence modulo m coprime to P. A single congruence class on (0,D] has count within one of D/m. Inserting a prime p subtracts one disjoint fiber for each forbidden residue. The Chinese remainder theorem represents each fiber by one residue modulo mp. The signed recurrence gives the exact product for the main term and multiplies the absolute error bound by 1+ν(p).

`SymmetricSieve.lean` identifies this count with the offsets satisfying the geometric inequalities in the prime-pair step. For the odd primes in ascending order, the j-th one is at least 2j+1, starting at j=1. Thus their combined local density is at least the telescoping product (1/3)(3/5)···((2k−1)/(2k+1))=1/(2k+1). The factor for the prime two is 1/2. Consequently `prime_count_lower_bound` gives

```
N ≥ D/(4k+2) − 2·3^k.
```

`registered_survives_count_cutoff` proves that **every** t>4(2k+1)3^k has a surviving symmetric pair at s=2t²−1 with offset at most t. The bound uses only k. `cutoff_below_primorial` proves that it is below the previous product of the sieving primes for every sieve with at least five odd primes. For example, including all primes through 19 gives a cutoff of 131220 and a prime product of 9699690.

Both modules were rebuilt sequentially using pinned Lean 4.33.1 and Mathlib, one CPU, one Lean worker and a hard 4294967296-byte address-space limit. Eight axiom reports cover the general discrepancy, the exact symmetric residues and their discrepancy, both density estimates, the count estimate, and both cutoff theorems.

## Reverse search and exact upper interval counts

`ReciprocalPairs.lean` proves that if 0<u<s and v=⌊s²/u⌋, then v>s and ⌊s²/v⌋=u. In the opposite direction an integer v>s occurs exactly when ⌊s²/(v+1)⌋<⌊s²/v⌋. Thus the exact step can search larger primes s+v at these jumps and test the unique partner s+⌊s²/v⌋. For s odd the smaller shift must be even when s+u is prime. In every interval (L,H] with L≥s the exact number of distinct larger shifts reached from any positive even u<s equals

```
⌊s²/(2(L+1))⌋ − ⌊s²/(2(H+1))⌋.
```

This count comes from transposing the two endpoint inequalities. The one-to-one correspondence follows from the reverse quotient. The count precedes the two primality tests.

## Witnesses away from both endpoints

`InteriorObstruction.lean` shows that for any B and any size threshold, some odd registered input t above the threshold forces B<u<s−B for **every** possible witness. Choose t congruent to 1 modulo (B+2)! and sufficiently large that B²+B<s. When 0<u≤B, the divisor u+1 makes s+u composite. When 0<d=s−u≤B the geometry uniquely gives v=s+d, and d+2 divides the strictly larger candidate 2s+d. This excludes the two endpoint windows simultaneously.

`TemplateObstruction.lean` rules out a broader search strategy. Any finite collection of integer-polynomial lower shifts uᵢ(t) that are nonnegative on a common half-line yields composite s+uᵢ(t) for **all** entries simultaneously at arbitrarily large odd t. Picking an entry after seeing t cannot avoid these inputs. To see this, fix an odd anchor w>1 in the half-line and choose t congruent to w modulo the product of the finitely many values mᵢ=2w²−1+uᵢ(w). Each mᵢ is greater than one and divides the corresponding candidate. Increasing t makes all candidates exceed their respective divisors. `no_finite_shift_templates` requires only that each shift preserve its anchor residue modulo mᵢ. `no_finite_polynomial_shifts` verifies this for differences of finite natural-coefficient polynomials whose values are nonnegative on the half-line.

## Division by the half-shift

`DivisorPairs.lean` gives a second exact characterization. Set F=t²(t²−1), so s²=4F+1. A pair exists exactly when some a>0 with 2a<s satisfies

```
s+2a and s+2⌊F/a⌋ are both prime,
2(F mod a)<a.
```

The residual s²−uv is 4(F mod a)+1. For instance the factorization F=[t(t−1)][t(t+1)] yields u=2t(t−1) and v=2t(t+1) with residual one. These shifts give a pair whenever 4t²−2t−1 and 4t²+2t−1 are prime. Their sum is 4s+2, giving a candidate in band two. A separate obstruction applies in every band. Writing d=s−u, the number d+2 cannot be a square m² for a witness, because the lower candidate would factor as (2t−m)(2t+m) with both factors greater than one.

All four new modules were rebuilt in sequence with pinned Lean 4.33.1 and Mathlib on one CPU, one Lean worker, and the hard 4294967296-byte address-space limit. The fourteen research lemmas and the two new registered equivalences `registered_iff_reverse_jumps` and `registered_iff_half_remainders` have only the standard axiom dependencies. The registered signature replay used the same upstream H2 declaration recorded above and also checked the two earlier equivalences.

## Reciprocal quotients on interior arithmetic progressions

There are long intervals of consecutive lower half-shifts a on which the half-remainder condition holds and b=⌊F/a⌋ is exactly affine. In `TangentBlocks.lean` take k≥2 and b=k(s−ka). For 2ka≤s the line has the exact identity

```
s²−4ab=(s−2ka)².
```

Consequently b is the required quotient and 2(F mod a)<a exactly when (s−2ka)²<2a. For A=⌊s/(2k)⌋ and B=k(s−kA), all J+1 half-shifts a=A−j, 0≤j≤J, are admissible with b=B+k²j whenever 2k(2k²(J+1)²+J+1)≤s. The lower-sided windows for different k are disjoint in a. On each window, a prime representation

```
k²P+Q=(k+1)²s,    s+2(A−J) ≤ P ≤ s+2A
```

supplies a witness to the pair criterion. When a divisor r>1 divides both s and k, every upper candidate exceeding r is composite.

`progression_curvature` proves a limitation applying to any affine progression, including slopes that are not squares. Suppose the quotients at a−h,a,a+h decrease by ch at each step and the endpoint remainders satisfy the half-remainder test. Then 2ch²<a. The sum of the endpoint remainders equals twice the middle remainder plus 2ch². With c=k² and 2ka≤s this implies 4k³h²<s, which matches the square-root order in s and the k dependence of the construction.

In particular `registered_slope_four` gives at least ⌊t/5⌋ consecutive geometrically admissible shifts at every odd t≥5. The actual prime candidates throughout that interior window are

```
P=3t²−2−2j,    Q=6t²−1+8j,    4P+Q=9s,    0≤j, 5(j+1)≤t.
```

`registered_of_slope_four_primes` turns simultaneous primality at any such j into a witness. The window alone can miss witnesses. At t=9 its only upper entry is 485, whereas the symmetric pair 313 and 331 satisfies the registered inequalities. Lean checked this example as `nine_separates_fourth_window`.

## Joint local sieve in the interior window

For every odd sieving prime p, the two affine candidates forbid exactly one residue of j if p divides 9s and two otherwise. In particular the two exclusions at three coincide for **every** center. Let P be a set of n odd primes including three. For 5(J+1)≤t, the number of surviving offsets among 1,…,J obeys

```
N ≥ 2J/(2n+1) − 2·3^(n−1).
```

`FourthSieve.lean` proves the local class count, the discrepancy bound for the exact product density, and the resulting uniform existence statement. At every odd t≥5((2n+1)3^(n−1)+2) a geometrically admissible pair in this interior block survives all primes in P together with two. Taking all primes up to 19 gives t≥54685, improving the earlier single symmetric-window guarantee t>131220. The two primality tests in the weighted representation remain necessary.

Twenty new theorem statements were checked on pinned Lean 4.33.1 and Mathlib, using one CPU, one Lean worker and a hard 4294967296-byte address-space limit. The earlier density argument was generalized to reuse it with the new forbidden residues, and the former symmetric density and cutoff statements were checked again.

## Remaining lemma

For every odd t>1 one needs a prime pair in at least one part of the exact half-remainder search. One sufficient route for the large inputs is a weighted prime representation k²P+Q=(k+1)²s placing P in one of the interior intervals above. For k=2 this asks for simultaneous primes of the two displayed affine forms for some j depending on t. The interval length, curvature estimate and local density are all established. Composite candidates with larger factors still survive the current sieve. The exact universal H2 remains open in this branch.

## Kernel certificate for all odd centers through 8193

`Finite/FiniteRange.lean` proves `finite_odd_range`. For every odd integer 3 ≤ t ≤ 8193, the center s=2t²−1 admits two primes with both strict quotient inequalities in the registered step. There are 4096 centers. For each center the certificate supplies an odd offset d, sets u=s−d and v=⌊s²/u⌋, and checks primality of s+u and s+v and the exact inequalities.

The search that chooses the offsets and the Lucas witnesses is independent of the proof. `Finite/generate.py` regenerated the eight stored blocks and their aggregate byte for byte. Lean checks every chosen prime by the Lucas criterion, with recursively proved prime factors of p−1, binary modular exponentiation, and kernel reduction of the certificate. The earlier direct decision of trial division in a 32-row block exceeded the memory cap. The Lucas checker adapts the fork's Erdős 414 checker, and synchronous elaboration lets each 512-row block fit the cap.

`Finite/RegisteredFinite.lean` proves `registered_iff_after_finite_range`. The remaining exact statement is the prime-pair assertion for every odd t>8193. The finite sieve above supplies pairs free of primes through 19 for sufficiently large t. Establishing simultaneous primality at at least one admissible offset for each remaining center is open.

Replay with `python research/Erdos470/OddAbundance/Finite/verify.py /path/to/pinned/formal-conjectures /path/to/build`, with the pinned Lean executable on PATH. The clean replay checked the two foundational modules, the Lucas checker, all eight certificate blocks, and the aggregate on one CPU, one worker, with the 4 GiB hard address-space limit. A separate replay checked the exact registered equivalence using the original H2 signature extracted from Git blob `9eb3ce7cd65661af4d7c6f1f2d50e980b8657a58` and verified by its pinned SHA-256. The axiom outputs are contained in the three standard axioms. The full project checker still requires a proof of the infinite remaining range.

## Growing roughness cutoff and finite prime-pair extension

`LogarithmicSieve.lean` proves `logarithmic_rough_pair`. For every odd t≥8^5 set B=⌊log₈ t⌋−2. There is a geometrically admissible half-remainder pair whose product has no prime divisor at most B and has at most ⌊log_(B+1)(21t⁴)⌋ prime factors counted with multiplicity. To obtain it, sieve every prime through B in the interior slope-four window. The count bound applies because 5((2B+1)3^B+2)≤8^(B+2)≤t. The two affine entries in that window are bounded by 3t² and 7t². The lower bound on each prime factor gives the logarithmic bound via the product of the prime-factor list. This certifies increasing roughness in both entries. The step that forces each entry to have exactly one prime factor remains open.

Replay this result from scratch with the same verifier and `--sieve-only`. The clean replay of all eleven modules checked the three standard axioms using pinned Lean, one CPU, one worker and a hard 4 GiB cap.

The prime certificate now covers all 8192 odd centers through t=16385. Eight new 512-row blocks passed sequentially under the same limits, followed by the aggregate and the exact H2 signature replay. The final equivalence now restricts the registered assertion to odd t>16385. The old eight input blocks reproduced exactly and their previously checked kernels were reused.

The next sixteen blocks extend the certified prefix to every odd 3≤t≤32767 (16383 centers). Lean checked those blocks, the combined finite range and the exact remaining H2 signature while importing the previous sixteen byte-identical checked blocks. The final block contains 511 rows. The registered equivalence now restricts the prime-pair claim to odd t>32767. At every such t the growing roughness theorem applies. The two statements together cover all positive registered inputs with either a prime-pair certificate or the specified rough admissible pair. The remaining requirement for the latter inputs is to force simultaneous primality.

## Larger prime cutoff and many admissible pairs

The sieve can spend its logarithmic budget on the number of sieving
primes rather than on the numerical cutoff. For odd t≥32768 write
b=⌊log₈ t⌋−2. If B≥3 and π(B)≤b, Lean proves the existence of a
half-remainder pair free of prime divisors through B, with combined
prime-factor multiplicity at most ⌊log_(B+1)(21t⁴)⌋.
The full slope-four window contains at least t/(4(2b+1)) surviving
offsets. Each is a geometrically admissible pair, and the affine
lower entries are distinct.

Using Chebyshev's upper estimate, the budget condition holds for
B=⌊b⌊log₂ b⌋/4⌋ for every sufficiently large t. This makes the
cutoff grow as log t times log log t while preserving the stated
lower bound on the number of offsets. The argument certifies
roughness and the strict quotient geometry for all these pairs.
The missing assertion for the exact H2 remains simultaneous
primality in at least one admissible pair for every odd t>32767.

The clean pinned sieve replay passed all 12 modules under one CPU,
one Lean worker and a hard 4 GiB address-space limit. All five
audited declarations in the two affected modules use only
propext, Classical.choice and Quot.sound.

## Prime-pair certificates through 36865

The finite range now contains all 18432 odd centers from 3 through
36865. Parameterizing the Lucas checker by the binary exponentiation
fuel makes the prime certificates above 2^32 kernel-checkable while
preserving the meaning of the earlier certificates. The generator
reproduces all 36 input blocks and their aggregate byte for byte.

The incremental replay checked the generalized Lucas theorem, the
five changed or new blocks, the aggregate, and the unchanged exact
H2 signature with its new cutoff. It reused the byte-identical
previous input blocks and used pinned Lean and Mathlib with one CPU
and one worker under a hard 4 GiB cap. The exact residual statement
requires simultaneous primality for every odd t>36865.

The next four regenerated blocks extend the certificate through
40961, covering 20480 odd centers in total. The pinned incremental
replay checked all four blocks, the aggregate, and the exact
registered H2 equivalence after importing the byte-identical earlier
checked prefix. It used one CPU, one Lean worker and a hard 4 GiB
cap. The finite certificate now leaves precisely the odd centers
t>40961 open.

## Prime-pair certificates through 49153 and rounded tangent choices

Eight more 512-row blocks extend the finite proof to every odd
3≤t≤49153, a total of 24576 centers. The generator reproduced the
eight blocks and the aggregate byte for byte. The pinned replay
checked the new blocks, the aggregate and the exact registered H2
equivalence using the earlier byte-identical checked prefix. The
residual assertion is simultaneous primality at some admissible
offset for every odd t>49153.

The polynomial template obstruction also applies to rounded choices
with fixed positive denominators. In `no_finite_rounded_shifts`, the
anchor modulus for each template is multiplied by that template's
denominator. Reducing modulo this product and then dividing preserves
the residue of the quotient modulo the original anchor modulus. The
lower candidate therefore has a proper divisor at arbitrarily large
odd centers, simultaneously for the whole finite menu.
`no_finite_tangent_choices` applies this to the lower entries
2t²−1+2(⌊(2t²−1)/(2k)⌋−j) from any finite menu of fixed pairs (k,j).
The remaining tangent-window route needs offsets that can grow with
the input or some other proof of prime-pair existence.

The finite replay and the complete 13-module sieve replay both used
the pinned versions, one CPU, one Lean worker and a hard 4 GiB
address-space limit. The finite equivalence and the new template
theorems use only the three standard axioms.

## Prime-pair certificates through 57345 and a second tangent window

Eight more blocks extend the exact certificate to every odd
3≤t≤57345, a total of 28672 odd centers. The new blocks and aggregate
regenerated byte for byte. The incremental replay checked the eight
blocks, the finite theorem and the exact registered H2 equivalence.

The tangent sieve now applies to an arbitrary slope k². For an odd
prime p and affine entries E−2j, Y+2k²j, the exact forbidden residue
count is p when p divides both k and Y. Outside that case it is one
when p divides k or k²E+Y, and two otherwise. On the tangent block
the weighted target is (k+1)²s. If k is coprime to s, then every
designated odd prime forbids at most two residues. The CRT count
gives a surviving candidate whenever the full tangent block fits
and J>(2|P|+1)3^|P| for the chosen prime set P.

Since 3 never divides 2t²−1, the slope-nine block gives a second
uniformly siftable interval when t≥8(J+1). It is disjoint from the
slope-four block by the earlier tangent-window uniqueness theorem.
At t=21, Lean checks the slope-nine pair 1171 and 3557 and the failure
of every upper entry in the guaranteed slope-four window.

Pinned Lean checked both replays on one CPU and one worker under a
hard 4 GiB limit. The new exact counts, the witness theorem and the
example depend only on the three standard axioms. The remaining
exact assertion is simultaneous primality at some admissible
offset for every odd t>57345.
