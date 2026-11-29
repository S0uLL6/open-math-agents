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

## Remaining lemma

For each odd t>1, with s=2t²−1, prove that some prime p strictly between s and 2s also makes s+⌊s²/(p−s)⌋ prime. A sufficient conclusion in the symmetric band is that both 2s−d and 2s+d are prime for some 0<d with d²+d<s. The new sieve estimates permit composite survivors with larger prime factors. Using trial division to certify both candidates would require testing primes through the square root of the larger candidate. The present count does not reach that cutoff.
