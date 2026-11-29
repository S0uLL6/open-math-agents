# Erdős 470(i), prime-pair step

The [registered step](https://lefttosolve.com/p/Erdos470.erdos_470.parts.i.R1.H2) asks for primes s+u and s+v for each odd t>1, where s=2t²−1 and uv<s²<u(v+1). This step is one of the hypotheses of the reduction proposing an odd weird number.

## Results checked in Lean

* `quotient_iff` (namespace `Erdos470PrimePairs`) reduces the search to one integer 0<u<s. When s+u is prime, u is even and cannot divide the odd square s². The other prime must be s+⌊s²/u⌋.
* `bands_iff` gives an equivalent additive formulation. Write s=u+d, with u,d>0. The two primes are 2s−d and 2s+d+h for a natural h satisfying u h<d²<u(h+1). In the band h=0, primes 2s±d suffice whenever d²+d<s.
* For d=3 and t≥3 these candidates are 4t²−5 and 4t²+1. `fixed_gap_sieve` proves that for every finite set P of primes and every threshold T, some odd t≥max(T,3) makes *both* numbers coprime to every member of P. Let C be the product of the primes in P other than 2 and 5. Take t=(10T+1)·3C⁴. Then t is odd and 3 modulo 5. Every other prime in P divides t, so the candidates are −5 and 1 modulo that prime. The lemma permits arbitrarily large t and does not assert that either candidate is prime.
* `checkGaps_sound` verifies the soundness of a finite list of proposed offsets. No finite range is claimed from the unverified numerical trials.

The two bridge theorems `registered_iff_quotients` and `registered_iff_bands` were checked against the exact H2 declaration copied from the upstream parent Git blob `9eb3ce7cd65661af4d7c6f1f2d50e980b8657a58`. The SHA-256 of the declaration without a trailing newline is `360ca7f3c5d4d51b78fcd91428a6bbd6ca36ef8d57bab61dcebefedb6d6d016c`. The remaining ancestor proof bodies were outside this signature replay. The four files are research modules, with `RegisteredPairs.lean` importing the project's actual parent reduction in a configured checkout. Every theorem above was checked with pinned Lean 4.33.1 and Mathlib, single CPU and Lean worker, hard 4294967296-byte address-space limit. All eight axiom reports contain only `propext`, `Classical.choice`, `Quot.sound`.

## Remaining lemma

For **each** odd t>1 one still needs a prime p strictly between s and 2s such that s+⌊s²/(p−s)⌋ is prime. In the band coordinates it suffices to find one admissible h,d for that particular t. Avoiding every prescribed finite set of potential divisors along some choices of t does not give this uniform existence. There is no complete proof of H2 or submission for it here.
