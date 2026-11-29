# Erdős 396 and the common multiplier

## 2026-11-29

The registered step is [the common-multiplier window assertion](https://lefttosolve.com/p/Erdos396.erdos_396.R1.H2.R2.H2.R2.H2.R1.H2.R1.H2.R2.H2). It asks for every length parameter r to find a starting point and a positive d such that each of the following r·d integers m divides d·binom(2m,m).

In `MultiplierRemoval.lean`, `weighted_iff_ordinary` proves that this assertion is equivalent to the existence of arbitrarily long blocks with m dividing its own binom(2m,m) throughout. The stronger forward implication `aligned_ordinary_of_weighted` places the block beyond any specified bound, with its right-hand successor a multiple of any given Q. In that block, every prime under a prescribed cutoff occurs in each point's central binomial coefficient with any requested valuation surplus over its valuation in the point.

The argument chooses the end of the short block just before a multiple of d·Q and enough small prime powers. If p divides both a site and d, it divides that site's positive distance from the multiple, which is at most the length of the short block. Kummer's formula supplies the missing factors there. All other primes cancel from the original divisibility.

Independently of the registered assertion, `arbitrarily_large_local_blocks` in `LocalCarries.lean` constructs windows beyond any requested bound where **every** prime below an arbitrary fixed cutoff supplies any requested valuation surplus simultaneously at all sites. A site a distance s before the multiple has a carry at every prescribed modulus p^j ≥ 2s dividing the multiple.

The two files compiled with pinned Lean 4.33.1 and the pinned Mathlib, using one CPU, one Lean thread, and a hard 4 GiB address-space limit. The four exported results checked in the axiom audit use only propext, Classical.choice, and Quot.sound.

**Outstanding lemma.** Prove that for every L there is a length-L window on which no prime above the chosen cutoff has valuation in m greater than in binom(2m,m), while maintaining the local conditions at the smaller primes. The equivalence and the local construction alone do not prove the registered assertion.
