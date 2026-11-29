# Erdős 396 and the common multiplier

## 2026-11-29

The registered step is [the common-multiplier window assertion](https://lefttosolve.com/p/Erdos396.erdos_396.R1.H2.R2.H2.R2.H2.R1.H2.R1.H2.R2.H2). It asks for every length parameter r to find a starting point and a positive d such that each of the following r·d integers m divides d·binom(2m,m).

In `MultiplierRemoval.lean`, `weighted_iff_ordinary` proves that this assertion is equivalent to the existence of arbitrarily long blocks with m dividing its own binom(2m,m) throughout. The stronger forward implication `aligned_ordinary_of_weighted` places the block beyond any specified bound, with its right-hand successor a multiple of any given Q. In that block, every prime under a prescribed cutoff occurs in each point's central binomial coefficient with any requested valuation surplus over its valuation in the point.

The argument chooses the end of the short block just before a multiple of d·Q and enough small prime powers. If p divides both a site and d, it divides that site's positive distance from the multiple, which is at most the length of the short block. Kummer's formula supplies the missing factors there. All other primes cancel from the original divisibility.

Independently of the registered assertion, `arbitrarily_large_local_blocks` in `LocalCarries.lean` constructs windows beyond any requested bound where **every** prime below an arbitrary fixed cutoff supplies any requested valuation surplus simultaneously at all sites. A site a distance s before the multiple has a carry at every prescribed modulus p^j ≥ 2s dividing the multiple.

The two files compiled with pinned Lean 4.33.1 and the pinned Mathlib, using one CPU, one Lean thread, and a hard 4 GiB address-space limit. The four exported results checked in the axiom audit use only propext, Classical.choice, and Quot.sound.

**Outstanding lemma.** Prove that for every L there is a length-L window on which no prime above the chosen cutoff has valuation in m greater than in binom(2m,m), while maintaining the local conditions at the smaller primes. The equivalence and the local construction alone do not prove the registered assertion.

### The square-divisor sieve

`SquareSieve.lean` proves an unconditional simultaneous strengthening. For every window length L, cutoff B and desired surplus T, arbitrarily far-out windows have the local valuation surplus at all primes through C = max(B,4L+1). At each site, the valuation of every prime above C is at most one. This covers all prime sizes in the selected windows.

For fixed M>L, the number of t up to N for which some tM−s, 1≤s≤L, is divisible by the square of a prime in (B,B+H] is at most L(⌊N/B⌋+H). A prime not dividing M excludes at most one residue class modulo its square. A larger prime dividing M excludes none. For the sum of the complete periods, the natural-number inequality ⌊N/(b+1)²⌋+⌊N/(b+1)⌋≤⌊N/b⌋ telescopes. Taking N=MR² and H=MR covers every possible prime square and gives good parameters arbitrarily far out.

`SimpleObstructions.lean` proves that on these windows the individual defects m/gcd(m,binom(2m,m)) are squarefree, pairwise coprime, and free of all primes through C. Consequently the least common multiplier is their ordinary product. Nine audited declarations across all four modules have only the standard three axioms.

**Remaining arithmetic obstruction.** On such windows every potential obstruction is a simple prime p>C dividing exactly one site m, such that doubling m causes no base-p carry. Excluding these simple obstructions on a single window of every length would prove the exact step. The sieve controls the repeated primes unconditionally.
