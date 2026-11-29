# Erdős 385, step R1.H2

The target is `Erdos385.erdos_385.parts.i.R1.H2`. It asks for a prime
`p` with `p ∤ n`, `p² < n`, and `p ≤ minFac(⌊n/p⌋)` for every
sufficiently large `n ≡ 2 (mod 6)` with `n−3` and `n−1` prime.
The merged reduction is in
`reductions/Erdos385.erdos_385.parts.i.R1.lean`.

## Prior work

[Terence Tao's analysis](https://terrytao.wordpress.com/2024/08/19/erdos-problem-385-the-parity-problem-and-siegel-zeroes/)
describes the parity obstruction and gives a sufficient uniform gap bound
for semiprimes with both prime factors in a suitable range. The
[almost-all Lean result](https://github.com/Aafimalek/erdos-385-almost-all)
gives a density estimate for exceptional integers. It cannot exclude
exceptions on the twin-prime progression. The [original problem](https://www.erdosproblems.com/385)
remains open, and the repository's proof of `Erdos430.erdos_430.R1.H2`
only establishes the transfer from a semiprime witness to a composite term.

## Partial results

Write `r = n % p`. A quotient witness is equivalent to a composite
`m=n−r<n` with `0<r<minFac(m)`: in one direction take
`m=p⌊n/p⌋`, whose least prime factor is `p`. In the other take
`p=minFac(m)`. The inequalities `m<n<m+p` fix the quotient, and
`p²≤m` follows because `m` is composite. Thus the witness condition
is equivalent to `n < F(n)`. The standalone Lean file uses the same
definition of `F` as pinned Formal Conjectures, with a local copy so
that it builds under the memory limit with narrow Mathlib imports.

On the twin-prime progression the first possible shifts have
`r≥7` and `r mod 6 ∈ {1,3}`. An even shift produces an even
composite and cannot beat its distance. A shift of residue 5 would
produce a multiple of 3. Shifts 1 and 3 land on primes. Consequently
every witness uses `p≥11`. The particular witness `p=11` works whenever
`n>121`, `n mod 11∈{7,9}` and `⌊n/11⌋` is coprime to 210.
For example, the whole class `n mod 2310=152` is covered.
The equivalent shifted-composite criterion can be phrased
`Nat.Coprime (n-r) (r!)`, so it reduces each candidate's roughness to
a single gcd. Lean proves the equivalence including the range
`7≤r<√n` and the residue restrictions.

A reproducible smallest-factor sieve in `scan.py` found 58,979 twin-prime
inputs up to 10,000,000, of which 35 have no witness. The last of those is
267680. Each of the exceptions is cross-checked by direct search over
composite shifts up to `√n`. The largest least prime witness on the
successful inputs was 569. These finite counts leave open the eventual
statement. The single exception 267680 is separately certified in Lean. The
certificate proves both of the necessary primality facts and excludes
every potential prime witness in the range from 11 through 517.
Lean 4.33.1 with Mathlib at the pinned revision checked all six printed
axiom reports. Each uses only `propext`, `Classical.choice`, and
`Quot.sound`.

## Remaining lemma

Show that for every sufficiently large twin-prime successor
`n ≡ 2 mod 6`, at least one composite `n−r` with
`7≤r<√n` and `r mod 6∈{1,3}` has no prime factor at most `r`.
The prime-quotient and composite-shift formulations are interchangeable,
so proving a local elementary transfer does not settle the missing
uniform existence statement. A fixed bounded collection of primes
cannot be simply assumed to cover the twin-prime progression: all primes
from the collection other than 3 can divide a single even `n ≡ 2 mod 6`
by the Chinese remainder theorem, without a local obstruction to
`n−3` and `n−1` being prime.
