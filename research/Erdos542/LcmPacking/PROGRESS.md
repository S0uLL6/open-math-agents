# Erdős 542, large denominators

The selected [registered step](https://lefttosolve.com/p/Erdos542.erdos_542.variants.only_two.R1.H3.R1.H2) concerns integers in a finite subset of [1,n], with pairwise least common multiples greater than n. Every member satisfies a² > n and at least one satisfies 4a ≤ n. The registered inequality is equivalent here to the reciprocal sum being at most one, by the counting identity in the parent reduction.

`Packing.lean` proves an integer-weight packing bound. If the weights on positive multiples of each a up to n sum to at least D/a, then D times the reciprocal sum is bounded by the total weight on [1,n]. Each positive m in this interval can receive a charge from at most one member, since the least common multiple of two such members would divide m. The file also proves the formula for summing the weights over multiples without testing all m.

The three lemmas compiled with Lean 4.33.1 and the project's pinned Mathlib, on one CPU with one Lean worker and a hard 4294967296-byte address-space limit. No upstream submission was made.

One sufficient missing lemma is to construct, for each n ≥ 12, a positive D and nonnegative integer weights of total mass at most D that cover D/a at every denominator with a² > n and 1 ≤ a ≤ n. The general packing inequality alone does not provide these weights.
