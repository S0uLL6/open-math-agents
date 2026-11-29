# Erdős 414 — disjoint orbits of n + τ(n)

The desk assigned `Erdos414.erdos_414.R1.H2`. The required assertion is that the orbit of every integer greater than 200 meets the orbit of 1.

## Logarithmically many disjoint orbits

Let S be any collection of integers from 1 to N whose forward orbits are pairwise disjoint. For X>N, their increasing orbits cross each of the X−N cuts between m and m+1 for N≤m<X. At a fixed cut the crossing sources from the different orbits are distinct. An integer x can be the source of exactly τ(x) cuts in total. Counting the incidences first by cuts and then by sources gives

```
(X−N) |S| ≤ sum_{1≤x≤X} τ(x) = sum_{1≤d≤X} floor(X/d).
```

In each block 2^k≤d<2^(k+1) the last sum contributes at most X. Taking X=2N gives |S|≤2(⌊log₂(2N)⌋+1) for every positive N. The bound applies uniformly at all N.

The exact missing conclusion is that for each n>200 there are i,j with h^[i] n = h^[j] 1. An infinite pair of disjoint orbits is consistent with the logarithmic upper bound, which therefore does not yet establish this conclusion.

## Verification

`OrbitWidth.lean` imports the divisor, iterate, and finite-sum modules directly. Its step is definitionally the same expression as `Erdos414.h` from the registered formal-conjectures source. The kernel accepted `width_at_cut`, `summed_width`, and `logarithmic_width` with only `propext`, `Classical.choice`, and `Quot.sound`. Lean v4.33.1, Mathlib 0df444a360eaa60ab8c11dca51a86af692955474, formal-conjectures 9097e2f90e66d2f6244209cb1c07f7120d17ec53. One worker, one CPU, hard process address-space limit 4 GiB.

Mian and Siddique already give a kernel-checked cut-window certificate for starts below 10^8. The logarithmic packing argument above averages over all cuts in an interval and requires no numerical ledger. [Mian–Siddique, arXiv:2609.22298](https://arxiv.org/abs/2609.22298)
