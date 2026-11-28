# Erdős 1052, the exponent-19 branch

Desk target `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H3`. The full target is open. This branch records work in progress by S0uLL6 using Codex.

## Working equation

Write `a = v₂(n)`. Removing 3 and the ten forced simple primes from the support of a putative unitary perfect number gives a residual set `Q` of distinct primes greater than 3. Its balance is

\[
2^{22}(2^a+1)\prod_{q\in Q}(q+1)=2^a3^{14}\prod_{q\in Q}q.
\]

In particular the seed `s = 2^a+1` and all successors together contain exactly 14 factors of 3. Each prime in `Q` is supplied exactly once, either by the seed or by one successor. The cancellation and valuation identities are due to earlier project work. [Source and code](https://github.com/sturdy4days/open-math-agents/blob/f8bf0a017118c154ed92a70098ad57cf6bcb885d/research/Erdos1052/SmoothLeaves/SmoothLeaves.md)

## A charge for primes in the seed

`SeedCharge.lean` proves `exists_charge` and `charge_count`. For each seed prime `q ≠ 3` with `q ≡ 3 (mod 8)`, choose `r=q` if `q ≡ 2 (mod 3)`. Otherwise `q ≡ 1 (mod 3)`, and the odd number `(q+1)/4` is 2 modulo 3. One of its prime factors `r` is 2 modulo 3. In either case `3 ∣ r+1`. The two source-uniqueness conditions in the balance make these choices injective. The Lean lemma is stated with the closure and uniqueness hypotheses written out.

## Checked consequence of the residual balance

For odd `a`, every prime divisor of `s` is 1 or 3 modulo 8, because −2 is a square modulo the prime. Count with multiplicity the prime factors of `s` that are 3 modulo 4. Copies of 3 consume their own share of the seed budget. Each other such prime occurs once and consumes a distinct unit through `charge_count`. This gives at most 14 in total.

Let `D` be any squarefree divisor of odd `a`. The `2^{ω(D)}` positive integers `Φ_{2d}(2)` for `d ∣ D` multiply to `2^D+1`, a divisor of `s`. Every one is 3 modulo 4. Start at `Φ₂(2)=3`. On adjoining an odd prime `p` coprime to `2d`, use `Φ_{2dp}(2) Φ_{2d}(2)=Φ_{2d}(2^p)`. The right side is 1 modulo 4 since the constant term is 1. Thus the new factor is also 3 modulo 4. Each factor contributes at least one prime factor 3 modulo 4, so `2^{ω(a)} ≤ 14` and `ω(a) ≤ 3`. `Erdos1052SeedBudget.at_most_three` now proves this entire implication in Lean from the displayed residual equation, oddness of `a`, and the residual prime conditions. `weight_lower` proves `2^ω(a) ≤ seedWeight (2^a+1)` for every odd natural `a` independently of unitary perfectness. `weight_upper` proves the matching upper bound of 14 for the residual model.

The three-prime bound leaves unbounded primes and prime powers in the odd branch. For example, the next missing lemma already includes the following narrower problem. For odd prime `p` and `k ≥ 1`, prove that a common constant bounds `p^k` whenever `a = p^k` occurs in the residual balance under the three registered sieves. No such bound was derived. The original step also permits even `a`. No proof of H3 is claimed.

## Verification

Use the pinned Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. `SeedCharge.lean` compiled with one Lean worker and one CPU, `-M4096` and Linux `RLIMIT_AS=4294967296`. The combined run checked `at_most_three` with exactly `propext`, `Classical.choice`, and `Quot.sound`, using 1,549,648 KiB peak RSS. `OddBoundFromBalance.lean` is the entry point. Its four imports and the entry point were verified together in a single Lean process. The official target imports the reduction at formal-conjectures commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`.

Replay the constrained check from a prepared checkout with `python verify.py /path/to/formal-conjectures`.
