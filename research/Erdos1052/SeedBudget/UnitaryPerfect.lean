import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
import SeedBudget.OddBoundFromBalance

/-!
Apply the odd-exponent bound to the standard definition of a unitary perfect number.
The forced-prime chain and the residual cancellation are from the project work of
sturdy4days (commit f8bf0a017118c154ed92a70098ad57cf6bcb885d). The singleton balance
and its prime-closure lemmas are from adammcarter's registered ancestor reduction.
-/

namespace Erdos1052SeedBudget

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one)

private def forcedPrimes : Finset ℕ := {5, 7, 11, 13, 23, 31, 131, 389, 2851, 101917}

set_option maxRecDepth 10000 in
private theorem forced_subset {a : ℕ} {P : Finset ℕ} (prime : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (eqn : (2^a+1)*(1+3^19)*(∏ p ∈ P, (p+1)) = 2^(a+1)*3^19*(∏ p ∈ P, p)) :
    forcedPrimes ⊆ P := by
  have only : ∀ c : ℕ, c.Prime → c ∣ 3^19 → c ∈ ({3} : Finset ℕ) := fun c hc hd =>
    mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_three).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨down, _, _, _, _, _, seed, _⟩ := facts prime only eqn
  have m2851 := seed 2851 (by norm_num) (by decide) (by decide) (by decide)
  have m101917 := seed 101917 (by norm_num) (by decide) (by decide) (by decide)
  have m23 := down 23 (by norm_num) (by decide) (by decide) 2851 m2851 (by decide)
  have m31 := down 31 (by norm_num) (by decide) (by decide) 2851 m2851 (by decide)
  have m131 := down 131 (by norm_num) (by decide) (by decide) 101917 m101917 (by decide)
  have m389 := down 389 (by norm_num) (by decide) (by decide) 101917 m101917 (by decide)
  have m11 := down 11 (by norm_num) (by decide) (by decide) 131 m131 (by decide)
  have m5 := down 5 (by norm_num) (by decide) (by decide) 389 m389 (by decide)
  have m13 := down 13 (by norm_num) (by decide) (by decide) 389 m389 (by decide)
  have m7 := down 7 (by norm_num) (by decide) (by decide) 13 m13 (by decide)
  intro p hp
  simp only [forcedPrimes, mem_insert, mem_singleton] at hp
  rcases hp with h|h|h|h|h|h|h|h|h|h <;> subst p <;> assumption

private theorem cancel_forced {a : ℕ} {P : Finset ℕ} (sub : forcedPrimes ⊆ P)
    (eqn : (2^a+1)*(1+3^19)*(∏ p ∈ P, (p+1)) = 2^(a+1)*3^19*(∏ p ∈ P, p)) :
    2^22*(2^a+1)*(∏ p ∈ P \ forcedPrimes, (p+1)) =
      2^a*3^14*(∏ p ∈ P \ forcedPrimes, p) := by
  have left : (∏ p ∈ P \ forcedPrimes, (p+1)) * (∏ p ∈ forcedPrimes, (p+1)) =
      ∏ p ∈ P, (p+1) := prod_sdiff sub
  have right : (∏ p ∈ P \ forcedPrimes, p) * (∏ p ∈ forcedPrimes, p) =
      ∏ p ∈ P, p := prod_sdiff sub
  have succs : (∏ p ∈ forcedPrimes, (p+1)) = 92672459919914434560 := by decide
  have primes : (∏ p ∈ forcedPrimes, p) = 52839458385951682445 := by decide
  rw [← left, ← right, succs, primes, pow_succ 2 a] at eqn
  norm_num at eqn ⊢
  nlinarith only [eqn]

/-- Simple odd prime support left after cancellation of the ten forced primes. -/
def residualSupport (n : ℕ) : Finset ℕ :=
  ((n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ))) \ forcedPrimes

theorem residual_prime_factor {n q : ℕ} (hq : q ∈ residualSupport n) : q ∈ n.primeFactors :=
  (mem_erase.mp (mem_filter.mp (mem_sdiff.mp hq).1).1).2

theorem primeFactors_card_from_residual (n : ℕ) : n.primeFactors.card ≤ (residualSupport n).card+12 := by
  let X := insert 2 (insert 3 forcedPrimes)
  have sub : n.primeFactors ⊆ residualSupport n ∪ X := by
    intro q h
    by_cases hx : q ∈ X
    · exact mem_union_right _ hx
    · simp only [X,mem_insert,not_or] at hx
      exact mem_union_left _ (mem_sdiff.mpr ⟨mem_filter.mpr
        ⟨mem_erase.mpr ⟨hx.1,h⟩,by simpa only [mem_singleton] using hx.2.1⟩,hx.2.2⟩)
  have count : X.card=12 := by decide
  exact (card_le_card sub).trans (count ▸ card_union_le (residualSupport n) X)

/-- Specialization of the earlier forced-prime identity with its excluded support recorded. -/
theorem registered_support_balance {n : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (repeatOdd : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3)
    (exponent : n.factorization 3 = 19) :
    let Q := residualSupport n
    (∀ q ∈ Q, q.Prime) ∧
      (∀ q ∈ Q, q ∉ ({2,3,5,7,11,13,23,31} : Finset ℕ)) ∧
      2^22*(2^(padicValNat 2 n)+1)*(∏ q ∈ Q, (q+1)) =
        2^(padicValNat 2 n)*3^14*(∏ q ∈ Q, q) := by
  have nz : n ≠ 0 := perfect.2.ne'
  have single : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr h2 h3
    have hp := Nat.prime_of_mem_primeFactors hr
    have pos := hp.factorization_pos_of_dvd nz (Nat.dvd_of_mem_primeFactors hr)
    have lt : ¬2 ≤ n.factorization r := fun h => h3 ((repeatOdd r).mp
      ⟨hp, h2, (hp.pow_dvd_iff_le_factorization nz).mpr h⟩)
    omega
  have h3 : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_three, Nat.dvd_of_factorization_pos (by omega), nz⟩
  obtain ⟨pr, balance⟩ := kernel_balance_one perfect h3 (by decide) single
  rw [exponent] at balance
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ))
  let Q := P \ forcedPrimes
  have prime : ∀ q ∈ Q, q.Prime := fun q hq => (pr q (mem_sdiff.mp hq).1).1
  refine ⟨prime,?_,?_⟩
  · intro q hq
    obtain ⟨hp,hf⟩ := mem_sdiff.mp hq
    have hn2 := ne_of_mem_erase (mem_filter.mp hp).1
    have hn3 := (mem_filter.mp hp).2
    simp only [forcedPrimes, mem_insert, mem_singleton] at hf hn3 ⊢
    tauto
  · rw [← Nat.factorization_def n Nat.prime_two]
    exact cancel_forced (forced_subset pr balance) balance

/-- Specialization of the earlier forced-prime identity with its excluded support recorded. -/
theorem registered_balance {n : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (repeatOdd : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3)
    (exponent : n.factorization 3 = 19) :
    ∃ Q : Finset ℕ, (∀ q ∈ Q, q.Prime) ∧
      (∀ q ∈ Q, q ∉ ({2,3,5,7,11,13,23,31} : Finset ℕ)) ∧
      2^22*(2^(padicValNat 2 n)+1)*(∏ q ∈ Q, (q+1)) =
        2^(padicValNat 2 n)*3^14*(∏ q ∈ Q, q) := by
  exact ⟨residualSupport n, registered_support_balance perfect repeatOdd exponent⟩

/-- An odd 2-adic exponent of a unitary perfect number whose sole repeated odd
prime is 3 at exponent 19 has at most three distinct prime divisors. -/
theorem unitaryPerfect_odd_at_most_three {n : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (repeatOdd : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3)
    (exponent : n.factorization 3 = 19) (odd : Odd (padicValNat 2 n)) :
    (padicValNat 2 n).primeFactors.card ≤ 3 := by
  obtain ⟨Q,pr,absent,balance⟩ := registered_balance perfect repeatOdd exponent
  exact at_most_three odd pr (fun h => absent 3 h (by decide)) balance


end Erdos1052SeedBudget
