module

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Factorization.Induction
public import Mathlib.Tactic.Choose

/-! A charge at 3 for every seed prime congruent to 3 modulo 4. -/
public section

namespace Erdos1052SeedBudget
open Finset

private theorem prime_two_mod_three : ∀ n : ℕ, n % 3 = 2 →
    ∃ p, p.Prime ∧ p ∣ n ∧ p % 3 = 2 := by
  apply induction_on_primes
  · intro h; omega
  · intro h; omega
  · intro p n hp induction h
    by_cases htwo : p % 3 = 2
    · exact ⟨p, hp, dvd_mul_right p n, htwo⟩
    · rw [Nat.mul_mod] at h
      have hzero : p % 3 ≠ 0 := by
        intro he
        simp [he] at h
      have hone : p % 3 = 1 := by omega
      have hn : n % 3 = 2 := by simpa [hone] using h
      obtain ⟨r, hr, hrn, hrmod⟩ := induction hn
      exact ⟨r, hr, hrn.trans (dvd_mul_left n p), hrmod⟩

/-- A prime 3 mod 8 outside the repeated prime pays for itself, or supplies an odd
prime divisor of its successor that is 2 mod 3. -/
theorem exists_charge {q : ℕ} (hprime : q.Prime) (h3 : q ≠ 3) (h8 : q % 8 = 3) :
    ∃ r, r.Prime ∧ r ≠ 2 ∧ r % 3 = 2 ∧ (r = q ∨ r ∣ q + 1) := by
  by_cases hq : q % 3 = 2
  · exact ⟨q, hprime, by omega, hq, Or.inl rfl⟩
  · have hq0 : q % 3 ≠ 0 := by
      intro he
      exact h3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hprime).mp
        (Nat.dvd_of_mod_eq_zero he)).symm
    let k := (q + 1) / 4
    have hk : k % 3 = 2 := by dsimp [k]; omega
    have hkodd : k % 2 = 1 := by dsimp [k]; omega
    have heq : q + 1 = 4 * k := by dsimp [k]; omega
    obtain ⟨r, hr, hrd, hrmod⟩ := prime_two_mod_three k hk
    have hr2 : r ≠ 2 := by
      rintro rfl
      have := Nat.mod_eq_zero_of_dvd hrd
      omega
    exact ⟨r, hr, hr2, hrmod, Or.inr (heq ▸ hrd.trans (dvd_mul_left k 4))⟩

/-- Different roots have disjoint charges. The two uniqueness hypotheses express
squarefreeness away from 2 and 3 in the unitary divisor-sum identity. -/
theorem charge_count {P T : Finset ℕ} {s : ℕ}
    (roots : ∀ q ∈ T, q ∈ P ∧ q.Prime ∧ q ≠ 3 ∧ q % 8 = 3 ∧ q ∣ s)
    (closed : ∀ r, r.Prime → r ≠ 2 → r ≠ 3 → ∀ q ∈ P, r ∣ q+1 → r ∈ P)
    (uniqueParent : ∀ r, r.Prime → r ≠ 2 → r ≠ 3 → ∀ q ∈ P, ∀ u ∈ P,
      r ∣ q+1 → r ∣ u+1 → q = u)
    (seedFree : ∀ r, r.Prime → r ≠ 2 → r ≠ 3 → r ∣ s → ∀ q ∈ P, ¬ r ∣ q+1) :
    T.card ≤ ∑ r ∈ P, (r+1).factorization 3 := by
  classical
  have existsF (q : ℕ) (hq : q ∈ T) : ∃ r, r ∈ P ∧ r.Prime ∧ r ≠ 2 ∧ r % 3 = 2 ∧
      (r = q ∨ r ∣ q+1) := by
    obtain ⟨hp, hpr, h3, h8, _⟩ := roots q hq
    obtain ⟨r, hr, hr2, hm, hor⟩ := exists_charge hpr h3 h8
    have hr3 : r ≠ 3 := by omega
    exact ⟨r, hor.elim (fun e => e ▸ hp) (closed r hr hr2 hr3 q hp), hr, hr2, hm, hor⟩
  choose! f hfMem hfPrime hfTwo hfMod hfSrc using existsF
  let B := P.filter (fun r => r % 3 = 2)
  have count : T.card ≤ B.card := by
    apply Finset.card_le_card_of_injOn f
    · intro q hq
      exact Finset.mem_filter.mpr ⟨hfMem q hq, hfMod q hq⟩
    · intro q hq u hu eq
      have qP := (roots q hq).1
      have uP := (roots u hu).1
      have qd := (roots q hq).2.2.2.2
      have ud := (roots u hu).2.2.2.2
      have hpr := hfPrime q hq
      have h2 := hfTwo q hq
      have hm := hfMod q hq
      have h3 : f q ≠ 3 := by omega
      have hs := hfSrc u hu
      rw [← eq] at hs
      rcases hfSrc q hq with e | d <;> rcases hs with e' | d'
      · exact e.symm.trans e'
      · exact False.elim (seedFree _ hpr h2 h3 (by rw [e]; exact qd) u uP d')
      · exact False.elim (seedFree _ hpr h2 h3 (by rw [e']; exact ud) q qP d)
      · exact uniqueParent _ hpr h2 h3 q qP u uP d d'
  calc T.card ≤ B.card := count
    _ = ∑ _r ∈ B, 1 := by simp
    _ ≤ ∑ r ∈ B, (r+1).factorization 3 := by
      apply Finset.sum_le_sum
      intro r hr
      have hm := (Finset.mem_filter.mp hr).2
      have hd : 3 ∣ r+1 := by omega
      have hpos := Nat.Prime.factorization_pos_of_dvd Nat.prime_three (Nat.succ_ne_zero r) hd
      exact hpos
    _ ≤ ∑ r ∈ P, (r+1).factorization 3 :=
      Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

end Erdos1052SeedBudget
