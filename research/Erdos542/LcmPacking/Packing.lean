module

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

public section
open Finset
namespace Erdos542Packing

/-- The total weight on positive multiples of a up to n. -/
@[expose] def multiplesWeight (n a : ℕ) (w : ℕ → ℕ) : ℕ :=
  ∑ m ∈ Icc 1 n, if a ∣ m then w m else 0

theorem multiplesWeight_eq (n a : ℕ) (ha : 0 < a) (w : ℕ → ℕ) :
    multiplesWeight n a w = ∑ k ∈ Icc 1 (n / a), w (k * a) := by
  classical
  have he : (Icc 1 n).filter (a ∣ ·) = (Icc 1 (n / a)).image (· * a) := by
    ext m
    simp only [mem_filter, mem_Icc, mem_image]
    constructor
    · rintro ⟨⟨hm, hmn⟩, k, rfl⟩
      refine ⟨k, ⟨?_, (Nat.le_div_iff_mul_le ha).mpr (by simpa [Nat.mul_comm] using hmn)⟩,
        Nat.mul_comm ..⟩
      by_contra! hk
      have : k = 0 := by omega
      simp [this] at hm
    · rintro ⟨k, ⟨hk, hkn⟩, rfl⟩
      exact ⟨⟨Nat.mul_pos hk ha, (Nat.le_div_iff_mul_le ha).mp hkn⟩, dvd_mul_left a k⟩
  rw [multiplesWeight, ← sum_filter, he, sum_image]
  intro x _ y _ h
  exact Nat.eq_of_mul_eq_mul_right ha h

theorem disjoint_weights (n : ℕ) (A : Finset ℕ) (w : ℕ → ℕ)
    (sep : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → n < a.lcm b) :
    ∑ a ∈ A, multiplesWeight n a w ≤ ∑ m ∈ Icc 1 n, w m := by
  unfold multiplesWeight
  rw [sum_comm]
  refine sum_le_sum fun m hm => ?_
  by_cases hx : ∃ a ∈ A, a ∣ m
  · obtain ⟨a, ha, hd⟩ := hx
    rw [sum_eq_single_of_mem a ha]
    · simp [hd]
    · intro b hb hba
      apply if_neg
      intro hbd
      have hsmall := Nat.le_of_dvd (mem_Icc.mp hm).1 (Nat.lcm_dvd hbd hd)
      exact (not_lt_of_ge (hsmall.trans (mem_Icc.mp hm).2)) (sep b hb a ha hba)
  · have hzero : ∀ a ∈ A, ¬ a ∣ m := by simpa using hx
    have hz : (∑ a ∈ A, if a ∣ m then w m else 0) = 0 := by
      apply sum_eq_zero
      intro a ha
      simp [hzero a ha]
    rw [hz]
    exact Nat.zero_le _

/-- Any nonnegative integer weights covering D/a at each possible denominator give
a rational upper bound on the reciprocal sum of every pairwise lcm-separated set. -/
theorem reciprocal_packing (n D : ℕ) (A : Finset ℕ) (w : ℕ → ℕ)
    (pos : ∀ a ∈ A, 0 < a)
    (sep : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → n < a.lcm b)
    (cover : ∀ a ∈ A, D ≤ a * multiplesWeight n a w) :
    (D : ℚ) * (∑ a ∈ A, (1 : ℚ) / a) ≤ (∑ m ∈ Icc 1 n, w m : ℕ) := by
  rw [mul_sum]
  calc
    ∑ a ∈ A, (D : ℚ) * (1 / a) ≤ ∑ a ∈ A, (multiplesWeight n a w : ℚ) := by
      apply sum_le_sum
      intro a ha
      rw [mul_one_div, div_le_iff₀ (by exact_mod_cast pos a ha : (0 : ℚ) < a)]
      exact_mod_cast (show D ≤ multiplesWeight n a w * a by simpa [Nat.mul_comm] using cover a ha)
    _ ≤ _ := by exact_mod_cast disjoint_weights n A w sep

end Erdos542Packing
