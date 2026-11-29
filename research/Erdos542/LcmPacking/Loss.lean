module
public import Blocks
public import Mathlib.Tactic.FieldSimp

public section
open Finset
namespace Erdos542Packing

theorem uncovered_count {A : Finset ℕ} {n : ℕ} (pos : ∀ a ∈ A, 0 < a)
    (sep : ∀ a ∈ A, ∀ c ∈ A, a ≠ c → n < a.lcm c) :
    (∑ a ∈ A, n / a) + ((Icc 1 n).filter (fun m => ∀ a ∈ A, ¬ a ∣ m)).card = n := by
  classical
  have hits (m : ℕ) (hm : m ∈ Icc 1 n) :
      (∑ a ∈ A, if a ∣ m then 1 else 0) = if ∃ a ∈ A, a ∣ m then 1 else 0 := by
    by_cases hx : ∃ a ∈ A, a ∣ m
    · obtain ⟨a, ha, hd⟩ := hx
      rw [if_pos ⟨a, ha, hd⟩, sum_eq_single_of_mem a ha]
      · simp [hd]
      · intro c hc hca
        apply if_neg
        intro hcm
        have hs := Nat.le_of_dvd (mem_Icc.mp hm).1 (Nat.lcm_dvd hcm hd)
        exact (not_lt_of_ge (hs.trans (mem_Icc.mp hm).2)) (sep c hc a ha hca)
    · rw [if_neg hx]
      apply sum_eq_zero
      intro a ha
      exact if_neg (fun hd => hx ⟨a,ha,hd⟩)
  have he (a : ℕ) (ha : a ∈ A) : n / a = multiplesWeight n a (fun _ => 1) := by
    rw [multiplesWeight_eq n a (pos a ha)]
    simp
  have hsum : (∑ a ∈ A, n / a) = ((Icc 1 n).filter (fun m => ∃ a ∈ A, a ∣ m)).card := by
    rw [sum_congr rfl he]
    unfold multiplesWeight
    rw [sum_comm, sum_congr rfl hits, ← sum_filter]
    simp
  rw [hsum]
  simp only [← not_exists] at *
  simpa using (card_filter_add_card_filter_not (s := Icc 1 n) (fun m => ∃ a ∈ A, a ∣ m))

/-- The registered fractional loss minus the number of unused positions. -/
theorem loss_balance {n : ℕ} (A : Finset ℕ) (hA : A ⊆ Icc 1 n)
    (sep : ∀ a ∈ A, ∀ c ∈ A, a ≠ c → n < a.lcm c) :
    (∑ a ∈ A, ((n % a : ℕ) : ℚ) / a) -
      (((Icc 1 n).filter (fun m => ∀ a ∈ A, ¬ a ∣ m)).card : ℚ) =
        (n : ℚ)*((∑ a∈A,(1:ℚ)/a)-1) := by
  have pos : ∀ a ∈ A, 0 < a := fun a ha => (mem_Icc.mp (hA ha)).1
  have hrow (a : ℕ) (ha : a ∈ A) :
      ((n % a : ℕ) : ℚ) / a = (n : ℚ) * (1 / a) - (n / a : ℕ) := by
    have hdm : (n : ℚ) = (a : ℚ) * ((n / a : ℕ) : ℚ) + ((n % a : ℕ) : ℚ) := by
      exact_mod_cast (Nat.div_add_mod n a).symm
    have ha' : (a : ℚ) ≠ 0 := by exact_mod_cast (pos a ha).ne'
    field_simp [ha']
    linarith
  rw [sum_congr rfl hrow, sum_sub_distrib, ← mul_sum]
  have counts : (∑ a ∈ A, ((n / a : ℕ) : ℚ)) +
      (((Icc 1 n).filter (fun m => ∀ a ∈ A, ¬ a ∣ m)).card : ℚ) = (n : ℚ) := by
    exact_mod_cast uncovered_count pos sep
  linarith

/-- Convert a reciprocal-sum bound directly to the fractional-loss inequality
in the selected step. -/
theorem loss_of_sum_le_one {n : ℕ} (A : Finset ℕ) (hA : A ⊆ Icc 1 n)
    (sep : ∀ a ∈ A, ∀ c ∈ A, a ≠ c → n < a.lcm c)
    (hsum : ∑ a ∈ A, (1 : ℚ) / a ≤ 1) :
    ∑ a ∈ A, ((n % a : ℕ) : ℚ) / a ≤
      (((Icc 1 n).filter (fun m => ∀ a ∈ A, ¬ a ∣ m)).card : ℚ) := by
  have nonpos := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α:=ℚ) n) (sub_nonpos.mpr hsum)
  linarith [loss_balance A hA sep]

theorem loss_of_reciprocal_bound {n : ℕ} (bound : ReciprocalBound n)
    (A : Finset ℕ) (hA : A ⊆ Icc 1 n)
    (sep : ∀ a ∈ A, ∀ c ∈ A, a ≠ c → n < a.lcm c) (large : ∀ a ∈ A, n < a*a) :
    ∑ a ∈ A, ((n % a : ℕ) : ℚ) / a ≤
      (((Icc 1 n).filter (fun m => ∀ a ∈ A, ¬ a ∣ m)).card : ℚ) :=
  loss_of_sum_le_one A hA sep (bound A hA sep large)

end Erdos542Packing
