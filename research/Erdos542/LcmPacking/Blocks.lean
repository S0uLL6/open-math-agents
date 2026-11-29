module
public import Packing

public section
open Finset
namespace Erdos542Packing

/-- One table covers every n between b and B. A possible denominator a only uses
multiples up to max b a, which are available even for the smallest eligible n. -/
abbrev BlockCertificate (b B D : ℕ) (w : ℕ → ℕ) : Prop :=
  (∀ a ∈ Icc 1 B, b < a * a →
    D ≤ a * ∑ k ∈ Icc 1 (max b a / a), w (k * a)) ∧
  (∑ m ∈ Icc 1 B, w m) ≤ D

theorem reciprocal_le_one_of_block {b B D n : ℕ} (w : ℕ → ℕ) (hD : 0 < D)
    (cert : BlockCertificate b B D w) (hbn : b ≤ n) (hnB : n ≤ B)
    (A : Finset ℕ) (hA : A ⊆ Icc 1 n)
    (sep : ∀ a ∈ A, ∀ c ∈ A, a ≠ c → n < a.lcm c)
    (large : ∀ a ∈ A, n < a * a) : ∑ a ∈ A, (1 : ℚ) / a ≤ 1 := by
  have pos : ∀ a ∈ A, 0 < a := fun a ha => (mem_Icc.mp (hA ha)).1
  have cov : ∀ a ∈ A, D ≤ a * multiplesWeight n a w := by
    intro a ha
    have haN := (mem_Icc.mp (hA ha)).2
    have haB := mem_Icc.mpr ⟨pos a ha, haN.trans hnB⟩
    have hrow := cert.1 a haB (lt_of_le_of_lt hbn (large a ha))
    rw [multiplesWeight_eq n a (pos a ha) w]
    apply hrow.trans
    apply Nat.mul_le_mul_left
    apply sum_le_sum_of_subset
    intro k hk
    have hk' := mem_Icc.mp hk
    exact mem_Icc.mpr ⟨hk'.1, hk'.2.trans (Nat.div_le_div_right (max_le hbn haN))⟩
  have budget : (∑ m ∈ Icc 1 n, w m) ≤ D :=
    (sum_le_sum_of_subset (Icc_subset_Icc le_rfl hnB)).trans cert.2
  have hp := reciprocal_packing n D A w pos sep cov
  have hbudget : ((∑ m ∈ Icc 1 n, w m : ℕ) : ℚ) ≤ D := by exact_mod_cast budget
  have sufficient : (D : ℚ) * (∑ a ∈ A, (1 : ℚ) / a) ≤ (D : ℚ) * 1 := by
    simpa using hp.trans hbudget
  exact (mul_le_mul_iff_right₀ (by exact_mod_cast hD : (0 : ℚ) < D)).mp sufficient

abbrev ReciprocalBound (n : ℕ) : Prop :=
  ∀ A : Finset ℕ, A ⊆ Icc 1 n →
    (∀ a ∈ A, ∀ c ∈ A, a ≠ c → n < a.lcm c) →
    (∀ a ∈ A, n < a * a) → ∑ a ∈ A, (1 : ℚ) / a ≤ 1

abbrev CheckedRange (lo hi : ℕ) : Prop :=
  ∀ ⦃n : ℕ⦄, lo ≤ n → n ≤ hi → ReciprocalBound n

theorem adjacent_ranges {lo mid hi : ℕ} (left : CheckedRange lo mid)
    (right : CheckedRange (mid + 1) hi) : CheckedRange lo hi := by
  intro n hlo hhi
  by_cases hm : n ≤ mid
  · exact left hlo hm
  · exact right (by omega) hhi

theorem checked_range_of_weights {lo hi : ℕ} (w : ℕ → ℕ)
    (h : BlockCertificate lo hi 1000000 w) : CheckedRange lo hi := by
  intro n hb hB
  exact reciprocal_le_one_of_block w (by decide) h hb hB

end Erdos542Packing
