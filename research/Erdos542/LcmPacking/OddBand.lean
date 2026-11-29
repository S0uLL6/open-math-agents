module
public import QuotientProfile
public import Mathlib.Data.Nat.GCD.Basic

public section
open Finset
namespace Erdos542Packing.OddBand

/-- An interval of t odd numbers whose denominators all have the same even quotient. -/
@[expose] def band (t : ℕ) : Finset ℕ := (range t).image (fun i => 26*t+2*i+1)

theorem edges {a t : ℕ} (ha : a∈band t) : 26*t<a ∧ a<28*t ∧ a%2=1 := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
  have := mem_range.mp hi
  omega

theorem band_card (t : ℕ) : (band t).card=t := by
  rw [band, card_image_of_injective,card_range]
  intro i j he
  dsimp only at he
  omega

private theorem separated_lt {t a b : ℕ} (ha : a∈band t) (hb : b∈band t) (lt : a<b) :
    338*t < a.lcm b := by
  have au := edges ha
  have bu := edges hb
  have gcd_dvd : a.gcd b ∣ b-a := Nat.dvd_sub (Nat.gcd_dvd_right a b) (Nat.gcd_dvd_left a b)
  have small := Nat.le_of_dvd (by omega : 0<b-a) gcd_dvd
  have hg : a.gcd b ≤ 2*t := by omega
  have prod := Nat.gcd_mul_lcm a b
  by_contra! wrong
  have le : a.gcd b * a.lcm b ≤ (2*t)*(338*t) := Nat.mul_le_mul hg wrong
  have strict : (26*t)*(26*t)<a*b := Nat.mul_lt_mul_of_lt_of_le (by omega : 26*t<a)
    (by omega : 26*t≤b) (by omega : 0<b)
  nlinarith

/-- All these odd denominators satisfy the registered membership, size and pair conditions. -/
theorem band_admissible {t : ℕ} (ht : 0<t) :
    band t ⊆ Icc 1 (338*t) ∧
    (∀ a ∈ band t, ∀ b ∈ band t, a ≠ b → 338*t < a.lcm b) ∧
    (∀ a ∈ band t, 338*t < a*a ∧ 11*a≤338*t ∧ a%2=1 ∧ (338*t)/a=12) ∧
    (∃ a ∈ band t, 4*a≤338*t) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro a ha
    have := edges ha
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  · intro a ha b hb ne
    rcases lt_or_gt_of_ne ne with h|h
    · exact separated_lt ha hb h
    · rw [Nat.lcm_comm]
      exact separated_lt hb ha h
  · intro a ha
    obtain ⟨l,u,odd⟩ := edges ha
    have ap : 0<a := by omega
    have lo : 12 ≤ (338*t)/a := (Nat.le_div_iff_mul_le ap).mpr (by omega)
    have hi : (338*t)/a<13 := (Nat.div_lt_iff_lt_mul ap).mpr (by omega)
    refine ⟨?_,by omega,odd,by omega⟩
    have big : a*a ≥ a*26 := Nat.mul_le_mul_left a (by omega)
    omega
  · refine ⟨26*t+1,?_,by omega⟩
    exact mem_image.mpr ⟨0,mem_range.mpr ht,by simp⟩

/-- Admissibility alone permits the odd tail to have mass greater than 1/28 for unbounded n. -/
theorem band_mass {t : ℕ} (ht : 0<t) : (1/28:ℚ)<∑ a ∈ band t, (1:ℚ)/a := by
  have pos : (0:ℚ)<t := by exact_mod_cast ht
  calc
    (1/28:ℚ) = (∑ _ ∈ band t, (1:ℚ)/(28*t)) := by
      rw [sum_const,nsmul_eq_mul,band_card]
      field_simp
    _ < _ := by
      apply sum_lt_sum_of_nonempty
      · exact ⟨26*t+1,mem_image.mpr ⟨0,mem_range.mpr ht,by simp⟩⟩
      · intro a ha
        have e := edges ha
        have : (0:ℚ)<a := by exact_mod_cast (by omega : 0<a)
        apply div_lt_div_of_pos_left (by norm_num) this (by exact_mod_cast e.2.1)

#print axioms band_admissible
#print axioms band_card
#print axioms band_mass

end Erdos542Packing.OddBand
