module
public import ScaledShiftedSieve
public import ShiftedDimension
public import Mathlib.Data.Nat.Totient
public import Mathlib.Tactic.NormNum.Prime
public section

namespace Erdos242Egyptian

open Finset

/-- All allowed prime classes modulo the scale denominator are units.
The forbidden classes are the negatives of the divisors of the scale. -/
theorem additional_scale_reduced_classes {m : ℕ} (hm : m∈additionalScales) :
    ((range (5*(m-1))).filter fun q => q.Coprime (5*(m-1)) ∧ forbidsAtScale m q) =
      m.divisors.image (fun c => 5*(m-1)-c) := by
  let t := 5*(m-1)
  have checks : ∀ m ∈ additionalScales, ∀ c ∈ m.divisors,
      0<c ∧ c<5*(m-1) ∧ (5*(m-1)-c).Coprime (5*(m-1)) := by
    decide +kernel
  ext q
  simp only [mem_filter,mem_range,mem_image]
  constructor
  · rintro ⟨hq,_,⟨c,hc,build⟩⟩
    have ⟨pos,ct,_⟩ := checks m hm c hc
    change q<t at hq
    change c<t at ct
    change t∣q+c at build
    obtain ⟨b,hb⟩ := build
    have b1 : b=1 := by
      by_cases zero : b=0
      · rw [zero,mul_zero] at hb
        omega
      · by_contra! ne
        have big := Nat.mul_le_mul_left t (show 2≤b by omega)
        omega
    rw [b1,mul_one] at hb
    exact ⟨c,hc,by omega⟩
  · rintro ⟨c,hc,rfl⟩
    have ⟨pos,ct,cop⟩ := checks m hm c hc
    refine ⟨by omega,cop,c,hc,?_⟩
    rw [Nat.sub_add_cancel ct.le]

theorem additional_scale_class_count {m : ℕ} (hm : m∈additionalScales) :
    ((range (5*(m-1))).filter fun q => q.Coprime (5*(m-1)) ∧ forbidsAtScale m q).card =
      m.divisors.card := by
  rw [additional_scale_reduced_classes hm,card_image_of_injOn]
  intro a ha b hb eq
  have checks : ∀ m ∈ additionalScales, ∀ c ∈ m.divisors, c<5*(m-1) := by
    decide +kernel
  change 5*(m-1)-a=5*(m-1)-b at eq
  have := checks m hm a ha
  have := checks m hm b hb
  omega

/-- Each new local weight has this fraction of active reduced classes.
The sum takes each scale at its own modulus before lifting to a common multiple. -/
theorem additional_scale_density_sum :
    (∑ m∈additionalScales, (m.divisors.card:ℚ)/(5*(m-1)).totient)=566539/492000 := by
  set_option maxRecDepth 6000 in
    decide +kernel

theorem scaled_density_sum :
    (36960:ℚ)/4608 +
      (∑ m∈additionalScales, (m.divisors.card:ℚ)/(5*(m-1)).totient)=1504263/164000 := by
  rw [additional_scale_density_sum]
  norm_num

/-- All local weights have this common period. -/
theorem scaled_weight_periodic (q : ℕ) :
    scaledWeight (q%60829483900185000)=scaledWeight q := by
  have divides : ∀ m∈additionalScales, 5*(m-1)∣60829483900185000 := by
    decide +kernel
  have hbase : shiftedWeight (q%60829483900185000)=shiftedWeight q := by
    rw [←shifted_weight_periodic (q%60829483900185000),
      Nat.mod_mod_of_dvd _ (by decide : 21420∣60829483900185000),
      shifted_weight_periodic]
  have edits :
      (additionalScales.filter fun m => forbidsAtScale m (q%60829483900185000)) =
      additionalScales.filter (fun m => forbidsAtScale m q) := by
    ext m
    simp only [mem_filter, and_congr_right_iff]
    intro hm
    unfold forbidsAtScale
    refine exists_congr fun c => and_congr_right fun _ => ?_
    rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero,
      Nat.add_mod (q%60829483900185000), Nat.add_mod q, Nat.mod_mod_of_dvd _ (divides m hm)]
  rw [scaled_weight_add, scaled_weight_add, hbase, edits]

/-- The earlier profile example already hits at one of the new scales. -/
theorem scale_eighty_four_example : ∃ y z, Represents 589681 117943 y z := by
  exact shifted_dual_divisor (a:=117936) (j:=83) (q:=17346) (by norm_num) (by decide)
    (by decide) (by decide) (by decide)

#print axioms additional_scale_reduced_classes
#print axioms additional_scale_class_count
#print axioms additional_scale_density_sum
#print axioms scaled_density_sum
#print axioms scaled_weight_periodic
#print axioms scale_eighty_four_example

end Erdos242Egyptian
