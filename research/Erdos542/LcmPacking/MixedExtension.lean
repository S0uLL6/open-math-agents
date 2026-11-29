module
public import OddExtension

public section
open Finset
namespace Erdos542Packing.MixedExtension
open QuotientProfile DistinctLevels JointLevels ParityStrip VacantStrip ThirdLayer OddThirdStrip OddExtension

private theorem point {j : ℕ} (deep : 4≤j) :
    1-adjusted j≤(1/8:ℚ)+(if j=4 then 1/24 else 0)+(if j=6 then 11/120 else 0)+
      (if j=12 then 1/24 else 0) := by
  by_cases high : 7≤j
  · rw [if_neg (by omega : j≠4),if_neg (by omega : j≠6),add_zero,add_zero]
    by_cases twelve : j=12
    · subst j; decide +kernel
    · rw [if_neg twelve,add_zero]; linarith [AdjustedPrice.adjusted_price high twelve]
  exact (by decide +kernel : ∀ j∈Icc 4 6,
    1-adjusted j≤(1/8:ℚ)+(if j=4 then 1/24 else 0)+(if j=6 then 11/120 else 0)+
      (if j=12 then 1/24 else 0)) j (mem_Icc.mpr ⟨deep,by omega⟩)

private theorem support (n : ℕ) (O : Finset ℕ) (deep : ∀ a∈O,4≤n/a) :
    (∑ a∈O,(1-adjusted (n/a))/a)≤(1/8:ℚ)*(∑ a∈O,(1:ℚ)/a)+
    (1/24:ℚ)*(∑ a∈row n 4 O,(1:ℚ)/a)+(11/120:ℚ)*(∑ a∈row n 6 O,(1:ℚ)/a)+
    (1/24:ℚ)*(∑ a∈row n 12 O,(1:ℚ)/a) := by
  simp only [row,sum_filter,mul_sum,←sum_add_distrib]
  apply sum_le_sum
  intro a ha
  have h := div_le_div_of_nonneg_right (point (deep a ha)) (show (0:ℚ)≤a by positivity)
  by_cases h4 : n/a=4
  all_goals first | rw [if_pos h4] at h ⊢ | rw [if_neg h4] at h ⊢
  all_goals by_cases h6 : n/a=6
  all_goals first | rw [if_pos h6] at h ⊢ | rw [if_neg h6] at h ⊢
  all_goals by_cases h12 : n/a=12
  all_goals first | rw [if_pos h12] at h ⊢ | rw [if_neg h12] at h ⊢
  all_goals ring_nf at h ⊢; exact h

/-- The signed even excess is kept exactly. Only odd classes four and six attract an
extra class-specific term. -/
theorem mixed_core {n : ℕ} {B : Finset ℕ} (hn : 1000000≤n) (hB : B⊆Icc 1 n)
    (sep : ∀ a∈B, ∀ b∈B, a≠b → n<a.lcm b) (large : ∀ b∈B,n<b*b)
    (deep : ∀ b∈B,4≤n/b) :
    score n B≤16753/18000+(1/8:ℚ)*(∑ b∈parity B 1,(1:ℚ)/b)+
      (1/24:ℚ)*(∑ b∈row n 4 (parity B 1),(1:ℚ)/b)+
      (11/120:ℚ)*(∑ b∈row n 6 (parity B 1),(1:ℚ)/b)+
      (∑ b∈parity B 0,((1:ℚ)/b-charge n b)) := by
  let O := parity B 1
  let E := parity B 0
  have incl : O⊆B := filter_subset _ _
  have sub : candidates n B⊆candidates n O := by
    intro m h
    have e := mem_filter.mp h
    exact mem_filter.mpr ⟨e.1,e.2.1,fun a ha => e.2.2 a (incl ha)⟩
  have free := sum_le_sum_of_subset_of_nonneg (f:=fun m : ℕ => (1:ℚ)/m) sub (fun _ _ _ => by positivity)
  have bound := shared_bound (subset_trans incl hB) (fun a ha b hb => sep a (incl ha) b (incl hb))
    (fun a ha => (mem_filter.mp ha).2)
  have cap := parity_mass hn (by decide : 0<12) B hB large 1
  change (∑ a∈row n 12 O,(1:ℚ)/a)≤_ at cap
  norm_num only [Nat.cast_ofNat] at cap
  have low := support n O (fun a ha => deep a (incl ha))
  have balance := OddQuotients.parity_split n B
  change (∑ a∈E,((1:ℚ)/a-charge n a)) + (∑ a∈O,((1:ℚ)/a-charge n a)) =
    (∑ a∈B,(1:ℚ)/a)-(∑ a∈B,charge n a) at balance
  change price n+(∑ a∈O,((1:ℚ)/a-charge n a))+(1/6)*(∑ a∈candidates n O,(1:ℚ)/a)≤_ at bound
  unfold score value
  rw [sum_sub_distrib]
  change _ ≤ 16753/18000+(1/8:ℚ)*(∑ a∈O,(1:ℚ)/a)+(1/24:ℚ)*(∑ a∈row n 4 O,(1:ℚ)/a)+
    (11/120:ℚ)*(∑ a∈row n 6 O,(1:ℚ)/a)+(∑ a∈E,((1:ℚ)/a-charge n a))
  linarith [mass_upper hn,refined_price_budget hn]

#print axioms mixed_core

end Erdos542Packing.MixedExtension
