module
public import HalfLevel

public section
open Finset
namespace Erdos542Packing.BandScores
open QuotientProfile DistinctLevels JointLevels ParityStrip OddQuotients HalfLevel

@[expose] def central (j : ℕ) : Prop := j=3 ∨ j=4 ∨ j=6
instance (j : ℕ) : Decidable (central j) := by unfold central; infer_instance
@[expose] def coefficient (j : ℕ) : ℚ :=
  if j=3 ∨ j=4 then 1/6 else if j=6 then 13/60 else 0
@[expose] def weight (n a : ℕ) : ℚ := coefficient (n/a)/a
@[expose] def coreMass (n : ℕ) (A : Finset ℕ) : ℚ := ∑ a ∈ parity A 1, weight n a
@[expose] def levels (n : ℕ) (A : Finset ℕ) := (parity A 1).image (fun a => n/a)
@[expose] def low (n : ℕ) (A : Finset ℕ) := (levels n A).filter central
@[expose] def high (n : ℕ) (A : Finset ℕ) := (levels n A).filter (fun j => 7≤j)

theorem weight_nonneg (n a : ℕ) : 0≤weight n a := by
  unfold weight coefficient
  split_ifs <;> positivity

private theorem group (n : ℕ) (A : Finset ℕ) (f : ℕ → ℚ) :
    (∑ j ∈ levels n A, f j*(∑ a ∈ row n j (parity A 1),(1:ℚ)/a)) =
      ∑ a ∈ parity A 1, f (n/a)/a := by
  calc
    _ = ∑ j ∈ levels n A, ∑ a ∈ (parity A 1).filter (fun a => n/a=j), f (n/a)/a := by
      apply sum_congr rfl
      intro j _
      rw [mul_sum]
      apply sum_congr rfl
      intro a ha
      rw [(mem_filter.mp ha).2,mul_one_div]
    _ = _ := sum_fiberwise_of_maps_to (fun a ha => mem_image_of_mem (fun a => n/a) ha) _

private theorem far_class {n j : ℕ} (hn : 1000000≤n) (far : 7≤j) (A : Finset ℕ)
    (hA : A ⊆ Icc 1 n) (large : ∀ a∈A, n<a*a) :
    (1-price j)*(∑ a ∈ row n j (parity A 1),(1:ℚ)/a) ≤ 75/10000 := by
  let M := ∑ a ∈ row n j (parity A 1),(1:ℚ)/a
  have pos : 0≤M := sum_nonneg (fun _ _ => by positivity)
  have mass := parity_mass hn (by omega : 0<j) A hA large 1
  change M≤1/(2*(j:ℚ))+1/1000 at mass
  by_cases early : j≤17
  · have tab : ∀ j ∈ Icc 7 17,
        max (1-price j) 0 * (1/(2*(j:ℚ))+1/1000) ≤ 75/10000 := by decide +kernel
    exact (mul_le_mul_of_nonneg_right (le_max_left _ _) pos).trans
      ((mul_le_mul_of_nonneg_left mass (le_max_right _ _)).trans (tab j (mem_Icc.mpr ⟨far,early⟩)))
  · have jl : (18:ℚ)≤j := by exact_mod_cast (by omega : 18≤j)
    have rat : (1:ℚ)/(2*j)≤1/36 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    have cost := mul_le_mul_of_nonneg_right (show 1-price j≤1/4 by linarith [large_price far]) pos
    change (1-price j)*M ≤ 75/10000
    linarith

private theorem class_limit {n j : ℕ} (hn : 1000000≤n) (A : Finset ℕ)
    (hA : A ⊆ Icc 1 n) (large : ∀ a∈A, n<a*a) :
    coefficient j*(∑ a ∈ row n j (parity A 1),(1:ℚ)/a) ≤
      (if j=3 then (280/10000:ℚ) else 0) + (if j=4 then (210/10000:ℚ) else 0) +
      (if j=6 then (183/10000:ℚ) else 0) := by
  by_cases three : j=3
  · subst j
    have h := parity_mass hn (by decide : 0<3) A hA large 1
    norm_num only [Nat.cast_ofNat] at h
    norm_num [coefficient]
    simp only [one_div] at h
    linarith
  by_cases four : j=4
  · subst j
    have h := parity_mass hn (by decide : 0<4) A hA large 1
    norm_num only [Nat.cast_ofNat] at h
    norm_num [coefficient]
    simp only [one_div] at h
    linarith
  by_cases six : j=6
  · subst j
    have h := parity_mass hn (by decide : 0<6) A hA large 1
    norm_num only [Nat.cast_ofNat] at h
    norm_num [coefficient]
    simp only [one_div] at h
    linarith
  simp [coefficient,three,four,six]

theorem core_bounds {n : ℕ} (hn : 1000000≤n) (A : Finset ℕ)
    (hA : A ⊆ Icc 1 n) (large : ∀ a∈A, n<a*a) :
    coreMass n A ≤ 673/10000 ∧ coreMass n A ≤ (28/1000:ℚ)*(low n A).card := by
  have c := sum_le_sum (s:=levels n A) (fun j _ => class_limit (j:=j) hn A hA large)
  rw [group, sum_add_distrib,sum_add_distrib] at c
  simp only [sum_ite_eq'] at c
  change coreMass n A ≤ _ at c
  constructor
  · split_ifs at c <;> linarith
  · have point (j : ℕ) (hj : j∈levels n A) :
        coefficient j*(∑ a ∈ row n j (parity A 1),(1:ℚ)/a) ≤
          if central j then (28/1000:ℚ) else 0 := by
      have h := class_limit (j:=j) hn A hA large
      by_cases three : j=3
      · subst j; norm_num [central] at h ⊢; linarith
      by_cases four : j=4
      · subst j; norm_num [central] at h ⊢; linarith
      by_cases six : j=6
      · subst j; norm_num [central] at h ⊢; linarith
      simpa [central,three,four,six] using h
    have d := sum_le_sum point
    rw [group,←sum_filter,sum_const,nsmul_eq_mul] at d
    change coreMass n A ≤ _ at d
    simpa only [low,mul_comm] using d

theorem high_bound {n : ℕ} (hn : 1000000≤n) (A : Finset ℕ) (hA : A ⊆ Icc 1 n)
    (sep : ∀ a∈A, ∀ b∈A, a≠b → n<a.lcm b) (large : ∀ a∈A, n<a*a) :
    (∑ a∈A,(1:ℚ)/a) ≤ 9124/10000 + coreMass n A + (75/10000:ℚ)*(high n A).card := by
  let M (j : ℕ) := ∑ a ∈ row n j (parity A 1),(1:ℚ)/a
  have point (j : ℕ) (hj : j∈levels n A) :
      (1-price j)*M j ≤ coefficient j*M j + (if 7≤j then (75/10000:ℚ) else 0) := by
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hj
    have e := mem_Icc.mp (hA (mem_filter.mp ha).1)
    have jp : 0<n/a := (Nat.le_div_iff_mul_le e.1).mpr (by simpa using e.2)
    let j := n/a
    change (1-price j)*M j ≤ coefficient j*M j + (if 7≤j then (75/10000:ℚ) else 0)
    change 0<j at jp
    by_cases h : 7≤j
    · rw [if_pos h,coefficient,if_neg (by omega),if_neg (by omega),zero_mul,zero_add]
      exact far_class hn h A hA large
    · have positive : 0≤M j := sum_nonneg (fun a _ => by positivity)
      have table : ∀ j ∈ Icc 1 6, 1-price j≤coefficient j := by decide +kernel
      rw [if_neg h,add_zero]
      exact mul_le_mul_of_nonneg_right (table j (mem_Icc.mpr ⟨jp,by omega⟩)) positive
  have sum := sum_le_sum point
  rw [sum_add_distrib] at sum
  change (∑ j∈levels n A,(fun x => 1-price x) j*(∑ a∈row n j (parity A 1),(1:ℚ)/a)) ≤
    (∑ j∈levels n A,coefficient j*(∑ a∈row n j (parity A 1),(1:ℚ)/a)) +
    (∑ j∈levels n A, if 7≤j then (75/10000:ℚ) else 0) at sum
  rw [group,group,←sum_filter,sum_const,nsmul_eq_mul] at sum
  change (∑ a ∈ parity A 1, (1-price (n/a))/a) ≤ coreMass n A + ((high n A).card:ℚ)*(75/10000) at sum
  linarith [odd_budget hn A hA sep large]

#print axioms core_bounds
#print axioms high_bound

end Erdos542Packing.BandScores
