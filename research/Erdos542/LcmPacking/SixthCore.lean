module
public import SixthOptimum
public import FourthCore

public section
open Finset
namespace Erdos542Packing.SixthCore
open SixthOptimum

/-- The exact remaining condition for the registered problem above one million. -/
@[expose] def largeCoreBound : Prop := ∀ (n : ℕ) (B : Finset ℕ), 1000000≤n →
  (∃ b∈B, 11*b≤n) → (∀ b∈B, 0<b ∧ 7*b≤n ∧ n<b*b) →
  separated n B → score n B≤1

theorem large_registered_iff_core : FourthCore.largeRegistered ↔ largeCoreBound := by
  constructor
  · intro valid n B hn ⟨b,hb,deep⟩ hB sep
    have sub : B⊆Icc 1 n := fun a ha =>
      mem_Icc.mpr ⟨(hB a ha).1, by have e := (hB a ha).2.1; omega⟩
    obtain ⟨A,incl,hA,validA,shallow,attainment⟩ := attains sub sep
    have big (a : ℕ) (ha : a∈A) : n<a*a := by
      by_cases inB : a∈B
      · exact (hB a inB).2.2
      have size := shallow a ha inB
      exact size.trans_le (Nat.mul_le_mul_right a (show 7≤a by omega))
    have h := valid n A hn ⟨hA,fun a ha c hc ne => validA a ha c hc ne⟩ big
      ⟨b,incl hb,by omega⟩
    have balance := loss_balance A hA validA
    have np : (0:ℚ)<n := by exact_mod_cast (by omega : 0<n)
    have product : (n:ℚ)*((∑ a∈A,(1:ℚ)/a)-1)≤0 := by linarith
    have small : (∑ a∈A,(1:ℚ)/a)-1≤0 := by
      by_contra! positive
      exact (not_lt_of_ge product) (mul_pos np positive)
    rwa [attainment, sub_nonpos] at small
  · intro bound n A hn valid big witness
    have sep : separated n A := fun _ ha _ hb ne => valid.2 ha hb ne
    apply loss_of_sum_le_one A valid.1 sep
    by_cases noDeep : ∀ a∈A, n<11*a
    · exact TenLevels.eleventh_reciprocal hn A valid.1 sep noDeep
    push Not at noDeep
    obtain ⟨b,hb,deep⟩ := noDeep
    let B := A.filter (fun a => 7*a≤n)
    have incl : B⊆A := filter_subset _ _
    have cap := bound n B hn ⟨b,mem_filter.mpr ⟨hb,by omega⟩,deep⟩
      (fun a ha => ⟨(mem_Icc.mp (valid.1 (incl ha))).1,(mem_filter.mp ha).2,big a (incl ha)⟩)
      (fun a ha c hc ne => sep a (incl ha) c (incl hc) ne)
    apply (upper incl valid.1 sep ?_).trans cap
    intro a ha out
    by_contra! small
    exact out (mem_filter.mpr ⟨ha,small⟩)

#print axioms large_registered_iff_core
end Erdos542Packing.SixthCore
