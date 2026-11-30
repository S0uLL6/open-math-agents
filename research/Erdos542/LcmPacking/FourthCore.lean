module
public import FourthLayer
public import TenLevels

public section
open Finset
namespace Erdos542Packing.FourthCore
open FourthLayer

/-- The announced inequality restricted to the range where eleven shallow levels are certified. -/
@[expose] def largeRegistered : Prop := ∀ (n : ℕ) (A : Finset ℕ), 1000000≤n →
  (A ⊆ Icc 1 n ∧ (A : Set ℕ).Pairwise (fun a b => n<a.lcm b)) →
  (∀ a∈A, n<a*a) → (∃ a∈A, 4*a≤n) →
  (∑ a∈A,((n%a:ℕ):ℚ)/a)≤(((Icc 1 n).filter (fun m => ∀ a∈A, ¬a∣m)).card:ℚ)

/-- Optimize the four shallow levels, retaining only the deep core. The certified
eleventh-level bound permits requiring a member at most n/11. -/
@[expose] def largeCoreBound : Prop := ∀ (n : ℕ) (B : Finset ℕ), 1000000≤n →
  (∃ b∈B, 11*b≤n) → (∀ b∈B, 0<b ∧ 5*b≤n ∧ n<b*b) →
  (∀ a∈B, ∀ b∈B, a≠b → n<a.lcm b) → score n B≤1

theorem large_registered_iff_core : largeRegistered ↔ largeCoreBound := by
  constructor
  · intro valid n B hn ⟨b,hb,deep⟩ hB sep
    have sub : B⊆Icc 1 n := fun a ha =>
      mem_Icc.mpr ⟨(hB a ha).1, by have e := (hB a ha).2.1; omega⟩
    let A := optimum n B
    have mid := enlarge_valid sub sep
    have val := OptimalTail.admissible mid.1 mid.2
    have incl : B⊆A := subset_trans subset_union_left (OptimalTail.contains n _)
    have big (a : ℕ) (ha : a∈A) : n<a*a := by
      by_cases inB : a∈B
      · exact (hB a inB).2.2
      have shallow : n<5*a := by
        by_cases inner : a∈enlarge n B
        · rcases mem_union.mp ((mem_union.mp inner).resolve_left inB) with lower|upper
          · have e := mem_Ioc.mp (mem_filter.mp lower).1
            omega
          · have e := mem_Ioc.mp (mem_filter.mp (mem_filter.mp upper).1).1
            omega
        · have h := OptimalTail.other_shallow ha inner
          omega
      have mul := Nat.mul_le_mul_right a (show 5≤a by omega)
      omega
    have h := valid n A hn ⟨val.1, fun a ha c hc ne => val.2.1 a ha c hc ne⟩ big
      ⟨b,incl hb,by omega⟩
    have balance := loss_balance A val.1 val.2.1
    have np : (0:ℚ)<n := by exact_mod_cast (by omega : 0<n)
    have product : (n:ℚ)*((∑ a∈A,(1:ℚ)/a)-1)≤0 := by linarith
    have small : (∑ a∈A,(1:ℚ)/a)-1≤0 := by
      by_contra! positive
      exact (not_lt_of_ge product) (mul_pos np positive)
    rw [←attains sub sep]
    change (∑ a∈A,(1:ℚ)/a)≤1
    linarith
  · intro bound n A hn valid large witness
    have sep : ∀ a∈A, ∀ b∈A, a≠b → n<a.lcm b := fun _ ha _ hb ne => valid.2 ha hb ne
    apply loss_of_sum_le_one A valid.1 sep
    by_cases noDeep : ∀ a∈A, n<11*a
    · exact TenLevels.eleventh_reciprocal hn A valid.1 sep noDeep
    push Not at noDeep
    obtain ⟨b,hb,deep⟩ := noDeep
    let B := A.filter (fun a => 5*a≤n)
    have incl : B⊆A := filter_subset _ _
    have cap := bound n B hn ⟨b, mem_filter.mpr ⟨hb,by omega⟩,deep⟩
      (fun a ha => ⟨(mem_Icc.mp (valid.1 (incl ha))).1,(mem_filter.mp ha).2,large a (incl ha)⟩)
      (fun a ha c hc ne => sep a (incl ha) c (incl hc) ne)
    apply (upper incl valid.1 sep ?_).trans cap
    intro a ha out
    by_contra! small
    exact out (mem_filter.mpr ⟨ha,small⟩)

#print axioms large_registered_iff_core
end Erdos542Packing.FourthCore
