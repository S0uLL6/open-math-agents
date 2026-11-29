module
public import ThirdLayer

public section
open Finset
namespace Erdos542Packing.CoreCriterion
open ThirdLayer

/-- The statement obtained by unfolding H2, IsLcmFree and uncovered. -/
@[expose] def registered : Prop := ∀ (n : ℕ) (A : Finset ℕ), 12≤n →
  (A ⊆ Icc 1 n ∧ (A : Set ℕ).Pairwise (fun a b => n<a.lcm b)) →
  (∀ a∈A, n<a*a) → (∃ a∈A, 4*a≤n) →
  (∑ a∈A,((n%a:ℕ):ℚ)/a)≤(((Icc 1 n).filter (fun m => ∀ a∈A, ¬a∣m)).card:ℚ)

/-- A single sharp inequality on the nonempty core of denominators no larger than n/4. -/
@[expose] def coreBound : Prop := ∀ (n : ℕ) (B : Finset ℕ), 12≤n → B.Nonempty →
  (∀ b∈B, 0<b ∧ 4*b≤n ∧ n<b*b) →
  (∀ a∈B, ∀ b∈B, a≠b → n<a.lcm b) → score n B≤1

theorem registered_iff_core : registered ↔ coreBound := by
  constructor
  · intro sol n B hn nonempty hB sep
    have subset : B⊆Icc 1 n := by
      intro b hb
      have e := hB b hb
      exact mem_Icc.mpr ⟨e.1,by omega⟩
    let A := optimum n B
    have mid := enlarge_valid subset sep
    have val := OptimalTail.admissible mid.1 mid.2
    change A⊆Icc 1 n ∧ (∀ a∈A, ∀ b∈A, a≠b → n<a.lcm b) ∧ _ at val
    have big (a : ℕ) (h : a∈A) : n<a*a := by
      by_cases inB : a∈B
      · exact (hB a inB).2.2
      have four := extra h inB
      have mul := Nat.mul_le_mul_right a (show 4≤a by omega)
      omega
    obtain ⟨b,hb⟩ := nonempty
    have low := sol n A hn ⟨val.1,by intro a ha c hc ne; exact val.2.1 a ha c hc ne⟩ big
      ⟨b,contains n B hb,(hB b hb).2.1⟩
    have eq := loss_balance A val.1 val.2.1
    have pos : (0:ℚ)<n := by exact_mod_cast (by omega : 0<n)
    have product : (n:ℚ)*((∑ a∈A,(1:ℚ)/a)-1)≤0 := by linarith
    have small : (∑ a∈A,(1:ℚ)/a)-1≤0 := by
      by_contra! positive
      exact (not_lt_of_ge product) (mul_pos pos positive)
    rw [←attains subset sep]
    change (∑ a∈A,(1:ℚ)/a)≤1
    linarith
  · intro bound n A hn valid large witness
    let B := A.filter (fun a => 4*a≤n)
    have incl : B⊆A := filter_subset _ _
    have sep : ∀ a∈A, ∀ b∈A, a≠b → n<a.lcm b := fun _ ha _ hb ne => valid.2 ha hb ne
    obtain ⟨b,hb,e⟩ := witness
    have cap := bound n B hn ⟨b,mem_filter.mpr ⟨hb,e⟩⟩
      (fun a ha => ⟨(mem_Icc.mp (valid.1 (incl ha))).1,(mem_filter.mp ha).2,large a (incl ha)⟩)
      (fun a ha c hc ne => sep a (incl ha) c (incl hc) ne)
    apply loss_of_sum_le_one A valid.1 sep
    apply (upper incl valid.1 sep ?_).trans cap
    intro a ha out
    by_contra! deep
    exact out (mem_filter.mpr ⟨ha,deep⟩)

#print axioms registered_iff_core

end Erdos542Packing.CoreCriterion
