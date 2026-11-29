module
public import PairedLevels

public section
open Finset
namespace Erdos542Packing.SevenOdd
open ParityStrip BandScores PairedLevels

/-- At least four large and at least seven effective quotient levels must occur among odd members. -/
theorem seven_odd_quotients {n : ℕ} (hn : 1000000≤n) (A : Finset ℕ) (hA : A ⊆ Icc 1 n)
    (sep : ∀ a∈A, ∀ b∈A, a≠b → n<a.lcm b) (large : ∀ a∈A, n<a*a)
    (failure : (((Icc 1 n).filter (fun m => ∀ a∈A, ¬ a ∣ m)).card:ℚ) <
      ∑ a∈A, ((n%a:ℕ):ℚ)/a) :
    4≤(high n A).card ∧ 7≤((levels n A).filter (fun j => 3≤j ∧ j≠5)).card := by
  have gt : 1 < ∑ a∈A, (1:ℚ)/a := by
    by_contra! small
    exact (not_lt_of_ge (loss_of_sum_le_one A hA sep small)) failure
  have total := gt.trans_le (high_bound hn A hA sep large)
  have many : 4≤(high n A).card := by
    by_contra! short
    have c : ((high n A).card:ℚ)≤3 := by exact_mod_cast (by omega : (high n A).card≤3)
    linarith [coupled_core hn A hA sep large]
  refine ⟨many,?_⟩
  have split : low n A ∪ high n A = (levels n A).filter (fun j => 3≤j ∧ j≠5) := by
    ext j
    simp only [low,high,central,mem_union,mem_filter]
    by_cases h : j∈levels n A
    · simp only [h,true_and]; omega
    · simp [h]
  have dis : Disjoint (low n A) (high n A) := by
    apply disjoint_left.mpr
    intro j hj hk
    have c := (mem_filter.mp hj).2
    change j=3 ∨ j=4 ∨ j=6 at c
    have h : 7≤j := (mem_filter.mp hk).2
    omega
  have counts := card_union_of_disjoint dis
  rw [split] at counts
  by_contra! short
  have c : ((low n A).card:ℚ)+((high n A).card:ℚ)≤6 := by
    exact_mod_cast (by omega : (low n A).card+(high n A).card≤6)
  have h : (4:ℚ)≤(high n A).card := by exact_mod_cast many
  linarith [(core_bounds hn A hA large).2]

#print axioms seven_odd_quotients

end Erdos542Packing.SevenOdd
