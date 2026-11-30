module
public import ShiftedLocalSieve
public section

namespace Erdos242Egyptian

open Finset

private def addedWeight (q : ℕ) : ℕ :=
  (if q%10≠1 then 1 else 0) +
    (if q%15∉({1,2,4,8}:Finset ℕ) then 1 else 0) +
    (if q%30∈({17,23,29}:Finset ℕ) then 1 else 0)

private theorem shifted_weight_eq (q : ℕ) :
    shiftedWeight q=oppositeWeight q+addedWeight q := by
  simp only [shiftedWeight,addedWeight,Nat.add_assoc]

private theorem shifted_add_weight (i j : ℕ) : addedWeight (i*30+j)=addedWeight j := by
  have h (d : ℕ) (dd : d∣30) : (i*30+j)%d=j%d := by
    simpa only [Nat.zero_add,Nat.ModEq] using
      (Nat.ModEq.add_right j (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right dd i)))
  simp only [addedWeight,h 10 (by decide),h 15 (by decide),h 30 (by decide)]

private theorem sum_rectangular_range (f : ℕ→ℕ) (m n : ℕ) :
    (∑ x∈range (m*n), f x) = ∑ i∈range m, ∑ j∈range n, f (i*n+j) := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Nat.succ_mul,sum_range_add,sum_range_succ,ih]

private def reducedFiber (j : ℕ) : ℕ :=
  ∑ i∈range 714, if Nat.Coprime 21420 (i*30+j) then 1 else 0

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
private theorem reduced_fiber_1 : reducedFiber 1=576 := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
private theorem reduced_fiber_7 : reducedFiber 7=576 := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
private theorem reduced_fiber_11 : reducedFiber 11=576 := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
private theorem reduced_fiber_13 : reducedFiber 13=576 := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
private theorem reduced_fiber_17 : reducedFiber 17=576 := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
private theorem reduced_fiber_19 : reducedFiber 19=576 := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
private theorem reduced_fiber_23 : reducedFiber 23=576 := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
private theorem reduced_fiber_29 : reducedFiber 29=576 := by decide +kernel


private theorem reduced_class_membership (j : Fin 30) (co : j.val.Coprime 30) :
    j.val ∈ ({1,7,11,13,17,19,23,29}:Finset ℕ) := by
  exact (show ∀ a : Fin 30, a.val.Coprime 30 →
    a.val ∈ ({1,7,11,13,17,19,23,29}:Finset ℕ) by decide +kernel) j co

private theorem reduced_fiber_uniform {j : ℕ} (jr : j<30) :
    reducedFiber j=if j.Coprime 30 then 576 else 0 := by
  split_ifs with co
  · have h := reduced_class_membership ⟨j,jr⟩ co
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    exacts [reduced_fiber_1,reduced_fiber_7,reduced_fiber_11,reduced_fiber_13,
      reduced_fiber_17,reduced_fiber_19,reduced_fiber_23,reduced_fiber_29]
  · unfold reducedFiber
    apply sum_eq_zero
    intro i _
    have no : ¬Nat.Coprime 21420 (i*30+j) := by
      intro c
      have h : i*30+j ≡ j [MOD 30] := by
        simpa only [Nat.zero_add] using
          (Nat.ModEq.add_right j (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left 30 i)))
      exact co (h.gcd_eq.symm.trans (c.symm.coprime_dvd_right (by decide)))
    rw [if_neg no]

private theorem added_fiber (j : ℕ) (jr : j∈range 30) :
    (∑ i∈range 714, if Nat.Coprime 21420 (i*30+j) then addedWeight (i*30+j) else 0) =
      if j.Coprime 30 then 576*addedWeight j else 0 := by
  calc
    _ = reducedFiber j * addedWeight j := by
      rw [reducedFiber,sum_mul]
      apply sum_congr rfl
      intro i _
      rw [shifted_add_weight]
      split_ifs <;> simp
    _ = _ := by rw [reduced_fiber_uniform (mem_range.mp jr)]; split_ifs <;> simp

private theorem added_total_small :
    (∑ j∈range 30, if j.Coprime 30 then 576*addedWeight j else 0) = 7488 := by
  decide +kernel

private theorem added_period_total :
    (∑ r∈(range 21420).filter (Nat.Coprime 21420), addedWeight r)=7488 :=
  calc
    _ = ∑ r∈range (714*30), if Nat.Coprime 21420 r then addedWeight r else 0 :=
      sum_filter _ _
    _ = ∑ i∈range 714, ∑ j∈range 30,
        if Nat.Coprime 21420 (i*30+j) then addedWeight (i*30+j) else 0 :=
      sum_rectangular_range _ _ _
    _ = ∑ j∈range 30, ∑ i∈range 714,
        if Nat.Coprime 21420 (i*30+j) then addedWeight (i*30+j) else 0 := sum_comm
    _ = ∑ j∈range 30, if j.Coprime 30 then 576*addedWeight j else 0 :=
      sum_congr rfl added_fiber
    _ = 7488 := added_total_small

/-- The additional profiles give 36960 exclusions among 4608 reduced
classes of the common conductor. Their mean weight is 385/48. -/
theorem shifted_dimension :
    ((range 21420).filter (Nat.Coprime 21420)).card = 4608 ∧
    (∑ r ∈ (range 21420).filter (Nat.Coprime 21420), shiftedWeight r) = 36960 := by
  refine ⟨opposite_dimension.1,?_⟩
  simp only [shifted_weight_eq,Finset.sum_add_distrib]
  exact congrArg₂ (·+·) opposite_dimension.2 added_period_total

#print axioms shifted_dimension

end Erdos242Egyptian
