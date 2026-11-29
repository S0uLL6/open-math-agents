module
public import OddMajority

public section
open Finset
namespace Erdos542Packing.VacantStrip
open QuotientProfile JointLevels ParityStrip

/-- Quotient-two denominators whose two multiples remain available after fixing B. -/
@[expose] def middle (n : ℕ) (B : Finset ℕ) :=
  (strip n).filter (fun m => ∀ b∈B, ¬b∣2*m)

/-- The two vacancy weights retain all slack in the combined upper-half and doubled-strip charge. -/
theorem doubled_balance {n : ℕ} (B : Finset ℕ) (hB : B ⊆ Icc 1 n)
    (sep : ∀ a∈B, ∀ b∈B, a≠b → n<a.lcm b) :
    (∑ a∈B,stripMass (n/reduced a)/(reduced a)) +
      (∑ m∈middle n B,(1:ℚ)/m) = stripMass n := by
  have occ := sum_congr rfl (fun a ha => doubled_row_mass n a (mem_Icc.mp (hB ha)).1)
  rw [occ,sum_comm,middle,sum_filter,←sum_add_distrib]
  apply sum_congr rfl
  intro m hm
  have e := mem_Ioc.mp hm
  by_cases h : ∃ a∈B, a∣2*m
  · obtain ⟨a,ha,d⟩ := h
    rw [if_neg (fun miss => miss a ha d),add_zero,sum_eq_single_of_mem a ha,if_pos d]
    intro b hb ne
    apply if_neg
    intro meets
    have upper := Nat.le_of_dvd (by omega : 0<2*m) (Nat.lcm_dvd meets d)
    have low := sep b hb a ha ne
    omega
  · have miss : ∀ a∈B, ¬a∣2*m := fun a ha d => h ⟨a,ha,d⟩
    rw [sum_eq_zero (fun a ha => if_neg (miss a ha)),if_pos miss,zero_add]

theorem vacancy_balance {n : ℕ} (B : Finset ℕ) (hB : B ⊆ Icc 1 n)
    (sep : ∀ a∈B, ∀ b∈B, a≠b → n<a.lcm b) :
    (∑ a∈B,charge n a) + (∑ m∈unused n B,(1:ℚ)/m) +
      (1/2:ℚ)*(∑ m∈middle n B,(1:ℚ)/m) = price n := by
  unfold charge price
  rw [sum_add_distrib]
  have half : (∑ a∈B,(stripMass (n/reduced a)/reduced a)/2) =
      (∑ a∈B,stripMass (n/reduced a)/reduced a)/2 := by simp only [div_eq_mul_inv,sum_mul]
  rw [half]
  linarith [quotient_balance B hB sep,doubled_balance B hB sep]

theorem shallow_paid {n a : ℕ} (ap : 0<a) (an : a≤n) (shallow : n<3*a) :
    (1:ℚ)/a ≤ charge n a := by
  have jp : 0<n/a := (Nat.le_div_iff_mul_le ap).mpr (by simpa using an)
  have ju : n/a<3 := (Nat.div_lt_iff_lt_mul ap).mpr shallow
  by_cases even : a%2=0
  · have e := even_excess ap an even
    have none : allowance (n/a)=0 := by simp [allowance,show n/a≠4 by omega,show n/a≠6 by omega,show n/a≠10 by omega]
    rw [none,zero_div] at e
    linarith
  · have e := odd_excess (n:=n) (show a%2=1 by omega)
    have one : price (n/a)=1 := by
      rcases (by omega : n/a=1 ∨ n/a=2) with h|h <;> rw [h] <;> decide +kernel
    rw [one,sub_self,zero_div] at e
    linarith

/-- Sharp dual objective for extending fixed deep denominators by quotient-one and -two members. -/
@[expose] def value (n : ℕ) (B : Finset ℕ) : ℚ :=
  price n + ∑ b∈B, ((1:ℚ)/b-charge n b)

theorem upper_completion {n : ℕ} {B A : Finset ℕ} (incl : B⊆A) (hA : A ⊆ Icc 1 n)
    (sep : ∀ a∈A, ∀ b∈A, a≠b → n<a.lcm b) (extra : ∀ a∈A, a∉B → n<3*a) :
    (∑ a∈A,(1:ℚ)/a) ≤ value n B := by
  let e (a : ℕ) := (1:ℚ)/a-charge n a
  have z : (∑ a∈A \ B,e a)≤0 := by
    apply sum_nonpos
    intro a ha
    obtain ⟨h,out⟩ := mem_sdiff.mp ha
    have p := mem_Icc.mp (hA h)
    exact sub_nonpos.mpr (shallow_paid p.1 p.2 (extra a h out))
  have part := sum_sdiff incl (f:=e)
  have all : (∑ a∈A,e a)=(∑ a∈A,(1:ℚ)/a) - ∑ a∈A,charge n a := sum_sub_distrib ..
  change (∑ a∈A,(1:ℚ)/a) ≤ price n+∑ a∈B,e a
  linarith [charge_capacity A hA sep]

#print axioms doubled_balance
#print axioms vacancy_balance
#print axioms upper_completion

end Erdos542Packing.VacantStrip
