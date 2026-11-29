module
public import OddQuotients

public section
open Finset
namespace Erdos542Packing.HalfLevel
open QuotientProfile DistinctLevels JointLevels ParityStrip OddQuotients

@[expose] def narrow (j t : ℕ) : ℚ :=
  if t=9 then 1/6 else if j=6 then 1/60 else if t=21 then 1/50 else 0

private theorem narrow_price {j t : ℕ} (jp : 0<j) (rep : t=2*j ∨ t=2*j+1) :
    1-narrow j t ≤ top j + stripMass t := by
  by_cases four : j=4
  · subst j
    rcases rep with rfl|rfl <;> decide +kernel
  by_cases ten : j=10
  · subst j
    rcases rep with rfl|rfl <;> decide +kernel
  have eqn : narrow j t=allowance j := by
    simp [narrow,allowance,four,ten,show t≠9 by omega,show t≠21 by omega]
  rw [eqn]
  exact even_budget jp rep

private theorem narrow_excess {n a : ℕ} (ap : 0<a) (an : a≤n) (even : a%2=0) :
    (1:ℚ)/a-charge n a ≤ narrow (n/a) ((2*n)/a)/a := by
  let d := a/2
  have two : d*2=a := by dsimp [d]; omega
  have twol : 2*d=a := by omega
  have t : (2*n)/a=n/d := by
    calc (2*n)/a = (2*n)/(2*d) := by rw [twol]
      _ = _ := Nat.mul_div_mul_left n d (by decide : 0<2)
  have h : (n/d)/2=n/a := by rw [Nat.div_div_eq_div_mul,two]
  have jp : 0<n/a := (Nat.le_div_iff_mul_le ap).mpr (by simpa using an)
  have row' := narrow_price jp (by omega : n/d=2*(n/a) ∨ n/d=2*(n/a)+1)
  have dq : (d:ℚ)*2=a := by exact_mod_cast two
  have aq : (0:ℚ)<a := by exact_mod_cast ap
  rw [t,charge,reduced,if_pos even]
  change (1:ℚ)/a-(top (n/a)/a+(stripMass (n/d)/d)/2)≤_
  rw [div_div,dq,←add_div,←sub_div]
  exact div_le_div_of_nonneg_right (by linarith) aq.le

private theorem half_mass {n k : ℕ} (hn : 1000000≤n) (kp : 0<k) (ku : k≤21)
    (A : Finset ℕ) (hA : A ⊆ Icc 1 n) :
    (∑ a ∈ row (2*n) k (parity A 0),(1:ℚ)/a) ≤ 1/(2*(k:ℚ))+1/1000 := by
  let B := row (2*n) k A
  have loc : B⊆Icc 1 (2*n) := by
    intro a ha
    have e := mem_Icc.mp (hA (mem_filter.mp ha).1)
    exact mem_Icc.mpr ⟨e.1,by omega⟩
  have large (a : ℕ) (ha : a∈B) : 2*n<a*a := by
    obtain ⟨mem,eqn⟩ := mem_filter.mp ha
    have ap := (mem_Icc.mp (hA mem)).1
    have hi : 2*n<(k+1)*a := (Nat.div_lt_iff_lt_mul ap).mp (by omega : (2*n)/a<k+1)
    have bound := Nat.mul_le_mul_right a (by omega : k+1≤22)
    have a22 : 22≤a := by omega
    exact hi.trans_le (bound.trans (Nat.mul_le_mul_right a a22))
  have eqn : row (2*n) k (parity B 0) =row (2*n) k (parity A 0) := by
    ext a
    simp [B,row,parity,and_assoc,and_left_comm,and_comm]
  rw [←eqn]
  exact parity_mass (by omega) kp B loc large 0

/-- The exceptional even deficits are confined to the two half-rows 9 and 21 and the sixth row. -/
theorem even_deficit {n : ℕ} (hn : 1000000≤n) (A : Finset ℕ) (hA : A ⊆ Icc 1 n)
    (large : ∀ a∈A, n<a*a) :
    (∑ a∈parity A 0, ((1:ℚ)/a-charge n a)) ≤ 114/10000 := by
  let E := parity A 0
  have cost : (∑ a∈E, ((1:ℚ)/a-charge n a)) ≤
      (1/6:ℚ)*(∑ a∈row (2*n) 9 E,(1:ℚ)/a) +
      (1/60:ℚ)*(∑ a∈row n 6 E,(1:ℚ)/a) +
      (1/50:ℚ)*(∑ a∈row (2*n) 21 E,(1:ℚ)/a) := by
    simp only [row,sum_filter,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro a ha
    obtain ⟨am,even⟩ := mem_filter.mp ha
    have bounds := mem_Icc.mp (hA am)
    apply (narrow_excess bounds.1 bounds.2 even).trans
    unfold narrow
    have q : (0:ℚ)≤a := by positivity
    split_ifs <;> ring_nf <;> nlinarith [inv_nonneg.mpr q]
  have nine := half_mass hn (by decide : 0<9) (by decide) A hA
  have six := parity_mass hn (by decide : 0<6) A hA large 0
  have more := half_mass hn (by decide : 0<21) (by decide) A hA
  change (∑ a ∈ row (2*n) 9 E,(1:ℚ)/a) ≤ _ at nine
  change (∑ a ∈ row n 6 E,(1:ℚ)/a) ≤ _ at six
  change (∑ a ∈ row (2*n) 21 E,(1:ℚ)/a) ≤ _ at more
  change (∑ a∈E, ((1:ℚ)/a-charge n a)) ≤ 114/10000
  norm_num only [Nat.cast_ofNat] at nine six more
  linarith

theorem odd_budget {n : ℕ} (hn : 1000000≤n) (A : Finset ℕ) (hA : A ⊆ Icc 1 n)
    (sep : ∀ a∈A, ∀ b∈A, a≠b → n<a.lcm b) (large : ∀ a∈A, n<a*a) :
    (∑ a∈A,(1:ℚ)/a) ≤ 9124/10000 + ∑ a∈parity A 1, (1-price (n/a))/a := by
  have hh := parity_split n A
  have oe : (∑ a∈parity A 1, ((1:ℚ)/a-charge n a)) =
      ∑ a∈parity A 1, (1-price (n/a))/a := by
    apply sum_congr rfl
    intro a ha
    exact odd_excess (mem_filter.mp ha).2
  rw [oe] at hh
  linarith [even_deficit hn A hA large,(charge_capacity A hA sep).trans (refined_price_budget hn)]

#print axioms even_deficit
#print axioms odd_budget

end Erdos542Packing.HalfLevel
