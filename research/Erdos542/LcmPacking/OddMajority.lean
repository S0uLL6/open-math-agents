module
public import PairedLevels

public section
open Finset
namespace Erdos542Packing.OddMajority
open QuotientProfile DistinctLevels JointLevels ParityStrip OddQuotients HalfLevel BandScores PairedLevels

/-- Quotient six is the only potentially active class whose excess exceeds one sixth. -/
theorem far_price {j : ℕ} (hj : 7≤j) : (5/6:ℚ)≤price j := by
  by_cases small : j≤39
  · exact (by decide +kernel : ∀ j ∈ Icc 7 39, (5/6:ℚ)≤price j) j (mem_Icc.mpr ⟨hj,small⟩)
  have hjtop : (17/25:ℚ)≤top j := (show (17/25:ℚ)≤top 40 by decide +kernel).trans
    (even_lower (k:=20) (by omega))
  have jp : (0:ℚ)<j := by exact_mod_cast (by omega : 0<j)
  have band : (23/75:ℚ) ≤ stripMass j := by
    calc
      (23/75:ℚ) ≤ ((strip j).card:ℚ)*(2/j) := by
        rw [← mul_div_assoc,le_div_iff₀ jp]
        have hc : 23*j ≤ 150*(strip j).card := by rw [strip,Nat.card_Ioc]; omega
        have hq : 23*(j:ℚ) ≤ 150*((strip j).card:ℚ) := by exact_mod_cast hc
        linarith
      _ = ∑ _ ∈ strip j, (2:ℚ)/j := by rw [sum_const,nsmul_eq_mul]
      _ ≤ _ := by
        apply sum_le_sum
        intro a ha
        have e := mem_Ioc.mp ha
        have aq : (0:ℚ)<a := by exact_mod_cast (by omega : 0<a)
        rw [div_le_div_iff₀ jp aq]
        have h : 2*(a:ℚ) ≤ j := by exact_mod_cast (by omega : 2*a≤j)
        linarith
  unfold price
  linarith

private theorem allowance (j : ℕ) (jp : 0<j) :
    1-price j ≤ (if 3≤j ∧ j≠5 then (1/6:ℚ) else 0) + (if j=6 then (1/20:ℚ) else 0) := by
  by_cases high : 7≤j
  · rw [if_pos (by omega),if_neg (by omega),add_zero]
    linarith [far_price high]
  exact (by decide +kernel : ∀ j∈Icc 1 6,
    1-price j ≤ (if 3≤j ∧ j≠5 then (1/6:ℚ) else 0) + (if j=6 then (1/20:ℚ) else 0))
    j (mem_Icc.mpr ⟨jp,by omega⟩)

/-- More than one half of reciprocal mass must lie in active odd denominators. -/
theorem active_odd_half {n : ℕ} (hn : 1000000≤n) (A : Finset ℕ) (hA : A ⊆ Icc 1 n)
    (sep : ∀ a∈A, ∀ b∈A, a≠b → n<a.lcm b) (large : ∀ a∈A, n<a*a)
    (failure : (((Icc 1 n).filter (fun m => ∀ a∈A, ¬ a ∣ m)).card:ℚ) <
      ∑ a∈A, ((n%a:ℕ):ℚ)/a) :
    (1/2:ℚ) < ∑ a∈activeOdd n A,(1:ℚ)/a := by
  have gt : 1 < ∑ a∈A, (1:ℚ)/a := by
    by_contra! small
    exact (not_lt_of_ge (loss_of_sum_le_one A hA sep small)) failure
  have odd : (∑ a∈parity A 1, (1-price (n/a))/a) ≤
      (1/6:ℚ)*(∑ a∈activeOdd n A,(1:ℚ)/a) +
      (1/20:ℚ)*(∑ a∈row n 6 (parity A 1),(1:ℚ)/a) := by
    rw [activeOdd,row,sum_filter,sum_filter,mul_sum,mul_sum,←sum_add_distrib]
    apply sum_le_sum
    intro a ha
    have e := mem_Icc.mp (hA (mem_filter.mp ha).1)
    have jp : 0<n/a := (Nat.le_div_iff_mul_le e.1).mpr (by simpa using e.2)
    have p := div_le_div_of_nonneg_right (allowance (n/a) jp) (show 0≤(a:ℚ) by positivity)
    by_cases active : 3≤n/a ∧ n/a≠5
    all_goals first | rw [if_pos active] at p ⊢ | rw [if_neg active] at p ⊢
    all_goals by_cases six : n/a=6
    all_goals first | rw [if_pos six] at p ⊢ | rw [if_neg six] at p ⊢
    all_goals ring_nf at p ⊢; exact p
  have six := parity_mass hn (by decide : 0<6) A hA large 1
  norm_num only [Nat.cast_ofNat] at six
  linarith [odd_budget hn A hA sep large]

/-- The high odd quotients themselves must carry positive reciprocal mass. -/
theorem high_odd_mass {n : ℕ} (hn : 1000000≤n) (A : Finset ℕ) (hA : A ⊆ Icc 1 n)
    (sep : ∀ a∈A, ∀ b∈A, a≠b → n<a.lcm b) (large : ∀ a∈A, n<a*a)
    (failure : (((Icc 1 n).filter (fun m => ∀ a∈A, ¬ a ∣ m)).card:ℚ) <
      ∑ a∈A, ((n%a:ℕ):ℚ)/a) :
    (339/2500:ℚ) < ∑ a∈(parity A 1).filter (fun a => 7≤n/a),(1:ℚ)/a := by
  have gt : 1 < ∑ a∈A, (1:ℚ)/a := by
    by_contra! small
    exact (not_lt_of_ge (loss_of_sum_le_one A hA sep small)) failure
  have odd : (∑ a∈parity A 1, (1-price (n/a))/a) ≤
      coreMass n A + (1/6:ℚ)*(∑ a∈(parity A 1).filter (fun a => 7≤n/a),(1:ℚ)/a) := by
    rw [coreMass,sum_filter,mul_sum,←sum_add_distrib]
    apply sum_le_sum
    intro a ha
    have e := mem_Icc.mp (hA (mem_filter.mp ha).1)
    have jp : 0<n/a := (Nat.le_div_iff_mul_le e.1).mpr (by simpa using e.2)
    have aq : (0:ℚ)≤a := by positivity
    by_cases far : 7≤n/a
    · rw [if_pos far,weight,coefficient,if_neg (by omega),if_neg (by omega),zero_div,zero_add,mul_one_div]
      exact div_le_div_of_nonneg_right (by linarith [far_price far]) aq
    · rw [if_neg far,mul_zero,add_zero,weight]
      have tab : ∀ j∈Icc 1 6, 1-price j≤coefficient j := by decide +kernel
      exact div_le_div_of_nonneg_right (tab _ (mem_Icc.mpr ⟨jp,by omega⟩)) aq
  linarith [odd_budget hn A hA sep large,coupled_core hn A hA sep large]

#print axioms far_price
#print axioms active_odd_half
#print axioms high_odd_mass

end Erdos542Packing.OddMajority
