module
public import OddThirdStrip

public section
open Finset
namespace Erdos542Packing.AdjustedPrice
open QuotientProfile JointLevels OddThirdStrip

private theorem upper_band {j : ℕ} (jp : 0<j) :
    ((strip j).card:ℚ)*(2/j)+((Ioc (j/3) (5*j/12)).card:ℚ)*(2/(5*j))≤stripMass j := by
  let S := strip j
  let I := Ioc (j/3) (5*j/12)
  have incl : I⊆S := by
    intro a ha
    have e := mem_Ioc.mp ha
    exact mem_Ioc.mpr ⟨e.1,by omega⟩
  have jq : (0:ℚ)<j := by exact_mod_cast jp
  have card (B : Finset ℕ) (v : ℚ) : (B.card:ℚ)*v=∑ _∈B,v := by rw [sum_const,nsmul_eq_mul]
  have subset_sum : (∑ _∈I,2/(5*(j:ℚ))) =
      ∑ a∈S, if a∈I then (2/(5*(j:ℚ))) else 0 := by
    rw [←sum_filter,filter_mem_eq_inter,inter_eq_right.mpr incl]
  change (S.card:ℚ)*(2/j)+(I.card:ℚ)*(2/(5*j))≤∑ a∈S,(1:ℚ)/a
  rw [card,card,subset_sum,←sum_add_distrib]
  apply sum_le_sum
  intro a ha
  have e := mem_Ioc.mp ha
  have aq : (0:ℚ)<a := by exact_mod_cast (by omega : 0<a)
  by_cases i : a∈I
  · rw [if_pos i,show (2:ℚ)/j+2/(5*j)=12/(5*j) by field_simp; ring]
    rw [div_le_div_iff₀ (by positivity : (0:ℚ)<5*j) aq]
    have h := mem_Ioc.mp i
    have r : 12*(a:ℚ)≤5*j := by exact_mod_cast (by omega : 12*a≤5*j)
    linarith
  · rw [if_neg i,add_zero,div_le_div_iff₀ jq aq]
    have r : 2*(a:ℚ)≤j := by exact_mod_cast (by omega : 2*a≤j)
    linarith

private theorem odd_card (j : ℕ) :
    (Ioc (j/8) (j/6-1)).card≤(band j).card := by
  let I := Ioc (j/8) (j/6-1)
  have into : I.image (fun k=>2*k+1)⊆band j := by
    intro a h
    obtain ⟨k,hk,rfl⟩ := mem_image.mp h
    have e := mem_Ioc.mp hk
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,by omega⟩
  have c := card_le_card into
  rw [card_image_of_injective (f:=fun k : ℕ => 2*k+1) I (by intro x y eq; dsimp only at eq; omega)] at c
  exact c

private theorem lower_band {j : ℕ} (jp : 0<j) :
    ((band j).card:ℚ)*(3/j)≤mass j := by
  rw [mass,←nsmul_eq_mul,←sum_const]
  apply sum_le_sum
  intro a ha
  have e := mem_Ioc.mp (mem_filter.mp ha).1
  have ap : 0<a := by omega
  rw [div_le_div_iff₀ (by exact_mod_cast jp : (0:ℚ)<j) (by exact_mod_cast ap : (0:ℚ)<a)]
  exact_mod_cast (by omega : 3*a≤1*j)

private theorem large {j : ℕ} (big : 100≤j) : (7/8:ℚ)≤adjusted j := by
  have t : (687/1000:ℚ)≤top j := (show (687/1000:ℚ)≤top 100 by decide +kernel).trans
    (even_lower (k:=50) (by omega))
  have cardinal : 188*j ≤ 1000*(strip j).card + 200*(Ioc (j/3) (5*j/12)).card + 500*(band j).card := by
    have h := odd_card j
    rw [Nat.card_Ioc] at h
    rw [strip,Nat.card_Ioc,Nat.card_Ioc]
    omega
  have cq : 188*(j:ℚ)≤1000*((strip j).card:ℚ)+
      200*((Ioc (j/3) (5*j/12)).card:ℚ)+500*((band j).card:ℚ) := by exact_mod_cast cardinal
  have jq : (0:ℚ)<j := by exact_mod_cast (by omega : 0<j)
  have s := upper_band (j:=j) (by omega)
  have h := lower_band (j:=j) (by omega)
  field_simp [jq.ne'] at s h
  have htotal : (188/1000:ℚ)*j≤(stripMass j/2 + mass j/6)*j := by linarith
  have small : (188/1000:ℚ)≤stripMass j/2 + mass j/6 :=
    le_of_mul_le_mul_right htotal jq
  unfold adjusted price
  linarith

/-- After charging forbidden odd third-level multiples, the only exceptional high index is 12. -/
theorem adjusted_price {j : ℕ} (hj : 7≤j) (ne : j≠12) : (7/8:ℚ)≤adjusted j := by
  by_cases big : 100≤j
  · exact large big
  have a : ∀ i∈Icc 7 29, i=12 ∨ (7/8:ℚ)≤adjusted i := by decide +kernel
  have b : ∀ i∈Icc 30 49, (7/8:ℚ)≤adjusted i := by decide +kernel
  have c : ∀ i∈Icc 50 69, (7/8:ℚ)≤adjusted i := by decide +kernel
  have d : ∀ i∈Icc 70 84, (7/8:ℚ)≤adjusted i := by decide +kernel
  have e : ∀ i∈Icc 85 99, (7/8:ℚ)≤adjusted i := by decide +kernel
  by_cases one : j≤29
  · exact (a j (mem_Icc.mpr ⟨hj,one⟩)).resolve_left ne
  by_cases two : j≤49
  · exact b j (mem_Icc.mpr ⟨by omega,two⟩)
  by_cases three : j≤69
  · exact c j (mem_Icc.mpr ⟨by omega,three⟩)
  by_cases four : j≤84
  · exact d j (mem_Icc.mpr ⟨by omega,four⟩)
  exact e j (mem_Icc.mpr ⟨by omega,by omega⟩)

#print axioms adjusted_price

end Erdos542Packing.AdjustedPrice
