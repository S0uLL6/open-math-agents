module
public import BandScores

public section
open Finset
namespace Erdos542Packing.PairedLevels
open QuotientProfile DistinctLevels JointLevels ParityStrip OddQuotients HalfLevel BandScores

/-- Odd parameters at which the third, fourth and sixth quotient classes share a multiple. -/
@[expose] def window (n : ℕ) := (Ioc (n/21) (n/18)).filter (fun t => t%2=1)
@[expose] def host (n : ℕ) := (Icc 1 n).filter (fun a => n<a*a)

private theorem ends {n t : ℕ} (ht : t∈window n) :
    0<t ∧ 18*t≤n ∧ n<21*t ∧ t%2=1 := by
  have h := mem_filter.mp ht
  have e := mem_Ioc.mp h.1
  exact ⟨by omega,by omega,by omega,h.2⟩

private theorem quotients {n t : ℕ} (ht : t∈window n) :
    n/(3*t)=6 ∧ (n/(5*t)=3 ∨ n/(5*t)=4) := by
  have e := ends ht
  have three : 0<3*t := by omega
  have five : 0<5*t := by omega
  have l3 : 6≤n/(3*t) := (Nat.le_div_iff_mul_le three).mpr (by omega)
  have h3 : n/(3*t)<7 := (Nat.div_lt_iff_lt_mul three).mpr (by omega)
  have l5 : 3≤n/(5*t) := (Nat.le_div_iff_mul_le five).mpr (by omega)
  have h5 : n/(5*t)<5 := (Nat.div_lt_iff_lt_mul five).mpr (by omega)
  omega

theorem pair_conflict {n t : ℕ} (ht : t∈window n) (A : Finset ℕ)
    (sep : ∀ a∈A, ∀ b∈A, a≠b → n<a.lcm b) :
    ¬(3*t∈A ∧ 5*t∈A) := by
  intro both
  have e := ends ht
  have dvd := Nat.lcm_dvd (show 3*t ∣ 15*t from ⟨5,by ring⟩)
    (show 5*t ∣ 15*t from ⟨3,by ring⟩)
  have small := Nat.le_of_dvd (by omega : 0<15*t) dvd
  have high := sep (3*t) both.1 (5*t) both.2 (by omega)
  omega

/-- On this window the conflict graph between the two images is exactly a matching. -/
theorem window_collisions {n x y c d : ℕ} (hx : x∈window n) (hy : y∈window n)
    (hc : c=3 ∨ c=5) (hd : d=3 ∨ d=5) : (c*x).lcm (d*y)≤n ↔ x=y := by
  have ex := ends hx
  have ey := ends hy
  constructor
  · intro bounded
    have pos := Nat.lcm_pos (Nat.mul_pos (by omega : 0<c) ex.1) (Nat.mul_pos (by omega : 0<d) ey.1)
    obtain ⟨k,hk⟩ := Nat.dvd_lcm_left (c*x) (d*y)
    obtain ⟨l,hl⟩ := Nat.dvd_lcm_right (c*x) (d*y)
    have left : c*k*x=(c*x).lcm (d*y) := by rw [mul_right_comm c k x,←hk]
    have right : d*l*y=(c*x).lcm (d*y) := by rw [mul_right_comm d l y,←hl]
    have options (r h t : ℕ) (choice : r=3 ∨ r=5) (tp : 0<t) (positive : 0<r*h*t)
        (upper : r*h*t<21*t) :
        r*h=3 ∨ r*h=5 ∨ r*h=6 ∨ r*h=9 ∨ r*h=10 ∨ r*h=12 ∨ r*h=15 ∨ r*h=18 ∨ r*h=20 := by
      have low : 0<r*h := by
        by_contra! zero
        rw [show r*h=0 by omega,zero_mul] at positive
        omega
      have up := (Nat.mul_lt_mul_right tp).mp upper
      rcases choice with rfl|rfl <;> omega
    have one := options c k x hc ex.1 (left ▸ pos) (left ▸ bounded.trans_lt ex.2.2.1)
    have two := options d l y hd ey.1 (right ▸ pos) (right ▸ bounded.trans_lt ey.2.2.1)
    have eq := left.trans right.symm
    rcases one with h|h|h|h|h|h|h|h|h <;> rcases two with i|i|i|i|i|i|i|i|i <;>
      rw [h,i] at eq <;> omega
  · rintro rfl
    have divides (r : ℕ) (h : r=3 ∨ r=5) : r*x ∣ 15*x := by
      rcases h with rfl|rfl
      · exact ⟨5,by ring⟩
      · exact ⟨3,by ring⟩
    exact (Nat.le_of_dvd (by omega : 0<15*x) (Nat.lcm_dvd (divides c hc) (divides d hd))).trans (by omega)

private theorem host_pair {n t : ℕ} (hn : 1000000≤n) (ht : t∈window n) :
    3*t ∈ parity (host n) 1 ∧ 5*t ∈ parity (host n) 1 := by
  have e := ends ht
  have a : 21*t < (3*t)*(3*t) := by
    have p := Nat.mul_le_mul_right (3*t) (show 8≤3*t by omega)
    omega
  have b : 21*t < (5*t)*(5*t) := by
    have p := Nat.mul_le_mul_right (5*t) (show 5≤5*t by omega)
    omega
  constructor
  · exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,by omega⟩,by omega⟩
  · exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,by omega⟩,by omega⟩

private theorem window_mass {n : ℕ} (hn : 1000000≤n) :
    (23/10000:ℚ) ≤ (1/30:ℚ)*(∑ t ∈ window n, (1:ℚ)/t) := by
  let I := Ioc (n/42) (n/36-1)
  have into : I.image (fun k => 2*k+1) ⊆ window n := by
    intro t ht
    obtain ⟨k,hk,rfl⟩ := mem_image.mp ht
    have e := mem_Ioc.mp hk
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,by omega⟩
  have ci := card_le_card into
  rw [card_image_of_injective (f:=fun k : ℕ => 2*k+1) I (by intro x y eq; dsimp only at eq; omega)] at ci
  change (Ioc (n/42) (n/36-1)).card ≤ _ at ci
  rw [Nat.card_Ioc] at ci
  have count : 690*n ≤ 180000*(window n).card := by omega
  have nq : (0:ℚ)<n := by exact_mod_cast (by omega : 0<n)
  have h : (23/10000:ℚ) ≤ (1/30:ℚ)*(((window n).card:ℚ)*(18/n)) := by
    have rat : (690:ℚ)*n ≤ 180000*((window n).card:ℚ) := by exact_mod_cast count
    rw [← mul_div_assoc,← mul_div_assoc,le_div_iff₀ nq]
    linarith
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro t ht
  have e := ends ht
  rw [div_le_div_iff₀ nq (by exact_mod_cast e.1 : (0:ℚ)<t)]
  exact_mod_cast (by omega : 18*t≤1*n)

/-- The forbidden pairs force a loss from the combined full odd capacities of levels 3, 4 and 6. -/
theorem paired_loss {n : ℕ} (hn : 1000000≤n) (A : Finset ℕ) (hA : A ⊆ Icc 1 n)
    (sep : ∀ a∈A, ∀ b∈A, a≠b → n<a.lcm b) (large : ∀ a∈A, n<a*a) :
    coreMass n A + (1/30:ℚ)*(∑ t∈window n,(1:ℚ)/t) ≤ coreMass n (host n) := by
  let H := parity (host n) 1
  let O := parity A 1
  have incl : O⊆H := by
    intro a ha
    have h := mem_filter.mp ha
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hA h.1,large a h.1⟩,h.2⟩
  let f (t : ℕ) := if 3*t∈A then 5*t else 3*t
  have inj : Set.InjOn f (↑(window n)) := by
    intro x hx y hy eq
    have ex := ends hx
    have ey := ends hy
    dsimp only [f] at eq
    split_ifs at eq <;> omega
  have holes : (window n).image f ⊆ H \ O := by
    intro a ha
    obtain ⟨t,ht,rfl⟩ := mem_image.mp ha
    have points := host_pair hn ht
    by_cases three : 3*t∈A
    · have five : 5*t∉A := fun x => pair_conflict ht A sep ⟨three,x⟩
      rw [show f t=5*t by simp [f,three]]
      exact mem_sdiff.mpr ⟨points.2,fun v => five (mem_filter.mp v).1⟩
    · rw [show f t=3*t by simp [f,three]]
      exact mem_sdiff.mpr ⟨points.1,fun v => three (mem_filter.mp v).1⟩
  have lower (t : ℕ) (ht : t∈window n) : (1/30:ℚ)*(1/t) ≤ weight n (f t) := by
    have tq : (0:ℚ)<t := by exact_mod_cast (ends ht).1
    obtain ⟨three,five⟩ := quotients ht
    by_cases chosen : 3*t∈A
    · rw [show f t=5*t by simp [f,chosen],weight,coefficient,if_pos five,Nat.cast_mul]
      push_cast
      field_simp
      norm_num
    · rw [show f t=3*t by simp [f,chosen],weight,coefficient,if_neg (by omega),if_pos three,Nat.cast_mul]
      push_cast
      field_simp
      linarith
  have bound : (1/30:ℚ)*(∑ t∈window n,(1:ℚ)/t) ≤ ∑ a ∈ H \ O, weight n a := by
    calc
      _ = ∑ t ∈ window n, (1/30:ℚ)*(1/t) := mul_sum ..
      _ ≤ ∑ t ∈ window n, weight n (f t) := sum_le_sum lower
      _ = ∑ a ∈ (window n).image f, weight n a := by rw [sum_image inj]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg holes (fun a _ _ => weight_nonneg n a)
  have part := sum_sdiff incl (f:=weight n)
  change (∑ a∈O,weight n a) + _ ≤ ∑ a∈H,weight n a
  linarith

theorem coupled_core {n : ℕ} (hn : 1000000≤n) (A : Finset ℕ) (hA : A ⊆ Icc 1 n)
    (sep : ∀ a∈A, ∀ b∈A, a≠b → n<a.lcm b) (large : ∀ a∈A, n<a*a) :
    coreMass n A ≤ 650/10000 := by
  have cap := (core_bounds hn (host n) (fun _ h => (mem_filter.mp h).1) (fun _ h => (mem_filter.mp h).2)).1
  linarith [paired_loss hn A hA sep large,window_mass hn]

#print axioms window_collisions
#print axioms pair_conflict
#print axioms paired_loss
#print axioms coupled_core

end Erdos542Packing.PairedLevels
