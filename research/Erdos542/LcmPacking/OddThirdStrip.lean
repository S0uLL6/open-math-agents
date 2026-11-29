module
public import ThirdLayer

public section
open Finset
namespace Erdos542Packing.OddThirdStrip
open QuotientProfile JointLevels ParityStrip ThirdLayer

@[expose] def band (j : ℕ) := (Ioc (j/4) (j/3)).filter (fun a => a%2=1)
@[expose] def mass (j : ℕ) : ℚ := ∑ a∈band j,(1:ℚ)/a
@[expose] def adjusted (j : ℕ) : ℚ := price j + mass j/6

private theorem subset (j : ℕ) : band j ⊆ Icc 1 j := by
  intro a h
  have e := mem_Ioc.mp (mem_filter.mp h).1
  exact mem_Icc.mpr ⟨by omega,by omega⟩

private theorem restrict_sum (j : ℕ) (f : ℕ→ℚ) :
    (∑ a∈Icc 1 j,if a∈band j then f a else 0)=∑ a∈band j,f a := by
  rw [←sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (subset j)]

private theorem row_mass {n a : ℕ} (ap : 0<a) (odd : a%2=1) :
    mass (n/a)/a = ∑ m∈band n, if a∣m then (1:ℚ)/m else 0 := by
  let w (m : ℕ) : ℚ := if m∈band n then 1/m else 0
  have tests (k : ℕ) : k∈band (n/a) ↔ k*a∈band n := by
    simp only [band,mem_filter,mem_Ioc]
    have parity : (k*a)%2=k%2 := by rw [Nat.mul_mod,odd,Nat.mul_one,Nat.mod_mod]
    rw [parity]
    have low : n/a/4<k ↔ n/4<k*a := by
      rw [Nat.div_lt_iff_lt_mul (by decide : 0<4),Nat.div_lt_iff_lt_mul ap,
          Nat.div_lt_iff_lt_mul (by decide : 0<4),Nat.mul_right_comm]
    have high : k≤n/a/3 ↔ k*a≤n/3 := by
      rw [Nat.le_div_iff_mul_le (by decide : 0<3),Nat.le_div_iff_mul_le ap,
          Nat.le_div_iff_mul_le (by decide : 0<3),Nat.mul_right_comm]
    rw [low,high]
  have first : mass (n/a)/a=∑ k∈Icc 1 (n/a),w (k*a) := by
    rw [mass,←restrict_sum (n/a),div_eq_mul_inv,sum_mul]
    apply sum_congr rfl
    intro k _
    dsimp only [w]
    by_cases h : k∈band (n/a)
    · rw [if_pos h,if_pos ((tests k).mp h),Nat.cast_mul]
      simp [div_eq_mul_inv,mul_comm]
    · rw [if_neg h,if_neg (fun used => h ((tests k).mpr used)),zero_mul]
  rw [first,weighted_multiples n a ap,←restrict_sum n]
  apply sum_congr rfl
  intro m _
  dsimp only [w]
  split_ifs <;> rfl

/-- Odd deep denominators exclude at least their direct multiples in the third layer. -/
theorem shared_capacity {n : ℕ} {B : Finset ℕ} (hB : B⊆Icc 1 n)
    (sep : ∀ a∈B, ∀ b∈B, a≠b → n<a.lcm b) (odd : ∀ b∈B,b%2=1) :
    (∑ b∈B,mass (n/b)/b)+(∑ a∈candidates n B,(1:ℚ)/a)≤mass n := by
  have incl : candidates n B⊆band n := fun a h => mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.1⟩
  have jobs := sum_congr rfl (fun a ha => row_mass (n:=n) (mem_Icc.mp (hB ha)).1 (odd a ha))
  have frozen : (∑ a∈candidates n B,(1:ℚ)/a) =
      ∑ a∈band n, if a∈candidates n B then (1:ℚ)/a else 0 := by
    rw [←sum_filter,filter_mem_eq_inter,inter_eq_right.mpr incl]
  rw [jobs,sum_comm,frozen,←sum_add_distrib]
  apply sum_le_sum
  intro m hm
  have t := mem_Icc.mp (subset n hm)
  by_cases hit : ∃ b∈B, b∣m
  · obtain ⟨b,hb,div⟩ := hit
    have taken : m∉candidates n B := fun c => ((mem_filter.mp c).2.2 b hb).1 (dvd_trans div (dvd_mul_left m 2))
    rw [if_neg taken,add_zero,sum_eq_single_of_mem b hb,if_pos div]
    intro a ha diff
    apply if_neg
    intro dvd
    exact (not_lt_of_ge ((Nat.le_of_dvd t.1 (Nat.lcm_dvd dvd div)).trans t.2)) (sep a ha b hb diff)
  · have zero : (∑ b∈B, if b∣m then (1:ℚ)/m else 0)=0 :=
      sum_eq_zero (fun b hb => if_neg (fun dvd => hit ⟨b,hb,dvd⟩))
    rw [zero,zero_add]
    split_ifs
    · rfl
    · positivity

theorem mass_upper {n : ℕ} (hn : 1000000≤n) : mass n≤1/6+1/1000 := by
  let A := band n
  have large (a : ℕ) (ha : a∈A) : n<a*a := by
    have e := mem_Ioc.mp (mem_filter.mp ha).1
    have mul := Nat.mul_le_mul_right a (show 4≤a by omega)
    omega
  have exactrow : DistinctLevels.row n 3 (parity A 1)=A := by
    ext a
    constructor
    · intro h; exact (mem_filter.mp (mem_filter.mp h).1).1
    · intro h
      have f := mem_filter.mp h
      have e := mem_Ioc.mp f.1
      have p : 0<a := by omega
      have lo : 3≤n/a := (Nat.le_div_iff_mul_le p).mpr (by omega)
      have hi : n/a<4 := (Nat.div_lt_iff_lt_mul p).mpr (by omega)
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨h,f.2⟩,by omega⟩
  have h := parity_mass hn (by decide : 0<3) A (subset n) large 1
  rw [exactrow] at h
  norm_num only [Nat.cast_ofNat] at h
  change (∑ a∈A,(1:ℚ)/a)≤1/6+1/1000
  linarith

#print axioms shared_capacity
#print axioms mass_upper

end Erdos542Packing.OddThirdStrip
