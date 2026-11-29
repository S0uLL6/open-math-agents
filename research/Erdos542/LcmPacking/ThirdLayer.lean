module
public import OptimalTail

public section
open Finset
namespace Erdos542Packing.ThirdLayer
open QuotientProfile JointLevels ParityStrip VacantStrip

@[expose] def candidates (n : ℕ) (B : Finset ℕ) :=
  (Ioc (n/4) (n/3)).filter (fun a => a%2=1 ∧ ∀ b∈B, ¬b∣2*a ∧ ¬b∣3*a)
@[expose] def enlarge (n : ℕ) (B : Finset ℕ) := B ∪ candidates n B
@[expose] def optimum (n : ℕ) (B : Finset ℕ) := OptimalTail.completion n (enlarge n B)
@[expose] def score (n : ℕ) (B : Finset ℕ) : ℚ :=
  value n B + (1/6:ℚ)*(∑ a∈candidates n B,(1:ℚ)/a)

private theorem bounds {n a : ℕ} {B : Finset ℕ} (h : a∈candidates n B) :
    0<a ∧ n<4*a ∧ 3*a≤n ∧ n/a=3 ∧ a%2=1 := by
  have e := mem_Ioc.mp (mem_filter.mp h).1
  have p : 0<a := by omega
  have lo : 3≤n/a := (Nat.le_div_iff_mul_le p).mpr (by omega)
  have up : n/a<4 := (Nat.div_lt_iff_lt_mul p).mpr (by omega)
  exact ⟨p,by omega,by omega,by omega,(mem_filter.mp h).2.1⟩

private theorem three_multiples {n a m : ℕ} (shallow : n<4*a) (pos : 0<m) (hi : m≤n)
    (d : a∣m) : m=a ∨ m=2*a ∨ m=3*a := by
  obtain ⟨h,rfl⟩ := d
  have hp : h≠0 := by intro zero; simp [zero] at pos
  have hlt : h<4 := by
    by_contra! four
    have bad := Nat.mul_le_mul_left a four
    rw [Nat.mul_comm a 4] at bad
    omega
  rcases (by omega : h=1 ∨ h=2 ∨ h=3) with rfl|rfl|rfl <;> simp [Nat.mul_comm]

private theorem sep_from {n a b : ℕ} {B : Finset ℕ} (ha : a∈candidates n B)
    (hb : b∈B) (bp : 0<b) : n<b.lcm a := by
  by_contra! small
  have e := bounds ha
  have forms := three_multiples e.2.1 (Nat.lcm_pos bp e.1) small (Nat.dvd_lcm_right b a)
  have avoid := (mem_filter.mp ha).2.2 b hb
  have db := Nat.dvd_lcm_left b a
  rcases forms with x|x|x <;> rw [x] at db
  · exact avoid.1 (dvd_trans db (dvd_mul_left a 2))
  · exact avoid.1 db
  · exact avoid.2 db

private theorem disjoint (n : ℕ) (B : Finset ℕ) : Disjoint B (candidates n B) := by
  apply disjoint_left.mpr
  intro a hb ha
  exact ((mem_filter.mp ha).2.2 a hb).1 (dvd_mul_left a 2)

theorem enlarge_valid {n : ℕ} {B : Finset ℕ} (hB : B⊆Icc 1 n)
    (sep : ∀ a∈B, ∀ b∈B, a≠b → n<a.lcm b) :
    enlarge n B⊆Icc 1 n ∧ ∀ a∈enlarge n B, ∀ b∈enlarge n B, a≠b → n<a.lcm b := by
  have valid : enlarge n B⊆Icc 1 n := union_subset hB (fun a ha => by
    have e := bounds ha
    exact mem_Icc.mpr ⟨by omega,by omega⟩)
  refine ⟨valid,?_⟩
  intro a ha b hb ne
  rcases mem_union.mp ha with ab|ac <;> rcases mem_union.mp hb with bb|bc
  · exact sep a ab b bb ne
  · exact sep_from bc ab (mem_Icc.mp (hB ab)).1
  · rw [Nat.lcm_comm]; exact sep_from ac bb (mem_Icc.mp (hB bb)).1
  · by_contra! small
    have e := bounds ac
    have f := bounds bc
    have pos := Nat.lcm_pos e.1 f.1
    have x := three_multiples e.2.1 pos small (Nat.dvd_lcm_left a b)
    have y := three_multiples f.2.1 pos small (Nat.dvd_lcm_right a b)
    omega

private theorem odd_gain {n a : ℕ} (q : n/a=3) (odd : a%2=1) :
    (1:ℚ)/a-charge n a=(1/6:ℚ)*(1/a) := by
  rw [odd_excess odd,q,show price 3=5/6 by decide +kernel]
  ring

private theorem even_gain {n a : ℕ} (ap : 0<a) (q : n/a=3) (even : a%2=0) :
    (1:ℚ)/a-charge n a= -(1/6:ℚ)*(1/a) := by
  let d := a/2
  have dp : 0<d := by dsimp [d]; omega
  have mul : d*2=a := by dsimp [d]; omega
  have quo : n/d/2=3 := by rw [Nat.div_div_eq_div_mul,mul,q]
  have band : stripMass (n/d)=1/3 := by
    rcases (by omega : n/d=6 ∨ n/d=7) with h|h <;> rw [h] <;> decide +kernel
  rw [charge,q,show top 3=5/6 by decide +kernel,reduced,if_pos even]
  change (1:ℚ)/a-((5/6)/a+(stripMass (n/d)/d)/2)=_
  rw [band,←mul,Nat.cast_mul,Nat.cast_ofNat]
  have nonzero : (d:ℚ)≠0 := by exact_mod_cast dp.ne'
  field_simp
  ring

theorem extra {n a : ℕ} {B : Finset ℕ} (h : a∈optimum n B) (out : a∉B) : n<4*a := by
  by_cases e : a∈enlarge n B
  · exact (bounds ((mem_union.mp e).resolve_left out)).2.1
  · have small := OptimalTail.other_shallow h e
    omega

theorem contains (n : ℕ) (B : Finset ℕ) : B⊆optimum n B :=
  subset_trans subset_union_left (OptimalTail.contains n _)

theorem attains {n : ℕ} {B : Finset ℕ} (hB : B⊆Icc 1 n)
    (sep : ∀ a∈B, ∀ b∈B, a≠b → n<a.lcm b) :
    (∑ a∈optimum n B,(1:ℚ)/a)=score n B := by
  have e := enlarge_valid hB sep
  rw [optimum,OptimalTail.attains e.1 e.2,score,value,value,enlarge,sum_union (disjoint n B),add_assoc]
  congr 1
  congr 1
  rw [mul_sum]
  apply sum_congr rfl
  intro a ha
  have p := bounds ha
  exact odd_gain p.2.2.2.1 p.2.2.2.2

theorem upper {n : ℕ} {A B : Finset ℕ} (incl : B⊆A) (hA : A⊆Icc 1 n)
    (sep : ∀ a∈A, ∀ b∈A, a≠b → n<a.lcm b) (small : ∀ a∈A, a∉B → n<4*a) :
    (∑ a∈A,(1:ℚ)/a) ≤ score n B := by
  let gain (a : ℕ) := (1:ℚ)/a-charge n a
  let C := candidates n B
  let D := A \ B
  have z : (∑ a∈D,gain a)≤(1/6:ℚ)*(∑ a∈C,(1:ℚ)/a) := by
    calc
      _ ≤ ∑ a∈D, if a∈C then (1/6:ℚ)*(1/a) else 0 := by
        apply sum_le_sum
        intro a ha
        obtain ⟨aa,out⟩ := mem_sdiff.mp ha
        have p := mem_Icc.mp (hA aa)
        by_cases c : a∈C
        · rw [if_pos c]
          have v := bounds c
          exact (odd_gain v.2.2.2.1 v.2.2.2.2).le
        rw [if_neg c]
        by_cases short : n<3*a
        · exact sub_nonpos.mpr (shallow_paid p.1 p.2 short)
        have four := small a aa out
        have lo : 3≤n/a := (Nat.le_div_iff_mul_le p.1).mpr (by omega)
        have hi : n/a<4 := (Nat.div_lt_iff_lt_mul p.1).mpr four
        have even : a%2=0 := by
          by_contra! odd
          apply c
          apply mem_filter.mpr
          refine ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,by omega,?_⟩
          intro b hb
          have ne : a≠b := by rintro rfl; exact out hb
          have strict := sep a aa b (incl hb) ne
          have prevent (k : ℕ) (kp : 0<k) (kn : k*a≤n) : ¬b∣k*a := by
            intro db
            have h := Nat.le_of_dvd (Nat.mul_pos kp p.1) (Nat.lcm_dvd (dvd_mul_left a k) db)
            omega
          exact ⟨prevent 2 (by decide) (by omega),prevent 3 (by decide) (by omega)⟩
        change (1:ℚ)/a-charge n a≤0
        rw [even_gain p.1 (by omega) even]
        exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)
      _ = ∑ a∈D.filter (fun a => a∈C),(1/6:ℚ)*(1/a) := (sum_filter ..).symm
      _ ≤ ∑ a∈C,(1/6:ℚ)*(1/a) := sum_le_sum_of_subset_of_nonneg
        (fun _ h => (mem_filter.mp h).2) (fun _ _ _ => by positivity)
      _ = _ := (mul_sum ..).symm
  have part := sum_sdiff incl (f:=gain)
  change (∑ a∈D,gain a)+(∑ a∈B,gain a)=∑ a∈A,gain a at part
  have all : (∑ a∈A,gain a)=(∑ a∈A,(1:ℚ)/a)-∑ a∈A,charge n a := sum_sub_distrib ..
  change (∑ a∈A,(1:ℚ)/a) ≤ price n+(∑ a∈B,gain a)+(1/6:ℚ)*(∑ a∈C,(1:ℚ)/a)
  linarith [charge_capacity A hA sep]

#print axioms enlarge_valid
#print axioms attains
#print axioms upper

end Erdos542Packing.ThirdLayer
