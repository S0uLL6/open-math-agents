module
public import ThirdLayer

public section
open Finset
namespace Erdos542Packing.FourthLayer
open QuotientProfile JointLevels ParityStrip VacantStrip

@[expose] def low (n : ℕ) (B : Finset ℕ) : Finset ℕ :=
  (Ioc (n/5) (n/4)).filter (fun a =>
     (a%2=1 ∨ 9*a≤2*n) ∧ ∀ b∈B, ¬b∣2*a ∧ ¬b∣3*a ∧ ¬b∣4*a)

@[expose] def high (n : ℕ) (B : Finset ℕ) : Finset ℕ :=
  (ThirdLayer.candidates n B).filter (fun a => ∀ r∈low n B, 3*r≠2*a)

@[expose] def chosen (n : ℕ) (B : Finset ℕ) : Finset ℕ := low n B ∪ high n B

private theorem low_bounds {n a : ℕ} {B : Finset ℕ} (h : a∈low n B) :
    0<a ∧ n<5*a ∧ 4*a≤n ∧ n/a=4 := by
  have e := mem_Ioc.mp (mem_filter.mp h).1
  have ap : 0<a := by omega
  have lo : 4≤n/a := (Nat.le_div_iff_mul_le ap).mpr (by omega)
  have hi : n/a<5 := (Nat.div_lt_iff_lt_mul ap).mpr (by omega)
  omega

private theorem high_bounds {n a : ℕ} {B : Finset ℕ} (h : a∈ThirdLayer.candidates n B) :
    0<a ∧ n<4*a ∧ 3*a≤n ∧ n/a=3 ∧ a%2=1 := by
  have e := mem_Ioc.mp (mem_filter.mp h).1
  have ap : 0<a := by omega
  have lo : 3≤n/a := (Nat.le_div_iff_mul_le ap).mpr (by omega)
  have hi : n/a<4 := (Nat.div_lt_iff_lt_mul ap).mpr (by omega)
  exact ⟨ap,by omega,by omega,by omega,(mem_filter.mp h).2.1⟩

private theorem four_multiples {n a m : ℕ} (shallow : n<5*a) (pos : 0<m) (hi : m≤n)
    (d : a∣m) : m=a ∨ m=2*a ∨ m=3*a ∨ m=4*a := by
  obtain ⟨k,rfl⟩ := d
  have kp : k≠0 := by intro zero; simp [zero] at pos
  have hlt : k<5 := by
    by_contra! five
    have bad := Nat.mul_le_mul_left a five
    rw [Nat.mul_comm a 5] at bad
    omega
  rcases (by omega : k=1 ∨ k=2 ∨ k=3 ∨ k=4) with rfl|rfl|rfl|rfl <;> simp [Nat.mul_comm]

/-- Among positive-gain shallow candidates, cross-layer conflicts form a matching. -/
theorem cross_conflict {n a r : ℕ} {B : Finset ℕ} (ha : a∈ThirdLayer.candidates n B)
    (hr : r∈low n B) : r.lcm a ≤ n ↔ 3*r=2*a := by
  have R := low_bounds hr
  have A := high_bounds ha
  constructor
  · intro bad
    have pos := Nat.lcm_pos R.1 A.1
    have x := four_multiples R.2.1 pos bad (Nat.dvd_lcm_left r a)
    have y := four_multiples (by omega : n<5*a) pos bad (Nat.dvd_lcm_right r a)
    have four : r.lcm a ≠ 4*a := by omega
    omega
  · intro eq
    have d : r.lcm a ∣ 3*r :=
      Nat.lcm_dvd (dvd_mul_left r 3) (eq ▸ dvd_mul_left a 2)
    exact (Nat.le_of_dvd (by omega) d).trans (by omega)

/-- The fourth quotient has the same positive marginal as the odd third quotient.
The only negative case has an even denominator and doubled quotient eight. -/
theorem fourth_gain {n a : ℕ} (ap : 0<a) (q : n/a=4) :
    (1:ℚ)/a-charge n a =
     if a%2=1 ∨ 9*a≤2*n then (1/6:ℚ)*(1/a) else -(1/6:ℚ)*(1/a) := by
  by_cases even : a%2=0
  · let d := a/2
    have dp : 0<d := by dsimp [d]; omega
    have mul : d*2=a := by dsimp [d]; omega
    have quo : n/d/2=4 := by rw [Nat.div_div_eq_div_mul,mul,q]
    have neq : a%2≠1 := by omega
    have case : n/d=9 ↔ 9*a≤2*n := by
      have t : 9≤n/d ↔ 9*d≤n := Nat.le_div_iff_mul_le dp
      omega
    rw [charge,q,show top 4=7/12 by decide +kernel,reduced,if_pos even]
    change (1:ℚ)/a-((7/12)/a+(stripMass (n/d)/d)/2)=_
    rcases (by omega : n/d=8 ∨ n/d=9) with h|h
    · have fail : ¬9*a≤2*n := by intro hit; have := case.mpr hit; omega
      rw [if_neg (not_or.mpr ⟨neq,fail⟩),h,show stripMass 8=7/12 by decide +kernel,
          ←mul,Nat.cast_mul,Nat.cast_ofNat]
      field_simp
      ring
    · rw [if_pos (Or.inr (case.mp h)),h,show stripMass 9=1/4 by decide +kernel,
          ←mul,Nat.cast_mul,Nat.cast_ofNat]
      field_simp
      ring
  · have odd : a%2=1 := by omega
    rw [if_pos (Or.inl odd),odd_excess odd,q,show price 4=5/6 by decide +kernel]
    ring

/-- A fifth-quotient member never improves the two-level vacancy value. -/
theorem fifth_paid {n a : ℕ} (ap : 0<a) (q : n/a=5) : (1:ℚ)/a≤charge n a := by
  apply sub_nonpos.mp
  by_cases even : a%2=0
  · let d := a/2
    have dp : 0<d := by dsimp [d]; omega
    have da : d*2=a := by dsimp [d]; omega
    have quo : n/d/2=5 := by rw [Nat.div_div_eq_div_mul,da,q]
    have band : stripMass (n/d)=9/20 := by
      rcases (by omega : n/d=10 ∨ n/d=11) with h|h <;> rw [h] <;> decide +kernel
    have dq : (d:ℚ)*2=a := by exact_mod_cast da
    have fold : (stripMass (n/d)/d)/2 = stripMass (n/d)/a := by rw [div_div,dq]
    rw [charge,reduced,if_pos even,fold,band,q,show top 5=47/60 by decide +kernel,←add_div,←sub_div]
    exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)
  · rw [odd_excess (by omega : a%2=1),q,show price 5=31/30 by decide +kernel]
    exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)

private theorem low_disjoint (n : ℕ) (B : Finset ℕ) : Disjoint B (low n B) := by
  apply disjoint_left.mpr
  intro r rb rl
  exact ((mem_filter.mp rl).2.2 r rb).1 (dvd_mul_left r 2)

private theorem low_sep {n a b : ℕ} {B : Finset ℕ} (ha : a∈low n B)
    (hb : b∈B) (bp : 0<b) : n<b.lcm a := by
  by_contra! small
  have forms := four_multiples (low_bounds ha).2.1 (Nat.lcm_pos bp (low_bounds ha).1)
    small (Nat.dvd_lcm_right b a)
  have avoid := (mem_filter.mp ha).2.2 b hb
  have db := Nat.dvd_lcm_left b a
  rcases forms with x|x|x|x <;> rw [x] at db
  · exact avoid.1 (dvd_trans db (dvd_mul_left a 2))
  · exact avoid.1 db
  · exact avoid.2.1 db
  · exact avoid.2.2 db

private theorem low_pair {n a b : ℕ} {B : Finset ℕ} (ha : a∈low n B)
    (hb : b∈low n B) (ne : a≠b) : n<a.lcm b := by
  by_contra! small
  have e := low_bounds ha
  have f := low_bounds hb
  have pos := Nat.lcm_pos e.1 f.1
  have x := four_multiples e.2.1 pos small (Nat.dvd_lcm_left a b)
  have y := four_multiples f.2.1 pos small (Nat.dvd_lcm_right a b)
  omega

@[expose] def enlarge (n : ℕ) (B : Finset ℕ) : Finset ℕ := B ∪ chosen n B

@[expose] def optimum (n : ℕ) (B : Finset ℕ) : Finset ℕ :=
  OptimalTail.completion n (enlarge n B)

@[expose] def score (n : ℕ) (B : Finset ℕ) : ℚ :=
  value n B + (1/6:ℚ)*(∑ a∈chosen n B,(1:ℚ)/a)

private theorem chosen_disjoint (n : ℕ) (B : Finset ℕ) : Disjoint B (chosen n B) := by
  apply disjoint_left.mpr
  intro a hb ha
  rcases mem_union.mp ha with low|high
  · exact disjoint_left.mp (low_disjoint n B) hb low
  · exact ((mem_filter.mp (mem_filter.mp high).1).2.2 a hb).1 (dvd_mul_left a 2)

private theorem chosen_gain {n a : ℕ} {B : Finset ℕ} (h : a∈chosen n B) :
    (1:ℚ)/a-charge n a=(1/6:ℚ)*(1/a) := by
  rcases mem_union.mp h with hl|hh
  · obtain ⟨ap,_,_,q⟩ := low_bounds hl
    rw [fourth_gain ap q,if_pos (mem_filter.mp hl).2.1]
  · have q := high_bounds (mem_filter.mp hh).1
    exact ThirdLayer.odd_gain q.2.2.2.1 q.2.2.2.2

theorem enlarge_valid {n : ℕ} {B : Finset ℕ} (hB : B⊆Icc 1 n)
    (sep : ∀ a∈B, ∀ b∈B, a≠b → n<a.lcm b) :
    enlarge n B⊆Icc 1 n ∧ ∀ a∈enlarge n B, ∀ b∈enlarge n B, a≠b → n<a.lcm b := by
  have th := ThirdLayer.enlarge_valid hB sep
  have high_in {a : ℕ} (ha : a∈high n B) : a∈ThirdLayer.enlarge n B :=
    mem_union_right B (mem_filter.mp ha).1
  have cross {a b : ℕ} (ha : a∈low n B) (hb : b∈high n B) : n<a.lcm b := by
    by_contra! hit
    exact (mem_filter.mp hb).2 a ha ((cross_conflict (mem_filter.mp hb).1 ha).mp hit)
  refine ⟨union_subset hB (fun a ha => ?_),?_⟩
  · rcases mem_union.mp ha with hl|hh
    · have R := low_bounds hl
      exact mem_Icc.mpr ⟨by omega,by omega⟩
    · exact th.1 (high_in hh)
  intro a ha b hb ne
  rcases mem_union.mp ha with ab|ac <;> rcases mem_union.mp hb with bb|bc
  · exact sep a ab b bb ne
  · rcases mem_union.mp bc with bl|bh
    · exact low_sep bl ab (mem_Icc.mp (hB ab)).1
    · exact th.2 a (mem_union_left _ ab) b (high_in bh) ne
  · rcases mem_union.mp ac with al|ah
    · rw [Nat.lcm_comm]
      exact low_sep al bb (mem_Icc.mp (hB bb)).1
    · exact th.2 a (high_in ah) b (mem_union_left _ bb) ne
  · rcases mem_union.mp ac with al|ah <;> rcases mem_union.mp bc with bl|bh
    · exact low_pair al bl ne
    · exact cross al bh
    · rw [Nat.lcm_comm]
      exact cross bl ah
    · exact th.2 a (high_in ah) b (high_in bh) ne

theorem attains {n : ℕ} {B : Finset ℕ} (hB : B⊆Icc 1 n)
    (sep : ∀ a∈B, ∀ b∈B, a≠b → n<a.lcm b) :
    (∑ a∈optimum n B,(1:ℚ)/a)=score n B := by
  have e := enlarge_valid hB sep
  rw [optimum,OptimalTail.attains e.1 e.2,score,value,value,enlarge,sum_union (chosen_disjoint n B),
      add_assoc,mul_sum]
  congr 1
  congr 1
  exact sum_congr rfl (fun _ ha => chosen_gain ha)

theorem upper {n : ℕ} {A B : Finset ℕ} (incl : B⊆A) (hA : A⊆Icc 1 n)
    (sep : ∀ a∈A, ∀ b∈A, a≠b → n<a.lcm b) (deep : ∀ a∈A, a∉B → n<6*a) :
    (∑ a∈A,(1:ℚ)/a) ≤ score n B := by
  classical
  let g (a : ℕ) := (1:ℚ)/a-charge n a
  let D := (A \ B).filter (fun a => 0<g a)
  let C := chosen n B
  have active {a : ℕ} (ha : a∈D) : a∈low n B ∨ a∈ThirdLayer.candidates n B := by
    obtain ⟨sa,gpos⟩ := mem_filter.mp ha
    obtain ⟨aa,out⟩ := mem_sdiff.mp sa
    have ab := mem_Icc.mp (hA aa)
    have ap : 0<a := by omega
    have six : n/a<6 := (Nat.div_lt_iff_lt_mul ap).mpr (deep a aa out)
    have hi : n/a<5 := by
      by_contra! five
      have paid := fifth_paid ap (by omega : n/a=5)
      change (0:ℚ)<1/a-charge n a at gpos
      linarith
    have n3 : 3*a≤n := by
      by_contra! short
      have paid := shallow_paid ap ab.2 short
      change (0:ℚ)<1/a-charge n a at gpos
      linarith
    have lo : 3≤n/a := (Nat.le_div_iff_mul_le ap).mpr (by omega)
    have prevent (b : ℕ) (hb : b∈B) (k : ℕ) (kp : 0<k) (kn : k*a≤n) : ¬b∣k*a := by
      have ne : a≠b := by rintro rfl; exact out hb
      have strict := sep a aa b (incl hb) ne
      intro db
      have h := Nat.le_of_dvd (Nat.mul_pos kp ap) (Nat.lcm_dvd (dvd_mul_left a k) db)
      omega
    change (0:ℚ)<1/a-charge n a at gpos
    by_cases q : n/a=4
    · left
      have n4 : 4*a≤n := by
        have product := (Nat.le_div_iff_mul_le ap).mp q.ge
        omega
      have bonus : a%2=1 ∨ 9*a≤2*n := by
        by_contra bad
        rw [fourth_gain ap q,if_neg bad] at gpos
        have nonpos : -(1/6:ℚ)*(1/a)≤0 := mul_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)
        linarith
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by have := (Nat.div_lt_iff_lt_mul ap).mp hi; omega,by omega⟩,bonus,
        fun b hb => ⟨prevent b hb 2 (by decide) (by omega),prevent b hb 3 (by decide) n3,
          prevent b hb 4 (by decide) n4⟩⟩
    · right
      have n4 : n<4*a := (Nat.div_lt_iff_lt_mul ap).mp (by omega)
      have odd : a%2=1 := by
        by_contra! bad
        rw [ThirdLayer.even_gain ap (by omega) (by omega)] at gpos
        have nonpos : -(1/6:ℚ)*(1/a)≤0 := mul_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)
        linarith
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,odd,
        fun b hb => ⟨prevent b hb 2 (by decide) (by omega),prevent b hb 3 (by decide) n3⟩⟩
  have rep (a : ℕ) (ha : a∈D) : ∃ r∈C, a=r ∨
      (a∈ThirdLayer.candidates n B ∧ r∈low n B ∧ 3*r=2*a) := by
    rcases active ha with hl|hh
    · exact ⟨a,mem_union_left _ hl,Or.inl rfl⟩
    · by_cases free : ∀ r∈low n B, 3*r≠2*a
      · exact ⟨a,mem_union_right _ (mem_filter.mpr ⟨hh,free⟩),Or.inl rfl⟩
      · push Not at free
        obtain ⟨r,hr,eq⟩ := free
        exact ⟨r,mem_union_left _ hr,Or.inr ⟨hh,hr,eq⟩⟩
  choose! f hf using rep
  have good {a : ℕ} (ha : a∈D) : a∈A :=
    (mem_sdiff.mp (mem_filter.mp ha).1).1
  have no_conflict {r a : ℕ} (hr : r∈low n B) (ha : a∈ThirdLayer.candidates n B)
      (rA : r∈A) (aA : a∈A) (eq : 3*r=2*a) : False := by
    have R := low_bounds hr
    have H := high_bounds ha
    exact (not_lt_of_ge ((cross_conflict ha hr).mpr eq)) (sep r rA a aA (by omega))
  have injective : Set.InjOn f (↑D : Set ℕ) := by
    intro a ha b hb eq
    change a∈D at ha
    change b∈D at hb
    rcases (hf a ha).2 with keepa|movea <;> rcases (hf b hb).2 with keepb|moveb
    · omega
    · obtain ⟨m1,m2,m3⟩ := moveb
      have ar : a=f b := keepa.trans eq
      exact (no_conflict (ar ▸ m2) m1 (good ha) (good hb) (by omega)).elim
    · obtain ⟨m1,m2,m3⟩ := movea
      have br : b=f a := keepb.trans eq.symm
      exact (no_conflict (br ▸ m2) m1 (good hb) (good ha) (by omega)).elim
    · omega
  have charge_le (a : ℕ) (ha : a∈D) : g a ≤ (1/6:ℚ)*(1/f a) := by
    rcases (hf a ha).2 with keep|move
    · rw [←keep]
      have mem : a∈chosen n B := by rw [keep]; exact (hf a ha).1
      exact (chosen_gain mem).le
    · obtain ⟨m1,m2,m3⟩ := move
      have R := low_bounds m2
      have H := high_bounds m1
      have bound : (1:ℚ)/a ≤ 1/f a := by
        have x : (0:ℚ)<(a:ℚ) := by exact_mod_cast H.1
        have y : (0:ℚ)<(f a:ℚ) := by exact_mod_cast R.1
        rw [div_le_div_iff₀ x y]
        have t : f a≤a := by omega
        exact_mod_cast (show 1*f a≤1*a by omega)
      change (1:ℚ)/a-charge n a≤_
      rw [ThirdLayer.odd_gain H.2.2.2.1 H.2.2.2.2]
      exact mul_le_mul_of_nonneg_left bound (by norm_num)
  have extra : (∑ a∈A \ B,g a) ≤ (1/6:ℚ)*(∑ a∈C,(1:ℚ)/a) := by
    calc
      _ ≤ ∑ a∈A \ B, if 0<g a then g a else 0 := by
        apply sum_le_sum
        intro a ha
        split <;> linarith
      _ = ∑ a∈D,g a := (sum_filter ..).symm
      _ ≤ ∑ a∈D,(1/6:ℚ)*(1/f a) := sum_le_sum charge_le
      _ = ∑ a∈D.image f,(1/6:ℚ)*(1/a) := by rw [sum_image injective]
      _ ≤ ∑ a∈C,(1/6:ℚ)*(1/a) := sum_le_sum_of_subset_of_nonneg
        (by intro a ha; obtain ⟨b,hb,rfl⟩ := mem_image.mp ha; exact (hf b hb).1)
        (fun _ _ _ => by positivity)
      _ = _ := (mul_sum ..).symm
  have parts := sum_sdiff incl (f:=g)
  have all : (∑ a∈A,g a) = (∑ a∈A,(1:ℚ)/a) - ∑ a∈A,charge n a := sum_sub_distrib ..
  change (∑ a∈A,(1:ℚ)/a) ≤ price n+(∑ a∈B,g a)+(1/6:ℚ)*(∑ a∈C,(1:ℚ)/a)
  linarith [charge_capacity A hA sep]

#print axioms cross_conflict
#print axioms fourth_gain
#print axioms fifth_paid
#print axioms enlarge_valid
#print axioms attains
#print axioms upper
end Erdos542Packing.FourthLayer
