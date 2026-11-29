module
public import DistinctLevels

public section
open Finset
namespace Erdos542Packing.JointLevels
open QuotientProfile DistinctLevels

/-- The candidate denominators of quotient two. -/
@[expose] def strip (n : ℕ) : Finset ℕ := Ioc (n/3) (n/2)
@[expose] def stripMass (n : ℕ) : ℚ := ∑ a ∈ strip n, (1:ℚ)/a
@[expose] def price (j : ℕ) : ℚ := top j + stripMass j/2

private theorem strip_subset (n : ℕ) : strip n ⊆ Icc 1 n := by
  intro a ha
  have := mem_Ioc.mp ha
  exact mem_Icc.mpr ⟨by omega,by omega⟩

private theorem strip_row (n : ℕ) : row n 2 (Icc 1 n) = strip n := by
  ext a
  constructor
  · intro h
    obtain ⟨mem,hq⟩ := mem_filter.mp h
    have ap := (mem_Icc.mp mem).1
    have two := (Nat.le_div_iff_mul_le ap).mp (by omega : 2≤n/a)
    have three := (Nat.div_lt_iff_lt_mul ap).mp (by omega : n/a<3)
    exact mem_Ioc.mpr ⟨by omega,by omega⟩
  · intro h
    have hi := mem_Ioc.mp h
    have ap : 0<a := by omega
    have lo : 2≤n/a := (Nat.le_div_iff_mul_le ap).mpr (by omega)
    have up : n/a<3 := (Nat.div_lt_iff_lt_mul ap).mpr (by omega)
    exact mem_filter.mpr ⟨strip_subset n h,by omega⟩

private def charge (n m : ℕ) : ℚ := if m∈strip n then 1/m else 0

private theorem filter_charge (n : ℕ) (f : ℕ → ℚ) :
    (∑ h ∈ Icc 1 n, if h∈strip n then f h else 0) = ∑ h ∈ strip n, f h := by
  rw [← sum_filter]
  congr 1
  rw [filter_mem_eq_inter,inter_eq_right.mpr (strip_subset n)]

private theorem multiple_row (n a : ℕ) (ap : 0<a) :
    stripMass (n/a)/a = ∑ k ∈ Icc 1 (n/a), charge n (k*a) := by
  have iff (k : ℕ) : k∈strip (n/a) ↔ k*a∈strip n := by
    simp only [strip,mem_Ioc]
    constructor
    · intro h
      have lo := (Nat.div_lt_iff_lt_mul (by decide : 0<3)).mp h.1
      have lo' := (Nat.div_lt_iff_lt_mul ap).mp lo
      have hi := (Nat.le_div_iff_mul_le (by decide : 0<2)).mp h.2
      have hi' := (Nat.le_div_iff_mul_le ap).mp hi
      exact ⟨(Nat.div_lt_iff_lt_mul (by decide : 0<3)).mpr (by simpa [Nat.mul_right_comm] using lo'),
        (Nat.le_div_iff_mul_le (by decide : 0<2)).mpr (by simpa [Nat.mul_right_comm] using hi')⟩
    · intro h
      have lo := (Nat.div_lt_iff_lt_mul (by decide : 0<3)).mp h.1
      have hi := (Nat.le_div_iff_mul_le (by decide : 0<2)).mp h.2
      exact ⟨(Nat.div_lt_iff_lt_mul (by decide : 0<3)).mpr
        ((Nat.div_lt_iff_lt_mul ap).mpr (by simpa [Nat.mul_right_comm] using lo)),
        (Nat.le_div_iff_mul_le (by decide : 0<2)).mpr
        ((Nat.le_div_iff_mul_le ap).mpr (by simpa [Nat.mul_right_comm] using hi))⟩
  rw [stripMass,← filter_charge (n/a) (fun k : ℕ => (1:ℚ)/k),div_eq_mul_inv,sum_mul]
  apply sum_congr rfl
  intro k _
  unfold charge
  by_cases h : k*a∈strip n
  · rw [if_pos h,if_pos ((iff k).mpr h)]
    simp [Nat.cast_mul,div_eq_mul_inv,mul_comm]
  · have nh : k∉strip (n/a) := fun x => h ((iff k).mp x)
    simp [h,nh]

/-- The strip weight of a row can be read on positions divisible by its denominator. -/
theorem strip_row_mass (n a : ℕ) (ap : 0<a) :
    stripMass (n/a)/a = ∑ m ∈ strip n, if a∣m then (1:ℚ)/m else 0 := by
  rw [multiple_row n a ap,weighted_multiples n a ap,←filter_charge n (fun m : ℕ => if a∣m then (1:ℚ)/m else 0)]
  apply sum_congr rfl
  intro m _
  unfold charge
  split_ifs <;> rfl

/-- Multiples of every deeper denominator occupy potential quotient-two denominators.
Their weighted occupancies are mutually disjoint and share one strip budget. -/
theorem strip_capacity {n : ℕ} (A : Finset ℕ) (hA : A ⊆ Icc 1 n)
    (sep : ∀ a ∈ A, ∀ b ∈ A, a≠b → n<a.lcm b) :
    (∑ a ∈ A, stripMass (n/a)/a) ≤ stripMass n := by
  apply (demand_le_covered_weights A hA sep (charge n) (fun m => by unfold charge; split_ifs <;> positivity)
    (fun a => stripMass (n/a)/a) (fun a ha => (multiple_row n a (mem_Icc.mp (hA ha)).1).le)).trans_eq
  exact filter_charge n (fun m : ℕ => (1:ℚ)/m)

theorem joint_capacity {n : ℕ} (A : Finset ℕ) (hA : A ⊆ Icc 1 n)
    (sep : ∀ a ∈ A, ∀ b ∈ A, a≠b → n<a.lcm b) :
    (∑ a ∈ A, price (n/a)/a) ≤ price n := by
  have tot := add_le_add (quotient_charge A hA sep) (mul_le_mul_of_nonneg_left (strip_capacity A hA sep) (by norm_num : (0:ℚ)≤1/2))
  rw [mul_sum,← sum_add_distrib] at tot
  calc
    _ = ∑ a ∈ A, ((top (n/a)/a) + (1/2:ℚ)*(stripMass (n/a)/a)) := by
      apply sum_congr rfl
      intro a _
      unfold price
      ring
    _ ≤ _ := by simpa [price,div_eq_mul_inv,mul_comm] using tot

private theorem even_step (k : ℕ) : top (2*k) ≤ top (2*(k+1)) := by
  by_cases z : k=0
  · subst k; decide +kernel
  have split := sum_Ioc_consecutive (fun a : ℕ => (1:ℚ)/a) (Nat.le_succ k) (show k+1≤2*k by omega)
  rw [Nat.Ioc_succ_singleton,sum_singleton] at split
  simp only [top,show 2*k/2=k by omega,show 2*(k+1)/2=k+1 by omega]
  rw [show 2*(k+1)=2*k+1+1 by omega,
    sum_Ioc_succ_top (by omega : k+1≤2*k+1),
    sum_Ioc_succ_top (by omega : k+1≤2*k),← split]
  push_cast
  rw [show 2*(k:ℚ)+1+1=2*k+2 by ring]
  have frac : (1:ℚ)/(2*k+2)+(1:ℚ)/(2*k+2) = 1/(k+1) := by field_simp; ring
  have inc : (1:ℚ)/(2*k+2) ≤ 1/(2*k+1) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
  change _ + (∑ a ∈ Ioc (k+1) (2*k), (1:ℚ)/a) ≤ _ + _ + _
  linarith

theorem even_lower {j k : ℕ} (h : 2*k≤j) : top (2*k) ≤ top j := by
  have mono : Monotone (fun t : ℕ => top (2*t)) := monotone_nat_of_le_succ even_step
  have lower := mono (show k≤j/2 by omega)
  change top (2*k) ≤ top (2*(j/2)) at lower
  apply lower.trans
  show top (2*(j/2))≤top j
  by_cases ev : j%2=0
  · rw [show 2*(j/2)=j by omega]
  · have rewrite (k : ℕ) : top (2*k) ≤ top (2*k+1) := by
        simp only [top,show 2*k/2=k by omega,show (2*k+1)/2=k by omega]
        rw [sum_Ioc_succ_top (by omega : k≤2*k)]
        exact le_add_of_nonneg_right (by positivity)
    exact (rewrite (j/2)).trans_eq (congrArg top (by omega))

theorem large_price {j : ℕ} (hj : 7≤j) : (3/4:ℚ)≤price j := by
  by_cases small : j≤19
  · exact (by decide +kernel : ∀ j ∈ Icc 7 19, (3/4:ℚ)≤price j) j (mem_Icc.mpr ⟨hj,small⟩)
  have hjtop : (2/3:ℚ) ≤ top j := (show (2/3:ℚ)≤top 20 by decide +kernel).trans
    (even_lower (k:=10) (by omega))
  have jp : (0:ℚ)<j := by exact_mod_cast (by omega : 0<j)
  have band : (1/6:ℚ) ≤ stripMass j := by
    calc
      (1/6:ℚ) ≤ ((strip j).card:ℚ)*(2/j) := by
        rw [← mul_div_assoc,le_div_iff₀ jp]
        have hc : 12*((strip j).card)≥j := by rw [strip,Nat.card_Ioc]; omega
        have hq : (j:ℚ) ≤ 12*((strip j).card:ℚ) := by exact_mod_cast hc
        linarith
      _ = ∑ _ ∈ strip j, (2:ℚ)/j := by rw [sum_const,nsmul_eq_mul]
      _ ≤ _ := by
        apply sum_le_sum
        intro a ha
        have e := mem_Ioc.mp ha
        have aq : (0:ℚ)<a := by exact_mod_cast (by omega : 0<a)
        rw [div_le_div_iff₀ jp aq]
        have := (show (a:ℚ)*2≤j by exact_mod_cast (by omega : a*2≤j))
        linarith
  unfold price
  linarith

theorem refined_price_budget {n : ℕ} (hn : 1000000≤n) : price n ≤ 901/1000 := by
  have t := (row_compare 201 n (by omega) (by decide)).trans (show top 201≤696/1000 by decide +kernel)
  have s := (special_rows hn (Icc 1 n) (fun _ h => h)).1
  rw [gain,strip_row,show 1-top 2=(1/2:ℚ) by decide +kernel] at s
  change (1/2:ℚ)*stripMass n≤205/1000 at s
  unfold price
  linarith

theorem price_budget {n : ℕ} (hn : 1000000≤n) : price n ≤ 904/1000 :=
  (refined_price_budget hn).trans (by norm_num)

private def rebate (j : ℕ) : ℚ := if j=5 then 1/30 else 0

private def excess (n j : ℕ) (A : Finset ℕ) : ℚ :=
  (1-price j+rebate j)*(∑ a ∈ row n j A, (1:ℚ)/a)

private theorem class_ceiling {n j : ℕ} (hn : 1000000≤n) (jp : 0<j)
    (A : Finset ℕ) (hA : A ⊆ Icc 1 n) (large : ∀ a ∈ A, n<a*a) :
    excess n j A ≤ (if j=3 then (56/1000:ℚ) else 0) +
      (if 4≤j ∧ j≠5 then (38/1000:ℚ) else 0) := by
  let M : ℚ := ∑ a ∈ row n j A, (1:ℚ)/a
  have mass := row_mass hn jp A hA large
  change M≤1/(j:ℚ)+1/1000 at mass
  have pos : 0≤M := sum_nonneg (fun a _ => by positivity)
  change (1-price j+rebate j)*M ≤ _
  rcases (by omega : j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ 7≤j) with e|e|e|e|e|e|e
  · rw [e,show price 1=1 by decide +kernel]; norm_num [rebate]
  · rw [e,show price 2=1 by decide +kernel]; norm_num [rebate]
  · rw [e,show price 3=5/6 by decide +kernel]
    rw [e] at mass
    norm_num [rebate] at mass ⊢
    linarith
  · have s := (special_rows hn A hA).2
    rw [gain,show 1-top 4=5/12 by decide +kernel,← e] at s
    change (5/12:ℚ)*M ≤ 95/1000 at s
    rw [e,show price 4=5/6 by decide +kernel]
    norm_num [rebate]
    linarith
  · rw [e,show price 5=31/30 by decide +kernel]; norm_num [rebate]
  · rw [e,show price 6=47/60 by decide +kernel]
    rw [e] at mass
    norm_num [rebate] at mass ⊢
    linarith
  · have ratio : (1:ℚ)/j≤1/7 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by exact_mod_cast e)
    have h := mul_le_mul_of_nonneg_right (show 1-price j ≤ 1/4 by linarith [large_price e]) pos
    rw [if_neg (show j≠3 by omega),if_pos (show 4≤j ∧ j≠5 by omega),zero_add,rebate,if_neg (show j≠5 by omega),add_zero]
    linarith

/-- Quotients of at least four other than the profitable fifth row. -/
@[expose] def remaining (n : ℕ) (A : Finset ℕ) :=
  (A.image (fun a => n/a)).filter (fun j => 4≤j ∧ j≠5)

/-- Including the compulsory collisions with quotient two, the fifth row saves one thirtieth
of its reciprocal mass. The other distinct classes share the displayed upper bound. -/
theorem joint_reciprocal {n : ℕ} (hn : 1000000≤n) (A : Finset ℕ) (hA : A ⊆ Icc 1 n)
    (sep : ∀ a ∈ A, ∀ c ∈ A, a≠c → n<a.lcm c) (large : ∀ a ∈ A, n<a*a) :
    (∑ a ∈ A, (1:ℚ)/a) + (∑ a ∈ row n 5 A, (1:ℚ)/a)/30 ≤
      904/1000 + (if 3∈A.image (fun a => n/a) then 56/1000 else 0) +
      ((remaining n A).card:ℚ)*(38/1000) := by
  let J := A.image (fun a => n/a)
  have jp (j : ℕ) (hj : j∈J) : 0<j := by
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hj
    have m := mem_Icc.mp (hA ha)
    exact (Nat.le_div_iff_mul_le m.1).mpr (by simpa using m.2)
  have group : (∑ j ∈ J, excess n j A) = ∑ a ∈ A, (1-price (n/a)+rebate (n/a))/a := by
    calc
      _ = ∑ j ∈ J, ∑ a ∈ A.filter (fun a => n/a=j), (1-price (n/a)+rebate (n/a))/a := by
        apply sum_congr rfl
        intro j _
        rw [excess,mul_sum]
        apply sum_congr rfl
        intro a ha
        rw [(mem_filter.mp ha).2,mul_one_div]
      _ = _ := sum_fiberwise_of_maps_to (fun a ha => mem_image_of_mem (fun a => n/a) ha) _
  have cost := sum_le_sum (fun j hj => class_ceiling hn (jp j hj) A hA large)
  rw [sum_add_distrib] at cost
  have g3 : (∑ j ∈ J, if j=3 then (56/1000:ℚ) else 0) =
      if 3∈J then 56/1000 else 0 := by simp
  have rest : (∑ j ∈ J, if 4≤j ∧ j≠5 then (38/1000:ℚ) else 0) =
      ((remaining n A).card:ℚ)*(38/1000) := by
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    rfl
  rw [g3,rest,group] at cost
  have pack := (joint_capacity A hA sep).trans (price_budget hn)
  have identity : (∑ a ∈ A, (1:ℚ)/a) + (∑ a ∈ row n 5 A, (1:ℚ)/a)/30 =
      (∑ a ∈ A, price (n/a)/a) + ∑ a ∈ A, (1-price (n/a)+rebate (n/a))/a := by
    rw [row,sum_filter,div_eq_mul_inv,sum_mul,← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro a _
    unfold rebate
    split_ifs <;> ring
  rw [identity]
  change _ ≤ 904/1000+(if 3∈J then 56/1000 else 0) + ((remaining n A).card:ℚ)*(38/1000)
  linarith

/-- A registered counterexample needs at least three distinct quotients outside 1, 2 and 5. -/
theorem three_joint_levels {n : ℕ} (hn : 1000000≤n) (A : Finset ℕ) (hA : A ⊆ Icc 1 n)
    (sep : ∀ a ∈ A, ∀ c ∈ A, a≠c → n<a.lcm c) (large : ∀ a ∈ A, n<a*a)
    (failure : (((Icc 1 n).filter (fun m => ∀ a ∈ A, ¬ a ∣ m)).card:ℚ) <
       ∑ a ∈ A, ((n%a:ℕ):ℚ)/a) :
    3 ≤ ((A.image (fun a => n/a)).filter (fun j => 3≤j ∧ j≠5)).card := by
  have gt : 1 < ∑ a ∈ A, (1:ℚ)/a := by
    by_contra! small
    exact (not_lt_of_ge (loss_of_sum_le_one A hA sep small)) failure
  have nz : 0 ≤ (∑ a ∈ row n 5 A, (1:ℚ)/a)/30 := by
    apply div_nonneg (sum_nonneg fun a _ => by positivity) (by norm_num)
  have bound := joint_reciprocal hn A hA sep large
  let J := A.image (fun a => n/a)
  change 3 ≤ (J.filter (fun j => 3≤j ∧ j≠5)).card
  change _ ≤ 904/1000+(if 3∈J then 56/1000 else 0) + ((remaining n A).card:ℚ)*(38/1000) at bound
  by_cases three : 3∈J
  · have split : J.filter (fun j => 3≤j ∧ j≠5) = insert 3 (remaining n A) := by
      ext j
      simp only [mem_insert,remaining,mem_filter]
      change j∈J ∧ 3≤j ∧ j≠5 ↔ j=3 ∨ j∈J ∧ 4≤j ∧ j≠5
      by_cases e : j=3
      · subst j; simp [three]
      · have lev : (3≤j) ↔ 4≤j := by omega
        simp [e,lev]
    have threeout : 3∉remaining n A := by simp [remaining]
    rw [split,card_insert_of_notMem threeout]
    rw [if_pos three] at bound
    by_contra! small
    have c : ((remaining n A).card:ℚ)≤1 := by exact_mod_cast (by omega : (remaining n A).card≤1)
    linarith
  · have split : J.filter (fun j => 3≤j ∧ j≠5) = remaining n A := by
      ext j
      simp only [remaining,mem_filter]
      change j∈J ∧ 3≤j ∧ j≠5 ↔ j∈J ∧ 4≤j ∧ j≠5
      by_cases e : j=3
      · subst j; simp [three]
      · have lev : (3≤j) ↔ 4≤j := by omega
        simp [lev]
    rw [split]
    rw [if_neg three] at bound
    by_contra! small
    have c : ((remaining n A).card:ℚ)≤2 := by exact_mod_cast (by omega : (remaining n A).card≤2)
    linarith

#print axioms strip_capacity
#print axioms joint_capacity
#print axioms joint_reciprocal
#print axioms three_joint_levels

end Erdos542Packing.JointLevels
