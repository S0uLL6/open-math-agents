module
public import ParityStrip

public section
open Finset
namespace Erdos542Packing.OddQuotients
open QuotientProfile DistinctLevels JointLevels ParityStrip

private theorem odd_class {n j : ℕ} (hn : 1000000≤n) (jp : 0<j) (A : Finset ℕ)
    (hA : A ⊆ Icc 1 n) (large : ∀ a ∈ A, n<a*a) :
    (1-price j)*(∑ a ∈ row n j (parity A 1), (1:ℚ)/a) ≤
      (if j=3 then (28/1000:ℚ) else 0) + (if 4≤j ∧ j≠5 then (21/1000:ℚ) else 0) := by
  let M : ℚ := ∑ a ∈ row n j (parity A 1), (1:ℚ)/a
  have mass := parity_mass hn jp A hA large 1
  change M≤1/(2*(j:ℚ))+1/1000 at mass
  have pos : 0≤M := sum_nonneg (fun a _ => by positivity)
  change (1-price j)*M ≤ _
  rcases (by omega : j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ 7≤j) with e|e|e|e|e|e|e
  · rw [e,show price 1=1 by decide +kernel]; norm_num
  · rw [e,show price 2=1 by decide +kernel]; norm_num
  · rw [e,show price 3=5/6 by decide +kernel]
    rw [e] at mass
    norm_num at mass ⊢
    linarith
  · rw [e,show price 4=5/6 by decide +kernel]
    rw [e] at mass
    norm_num at mass ⊢
    linarith
  · rw [e,show price 5=31/30 by decide +kernel]
    norm_num
    linarith
  · rw [e,show price 6=47/60 by decide +kernel]
    rw [e] at mass
    norm_num at mass ⊢
    linarith
  · have jl : (7:ℚ)≤j := by exact_mod_cast e
    have frac : (1:ℚ)/(2*j)≤1/14 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    have h := mul_le_mul_of_nonneg_right (show 1-price j≤1/4 by linarith [large_price e]) pos
    rw [if_neg (by omega : ¬j=3),if_pos (by omega : 4≤j ∧ j≠5),zero_add]
    linarith

private theorem odd_total {n : ℕ} (hn : 1000000≤n) (A : Finset ℕ) (hA : A ⊆ Icc 1 n)
    (large : ∀ a ∈ A, n<a*a) :
    (∑ a ∈ parity A 1, ((1:ℚ)/a-charge n a)) ≤
      (if 3∈(parity A 1).image (fun a => n/a) then 28/1000 else 0)
      + ((remaining n (parity A 1)).card:ℚ)*(21/1000) := by
  let O := parity A 1
  let J := O.image (fun a => n/a)
  have jp (j : ℕ) (hj : j∈J) : 0<j := by
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hj
    have mem := mem_Icc.mp (hA (mem_filter.mp ha).1)
    exact (Nat.le_div_iff_mul_le mem.1).mpr (by simpa using mem.2)
  have eqn : (∑ j ∈ J, (1-price j)*(∑ a ∈ row n j O,(1:ℚ)/a)) =
      ∑ a ∈ O, ((1:ℚ)/a-charge n a) := by
    calc
      _ = ∑ j ∈ J, ∑ a ∈ O.filter (fun a => n/a=j), ((1:ℚ)/a-charge n a) := by
        apply sum_congr rfl
        intro j _
        rw [mul_sum]
        apply sum_congr rfl
        intro a ha
        have hm := mem_filter.mp ha
        have parity' := (mem_filter.mp hm.1).2
        rw [odd_excess parity',hm.2,mul_one_div]
      _ = _ := sum_fiberwise_of_maps_to (fun a ha => mem_image_of_mem (fun a => n/a) ha) _
  have bound := sum_le_sum (fun j hj => odd_class hn (jp j hj) A hA large)
  rw [sum_add_distrib] at bound
  have indicator : (∑ j ∈ J, if j=3 then (28/1000:ℚ) else 0) =
      if 3∈J then 28/1000 else 0 := by simp
  have count : (∑ j ∈ J, if 4≤j ∧ j≠5 then (21/1000:ℚ) else 0) =
      ((remaining n O).card:ℚ)*(21/1000) := by
    rw [←sum_filter,sum_const,nsmul_eq_mul]
    rfl
  rw [eqn,indicator,count] at bound
  exact bound

/-- The only even quotients that can have a positive deficit are 4, 6 and 10. -/
@[expose] def evenReserve (n : ℕ) (A : Finset ℕ) : ℚ :=
  (1/6:ℚ)*(∑ a ∈ row n 4 (parity A 0),(1:ℚ)/a) +
  (1/60:ℚ)*(∑ a ∈ row n 6 (parity A 0),(1:ℚ)/a) +
  (1/50:ℚ)*(∑ a ∈ row n 10 (parity A 0),(1:ℚ)/a)

private theorem even_actual {n : ℕ} (A : Finset ℕ) (hA : A ⊆ Icc 1 n) :
    (∑ a ∈ parity A 0, ((1:ℚ)/a-charge n a)) ≤ evenReserve n A := by
  let E := parity A 0
  have pack : (∑ a ∈ E, ((1:ℚ)/a-charge n a)) ≤ ∑ a ∈ E, allowance (n/a)/a := by
    apply sum_le_sum
    intro a ha
    obtain ⟨mem,even⟩ := mem_filter.mp ha
    have e := mem_Icc.mp (hA mem)
    exact even_excess e.1 e.2 even
  have eqn : (∑ a ∈ E, allowance (n/a)/a) =
      (1/6:ℚ)*(∑ a ∈ row n 4 E,(1:ℚ)/a) +
      (1/60:ℚ)*(∑ a ∈ row n 6 E,(1:ℚ)/a) +
      (1/50:ℚ)*(∑ a ∈ row n 10 E,(1:ℚ)/a) := by
    simp only [row,sum_filter,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro a _
    unfold allowance
    split_ifs <;> first | omega | ring
  exact pack.trans_eq eqn

private theorem even_total {n : ℕ} (hn : 1000000≤n) (A : Finset ℕ) (hA : A ⊆ Icc 1 n)
    (large : ∀ a ∈ A, n<a*a) :
    (∑ a ∈ parity A 0, ((1:ℚ)/a-charge n a)) ≤ 24/1000 := by
  let E := parity A 0
  have four := parity_mass hn (by decide : 0<4) A hA large 0
  have six := parity_mass hn (by decide : 0<6) A hA large 0
  have ten := parity_mass hn (by decide : 0<10) A hA large 0
  have pack := even_actual A hA
  change (∑ a ∈ E, ((1:ℚ)/a-charge n a)) ≤ (1/6:ℚ)*(∑ a ∈ row n 4 E,(1:ℚ)/a) +
    (1/60:ℚ)*(∑ a ∈ row n 6 E,(1:ℚ)/a) + (1/50:ℚ)*(∑ a ∈ row n 10 E,(1:ℚ)/a) at pack
  change (∑ a ∈ row n 4 E,(1:ℚ)/a) ≤ _ at four
  change (∑ a ∈ row n 6 E,(1:ℚ)/a) ≤ _ at six
  change (∑ a ∈ row n 10 E,(1:ℚ)/a) ≤ _ at ten
  norm_num only [Nat.cast_ofNat] at four six ten
  change (∑ a ∈ E, ((1:ℚ)/a-charge n a)) ≤ 24/1000
  linarith

private theorem parity_split (n : ℕ) (A : Finset ℕ) :
    (∑ a ∈ parity A 0, ((1:ℚ)/a-charge n a)) + (∑ a ∈ parity A 1, ((1:ℚ)/a-charge n a)) =
      (∑ a ∈ A, (1:ℚ)/a) - ∑ a ∈ A, charge n a := by
  let f (a : ℕ) : ℚ := (1:ℚ)/a-charge n a
  have oe : A.filter (fun a => ¬a%2=0) = parity A 1 := by
    apply filter_congr
    intro a _
    have h := Nat.mod_lt a (by decide : 0<2)
    change (¬a%2=0) ↔ (a%2=1)
    omega
  have partition := sum_filter_add_sum_filter_not A (fun a => a%2=0) f
  rw [oe] at partition
  change (∑ a ∈ parity A 0, ((1:ℚ)/a-charge n a)) +
    (∑ a ∈ parity A 1, ((1:ℚ)/a-charge n a)) = ∑ a ∈ A, ((1:ℚ)/a-charge n a) at partition
  have all : (∑ a ∈ A, ((1:ℚ)/a-charge n a)) = (∑ a ∈ A, (1:ℚ)/a) - ∑ a ∈ A, charge n a := sum_sub_distrib ..
  rw [all] at partition
  exact partition

/-- Before any estimates on class widths, only the three exceptional even classes and the
actual odd-class masses need to be compared with 1 − price(n). -/
theorem parity_budget {n : ℕ} (A : Finset ℕ) (hA : A ⊆ Icc 1 n)
    (sep : ∀ a ∈ A, ∀ c ∈ A, a≠c → n<a.lcm c) :
    (∑ a ∈ A, (1:ℚ)/a) ≤ price n + evenReserve n A +
      ∑ a ∈ parity A 1, (1-price (n/a))/a := by
  have partition := parity_split n A
  have odd : (∑ a ∈ parity A 1, ((1:ℚ)/a-charge n a)) = ∑ a ∈ parity A 1, (1-price (n/a))/a := by
    apply sum_congr rfl
    intro a ha
    exact odd_excess (mem_filter.mp ha).2
  linarith [even_actual A hA,charge_capacity A hA sep]

/-- An upper bound on the entire set from quotient classes of the odd denominators alone. -/
theorem odd_support_bound {n : ℕ} (hn : 1000000≤n) (A : Finset ℕ) (hA : A ⊆ Icc 1 n)
    (sep : ∀ a ∈ A, ∀ b ∈ A, a≠b → n<a.lcm b) (large : ∀ a ∈ A, n<a*a) :
    (∑ a ∈ A, (1:ℚ)/a) ≤ 928/1000 +
      (if 3∈(parity A 1).image (fun a => n/a) then 28/1000 else 0)
      + ((remaining n (parity A 1)).card:ℚ)*(21/1000) := by
  have partition := parity_split n A
  linarith [even_total hn A hA large,odd_total hn A hA large,charge_bound hn A hA sep]

/-- Odd denominators in classes with a potentially positive deficit. -/
@[expose] def activeOdd (n : ℕ) (A : Finset ℕ) :=
  (parity A 1).filter (fun a => 3≤n/a ∧ n/a≠5)

private theorem active_mass_bound {n : ℕ} (hn : 1000000≤n) (A : Finset ℕ)
    (hA : A ⊆ Icc 1 n) (sep : ∀ a ∈ A, ∀ b ∈ A, a≠b → n<a.lcm b)
    (large : ∀ a ∈ A, n<a*a) :
    (∑ a ∈ A, (1:ℚ)/a) ≤ 928/1000 + (1/4:ℚ)*(∑ a ∈ activeOdd n A,(1:ℚ)/a) := by
  have odd : (∑ a ∈ parity A 1, ((1:ℚ)/a-charge n a)) ≤
      (1/4:ℚ)*(∑ a ∈ activeOdd n A, (1:ℚ)/a) := by
    rw [activeOdd,sum_filter,mul_sum]
    apply sum_le_sum
    intro a ha
    obtain ⟨mem,ae⟩ := mem_filter.mp ha
    have e := mem_Icc.mp (hA mem)
    have jp : 0<n/a := (Nat.le_div_iff_mul_le e.1).mpr (by simpa using e.2)
    have aq : (0:ℚ)<a := by exact_mod_cast e.1
    rw [odd_excess ae]
    split_ifs with good
    · rw [mul_one_div]
      apply div_le_div_of_nonneg_right _ aq.le
      rcases (by omega : n/a=3 ∨ n/a=4 ∨ n/a=6 ∨ 7≤n/a) with s|s|s|s
      · rw [s,show price 3=5/6 by decide +kernel]; norm_num
      · rw [s,show price 4=5/6 by decide +kernel]; norm_num
      · rw [s,show price 6=47/60 by decide +kernel]; norm_num
      · linarith [large_price s]
    · rw [mul_zero]
      apply div_nonpos_of_nonpos_of_nonneg _ aq.le
      rcases (by omega : n/a=1 ∨ n/a=2 ∨ n/a=5) with s|s|s
      · rw [s,show price 1=1 by decide +kernel]; norm_num
      · rw [s,show price 2=1 by decide +kernel]; norm_num
      · rw [s,show price 5=31/30 by decide +kernel]; norm_num
  linarith [parity_split n A,even_total hn A hA large,charge_bound hn A hA sep]

/-- These odd denominators must carry a positive absolute share of the reciprocal mass. -/
theorem active_odd_mass {n : ℕ} (hn : 1000000≤n) (A : Finset ℕ) (hA : A ⊆ Icc 1 n)
    (sep : ∀ a ∈ A, ∀ c ∈ A, a≠c → n<a.lcm c) (large : ∀ a ∈ A, n<a*a)
    (failure : (((Icc 1 n).filter (fun m => ∀ a ∈ A, ¬ a ∣ m)).card:ℚ) <
       ∑ a ∈ A, ((n%a:ℕ):ℚ)/a) :
    (36/125:ℚ) < ∑ a ∈ activeOdd n A, (1:ℚ)/a := by
  have gt : 1 < ∑ a ∈ A, (1:ℚ)/a := by
    by_contra! small
    exact (not_lt_of_ge (loss_of_sum_le_one A hA sep small)) failure
  linarith [active_mass_bound hn A hA sep large]

theorem active_odd_card {n : ℕ} (hn : 1000000≤n) (A : Finset ℕ) (hA : A ⊆ Icc 1 n)
    (sep : ∀ a ∈ A, ∀ c ∈ A, a≠c → n<a.lcm c) (large : ∀ a ∈ A, n<a*a)
    (failure : (((Icc 1 n).filter (fun m => ∀ a ∈ A, ¬ a ∣ m)).card:ℚ) <
       ∑ a ∈ A, ((n%a:ℕ):ℚ)/a) :
    36*(n.sqrt+1) < 125*(activeOdd n A).card := by
  let B := activeOdd n A
  have low := active_odd_mass hn A hA sep large failure
  have pos : (0:ℚ)<n.sqrt+1 := by positivity
  have high : (∑ a ∈ B,(1:ℚ)/a) ≤ (B.card:ℚ)/(n.sqrt+1) := by
    calc
      _ ≤ ∑ _ ∈ B,(1:ℚ)/(n.sqrt+1) := by
        apply sum_le_sum
        intro a ha
        have mem := (mem_filter.mp (mem_filter.mp ha).1).1
        have l := Nat.sqrt_lt.mpr (large a mem)
        exact div_le_div_of_nonneg_left (by norm_num) pos (by exact_mod_cast (by omega : n.sqrt+1≤a))
      _ = _ := by rw [sum_const,nsmul_eq_mul,mul_one_div]
  change (36/125:ℚ) < ∑ a ∈ B,(1:ℚ)/a at low
  have strict := (lt_div_iff₀ pos).mp (low.trans_le high)
  have res : 36*((n.sqrt:ℚ)+1)<125*(B.card:ℚ) := by linarith
  exact_mod_cast res

/-- Four distinct quotients must occur among the odd denominators, excluding 1, 2 and 5. -/
theorem four_odd_quotients {n : ℕ} (hn : 1000000≤n) (A : Finset ℕ) (hA : A ⊆ Icc 1 n)
    (sep : ∀ a ∈ A, ∀ c ∈ A, a≠c → n<a.lcm c) (large : ∀ a ∈ A, n<a*a)
    (failure : (((Icc 1 n).filter (fun m => ∀ a ∈ A, ¬ a ∣ m)).card:ℚ) <
       ∑ a ∈ A, ((n%a:ℕ):ℚ)/a) :
    4 ≤ (((parity A 1).image (fun a => n/a)).filter (fun j => 3≤j ∧ j≠5)).card := by
  have gt : 1 < ∑ a ∈ A, (1:ℚ)/a := by
    by_contra! small
    exact (not_lt_of_ge (loss_of_sum_le_one A hA sep small)) failure
  let O := parity A 1
  let J := O.image (fun a => n/a)
  have h := gt.trans_le (odd_support_bound hn A hA sep large)
  change 1 < 928/1000+(if 3∈J then (28/1000:ℚ) else 0)+((remaining n O).card:ℚ)*(21/1000) at h
  change 4≤(J.filter (fun j => 3≤j ∧ j≠5)).card
  by_cases three : 3∈J
  · have split : J.filter (fun j => 3≤j ∧ j≠5) = insert 3 (remaining n O) := by
      ext j
      simp only [mem_insert,remaining,mem_filter]
      change j∈J ∧ 3≤j ∧ j≠5 ↔ j=3 ∨ j∈J ∧ 4≤j ∧ j≠5
      by_cases e : j=3
      · subst j; simp [three]
      · have lev : (3≤j) ↔ 4≤j := by omega
        simp [e,lev]
    have threeout : 3∉remaining n O := by simp [remaining]
    rw [split,card_insert_of_notMem threeout]
    rw [if_pos three] at h
    by_contra! small
    have c : ((remaining n O).card:ℚ)≤2 := by exact_mod_cast (by omega : (remaining n O).card≤2)
    linarith
  · have split : J.filter (fun j => 3≤j ∧ j≠5) = remaining n O := by
      ext j
      simp only [remaining,mem_filter]
      change j∈J ∧ 3≤j ∧ j≠5 ↔ j∈J ∧ 4≤j ∧ j≠5
      by_cases e : j=3
      · subst j; simp [three]
      · have lev : (3≤j) ↔ 4≤j := by omega
        simp [lev]
    rw [split]
    rw [if_neg three] at h
    by_contra! small
    have c : ((remaining n O).card:ℚ)≤3 := by exact_mod_cast (by omega : (remaining n O).card≤3)
    linarith

#print axioms active_odd_mass
#print axioms active_odd_card
#print axioms parity_budget
#print axioms odd_support_bound
#print axioms four_odd_quotients

end Erdos542Packing.OddQuotients
