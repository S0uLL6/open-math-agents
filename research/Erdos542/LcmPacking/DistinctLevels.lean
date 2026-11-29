module
public import QuotientProfile

public section
open Finset
namespace Erdos542Packing.DistinctLevels
open QuotientProfile

private def cells (n i : ℕ) := Ioc (i*n/120) ((i+1)*n/120)

private theorem cell_mass {n i : ℕ} (hn : 0<n) (hi : 0<i) :
    (∑ a ∈ cells n i, (1:ℚ)/a) ≤ (1+120/(n:ℚ))/i := by
  have hcard : (cells n i).card ≤ n/120+1 := by
    unfold cells
    rw [Nat.card_Ioc,Nat.add_mul,one_mul]
    omega
  have hcount : ((cells n i).card:ℚ) ≤ (n:ℚ)/120+1 := by
    have h : ((cells n i).card:ℚ) ≤ ((n/120:ℕ):ℚ)+1 := by exact_mod_cast hcard
    have u : ((n/120:ℕ):ℚ)*120 ≤ (n:ℚ) := by exact_mod_cast Nat.div_mul_le_self n 120
    linarith
  have ip : (0:ℚ)<i := by exact_mod_cast hi
  have np : (0:ℚ)<n := by exact_mod_cast hn
  calc
    _ ≤ ∑ _ ∈ cells n i, (120:ℚ)/(i*n) := by
      apply sum_le_sum
      intro a ha
      have e := mem_Ioc.mp ha
      have ap : (0:ℚ)<a := by exact_mod_cast (by omega : 0<a)
      have lo : i*n < a*120 := (Nat.div_lt_iff_lt_mul (by decide : 0<120)).mp e.1
      rw [div_le_div_iff₀ ap (mul_pos ip np)]
      have := (show (i:ℚ)*n<(a:ℚ)*120 by exact_mod_cast lo)
      linarith
    _ ≤ ((n:ℚ)/120+1)*(120/(i*n)) := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcount (by positivity)
    _ = _ := by field_simp

private theorem join_cells (n l k : ℕ) :
    ∑ i ∈ range k, ∑ a ∈ cells n (l+i), (1:ℚ)/a =
      ∑ a ∈ Ioc (l*n/120) ((l+k)*n/120), (1:ℚ)/a := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ,ih]
    apply sum_Ioc_consecutive (fun a : ℕ => (1:ℚ)/a)
    · exact Nat.div_le_div_right (Nat.mul_le_mul_right n (by omega))
    · exact Nat.div_le_div_right (Nat.mul_le_mul_right n (by omega))

private theorem mass_span {n l k : ℕ} (hn : 1000000≤n) (hl : 0<l) :
    (∑ a ∈ Ioc (l*n/120) ((l+k)*n/120), (1:ℚ)/a) ≤
      (1000120/1000000 : ℚ)*(∑ i ∈ range k, (1:ℚ)/(l+i)) := by
  have f : (1:ℚ)+120/n ≤ 1000120/1000000 := by
    have h : (120:ℚ)/n≤120/1000000 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by exact_mod_cast hn)
    linarith
  rw [← join_cells,mul_sum]
  apply sum_le_sum
  intro i _
  apply (cell_mass (by omega : 0<n) (by omega : 0<l+i)).trans
  push_cast
  rw [mul_one_div]
  exact div_le_div_of_nonneg_right f (by positivity)

@[expose] def row (n j : ℕ) (A : Finset ℕ) : Finset ℕ := A.filter (fun a => n/a=j)

@[expose] def gain (n j : ℕ) (A : Finset ℕ) : ℚ :=
  (1-top j)*(∑ a ∈ row n j A, (1:ℚ)/a)

theorem special_rows {n : ℕ} (hn : 1000000≤n) (A : Finset ℕ) (hA : A ⊆ Icc 1 n) :
    gain n 2 A ≤ 205/1000 ∧ gain n 4 A ≤ 95/1000 := by
  have refine2 : row n 2 A ⊆ Ioc (40*n/120) ((40+20)*n/120) := by
    intro a ha
    obtain ⟨mem,eqn⟩ := mem_filter.mp ha
    have ap := (mem_Icc.mp (hA mem)).1
    have lt : n<3*a := (Nat.div_lt_iff_lt_mul ap).mp (by omega : n/a<3)
    have le : 2*a≤n := (Nat.le_div_iff_mul_le ap).mp (by omega : 2≤n/a)
    exact mem_Ioc.mpr ⟨by omega,by omega⟩
  have refine4 : row n 4 A ⊆ Ioc (24*n/120) ((24+6)*n/120) := by
    intro a ha
    obtain ⟨mem,eqn⟩ := mem_filter.mp ha
    have ap := (mem_Icc.mp (hA mem)).1
    have lt : n<5*a := (Nat.div_lt_iff_lt_mul ap).mp (by omega : n/a<5)
    have le : 4*a≤n := (Nat.le_div_iff_mul_le ap).mp (by omega : 4≤n/a)
    exact mem_Ioc.mpr ⟨by omega,by omega⟩
  have g2 : (1/2:ℚ)*((1000120/1000000)*(∑ i ∈ range 20, (1:ℚ)/(40+i))) ≤ 205/1000 := by decide +kernel
  have g4 : (5/12:ℚ)*((1000120/1000000)*(∑ i ∈ range 6, (1:ℚ)/(24+i))) ≤ 95/1000 := by decide +kernel
  constructor
  · have h := (sum_le_sum_of_subset_of_nonneg (f:=fun a : ℕ => (1:ℚ)/a) refine2 (by intros; positivity)).trans
      (mass_span (k:=20) hn (by decide : 0<40))
    rw [gain,show 1-top 2=(1/2:ℚ) by decide +kernel]
    exact (mul_le_mul_of_nonneg_left h (by norm_num)).trans g2
  · have h := (sum_le_sum_of_subset_of_nonneg (f:=fun a : ℕ => (1:ℚ)/a) refine4 (by intros; positivity)).trans
      (mass_span (k:=6) hn (by decide : 0<24))
    rw [gain,show 1-top 4=(5/12:ℚ) by decide +kernel]
    exact (mul_le_mul_of_nonneg_left h (by norm_num)).trans g4

private theorem toplow {j : ℕ} (hj : 0<j) : (1/2:ℚ)≤top j := by
  have jp : (0:ℚ)<j := by exact_mod_cast hj
  calc
    (1/2:ℚ) ≤ ((Ioc (j/2) j).card:ℚ)*(1/j) := by
      rw [Nat.card_Ioc,mul_one_div,le_div_iff₀ jp]
      have h : (j:ℚ) ≤ 2*((j-j/2:ℕ):ℚ) := by exact_mod_cast (by omega : j≤2*(j-j/2))
      linarith
    _ = ∑ _ ∈ Ioc (j/2) j, (1:ℚ)/j := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := by
      apply sum_le_sum
      intro a ha
      have e := mem_Ioc.mp ha
      exact div_le_div_of_nonneg_left (by norm_num) (by exact_mod_cast (by omega : 0<a)) (by exact_mod_cast e.2)

theorem row_width {n j b : ℕ} (hj : 0<j) (bp : 0<b) (bj : n/b=j) :
    j*(n/j-b)<b := by
  have lb := Nat.div_mul_le_self n b
  rw [bj] at lb
  have lo : b≤n/j := (Nat.le_div_iff_mul_le (hj)).mpr (by simpa [Nat.mul_comm] using lb)
  have hi : n<(j+1)*b := (Nat.div_lt_iff_lt_mul bp).mp (by omega : n/b<j+1)
  have prod := Nat.div_mul_le_self n j
  rw [Nat.mul_sub,Nat.mul_comm j (n/j)]
  rw [Nat.add_mul,one_mul] at hi
  omega

/-- The reciprocal mass in one quotient class is bounded using the width above its least member. -/
theorem row_mass {n j : ℕ} (hn : 1000000≤n) (hj : 0<j)
    (A : Finset ℕ) (hA : A ⊆ Icc 1 n) (large : ∀ a ∈ A, n<a*a) :
    (∑ a ∈ row n j A, (1:ℚ)/a) ≤ 1/j+1/1000 := by
  let S := row n j A
  by_cases ne : S.Nonempty
  swap
  · have z := not_nonempty_iff_eq_empty.mp ne
    change (∑ a ∈ S, (1:ℚ)/a) ≤ 1/j+1/1000
    rw [z,sum_empty]
    positivity
  let b := S.min' ne
  have bm : b∈S := S.min'_mem ne
  obtain ⟨bA,bj⟩ := mem_filter.mp bm
  have bp := (mem_Icc.mp (hA bA)).1
  have bg : 1000≤b := by
    by_contra! bl
    have less : b*b≤999*999 := Nat.mul_le_mul (by omega) (by omega)
    have := large b bA
    omega
  have counts : S.card≤n/j-b+1 := by
    have sub : S⊆Icc b (n/j) := by
      intro a ha
      have am := (mem_filter.mp ha).2
      have le := Nat.div_mul_le_self n a
      rw [am] at le
      exact mem_Icc.mpr ⟨S.min'_le a ha,(Nat.le_div_iff_mul_le (by omega : 0<j)).mpr (by simpa [Nat.mul_comm] using le)⟩
    have hcount := card_le_card sub
    rw [Nat.card_Icc] at hcount
    have bmem := sub bm
    have le := (mem_Icc.mp bmem).2
    omega
  have bound := row_width hj bp bj
  have jp : (0:ℚ)<j := by exact_mod_cast (by omega : 0<j)
  have bq : (0:ℚ)<b := by exact_mod_cast bp
  have cr : (S.card:ℚ) ≤ ((n/j-b:ℕ):ℚ)+1 := by exact_mod_cast counts
  have wid : (j:ℚ)*((n/j-b:ℕ):ℚ) ≤ b := by exact_mod_cast bound.le
  change (∑ a ∈ S, (1:ℚ)/a) ≤ 1/(j:ℚ)+1/1000
  calc
      _ ≤ ∑ _ ∈ S,(1:ℚ)/b := sum_le_sum (fun a ha => div_le_div_of_nonneg_left (by norm_num) bq (by exact_mod_cast S.min'_le a ha))
      _ = (S.card:ℚ)/b := by rw [sum_const,nsmul_eq_mul,mul_one_div]
      _ ≤ (((n/j-b:ℕ):ℚ)+1)/b := div_le_div_of_nonneg_right cr bq.le
      _ ≤ _ := by
        rw [add_div]
        apply add_le_add
        · rw [div_le_div_iff₀ bq jp]
          linarith
        · exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by exact_mod_cast bg)

private theorem other_rows {n j : ℕ} (hn : 1000000≤n) (hj : 3≤j) (jf : j≠4)
    (A : Finset ℕ) (hA : A ⊆ Icc 1 n) (large : ∀ a ∈ A, n<a*a) : gain n j A ≤ 95/1000 := by
  let S := row n j A
  have mass := row_mass hn (by omega : 0<j) A hA large
  change (∑ a ∈ S, (1:ℚ)/a)≤1/j+1/1000 at mass
  have nz : 0 ≤ ∑ a ∈ S, (1:ℚ)/a := sum_nonneg (fun a _ => by positivity)
  change (1-top j)*(∑ a ∈ S, (1:ℚ)/a)≤95/1000
  rcases (by omega : j=3 ∨ j=5 ∨ j=6 ∨ 7≤j) with e|e|e|e
  · rw [e,show top 3=(5/6:ℚ) by decide +kernel]
    rw [e] at mass
    linarith
  · rw [e,show top 5=(47/60:ℚ) by decide +kernel]
    rw [e] at mass
    linarith
  · rw [e,show top 6=(37/60:ℚ) by decide +kernel]
    rw [e] at mass
    linarith
  · have estimate : (1:ℚ)/j≤1/7 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by exact_mod_cast e)
    have h := mul_le_mul_of_nonneg_right (show 1-top j≤1/2 by linarith [toplow (by omega : 0<j)]) nz
    linarith

/-- Quotients other than the first two upper bands that actually occur in A. -/
@[expose] def higher (n : ℕ) (A : Finset ℕ) := (A.image (fun a => n/a)).filter (fun j => 3≤j)

/-- A uniform bound based on the number of distinct quotient levels, independent of their size. -/
theorem reciprocal_by_levels {n : ℕ} (hn : 1000000≤n) (A : Finset ℕ) (hA : A ⊆ Icc 1 n)
    (sep : ∀ a ∈ A, ∀ c ∈ A, a≠c → n<a.lcm c) (large : ∀ a ∈ A, n<a*a) :
    (∑ a ∈ A, (1:ℚ)/a) ≤ 699/1000 + (if 2∈A.image (fun a => n/a) then 205/1000 else 0) +
        ((higher n A).card:ℚ)*(95/1000) := by
  let J := A.image (fun a => n/a)
  have jpos (j : ℕ) (hj : j∈J) : 0<j := by
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hj
    have e := mem_Icc.mp (hA ha)
    exact (Nat.le_div_iff_mul_le e.1).mpr (by simpa using e.2)
  have group : (∑ j ∈ J, gain n j A) = ∑ a ∈ A, (1-top (n/a))/a := by
    calc
      _ = ∑ j ∈ J, ∑ a ∈ A.filter (fun a => n/a=j), (1-top (n/a))/a := by
        apply sum_congr rfl
        intro j _
        rw [gain,mul_sum]
        apply sum_congr rfl
        intro a ha
        rw [(mem_filter.mp ha).2,mul_one_div]
      _ = _ := sum_fiberwise_of_maps_to (fun a ha => mem_image_of_mem (fun a => n/a) ha) _
  have bound (j : ℕ) (hj : j∈J) : gain n j A ≤
      (if j=2 then (205/1000:ℚ) else 0) + (if 3≤j then (95/1000:ℚ) else 0) := by
    rcases (by have := jpos j hj; omega : j=1 ∨ j=2 ∨ 3≤j) with e|e|e
    · subst j
      simp only [gain,show top 1=1 by decide +kernel,sub_self,zero_mul]
      norm_num
    · subst j
      simpa using (special_rows hn A hA).1
    · have two : j≠2 := by omega
      simp only [two, e, if_false, if_true,zero_add]
      by_cases four : j=4
      · simpa [four] using (special_rows hn A hA).2
      · exact other_rows hn e four A hA large
  have costs := sum_le_sum bound
  rw [sum_add_distrib] at costs
  have g2 : (∑ j ∈ J, if j=2 then (205/1000:ℚ) else 0) =
      if 2∈J then 205/1000 else 0 := by simp
  have gn : (∑ j ∈ J, if 3≤j then (95/1000:ℚ) else 0) = ((higher n A).card:ℚ)*(95/1000) := by
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    rfl
  rw [g2,gn,group] at costs
  have topbound := (row_compare 101 n (by omega) (by decide)).trans
    (show top 101≤699/1000 by decide +kernel)
  have part := (quotient_charge A hA sep).trans topbound
  have identities : (∑ a ∈ A, (1:ℚ)/a) =
      (∑ a ∈ A, top (n/a)/a) + ∑ a ∈ A, (1-top (n/a))/a := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro a _
    ring
  change (∑ a ∈ A, (1:ℚ)/a) ≤ 699/1000+(if 2∈J then 205/1000 else 0) + ((higher n A).card:ℚ)*(95/1000)
  linarith

/-- A violation needs two distinct quotients at least three. Without quotient two it needs four. -/
theorem distinct_quotient_obstruction {n : ℕ} (hn : 1000000≤n) (A : Finset ℕ) (hA : A ⊆ Icc 1 n)
    (sep : ∀ a ∈ A, ∀ c ∈ A, a≠c → n<a.lcm c) (large : ∀ a ∈ A, n<a*a)
    (failure : (((Icc 1 n).filter (fun m => ∀ a ∈ A, ¬ a ∣ m)).card:ℚ) <
       ∑ a ∈ A, ((n%a:ℕ):ℚ)/a) :
    2≤(higher n A).card ∧ (2∉A.image (fun a => n/a) → 4≤(higher n A).card) := by
  have gt : 1 < ∑ a ∈ A, (1:ℚ)/a := by
    by_contra! small
    exact (not_lt_of_ge (loss_of_sum_le_one A hA sep small)) failure
  have h := gt.trans_le (reciprocal_by_levels hn A hA sep large)
  constructor
  · by_contra! small
    have c : ((higher n A).card:ℚ)≤1 := by exact_mod_cast (by omega : (higher n A).card≤1)
    split_ifs at h <;> linarith
  · intro no
    rw [if_neg no] at h
    by_contra! small
    have c : ((higher n A).card:ℚ)≤3 := by exact_mod_cast (by omega : (higher n A).card≤3)
    linarith

#print axioms reciprocal_by_levels
#print axioms distinct_quotient_obstruction

end Erdos542Packing.DistinctLevels
