module
public import OddTail
public import Mathlib.Algebra.BigOperators.Intervals

public section
open Finset
namespace Erdos542Packing.QuotientProfile

/-- Harmonic mass of the integers in the upper half of a row of length j. -/
@[expose] def top (j : ℕ) : ℚ := ∑ h ∈ Ioc (j/2) j, (1:ℚ)/h

private theorem odd_increment (k : ℕ) :
    top (2*k+1) = top (2*(k+1)+1) + 1/((2*(k:ℚ)+2)*(2*k+3)) := by
  have hincr := sum_Ioc_consecutive (fun h : ℕ => (1:ℚ)/h) (Nat.le_succ k)
    (show k+1 ≤ 2*k+1 by omega)
  rw [Nat.Ioc_succ_singleton, sum_singleton] at hincr
  have e : (2*(k+1)+1)/2=k+1 := by omega
  have e' : (2*k+1)/2=k := by omega
  simp only [top,e,e']
  rw [show 2*(k+1)+1=(2*k+1+1)+1 by omega,
    sum_Ioc_succ_top (by omega : k+1≤2*k+1+1),
    sum_Ioc_succ_top (by omega : k+1≤2*k+1),← hincr]
  have p : (0:ℚ)<k+1 := by positivity
  push_cast
  rw [show (2*(k:ℚ)+1+1)=2*k+2 by ring,show (2*(k:ℚ)+2+1)=2*k+3 by ring]
  change _ + (∑ i ∈ Ioc (k+1) (2*k+1), (1:ℚ)/i) = _ + _ + _ + _
  have frac : 1/((k:ℚ)+1) = 1/(2*k+2)+1/(2*k+3)+1/((2*k+2)*(2*k+3)) := by
    field_simp
    ring
  linarith

private theorem odd_step (k : ℕ) : top (2*(k+1)+1) ≤ top (2*k+1) := by
  linarith [odd_increment k, show (0:ℚ) ≤ 1/((2*(k:ℚ)+2)*(2*k+3)) by positivity]

theorem row_compare (j n : ℕ) (hn : j ≤ n) (odd : j%2=1) : top n ≤ top j := by
  let k := n/2
  have mono : Antitone (fun t : ℕ => top (2*t+1)) := antitone_nat_of_succ_le odd_step
  have h := mono (show j/2≤k by dsimp [k]; omega)
  dsimp only at h
  rw [show 2*(j/2)+1=j by omega] at h
  apply le_trans _ h
  by_cases nodd : n%2=1
  · exact le_of_eq (congrArg top (by dsimp [k]; omega))
  · have both : 2*k=n := by dsimp [k]; omega
    have half : (n+1)/2=n/2 := by omega
    rw [both]
    simp only [top,half]
    rw [sum_Ioc_succ_top (by omega : n/2≤n)]
    exact le_add_of_nonneg_right (by positivity)

private def charge (n m : ℕ) : ℚ := if n/2<m then 1/m else 0

private theorem filtered_top (j : ℕ) (f : ℕ → ℚ) :
    (∑ h ∈ Icc 1 j, if j/2<h then f h else 0) = ∑ h ∈ Ioc (j/2) j, f h := by
  rw [← sum_filter]
  congr 1
  ext h
  simp only [mem_filter, mem_Icc, mem_Ioc]
  omega

private theorem charge_row (n a : ℕ) (ha : 0<a) :
    top (n/a)/a = ∑ h ∈ Icc 1 (n/a), charge n (h*a) := by
  have step (h : ℕ) : (n/a)/2<h ↔ n/2<h*a := by
    rw [Nat.div_lt_iff_lt_mul (by decide : 0<2),Nat.div_lt_iff_lt_mul ha,
      Nat.div_lt_iff_lt_mul (by decide : 0<2)]
    ring_nf
  have eq' := filtered_top (n/a) (fun h : ℕ => (1:ℚ)/h)
  rw [top,← eq',div_eq_mul_inv,sum_mul]
  apply sum_congr rfl
  intro h _
  unfold charge
  by_cases hh : n/2<h*a
  · rw [if_pos ((step h).mpr hh),if_pos hh]
    simp [Nat.cast_mul,div_eq_mul_inv,mul_comm]
  · have no : ¬ (n/a)/2<h := fun p => hh ((step h).mp p)
    simp [hh,no]

/-- Upper-half points which are not multiples of any member of A. -/
@[expose] def unused (n : ℕ) (A : Finset ℕ) : Finset ℕ :=
  (Icc 1 n).filter (fun m => n/2<m ∧ ∀ a ∈ A, ¬a∣m)

/-- The missing mass of the quotient profile is exactly the reciprocal weight of unused points. -/
theorem quotient_balance {n : ℕ} (A : Finset ℕ) (hA : A ⊆ Icc 1 n)
    (sep : ∀ a ∈ A, ∀ c ∈ A, a≠c → n<a.lcm c) :
    (∑ a ∈ A, top (n/a)/a) + (∑ m ∈ unused n A, (1:ℚ)/m) = top n := by
  have eqn : (∑ a ∈ A, top (n/a)/a) =
      ∑ m ∈ Icc 1 n, ∑ a ∈ A, if a ∣ m then charge n m else 0 := by
    rw [sum_comm]
    apply sum_congr rfl
    intro a ha
    exact (charge_row n a (mem_Icc.mp (hA ha)).1).trans (weighted_multiples n a (mem_Icc.mp (hA ha)).1 (charge n))
  rw [eqn, unused, sum_filter, ← sum_add_distrib,top, ← filtered_top n (fun h : ℕ => (1:ℚ)/h)]
  apply sum_congr rfl
  intro m hm
  by_cases hit : ∃ a ∈ A, a∣m
  · obtain ⟨a,ha,hd⟩ := hit
    have used : ¬(n/2<m ∧ ∀ b ∈ A, ¬b∣m) := fun h => h.2 a ha hd
    rw [if_neg used,add_zero,sum_eq_single_of_mem a ha]
    · simp [hd,charge]
    · intro b hb ba
      apply if_neg
      intro hm'
      exact (not_lt_of_ge ((Nat.le_of_dvd (mem_Icc.mp hm).1 (Nat.lcm_dvd hm' hd)).trans
        (mem_Icc.mp hm).2)) (sep b hb a ha ba)
  · have miss : ∀ a ∈ A, ¬a∣m := fun a ha hd => hit ⟨a,ha,hd⟩
    have zero : (∑ a ∈ A, if a∣m then charge n m else 0) = 0 :=
      sum_eq_zero (fun a ha => if_neg (miss a ha))
    rw [zero,zero_add]
    by_cases hi : n/2<m
    · rw [if_pos ⟨hi,miss⟩,if_pos hi]
    · rw [if_neg (fun h => hi h.1),if_neg hi]

/-- Exact upper-half constraint on the full quotient distribution of any separated set. -/
theorem quotient_charge {n : ℕ} (A : Finset ℕ) (hA : A ⊆ Icc 1 n)
    (sep : ∀ a ∈ A, ∀ c ∈ A, a≠c → n<a.lcm c) :
    (∑ a ∈ A, top (n/a)/a) ≤ top n := by
  have := quotient_balance A hA sep
  have nz : 0 ≤ ∑ m ∈ unused n A, (1:ℚ)/m := sum_nonneg (fun _ _ => by positivity)
  linarith

/-- Odd quotients imply the reciprocal bound for denominators of either parity. -/
theorem odd_quotients {n : ℕ} (A : Finset ℕ) (hA : A ⊆ Icc 1 n)
    (sep : ∀ a ∈ A, ∀ c ∈ A, a≠c → n<a.lcm c) (odd : ∀ a ∈ A, (n/a)%2=1) :
    (∑ a ∈ A, (1:ℚ)/a) ≤ 1 := by
  by_cases nz : n=0
  · subst n
    have z : A=∅ := eq_empty_of_forall_notMem (fun a ha => by have := mem_Icc.mp (hA ha); omega)
    simp [z]
  have hn : (0:ℚ)<n := by exact_mod_cast (by omega : 0<n)
  have top_pos : 0<top n := by
    apply sum_pos' (fun h _ => by positivity)
    exact ⟨n,mem_Ioc.mpr ⟨by omega,le_rfl⟩,by positivity⟩
  have bound : top n*(∑ a ∈ A, (1:ℚ)/a) ≤ top n := by
    apply le_trans _ (quotient_charge A hA sep)
    rw [mul_sum]
    apply sum_le_sum
    intro a ha
    rw [mul_one_div]
    exact div_le_div_of_nonneg_right (row_compare (n/a) n (Nat.div_le_self ..) (odd a ha)) (by positivity)
  apply (mul_le_mul_iff_right₀ top_pos).mp
  simpa using bound

theorem odd_quotient_loss {n : ℕ} (A : Finset ℕ) (hA : A ⊆ Icc 1 n)
    (sep : ∀ a ∈ A, ∀ c ∈ A, a≠c → n<a.lcm c) (odd : ∀ a ∈ A, (n/a)%2=1) :
    ∑ a ∈ A, ((n%a:ℕ):ℚ)/a ≤ (((Icc 1 n).filter (fun m => ∀ a ∈ A, ¬ a ∣ m)).card:ℚ) :=
  loss_of_sum_le_one A hA sep (odd_quotients A hA sep odd)

private theorem odd_gap (j n : ℕ) (odd : j%2=1) (hn : 2*j+1≤n) :
    top n + 1/(18*(j:ℚ)) ≤ top j := by
  let k := j/2
  have kj : j=2*k+1 := by dsimp [k]; omega
  have steps (s : ℕ) (hs : s≤k+1) :
      (s:ℚ)/((4*(k:ℚ)+3)^2) ≤ top (2*k+1) - top (2*(k+s)+1) := by
    induction s with
    | zero => simp
    | succ s ih =>
      have prev := ih (by omega)
      have d : (2*((k+s:ℕ):ℚ)+2)*(2*((k+s:ℕ):ℚ)+3) ≤ (4*(k:ℚ)+3)^2 := by
        rw [sq]
        have sk : (s:ℚ)≤k := by exact_mod_cast (by omega : s≤k)
        push_cast
        apply mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
      have delta := div_le_div_of_nonneg_left (a := (1:ℚ)) (by norm_num)
        (show 0<(2*((k+s:ℕ):ℚ)+2)*(2*((k+s:ℕ):ℚ)+3) by positivity) d
      have step := odd_increment (k+s)
      rw [show k+s.succ=(k+s)+1 by omega]
      push_cast
      rw [add_div]
      linarith
  have tail := steps (k+1) (by omega)
  have endval := row_compare (2*(k+(k+1))+1) n (by omega) (by omega)
  have frac : 1/(18*((2*k+1:ℕ):ℚ)) ≤ ((k+1:ℕ):ℚ)/((4*(k:ℚ)+3)^2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    push_cast
    nlinarith [sq_nonneg (k:ℚ)]
  rw [kj]
  linarith

private theorem even_gap (j n : ℕ) (even : j%2≠1) (hn : j+1≤n) :
    top n ≤ top j + 1/((j:ℚ)+1) := by
  have h := row_compare (j+1) n hn (by omega)
  refine h.trans_eq ?_
  simp only [top,show (j+1)/2=j/2 by omega, sum_Ioc_succ_top (by omega : j/2≤j)]
  push_cast
  rfl

private theorem parity_price (n a : ℕ) (h3 : 3≤a) (hle : a≤n) :
    top n/a + (if (n/a)%2=1 then 1/(18*(n:ℚ)) else -(1/(n:ℚ))) ≤ top (n/a)/a := by
  let j := n/a
  have ap : 0<a := by omega
  have jp : 1≤j := (Nat.le_div_iff_mul_le ap).mpr (by simpa using hle)
  have lm : j*a≤n := Nat.div_mul_le_self n a
  have hm : n<(j+1)*a := (Nat.div_lt_iff_lt_mul ap).mp (show n/a<j+1 by dsimp [j];omega)
  have j3 : j*3≤n := (Nat.mul_le_mul_left j h3).trans lm
  have aq : (0:ℚ)<a := by exact_mod_cast ap
  have nq : (0:ℚ)<n := by exact_mod_cast (by omega : 0<n)
  have jq : (0:ℚ)<j := by exact_mod_cast jp
  change top n/a + (if j%2=1 then 1/(18*(n:ℚ)) else -(1/(n:ℚ))) ≤ top j/a
  split_ifs with odd
  · have gap := div_le_div_of_nonneg_right (odd_gap j n odd (by omega)) aq.le
    rw [add_div] at gap
    have frac : (1:ℚ)/(18*n) ≤ (1/(18*j))/a := by
      rw [div_div]
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      have lm' : (j:ℚ)*a≤n := by exact_mod_cast lm
      linarith
    linarith
  · have gap := div_le_div_of_nonneg_right (even_gap j n odd (by omega)) aq.le
    rw [add_div] at gap
    have frac : (1/((j:ℚ)+1))/a ≤ 1/n := by
      rw [div_div]
      exact div_le_div_of_nonneg_left (by norm_num) nq (by exact_mod_cast hm.le)
    linarith

/-- A violation of the reciprocal bound forces even quotients to occur in positive proportion. -/
theorem even_quotient_obstruction {n : ℕ} (A : Finset ℕ) (hA : A ⊆ Icc 1 n)
    (sep : ∀ a ∈ A, ∀ c ∈ A, a≠c → n<a.lcm c)
    (dem : ∀ a ∈ A, 3≤a) (bad : 1 < ∑ a ∈ A, (1:ℚ)/a) :
    (A.filter (fun a => (n/a)%2=1)).card + 18*(unused n A).card < 18*(A.filter (fun a => (n/a)%2=0)).card := by
  have ne : A.Nonempty := by
    by_contra! h
    norm_num [h] at bad
  obtain ⟨a,ha⟩ := ne
  have np : 0<n := (Nat.lt_of_lt_of_le (mem_Icc.mp (hA ha)).1 (mem_Icc.mp (hA ha)).2)
  have nq : (0:ℚ)<n := by exact_mod_cast np
  have tp : 0<top n := by
    apply sum_pos' (fun h _ => by positivity)
    exact ⟨n,mem_Ioc.mpr ⟨by omega,le_rfl⟩,by positivity⟩
  let pos (a : ℕ) := (n/a)%2=1
  let neg (a : ℕ) := (n/a)%2=0
  have identity : (∑ a ∈ A, if pos a then (1:ℚ)/(18*n) else -(1/(n:ℚ))) =
      ((A.filter pos).card:ℚ)/(18*n) - ((A.filter neg).card:ℚ)/n := by
    calc
      _ = ∑ a ∈ A, ((if pos a then (1:ℚ)/(18*n) else 0)
        + (if neg a then -(1/(n:ℚ)) else 0)) := by
        apply sum_congr rfl
        intro b _
        dsimp [pos,neg]
        split_ifs <;> first | omega | ring
      _ = _ := by
        rw [sum_add_distrib, ← sum_filter, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
        ring
  have paid : top n*(∑ a ∈ A, (1:ℚ)/a) +
      (((A.filter pos).card:ℚ)/(18*n) - ((A.filter neg).card:ℚ)/n) ≤ ∑ a ∈ A, top (n/a)/a := by
    rw [← identity, mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro b hb
    rw [mul_one_div]
    exact parity_price n b (dem b hb) (mem_Icc.mp (hA hb)).2
  have missing : ((unused n A).card:ℚ)/n ≤ ∑ m ∈ unused n A, (1:ℚ)/m := by
    calc
      _ = ∑ _ ∈ unused n A, (1:ℚ)/n := by rw [sum_const,nsmul_eq_mul,mul_one_div]
      _ ≤ _ := by
        apply sum_le_sum
        intro m hm
        have h := mem_Icc.mp (mem_filter.mp hm).1
        exact div_le_div_of_nonneg_left (by norm_num) (by exact_mod_cast h.1) (by exact_mod_cast h.2)
  have upper := (add_le_add paid missing).trans_eq (quotient_balance A hA sep)
  have strict := mul_lt_mul_of_pos_left bad tp
  have combine : (((A.filter pos).card:ℚ)+18*(unused n A).card)/(18*n) =
      ((A.filter pos).card:ℚ)/(18*n) + ((unused n A).card:ℚ)/n := by
    field_simp
  have ratio : (((A.filter pos).card:ℚ)+18*(unused n A).card)/(18*n) < ((A.filter neg).card:ℚ)/n := by
    rw [combine]
    linarith
  rw [div_lt_div_iff₀ (by positivity) nq] at ratio
  have := (mul_lt_mul_iff_left₀ nq).mp (show (((A.filter pos).card:ℚ)+18*(unused n A).card)*n < (18*((A.filter neg).card:ℚ))*n by linarith)
  exact_mod_cast this

theorem even_quotient_proportion {n : ℕ} (A : Finset ℕ) (hA : A ⊆ Icc 1 n)
    (sep : ∀ a ∈ A, ∀ c ∈ A, a≠c → n<a.lcm c)
    (dem : ∀ a ∈ A, 3≤a) (bad : 1 < ∑ a ∈ A, (1:ℚ)/a) :
    (A.filter (fun a => (n/a)%2=1)).card < 18*(A.filter (fun a => (n/a)%2=0)).card := by
  have := even_quotient_obstruction A hA sep dem bad
  omega

/-- Combining the two obstructions, a hypothetical registered counterexample must have
an unbounded number of even-quotient denominators if n is unbounded. -/
theorem counterexample_quotient_growth {n : ℕ} (hn : 1000000≤n)
    (A : Finset ℕ) (hA : A ⊆ Icc 1 n)
    (sep : ∀ a ∈ A, ∀ c ∈ A, a≠c → n<a.lcm c) (large : ∀ a ∈ A, n<a*a)
    (failure : (((Icc 1 n).filter (fun m => ∀ a ∈ A, ¬ a ∣ m)).card:ℚ) <
       ∑ a ∈ A, ((n%a:ℕ):ℚ)/a) :
    n.sqrt+1 + 18000*(unused n A).card < 19000*(A.filter (fun a => (n/a)%2=0)).card := by
  have reciprocal : 1 < ∑ a ∈ A, (1:ℚ)/a := by
    by_contra! wrong
    exact (not_lt_of_ge (loss_of_sum_le_one A hA sep wrong)) failure
  have age (a : ℕ) (ha : a∈A) : 3≤a := by
    by_contra! neg
    have := large a ha
    interval_cases a <;> omega
  have need := even_quotient_obstruction A hA sep age reciprocal
  have many := OddTail.odd_tail_card hn A hA sep large failure
  have size := card_le_card (filter_subset (fun a => a%2=1 ∧ 11*a≤n) A)
  have oddEven := A.card_filter_add_card_filter_not (fun a => (n/a)%2=1)
  have eqn : A.filter (fun a => ¬(n/a)%2=1) = A.filter (fun a => (n/a)%2=0) := by
    apply filter_congr
    intro a _
    have h := Nat.mod_lt (n/a) (by decide : 0<2)
    change (¬(n/a)%2=1) ↔ (n/a)%2=0
    omega
  rw [eqn] at oddEven
  omega

#print axioms counterexample_quotient_growth
#print axioms quotient_balance
#print axioms even_quotient_obstruction
#print axioms even_quotient_proportion

#print axioms quotient_charge
#print axioms odd_quotients
#print axioms odd_quotient_loss

end Erdos542Packing.QuotientProfile
