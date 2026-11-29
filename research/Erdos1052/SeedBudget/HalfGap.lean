import SeedBudget.SmallFactor

namespace Erdos1052SeedBudget

open Finset ForestSix
namespace HalfForest

/-- A common denominator multiple for all odd prime prefixes seen by the certificate. -/
@[expose, irreducible] def gapDen : ℕ := ∏ q∈Icc 1 (2^33 : ℕ),q

theorem gapDen_pos : 0<gapDen := by
  unfold gapDen
  exact prod_pos fun p h => (mem_Icc.mp h).1

theorem prefix_near {S : Finset ℕ} (hS : Admissible S)
    (lower : 2187*(2:ℚ)^64/(2048*(2^64+1))≤∏ p∈S,abundance p)
    (upper : (∏ p∈S,abundance p)*2048<2187+1/(gapDen:ℚ))
    (L : ℕ) (lb : 4≤L) (hi : L≤33) : inWindow L (S.filter (·≤2^L))=true := by
  let N := 2^L
  let P := S.filter (·≤N)
  let num := ∏ p∈P,(p+1)
  let den := ∏ p∈P,p
  let A : ℚ := ∏ p∈S,abundance p
  have sub : P⊆S := filter_subset _ _
  have pay := (sum_le_sum (s:=P) (fun p _ => spentAt_le p)).trans
    ((sum_le_sum_of_subset (f:=fun p : ℕ => (p+1).factorization 3) sub).trans hS.budget)
  have uniq (q : ℕ) (h : q∈P) : (P.filter (fun r => q∣r+1)).card≤1 := by
    apply card_le_one.mpr
    intro p hp r hr
    obtain ⟨pm,pd⟩ := mem_filter.mp hp
    obtain ⟨rm,rd⟩ := mem_filter.mp hr
    have q2 : q≠2 := by rintro rfl; exact hS.absent _ (sub h) (by decide)
    have q3 : q≠3 := by rintro rfl; exact hS.absent _ (sub h) (by decide)
    exact hS.unique q (hS.prime q (sub h)) q2 q3 p (sub pm) r (sub rm) pd rd
  have dp : (0:ℚ)<den := by exact_mod_cast prod_pos (fun p h => (hS.prime p (sub h)).pos)
  have atP : (∏ p∈P,abundance p)=(num:ℚ)/den := by
    simp [abundance_eq,prod_div_distrib,num,den]
  have all (p : ℕ) (h : p∈S) : 1≤abundance p := by
    rw [abundance_eq,le_div_iff₀ (by exact_mod_cast (hS.prime p h).pos : (0:ℚ)<p)]
    linarith
  have le := prod_le_prod_of_subset_of_one_le (f:=abundance) sub
    (fun p h => zero_le_one.trans (all p (sub h))) (fun p h _ => all p h)
  change _≤A at le
  rw [atP] at le
  have cut1 : 2048*num<2187*den := by
    have odds : ∀ p∈P,Odd p := fun p h => (hS.prime p (sub h)).odd_of_ne_two (fun e => hS.absent 2 (e ▸ sub h) (by decide))
    have oddprod (T : Finset ℕ) (o : ∀ p∈T,Odd p) : Odd (∏ p∈T,p) := by
      induction T using Finset.induction_on with
      | empty => simp
      | insert p T hp ih => rw [prod_insert hp]; exact (o p (mem_insert_self _ _)).mul (ih (fun q m => o q (mem_insert_of_mem m)))
    obtain ⟨t,ht⟩ := oddprod P odds
    change den=2*t+1 at ht
    have ds : den≤gapDen := by
      unfold gapDen
      apply prod_le_prod_of_subset_of_one_le (f:=id) (s:=P)
      · intro p h
        exact mem_Icc.mpr ⟨(hS.prime p (sub h)).one_le, (mem_filter.mp h).2.trans (Nat.pow_le_pow_right (by decide : 0<2) hi)⟩
      · simp
      · intro p m _; exact (mem_Icc.mp m).1
    have dpos : (0:ℚ)<gapDen := by exact_mod_cast gapDen_pos
    have lim : (num:ℚ)/den*2048<2187+1/(gapDen:ℚ) := (mul_le_mul_of_nonneg_right le (by norm_num)).trans_lt upper
    have lhs := (div_lt_iff₀ dp).mp (show (num:ℚ)*2048/den<2187+1/(gapDen:ℚ) by linarith only [show (num:ℚ)/den*2048=num*2048/den by ring,lim])
    have small : (den:ℚ)/gapDen≤1 := (div_le_one dpos).mpr (by exact_mod_cast ds)
    have edge : (2187+1/(gapDen:ℚ))*den=2187*den+den/(gapDen:ℚ) := by ring
    rw [edge] at lhs
    have weak : num*2048<2187*den+1 := by exact_mod_cast (show (num:ℚ)*2048<2187*den+1 by linarith)
    omega
  have n16 : 16≤N := Nat.pow_le_pow_right (by decide : 0<2) lb
  have powK : N+1<2^(L+1) := by rw [pow_succ]; change N+1<N*2; omega
  have bound := Cutoff.tail_cutoff_general (by omega : 4≤N) powK hS.prime
    (fun h => hS.absent 2 h (by decide)) hS.closed hS.unique (hS.budget.trans (by decide))
  have split : (∏ p∈P,abundance p)*(∏ p∈S.filter (fun p => N<p),abundance p)=A := by
    change (∏ p∈S.filter (fun p => p≤N),abundance p)*(∏ p∈S.filter (fun p => N<p),abundance p)=_
    simpa only [not_le] using (prod_filter_mul_prod_filter_not S (fun p => p≤N) abundance)
  have val := mul_le_mul_of_nonneg_left bound
    (show (0:ℚ)≤∏ p∈P,abundance p from prod_nonneg (fun p h => zero_le_one.trans (all p (sub h))))
  rw [split,atP] at val
  have Np : (0:ℚ)<N := by exact_mod_cast (by omega : 0<N)
  have Nm : (0:ℚ)<N-3 := sub_pos.mpr (by exact_mod_cast (by omega : 3<N))
  have divide : 1+2/(N:ℚ)=(N+2)/N := by field_simp
  rw [divide,div_pow] at val
  have scaled := lower.trans val
  rw [show 14+(L+1)=15+L by omega] at scaled
  have nz : (N:ℚ)≠0 := Np.ne'
  field_simp [dp.ne',nz,Nm.ne'] at scaled
  have subcast : ((N-3:ℕ):ℚ)=(N:ℚ)-3 := by rw [Nat.cast_sub (by omega)]; norm_num
  have cut2 : 2187*2^64*den*N^(15+L)*(N-3)≤2048*(2^64+1)*num*(N+2)^(15+L)*(N+1) := by
    zify [show 3≤N by omega]
    exact_mod_cast (show (2187:ℚ)*2^64*den*N^(15+L)*(N-3)≤2048*(2^64+1)*num*(N+2)^(15+L)*(N+1) by
      nlinarith only [scaled])
  change inWindow L P=true
  simp only [inWindow,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨⟨pay,cut1⟩,cut2⟩,uniq⟩

private theorem search_near {S : Finset ℕ} (hS : Admissible S)
    (winAll : ∀ L,4≤L → L≤33 → inWindow L (S.filter (·≤2^L))=true)
    (k L : ℕ) (lb : 4≤L) (hi : k+L≤33) : searchClosed k L (S.filter (·≤2^L))=false := by
  let P := S.filter (·≤2^L)
  have win := winAll L lb (by omega)
  induction k generalizing L with
  | zero => simp [searchClosed,win]
  | succ k ih =>
    let R := S.filter (·≤2^(L+1))
    let T := R \ P
    have sub : P⊆R := by
      intro p h
      obtain ⟨m,b⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨m,b.trans (Nat.pow_le_pow_right (by decide : 0<2) (by omega))⟩
    have cand : T⊆candidates L P := by
      intro p h
      obtain ⟨rm,no⟩ := mem_sdiff.mp h
      obtain ⟨m,b⟩ := mem_filter.mp rm
      have lo : 2^L<p := by by_contra! low; exact no (mem_filter.mpr ⟨m,low⟩)
      exact eligible_next hS m lo b
    have union : P∪T=R := by dsimp [T]; exact union_sdiff_of_subset sub
    have fail : ¬∀ V∈(candidates L P).powerset,searchClosed k (L+1) (P∪V)=true := by
      intro all
      have e := all T (mem_powerset.mpr cand)
      rw [union,ih (L+1) (by omega) (by omega) (winAll (L+1) (by omega) (by omega))] at e
      contradiction
    change searchClosed (k+1) L P=false
    simp only [searchClosed,show inWindow L P=true from win,if_true,decide_eq_false_iff_not]
    exact fail

theorem two_sided_exclusion {S : Finset ℕ} (hS : Admissible S)
    (lower : 2187*(2:ℚ)^64/(2048*(2^64+1))≤∏ p∈S,abundance p)
    (upper : (∏ p∈S,abundance p)*2048<2187+1/(gapDen:ℚ)) : False := by
  have init : S.filter (·≤2^4)=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro p h
    obtain ⟨m,b⟩ := mem_filter.mp h
    have pr := hS.prime p m
    have abs := hS.absent p m
    change p≤16 at b
    have table : ∀ v : Fin 17, v.val.Prime → v.val∈({2,3,5,7,11,13,17,23,31}:Finset ℕ) := by decide +kernel
    exact abs (table ⟨p,by omega⟩ pr)
  have fail := search_near hS (prefix_near hS lower upper) 29 4 (by decide) (by decide)
  rw [init,finite_half_exclusion] at fail
  contradiction

end HalfForest
end Erdos1052SeedBudget
