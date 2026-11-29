import SeedBudget.HalfSearch

namespace Erdos1052SeedBudget

open Finset ForestSix
namespace HalfForest

/-- Use cross-multiplied natural products for the two exact rational bounds.
The lower endpoint corresponds to u=64 and the upper endpoint to the limit. -/
@[expose] def inWindow (L : ℕ) (P : Finset ℕ) : Bool :=
  let N := 2^L
  let num := ∏ p∈P,(p+1)
  let den := ∏ p∈P,p
  decide (spent P≤6) &&
  decide (2048*num<2187*den) &&
  decide (2187*2^64*den*N^(15+L)*(N-3)≤
    2048*(2^64+1)*num*(N+2)^(15+L)*(N+1)) &&
  decide (∀ q∈P, (P.filter (fun r => q∣r+1)).card≤1)

theorem prefix_in_window {S : Finset ℕ} (hS : Admissible S) {u : ℕ} (ub : 64≤u)
    (balance : (∏ p∈S,abundance p)*((2:ℚ)^u+1)*2048=2187*2^u) (L : ℕ) (lb : 4≤L) :
    inWindow L (S.filter (·≤2^L))=true := by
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
  have upper : A < 2187/2048 := by
    have b : A*((2:ℚ)^u+1)*2048=2187*2^u := balance
    have pos := one_le_prod all
    change 1≤A at pos
    by_contra! no
    have := mul_le_mul_of_nonneg_right no (show (0:ℚ)≤2^u by positivity)
    nlinarith
  have cut1 : 2048*num<2187*den := by
    have ineq := (div_lt_iff₀ dp).mp (le.trans_lt upper)
    exact_mod_cast (show (2048:ℚ)*num<2187*den by linarith)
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
  have lower : 2187*(2:ℚ)^64/(2048*(2^64+1))≤A := by
    have power := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) ub
    have b : A*((2:ℚ)^u+1)*2048=2187*2^u := balance
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr power) (sub_nonneg.mpr upper.le)]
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

@[expose] def searchClosed : ℕ → ℕ → Finset ℕ → Bool
  | 0, L, P => !inWindow L P
  | k+1, L, P =>
    if inWindow L P then
      decide (∀ T∈(candidates L P).powerset, searchClosed k (L+1) (P∪T)=true)
    else true

theorem search_open_of_actual {S : Finset ℕ} (hS : Admissible S) {u : ℕ} (ub : 64≤u)
    (balance : (∏ p∈S,abundance p)*((2:ℚ)^u+1)*2048=2187*2^u) (k L : ℕ) (lb : 4≤L) :
    searchClosed k L (S.filter (·≤2^L))=false := by
  let P := S.filter (·≤2^L)
  have win := prefix_in_window hS ub balance L lb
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
      rw [union,ih (L+1) (by omega) (prefix_in_window hS ub balance (L+1) (by omega))] at e
      contradiction
    change searchClosed (k+1) L P=false
    simp only [searchClosed,show inWindow L P=true from win,if_true,decide_eq_false_iff_not]
    exact fail

end HalfForest
end Erdos1052SeedBudget
