import SeedBudget.SevenForest
import SeedBudget.ForestChains

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset ForestSix
open HalfForest (spent spentAt_le)

/-- A prefix closed under odd successor factors has short chains. The
terminal vertices either spend ternary budget or are Mersenne numbers. -/
theorem prefix_card_cap {S : Finset ℕ} (hS : Admissible S) {L : ℕ} (hi : L≤61) :
    (S.filter (·≤2^L)).card≤61*68 := by
  classical
  let P := S.filter (·≤2^L)
  let T := terminalVertices P
  let M := T.filter (fun p => ¬3∣p+1)
  let C := T.filter (fun p => 3∣p+1)
  have ps : P⊆S := filter_subset _ _
  have tp : T⊆P := fun _ h => (mem_terminalVertices.mp h).1
  have n2 {p : ℕ} (h : p∈S) : p≠2 := fun e => hS.absent 2 (e ▸ h) (by decide)
  have n3 {p : ℕ} (h : p∈S) : p≠3 := fun e => hS.absent 3 (e ▸ h) (by decide)
  have gap {p q : ℕ} (pm : p∈P) (qp : q.Prime) (q2 : q≠2) (d : q∣p+1) : 2*q≤p+1 :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_mul_le qp q2
      (hS.prime p (ps pm)) (n2 (ps pm)) d
  have pow_chain {p k : ℕ} (ch : SuccessorChain P p k) : 2^k≤p-1 := by
    induction ch with
    | single pm =>
      have pr := hS.prime _ (ps pm)
      have two := pr.two_le
      have ne := n2 (ps pm)
      norm_num
      omega
    | @cons p q k pm lt d tail ih =>
      have qm := ps tail.start
      have le := gap pm (hS.prime _ qm) (n2 qm) d
      have e := Nat.mul_le_mul_right 2 ih
      rw [pow_succ]
      omega
  have cap := forest_card_from_chains (S:=P) (D:=61)
    (fun q qm p pm r rm => hS.unique q (hS.prime q (ps qm)) (n2 (ps qm)) (n3 (ps qm)) p (ps pm) r (ps rm))
    (fun p k ch => by
      have sz := (mem_filter.mp ch.start).2.trans (Nat.pow_le_pow_right (by decide : 0<2) hi)
      have pow := (pow_chain ch).trans ((Nat.sub_le _ _).trans sz)
      exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp pow)
  have mexp (p : ℕ) (pm : p∈M) : ∃ k∈Icc 1 61, p+1=2^k := by
    obtain ⟨term,no3⟩ := mem_filter.mp pm
    have inP := tp term
    have nop := (mem_terminalVertices.mp term).2
    obtain ⟨k,eq⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_pow_of_no_odd_prime
      (M:=p+1) (by
        intro q qp q2 d
        have neq : q≠3 := fun e => no3 (e ▸ d)
        have below := gap inP qp q2 d
        have qt := qp.two_le
        have lt : q<p := by omega
        have qm := hS.closed q qp q2 neq p (ps inP) d
        exact nop ⟨q,mem_filter.mpr ⟨qm,lt.le.trans (mem_filter.mp inP).2⟩,lt,d⟩)
    have sz := (mem_filter.mp inP).2.trans (Nat.pow_le_pow_right (by decide : 0<2) hi)
    have odd := (hS.prime p (ps inP)).odd_of_ne_two (n2 (ps inP))
    have ne : p≠2^61 := fun e => (Nat.not_even_iff_odd.mpr odd)
      (e ▸ (by decide : Even (2^61:ℕ)))
    have primeSize := (hS.prime p (ps inP)).two_le
    have lower : 1≤k := by
      by_contra! zero
      have k0 : k=0 := by omega
      rw [k0,pow_zero] at eq
      omega
    have upper : k≤61 :=
      (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (by omega : 2^k≤2^61)
    exact ⟨k,mem_Icc.mpr ⟨lower,upper⟩,eq⟩
  choose! k km keq using mexp
  have mc : M.card≤61 := by
    have c := card_le_card_of_injOn k km (by
      intro p pm q qm eq
      have a := keq p pm
      rw [eq,←keq q qm] at a
      omega)
    exact c.trans (by decide : (Icc 1 61 : Finset ℕ).card≤61)
  have cc : C.card≤7 := by
    have le := sum_le_sum_of_subset (f:=fun p : ℕ => (p+1).factorization 3)
      (show C⊆S from (filter_subset _ _).trans (tp.trans ps))
    calc
      C.card = ∑ _p∈C, 1 := by simp
      _ ≤ ∑ p∈C, (p+1).factorization 3 := sum_le_sum fun p hm =>
        Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero p) (mem_filter.mp hm).2
      _ ≤ _ := le.trans hS.budget
  have parts : C.card+M.card=T.card := card_filter_add_card_filter_not _
  change P.card≤61*T.card at cap
  exact cap.trans (Nat.mul_le_mul_left _ (by omega))

/-- A uniform upper bound on the product of the distinct primes in any
prefix visited by the seven-unit certificate. -/
@[expose, irreducible] def gapDen : ℕ := 2^(61*61*68)

theorem gapDen_pos : 0<gapDen := by
  unfold gapDen
  positivity

theorem prefix_near {S : Finset ℕ} (hS : Admissible S)
    (lower : 2187*(2:ℚ)^64/(2048*(2^64+1))≤∏ p∈S,abundance p)
    (upper : (∏ p∈S,abundance p)*2048<2187+1/(gapDen:ℚ))
    (L : ℕ) (lb : 4≤L) (hi : L≤61) : inWindow L (S.filter (·≤2^L))=true := by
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
      have le : ∀ p∈P, p≤2^61 := fun p h =>
        (mem_filter.mp h).2.trans (Nat.pow_le_pow_right (by decide : 0<2) hi)
      unfold gapDen
      calc
        den ≤ ∏ _p∈P, 2^61 := prod_le_prod' le
        _ = (2^61)^P.card := by simp
        _ ≤ (2^61)^(61*68) := Nat.pow_le_pow_right (by positivity) (prefix_card_cap hS hi)
        _ = _ := by rw [←pow_mul]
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

theorem search_near {S : Finset ℕ} (hS : Admissible S)
    (winAll : ∀ L,4≤L → L≤61 → inWindow L (S.filter (·≤2^L))=true)
    (k L : ℕ) (lb : 4≤L) (hi : k+L≤61) : searchClosed k L (S.filter (·≤2^L))=false := by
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

end SevenWindow
end Erdos1052SeedBudget
