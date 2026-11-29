import SeedBudget.ComponentLayers

namespace Erdos1052SeedBudget

open Finset ForestSix
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_mul_le exists_child two_pow_of_no_odd_prime)

/-- Distinct odd Mersenne exponents give a factor of at least four
between successive values of q+1. -/
theorem sparse_four (L : Finset ℕ) (A : ℕ) (large : 4≤A)
    (lo : ∀ s∈L,A≤s+1) (jump : ∀ s∈L,∀ t∈L,s<t → 4*(s+1)≤t+1) :
    (∏ s∈L,geometric s) ≤ 3*(A:ℚ)/(3*A-8) := by
  classical
  induction L using Finset.strongInductionOn generalizing A with
  | _ L ih =>
    have ar : (4:ℚ)≤A := by exact_mod_cast large
    rcases L.eq_empty_or_nonempty with rfl|ne
    · rw [prod_empty,le_div_iff₀ (by linarith)]
      linarith
    let s := L.min' ne
    have sm : s∈L := min'_mem _ _
    have low := lo s sm
    have qr : (A:ℚ)≤(s:ℚ)+1 := by exact_mod_cast low
    have tail := ih (L.erase s) (erase_ssubset sm) (4*(s+1)) (by omega)
      (fun t h => jump s sm t (mem_of_mem_erase h)
        (lt_of_le_of_ne (min'_le L t (mem_of_mem_erase h)) (ne_of_mem_erase h).symm))
      (fun t h v k => jump t (mem_of_mem_erase h) v (mem_of_mem_erase k))
    rw [←mul_prod_erase L _ sm]
    calc
      _ ≤ geometric s * (3*((4*(s+1):ℕ):ℚ)/(3*(4*(s+1):ℕ)-8)) :=
        mul_le_mul_of_nonneg_left tail (by unfold geometric; exact div_nonneg (by linarith) (by linarith))
      _ ≤ 3*((s:ℚ)+1)/(3*((s:ℚ)+1)-8) := by
        unfold geometric
        push_cast
        rw [div_mul_div_comm,div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) (by linarith)]
        nlinarith
      _ ≤ _ := by
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        nlinarith

theorem leaf_odd {n s t : ℕ} (hn : RegisteredNumber n) (h : s∈residualSupport n)
    (pure : s+1=2^t) : Odd t := by
  obtain ⟨pr,ex,_⟩ := registered_support_balance hn.1 hn.2.1 hn.2.2.1
  have big := (pr s h).two_le
  have sp : (2^t-1).Prime := (show 2^t-1=s by omega) ▸ (pr s h)
  have t1 : t≠1 := by rintro rfl; norm_num at pure; omega
  have tp := (Nat.prime_of_pow_sub_one_prime t1 sp).2
  apply tp.odd_of_ne_two
  intro eq
  rw [eq] at pure
  have sm : s=3 := by omega
  exact ex 3 (sm ▸ h) (by decide)

private theorem component_pure_cap {n w A : ℕ} (hn : RegisteredNumber n) (free : componentCost n w=0)
    (large : 4≤A) (lo : ∀ s∈seedComponent n w, ∀ t, s+1=2^t → A≤s+1) :
    (∏ q∈seedComponent n w,abundance q) ≤ 3*(A:ℚ)/(3*A-8) := by
  classical
  let S := seedComponent n w
  have sub : S⊆residualSupport n := filter_subset _ _
  obtain ⟨pr,ex,bal⟩ := registered_support_balance hn.1 hn.2.1 hn.2.2.1
  obtain ⟨closed,unique⟩ := residual_edges pr (fun m => ex 3 m (by decide)) bal
  have no3 {q : ℕ} (h : q∈S) : ¬3∣q+1 := by
    intro paid
    have pos : 0<(q+1).factorization 3 := Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero q) paid
    have le := single_le_sum (f:=fun z : ℕ => (z+1).factorization 3) (fun _ _ => Nat.zero_le _) h
    change w.factorization 3 + (∑ p∈S,(p+1).factorization 3)=0 at free
    omega
  obtain ⟨g,hg⟩ := exists_child {3}
  let P := S.filter (fun p => g p≠1)
  have ps : P⊆S := filter_subset _ _
  have info {p : ℕ} (hp : p∈P) : (g p).Prime ∧ g p≠2 ∧ g p≠3 := by
    simpa using (hg p).2.2.1 (mem_filter.mp hp).2
  have belong (p : ℕ) (hp : p∈P) : g p∈S := by
    obtain ⟨qp,n2,n3⟩ := info hp
    have m := closed (g p) qp n2 n3 p (sub (ps hp)) (hg p).1
    have eq := componentRoot_of_edge hn m (sub (ps hp)) (hg p).1
    exact mem_filter.mpr ⟨m,eq.symm ▸ (mem_filter.mp (ps hp)).2⟩
  have inj : Set.InjOn g (↑P) := by
    intro p hp r hr e
    obtain ⟨qp,n2,n3⟩ := info hp
    exact unique (g p) qp n2 n3 p (sub (ps hp)) r (sub (ps hr)) (hg p).1 (e ▸ (hg r).1)
  have step (p : ℕ) (hp : p∈P) := geometric_step (info hp).1.two_le
    (two_mul_le (info hp).1 (info hp).2.1 (pr p (sub (ps hp)))
      (fun e => ex 2 (e ▸ sub (ps hp)) (by decide)) (hg p).1)
  have cancel := cancel_potential ps g belong inj abundance geometric
    (fun q h => (abundance_pos (pr q (sub h)).two_le).le)
    (fun q h => (abundance_pos (pr q (sub h)).two_le).trans_le (abundance_le_geometric (pr q (sub h)).two_le))
    (fun q h => abundance_le_geometric (pr q (sub h)).two_le) step
  have leaf (s : ℕ) (hs : s∈S \ P) : ∃ t, s+1=2^t := by
    have gone : g s=1 := by by_contra h; exact (mem_sdiff.mp hs).2 (mem_filter.mpr ⟨(mem_sdiff.mp hs).1,h⟩)
    exact two_pow_of_no_odd_prime (M:=s+1) (fun p pp n2 hit =>
      no3 (mem_sdiff.mp hs).1 ((mem_singleton.mp ((hg s).2.1 gone p pp n2 hit)) ▸ hit))
  apply cancel.trans (sparse_four _ _ large (fun s h => by
    obtain ⟨t,eq⟩ := leaf s h
    exact lo s (mem_sdiff.mp h).1 t eq) ?_)
  intro s hs r hr sr
  obtain ⟨t,st⟩ := leaf s hs
  obtain ⟨v,rv⟩ := leaf r hr
  obtain ⟨i,hi⟩ := leaf_odd hn (sub (mem_sdiff.mp hs).1) st
  obtain ⟨j,hj⟩ := leaf_odd hn (sub (mem_sdiff.mp hr).1) rv
  have lt : t<v := by
    by_contra! bad
    have := Nat.pow_le_pow_right (by decide : 0<2) bad
    omega
  have bound := Nat.pow_le_pow_right (by decide : 0<2) (show t+2≤v by omega)
  rw [pow_add] at bound
  rw [st,rv]
  omega

theorem component_abundance {n w : ℕ} (hn : RegisteredNumber n)
    (div : w∣2^(padicValNat 2 n)+1) :
    (∏ q∈seedComponent n w,abundance q)*(w:ℚ) =
      (2:ℚ)^(∑ q∈seedComponent n w,(q+1).factorization 2)*3^(componentCost n w) := by
  let S := seedComponent n w
  obtain ⟨pr,_,_⟩ := registered_support_balance hn.1 hn.2.1 hn.2.2.1
  have sub : S⊆residualSupport n := filter_subset _ _
  have den : (∏ q∈S,(q:ℚ))≠0 := prod_ne_zero_iff.mpr
    (fun q h => by exact_mod_cast (pr q (sub h)).ne_zero)
  have eq := congrArg (fun k : ℕ => (k:ℚ)) (seed_component_balance hn div)
  push_cast at eq
  simp only [abundance_eq,prod_div_distrib]
  change (∏ q∈S,((q:ℚ)+1))/(∏ q∈S,(q:ℚ)) * w = _
  rw [div_mul_eq_mul_div,div_eq_iff den]
  linear_combination eq

theorem component_interval {n w : ℕ} (hn : RegisteredNumber n) :
    1 ≤ ∏ q∈seedComponent n w,abundance q ∧ (∏ q∈seedComponent n w,abundance q)<2 := by
  obtain ⟨pr,_,bal⟩ := registered_support_balance hn.1 hn.2.1 hn.2.2.1
  have sub : seedComponent n w⊆residualSupport n := filter_subset _ _
  have each {q : ℕ} (h : q∈residualSupport n) : 1≤abundance q := by
    rw [abundance_eq,le_div_iff₀ (by exact_mod_cast (pr q h).pos : (0:ℚ)<q)]
    linarith
  refine ⟨one_le_prod fun q m => each (sub m),?_⟩
  apply (prod_le_prod_of_subset_of_one_le (f:=abundance) sub
    (fun _ h => zero_le_one.trans (each (sub h))) (fun _ h _ => each h)).trans_lt
  rw [abundance_formula pr bal,div_lt_iff₀ (by positivity)]
  ring_nf
  linarith [show (0:ℚ)≤2^(padicValNat 2 n) by positivity]

/-- For a quotient of two nested seeds, a union of components with zero
ternary cost must contain the Mersenne vertex with exponent u+1. -/
theorem pure_layer_info {n u p w : ℕ} (hn : RegisteredNumber n) (umin : 3≤u) (pmin : 2≤p)
    (eqn : (2^u+1)*w=2^(u*p)+1) (div : w∣2^(padicValNat 2 n)+1)
    (free : componentCost n w=0) :
    Even u ∧ 2^(u+1)-1∈seedComponent n w ∧
    (∀ s∈seedComponent n w,2^u<s) ∧
    (∏ q∈seedComponent n w,abundance q)*(w:ℚ)=(2:ℚ)^(u*(p-1)) := by
  classical
  let S := seedComponent n w
  let A := ∏ q∈S,abundance q
  let c := u*(p-1)
  let b := ∑ q∈S,(q+1).factorization 2
  let x : ℚ := 2^u
  let y : ℚ := 2^c
  have xp : 8≤x := by dsimp [x]; exact_mod_cast (Nat.pow_le_pow_right (by decide : 0<2) umin)
  have uc : u≤c := Nat.le_mul_of_pos_right u (by omega)
  have xy : x≤y := pow_le_pow_right₀ (by norm_num) uc
  have ww : (0:ℚ)<w := by exact_mod_cast Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero (Nat.succ_ne_zero _) div)
  have cp : u*p=u+c := by
    calc
      _ = u*(1+(p-1)) := by congr 1; omega
      _ = _ := by dsimp [c]; ring
  have eq : (x+1)*w=x*y+1 := by
    have h := congrArg (fun k : ℕ => (k:ℚ)) eqn
    push_cast at h
    rwa [cp,pow_add] at h
  have low : 1+3/(4*x)<y/w := by
    rw [lt_div_iff₀ ww]
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left xy (show 0≤x by linarith),
      mul_pos (show 0<x by linarith) (show 0<y-5 by linarith)]
  have high : y/w<1+1/x := by
    rw [div_lt_iff₀ ww]
    field_simp
    nlinarith
  have ab := component_abundance hn div
  rw [free,pow_zero,mul_one] at ab
  change A*w=2^b at ab
  obtain ⟨lb,ub⟩ := component_interval (w:=w) hn
  change 1≤A at lb
  change A<2 at ub
  have yw : (w:ℚ)≤y := by
    have h := (lt_div_iff₀ ww).mp (show 1<y/w by linarith [show 0≤3/(4*x) by positivity])
    simpa using h.le
  have y2 : y<2*w := (div_lt_iff₀ ww).mp (by
    have small : 1/x<1 := (div_lt_one (by linarith)).mpr (by linarith)
    linarith)
  have same : b=c := by
    rcases lt_trichotomy b c with h|h|h
    · have le := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) (show b+1≤c by omega)
      rw [pow_succ,←ab] at le
      change _≤y at le
      nlinarith [mul_le_mul_of_nonneg_right lb ww.le]
    · exact h
    · have le := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) (show c+1≤b by omega)
      rw [pow_succ,←ab] at le
      change y*2≤_ at le
      nlinarith [mul_lt_mul_of_pos_right ub ww]
  rw [same] at ab
  have exactA : A=y/w := (eq_div_iff ww.ne').mpr ab
  obtain ⟨pr,_,_⟩ := registered_support_balance hn.1 hn.2.1 hn.2.2.1
  have sub : S⊆residualSupport n := filter_subset _ _
  have forestOne {q : ℕ} (h : q∈S) : 1≤abundance q := by
    rw [abundance_eq,le_div_iff₀ (by exact_mod_cast (pr q (sub h)).pos : (0:ℚ)<q)]
    linarith
  have above {s : ℕ} (hs : s∈S) : 2^u<s := by
    have small : ({s}:Finset ℕ)⊆S := singleton_subset_iff.mpr hs
    have lim := prod_le_prod_of_subset_of_one_le (f:=abundance) small
      (fun _ h => zero_le_one.trans (forestOne (small h))) (fun _ h _ => forestOne h)
    rw [prod_singleton] at lim
    change abundance s≤A at lim
    rw [exactA] at lim
    have lt := lim.trans_lt high
    rw [abundance_eq,div_lt_iff₀ (by exact_mod_cast (pr s (sub hs)).pos : (0:ℚ)<s)] at lt
    field_simp at lt
    have hx : x<s := by linarith
    dsimp [x] at hx
    exact_mod_cast hx
  have take : ∃ s∈S,s+1=2^(u+1) := by
    by_contra! no
    have cap := component_pure_cap hn free (A:=2^(u+2))
      (by have := Nat.pow_le_pow_right (by decide : 0<2) (show 2≤u+2 by omega); omega)
      (by
        intro s hs t st
        have gt := above hs
        have tmin : u<t := by
          by_contra! bad
          have := Nat.pow_le_pow_right (by decide : 0<2) bad
          omega
        have ne : t≠u+1 := fun e => no s hs (e ▸ st)
        rw [st]
        exact Nat.pow_le_pow_right (by decide) (by omega))
    change A ≤ 3*((2^(u+2):ℕ):ℚ)/(3*((2^(u+2):ℕ):ℚ)-8) at cap
    push_cast at cap
    rw [pow_add,exactA] at cap
    change y/w ≤ 3*(x*2^2)/(3*(x*2^2)-8) at cap
    have imposs : 3*(x*2^2)/(3*(x*2^2)-8)<1+3/(4*x) := by
      rw [div_lt_iff₀ (by linarith)]
      field_simp
      nlinarith
    linarith
  obtain ⟨s,sm,st⟩ := take
  obtain ⟨j,hj⟩ := leaf_odd hn (sub sm) st
  exact ⟨⟨j,by omega⟩,(show 2^(u+1)-1=s by omega) ▸ sm,fun _ h => above h,ab⟩

theorem pure_component_layer {n u p w : ℕ} (hn : RegisteredNumber n) (umin : 3≤u) (pmin : 2≤p)
    (eqn : (2^u+1)*w=2^(u*p)+1) (div : w∣2^(padicValNat 2 n)+1)
    (free : componentCost n w=0) :
    Even u ∧ 2^(u+1)-1∈seedComponent n w := by
  obtain ⟨even,mem,_,_⟩ := pure_layer_info hn umin pmin eqn div free
  exact ⟨even,mem⟩

end Erdos1052SeedBudget
