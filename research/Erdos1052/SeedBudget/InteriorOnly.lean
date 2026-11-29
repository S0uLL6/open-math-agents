import SeedBudget.LayerStart

namespace Erdos1052SeedBudget

open Finset

theorem complete_length_unique {n s i j : ℕ} (hn : RegisteredNumber n)
    (a : RunToSeed n s i) (b : RunToSeed n s j) : i=j := by
  have avoid {l k : ℕ} (run : RunToSeed n s l) (other : RunToSeed n s k) (lt : l<k) : False := by
    have next := other.2 (l+1) lt
    apply (seed_root_position hn run.1).2 _ next
    exact ⟨2,by unfold runTerm; rw [pow_succ]; ring⟩
  rcases lt_trichotomy i j with h|h|h
  · exact (avoid a b h).elim
  · exact h
  · exact (avoid b a h).elim

private theorem actual_layer_root {n u p w : ℕ} (hn : RegisteredNumber n) (even : Even u)
    (umin : 4≤u) (pmin : 3≤p) (sq : Squarefree w) (layer : (2^u+1)*w=2^(u*p)+1)
    (roots : w.primeFactors⊆seedRoots n) (all : ∀ q∈w.primeFactors,ActualMersenneRun n q) :
    ∃ q∈w.primeFactors, ∃ j, RunToSeed n (2^(u+1)-1) j ∧ q=layerEndpoint (u+1) j := by
  classical
  let F := w.primeFactors
  have select (q : ℕ) (hq : q∈F) : ∃ t j : ℕ, 4≤t ∧ Odd t ∧
      RunToSeed n (2^t-1) j ∧ q=layerEndpoint t j := by
    obtain ⟨s,leaf,j,eq,seq⟩ := all q hq
    change q=runTerm s j at eq
    have run : RunToSeed n s j := ⟨eq ▸ roots hq,seq⟩
    obtain ⟨t,large,tp,pure⟩ := start_prime hn leaf run
    have st : 2^t-1=s := by omega
    exact ⟨t,j,by omega,tp.odd_of_ne_two (by omega),st ▸ run,by simpa [layerEndpoint,st] using eq⟩
  choose! t j min odd run eq using select
  have inj : Set.InjOn t ↑F := by
    intro q hq r hr ht
    have rr := run r hr
    rw [←ht] at rr
    have shifts := complete_length_unique hn (run q hq) rr
    exact (eq q hq).trans (by simpa only [ht,shifts] using (eq r hr).symm)
  let shift (b : ℕ) := j (Function.invFunOn t (↑F:Set ℕ) b)
  have shiftAt (q : ℕ) (h : q∈F) : shift (t q)=j q :=
    congrArg j (inj.leftInvOn_invFunOn h)
  have same : (∏ b∈F.image t,layerEndpoint b (shift b))=w := by
    rw [prod_image (fun q h r h' same => inj h h' same)]
    calc
      _ = ∏ q∈F,q := prod_congr rfl (fun q h => by rw [shiftAt q h,←eq q h])
      _ = _ := Nat.prod_primeFactors_of_squarefree sq
  have forced := pure_layer_start even umin pmin (F.image t) shift
    (by rintro b hb; obtain ⟨q,h,rfl⟩ := mem_image.mp hb; exact odd q h)
    (by rintro b hb; obtain ⟨q,h,rfl⟩ := mem_image.mp hb; exact min q h) (same ▸ layer)
  obtain ⟨q,hq,ht⟩ := mem_image.mp forced
  exact ⟨q,hq,j q,ht ▸ run q hq,ht ▸ eq q hq⟩

private theorem registered_even_seed {n : ℕ} (hn : RegisteredNumber n) (even : Even (padicValNat 2 n)) :
    Squarefree (2^(padicValNat 2 n)+1) ∧ ¬3∣2^(padicValNat 2 n)+1 := by
  let a := padicValNat 2 n
  obtain ⟨pr,absent,bal⟩ := registered_support_balance hn.1 hn.2.1 hn.2.2.1
  have coord := (balance_coordinates pr (fun h => absent 3 h (by decide)) bal).2
  have age := card_two_budget pr (fun h => absent 2 h (by decide)) bal
  have d2 : 2∣2^a := dvd_pow_self 2 (by dsimp [a]; omega)
  have d3 : ¬3∣2^a+1 := by
    intro h
    obtain ⟨k,hk⟩ := even
    have ex : a=2*k := by dsimp [a]; omega
    have z := (ZMod.natCast_eq_zero_iff _ 3).mpr h
    rw [ex] at z
    push_cast at z
    rw [pow_mul,show (2:ZMod 3)^2=1 by decide,one_pow] at z
    exact (by decide : (1:ZMod 3)+1≠0) z
  refine ⟨(Nat.squarefree_iff_factorization_le_one (by positivity)).mpr ?_,d3⟩
  intro q
  by_cases two : q=2
  · subst q
    rw [Nat.factorization_eq_zero_of_not_dvd (by change ¬2∣2^a+1; omega)]
    omega
  by_cases three : q=3
  · subst q
    rw [Nat.factorization_eq_zero_of_not_dvd d3]
    omega
  have eq := coord q two three
  split at eq <;> omega

private theorem layer_order {X p w q : ℕ} (pp : p.Prime) (odd : Odd p) (qp : q.Prime)
    (hit : q∣w) (eq : (X+1)*w=X^p+1) (sq : Squarefree (X^p+1)) :
    orderOf (-(X:ZMod q))=p := by
  have test (k : ℕ) (ok : Odd k) : (-(X:ZMod q))^k=1 ↔ q∣X^k+1 := by
    rw [←ZMod.natCast_eq_zero_iff]
    push_cast
    rw [ok.neg_pow]
    constructor <;> intro h <;> linear_combination -h
  have root := (hit.trans (dvd_mul_left w (X+1))).trans (dvd_of_eq eq)
  rcases (Nat.dvd_prime pp).mp (orderOf_dvd_of_pow_eq_one ((test p odd).mpr root)) with one|o
  · have old : q∣X+1 := by
      simpa using (test 1 (by decide)).mp (by rw [←one,pow_orderOf_eq_one])
    exact False.elim ((Nat.squarefree_iff_prime_squarefree.mp sq) q qp (eq ▸ Nat.mul_dvd_mul old hit))
  · exact o

/-- At most one singleton cyclotomic cell needs no exceptional root.
All remaining cells consume different exceptional seed primes. -/
theorem even_interior_cofactor_count {n u v : ℕ} (hn : RegisteredNumber n)
    (even : Even u) (umin : 4≤u) (odd : Odd v) (form : padicValNat 2 n=u*v) :
    v.primeFactors.card≤2*(interiorFactors n).card+56 := by
  classical
  let X := 2^u
  let E := (seedRoots n).filter (fun q => ¬ActualMersenneRun n q)
  let s := 2^(u+1)-1
  let G := (seedRoots n).filter (fun q => ∃ j, RunToSeed n s j ∧ q=runTerm s j)
  obtain ⟨sq,no3⟩ := registered_even_seed hn (form ▸ even.mul_right v)
  have select (p : ℕ) (hp : p∈v.primeFactors) :
      ∃ q∈E∪G, orderOf (-(X:ZMod q))=p := by
    obtain ⟨pp,pv,_⟩ := Nat.mem_primeFactors.mp hp
    have op := odd.of_dvd_nat pv
    obtain ⟨b,hb⟩ := pv
    have ob := odd.of_dvd_nat (hb ▸ dvd_mul_left b p)
    have div : X^p+1∣2^(padicValNat 2 n)+1 := by
      dsimp [X]
      rw [←pow_mul]
      exact seed_div ob (by rw [form,hb,mul_assoc])
    have small := sq.squarefree_of_dvd div
    obtain ⟨w,h⟩ := (show X+1∣X^p+1 by simpa using Odd.nat_add_dvd_pow_add_pow X 1 op)
    have ww := dvd_mul_left w (X+1)
    rw [←h] at ww
    have roots (q : ℕ) (hq : q∈w.primeFactors) : q∈seedRoots n := by
      obtain ⟨pr,hit,_⟩ := Nat.mem_primeFactors.mp hq
      have d := hit.trans (ww.trans div)
      exact mem_erase.mpr ⟨fun eq => no3 (eq ▸ d),Nat.mem_primeFactors.mpr ⟨pr,d,by positivity⟩⟩
    have ord (q : ℕ) (hq : q∈w.primeFactors) := layer_order pp op
      (Nat.prime_of_mem_primeFactors hq) (Nat.dvd_of_mem_primeFactors hq) h.symm small
    by_cases cost : ∃ q∈w.primeFactors, ¬ActualMersenneRun n q
    · obtain ⟨q,hq,miss⟩ := cost
      exact ⟨q,mem_union_left _ (mem_filter.mpr ⟨roots q hq,miss⟩),ord q hq⟩
    · push Not at cost
      have pmin : 3≤p := by obtain ⟨k,hk⟩ := op; have := pp.two_le; omega
      have eq : (2^u+1)*w=2^(u*p)+1 := by simpa only [X,pow_mul] using h.symm
      obtain ⟨q,hq,j,run,ex⟩ := actual_layer_root hn even umin pmin (small.squarefree_of_dvd ww)
        eq (fun _ h => roots _ h) cost
      exact ⟨q,mem_union_right _ (mem_filter.mpr ⟨roots q hq,j,run,ex⟩),ord q hq⟩
  choose! q mem ord using select
  have count := card_le_card_of_injOn q mem (by
    intro p hp r hr same
    exact (ord p hp).symm.trans (same ▸ ord r hr))
  have gc : G.card≤1 := card_le_one.mpr (by
    intro x hx y hy
    obtain ⟨_,i,ri,ei⟩ := mem_filter.mp hx
    obtain ⟨_,j,rj,ej⟩ := mem_filter.mp hy
    exact ei.trans ((complete_length_unique hn ri rj) ▸ ej.symm))
  have cap := exceptional_seed_runs hn
  change E.card≤_ at cap
  have uni := card_union_le E G
  omega

theorem exact_H3_iff_interior_only :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 ↔
    ∃ M : ℕ, ∀ n, RegisteredNumber n → (interiorFactors n).card≤M := by
  constructor
  · intro h
    obtain ⟨M,all⟩ := exact_H3_iff_interior_and_distinct_even.mp h
    exact ⟨M,fun n hn => (all n hn).1⟩
  · rintro ⟨M,cap⟩
    apply exact_H3_iff_interior_and_distinct_even.mpr
    refine ⟨2*M+56,?_⟩
    intro n hn
    have c := cap n hn
    refine ⟨by omega,?_⟩
    intro e v ep odd form
    have el : 2≤e := by rcases registered_even_split hn ep odd form with h|h <;> omega
    have even : Even (2^e) := even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega))
    have umin : 4≤2^e := Nat.pow_le_pow_right (by decide : 0<2) el
    have count := even_interior_cofactor_count hn even umin odd form
    omega

end Erdos1052SeedBudget
