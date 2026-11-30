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

theorem registered_even_seed {n : ℕ} (hn : RegisteredNumber n) (even : Even (padicValNat 2 n)) :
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

theorem layer_order {X p w q : ℕ} (pp : p.Prime) (odd : Odd p) (qp : q.Prime)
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

/-- A square-cell root on the doubling ray starting at the Mersenne
exponent h*p+d+1 forces p to divide 2^(h+d)−1. -/
theorem mixed_square_shifted_run_divides {h p w q j d : ℕ} (pp : p.Prime) (op : Odd p) (hp : 0<h)
    (qp : q.Prime) (qd : q∣w)
    (eq : (2^(h*p)+1)*w=(2^(h*p))^p+1) (sq : Squarefree ((2^(h*p))^p+1))
    (endpoint : q=runTerm (2^(h*p+d+1)-1) j) : p∣2^(h+d)-1 := by
  let : Fact q.Prime := ⟨qp⟩
  let : Fact p.Prime := ⟨pp⟩
  have total := qd.trans ((dvd_mul_left w (2^(h*p)+1)).trans (dvd_of_eq eq))
  have even : 2∣(2^(h*p))^p := (dvd_pow_self _ (Nat.mul_ne_zero hp.ne' pp.ne_zero)).trans
    (dvd_pow_self _ pp.ne_zero)
  have q2 : q≠2 := by intro e; rw [e] at total; omega
  have qnz : (2:ZMod q)≠0 := fun hz => q2 ((Nat.prime_dvd_prime_iff_eq qp Nat.prime_two).mp
    ((ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using hz)))
  have ord := layer_order pp op qp qd eq sq
  push_cast at ord
  have dp : p∣q-1 := ord ▸ orderOf_dvd_of_pow_eq_one
    (ZMod.pow_card_sub_one_eq_one (neg_ne_zero.mpr (pow_ne_zero _ qnz)))
  have qr : q-1=2^(j+1)*(2^(h*p+d)-1) := by
    rw [endpoint,runTerm,Nat.add_sub_cancel, pow_succ (n:=j), pow_succ (n:=h*p+d)]
    have one : 1≤2^(h*p+d) := Nat.one_le_two_pow
    have eq : (2^(h*p+d)*2-1)-1=2*(2^(h*p+d)-1) := by omega
    rw [eq,←mul_assoc]
  rw [qr] at dp
  have p2 : p≠2 := by
    intro he
    rw [he] at op
    exact (by decide : ¬Odd (2:ℕ)) op
  have dv : p∣2^(h*p+d)-1 := (pp.dvd_mul.mp dp).resolve_left (fun d =>
    p2 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp (pp.dvd_of_dvd_pow d)))
  have z := (ZMod.natCast_eq_zero_iff _ _).mpr dv
  rw [Nat.cast_sub Nat.one_le_two_pow] at z
  push_cast at z
  simp only [pow_add, pow_mul, ZMod.pow_card] at z
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  rw [Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow]
  simp only [Nat.cast_ofNat, Nat.cast_one]
  rwa [pow_add]

/-- The distinguished Mersenne exponent is the zero-shift case. -/
theorem mixed_square_run_divides {h p w q j : ℕ} (pp : p.Prime) (op : Odd p) (hp : 0<h)
    (qp : q.Prime) (qd : q∣w)
    (eq : (2^(h*p)+1)*w=(2^(h*p))^p+1) (sq : Squarefree ((2^(h*p))^p+1))
    (endpoint : q=runTerm (2^(h*p+1)-1) j) : p∣2^h-1 := by
  exact mixed_square_shifted_run_divides (d:=0) pp op hp qp qd eq sq (by simpa using endpoint)

/-- A large mixed-square cell must have a seed root without a complete
actual Mersenne run, including when its ternary cost is zero. -/
theorem mixed_square_has_exceptional_root {n e v p w : ℕ} (hn : RegisteredNumber n)
    (ep : 0<e) (ov : Odd v) (form : padicValNat 2 n=2^e*v)
    (pp : p.Prime) (square : p^2∣v) (hu : 4≤2^e*p) (big : 2^(2^e)-1<p)
    (eq : (2^(2^e*p)+1)*w=2^((2^e*p)*p)+1) :
    ∃ q∈w.primeFactors, ¬ActualMersenneRun n q := by
  let h := 2^e
  have op := ov.of_dvd_nat ((dvd_pow_self p (by decide : 2≠0)).trans square)
  have he : Even h := even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega))
  obtain ⟨b,hb⟩ := square
  have ob : Odd b := ov.of_dvd_nat (hb ▸ dvd_mul_left b (p^2))
  have top : 2^((h*p)*p)+1∣2^(padicValNat 2 n)+1 := by
    apply seed_div ob
    rw [form,hb]
    change h*(p^2*b)=h*p*p*b
    ring
  obtain ⟨sq,no3⟩ := registered_even_seed hn (form ▸ he.mul_right v)
  have cell := sq.squarefree_of_dvd top
  have wd : w∣2^((h*p)*p)+1 := (dvd_mul_left _ _).trans (dvd_of_eq eq)
  have roots (q : ℕ) (qm : q∈w.primeFactors) : q∈seedRoots n := by
    obtain ⟨qp,qd,_⟩ := Nat.mem_primeFactors.mp qm
    have d := qd.trans (wd.trans top)
    exact mem_erase.mpr ⟨fun h => no3 (h ▸ d),Nat.mem_primeFactors.mpr ⟨qp,d,by positivity⟩⟩
  by_contra! all
  have pm : 3≤p := by obtain ⟨c,hc⟩ := op; have := pp.two_le; omega
  obtain ⟨q,qm,j,_,endpoint⟩ := actual_layer_root hn (he.mul_right p) hu pm
    (cell.squarefree_of_dvd wd) eq roots all
  have dv := mixed_square_run_divides pp op (Nat.two_pow_pos e) (Nat.prime_of_mem_primeFactors qm)
    (Nat.dvd_of_mem_primeFactors qm) (by rw [←pow_mul]; exact eq)
    (by rwa [←pow_mul]) endpoint
  have hpos : 0<h := Nat.two_pow_pos _
  have sz := Nat.le_of_dvd (show 0<2^h-1 by
    have := Nat.pow_le_pow_right (by decide : 0<2) (show 1≤h by omega)
    omega) dv
  exact (not_lt_of_ge sz) big


end Erdos1052SeedBudget
