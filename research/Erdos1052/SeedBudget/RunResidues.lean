import SeedBudget.RunAbundance

namespace Erdos1052SeedBudget

open Finset

theorem period_cut {R : Type*} [Monoid R] {x : R} {h : ℕ}
    (cycle : x^h=1) (t : ℕ) : x^t=x^(t%h) := by
  calc
    x^t = x^(t%h+h*(t/h)) := congrArg (x^·) (Nat.mod_add_div _ _).symm
    _ = _ := by rw [pow_add,pow_mul,cycle,one_pow,mul_one]

theorem run_cast {m s t : ℕ} (hs : 1≤s) (pure : s+1=2^t) (i : ℕ) :
    (runTerm s i : ZMod m)=2^i*((2:ZMod m)^t-2)+1 := by
  have h := congrArg (fun x : ℕ => (x:ZMod m)) pure
  push_cast at h
  unfold runTerm
  push_cast [Nat.cast_sub hs]
  linear_combination (2:ZMod m)^i*h

theorem forbid_zero {n s j m i : ℕ} (hn : RegisteredNumber n) (run : RunToSeed n s j)
    (ij : i≤j) (mp : m.Prime) (absent : m ∈ ({2,3,5,7,11,13,23,31}:Finset ℕ)) :
    (runTerm s i : ZMod m)≠0 := by
  obtain ⟨pr,no,_⟩ := registered_support_balance hn.1 hn.2.1 hn.2.2.1
  have mem := run.2 i ij
  intro h
  have eq := (Nat.prime_dvd_prime_iff_eq mp (pr _ mem)).mp ((ZMod.natCast_eq_zero_iff _ _).mp h)
  exact no _ mem (eq ▸ absent)

theorem start_prime {n s j : ℕ} (hn : RegisteredNumber n)
    (leaf : s∈mersenneLeaves n) (run : RunToSeed n s j) :
    ∃ t, 128≤t ∧ t.Prime ∧ s+1=2^t := by
  classical
  obtain ⟨_,_,sp,t,t3,pure⟩ := mersenne_leaf_mark hn leaf
  have tprime := (Nat.prime_of_pow_sub_one_prime (by omega : t≠1)
    (show (2^t-1).Prime by rwa [←pure,Nat.add_sub_cancel])).2
  exact ⟨t,complete_start_exponent hn (mem_filter.mpr ⟨leaf,j,run⟩) pure,tprime,pure⟩

theorem run_one_mod_five {n s j : ℕ} (hn : RegisteredNumber n)
    (leaf : s∈mersenneLeaves n) (run : RunToSeed n s j) (i : ℕ) :
    (runTerm s i : ZMod 5)=1 := by
  obtain ⟨t,tmin,tp,pure⟩ := start_prime hn leaf run
  have sp := (mersenne_leaf_mark hn leaf).2.2.1
  have form := run_cast (m:=5) sp.one_le pure
  have cut := period_cut (show (2:ZMod 5)^4=1 by decide) t
  let r : Fin 4 := ⟨t%4,Nat.mod_lt _ (by decide)⟩
  obtain ⟨u0,hu0⟩ := tp.odd_of_ne_two (by omega)
  have table : ∀ r : Fin 4, r.val%2=1 →
      (2:ZMod 5)^r.val=2 ∨ ∃ u : Fin 3, (2:ZMod 5)^u.val*(2^r.val-2)+1=0 := by decide
  rcases table r (by dsimp [r]; omega) with h | ⟨u,h⟩
  · rw [form,cut,h,sub_self,mul_zero,zero_add]
  · have len := registered_run_min_shift hn leaf run
    have ne := forbid_zero hn run (show u.val≤j by have := u.isLt; omega) Nat.prime_five (by decide)
    exact False.elim (ne (by rw [form,cut]; exact h))

private theorem high_run_length {n s j : ℕ} (hn : RegisteredNumber n)
    (high : 128∣padicValNat 2 n) (leaf : s∈mersenneLeaves n) (run : RunToSeed n s j) : 6≤j := by
  have mark := (mersenne_leaf_mark hn leaf).2.1
  obtain ⟨qp,dv,_⟩ := Nat.mem_primeFactors.mp (mem_erase.mp run.1).2
  have mem := run.2 j le_rfl
  have no2 := (registered_support_balance hn.1 hn.2.1 hn.2.2.1).2.1 _ mem
  have ne : runTerm s j≠2 := by intro eq; exact no2 (eq ▸ (by decide : 2∈({2,3,5,7,11,13,23,31}:Finset ℕ)))
  obtain ⟨k,hk⟩ := dyadic_seed_order (e:=7) qp ne high dv
  by_contra! small
  interval_cases j <;> norm_num [runTerm] at hk <;> omega

/-- For 128 dividing a the first seven vertices already eliminate every
prime Mersenne exponent class except 1 modulo 10. -/
theorem run_one_mod_eleven {n s j : ℕ} (hn : RegisteredNumber n)
    (high : 128∣padicValNat 2 n) (leaf : s∈mersenneLeaves n) (run : RunToSeed n s j) (i : ℕ) :
    (runTerm s i : ZMod 11)=1 := by
  obtain ⟨t,tmin,tp,pure⟩ := start_prime hn leaf run
  obtain ⟨_,mark,sp,_⟩ := mersenne_leaf_mark hn leaf
  have len := high_run_length hn high leaf run
  have form := run_cast (m:=11) sp.one_le pure
  have cut := period_cut (show (2:ZMod 11)^10=1 by decide) t
  let r : Fin 10 := ⟨t%10,Nat.mod_lt _ (by decide)⟩
  obtain ⟨u0,hu0⟩ := tp.odd_of_ne_two (by omega)
  have nf : ¬5∣t := fun h => by have := (Nat.prime_dvd_prime_iff_eq Nat.prime_five tp).mp h; omega
  have table : ∀ r : Fin 10, r.val%2=1 → r.val≠5 →
      (2:ZMod 11)^r.val=2 ∨ ∃ u : Fin 7, (2:ZMod 11)^u.val*(2^r.val-2)+1=0 := by decide
  rcases table r (by dsimp [r]; omega) (by dsimp [r]; omega) with h | ⟨u,h⟩
  · rw [form,cut,h,sub_self,mul_zero,zero_add]
  · have ne := forbid_zero hn run (show u.val≤j by have := u.isLt; omega) (by decide : Nat.Prime 11) (by decide)
    exact False.elim (ne (by rw [form,cut]; exact h))

/-- The initial three vertices force the Mersenne exponent to be 1 modulo 4.
With five vertices the remaining class 5 modulo 12 would give a multiple
of 13 at position four. -/
theorem run_one_mod_thirteen {n s j : ℕ} (hn : RegisteredNumber n)
    (leaf : s∈mersenneLeaves n) (run : RunToSeed n s j) (long : 4≤j) (i : ℕ) :
    (runTerm s i : ZMod 13)=1 := by
  obtain ⟨t,tmin,tp,pure⟩ := start_prime hn leaf run
  have sp := (mersenne_leaf_mark hn leaf).2.2.1
  have form := run_cast (m:=13) sp.one_le pure
  have cut := period_cut (show (2:ZMod 13)^12=1 by decide) t
  have cut5 := period_cut (show (2:ZMod 5)^4=1 by decide) t
  have init := run_one_mod_five hn leaf run 0
  rw [run_cast sp.one_le pure 0,cut5] at init
  have eq5 : (2:ZMod 5)^(t%4)=2 := by linear_combination init
  let r : Fin 12 := ⟨t%12,Nat.mod_lt _ (by decide)⟩
  have nf : ¬3∣t := fun h => by have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three tp).mp h; omega
  have table : ∀ r : Fin 12, (2:ZMod 5)^(r.val%4)=2 → r.val%3≠0 →
      (2:ZMod 13)^r.val=2 ∨ ∃ u : Fin 5, (2:ZMod 13)^u.val*(2^r.val-2)+1=0 := by decide
  rcases table r (by simpa [r,Nat.mod_mod_of_dvd _ (by decide : 4∣12)] using eq5)
      (by dsimp [r]; omega) with h|⟨u,h⟩
  · rw [form,cut,h,sub_self,mul_zero,zero_add]
  · have ne := forbid_zero hn run (show u.val≤j by have := u.isLt; omega) (by decide : Nat.Prime 13) (by decide)
    exact False.elim (ne (by rw [form,cut]; exact h))

open Classical in
@[expose] noncomputable def exceptionalRoots (n : ℕ) :=
  insert 3 ((seedRoots n).filter (fun q => ¬ActualMersenneRun n q))

@[expose] noncomputable def exceptionalWeight (n z : ℕ) :=
  ∑ q ∈ exceptionalRoots n,z.factorization q

theorem exceptional_weight_budget {n : ℕ} (hn : RegisteredNumber n) :
    let a := padicValNat 2 n
    exceptionalWeight n (2^a+1) ≤ 2*(interiorFactors n).card+55+(2^a+1).factorization 3 ∧
    (2^a+1).factorization 3 ≤ 14 := by
  classical
  intro a
  let E := (seedRoots n).filter (fun q => ¬ActualMersenneRun n q)
  obtain ⟨pr,absent,bal⟩ := registered_support_balance hn.1 hn.2.1 hn.2.2.1
  have coords := balance_coordinates pr (fun h => absent 3 h (by decide)) bal
  have budget := card_two_budget pr (fun h => absent 2 h (by decide)) bal
  have ev : 2∣2^a := dvd_pow_self 2 (by change padicValNat 2 n≠0; omega)
  have small (q : ℕ) (h : q∈E) : (2^a+1).factorization q≤1 := by
    have hr := (mem_filter.mp h).1
    have dv := Nat.dvd_of_mem_primeFactors (mem_erase.mp hr).2
    change q∣2^a+1 at dv
    have eq := coords.2 q (by rintro rfl; omega) (mem_erase.mp hr).1
    change (2^a+1).factorization q + _ = if _ then 1 else 0 at eq
    split at eq <;> omega
  have total : (∑ q∈E,(2^a+1).factorization q)≤E.card := by
    calc
      _ ≤ ∑ _q∈E,(1:ℕ) := sum_le_sum small
      _ = _ := by simp
  have no : 3∉E := fun h => (mem_erase.mp (mem_filter.mp h).1).1 rfl
  have bound := exceptional_seed_runs hn
  change E.card ≤ _ at bound
  change (∑ q ∈ insert 3 E,(2^a+1).factorization q) ≤ _ ∧ _
  rw [sum_insert no]
  have h3 := coords.1
  change (2^a+1).factorization 3+_=14 at h3
  omega

private theorem accept_of_all_primes {z : ℕ} {A : ℕ → Prop} (one : A 1)
    (mul : ∀ x y, A x → A y → A (x*y)) (nz : z≠0)
    (all : ∀ q, q.Prime → q∣z → A q) : A z := by
  induction z using induction_on_primes with
  | zero => contradiction
  | one => simpa using one
  | prime_mul p k pp ih =>
    exact mul _ _ (all p pp (dvd_mul_right _ _))
      (ih (right_ne_zero_of_mul nz) (fun q qp dv => all q qp (dv.trans (dvd_mul_left _ _))))

/-- A list may repeat factors. Each step that changes the seed residue
uses one prime occurrence in the exceptional part of the full seed. -/
theorem changing_seed_layers {n b : ℕ}
    {A : ℕ → Prop} (one : A 1) (mul : ∀ x y, A x → A y → A (x*y))
    (complete : ∀ s j, s∈mersenneLeaves n → RunToSeed n s j → A (runTerm s j))
    {good : ℕ → Prop} (hb : good b) (L : List ℕ)
    (step : ∀ p∈L, Odd p ∧ ∀ u, good u → good (u*p) ∧ ∀ z, A z → (2:ℕ)^(u*p)+1≠(2^u+1)*z)
    (div : 2^(b*L.prod)+1 ∣ 2^(padicValNat 2 n)+1) :
    L.length≤exceptionalWeight n (2^(b*L.prod)+1) := by
  classical
  induction L with
  | nil => simp
  | cons p l ih =>
    obtain ⟨odd,next⟩ := step p (by simp)
    have rest := fun q (h : q∈l) => step q (by simp [h])
    have stable : ∀ k : List ℕ, (∀ q∈k, ∀ u, good u → good (u*q)) → good (b*k.prod) := by
      intro k
      induction k with
      | nil => simp [hb]
      | cons x xs ih' =>
        intro ok
        simpa [List.prod_cons,mul_left_comm,mul_comm,mul_assoc] using
          ok x (by simp) (b*xs.prod) (ih' (fun q h => ok q (by simp [h])))
    let u := b*l.prod
    have marker := (next u (stable l (fun q h k g => ((rest q h).2 k g).1))).2
    have form : b*(p::l).prod=u*p := by simp [u,mul_comm,mul_left_comm]
    rw [form] at div ⊢
    obtain ⟨w,eq⟩ := (show 2^u+1∣2^(u*p)+1 by simpa [pow_mul] using (Odd.nat_add_dvd_pow_add_pow (2^u) 1 odd))
    have nz : w≠0 := by rintro rfl; simp at eq
    have ne : ¬A w := fun hw => marker _ hw eq
    have some : ∃ q, q.Prime ∧ q∣w ∧ ¬A q := by
      by_contra! no
      exact ne (accept_of_all_primes one mul nz no)
    obtain ⟨q,qp,dv,bad⟩ := some
    have ef : q∈exceptionalRoots n := by
      by_cases q3 : q=3
      · exact q3 ▸ mem_insert_self _ _
      have all := (dv.trans (dvd_mul_left w (2^u+1))).trans (eq ▸ div)
      have root : q∈seedRoots n := mem_erase.mpr ⟨q3,Nat.mem_primeFactors.mpr ⟨qp,all,by positivity⟩⟩
      refine mem_insert_of_mem (mem_filter.mpr ⟨root,?_⟩)
      rintro ⟨s,leaf,j,he,seq⟩
      change q=runTerm s j at he
      subst q
      exact bad (complete s j leaf ⟨root,seq⟩)
    have positive : 1≤exceptionalWeight n w :=
      (qp.factorization_pos_of_dvd nz dv).trans_le (single_le_sum (f:=fun r => w.factorization r) (fun _ _ => Nat.zero_le _) ef)
    have sub : 2^u+1∣2^(padicValNat 2 n)+1 := (show 2^u+1∣2^(u*p)+1 from ⟨w,eq⟩).trans div
    have old := ih rest sub
    have wt : exceptionalWeight n (2^(u*p)+1)=exceptionalWeight n (2^u+1)+exceptionalWeight n w := by
      simp only [eq,exceptionalWeight,Nat.factorization_mul (Nat.succ_ne_zero _) nz,Finsupp.add_apply,sum_add_distrib]
    change l.length≤exceptionalWeight n (2^u+1) at old
    simp only [List.length_cons,wt]
    omega

private theorem changing_layers_with {n m b : ℕ}
    {A : ZMod m → Prop} (one : A 1) (mul : ∀ x y, A x → A y → A (x*y))
    (complete : ∀ s j, s∈mersenneLeaves n → RunToSeed n s j → A (runTerm s j:ZMod m))
    {good : ℕ → Prop} (hb : good b) (L : List ℕ)
    (step : ∀ p∈L, Odd p ∧ ∀ u, good u → good (u*p) ∧ ∀ z, A z → (2:ZMod m)^(u*p)+1≠(2^u+1)*z)
    (div : 2^(b*L.prod)+1 ∣ 2^(padicValNat 2 n)+1) :
    L.length≤exceptionalWeight n (2^(b*L.prod)+1) := by
  apply changing_seed_layers (A:=fun z : ℕ => A (z:ZMod m)) (by simpa using one)
    (fun x y hx hy => by simpa only [Nat.cast_mul] using mul _ _ hx hy) complete hb L _ div
  intro p hp
  obtain ⟨odd,st⟩ := step p hp
  refine ⟨odd,fun u gu => ⟨(st u gu).1,?_⟩⟩
  intro z hz eq
  apply (st u gu).2 _ hz
  exact_mod_cast congrArg (fun x : ℕ => (x:ZMod m)) eq

private theorem changing_layers {n m b : ℕ}
    (complete : ∀ s j, s∈mersenneLeaves n → RunToSeed n s j → (runTerm s j:ZMod m)=1)
    {good : ℕ → Prop} (hb : good b) (L : List ℕ)
    (step : ∀ p∈L, Odd p ∧ ∀ u, good u → good (u*p) ∧ (2:ZMod m)^(u*p)≠2^u)
    (div : 2^(b*L.prod)+1 ∣ 2^(padicValNat 2 n)+1) :
    L.length≤exceptionalWeight n (2^(b*L.prod)+1) := by
  apply changing_layers_with (A:=fun x : ZMod m => x=1) rfl
    (fun _ _ hx hy => by rw [hx,hy,one_mul]) complete hb L _ div
  intro p hp
  obtain ⟨odd,st⟩ := step p hp
  refine ⟨odd,fun u gu => ⟨(st u gu).1,?_⟩⟩
  intro z hz eq
  rw [hz,mul_one] at eq
  exact (st u gu).2 (add_right_cancel eq)

theorem weight_mono {n z w : ℕ} (nz : z≠0) (nw : w≠0) (d : z∣w) :
    exceptionalWeight n z ≤ exceptionalWeight n w :=
  sum_le_sum (fun q _ => (Nat.factorization_le_iff_dvd nz nw).mpr d q)

theorem seed_div {a b w : ℕ} (hw : Odd w) (eq : a=b*w) :
    2^b+1∣2^a+1 := by rw [eq,pow_mul]; simpa using Odd.nat_add_dvd_pow_add_pow (2^b) 1 hw

private theorem high_factor_budget {n e v w k h m : ℕ} (hn : RegisteredNumber n)
    (high : 7≤e) (odd : Odd v) (form : padicValNat 2 n=2^e*v)
    (kp : k.Prime) (k2 : k≠2) (kh : k∣h) (hpos : 0<h) (per : (2:ZMod m)^h=1)
    (tab : ∀ i j : Fin h, i.val%k≠0 → j.val%k≠1 → (2:ZMod m)^(i.val*j.val)≠2^i.val)
    (complete : ∀ s j, s∈mersenneLeaves n → RunToSeed n s j → (runTerm s j:ZMod m)=1)
    (L : List ℕ) (fac : v=L.prod*w) (bad : ∀ p∈L, p%k≠0 ∧ p%k≠1) :
    L.length≤2*(interiorFactors n).card+55 := by
  classical
  have hd : 128∣padicValNat 2 n := form ▸ (pow_dvd_pow 2 high).trans (dvd_mul_right _ _)
  have ow := odd.of_dvd_nat (fac ▸ dvd_mul_left _ _)
  have d := seed_div ow (show padicValNat 2 n=(2^e*L.prod)*w by rw [form,fac,mul_assoc])
  have count := changing_layers (m:=m) (good:=fun b => b%k≠0) complete
    (b:=2^e) (by
      intro z
      exact k2 ((Nat.prime_dvd_prime_iff_eq kp Nat.prime_two).mp (kp.dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero z)))) L (by
      intro p hp
      have dv : p∣v := (List.dvd_prod hp).trans (fac ▸ dvd_mul_right _ _)
      refine ⟨odd.of_dvd_nat dv,?_⟩
      intro u gu
      constructor
      · intro z
        rcases kp.dvd_mul.mp (Nat.dvd_of_mod_eq_zero z) with h|h
        · exact gu (Nat.mod_eq_zero_of_dvd h)
        · exact (bad p hp).1 (Nat.mod_eq_zero_of_dvd h)
      · let i : Fin h := ⟨u%h,Nat.mod_lt _ hpos⟩
        let j : Fin h := ⟨p%h,Nat.mod_lt _ hpos⟩
        have no := tab i j (by simpa [i,Nat.mod_mod_of_dvd _ kh] using gu)
          (by simpa [j,Nat.mod_mod_of_dvd _ kh] using (bad p hp).2)
        rw [pow_mul,period_cut per u]
        intro eq
        apply no
        rw [pow_mul]
        have cycleI : ((2:ZMod m)^i.val)^h=1 := by
          rw [←pow_mul,mul_comm,pow_mul,per,one_pow]
        exact (period_cut cycleI p).symm.trans eq) d
  have cap := (exceptional_weight_budget hn).1
  have nod : ¬3∣2^(padicValNat 2 n)+1 := by
    obtain ⟨x,hx⟩ := hd
    intro hit
    have mod := (ZMod.natCast_eq_zero_iff _ 3).mpr hit
    rw [hx] at mod
    push_cast at mod
    rw [pow_mul,show (2:ZMod 3)^128=1 by rw [period_cut (show (2:ZMod 3)^2=1 by decide) 128]; decide,one_pow] at mod
    exact (by decide : (1:ZMod 3)+1≠0) mod
  rw [Nat.factorization_eq_zero_of_not_dvd nod] at cap
  exact (count.trans (weight_mono (by positivity) (by positivity) d)).trans (by simpa using cap)

/-- Counts factors with multiplicity, including repetitions, in the odd
cofactor of a high-dyadic exponent. -/
theorem high_exponent_factor_budget {n e v w : ℕ} (hn : RegisteredNumber n)
    (high : 7≤e) (odd : Odd v) (form : padicValNat 2 n=2^e*v)
    (L : List ℕ) (fac : v=L.prod*w) (bad : ∀ p∈L, p%5≠0 ∧ p%5≠1) :
    L.length≤2*(interiorFactors n).card+55 := by
  have hd : 128∣padicValNat 2 n := form ▸ (pow_dvd_pow 2 high).trans (dvd_mul_right _ _)
  exact high_factor_budget (k:=5) (h:=10) (m:=11) hn high odd form (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (fun s j leaf run => run_one_mod_eleven hn hd leaf run j) L fac bad

/-- Counts factors with multiplicity, including repetitions, in the odd
cofactor of a high-dyadic exponent. -/
theorem high_mod_three_factor_budget {n e v w : ℕ} (hn : RegisteredNumber n)
    (high : 7≤e) (odd : Odd v) (form : padicValNat 2 n=2^e*v)
    (L : List ℕ) (fac : v=L.prod*w) (bad : ∀ p∈L, p%3≠0 ∧ p%3≠1) :
    L.length≤2*(interiorFactors n).card+55 := by
  have hd : 128∣padicValNat 2 n := form ▸ (pow_dvd_pow 2 high).trans (dvd_mul_right _ _)
  exact high_factor_budget (k:=3) (h:=12) (m:=13) hn high odd form (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (fun s j leaf run =>
      run_one_mod_thirteen hn leaf run (by have := high_run_length hn hd leaf run; omega) j) L fac bad

set_option maxRecDepth 4096 in
theorem registered_even_split {n e v : ℕ} (hn : RegisteredNumber n)
    (ep : 0<e) (odd : Odd v) (form : padicValNat 2 n=2^e*v) : e=2 ∨ 7≤e := by
  have s := hn.2.2.2.2.1
  have f := hn.2.2.2.1
  have d2 := s 2 (by decide)
  have d8 := s 8 (by decide)
  have d16 := s 16 (by decide)
  have d32 := f 32 (by decide)
  have d64 := f 64 (by decide)
  obtain ⟨k,hk⟩ := odd
  by_contra! h
  obtain ⟨ne,small⟩ := h
  interval_cases e <;> norm_num at form d2 d8 d16 d32 d64 <;> omega

/-- A multiplicative character can detect a seed change even when the
ordinary residue of a complete root is different from one. -/
theorem four_character_budget {n v w k m : ℕ} {G : Type*} [Monoid G] (tag : ZMod m →* G)
    (hn : RegisteredNumber n) (odd : Odd v) (form : padicValNat 2 n=4*v)
    (kp : k.Prime) (per : (16:ZMod m)^k=1)
    (separate : ∀ i j : Fin k, i.val≠0 → j.val≠0 → j.val≠1 →
      tag ((16:ZMod m)^(i.val*j.val)+1) ≠ tag (16^i.val+1))
    (complete : ∀ s j, s∈mersenneLeaves n → RunToSeed n s j → tag (runTerm s j)=1)
    (L : List ℕ) (fac : v=L.prod*w) (bad : ∀ p∈L, p%k≠0 ∧ p%k≠1) :
    L.length≤2*(interiorFactors n).card+55 := by
  classical
  have d := seed_div (odd.of_dvd_nat (fac ▸ dvd_mul_left _ _))
    (show padicValNat 2 n=(4*L.prod)*w by rw [form,fac,mul_assoc])
  have count := changing_layers_with (m:=m) (b:=4)
    (good:=fun b => ∃ u, b=4*u ∧ u%k≠0) (A:=fun x => tag x=1) tag.map_one
    (fun x y hx hy => by rw [map_mul,hx,hy,mul_one]) complete
    ⟨1,by decide,by rw [Nat.mod_eq_of_lt kp.one_lt]; decide⟩ L (by
      intro p hp
      have dv : p∣v := (List.dvd_prod hp).trans (fac ▸ dvd_mul_right _ _)
      refine ⟨odd.of_dvd_nat dv,?_⟩
      rintro b ⟨u,rfl,gu⟩
      refine ⟨⟨u*p,by ring,?_⟩,?_⟩
      · intro hz
        rcases kp.dvd_mul.mp (Nat.dvd_of_mod_eq_zero hz) with h|h
        · exact gu (Nat.mod_eq_zero_of_dvd h)
        · exact (bad p hp).1 (Nat.mod_eq_zero_of_dvd h)
      · intro z hz eq
        have t := congrArg tag eq
        rw [map_mul,hz,mul_one,mul_assoc,pow_mul,pow_mul,
          show (2:ZMod m)^4=16 by norm_num] at t
        let i : Fin k := ⟨u%k,Nat.mod_lt _ kp.pos⟩
        let j : Fin k := ⟨p%k,Nat.mod_lt _ kp.pos⟩
        apply separate i j gu (bad p hp).1 (bad p hp).2
        have cut := period_cut per u
        have smaller : ((16:ZMod m)^i.val)^k=1 := by rw [←pow_mul,mul_comm,pow_mul,per,one_pow]
        rw [pow_mul,show j.val=p%k from rfl,←period_cut smaller p]
        have cut' : (16:ZMod m)^i.val=16^u := cut.symm
        rw [cut',←pow_mul]
        simpa only [pow_mul,show (2:ZMod m)^4=16 by norm_num] using t) d
  have nod : ¬3∣2^(padicValNat 2 n)+1 := by
    intro hit
    have h := (ZMod.natCast_eq_zero_iff _ 3).mpr hit
    rw [form] at h
    push_cast at h
    rw [pow_mul,show (2:ZMod 3)^4=1 by decide,one_pow] at h
    exact (by decide : (1:ZMod 3)+1≠0) h
  have cap := (exceptional_weight_budget hn).1
  rw [Nat.factorization_eq_zero_of_not_dvd nod] at cap
  exact (count.trans (weight_mono (by positivity) (by positivity) d)).trans (by simpa using cap)

end Erdos1052SeedBudget
