import SeedBudget.DoublingExponent

namespace Erdos1052SeedBudget

open Finset ForestSix

/-- A candidate for a run ending in a seed prime. The intermediate
primality conditions can be omitted for this arithmetic test. -/
@[expose] def EndsAtSeed (a s : ℕ) : Prop :=
  ∃ q j : ℕ, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ∣ 2^a+1 ∧ j<s ∧ q-1=2^j*(s-1)

/-- An odd prime factor of the exponent already occurs in the predecessor
of every starting vertex of a terminal run. -/
theorem terminal_run_order {a s : ℕ} (odd : Odd a) (sp : s.Prime) (s2 : s≠2)
    (terminal : EndsAtSeed a s) : ∃ p, p.Prime ∧ p ∣ a ∧ 2*p ∣ s-1 := by
  obtain ⟨q,j,qp,q2,q3,root,_,edge⟩ := terminal
  obtain ⟨p,pp,pa,div⟩ := seed_root_order qp q2 q3 root
  have p2 : p≠2 := fun eq => odd.not_two_dvd_nat (eq ▸ pa)
  have cop := (Nat.coprime_primes pp Nat.prime_two).mpr p2
  have pd := (dvd_mul_left p 2).trans div
  rw [edge] at pd
  have hit := (pp.dvd_mul.mp pd).resolve_left (fun h => p2 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp (pp.dvd_of_dvd_pow h)))
  have even : 2 ∣ s-1 := by obtain ⟨v,hv⟩ := sp.odd_of_ne_two s2; omega
  exact ⟨p,pp,pa,cop.symm.mul_dvd_of_dvd_of_dvd even hit⟩

@[expose] noncomputable def interiorWindow (n T : ℕ) : Finset ℕ := by
  classical
  exact (simpleSevenFactors n).filter (fun s => s ≤ T ∧ ¬EndsAtSeed (padicValNat 2 n) s)

/-- On odd exponents whose least prime exceeds the window, all marked
vertices forced in it are outside every terminal run. -/
theorem interior_seven_rough_window {n : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (exp : n.factorization 3=19)
    (M : ℕ) (odd : Odd (padicValNat 2 n)) (big : startCut (2*M+43) ≤ padicValNat 2 n)
    (rough : ∀ p, p.Prime → p ∣ padicValNat 2 n → startCut (2*M+43) ≤ p) :
    M < (interiorWindow n (startCut (2*M+43))).card := by
  classical
  apply (effective_seven_window perfect rep exp M big).trans_le
  apply card_le_card
  intro s hs
  obtain ⟨ms,small⟩ := mem_filter.mp hs
  obtain ⟨sm,mark⟩ := mem_filter.mp (show s ∈ n.primeFactors.filter SimpleSeven from ms)
  have sp := Nat.prime_of_mem_primeFactors sm
  refine mem_filter.mpr ⟨ms,small,?_⟩
  intro ends
  have s2 : s≠2 := by have := mark.1; omega
  obtain ⟨p,pp,pa,hit⟩ := terminal_run_order odd sp s2 ends
  have lo := rough p pp pa
  have le := Nat.le_of_dvd (show 0 < s-1 by have := sp.one_lt; omega) hit
  have := pp.two_le
  omega

/-- All primes in the progression can be removed at once, even when the
exponent is composite. For odd prime a this includes every terminal run. -/
theorem off_progression_abundance {n a : ℕ} (perf : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (exp : n.factorization 3=19)
    (form : padicValNat 2 n=a) (big : 1000000≤a) :
    (11403/10000:ℚ) < ∏ q ∈ (residualSupport n).filter (fun q => ¬ 2*a ∣ q-1), abundance q := by
  classical
  let Q := residualSupport n
  let R := Q.filter fun q => 2*a ∣ q-1
  obtain ⟨pr,absent,bal⟩ := registered_support_balance perf rep exp
  rw [form] at bal
  have ct := card_two_budget pr (fun h => absent 2 h (by decide)) bal
  have sz := card_le_card (filter_subset (fun q => 2*a ∣ q-1) Q)
  have lim : R.card ≤ a := sz.trans (show Q.card ≤ a from (Nat.le_add_left _ 22).trans ct)
  have cap : (∏ q ∈ R, abundance q) ≤ 50001/50000 := by
    apply le_of_pow_le_pow_left₀ (n := a) (by omega) (by norm_num)
    simp only [abundance_eq]
    have h := progression_product_bound (by omega : 0 < a) R (fun q h =>
      ⟨(pr q (mem_filter.mp h).1).one_lt,(mem_filter.mp h).2⟩)
    exact h.trans ((add_le_add (show (R.card:ℚ) ≤ a by exact_mod_cast lim) le_rfl).trans (million_growth big))
  have lower : (3^14:ℚ)/(2^22+1) ≤ ∏ q ∈ Q, abundance q := by
    rw [abundance_formula pr bal,div_le_div_iff₀ (by norm_num) (by positivity)]
    have x : (2:ℚ)^22 ≤ 2^a := pow_le_pow_right₀ (by norm_num) (by omega)
    norm_num at x ⊢
    linarith
  rw [←prod_filter_mul_prod_filter_not Q (fun q => 2*a ∣ q-1)] at lower
  have bound := lower.trans (mul_le_mul_of_nonneg_right cap (prod_nonneg (fun q h =>
    (abundance_pos (pr q (mem_filter.mp h).1).two_le).le)))
  norm_num at bound
  change (11403/10000:ℚ) < ∏ q ∈ Q.filter (fun q => ¬ 2*a ∣ q-1), abundance q
  linarith

/-- For an arbitrary fixed core u, a run ending in a seed of exponent u*v
either ends in the smaller seed, or its starting prime detects an odd prime
of v. There is no restriction on the prime factors of u. -/
theorem terminal_relative_order {u v s q j : ℕ} (ov : Odd v) (sp : s.Prime) (s2 : s≠2)
    (qp : q.Prime) (q2 : q≠2) (root : q ∣ 2^(u*v)+1) (edge : q-1=2^j*(s-1)) :
    q ∣ 2^u+1 ∨ ∃ p, p.Prime ∧ p∣v ∧ 2*p ∣ s-1 := by
  classical
  by_cases old : q ∣ 2^u+1
  · exact Or.inl old
  right
  let : Fact q.Prime := ⟨qp⟩
  let z : ZMod q := -((2:ZMod q)^u)
  have nz2 : (2:ZMod q) ≠ 0 := fun h => q2 ((Nat.prime_dvd_prime_iff_eq qp Nat.prime_two).mp
    ((ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h)))
  have nz : z≠0 := neg_ne_zero.mpr (pow_ne_zero _ nz2)
  have neq : z≠1 := by
    intro eq
    apply old
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    dsimp [z] at eq
    linear_combination -eq
  have zv : z^v=1 := by
    have eq := (ZMod.natCast_eq_zero_iff _ _).mpr root
    push_cast at eq
    rw [pow_mul] at eq
    dsimp [z]
    rw [ov.neg_pow]
    linear_combination -eq
  obtain ⟨p,pp,div⟩ := Nat.exists_prime_and_dvd (mt orderOf_eq_one_iff.mp neq)
  have pv := div.trans (orderOf_dvd_of_pow_eq_one zv)
  have pred := div.trans (orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one nz))
  rw [edge] at pred
  have p2 : p≠2 := fun eq => ov.not_two_dvd_nat (eq ▸ pv)
  have ps := (pp.dvd_mul.mp pred).resolve_left (fun h => p2 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp (pp.dvd_of_dvd_pow h)))
  have even : 2 ∣ s-1 := by obtain ⟨t,h⟩ := sp.odd_of_ne_two s2; omega
  exact ⟨p,pp,pv,((Nat.coprime_primes pp Nat.prime_two).mpr p2).symm.mul_dvd_of_dvd_of_dvd even ps⟩

/-- Two primes seven modulo 24 cannot share the same terminal candidate:
their predecessors each have precisely one factor of two. -/
private theorem same_mark {s t i j : ℕ} (hs : s%24=7) (ht : t%24=7)
    (eq : 2^i*(s-1)=2^j*(t-1)) : s=t := by
  have unique (s t i j : ℕ) (hs : s%24=7) (ht : t%24=7)
      (lt : i<j) (eq : 2^i*(s-1)=2^j*(t-1)) : False := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le lt
    rw [hk,show i+1+k=i+(k+1) by omega,pow_add,mul_assoc] at eq
    have h := Nat.eq_of_mul_eq_mul_left (by positivity : 0<2^i) eq
    have h4 : 4 ∣ 2^(k+1)*(t-1) := by
      have et : 2 ∣ t-1 := by omega
      obtain ⟨w,hw⟩ := et
      refine ⟨2^k*w,?_⟩
      rw [pow_succ,hw]
      ring
    rw [←h] at h4
    omega
  rcases lt_trichotomy i j with lt|rfl|gt
  · exact False.elim (unique _ _ _ _ hs ht lt eq)
  · have h := Nat.eq_of_mul_eq_mul_left (by positivity : 0<2^i) eq
    omega
  · exact False.elim (unique _ _ _ _ ht hs gt eq.symm)

/-- In a rough odd cofactor, every surviving terminal candidate in a fixed
small window injects into the prime factors of the fixed core seed. -/
theorem terminal_core_count {n u v T : ℕ} (form : padicValNat 2 n=u*v) (ov : Odd v)
    (rough : ∀ p, p.Prime → p ∣ v → T ≤ p) :
    ((simpleSevenFactors n).filter (· ≤ T)).card ≤
      (interiorWindow n T).card + (2^u+1).primeFactors.card := by
  classical
  let F := (simpleSevenFactors n).filter (· ≤ T)
  let H := F.filter (EndsAtSeed (padicValNat 2 n))
  have select (s : ℕ) (hs : s ∈ H) : ∃ q ∈ (2^u+1).primeFactors,
      ∃ j : ℕ, q-1=2^j*(s-1) := by
    obtain ⟨sf,e⟩ := mem_filter.mp hs
    obtain ⟨sm,le⟩ := mem_filter.mp sf
    obtain ⟨sn,mark⟩ := mem_filter.mp (show s ∈ n.primeFactors.filter SimpleSeven from sm)
    obtain ⟨q,j,qp,q2,_,root,_,edge⟩ := e
    rw [form] at root
    have sp := Nat.prime_of_mem_primeFactors sn
    have ns : s≠2 := by have := mark.1; omega
    rcases terminal_relative_order ov sp ns qp q2 root edge with old|⟨p,pp,pv,hit⟩
    · exact ⟨q,Nat.mem_primeFactors.mpr ⟨qp,old,by positivity⟩,j,edge⟩
    · have lo := rough p pp pv
      have hi := Nat.le_of_dvd (show 0<s-1 by have := sp.one_lt; omega) hit
      have := pp.two_le
      omega
  let f := fun s => if h : s ∈ H then (select s h).choose else 0
  have spec (s : ℕ) (h : s ∈ H) : f s ∈ (2^u+1).primeFactors ∧ ∃ j : ℕ, f s-1=2^j*(s-1) := by
    simpa only [f,dif_pos h] using (select s h).choose_spec
  have marked (s : ℕ) (h : s ∈ H) : s%24=7 := by
    have mem : s ∈ simpleSevenFactors n := (mem_filter.mp (mem_filter.mp h).1).1
    exact (mem_filter.mp mem).2.1
  have lim : H.card ≤ (2^u+1).primeFactors.card := by
    apply card_le_card_of_injOn f (fun s h => (spec s h).1)
    intro s hs t ht eq
    obtain ⟨i,es⟩ := (spec s hs).2
    obtain ⟨j,et⟩ := (spec t ht).2
    exact same_mark (marked s hs) (marked t ht) (es.symm.trans (eq ▸ et))
  have complement : F.filter (fun q => ¬ EndsAtSeed (padicValNat 2 n) q) = interiorWindow n T := by
    ext q
    simp [F,interiorWindow,and_assoc]
  have ct := F.card_filter_add_card_filter_not (EndsAtSeed (padicValNat 2 n))
  rw [complement] at ct
  change H.card + (interiorWindow n T).card = F.card at ct
  change F.card ≤ _
  omega

/-- A bound on interior marked divisors forces a new small prime factor
of any remaining odd cofactor, unless the whole exponent is already small. -/
theorem terminal_factor_alternative {n u v M : ℕ} (perf : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (exp : n.factorization 3=19)
    (form : padicValNat 2 n=u*v) (ov : Odd v) :
    let T := startCut (2*(M+(2^u+1).primeFactors.card)+43)
    (interiorWindow n T).card ≤ M → padicValNat 2 n < T ∨ ∃ p, p.Prime ∧ p ∣ v ∧ p < T := by
  intro T limited
  by_contra! bad
  have rough (p : ℕ) (hp : p.Prime) (pv : p ∣ v) : T ≤ p := bad.2 p hp pv
  have count := terminal_core_count form ov rough
  have many := effective_seven_window perf rep exp (M+(2^u+1).primeFactors.card) bad.1
  change M+(2^u+1).primeFactors.card < ((simpleSevenFactors n).filter (· ≤ T)).card at many
  omega

/-- In an odd-multiplier seed quotient, all distinct marked starts share
one exponent budget. Each start contributes both its dyadic shift and
any lower bound in bits for its predecessor. -/
theorem terminal_layer_budget (S : Finset ℕ) (endpoint shift bits : ℕ → ℕ)
    {d v : ℕ} (dp : 0<d) (ov : Odd v) (v1 : 1<v)
    (mark : ∀ s ∈ S, s%24=7)
    (weight : ∀ s ∈ S, 2^(bits s) ≤ s-1)
    (ends : ∀ s ∈ S, (endpoint s).Prime ∧ endpoint s ∣ 2^(d*v)+1 ∧
      ¬endpoint s ∣ 2^d+1 ∧ endpoint s-1=2^(shift s)*(s-1)) :
    ∑ s ∈ S, (shift s + bits s) < d*(v-1) := by
  classical
  obtain ⟨w,eq⟩ := (show 2^d+1 ∣ 2^(d*v)+1 from by
    simpa only [pow_mul,one_pow] using Odd.nat_add_dvd_pow_add_pow (2^d) 1 ov)
  have wp : 0<w := by
    by_contra! h
    rw [show w=0 by omega,mul_zero] at eq
    exact Nat.noConfusion eq
  have high : w < 2^(d*(v-1)) := by
    have id : d*(v-1)+d=d*v := by rw [←Nat.mul_add_one,Nat.sub_add_cancel (by omega)]
    rw [←id,pow_add] at eq
    have gt := Nat.one_lt_pow (Nat.mul_ne_zero dp.ne' (by omega : v-1≠0)) (by decide : 1<2)
    by_contra! h
    have bad := Nat.mul_le_mul_left (2^d+1) h
    nlinarith only [eq,bad,gt]
  have spec (s : ℕ) (hs : s ∈ S) : endpoint s ∈ w.primeFactors := by
    obtain ⟨qp,dv,old,_⟩ := ends s hs
    exact Nat.mem_primeFactors.mpr ⟨qp,(qp.dvd_mul.mp (eq ▸ dv)).resolve_left old,wp.ne'⟩
  have inj : Set.InjOn endpoint S := by
    intro s hs t ht eq
    have a := (ends s hs).2.2.2
    have b := (ends t ht).2.2.2
    exact same_mark (mark s hs) (mark t ht) (a.symm.trans (eq ▸ b))
  have sub : S.image endpoint ⊆ w.primeFactors := by
    rintro _ h
    obtain ⟨s,hs,rfl⟩ := mem_image.mp h
    exact spec s hs
  have divides := (prod_dvd_prod_of_subset _ _ id sub).trans (Nat.prod_primeFactors_dvd w)
  have cap := Nat.le_of_dvd wp divides
  rw [prod_image (f:=id) inj] at cap
  have contribution (s : ℕ) (hs : s ∈ S) : 2^(shift s+bits s) ≤ endpoint s := by
    rw [pow_add]
    exact (Nat.mul_le_mul_left _ (weight s hs)).trans ((ends s hs).2.2.2 ▸ Nat.sub_le _ _)
  have total := prod_le_prod' contribution
  rw [prod_pow_eq_pow_sum] at total
  have strict := (total.trans cap).trans_lt high
  exact (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp strict

end Erdos1052SeedBudget
