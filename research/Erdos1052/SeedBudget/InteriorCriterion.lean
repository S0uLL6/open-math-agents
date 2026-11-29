import SeedBudget.TerminalRuns
import SeedBudget.SeedMultiplicity

namespace Erdos1052SeedBudget

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Omega

noncomputable def interiorFactors (n : ℕ) : Finset ℕ := by
  classical
  exact (simpleSevenFactors n).filter fun s => ¬EndsAtSeed (padicValNat 2 n) s

theorem mem_interiorFactors {n s : ℕ} : s ∈ interiorFactors n ↔
    s ∈ simpleSevenFactors n ∧ ¬EndsAtSeed (padicValNat 2 n) s := by
  classical
  exact mem_filter

theorem mersenne_leaf_mark {n s : ℕ} (hn : RegisteredNumber n) (leaf : s ∈ mersenneLeaves n) :
    s ∈ simpleSevenFactors n ∧ s%24=7 ∧ s.Prime ∧ ∃ t : ℕ, 3≤t ∧ s+1=2^t := by
  classical
  obtain ⟨e,t,pure⟩ := mem_mersenneLeaves.mp leaf
  obtain ⟨res,unpaid,_⟩ := mem_uncharged_nonseed.mp (successor_subset n e)
  obtain ⟨pr,absent,_⟩ := registered_support_balance hn.1 hn.2.1 hn.2.2.1
  have sp := pr s res
  have s3 : s≠3 := fun eq => absent s res (by rw [eq]; decide)
  have t3 : 3≤t := by
    by_contra! h
    interval_cases t <;> norm_num at pure <;> have := sp.two_le <;> omega
  have d8 : 8∣s+1 := pure ▸ pow_dvd_pow 2 t3
  have no3 : ¬3 ∣ s := fun d => s3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three sp).mp d).symm
  have mod3 : s%3=1 := by omega
  have seven : s%24=7 := by omega
  exact ⟨mem_filter.mpr ⟨residual_prime_factor res,seven,Or.inl ⟨t,pure⟩⟩,seven,sp,t,t3,pure⟩

private theorem window_le (n T : ℕ) : (interiorWindow n T).card ≤ (interiorFactors n).card := by
  classical
  apply card_le_card
  intro s hs
  obtain ⟨h,_,neg⟩ := mem_filter.mp hs
  exact mem_filter.mpr ⟨h,neg⟩

/-- At bounded interior count the dyadic valuation of the exponent is bounded. -/
theorem interior_dyadic_bound {n M e : ℕ} (perf : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (exp : n.factorization 3=19)
    (mi : (interiorFactors n).card ≤ M) (dv : 2^e ∣ padicValNat 2 n) :
    e < 2*startCut (2*M+43) := by
  classical
  let T := startCut (2*M+43)
  obtain ⟨pr,absent,bal⟩ := registered_support_balance perf rep exp
  have age := card_two_budget pr (fun h => absent 2 h (by decide)) bal
  have pos : 0 < padicValNat 2 n := by omega
  by_contra! large
  have high : 2*T ≤ e := large
  have big := Nat.le_of_dvd pos dv
  have et := Nat.lt_two_pow_self (n := e)
  have count := effective_seven_window perf rep exp M (show T ≤ padicValNat 2 n by omega)
  have sub : (simpleSevenFactors n).filter (· ≤ T) ⊆ interiorFactors n := by
    intro s hs
    obtain ⟨sm,le⟩ := mem_filter.mp hs
    refine mem_filter.mpr ⟨sm,?_⟩
    rintro ⟨q,j,qp,q2,_,root,jl,edge⟩
    have div := dyadic_seed_order qp q2 dv root
    have low := Nat.le_of_dvd (show 0 < q-1 by have := qp.one_lt; omega) div
    have cap : s-1 ≤ 2^T := by have := Nat.lt_two_pow_self (n := T); omega
    have pj : 2^j ≤ 2^T := Nat.pow_le_pow_right (by decide) (jl.le.trans le)
    have lim := Nat.mul_le_mul pj cap
    rw [←pow_add,←edge] at lim
    have less := Nat.pow_lt_pow_right (by decide : 1<2) (show T+T < e+1 by omega)
    omega
  exact (not_le_of_gt count) ((card_le_card sub).trans mi)

/-- Each step either stops at the effective window or absorbs one small
prime of the remaining odd cofactor into u. -/
def peelBound (M : ℕ) : ℕ → ℕ → ℕ
  | 0,u => u
  | k+1,u =>
    let T := startCut (2*(M+(2^u+1).primeFactors.card)+43)
    max T ((range T).sup fun p => peelBound M k (u*p))

theorem interior_cofactor_bound {n M : ℕ} (perf : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (exp : n.factorization 3=19)
    (mi : (interiorFactors n).card ≤ M) (k u v : ℕ) (form : padicValNat 2 n=u*v)
    (ov : Odd v) (size : Ω v ≤ k) : padicValNat 2 n ≤ peelBound M k u := by
  induction k generalizing u v with
  | zero =>
    have one : v=1 := by
      by_contra ne
      have := cardFactors_pos_iff_one_lt.mpr (show 1<v by have := ov.pos; omega)
      omega
    simpa [peelBound,one] using form.le
  | succ k ih =>
    let T := startCut (2*(M+(2^u+1).primeFactors.card)+43)
    rcases terminal_factor_alternative perf rep exp form ov ((window_le n T).trans mi) with stop|⟨p,pp,pv,lo⟩
    · exact stop.le.trans (le_max_left _ _)
    · obtain ⟨w,hw⟩ := pv
      have ow := (Nat.odd_mul.mp (hw ▸ ov)).2
      have sm := size
      rw [hw,cardFactors_mul pp.ne_zero ow.pos.ne',cardFactors_apply_prime pp] at sm
      have eq : padicValNat 2 n = (u*p)*w := by rw [form,hw,mul_assoc]
      have cap := ih (u*p) w eq ow (by omega)
      exact cap.trans ((le_sup (f := fun p => peelBound M k (u*p)) (mem_range.mpr lo)).trans (le_max_right _ _))

/-- H3 with all three registered sieves is equivalent to bounding only
interior marked divisors and residual Mersenne leaves. -/
theorem exact_H3_iff_interior_and_mersenne :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 ↔
    ∃ M : ℕ, ∀ n, RegisteredNumber n →
      (interiorFactors n).card ≤ M ∧ (mersenneLeaves n).card ≤ M := by
  classical
  rw [exact_H3_iff_registered_bound]
  constructor
  · rintro ⟨A,cap⟩
    refine ⟨A+12,?_⟩
    intro n hn
    obtain ⟨pr,absent,bal⟩ := registered_support_balance hn.1 hn.2.1 hn.2.2.1
    have count := card_two_budget pr (fun h => absent 2 h (by decide)) bal
    have I : interiorFactors n ⊆ n.primeFactors := fun _ h => (mem_filter.mp (mem_filter.mp h).1).1
    have L : mersenneLeaves n ⊆ residualSupport n := fun _ h =>
      (mem_uncharged_nonseed.mp (successor_subset n (mersenne_subset n h))).1
    have ci := (card_le_card I).trans (primeFactors_card_from_residual n)
    have cl := card_le_card L
    have bound := cap n hn
    constructor <;> omega
  · rintro ⟨M,bounds⟩
    let H := 2*startCut (2*M+43)
    refine ⟨(range H).sup (fun e => peelBound M (M+12) (2^e)),?_⟩
    intro n hn
    obtain ⟨mi,ml⟩ := bounds n hn
    obtain ⟨pr,absent,bal⟩ := registered_support_balance hn.1 hn.2.1 hn.2.2.1
    have count := card_two_budget pr (fun h => absent 2 h (by decide)) bal
    obtain ⟨e,v,ov,form⟩ := Nat.exists_eq_two_pow_mul_odd (show padicValNat 2 n ≠ 0 by omega)
    have ed := interior_dyadic_bound hn.1 hn.2.1 hn.2.2.1 mi (show 2^e ∣ padicValNat 2 n from ⟨v,form⟩)
    have om := odd_multiplier_registered hn.1 hn.2.1 hn.2.2.1 form ov
    exact (interior_cofactor_bound hn.1 hn.2.1 hn.2.2.1 mi (M+12) _ _ form ov (by omega)).trans
      (le_sup (f := fun e => peelBound M (M+12) (2^e)) (mem_range.mpr ed))

end Erdos1052SeedBudget
