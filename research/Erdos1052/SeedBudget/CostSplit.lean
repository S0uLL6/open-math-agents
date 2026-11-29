import SeedBudget.MultipleSeed

namespace Erdos1052SeedBudget

open Finset ForestSix

theorem total_component_cost {n : ℕ} (hn : RegisteredNumber n) :
    componentCost n (2^(padicValNat 2 n)+1)=14 := by
  let z := 2^(padicValNat 2 n)+1
  have whole : seedComponent n z=residualSupport n := by
    ext p
    constructor
    · exact fun h => (mem_filter.mp h).1
    · intro m
      exact mem_filter.mpr ⟨m,Nat.dvd_of_mem_primeFactors (mem_erase.mp (componentRoot_mem hn m)).2⟩
  obtain ⟨pr,ex,bal⟩ := registered_support_balance hn.1 hn.2.1 hn.2.2.1
  change z.factorization 3 + (∑ p∈seedComponent n z,(p+1).factorization 3)=14
  rw [whole]
  exact (balance_coordinates pr (fun h => ex 3 h (by decide)) bal).1

theorem low_component_abundance {n w : ℕ} (hn : RegisteredNumber n) (low : componentCost n w≤2) :
    (∏ p∈seedComponent n w,abundance p) < 1102/1000 := by
  let S := seedComponent n w
  have sub : S⊆residualSupport n := filter_subset _ _
  obtain ⟨pr,ex,bal⟩ := registered_support_balance hn.1 hn.2.1 hn.2.2.1
  obtain ⟨closed,uniq⟩ := residual_edges pr (fun m => ex 3 m (by decide)) bal
  apply capped_two_budget_bound (fun p h => pr p (sub h)) (fun p h => ex p (sub h))
  · intro q qp q2 q3 p pm edge
    have qm := closed q qp q2 q3 p (sub pm) edge
    have eq := componentRoot_of_edge hn qm (sub pm) edge
    exact mem_filter.mpr ⟨qm,eq.symm ▸ (mem_filter.mp pm).2⟩
  · intro q qp q2 q3 p pm r rm
    exact uniq q qp q2 q3 p (sub pm) r (sub rm)
  · have disc := sum_le_sum (s:=S) (fun q _ => cost_le q)
    change w.factorization 3+(∑ q∈S,(q+1).factorization 3)≤2 at low
    omega

/-- A component of cost two cannot lie in this window about any power
of two. Its numerator is nine times a power of two and its abundance is
at most 1.102. -/
theorem no_cost_two_near_power {n w t : ℕ} (hn : RegisteredNumber n)
    (dv : w∣2^(padicValNat 2 n)+1) (lo : 3*2^t≤4*w) (hi : 64*w≤65*2^t) :
    componentCost n w≠2 := by
  intro c
  let S := seedComponent n w
  let b := ∑ q∈S,(q+1).factorization 2
  let A : ℚ := ∏ q∈S,abundance q
  have bound : A<1102/1000 := low_component_abundance hn c.le
  have eq := component_abundance hn dv
  rw [c] at eq
  change A*w=2^b*9 at eq
  have one : 1≤A := one_le_prod (fun q h => by
    have pp := Nat.prime_of_mem_primeFactors (residual_prime_factor (mem_filter.mp h).1)
    rw [abundance_eq,le_div_iff₀ (by exact_mod_cast pp.pos : (0:ℚ)<q)]
    linarith)
  have w0 : (0:ℚ)<w := by
    exact_mod_cast Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero (Nat.succ_ne_zero _) dv)
  have lower := mul_le_mul_of_nonneg_right one w0.le
  have upper := mul_lt_mul_of_pos_right bound w0
  have low : 3*(2:ℚ)^t≤4*w := by exact_mod_cast lo
  have high : 64*(w:ℚ)≤65*2^t := by exact_mod_cast hi
  by_cases less : b+4≤t
  · have e := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) less
    rw [pow_add] at e; norm_num at e
    linarith [show (0:ℚ)<2^b by positivity]
  · have e := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) (by omega : t≤b+3)
    rw [pow_add] at e; norm_num at e
    linarith

/-- Only a half budget or a full budget is possible for any subseed
2^u+1 of the registered seed with u at least six. -/
theorem subseed_seven_or_fourteen {n u : ℕ} (hn : RegisteredNumber n) (big : 6≤u)
    (hit : 2^u+1∣2^(padicValNat 2 n)+1) :
    componentCost n (2^u+1)=7 ∨ componentCost n (2^u+1)=14 := by
  let a := padicValNat 2 n
  have two : 64≤2^u := Nat.pow_le_pow_right (by decide : 0<2) big
  have no := no_cost_two_near_power (t:=u) hn hit (by omega) (by omega)
  have au : u≤a := by
    have order := Nat.le_of_dvd (Nat.succ_pos _) hit
    by_contra! bad
    have e := Nat.pow_le_pow_right (by decide : 0<2) (show a+1≤u by omega)
    rw [pow_succ] at e
    change 2^u+1≤2^a+1 at order
    have pos := Nat.two_pow_pos a
    omega
  obtain ⟨w,hw⟩ := hit
  have both : (2^u+1)*w∣2^a+1 := dvd_of_eq hw.symm
  have wd : w∣2^a+1 := (dvd_mul_left _ _).trans both
  have add := componentCost_mul hn both
  rw [←hw,total_component_cost hn] at add
  let t := a-u
  have at' : a=u+t := by dsimp [t]; omega
  have eq : 2^u*2^t+1=(2^u+1)*w := by
    calc
      _=2^a+1 := by rw [at',pow_add]
      _=_ := hw
  have wp : 0<w := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero (Nat.succ_ne_zero _) wd)
  have wt : w≤2^t := by
    have e : (2^u+1)*w≤(2^u+1)*2^t := by rw [←eq]; have pp := Nat.two_pow_pos t; nlinarith
    exact Nat.le_of_mul_le_mul_left e (Nat.succ_pos _)
  have wl : 3*2^t≤4*w := by
    have extra := Nat.mul_le_mul_right (2^t) (show 3≤2^u by omega)
    have h : (2^u+1)*(3*2^t) ≤ (2^u+1)*(4*w) := by nlinarith [eq]
    exact Nat.le_of_mul_le_mul_left h (Nat.succ_pos _)
  have missing := no_cost_two_near_power hn wd wl (by omega : 64*w≤65*2^t)
  have table := subseed_cost (u:=u) hn (by omega) ((dvd_mul_right (2^u+1) w).trans both)
  simp only [mem_insert,mem_singleton] at table
  omega

theorem proper_odd_subseed_cost {n u r : ℕ} (hn : RegisteredNumber n) (big : 6≤u)
    (odd : Odd u) (mult : Odd r) (rl : 2≤r) (form : padicValNat 2 n=u*r) :
    componentCost n (2^u+1)=7 := by
  rcases subseed_seven_or_fourteen hn big (seed_div mult form) with seven|full
  · exact seven
  · have e := saturated_extension hn (by omega) full mult rl (form ▸ dvd_refl _)
    exact ((Nat.not_even_iff_odd.mpr odd) e.1).elim

end Erdos1052SeedBudget
