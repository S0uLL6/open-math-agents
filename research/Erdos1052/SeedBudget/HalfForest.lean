import SeedBudget.CostSplit

namespace Erdos1052SeedBudget

open Finset ForestSix

/-- The complete forest of a proper odd subseed spends six units at
successors and has a fixed limiting abundance. -/
theorem proper_odd_subseed_balance {n u r : ℕ} (hn : RegisteredNumber n) (big : 6≤u)
    (odd : Odd u) (mult : Odd r) (rl : 2≤r) (form : padicValNat 2 n=u*r) :
    let S := seedComponent n (2^u+1)
    (∑ p∈S,(p+1).factorization 3)≤6 ∧
    (∏ p∈S,abundance p)*((2:ℚ)^u+1)*2048=2187*2^u := by
  let w := 2^u+1
  let S := seedComponent n w
  let A : ℚ := ∏ p∈S,abundance p
  let b := ∑ p∈S,(p+1).factorization 2
  have cost := proper_odd_subseed_cost hn big odd mult rl form
  have dv : 3∣w := by simpa [w] using Odd.nat_add_dvd_pow_add_pow 2 1 odd
  have paid : 0<w.factorization 3 := Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero _) dv
  have budget : w.factorization 3+(∑ p∈S,(p+1).factorization 3)=7 := cost
  refine ⟨by change (∑ p∈S,_)≤6; omega,?_⟩
  have eq := component_abundance hn (seed_div mult form)
  rw [cost] at eq
  push_cast at eq
  change A*((2:ℚ)^u+1)=2^b*2187 at eq
  obtain ⟨lo,hi⟩ := component_interval (w:=w) hn
  change 1≤A at lo
  change A<2 at hi
  have xp : (64:ℚ)≤2^u := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) big
  have lower := mul_le_mul_of_nonneg_right lo (by positivity : (0:ℚ)≤2^u+1)
  have upper := mul_lt_mul_of_pos_right hi (by positivity : (0:ℚ)<2^u+1)
  have shape : b+11=u := by
    by_contra ort
    rcases lt_or_gt_of_ne ort with lt|gt
    · have e := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) (by omega : b+12≤u)
      rw [pow_add] at e; norm_num at e
      linarith [show (0:ℚ)<2^b by positivity]
    · have e := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) (by omega : u≤b+10)
      rw [pow_add] at e; norm_num at e
      linarith
  change A*((2:ℚ)^u+1)*2048=_
  rw [eq,←shape,pow_add]
  ring

theorem coprime_odd_components_disjoint {n u v : ℕ} (hn : RegisteredNumber n)
    (ou : Odd u) (ov : Odd v) (cop : u.Coprime v) :
    Disjoint (seedComponent n (2^u+1)) (seedComponent n (2^v+1)) := by
  apply disjoint_left.mpr
  intro p hp hq
  obtain ⟨pm,du⟩ := mem_filter.mp hp
  obtain ⟨_,dv⟩ := mem_filter.mp hq
  let q := componentRoot n p
  have qm := componentRoot_mem hn pm
  have qp := Nat.prime_of_mem_primeFactors (mem_erase.mp qm).2
  have q3 : q≠3 := (mem_erase.mp qm).1
  have pow (i : ℕ) (oi : Odd i) (div : q∣2^i+1) : (-(2:ZMod q))^i=1 := by
    have z := (ZMod.natCast_eq_zero_iff _ q).mpr div
    push_cast at z
    rw [oi.neg_pow]
    linear_combination -z
  have od := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one (pow u ou du)) (orderOf_dvd_of_pow_eq_one (pow v ov dv))
  rw [cop.gcd_eq_one] at od
  have o := Nat.eq_one_of_dvd_one od
  have eq := pow_orderOf_eq_one (-(2:ZMod q))
  rw [o,pow_one] at eq
  have z : ((3:ℕ):ZMod q)=0 := by push_cast; linear_combination -eq
  exact q3 ((Nat.prime_dvd_prime_iff_eq qp Nat.prime_three).mp ((ZMod.natCast_eq_zero_iff _ q).mp z))

namespace HalfForest

/-- Conditions used by the cutoff certificate. Every non-2, non-3 factor
of a successor occurs once in the entire forest. -/
structure Admissible (S : Finset ℕ) : Prop where
  prime : ∀ p∈S, Nat.Prime p
  absent : ∀ p∈S, p∉({2,3,5,7,11,13,17,23,31}:Finset ℕ)
  closed : ∀ q, Nat.Prime q → q≠2 → q≠3 → ∀ p∈S, q∣p+1 → q∈S
  unique : ∀ q, Nat.Prime q → q≠2 → q≠3 → ∀ p∈S, ∀ r∈S, q∣p+1 → q∣r+1 → p=r
  simple : ∀ p∈S, ∀ q, q≠2 → q≠3 → (p+1).factorization q≤1
  budget : (∑ p∈S,(p+1).factorization 3)≤6

theorem component_admissible {n d : ℕ} (hn : RegisteredNumber n)
    (abs17 : 17∉seedComponent n d) (budget : (∑ p∈seedComponent n d,(p+1).factorization 3)≤6) :
    Admissible (seedComponent n d) := by
  let S := seedComponent n d
  have sub : S⊆residualSupport n := filter_subset _ _
  obtain ⟨pr,ex,bal⟩ := registered_support_balance hn.1 hn.2.1 hn.2.2.1
  obtain ⟨closed,uniq⟩ := residual_edges pr (fun m => ex 3 m (by decide)) bal
  refine ⟨fun p h => pr p (sub h),?_,?_,?_,?_,budget⟩
  · intro p h
    have old := ex p (sub h)
    have ne : p≠17 := fun e => abs17 (e ▸ h)
    simp only [mem_insert,mem_singleton] at old ⊢
    tauto
  · intro q qp q2 q3 p pm edge
    have qm := closed q qp q2 q3 p (sub pm) edge
    have eq := componentRoot_of_edge hn qm (sub pm) edge
    exact mem_filter.mpr ⟨qm,eq.symm ▸ (mem_filter.mp pm).2⟩
  · intro q qp q2 q3 p pm r rm
    exact uniq q qp q2 q3 p (sub pm) r (sub rm)
  · intro p pm q q2 q3
    have eq := (balance_coordinates pr (fun h => ex 3 h (by decide)) bal).2 q q2 q3
    have le := single_le_sum (f:=fun r : ℕ => (r+1).factorization q) (fun _ _ => Nat.zero_le _) (sub pm)
    split at eq <;> omega

end HalfForest

end Erdos1052SeedBudget
