module
public import EulerTruncation
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Cast.Order.Field
public section

namespace Erdos242Egyptian

open Finset Real

/-- An elementary uniform bound for the first logarithmic moment of primes.
Count the multiples of p among 1,...,R and use the product of the distinct
prime divisors of each n, which divides n. -/
theorem prime_log_over_prime {Q : Finset ℕ} {R : ℕ} (hR : 0<R)
    (hp : ∀ q∈Q, q.Prime ∧ q≤R) :
    (∑ q ∈ Q, Real.log q/(q:ℝ)) ≤ 2*Real.log R := by
  classical
  have hc (n) (hn : n∈range R) :
      (∑ q ∈ Q.filter (fun q => q∣n+1), Real.log q) ≤ Real.log R := by
    have hs : Q.filter (fun q => q∣n+1) ⊆ (n+1).primeFactors := by
      intro q hq
      obtain ⟨hq,hd⟩ := mem_filter.mp hq
      exact (Nat.mem_primeFactors_of_ne_zero (by omega)).mpr ⟨(hp _ hq).1,hd⟩
    have hpos : 0 < ∏ q ∈ (n+1).primeFactors, q :=
      prod_pos fun _ hq => Nat.pos_of_mem_primeFactors hq
    calc
      _ ≤ ∑ q ∈ (n+1).primeFactors, Real.log q :=
        sum_le_sum_of_subset_of_nonneg hs fun q _ _ => Real.log_natCast_nonneg q
      _ = Real.log ((∏ q ∈ (n+1).primeFactors, q : ℕ):ℝ) := by
        rw [Nat.cast_prod,Real.log_prod fun q hq => Nat.cast_ne_zero.mpr (Nat.pos_of_mem_primeFactors hq).ne']
      _ ≤ _ := by
        apply Real.log_le_log (by exact_mod_cast hpos)
        exact_mod_cast (Nat.le_of_dvd (Nat.succ_pos n) (Nat.prod_primeFactors_dvd (n+1))).trans (mem_range.mp hn)
  have htotal :
      (∑ q ∈ Q, ((R/q:ℕ):ℝ)*Real.log q) ≤ (R:ℝ)*Real.log R := calc
    _ = ∑ q ∈ Q, ∑ n ∈ range R, (if q∣n+1 then Real.log q else 0) := by
      apply sum_congr rfl
      intro q hq
      rw [← sum_filter,sum_const,Nat.card_multiples,nsmul_eq_mul]
    _ = ∑ n ∈ range R, ∑ q ∈ Q.filter (fun q => q∣n+1), Real.log q := by
      rw [sum_comm]; simp only [sum_filter]
    _ ≤ ∑ _n ∈ range R, Real.log R := sum_le_sum hc
    _ = _ := by simp
  have hs : (R:ℝ)*(∑ q ∈ Q, Real.log q/(q:ℝ)) ≤
      2*(∑ q ∈ Q, ((R/q:ℕ):ℝ)*Real.log q) := by
    rw [mul_sum,mul_sum]
    apply sum_le_sum
    intro q hq
    obtain ⟨pr,hle⟩ := hp q hq
    have h1 : 1≤R/q := (Nat.le_div_iff_mul_le pr.pos).mpr (by simpa using hle)
    have hqle : q ≤ q*(R/q) := by simpa using Nat.mul_le_mul_left q h1
    have hmod := Nat.mod_lt R pr.pos
    have he := Nat.mod_add_div R q
    have hn : R ≤ (2*(R/q))*q := by rw [show 2*(R/q)*q=2*(q*(R/q)) by ring]; omega
    have hq' : (0:ℝ)<q := Nat.cast_pos.mpr pr.pos
    have hus : (R:ℝ)/(q:ℝ) ≤ 2*((R/q:ℕ):ℝ) :=
      (div_le_iff₀ hq').mpr (by exact_mod_cast hn)
    calc
      _ = ((R:ℝ)/q)*Real.log q := by ring
      _ ≤ (2*((R/q:ℕ):ℝ))*Real.log q :=
        mul_le_mul_of_nonneg_right hus (Real.log_natCast_nonneg _)
      _ = _ := by ring
  apply (mul_le_mul_iff_right₀ (Nat.cast_pos.mpr hR : (0:ℝ)<R)).mp
  linarith only [hs,htotal]

/-- At least half the complete Euler product already occurs on squarefree
products at most Y as soon as R^(4C) ≤ Y and all local weights are at most C. No asymptotic prime distribution or sieve theorem enters this bound. -/
theorem truncated_sieve_mass_cap {C : ℕ} (hC : 0<C) {Q : Finset ℕ} {R Y : ℕ} (ω : ℕ → ℕ)
    (hR : 1<R) (hY : R^(4*C) ≤ Y)
    (hp : ∀ q∈Q, q.Prime ∧ q≤R ∧ ω q<q ∧ ω q≤C) :
    (∏ q ∈ Q, (q:ℝ)/((q-ω q:ℕ):ℝ)) ≤
    2*(∑ T ∈ Q.powerset.filter (fun T => (∏ q ∈ T, q) ≤ Y),
      ∏ q ∈ T, (ω q:ℝ)/((q-ω q:ℕ):ℝ)) := by
  classical
  let g (q : ℕ) : ℝ := (ω q:ℝ)/((q-ω q:ℕ):ℝ)
  have hg (q : ℕ) : 0≤g q := by dsimp [g]; positivity
  have hcoef (q) (hq : q∈Q) : 1+g q = (q:ℝ)/((q-ω q:ℕ):ℝ) := by
    obtain ⟨_,_,hs,_⟩ := hp q hq
    have hd : (0:ℝ)<((q-ω q:ℕ):ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hs)
    dsimp [g]
    field_simp
    rw [Nat.cast_sub hs.le]
    ring
  have hcancel (q) (hq : q∈Q) : g q/(1+g q)=(ω q:ℝ)/q := by
    obtain ⟨pr,_,hs,_⟩ := hp q hq
    rw [hcoef q hq]
    have hd : (0:ℝ)<((q-ω q:ℕ):ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hs)
    dsimp [g]
    field_simp
  have hr : (1:ℝ)<R := by exact_mod_cast hR
  have hstrong : 1<Y := lt_of_lt_of_le (one_lt_pow₀ hR (by positivity : 4*C≠0)) hY
  have hy : (1:ℝ)<Y := by exact_mod_cast hstrong
  have hmean :
      2*(∑ q ∈ Q, g q/(1+g q)*Real.log q) ≤ Real.log Y := by
    have hs : (∑ q ∈ Q, g q/(1+g q)*Real.log q) ≤ (C:ℝ)*(∑ q ∈ Q, Real.log q/q) := by
      rw [mul_sum]
      apply sum_le_sum
      intro q hq
      rw [hcancel _ hq]
      have hl : (ω q:ℝ)≤C := by exact_mod_cast (hp q hq).2.2.2
      calc (ω q:ℝ)/q*Real.log q = (ω q:ℝ)*(Real.log q/q) := by ring
           _ ≤ _ := mul_le_mul_of_nonneg_right hl (by positivity [Real.log_natCast_nonneg q])
    have hcheb := prime_log_over_prime (Q:=Q) (by omega : 0<R) (fun q hq => ⟨(hp q hq).1,(hp q hq).2.1⟩)
    have hl : 4*(C:ℝ)*Real.log R ≤ Real.log Y := by
      rw [show 4*(C:ℝ)*Real.log R = Real.log ((R:ℝ)^(4*C)) by simp only [Real.log_pow,Nat.cast_mul,Nat.cast_ofNat]]
      apply Real.log_le_log (by positivity)
      exact_mod_cast hY
    have hweighted := mul_le_mul_of_nonneg_left hcheb (by positivity : 0≤(C:ℝ))
    nlinarith only [hweighted,hs,hl]
  have H := half_euler_mass_below Q g (fun q : ℕ => Real.log q) hg
    Real.log_natCast_nonneg (Real.log_pos hy) hmean
  have hset : Q.powerset.filter (fun T : Finset ℕ => ∑ q ∈ T, Real.log q ≤ Real.log Y) =
      Q.powerset.filter (fun T => ∏ q ∈ T, q ≤ Y) := by
    ext T
    simp only [mem_filter,mem_powerset]
    apply and_congr_right
    intro hT
    have hpos : 0<∏ q ∈ T, q := prod_pos fun q hq => (hp q (hT hq)).1.pos
    rw [← Real.log_prod (fun q hq => Nat.cast_ne_zero.mpr (hp q (hT hq)).1.ne_zero),
      ← Nat.cast_prod,Real.log_le_log_iff (Nat.cast_pos.mpr hpos) (by linarith : (0:ℝ)<Y)]
    exact_mod_cast Iff.rfl
  rw [hset,prod_congr rfl hcoef] at H
  exact H

/-- At least half the complete Euler product already occurs on squarefree
products at most Y as soon as R^20 ≤ Y. Local weights may range from zero to
five. No asymptotic prime distribution or sieve theorem enters this bound. -/
theorem truncated_sieve_mass {Q : Finset ℕ} {R Y : ℕ} (ω : ℕ → ℕ)
    (hR : 1<R) (hY : R^20 ≤ Y)
    (hp : ∀ q∈Q, q.Prime ∧ q≤R ∧ ω q<q ∧ ω q≤5) :
    (∏ q ∈ Q, (q:ℝ)/((q-ω q:ℕ):ℝ)) ≤
    2*(∑ T ∈ Q.powerset.filter (fun T => (∏ q ∈ T, q) ≤ Y),
      ∏ q ∈ T, (ω q:ℝ)/((q-ω q:ℕ):ℝ)) :=
  truncated_sieve_mass_cap (C:=5) (by decide) ω hR hY hp

#print axioms truncated_sieve_mass_cap
#print axioms prime_log_over_prime
#print axioms truncated_sieve_mass

end Erdos242Egyptian
