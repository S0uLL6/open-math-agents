module

public import LogarithmicSieve
public import Mathlib.NumberTheory.Chebyshev

@[expose] public section
open Filter Finset ArithmeticFunction
open scoped ArithmeticFunction.Omega

namespace Erdos470PrimePairs.Sieve

private theorem chebyshev_integer_budget :
    ∃ N : ℕ, ∀ n m : ℕ, N≤n → 2^m≤n → m*n.primeCounting≤4*n := by
  have l2 : (1:ℝ)/2 ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (show (0:ℝ)<2 by norm_num)
    norm_num at h ⊢
    exact h
  have coeff : Real.log 4+1≤4*Real.log 2 := by
    rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]
    push_cast
    linarith
  have cast : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  obtain ⟨N,upper⟩ := eventually_atTop.mp (cast.eventually
    (Chebyshev.eventually_primeCounting_le (ε:=1) (by norm_num)))
  refine ⟨max N 2,?_⟩
  intro n m beyond powers
  have big := (le_max_right N 2).trans beyond
  have hn : (1:ℝ)<n := by exact_mod_cast (show 1<n by omega)
  have lp := Real.log_pos hn
  have cheb : (n.primeCounting:ℝ)≤(Real.log 4+1)*n/Real.log n := by
    simpa using upper n ((le_max_left N 2).trans beyond)
  have lg : (m:ℝ)*Real.log 2 ≤ Real.log n := by
    have realPow : (2:ℝ)^m≤n := by exact_mod_cast powers
    simpa only [Real.log_pow] using Real.log_le_log (by positivity) realPow
  have numer : (m:ℝ)*(Real.log 4+1)≤4*Real.log n := calc
    _ ≤ m*(4*Real.log 2) := mul_le_mul_of_nonneg_left coeff (by positivity)
    _ = 4*(m*Real.log 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left lg (by positivity)
  have result : (m:ℝ)*n.primeCounting≤(4:ℝ)*n := calc
    _ ≤ m*((Real.log 4+1)*n/Real.log n) := mul_le_mul_of_nonneg_left cheb (by positivity)
    _ = (m*(Real.log 4+1)*n)/Real.log n := by ring
    _ ≤ _ := by
      apply (div_le_iff₀ lp).mpr
      calc
        _ ≤ (4*Real.log n)*n := mul_le_mul_of_nonneg_right numer (by positivity)
        _ = _ := by ring
  exact_mod_cast result

private theorem eventually_prime_budget :
    ∃ T : ℕ, ∀ t : ℕ, T≤t →
      let b := Nat.log 8 t-2
      let B := b*Nat.log 2 b/4
      8^5≤t ∧ 3≤B ∧ B.primeCounting≤b := by
  obtain ⟨N,upper⟩ := chebyshev_integer_budget
  refine ⟨8^(max N 16+2),?_⟩
  intro t ht
  let b := Nat.log 8 t-2
  let m := Nat.log 2 b
  let B := b*m/4
  have loglo : max N 16+2≤Nat.log 8 t := Nat.le_log_of_pow_le (by decide) ht
  have blo : max N 16≤b := by dsimp [b]; omega
  have b16 := (le_max_right N 16).trans blo
  have m4 : 4≤m := Nat.le_log_of_pow_le (by decide) b16
  have bB : b≤B := by
    apply (Nat.le_div_iff_mul_le (by decide : 0<4)).mpr
    exact Nat.mul_le_mul_left b m4
  have BN := ((le_max_left N 16).trans blo).trans bB
  have pow : 2^m≤B := (Nat.pow_log_le_self 2 (by omega : b≠0)).trans bB
  have cap := upper B m BN pow
  have productCap : 4*B≤b*m := by
    have h := Nat.div_mul_le_self (b*m) 4
    simpa only [B,mul_comm] using h
  have count : B.primeCounting≤b :=
    Nat.le_of_mul_le_mul_left ((cap.trans productCap).trans_eq (mul_comm b m))
      (by omega : 0<m)
  have tmin : 8^5≤t := (Nat.pow_le_pow_right (by decide : 0<8) (by omega : 5≤max N 16+2)).trans ht
  change 8^5≤t ∧ 3≤B ∧ B.primeCounting≤b
  exact ⟨tmin,(show 3≤16 by decide).trans (b16.trans bB),count⟩

/-- Every sufficiently large registered center has an admissible pair
whose least prime factors exceed a cutoff of order log t times log log t. -/
theorem log_log_rough_pair :
    ∃ T : ℕ, ∀ t : ℕ, T≤t → Odd t →
      let b := Nat.log 8 t-2
      let B := b*Nat.log 2 b/4
      let s := 2*t^2-1
      let F := t^2*(t^2-1)
      ∃ a, 0<a ∧ 2*a<s ∧ 2*(F%a)<a ∧
        (∀ q, q.Prime → q∣(s+2*a)*(s+2*(F/a)) → B<q) ∧
        Ω ((s+2*a)*(s+2*(F/a)))≤Nat.log (B+1) (21*t^4) := by
  obtain ⟨T,h⟩ := eventually_prime_budget
  exact ⟨T,fun t ht ho => prime_budget_rough_pair ho (h t ht).1 (h t ht).2.1 (h t ht).2.2⟩

/-- At least a constant times t/log t offsets survive at the higher roughness
cutoff, uniformly for every sufficiently large center. -/
theorem log_log_rough_offset_count :
    ∃ T : ℕ, ∀ t : ℕ, T≤t →
      let b := Nat.log 8 t-2
      let B := b*Nat.log 2 b/4
      let P := (Icc 1 B).filter (fun p : ℕ => p.Prime ∧ p≠2)
      (t:ℚ)/(4*(2*(b:ℚ)+1)) ≤ (fourthOffsets t (t/5-1) P).card := by
  obtain ⟨T,h⟩ := eventually_prime_budget
  exact ⟨T,fun t ht => prime_budget_rough_offset_count (h t ht).1 (h t ht).2.1 (h t ht).2.2⟩

#print axioms log_log_rough_offset_count
#print axioms log_log_rough_pair

end Erdos470PrimePairs.Sieve
