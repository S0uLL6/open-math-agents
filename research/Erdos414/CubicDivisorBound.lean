module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

public section

open Finset

namespace Erdos414.OrbitWidth

private def primeWeight (p : ℕ) :=
  (if p=2 then 8 else 1) * (if p=3 then 3 else 1) *
    (if p=5 then 2 else 1) * (if p=7 then 2 else 1)

private theorem weight_pos (p : ℕ) : 0 < primeWeight p := by
  unfold primeWeight
  split <;> split <;> split <;> split <;> decide

private theorem prime_power_bound {p : ℕ} (hp : p.Prime) (e : ℕ) :
    (e+1)^3 ≤ primeWeight p * p^e := by
  by_cases big : 8 ≤ p
  · induction e with
    | zero => simpa using (Nat.succ_le_of_lt (weight_pos p))
    | succ e ih =>
      have dbl : e+2 ≤ 2*(e+1) := by omega
      calc
        (e+1+1)^3 ≤ (2*(e+1))^3 := Nat.pow_le_pow_left dbl 3
        _ = 8*((e+1)^3) := by ring
        _ ≤ p*(primeWeight p*p^e) := Nat.mul_le_mul big ih
        _ = _ := by rw [pow_succ]; ring
  · have finite (i : ℕ) (hi : i≤3) : (i+1)^3 ≤ primeWeight p * p^i := by
      have mp := hp.two_le
      interval_cases p <;> interval_cases i <;> first | decide | revert hp; decide
    induction e with
    | zero => exact finite 0 (by decide)
    | succ e ih =>
      by_cases small : e<3
      · exact finite (e+1) (by omega)
      · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show 3 ≤ e by omega)
        have dbl : (e+1+1)^3 ≤ 2*(e+1)^3 := by
          rw [hd]
          nlinarith [Nat.zero_le (d^3), Nat.zero_le (d^2)]
        calc
          _ ≤ 2*(e+1)^3 := dbl
          _ ≤ p*(primeWeight p*p^e) := Nat.mul_le_mul hp.two_le ih
          _ = _ := by rw [pow_succ]; ring

private theorem total_weights (S : Finset ℕ) : ∏ p ∈ S, primeWeight p ≤ 96 := by
  simp only [primeWeight, prod_mul_distrib, prod_ite_eq']
  split <;> split <;> split <;> split <;> decide

/-- A uniform cubic bound gives a short finite window even at very large levels. -/
theorem divisor_cube_bound (n : ℕ) : n.divisors.card^3 ≤ 96*n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [Nat.card_divisors hn, ← prod_pow]
  calc
    _ ≤ ∏ p ∈ n.primeFactors, primeWeight p * p^(n.factorization p) :=
      prod_le_prod' (fun p hp => prime_power_bound (Nat.prime_of_mem_primeFactors hp) _)
    _ = (∏ p ∈ n.primeFactors, primeWeight p) * n := by
      rw [prod_mul_distrib]
      exact congrArg _ (Nat.prod_primeFactors_pow_factorization hn).symm
    _ ≤ _ := Nat.mul_le_mul_right _ (total_weights _)

#print axioms divisor_cube_bound

end Erdos414.OrbitWidth
