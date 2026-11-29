module

public import RoughMultiplier
public import Mathlib.Algebra.Polynomial.Eval.Degree

public section

namespace Erdos396.LocalCarries

open Finset Polynomial

/-- If the sum of the coefficients is less than p/2, evaluation at p and
doubling have no carry across any positive power of p. -/
theorem polynomial_remainder_small {p : ℕ} (hp : p.Prime) (f : Polynomial ℕ)
    (light : 2*f.eval 1<p) (j : ℕ) : 2*(f.eval p % p^(j+1))<p^(j+1) := by
  classical
  let S := Finset.range (f.natDegree+1)
  let I := S.filter (·≤j)
  let J := S.filter (fun i => ¬i≤j)
  let a := ∑ i∈I, f.coeff i*p^i
  let b := ∑ i∈J, f.coeff i*p^i
  have sum1 : ∑ i∈S, f.coeff i = f.eval 1 := by
    rw [eval_eq_sum_range]; simp [S]
  have split : a+b=f.eval p := by
    rw [eval_eq_sum_range]
    exact Finset.sum_filter_add_sum_filter_not ..
  have high : p^(j+1)∣b := by
    apply Finset.dvd_sum
    intro i hi
    have beyond : j < i := Nat.lt_of_not_ge (Finset.mem_filter.mp hi).2
    exact (pow_dvd_pow p beyond).trans
      (dvd_mul_left (p^i) (f.coeff i))
  have small : a≤f.eval 1*p^j := calc
    a ≤ ∑ i∈I, f.coeff i*p^j := Finset.sum_le_sum (fun i hi =>
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp.pos (Finset.mem_filter.mp hi).2))
    _ = (∑ i∈I, f.coeff i)*p^j := (Finset.sum_mul ..).symm
    _ ≤ (∑ i∈S, f.coeff i)*p^j := Nat.mul_le_mul_right _ (Finset.sum_le_sum_of_subset
      (Finset.filter_subset _ _))
    _ = f.eval 1*p^j := by rw [sum1]
  have twice : 2*a<p^(j+1) := calc
    2*a ≤ 2*(f.eval 1*p^j) := Nat.mul_le_mul_left _ small
    _ = (2*f.eval 1)*p^j := (Nat.mul_assoc ..).symm
    _ < p*p^j := Nat.mul_lt_mul_of_pos_right light (pow_pos hp.pos _)
    _ = p^(j+1) := by rw [pow_succ,Nat.mul_comm]
  have amod := Nat.mod_eq_of_lt (by omega : a<p^(j+1))
  rw [←split,Nat.add_mod,Nat.mod_eq_zero_of_dvd high,Nat.add_zero,amod,amod]
  exact twice

/-- A prime dividing f(p) cannot divide its central binomial when f has
nonnegative coefficients of sufficiently small total weight. -/
theorem polynomial_no_carry {p : ℕ} (hp : p.Prime) (f : Polynomial ℕ)
    (light : 2*f.eval 1<p) : ¬p∣(f.eval p).centralBinom := by
  let n := f.eval p
  have non : n.centralBinom.factorization p = 0 := by
    let b := Nat.log p (n+n)+1
    have upper : Nat.log p (n+n)<b := by dsimp [b]; omega
    rw [Nat.centralBinom,two_mul,Nat.factorization_choose' hp upper,Finset.card_eq_zero]
    apply Finset.filter_eq_empty_iff.mpr
    intro i hi
    have ip := (Finset.mem_Ico.mp hi).1
    obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i≠0)
    obtain rfl := hj
    have small := polynomial_remainder_small hp f light j
    change ¬p^(j+1)≤f.eval p%p^(j+1)+f.eval p%p^(j+1)
    omega
  intro hd
  have hv := (hp.dvd_iff_one_le_factorization (Nat.centralBinom_ne_zero n)).mp hd
  omega

end Erdos396.LocalCarries
