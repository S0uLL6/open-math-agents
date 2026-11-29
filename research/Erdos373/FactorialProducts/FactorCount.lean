module

public import Mathlib.Data.Nat.Factorial.BigOperators
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

public section

/-! Height bounds in terms of the number of prime factors on either side of a consecutive pair. -/

namespace Erdos373FactorCount

open Finset

/-- Pair the factors in forward and reverse order. Every pair contributes at least p. -/
theorem pow_self_le_factorial_sq (p : ℕ) : p^p ≤ p.factorial^2 := by
  calc p^p = ∏ _i ∈ range p, p := by simp
       _ ≤ ∏ i ∈ range p, (i+1)*(p-i) := by
         apply Finset.prod_le_prod' (fun i hi => ?_)
         have hi' : i < p := Finset.mem_range.mp hi
         obtain ⟨j, hj⟩ : ∃ j, p-i = j+1 := ⟨p-i-1, by omega⟩
         have hsum : p = i + j + 1 := by omega
         rw [hj, hsum]
         nlinarith [Nat.zero_le (i*j)]
       _ = p.factorial^2 := by
         rw [Finset.prod_mul_distrib, Finset.prod_range_add_one_eq_factorial,
           ← Nat.descFactorial_eq_prod_range, Nat.descFactorial_self, pow_two]

private theorem prod_le_power {p : ℕ} (l : List ℕ) (h : ∀ a ∈ l, a ≤ p) :
    l.prod ≤ p^l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simpa [pow_succ, Nat.mul_comm] using
      (Nat.mul_le_mul (h a List.mem_cons_self) (ih (fun b hb => h b (List.mem_cons_of_mem _ hb))))

private theorem member_bound {n m : ℕ} (hside : m = n ∨ m = n-1) :
    n*(n-1) ≤ m*(m+1) := by
  rcases hside with rfl | rfl
  · exact Nat.mul_le_mul_left _ (by omega)
  · rw [Nat.mul_comm (n-1) (n-1+1)]
    exact Nat.mul_le_mul_right _ (by omega)

/-- A factor count bounded by d forces a largest prime p satisfying p ≤ 4d
and the stronger exact factorial inequality. -/
theorem largest_prime_of_factor_count {n m d : ℕ} (hm : 1 < m)
    (hside : m = n ∨ m = n-1)
    (hfac : ∀ q : ℕ, q.Prime → q ∣ n*(n-1) → q.factorial ∣ n*(n-1))
    (hcnt : ArithmeticFunction.cardFactors m ≤ d) :
    ∃ p : ℕ, p.Prime ∧ p ∈ m.primeFactors ∧
      (∀ q ∈ m.primeFactorsList, q ≤ p) ∧ m ≤ p^d ∧
      p.factorial ≤ p^d*(p^d+1) ∧ p ≤ 4*d := by
  let p := m.primeFactors.max' (Nat.nonempty_primeFactors.mpr hm)
  have hmem : p ∈ m.primeFactors := Finset.max'_mem _ _
  have hp := Nat.prime_of_mem_primeFactors hmem
  have hbd (q : ℕ) (hq : q ∈ m.primeFactorsList) : q ≤ p :=
    Finset.le_max' _ _ (Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr hq)
  have hpdiv : p ∣ n*(n-1) := by
    have hd := Nat.dvd_of_mem_primeFactors hmem
    rcases hside with rfl | rfl
    · exact dvd_mul_of_dvd_left hd _
    · exact dvd_mul_of_dvd_right hd _
  have hn : 1 < n := by rcases hside with h | h <;> omega
  have hMpos : 0 < n*(n-1) := Nat.mul_pos (by omega) (by omega)
  have hab := (Nat.le_of_dvd hMpos (hfac p hp hpdiv)).trans (member_bound hside)
  have hc : m.primeFactorsList.length ≤ d := hcnt
  have hmprod := prod_le_power m.primeFactorsList hbd
  rw [Nat.prod_primeFactorsList (by omega : m ≠ 0)] at hmprod
  have hmp : m ≤ p^d := hmprod.trans (Nat.pow_le_pow_right hp.pos hc)
  have hF := hab.trans (Nat.mul_le_mul hmp (Nat.succ_le_succ hmp))
  refine ⟨p, hp, hmem, hbd, hmp, hF, ?_⟩
  have hdpos : 0 < d := by
    have hr := (List.length_pos_iff.mpr (Nat.primeFactorsList_ne_nil m |>.mpr hm))
    omega
  by_contra! hlarge
  have hbase : 4 ≤ p := by omega
  have hpos : 1 < p^d := Nat.one_lt_pow (by omega) hp.one_lt
  have hminor : p.factorial < 2*(p^d)^2 := hF.trans_lt (by nlinarith)
  have hmajor : 4*p^(4*d) ≤ p^p := calc
    4*p^(4*d) ≤ p*p^(4*d) := Nat.mul_le_mul_right _ hbase
    _ = p^(4*d+1) := by rw [pow_succ, Nat.mul_comm]
    _ ≤ p^p := Nat.pow_le_pow_right hp.pos hlarge
  have hminor' : p.factorial^2 < 4*p^(4*d) := by
    have hs := Nat.pow_lt_pow_left hminor (by decide : (2:ℕ) ≠ 0)
    calc p.factorial^2 < (2*(p^d)^2)^2 := hs
         _ = 4*p^(4*d) := by rw [Nat.mul_comm 4 d, pow_mul]; ring
  exact (Nat.not_lt_of_ge (hmajor.trans (pow_self_le_factorial_sq p))) hminor'

/-- Uniform explicit height bound for every finite bound on factor multiplicity. -/
theorem height_of_factor_count {n m d : ℕ} (hm : 1 < m) (hside : m = n ∨ m = n-1)
    (hfac : ∀ q : ℕ, q.Prime → q ∣ n*(n-1) → q.factorial ∣ n*(n-1))
    (hcnt : ArithmeticFunction.cardFactors m ≤ d) : n ≤ (4*d)^d+1 := by
  obtain ⟨p, _, _, _, hmp, _, hp⟩ := largest_prime_of_factor_count hm hside hfac hcnt
  have hb := hmp.trans (Nat.pow_le_pow_left hp d)
  rcases hside with h | h <;> omega

/-- Sharpen the five-factor bound before using the registered power of two. -/
theorem five_factors_height {n m : ℕ} (hm : 1 < m) (hside : m = n ∨ m = n-1)
    (hfac : ∀ q : ℕ, q.Prime → q ∣ n*(n-1) → q.factorial ∣ n*(n-1))
    (hcnt : ArithmeticFunction.cardFactors m ≤ 5) : n ≤ 371294 := by
  obtain ⟨p, hp, _, _, hmp, hf, hb⟩ := largest_prime_of_factor_count hm hside hfac hcnt
  have finite : ∀ j : Fin 21, j.val.Prime → j.val.factorial ≤ j.val^5*(j.val^5+1) →
      j.val ≤ 13 := by decide +kernel
  have h13 : p ≤ 13 := finite ⟨p, by omega⟩ hp hf
  have hmb := hmp.trans (Nat.pow_le_pow_left h13 5)
  rcases hside with h | h <;> omega


/-- Both factor counts diverge along every unbounded family satisfying the prime-factorial
condition. This is the explicit bound witnessing that assertion. -/
theorem eventually_both_factor_counts {n d : ℕ} (hn : 2 < n) (hlarge : (4*d)^d+1 < n)
    (hfac : ∀ q : ℕ, q.Prime → q ∣ n*(n-1) → q.factorial ∣ n*(n-1)) :
    d < ArithmeticFunction.cardFactors n ∧ d < ArithmeticFunction.cardFactors (n-1) := by
  constructor <;> by_contra! h
  · exact (Nat.not_le_of_gt hlarge) (height_of_factor_count (by omega) (Or.inl rfl) hfac h)
  · exact (Nat.not_le_of_gt hlarge) (height_of_factor_count (by omega) (Or.inr rfl) hfac h)

/-- The prime-factorial condition alone already forces six factors on each side above 371294. -/
theorem six_each {n : ℕ} (hn : 371294 < n)
    (hfac : ∀ q : ℕ, q.Prime → q ∣ n*(n-1) → q.factorial ∣ n*(n-1)) :
    6 ≤ ArithmeticFunction.cardFactors n ∧ 6 ≤ ArithmeticFunction.cardFactors (n-1) := by
  constructor <;> by_contra! h
  · exact (Nat.not_le_of_gt hn) (five_factors_height (by omega) (Or.inl rfl) hfac (by omega))
  · exact (Nat.not_le_of_gt hn) (five_factors_height (by omega) (Or.inr rfl) hfac (by omega))

end Erdos373FactorCount
