module

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Tactic.NormNum.Prime

public section

namespace Erdos985PrimitiveRoots

set_option maxRecDepth 4096

/-- Modular powering by repeated squaring on a bounded number of binary digits. -/
def powRem (m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1 % m
  | d + 1, a, n =>
    if n = 0 then 1 % m else
      let h := powRem m d a (n / 2)
      let z := (h*h) % m
      if n % 2 = 0 then z else (z * (a % m)) % m

theorem powRem_correct (m d a n : ℕ) (fit : n < 2^d) :
    powRem m d a n = a^n % m := by
  induction d generalizing n with
  | zero =>
    have : n = 0 := by simpa using fit
    subst n
    simp [powRem]
  | succ d ih =>
    by_cases hz : n = 0
    · subst n
      simp [powRem]
    have half : n / 2 < 2^d := by rw [pow_succ] at fit; omega
    simp only [powRem, if_neg hz, ih _ half, ← Nat.mul_mod, ← pow_add]
    split
    · rename_i even
      have h : n/2 + n/2 = n := by omega
      simp [h]
    · rename_i odd
      rw [← pow_succ]
      have h : n/2 + n/2 + 1 = n := by omega
      simp [h]

/-- This prime belongs to the registered class and rules out any smaller uniform constant. -/
theorem record_prime_and_support :
    Nat.Prime 73189117 ∧
      (73189116 : ℕ).primeFactors = {2, 3, 7, 11, 13, 677} := by
  exact ⟨by norm_num1, by decide +kernel⟩

private def factors : List ℕ := [2, 3, 7, 11, 13, 677]

private theorem factor_test (q s : ℕ) :
    powRem 73189117 27 q (73189116 / s) = q^(73189116 / s) % 73189117 :=
  powRem_correct _ _ _ _ ((Nat.div_le_self _ _).trans_lt (by decide))

/-- The least prime primitive-root witness at the record input is exactly 223. -/
theorem record_root :
    (223 : ℕ).Prime ∧
      (∀ s ∈ (73189116 : ℕ).primeFactors, 223^(73189116 / s) % 73189117 ≠ 1) ∧
      ∀ q : ℕ, q.Prime → q < 223 →
        ∃ s ∈ (73189116 : ℕ).primeFactors, q^(73189116 / s) % 73189117 = 1 := by
  have eqf : factors.toFinset = (73189116 : ℕ).primeFactors := by
    rw [record_prime_and_support.2]
    decide
  have pass : ∀ s ∈ factors, powRem 73189117 27 223 (73189116 / s) ≠ 1 := by decide +kernel
  have fail : ∀ q : Fin 223, q.val.Prime →
      factors.any (fun s => powRem 73189117 27 q.val (73189116 / s) == 1) = true := by
    decide +kernel
  refine ⟨by decide, ?_, ?_⟩
  · intro s hs
    rw [← eqf, List.mem_toFinset] at hs
    rw [← factor_test]
    exact pass s hs
  · intro q hq hsmall
    obtain ⟨s, hs, h⟩ := List.any_eq_true.mp (fail ⟨q, hsmall⟩ hq)
    refine ⟨s, eqf ▸ List.mem_toFinset.mpr hs, ?_⟩
    simpa [factor_test] using h

end Erdos985PrimitiveRoots
