module

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Factorization.Induction
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Algebra.Ring.GeomSum

public section
namespace Erdos1052SeedBudget
open Finset

/-- Count, with multiplicity, prime factors that are 3 modulo 4. -/
noncomputable def seedWeight (n : ℕ) : ℕ :=
  n.factorization.sum (fun p e => if p % 4 = 3 then e else 0)

theorem weight_mul {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    seedWeight (m*n) = seedWeight m + seedWeight n := by
  unfold seedWeight
  rw [Nat.factorization_mul hm hn]
  apply Finsupp.sum_add_index'
  · intro; simp
  · intro p b c; split <;> simp

theorem weight_prime {p : ℕ} (hp : p.Prime) : seedWeight p = if p % 4 = 3 then 1 else 0 := by
  unfold seedWeight
  rw [hp.factorization, Finsupp.sum_single_index]
  simp

theorem positive_weight {n : ℕ} (hn : n % 4 = 3) : 1 ≤ seedWeight n := by
  induction n using induction_on_primes with
  | zero => omega
  | one => omega
  | prime_mul p n hp ih =>
    have hn0 : n ≠ 0 := by rintro rfl; simp at hn
    rw [weight_mul hp.ne_zero hn0, weight_prime hp]
    by_cases h : p % 4 = 3
    · simp [h]
    · have hpodd : p % 2 = 1 := by
        have := hp.eq_two_or_odd
        rcases this with rfl | hodd
        · omega
        · exact hodd
      have hp1 : p % 4 = 1 := by omega
      rw [Nat.mul_mod, hp1] at hn
      have hn3 : n % 4 = 3 := by simpa using hn
      simpa [h] using ih hn3

theorem weight_list {L : List ℕ} (hL : ∀ n ∈ L, n % 4 = 3) : L.length ≤ seedWeight L.prod := by
  induction L with
  | nil => simp
  | cons x l ih =>
    have hx := hL x (by simp)
    have hl (v : ℕ) (hv : v ∈ l) := hL v (by simp [hv])
    have prod_nz : l.prod ≠ 0 := by
      intro hz
      have := hl 0 (List.prod_eq_zero_iff.mp hz)
      omega
    simp only [List.prod_cons, List.length_cons, weight_mul (by omega : x ≠ 0) prod_nz]
    have := positive_weight hx
    have := ih hl
    omega

theorem weight_dvd {x y : ℕ} (hy : y ≠ 0) (hd : x ∣ y) : seedWeight x ≤ seedWeight y := by
  obtain ⟨k, rfl⟩ := hd
  have h1 : x ≠ 0 := left_ne_zero_of_mul hy
  have h2 : k ≠ 0 := right_ne_zero_of_mul hy
  rw [weight_mul h1 h2]
  omega

theorem weight_sum (s : ℕ) :
    seedWeight s = ∑ p ∈ s.primeFactors.filter (fun p => p%4=3), s.factorization p := by
  rw [Finset.sum_filter]
  simp [seedWeight, Finsupp.sum, Nat.support_factorization]

end Erdos1052SeedBudget
