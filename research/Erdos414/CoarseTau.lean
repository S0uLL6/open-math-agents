module

public import CubicDivisorBound
public import Mathlib.Data.Nat.Log

@[expose] public section

open Finset

namespace Erdos414.OrbitWidth.Coarse

def smallPrimes : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43]

def peel (p : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, n => (0,n)
  | k+1, n =>
    if n%p = 0 then
      let (e,r) := peel p k (n/p)
      (e+1,r)
    else (0,n)

private theorem peel_product (p n k : ℕ) :
    p^(peel p k n).1 * (peel p k n).2 = n := by
  induction k generalizing n with
  | zero => simp [peel]
  | succ k ih =>
    simp only [peel]
    split
    · rename_i h
      have hprev := ih (n/p)
      rw [pow_succ, Nat.mul_comm (p ^ _) p, Nat.mul_assoc, hprev]
      exact Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h)
    · simp

def splitSmall : List ℕ → ℕ → ℕ × ℕ
  | [], n => (1,n)
  | p::rest, n =>
    let (e,r) := peel p 42 n
    if r%p = 0 then splitSmall rest n else
      let (c,b) := splitSmall rest r
      ((e+1)*c,b)

private theorem split_product {ps : List ℕ} (primes : ∀ p ∈ ps, p.Prime)
    (n : ℕ) (hn : 0<n) :
    0<(splitSmall ps n).2 ∧ n.divisors.card = (splitSmall ps n).1 * (splitSmall ps n).2.divisors.card := by
  induction ps generalizing n with
  | nil => simp [splitSmall, hn]
  | cons p rest ih =>
    have hp := primes p (by simp)
    have hr (q : ℕ) (hq : q ∈ rest) := primes q (by simp [hq])
    have pe := peel_product p n 42
    have rpos : 0<(peel p 42 n).2 := Nat.pos_of_ne_zero fun h => by rw [h, Nat.mul_zero] at pe; omega
    simp only [splitSmall]
    split
    · exact ih hr n hn
    · rename_i h
      have cop : (p^(peel p 42 n).1).Coprime (peel p 42 n).2 :=
        (hp.coprime_iff_not_dvd.mpr (fun z => h (Nat.mod_eq_zero_of_dvd z))).pow_left _
      have c := cop.card_divisors_mul
      rw [pe, Nat.divisors_prime_pow hp] at c
      simp only [card_map, card_range] at c
      have hrest := ih hr (peel p 42 n).2 rpos
      exact ⟨hrest.1, c.trans (by rw [hrest.2, Nat.mul_assoc])⟩

private theorem no_small_bound {n : ℕ} (hn : 0<n)
    (large : ∀ p ∈ n.primeFactors, 47 ≤ p) :
    n.divisors.card ≤ 2 ^ (Nat.log 47 n) := by
  let mass := ∑ p ∈ n.primeFactors, n.factorization p
  have hprod : 47^mass ≤ n := by
    rw [Nat.prod_primeFactors_pow_factorization hn.ne']
    change 47 ^ (∑ p ∈ n.primeFactors, n.factorization p) ≤ _
    rw [← prod_pow_eq_pow_sum]
    exact prod_le_prod' (fun p hp => Nat.pow_le_pow_left (large p hp) _)
  rw [Nat.card_divisors hn.ne']
  calc
    _ ≤ ∏ p ∈ n.primeFactors, 2^(n.factorization p) :=
      prod_le_prod' (fun p _ => Nat.lt_two_pow_self)
    _ = 2^mass := prod_pow_eq_pow_sum ..
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.le_log_of_pow_le (by decide) hprod)

def roughTau (n : ℕ) : ℕ :=
  let (c,r) := splitSmall smallPrimes n
  if smallPrimes.all (fun p => r%p != 0) then c * 2^(Nat.log 47 r) else n

theorem card_le_roughTau (n : ℕ) (hn : 0<n) : n.divisors.card ≤ roughTau n := by
  have hp : ∀ p ∈ smallPrimes, p.Prime := by decide
  have h := split_product hp n hn
  simp only [roughTau]
  split
  · rename_i free
    rw [h.2]
    apply Nat.mul_le_mul_left
    apply no_small_bound h.1
    intro p hpm
    by_contra! low
    have prime := Nat.prime_of_mem_primeFactors hpm
    have listed : p∈smallPrimes := by
      interval_cases p <;> first | decide | revert prime; decide
    have hn0 := List.all_eq_true.mp free p listed
    have dz := Nat.mod_eq_zero_of_dvd (Nat.dvd_of_mem_primeFactors hpm)
    simp [dz] at hn0
  · exact Nat.card_divisors_le_self _

#print axioms card_le_roughTau

end Erdos414.OrbitWidth.Coarse
