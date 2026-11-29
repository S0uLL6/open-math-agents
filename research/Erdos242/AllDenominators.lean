module
public import AllPrimes
public import AncestorPower
public import Mathlib.Data.Nat.Factorization.Divisors
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Choose
public section

namespace Erdos242Egyptian
open Filter
open scoped BigOperators

/-- Lifting from sufficiently large primes to all sufficiently large naturals:
any remaining counterexample is a product of bounded powers of finitely many
small primes. The two ancestor lemmas are replayed from their merged source. -/
theorem eventual_primes_iff_all_denominators :
    (∀ᶠ p : ℕ in atTop, p.Prime → ∃ x y z, Represents p x y z) ↔
    (∀ᶠ n : ℕ in atTop, ∃ x y z, Represents n x y z) := by
  classical
  constructor
  · intro good
    obtain ⟨B,largePrime⟩ := eventually_atTop.mp good
    have powers (p : ℕ) : ∃ k : ℕ, p.Prime → ∃ x y z, Represents (p^k) x y z := by
      by_cases hp : p.Prime
      · obtain ⟨k,rep⟩ := ancestor_prime_power p hp
        exact ⟨k,fun _ => rep⟩
      · exact ⟨0,fun h => (hp h).elim⟩
    choose k powers using powers
    let S := (Finset.range B).filter Nat.Prime
    let C := ∏ p ∈ S, p^(k p)
    apply eventually_atTop.mpr
    refine ⟨C+1,?_⟩
    intro n hn
    have npos : 0<n := by omega
    by_contra bad
    have support : n.primeFactors ⊆ S := by
      intro p h
      obtain ⟨pp,hd,_⟩ := Nat.mem_primeFactors.mp h
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_range.mpr ?_,pp⟩
      by_contra! big
      exact bad (ancestor_scale_five npos hd (largePrime p big pp))
    have bound : n≤C := calc
      n = ∏ p ∈ n.primeFactors, p^(n.factorization p) :=
        Nat.prod_primeFactors_pow_factorization npos.ne'
      _ ≤ ∏ p ∈ n.primeFactors, p^(k p) := by
        apply Finset.prod_le_prod'
        intro p h
        have pp := (Nat.mem_primeFactors.mp h).1
        apply Nat.pow_le_pow_right pp.pos
        by_contra! gt
        have hd := (pp.pow_dvd_iff_le_factorization npos.ne').mpr (Nat.le_of_lt gt)
        exact bad (ancestor_scale_five npos hd (powers p pp))
      _ ≤ C := by
        apply Finset.prod_le_prod_of_subset_of_one_le' support
        intro p h _
        exact Nat.one_le_pow _ _ (Finset.mem_filter.mp h).2.pos
    omega
  · intro good
    exact good.mono fun _ h _ => h

/-- The registered H1 is equivalent to the entire numerator-five eventual
conjecture, including composite denominators and strictly increasing triples. -/
theorem exact_registered_iff_eventual_sierpinski :
    (∀ᶠ p : ℕ in atTop, p.Prime →
      (p%420=1 ∨ p%420=121 ∨ p%420=181 ∨ p%420=361) →
      (∀ q : ℕ, 2≤q → q≤p → q ∣ p+1 → ¬5 ∣ q+1) →
      ∃ x y z : ℕ, 1≤x ∧ x<y ∧ y<z ∧ (5/p : ℚ)=1/x+1/y+1/z) ↔
    (∀ᶠ n : ℕ in atTop, ∃ x y z : ℕ, 1≤x ∧ x<y ∧ y<z ∧
      (5/n : ℚ)=1/x+1/y+1/z) :=
  exact_registered_iff_sierpinski_primes.trans eventual_primes_iff_all_denominators

#print axioms eventual_primes_iff_all_denominators
#print axioms exact_registered_iff_eventual_sierpinski

end Erdos242Egyptian
