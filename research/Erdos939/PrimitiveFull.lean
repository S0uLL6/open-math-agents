import FormalConjecturesForMathlib.Data.Nat.Full
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

open scoped BigOperators

namespace Erdos939Research

def radical (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p

lemma radical_pow_dvd_iff_full {k n : ℕ} :
    radical n ^ k ∣ n ↔ k.Full n := by
  classical
  rw [radical, ← Finset.prod_pow]
  constructor
  · intro h p hp
    exact (Finset.dvd_prod_of_mem (fun q => q ^ k) hp).trans h
  · intro h
    apply Finset.prod_dvd_of_isRelPrime
    · intro p hp q hq hpq
      exact Nat.coprime_iff_isRelPrime.mp (((Nat.coprime_primes (Nat.mem_primeFactors.mp hp).1
        (Nat.mem_primeFactors.mp hq).1).2 hpq |>.pow_left k).pow_right k)
    · exact h

lemma full_mul_iff_of_coprime {k a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : a.Coprime b) : k.Full (a * b) ↔ k.Full a ∧ k.Full b := by
  constructor
  · intro h
    constructor
    · intro p hp
      obtain ⟨pp, hpa, -⟩ := Nat.mem_primeFactors.mp hp
      exact ((hab.of_dvd_left hpa).pow_left k).dvd_mul_right.mp
        (h p (Nat.mem_primeFactors.mpr
          ⟨pp, hpa.trans (dvd_mul_right _ _), mul_ne_zero ha hb⟩))
    · intro p hp
      obtain ⟨pp, hpb, -⟩ := Nat.mem_primeFactors.mp hp
      exact ((hab.of_dvd_right hpb).symm.pow_left k).dvd_mul_left.mp
        (h p (Nat.mem_primeFactors.mpr
          ⟨pp, hpb.trans (dvd_mul_left _ _), mul_ne_zero ha hb⟩))
  · rintro ⟨hfa, hfb⟩ p hp
    obtain ⟨pp, hpd, -⟩ := Nat.mem_primeFactors.mp hp
    rcases pp.dvd_mul.mp hpd with hpa | hpb
    · exact (hfa p (Nat.mem_primeFactors.mpr ⟨pp, hpa, ha⟩)).trans (dvd_mul_right _ _)
    · exact (hfb p (Nat.mem_primeFactors.mpr ⟨pp, hpb, hb⟩)).trans (dvd_mul_left _ _)

lemma primitive_triple_full_iff {k a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hab : a.Coprime b) :
    radical (a * b * (a + b)) ^ k ∣ a * b * (a + b) ↔
      k.Full a ∧ k.Full b ∧ k.Full (a + b) := by
  have hac := Nat.coprime_self_add_right.mpr hab
  have hbc := Nat.coprime_add_self_right.mpr hab.symm
  have habc := hac.mul_left hbc
  have hc := Nat.add_pos_left ha b
  rw [radical_pow_dvd_iff_full,
    full_mul_iff_of_coprime (by positivity) hc.ne' habc,
    full_mul_iff_of_coprime ha.ne' hb.ne' hab, and_assoc]

lemma radical_four_bound {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hab : a.Coprime b) (hfa : (4 : ℕ).Full a) (hfb : (4 : ℕ).Full b)
    (hfc : (4 : ℕ).Full (a + b)) :
    4 * radical (a * b * (a + b)) ^ 4 ≤ (a + b) ^ 3 := by
  have hdvd := (primitive_triple_full_iff ha hb hab).2 ⟨hfa, hfb, hfc⟩
  have hle := Nat.le_of_dvd (by positivity : 0 < a * b * (a + b)) hdvd
  have hprod : 4 * (a * b) ≤ (a + b) ^ 2 := by
    zify
    nlinarith [sq_nonneg ((a : ℤ) - b)]
  calc
    4 * radical (a * b * (a + b)) ^ 4 ≤ 4 * (a * b * (a + b)) :=
      Nat.mul_le_mul_left 4 hle
    _ = (4 * (a * b)) * (a + b) := by ac_rfl
    _ ≤ (a + b) ^ 2 * (a + b) := Nat.mul_le_mul_right _ hprod
    _ = (a + b) ^ 3 := by ring

lemma explicit_abc_constant_bound {K a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hab : a.Coprime b) (hfa : (4 : ℕ).Full a) (hfb : (4 : ℕ).Full b)
    (hfc : (4 : ℕ).Full (a + b))
    (hABC : (a + b) ^ 4 ≤ K * radical (a * b * (a + b)) ^ 5) :
    4 ^ 5 * (a + b) ≤ K ^ 4 := by
  let c := a + b
  let r := radical (a * b * c)
  have h₁ : c ^ 4 ≤ K * r ^ 5 := hABC
  have h₂ : 4 * r ^ 4 ≤ c ^ 3 := radical_four_bound ha hb hab hfa hfb hfc
  have hbound : (4 ^ 5 * c) * c ^ 15 ≤ K ^ 4 * c ^ 15 := by
    calc
      (4 ^ 5 * c) * c ^ 15 = 4 ^ 5 * (c ^ 4) ^ 4 := by ring
      _ ≤ 4 ^ 5 * (K * r ^ 5) ^ 4 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h₁ _)
      _ = K ^ 4 * (4 * r ^ 4) ^ 5 := by ring
      _ ≤ K ^ 4 * (c ^ 3) ^ 5 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h₂ _)
      _ = K ^ 4 * c ^ 15 := by ring
  have hc : 0 < c ^ 15 := by positivity
  exact Nat.le_of_mul_le_mul_right hbound hc

lemma four_full_congruence_filters {n : ℕ} (hn : n ≠ 0) (hfull : (4 : ℕ).Full n) :
    (n % 2 = 0 → n % 16 = 0) ∧ (n % 3 = 0 → n % 81 = 0) := by
  constructor
  · intro h
    exact Nat.dvd_iff_mod_eq_zero.mp
      (hfull 2 (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, Nat.dvd_iff_mod_eq_zero.mpr h, hn⟩))
  · intro h
    exact Nat.dvd_iff_mod_eq_zero.mp
      (hfull 3 (Nat.mem_primeFactors.mpr ⟨Nat.prime_three, Nat.dvd_iff_mod_eq_zero.mpr h, hn⟩))

lemma even_sum_iff_both_odd_of_coprime {a b : ℕ} (hab : a.Coprime b) :
    (a + b) % 2 = 0 ↔ a % 2 = 1 ∧ b % 2 = 1 := by
  have hne : ¬ (a % 2 = 0 ∧ b % 2 = 0) := by
    rintro ⟨ha, hb⟩
    have h := Nat.dvd_gcd (Nat.dvd_iff_mod_eq_zero.mpr ha) (Nat.dvd_iff_mod_eq_zero.mpr hb)
    rw [hab.gcd_eq_one] at h
    exact (by decide : ¬ 2 ∣ 1) h
  omega

end Erdos939Research

#print axioms Erdos939Research.radical_pow_dvd_iff_full
#print axioms Erdos939Research.primitive_triple_full_iff
#print axioms Erdos939Research.radical_four_bound
#print axioms Erdos939Research.explicit_abc_constant_bound
#print axioms Erdos939Research.four_full_congruence_filters
#print axioms Erdos939Research.even_sum_iff_both_odd_of_coprime
