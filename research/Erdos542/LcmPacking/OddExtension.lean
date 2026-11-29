module
public import AdjustedPrice
public import PrimeExample

public section
open Finset
namespace Erdos542Packing.OddExtension
open QuotientProfile DistinctLevels JointLevels ParityStrip VacantStrip ThirdLayer OddThirdStrip AdjustedPrice

/-- The price on an odd core member includes the third-level odd multiples it consumes. -/
theorem shared_bound {n : ℕ} {B : Finset ℕ} (hB : B⊆Icc 1 n)
    (sep : ∀ a∈B, ∀ b∈B, a≠b → n<a.lcm b) (odd : ∀ b∈B,b%2=1) :
    score n B ≤ price n+mass n/6+∑ b∈B, (1-adjusted (n/b))/b := by
  have hs := shared_capacity hB sep odd
  have ident : (∑ b∈B, (1-adjusted (n/b))/b) =
      (∑ b∈B,((1:ℚ)/b-charge n b))-(1/6:ℚ)*(∑ b∈B,mass (n/b)/b) := by
    rw [mul_sum,←sum_sub_distrib]
    apply sum_congr rfl
    intro b hb
    rw [odd_excess (odd b hb),adjusted]
    ring
  unfold score value
  rw [ident]
  linarith

private theorem point {j : ℕ} (high : 7≤j) :
    1-adjusted j≤(1/8:ℚ)+(if j=12 then 1/24 else 0) := by
  by_cases eq : j=12
  · subst j
    decide +kernel
  rw [if_neg eq,add_zero]
  linarith [adjusted_price high eq]

theorem high_core {n : ℕ} {B : Finset ℕ} (hn : 1000000≤n) (hB : B⊆Icc 1 n)
    (sep : ∀ a∈B, ∀ b∈B, a≠b → n<a.lcm b) (large : ∀ b∈B,n<b*b)
    (odd : ∀ b∈B,b%2=1) (high : ∀ b∈B,7≤n/b) :
    score n B≤16753/18000+(1/8:ℚ)*(∑ b∈B,(1:ℚ)/b) := by
  have gain : (∑ b∈B,(1-adjusted (n/b))/b) ≤
      (1/8:ℚ)*(∑ b∈B,(1:ℚ)/b)+(1/24:ℚ)*(∑ b∈row n 12 B,(1:ℚ)/b) := by
    rw [row,sum_filter,mul_sum,mul_sum,←sum_add_distrib]
    apply sum_le_sum
    intro b hb
    have p := div_le_div_of_nonneg_right (point (high b hb)) (show (0:ℚ)≤b by positivity)
    by_cases eq : n/b=12
    · rw [if_pos eq] at p ⊢
      ring_nf at p ⊢
      exact p
    · rw [if_neg eq] at p ⊢
      ring_nf at p ⊢
      exact p
  have only : parity B 1=B := filter_eq_self.mpr odd
  have cap := parity_mass hn (by decide : 0<12) B hB large 1
  rw [only] at cap
  norm_num only [Nat.cast_ofNat] at cap
  linarith [shared_bound hB sep odd,mass_upper hn,refined_price_budget hn]

/-- Every admissible completion of the certified prime example by denominators > n/4 stays
uniformly below one, even though the core's reciprocal mass already exceeds one half. -/
theorem prime_extensions (A : Finset ℕ) (incl : PrimeExample.primeSet⊆A)
    (hA : A⊆Icc 1 1000000) (sep : ∀ a∈A, ∀ b∈A, a≠b → 1000000<a.lcm b)
    (extra : ∀ a∈A,a∉PrimeExample.primeSet → 1000000<4*a) :
    (∑ a∈A,(1:ℚ)/a)<2237/2250 := by
  have v := PrimeExample.prime_admissible
  have high := high_core (by decide : 1000000≤1000000) v.1 v.2.2
    (fun b hb => (v.2.1 b hb).1) (fun b hb => (v.2.1 b hb).2.1)
    (fun b hb => (show 7≤10 by decide).trans (v.2.1 b hb).2.2)
  linarith [upper incl hA sep extra,PrimeExample.high_prime_mass.2]

#print axioms shared_bound
#print axioms high_core
#print axioms prime_extensions

end Erdos542Packing.OddExtension
