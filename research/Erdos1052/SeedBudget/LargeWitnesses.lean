module

public import SeedBudget.RootSize
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Data.Nat.Factorization.Induction
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Ring

public section

namespace Erdos1052SeedBudget
open Finset

/-- Raising a natural residue −1 modulo 3 to an odd power appends a factor
whose residue modulo 3 is the exponent. The equality is in natural numbers. -/
theorem odd_lift_factor {x p : ℕ} (hx : x % 3 = 2) (oddp : Odd p) :
    ∃ t : ℕ, x^p+1 = (x+1)*t ∧ t % 3 = p % 3 := by
  have div : x+1 ∣ x^p+1 := by simpa using Odd.nat_add_dvd_pow_add_pow x 1 oddp
  obtain ⟨t, ht⟩ := div
  refine ⟨t, ht, ?_⟩
  have eq : (t : ℤ) = ∑ i ∈ range p, (-(x:ℤ))^i := by
    apply mul_right_cancel₀ (show (1 - -(x:ℤ)) ≠ 0 by omega)
    rw [geom_sum_mul_neg, oddp.neg_pow]
    have hcast : (x:ℤ)^p + 1 = ((x:ℤ)+1)*t := by exact_mod_cast ht
    linarith
  have hmod : (x : ZMod 3) = 2 := by
    have h := ZMod.natCast_mod x 3
    simpa [hx] using h.symm
  have hn : -(x : ZMod 3) = 1 := by rw [hmod]; decide
  have h := congrArg (Int.castRingHom (ZMod 3)) eq
  simp only [map_sum, map_pow, map_neg, Int.coe_castRingHom, Int.cast_natCast, hn,
    one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at h
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mp h

/-- Count prime factors congruent to 2 modulo 3 with multiplicity. -/
@[expose] noncomputable def modThreeWeight (s : ℕ) : ℕ :=
  s.factorization.sum (fun r e => if r%3=2 then e else 0)

theorem modThreeWeight_mul {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) :
    modThreeWeight (x*y) = modThreeWeight x + modThreeWeight y := by
  unfold modThreeWeight
  rw [Nat.factorization_mul hx hy]
  apply Finsupp.sum_add_index'
  · intro; simp
  · intro p b c; split <;> simp

theorem modThreeWeight_positive {t : ℕ} (ht : t%3=2) : 1 ≤ modThreeWeight t := by
  induction t using induction_on_primes with
  | zero => omega
  | one => omega
  | prime_mul p t prime ih =>
    have nz : t ≠ 0 := by rintro rfl; simp at ht
    rw [modThreeWeight_mul prime.ne_zero nz]
    have cost : modThreeWeight p = if p%3=2 then 1 else 0 := by
      unfold modThreeWeight
      rw [prime.factorization, Finsupp.sum_single_index]
      simp
    rw [cost]
    by_cases hp : p%3=2
    · simp [hp]
    · rw [Nat.mul_mod] at ht
      have h0 : p%3 ≠ 0 := by intro bad; simp [bad] at ht
      have h1 : p%3 = 1 := by omega
      have hm : t%3 = 2 := by simpa [h1] using ht
      simpa [hp] using ih hm

/-- Each prime factor 2 modulo 3 of an odd exponent provides a factor of the
same residue in its seed. Both sides count multiplicity. -/
theorem odd_seed_weight {d : ℕ} (od : Odd d) :
    modThreeWeight d ≤ modThreeWeight (2^d+1) := by
  induction d using induction_on_primes with
  | zero => obtain ⟨u,hu⟩ := od; omega
  | one => simp [modThreeWeight]
  | prime_mul p d hp ih =>
    have op := od.of_dvd_nat (dvd_mul_right p d)
    have od' := od.of_dvd_nat (dvd_mul_left d p)
    have dn : d ≠ 0 := by obtain ⟨u,hu⟩ := od'; omega
    have hx : 2^d%3=2 := by
      have h : (2 : ZMod 3)^d = 2 := by
        rw [show (2 : ZMod 3) = -1 by decide, od'.neg_one_pow]
      simpa only [← Nat.cast_ofNat (R := ZMod 3) (n := 2), ← Nat.cast_pow, ZMod.val_natCast]
        using congrArg ZMod.val h
    obtain ⟨t,eq,modt⟩ := odd_lift_factor hx op
    have tn : t ≠ 0 := by intro h; rw [h,mul_zero] at eq; omega
    rw [modThreeWeight_mul hp.ne_zero dn, Nat.mul_comm p d, pow_mul, eq,
        modThreeWeight_mul (by positivity) tn]
    rw [Nat.add_comm (modThreeWeight p)]
    apply Nat.add_le_add (ih od')
    have w : modThreeWeight p = if p%3=2 then 1 else 0 := by
      unfold modThreeWeight
      rw [hp.factorization, Finsupp.sum_single_index]
      simp
    rw [w]
    split_ifs with h
    · exact modThreeWeight_positive (modt.trans h)
    · exact Nat.zero_le _

/-- For p ≡ 2 modulo 3, each successive p-th power supplies another
prime congruent to 2 modulo 3 in the seed, counted with multiplicity. -/
theorem prime_power_seed_weight {p : ℕ} (oddp : Odd p) (modp : p%3=2) (k : ℕ) :
    k ≤ modThreeWeight (2^(p^k)+1) := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have hx : 2^(p^k)%3=2 := by
      have h : (2 : ZMod 3)^(p^k) = 2 := by
        have neg : (2 : ZMod 3) = -1 := by decide
        rw [neg, (oddp.pow (n := k)).neg_one_pow]
      have hm := congrArg ZMod.val h
      simpa only [← Nat.cast_ofNat (R := ZMod 3) (n := 2), ← Nat.cast_pow, ZMod.val_natCast] using hm
    obtain ⟨t, eq, modt⟩ := odd_lift_factor hx oddp
    rw [pow_succ p k, pow_mul, eq, modThreeWeight_mul (by positivity) (by omega)]
    have h := modThreeWeight_positive (t := t) (modt.trans modp)
    omega

end Erdos1052SeedBudget
