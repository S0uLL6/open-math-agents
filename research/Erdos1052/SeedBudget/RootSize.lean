module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Data.Nat.Factorization.Basic

public section

namespace Erdos1052SeedBudget

/-- A prime in the seed, apart from 2 and 3, detects a prime divisor of the
exponent inside half its predecessor. This holds for even and odd exponents. -/
theorem seed_root_order {a q : ℕ} (hq : q.Prime) (h2 : q ≠ 2) (h3 : q ≠ 3)
    (root : q ∣ 2^a+1) : ∃ p : ℕ, p.Prime ∧ p ∣ a ∧ 2*p ∣ q-1 := by
  let : Fact q.Prime := ⟨hq⟩
  have htwo : (2 : ZMod q) ≠ 0 := by
    intro h
    exact h2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff 2 q).mp (by simpa only [Nat.cast_ofNat] using h)))
  have hfour : (4 : ZMod q) ≠ 1 := by
    intro h
    have hzero : ((3 : ℕ) : ZMod q) = 0 := by push_cast; linear_combination h
    exact h3 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp
      ((ZMod.natCast_eq_zero_iff 3 q).mp hzero))
  have hseed := (ZMod.natCast_eq_zero_iff (2^a+1) q).mpr root
  push_cast at hseed
  have hneg : (2 : ZMod q)^a = -1 := by linear_combination hseed
  have ha : (4 : ZMod q)^a = 1 := by
    rw [show (4 : ZMod q) = 2^2 by norm_num, ← pow_mul, Nat.mul_comm, pow_mul, hneg]
    norm_num
  have hodd := (hq.odd_of_ne_two h2)
  have hdouble : 2 * ((q-1)/2) = q-1 := by obtain ⟨j,hj⟩ := hodd; omega
  have hhalf : (4 : ZMod q)^((q-1)/2) = 1 := by
    rw [show (4 : ZMod q) = 2^2 by norm_num, ← pow_mul, hdouble]
    exact ZMod.pow_card_sub_one_eq_one htwo
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (mt orderOf_eq_one_iff.mp hfour)
  refine ⟨p, hp, hd.trans (orderOf_dvd_of_pow_eq_one ha), ?_⟩
  rw [← hdouble]
  exact Nat.mul_dvd_mul_left 2 (hd.trans (orderOf_dvd_of_pow_eq_one hhalf))

/-- For a prime power exponent, every seed prime other than 3 is 1 modulo 2p. -/
theorem prime_power_root_size {p k q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h2 : q ≠ 2) (h3 : q ≠ 3) (root : q ∣ 2^(p^k)+1) :
    2*p ∣ q-1 ∧ 2*p+1 ≤ q := by
  obtain ⟨r, hr, hd, hq'⟩ := seed_root_order hq h2 h3 root
  have heq := (Nat.prime_dvd_prime_iff_eq hr hp).mp (hr.dvd_of_dvd_pow hd)
  subst r
  have qpos : 0 < q - 1 := Nat.sub_pos_of_lt hq.one_lt
  have hle : 2 * p ≤ q - 1 := Nat.le_of_dvd qpos hq'
  exact ⟨hq', by omega⟩

end Erdos1052SeedBudget
