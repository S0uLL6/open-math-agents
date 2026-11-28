module

public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
public import Mathlib.Tactic.Ring

public section
namespace Erdos1052SeedBudget

/-- Every prime divisor of an odd-exponent seed is 1 or 3 modulo 8. -/
theorem seed_prime_mod_eight {q a : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (ha : Odd a) (hd : q ∣ 2 ^ a + 1) : q % 8 = 1 ∨ q % 8 = 3 := by
  let _ : Fact q.Prime := ⟨hq⟩
  apply (ZMod.exists_sq_eq_neg_two_iff hq2).mp
  obtain ⟨k, hk⟩ := ha
  have h := (ZMod.natCast_eq_zero_iff (2 ^ a + 1) q).mpr hd
  push_cast at h
  have hpow : (2 : ZMod q) ^ a = -1 := eq_neg_of_add_eq_zero_left h
  refine ⟨(2 : ZMod q) ^ (k + 1), ?_⟩
  rw [← pow_add, show k + 1 + (k + 1) = a + 1 by omega, pow_succ, hpow]
  ring

end Erdos1052SeedBudget
