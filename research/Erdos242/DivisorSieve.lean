module
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public section

namespace Erdos242Egyptian

/-- The congruence sieve from the registered Schinzel step. -/
@[expose] def Sieve (p : ℕ) : Prop :=
  ∀ q : ℕ, 2 ≤ q → q ≤ p → q ∣ p + 1 → ¬ 5 ∣ q + 1

/-- When `p+1=2v` and `v=1 (mod 5)`, the original proper-divisor
sieve is equivalent to a condition on every divisor of the half. -/
theorem sieve_iff_half_divisors {p v : ℕ}
    (hhalf : p + 1 = 2 * v) (hmod : v % 5 = 1) :
    Sieve p ↔ ∀ d : ℕ, d ∣ v → d % 5 = 1 := by
  have vpos : 0 < v := by omega
  constructor
  · intro sieve d hd
    obtain ⟨e, he⟩ := hd
    have dpos : 0 < d := by by_contra! h; simp_all
    have epos : 0 < e := by by_contra! h; simp_all
    have dv : d ≤ v := Nat.le_of_dvd vpos ⟨e, he⟩
    have ev : e ≤ v := Nat.le_of_dvd vpos ⟨d, by simpa [Nat.mul_comm] using he⟩
    have productMod : (d % 5 * (e % 5)) % 5 = 1 := by
      rw [← Nat.mul_mod, ← he, hmod]
    have twice {t b : ℕ} (hb : v = t * b) (h2 : t % 5 = 2) (ht : t ≤ v) : False := by
      have hv : t ≠ v := by rintro rfl; omega
      have hdv : 2*t ∣ p+1 := ⟨b, by rw [hhalf, hb]; ring⟩
      apply sieve (2*t) (by omega) (by omega) hdv
      exact Nat.dvd_of_mod_eq_zero (by omega)
    have hcases : d % 5 = 0 ∨ d % 5 = 1 ∨ d % 5 = 2 ∨ d % 5 = 3 ∨ d % 5 = 4 := by omega
    rcases hcases with h|h|h|h|h
    · simp [h] at productMod
    · exact h
    · exact (twice he h dv).elim
    · rw [h] at productMod
      exact (twice (by simpa [Nat.mul_comm] using he : v = e * d) (by omega) ev).elim
    · exfalso
      apply sieve d (by omega) (by omega) ⟨2*e, by rw [hhalf, he]; ring⟩
      exact Nat.dvd_of_mod_eq_zero (by omega)
  · intro all q _ _ hq hbad
    obtain ⟨b, hb⟩ := hq
    have heq : 2*v = q*b := hhalf.symm.trans hb
    have even : 2 ∣ q*b := ⟨v, heq.symm⟩
    rcases (Nat.prime_two.dvd_mul).mp even with qq|bb
    · obtain ⟨t, ht⟩ := qq
      rw [ht, Nat.mul_assoc] at heq
      have hv : v = t*b := by omega
      have hh := all t ⟨b, hv⟩
      omega
    · obtain ⟨t, ht⟩ := bb
      have hv : 2*v = 2*(q*t) := by rw [heq, ht]; ring
      have hh := all q ⟨t, by omega⟩
      omega

theorem registered_half_sieve {p : ℕ}
    (hres : p % 420 = 1 ∨ p % 420 = 121 ∨ p % 420 = 181 ∨ p % 420 = 361) :
    Sieve p ↔ ∀ d : ℕ, d ∣ (p+1)/2 → d % 5 = 1 := by
  apply sieve_iff_half_divisors
  all_goals rcases hres with h|h|h|h <;> omega

#print axioms sieve_iff_half_divisors
#print axioms registered_half_sieve

end Erdos242Egyptian
