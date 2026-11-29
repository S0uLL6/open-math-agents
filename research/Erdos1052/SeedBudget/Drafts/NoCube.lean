import SeedBudget.DyadicCofactor

namespace Erdos1052SeedBudget

private theorem dyadic_mod_thirty (e : ℕ) :
    2^(e+1)%30=2 ∨ 2^(e+1)%30=4 ∨ 2^(e+1)%30=8 ∨ 2^(e+1)%30=16 := by
  induction e with
  | zero => decide
  | succ e ih =>
    rw [pow_succ _ (e+1),Nat.mul_mod]
    rcases ih with h|h|h|h <;> rw [h] <;> decide

/-- Requires exporting the previously checked obstruction_at_layer from DyadicCofactor. -/
theorem dyadic_no_prime_cube {n e v p : ℕ} (hn : RegisteredNumber n) (emin : 3≤e)
    (odd : Odd v) (form : padicValNat 2 n=2^e*v) (pp : p.Prime) : ¬p^3∣v := by
  intro dv
  have op := odd.of_dvd_nat ((dvd_pow_self p (by decide : 3≠0)).trans dv)
  let u := 2^e
  let a : Fin 30 := ⟨u%30,Nat.mod_lt _ (by decide)⟩
  let b : Fin 30 := ⟨p%30,Nat.mod_lt _ (by decide)⟩
  have powres := dyadic_mod_thirty (e-1)
  rw [Nat.sub_add_cancel (by omega : 1≤e)] at powres
  have pclass : b.val=3 ∨ b.val=5 ∨ (b.val%3≠0 ∧ b.val%5≠0) := by
    by_cases three : p=3
    · left; simp [b,three]
    by_cases five : p=5
    · right; left; simp [b,five]
    have n3 : ¬3∣p := fun h => three ((Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp h).symm
    have n5 : ¬5∣p := fun h => five ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) pp).mp h).symm
    right; right
    dsimp only [b]
    rw [Nat.mod_mod_of_dvd _ (by decide : 3∣30),Nat.mod_mod_of_dvd _ (by decide : 5∣30)]
    omega
  let bad (t : ℕ) := t%3=2 ∨ t%5=4 ∨ t%10=6
  have table : ∀ x y : Fin 30, (x.val=2 ∨ x.val=4 ∨ x.val=8 ∨ x.val=16) →
      (y.val=3 ∨ y.val=5 ∨ (y.val%3≠0 ∧ y.val%5≠0)) → y.val%2=1 →
      bad (x.val*y.val^1) ∨ bad (x.val*y.val^2) := by
    dsimp only [bad]
    decide +kernel
  have par : b.val%2=1 := by
    dsimp only [b]
    rw [Nat.mod_mod_of_dvd _ (by decide : 2∣30)]
    obtain ⟨k,hk⟩ := op
    omega
  have transport (k m : ℕ) (hm : m∣30) : (a.val*b.val^k)%m=(u*p^k)%m :=
    (((Nat.mod_modEq u 30).of_dvd hm).mul (((Nat.mod_modEq p 30).of_dvd hm).pow k))
  have finish (k : ℕ) (pos : 1 ≤ k) (hi : k≤2) (h : bad (a.val*b.val^k)) : False := by
    dsimp only [bad] at h
    rw [transport k 3 (by decide),transport k 5 (by decide),transport k 10 (by decide)] at h
    exact obstruction_at_layer hn emin odd form pp op pos h ((pow_dvd_pow p (by omega : k+1≤3)).trans dv)
  rcases table a b powres pclass par with one|two
  · exact finish 1 (by decide) (by decide) one
  · exact finish 2 (by decide) (by decide) two

end Erdos1052SeedBudget
