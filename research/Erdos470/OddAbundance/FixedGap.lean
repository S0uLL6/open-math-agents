module

public import PrimePairs
public import Mathlib.Algebra.BigOperators.Associated
public import Mathlib.Tactic.NormNum.Prime

public section
open Finset
namespace Erdos470PrimePairs

/-- At the fixed gap three, it suffices for two explicit quadratics to be prime. -/
theorem of_quadratic_primes {t : ℕ} (ht : 3 ≤ t)
    (h₁ : (4*t^2-5).Prime) (h₂ : (4*t^2+1).Prime) :
    PairAt (2*t^2-1) := by
  have hh : 9 ≤ t^2 := by nlinarith
  apply of_symmetric_pair (d := 3) (by decide) (by omega)
  · convert h₁ using 1; omega
  · convert h₂ using 1; omega

private theorem fourth_mod_five {c : ℕ} (hc : ¬ 5 ∣ c) : c^4 % 5 = 1 := by
  have finite : ∀ x : Fin 5, x.val ≠ 0 → x.val ^ 4 % 5 = 1 := by decide
  exact (Nat.pow_mod c 4 5).trans (finite ⟨c%5, Nat.mod_lt _ (by decide)⟩
    (fun h => hc (Nat.dvd_of_mod_eq_zero h)))

/-- No finite set of prime divisors rules out the fixed gap d = 3 on all odd t.
The witnesses can be arbitrarily large. -/
theorem fixed_gap_sieve (P : Finset ℕ) (T : ℕ) :
    ∃ t : ℕ, T ≤ t ∧ 3 ≤ t ∧ Odd t ∧ ∀ p ∈ P, p.Prime →
      ¬p ∣ 4*t^2-5 ∧ ¬p ∣ 4*t^2+1 := by
  classical
  let F := P.filter fun p => p.Prime ∧ p ≠ 2 ∧ p ≠ 5
  let C := ∏ p ∈ F, p
  have exclude (q : ℕ) (qp : q.Prime) (hq : q = 2 ∨ q = 5) : ¬ q ∣ C := by
    intro hd
    obtain ⟨p, hp, hdiv⟩ := (qp.prime.dvd_finsetProd_iff id).mp hd
    obtain ⟨_, hp', h2, h5⟩ := mem_filter.mp hp
    have eq : q = p := (Nat.prime_dvd_prime_iff_eq qp hp').mp hdiv
    omega
  have n2 := exclude 2 (by decide) (Or.inl rfl)
  have n5 := exclude 5 (by decide) (Or.inr rfl)
  have cpos : 0 < C := by
    by_contra! h
    have : C=0 := by omega
    simp [this] at n2
  have codd : Odd C := Nat.odd_iff.mpr (by omega)
  let t := (10*T+1) * (3*C^4)
  have t3 : 3 ≤ t := by
    have h1 := Nat.le_mul_of_pos_right 3 (pow_pos cpos 4)
    have h2 := Nat.le_mul_of_pos_left (3*C^4) (show 0 < 10*T+1 by omega)
    exact h1.trans h2
  have tT : T ≤ t := (show T ≤ 10*T+1 by omega).trans
    (Nat.le_mul_of_pos_right _ (Nat.mul_pos (by decide) (pow_pos cpos 4)))
  have todd : Odd t :=
    (show Odd (10*T+1) from ⟨5*T, by omega⟩).mul ((show Odd 3 by decide).mul (codd.pow (n:=4)))
  have t5 : t % 5 = 3 := by
    dsimp [t]
    rw [Nat.mul_mod, Nat.mul_mod 3, fourth_mod_five n5]
    have h : (10*T+1)%5 = 1 := by omega
    rw [h]
  have sq5 : (4*t^2)%5=1 := by
    rw [Nat.mul_mod, Nat.pow_mod t 2 5, t5]
  have tri : 5 ≤ 4*t^2 := by nlinarith
  refine ⟨t, tT, t3, todd, ?_⟩
  intro p hp hprime
  by_cases p2 : p = 2
  · subst p; constructor <;> omega
  by_cases p5 : p = 5
  · subst p; constructor <;> omega
  have pF : p ∈ F := mem_filter.mpr ⟨hp,hprime,p2,p5⟩
  have pC : p ∣ C := dvd_prod_of_mem id pF
  have pt : p ∣ t := dvd_mul_of_dvd_right
    (dvd_mul_of_dvd_right (pC.trans (dvd_pow_self C (by decide : 4≠0))) 3) (10*T+1)
  have psq : p ∣ 4*t^2 := dvd_mul_of_dvd_right (pt.trans (dvd_pow_self t (by decide : 2≠0))) 4
  constructor
  · intro bad
    have hf : p ∣ 5 := (Nat.dvd_add_right bad).mp (by simpa only [Nat.sub_add_cancel tri] using psq)
    exact p5 ((Nat.prime_dvd_prime_iff_eq hprime (by decide : Nat.Prime 5)).mp hf)
  · exact fun bad => hprime.not_dvd_one ((Nat.dvd_add_right psq).mp bad)

end Erdos470PrimePairs
