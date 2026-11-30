module
public import OppositeCofactors
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Prime
public section

namespace Erdos242Egyptian

open Finset

private theorem pure_prime {q m : ℕ} (pr : q.Prime) (hm : q%m=1) : PureFactors q m :=
  fun _r hr hd => (Nat.prime_dvd_prime_iff_eq hr pr).mp hd ▸ hm

private theorem pure_mul {u v m : ℕ} (hu : PureFactors u m) (hv : PureFactors v m) :
    PureFactors (u*v) m := by
  intro q pr d
  rcases pr.dvd_mul.mp d with h|h
  · exact hu q pr h
  · exact hv q pr h

/-- The old and new cofactor profiles hold for this prime, which has an
explicit completion at its fourth eligible first denominator. -/
theorem opposite_profiles_fourth_succeeds :
    Nat.Prime 589681 ∧ Sieve 589681 ∧ FirstThreeFail 468 ∧
    (∀ q, q∣471745 → q%4=1) ∧ (∀ q, q∣530713 → q%9=1) ∧
    (∀ q, q∣550369 → q%14=1) ∧
    (∀ q, q∣572833 → q%34∉({13,21,27,29,33}:Finset ℕ)) ∧
    Represents 589681 117940 3661919010 8637734560788 := by
  have pp : Nat.Prime (1260*468+1) := by norm_num
  have five : PureFactors (31*9511) 5 :=
    pure_mul (pure_prime (by norm_num) (by decide)) (pure_prime (by norm_num) (by decide))
  have nine : PureFactors (109*541) 9 :=
    pure_mul (pure_prime (by norm_num) (by decide)) (pure_prime (by norm_num) (by decide))
  obtain ⟨hs,hf⟩ := (joint_prime_factor_iff (k:=468) (by decide) pp).mpr
    ⟨five,pure_prime (by norm_num) (by decide),nine,pure_prime (by norm_num) (by decide)⟩
  refine ⟨pp,hs,hf,(pure_factors_iff_all_divisors (by decide) (by decide)).mp ?_,
    (pure_factors_iff_all_divisors (by decide) (by decide)).mp
      (pure_prime (by norm_num) (by decide)),
    (pure_factors_iff_all_divisors (by decide) (by decide)).mp
      (pure_prime (by norm_num) (by decide)),?_,by norm_num [Represents]⟩
  · exact (show PureFactors (5*94349) 4 from
      pure_mul (pure_prime (by norm_num) (by decide)) (pure_prime (by norm_num) (by decide)))
  · intro q h
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 572833)).mp h with rfl|rfl <;> decide

#print axioms opposite_profiles_fourth_succeeds

end Erdos242Egyptian
