module
public import CompositeProfiles
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Prime
public section

namespace Erdos242Egyptian

/-- This actual registered prime passes the original sieve and defeats the
three smallest denominators. Its fourth denominator has an ordered completion. -/
theorem three_fail_fourth_succeeds : Nat.Prime 54181 ∧ Sieve 54181 ∧
    FirstThreeFail 43 ∧ Represents 54181 10840 30911688 567347364250110 := by
  have single {q m : ℕ} (pr : q.Prime) (hm : q%m=1) : PureFactors q m :=
    fun r hr hd => (Nat.prime_dvd_prime_iff_eq hr pr).mp hd ▸ hm
  have pp : Nat.Prime (1260*43+1) := by norm_num
  obtain ⟨hs,hf⟩ := (joint_prime_factor_iff (k:=43) (by decide) pp).mpr
    ⟨single (by norm_num) (by decide),single (by norm_num) (by decide),
     single (by norm_num) (by decide),single (by norm_num) (by decide)⟩
  exact ⟨pp,hs,hf,by norm_num [Represents]⟩

#print axioms three_fail_fourth_succeeds

end Erdos242Egyptian
