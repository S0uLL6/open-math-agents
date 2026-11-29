module
public import SieveDensity
public import Mathlib.Order.Filter.AtTopBot.Basic
public section

namespace Erdos242Egyptian

open Finset Filter

/-- Exceptions to using the smallest possible first denominator of 5/(1260k+1). -/
noncomputable def leastExceptions (N : ℕ) : Finset ℕ := by
  classical
  exact (range N).filter fun k => ¬∃ y z, Represents (1260*k+1) (252*k+1) y z

theorem exception_coprime {P k : ℕ} (hP : SieveModulus P)
    (h : ¬∃ y z, Represents (1260*k+1) (252*k+1) y z) : (252*k+1).Coprime P := by
  by_contra hn
  obtain ⟨q, pr, hx, hq⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
  have hk : 0 < k := by
    by_contra! hzero
    have : k = 0 := by omega
    simp [this, pr.not_dvd_one] at hx
  exact h (solve_of_divisor_three (by omega) (by omega) (by omega) hx (hP.three q pr hq))

/-- A finite period bounds exceptions for every cutoff, including incomplete periods. -/
theorem least_exceptions_le {P : ℕ} (hP : SieveModulus P) (N : ℕ) :
    (leastExceptions N).card ≤ (N/P+1) * P.totient := by
  classical
  let F (k : ℕ) := (k/P, (252*k+1)%P)
  let R := (range P).filter fun a => P.Coprime a
  have hsub : (leastExceptions N).image F ⊆ (range (N/P+1)) ×ˢ R := by
    intro b hb
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hb
    obtain ⟨hkN, hfail⟩ := mem_filter.mp hk
    have hk' : k < N := mem_range.mp hkN
    have hq : k/P ≤ N/P := Nat.div_le_div_right hk'.le
    have hc := exception_coprime hP hfail
    have hm : (252*k+1)%P ≡ (252*k+1) [MOD P] := Nat.mod_modEq _ _
    have hcm : ((252*k+1)%P).Coprime P := hm.gcd_eq.trans hc
    refine mem_product.mpr ⟨mem_range.mpr (by dsimp [F]; omega), ?_⟩
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hP.pos), hcm.symm⟩
  have hinj : Set.InjOn F (leastExceptions N) := by
    intro a _ b _ hab
    have hquot : a/P = b/P := congrArg Prod.fst hab
    have hres : (252*a+1) ≡ (252*b+1) [MOD P] := congrArg Prod.snd hab
    have hm := Nat.ModEq.cancel_left_of_coprime hP.cop.symm (Nat.ModEq.add_right_cancel' 1 hres)
    change a%P = b%P at hm
    calc
      a = a%P+P*(a/P) := (Nat.mod_add_div _ _).symm
      _ = b%P+P*(b/P) := by rw [hm,hquot]
      _ = b := Nat.mod_add_div _ _
  calc
    _ = ((leastExceptions N).image F).card := (card_image_of_injOn hinj).symm
    _ ≤ _ := card_le_card hsub
    _ = _ := by rw [card_product,card_range]; rfl

/-- Along the entire progression 1 mod 1260, the exceptions to an ordered solution
with the smallest allowable first denominator have natural density zero. -/
theorem least_denominator_density_one (K : ℕ) :
    ∀ᶠ N : ℕ in atTop, K * (leastExceptions N).card ≤ N := by
  obtain ⟨P,hP,hfrac⟩ := sparse_sieve_periods (2*K)
  refine eventually_atTop.mpr ⟨P,fun N hN => ?_⟩
  have hdiv : 1 ≤ N/P := Nat.le_div_iff_mul_le hP.pos |>.mpr (by simpa using hN)
  calc
    K * (leastExceptions N).card ≤ K * ((N/P+1)*P.totient) :=
      Nat.mul_le_mul_left _ (least_exceptions_le hP N)
    _ = (N/P+1)*(K*P.totient) := by ring
    _ ≤ (2*(N/P))*(K*P.totient) := Nat.mul_le_mul_right _ (by omega)
    _ = (N/P)*((2*K)*P.totient) := by ring
    _ ≤ (N/P)*P := Nat.mul_le_mul_left _ hfrac
    _ ≤ N := Nat.div_mul_le_self _ _

#print axioms exception_coprime
#print axioms least_exceptions_le
#print axioms least_denominator_density_one

end Erdos242Egyptian
