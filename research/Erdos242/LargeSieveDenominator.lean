module
public import TruncatedSieveMass
public import Mathlib.Data.Nat.Squarefree
public section

namespace Erdos242Egyptian

open Finset

/-- The squarefree denominator in the arithmetic large sieve. Its local weight
is zero off the set of sieving primes. -/
noncomputable def sieveDenominator (Y : ℕ) (ω : ℕ → ℕ) : ℝ :=
  ∑ d ∈ (range (Y+1)).filter Squarefree,
    ∏ q ∈ d.primeFactors, (ω q:ℝ)/((q-ω q:ℕ):ℝ)

/-- A finite, effective lower bound on the exact denominator. -/
theorem sieve_denominator_lower_cap {C : ℕ} (hC : 0<C) {Q : Finset ℕ} {R Y : ℕ} (ω : ℕ → ℕ)
    (hR : 1<R) (hY : R^(4*C) ≤ Y)
    (hp : ∀ q∈Q, q.Prime ∧ q≤R ∧ ω q<q ∧ ω q≤C) :
    (∏ q ∈ Q, (q:ℝ)/((q-ω q:ℕ):ℝ)) ≤ 2*sieveDenominator Y ω := by
  classical
  let F (T : Finset ℕ) := ∏ q ∈ T, q
  let D := Q.powerset.filter fun T => F T ≤ Y
  let g (q : ℕ) : ℝ := (ω q:ℝ)/((q-ω q:ℕ):ℝ)
  let H (d : ℕ) : ℝ := ∏ q ∈ d.primeFactors, g q
  have hm {T : Finset ℕ} (hT : T∈D) : ∀ q∈T, q.Prime :=
    fun q hq => (hp q (mem_powerset.mp (mem_filter.mp hT).1 hq)).1
  have he {T : Finset ℕ} (hT : T∈D) : (F T).primeFactors = T :=
    Nat.primeFactors_prod (hm hT)
  have hinj : Set.InjOn F D := by
    intro T hT U hU h
    exact (he hT).symm.trans ((congrArg Nat.primeFactors h).trans (he hU))
  have hs : D.image F ⊆ (range (Y+1)).filter Squarefree := by
    intro d hd
    obtain ⟨T,hT,rfl⟩ := mem_image.mp hd
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hT).2), ?_⟩
    apply Finset.squarefree_prod_of_pairwise_isCoprime (f:=id)
    · intro q hq r hr hn
      exact Nat.coprime_iff_isRelPrime.mp ((hm hT q hq).coprime_iff_not_dvd.mpr fun hh =>
        hn ((Nat.prime_dvd_prime_iff_eq (hm hT q hq) (hm hT r hr)).mp hh))
    · exact fun q hq => (hm hT q hq).prime.squarefree
  have hsum : (∑ T ∈ D, ∏ q ∈ T, g q) ≤ sieveDenominator Y ω := calc
    _ = ∑ T ∈ D, H (F T) := by
      apply sum_congr rfl
      intro T hT
      dsimp [H]
      rw [he hT]
    _ = ∑ d ∈ D.image F, H d := (sum_image hinj).symm
    _ ≤ ∑ d ∈ (range (Y+1)).filter Squarefree, H d :=
      sum_le_sum_of_subset_of_nonneg hs (fun d _ _ => prod_nonneg fun q _ => by dsimp [g]; positivity)
    _ = _ := rfl
  exact (truncated_sieve_mass_cap hC ω hR hY hp).trans (mul_le_mul_of_nonneg_left hsum (by norm_num))

/-- A finite, effective lower bound on the exact denominator. -/
theorem sieve_denominator_lower {Q : Finset ℕ} {R Y : ℕ} (ω : ℕ → ℕ)
    (hR : 1<R) (hY : R^20 ≤ Y)
    (hp : ∀ q∈Q, q.Prime ∧ q≤R ∧ ω q<q ∧ ω q≤5) :
    (∏ q ∈ Q, (q:ℝ)/((q-ω q:ℕ):ℝ)) ≤ 2*sieveDenominator Y ω :=
  sieve_denominator_lower_cap (C:=5) (by decide) ω hR hY hp

#print axioms sieve_denominator_lower_cap
#print axioms sieve_denominator_lower

end Erdos242Egyptian
