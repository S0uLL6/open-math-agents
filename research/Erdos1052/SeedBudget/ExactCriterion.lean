import SeedBudget.NonseedSupport
import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1

namespace Erdos1052SeedBudget

/-- The three registered sieves are verbatim from the parent H3 declaration. -/
def residualCountCriterion (support : ℕ → Finset ℕ) : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 19 →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    (∀ d ∈ ({2, 8, 16} : Finset ℕ), padicValNat 2 n % (2 * d) ≠ d) →
    (∀ d ∈ ({5, 7, 9, 11, 13, 17, 19, 41, 44, 73, 89, 107, 113, 129, 137, 159, 173, 181, 193, 211,
        213, 227, 233, 236, 237, 239, 244, 251, 263, 268, 271, 283, 284, 293, 309, 311, 316, 327,
        331, 332, 337, 367, 373, 381, 397} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    (support n).card ≤ A

abbrev unchargedCountCriterion : Prop := residualCountCriterion unchargedNonseed
abbrev oneModThreeCountCriterion : Prop := residualCountCriterion nonseedWithOneModThreeFactors

/-- Exact H3 is equivalent to uniformly bounding only the uncharged residual
primes that do not divide the seed. -/
theorem exact_H3_iff_uncharged_count :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 ↔ unchargedCountCriterion := by
  constructor
  · rintro ⟨A,h⟩
    refine ⟨A,?_⟩
    intro n perfect repeats exponent s₁ s₂ s₃
    exact (uncharged_count_le_exponent perfect repeats exponent).trans (h n perfect repeats exponent s₁ s₂ s₃)
  · rintro ⟨M,h⟩
    obtain ⟨A,bound⟩ := bounded_nonseed_count_registered M
    refine ⟨A,?_⟩
    intro n perfect repeats exponent s₁ s₂ s₃
    exact bound n perfect repeats exponent (h n perfect repeats exponent s₁ s₂ s₃)

theorem exact_H3_iff_successor_count :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 ↔ oneModThreeCountCriterion := by
  constructor
  · rintro ⟨A,h⟩
    refine ⟨A,?_⟩
    intro n perf rep exp s₁ s₂ s₃
    have sub : nonseedWithOneModThreeFactors n ⊆ unchargedNonseed n := successor_subset n
    exact (Finset.card_le_card sub).trans ((uncharged_count_le_exponent perf rep exp).trans (h n perf rep exp s₁ s₂ s₃))
  · rintro ⟨M,h⟩
    obtain ⟨A,bound⟩ := bounded_successor_count_registered M
    refine ⟨A,?_⟩
    intro n perf rep exp s₁ s₂ s₃
    exact bound n perf rep exp (h n perf rep exp s₁ s₂ s₃)

end Erdos1052SeedBudget
