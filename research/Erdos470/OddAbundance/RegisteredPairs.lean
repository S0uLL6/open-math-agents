import OMAReductions.R_Erdos470_erdos_470_parts_i_R1
import PrimePairs

namespace Erdos470PrimePairs

/-- The exact registered H2, written as a one-dimensional search over primes. -/
theorem registered_iff_quotients :
    OMA.R_Erdos470_erdos_470_parts_i_R1.H2 ↔
      ∀ t : ℕ, 1 < t → Odd t →
        let s := 2*t^2-1
        ∃ u : ℕ, 0 < u ∧ u < s ∧ (s+u).Prime ∧ (s+s^2/u).Prime := by
  have data (t : ℕ) (ht : 1 < t) : Odd (2*t^2-1) ∧ 2 ≤ 2*t^2-1 := by
    have hsq : 4 ≤ t^2 := by nlinarith
    exact ⟨⟨t^2-1, by omega⟩, by omega⟩
  constructor
  · intro hyp t ht ho
    exact (quotient_iff (data t ht).1 (data t ht).2).mp (hyp t ht ho)
  · intro hyp t ht ho
    exact (quotient_iff (data t ht).1 (data t ht).2).mpr (hyp t ht ho)

/-- The equivalent shifted Goldbach bands retain both strict inequalities. -/
theorem registered_iff_bands :
    OMA.R_Erdos470_erdos_470_parts_i_R1.H2 ↔
      ∀ t : ℕ, 1 < t → Odd t →
        let s := 2*t^2-1
        ∃ u d h : ℕ, 0 < u ∧ 0 < d ∧ s = u + d ∧
          (s+u).Prime ∧ (s+u+2*d+h).Prime ∧ u*h < d^2 ∧ d^2 < u*(h+1) := by
  constructor
  · intro hyp t ht ho
    exact (bands_iff _).mp (hyp t ht ho)
  · intro hyp t ht ho
    exact (bands_iff _).mpr (hyp t ht ho)

end Erdos470PrimePairs
