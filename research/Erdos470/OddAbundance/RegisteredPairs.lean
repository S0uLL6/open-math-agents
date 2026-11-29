import OMAReductions.R_Erdos470_erdos_470_parts_i_R1
import DivisorPairs
import PrimePairs

namespace Erdos470PrimePairs

private theorem registered_center_shape (t : ℕ) (ht : 1 < t) : Odd (2*t^2-1) ∧ 2 ≤ 2*t^2-1 := by
  have hsq : 4 ≤ t^2 := by nlinarith
  exact ⟨⟨t^2-1,by omega⟩,by omega⟩

/-- The exact registered H2, written as a one-dimensional search over primes. -/
theorem registered_iff_quotients :
    OMA.R_Erdos470_erdos_470_parts_i_R1.H2 ↔
      ∀ t : ℕ, 1 < t → Odd t →
        let s := 2*t^2-1
        ∃ u : ℕ, 0 < u ∧ u < s ∧ (s+u).Prime ∧ (s+s^2/u).Prime := by
  constructor
  · intro hyp t ht ho
    exact (quotient_iff (registered_center_shape t ht).1 (registered_center_shape t ht).2).mp (hyp t ht ho)
  · intro hyp t ht ho
    exact (quotient_iff (registered_center_shape t ht).1 (registered_center_shape t ht).2).mpr (hyp t ht ho)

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

/-- The exact registered H2 can instead search the larger primes and their jumps. -/
theorem registered_iff_reverse_jumps :
    OMA.R_Erdos470_erdos_470_parts_i_R1.H2 ↔
      ∀ t : ℕ, 1 < t → Odd t →
        let s := 2*t^2-1
        ∃ v, s < v ∧ (s+v).Prime ∧ (s+s^2/v).Prime ∧ s^2/(v+1) < s^2/v := by
  constructor
  · intro h t ht ho
    exact (pairAt_iff_upper_prime (registered_center_shape t ht).1 (registered_center_shape t ht).2).mp (h t ht ho)
  · intro h t ht ho
    exact (pairAt_iff_upper_prime (registered_center_shape t ht).1 (registered_center_shape t ht).2).mpr (h t ht ho)

/-- Exact form after extracting the even shifts of the two primes. -/
theorem registered_iff_half_remainders :
    OMA.R_Erdos470_erdos_470_parts_i_R1.H2 ↔
      ∀ t : ℕ, 1 < t → Odd t →
        let s := 2*t^2-1
        let F := t^2*(t^2-1)
        ∃ a, 0 < a ∧ 2*a < s ∧ (s+2*a).Prime ∧ (s+2*(F/a)).Prime ∧ 2*(F%a) < a := by
  exact ⟨fun h t ht ho => (registered_half_remainder ht).mp (h t ht ho),
    fun h t ht ho => (registered_half_remainder ht).mpr (h t ht ho)⟩

end Erdos470PrimePairs
