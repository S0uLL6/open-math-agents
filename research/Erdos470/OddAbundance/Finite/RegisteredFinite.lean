import OMAReductions.R_Erdos470_erdos_470_parts_i_R1
import FiniteRange

namespace Erdos470PrimePairs.Finite

/-- Removing the certified initial range preserves the exact registered claim. -/
theorem registered_iff_after_finite_range :
    OMA.R_Erdos470_erdos_470_parts_i_R1.H2 ↔
      ∀ t : ℕ, 36865<t → Odd t → PairAt (2*t^2-1) := by
  constructor
  · intro h t bound odd
    exact h t (by omega) odd
  · intro h t lower odd
    by_cases upper : t≤36865
    · exact finite_odd_range lower odd upper
    · exact h t (by omega) odd

#print axioms registered_iff_after_finite_range

end Erdos470PrimePairs.Finite
