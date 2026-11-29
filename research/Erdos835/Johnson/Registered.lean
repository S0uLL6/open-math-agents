import OMAReductions.R_Erdos835_johnson_chromaticNumber_R2_H1_R1_H1_R1
import research.Erdos835.Johnson.Links

namespace Erdos835Links

/-- The registered prime-range obstruction phrased using overlapping tables. -/
theorem registered_iff_link_obstruction :
    OMA.R_Erdos835_johnson_chromaticNumber_R2_H1_R1_H1_R1.H2 ↔
      ∀ k : ℕ, 16 ≤ k → (k+1).Prime →
        ¬ ∃ c d : Finset (Fin (2*k-2)) → Fin (k+1), HasLinks k c d := by
  constructor
  · intro h k hk hp hlinks
    obtain ⟨c, d, hcd⟩ := hlinks
    exact h k hk hp ⟨c, d, witness_of_links (by omega) c d hcd⟩
  · intro h k hk hp hw
    obtain ⟨c, d, hcd⟩ := hw
    exact h k hk hp ⟨c, d, links_of_witness (by omega) c d hcd⟩

#print axioms registered_iff_link_obstruction

end Erdos835Links
