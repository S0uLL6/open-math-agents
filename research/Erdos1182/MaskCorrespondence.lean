import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Subgraph

namespace Erdos1182MaskCorrespondence

open SimpleGraph
open scoped Classical

/-- Edges in the first diagram below the Ramsey-number-17 heading on page 17
of Brandt–Brinkmann–Harmuth (1998), numbered from the rightmost vertex towards the top. -/
def diagramEdges : List (Nat × Nat) :=
  [(0,1),(0,2),(0,4),(1,2),(1,3),(2,3),(2,5),(3,4),(5,6)]

theorem mask_matches_diagram (i j : Fin 9) (hij : i < j) :
    (2251801971660822 : Nat).testBit (i.val * 9 + j.val) =
      diagramEdges.contains (i.val, j.val) := by
  revert i j
  decide

def diagramComplement : SimpleGraph (Fin 9) where
  Adj i j := i ≠ j ∧ diagramEdges.contains ((min i j).val, (max i j).val) = false
  symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩
  loopless := ⟨by simp⟩

/-- Bridge from the classical Ramsey conclusion for this named diagram.
The hypothesis is the computational result from the paper and is not certified here. -/
theorem step_of_published_conclusion
    (published : ∀ C : SimpleGraph (Fin 17), C.CliqueFree 3 → diagramComplement ⊑ Cᶜ) :
    ∀ C : SimpleGraph (Fin 17), C.CliqueFree 3 →
      (∀ v, C.degree v ≤ 7) → ∃ f : Fin 9 ↪ Fin 17, ∀ i j, i < j →
        (2251801971660822 : Nat).testBit (i.val*9+j.val) = false → ¬ C.Adj (f i) (f j) := by
  intro C hC _
  obtain ⟨e⟩ := published C hC
  refine ⟨e.toEmbedding, fun i j hij hmask => ?_⟩
  have hadj : diagramComplement.Adj i j := by
    refine ⟨hij.ne, ?_⟩
    rwa [min_eq_left hij.le, max_eq_right hij.le, ← mask_matches_diagram i j hij]
  exact (e.toHom.map_rel hadj).2

#print axioms mask_matches_diagram
#print axioms step_of_published_conclusion

end Erdos1182MaskCorrespondence
