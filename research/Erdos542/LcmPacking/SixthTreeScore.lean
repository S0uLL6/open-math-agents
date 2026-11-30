module
public import SixthComponents

public section
open Finset

namespace Erdos542Packing.SixthTreeScore
open SixthOptimum SixthComponents

/-- The least reachable positive candidate is a canonical component key. -/
noncomputable def componentKey (n : ℕ) (B : Finset ℕ) (a : ℕ) : ℕ := by
  classical
  let C := insert a ((candidates n B).filter ((conflictGraph n B).Reachable a))
  exact C.min' ⟨a,mem_insert_self _ _⟩

private theorem key_reachable (n : ℕ) (B : Finset ℕ) (a : ℕ) :
    (conflictGraph n B).Reachable a (componentKey n B a) := by
  classical
  have mem := min'_mem (insert a ((candidates n B).filter ((conflictGraph n B).Reachable a)))
    ⟨a,mem_insert_self _ _⟩
  change componentKey n B a ∈ insert a ((candidates n B).filter ((conflictGraph n B).Reachable a)) at mem
  rcases mem_insert.mp mem with h|h
  · rw [h]
  · exact (mem_filter.mp h).2

private theorem key_eq_of_reachable {n a b : ℕ} {B : Finset ℕ}
    (am : a∈candidates n B) (bm : b∈candidates n B)
    (reach : (conflictGraph n B).Reachable a b) :
    componentKey n B a=componentKey n B b := by
  classical
  have reflexive (x : ℕ) : (conflictGraph n B).Reachable x x := ⟨.nil⟩
  have a_in := mem_filter.mpr ⟨am,reflexive a⟩
  have b_in := mem_filter.mpr ⟨bm,reflexive b⟩
  have eq : (candidates n B).filter ((conflictGraph n B).Reachable a)=
      (candidates n B).filter ((conflictGraph n B).Reachable b) := by
    ext x
    simp only [mem_filter]
    exact ⟨fun h => ⟨h.1,reach.symm.trans h.2⟩, fun h => ⟨h.1,reach.trans h.2⟩⟩
  let A := insert a ((candidates n B).filter ((conflictGraph n B).Reachable a))
  let D := insert b ((candidates n B).filter ((conflictGraph n B).Reachable b))
  have sets : A=D := by
    dsimp only [A,D]
    rw [insert_eq_of_mem a_in,insert_eq_of_mem b_in,eq]
  have left : componentKey n B a∈A := min'_mem _ _
  have right : componentKey n B b∈D := min'_mem _ _
  exact le_antisymm (min'_le A _ (sets.symm ▸ right)) (min'_le D _ (sets ▸ left))

/-- One connected component has at most thirteen vertices even after
restricting to an arbitrary subfamily of the shallow candidates. -/
theorem component_slice_card {n k : ℕ} {B D : Finset ℕ} :
    ((D.filter fun a => componentKey n B a=k)).card≤13 := by
  classical
  apply reachable_component_card_le_thirteen (a:=k)
  intro a ha
  have h := key_reachable n B a
  rw [(mem_filter.mp ha).2] at h
  exact h.symm

/-- Exhaustive scoring of one slice needs at most 8192 subsets. -/
theorem component_slice_weights_card {n k : ℕ} {B D : Finset ℕ} :
    (weights n (D.filter fun a => componentKey n B a=k)).card≤8192 := by
  classical
  let slice := D.filter fun a => componentKey n B a=k
  calc
    _ ≤ (slice.powerset.filter (separated n)).card := card_image_le
    _ ≤ slice.powerset.card := card_filter_le ..
    _ = 2^slice.card := card_powerset _
    _ ≤ 8192 := Nat.pow_le_pow_right (by decide : 0<2) component_slice_card

/-- Optimizing inside each connected component and adding the answers
gives exactly the best separated gain. -/
theorem best_by_components {n : ℕ} {B D : Finset ℕ} (sub : D⊆candidates n B) :
    best n D = ∑ k∈D.image (componentKey n B),best n (D.filter fun a => componentKey n B a=k) := by
  classical
  let K := D.image (componentKey n B)
  let part := fun k => D.filter fun a => componentKey n B a=k
  change best n D=∑ k∈K,best n (part k)
  apply le_antisymm
  · obtain ⟨T,TD,sep,total⟩ := best_attains n D
    rw [←total,←sum_fiberwise_of_maps_to
      (fun a ha => show componentKey n B a∈K from mem_image_of_mem _ (TD ha)) (gain n)]
    apply sum_le_sum
    intro k _
    apply best_upper
    · exact fun a ha => mem_filter.mpr ⟨TD (mem_filter.mp ha).1,(mem_filter.mp ha).2⟩
    · exact fun a ha b hb h => sep a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 h
  · choose T opt using fun k => best_attains n (part k)
    let U := K.biUnion T
    have uD : U⊆D := by
      intro a ha
      obtain ⟨k,_,inT⟩ := mem_biUnion.mp ha
      exact (mem_filter.mp ((opt k).1 inT)).1
    have sepU : separated n U := by
      intro a ua b ub ne
      obtain ⟨k,_,ak⟩ := mem_biUnion.mp ua
      obtain ⟨l,_,bl⟩ := mem_biUnion.mp ub
      by_cases eq : k=l
      · subst l
        exact (opt k).2.1 a ak b bl ne
      · by_contra! hit
        have adj : (conflictGraph n B).Adj a b := ⟨sub (uD ua),sub (uD ub),ne,hit⟩
        have same := key_eq_of_reachable adj.1 adj.2.1 ⟨.cons adj .nil⟩
        exact eq ((mem_filter.mp ((opt k).1 ak)).2.symm.trans
          (same.trans (mem_filter.mp ((opt l).1 bl)).2))
    have disjoint : (K : Set ℕ).PairwiseDisjoint T := by
      intro k _ l _ ne
      apply disjoint_left.mpr
      intro a ak al
      exact ne ((mem_filter.mp ((opt k).1 ak)).2.symm.trans (mem_filter.mp ((opt l).1 al)).2)
    calc
      _ = ∑ k∈K, ∑ a∈T k,gain n a := sum_congr rfl fun k _ => (opt k).2.2.symm
      _ = ∑ a∈U,gain n a := (sum_biUnion disjoint).symm
      _ ≤ _ := best_upper uD sepU

/-- The exact shallow contribution is a sum of optimizations over slices
of at most thirteen vertices. -/
theorem score_by_components (n : ℕ) (B : Finset ℕ) :
    score n B = VacantStrip.value n B+
      ∑ key∈keys n B, ∑ k∈(fiber n B key).image (componentKey n B),
         best n ((fiber n B key).filter fun a => componentKey n B a=k) := by
  classical
  unfold score
  congr 1
  apply sum_congr rfl
  intro key _
  exact best_by_components (filter_subset _ _)

#print axioms component_slice_card
#print axioms component_slice_weights_card
#print axioms best_by_components
#print axioms score_by_components

end Erdos542Packing.SixthTreeScore
