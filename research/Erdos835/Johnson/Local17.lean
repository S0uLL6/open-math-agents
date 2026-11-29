import research.Erdos835.Johnson.Links
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Tactic.Abel

/-! An explicit pair of link tables at the first prime in the registered range. -/

namespace Erdos835Links

open Function

private def cyclicRow {G : Type*} [AddCommGroup G] (f : G → G) (x y : G) : G := x + f (y-x)

private theorem cyclic_comm {G : Type*} [AddCommGroup G] (f : G → G)
    (h : ∀ u, u + f (-u) = f u) (x y : G) : cyclicRow f x y = cyclicRow f y x := by
  unfold cyclicRow
  rw [← h (y-x), neg_sub]
  abel

private theorem cyclic_bijective {G : Type*} [AddCommGroup G] (f : G → G)
    (h : Bijective f) (x : G) : Bijective (cyclicRow f x) := by
  constructor
  · intro y z he
    exact sub_left_inj.mp (h.1 (add_left_cancel he))
  · intro z
    obtain ⟨u, hu⟩ := h.2 (z-x)
    refine ⟨u+x, ?_⟩
    rw [cyclicRow, add_sub_cancel_right, hu]
    abel

private def midpointOffset (u : Fin 17) : Fin 17 := 9 * u

/-- Offsets for the translates of the eight pairs listed in the accompanying note. -/
private def starterOffset (u : Fin 17) : Fin 17 :=
  match u.val with
  | 0 => 0 | 1 => 16 | 2 => 14 | 3 => 7 | 4 => 6 | 5 => 13 | 6 => 11 | 7 => 10 | 8 => 9
  | 9 => 1 | 10 => 3 | 11 => 5 | 12 => 8 | 13 => 2 | 14 => 4 | 15 => 12 | _ => 15

def midpointTable : Fin 17 → Fin 17 → Fin 17 := cyclicRow midpointOffset

def starterTable : Fin 17 → Fin 17 → Fin 17 := cyclicRow starterOffset

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
/-- At k=16 a single root satisfies all the paired-table conditions, with identity diagonal. -/
theorem local17 : PairedTables midpointTable starterTable ∧
    (∀ x, midpointTable x x = x ∧ starterTable x x = x) := by
  have hb₁ : Bijective midpointOffset := by
    apply Finite.injective_iff_bijective.mp
    change ∀ x y : Fin 17, midpointOffset x = midpointOffset y → x = y
    decide
  have hb₂ : Bijective starterOffset := by
    apply Finite.injective_iff_bijective.mp
    change ∀ x y : Fin 17, starterOffset x = starterOffset y → x = y
    decide
  have h₁ : ∀ u, u + midpointOffset (-u) = midpointOffset u := by decide
  have h₂ : ∀ u, u + starterOffset (-u) = starterOffset u := by decide
  have hdiff : ∀ u : Fin 17, u ≠ 0 → midpointOffset u ≠ starterOffset u := by decide
  have hd (x : Fin 17) : midpointTable x x = x ∧ starterTable x x = x := by
    simp [midpointTable, starterTable, cyclicRow, midpointOffset, starterOffset]
  refine ⟨⟨cyclic_comm _ h₁, cyclic_comm _ h₂, cyclic_bijective _ hb₁,
    cyclic_bijective _ hb₂, fun x => (hd x).1.trans (hd x).2.symm, ?_⟩, hd⟩
  intro x y hxy he
  apply hdiff (y-x) (sub_ne_zero.mpr (Ne.symm hxy))
  exact add_left_cancel he

#print axioms local17

end Erdos835Links
