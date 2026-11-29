module

public import FiniteMeetings
public import DivisorSecondMoment
public import Mathlib.Tactic.Ring

public section

open Finset Function

namespace Erdos414.OrbitWidth

/-- The two trajectories meet at or below Y. All searches in this predicate are finite. -/
@[expose] def reachesOneBy (Y a : ℕ) : Prop :=
  ∃ i ∈ range (Y+1), ∃ j ∈ range (Y+1),
    step^[i] a = step^[j] 1 ∧ step^[i] a ≤ Y

instance (Y a : ℕ) : Decidable (reachesOneBy Y a) := by
  unfold reachesOneBy
  infer_instance

/-- Starts at most X for which a common point with 1 has not appeared by value Y. -/
@[expose] def unmerged (X Y : ℕ) := (Icc 1 X).filter (fun a => ¬ reachesOneBy Y a)

private theorem earlier_start {a Y k : ℕ} (ha : 0 < a) :
    reachesOneBy Y (step^[k] a) → reachesOneBy Y a := by
  rintro ⟨i, _, j, hj, hij, hy⟩
  have eq := iterate_add_apply step i k a
  have low := iterate_lower ha (i+k)
  rw [eq] at low
  exact ⟨i+k, mem_range.mpr (by omega), j, hj, eq.trans hij, eq.le.trans hy⟩

private theorem unmerged_contains_orbit {a X Y k : ℕ} (ha : 0 < a) (h : ¬ reachesOneBy Y a)
    (hx : step^[k] a ≤ X) : step^[k] a ∈ unmerged X Y := by
  have low := iterate_lower ha k
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, hx⟩, fun hv => h (earlier_start ha hv)⟩

/-- A family of source edges that covers every cut in [a,B) has at least B-a divisor mass. -/
theorem cut_cover_mass (a B : ℕ) (U : Finset ℕ)
    (cover : ∀ m ∈ Ico a B, ∃ x ∈ U, x ≤ m ∧ m < step x) :
    B-a ≤ ∑ x ∈ U, x.divisors.card := by
  classical
  calc
    B-a = ∑ _m ∈ Ico a B, (1 : ℕ) := by simp
    _ ≤ ∑ m ∈ Ico a B, (U.filter (fun x => x ≤ m ∧ m < step x)).card := by
      apply sum_le_sum
      intro m hm
      obtain ⟨x, hx, hcross⟩ := cover m hm
      exact card_pos.mpr ⟨x, mem_filter.mpr ⟨hx, hcross⟩⟩
    _ = ∑ x ∈ U, ((Ico a B).filter (fun m => x ≤ m ∧ m < step x)).card := by
      simp only [card_filter]
      rw [sum_comm]
    _ ≤ ∑ x ∈ U, x.divisors.card := by
      apply sum_le_sum
      intro x _
      have sub : (Ico a B).filter (fun m => x ≤ m ∧ m < step x) ⊆ Ico x (step x) :=
        fun m hm => mem_Ico.mpr (mem_filter.mp hm).2
      simpa [step] using card_le_card sub

/-- A path from a to beyond X pays for every intervening cut. -/
theorem orbit_mass {a X : ℕ} (ha : 0 < a) (U : Finset ℕ)
    (hu : ∀ k : ℕ, step^[k] a ≤ X → step^[k] a ∈ U) :
    X+1-a ≤ ∑ x ∈ U, x.divisors.card := by
  apply cut_cover_mass
  intro m hm
  obtain ⟨k, hk, hstep⟩ := crosses ha (mem_Ico.mp hm).1
  exact ⟨step^[k] a, hu k (hk.trans (by have ht := (mem_Ico.mp hm).2; omega)), hk, hstep⟩

/-- A single unresolved start forces a lower bound on the cardinality of all such starts. -/
theorem unmerged_lower {a X Y : ℕ} (ha : 0 < a) (h : ¬ reachesOneBy Y a) :
    (X+1-a)^2 ≤ (unmerged X Y).card * (X * (dyadicLevels X)^3) := by
  have budget := orbit_mass (X := X) ha (unmerged X Y)
    (fun _ hx => unmerged_contains_orbit ha h hx)
  exact (Nat.pow_le_pow_left budget _).trans
    (subset_divisor_mass_sq X (unmerged X Y) (filter_subset ..))

/-- A count of unresolved starts, with no trajectory data for those starts, can certify
complete coverage of the lower half of the interval by the specified value Y. -/
theorem half_interval_covered {X Y : ℕ}
    (small : 4 * (dyadicLevels X)^3 * (unmerged X Y).card < X)
    {a : ℕ} (ha : 0 < a) (hax : a ≤ X/2) : reachesOneBy Y a := by
  by_contra h
  have lower := unmerged_lower (X := X) ha h
  have hg : X ≤ 2*(X+1-a) := by omega
  have contra : X*X < X*X := calc
    _ ≤ (2*(X+1-a))*(2*(X+1-a)) := Nat.mul_le_mul hg hg
    _ = 4*(X+1-a)^2 := by ring
    _ ≤ 4*((unmerged X Y).card * (X * (dyadicLevels X)^3)) := Nat.mul_le_mul_left 4 lower
    _ = X * (4*(dyadicLevels X)^3*(unmerged X Y).card) := by ring
    _ < X*X := Nat.mul_lt_mul_of_pos_left small (by omega)
  exact contra.false

private theorem reaches_of_meets {a : ℕ} (hm : Meets a 1) :
    ∃ Y : ℕ, reachesOneBy Y a := by
  obtain ⟨i, j, e⟩ := hm
  let Y := max (max i j) (step^[i] a)
  refine ⟨Y, i, mem_range.mpr ?_, j, mem_range.mpr ?_, e, le_max_right ..⟩ <;>
    dsimp only [Y] <;> omega

theorem reaches_mono {a Y Z : ℕ} (hy : Y ≤ Z) (ha : reachesOneBy Y a) :
    reachesOneBy Z a := by
  obtain ⟨i, hi, j, hj, e, hv⟩ := ha
  exact ⟨i, mem_range.mpr (by have h := mem_range.mp hi; omega),
    j, mem_range.mpr (by have h := mem_range.mp hj; omega), e, hv.trans hy⟩

theorem finite_common_bound (A : Finset ℕ) (h : ∀ a ∈ A, Meets a 1) :
    ∃ Y : ℕ, ∀ a ∈ A, reachesOneBy Y a := by
  induction A using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a A ha ih =>
    obtain ⟨y, hy⟩ := reaches_of_meets (h a (mem_insert_self ..))
    obtain ⟨z, hz⟩ := ih (fun b hb => h b (mem_insert_of_mem hb))
    refine ⟨max y z, ?_⟩
    intro b hb
    rcases mem_insert.mp hb with rfl | hb
    · exact reaches_mono (le_max_left ..) hy
    · exact reaches_mono (le_max_right ..) (hz b hb)

/-- The exact registered tail is equivalent to finite, nearly complete coverage by orbit 1
at arbitrarily large scales. No equality test involving infinite trajectories is required. -/
theorem registered_iff_almost_covered :
    (∀ n : ℕ, 200 < n → Meets n 1) ↔
      (∀ B : ℕ, ∃ X Y : ℕ, B ≤ X ∧
        4*(dyadicLevels X)^3*(unmerged X Y).card < X) := by
  constructor
  · intro hall B
    let X := B+1
    have hpos (a : ℕ) (ha : 0 < a) : Meets a 1 := by
      have high := iterate_lower ha 201
      obtain ⟨i, j, he⟩ := hall (step^[201] a) (by omega)
      exact ⟨i+201, j, (iterate_add_apply step i 201 a).trans he⟩
    obtain ⟨Y, hy⟩ := finite_common_bound (Icc 1 X) (fun a ha => hpos a (mem_Icc.mp ha).1)
    refine ⟨X, Y, by dsimp only [X]; omega, ?_⟩
    have empty : unmerged X Y = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro a ha
      obtain ⟨ha, hnot⟩ := mem_filter.mp ha
      exact hnot (hy a ha)
    simp [empty, X]
  · intro h n hn
    obtain ⟨X, Y, hX, hsmall⟩ := h (2*n)
    obtain ⟨i, _, j, _, he, _⟩ := half_interval_covered hsmall (by omega : 0 < n) (by omega)
    exact ⟨i, j, he⟩

#print axioms orbit_mass
#print axioms unmerged_lower
#print axioms half_interval_covered
#print axioms registered_iff_almost_covered

end Erdos414.OrbitWidth
