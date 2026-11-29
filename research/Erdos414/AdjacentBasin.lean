module

public import MainBasin

public section

open Finset Function

namespace Erdos414.OrbitWidth

private def Touches (Y a b : ℕ) : Prop :=
  ∃ i j : ℕ, step^[i] a = step^[j] b ∧ step^[i] a ≤ Y

private theorem touch_symm {Y a b : ℕ} : Touches Y a b → Touches Y b a := by
  rintro ⟨i, j, eq, le⟩
  exact ⟨j, i, eq.symm, eq ▸ le⟩

/-- The value bound is preserved: take the later of the two meeting points on b's orbit. -/
private theorem touch_trans {Y a b c : ℕ} : Touches Y a b → Touches Y b c → Touches Y a c := by
  rintro ⟨i, j, eab, hY⟩ ⟨k, l, ebc, hZ⟩
  by_cases hj : j ≤ k
  · let d := k-j
    have hdk : d+j = k := by dsimp [d]; omega
    have e : step^[d+i] a = step^[k] b := by
      rw [iterate_add_apply, eab, ← iterate_add_apply, hdk]
    exact ⟨d+i, l, e.trans ebc, e.le.trans hZ⟩
  · let d := j-k
    have hdj : d+k = j := by dsimp [d]; omega
    have e : step^[d+l] c = step^[j] b := by
      rw [iterate_add_apply, ← ebc, ← iterate_add_apply, hdj]
    exact ⟨i, d+l, eab.trans e.symm, hY⟩

/-- A finite predicate for a common point of the specified pair, by value Y. -/
@[expose] def pairBy (Y a b : ℕ) : Prop :=
  ∃ i ∈ range (Y+1), ∃ j ∈ range (Y+1), step^[i] a = step^[j] b ∧ step^[i] a ≤ Y

instance (Y a b : ℕ) : Decidable (pairBy Y a b) := by unfold pairBy; infer_instance

private theorem touch_iff {Y a b : ℕ} (ha : 0<a) (hb : 0<b) :
    Touches Y a b ↔ pairBy Y a b := by
  constructor
  · rintro ⟨i, j, eq, hv⟩
    have aL := iterate_lower ha i
    have bL := iterate_lower hb j
    exact ⟨i, mem_range.mpr (by omega), j, mem_range.mpr (by omega), eq, hv⟩
  · rintro ⟨i, _, j, _, h⟩
    exact ⟨i, j, h⟩

private theorem colours_along {Y a b : ℕ} (h : Touches Y a b) :
    Touches Y a 1 ↔ Touches Y b 1 :=
  ⟨touch_trans (touch_symm h), touch_trans h⟩

theorem basin_colours {Y a b : ℕ} (ha : 0<a) (hb : 0<b) (h : pairBy Y a b) :
    reachesOneBy Y a ↔ reachesOneBy Y b :=
  (touch_iff ha (by decide : 0<1)).symm.trans ((colours_along ((touch_iff ha hb).mpr h)).trans
    (touch_iff hb (by decide : 0<1)))

theorem iterate_pairBy {Y a i : ℕ} (ha : 0<a) (hv : step^[i] a ≤ Y) : pairBy Y a (step^[i] a) :=
  (touch_iff ha (by have h := iterate_lower ha i; omega)).mp ⟨i, 0, rfl, hv⟩

private theorem chain {P : ℕ → Prop} {l r : ℕ} (lr : l ≤ r) :
    (∀ k : ℕ, l ≤ k → k < r → (P k ↔ P (k+1))) → (P l ↔ P r) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le lr
  induction d with
  | zero => simp
  | succ d ih =>
    intro h
    exact (ih (by omega) (fun k hk hr => h k hk (by omega))).trans (h (l+d) (by omega) (by omega))

private noncomputable def crossingIndex (t : ℕ) : ℕ → ℕ := Classical.choose (cut_map t)

private theorem selected_source {s t : ℕ} (hs : 1 ≤ s) (hst : s ≤ t) :
    step^[crossingIndex t s] s ∈ sources t := by
  exact (Classical.choose_spec (cut_map t) s (mem_Icc.mpr ⟨hs, hst⟩)).1

/-- Each boundary between runs of certified adjacencies is charged at most once. The resulting
source edges must pay for every cut from an unresolved start to X. -/
theorem boundary_charge {a X Y : ℕ} (ha : 0 < a) (hax : a ≤ X) (hXY : X ≤ Y)
    (hbad : ¬reachesOneBy Y a) (E : Finset ℕ)
    (checked : ∀ k ∈ Ico 1 X, k ∉ E → pairBy Y k (k+1)) :
    ∃ U ⊆ Icc 1 X, U.card ≤ E.card ∧ X-a ≤ ∑ x ∈ U, x.divisors.card := by
  classical
  let Good (n : ℕ) := Touches Y n 1
  have one : Good 1 := ⟨0, 0, rfl, by simpa using (show 1 ≤ Y by omega)⟩
  have bad : ¬Good a := fun h => hbad ((touch_iff ha (by decide)).mp h)
  have agree (k : ℕ) (hk : k ∈ Ico 1 X) (outside : k ∉ E) : Good k ↔ Good (k+1) :=
    colours_along ((touch_iff (mem_Ico.mp hk).1 (by omega)).mpr (checked k hk outside))
  have before : ∃ j ∈ E, j < a := by
    by_contra! absent
    apply bad
    apply (chain (P := Good) (l := 1) (r := a) ha ?_).mp one
    intro k hk hka
    exact agree k (mem_Ico.mpr ⟨hk, hka.trans_le hax⟩) (fun he => (absent k he).not_gt hka)
  let after := E.filter (fun t => a<t ∧ t<X)
  let cuts := insert a after
  have csize : cuts.card ≤ E.card := by
    obtain ⟨j, hj, hja⟩ := before
    have lt : after.card < E.card := card_lt_card (filter_ssubset.mpr ⟨j, hj, by omega⟩)
    exact (card_insert_le ..).trans lt
  have cut_range (t : ℕ) (ht : t ∈ cuts) : a ≤ t ∧ t ≤ X := by
    rcases mem_insert.mp ht with rfl | ht
    · exact ⟨le_rfl, hax⟩
    · have h := (mem_filter.mp ht).2
      exact ⟨h.1.le, h.2.le⟩
  -- Select the orbit with the opposite colour from the interval following t.
  let runner (t : ℕ) := if Good (t+1) then a else 1
  let position (t : ℕ) := step^[crossingIndex t (runner t)] (runner t)
  have rr (t : ℕ) : 1 ≤ runner t ∧ runner t ≤ a := by
    dsimp only [runner]
    split <;> omega
  have src (t : ℕ) (ht : t ∈ cuts) : position t ∈ sources t :=
    selected_source (rr t).1 ((rr t).2.trans (cut_range t ht).1)
  have opp (t : ℕ) : ¬(Good (runner t) ↔ Good (t+1)) := by
    dsimp only [runner]
    split <;> tauto
  let U := cuts.image position
  have sub : U ⊆ Icc 1 X := by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hx
    have hp := mem_Icc.mp (mem_filter.mp (src t ht)).1
    exact mem_Icc.mpr ⟨hp.1, hp.2.trans (cut_range t ht).2⟩
  have budget : X-a ≤ ∑ x ∈ U, x.divisors.card := by
    apply cut_cover_mass
    intro m hm
    let past := cuts.filter (· ≤ m)
    have hne : past.Nonempty := ⟨a, mem_filter.mpr ⟨mem_insert_self .., (mem_Ico.mp hm).1⟩⟩
    let t := past.max' hne
    have tp := past.max'_mem hne
    have tc : t ∈ cuts := (mem_filter.mp tp).1
    have tm : t ≤ m := (mem_filter.mp tp).2
    have tt := cut_range t tc
    have hp := src t tc
    obtain ⟨pos, hnext⟩ := mem_filter.mp hp
    refine ⟨position t, mem_image_of_mem _ tc, (mem_Icc.mp pos).2.trans tm, ?_⟩
    by_contra! hlate
    have mX := (mem_Ico.mp hm).2
    have hpY : step (position t) ≤ Y := hlate.trans (mX.le.trans hXY)
    have along : Touches Y (runner t) (step (position t)) :=
      ⟨(crossingIndex t (runner t))+1, 0, iterate_succ_apply' .., by
        simpa only [iterate_succ_apply', position] using hpY⟩
    have uniform : Good (t+1) ↔ Good (step (position t)) := by
      apply chain (show t+1 ≤ step (position t) from hnext)
      intro k hlo hhi
      have hk : k ∈ Ico 1 X := mem_Ico.mpr ⟨by omega, by omega⟩
      apply agree k hk
      intro he
      have hc : k ∈ cuts := mem_insert_of_mem (mem_filter.mpr ⟨he, by omega, (mem_Ico.mp hk).2⟩)
      have hpk : k ∈ past := mem_filter.mpr ⟨hc, by omega⟩
      have hkt : k ≤ t := past.le_max' _ hpk
      omega
    exact opp t ((colours_along along).trans uniform.symm)
  exact ⟨U, sub, card_image_le.trans csize, budget⟩

/-- One unresolved start forces many failed adjacent-pair certificates, even when every
certified pair uses its own meeting point. -/
theorem adjacency_defect {a X Y : ℕ} (ha : 0 < a) (hax : a ≤ X) (hXY : X ≤ Y)
    (hbad : ¬reachesOneBy Y a) (E : Finset ℕ)
    (checked : ∀ k ∈ Ico 1 X, k ∉ E → pairBy Y k (k+1)) :
    (X-a)^2 ≤ E.card * (X*(dyadicLevels X)^3) := by
  obtain ⟨U, sub, size, budget⟩ := boundary_charge ha hax hXY hbad E checked
  have mass := (Nat.pow_le_pow_left budget 2).trans (subset_divisor_mass_sq X U sub)
  exact mass.trans (Nat.mul_le_mul_right _ size)

/-- An explicit alternative using the observed tail of the divisor-count histogram.
D may be chosen separately for each X. -/
theorem histogram_certificate {a X Y D : ℕ} (ha : 0 < a) (hax : a ≤ X) (hXY : X ≤ Y)
    (E : Finset ℕ) (checked : ∀ k ∈ Ico 1 X, k ∉ E → pairBy Y k (k+1))
    (scarce : D*E.card + (∑ x ∈ Icc 1 X, (x.divisors.card-D)) < X-a) : reachesOneBy Y a := by
  by_contra bad
  obtain ⟨U, sub, size, budget⟩ := boundary_charge ha hax hXY bad E checked
  have bound : ∑ x ∈ U, x.divisors.card ≤ D*E.card + ∑ x ∈ Icc 1 X, (x.divisors.card-D) := by
    calc
      _ ≤ ∑ x ∈ U, (D + (x.divisors.card-D)) := sum_le_sum (fun x _ => by omega)
      _ = D*U.card + ∑ x ∈ U, (x.divisors.card-D) := by simp [sum_add_distrib, Nat.mul_comm]
      _ ≤ _ := Nat.add_le_add (Nat.mul_le_mul_left _ size) (sum_le_sum_of_subset sub)
  exact scarce.not_ge (budget.trans bound)

/-- Adjacency information alone certifies the orbit of 1 for all starts up to X/2. -/
theorem almost_all_adjacent_suffice {X Y : ℕ} (hXY : X ≤ Y) (E : Finset ℕ)
    (checked : ∀ k ∈ Ico 1 X, k ∉ E → pairBy Y k (k+1))
    (small : 4 * (dyadicLevels X)^3 * E.card < X)
    {a : ℕ} (ha : 0 < a) (hax : a ≤ X/2) : reachesOneBy Y a := by
  by_contra h
  have lower := adjacency_defect ha (show a ≤ X by omega) hXY h E checked
  have hg : X ≤ 2*(X-a) := by omega
  have contra : X*X < X*X := calc
    _ ≤ (2*(X-a))*(2*(X-a)) := Nat.mul_le_mul hg hg
    _ = 4*(X-a)^2 := by ring
    _ ≤ 4*(E.card * (X * (dyadicLevels X)^3)) := Nat.mul_le_mul_left 4 lower
    _ = X * (4*(dyadicLevels X)^3*E.card) := by ring
    _ < X*X := Nat.mul_lt_mul_of_pos_left small (by omega)
  exact contra.false

/-- Finite, decidable failures of adjacent pairs; none of these tests refers to the orbit of 1. -/
@[expose] def adjacentMissing (X Y : ℕ) :=
  (Ico 1 X).filter (fun k => ¬pairBy Y k (k+1))

/-- Quantitative strengthening of the usual adjacency reformulation. A sparse set of exceptions
is permitted separately at each finite cutoff. -/
theorem registered_iff_sparse_adjacent_failures :
    (∀ n : ℕ, 200 < n → Meets n 1) ↔
    (∀ B : ℕ, ∃ X Y : ℕ, B ≤ X ∧ X ≤ Y ∧
      4*(dyadicLevels X)^3*(adjacentMissing X Y).card < X) := by
  constructor
  · intro hall B
    let X := B+1
    have hpos (a : ℕ) (ha : 0 < a) : Meets a 1 := by
      have high := iterate_lower ha 201
      obtain ⟨i, j, he⟩ := hall (step^[201] a) (by omega)
      exact ⟨i+201, j, (iterate_add_apply step i 201 a).trans he⟩
    obtain ⟨z, hz⟩ := finite_common_bound (Icc 1 X) (fun a ha => hpos a (mem_Icc.mp ha).1)
    let Y := max z X
    have hits (a : ℕ) (ha : a ∈ Icc 1 X) : Touches Y a 1 :=
      (touch_iff (mem_Icc.mp ha).1 (by decide)).mpr (reaches_mono (le_max_left ..) (hz a ha))
    refine ⟨X, Y, by dsimp only [X]; omega, le_max_right .., ?_⟩
    have empty : adjacentMissing X Y = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro k hk
      obtain ⟨hk, hfail⟩ := mem_filter.mp hk
      obtain ⟨lo, hi⟩ := mem_Ico.mp hk
      apply hfail
      exact (touch_iff lo (by omega)).mp (touch_trans (hits k (mem_Icc.mpr ⟨lo, hi.le⟩))
        (touch_symm (hits (k+1) (mem_Icc.mpr ⟨by omega, hi⟩))))
    simp [empty, X]
  · intro h n hn
    obtain ⟨X, Y, hx, hy, small⟩ := h (2*n)
    have test (k : ℕ) (hk : k ∈ Ico 1 X) (out : k ∉ adjacentMissing X Y) : pairBy Y k (k+1) := by
      by_contra missing
      exact out (mem_filter.mpr ⟨hk, missing⟩)
    obtain ⟨i, _, j, _, he, _⟩ := almost_all_adjacent_suffice hy (adjacentMissing X Y) test small
      (show 0 < n by omega) (by omega)
    exact ⟨i, j, he⟩

#print axioms boundary_charge
#print axioms adjacency_defect
#print axioms histogram_certificate
#print axioms almost_all_adjacent_suffice
#print axioms registered_iff_sparse_adjacent_failures

end Erdos414.OrbitWidth
