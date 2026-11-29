module

public import OrbitWidth

public section

open Finset Function

namespace Erdos414.OrbitWidth

abbrev widthBound (N : ℕ) := 2 * (Nat.log 2 (2*N) + 1)

/-- One actual cut in every dyadic interval has at most logarithmically many crossing edges. -/
theorem sparse_cut {N : ℕ} (hN : 0 < N) :
    ∃ m ∈ Ico N (2*N), (sources m).card ≤ widthBound N := by
  have mass := (total_cut_sources N (2*N)).trans (divisor_mass_le (2*N))
  have hn : 2*N - N = N := by omega
  apply exists_le_of_sum_le (s := Ico N (2*N)) (f := fun m => (sources m).card)
      (g := fun _ => widthBound N) ⟨N, mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
  simp only [sum_const, Nat.card_Ico, nsmul_eq_mul, hn, Nat.cast_id]
  simpa only [widthBound, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using mass

/-- Iteration counts and source vertices for every positive start below a cut. -/
theorem cut_map (m : ℕ) :
    ∃ index : ℕ → ℕ, ∀ a ∈ Icc 1 m,
      let k := index a
      step^[k] a ∈ sources m ∧ a+k ≤ step^[k] a := by
  classical
  let index (a : ℕ) : ℕ :=
    if ex : ∃ k : ℕ, step^[k] a ≤ m ∧ m < step (step^[k] a) then Nat.find ex else 0
  refine ⟨index, ?_⟩
  intro a ha
  have h := mem_Icc.mp ha
  have ex := crosses h.1 h.2
  have hk : step^[index a] a ≤ m ∧ m < step (step^[index a] a) := by
    simpa [index, ex] using Nat.find_spec ex
  have low := iterate_lower h.1 (index a)
  refine ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨?_, hk.1⟩, hk.2⟩, low⟩
  exact h.1.trans ((Nat.le_add_right a _).trans low)

/-- Common small target set reached by every start, with both time and position less than 2N. -/
theorem early_cover {N : ℕ} (hN : 0 < N) :
    ∃ T : Finset ℕ, T ⊆ Ico 1 (2*N) ∧ T.card ≤ widthBound N ∧
      ∃ index : ℕ → ℕ, ∀ a ∈ Icc 1 N,
        step^[index a] a ∈ T ∧ a + index a ≤ step^[index a] a := by
  obtain ⟨m, hm, hsmall⟩ := sparse_cut hN
  obtain ⟨index, hi⟩ := cut_map m
  refine ⟨sources m, ?_, hsmall, index, ?_⟩
  · intro y hy
    have h := mem_Icc.mp (mem_filter.mp hy).1
    exact mem_Ico.mpr ⟨h.1, h.2.trans_lt (mem_Ico.mp hm).2⟩
  · intro a ha
    have h := mem_Icc.mp ha
    exact hi a (mem_Icc.mpr ⟨h.1, h.2.trans (mem_Ico.mp hm).1⟩)

/-- Exceeding the logarithmic bound forces an actual meeting at an integer below 2N. -/
theorem pair_meets_before_double {N : ℕ} (hN : 0 < N) {A : Finset ℕ}
    (hA : A ⊆ Icc 1 N) (hbig : widthBound N < A.card) :
    ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ ∃ i j : ℕ,
      step^[i] a = step^[j] b ∧ step^[i] a < 2*N ∧ a+i < 2*N ∧ b+j < 2*N := by
  obtain ⟨T, hT, hsize, index, hi⟩ := early_cover hN
  obtain ⟨a, ha, b, hb, hne, he⟩ :=
    exists_ne_map_eq_of_card_lt_of_maps_to (f := fun a => step^[index a] a) (hsize.trans_lt hbig)
      (fun a ha => (hi a (hA ha)).1)
  have hval := (mem_Ico.mp (hT (hi a (hA ha)).1)).2
  have hbval := (mem_Ico.mp (hT (hi b (hA hb)).1)).2
  exact ⟨a, ha, b, hb, hne, index a, index b, he, hval,
    (hi a (hA ha)).2.trans_lt hval, (hi b (hA hb)).2.trans_lt hbval⟩

/-- For any cut, one of its sources is visited by a large fraction of a chosen family. -/
theorem concentrated_at_cut {m : ℕ} {A : Finset ℕ} (hA : A ⊆ Icc 1 m) (hne : A.Nonempty) :
    ∃ y ∈ sources m, ∃ B ⊆ A, A.card ≤ (sources m).card * B.card ∧
      ∀ b ∈ B, ∃ i : ℕ, step^[i] b = y ∧ b+i ≤ y := by
  obtain ⟨index, hi⟩ := cut_map m
  let source (a : ℕ) := step^[index a] a
  let fiber (y : ℕ) := A.filter (fun a => source a = y)
  have maps : Set.MapsTo source A (sources m) := fun a ha => (hi a (hA ha)).1
  have ht : (sources m).Nonempty := by
    obtain ⟨a, ha⟩ := hne
    exact ⟨source a, maps ha⟩
  obtain ⟨y, hy, hmax⟩ := exists_max_image (sources m) (fun x => (fiber x).card) ht
  refine ⟨y, hy, fiber y, filter_subset .., ?_, ?_⟩
  · calc
      A.card = ∑ x ∈ sources m, (fiber x).card := card_eq_sum_card_fiberwise maps
      _ ≤ ∑ _x ∈ sources m, (fiber y).card := sum_le_sum hmax
      _ = (sources m).card * (fiber y).card := by simp
  · intro b hb
    have h := mem_filter.mp hb
    refine ⟨index b, h.2, ?_⟩
    have low : b+index b ≤ source b := (hi b (hA h.1)).2
    rwa [← h.2]

theorem early_concentration {N H W : ℕ} {A : Finset ℕ} (hA : A ⊆ Icc 1 N) (hne : A.Nonempty)
    (cut : ∃ m ∈ Ico N H, (sources m).card ≤ W) :
    ∃ y ∈ Ico 1 H, ∃ B ⊆ A, A.card ≤ W * B.card ∧
      ∀ b ∈ B, ∃ i : ℕ, step^[i] b = y ∧ b+i ≤ y := by
  obtain ⟨m, hm, hw⟩ := cut
  have hsub : A ⊆ Icc 1 m := by
    intro a ha
    have h := mem_Icc.mp (hA ha)
    exact mem_Icc.mpr ⟨h.1, h.2.trans (mem_Ico.mp hm).1⟩
  obtain ⟨y, hy, B, hBA, hsize, hit⟩ := concentrated_at_cut hsub hne
  have h := mem_Icc.mp (mem_filter.mp hy).1
  exact ⟨y, mem_Ico.mpr ⟨h.1, h.2.trans_lt (mem_Ico.mp hm).2⟩, B, hBA,
    hsize.trans (Nat.mul_le_mul_right _ hw), hit⟩

/-- One integer y < 2N is hit by at least ceiling(|A| / widthBound N) distinct starts in A. -/
theorem common_meeting_before_double {N : ℕ} (hN : 0 < N) {A : Finset ℕ}
    (hA : A ⊆ Icc 1 N) (hne : A.Nonempty) :
    ∃ y ∈ Ico 1 (2*N), ∃ B ⊆ A, A.card ≤ widthBound N * B.card ∧
      ∀ b ∈ B, ∃ i : ℕ, step^[i] b = y ∧ b+i ≤ y :=
  early_concentration hA hne (sparse_cut hN)

/-- Two positive orbits meet if some forward iterates coincide. -/
@[expose] def Meets (a b : ℕ) : Prop := ∃ i j : ℕ, step^[i] a = step^[j] b

private theorem meets_trans {a b c : ℕ} : Meets a b → Meets b c → Meets a c := by
  rintro ⟨i, j, hij⟩ ⟨k, l, hkl⟩
  refine ⟨k+i, j+l, ?_⟩
  rw [iterate_add_apply, hij, ← iterate_add_apply, Nat.add_comm k j, iterate_add_apply, hkl,
    iterate_add_apply]

def orbitSetoid : Setoid ℕ where
  r := Meets
  iseqv := ⟨fun a => ⟨0, 0, rfl⟩,
    fun h => by obtain ⟨i, j, hij⟩ := h; exact ⟨j, i, hij.symm⟩,
    fun h1 h2 => meets_trans h1 h2⟩

def orbitClass (a : ℕ) : Quotient orbitSetoid := Quotient.mk orbitSetoid a

theorem orbitClass_eq_iff {a b : ℕ} : orbitClass a = orbitClass b ↔ Meets a b :=
  ⟨fun h => @Quotient.exact ℕ orbitSetoid a b h, fun h => @Quotient.sound ℕ orbitSetoid a b h⟩

/-- The number of actual equivalence classes represented by the starts 1,...,N. -/
noncomputable def classCount (N : ℕ) : ℕ := by
  classical
  exact ((Icc 1 N).image orbitClass).card

theorem classCount_le {N : ℕ} (hN : 0 < N) : classCount N ≤ widthBound N := by
  classical
  obtain ⟨T, hT, hsize, index, hi⟩ := early_cover hN
  have sub : (Icc 1 N).image orbitClass ⊆ T.image orbitClass := by
    intro c hc
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hc
    refine mem_image.mpr ⟨step^[index a] a, (hi a ha).1, ?_⟩
    exact orbitClass_eq_iff.mpr ⟨0, index a, rfl⟩
  exact (card_le_card sub).trans (card_image_le.trans hsize)

#print axioms sparse_cut
#print axioms early_cover
#print axioms pair_meets_before_double
#print axioms common_meeting_before_double
#print axioms orbitClass_eq_iff
#print axioms classCount_le

end Erdos414.OrbitWidth
