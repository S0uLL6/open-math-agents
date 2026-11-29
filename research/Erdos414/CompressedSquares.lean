module

public import SparseSquares

@[expose] public section

open Finset Function

namespace Erdos414.OrbitWidth

/-- Choose the first sparse cut in the dyadic block. Its condition uses only divisor counts. -/
def selectedCut (N : ℕ) : ℕ :=
  if h : 0<N then Nat.find (sparse_cut h) else 0

private theorem selected_spec {N : ℕ} (hn : 0<N) :
    selectedCut N ∈ Ico N (2*N) ∧ (sources (selectedCut N)).card≤widthBound N := by
  simpa [selectedCut,hn] using Nat.find_spec (sparse_cut hn)

/-- The source of the first crossing from a given positive start at or below a cut. -/
def crossingVertex (m x : ℕ) : ℕ :=
  if ok : 0<x ∧ x≤m then step^[Nat.find (crosses ok.1 ok.2)] x else 0

private theorem crossing_in_sources {m x : ℕ} (hx : 0<x) (xm : x≤m) :
    crossingVertex m x ∈ sources m := by
  have ok := And.intro hx xm
  let i := Nat.find (crosses hx xm)
  have h := Nat.find_spec (crosses hx xm)
  have lower := iterate_lower hx i
  have : 0<step^[i] x := by omega
  simpa only [crossingVertex, dif_pos ok] using
    (show step^[i] x ∈ sources m from mem_filter.mpr ⟨mem_Icc.mpr ⟨this,h.1⟩,h.2⟩)

private theorem crossing_class {m x : ℕ} (hx : 0<x) (xm : x≤m) :
    orbitClass x = orbitClass (crossingVertex m x) := by
  rw [crossingVertex,dif_pos ⟨hx,xm⟩]
  exact orbitClass_eq_iff.mpr ⟨_,0,rfl⟩

/-- Keep the incoming link to a label only at its first appearance along a chain. -/
def firstChanges (label : ℕ → ℕ) (length : ℕ) : Finset ℕ :=
  (range length).filter fun i => label (i+1) ∉ (range (i+1)).image label

private theorem change_iff {label : ℕ → ℕ} {length i : ℕ} :
    i∈firstChanges label length ↔ i<length ∧ ∀ j∈range (i+1), label (i+1) ≠ label j := by
  constructor
  · intro hm
    obtain ⟨lt,fresh⟩ := mem_filter.mp hm
    exact ⟨mem_range.mp lt,fun j hj eq => fresh (mem_image.mpr ⟨j,hj,eq.symm⟩)⟩
  · rintro ⟨lt,fresh⟩
    refine mem_filter.mpr ⟨mem_range.mpr lt,?_⟩
    intro again
    obtain ⟨j,hj,eq⟩ := mem_image.mp again
    exact fresh j hj eq.symm

private theorem first_card {label : ℕ → ℕ} {length : ℕ} {S : Finset ℕ}
    (range_ok : ∀ i : ℕ, i≤length → label i∈S) : (firstChanges label length).card≤S.card := by
  apply card_le_card_of_injOn (fun i => label (i+1))
  · intro i hi
    exact range_ok _ (by have h := (change_iff.mp hi).1; omega)
  · intro i hi j hj eq
    rcases lt_trichotomy i j with less | same | greater
    · exact ((change_iff.mp hj).2 (i+1) (mem_range.mpr (by omega)) eq.symm).elim
    · exact same
    · exact ((change_iff.mp hi).2 (j+1) (mem_range.mpr (by omega)) eq).elim

private theorem compressed_chain {v label : ℕ → ℕ} {length : ℕ}
    (agree : ∀ i : ℕ, i≤length → ∀ j : ℕ, j≤length → label i=label j → orbitClass (v i)=orbitClass (v j))
    (pairs : ∀ i∈firstChanges label length, Meets (v i) (v (i+1))) :
    ∀ i : ℕ, i≤length → orbitClass (v i)=orbitClass (v 0) := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro limit
    cases i with
    | zero => rfl
    | succ i =>
      by_cases old : ∃ j∈range (i+1), label (i+1)=label j
      · obtain ⟨j,hj,eq⟩ := old
        have before := mem_range.mp hj
        exact (agree _ limit j (by omega) eq).trans (ih j before (by omega))
      · have keep : i∈firstChanges label length := change_iff.mpr ⟨by omega,
          fun j hj eq => old ⟨j,hj,eq⟩⟩
        exact (orbitClass_eq_iff.mpr (pairs i keep)).symm.trans (ih i (by omega) (by omega))

def parityVertex (k parity i : ℕ) := k*k+parity+2*i
def laterCut (k : ℕ) := selectedCut (4*(k*k))
def crossingLabel (k parity i : ℕ) := crossingVertex (laterCut k) (parityVertex k parity i)
def selectedSide (k parity : ℕ) :=
  (firstChanges (crossingLabel k parity) k).image (parityVertex k parity)
def selectedPairs (k : ℕ) := selectedSide k 0 ∪ selectedSide k 1

private theorem vertex_bounds {k b i : ℕ} (hk : 0<k) (hb : b≤1) (hi : i≤k) :
    0<parityVertex k b i ∧ parityVertex k b i≤laterCut k := by
  have sq : k≤k*k := by simpa only [pow_two] using Nat.le_self_pow (by decide : 2≠0) k
  have cut := (mem_Ico.mp (selected_spec (N:=4*(k*k)) (by omega)).1).1
  change 0<k*k+b+2*i ∧ k*k+b+2*i≤selectedCut (4*(k*k))
  omega

private theorem side_card {k b : ℕ} (hk : 0<k) (hb : b≤1) :
    (selectedSide k b).card ≤ widthBound (4*(k*k)) := by
  have pos := Nat.mul_pos hk hk
  have num := (selected_spec (N:=4*(k*k)) (by omega)).2
  apply card_image_le.trans (le_trans (first_card (S:=sources (laterCut k)) ?_) num)
  intro i hi
  have h := vertex_bounds hk hb hi
  exact crossing_in_sources h.1 h.2

theorem selected_pairs_card {k : ℕ} (hk : 0<k) :
    (selectedPairs k).card ≤ 2*widthBound (4*(k*k)) := by
  apply (card_union_le _ _).trans
  rw [two_mul]
  exact Nat.add_le_add (side_card hk (show 0≤1 by decide)) (side_card hk (show 1≤1 by decide))

private theorem side_flat {k b : ℕ} (hk : 0<k) (hb : b≤1)
    (tests : ∀ r∈selectedSide k b, Meets r (r+2)) :
    ∀ i : ℕ, i≤k → orbitClass (parityVertex k b i)=orbitClass (parityVertex k b 0) := by
  apply compressed_chain (label:=crossingLabel k b)
  · intro i hi j hj eq
    have vi := vertex_bounds hk hb hi
    have vj := vertex_bounds hk hb hj
    have equality : crossingVertex (laterCut k) (parityVertex k b i) =
        crossingVertex (laterCut k) (parityVertex k b j) := eq
    exact (crossing_class vi.1 vi.2).trans ((congrArg orbitClass equality).trans
      (crossing_class vj.1 vj.2).symm)
  · intro i keep
    have h := tests _ (mem_image.mpr ⟨i,keep,rfl⟩)
    have ident : parityVertex k b i + 2 = parityVertex k b (i+1) := by unfold parityVertex; omega
    rwa [←ident]

/-- Checking only the first appearances among the finite crossing labels suffices for the
entire square barrier. Each selected pair still has its two starts exactly two apart. -/
theorem selected_pairs_cover {k a : ℕ} (hk : 0<k) (ha : 0<a) (inside : a≤k*k)
    (tests : ∀ r∈selectedPairs k, Meets r (r+2)) : Meets a 1 := by
  have flat (b : ℕ) (hb : b≤1) := side_flat hk hb (fun r hr => tests r (by
    have cases : b=0 ∨ b=1 := by omega
    rcases cases with rfl | rfl
    · exact mem_union_left _ hr
    · exact mem_union_right _ hr))
  let band := (range (k*k+2*k+1)).filter fun r => k*k≤r ∧ r+2≤k*k+2*k
  have meet (r : ℕ) (hr : r∈band) : Meets r (r+2) := by
    obtain ⟨low,high⟩ := (mem_filter.mp hr).2
    let b := (r-k*k)%2
    let i := (r-k*k)/2
    have hb : b≤1 := by dsimp [b]; omega
    have hi : i+1≤k := by dsimp [i]; omega
    have first : r=parityVertex k b i := by dsimp [parityVertex,b,i]; omega
    have second : r+2=parityVertex k b (i+1) := by dsimp [parityVertex,b,i]; omega
    apply orbitClass_eq_iff.mp
    rw [second, first]
    exact (flat b hb i (by omega)).trans (flat b hb (i+1) hi).symm
  obtain ⟨Y, hY⟩ := finite_pair_bound band meet
  obtain ⟨i,_,j,_,eq,_⟩ := same_parity_square_barrier hk (Y:=max Y (k*k+2*k))
    (le_max_right ..) (fun r low high => pair_mono (le_max_left ..)
      (hY r (mem_filter.mpr ⟨mem_range.mpr (by omega),low,high⟩))) ha inside
  exact ⟨i,j,eq⟩

/-- The start of each band is a square, and consecutive stage exponents double. -/
def stageRoot (j : ℕ) := 2^(2^j)
def stageSquare (j : ℕ) := stageRoot j*stageRoot j
def stagePairs (j : ℕ) := selectedPairs (stageRoot j)
def stageThrough (J : ℕ) := (range (J+1)).biUnion stagePairs
def logarithmicTests (X : ℕ) := (stageThrough X).filter fun r => r≤X

private theorem stage_power (j : ℕ) : stageSquare j=2^(2*2^j) := by
  rw [stageSquare,stageRoot,←pow_add,two_mul]

private theorem log_stage (j : ℕ) : Nat.log 2 (stageSquare j)=2*2^j := by
  rw [stage_power,Nat.log_pow (by decide)]

private theorem stage_lower (j : ℕ) : j+1≤stageSquare j := by
  have square : stageRoot j ≤ stageSquare j := by
    simpa [stageSquare,pow_two] using Nat.le_self_pow (by decide : 2≠0) (stageRoot j)
  exact j.lt_two_pow_self.trans_le ((2^j).lt_two_pow_self.le.trans square)

private theorem stage_pair_lower {j r : ℕ} (hr : r∈stagePairs j) : stageSquare j≤r := by
  have lower {b : ℕ} (h : r∈selectedSide (stageRoot j) b) : stageSquare j≤r := by
    obtain ⟨i,_,eq⟩ := mem_image.mp h
    rw [←eq]
    dsimp [stageSquare,parityVertex]
    omega
  exact (mem_union.mp hr).elim lower lower

private theorem stage_card (j : ℕ) : (stagePairs j).card≤24*2^j := by
  have pos : 0<stageRoot j := Nat.pow_pos (by decide)
  apply (selected_pairs_card pos).trans
  have power : 2*(4*(stageRoot j*stageRoot j))=2^(2*2^j+3) := by
    change 2*(4*stageSquare j)=_
    rw [stage_power,pow_add]
    ring
  rw [widthBound,power,Nat.log_pow (by decide)]
  have nonzero := @Nat.one_le_two_pow j
  omega

private theorem stages_card (J : ℕ) : (stageThrough J).card≤48*2^J := by
  induction J with
  | zero =>
    simp only [stageThrough,pow_zero,mul_one]
    have small := stage_card 0
    simpa using (small.trans (show 24*2^0≤48 by decide))
  | succ J ih =>
    have expand : stageThrough (J+1)=stagePairs (J+1) ∪ stageThrough J := by
      simp only [stageThrough,range_add_one (n:=J+1),biUnion_insert]
    rw [expand]
    apply (card_union_le _ _).trans
    have bound := Nat.add_le_add (stage_card (J+1)) ih
    exact bound.trans (by rw [pow_succ]; omega)

theorem mem_logarithmicTests {r X : ℕ} :
    r∈logarithmicTests X ↔ r≤X ∧ ∃ j : ℕ, r∈stagePairs j := by
  constructor
  · intro h
    obtain ⟨bands,cap⟩ := mem_filter.mp h
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp bands
    exact ⟨cap,j,hj⟩
  · rintro ⟨cap,j,hj⟩
    have size := stage_lower j
    have low := stage_pair_lower hj
    exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨j,mem_range.mpr (by omega),hj⟩,cap⟩

/-- Only logarithmically many starting integers are selected, at every cutoff (X≥4). -/
theorem logarithmic_pair_count (X : ℕ) (large : 4≤X) :
    (logarithmicTests X).card≤24*Nat.log 2 X := by
  let eligible := (range (X+1)).filter fun j => stageSquare j≤X
  have witness : 0∈eligible := mem_filter.mpr ⟨by simp,large⟩
  have nonempty : eligible.Nonempty := ⟨_,witness⟩
  let J := eligible.max' nonempty
  have feas : J∈eligible := max'_mem ..
  have cut_le := (mem_filter.mp feas).2
  have cover : logarithmicTests X ⊆ stageThrough J := by
    intro r member
    obtain ⟨cap,j,hj⟩ := mem_logarithmicTests.mp member
    have low := stage_pair_lower hj
    have included : j∈eligible := mem_filter.mpr ⟨mem_range.mpr (by
      have size := stage_lower j; omega),low.trans cap⟩
    exact mem_biUnion.mpr ⟨j,mem_range.mpr (Nat.lt_succ_of_le (le_max' _ _ included)),hj⟩
  calc
    _ ≤ (stageThrough J).card := card_le_card cover
    _ ≤ 48*2^J := stages_card J
    _ = 24*Nat.log 2 (stageSquare J) := by rw [log_stage]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.log_mono_right cut_le)

/-- The full registered tail is equivalent to the selected distance-two pairs.
Their selection uses only finite orbit segments and integer arithmetic. -/
theorem registered_iff_logarithmic_pairs :
    (∀ n : ℕ, 200<n → Meets n 1) ↔
      (∀ j : ℕ, ∀ r∈stagePairs j, Meets r (r+2)) := by
  constructor
  · intro all j r hr
    have low := stage_pair_lower hr
    have size := stage_lower j
    have main (x : ℕ) (hx : 0<x) : orbitClass x=orbitClass 1 := by
      have high := iterate_lower hx 201
      obtain ⟨i,k,eq⟩ := all (step^[201] x) (by omega)
      exact orbitClass_eq_iff.mpr ⟨i+201,k,(iterate_add_apply step i 201 x).trans eq⟩
    exact orbitClass_eq_iff.mp ((main r (by omega)).trans (main (r+2) (by omega)).symm)
  · intro tests n hn
    have inside : n≤stageSquare n := (Nat.le_succ n).trans (stage_lower n)
    exact selected_pairs_cover (k:=stageRoot n) (Nat.pow_pos (by decide)) (by omega : 0<n)
      inside (tests n)

/-- Success at arbitrarily late stages suffices. Conversely a single unmerged start would
force a failing selected pair at every later stage whose square exceeds that start. -/
theorem registered_iff_unbounded_selected_success :
    (∀ n : ℕ, 200<n → Meets n 1) ↔
      (∀ B : ℕ, ∃ j : ℕ, B≤j ∧ ∀ r∈stagePairs j, Meets r (r+2)) := by
  constructor
  · intro all B
    exact ⟨B,le_rfl,registered_iff_logarithmic_pairs.mp all B⟩
  · intro successes n hn
    obtain ⟨j,large,hj⟩ := successes n
    have inside := large.trans ((Nat.le_succ j).trans (stage_lower j))
    exact selected_pairs_cover (k:=stageRoot j) (Nat.pow_pos (by decide)) (by omega : 0<n) inside hj

#print axioms registered_iff_unbounded_selected_success
#print axioms logarithmic_pair_count
#print axioms registered_iff_logarithmic_pairs
#print axioms selected_pairs_cover
#print axioms selected_pairs_card

end Erdos414.OrbitWidth
