import research.Erdos835.Johnson.GeneralMatchingFaces
import Mathlib.Tactic.IntervalCases

/-! The strength 13 of the lower-layer design excludes every minimum
component, by testing all faces against an arbitrary perfect matching. -/

namespace Erdos835Links

open Finset
open OMA.R_Erdos835_erdos_835_variants_johnson_R2_H1_R1_H1_R1 (proper_counts)

abbrev PairIndex := PairIndexAt 16
abbrev MatchingMap := MatchingMapAt 16
abbrev pairUnion : MatchingMap → Finset PairIndex → Finset (Ground 16) := pairUnionAt
noncomputable abbrev fullPairs : MatchingMap → Finset (Ground 16) → Finset PairIndex := fullPairsAt

private theorem face_incidence (d : Paint 16) (hd : ProperFaces d) (l : Fin 17)
    (T : Finset (Ground 16)) (ht : T.card ≤ 13) :
    17 * ((faceBlocks d l).filter (T ⊆ ·)).card = (30-T.card).choose (14-T.card) := by
  let U := ((univ : Finset (Ground 16)).powersetCard 14).filter (T ⊆ ·)
  have same (j : Fin 17) : ((faceBlocks d j).filter (T ⊆ ·)).card =
      ((faceBlocks d l).filter (T ⊆ ·)).card := by
    apply proper_counts (k := 14) (fun B hb => ((mem_faceBlocks d j B).mp hb).1)
      (fun B hb => ((mem_faceBlocks d l B).mp hb).1) _ T (by omega)
    intro R hr
    exact (proper_faces_cover (k := 16) (by decide) d hd j R hr).trans
      (proper_faces_cover (k := 16) (by decide) d hd l R hr).symm
  have eq (j : Fin 17) : U.filter (fun B => d B = j) = (faceBlocks d j).filter (T ⊆ ·) := by
    ext B
    simp [U,mem_powersetCard,and_left_comm,and_comm,and_assoc]
  have total := sum_card_fiberwise_eq_card_filter U (univ : Finset (Fin 17)) d
  simp only [mem_univ,eq,filter_true] at total
  rw [sum_const_nat (fun j _ => same j),card_univ,Fintype.card_fin] at total
  rw [total]
  change ((univ.powersetCard 14).filter (T ⊆ ·)).card = _
  rw [card_filter_powersetCard_subset T _ _ (subset_univ _) (by omega),card_univ,Fintype.card_fin]

noncomputable abbrev faceMoment : MatchingMap → Paint 16 → Fin 17 → ℕ → ℕ := faceMomentAt

private theorem face_moment_value (p : MatchingMap) (hp : Pairing p) (d : Paint 16)
    (hd : ProperFaces d) (l : Fin 17) (j : ℕ) (hj : j ≤ 6) :
    17 * faceMoment p d l j = (15 : ℕ).choose j * (30-2*j).choose (14-2*j) := by
  classical
  let H := (univ : Finset PairIndex).powersetCard j
  let F := faceBlocks d l
  rw [faceMoment,expand_moment_at,mul_sum]
  have each (I : Finset PairIndex) (hI : I ∈ H) :
      17 * (F.filter (pairUnion p I ⊆ ·)).card = (30-2*j).choose (14-2*j) := by
    have card := (union_size_at p hp I).trans (congrArg (2*·) (mem_powersetCard.mp hI).2)
    have size : (pairUnionAt p I).card ≤ 13 := by omega
    simpa only [card] using face_incidence d hd l (pairUnionAt p I) size
  rw [sum_const_nat each,show H.card = (15 : ℕ).choose j by simp [H]]

noncomputable abbrev matchingFaces : Paint 16 → Fin 17 → MatchingMap → ℕ → Finset (Finset (Ground 16)) :=
  matchingFacesAt

/-- Inclusion-exclusion through six pairs leaves the two extreme face types.
For every matching, their combined population is exactly 14835 for each label. -/
theorem matching_face_extremes_16 (p : MatchingMap) (hp : Pairing p) (d : Paint 16)
    (hd : ProperFaces d) (l : Fin 17) :
    (matchingFaces d l p 0).card + (matchingFaces d l p 7).card = 14835 := by
  classical
  let F := faceBlocks d l
  let h (T : Finset (Ground 16)) := (fullPairs p T).card
  have bound (T : Finset (Ground 16)) (ht : T ∈ F) : h T ≤ 7 := by
    have bd := card_le_card ((union_sub_at p T _).2 Subset.rfl)
    rw [union_size_at p hp,((mem_faceBlocks d l T).mp ht).1] at bd
    change 2*(h T) ≤ 14 at bd
    omega
  have atoms (v : ℕ) (hv : v ≤ 7) :
      (if v = 0 then 1 else 0) + (if v = 7 then 1 else 0) + v.choose 1 + v.choose 3 + v.choose 5 =
        v.choose 0 + v.choose 2 + v.choose 4 + v.choose 6 := by interval_cases v <;> decide
  have eq := sum_congr (s₂ := F) rfl (fun T ht => atoms (h T) (bound T ht))
  simp only [sum_add_distrib] at eq
  have cell (j : ℕ) : (∑ T ∈ F, (if h T = j then 1 else 0)) = (matchingFaces d l p j).card := by
    rw [← sum_filter]
    simp [F,h,matchingFaces,matchingFacesAt]
  rw [cell 0,cell 7] at eq
  change _ + faceMoment p d l 1 + faceMoment p d l 3 + faceMoment p d l 5 =
      faceMoment p d l 0 + faceMoment p d l 2 + faceMoment p d l 4 + faceMoment p d l 6 at eq
  have a := face_moment_value p hp d hd l 0 (by decide)
  have b := face_moment_value p hp d hd l 1 (by decide)
  have c := face_moment_value p hp d hd l 2 (by decide)
  have e := face_moment_value p hp d hd l 3 (by decide)
  have f := face_moment_value p hp d hd l 4 (by decide)
  have g := face_moment_value p hp d hd l 5 (by decide)
  have z := face_moment_value p hp d hd l 6 (by decide)
  norm_num [Nat.choose_eq_descFactorial_div_factorial,Nat.descFactorial,Nat.factorial] at a b c e f g z
  omega

/-- The upper extreme injects into the 6435 seven-element index sets. -/
theorem matching_face_lower_16 (p : MatchingMap) (hp : Pairing p) (d : Paint 16)
    (hd : ProperFaces d) (l : Fin 17) : 8400 ≤ (matchingFaces d l p 0).card := by
  have upper : (matchingFaces d l p 7).card ≤ 6435 :=
    complete_faces_bound (k := 16) (r := 7) (by decide) p hp d l
  have sum := matching_face_extremes_16 p hp d hd l
  omega

theorem partial_transversal_extends_16 (p : MatchingMap) (hp : Pairing p) (T : Finset (Ground 16))
    (rank : T.card = 14) (none : (fullPairs p T).card = 0) :
    ∃ A : Finset (Ground 16), Transversal p A ∧ T ⊆ A :=
  partial_transversal_extends (k := 16) (by decide) p hp T rank none

theorem no_vacant_pair_cube_16 (d : Paint 16) (hd : ProperFaces d) (l : Fin 17)
    (Q : Finset (Finset (Ground 16))) (contains : Q ⊆ vacantBlocks d l) : ¬IsPairCube Q :=
  no_vacant_pair_cube (k := 16) (r := 7) (by decide) (by decide) (by decide) d hd l Q contains

theorem genuine_component_floor_16 (d : Paint 16) (hd : ProperFaces d)
    {l : Fin 17} {Q : Finset (Finset (Ground 16))} {s : Finset (Ground 16) → Bool}
    (fam : BipartiteVacantFamily d l Q s) (nonempty : Q.Nonempty) : 49152 ≤ Q.card :=
  genuine_component_floor (k := 16) (by decide) (by decide) d hd fam nonempty

theorem genuine_error_floor_16 (d : Paint 16) (hd : ProperFaces d)
    {l : Fin 17} {Q : Finset (Finset (Ground 16))} {s : Finset (Ground 16) → Bool}
    (fam : BipartiteVacantFamily d l Q s) {A : Finset (Ground 16)} (aq : A ∈ Q) :
    8192 ≤ (distanceErrors Q s A).card :=
  genuine_error_floor (k := 16) (by decide) (by decide) d hd fam aq

/-- Assuming the published spectrum below twice the minimum, a full component
partition of one vacancy color has at most 370 members. -/
theorem component_count_with_spectrum_16 (d : Paint 16) (hd : ProperFaces d) (l : Fin 17)
    (parts : Finset (Finset (Finset (Ground 16))))
    (valid : ∀ Q ∈ parts, Q.Nonempty ∧ ∃ s, BipartiteVacantFamily d l Q s)
    (total : ∑ Q ∈ parts, Q.card = 18249120)
    (spectrum : ∀ Q ∈ parts, Q.card < 65536 → ∃ e : ℕ, Q.card + 2^e = 65536) :
    parts.card ≤ 370 := by
  obtain ⟨R,hr,large,_⟩ := large_exception_from_spectrum_16 parts (#·) total spectrum
  have lower (Q : Finset (Finset (Ground 16))) (hq : Q ∈ parts.erase R) : 49152 ≤ Q.card := by
    obtain ⟨nn,_,fam⟩ := valid Q (mem_of_mem_erase hq)
    exact genuine_component_floor_16 d hd fam nn
  have bd : (parts.erase R).card * 49152 ≤ ∑ Q ∈ parts.erase R, Q.card := calc
    _ = ∑ _Q ∈ parts.erase R, 49152 := by simp
    _ ≤ _ := sum_le_sum lower
  rw [card_erase_of_mem hr] at bd
  have sum := sum_erase_add parts (fun Q : Finset (Finset (Ground 16)) => Q.card) hr
  rw [total] at sum
  omega

#print axioms matching_face_extremes_16
#print axioms matching_face_lower_16
#print axioms partial_transversal_extends_16
#print axioms no_vacant_pair_cube_16
#print axioms genuine_component_floor_16
#print axioms genuine_error_floor_16
#print axioms component_count_with_spectrum_16

end Erdos835Links
