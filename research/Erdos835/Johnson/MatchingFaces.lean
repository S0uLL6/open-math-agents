import research.Erdos835.Johnson.VolumeGap
import Mathlib.Tactic.IntervalCases

/-! The strength 13 of the lower-layer design excludes every minimum
component, by testing all faces against an arbitrary perfect matching. -/

namespace Erdos835Links

open Finset
open OMA.R_Erdos835_erdos_835_variants_johnson_R2_H1_R1_H1_R1 (proper_counts)

abbrev PairIndex := Fin 15
abbrev MatchingMap := Ground 16 → PairIndex

def pairUnion (p : MatchingMap) (I : Finset PairIndex) : Finset (Ground 16) :=
  univ.filter (fun x => p x ∈ I)

noncomputable def fullPairs (p : MatchingMap) (T : Finset (Ground 16)) : Finset PairIndex := by
  classical
  exact univ.filter (fun i => ∀ x, p x = i → x ∈ T)

private theorem union_size (p : MatchingMap) (hp : Pairing p) (I : Finset PairIndex) :
    (pairUnion p I).card = 2*I.card := by
  rw [pairUnion, ← sum_card_fiberwise_eq_card_filter univ I p, sum_const_nat (fun i _ => hp i),Nat.mul_comm]

private theorem union_sub (p : MatchingMap) (T : Finset (Ground 16)) (I : Finset PairIndex) :
    pairUnion p I ⊆ T ↔ I ⊆ fullPairs p T := by
  constructor
  · intro h i hi
    refine mem_filter.mpr ⟨mem_univ _,fun x hx => h (mem_filter.mpr ⟨mem_univ _,hx ▸ hi⟩)⟩
  · intro h x hx
    exact (mem_filter.mp (h (mem_filter.mp hx).2)).2 x rfl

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

noncomputable def faceMoment (p : MatchingMap) (d : Paint 16) (l : Fin 17) (j : ℕ) : ℕ :=
  ∑ T ∈ faceBlocks d l, (fullPairs p T).card.choose j

private theorem face_moment_value (p : MatchingMap) (hp : Pairing p) (d : Paint 16)
    (hd : ProperFaces d) (l : Fin 17) (j : ℕ) (hj : j ≤ 6) :
    17 * faceMoment p d l j = (15 : ℕ).choose j * (30-2*j).choose (14-2*j) := by
  classical
  let H := (univ : Finset PairIndex).powersetCard j
  let F := faceBlocks d l
  have families (T : Finset (Ground 16)) :
      H.filter (fun I => pairUnion p I ⊆ T) = (fullPairs p T).powersetCard j := by
    ext I
    simp [H,mem_powersetCard,union_sub,and_comm]
  have moment : faceMoment p d l j = ∑ I ∈ H, (F.filter (pairUnion p I ⊆ ·)).card := calc
    _ = ∑ T ∈ F, ∑ I ∈ H, (if pairUnion p I ⊆ T then 1 else 0) := by
      apply sum_congr rfl
      intro T _
      rw [← sum_filter]
      simp [families]
    _ = ∑ I ∈ H, ∑ T ∈ F, (if pairUnion p I ⊆ T then 1 else 0) := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro I _
      rw [← sum_filter]
      simp
  rw [moment,mul_sum]
  have each (I : Finset PairIndex) (hI : I ∈ H) :
      17 * (F.filter (pairUnion p I ⊆ ·)).card = (30-2*j).choose (14-2*j) := by
    have card := (union_size p hp I).trans (congrArg (2*·) (mem_powersetCard.mp hI).2)
    simpa only [card] using face_incidence d hd l (pairUnion p I) (by omega)
  rw [sum_const_nat each,show H.card = (15 : ℕ).choose j by simp [H]]

noncomputable def matchingFaces (d : Paint 16) (l : Fin 17) (p : MatchingMap) (h : ℕ) :=
  (faceBlocks d l).filter (fun T => (fullPairs p T).card = h)

/-- Inclusion-exclusion through six pairs leaves the two extreme face types.
For every matching, their combined population is exactly 14835 for each label. -/
theorem matching_face_extremes_16 (p : MatchingMap) (hp : Pairing p) (d : Paint 16)
    (hd : ProperFaces d) (l : Fin 17) :
    (matchingFaces d l p 0).card + (matchingFaces d l p 7).card = 14835 := by
  classical
  let F := faceBlocks d l
  let h (T : Finset (Ground 16)) := (fullPairs p T).card
  have bound (T : Finset (Ground 16)) (ht : T ∈ F) : h T ≤ 7 := by
    have bd := card_le_card ((union_sub p T _).2 Subset.rfl)
    rw [union_size p hp,((mem_faceBlocks d l T).mp ht).1] at bd
    change 2*(h T) ≤ 14 at bd
    omega
  have atoms (v : ℕ) (hv : v ≤ 7) :
      (if v = 0 then 1 else 0) + (if v = 7 then 1 else 0) + v.choose 1 + v.choose 3 + v.choose 5 =
        v.choose 0 + v.choose 2 + v.choose 4 + v.choose 6 := by interval_cases v <;> decide
  have eq := sum_congr (s₂ := F) rfl (fun T ht => atoms (h T) (bound T ht))
  simp only [sum_add_distrib] at eq
  have cell (j : ℕ) : (∑ T ∈ F, (if h T = j then 1 else 0)) = (matchingFaces d l p j).card := by
    rw [← sum_filter]
    simp [F,h,matchingFaces]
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
  classical
  let F := matchingFaces d l p 7
  have recover (T : Finset (Ground 16)) (ht : T ∈ F) : pairUnion p (fullPairs p T) = T := by
    apply eq_of_subset_of_card_le ((union_sub p T _).2 Subset.rfl)
    obtain ⟨tf,seven⟩ := mem_filter.mp ht
    have rank := ((mem_faceBlocks d l T).mp tf).1
    rw [union_size p hp,seven,rank]
  have inj : Set.InjOn (fullPairs p) F := fun T ht S hs he =>
    (recover T ht).symm.trans ((congrArg (pairUnion p) he).trans (recover S hs))
  have sub : F.image (fullPairs p) ⊆ (univ : Finset PairIndex).powersetCard 7 := by
    intro J hj
    obtain ⟨T,ht,rfl⟩ := mem_image.mp hj
    exact mem_powersetCard.mpr ⟨subset_univ _,(mem_filter.mp ht).2⟩
  have le := card_le_card sub
  rw [card_image_of_injOn inj,card_powersetCard,card_univ,Fintype.card_fin] at le
  change F.card ≤ 6435 at le
  have sum := matching_face_extremes_16 p hp d hd l
  change _ + F.card = _ at sum
  omega

private theorem no_full_inj (p : MatchingMap) (hp : Pairing p) (T : Finset (Ground 16))
    (none : (fullPairs p T).card = 0) : Set.InjOn p T := by
  intro x hx y hy eq
  by_contra ne
  let fiber := (univ : Finset (Ground 16)).filter (fun z => p z = p x)
  have sub : ({x,y} : Finset _) ⊆ fiber := by
    rw [insert_subset_iff,singleton_subset_iff]
    exact ⟨mem_filter.mpr ⟨mem_univ _,rfl⟩,mem_filter.mpr ⟨mem_univ _,eq.symm⟩⟩
  have all : ({x,y} : Finset _) = fiber :=
    eq_of_subset_of_card_le sub (by rw [card_pair ne]; exact (hp (p x)).le)
  have whole : p x ∈ fullPairs p T := by
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    intro z hz
    have hf : z ∈ fiber := mem_filter.mpr ⟨mem_univ _,hz⟩
    rw [← all,mem_insert,mem_singleton] at hf
    rcases hf with rfl | rfl <;> assumption
  exact notMem_empty _ (card_eq_zero.mp none ▸ whole)

private theorem transversal_of_cover (p : MatchingMap) (A : Finset (Ground 16))
    (inj : Set.InjOn p A) (cover : A.image p = univ) : Transversal p A := by
  intro i
  have hi : i ∈ A.image p := cover ▸ mem_univ i
  obtain ⟨x,hx,eq⟩ := mem_image.mp hi
  apply card_eq_one.mpr
  refine ⟨x,eq_singleton_iff_unique_mem.mpr ⟨mem_filter.mpr ⟨hx,eq⟩,?_⟩⟩
  intro y hy
  exact inj (mem_filter.mp hy).1 hx ((mem_filter.mp hy).2.trans eq.symm)

/-- A fourteen-face hitting each pair at most once extends to a transversal. -/
theorem partial_transversal_extends_16 (p : MatchingMap) (hp : Pairing p) (T : Finset (Ground 16))
    (rank : T.card = 14) (none : (fullPairs p T).card = 0) :
    ∃ A : Finset (Ground 16), Transversal p A ∧ T ⊆ A := by
  have inj := no_full_inj p hp T none
  have size : (T.image p).card = 14 := (card_image_of_injOn inj).trans rank
  have rest : ((T.image p)ᶜ : Finset PairIndex).card = 1 := by rw [card_compl,Fintype.card_fin,size]
  obtain ⟨i,missing⟩ := card_eq_one.mp rest
  have absent : i ∉ T.image p := mem_compl.mp (by rw [missing]; exact mem_singleton_self _)
  have pos := card_pos.mp (show 0 < ((univ : Finset (Ground 16)).filter (fun x => p x = i)).card by rw [hp i]; decide)
  obtain ⟨x,hx⟩ := pos
  have px := (mem_filter.mp hx).2
  have fresh : x ∉ T := fun xt => absent (mem_image.mpr ⟨x,xt,px⟩)
  have image_eq : (insert x T).image p = univ := by
    rw [image_insert,px]
    ext j
    simp only [mem_insert,mem_univ,iff_true]
    by_cases jT : j ∈ T.image p
    · exact Or.inr jT
    · have jj := mem_compl.mpr jT
      rw [missing,mem_singleton] at jj
      exact Or.inl jj
  have image_inj : Set.InjOn p (↑(insert x T) : Set (Ground 16)) := by
    apply (card_image_iff).mp
    rw [image_eq,card_univ,Fintype.card_fin,card_insert_of_notMem fresh,rank]
  exact ⟨insert x T,transversal_of_cover p _ image_inj image_eq,subset_insert _ _⟩

/-- No full matching cube can lie in one vacancy graph of a proper global
face coloring. This applies before trying to orient the mixed flag graph. -/
theorem no_vacant_pair_cube_16 (d : Paint 16) (hd : ProperFaces d) (l : Fin 17)
    (Q : Finset (Finset (Ground 16))) (contains : Q ⊆ vacantBlocks d l) : ¬IsPairCube Q := by
  rintro ⟨p,hp,cube⟩
  have low := matching_face_lower_16 p hp d hd l
  obtain ⟨T,ht⟩ := card_pos.mp (show 0 < (matchingFaces d l p 0).card by omega)
  obtain ⟨tf,zero⟩ := mem_filter.mp ht
  have rank : T.card = 14 := ((mem_faceBlocks d l T).mp tf).1
  obtain ⟨A,ta,sub⟩ := partial_transversal_extends_16 p hp T rank zero
  obtain ⟨ra,va⟩ := (mem_vacantBlocks d l A).mp (contains ((cube A).2 ta))
  have inside := proper_faces_inside (k := 16) (by decide) d hd l A ra
  rw [if_pos va] at inside
  exact notMem_empty T (card_eq_zero.mp inside ▸ (mem_filter.mpr ⟨tf,sub⟩))

/-- Every nonempty bipartite single-label component in a genuine proper
face coloring has at least 49152 blocks at k=16. -/
theorem genuine_component_floor_16 (d : Paint 16) (hd : ProperFaces d)
    {l : Fin 17} {Q : Finset (Finset (Ground 16))} {s : Finset (Ground 16) → Bool}
    (fam : BipartiteVacantFamily d l Q s) (nonempty : Q.Nonempty) : 49152 ≤ Q.card := by
  rcases first_component_gap_16 d hd fam nonempty with small | large
  · exact False.elim (no_vacant_pair_cube_16 d hd l Q fam.contained (minimum_is_pair_cube_16 d hd fam small))
  · exact large

/-- Every root in an actual bipartite component has at least 8192 partners
whose component sign disagrees with the parity of ambient distance. -/
theorem genuine_error_floor_16 (d : Paint 16) (hd : ProperFaces d)
    {l : Fin 17} {Q : Finset (Finset (Ground 16))} {s : Finset (Ground 16) → Bool}
    (fam : BipartiteVacantFamily d l Q s) {A : Finset (Ground 16)} (aq : A ∈ Q) :
    8192 ≤ (distanceErrors Q s A).card := by
  have floor := genuine_component_floor_16 d hd fam ⟨A,aq⟩
  have row := distance_error_count (k := 16) (by decide) d hd l Q s fam A aq
  change Q.card = 32768 + 2*(distanceErrors Q s A).card at row
  omega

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
