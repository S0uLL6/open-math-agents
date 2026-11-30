import research.Erdos835.Johnson.ExchangeDefects
import research.Erdos835.Johnson.MatchingOccupancy

namespace Erdos835Links

open Finset

private theorem exchange_matching_map_16 {A : Finset (Ground 16)} (a15 : A.card=15)
    (mate : ↥A ≃ ↥(Aᶜ : Finset (Ground 16))) :
    ∃ p : MatchingMap, Pairing p ∧ ∀ B : Finset (Ground 16),
      Transversal p B ↔ ∀ x : ↥A, x.val ∈ B ↔ (mate x).val ∉ B := by
  classical
  let idx : ↥A ≃ Fin 15 := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,a15])
  let p (v : Ground 16) : Fin 15 :=
    if h : v ∈ A then idx ⟨v,h⟩ else idx (mate.symm ⟨v,mem_compl.mpr h⟩)
  have fresh (x : ↥A) : (mate x).val ∉ A := mem_compl.mp (mate x).property
  have distinct (x : ↥A) : x.val ≠ (mate x).val := fun e => fresh x (e ▸ x.property)
  have pair (x : ↥A) (v : Ground 16) : p v = idx x ↔ v=x.val ∨ v=(mate x).val := by
    by_cases hv : v∈A
    · simp only [p,dif_pos hv,idx.apply_eq_iff_eq]
      constructor
      · intro e; exact Or.inl (congrArg Subtype.val e)
      · rintro (e|e)
        · exact Subtype.ext e
        · exact False.elim (fresh x (e ▸ hv))
    · simp only [p,dif_neg hv,idx.apply_eq_iff_eq]
      let w : ↥(Aᶜ : Finset (Ground 16)) := ⟨v,mem_compl.mpr hv⟩
      change mate.symm w=x ↔ _
      constructor
      · intro e
        exact Or.inr (congrArg Subtype.val ((mate.apply_symm_apply w).symm.trans (congrArg mate e)))
      · rintro (e|e)
        · exact False.elim (hv (e ▸ x.property))
        · exact mate.injective ((mate.apply_symm_apply w).trans (Subtype.ext e))
  refine ⟨p,?_,?_⟩
  · intro i
    obtain ⟨x,rfl⟩ := idx.surjective i
    have e : univ.filter (fun v => p v = idx x) = {x.val,(mate x).val} := by
      ext v; simp [pair]
    rw [e,card_pair (distinct x)]
  · intro B
    have char (x : ↥A) :
        (B.filter (fun v => p v = idx x)).card=1 ↔ (x.val ∈ B ↔ (mate x).val ∉ B) := by
      have e : B.filter (fun v => p v = idx x) =
          ({x.val,(mate x).val} : Finset _).filter (· ∈ B) := by
        ext v; simp [pair,and_comm]
      rw [e]
      by_cases h1 : x.val∈B <;> by_cases h2 : (mate x).val∈B <;>
        simp [filter_insert,filter_singleton,h1,h2,distinct x]
    constructor
    · intro h x; exact (char x).mp (h (idx x))
    · intro h i
      obtain ⟨x,rfl⟩ := idx.surjective i
      exact (char x).mpr (h x)

private theorem coincidence_card_16 (d : Paint 16) (hd : ProperFaces d)
    {l : Fin 17} {Q : Finset (Finset (Ground 16))} {s : Finset (Ground 16) → Bool}
    (fam : BipartiteVacantFamily d l Q s) (size : Q.card=49152)
    {A : Finset (Ground 16)} (aq : A ∈ Q) {x y : Ground 16} (xa : x∈A) (ya : y∉A)
    (cq : insert y (A.erase x) ∈ Q) (opp : s A ≠ s (insert y (A.erase x))) :
    (Q.filter (fun B => x∈B ↔ y∈B)).card≤16384 := by
  let C := insert y (A.erase x)
  have part : Q.filter (fun B => x∈B ↔ y∈B) ⊆ distanceErrors Q s A ∪ distanceErrors Q s C := by
    intro B hb
    obtain ⟨bq,same⟩ := mem_filter.mp hb
    have xor := (exchange_error_xor Q s xa ya bq opp).mpr same
    change ¬(B∈distanceErrors Q s A ↔ B∈distanceErrors Q s C) at xor
    simp only [mem_union]
    tauto
  have ub := (card_le_card part).trans (card_union_le _ _)
  have ea := distance_error_count (by decide) d hd l Q s fam A aq
  have eb := distance_error_count (by decide) d hd l Q s fam C cq
  norm_num at ea eb
  omega

set_option maxRecDepth 6000 in
open Classical in
/-- The case of equality in the first support gap is impossible for a
genuine vacancy component at the first registered parameter. -/
theorem first_gap_size_excluded_16 (d : Paint 16) (hd : ProperFaces d)
    {l : Fin 17} {Q : Finset (Finset (Ground 16))} {s : Finset (Ground 16) → Bool}
    (fam : BipartiteVacantFamily d l Q s) : Q.card ≠ 49152 := by
  classical
  intro size
  obtain ⟨A,aq⟩ := card_pos.mp (show 0<Q.card by omega)
  have a15 : A.card=15 := ((mem_vacantBlocks d l A).mp (fam.contained aq)).1
  obtain ⟨mate,sw⟩ := root_exchange_matching_16 d hd fam aq
  obtain ⟨p,hp,trans⟩ := exchange_matching_map_16 a15 mate
  let V := Q.filter (Transversal p)
  let N := Q.filter (fun B => ¬Transversal p B)
  let D := (Finset.univ : Finset ↥A).filter
    (fun x => ∃ B ∈ Q, x.val ∈ B ↔ (mate x).val ∈ B)
  let S (B : Finset (Ground 16)) := (Finset.univ : Finset ↥A).filter
    (fun x => x.val ∈ B ↔ (mate x).val ∈ B)
  let T (x : ↥A) := Q.filter (fun B => x.val ∈ B ↔ (mate x).val ∈ B)
  have nontrans (B : Finset (Ground 16)) (bn : B ∈ N) : 2≤(S B).card := by
    obtain ⟨bq,bad⟩ := mem_filter.mp bn
    have b15 : B.card=15 := ((mem_vacantBlocks d l B).mp (fam.contained bq)).1
    have positive : 0 < (S B).card := by
      by_contra! zero
      have none : S B = ∅ := card_eq_zero.mp (by omega)
      apply bad
      apply (trans B).mpr
      intro x
      by_contra! he
      have coincident : x.val∈B ↔ (mate x).val∈B := by tauto
      have seen : x ∈ S B := mem_filter.mpr ⟨mem_univ _,coincident⟩
      rw [none] at seen
      exact notMem_empty _ seen
    have h := coincidence_count_matching_16 a15 b15 mate
    change (S B).card=_ at h
    omega
  have upper (x : ↥A) :
      (T x).card≤if x∈D then 16384 else 0 := by
    by_cases m : x∈D
    · rw [if_pos m]
      exact coincidence_card_16 d hd fam size aq x.property (mem_compl.mp (mate x).property)
        (sw x).1 (sw x).2
    · rw [if_neg m]
      apply Nat.le_of_eq
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro B hB
      exact m (mem_filter.mpr ⟨mem_univ _,B,(mem_filter.mp hB).1,(mem_filter.mp hB).2⟩)
  have identity : (∑ B ∈ Q, (S B).card) = ∑ x : ↥A, (T x).card := by
    calc
      _ = ∑ B ∈ Q, ∑ x : ↥A, if (x.val ∈ B ↔ (mate x).val ∈ B) then (1 : ℕ) else 0 :=
        sum_congr rfl (fun _ _ => natCast_card_filter (R:=ℕ) _ _)
      _ = ∑ x : ↥A, ∑ B ∈ Q, if (x.val ∈ B ↔ (mate x).val ∈ B) then (1 : ℕ) else 0 :=
        sum_comm
      _ = _ := sum_congr rfl (fun _ _ => (natCast_card_filter (R:=ℕ) _ _).symm)
  have lo : 2*N.card ≤ ∑ B ∈ Q, (S B).card := by
    have a : (∑ B ∈ N, (2:ℕ)) ≤ ∑ B ∈ N, (S B).card := sum_le_sum nontrans
    have b : (∑ B ∈ N, (S B).card) ≤ ∑ B ∈ Q, (S B).card :=
      sum_le_sum_of_subset (filter_subset _ _)
    simpa [Nat.mul_comm] using a.trans b
  have hi : (∑ x : ↥A, (T x).card) ≤ 65536 := by
    have h := sum_le_sum (s:=(univ : Finset ↥A)) (fun x _ => upper x)
    rw [← sum_filter,show (univ : Finset ↥A).filter (·∈D)=D by ext z; simp] at h
    have lim := first_gap_defective_degree_16 d hd fam size aq mate sw
    change D.card≤4 at lim
    change (∑ x : ↥A, (T x).card) ≤ ∑ x ∈ D, 16384 at h
    simpa using h.trans (by simp; omega)
  have equal : V.card+N.card=Q.card := Q.card_filter_add_card_filter_not (Transversal p)
  have does : V ⊆ (vacantBlocks d l).filter (Transversal p) := by
    intro B hb
    obtain ⟨bq,btrans⟩ := mem_filter.mp hb
    exact mem_filter.mpr ⟨fam.contained bq,btrans⟩
  have cap := (card_le_card does).trans (vacancy_transversal_cap_16 p hp d hd l)
  rw [identity] at lo
  omega

theorem genuine_component_strict_floor_16 (d : Paint 16) (hd : ProperFaces d)
    {l : Fin 17} {Q : Finset (Finset (Ground 16))} {s : Finset (Ground 16) → Bool}
    (fam : BipartiteVacantFamily d l Q s) (nonempty : Q.Nonempty) : 49152 < Q.card :=
  lt_of_le_of_ne (genuine_component_floor_16 d hd fam nonempty)
    (Ne.symm (first_gap_size_excluded_16 d hd fam))

theorem genuine_component_floor_49156 (d : Paint 16) (hd : ProperFaces d)
    {l : Fin 17} {Q : Finset (Finset (Ground 16))} {s : Finset (Ground 16) → Bool}
    (fam : BipartiteVacantFamily d l Q s) (nonempty : Q.Nonempty) : 49156 ≤ Q.card := by
  have strict := genuine_component_strict_floor_16 d hd fam nonempty
  have quarter := component_point_quarter (by decide) (by decide) d hd l Q s fam (0 : Ground 16)
  omega

theorem genuine_error_floor_8194 (d : Paint 16) (hd : ProperFaces d)
    {l : Fin 17} {Q : Finset (Finset (Ground 16))} {s : Finset (Ground 16) → Bool}
    (fam : BipartiteVacantFamily d l Q s) {A : Finset (Ground 16)} (aq : A∈Q) :
    8194 ≤ (distanceErrors Q s A).card := by
  have lower := genuine_component_floor_49156 d hd fam ⟨A,aq⟩
  have errors := distance_error_count (by decide) d hd l Q s fam A aq
  norm_num at errors
  omega

#print axioms genuine_component_floor_49156
#print axioms genuine_error_floor_8194
#print axioms first_gap_size_excluded_16
#print axioms genuine_component_strict_floor_16

end Erdos835Links
