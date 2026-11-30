import research.Erdos835.Johnson.MinimumCubes
import research.Erdos835.Johnson.OverlapPoints

/-! A defect in one point exchange forces an entire two-point section into
the combined discrepancy sets of the two roots. This proves the first
trade-volume gap in the present case without assuming a spectrum theorem. -/

namespace Erdos835Links

open Finset
open OMA.R_Erdos835_erdos_835_variants_johnson_R2_H1_R1_H1_R1 (trade_trace)

theorem vacancy_every_trace {k : ℕ} (hk : 3 ≤ k) (d : Paint k) (hd : ProperFaces d)
    {l : Fin (k+1)} {Q : Finset (Finset (Ground k))} {s : Finset (Ground k) → Bool}
    (fam : BipartiteVacantFamily d l Q s) {A : Finset (Ground k)} (aQ : A ∈ Q)
    (I : Finset (Ground k)) (sub : I ⊆ A) : ∃ B ∈ Q, A ∩ B = I := by
  classical
  let F := Q.filter (fun B => s B = true)
  let G := Q.filter (fun B => s B = false)
  have rank (b : Bool) (B : Finset (Ground k)) (hb : B ∈ Q.filter (fun X => s X = b)) :
      B.card = k-1 := ((mem_vacantBlocks d l B).mp (fam.contained (mem_filter.mp hb).1)).1
  have bal (T : Finset (Ground k)) (hT : T.card = k-1-1) :
      (F.filter (T ⊆ ·)).card = (G.filter (T ⊆ ·)).card :=
    vacant_family_balance hk d hd l Q s fam T (by omega)
  have hA := ((mem_vacantBlocks d l A).mp (fam.contained aQ)).1
  have signed := trade_trace (rank true) (rank false) bal A I hA sub
  by_contra! miss
  have empty (b : Bool) : ((Q.filter (fun B => s B = b)).filter (fun B => A ∩ B = I)) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro B hb
    obtain ⟨hB,hi⟩ := mem_filter.mp hb
    exact miss B (mem_filter.mp hB).1 hi
  rw [empty true,empty false] at signed
  have nz : (-1 : ℤ)^(k-1-I.card) ≠ 0 := pow_ne_zero _ (by decide)
  cases hs : s A <;> simp [mem_filter,aQ,hs,nz,Ne.symm nz] at signed

/-- Inside any occupied section T, a root B realizes all traces on B minus T.
In particular a nonempty two-point section has at least 8192 blocks at k=16. -/
theorem section_minimum {k : ℕ} (hk : 3 ≤ k) (d : Paint k) (hd : ProperFaces d)
    {l : Fin (k+1)} {Q : Finset (Finset (Ground k))} {s : Finset (Ground k) → Bool}
    (fam : BipartiteVacantFamily d l Q s) {B : Finset (Ground k)} (bQ : B ∈ Q)
    (T : Finset (Ground k)) (sub : T ⊆ B) : 2^(B.card-T.card) ≤ (Q.filter (T ⊆ ·)).card := by
  classical
  let P := Q.filter (T ⊆ ·)
  let trace (C : Finset (Ground k)) := (B ∩ C) \ T
  have all_traces : (B \ T).powerset ⊆ P.image trace := by
    intro J hj
    have ju := mem_powerset.mp hj
    have jb : J ⊆ B := fun _ hh => (mem_sdiff.mp (ju hh)).1
    obtain ⟨C,hc,eq⟩ := vacancy_every_trace hk d hd fam bQ (J ∪ T) (union_subset jb sub)
    have tc : T ⊆ C := by
      intro x hx
      exact (mem_inter.mp (eq.symm ▸ mem_union_right J hx)).2
    refine mem_image.mpr ⟨C,mem_filter.mpr ⟨hc,tc⟩,?_⟩
    change (B ∩ C) \ T = J
    rw [eq]
    ext z
    have jt : z ∈ J → z ∉ T := fun h => (mem_sdiff.mp (ju h)).2
    simp only [mem_sdiff,mem_union]
    tauto
  have bd := (card_le_card all_traces).trans card_image_le
  rw [card_powerset,card_sdiff_of_subset sub] at bd
  exact bd

theorem many_coincident {k : ℕ} (hk : 3 ≤ k) (ho : Odd (k+1)) (d : Paint k) (hd : ProperFaces d)
    {l : Fin (k+1)} {Q : Finset (Finset (Ground k))} {s : Finset (Ground k) → Bool}
    (fam : BipartiteVacantFamily d l Q s) (x y : Ground k) (ne : x ≠ y)
    {B : Finset (Ground k)} (bq : B ∈ Q) (same : x ∈ B ↔ y ∈ B) :
    2 * 2^(k-1-2) ≤ (Q.filter (fun C => x ∈ C ↔ y ∈ C)).card := by
  have closed (C : Finset (Ground k)) (hc : C ∈ Q) : Cᶜ ∈ Q :=
    (vacant_component_obstruction hk ho d hd l Q s fam C hc).1
  have exists_both : ∃ C ∈ Q, x ∈ C ∧ y ∈ C := by
    by_cases h : x ∈ B
    · exact ⟨B,bq,h,same.mp h⟩
    · exact ⟨Bᶜ,closed B bq,mem_compl.mpr h,mem_compl.mpr (fun yy => h (same.mpr yy))⟩
  obtain ⟨C,hc,hx,hy⟩ := exists_both
  have pair_sub : ({x,y} : Finset _) ⊆ C := by rw [insert_subset_iff,singleton_subset_iff]; exact ⟨hx,hy⟩
  have rank : C.card = k-1 := ((mem_vacantBlocks d l C).mp (fam.contained hc)).1
  have both := section_minimum hk d hd fam hc {x,y} pair_sub
  simp only [rank,card_pair ne,insert_subset_iff,singleton_subset_iff] at both
  let yes := Q.filter (fun A => x ∈ A ∧ y ∈ A)
  let no := Q.filter (fun A => x ∉ A ∧ y ∉ A)
  have eql : yes.card = no.card := (two_point_cells Q closed x y).1
  have eq : Q.filter (fun C => x ∈ C ↔ y ∈ C) = yes ∪ no := by
    ext C
    simp only [yes,no,mem_filter,mem_union]
    tauto
  have disj : Disjoint yes no := disjoint_left.mpr (fun _ hh nn => (mem_filter.mp nn).2.1 (mem_filter.mp hh).2.1)
  rw [eq,card_union_of_disjoint disj,← eql]
  change 2^(k-1-2) ≤ yes.card at both
  omega

/-- If one member has identical membership on the two points of an adjacent
exchange, the support size exceeds the minimum by at least a half of the minimum. -/
theorem defective_exchange_bound {k : ℕ} (hk : 3 ≤ k) (ho : Odd (k+1)) (d : Paint k) (hd : ProperFaces d)
    {l : Fin (k+1)} {Q : Finset (Finset (Ground k))} {s : Finset (Ground k) → Bool}
    (fam : BipartiteVacantFamily d l Q s) {A : Finset (Ground k)} (aq : A ∈ Q)
    {x y : Ground k} (xa : x ∈ A) (ya : y ∉ A)
    (cq : insert y (A.erase x) ∈ Q) (ac : s A ≠ s (insert y (A.erase x)))
    {B : Finset (Ground k)} (bq : B ∈ Q) (same : x ∈ B ↔ y ∈ B) : 2^(k-1) + 2 * 2^(k-1-2) ≤ Q.card := by
  let C := insert y (A.erase x)
  have num := many_coincident hk ho d hd fam x y (fun h => ya (h ▸ xa)) bq same
  have ha : A.card = k-1 := ((mem_vacantBlocks d l A).mp (fam.contained aq)).1
  have hc : C.card = k-1 := ((mem_vacantBlocks d l C).mp (fam.contained cq)).1
  have sub : Q.filter (fun D => x ∈ D ↔ y ∈ D) ⊆ distanceErrors Q s A ∪ distanceErrors Q s C := by
    intro D hd'
    obtain ⟨dq,dd⟩ := mem_filter.mp hd'
    have ei : (C ∩ D).card = (A ∩ D).card := swap_inter_card A D xa ya dd
    by_cases first : s D = distanceSide (s A) (A.card-(A ∩ D).card)
    · apply mem_union_right
      refine mem_filter.mpr ⟨dq,?_⟩
      intro second
      rw [hc,ei] at second
      rw [ha] at first
      have he := first.symm.trans second
      by_cases h : Even (k-1 - (A ∩ D).card) <;> simp [distanceSide,h] at he <;> exact ac he
    · exact mem_union_left _ (mem_filter.mpr ⟨dq,first⟩)
  have total := (num.trans (card_le_card sub)).trans (card_union_le _ _)
  have da := distance_error_count hk d hd l Q s fam A aq
  have dc := distance_error_count hk d hd l Q s fam C cq
  change Q.card = 2^(k-1) + 2*(distanceErrors Q s A).card at da
  change Q.card = 2^(k-1) + 2*(distanceErrors Q s C).card at dc
  omega

/-- The first support gap for nonempty bipartite components at every admissible rank. -/
theorem first_component_gap {k : ℕ} (hk : 3 ≤ k) (ho : Odd (k+1)) (d : Paint k) (hd : ProperFaces d)
    {l : Fin (k+1)} {Q : Finset (Finset (Ground k))} {s : Finset (Ground k) → Bool}
    (fam : BipartiteVacantFamily d l Q s) (nonempty : Q.Nonempty) :
    Q.card = 2^(k-1) ∨ 2^(k-1) + 2 * 2^(k-1-2) ≤ Q.card := by
  by_cases high : 2^(k-1) + 2 * 2^(k-1-2) ≤ Q.card
  · exact Or.inr high
  obtain ⟨A,aq⟩ := nonempty
  have lower := (vacant_component_obstruction hk ho d hd l Q s fam A aq).2.2
  have rank : A.card = k-1 := ((mem_vacantBlocks d l A).mp (fam.contained aq)).1
  apply Or.inl
  refine (pair_cube_of_mates (by omega : 1 ≤ k) Q A rank lower ?_).2
  intro x
  obtain ⟨y,ya,cq,ac⟩ := vacancy_exchange hk d hd fam A aq x.val x.property
  refine ⟨y,ya,cq,?_⟩
  intro B bq
  have impossible (same : x.val ∈ B ↔ y ∈ B) : False :=
    high (defective_exchange_bound hk ho d hd fam aq x.property ya cq ac bq same)
  tauto

theorem defective_exchange_bound_16 (d : Paint 16) (hd : ProperFaces d)
    {l : Fin 17} {Q : Finset (Finset (Ground 16))} {s : Finset (Ground 16) → Bool}
    (fam : BipartiteVacantFamily d l Q s) {A : Finset (Ground 16)} (aq : A ∈ Q)
    {x y : Ground 16} (xa : x ∈ A) (ya : y ∉ A)
    (cq : insert y (A.erase x) ∈ Q) (ac : s A ≠ s (insert y (A.erase x)))
    {B : Finset (Ground 16)} (bq : B ∈ Q) (same : x ∈ B ↔ y ∈ B) : 49152 ≤ Q.card :=
  defective_exchange_bound (k := 16) (by decide) (by decide) d hd fam aq xa ya cq ac bq same

theorem first_component_gap_16 (d : Paint 16) (hd : ProperFaces d)
    {l : Fin 17} {Q : Finset (Finset (Ground 16))} {s : Finset (Ground 16) → Bool}
    (fam : BipartiteVacantFamily d l Q s) (nonempty : Q.Nonempty) : Q.card = 32768 ∨ 49152 ≤ Q.card :=
  first_component_gap (k := 16) (by decide) (by decide) d hd fam nonempty

theorem bipartite_component_count_371 (d : Paint 16) (hd : ProperFaces d) (l : Fin 17)
    (parts : Finset (Finset (Finset (Ground 16))))
    (disj : (↑parts : Set (Finset (Finset (Ground 16)))).PairwiseDisjoint id)
    (valid : ∀ Q ∈ parts, Q.Nonempty ∧ ∃ side, BipartiteVacantFamily d l Q side) :
    parts.card ≤ 371 := by
  apply component_bound_with_gap_16 d hd l parts disj (fun Q hq => (valid Q hq).2)
  intro Q hq
  obtain ⟨nn,_,f⟩ := valid Q hq
  exact first_component_gap_16 d hd f nn

#print axioms section_minimum
#print axioms defective_exchange_bound
#print axioms first_component_gap
#print axioms defective_exchange_bound_16
#print axioms first_component_gap_16
#print axioms bipartite_component_count_371

end Erdos835Links
