module
public import ProductStabilizer
public import Mathlib.GroupTheory.Index
public section

open scoped Pointwise

namespace Erdos242Egyptian

theorem product_set_map {G K : Type*} [CommGroup G] [CommGroup K]
    [DecidableEq G] [DecidableEq K] (f : G →* K) (L : List G) :
    (partialProducts L).image f=partialProducts (L.map f) := by
  induction L with
  | nil => simp [partialProducts]
  | cons q L ih =>
    simp only [partialProducts,List.map_cons,Finset.image_union,Finset.image_smul_distrib,ih]

open Classical in
/-- In the quotient by the final stabilizer, each factor outside the identity
coset still enlarges the set of products. The bound uses the subgroup index. -/
theorem missing_quotient_witness {G : Type*} [CommGroup G] [DecidableEq G] [Fintype G]
    (L : List G) (u : G) (no : u*L.prod∉partialProducts (L++L)) :
    ∃ H : Subgroup G, u∉H ∧ 2*L.countP (fun g => decide (g∉H))+2≤H.index ∧
      let K := L.map (QuotientGroup.mk' H)
      QuotientGroup.mk' H (u*L.prod)∉partialProducts (K++K) := by
  classical
  let S := partialProducts (L++L)
  let H := MulAction.stabilizer G S
  let quotientEq (U : Subgroup G) : DecidableEq (G ⧸ U) := inferInstance
  let : DecidableEq (G ⧸ H) := quotientEq H
  let f := QuotientGroup.mk' H
  let K := L.map f
  let T := partialProducts (K++K)
  have imageS : S.image f=T := by
    dsimp only [S,T,K]
    rw [product_set_map,List.map_append]
  have sat {q : G} : f q∈T ↔ q∈S := by
    rw [←imageS]
    constructor
    · intro hit
      obtain ⟨v,hv,eq⟩ := Finset.mem_image.mp hit
      have ratio : q/v∈H := QuotientGroup.eq_iff_div_mem.mp eq.symm
      have eqS : (q/v) • S=S := MulAction.mem_stabilizer_iff.mp ratio
      have lift := Finset.smul_mem_smul_finset (a:=q/v) hv
      rw [eqS] at lift
      simpa [smul_eq_mul] using lift
    · exact fun hm => Finset.mem_image_of_mem f hm
  have keep {q : G} (st : f q • T=T) : q∈H := by
    apply MulAction.mem_stabilizer_iff.mpr
    apply Finset.eq_of_subset_of_card_le _ (by simp)
    intro x hx
    obtain ⟨v,hv,rfl⟩ := Finset.mem_smul_finset.mp hx
    apply sat.mp
    simpa only [smul_eq_mul,map_mul] using
      (st ▸ (Finset.smul_mem_smul_finset (a:=f q) (sat.mpr hv)))
  have un : u∉H := by
    obtain ⟨J,un,_,isStable⟩ := missing_product_subgroup L u no
    exact fun hu => un ((isStable u).mpr (MulAction.mem_stabilizer_iff.mp hu))
  have noT : f (u*L.prod)∉T := fun hh => no (sat.mp hh)
  have strict : T.card < Fintype.card (G ⧸ H) := Finset.card_lt_univ_of_notMem noT
  have growth := product_stabilizer_growth (K++K)
  change (K++K).countP (fun g => g • T≠T)+1≤T.card at growth
  rw [List.countP_append] at growth
  let outside (U : Subgroup G) (v : G) := decide (v∉U)
  have count : L.countP (outside H)≤K.countP (fun v => decide (v • T≠T)) := by
    dsimp only [K]; rw [List.countP_map]
    apply List.countP_mono_left
    intro q _ hq
    simp only [outside,decide_eq_true_eq,Function.comp_apply] at hq ⊢
    exact fun eq => hq (keep eq)
  refine ⟨H,un,?_,noT⟩
  rw [Subgroup.index_eq_card,Nat.card_eq_fintype_card]
  have last : 2*K.countP (fun g => decide (g • T ≠ T))+2≤Fintype.card (G ⧸ H) := by omega
  exact (Nat.add_le_add_right (Nat.mul_le_mul_left 2 count) 2).trans last

open Classical in
theorem missing_product_quotient {G : Type*} [CommGroup G] [DecidableEq G] [Fintype G]
    (L : List G) (u : G) (no : u*L.prod∉partialProducts (L++L)) :
    ∃ H : Subgroup G, u∉H ∧ 2*L.countP (fun g => decide (g∉H))+2≤H.index := by
  obtain ⟨H,hu,n,_⟩ := missing_quotient_witness L u no
  exact ⟨H,hu,n⟩

private theorem filter_one_products {G : Type*} [CommGroup G] [DecidableEq G] (K : List G) :
    partialProducts (K.filter (fun q => decide (q≠1)))=partialProducts K := by
  induction K with
  | nil => rfl
  | cons q K ih =>
    by_cases eq : q=1
    · subst q
      simp only [List.filter_cons,ne_self_iff_false,decide_false,Bool.false_eq_true,ite_false,
        partialProducts,one_smul,Finset.union_self,ih]
    · simp only [List.filter_cons,decide_eq_true_eq,if_pos eq,partialProducts,ih]

open Classical in
/-- Remove all factors belonging to the stabilizer. The remaining quotient
test is exact, and its list has at most (index−2)/2 entries. -/
theorem compressed_failure_iff {G : Type*} [CommGroup G] [DecidableEq G] [Fintype G]
    (L : List G) (u : G) :
    u*L.prod∉partialProducts (L++L) ↔
      ∃ H : Subgroup G, u∉H ∧
        let f := QuotientGroup.mk' H
        let M := (L.map f).filter (fun q => decide (q≠1))
        2*M.length+2≤H.index ∧ f (u*L.prod)∉partialProducts (M++M) := by
  classical
  have filtered (H : Subgroup G) :
      let K := L.map (QuotientGroup.mk' H)
      let M := K.filter (fun q => decide (q≠1))
      partialProducts (M++M)=partialProducts (K++K) := by
    intro K M
    dsimp only [M]
    rw [←List.filter_append,filter_one_products]
  constructor
  · intro no
    obtain ⟨H,un,count,miss⟩ := missing_quotient_witness L u no
    refine ⟨H,un,?_,?_⟩
    · simp only [← List.countP_eq_length_filter,List.countP_map]
      convert count using 3
      congr 1
      funext q
      apply Bool.eq_iff_iff.mpr
      simp [Function.comp_apply,QuotientGroup.eq_one_iff]
    · rw [filtered H]
      exact miss
  · rintro ⟨H,_,_,miss⟩ hit
    rw [filtered H] at miss
    apply miss
    have hm := Finset.mem_image_of_mem (QuotientGroup.mk' H) hit
    rwa [product_set_map,List.map_append] at hm

#print axioms compressed_failure_iff
#print axioms missing_product_quotient

end Erdos242Egyptian
