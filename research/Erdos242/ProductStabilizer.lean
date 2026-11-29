module
public import MinimalDivisor
public import Mathlib.Algebra.Group.Action.Pointwise.Finset
public import Mathlib.GroupTheory.GroupAction.Defs
public section

open scoped Pointwise

namespace Erdos242Egyptian

@[expose] def partialProducts {G : Type*} [CommGroup G] [DecidableEq G] : List G → Finset G
  | [] => {1}
  | q::L => partialProducts L ∪ q • partialProducts L

/-- Each factor outside the eventual stabilizer enlarges the current set
of achievable products. Counting includes repetitions. -/
theorem product_stabilizer_growth {G : Type*} [CommGroup G] [DecidableEq G] (L : List G) :
    L.countP (fun g => g • partialProducts L ≠ partialProducts L)+1≤(partialProducts L).card := by
  induction L with
  | nil => simp [partialProducts]
  | cons q L ih =>
    let S := partialProducts L
    let T := S ∪ q • S
    have extend {g : G} (stable : g • S=S) : g • T=T := by
      dsimp [T]
      rw [Finset.smul_finset_def,Finset.image_union,←Finset.smul_finset_def,
        ←Finset.smul_finset_def,smul_comm g q S,stable]
    have count := List.countP_mono_left (l:=L) (p:=fun g => decide (g • T≠T))
      (q:=fun g => decide (g • S≠S)) (by
       intro g _ h
       simp only [decide_eq_true_eq] at h ⊢
       exact fun e => h (extend e))
    have sub : S ⊆ T := Finset.subset_union_left
    have le := Finset.card_le_card sub
    change (q::L).countP (fun g => g • T ≠ T)+1≤T.card
    change L.countP (fun g => g • S ≠ S)+1≤S.card at ih
    by_cases qs : q • T=T
    · simp only [List.countP_cons,qs,ne_self_iff_false,decide_false,Bool.false_eq_true,ite_false,
        Nat.add_zero]
      omega
    · have strict : S.card < T.card := by
        by_contra! nn
        have eqst : S=T := Finset.eq_of_subset_of_card_le sub nn
        have subq : q • S ⊆ S := calc
          q • S ⊆ T := Finset.subset_union_right
          _ ⊆ S := by rw [←eqst]
        have qs0 : q • S=S := Finset.eq_of_subset_of_card_le subq (by simp)
        exact qs (extend qs0)
      simp only [List.countP_cons,decide_eq_true_eq,if_pos qs]
      omega

private theorem partial_one {G : Type*} [CommGroup G] [DecidableEq G] (L : List G) :
    1∈partialProducts L := by
  induction L with
  | nil => simp [partialProducts]
  | cons q L ih => exact Finset.mem_union_left _ ih

private theorem prefix_product_mem {G : Type*} [CommGroup G] [DecidableEq G]
    (L K : List G) {v : G} (hv : v∈partialProducts K) :
    L.prod*v∈partialProducts (L++K) := by
  induction L with
  | nil => simpa using hv
  | cons q L ih =>
    rw [List.prod_cons,mul_assoc]
    exact Finset.mem_union_right _ (Finset.smul_mem_smul_finset ih)

/-- If multiplying the centre product by u is forbidden, a subgroup missing
u contains all but at most (|G|−2)/2 of the original factors. -/
theorem missing_product_subgroup {G : Type*} [CommGroup G] [DecidableEq G] [Fintype G]
    (L : List G) (u : G) (no : u*L.prod∉partialProducts (L++L)) :
    ∃ H : Subgroup G, u∉H ∧ 2*(L.countP (fun g => decide (g • partialProducts (L++L)≠partialProducts (L++L))))+2≤Fintype.card G ∧
      ∀ g : G, g∈H ↔ g • partialProducts (L++L)=partialProducts (L++L) := by
  let S := partialProducts (L++L)
  let H := MulAction.stabilizer G S
  change u*L.prod∉S at no
  have mem : L.prod∈S := by simpa using prefix_product_mem L L (partial_one L)
  have un : u∉H := by
    intro hu
    have eq : u • S=S := MulAction.mem_stabilizer_iff.mp hu
    exact no (eq ▸ (Finset.smul_mem_smul_finset mem : u*L.prod∈u • S))
  have strict : S.card < Fintype.card G := Finset.card_lt_univ_of_notMem no
  have count := product_stabilizer_growth (L++L)
  change (L++L).countP (fun g => g • S ≠ S)+1≤S.card at count
  rw [List.countP_append] at count
  refine ⟨H,un,?_,fun _ => MulAction.mem_stabilizer_iff⟩
  change 2*L.countP (fun g => g • S≠S)+2≤Fintype.card G
  omega

#print axioms product_stabilizer_growth
#print axioms missing_product_subgroup

end Erdos242Egyptian
