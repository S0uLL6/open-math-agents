import research.Erdos835.Johnson.Realization
import Mathlib.Data.Fintype.Option

/-! Simultaneous realization at all fourteen roots inside one fixed 14-set. -/

namespace Erdos835Links

open Finset Function

private theorem symmetric_on_pairs {V C : Type*} [DecidableEq V] [Nonempty C]
    (F : V → V → C) (hs : ∀ x y, F x y = F y x) :
    ∃ f : Finset V → C, ∀ x y, f {x,y} = F x y := by
  obtain ⟨f, hf⟩ := extend_partial (fun S i => ∃ x y : V, ({x,y} : Finset V) = S ∧ F x y = i) (by
    rintro S i j ⟨x,y,hxy,rfl⟩ ⟨u,v,huv,rfl⟩
    have he := hxy.trans huv.symm
    have hx : x = u ∨ x = v := by simpa using (he ▸ (mem_insert_self x {y}) : x ∈ ({u,v} : Finset V))
    have hy : y = u ∨ y = v := by simpa using (he ▸ (mem_insert_of_mem (mem_singleton_self y)) : y ∈ ({u,v} : Finset V))
    by_cases hd : x = y
    · subst y
      have hu : u = x := by simpa using (he.symm ▸ (mem_insert_self u {v}) : u ∈ ({x,x} : Finset V))
      have hv : v = x := by simpa using (he.symm ▸ (mem_insert_of_mem (mem_singleton_self v)) : v ∈ ({x,x} : Finset V))
      rw [hu, hv]
    · rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact False.elim (hd rfl)
      · rfl
      · exact hs _ _
      · exact False.elim (hd rfl))
  exact ⟨f, fun x y => hf _ _ ⟨x,y,rfl,rfl⟩⟩

/-- The distinguished symbol can be recovered after erasure when the original cardinality is known. -/
private def refill {V : Type*} [DecidableEq V] (v : V) (m : ℕ) (s : Finset V) : Finset V :=
  if s.card < m then insert v s else s

private theorem refill_erase {V : Type*} [DecidableEq V] (v : V) (s : Finset V) {m : ℕ}
    (h : s.card = m) : refill v m (s.erase v) = s := by
  by_cases hv : v ∈ s
  · rw [refill, if_pos (h ▸ card_erase_lt_of_mem hv), insert_erase hv]
  · rw [erase_eq_of_notMem hv, refill, h, if_neg (lt_irrefl _)]

/-- All 14 links rooted at the 13-subsets of a fixed 14-set can hold for one choice of total maps. -/
theorem star_family_16 (T : Finset (Fin 30)) (hT : T.card = 14) :
    ∃ c d : Finset (Fin 30) → Fin 17, ∀ z ∈ T,
      PairedTables (table c d (T.erase z)) (table (fun S => c Sᶜ) d (T.erase z)) := by
  classical
  let W := Option (Outside T)
  have hW : Fintype.card W = 17 := by
    change Fintype.card (Option ↥(Tᶜ : Finset _)) = 17
    rw [Fintype.card_option, Fintype.card_coe, card_compl, Fintype.card_fin, hT]
  let e : W ≃ Fin 17 := Fintype.equivFinOfCardEq hW
  let L (a b : W) := midpointTable (e a) (e b)
  let M (a b : W) := starterTable (e a) (e b)
  obtain ⟨l, hl⟩ := symmetric_on_pairs L (fun a b => local17.1.leftSymm _ _)
  obtain ⟨m, hm⟩ := symmetric_on_pairs M (fun a b => local17.1.rightSymm _ _)
  let label (a : Fin 30) : W := if h : a ∈ T then none else some ⟨a, mem_compl.mpr h⟩
  let extLabels (S : Finset (Fin 30)) := (S.image label).erase none
  let c (S : Finset (Fin 30)) := if 2 ≤ (S ∩ T).card then l (refill none 2 (extLabels S))
                                  else m (refill none 2 (extLabels Sᶜ))
  let d (S : Finset (Fin 30)) := l (refill none 1 (extLabels S))
  refine ⟨c, d, ?_⟩
  intro z hz
  let R := T.erase z
  have hR : R.card = 13 := by rw [card_erase_of_mem hz, hT]
  have hsub : R ⊆ T := erase_subset _ _
  let point (a : Outside R) := label a.val
  have only_inside (a : Outside R) (ha : a.val ∈ T) : a.val = z := by
    by_contra hne
    exact (mem_compl.mp a.property) (mem_erase.mpr ⟨hne, ha⟩)
  have hp : Bijective point := by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩
    · intro a b he
      apply Subtype.ext
      change label a.val = label b.val at he
      by_cases ha : a.val ∈ T <;> by_cases hb : b.val ∈ T
      · exact (only_inside a ha).trans (only_inside b hb).symm
      · simp [label, ha, hb] at he
      · simp [label, ha, hb] at he
      · have heq : (some (⟨a.val, mem_compl.mpr ha⟩ : Outside T) : W) =
            some (⟨b.val, mem_compl.mpr hb⟩ : Outside T) := by
          simpa only [label, dif_neg ha, dif_neg hb] using he
        exact congrArg (fun t : Outside T => t.val) (Option.some.inj heq)
    · change Fintype.card ↥(Rᶜ : Finset _) = Fintype.card W
      rw [Fintype.card_coe, card_compl, Fintype.card_fin, hR, hW]
  have hRi : R.image label = {none} := by
    calc
      _ = R.image (fun _ => none) := image_congr fun a ha => by simp [label, hsub ha]
      _ = _ := image_const (card_pos.mp (by omega)) _
  let B (a b : Outside R) := insert b.val (insert a.val R)
  have key1 (a : Outside R) : extLabels (insert a.val R) = ({point a} : Finset W).erase none := by
    change ((insert a.val R).image label).erase none = _
    rw [image_insert, hRi]
    ext w
    simp only [mem_erase, mem_insert, mem_singleton, point]
    tauto
  have key2 (a b : Outside R) : extLabels (B a b) = ({point a, point b} : Finset W).erase none := by
    change ((insert b.val (insert a.val R)).image label).erase none = _
    rw [image_insert, image_insert, hRi]
    ext w
    simp only [mem_erase, mem_insert, mem_singleton, point]
    tauto
  have diag (a : Outside R) : d (insert a.val R) = L (point a) (point a) := by
    change l (refill none 1 (extLabels (insert a.val R))) = _
    rw [key1, refill_erase _ _ (card_singleton _)]
    simpa using hl (point a) (point a)
  have rank (a b : Outside R) : 2 ≤ ((B a b) ∩ T).card ∧ ¬ 2 ≤ ((B a b)ᶜ ∩ T).card := by
    have hrb : R ⊆ B a b := (subset_insert _ _).trans (subset_insert _ _)
    have lower := card_le_card (subset_inter hrb hsub)
    have sm : (B a b)ᶜ ∩ T ⊆ {z} := by
      intro t ht
      apply mem_singleton.mpr
      by_contra hne
      obtain ⟨htb, htt⟩ := mem_inter.mp ht
      exact (mem_compl.mp htb) (hrb (mem_erase.mpr ⟨hne, htt⟩))
    have upper := card_le_card sm
    rw [card_singleton] at upper
    omega
  have direct (a b : Outside R) (hab : a ≠ b) : c (B a b) = L (point a) (point b) := by
    have hpne : point a ≠ point b := fun he => hab (hp.1 he)
    change (if _ then _ else _) = _
    rw [if_pos (rank a b).1, key2, refill_erase _ _ (card_pair hpne), hl]
  have reflected (a b : Outside R) (hab : a ≠ b) : c (B a b)ᶜ = M (point a) (point b) := by
    have hpne : point a ≠ point b := fun he => hab (hp.1 he)
    change (if _ then _ else _) = _
    rw [if_neg (rank a b).2, compl_compl, key2, refill_erase _ _ (card_pair hpne), hm]
  have eqL : table c d R = fun a b => L (point a) (point b) := by
    funext a b
    by_cases he : a = b
    · subst b; rw [table, if_pos rfl, diag]
    · rw [table, if_neg he]; exact direct a b he
  have eqM : table (fun S => c Sᶜ) d R = fun a b => M (point a) (point b) := by
    funext a b
    by_cases he : a = b
    · subst b; rw [table, if_pos rfl, diag]; exact local17.1.diagonal _
    · rw [table, if_neg he]; exact reflected a b he
  change PairedTables (table c d R) (table (fun S => c Sᶜ) d R)
  rw [eqL, eqM]
  have hlab := e.bijective.comp hp
  exact ⟨fun a b => local17.1.leftSymm _ _, fun a b => local17.1.rightSymm _ _,
    fun a => (local17.1.leftRow _).comp hlab, fun a => (local17.1.rightRow _).comp hlab,
    fun a => local17.1.diagonal _, fun a b hab => local17.1.offDiagonal _ _ (fun he => hab (hlab.1 he))⟩

#print axioms star_family_16

end Erdos835Links
