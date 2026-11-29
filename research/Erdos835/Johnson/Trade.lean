import research.Erdos835.Johnson.Links
import OMAReductions.R_Erdos835_erdos_835_variants_johnson_R2_H1_R1_H1_R1
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.Powerset

/-! Global Steiner trades on the two-point restriction. The generic trade
inversion and minimum support bounds are the existing upstream theorems. -/

namespace Erdos835Links

open Finset Function
open OMA.R_Erdos835_erdos_835_variants_johnson_R2_H1_R1_H1_R1

abbrev Ground (k : ℕ) := Fin (2*k-2)
abbrev Paint (k : ℕ) := Finset (Ground k) → Fin (k+1)

/-- Proper coloring of the rank-(k−2) faces by the available k+1 colors. -/
def ProperFaces {k : ℕ} (d : Paint k) : Prop :=
  ∀ S T, S.card = k-2 → T.card = k-2 → (S ∩ T).card + 1 = k-2 → d S ≠ d T

def colorBlocks (k : ℕ) (c : Paint k) (l : Fin (k+1)) : Finset (Finset (Ground k)) :=
  ((univ : Finset (Ground k)).powersetCard (k-1)).filter (fun B => c B = l)

@[simp] theorem mem_colorBlocks {k : ℕ} (c : Paint k) (l : Fin (k+1)) (B : Finset (Ground k)) :
    B ∈ colorBlocks k c l ↔ B.card = k-1 ∧ c B = l := by
  simp [colorBlocks, mem_powersetCard]

def reflected {k : ℕ} (c : Paint k) : Paint k := fun S => c Sᶜ

/-- The chosen color covers a face zero or one times, according to the common missing color. -/
theorem face_color_count {k : ℕ} (hk : 3 ≤ k) (f d : Paint k)
    (hrow : ∀ R : Finset (Ground k), R.card = k-3 → ∀ x, Bijective (table f d R x))
    (T : Finset (Ground k)) (hT : T.card = k-2) (l : Fin (k+1)) :
    ((colorBlocks k f l).filter (T ⊆ ·)).card = if l = d T then 0 else 1 := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < T.card by omega)
  let R := T.erase x
  have hR : R.card = k-3 := by rw [card_erase_of_mem hx, hT]; omega
  let X : Outside R := ⟨x, mem_compl.mpr (notMem_erase _ _)⟩
  have hins : insert X.val R = T := insert_erase hx
  have hdiag : table f d R X X = d T := by rw [table, if_pos rfl, hins]
  have extcolor (y : Outside R) (hxy : X ≠ y) : table f d R X y = f (insert y.val T) := by
    rw [table, if_neg hxy, hins]
  have hout (y : Outside R) (hxy : X ≠ y) : y.val ∉ T := by
    intro hyT
    have hyx : y.val ≠ x := fun h => hxy (Subtype.ext h.symm)
    exact (mem_compl.mp y.property) (mem_erase.mpr ⟨hyx, hyT⟩)
  let F := (colorBlocks k f l).filter (T ⊆ ·)
  have repr (B : Finset (Ground k)) (hB : B ∈ F) :
      ∃ y : Outside R, X ≠ y ∧ insert y.val T = B ∧ table f d R X y = l := by
    obtain ⟨hb, ht⟩ := mem_filter.mp hB
    obtain ⟨hs, hcol⟩ := (mem_colorBlocks f l B).mp hb
    obtain ⟨a, ha,he⟩ := exists_insert ht (by omega)
    let y : Outside R := ⟨a, mem_compl.mpr (fun hr => ha (mem_of_mem_erase hr))⟩
    have hy : X ≠ y := fun hh => ha ((show x = a from congrArg Subtype.val hh) ▸ hx)
    exact ⟨y, hy, he, (extcolor y hy).trans (he ▸ hcol)⟩
  have pair := hrow R hR X
  change F.card = _
  by_cases hl : l = d T
  · rw [if_pos hl, card_eq_zero]
    apply eq_empty_iff_forall_notMem.mpr
    intro B hb
    obtain ⟨y,hy,_,he⟩ := repr B hb
    exact hy (pair.1 (hdiag.trans (he.trans hl).symm))
  · rw [if_neg hl, card_eq_one]
    obtain ⟨y, hy⟩ := pair.2 l
    have hxy : X ≠ y := by intro he; subst y; exact hl (hy.symm.trans hdiag)
    refine ⟨insert y.val T, eq_singleton_iff_unique_mem.mpr ⟨?_, ?_⟩⟩
    · refine mem_filter.mpr ⟨(mem_colorBlocks _ _ _).mpr ⟨?_, (extcolor y hxy).symm.trans hy⟩,
        subset_insert _ _⟩
      rw [card_insert_of_notMem (hout y hxy), hT]; omega
    · intro B hB
      obtain ⟨z,_,hz,he⟩ := repr B hB
      exact hz.symm.trans (congrArg (fun a : Outside R => insert a.val T) (pair.1 (he.trans hy.symm)))

/-- The direct and reflected class for a fixed label form a trade, already on every proper sublayer. -/
theorem color_trade {k : ℕ} (hk : 3 ≤ k) (c d : Paint k) (w : Witness k c d)
    (l : Fin (k+1)) (T : Finset (Ground k)) (ht : T.card < k-1) :
    ((colorBlocks k c l).filter (T ⊆ ·)).card = ((colorBlocks k (reflected c) l).filter (T ⊆ ·)).card := by
  have h := links_of_witness hk c d w
  apply proper_counts (k := k-1) (fun B hb => ((mem_colorBlocks c l B).mp hb).1)
    (fun B hb => ((mem_colorBlocks (reflected c) l B).mp hb).1) _ T ht
  intro U hu
  have hr : U.card = k-2 := by omega
  rw [face_color_count hk c d (fun R hR => (h R hR).leftRow) U hr,
    face_color_count hk (reflected c) d (fun R hR => (h R hR).rightRow) U hr]

private theorem generic_trace {k : ℕ} (hk : 3 ≤ k) (c d : Paint k) (w : Witness k c d)
    (l : Fin (k+1)) (A I : Finset (Ground k)) (ha : A.card = k-1) (hi : I ⊆ A) :
    (((colorBlocks k c l).filter (fun B => A ∩ B = I)).card : ℤ) -
      ((colorBlocks k (reflected c) l).filter (fun B => A ∩ B = I)).card =
      (-1 : ℤ)^(k-1-I.card) * ((if c A = l then 1 else 0) - (if c Aᶜ = l then 1 else 0)) := by
  have hh := trade_trace (k := k-1) (fun B hb => ((mem_colorBlocks c l B).mp hb).1)
    (fun B hb => ((mem_colorBlocks (reflected c) l B).mp hb).1)
    (fun J hj => color_trade hk c d w l J (by omega)) A I ha hi
  simpa only [mem_colorBlocks, ha, true_and, reflected] using hh

/-- Partition a distance layer by the exact intersection with its center. -/
theorem partition_by_trace {α : Type*} [DecidableEq α] (F : Finset (Finset α))
    (A : Finset α) (j : ℕ) :
    ((F.filter (fun B => (A ∩ B).card = j)).card : ℤ) =
    ∑ I ∈ A.powersetCard j, ((F.filter (fun B => A ∩ B = I)).card : ℤ) := by
  have h := sum_card_fiberwise_eq_card_filter F (A.powersetCard j) (A ∩ ·)
  have hn : ∑ I ∈ A.powersetCard j, (F.filter (fun B => A ∩ B = I)).card =
      (F.filter (fun B => (A ∩ B).card = j)).card := by
    simpa only [mem_powersetCard, inter_subset_left, true_and] using h
  exact_mod_cast hn.symm

/-- The signed count on every Johnson distance layer, for every color and every center. -/
theorem signed_shell {k : ℕ} (hk : 3 ≤ k) (c d : Paint k) (w : Witness k c d)
    (l : Fin (k+1)) (A : Finset (Ground k)) (ha : A.card = k-1) (i : ℕ) (hi : i ≤ k-1) :
    (((colorBlocks k c l).filter (fun B => (A ∩ B).card = k-1-i)).card : ℤ) -
      ((colorBlocks k (reflected c) l).filter (fun B => (A ∩ B).card = k-1-i)).card =
      (-1 : ℤ)^i * ((k-1).choose i : ℤ) *
      ((if c A = l then 1 else 0) - (if c Aᶜ = l then 1 else 0)) := by
  rw [partition_by_trace, partition_by_trace, ← sum_sub_distrib]
  let g : ℤ := (if c A = l then 1 else 0) - (if c Aᶜ = l then 1 else 0)
  have heq (I) (hI : I ∈ A.powersetCard (k-1-i)) :
      (((colorBlocks k c l).filter (fun B => A ∩ B = I)).card : ℤ) -
        ((colorBlocks k (reflected c) l).filter (fun B => A ∩ B = I)).card = (-1 : ℤ)^i * g := by
    obtain ⟨hIA, hIc⟩ := mem_powersetCard.mp hI
    rw [generic_trace hk c d w l A I ha hIA, show k-1-I.card = i by omega]
  rw [sum_congr rfl heq, sum_const, nsmul_eq_mul, card_powersetCard, ha, Nat.choose_symm hi]
  change _ = _ * _ * g
  ac_rfl

/-- Each color appearing on the middle layer occupies at least half the generic minimum trade support. -/
theorem min_color_volume {k : ℕ} (hk : 3 ≤ k) (c d : Paint k) (w : Witness k c d)
    (l : Fin (k+1)) (hused : (colorBlocks k c l).Nonempty) : 2^(k-2) ≤ (colorBlocks k c l).card := by
  obtain ⟨A, hA⟩ := hused
  obtain ⟨ha,hcol⟩ := (mem_colorBlocks c l A).mp hA
  have hG : A ∉ colorBlocks k (reflected c) l := by
    intro h; exact w.2.1 A ha (hcol.trans ((mem_colorBlocks _ _ _).mp h).2.symm)
  have hl := steiner_trade_size (k := k-1)
    (fun B hb => ((mem_colorBlocks c l B).mp hb).1)
    (fun B hb => ((mem_colorBlocks (reflected c) l B).mp hb).1)
    (fun T ht => color_trade hk c d w l T (by omega)) hA hG
  have hvol := color_trade hk c d w l ∅ (by simp; omega)
  simp only [empty_subset, filter_true] at hvol
  have hu := card_union_le (colorBlocks k c l) (colorBlocks k (reflected c) l)
  rw [show k-1 = (k-2)+1 by omega, pow_succ] at hl
  omega

#print axioms face_color_count
#print axioms color_trade
#print axioms signed_shell
#print axioms min_color_volume

end Erdos835Links
