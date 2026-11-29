import research.Erdos835.Johnson.Trade
import OMAReductions.R_Erdos835_johnson_chromaticNumber_R2_H1_R1_H1_R1
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic.NormNum

/-! Unsigned incidence counts for the prime-range coloring witness. -/

namespace Erdos835Links

open Finset Function
open OMA.R_Erdos835_erdos_835_variants_johnson_R2_H1_R1_H1_R1 (extension_count)
open OMA.R_Erdos835_johnson_chromaticNumber_R2_H1_R1_H1_R1 (missing_is_proper)

private theorem insert_inter_base {α : Type*} [DecidableEq α] (R : Finset α) {a b : α}
    (ha : a ∉ R) (hab : a ≠ b) : insert a R ∩ insert b R = R := by
  rw [insert_inter_of_notMem (by simp [ha, hab])]
  exact inter_eq_left.mpr (subset_insert _ _)

/-- In a proper face coloring the extensions of every codimension-two root
exhaust the entire palette. -/
theorem proper_face_row {k : ℕ} (hk : 3 ≤ k) (d : Paint k) (hd : ProperFaces d)
    (R : Finset (Ground k)) (hR : R.card = k-3) :
    Bijective (fun a : Outside R => d (insert a.val R)) := by
  have hcard (a : Outside R) : (insert a.val R).card = k-2 := by
    rw [card_insert_of_notMem (mem_compl.mp a.property), hR]; omega
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩
  · intro a b he
    by_contra hne
    apply hd (insert a.val R) (insert b.val R) (hcard a) (hcard b) _ he
    rw [insert_inter_base R (mem_compl.mp a.property) (fun hh => hne (Subtype.ext hh)), hR]; omega
  · change Fintype.card ↥(Rᶜ : Finset _) = _
    rw [Fintype.card_coe, card_compl, Fintype.card_fin, hR, Fintype.card_fin]; omega

/-- At a root one more point than the star face is available; the missing colors form a bijection. -/
theorem missing_bijective {k : ℕ} (hk : 3 ≤ k) (ho : Odd (k+1)) (c d : Paint k)
    (w : Witness k c d) (R : Finset (Ground k)) (hR : R.card = k-3) :
    Bijective (fun a : Outside R => d (insert a.val R)) :=
  proper_face_row hk d
    (missing_is_proper hk ho c d w.1 (fun T S ht hs hsub => (w.2.2 T S ht hs hsub).1)) R hR

/-- At rank m−2 every color covers each face exactly k/2 times (m=k−1). -/
theorem codim_two {k : ℕ} (hk : 3 ≤ k) (ho : Odd (k+1)) (c d : Paint k)
    (w : Witness k c d) (R : Finset (Ground k)) (hR : R.card = k-3) (l : Fin (k+1)) :
    2 * ((colorBlocks k c l).filter (R ⊆ ·)).card = k := by
  have hrow := links_of_witness hk c d w
  have hb := missing_bijective hk ho c d w R hR
  obtain ⟨y, hy⟩ := hb.2 l
  have hcompl : (univ \ R) = Rᶜ := by ext a; simp
  have valid : (Rᶜ.filter (fun a => l ≠ d (insert a R))) = Rᶜ.erase y.val := by
    ext a
    simp only [mem_filter, mem_erase]
    constructor
    · rintro ⟨ha,hh⟩; exact ⟨fun h => hh (h ▸ hy.symm), ha⟩
    · rintro ⟨hne, ha⟩
      refine ⟨ha, ?_⟩
      intro he
      exact hne (congrArg Subtype.val (hb.1 (show d (insert (⟨a,ha⟩ : Outside R).val R) =
        d (insert y.val R) from he.symm.trans hy.symm)))
  have count := extension_count (k := k-1) (fun B hb => ((mem_colorBlocks c l B).mp hb).1) R
  rw [hcompl, show k-1-R.card = 2 by omega] at count
  rw [← count]
  calc
    _ = ∑ a ∈ Rᶜ, if l = d (insert a R) then 0 else (1 : ℕ) := by
      apply sum_congr rfl
      intro a ha
      exact face_color_count hk c d (fun B hB => (hrow B hB).leftRow) _
        (by rw [card_insert_of_notMem (mem_compl.mp ha), hR]; omega) l
    _ = (Rᶜ.filter (fun a => l ≠ d (insert a R))).card := by
      rw [card_eq_sum_ones, sum_filter]
      apply sum_congr rfl
      intro a _; by_cases he : l = d (insert a R) <;> simp [he]
    _ = k := by rw [valid, card_erase_of_mem y.property, card_compl, Fintype.card_fin, hR]; omega

/-- Every color class induces the same incidence numbers on ranks up to m−2. -/
theorem lower_color_counts {k : ℕ} (hk : 3 ≤ k) (ho : Odd (k+1)) (c d : Paint k)
    (w : Witness k c d) (l j : Fin (k+1)) (T : Finset (Ground k)) (hT : T.card ≤ k-3) :
    ((colorBlocks k c l).filter (T ⊆ ·)).card = ((colorBlocks k c j).filter (T ⊆ ·)).card := by
  let P (b : ℕ) := ∀ R : Finset (Ground k), k-3-R.card = b → R.card ≤ k-3 →
    ((colorBlocks k c l).filter (R ⊆ ·)).card = ((colorBlocks k c j).filter (R ⊆ ·)).card
  suffices ∀ b, P b from this _ T rfl hT
  intro b
  induction b using Nat.strong_induction_on with
  | h b ih =>
    intro R hb hr
    by_cases he : R.card = k-3
    · have hl := codim_two hk ho c d w R he l
      have hj := codim_two hk ho c d w R he j
      omega
    have hsum : ∑ a ∈ univ \ R, ((colorBlocks k c l).filter (insert a R ⊆ ·)).card =
        ∑ a ∈ univ \ R, ((colorBlocks k c j).filter (insert a R ⊆ ·)).card := by
      apply sum_congr rfl
      intro a ha
      have hI := card_insert_of_notMem (mem_sdiff.mp ha).2
      exact ih (k-3-(insert a R).card) (by omega) (insert a R) rfl (by omega)
    rw [extension_count (k := k-1) (fun B hB => ((mem_colorBlocks c l B).mp hB).1),
        extension_count (k := k-1) (fun B hB => ((mem_colorBlocks c j B).mp hB).1)] at hsum
    exact (Nat.mul_left_cancel_iff (by omega : 0 < k-1-R.card)).mp hsum

/-- The full population of every label is forced, even without assuming the label occurs. -/
theorem exact_color_volume {k : ℕ} (hk : 3 ≤ k) (ho : Odd (k+1)) (c d : Paint k)
    (w : Witness k c d) (l : Fin (k+1)) :
    (k+1) * (colorBlocks k c l).card = (2*k-2).choose (k-1) := by
  let U := (univ : Finset (Ground k)).powersetCard (k-1)
  have ht := sum_card_fiberwise_eq_card_filter U (univ : Finset (Fin (k+1))) c
  have total : ∑ j : Fin (k+1), (colorBlocks k c j).card = (2*k-2).choose (k-1) := by
    simpa [colorBlocks, U, Ground] using ht
  rw [←total, sum_const_nat (fun j _ => show (colorBlocks k c j).card = _ from by
    simpa using lower_color_counts hk ho c d w j l ∅ (by simp)), card_univ, Fintype.card_fin]

/-- Every one of the 17 labels must occur exactly 9,124,560 times at the first parameter. -/
theorem exact_color_volume_16 (c d : Paint 16) (w : Witness 16 c d) (l : Fin 17) :
    (colorBlocks 16 c l).card = 9124560 := by
  have he := exact_color_volume (k := 16) (by decide) (by exact ⟨8, rfl⟩) c d w l
  change 17 * _ = Nat.choose 30 15 at he
  have hbin : Nat.choose 30 15 = 155117520 := by rw [Nat.choose_eq_descFactorial_div_factorial]; decide
  omega

#print axioms exact_color_volume_16
#print axioms missing_bijective
#print axioms codim_two
#print axioms lower_color_counts
#print axioms exact_color_volume

end Erdos835Links
