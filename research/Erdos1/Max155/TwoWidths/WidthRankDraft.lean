module
public import Foundation
@[expose] public section

/- Research draft. Foundation consists of the rank, growth and envelope lemmas
of the merged 155/151 certificate. Both new lemmas are kernel-verified. -/
namespace OMA.SumDistinct9.TwoWidths
open Finset

/-- The last set element may exceed the width used for every other element by `slack`. -/
def lastStep (n m width slack : ℕ) (f : ℕ → ℕ → ℕ) : ℕ :=
  minFrom (fun j =>
    let i := m - j
    let left := expand n i - i
    let right := max (i - j - slack) (expand n j - j)
    if left + right ≤ width then
      minFrom (fun d => f i d + f j (width - d)) left (width - right + 1 - left)
    else 512) (m - 2 ^ n) (m / 2 + 1 - (m - 2 ^ n))

private theorem distinctSubset {A B : Finset ℕ} {N : ℕ}
    (h : Erdos1.IsSumDistinctSet A N) (hB : B ⊆ A) : Erdos1.IsSumDistinctSet B N := by
  refine ⟨hB.trans h.1, ?_⟩
  rintro ⟨S, hS⟩ ⟨T, hT⟩ eq
  apply Subtype.ext
  change S = T
  exact congrArg (fun y : ↥A.powerset => y.val) (@h.2 ⟨S, mem_powerset.mpr ((mem_powerset.mp hS).trans hB)⟩
    ⟨T, mem_powerset.mpr ((mem_powerset.mp hT).trans hB)⟩ eq)

/-- Refined outermost layer. The eight elements of U lie below `width`. The ordinary
rank envelope can therefore be used on U at this width, even if `top` is larger. -/
theorem finalLayer (U B : Finset ℕ) {top width slack r w : ℕ}
    (htop : width + slack = top) (ht : top ∉ U) (hsize : U.card = 8)
    (hU : ∀ x ∈ U, x ≤ width) (hB : B ⊆ U) (hcard : B.card = r)
    (hw : ∀ x ∈ B, x ≤ w) (hwidth : w ≤ width)
    (h : Erdos1.IsSumDistinctSet (insert top U) top)
    (f : ℕ → ℕ → ℕ) (hf : ∀ m b, f m b ≤ envelope r (8 - r) m b) (t : ℤ) :
    lastStep 8 (rank (insert top U) t) width slack f + rank (insert top U) t ≤
      rank (insert top U) (t + w) := by
  have hr : r ≤ 8 := by have := card_le_card hB; omega
  let P := U \ B
  have hPB : P ∪ B = U := sdiff_union_of_subset hB
  have hp : P.card = 8 - r := by rw [card_sdiff_of_subset hB, hcard, hsize]
  have inner (s : ℤ) (d : ℕ) (hwin : rank U (s + width) ≤ rank U s + d) :
      f (rank U s) d + rank U s ≤ rank U (s + w) := by
    have actual := envelope_sound P B disjoint_sdiff_self_left r w width hcard hr hw hwidth
      (fun x hx => hU x (mem_sdiff.mp hx).1) (by rw [hPB,hsize]; decide) s d (by rwa [hPB])
    rw [hPB, hp] at actual
    exact (Nat.add_le_add_right (hf _ _) _).trans actual
  let i := rank U t
  let j := rank U (t - top)
  let d := rank U (t + width) - i
  have hji : j ≤ i := rank_mono U (by omega)
  have hilim := rank_le U t
  rw [hsize] at hilim
  have htopInt : (top : ℤ) = (width : ℤ) + slack := by exact_mod_cast htop.symm
  have shift (x : ℕ) : t - top + x = t + x - top := by ring
  have growth0 := growth U width hU (by omega) t
  have growth1 := growth U width hU (by omega) (t - top)
  rw [hsize] at growth0 growth1
  rw [shift] at growth1
  have mono0 : i ≤ rank U (t + width) := rank_mono U (by omega)
  have mono1 : j ≤ rank U (t + width - top) := rank_mono U (by omega)
  have hu := distinctSubset h (subset_insert top U)
  have shiftWindow := window hu (t + width - top) slack
  have timeEq : t + width - top + slack = t := by omega
  rw [timeEq] at shiftWindow
  change i ≤ rank U (t + width - top) + slack at shiftWindow
  have total := window h t width
  simp only [rank_insert ht] at total ⊢
  change rank U (t + width) + rank U (t + width - top) ≤ i + j + width at total
  change expand 8 i ≤ rank U (t + width) at growth0
  change expand 8 j ≤ rank U (t + width - top) at growth1
  let left := expand 8 i - i
  let right := max (i - j - slack) (expand 8 j - j)
  have leftFits : left ≤ d := by dsimp [left,d]; omega
  have rightFits : d + right ≤ width := by dsimp [right,d]; omega
  have first := inner t d (by change rank U (t + width) ≤ i + d; dsimp [d]; omega)
  have second := inner (t - top) (width - d) (by
    rw [shift]; change rank U (t + width - top) ≤ j + (width - d); dsimp [d]; omega)
  rw [shift] at second
  change lastStep 8 (i+j) width slack f + (i+j) ≤ rank U (t + w) + rank U (t + w - top)
  unfold lastStep
  refine Nat.le_trans (Nat.add_le_add_right (minFrom_le _ _ _ j (by omega) (by omega)) _) ?_
  dsimp only
  rw [Nat.add_sub_cancel]
  change (if left + right ≤ width then minFrom _ left (width-right+1-left) else 512) + (i+j) ≤ _
  rw [if_pos (by omega)]
  refine Nat.le_trans (Nat.add_le_add_right (minFrom_le _ _ _ d leftFits (by omega)) _) ?_
  change f i d + i ≤ rank U (t + w) at first
  change f j (width - d) + j ≤ rank U (t + w - top) at second
  omega

/-- Transfer the corrected final rank step to any nonempty residual subset. -/
theorem boundOnSubset {st : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ} {cut bound : ℕ → ℕ} {top width slack : ℕ}
    (htop : width + slack = top) (hcut : ∀ r, 1 ≤ r → r ≤ 8 → cut r ≤ 512)
    (hbound : ∀ r, 1 ≤ r → r ≤ 8 → bound r ≤ top)
    (hv : ∀ r, 1 ≤ r → r ≤ 8 → verifiedLayers st r = true)
    (hcells : ∀ r, 1 ≤ r → r ≤ 8 → bound r ≤ lastStep 8 (cut r) width slack (certified st r (8-r)))
    {A B : Finset ℕ} (h : Erdos1.IsSumDistinctSet A top) (hmem : top ∈ A) (hsize : A.card = 9)
    (hothers : ∀ x ∈ A.erase top, x ≤ width) (hB : B ⊆ A) (hne : B.Nonempty) (h8 : B.card ≤ 8) :
    bound B.card ≤ B.max' hne := by
  let r := B.card
  have hr : 1 ≤ r := card_pos.mpr hne
  by_cases contains : top ∈ B
  · exact (hbound r hr h8).trans (le_max' B top contains)
  let U := A.erase top
  have hU : insert top U = A := insert_erase hmem
  have hsmall : U.card = 8 := by rw [card_erase_of_mem hmem,hsize]
  have hBU : B ⊆ U := by
    intro x hx
    exact mem_erase.mpr ⟨fun e => contains (e ▸ hx),hB hx⟩
  let w := B.max' hne
  obtain ⟨t, ht⟩ := exists_rank h (m := cut r) (by rw [hsize]; exact hcut r hr h8)
  have eff := finalLayer U B htop (notMem_erase _ _) hsmall hothers hBU rfl
    (fun x hx => le_max' B x hx) (hothers _ (hBU (max'_mem B hne))) (by rwa [hU])
    (certified st r (8-r)) (fun m b => certified_le st r (8-r) m b (by omega) (hv r hr h8)) t
  rw [hU, ht] at eff
  have hwindow := window h t w
  rw [ht] at hwindow
  have numeric := hcells r hr h8
  change bound r ≤ w
  dsimp only [w] at hwindow ⊢
  omega

end OMA.SumDistinct9.TwoWidths
