module
public import StageChecksDraft
@[expose] public section

namespace OMA.SumDistinct9.TwoWidths
open Finset

abbrev descend (mask x : ℕ) := fcommon mask (Nat.pow 2 x)
def mask155 := descend F0 155

/-- Width-specific exclusion of all next entries in a half-open interval. -/
def Cut (width remaining lo hi mask : ℕ) : Prop :=
  ∀ {A : Finset ℕ}, Ctx A 155 (lowerRank width) → ∀ {x}, lo ≤ x → x < hi →
    mask.testBit (1450 + x) = true → St A remaining x (descend mask x) → False

theorem cutJoin {b r lo mid hi f : ℕ} (a : Cut b r lo mid f) (z : Cut b r mid hi f) :
    Cut b r lo hi f := by
  intro A ctx x lower upper bit st
  by_cases h : x < mid
  · exact a ctx lower h bit st
  · exact z ctx (by omega) upper bit st

theorem cutDescend {b r p f : ℕ} (hj : r+1 ≤ 8)
    (closed : Cut b r (lowerRank b (r+1)) p (descend f p)) : Cut b (r+1) p (p+1) f := by
  intro A ctx x hx hxp _ st
  obtain rfl : x = p := by omega
  obtain ⟨y, low, high, bit, next⟩ := st_step ctx hj st
  exact closed ctx low high bit next

abbrev powRank (b r : ℕ) := Nat.pow 2 (lowerRank b r)
noncomputable abbrev kernel3 (b : ℕ) := k3 (powRank b 1) (powRank b 2) (powRank b 3)
noncomputable abbrev kernel4 (b : ℕ) := k4 (powRank b 1) (powRank b 2) (powRank b 3) (powRank b 4)
noncomputable abbrev kernel5 (b : ℕ) := k5 (powRank b 1) (powRank b 2) (powRank b 3) (powRank b 4) (powRank b 5)
noncomputable abbrev kernel6 (b : ℕ) := k6 (powRank b 1) (powRank b 2) (powRank b 3) (powRank b 4) (powRank b 5) (powRank b 6)

abbrev T3 (b f lo hi : ℕ) := Holds (levelK (kernel3 b) (Nat.pow 2 lo) (Nat.pow 2 hi) f false = false)
abbrev T4 (b f lo hi : ℕ) := Holds (levelK (kernel4 b) (Nat.pow 2 lo) (Nat.pow 2 hi) f false = false)
abbrev T5 (b f lo hi : ℕ) := Holds (levelK (kernel5 b) (Nat.pow 2 lo) (Nat.pow 2 hi) f false = false)
abbrev T6 (b f lo hi : ℕ) := Holds (levelK (kernel6 b) (Nat.pow 2 lo) (Nat.pow 2 hi) f false = false)

theorem checked3 {b f lo hi : ℕ} (h : T3 b f lo hi) : Cut b 3 lo hi f := by
  intro A ctx x low high bit state
  exact Bool.false_ne_true (h.out.symm.trans (range_true (k3_complete ctx) (k3_mono _ _ _) low high bit state false))

theorem checked4 {b f lo hi : ℕ} (h : T4 b f lo hi) : Cut b 4 lo hi f := by
  intro A ctx x low high bit state
  exact Bool.false_ne_true (h.out.symm.trans (range_true (k4_complete ctx) (k4_mono _ _ _ _) low high bit state false))

theorem checked5 {b f lo hi : ℕ} (h : T5 b f lo hi) : Cut b 5 lo hi f := by
  intro A ctx x low high bit state
  exact Bool.false_ne_true (h.out.symm.trans (range_true (k5_complete ctx) (k5_mono _ _ _ _ _) low high bit state false))

theorem checked6 {b f lo hi : ℕ} (h : T6 b f lo hi) : Cut b 6 lo hi f := by
  intro A ctx x low high bit state
  exact Bool.false_ne_true (h.out.symm.trans (range_true (k6_complete ctx) (k6_mono _ _ _ _ _ _) low high bit state false))

private theorem widthCtx {A : Finset ℕ} {b : ℕ} (bl : 143 ≤ b) (bu : b ≤ 150)
    (h : Erdos1.IsSumDistinctSet A 155) (top : 155 ∈ A) (card : A.card = 9)
    (cap : ∀ x ∈ A.erase 155, x ≤ b) : Ctx A 155 (lowerRank b) := by
  have cuts (r : ℕ) (rl : 1 ≤ r) (rh : r ≤ 8) : rankCut b r ≤ 512 := by
    interval_cases b <;> interval_cases r <;> decide
  have ranks (r : ℕ) (rl : 1 ≤ r) (rh : r ≤ 8) : lowerRank b r ≤ 155 := by
    interval_cases b <;> interval_cases r <;> decide
  refine ⟨h,card,by decide,?_⟩
  intro B sub ne rh
  exact boundOnSubset (st := stages) (cut := rankCut b) (bound := lowerRank b)
    (width := b) (slack := 155-b) (by omega) cuts ranks allStages
    (fun r rl ru => allTop b r bl bu rl ru) h top card cap sub ne rh

set_option maxRecDepth 10000 in
/-- The actual second entry is the rank width governing the whole remaining search. -/
theorem collisionOfWidths (closed : ∀ b, 143 ≤ b → b ≤ 150 →
    Cut b 6 (lowerRank b 7) b (descend mask155 b)) (A : Finset ℕ)
    (hsub : A ⊆ Icc 1 155) (top : 155 ∈ A) (cap : ∀ x ∈ A.erase 155, x ≤ 150)
    (card : A.card = 9) : ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id := by
  by_contra noCollision
  have h : Erdos1.IsSumDistinctSet A 155 := by
    refine ⟨hsub, ?_⟩
    rintro ⟨S,hS⟩ ⟨T,hT⟩ eq
    apply Subtype.ext
    by_contra ne
    exact noCollision ⟨S,mem_powerset.mp hS,T,mem_powerset.mp hT,ne,eq⟩
  let U := A.erase 155
  have size : U.card = 8 := by rw [card_erase_of_mem top,card]
  have someU : U.Nonempty := card_pos.mp (by omega)
  let b := U.max' someU
  have member : b ∈ U := max'_mem U someU
  have subU : U ⊆ A := erase_subset _ _
  have bound := (widthCtx (by decide : 143 ≤ 150) (by decide) h top card cap).2.2.2 U subU someU (by omega)
  rw [size] at bound
  change 143 ≤ b at bound
  have upper := cap b member
  have ctx := widthCtx bound upper h top card (fun x hx => le_max' U x hx)
  have diff : b ≠ 155 := (mem_erase.mp member).1
  have state : St A 7 b (descend mask155 b) := by
    refine ⟨U.erase b, insert b {155}, ?_, (erase_subset _ _).trans subU,
      insert_subset_iff.mpr ⟨subU member,singleton_subset_iff.mpr top⟩, ?_, ?_, ?_⟩
    · rw [card_erase_of_mem member,size]
    · refine disjoint_left.mpr fun x hx hp => ?_
      rcases mem_insert.mp hp with eq | ht
      · exact (mem_erase.mp hx).1 eq
      · exact (mem_erase.mp (mem_of_mem_erase hx : x ∈ U)).1 (mem_singleton.mp ht)
    · have one : FreeSound {155} mask155 := free_insert (a := 155) free_empty (notMem_empty _)
      exact free_insert (P := {155}) (F := mask155) (a := b) one (fun hb => diff (mem_singleton.mp hb))
    · exact fun x hx => lt_of_le_of_ne (le_max' U x (mem_of_mem_erase hx)) (mem_erase.mp hx).1
  obtain ⟨c, low, high, bit, next⟩ := st_step ctx (j := 6) (by decide) state
  exact closed b bound upper ctx low high bit next

end OMA.SumDistinct9.TwoWidths
