module
public import Range
@[expose] public section
namespace OMA.SumDistinct9.N155
open Finset

abbrev descend (mask x : ℕ) := fcommon mask (Nat.pow 2 x)

/-- No valid next entry from this half-open interval extends to a nine-element example. -/
def Cut (remaining lo hi mask : ℕ) : Prop :=
  ∀ {A : Finset ℕ}, Ctx A 155 cb → ∀ {x}, lo ≤ x → x < hi →
    mask.testBit (1450 + x) = true → St A remaining x (descend mask x) → False

theorem cutJoin {r lo mid hi f : ℕ} (a : Cut r lo mid f) (b : Cut r mid hi f) :
    Cut r lo hi f := by
  intro A c x hx hy bit st
  by_cases h : x < mid
  · exact a c hx h bit st
  · exact b c (by omega) hy bit st

theorem cutDescend {r p f : ℕ} (hj : r+1 ≤ 8)
    (h : Cut r (cb (r+1)) p (descend f p)) : Cut (r+1) p (p+1) f := by
  intro A c x hx hxp _ st
  obtain rfl : x = p := by omega
  obtain ⟨a, lower, upper, bit, st'⟩ := st_step c hj st
  exact h c lower upper bit st'

theorem checked5 {lo hi f : ℕ}
    (h : Holds (levelK K5 (Nat.pow 2 lo) (Nat.pow 2 hi) f false = false)) : Cut 5 lo hi f := by
  intro A c x lower upper bit st
  exact R5 c h.out lower upper bit st

theorem checked4 {lo hi f : ℕ}
    (h : Holds (levelK K4 (Nat.pow 2 lo) (Nat.pow 2 hi) f false = false)) : Cut 4 lo hi f := by
  intro A c x lower upper bit st
  exact R4 c h.out lower upper bit st

theorem checked6 {lo hi f : ℕ}
    (h : Holds (levelK K6 (Nat.pow 2 lo) (Nat.pow 2 hi) f false = false)) : Cut 6 lo hi f := by
  intro A c x lower upper bit st
  exact R6 c h.out lower upper bit st

abbrev T3 (f lo hi : ℕ) := Holds (levelK K3 (Nat.pow 2 lo) (Nat.pow 2 hi) f false = false)
abbrev T4 (f lo hi : ℕ) := Holds (levelK K4 (Nat.pow 2 lo) (Nat.pow 2 hi) f false = false)
abbrev T5 (f lo hi : ℕ) := Holds (levelK K5 (Nat.pow 2 lo) (Nat.pow 2 hi) f false = false)
abbrev T6 (f lo hi : ℕ) := Holds (levelK K6 (Nat.pow 2 lo) (Nat.pow 2 hi) f false = false)

theorem checked3 {lo hi f : ℕ}
    (h : T3 f lo hi) : Cut 3 lo hi f := by
  intro A c x lower upper bit st
  exact R3 c h.out lower upper bit st

def mask155 := descend F0 155

set_option maxRecDepth 10000 in
/-- Exclusion of an entire half-open interval of possible second values forces a collision. -/
theorem collisionOfCap {cap : ℕ} (closed : Cut 7 143 (cap + 1) mask155) (A : Finset ℕ)
    (hsub : A ⊆ Icc 1 155) (hmax : 155 ∈ A) (hsecond : ∀ y ∈ A.erase 155, y ≤ cap)
    (card : A.card = 9) : ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id := by
  by_contra noCollision
  have distinct : Erdos1.IsSumDistinctSet A 155 := by
    refine ⟨hsub, ?_⟩
    rintro ⟨S,hS⟩ ⟨T,hT⟩ eq
    apply Subtype.ext
    by_contra hne
    exact noCollision ⟨S,mem_powerset.mp hS,T,mem_powerset.mp hT,hne,eq⟩
  have context : Ctx A 155 cb :=
    ⟨distinct,card,by decide,fun _ hB hn h8 => bound_on_subset cut_le St0.verified cert distinct card hB hn h8⟩
  have initial : St A 8 (cap + 1) mask155 := by
    refine ⟨A.erase 155, {155}, ?_, erase_subset _ _, singleton_subset_iff.mpr hmax, ?_, ?_, ?_⟩
    · rw [card_erase_of_mem hmax,card]
    · simp
    · exact free_insert free_empty (notMem_empty _)
    · intro x hx
      exact Nat.lt_succ_of_le (hsecond x hx)
  obtain ⟨x, lower, upper, bit, st⟩ := st_step context (j := 7) (by decide) initial
  exact closed context lower upper bit st

end OMA.SumDistinct9.N155
