module

public import PrimePairs

@[expose] public section
namespace Erdos470PrimePairs

/-- An index j represents the odd integer t = 2j+3. -/
def center (j : ℕ) : ℕ := 2*(2*j+3)^2-1

def testGap (j d : ℕ) : Bool :=
  let s := center j
  let u := s - d
  let v := s^2/u
  decide (0 < u ∧ u < v ∧ (s+u).Prime ∧ (s+v).Prime ∧
    u*v < s^2 ∧ s^2 < u*(v+1))

def checkGaps (j : ℕ) : List ℕ → Bool
  | [] => true
  | d::ds => testGap j d && checkGaps (j+1) ds

theorem checkGaps_sound {j : ℕ} {ds : List ℕ} (ok : checkGaps j ds = true)
    {k : ℕ} (low : j ≤ k) (high : k < j + ds.length) : PairAt (center k) := by
  induction ds generalizing j with
  | nil => simp at high; omega
  | cons d ds ih =>
    simp only [checkGaps, Bool.and_eq_true] at ok
    by_cases eq : k = j
    · subst k
      exact ⟨center j - d, (center j)^2/(center j-d), of_decide_eq_true ok.1⟩
    · apply ih ok.2 (by omega)
      simp only [List.length_cons] at high
      omega

end Erdos470PrimePairs
