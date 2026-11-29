module
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.Group.Nat.Defs
public section
namespace Erdos1052SeedBudget
namespace HalfForest
open Finset
@[expose] def powResidue (base m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1%m
  | f+1, k =>
    if k=0 then 1%m else
      let v := powResidue base m f (k/2)
      (v*v*(if k%2=0 then 1 else base))%m

@[expose] def possiblePrime (L q : ℕ) : Bool :=
  decide (q∉({2,3,5,7,11,13,17,23,31}:Finset ℕ)) &&
  decide (powResidue 2 q (L+1) (q-1)=1) && decide (powResidue 3 q (L+1) (q-1)=1)

@[expose] def spentAt (p : ℕ) : ℕ :=
  if 2187∣p+1 then 7 else if 729∣p+1 then 6 else if 243∣p+1 then 5 else
  if 81∣p+1 then 4 else if 27∣p+1 then 3 else if 9∣p+1 then 2 else if 3∣p+1 then 1 else 0

@[expose] def spent (P : Finset ℕ) : ℕ := ∑ p∈P,spentAt p

@[expose] def available (P : Finset ℕ) := P.filter (fun q => ∀ r∈P, ¬q∣r+1)

@[expose] def nextValue (L c : ℕ) (T : Finset ℕ) : ℕ :=
  let g := 3^c*(∏ q∈T,q)
  g*2^((2^(L+1))/g).log2-1

@[expose] def candidates (L : ℕ) (P : Finset ℕ) :=
  (((available P).powerset ×ˢ range (7-spent P)).image
    (fun pair => nextValue L pair.2 pair.1)).filter
      (fun q => 2^L<q ∧ q≤2^(L+1) ∧ possiblePrime L q=true)

@[expose] def inWindow (L : ℕ) (P : Finset ℕ) : Bool :=
  let N := 2^L
  let num := ∏ p∈P,(p+1)
  let den := ∏ p∈P,p
  decide (spent P≤6) &&
  decide (2048*num<2187*den) &&
  decide (2187*2^64*den*N^(15+L)*(N-3)≤
    2048*(2^64+1)*num*(N+2)^(15+L)*(N+1)) &&
  decide (∀ q∈P, (P.filter (fun r => q∣r+1)).card≤1)

@[expose] def searchClosed : ℕ → ℕ → Finset ℕ → Bool
  | 0, L, P => !inWindow L P
  | k+1, L, P =>
    if inWindow L P then
      decide (∀ T∈(candidates L P).powerset, searchClosed k (L+1) (P∪T)=true)
    else true

/-- A finite list of audited descendants can be used as separate kernel proofs. -/
@[expose] def ClosedList (k L : ℕ) : List (Finset ℕ) → Prop
  | [] => True
  | P::rest => searchClosed k L P=true ∧ ClosedList k L rest

private theorem closedList_mem {k L : ℕ} {R : Finset ℕ} {Q : List (Finset ℕ)}
    (h : ClosedList k L Q) (r : R∈Q) : searchClosed k L R=true := by
  induction Q with
  | nil => simp at r
  | cons x xs ih =>
    rcases List.mem_cons.mp r with e|m
    · exact e ▸ h.1
    · exact ih h.2 m

theorem close_split {k L : ℕ} {P : Finset ℕ} (Q : List (Finset ℕ))
    (cover : ∀ T∈(candidates L P).powerset,
      inWindow (L+1) (P∪T)=true → P∪T∈Q)
    (children : ClosedList k (L+1) Q) : searchClosed (k+1) L P=true := by
  rw [searchClosed]
  split
  · apply decide_eq_true
    intro T m
    cases eq : inWindow (L+1) (P∪T) with
    | false => cases k <;> simp [searchClosed,eq]
    | true => exact closedList_mem children (cover T m eq)
  · rfl


end HalfForest
end Erdos1052SeedBudget
