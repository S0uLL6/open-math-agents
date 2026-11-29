module

public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public section

/-! Finite certificates for the four- and five-prime factorial weights. -/

namespace Erdos373FactorialWeight

open Finset

@[expose] def trialPrimes : List ℕ :=
  [5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,
   103,107,109,113,127,131,137,139,149,151,157,163,167,173,179]

@[expose] def shortWeight (a p : ℕ) : ℕ :=
  p^(a/p + a/p/p + a/p/p/p)

/-- Insert a weight into a descending list, storing at most d entries. -/
@[expose] def insertWeight : ℕ → ℕ → List ℕ → List ℕ
  | 0, _, _ => []
  | _+1, w, [] => [w]
  | k+1, w, u::rest =>
    if u ≤ w then w::(u::rest).take k else u::insertWeight k w rest

@[expose] def threshold (d a : ℕ) : ℕ :=
  let greatest := trialPrimes.foldl (fun xs p => insertWeight d (shortWeight a p) xs) []
  max 1 (greatest.getD (d-1) 1)

@[expose] def above (a t : ℕ) : Finset ℕ :=
  trialPrimes.toFinset.filter (fun p => t < shortWeight a p)

@[expose] def certificate (d C D a : ℕ) : Prop :=
  let t := threshold d a
  let H := above a t
  C*((∏ p ∈ H, shortWeight a p)*t^d)^2 ≤ D*a.factorial*(t^H.card)^2

instance (d C D a : ℕ) : Decidable (certificate d C D a) := by
  unfold certificate
  infer_instance

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem short_four :
    ∀ a : Fin 180, 2 ≤ a.val → certificate 4 1492992 875875 a := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem short_five :
    ∀ a : Fin 180, 2 ≤ a.val → certificate 5 23887872 14889875 a := by decide

end Erdos373FactorialWeight
