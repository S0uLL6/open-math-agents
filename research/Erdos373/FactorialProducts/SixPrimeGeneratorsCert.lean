module

public import FactorialWeightCert

public section

namespace Erdos373SixPrime

open Finset
open Erdos373FactorialWeight

@[expose] def support : Finset ℕ := {5,7,11,13,17,19}

@[expose] def smallPart (a : ℕ) : ℕ := ∏ p ∈ support, shortWeight a p

/-- Units of log(6/5) rounded down on the complementary side. A value of 27
already exceeds the total credit of any two reversing terms. -/
@[expose] def cost : ℕ → ℕ
  | 21 | 22 | 26 => 0
  | 20 => 1
  | 15 | 17 | 19 => 2
  | 2 => 3
  | 23 | 25 => 4
  | 14 => 5
  | 7 => 7
  | 5 | 28 => 8
  | 3 => 9
  | 27 => 11
  | 13 => 12
  | 11 => 13
  | 4 => 17
  | 6 | 16 | 18 => 18
  | 8 => 19
  | 24 => 21
  | 10 | 12 => 26
  | _ => 27

/-- Rounded-up credits from the only three factorials favoring this support. -/
@[expose] def credit : ℕ → ℕ
  | 21 => 4
  | 22 => 13
  | 26 => 7
  | _ => 0

@[expose] def reverses (a : ℕ) : Bool := a == 21 || a == 22 || a == 26

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem small_weight_certificate : ∀ a : Fin 180, 2 ≤ a.val →
    (6^cost a*5^credit a)*(smallPart a)^2 ≤ (5^cost a*6^credit a)*a.val.factorial := by decide

set_option maxRecDepth 4096 in
theorem small_reverse_certificate : ∀ a : Fin 180, 2 ≤ a.val →
    ((a.val.factorial < (smallPart a)^2) ↔ reverses a = true) := by decide

/-- The simultaneous moduli of 2 and 3 already forced by each reversing term. -/
@[expose] def modulus : ℕ := 2^18*3^9

/-- Complementary indices affordable with at most two reversing terms. -/
@[expose] def losses : List ℕ :=
  [20,15,17,19,10,12,24,8,6,16,18,4,11,13,27,3,5,28,7,14,23,25,2]

/-- Primary residues precomputed once for the finite search. -/
@[expose] def residue : ℕ → ℕ
  | 2 | 3 | 4 => 1
  | 5 | 6 => 5
  | 7 | 8 | 9 => 35
  | 10 => 175
  | 11 | 12 => 1925
  | 13 => 25025
  | 14 => 175175
  | 15 | 16 => 875875
  | 17 | 18 => 14889875
  | 19 => 282907625
  | 20 => 1414538125
  | 21 => 4741986523
  | 22 | 23 | 24 => 564048233
  | 25 => 3781645121
  | 26 | 27 => 2723363405
  | 28 => 3584202779
  | _ => 1

set_option maxRecDepth 4096 in
theorem residue_table : ∀ a : Fin 29, 2 ≤ a.val → residue a = smallPart a % modulus := by decide

/-- Check all multiplicities of a possible losing factorial before advancing. -/
@[expose] def avoidsSigns : List ℕ → ℕ → ℕ → Bool
  | [], _, r => r != 1 && r+1 != modulus
  | a::rest, budget, r =>
    (List.range (budget/cost a+1)).all fun k =>
      avoidsSigns rest (budget-k*cost a) ((r * ((residue a)^k)) % modulus)

@[expose] def initialResidue (u v w : ℕ) : ℕ :=
  ((smallPart 21)^u * (smallPart 22)^v * (smallPart 26)^w) % modulus

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
theorem one_reversal_sieve : ∀ i j k : Fin 2, i.val+j.val+k.val = 1 →
    avoidsSigns losses (4*i.val+13*j.val+7*k.val) (initialResidue i j k) = true := by decide

end Erdos373SixPrime
