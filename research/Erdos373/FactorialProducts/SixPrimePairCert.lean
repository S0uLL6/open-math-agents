module

public import SixPrimeGeneratorsCert
public import Mathlib.Tactic.FinCases
public import Mathlib.Data.Fintype.Basic
meta import Lean.Elab.Command
meta import Lean.Meta.WHNF

public section

namespace Erdos373SixPrime

set_option maxRecDepth 4096
set_option maxHeartbeats 10000000

private abbrev check (offset budget r : ℕ) :=
  avoidsSigns (losses.drop offset) budget r = true

private theorem fromHead {a : ℕ} {rest : List ℕ} {b r : ℕ}
    (hh : ∀ k : Fin (b/cost a+1), avoidsSigns rest (b-k.val*cost a)
      ((r * residue a^k.val)%modulus) = true) : avoidsSigns (a::rest) b r = true :=
  List.all_eq_true.mpr fun k hk => hh ⟨k,List.mem_range.mp hk⟩

/- Splitting only affects the size of each kernel reduction. The leaves use
`decide`; an internal node combines them using `fromHead` and all possible
multiplicities. No output of the metaprogram serves as a mathematical axiom. -/
open Lean Elab Command in
private meta def emitRowCommand (source : String) : CommandElabM Unit := do
  match Parser.runParserCategory (← getEnv) `command source with
  | .ok command => elabCommand command
  | .error message => throwError "{message}"

open Lean Elab Command in
private meta def readNumeral (term : Expr) : CommandElabM Nat := liftTermElabM do
  let value ← Meta.withTransparency .all (Meta.whnf term)
  if let .lit (.natVal n) := value then return n
  throwError "expected a numerical value for {term}"

open Lean Elab Command in
private meta partial def readWeights (term : Expr) : CommandElabM (List (Nat × Nat)) := do
  let values ← liftTermElabM (Meta.withTransparency .all (Meta.whnf term))
  if values.isAppOfArity ``List.nil 1 then return []
  unless values.isAppOfArity ``List.cons 3 do throwError "expected a concrete list"
  let a := values.getArg! 1
  let price ← readNumeral (mkApp (mkConst ``cost) a)
  let factor ← readNumeral (mkApp (mkConst ``residue) a)
  return (price,factor) :: (← readWeights (values.getArg! 2))

private meta def numberOfLeaves : List (ℕ × ℕ) → ℕ → ℕ
  | [], _ => 1
  | (price,_)::rest, budget => Id.run do
    let mut count := 0
    for k in [:budget/price+1] do
      count := count + numberOfLeaves rest (budget-k*price)
      if 500 < count then break
    return count

open Lean Elab Command in
private meta def emitRows (name : String) (offset budget r m : ℕ) : List (ℕ × ℕ) → CommandElabM Unit
  | [] => emitRowCommand s!"private theorem {name} : check {offset} {budget} {r} := by decide"
  | (price,factor)::rest => do
    let statement := s!"private theorem {name} : check {offset} {budget} {r} := by"
    if numberOfLeaves ((price,factor)::rest) budget ≤ 500 then
      emitRowCommand (statement ++ " decide")
    else
      let n := budget/price+1
      let mut proof := s!"\n  apply fromHead\n  intro k\n  change Fin {n} at k\n  fin_cases k"
      for k in [:n] do
        let child := s!"{name}_{k}"
        emitRows child (offset+1) (budget-k*price) ((r*Nat.pow factor k)%m) m rest
        proof := proof ++ s!"\n  · exact {child}"
      emitRowCommand (statement ++ proof)

open Lean Elab Command in
elab "check_reversing_pair " name:ident u:num v:num w:num : command => do
  let i := u.getNat
  let j := v.getNat
  let k := w.getNat
  let start ← readNumeral (mkApp3 (mkConst ``initialResidue) (mkNatLit i) (mkNatLit j) (mkNatLit k))
  let m ← readNumeral (mkConst ``modulus)
  let weights ← readWeights (mkConst ``losses)
  emitRows name.getId.toString 0 (4*i+13*j+7*k) start m weights

check_reversing_pair pair002 0 0 2
check_reversing_pair pair011 0 1 1
check_reversing_pair pair020 0 2 0
check_reversing_pair pair101 1 0 1
check_reversing_pair pair110 1 1 0
check_reversing_pair pair200 2 0 0

/-- The signed residue rejects all six multisets of two reversing terms. -/
theorem two_reversal_sieve (i j k : Fin 3) (ht : i.val+j.val+k.val = 2) :
    avoidsSigns losses (4*i.val+13*j.val+7*k.val) (initialResidue i j k) = true := by
  have cases : (i.val=0 ∧ j.val=0 ∧ k.val=2) ∨ (i.val=0 ∧ j.val=1 ∧ k.val=1) ∨
      (i.val=0 ∧ j.val=2 ∧ k.val=0) ∨ (i.val=1 ∧ j.val=0 ∧ k.val=1) ∨
      (i.val=1 ∧ j.val=1 ∧ k.val=0) ∨ (i.val=2 ∧ j.val=0 ∧ k.val=0) := by omega
  rcases cases with ⟨hi,hj,hk⟩ | ⟨hi,hj,hk⟩ | ⟨hi,hj,hk⟩ | ⟨hi,hj,hk⟩ | ⟨hi,hj,hk⟩ | ⟨hi,hj,hk⟩ <;>
    rw [hi,hj,hk]
  · exact pair002
  · exact pair011
  · exact pair020
  · exact pair101
  · exact pair110
  · exact pair200

end Erdos373SixPrime
