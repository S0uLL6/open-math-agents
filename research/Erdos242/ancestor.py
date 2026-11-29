"""Expose two consequences of private proofs in a merged, pinned ancestor reduction."""

import hashlib
from pathlib import Path
import subprocess


def ancestor_source(repo: Path) -> str:
    blob = "a648f26f9b89f774c292f12344dc0dfa654703ee"
    source = subprocess.check_output(["git", "cat-file", "blob", blob], cwd=repo)
    digest = "eabfbcbf3d20b6cb16c81c35c100bb66b6effe06c1d20672c3451b6322231f82"
    if hashlib.sha256(source).hexdigest() != digest:
        raise ValueError("Unexpected Erdos242 prime-power ancestor")
    text = source.decode()
    body = text[text.index("private theorem scale"):text.index("-- The Erdős–Straus numerator")]
    return """module
public import LeadingDenominator
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.ChineseRemainder
public section
open Filter
open scoped BigOperators
open Nat
namespace Erdos242Egyptian

""" + body + """
theorem ancestor_prime_power (p : ℕ) (hp : p.Prime) :
    ∃ k : ℕ, ∃ x y z, Represents (p^k) x y z := by
  obtain ⟨k,x,y,z,_,hs⟩ := solve_prime_power (a:=5) (by decide) hp
  exact ⟨k,x,y,z,hs⟩

theorem ancestor_scale_five {d n : ℕ} (hn : 0<n) (hd : d∣n)
    (h : ∃ x y z, Represents d x y z) : ∃ x y z, Represents n x y z :=
  scale (a:=5) hn hd h

#print axioms ancestor_prime_power
#print axioms ancestor_scale_five
end Erdos242Egyptian
"""
