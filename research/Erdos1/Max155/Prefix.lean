module
public import Init

/- The signed-difference search and rank bounds come from the merged maximum-155,
second-151 proof in lefttosolve2/open-math-agents. The underlying search and
envelope are credited there to alanglinais7, VashaTS, and Lexovian. The
nine-element extremal result is due to J. P. Grossman. This certificate
computes a new prefix of the neighboring maximum-155, second-at-most-150 step. -/

@[expose] public section
namespace Erdos1Max155
def FZ (c : Nat) : Nat := Nat.sub (Nat.sub (Nat.pow 2 (2*c+1)) 1) (Nat.pow 2 c)

def F0 : Nat := FZ 1450

/-- Add the element a, given as p = 2^a. -/
def fcommon (F p : Nat) : Nat := Nat.land (Nat.land F (Nat.mul F p)) (Nat.div F p)

/-- Candidates x with l = 2^lo ≤ 2^x < p = 2^hi that are free in F. -/
def fopts (l p F : Nat) : Nat := Nat.land (Nat.shiftRight F 1450) (Nat.sub p l)

/-- Existential over the set bits of bits, lowest first, in continuation-passing style. -/
noncomputable def pickK (q : Nat → Bool → Bool) (fuel bits : Nat) (k : Bool) : Bool :=
  Nat.rec (motive := fun _ => Nat → Bool)
    (fun bits => Nat.rec (motive := fun _ => Bool) k (fun _ _ => true) bits)
    (fun _ ih bits => Nat.rec (motive := fun _ => Bool) k
        (fun m _ => q (Nat.sub bits (Nat.land bits m)) (ih (Nat.land bits m))) bits) fuel bits

noncomputable def k1 (l1 p F : Nat) (k : Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) k (fun _ _ => true) (fopts l1 p F)

noncomputable def levelK (nxt : Nat → Nat → Bool → Bool) (l p F : Nat) (k : Bool) : Bool :=
  pickK (fun q k' => nxt q (fcommon F q) k') 160 (fopts l p F) k

noncomputable def k2 (l1 l2 : Nat) := levelK (k1 l1) l2
noncomputable def k3 (l1 l2 l3 : Nat) := levelK (k2 l1 l2) l3
noncomputable def k4 (l1 l2 l3 l4 : Nat) := levelK (k3 l1 l2 l3) l4
noncomputable def k5 (l1 l2 l3 l4 l5 : Nat) := levelK (k4 l1 l2 l3 l4) l5
noncomputable def k6 (l1 l2 l3 l4 l5 l6 : Nat) := levelK (k5 l1 l2 l3 l4 l5) l6
noncomputable def k7 (l1 l2 l3 l4 l5 l6 l7 : Nat) := levelK (k6 l1 l2 l3 l4 l5 l6) l7
noncomputable def k8 (l1 l2 l3 l4 l5 l6 l7 l8 : Nat) := levelK (k7 l1 l2 l3 l4 l5 l6 l7) l8


noncomputable def K1 : Nat → Nat → Bool → Bool := k1 (Nat.pow 2 2)
noncomputable def K2 : Nat → Nat → Bool → Bool := k2 (Nat.pow 2 2) (Nat.pow 2 25)
noncomputable def K3 : Nat → Nat → Bool → Bool := k3 (Nat.pow 2 2) (Nat.pow 2 25) (Nat.pow 2 44)
noncomputable def K4 : Nat → Nat → Bool → Bool := k4 (Nat.pow 2 2) (Nat.pow 2 25) (Nat.pow 2 44) (Nat.pow 2 74)
noncomputable def K5 : Nat → Nat → Bool → Bool := k5 (Nat.pow 2 2) (Nat.pow 2 25) (Nat.pow 2 44) (Nat.pow 2 74) (Nat.pow 2 100)
noncomputable def K6 : Nat → Nat → Bool → Bool := k6 (Nat.pow 2 2) (Nat.pow 2 25) (Nat.pow 2 44) (Nat.pow 2 74) (Nat.pow 2 100) (Nat.pow 2 120)
noncomputable def K7 : Nat → Nat → Bool → Bool := k7 (Nat.pow 2 2) (Nat.pow 2 25) (Nat.pow 2 44) (Nat.pow 2 74) (Nat.pow 2 100) (Nat.pow 2 120) (Nat.pow 2 134)
noncomputable def K8 : Nat → Nat → Bool → Bool := k8 (Nat.pow 2 2) (Nat.pow 2 25) (Nat.pow 2 44) (Nat.pow 2 74) (Nat.pow 2 100) (Nat.pow 2 120) (Nat.pow 2 134) (Nat.pow 2 143)
/-- Free mask after choosing the two largest elements 155 and 143. -/
def mask155_143 : Nat := fcommon (fcommon F0 (Nat.pow 2 155)) (Nat.pow 2 143)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
/-- At third value 134 the six unrestricted residual choices fail the certified rank bounds. -/
def maximum155_second143_third134 : PLift
    (levelK K6 (Nat.pow 2 134) (Nat.pow 2 135) mask155_143 false = false) :=
  ⟨by decide +kernel⟩

end Erdos1Max155
