module

public import OrbitWidth
public import CubicDivisorBound
public import TrillionWindow

@[expose] public section

open Function

namespace Erdos414.OrbitWidth.Trillion

/-- The forward orbit hits the named common vertex. -/
def Arrives (x : ℕ) : Prop := ∃ i : ℕ, step^[i] x = common

theorem arrives_target : Arrives common := ⟨0,rfl⟩

theorem arrives_from_count {x c y : ℕ} (cnt : x.divisors.card=c) (next : x+c=y)
    (arrives : Arrives y) : Arrives x := by
  obtain ⟨i, hi⟩ := arrives
  refine ⟨i+1, ?_⟩
  rw [iterate_succ_apply, show step x = y by simpa only [step,cnt] using next]
  exact hi

/-- At this offset the edge stays below the cut, or it leads to the common vertex. -/
def Safe (d : ℕ) : Prop := step (cut-d) ≤ cut ∨ Arrives (cut-d)

theorem safe_of_bound {d : ℕ} (inside : d≤cut) (bound : (cut-d).divisors.card ≤ d) : Safe d :=
  Or.inl (by change cut-d+(cut-d).divisors.card ≤ cut; omega)

theorem safe_of_count {d c : ℕ} (inside : d≤cut) (cnt : (cut-d).divisors.card=c)
    (bound : c≤d) : Safe d := safe_of_bound inside (cnt.le.trans bound)

theorem distant_safe {d : ℕ} (inside : d≤cut) (far : 50000≤d) : Safe d := by
  apply safe_of_bound inside
  have cube := divisor_cube_bound (cut-d)
  have range : 96*cut < 50000^3 := by decide
  by_contra! big
  have large : 50000^3 ≤ (cut-d).divisors.card^3 :=
    Nat.pow_le_pow_left (by omega) 3
  omega

inductive SafeList : List ℕ → Prop
  | nil : SafeList []
  | cons {d : ℕ} {ds : List ℕ} : Safe d → SafeList ds → SafeList (d::ds)

theorem SafeList.member {ds : List ℕ} (checked : SafeList ds) {d : ℕ}
    (member : d∈ds) : Safe d := by
  induction checked with
  | nil => simp at member
  | cons first rest ih =>
    rcases List.mem_cons.mp member with rfl | hm
    · exact first
    · exact ih hm

/-- A sequence of adjacent scans; each block is checked in its own kernel invocation. -/
inductive Blocks : ℕ → ℕ → Prop
  | nil {s : ℕ} : Blocks s 0
  | cons {s n : ℕ} : scan s=true → Blocks (s+1000) n → Blocks s (n+1)

theorem Blocks.find {s n d : ℕ} (checked : Blocks s n) (lo : s≤d) (hi : d<s+1000*n) :
    Coarse.roughTau (cut-d) ≤ d ∨ d∈exceptions := by
  induction checked with
  | nil => omega
  | @cons s n pass _ ih =>
    by_cases first : d<s+1000
    · exact scanned pass lo first
    · apply ih (by omega)
      omega

theorem global_of_checks (blocks : Blocks 0 51) (exactChecks : SafeList exceptions) :
    ∀ a : ℕ, 0<a → a≤cut → Arrives a := by
  intro a ha inside
  obtain ⟨k, lo, hi⟩ := crosses ha inside
  let x := step^[k] a
  have hx : x≤cut := lo
  let d := cut-x
  have hd : d≤cut := Nat.sub_le _ _
  have source : cut-d=x := by dsimp [d]; omega
  have hsafe : Safe d := by
    by_cases remote : 50000≤d
    · exact distant_safe hd remote
    · rcases blocks.find (d:=d) (by omega) (by omega) with small | exceptional
      · have cutLarge : 51000<cut := by decide
        exact safe_of_bound hd ((Coarse.card_le_roughTau (cut-d) (by omega)).trans small)
      · exact exactChecks.member exceptional
  rcases hsafe with noCross | hits
  · rw [source] at noCross
    exact (hi.not_ge noCross).elim
  · rw [source] at hits
    obtain ⟨j, reaches⟩ := hits
    exact ⟨j+k, by simpa only [iterate_add_apply] using reaches⟩

end Erdos414.OrbitWidth.Trillion
