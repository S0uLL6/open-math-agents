module

public import AdjacentBasin
public import LocalFrontier
public import Mathlib.NumberTheory.ArithmeticFunction.Misc

public section

open Finset Function

namespace Erdos414.OrbitWidth

private theorem square_divisor_odd {k : ℕ} (hk : 0<k) : Odd (k*k).divisors.card := by
  have nz := (Nat.mul_pos hk hk).ne'
  rw [Nat.card_divisors nz]
  simp only [Nat.factorization_mul hk.ne' hk.ne', Finsupp.add_apply]
  have h (S : Finset ℕ) : Odd (∏ p ∈ S, (k.factorization p + k.factorization p + 1)) := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a S ha ih =>
      rw [prod_insert ha]
      exact (show Odd (k.factorization a + k.factorization a + 1) from
        ⟨k.factorization a, by omega⟩).mul ih
  exact h _

private theorem parity_chain {P : ℕ → Prop} {l r : ℕ} (lr : l ≤ r) (par : r%2 = l%2) :
    (∀ n : ℕ, l ≤ n → n+2 ≤ r → (P n ↔ P (n+2))) → (P l ↔ P r) := by
  have hd : r = l+2*((r-l)/2) := by omega
  generalize he : (r-l)/2 = d at hd
  subst r
  clear he par lr
  induction d with
  | zero => simp
  | succ d ih =>
    intro h
    have hbound : l+2*(d+1) = l+2*d+2 := by omega
    rw [hbound] at h ⊢
    exact (ih (fun n hn hb => h n hn (by omega))).trans (h (l+2*d) (by omega) le_rfl)

private theorem enters_strip {s n R : ℕ} (hn : 0<n) (ns : n≤s)
    (jump : ∀ x : ℕ, x≤s → x.divisors.card≤R) :
    ∃ i : ℕ, s ≤ step^[i] n ∧ step^[i] n ≤ s+R := by
  by_cases eq : n=s
  · exact ⟨0, by simp [eq], by simp [eq]⟩
  obtain ⟨i, hx, hy⟩ := crosses hn (show n ≤ s-1 by omega)
  have tau := jump (step^[i] n) (by omega)
  change s-1 < step^[i] n + (step^[i] n).divisors.card at hy
  exact ⟨i+1, by rw [iterate_succ_apply']; change s≤_+_; omega,
    by rw [iterate_succ_apply']; change _+_≤s+R; omega⟩

/-- A square and a uniform jump bound determine how many pairs need to be checked. -/
theorem same_parity_short_barrier {k R Y : ℕ} (hk : 0<k) (hY : k*k+R ≤ Y)
    (jump : ∀ x : ℕ, x≤k*k → x.divisors.card≤R)
    (pairs : ∀ r : ℕ, k*k ≤ r → r+2 ≤ k*k+R → pairBy Y r (r+2))
    {a : ℕ} (ha : 0<a) (hak : a ≤ k*k) : reachesOneBy Y a := by
  let s := k*k
  let Good := reachesOneBy Y
  have sp : 0<s := Nat.mul_pos hk hk
  have hstep : step s ≤ s+R := Nat.add_le_add_left (jump s le_rfl) s
  have flipping : (step s)%2 ≠ s%2 := by
    have odd := Nat.odd_iff.mp (square_divisor_odd hk)
    change (s+s.divisors.card)%2 ≠ s%2
    change s.divisors.card%2=1 at odd
    omega
  have below : s+1 ≤ step s := by
    change s+1 ≤ s+s.divisors.card
    have h := card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr sp.ne'⟩
    omega
  have along (r : ℕ) (sr : s ≤ r) (hh : r+2 ≤ s+R) : Good r ↔ Good (r+2) :=
    basin_colours (by omega) (by omega) (pairs r sr hh)
  have initial : Good s ↔ Good (step s) := by
    have pv : pairBy Y s (step s) := iterate_pairBy (i := 1) sp (by simpa using hstep.trans hY)
    exact basin_colours sp (by omega) pv
  have bridge : Good s ↔ Good (s+1) :=
    initial.trans (parity_chain below (by omega) (fun n hl hr => along n (by omega) (hr.trans hstep))).symm
  have flat (x : ℕ) (hx : s≤x) (hxu : x≤s+R) : Good s ↔ Good x := by
    by_cases parity : x%2=s%2
    · exact parity_chain hx parity (fun n hl hr => along n hl (hr.trans hxu))
    · exact bridge.trans (parity_chain (show s+1≤x by omega) (by omega)
        (fun n hl hr => along n (by omega) (hr.trans hxu)))
  have meets (n : ℕ) (hp : 0<n) (ns : n≤s) : Good n ↔ Good s := by
    obtain ⟨i, hlo, hhi⟩ := enters_strip hp ns jump
    have hit := iterate_pairBy hp (hhi.trans hY)
    exact (basin_colours hp (by omega) hit).trans (flat _ hlo hhi).symm
  have one : Good 1 := ⟨0, by simp, 0, by simp, rfl, by simpa using (show 1≤Y by omega)⟩
  exact (meets a ha hak).mpr ((meets 1 (by decide) sp).mp one)

/-- The full square annulus gives the earlier square-root-size barrier. -/
theorem same_parity_square_barrier {k Y : ℕ} (hk : 0<k) (hY : k*k+2*k ≤ Y)
    (pairs : ∀ r : ℕ, k*k ≤ r → r+2 ≤ k*k+2*k → pairBy Y r (r+2))
    {a : ℕ} (ha : 0<a) (hak : a ≤ k*k) : reachesOneBy Y a := by
  apply same_parity_short_barrier hk hY (fun x hx => ?_) pairs ha hak
  have h := step_le_add (R:=k) hx
  change x+x.divisors.card ≤ x+2*k at h
  omega

/-- Fewer omissions than disjoint square bands ensure that some complete same-parity
barrier is available; specifying the successful square in advance is unnecessary. -/
theorem few_gap_two_failures {K M Y : ℕ} (hk : 0<K) (hY : (K+M)*(K+M) ≤ Y)
    (E : Finset ℕ) (small : E.card < M)
    (links : ∀ r ∈ Ico (K*K) ((K+M)*(K+M)), r ∉ E → pairBy Y r (r+2))
    {a : ℕ} (ha : 0<a) (hak : a≤K*K) : reachesOneBy Y a := by
  classical
  by_contra missing
  have witness (j : ℕ) (hj : j ∈ Ico K (K+M)) :
      ∃ r ∈ E, r ∈ Ico (j*j) ((j+1)*(j+1)) := by
    by_contra! none
    have hh := mem_Ico.mp hj
    have low := Nat.mul_self_le_mul_self hh.1
    have high := Nat.mul_self_le_mul_self (show j+1≤K+M by omega)
    have ident : (j+1)*(j+1)=j*j+2*j+1 := by ring
    apply missing (same_parity_square_barrier (show 0<j by omega) (by omega) ?_ ha (hak.trans low))
    intro r lo hi
    have localMem : r ∈ Ico (j*j) ((j+1)*(j+1)) := mem_Ico.mpr ⟨lo, by omega⟩
    apply links r (mem_Ico.mpr ⟨low.trans lo, (mem_Ico.mp localMem).2.trans_le high⟩)
    exact fun hr => none r hr localMem
  let pick (j : ℕ) := if h : j ∈ Ico K (K+M) then Classical.choose (witness j h) else 0
  have spec {j : ℕ} (hj : j ∈ Ico K (K+M)) :
      pick j ∈ E ∧ pick j ∈ Ico (j*j) ((j+1)*(j+1)) := by
    simpa only [pick, dif_pos hj] using Classical.choose_spec (witness j hj)
  have bound : (Ico K (K+M)).card ≤ E.card := by
    apply card_le_card_of_injOn pick (fun _ hj => (spec hj).1)
    intro i hi j hj eq
    have hI := mem_Ico.mp (spec hi).2
    have hJ := mem_Ico.mp (spec hj).2
    rcases lt_trichotomy i j with lt | h | gt
    · have le := Nat.mul_self_le_mul_self (show i+1≤j from lt)
      omega
    · exact h
    · have le := Nat.mul_self_le_mul_self (show j+1≤i from gt)
      omega
  have : M ≤ E.card := by simpa using bound
  omega

#print axioms few_gap_two_failures
#print axioms same_parity_square_barrier

end Erdos414.OrbitWidth
