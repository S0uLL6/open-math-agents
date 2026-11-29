module

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.Positivity

public section
namespace Erdos1052SeedBudget
namespace ForestSix
open Finset

/-- Each power of 3 used in a successor is charged this factor, up to three
times at each vertex. The total discount can be recovered from the budget. -/
@[expose] def rate : ℚ := 20173 / 20000
@[expose] def cost (p : ℕ) : ℕ :=
  if 27 ∣ p+1 then 3 else if 9 ∣ p+1 then 2 else if 3 ∣ p+1 then 1 else 0
def penalty (p : ℕ) : ℚ := rate ^ cost p
@[expose] def abundance (p : ℕ) : ℚ := ((p : ℚ)+1)/p
theorem abundance_eq (q : ℕ) : abundance q = ((q : ℚ)+1)/q := rfl
@[expose] def geometric (p : ℕ) : ℚ := ((p : ℚ)+1)/((p : ℚ)-1)

/-- An upper bound on the next vertex in each of the exceptional small chains,
stored as millionths above one. Zero selects the ordinary geometric bound. -/
def allowanceNum : ℕ → ℕ
  | 17 => 15874 | 47 => 1667 | 53 => 7351 | 67 => 934 | 71 => 3758 | 127 => 255
  | 191 => 223 | 211 => 2599 | 283 => 223 | 421 => 223 | 751 => 334 | _ => 0

def small : Finset ℕ := {17,47,53,67,71,127,191,211,283,421,751}
def allowance (q : ℕ) : ℚ := 1 + (allowanceNum q : ℚ)/1000000
def potential (q : ℕ) : ℚ :=
  (if q ∈ small then min (geometric q) (abundance q * allowance q) else geometric q) / penalty q

theorem rate_ge_one : 1 ≤ rate := by norm_num [rate]
theorem penalty_ge_one (q : ℕ) : 1 ≤ penalty q := one_le_pow₀ rate_ge_one
theorem penalty_pos (q : ℕ) : 0 < penalty q := lt_of_lt_of_le zero_lt_one (penalty_ge_one q)

theorem cost_le (q : ℕ) : cost q ≤ (q+1).factorization 3 := by
  unfold cost
  split_ifs with h27 h9 h3
  · exact (Nat.prime_three.pow_dvd_iff_le_factorization (Nat.succ_ne_zero q)).mp h27
  · exact (Nat.prime_three.pow_dvd_iff_le_factorization (Nat.succ_ne_zero q)).mp h9
  · exact Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero q) h3
  · exact Nat.zero_le _

theorem abundance_pos {q : ℕ} (hq : 2 ≤ q) : 0 < abundance q := by
  unfold abundance
  have : (0:ℚ) < q := by exact_mod_cast (show 0 < q by omega)
  positivity

theorem abundance_le_geometric {q : ℕ} (hq : 2 ≤ q) : abundance q ≤ geometric q := by
  have h : (1:ℚ) < q := by exact_mod_cast (show 1 < q by omega)
  exact div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)

theorem potential_bounds {q : ℕ} (hq : 2 ≤ q) :
    0 < potential q ∧ abundance q / penalty q ≤ potential q ∧ potential q ≤ geometric q := by
  have a := abundance_pos hq
  have g := abundance_le_geometric hq
  have h : 1 ≤ allowance q := by unfold allowance; exact le_add_of_nonneg_right (by positivity)
  have bigger := le_mul_of_one_le_right a.le h
  let b := if q ∈ small then min (geometric q) (abundance q * allowance q) else geometric q
  have lo : abundance q ≤ b := by dsimp [b]; split_ifs <;> simp_all
  have hi : b ≤ geometric q := by dsimp [b]; split_ifs <;> simp_all
  change 0 < b / penalty q ∧ abundance q / penalty q ≤ b / penalty q ∧ b / penalty q ≤ geometric q
  exact ⟨div_pos (a.trans_le lo) (penalty_pos q),
    div_le_div_of_nonneg_right lo (penalty_pos q).le,
    (div_le_self (a.le.trans lo) (penalty_ge_one q)).trans hi⟩

theorem geometric_anti {p q : ℕ} (qmin : 2 ≤ q) (le : q ≤ p) : geometric p ≤ geometric q := by
  have hq : (1:ℚ) < q := by exact_mod_cast (by omega : 1 < q)
  have hp : (q:ℚ) ≤ p := by exact_mod_cast le
  unfold geometric
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem geometric_step {p q : ℕ} (qmin : 2 ≤ q) (gap : 2*q ≤ p+1) :
    abundance q * geometric p ≤ geometric q := by
  have hq : (1:ℚ) < q := by exact_mod_cast (by omega : 1 < q)
  have hp : (2:ℚ)*q ≤ p+1 := by exact_mod_cast gap
  unfold abundance geometric
  rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) (by linarith)]
  nlinarith [mul_nonneg (show (0:ℚ) ≤ p+1-2*q by linarith) (show (0:ℚ) ≤ q+1 by positivity)]

theorem large_allowance : ∀ q ∈ small, geometric 9000 ≤ allowance q := by decide +kernel

/- For a small possible parent p=kq-1, checking at most 530 multipliers per
exceptional q suffices. Successors multiple of 5, 7, 11, or 13 are saturated. -/
abbrev admissibleBound (q k : ℕ) : Prop :=
  let p := q*k-1
  (¬ 5 ∣ p+1) → (¬ 7 ∣ p+1) → (¬ 11 ∣ p+1) → (¬ 13 ∣ p+1) → p.Prime → potential p ≤ allowance q


private theorem test17 : ∀ k : Fin 8, admissibleBound 17 k := by
  intro k
  obtain ⟨k,hk⟩ := k
  change admissibleBound 17 k
  interval_cases k
  · decide +kernel
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)) hp)
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide)) hp)
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)) hp)
  · intro _ _ _ _ _
    decide +kernel
  · decide +kernel
  · intro _ _ _ _ _
    decide +kernel
  · decide +kernel
private theorem test47 : ∀ k : Fin 26, admissibleBound 47 k := by
  intro k
  obtain ⟨k,hk⟩ := k
  change admissibleBound 47 k
  interval_cases k
  · decide +kernel
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)) hp)
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide)) hp)
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)) hp)
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 11) (by decide) (by decide) (by decide)) hp)
  · decide +kernel
  · intro _ _ _ _ _
    decide +kernel
  · decide +kernel
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide)) hp)
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)) hp)
  · decide +kernel
  · decide +kernel
  · intro _ _ _ _ _
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro _ _ _ _ _
    decide +kernel
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)) hp)
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide)) hp)
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)) hp)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)) hp)
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 7) (by decide) (by decide) (by decide)) hp)
  · decide +kernel
private theorem test53 : ∀ k : Fin 6, admissibleBound 53 k := by
  intro k
  obtain ⟨k,hk⟩ := k
  change admissibleBound 53 k
  interval_cases k
  · decide +kernel
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)) hp)
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide)) hp)
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)) hp)
  · intro _ _ _ _ _
    decide +kernel
  · decide +kernel
private theorem test67 : ∀ k : Fin 33, admissibleBound 67 k := by
  intro k
  obtain ⟨k,hk⟩ := k
  change admissibleBound 67 k
  interval_cases k
  · decide +kernel
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)) hp)
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 7) (by decide) (by decide) (by decide)) hp)
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)) hp)
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide)) hp)
  · decide +kernel
  · intro _ _ _ _ _
    decide +kernel
  · decide +kernel
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide)) hp)
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)) hp)
  · decide +kernel
  · decide +kernel
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 11) (by decide) (by decide) (by decide)) hp)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide)) hp)
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)) hp)
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide)) hp)
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)) hp)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)) hp)
  · intro _ _ _ _ _
    decide +kernel
  · decide +kernel
  · decide +kernel
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)) hp)
  · decide +kernel
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)) hp)
  · decide +kernel
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)) hp)
  · intro _ _ _ _ _
    decide +kernel
private theorem test71 : ∀ k : Fin 8, admissibleBound 71 k := by
  intro k
  obtain ⟨k,hk⟩ := k
  change admissibleBound 71 k
  interval_cases k
  · decide +kernel
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)) hp)
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide)) hp)
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)) hp)
  · intro _ _ _ _ _
    decide +kernel
  · decide +kernel
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide)) hp)
  · decide +kernel
private theorem test127 : ∀ k : Fin 62, admissibleBound 127 k := by
  intro k
  obtain ⟨k,hk⟩ := k
  change admissibleBound 127 k
  interval_cases k
  · decide +kernel
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)) hp)
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 11) (by decide) (by decide) (by decide)) hp)
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)) hp)
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide)) hp)
  · decide +kernel
  · intro _ _ _ _ _
    decide +kernel
  · decide +kernel
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide)) hp)
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)) hp)
  · decide +kernel
  · decide +kernel
  · intro _ _ _ _ _
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide)) hp)
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)) hp)
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide)) hp)
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)) hp)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)) hp)
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 11) (by decide) (by decide) (by decide)) hp)
  · decide +kernel
  · decide +kernel
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)) hp)
  · decide +kernel
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)) hp)
  · decide +kernel
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)) hp)
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 17) (by decide) (by decide) (by decide)) hp)
  · decide +kernel
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide)) hp)
  · decide +kernel
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 7) (by decide) (by decide) (by decide)) hp)
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)) hp)
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide)) hp)
  · decide +kernel
  · decide +kernel
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)) hp)
  · decide +kernel
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)) hp)
  · decide +kernel
  · decide +kernel
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide)) hp)
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)) hp)
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide)) hp)
  · decide +kernel
  · decide +kernel
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)) hp)
  · decide +kernel
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)) hp)
  · intro _ _ _ _ _
    decide +kernel
  · decide +kernel
  · decide +kernel
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)) hp)
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide)) hp)
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)) hp)
  · decide +kernel
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)) hp)
private theorem test191 : ∀ k : Fin 47, admissibleBound 191 k := by
  intro k
  obtain ⟨k,hk⟩ := k
  change admissibleBound 191 k
  interval_cases k
  · decide +kernel
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)) hp)
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide)) hp)
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)) hp)
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 7) (by decide) (by decide) (by decide)) hp)
  · decide +kernel
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide)) hp)
  · decide +kernel
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide)) hp)
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)) hp)
  · decide +kernel
  · decide +kernel
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 29) (by decide) (by decide) (by decide)) hp)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide)) hp)
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)) hp)
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 7) (by decide) (by decide) (by decide)) hp)
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)) hp)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)) hp)
  · intro _ _ _ _ _
    decide +kernel
  · decide +kernel
  · decide +kernel
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)) hp)
  · decide +kernel
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)) hp)
  · decide +kernel
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)) hp)
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide)) hp)
  · decide +kernel
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 43) (by decide) (by decide) (by decide)) hp)
  · decide +kernel
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide)) hp)
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)) hp)
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide)) hp)
  · decide +kernel
  · decide +kernel
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)) hp)
  · decide +kernel
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)) hp)
  · decide +kernel
  · decide +kernel
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide)) hp)
private theorem test211 : ∀ k : Fin 4, admissibleBound 211 k := by
  intro k
  obtain ⟨k,hk⟩ := k
  change admissibleBound 211 k
  interval_cases k
  · decide +kernel
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)) hp)
  · intro _ _ _ _ _
    decide +kernel
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)) hp)
private theorem test283 : ∀ k : Fin 32, admissibleBound 283 k := by
  intro k
  obtain ⟨k,hk⟩ := k
  change admissibleBound 283 k
  interval_cases k
  · decide +kernel
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)) hp)
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide)) hp)
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)) hp)
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide)) hp)
  · decide +kernel
  · intro _ _ _ _ _
    decide +kernel
  · decide +kernel
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 31) (by decide) (by decide) (by decide)) hp)
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)) hp)
  · decide +kernel
  · decide +kernel
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide)) hp)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide)) hp)
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)) hp)
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 11) (by decide) (by decide) (by decide)) hp)
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)) hp)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)) hp)
  · intro _ _ _ _ _
    decide +kernel
  · decide +kernel
  · decide +kernel
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)) hp)
  · decide +kernel
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)) hp)
  · decide +kernel
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)) hp)
private theorem test421 : ∀ k : Fin 22, admissibleBound 421 k := by
  intro k
  obtain ⟨k,hk⟩ := k
  change admissibleBound 421 k
  interval_cases k
  · decide +kernel
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)) hp)
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 29) (by decide) (by decide) (by decide)) hp)
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)) hp)
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide)) hp)
  · decide +kernel
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide)) hp)
  · decide +kernel
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 7) (by decide) (by decide) (by decide)) hp)
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)) hp)
  · decide +kernel
  · decide +kernel
  · intro _ _ _ _ _
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide)) hp)
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)) hp)
  · intro _ _ _ _ _
    decide +kernel
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)) hp)
  · decide +kernel
  · decide +kernel
private theorem test751 : ∀ k : Fin 8, admissibleBound 751 k := by
  intro k
  obtain ⟨k,hk⟩ := k
  change admissibleBound 751 k
  interval_cases k
  · decide +kernel
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)) hp)
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 19) (by decide) (by decide) (by decide)) hp)
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)) hp)
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide)) hp)
  · decide +kernel
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide)) hp)
  · decide +kernel

theorem small_parents {q k : ℕ} (hq : q ∈ small) : admissibleBound q k := by
  simp only [small, mem_insert, mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · by_cases h : k < 8
    · exact test17 ⟨k,h⟩
    · intro _ _ _ _ _
      exact ((potential_bounds (q := 17*k-1) (by omega)).2.2.trans
        (geometric_anti (q := 128) (by decide) (by omega))).trans (by decide +kernel)
  · by_cases h : k < 26
    · exact test47 ⟨k,h⟩
    · intro _ _ _ _ _
      exact ((potential_bounds (q := 47*k-1) (by omega)).2.2.trans
        (geometric_anti (q := 1202) (by decide) (by omega))).trans (by decide +kernel)
  · by_cases h : k < 6
    · exact test53 ⟨k,h⟩
    · intro _ _ _ _ _
      exact ((potential_bounds (q := 53*k-1) (by omega)).2.2.trans
        (geometric_anti (q := 275) (by decide) (by omega))).trans (by decide +kernel)
  · by_cases h : k < 33
    · exact test67 ⟨k,h⟩
    · intro _ _ _ _ _
      exact ((potential_bounds (q := 67*k-1) (by omega)).2.2.trans
        (geometric_anti (q := 2144) (by decide) (by omega))).trans (by decide +kernel)
  · by_cases h : k < 8
    · exact test71 ⟨k,h⟩
    · intro _ _ _ _ _
      exact ((potential_bounds (q := 71*k-1) (by omega)).2.2.trans
        (geometric_anti (q := 535) (by decide) (by omega))).trans (by decide +kernel)
  · by_cases h : k < 62
    · exact test127 ⟨k,h⟩
    · intro _ _ _ _ _
      exact ((potential_bounds (q := 127*k-1) (by omega)).2.2.trans
        (geometric_anti (q := 7846) (by decide) (by omega))).trans (by decide +kernel)
  · by_cases h : k < 47
    · exact test191 ⟨k,h⟩
    · intro _ _ _ _ _
      exact ((potential_bounds (q := 191*k-1) (by omega)).2.2.trans
        (geometric_anti (q := 8971) (by decide) (by omega))).trans (by decide +kernel)
  · by_cases h : k < 4
    · exact test211 ⟨k,h⟩
    · intro _ _ _ _ _
      exact ((potential_bounds (q := 211*k-1) (by omega)).2.2.trans
        (geometric_anti (q := 772) (by decide) (by omega))).trans (by decide +kernel)
  · by_cases h : k < 32
    · exact test283 ⟨k,h⟩
    · intro _ _ _ _ _
      exact ((potential_bounds (q := 283*k-1) (by omega)).2.2.trans
        (geometric_anti (q := 8971) (by decide) (by omega))).trans (by decide +kernel)
  · by_cases h : k < 22
    · exact test421 ⟨k,h⟩
    · intro _ _ _ _ _
      exact ((potential_bounds (q := 421*k-1) (by omega)).2.2.trans
        (geometric_anti (q := 8971) (by decide) (by omega))).trans (by decide +kernel)
  · by_cases h : k < 8
    · exact test751 ⟨k,h⟩
    · intro _ _ _ _ _
      exact ((potential_bounds (q := 751*k-1) (by omega)).2.2.trans
        (geometric_anti (q := 5991) (by decide) (by omega))).trans (by decide +kernel)

theorem edge_bound {p q : ℕ} (qmin : 2 ≤ q) (pmin : 2 ≤ p) (prime : p.Prime)
    (divides : q ∣ p+1) (gap : 2*q ≤ p+1)
    (h5 : ¬ 5 ∣ p+1) (h7 : ¬ 7 ∣ p+1) (h11 : ¬ 11 ∣ p+1) (h13 : ¬ 13 ∣ p+1) :
    abundance q / penalty q * potential p ≤ potential q := by
  have pos := abundance_pos qmin
  have ub := (potential_bounds pmin).2.2
  change abundance q / penalty q * potential p ≤ _ / penalty q
  rw [div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (penalty_pos q).le
  have step := (mul_le_mul_of_nonneg_left ub pos.le).trans (geometric_step qmin gap)
  split_ifs with inSmall
  · apply le_min step
    apply mul_le_mul_of_nonneg_left _ pos.le
    by_cases big : 9000 ≤ p
    · exact (ub.trans (geometric_anti (by decide) big)).trans (large_allowance q inSmall)
    · obtain ⟨k,hk⟩ := divides
      have bound : k < 9001 / q + 1 := by
        have : k ≤ 9001 / q := (Nat.le_div_iff_mul_le (by omega)).2 (by rw [Nat.mul_comm, ← hk]; omega)
        omega
      have eq : q*k-1 = p := by omega
      have H := small_parents (k := k) inSmall
      change (¬ 5 ∣ q*k-1+1) → (¬ 7 ∣ q*k-1+1) → (¬ 11 ∣ q*k-1+1) →
        (¬ 13 ∣ q*k-1+1) → (q*k-1).Prime → potential (q*k-1) ≤ allowance q at H
      rw [eq] at H
      exact H h5 h7 h11 h13 prime
  · exact step

def exceptionalLeaves : Finset ℕ := {17,47,53,71,127,191}
def leafCap (q : ℕ) : ℚ := max 1 (potential q)

theorem mixed_large {q : ℕ} (large : 233 ≤ q) (mixed : 3 ∣ q+1) :
    potential q ≤ 1 := by
  have hcost : 1 ≤ cost q := by unfold cost; split_ifs <;> omega
  have hrate : rate ≤ penalty q := by
    simpa [penalty] using pow_le_pow_right₀ rate_ge_one hcost
  have hgeom := (geometric_anti (by decide : 2 ≤ 233) large).trans
    (show geometric 233 ≤ rate by decide +kernel)
  unfold potential
  apply (div_le_one (penalty_pos q)).mpr
  split_ifs <;> first | exact hgeom.trans hrate | exact (min_le_left _ _).trans (hgeom.trans hrate)

set_option maxRecDepth 8192 in
theorem small_mixed_values {q : ℕ} (pr : q.Prime) (lt : q < 233) (mixed : 3 ∣ q+1)
    (excluded : q ∉ ({2,3,5,7,11,23,31} : Finset ℕ))
    (leaf : ∀ r, r.Prime → r ∣ q+1 → r=2 ∨ r=3) :
    q ∈ exceptionalLeaves ∨ potential q ≤ 1 := by
  have cert : ∀ i : Fin 78, let n := 3*(i:ℕ)-1
      n.Prime → n ∉ ({2,3,5,7,11,23,31}:Finset ℕ) →
      (∀ r, r.Prime → r ∣ n+1 → r=2 ∨ r=3) →
      n ∈ exceptionalLeaves ∨ n = 107 := by
    intro ⟨i,hi⟩
    interval_cases i <;> dsimp only
    · intro hp; exact absurd hp (by decide)
    · intro _ e; exact (e (by decide)).elim
    · intro _ e; exact (e (by decide)).elim
    · intro hp; exact absurd hp (by decide)
    · intro _ e; exact (e (by decide)).elim
    · intro hp; exact absurd hp (by decide)
    · intro _ _ _; decide +kernel
    · intro hp; exact absurd hp (by decide)
    · intro _ e; exact (e (by decide)).elim
    · intro hp; exact absurd hp (by decide)
    · intro _ _ h; have := h 5 (by decide) (by decide); omega
    · intro hp; exact absurd hp (by decide)
    · intro hp; exact absurd hp (by decide)
    · intro hp; exact absurd hp (by decide)
    · intro _ _ h; have := h 7 (by decide) (by decide); omega
    · intro hp; exact absurd hp (by decide)
    · intro _ _ _; decide +kernel
    · intro hp; exact absurd hp (by decide)
    · intro _ _ _; decide +kernel
    · intro hp; exact absurd hp (by decide)
    · intro _ _ h; have := h 5 (by decide) (by decide); omega
    · intro hp; exact absurd hp (by decide)
    · intro hp; exact absurd hp (by decide)
    · intro hp; exact absurd hp (by decide)
    · intro _ _ _; decide +kernel
    · intro hp; exact absurd hp (by decide)
    · intro hp; exact absurd hp (by decide)
    · intro hp; exact absurd hp (by decide)
    · intro _ _ h; have := h 7 (by decide) (by decide); omega
    · intro hp; exact absurd hp (by decide)
    · intro _ _ h; have := h 5 (by decide) (by decide); omega
    · intro hp; exact absurd hp (by decide)
    · intro hp; exact absurd hp (by decide)
    · intro hp; exact absurd hp (by decide)
    · intro _ _ h; have := h 17 (by decide) (by decide); omega
    · intro hp; exact absurd hp (by decide)
    · intro _ _ _; decide +kernel
    · intro hp; exact absurd hp (by decide)
    · intro _ _ h; have := h 19 (by decide) (by decide); omega
    · intro hp; exact absurd hp (by decide)
    · intro hp; exact absurd hp (by decide)
    · intro hp; exact absurd hp (by decide)
    · intro hp; exact absurd hp (by decide)
    · intro hp; exact absurd hp (by decide)
    · intro _ _ h; have := h 11 (by decide) (by decide); omega
    · intro hp; exact absurd hp (by decide)
    · intro _ _ h; have := h 23 (by decide) (by decide); omega
    · intro hp; exact absurd hp (by decide)
    · intro hp; exact absurd hp (by decide)
    · intro hp; exact absurd hp (by decide)
    · intro _ _ h; have := h 5 (by decide) (by decide); omega
    · intro hp; exact absurd hp (by decide)
    · intro hp; exact absurd hp (by decide)
    · intro hp; exact absurd hp (by decide)
    · intro hp; exact absurd hp (by decide)
    · intro hp; exact absurd hp (by decide)
    · intro _ _ h; have := h 7 (by decide) (by decide); omega
    · intro hp; exact absurd hp (by decide)
    · intro _ _ h; have := h 29 (by decide) (by decide); omega
    · intro hp; exact absurd hp (by decide)
    · intro _ _ h; have := h 5 (by decide) (by decide); omega
    · intro hp; exact absurd hp (by decide)
    · intro hp; exact absurd hp (by decide)
    · intro hp; exact absurd hp (by decide)
    · intro _ _ _; decide +kernel
    · intro hp; exact absurd hp (by decide)
    · intro _ _ h; have := h 11 (by decide) (by decide); omega
    · intro hp; exact absurd hp (by decide)
    · intro hp; exact absurd hp (by decide)
    · intro hp; exact absurd hp (by decide)
    · intro hp; exact absurd hp (by decide)
    · intro hp; exact absurd hp (by decide)
    · intro hp; exact absurd hp (by decide)
    · intro hp; exact absurd hp (by decide)
    · intro hp; exact absurd hp (by decide)
    · intro hp; exact absurd hp (by decide)
    · intro _ _ h; have := h 19 (by decide) (by decide); omega
    · intro hp; exact absurd hp (by decide)
  obtain ⟨i,hi⟩ := mixed
  have eq : 3*i-1 = q := by omega
  have H := cert ⟨i,by omega⟩
  change (3*i-1).Prime → (3*i-1) ∉ _ → (∀ r : ℕ, r.Prime → r ∣ 3*i-1+1 → r=2 ∨ r=3) →
    (3*i-1) ∈ exceptionalLeaves ∨ (3*i-1) = 107 at H
  rw [eq] at H
  rcases H pr excluded leaf with h | h
  · exact Or.inl h
  · change q = 107 at h
    rw [h]
    exact Or.inr (by decide +kernel)

theorem exceptional_product :
    rate^6 * (∏ q ∈ exceptionalLeaves, leafCap q) * (2048/2047) < 11398/10000 := by
  decide +kernel

end ForestSix
end Erdos1052SeedBudget
