module
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public section

namespace Erdos242Egyptian

open Finset

/-- First cost moment of a finite Euler product over subsets. -/
theorem euler_subset_moment (Q : Finset ℕ) (g c : ℕ → ℝ) (hg : ∀ q, 0≤g q) :
    (∑ T ∈ Q.powerset, (∏ q ∈ T, g q) * ∑ q ∈ T, c q) =
    (∏ q ∈ Q, (1+g q)) * ∑ q ∈ Q, (g q/(1+g q))*c q := by
  classical
  induction Q using Finset.induction_on with
  | empty => simp
  | @insert p Q hnew ih =>
    have addpart :
        (∑ T ∈ Q.powerset, (∏ q ∈ insert p T, g q) * ∑ q ∈ insert p T, c q) =
        g p*c p*(∑ T ∈ Q.powerset, ∏ q ∈ T, g q) +
        g p*(∑ T ∈ Q.powerset, (∏ q ∈ T, g q) * ∑ q ∈ T, c q) := by
      rw [mul_sum,mul_sum,← sum_add_distrib]
      apply sum_congr rfl
      intro T hT
      have hnot : p∉T := fun h => hnew (mem_powerset.mp hT h)
      rw [prod_insert hnot,sum_insert hnot]
      ring
    rw [sum_powerset_insert hnew,addpart,← prod_one_add,ih,prod_insert hnew,sum_insert hnew]
    have hpos : 0<1+g p := by linarith [hg p]
    field_simp
    ring

/-- If the mean subset cost is at most C/2, at least half of the Euler product
comes from subsets of cost at most C. This bounds the truncated denominator
in Montgomery's arithmetic large sieve. -/
theorem half_euler_mass_below (Q : Finset ℕ) (g c : ℕ → ℝ) (hg : ∀ q, 0≤g q)
    (hc : ∀ q, 0≤c q) {C : ℝ} (hC : 0<C)
    (hmean : 2*(∑ q ∈ Q, (g q/(1+g q))*c q) ≤ C) :
    (∏ q ∈ Q, (1+g q)) ≤
      2*(∑ T ∈ Q.powerset.filter (fun T => ∑ q ∈ T, c q ≤ C), ∏ q ∈ T, g q) := by
  classical
  let good (T : Finset ℕ) := ∑ q ∈ T, c q ≤ C
  let W (T : Finset ℕ) := ∏ q ∈ T, g q
  let H := ∏ q ∈ Q, (1+g q)
  let A := ∑ T ∈ Q.powerset.filter good, W T
  let B := ∑ T ∈ Q.powerset.filter (fun T => ¬good T), W T
  have hw (T : Finset ℕ) : 0≤W T := prod_nonneg fun q _ => hg q
  have hH : 0≤H := prod_nonneg fun q _ => by linarith [hg q]
  have hsplit : A+B=H := by
    dsimp [A,B,H,W]
    rw [sum_filter_add_sum_filter_not, ← prod_one_add]
  have tail : C*B ≤ H*(∑ q ∈ Q, (g q/(1+g q))*c q) := calc
    C*B = ∑ T ∈ Q.powerset.filter (fun T => ¬good T), C*W T := by rw [← mul_sum]
    _ ≤ ∑ T ∈ Q.powerset.filter (fun T => ¬good T), W T * ∑ q ∈ T, c q := by
      apply sum_le_sum
      intro T ht
      rw [mul_comm (W T)]
      exact mul_le_mul_of_nonneg_right (le_of_not_ge (mem_filter.mp ht).2) (hw T)
    _ ≤ ∑ T ∈ Q.powerset, W T * ∑ q ∈ T, c q :=
      sum_le_sum_of_subset_of_nonneg (filter_subset ..) fun T _ _ =>
        mul_nonneg (hw T) (sum_nonneg fun q _ => hc q)
    _ = _ := euler_subset_moment Q g c hg
  have hB : 2*B ≤ H := by
    apply (mul_le_mul_iff_right₀ hC).mp
    nlinarith only [tail,mul_le_mul_of_nonneg_left hmean hH]
  change H ≤ 2*A
  linarith

#print axioms euler_subset_moment
#print axioms half_euler_mass_below

end Erdos242Egyptian
