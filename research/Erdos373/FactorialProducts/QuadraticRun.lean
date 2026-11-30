module

public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Mathlib.Algebra.GroupWithZero.Units.Equiv
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

public section
namespace Erdos373QuadraticRun
open Finset

/-- Translating the quadratic character by two distinct shifts gives
autocorrelation minus one. The change of variable is a permutation
of the field when inversion at zero is defined as zero. -/
theorem correlation {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (oddChar : ringChar F ≠ 2) {a b : F} (different : a ≠ b) :
    (∑ x : F, quadraticChar F (x+a) * quadraticChar F (x+b)) = -1 := by
  classical
  let d := a-b
  have dn : d≠0 := sub_ne_zero.mpr different
  let permutation : F ≃ F :=
    (((Equiv.addRight b).trans (Equiv.inv F)).trans (Equiv.mulLeft₀ d dn)).trans
      (Equiv.addLeft 1)
  have form (x : F) : permutation x = 1+d/(x+b) := by
    simp [permutation,div_eq_mul_inv]
  have localEq (x : F) :
      quadraticChar F (x+a) * quadraticChar F (x+b) =
        quadraticChar F (permutation x) - (if x+b=0 then 1 else 0) := by
    rw [form]
    by_cases zero : x+b=0
    · simp [zero]
    · rw [if_neg zero,sub_zero]
      have e : 1+d/(x+b) = (x+a)/(x+b) := by
        apply (eq_div_iff zero).mpr
        rw [add_mul,one_mul,div_mul_cancel₀ _ zero]
        dsimp [d]
        ring
      rw [e,div_eq_mul_inv,map_mul]
      have inv : quadraticChar F (x+b)⁻¹ = quadraticChar F (x+b) := by
        have h : quadraticChar F (x+b) * quadraticChar F (x+b)⁻¹ = 1 := by
          rw [←map_mul,mul_inv_cancel₀ zero,map_one]
        rcases quadraticChar_dichotomy zero with ha|ha <;> rw [ha] at h ⊢ <;> linarith
      rw [inv]
  have sum0 : (∑ x : F, quadraticChar F (permutation x)) = 0 :=
    (Equiv.sum_comp permutation (quadraticChar F)).trans (quadraticChar_sum_zero oddChar)
  have sum1 : (∑ x : F, if x+b=0 then (1:ℤ) else 0) = 1 := by
    rw [Finset.sum_eq_single (-b)]
    · simp
    · intro x _ h
      exact if_neg (fun zero => h (eq_neg_of_add_eq_zero_left zero))
    · simp
  simp_rw [localEq]
  rw [sum_sub_distrib,sum0,sum1]
  norm_num

/-- The squared sliding character sum has total at most field size times
the number of distinct shifts. -/
theorem second_moment {F ι : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype ι]
    (oddChar : ringChar F ≠ 2) (shift : ι → F) (distinct : Function.Injective shift) :
    (∑ x : F, (∑ i : ι, quadraticChar F (x+shift i))^2) ≤
      (Fintype.card ι : ℤ) * Fintype.card F := by
  classical
  have bound (i j : ι) :
      (∑ x : F, quadraticChar F (x+shift i) * quadraticChar F (x+shift j)) ≤
        if i=j then (Fintype.card F : ℤ) else 0 := by
    by_cases h : i=j
    · subst j
      rw [if_pos rfl]
      calc
        _ ≤ ∑ _x : F, (1:ℤ) := by
          apply sum_le_sum
          intro x _
          by_cases z : x+shift i=0
          · simp [z]
          · simpa only [←pow_two,quadraticChar_sq_one z] using le_rfl
        _ = _ := by simp
    · rw [if_neg h,correlation oddChar (distinct.ne h)]
      norm_num
  calc
    _ = ∑ i : ι, ∑ j : ι, ∑ x : F,
        quadraticChar F (x+shift i) * quadraticChar F (x+shift j) := by
      simp_rw [pow_two,sum_mul,mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      rw [sum_comm]
    _ ≤ ∑ i : ι, ∑ j : ι, if i=j then (Fintype.card F : ℤ) else 0 :=
      sum_le_sum fun i _ => sum_le_sum fun j _ => bound i j
    _ = _ := by simp

/-- For an injective progression of half-length m, a constant run of length
2m forces m² to be at most the number of field elements. -/
theorem constant_run_bound {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (oddChar : ringChar F ≠ 2) {m : ℕ} (a step : F)
    (distinct : Function.Injective fun i : Fin m => (i.val : F)*step)
    (run : ∀ j : ℕ, j<2*m → quadraticChar F (a+(j:F)*step)=1) :
    m^2 ≤ Fintype.card F := by
  classical
  let shifts := fun i : Fin m => (i.val:F)*step
  let starts := fun i : Fin m => a+shifts i
  let score := fun x : F => (∑ i : Fin m, quadraticChar F (x+shifts i))^2
  have starts_injective : Function.Injective starts := fun i j eq =>
    distinct (add_left_cancel eq)
  have scores (i : Fin m) : score (starts i) = (m:ℤ)^2 := by
    have each (j : Fin m) : quadraticChar F (starts i+shifts j)=1 := by
      have z := run (i.val+j.val) (by have := i.isLt; have := j.isLt; omega)
      simpa only [Nat.cast_add,add_mul,←add_assoc,starts,shifts] using z
    change (∑ j : Fin m, quadraticChar F (starts i+shifts j))^2 = _
    simp_rw [each]
    simp
  have lower : (m:ℤ)^3 ≤ ∑ x : F, score x := by
    calc
      _ = ∑ i : Fin m, score (starts i) := by simp [scores,pow_succ]; ring
      _ = ∑ x ∈ univ.image starts, score x := (sum_image starts_injective.injOn).symm
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => sq_nonneg _
  have both := lower.trans (second_moment oddChar shifts distinct)
  rw [Fintype.card_fin] at both
  by_cases hm : m=0
  · simp [hm]
  have hm0 : (0:ℤ)<m := by exact_mod_cast Nat.pos_of_ne_zero hm
  have hbound : (m:ℤ)^2 ≤ Fintype.card F := by
    by_contra! h
    nlinarith only [both, mul_pos hm0 (sub_pos.mpr h)]
  exact_mod_cast hbound

#print axioms correlation
#print axioms second_moment
#print axioms constant_run_bound

end Erdos373QuadraticRun
