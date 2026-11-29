module

public import Mathlib.NumberTheory.Primorial
public import Mathlib.Data.Nat.Log
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace Erdos396.LocalCarries

open Finset

/-- Primes in one multiplicative dyadic interval. -/
def primeSlice (a : ℕ) := (Ico (2^a) (2^(a+1))).filter Nat.Prime

/-- Primes in an interval where the logarithm varies by a factor of two. -/
def primeBand (a : ℕ) := (Ico (2^a) (2^(2*a))).filter Nat.Prime

private theorem slice_card (a : ℕ) : a*(primeSlice a).card ≤ 4*2^a := by
  let S := primeSlice a
  have lower : (2^a)^S.card≤∏ p∈S, p := by
    simpa only [Finset.prod_const,id_eq] using
      Finset.prod_le_prod' (f:=fun _ => 2^a) (g:=id) (fun p (hp:p∈S) =>
        (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).1)
  have sub : S⊆Nat.primesLE (2^(a+1)) := by
    intro p hp
    obtain ⟨hit,prime⟩ := Finset.mem_filter.mp hp
    exact Nat.mem_primesLE.mpr ⟨(Finset.mem_Ico.mp hit).2.le,prime⟩
  have upper : ∏ p∈S, p ≤ primorial (2^(a+1)) := by
    rw [primorial_eq_prod_primesLE]
    exact Finset.prod_le_prod_of_subset_of_one_le' sub (fun p hp _ => (Nat.prime_of_mem_primesLE hp).one_lt.le)
  have powbound := lower.trans (upper.trans (primorial_le_four_pow _))
  have power : 2^(a*S.card)≤2^(4*2^a) := by
    rw [show 4*2^a=2*2^(a+1) by rw [pow_succ]; ring,pow_mul 2 a S.card,pow_mul 2 2 (2^(a+1))]
    exact powbound
  exact Nat.le_of_not_gt fun bad => (Nat.pow_lt_pow_right (by decide : 1<2) bad).not_ge power

private theorem slice_reciprocals {a : ℕ} (ha : 0<a) :
    ∑ p∈primeSlice a, (1:ℝ)/p ≤ 4/a := by
  have each (p : ℕ) (hp : p∈primeSlice a) : (1:ℝ)/p ≤ 1/(2:ℝ)^a := by
    have low := (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).1
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast low)
  calc
    _ ≤ ∑ _p∈primeSlice a, 1/(2:ℝ)^a := Finset.sum_le_sum each
    _ = (primeSlice a).card / (2:ℝ)^a := by simp [div_eq_mul_inv]
    _ ≤ _ := by
      apply (div_le_div_iff₀ (by positivity) (by exact_mod_cast ha)).mpr
      have h : (a:ℝ)*(primeSlice a).card≤4*(2:ℝ)^a := by exact_mod_cast slice_card a
      linarith

theorem cover_sum_le (S : Finset ℕ) (F : ℕ→Finset ℕ) (g : ℕ→ℝ) (pos : ∀ x, 0≤g x) :
    ∑ x∈S.biUnion F, g x ≤ ∑ i∈S, ∑ x∈F i, g x := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.biUnion_insert,Finset.sum_insert ha]
    have eq := Finset.sum_union_inter (s₁:=F a) (s₂:=S.biUnion F) (f:=g)
    have non := Finset.sum_nonneg (s:=F a∩S.biUnion F) (fun i _ => pos i)
    linarith

/-- The reciprocal mass of a whole band p∈[2^a,2^(2a)) is absolutely
bounded, uniformly in the positive integer a. -/
theorem primeBand_reciprocals {a : ℕ} (ha : 0<a) :
    ∑ p∈primeBand a, (1:ℝ)/p ≤ 4 := by
  have sub : primeBand a ⊆ (range a).biUnion (fun j => primeSlice (a+j)) := by
    intro p hp
    obtain ⟨interval,prime⟩ := Finset.mem_filter.mp hp
    obtain ⟨lo,hi⟩ := Finset.mem_Ico.mp interval
    let k := Nat.log 2 p
    have kl : a≤k := Nat.le_log_of_pow_le (by decide) lo
    have ku : k<2*a := Nat.log_lt_of_lt_pow prime.ne_zero hi
    refine Finset.mem_biUnion.mpr ⟨k-a,Finset.mem_range.mpr (by omega),?_⟩
    rw [show a+(k-a)=k by omega]
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨Nat.pow_log_le_self _ prime.ne_zero,
      Nat.lt_pow_succ_log_self (by decide) _⟩,prime⟩
  calc
    _ ≤ ∑ p∈(range a).biUnion (fun j => primeSlice (a+j)), (1:ℝ)/p :=
      Finset.sum_le_sum_of_subset_of_nonneg sub (by intros; positivity)
    _ ≤ ∑ j∈range a, ∑ p∈primeSlice (a+j), (1:ℝ)/p := cover_sum_le _ _ _ (fun _ => by positivity)
    _ ≤ ∑ _j∈range a, (4:ℝ)/a := Finset.sum_le_sum (fun j _ =>
      (slice_reciprocals (a:=a+j) (by omega)).trans
        (div_le_div_of_nonneg_left (by norm_num) (by exact_mod_cast ha) (by exact_mod_cast Nat.le_add_right a j)))
    _ = 4 := by simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]; field_simp

end Erdos396.LocalCarries
