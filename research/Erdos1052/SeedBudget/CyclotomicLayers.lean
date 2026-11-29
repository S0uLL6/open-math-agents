module

public import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Data.ZMod.Basic

/-! Each distinct odd prime in an exponent doubles the number of positive
cyclotomic factors that are 3 modulo 4. -/
public section
namespace Erdos1052SeedBudget
open Polynomial

/-- Products corresponding to all sublists, including the empty sublist. -/
def layerIndices : List ℕ → List ℕ
  | [] => [1]
  | p :: ps => layerIndices ps ++ (layerIndices ps).map (· * p)

def validLayers : List ℕ → Prop
  | [] => True
  | p :: ps => p.Prime ∧ 2 < p ∧ ¬ p ∣ ps.prod ∧ validLayers ps

theorem layer_count (ps : List ℕ) : (layerIndices ps).length = 2 ^ ps.length := by
  induction ps with
  | nil => simp [layerIndices]
  | cons p ps ih => simp [layerIndices, ih, pow_succ, Nat.mul_two]

theorem layer_dvd {ps : List ℕ} {d : ℕ} (hd : d ∈ layerIndices ps) : d ∣ ps.prod := by
  induction ps generalizing d with
  | nil => simpa [layerIndices] using hd
  | cons p ps ih =>
    simp only [layerIndices, List.mem_append, List.mem_map, List.prod_cons] at hd ⊢
    rcases hd with h | ⟨e, he, rfl⟩
    · exact (ih h).trans (dvd_mul_left _ _)
    · simpa [Nat.mul_comm p] using Nat.mul_dvd_mul_right (ih he) p

theorem valid_prod_pos {ps : List ℕ} (hv : validLayers ps) : 0 < ps.prod := by
  induction ps with
  | nil => decide
  | cons p ps ih => exact Nat.mul_pos hv.1.pos (ih hv.2.2.2)

private theorem fresh {ps : List ℕ} {p d : ℕ} (hv : validLayers (p :: ps))
    (hd : d ∈ layerIndices ps) : ¬ p ∣ 2 * d := by
  intro bad
  rcases hv.1.dvd_mul.mp bad with h2 | h
  · have := Nat.le_of_dvd (by decide : 0 < 2) h2
    have := hv.2.1
    omega
  · exact hv.2.2.1 (h.trans (layer_dvd hd))

private theorem split_eval {R : Type*} [CommRing R] (x : R) {p d : ℕ}
    (hp : p.Prime) (hdiv : ¬ p ∣ 2*d) :
    eval x (cyclotomic (2*d) R) * eval x (cyclotomic (2*(d*p)) R) =
      eval (x^p) (cyclotomic (2*d) R) := by
  have h := congrArg (eval x) (cyclotomic_expand_eq_cyclotomic_mul hp hdiv R)
  rw [expand_eval, eval_mul] at h
  simpa only [Nat.mul_assoc, mul_comm] using h.symm

theorem layer_product {ps : List ℕ} (hv : validLayers ps) (x : ℤ) :
    ((layerIndices ps).map (fun d => eval x (cyclotomic (2*d) ℤ))).prod = x^ps.prod + 1 := by
  induction ps generalizing x with
  | nil => simp [layerIndices, cyclotomic_two]
  | cons p ps ih =>
    simp only [layerIndices, List.map_append, List.map_map, List.prod_append, List.prod_cons]
    rw [← List.prod_map_mul]
    calc
      _ = ((layerIndices ps).map (fun d => eval (x^p) (cyclotomic (2*d) ℤ))).prod := by
        apply congrArg List.prod
        apply List.map_congr_left
        intro d hd
        exact split_eval x hv.1 (fresh hv hd)
      _ = _ := by rw [ih hv.2.2.2, ← pow_mul]

theorem layer_nilpotent_residue {R : Type*} [CommRing R] (x : R) (xx : x^2=0) (double : x+x=0) {ps : List ℕ} (hv : validLayers ps) {d : ℕ} (hd : d ∈ layerIndices ps) :
    eval x (cyclotomic (2*d) R) = 1+x := by
  induction ps generalizing d with
  | nil =>
    have he : d = 1 := by simpa [layerIndices] using hd
    subst d
    simp [cyclotomic_two]
    ring
  | cons p ps ih =>
    simp only [layerIndices, List.mem_append, List.mem_map] at hd
    rcases hd with h | ⟨e, he, rfl⟩
    · exact ih hv.2.2.2 h
    · have hepos := Nat.pos_of_dvd_of_pos (layer_dvd he) (valid_prod_pos hv.2.2.2)
      have expzero : x^p = 0 := by
        obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show 2 ≤ p by have := hv.2.1; omega)
        rw [hk, pow_add, xx, zero_mul]
      have h := split_eval x hv.1 (fresh hv he)
      rw [ih hv.2.2.2 he, expzero, ← coeff_zero_eq_eval_zero, cyclotomic_coeff_zero _ (by omega)] at h
      linear_combination (1+x)*h - (eval x (cyclotomic (2*(e*p)) R))*xx - (eval x (cyclotomic (2*(e*p)) R))*double

theorem layer_residue {ps : List ℕ} (hv : validLayers ps) {d : ℕ} (hd : d ∈ layerIndices ps) :
    eval (2 : ZMod 4) (cyclotomic (2*d) (ZMod 4)) = 3 := by
  induction ps generalizing d with
  | nil =>
    have he : d = 1 := by simpa [layerIndices] using hd
    subst d
    simp [cyclotomic_two]
    decide
  | cons p ps ih =>
    simp only [layerIndices, List.mem_append, List.mem_map] at hd
    rcases hd with h | ⟨e, he, rfl⟩
    · exact ih hv.2.2.2 h
    · have hepos := Nat.pos_of_dvd_of_pos (layer_dvd he) (valid_prod_pos hv.2.2.2)
      have expzero : (2 : ZMod 4)^p = 0 := by
        obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show 2 ≤ p by have := hv.2.1; omega)
        rw [hk, pow_add, show (2 : ZMod 4)^2 = 0 by decide, zero_mul]
      have h := split_eval (2 : ZMod 4) hv.1 (fresh hv he)
      rw [ih hv.2.2.2 he, expzero, ← coeff_zero_eq_eval_zero, cyclotomic_coeff_zero _ (by omega)] at h
      exact (by decide : ∀ z : ZMod 4, 3*z = 1 → z = 3) _ h

/-- Positive integer values of the cyclotomic factors. -/
noncomputable def layerValue (d : ℕ) : ℕ := (eval (2:ℤ) (cyclotomic (2*d) ℤ)).toNat

theorem layerValue_cast (d : ℕ) : (layerValue d : ℤ) = eval (2:ℤ) (cyclotomic (2*d) ℤ) :=
  Int.toNat_of_nonneg (cyclotomic_pos' _ (by decide : (1:ℤ) < 2)).le

theorem layerValue_mod_four {ps : List ℕ} (hv : validLayers ps) {d : ℕ} (hd : d ∈ layerIndices ps) :
    layerValue d % 4 = 3 := by
  have v := cyclotomic.eval_apply (2:ℤ) (2*d) (Int.castRingHom (ZMod 4))
  simp only [map_ofNat, Int.coe_castRingHom] at v
  rw [layer_residue hv hd, ← layerValue_cast d, Int.cast_natCast] at v
  have := congrArg ZMod.val v.symm
  simpa only [ZMod.val_natCast, ZMod.val_ofNat] using this

theorem layerValue_product {ps : List ℕ} (hv : validLayers ps) :
    ((layerIndices ps).map layerValue).prod = 2 ^ ps.prod + 1 := by
  have h := layer_product hv (2:ℤ)
  exact_mod_cast (show ((((layerIndices ps).map layerValue).prod : ℕ) : ℤ) = (2:ℤ)^ps.prod + 1 from by
    rw [Nat.cast_list_prod, List.map_map]
    simpa [Function.comp_def, layerValue_cast] using h)

end Erdos1052SeedBudget
