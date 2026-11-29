module

public import AllUpperBands
public import Mathlib.FieldTheory.Finite.Basic

public section

namespace Erdos396.LocalCarries

open Finset Polynomial

/-- In the cyclotomic power construction the whole primary part lives in a
single evaluated factor. Its index is the multiplicative order of y modulo
p and divides both the exponent and p−1. -/
theorem primary_order_factor {p y r : ℕ} (hp : p.Prime) (hy : 2≤y) (hr : 0<r)
    (hpr : ¬p∣r) (hit : p∣y^r-1) :
    ∃ i : ℕ, 0 < i ∧ i ∣ r ∧ i ∣ p - 1 ∧ i = orderOf (y : ZMod p) ∧
      p^((y^r-1).factorization p) ∣ ((cyclotomic i ℤ).eval (y : ℤ)).natAbs := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨i,hi,whole⟩ := OMA.PrimorialScreen.Cyclotomic.primary_cyclotomic hp hr hpr hy hit
  have hir := Nat.dvd_of_mem_divisors hi
  have hip := Nat.pos_of_mem_divisors hi
  have hpow : 1<y^r := Nat.one_lt_pow hr.ne' (by omega)
  have he := (hp.dvd_iff_one_le_factorization (by omega : y^r-1≠0)).mp hit
  have hd : p∣((cyclotomic i ℤ).eval (y : ℤ)).natAbs :=
    (dvd_pow_self p (by omega : (y^r-1).factorization p≠0)).trans whole
  let : NeZero (i : ZMod p) := NeZero.of_not_dvd (ZMod p) (fun h => hpr (h.trans hir))
  have ziv : (p : ℤ) ∣ (cyclotomic i ℤ).eval (y : ℤ) :=
    Int.dvd_natAbs.1 (Int.natCast_dvd_natCast.2 hd)
  have hz : (cyclotomic i (ZMod p)).IsRoot (y : ZMod p) := by
    rw [IsRoot.def, ←map_cyclotomic_int i (ZMod p), ←Int.cast_natCast,
      eval_intCast_map, Int.coe_castRingHom, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact ziv
  have hroot := isRoot_cyclotomic_iff.mp hz
  have hyn : (y : ZMod p) ≠ 0 := by
    intro bad
    have h := hroot.pow_eq_one
    rw [bad,zero_pow hip.ne'] at h
    exact zero_ne_one h
  exact ⟨i,hip,hir,hroot.eq_orderOf ▸ ZMod.orderOf_dvd_card_sub_one hyn,hroot.eq_orderOf,whole⟩

private theorem cyclotomic_abs_bound {y : ℕ} (hy : 2≤y) (i : ℕ) :
    ((cyclotomic i ℤ).eval (y : ℤ)).natAbs ≤ (y+1)^i.totient := by
  have yr : 1<(y:ℝ) := by exact_mod_cast (show 1<y by omega)
  have yz : 1<(y:ℤ) := by exact_mod_cast (show 1<y by omega)
  have positive := cyclotomic_pos' i yz
  rw [←@Nat.cast_le ℝ,Nat.cast_natAbs,abs_of_pos positive]
  have lift := cyclotomic.eval_apply (y:ℤ) i (algebraMap ℤ ℝ)
  have bound := cyclotomic_eval_le_add_one_pow_totient yr i
  simp only [algebraMap_int_eq,eq_intCast] at lift
  push_cast at lift ⊢
  simpa [←lift] using bound

/-- The factor at index i has an exponent bound depending on the actual
order, and at index one the whole primary part already divides y−1. -/
theorem order_sensitive_primary_bound {p y r : ℕ} (hp : p.Prime) (hy : 2≤y) (hr : 0<r)
    (hpr : ¬p∣r) (hit : p∣y^r-1) :
    ∃ i : ℕ, i ∣ r ∧ i ∣ p - 1 ∧ i = orderOf (y : ZMod p) ∧
      (p^((y^r-1).factorization p))^r ≤ (y^r)^(2*i.totient) ∧
      (i=1 → p^((y^r-1).factorization p) ∣ y-1) := by
  obtain ⟨i,_,hir,hip,he,whole⟩ := primary_order_factor hp hy hr hpr hit
  have yz : 1<(y:ℤ) := by exact_mod_cast (show 1<y by omega)
  have pos := cyclotomic_pos' i yz
  have hsmall := (Nat.le_of_dvd (Int.natAbs_pos.mpr pos.ne') whole).trans (cyclotomic_abs_bound hy i)
  refine ⟨i,hir,hip,he,?_,?_⟩
  · have y2 : y+1 ≤ y^2 := by nlinarith
    have bound := Nat.pow_le_pow_left (hsmall.trans (Nat.pow_le_pow_left y2 _)) r
    convert bound using 1 <;> ring
  · intro hi
    rw [hi,cyclotomic_one,eval_sub,eval_X,eval_one] at whole
    have hn : 1≤y := by omega
    rw [←Int.natCast_one, ←Int.natCast_sub hn, Int.natAbs_natCast] at whole
    exact whole

end Erdos396.LocalCarries
