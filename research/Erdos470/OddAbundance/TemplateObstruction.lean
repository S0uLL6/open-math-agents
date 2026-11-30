module

public import InteriorObstruction
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.BigOperators.Associated

@[expose] public section
open Finset
namespace Erdos470PrimePairs

private theorem no_finite_shift_templates_of_period {ι : Type*} (I : Finset ι)
    (u : ι → ℕ → ℕ) (c : ι → ℕ)
    (w T : ℕ) (hw : 1 < w) (ho : Odd w)
    (hc : ∀ i ∈ I, 0 < c i)
    (hcong : ∀ i ∈ I, ∀ t ≥ w,
      t ≡ w [MOD c i * (2*w^2-1+u i w)] → u i t ≡ u i w [MOD 2*w^2-1+u i w]) :
    ∃ t, Odd t ∧ w < t ∧ T ≤ t ∧ ∀ i ∈ I, ¬(2*t^2-1+u i t).Prime := by
  let m (i : ι) := 2*w^2-1+u i w
  let M := ∏ i ∈ I, c i * m i
  let t := M*(2*(T+1))+w
  have hw2 := Nat.pow_le_pow_left (show 2 ≤ w by omega) 2
  have hmi (i : ι) : 1 < m i := by dsimp [m]; omega
  have hM : 0 < M := Finset.prod_pos fun i hi => Nat.mul_pos (hc i hi) (hmi i).le
  have hmt : M < t := by
    have h := Nat.mul_le_mul_left M (show 1 ≤ 2*(T+1) by omega)
    dsimp [t]; omega
  have htT : T ≤ t := by
    have h := Nat.le_mul_of_pos_left (2*(T+1)) hM
    dsimp [t]; omega
  have hwt : w < t := by
    have hm := Nat.mul_pos hM (show 0 < 2*(T+1) by omega)
    dsimp [t]; omega
  have htodd : Odd t := by
    obtain ⟨b,hb⟩ := ho
    exact ⟨M*(T+1)+b,by dsimp [t]; rw [hb]; ring⟩
  have htmod : t ≡ w [MOD M] := Nat.ModEq.modulus_mul_add
  have ht1 := Nat.mul_le_mul_left t (show 2 ≤ t by omega)
  have hs : 2*t^2-1 ≡ 2*w^2-1 [MOD M] := Nat.ModEq.sub_right (by nlinarith) (by omega)
    ((htmod.pow 2).mul_left 2)
  refine ⟨t,htodd,hwt,htT,?_⟩
  intro i hi hp
  have hcM : c i * m i ∣ M := Finset.dvd_prod_of_mem _ hi
  have hdM : m i ∣ M := (dvd_mul_left (m i) (c i)).trans hcM
  have hml := Nat.le_of_dvd hM hdM
  have hm := (hs.of_dvd hdM).add (hcong i hi t hwt.le (htmod.of_dvd hcM))
  have hd : m i ∣ 2*t^2-1+u i t := Nat.modEq_zero_iff_dvd.mp
    (hm.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl (m i))))
  have hsmall : m i < 2*t^2-1+u i t := by
    have htsub := Nat.sub_add_cancel (show 1 ≤ 2*t^2 by nlinarith)
    nlinarith [Nat.zero_le (u i t)]
  have hlarge := hmi i
  rcases (Nat.dvd_prime hp).mp hd with h | h <;> omega

/-- Any finite collection of proposed lower shifts preserving the residue of
one anchor input fails together at arbitrarily large odd registered inputs. -/
theorem no_finite_shift_templates {ι : Type*} (I : Finset ι) (u : ι → ℕ → ℕ)
    (w T : ℕ) (hw : 1 < w) (ho : Odd w)
    (hcong : ∀ i ∈ I, ∀ t ≥ w,
      t ≡ w [MOD 2*w^2-1+u i w] → u i t ≡ u i w [MOD 2*w^2-1+u i w]) :
    ∃ t, Odd t ∧ w < t ∧ T ≤ t ∧ ∀ i ∈ I, ¬(2*t^2-1+u i t).Prime := by
  apply no_finite_shift_templates_of_period I u (fun _ => 1) w T hw ho (by simp)
  simpa only [one_mul] using hcong

/-- Evaluation of a polynomial with its coefficients presented as a finite list. -/
def shiftPolynomial (C : List ℕ) (t : ℕ) : ℕ := C.foldr (fun c z => c+t*z) 0

private theorem polynomial_cong (C : List ℕ) {t w m : ℕ} (h : t ≡ w [MOD m]) :
    shiftPolynomial C t ≡ shiftPolynomial C w [MOD m] := by
  induction C with
  | nil => rfl
  | cons c C ih => exact (h.mul ih).add_left c

/-- In particular, finitely many integer-polynomial lower offsets, written as
nonnegative differences of two natural-coefficient polynomials on a common
half-line, cannot supply a witness at every large odd input. -/
theorem no_finite_polynomial_shifts {ι : Type*} (I : Finset ι) (A B : ι → List ℕ)
    (w T : ℕ) (hw : 1 < w) (ho : Odd w)
    (hn : ∀ i ∈ I, ∀ n ≥ w, shiftPolynomial (B i) n ≤ shiftPolynomial (A i) n) :
    ∃ t, Odd t ∧ w < t ∧ T ≤ t ∧ ∀ i ∈ I,
      ¬(2*t^2-1+(shiftPolynomial (A i) t-shiftPolynomial (B i) t)).Prime := by
  apply no_finite_shift_templates I _ w T hw ho
  intro i hi t ht h
  exact Nat.ModEq.sub (hn i hi t ht) (hn i hi w le_rfl) (polynomial_cong _ h) (polynomial_cong _ h)

/-- Finitely many rounded rational-polynomial offsets with fixed denominators
also fail together at arbitrarily large odd centers. -/
theorem no_finite_rounded_shifts {ι : Type*} (I : Finset ι) (A B : ι → List ℕ)
    (c k d : ι → ℕ) (w T : ℕ) (hw : 1 < w) (ho : Odd w)
    (hc : ∀ i ∈ I, 0 < c i)
    (hn : ∀ i ∈ I, ∀ n ≥ w, shiftPolynomial (B i) n ≤ shiftPolynomial (A i) n)
    (hd : ∀ i ∈ I, ∀ n ≥ w,
      d i ≤ (shiftPolynomial (A i) n - shiftPolynomial (B i) n) / c i) :
    ∃ t, Odd t ∧ w < t ∧ T ≤ t ∧ ∀ i ∈ I,
      ¬(2*t^2-1+k i*((shiftPolynomial (A i) t-shiftPolynomial (B i) t)/c i-d i)).Prime := by
  apply no_finite_shift_templates_of_period I _ c w T hw ho hc
  intro i hi t ht h
  have hsub := Nat.ModEq.sub (hn i hi t ht) (hn i hi w le_rfl)
    (polynomial_cong (A i) h) (polynomial_cong (B i) h)
  have hdiv := congrArg (· / c i) hsub
  simp only [Nat.mod_mul_right_div_self] at hdiv
  exact (Nat.ModEq.sub_right (hd i hi t ht) (hd i hi w le_rfl) hdiv).mul_left (k i)

/-- In particular, a finite menu of slopes and fixed offsets in the tangent
windows cannot handle all registered centers. -/
theorem no_finite_tangent_choices {ι : Type*} (I : Finset ι) (k j : ι → ℕ)
    (w T : ℕ) (hw : 1 < w) (ho : Odd w)
    (hk : ∀ i ∈ I, 0 < k i)
    (hj : ∀ i ∈ I, j i ≤ (2*w^2-1)/(2*k i)) :
    ∃ t, Odd t ∧ w < t ∧ T ≤ t ∧ ∀ i ∈ I,
      ¬(2*t^2-1+2*((2*t^2-1)/(2*k i)-j i)).Prime := by
  have hpoly (n : ℕ) : shiftPolynomial [0,0,2] n = 2*n^2 := by
    simp [shiftPolynomial]
    ring
  have hconst (n : ℕ) : shiftPolynomial [1] n = 1 := by simp [shiftPolynomial]
  have h := no_finite_rounded_shifts I (fun _ => [0,0,2]) (fun _ => [1])
    (fun i => 2*k i) (fun _ => 2) j w T hw ho
    (fun i hi => Nat.mul_pos (by decide) (hk i hi))
    (fun i hi n hn => by rw [hpoly, hconst]; nlinarith)
    (fun i hi n hn => by
      rw [hpoly, hconst]
      exact (hj i hi).trans (Nat.div_le_div_right
        (Nat.sub_le_sub_right (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hn 2)) 1)))
  simpa only [hpoly, hconst] using h

#print axioms no_finite_rounded_shifts
#print axioms no_finite_tangent_choices

end Erdos470PrimePairs
