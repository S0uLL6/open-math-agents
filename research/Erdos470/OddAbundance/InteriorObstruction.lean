module

public import ReciprocalPairs
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.ModEq

@[expose] public section
namespace Erdos470PrimePairs

/-- A witness in the exact registered prime-pair geometry with a fixed center. -/
def WitnessAt (s u v : ℕ) : Prop := 0 < u ∧ u < v ∧ (s+u).Prime ∧ (s+v).Prime ∧
  u*v < s^2 ∧ s^2 < u*(v+1)

theorem pairAt_iff_witness (s : ℕ) : PairAt s ↔ ∃ u v, WitnessAt s u v := Iff.rfl

private theorem shifted_composite {s a b : ℕ} (hs : 1 < s) (ha : 0 < a) (hab : 1 < a+b)
    (hc : s ≡ 1 [MOD a+b]) : ¬(a*s+b).Prime := by
  have h := (hc.mul_left a).add_right b
  have hmod : a*s+b ≡ a+b [MOD a+b] := by simpa using h
  have hd := Nat.modEq_zero_iff_dvd.mp (hmod.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl (a+b))))
  have hl := Nat.mul_lt_mul_of_pos_left hs ha
  intro hp
  rcases (Nat.dvd_prime hp).mp hd with hone | heq <;> omega

/-- A center congruent to one modulo (B+2)! excludes both endpoint windows for
all possible witnesses, even when the choice of the shift depends on the center. -/
theorem witness_interior_on_progression {B s u v : ℕ} (hs : 1 < s) (hB : B^2+B < s)
    (hc : s ≡ 1 [MOD (B+2).factorial]) (hw : WitnessAt s u v) : B < u ∧ u+B < s := by
  obtain ⟨hu, huv, hp, hq, hlo, hhi⟩ := hw
  have hmod (a b : ℕ) (h₁ : 0 < a+b) (h₂ : a+b ≤ B+2) : s ≡ 1 [MOD a+b] :=
    hc.of_dvd (Nat.dvd_factorial h₁ h₂)
  constructor
  · by_contra! hub
    have h := shifted_composite hs (by decide : 0 < 1) (show 1 < 1+u by omega)
      (hmod 1 u (by omega) (by omega))
    exact h (by simpa using hp)
  · by_contra! hnear
    have hus : u < s := by
      by_contra! h
      have hm := Nat.mul_le_mul h (h.trans huv.le)
      nlinarith
    let d := s-u
    have hds : s=u+d := by dsimp [d]; omega
    have hdb : d ≤ B := by omega
    have hd2 := Nat.pow_le_pow_left hdb 2
    have hdsmall : d^2 < u := by omega
    have he : s^2/u = s+d := by
      apply Nat.div_eq_of_lt_le <;> rw [hds] <;> nlinarith
    have hv : s^2/u = v := Nat.div_eq_of_lt_le (by nlinarith) (by nlinarith)
    have h := shifted_composite hs (by decide : 0 < 2) (show 1 < 2+d by omega)
      (hmod 2 d (by omega) (by omega))
    exact h (by convert hq using 1; omega)

/-- For arbitrarily large odd registered inputs every witness lies strictly
more than B away from both endpoints of its permitted lower-shift interval. -/
theorem arbitrarily_deep_witnesses (B T : ℕ) : ∃ t : ℕ, Odd t ∧ 1 < t ∧ T ≤ t ∧
    ∀ u v, WitnessAt (2*t^2-1) u v → B < u ∧ u+B < 2*t^2-1 := by
  let M := (B+2).factorial
  let K := T+B+2
  let t := M*(2*K)+1
  have hm : 0 < M := Nat.factorial_pos _
  have hk : 2 ≤ K := by dsimp [K]; omega
  have hkt : 2*K ≤ t := by
    have hh := Nat.le_mul_of_pos_left (2*K) hm
    dsimp [t]; omega
  have hTb : T ≤ t ∧ B+2 ≤ t := by dsimp [K] at hkt; omega
  have ht : 1 < t := by omega
  have htsq : 1 < 2*t^2 := by nlinarith
  have hadd : 2*t^2-1+1=2*t^2 := Nat.sub_add_cancel (by omega)
  have hbsq := Nat.pow_le_pow_left hTb.2 2
  have hcenter : 2*t^2-1 ≡ 1 [MOD (B+2).factorial] := by
    have htm : t ≡ 1 [MOD M] := Nat.ModEq.modulus_mul_add
    have h2 : 2*t^2 ≡ 2 [MOD M] := by simpa using (htm.pow 2).mul_left 2
    apply Nat.ModEq.add_right_cancel' 1
    rwa [hadd]
  refine ⟨t,⟨M*K, by dsimp [t]; ring⟩,ht,hTb.1,?_⟩
  intro u v h
  apply witness_interior_on_progression (by nlinarith) (by nlinarith) hcenter h

end Erdos470PrimePairs
