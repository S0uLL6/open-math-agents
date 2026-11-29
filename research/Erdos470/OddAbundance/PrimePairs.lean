module

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
namespace Erdos470PrimePairs

/-- The two primes requested by the registered reduction, with its center fixed. -/
def PairAt (s : ℕ) : Prop :=
  ∃ u v : ℕ, 0 < u ∧ u < v ∧ (s + u).Prime ∧ (s + v).Prime ∧
    u * v < s ^ 2 ∧ s ^ 2 < u * (v + 1)

theorem quotient_iff {s : ℕ} (hs : Odd s) (_hs2 : 2 ≤ s) :
    PairAt s ↔ ∃ u : ℕ, 0 < u ∧ u < s ∧
      (s + u).Prime ∧ (s + s ^ 2 / u).Prime := by
  constructor
  · rintro ⟨u, v, hu, huv, hp, hq, hlo, hhi⟩
    have hus : u < s := by
      by_contra! hsu
      have h := Nat.mul_le_mul hsu (hsu.trans huv.le)
      nlinarith
    have he : s ^ 2 / u = v := Nat.div_eq_of_lt_le
      (by simpa [Nat.mul_comm] using hlo.le) (by simpa [Nat.mul_comm] using hhi)
    exact ⟨u, hu, hus, hp, he ▸ hq⟩
  · rintro ⟨u, hu, hus, hp, hq⟩
    have hpo := hp.odd_of_ne_two (by omega)
    have h2u : 2 ∣ u := by
      rcases hs with ⟨b, hb⟩
      rcases hpo with ⟨c, hc⟩
      exact ⟨c-b, by omega⟩
    have hnd : ¬ u ∣ s^2 := fun hd => (hs.pow (n := 2)).not_two_dvd_nat (h2u.trans hd)
    have hlo : u * (s ^ 2 / u) < s ^ 2 := by
      refine lt_of_le_of_ne (Nat.mul_div_le ..) ?_
      exact fun he => hnd ⟨_,he.symm⟩
    have huv : u < s ^ 2 / u := by
      apply (Nat.le_div_iff_mul_le hu).mpr
      have hh := Nat.mul_le_mul (show u+1 ≤ s by omega) hus.le
      simpa [pow_two] using hh
    exact ⟨u, s ^ 2 / u, hu, huv, hp, hq, hlo, Nat.lt_mul_div_succ _ hu⟩

/-- An exact decomposition into narrow bands of prime pairs. The smaller prime is
2s-d, the larger one is 2s+d+h. The two inequalities prescribe the band h. -/
theorem bands_iff (s : ℕ) :
    PairAt s ↔ ∃ u d h : ℕ, 0 < u ∧ 0 < d ∧ s = u + d ∧
      (s + u).Prime ∧ (s + u + 2*d + h).Prime ∧
      u*h < d^2 ∧ d^2 < u*(h+1) := by
  constructor
  · rintro ⟨u, v, hu, huv, hp, hq, hlo, hhi⟩
    have hus : u < s := by
      by_contra! hsu
      have h := Nat.mul_le_mul hsu (hsu.trans huv.le)
      nlinarith
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hus.le
    have hv : u + 2*d ≤ v := by
      by_contra! h
      have hm := Nat.mul_le_mul_left u (show v+1 ≤ u+2*d by omega)
      nlinarith
    obtain ⟨h, rfl⟩ := Nat.exists_eq_add_of_le hv
    refine ⟨u, d, h, hu, by omega, rfl, hp, ?_, ?_, ?_⟩
    · convert hq using 1; omega
    · nlinarith
    · nlinarith
  · rintro ⟨u, d, h, hu, hd, rfl, hp, hq, hlo, hhi⟩
    refine ⟨u, u+2*d+h, hu, by omega, hp, ?_, ?_, ?_⟩
    · convert hq using 1; omega
    · nlinarith
    · nlinarith

/-- A close Goldbach representation of 4s suffices. -/
theorem of_symmetric_pair {s d : ℕ} (hd : 0 < d) (hgap : d^2+d < s)
    (hp : (2*s-d).Prime) (hq : (2*s+d).Prime) : PairAt s := by
  have hds : d < s := by omega
  apply (bands_iff s).mpr
  refine ⟨s-d, d, 0, by omega, hd, by omega, ?_, ?_, ?_, ?_⟩
  · convert hp using 1; omega
  · convert hq using 1; omega
  · simpa using (pow_pos hd 2)
  · simpa using (show d ^ 2 < s - d by omega)

end Erdos470PrimePairs
