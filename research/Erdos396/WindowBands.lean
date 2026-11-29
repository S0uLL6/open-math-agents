module

public import SmoothBands
public import Mathlib.Algebra.BigOperators.Associated

public section

namespace Erdos396.LocalCarries

open Finset

/-- A prime larger than the window length visits at most one site. Its
presence in the product can be tested by the residue of the right endpoint. -/
theorem prime_visits_window {a L p : ℕ} (hp : p.Prime) (hL : L < p) :
    (p ∣ ∏ j ∈ range L, (a+j+1)) ↔ (a+L) % p < L := by
  constructor
  · intro h
    obtain ⟨j,hj,hd⟩ := (hp.prime.dvd_finsetProd_iff _).mp h
    have hjL := mem_range.mp hj
    let d := L - (j+1)
    have hde : a+L = (a+j+1)+d := by dsimp [d]; omega
    have hdL : d < L := by dsimp [d]; omega
    rw [hde, Nat.add_mod, Nat.mod_eq_zero_of_dvd hd, Nat.zero_add,
      Nat.mod_eq_of_lt (hdL.trans hL), Nat.mod_eq_of_lt (hdL.trans hL)]
    exact hdL
  · intro hr
    let r := (a+L)%p
    have hde := Nat.mod_add_div (a+L) p
    have hsite : a + (L-r-1) + 1 = p*((a+L)/p) := by dsimp [r]; omega
    apply (hp.prime.dvd_finsetProd_iff _).mpr
    exact ⟨L-r-1, mem_range.mpr (by dsimp [r]; omega), hsite ▸ dvd_mul_right p _⟩

/-- This condition contains only the right endpoint and the length. It
simultaneously tests every upper-band prime, including all primes above
the square-root cutoff. -/
@[expose] def UpperBand (n L : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → 2*L < p → 2*n < p^3 → n%p < L → (2*n/p^2)%2 = 1

/-- Exact joint test for the upper band. Even quotients detect the obstruction
at the uniquely hit site. Odd quotients also rule out an unaccounted square
of the same prime in that site. -/
theorem upper_band_iff_sites (a L : ℕ) :
    UpperBand (a+L) L ↔
      ∀ j < L, ∀ p : ℕ, p.Prime → 2*L < p → 2*(a+L) < p^3 →
        (a+j+1).factorization p ≤ (a+j+1).centralBinom.factorization p := by
  constructor
  · intro h j hj p hp hLp hband
    let m := a+j+1
    let n := a+L
    have hm : 0 < m := by dsimp [m]; omega
    have hmn : m ≤ n := by dsimp [n,m]; omega
    have hd : 2*(n-m) < p := by dsimp [n,m]; omega
    change m.factorization p ≤ m.centralBinom.factorization p
    by_cases hpm : p ∣ m
    · have hprod : p ∣ ∏ i ∈ range L, (a+i+1) :=
        hpm.trans (dvd_prod_of_mem (fun i => a+i+1) (mem_range.mpr hj))
      have hl := h p hp hLp hband ((prime_visits_window hp (by omega)).mp hprod)
      have hv := top_band_at_right_endpoint hp hpm hmn hd hband
      change (2*n/p^2)%2 = 1 at hl
      rw [hv,hl]
      by_contra! hh
      obtain ⟨k, hk⟩ := (hp.pow_dvd_iff_le_factorization hm.ne').mpr hh
      have hq := short_shift_square_quotient (x:=2*m) (hpm.trans (dvd_mul_left m 2)) hd
      rw [show 2*m+2*(n-m) = 2*n by omega] at hq
      rw [hq, hk, show 2*(p^2*k) = p^2*(2*k) by ring,
        Nat.mul_div_cancel_left _ (pow_pos hp.pos 2)] at hl
      omega
    · simp [Nat.factorization_eq_zero_of_not_dvd hpm]
  · intro h p hp hLp hband hrem
    have hprod := (prime_visits_window (a:=a) (L:=L) hp (by omega)).mpr hrem
    obtain ⟨j,hj,hpm⟩ := (hp.prime.dvd_finsetProd_iff _).mp hprod
    have hjL := mem_range.mp hj
    have hv := top_band_at_right_endpoint hp hpm (by omega : a+j+1 ≤ a+L)
      (by omega) hband
    have hn := h j hjL p hp hLp hband
    have hp1 := (hp.dvd_iff_one_le_factorization (by omega : a+j+1 ≠ 0)).mp hpm
    have hm2 := Nat.mod_lt (2*(a+L)/p^2) (by decide : 0<2)
    omega

/-- A length-L window of ordinary divisibility is exactly the lower-band
valuation test together with the single upper-band test on n=a+L. -/
theorem window_iff_lower_and_upper (a L : ℕ) :
    (∀ j < L, a+j+1 ∣ (a+j+1).centralBinom) ↔
      (∀ j < L, ∀ p : ℕ, p.Prime → p ≤ 2*L ∨ p^3 ≤ 2*(a+L) →
        (a+j+1).factorization p ≤ (a+j+1).centralBinom.factorization p) ∧
      UpperBand (a+L) L := by
  constructor
  · intro h
    have hm (j : ℕ) (hj : j<L) := (Nat.factorization_le_iff_dvd
      (by omega : a+j+1 ≠ 0) (Nat.centralBinom_ne_zero _)).mpr (h j hj)
    exact ⟨fun j hj p _ _ => hm j hj p, (upper_band_iff_sites ..).mpr
      (fun j hj p _ _ _ => hm j hj p)⟩
  · rintro ⟨hlow,htop⟩ j hj
    apply (Nat.factorization_le_iff_dvd (by omega : a+j+1≠0) (Nat.centralBinom_ne_zero _)).mp
    intro p
    by_cases hp : p.Prime
    · by_cases h : p ≤ 2*L ∨ p^3 ≤ 2*(a+L)
      · exact hlow j hj p hp h
      · exact (upper_band_iff_sites ..).mp htop j hj p hp (by omega) (by omega)
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

/-- Exact reduction of the leased assertion to a lower-prime test on the sites
and a quotient-and-residue test at a single endpoint for all larger primes. -/
theorem weighted_iff_endpoint_tests : WeightedWindows ↔ ∀ L : ℕ, ∃ a : ℕ,
    (∀ j < L, ∀ p : ℕ, p.Prime → p ≤ 2*L ∨ p^3 ≤ 2*(a+L) →
      (a+j+1).factorization p ≤ (a+j+1).centralBinom.factorization p) ∧
    UpperBand (a+L) L := by
  rw [weighted_iff_ordinary]
  constructor
  · intro h L
    obtain ⟨a,ha⟩ := h L
    exact ⟨a, (window_iff_lower_and_upper a L).mp ha⟩
  · intro h L
    obtain ⟨a,ha⟩ := h L
    exact ⟨a, (window_iff_lower_and_upper a L).mpr ha⟩

/-- The registered assertion forces arbitrarily far-out windows smooth in
*all* prime-power divisors, as well as the common upper-band restriction. -/
theorem weighted_forces_smooth_windows (h : WeightedWindows) (L A : ℕ) :
    ∃ a ≥ A, UpperBand (a+L) L ∧ ∀ j < L, ∀ p e : ℕ, p.Prime →
      p^e ∣ a+j+1 → (p^e)^2 ≤ 2*(a+j+1) := by
  obtain ⟨a,ha,_,hwin⟩ := aligned_ordinary_of_weighted h 0 L 0 A 1 (by decide)
  have hgood (j : ℕ) (hj : j<L) := (hwin j hj).1
  exact ⟨a,ha,((window_iff_lower_and_upper a L).mp hgood).2,
    fun j hj p e hp hd => prime_power_smooth_at_site hp (by omega) hd (hgood j hj)⟩

/-- Every modulus through the length has a multiple in the window. -/
theorem window_meets_small_modulus (a : ℕ) {L d : ℕ} (hd : 0 < d) (hdL : d ≤ L) :
    ∃ j < L, d ∣ a+j+1 := by
  let r := (a+L)%d
  have hr := Nat.mod_lt (a+L) hd
  have he := Nat.mod_add_div (a+L) d
  have hs : a+(L-r-1)+1 = d*((a+L)/d) := by dsimp [r]; omega
  exact ⟨L-r-1, by dsimp [r]; omega, hs ▸ dvd_mul_right d _⟩

/-- A successful length-L window must lie beyond the quadratic thresholds
of every prime power at most L, regardless of its congruence alignment. -/
theorem unavoidable_prime_power_bound {a L p e : ℕ}
    (h : ∀ j<L, a+j+1 ∣ (a+j+1).centralBinom) (hp : p.Prime) (hd : p^e ≤ L) :
    (p^e)^2 ≤ 2*(a+L) ∧ (Odd p → p^e*(p^e+1) ≤ 2*(a+L)) := by
  obtain ⟨j,hj,hdj⟩ := window_meets_small_modulus a (pow_pos hp.pos e) hd
  have hm : 0 < a+j+1 := by omega
  have hu : 2*(a+j+1) ≤ 2*(a+L) := by omega
  exact ⟨(prime_power_smooth_at_site hp hm hdj (h j hj)).trans hu,
    fun ho => (sharp_odd_prime_power_bound hp ho hm hdj (h j hj)).trans hu⟩

/-- In particular, every nonempty ordinary window ending at n satisfies
L²<8n. For dyadic lengths the general prime-power bound gives L²≤2n. -/
theorem window_length_sq_lt_eight_end {a L : ℕ} (hL : 0 < L)
    (h : ∀ j<L, a+j+1 ∣ (a+j+1).centralBinom) : L^2 < 8*(a+L) := by
  let d := 2^(Nat.log 2 L)
  have hd : d ≤ L := Nat.pow_log_le_self _ hL.ne'
  have hup := Nat.lt_pow_succ_log_self (by decide : 1<2) L
  rw [pow_succ] at hup
  change L < d*2 at hup
  have hsq : d^2 ≤ 2*(a+L) :=
    (unavoidable_prime_power_bound h Nat.prime_two hd).1
  have hp := Nat.pow_lt_pow_left hup (by decide : 2 ≠ 0)
  nlinarith

end Erdos396.LocalCarries
