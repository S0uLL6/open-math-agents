module

public import SquareSieve
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Tactic.Ring

public section

namespace Erdos396.LocalCarries

open Finset

/-- Sum over the odd moduli at spacing two. -/
theorem odd_quotient_step (N b : ℕ) (hb : 0 < b) :
    2 * (N / (b + 1) ^ 2) + N / (b + 2) ≤ N / b := by
  let w := N / (b + 1)^2
  let k := N / (b + 2)
  have h0 : w * (b + 1)^2 ≤ N := Nat.div_mul_le_self _ _
  have hsq : b * (b + 2) ≤ (b + 1)^2 := by nlinarith
  have hkw : w * b ≤ k := by
    apply (Nat.le_div_iff_mul_le (by omega : 0 < b + 2)).mpr
    rw [Nat.mul_assoc]
    exact (Nat.mul_le_mul_left w hsq).trans h0
  apply (Nat.le_div_iff_mul_le hb).mpr
  change (2 * w + k) * b ≤ N
  calc
    _ = 2 * (w * b) + k * b := by ring
    _ ≤ 2 * k + k * b := Nat.add_le_add_right (Nat.mul_le_mul_left _ hkw) _
    _ = k * (b + 2) := by ring
    _ ≤ N := Nat.div_mul_le_self _ _

theorem odd_quotient_tail (N b H : ℕ) (hb : 0 < b) :
    2 * (∑ i ∈ range H, N / (b + 2*i + 1)^2) + N / (b + 2*H) ≤ N / b := by
  induction H with
  | zero => simp
  | succ H ih =>
    rw [sum_range_succ, Nat.mul_add,
      show b + 2 * (H + 1) = (b + 2 * H) + 2 by omega, Nat.add_assoc]
    exact (Nat.add_le_add_left (odd_quotient_step N (b + 2 * H) (by omega)) _).trans ih

/-- Credit back the missing term for the explicit composite 3(b+1), which
occurs at index b+1 among b+1,b+3,... . -/
private theorem odd_site_gap {M s b H N : ℕ} (hs : 0 < s) (hsM : s ≤ M) (hsb : s ≤ b)
    (hb : 0 < b) (hH : b + 1 < H) :
    (∑ i ∈ range H, (primeSquareHits M s (b + 2*i + 1) N).card) + N / (3*(b+1))^2 ≤
      (∑ i ∈ range H, N / (b + 2*i + 1)^2) + H := by
  have per (i : ℕ) :
      (primeSquareHits M s (b + 2*i + 1) N).card + (if i = b + 1 then N / (3*(b+1))^2 else 0)
        ≤ N / (b + 2*i + 1)^2 + 1 := by
    split
    · rename_i he
      subst i
      rw [show b + 2 * (b + 1) + 1 = 3 * (b + 1) by omega]
      have hx : ¬(3 * (b + 1)).Prime := Nat.not_prime_mul (by decide) (by omega)
      simp [primeSquareHits_of_not_prime hx]
    · simpa using primeSquareHits_card (N := N) hs hsM (show s < b + 2*i + 1 by omega)
  have hh := sum_le_sum (fun i (_ : i ∈ range H) => per i)
  simpa [sum_add_distrib, hH] using hh

/-- The square-root error is eventually smaller than the credit from the
one permanently absent composite modulus. -/
private theorem root_error (M b : ℕ) : ∃ N₀ : ℕ, ∀ N ≥ N₀,
    (N*M).sqrt + (b+2) + 1 ≤ N / (3*(b+1))^2 := by
  let C := (3*(b+1))^2
  have hC : 0 < C := pow_pos (Nat.mul_pos (by decide) (by omega)) _
  refine ⟨max (M*(2*C)^2) (2*C*(b+3)), ?_⟩
  intro N hN
  have hfirst := (Nat.le_max_left _ _).trans hN
  have hsecond := (Nat.le_max_right _ _).trans hN
  have hroot : (N * M).sqrt * (2*C) ≤ N := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    calc
      _ = (N*M).sqrt^2 * (2*C)^2 := by rw [Nat.mul_pow]
      _ ≤ (N*M) * (2*C)^2 := Nat.mul_le_mul_right _ (Nat.sqrt_le' _)
      _ = N * (M*(2*C)^2) := Nat.mul_assoc ..
      _ ≤ N^2 := by simpa [pow_two] using Nat.mul_le_mul_left N hfirst
  apply (Nat.le_div_iff_mul_le hC).mpr
  have hsum := Nat.add_le_add hroot hsecond
  have hh : (N*M).sqrt * (2*C) + 2*C*(b+3) = 2 * (((N*M).sqrt + (b+2) + 1) * C) := by ring
  rw [hh] at hsum
  omega

/-- Times with a repeated prime above the length of the prescribed block. -/
noncomputable def repeatedTimes (M L N : ℕ) : Finset ℕ := by
  classical
  exact (Icc 1 N).filter (fun t => ∃ s, 0 < s ∧ s ≤ L ∧
    ∃ p, p.Prime ∧ L < p ∧ p ^ 2 ∣ t * M - s)

theorem mem_repeatedTimes {M L N t : ℕ} :
    t ∈ repeatedTimes M L N ↔ t ∈ Icc 1 N ∧ ∃ s, 0 < s ∧ s ≤ L ∧
      ∃ p, p.Prime ∧ L < p ∧ p^2 ∣ t*M-s := by
  classical
  exact mem_filter

/-- For every fixed multiplier M>L≥2, strictly fewer than half of all times up
to N see a repeated prime above L at any of the L offsets, for every
sufficiently large N. The cutoff here is the length itself. -/
theorem repeated_density_lt_half {M L : ℕ} (hL : 2 ≤ L) (hLM : L < M) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, 2 * (repeatedTimes M L N).card < N := by
  classical
  let b := 2 * ((L + 1) / 2)
  have hLb : L ≤ b := by dsimp [b]; omega
  have hb : 0 < b := by omega
  obtain ⟨N₀, hN₀⟩ := root_error M b
  refine ⟨N₀, ?_⟩
  intro N hN
  let H := (N*M).sqrt + (b+2)
  let S : ℕ → Finset ℕ := fun j =>
    (range H).biUnion (fun i => primeSquareHits M (j+1) (b + 2*i + 1) N)
  have hcredit : H + 1 ≤ N / (3*(b+1))^2 := hN₀ N hN
  have hI : b + 1 < H := by dsimp [H]; omega
  have hsub : repeatedTimes M L N ⊆ (range L).biUnion S := by
    intro t ht
    obtain ⟨ht, s, hs, hsL, p, hp, hpL, hpd⟩ := mem_filter.mp ht
    obtain ⟨htpos, htN⟩ := mem_Icc.mp ht
    have hpodd := hp.eq_two_or_odd.resolve_left (by omega)
    have hbp : b < p := by dsimp [b] at *; omega
    have hsprod : s < t*M := (hsL.trans_lt hLM).trans_le (Nat.le_mul_of_pos_left M htpos)
    have hp2 : p * p ≤ N * M := by
      rw [← pow_two]
      exact (Nat.le_of_dvd (by omega : 0 < t*M-s) hpd).trans
        ((Nat.sub_le _ _).trans (Nat.mul_le_mul_right M htN))
    have hroot : p ≤ (N * M).sqrt := Nat.le_sqrt.mpr hp2
    apply mem_biUnion.mpr
    refine ⟨s-1, mem_range.mpr (by omega), mem_biUnion.mpr ?_⟩
    refine ⟨(p - b - 1)/2, mem_range.mpr (by dsimp [H]; omega), ?_⟩
    rw [show b + 2*((p-b-1)/2) + 1 = p by dsimp [b] at *; omega,
      show s-1+1=s by omega]
    exact mem_primeSquareHits.mpr ⟨ht,hp,hpd⟩
  have hsite (j : ℕ) (hj : j ∈ range L) : 2 * (S j).card + 1 ≤ N / b := by
    have hjL := mem_range.mp hj
    have hgap := odd_site_gap (M := M) (s := j+1) (b := b) (H := H) (N := N)
      (by omega) (by omega) (by omega) hb hI
    have htail := odd_quotient_tail N b H hb
    have hcard : (S j).card ≤ ∑ i ∈ range H, (primeSquareHits M (j+1) (b + 2*i + 1) N).card :=
      card_biUnion_le
    have tail : 2 * (∑ i ∈ range H, N / (b + 2*i + 1)^2) ≤ N/b :=
      (Nat.le_add_right _ _).trans htail
    omega
  have hsums := sum_le_sum (fun j (hj : j ∈ range L) => hsite j hj)
  simp only [sum_add_distrib, sum_const, card_range, smul_eq_mul, Nat.mul_one, ← mul_sum] at hsums
  have hcount := (card_le_card hsub).trans (card_biUnion_le (s := range L) (t := S))
  have hmain : L * (N / b) ≤ N := (Nat.mul_le_mul_right _ hLb).trans
    (by simpa [Nat.mul_comm] using Nat.div_mul_le_self N b)
  omega

open scoped Classical in
/-- This is the repeated-prime estimate in the governor-window reduction for
any further failure test V. In particular it applies to insufficient Kummer
carries at the registered offsets. -/
theorem repeated_valuation_density (V : ℕ → ℕ → Prop)
    {r M : ℕ} (hr : 2 ≤ r) (hM : 0 < M)
    (hpow : ∀ p : ℕ, p.Prime → p ≤ r → p ^ (2*r) ∣ M) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, 2 * ((Icc 1 N).filter (fun t =>
      ∃ p : ℕ, p.Prime ∧ r < p ∧ ∃ j < r,
        2 ≤ (t*M-(r+1)+j+1).factorization p ∧ V p (t*M-(r+1)+j+1))).card < N := by
  classical
  have h2 := Nat.le_of_dvd hM (hpow 2 Nat.prime_two hr)
  have hpow2 : 2*r < 2^(2*r) := Nat.lt_two_pow_self
  have hrM : r < M := by omega
  obtain ⟨N₀, hN₀⟩ := repeated_density_lt_half hr hrM
  refine ⟨N₀, ?_⟩
  intro N hN
  apply (Nat.mul_le_mul_left 2 (Finset.card_le_card ?_)).trans_lt (hN₀ N hN)
  intro t ht
  obtain ⟨ht, p, hp, hrp, j, hj, hv, _⟩ := mem_filter.mp ht
  have hMtm := Nat.le_mul_of_pos_left M (mem_Icc.mp ht).1
  have heq : t*M - (r+1) + j + 1 = t*M - (r-j) := by omega
  rw [heq] at hv
  apply mem_repeatedTimes.mpr
  refine ⟨ht, r-j, by omega, Nat.sub_le _ _, p, hp, hrp, ?_⟩
  exact (hp.pow_dvd_iff_le_factorization (by omega)).mpr hv

end Erdos396.LocalCarries
