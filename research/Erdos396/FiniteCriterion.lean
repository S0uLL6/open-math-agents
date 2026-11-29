module

public import MultiplierRemoval
public import SquareSieve
public import Mathlib.Data.Nat.Sqrt

public section

namespace Erdos396.LocalCarries

open Finset

/-- Parameters for which all simple primes above B dividing any site also
divide that site's own central binomial. The lower endpoint A+L+1 allows us
to prescribe how far out the resulting window starts. -/
noncomputable def simpleTimes (M L B A N : ℕ) : Finset ℕ := by
  classical
  exact (Ioc (A+L+1) N).filter (fun t => ∀ s, 0 < s → s ≤ L →
    ∀ p : ℕ, p.Prime → B < p → (t*M-s).factorization p = 1 →
      p ∣ (t*M-s).centralBinom)

/-- A finite lower bound on the number of times avoiding simple-prime
obstructions suffices. At cutoff B the loss from repeated primes is only
L·(⌊N/B⌋+⌊√(NM)⌋). -/
theorem ordinary_of_simple_count {M L B A N : ℕ} (hB : 0 < B) (hLB : L ≤ B)
    (hLM : L < M) (hpow : ∀ p, Nat.Prime p → p ≤ B → p ^ (2*L+1) ∣ M)
    (hcount : L * (N / B + (N*M).sqrt) < (simpleTimes M L B A N).card) :
    ∃ a ≥ A, ∀ j < L, a+j+1 ∣ (a+j+1).centralBinom := by
  classical
  have hbad := squareHits_card hB hLB hLM.le N (N*M).sqrt
  obtain ⟨t, ht, hgood⟩ := exists_mem_notMem_of_card_lt_card (hbad.trans_lt hcount)
  obtain ⟨htR, hsim⟩ := mem_filter.mp ht
  obtain ⟨htlo, htN⟩ := mem_Ioc.mp htR
  have htpos : 0 < t := by omega
  let m := t * M
  let a := m - L - 1
  have htM : t ≤ m := Nat.le_mul_of_pos_right t (by omega : 0 < M)
  have hma : a + L + 1 = m := by dsimp [a]; omega
  refine ⟨a, by dsimp [a]; omega, ?_⟩
  intro j hj
  let n := a + j + 1
  let s := L-j
  have hn : 0 < n := by dsimp [n]; omega
  have hs : 0 < s := by dsimp [s]; omega
  have hsL : s ≤ L := Nat.sub_le _ _
  have hns : n + s = m := by dsimp [n,s]; omega
  have hdiff : t*M-s = n := by change m-s=n; omega
  change n ∣ n.centralBinom
  apply (Nat.factorization_le_iff_dvd hn.ne' (Nat.centralBinom_ne_zero n)).mp
  intro p
  by_cases hp : p.Prime
  · by_cases hpB : p ≤ B
    · have hprec : p^(L + (L+0) + 1) ∣ n+s := by
        rw [hns, show L+(L+0)+1 = 2*L+1 by omega]
        exact (hpow _ hp hpB).trans (dvd_mul_left M t)
      have hsmall := surplus_before_multiple (T := 0) hn hp hs hsL hprec
      simpa using hsmall
    · have hBlt := Nat.lt_of_not_ge hpB
      have hone : n.factorization p ≤ 1 := by
        by_contra! hmany
        have hd := (hp.pow_dvd_iff_le_factorization hn.ne').mpr hmany
        have hsqr : p*p ≤ N*M := by
          rw [← pow_two]
          exact (Nat.le_of_dvd hn hd).trans
            ((hdiff ▸ Nat.sub_le (t*M) s).trans (Nat.mul_le_mul_right M htN))
        exact hgood (mem_squareHits_of_witness (mem_Icc.mpr ⟨htpos,htN⟩)
          hs hsL hp hBlt (Nat.le_sqrt.mpr hsqr) (hdiff ▸ hd))
      by_cases hz : n.factorization p = 0
      · simp [hz]
      · have he : n.factorization p = 1 := by omega
        have hpc := hsim s hs hsL p hp hBlt (hdiff ▸ he)
        rw [hdiff] at hpc
        exact hone.trans ((hp.dvd_iff_one_le_factorization (Nat.centralBinom_ne_zero n)).mp hpc)
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

/-- A one-condition sufficient test for the exact registered assertion. The
cutoff can be selected separately at each length. -/
theorem weighted_of_simple_counts (h : ∀ L : ℕ, ∃ B M N : ℕ, 0 < B ∧ L ≤ B ∧ L < M ∧
    (∀ p, Nat.Prime p → p ≤ B → p ^ (2*L+1) ∣ M) ∧
      L * (N / B + (N*M).sqrt) < (simpleTimes M L B 0 N).card) :
    WeightedWindows := by
  apply weighted_iff_ordinary.mpr
  intro L
  obtain ⟨B, M, N, hB, hLB, hLM, hpow, hcount⟩ := h L
  obtain ⟨a, _, ha⟩ := ordinary_of_simple_count hB hLB hLM hpow hcount
  exact ⟨a, ha⟩

end Erdos396.LocalCarries
