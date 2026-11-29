module

public import SquareSieve
public import Mathlib.Algebra.GCDMonoid.FinsetLemmas
public import Mathlib.Data.Nat.Squarefree

public section

namespace Erdos396.LocalCarries

open Finset

/-- The least multiplier at a single site. -/
def defect (n : ℕ) := n / n.gcd n.centralBinom

theorem defect_pos {n : ℕ} (hn : 0 < n) : 0 < defect n :=
  Nat.div_pos (Nat.gcd_le_left _ hn) (Nat.gcd_pos_of_pos_left _ hn)

theorem defect_dvd (n : ℕ) : defect n ∣ n :=
  Nat.div_dvd_of_dvd (Nat.gcd_dvd_left ..)

theorem defect_factorization {n : ℕ} (hn : 0 < n) (p : ℕ) :
    (defect n).factorization p = n.factorization p - n.centralBinom.factorization p := by
  rw [defect, Nat.factorization_div (Nat.gcd_dvd_left ..),
    Nat.factorization_gcd hn.ne' (Nat.centralBinom_ne_zero n)]
  change n.factorization p - min (n.factorization p) (n.centralBinom.factorization p) = _
  omega

/-- On arbitrarily long windows, the least multipliers at individual sites are
squarefree and pairwise coprime. Every prime in them exceeds the requested
cutoff and the window length. -/
theorem squarefree_pairwise_defects (B L A : ℕ) :
    ∃ a ≥ A,
      (∀ j < L, Squarefree (defect (a + j + 1)) ∧
        ∀ p : ℕ, p.Prime → p ∣ defect (a + j + 1) → max B (4 * L + 1) < p) ∧
      (∀ j < L, ∀ k < L, j ≠ k → (defect (a + j + 1)).Coprime (defect (a + k + 1))) := by
  obtain ⟨a, ha, hall⟩ := local_blocks_without_repeated_bad_primes B L 0 A
  let C := max B (4 * L + 1)
  have hsmall {j p : ℕ} (hj : j < L) (hp : p.Prime) (hpC : p ≤ C) :
      (defect (a + j + 1)).factorization p = 0 := by
    rw [defect_factorization (by omega)]
    exact Nat.sub_eq_zero_of_le (by simpa using (hall j hj p hp).1 hpC)
  have hrough {j p : ℕ} (hj : j < L) (hp : p.Prime) (hpd : p ∣ defect (a + j + 1)) : C < p := by
    by_contra! hc
    have hv := (hp.dvd_iff_one_le_factorization (defect_pos (n := a+j+1) (by omega)).ne').mp hpd
    rw [hsmall hj hp hc] at hv
    omega
  refine ⟨a, ha, ?_, ?_⟩
  · intro j hj
    refine ⟨(Nat.squarefree_iff_factorization_le_one (defect_pos (n := a+j+1) (by omega)).ne').mpr ?_,
      fun _ hp hpd => hrough hj hp hpd⟩
    intro p
    by_cases hp : p.Prime
    · by_cases hpC : p ≤ C
      · rw [hsmall hj hp hpC]; decide
      · rw [defect_factorization (by omega)]
        exact (Nat.sub_le _ _).trans ((hall j hj p hp).2 (by omega))
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp]; decide
  · intro j hj k hk hne
    by_contra hc
    obtain ⟨p, hp, h1, h2⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    have hpC := hrough hj hp h1
    have hpL := (Nat.le_max_right B (4 * L + 1)).trans_lt hpC
    have h1' := h1.trans (defect_dvd _)
    have h2' := h2.trans (defect_dvd _)
    rcases lt_or_gt_of_ne hne with hjk | hkj
    · have hd := Nat.dvd_sub h2' h1'
      rw [show a + k + 1 - (a + j + 1) = k - j by omega] at hd
      have := Nat.le_of_dvd (by omega : 0 < k - j) hd
      omega
    · have hd := Nat.dvd_sub h1' h2'
      rw [show a + j + 1 - (a + k + 1) = j - k by omega] at hd
      have := Nat.le_of_dvd (by omega : 0 < j - k) hd
      omega

/-- On the windows above the least common multiplier is literally the
product of the distinct site defects. -/
theorem windows_with_disjoint_multiplier (B L A : ℕ) :
    ∃ a ≥ A, (∀ j < L, Squarefree (defect (a+j+1)) ∧
        ∀ p : ℕ, p.Prime → p ∣ defect (a+j+1) → max B (4*L+1) < p) ∧
      (range L).lcm (fun j => defect (a+j+1)) =
        ∏ j ∈ range L, defect (a+j+1) := by
  obtain ⟨a, ha, hsites, hpair⟩ := squarefree_pairwise_defects B L A
  refine ⟨a, ha, hsites, Finset.lcm_eq_prod ?_⟩
  intro j hj k hk hne
  exact hpair _ (mem_range.mp hj) _ (mem_range.mp hk) hne

end Erdos396.LocalCarries
