module

public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Data.Nat.Choose.Factorization
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Factorial.Basic

public section

namespace Erdos396.LocalCarries

/-- If a point falls shortly before a multiple of a modulus, doubling that point
produces a carry across the modulus. -/
theorem carry_before_multiple {n s d : ℕ} (hs : 0 < s) (hsd : 2 * s ≤ d)
    (hd : d ∣ n + s) : d ≤ n % d + n % d := by
  have hslt : s < d := by omega
  have he := Nat.mod_eq_zero_of_dvd hd
  rw [Nat.add_mod, Nat.mod_eq_of_lt hslt] at he
  have hd' : d ∣ n % d + s := Nat.dvd_of_mod_eq_zero he
  have hl := Nat.le_of_dvd (by omega : 0 < n % d + s) hd'
  omega

/-- Every level from `L+1` through `L+T` supplies a carry. -/
theorem many_carries_before_multiple {n L T s p : ℕ} (hp : p.Prime)
    (hs : 0 < s) (hsL : s ≤ L) (hd : p ^ (L + T + 1) ∣ n + s) :
    T ≤ n.centralBinom.factorization p := by
  let b := max (L + T + 1) (Nat.log p (n + n) + 1)
  have hb : Nat.log p (n + n) < b := by dsimp [b]; omega
  rw [Nat.centralBinom, two_mul, Nat.factorization_choose' hp hb]
  have hsub : Finset.Ico (L + 1) (L + T + 1) ⊆
      (Finset.Ico 1 b).filter (fun i => p ^ i ≤ n % p ^ i + n % p ^ i) := by
    intro i hi
    obtain ⟨hli, hiu⟩ := Finset.mem_Ico.mp hi
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_Ico.mpr ⟨by omega, by dsimp [b]; omega⟩, ?_⟩
    apply carry_before_multiple hs
    · have hL : L ≤ p ^ L := (Nat.lt_pow_self hp.one_lt).le
      have h1 : 2 * L ≤ p ^ (L + 1) := by
        rw [pow_succ, Nat.mul_comm]
        exact Nat.mul_le_mul hL hp.two_le
      exact (Nat.mul_le_mul_left 2 hsL).trans (h1.trans
        (Nat.pow_le_pow_right hp.pos hli))
    · exact (pow_dvd_pow p hiu.le).trans hd
  have hc : (Finset.Ico (L + 1) (L + T + 1)).card = T := by
    rw [Nat.card_Ico]; omega
  exact hc ▸ Finset.card_le_card hsub

/-- A short offset has smaller valuation than the fixed power separating it
from a multiple. -/
theorem valuation_before_multiple {n L s p : ℕ} (hn : 0 < n) (hp : p.Prime)
    (hs : 0 < s) (hsL : s ≤ L) (hd : p ^ (L + 1) ∣ n + s) :
    n.factorization p ≤ L := by
  by_contra! bad
  have hpn : p ^ (L + 1) ∣ n := (hp.pow_dvd_iff_le_factorization hn.ne').mpr bad
  have hps := (Nat.dvd_add_iff_right hpn).mpr hd
  have hle := Nat.le_of_dvd hs hps
  have hlt : L + 1 < p ^ (L + 1) := Nat.lt_pow_self hp.one_lt
  omega

/-- A multiple with enough prime-power precision gives any desired surplus. -/
theorem surplus_before_multiple {n L T s p : ℕ} (hn : 0 < n) (hp : p.Prime)
    (hs : 0 < s) (hsL : s ≤ L) (hd : p ^ (L + (L + T) + 1) ∣ n + s) :
    n.factorization p + T ≤ n.centralBinom.factorization p := by
  have hsmall := valuation_before_multiple hn hp hs hsL
    ((pow_dvd_pow p (by omega : L + 1 ≤ L + (L + T) + 1)).trans hd)
  have hlarge := many_carries_before_multiple (n := n) (T := L + T) hp hs hsL hd
  omega

/-- For all finite prime cutoffs and all prescribed lengths, there are arbitrarily
far-out blocks where every prime under the cutoff divides each point's own
central binomial coefficient to its full valuation in that point, with any
chosen surplus of carries. -/
theorem arbitrarily_large_local_blocks (B L T A : ℕ) :
    ∃ a ≥ A, ∀ j < L, ∀ p : ℕ, p.Prime → p ≤ B →
      (a + j + 1).factorization p + T ≤ (a + j + 1).centralBinom.factorization p := by
  let E := L + (L + T) + 1
  let c := B.factorial ^ E
  let m := (A + L + 1) * c
  let a := m - L - 1
  have hcp : 0 < c := pow_pos (Nat.factorial_pos _) _
  have hm : A + L + 1 ≤ m := Nat.le_mul_of_pos_right _ hcp
  have ham : a + L + 1 = m := by dsimp [a]; omega
  refine ⟨a, by dsimp [a]; omega, ?_⟩
  intro j hj p hp hpB
  let n := a + j + 1
  let s := L - j
  have hs : 0 < s := by dsimp [s]; omega
  have hsL : s ≤ L := Nat.sub_le _ _
  have hnm : n + s = m := by dsimp [n,s]; omega
  have hd : p ^ E ∣ n + s := by
    rw [hnm]
    exact (pow_dvd_pow_of_dvd (Nat.dvd_factorial hp.pos hpB) E).trans
      (dvd_mul_left c (A + L + 1))
  exact surplus_before_multiple (n := n) (by dsimp [n]; omega) hp hs hsL hd

end Erdos396.LocalCarries
