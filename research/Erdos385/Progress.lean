import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.Nat.Sqrt
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Lean.Elab.Tactic.Omega

namespace Erdos385Twin

-- This is the pinned Formal Conjectures definition of Nat.Composite.
abbrev Composite (n : ℕ) : Prop := 1 < n ∧ ¬n.Prime

-- This is the pinned Formal Conjectures definition of Erdos385.F.
noncomputable def F (n : ℕ) : ℕ :=
  sSup {m + m.minFac | (m < n) (_ : Composite m)}

def Witness (n p : ℕ) : Prop :=
  p.Prime ∧ ¬ p ∣ n ∧ p * p < n ∧ p ≤ (n / p).minFac

def GoodShift (n r : ℕ) : Prop :=
  0 < r ∧ r < n ∧ Composite (n - r) ∧ r < (n - r).minFac

theorem witness_of_goodShift {n r : ℕ} (h : GoodShift n r) :
    Witness n (n - r).minFac := by
  obtain ⟨hr, hrn, hm, hrp⟩ := h
  let m := n - r
  let p := m.minFac
  change r < p at hrp
  have hp : p.Prime := Nat.minFac_prime (by have := hm.1; omega)
  have hp2 := hp.two_le
  obtain ⟨q, hmq⟩ : p ∣ m := Nat.minFac_dvd m
  have hdiv : n / p = q := by
    apply Nat.div_eq_of_lt_le (by rw [mul_comm, ← hmq]; omega)
    rw [Nat.add_mul, mul_comm q p, ← hmq, one_mul]
    omega
  have hlt : m < n := by omega
  have hsq : p * p ≤ m := by
    simpa [pow_two, p] using Nat.minFac_sq_le_self (show 0 < m by omega) hm.2
  have hq : p ≤ q := by
    have ht := Nat.minFac_le_div (show 0 < m by omega) hm.2
    have heq : m / p = q := by rw [hmq, Nat.mul_div_cancel_left _ hp.pos]
    change p ≤ m / p at ht
    simpa only [heq] using ht
  refine ⟨hp, ?_, hsq.trans_lt hlt, ?_⟩
  · intro hpn
    have hnmod := Nat.mod_eq_zero_of_dvd hpn
    have hsum := Nat.mod_add_div n p
    rw [hnmod, zero_add, hdiv, ← hmq] at hsum
    omega
  · rw [hdiv]
    have hprime : q.minFac.Prime := Nat.minFac_prime (by omega)
    have hqd : q ∣ m := by
      rw [hmq]
      exact dvd_mul_left q p
    exact Nat.minFac_le_of_dvd hprime.two_le ((Nat.minFac_dvd q).trans hqd)

theorem goodShift_of_witness {n p : ℕ} (h : Witness n p) :
    GoodShift n (n % p) := by
  obtain ⟨hp, hpn, hsq, hmin⟩ := h
  let q := n / p
  let r := n % p
  have hp2 := hp.two_le
  have hq : p ≤ q := (Nat.le_div_iff_mul_le hp.pos).2 hsq.le
  have hsum : r + p * q = n := Nat.mod_add_div n p
  have hrpos : 0 < r := by
    by_contra! he
    exact hpn (Nat.dvd_of_mod_eq_zero (Nat.le_zero.mp he))
  have hmp : 1 < p * q := by nlinarith
  have hmp' : p * q = n - r := by omega
  have hmf : (p * q).minFac = p := by
    apply le_antisymm (Nat.minFac_le_of_dvd hp2 (dvd_mul_right p q))
    have ht := Nat.minFac_prime (show p * q ≠ 1 by omega)
    rcases ht.dvd_mul.mp (Nat.minFac_dvd (p * q)) with hd | hd
    · exact ((Nat.prime_dvd_prime_iff_eq ht hp).1 hd).ge
    · exact hmin.trans (Nat.minFac_le_of_dvd ht.two_le hd)
  refine ⟨hrpos, by omega, ?_, ?_⟩
  · rw [← hmp']
    exact ⟨hmp, Nat.not_prime_mul (by omega) (by omega)⟩
  · rw [← hmp', hmf]
    exact Nat.mod_lt n hp.pos

theorem lt_F_iff_exists_goodShift (n : ℕ) :
    n < F n ↔ ∃ r, GoodShift n r := by
  classical
  constructor
  · intro h
    by_contra! hs
    refine h.not_ge (csSup_le' ?_)
    rintro _ ⟨m, hmn, hm, rfl⟩
    by_contra! hbad
    exact hs (n - m) ⟨by omega, by have := hm.1; omega,
      by simpa only [show n - (n - m) = m by omega] using hm,
      by rw [show n - (n - m) = m by omega]; omega⟩
  · rintro ⟨r, hr, hrn, hm, hp⟩
    have hmem : n - r + (n - r).minFac ∈
        { m + m.minFac | (m < n) (_ : Composite m) } :=
      ⟨n - r, by omega, hm, rfl⟩
    have hbound : BddAbove {m + m.minFac | (m < n) (_ : Composite m)} := by
      refine ⟨n + n, ?_⟩
      rintro _ ⟨m, hmn, hm, rfl⟩
      have hmin := Nat.minFac_le (show 0 < m by have := hm.1; omega)
      omega
    exact (show n < n - r + (n - r).minFac by omega).trans_le (le_csSup hbound hmem)

theorem lt_F_iff_exists_witness (n : ℕ) :
    n < F n ↔ ∃ p, Witness n p := by
  rw [lt_F_iff_exists_goodShift]
  exact ⟨fun ⟨_, h⟩ => ⟨_, witness_of_goodShift h⟩,
    fun ⟨_, h⟩ => ⟨_, goodShift_of_witness h⟩⟩

theorem goodShift_on_twin_progression {n r : ℕ} (hm : n % 6 = 2)
    (h₁ : (n - 1).Prime) (h₃ : (n - 3).Prime) (hs : GoodShift n r) :
    7 ≤ r ∧ (r % 6 = 1 ∨ r % 6 = 3) := by
  obtain ⟨hpos, hrn, hc, hp⟩ := hs
  have hn1 : r ≠ 1 := by rintro rfl; exact hc.2 h₁
  have hn3 : r ≠ 3 := by rintro rfl; exact hc.2 h₃
  have hodd : r % 2 = 1 := by
    by_contra! h
    have hd : 2 ∣ n - r := by omega
    have hle := Nat.minFac_le_of_dvd (by decide : 2 ≤ 2) hd
    omega
  have hn5 : r % 6 ≠ 5 := by
    intro h
    have hd : 3 ∣ n - r := by omega
    have hle := Nat.minFac_le_of_dvd (by decide : 2 ≤ 3) hd
    omega
  omega

theorem witness_prime_lower_bound {n p : ℕ} (hm : n % 6 = 2)
    (h₁ : (n - 1).Prime) (h₃ : (n - 3).Prime) (h : Witness n p) :
    11 ≤ p := by
  have hs := goodShift_of_witness h
  have hr := (goodShift_on_twin_progression hm h₁ h₃ hs).1
  have hlt := Nat.mod_lt n h.1.pos
  by_contra! hsmall
  have hprime := h.1
  have h8 : 8 ≤ p := by omega
  interval_cases p <;> norm_num at *

theorem twin_witness_iff_coprime_factorial {n : ℕ} (hm : n % 6 = 2)
    (h₁ : (n - 1).Prime) (h₃ : (n - 3).Prime) :
    (∃ p, Witness n p) ↔
      ∃ r : ℕ, 7 ≤ r ∧ r < n.sqrt ∧ (r % 6 = 1 ∨ r % 6 = 3) ∧
        Composite (n - r) ∧ (n - r).Coprime r.factorial := by
  constructor
  · rintro ⟨p, hw⟩
    have hg := goodShift_of_witness hw
    have ⟨hr₇, hrmod⟩ := goodShift_on_twin_progression hm h₁ h₃ hg
    have hp := hw.1
    have hpsq : p ≤ n.sqrt := Nat.le_sqrt.mpr hw.2.2.1.le
    have hmp : n - n % p ≠ 1 := by have := hg.2.2.1.1; omega
    exact ⟨n % p, hr₇, (Nat.mod_lt n hp.pos).trans_le hpsq, hrmod,
      hg.2.2.1, (Nat.coprime_factorial_iff hmp).mpr hg.2.2.2⟩
  · rintro ⟨r, hr₇, -, -, hcomp, hcop⟩
    have ht := hcomp.1
    have hr : r < n := by omega
    have hm : n - r ≠ 1 := by omega
    exact ⟨(n - r).minFac, witness_of_goodShift
      ⟨by omega, hr, hcomp, (Nat.coprime_factorial_iff hm).mp hcop⟩⟩

theorem witness_eleven_of_residue {n : ℕ} (hn : 121 < n)
    (hr : n % 11 = 7 ∨ n % 11 = 9) (hc : (n / 11).Coprime 210) :
    Witness n 11 := by
  have hq : 11 ≤ n / 11 := by omega
  refine ⟨by decide, ?_, by omega, ?_⟩
  · intro ht
    have := Nat.mod_eq_zero_of_dvd ht
    omega
  · let p := (n / 11).minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hpn : p ∣ n / 11 := Nat.minFac_dvd _
    change 11 ≤ p
    by_contra! hsmall
    have hp2 := hp.two_le
    have hpd : p ∣ 210 := by
      interval_cases p <;> norm_num at *
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hp, hpn, hpd⟩) hc

theorem witness_eleven_on_class_152 {n : ℕ} (hn : 121 < n)
    (hnmod : n % 2310 = 152) : Witness n 11 := by
  have hmod : n % 11 = 9 := by omega
  have hqmod : (n / 11) % 210 = 13 := by omega
  apply witness_eleven_of_residue hn (Or.inr hmod)
  change Nat.gcd (n / 11) 210 = 1
  rw [Nat.gcd_comm, Nat.gcd_rec 210, hqmod]
  decide

-- This finite exception is compatible with the eventual quantifier in H2.
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem finite_exception_267680 :
    (267680 : ℕ) % 6 = 2 ∧ (267680 - 3 : ℕ).Prime ∧ (267680 - 1 : ℕ).Prime ∧
      ¬ ∃ p, Witness 267680 p := by
  refine ⟨by decide, by norm_num, by norm_num, ?_⟩
  rintro ⟨p, hw⟩
  have hlt : p < 518 := by
    by_contra! h
    have hsq := Nat.mul_le_mul h h
    have ht := hw.2.2.1
    norm_num at hsq
    omega
  have hlo := witness_prime_lower_bound (by decide : 267680 % 6 = 2)
    (by norm_num : (267680 - 1 : ℕ).Prime) (by norm_num : (267680 - 3 : ℕ).Prime) hw
  interval_cases p <;> norm_num [Witness] at hw

end Erdos385Twin

#print axioms Erdos385Twin.lt_F_iff_exists_witness
#print axioms Erdos385Twin.witness_prime_lower_bound
#print axioms Erdos385Twin.witness_eleven_of_residue
#print axioms Erdos385Twin.witness_eleven_on_class_152
#print axioms Erdos385Twin.twin_witness_iff_coprime_factorial
#print axioms Erdos385Twin.finite_exception_267680
