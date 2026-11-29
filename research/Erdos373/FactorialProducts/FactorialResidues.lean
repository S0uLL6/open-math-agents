module

public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.List
public import Mathlib.Data.Nat.GCD.BigOperators
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Prime.Factorial
public import Mathlib.Data.Nat.Prime.Pow
public import Mathlib.Tactic.NormNum

public section

namespace Erdos373FactorCount

private def residues : List ℕ → List ℕ
  | [] => [0]
  | q :: qs =>
    if hc : q.Coprime qs.prod then
      (residues qs).flatMap fun r =>
        [(Nat.chineseRemainder hc 0 r).val, (Nat.chineseRemainder hc 1 r).val]
    else []

private theorem all_residues (n : ℕ) (qs : List ℕ) (hco : qs.Pairwise Nat.Coprime)
    (hpos : ∀ q ∈ qs, 0 < q) (hs : ∀ q ∈ qs, n ≡ 0 [MOD q] ∨ n ≡ 1 [MOD q]) :
    n % qs.prod ∈ residues qs := by
  induction qs with
  | nil => simp [residues, Nat.mod_one]
  | cons q qs ih =>
    have hc : q.Coprime qs.prod := Nat.coprime_list_prod_right_iff.mpr
      (List.pairwise_cons.mp hco).1
    have hp : 0 < q := hpos q List.mem_cons_self
    have htail (b : ℕ) (hb : b ∈ qs) := hpos b (List.mem_cons_of_mem _ hb)
    have hpos' := List.prod_pos htail
    have hrem := ih (List.pairwise_cons.mp hco).2 htail
      (fun b hb => hs b (List.mem_cons_of_mem _ hb))
    simp only [residues, dif_pos hc, List.mem_flatMap]
    refine ⟨n % qs.prod, hrem, ?_⟩
    have hmod (i : ℕ) (hi : n ≡ i [MOD q]) :
        n % (q*qs.prod) = (Nat.chineseRemainder hc i (n % qs.prod)).val := by
      have h := Nat.chineseRemainder_modEq_unique hc hi (Nat.mod_modEq n qs.prod).symm
      change n % (q*qs.prod) = (Nat.chineseRemainder hc i (n % qs.prod)).val % (q*qs.prod) at h
      simpa [Nat.mod_eq_of_lt (Nat.chineseRemainder_lt_mul hc _ _ hp.ne' hpos'.ne')] using h
    rcases hs q List.mem_cons_self with h | h
    · exact List.mem_cons.mpr (Or.inl (hmod 0 h))
    · exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl (hmod 1 h))))

private theorem split_prime_power {p n k : ℕ} (hp : p.Prime) (h : p^k ∣ n*(n-1)) :
    n ≡ 0 [MOD p^k] ∨ n ≡ 1 [MOD p^k] := by
  cases n with
  | zero => exact Or.inl (Nat.ModEq.refl _)
  | succ t =>
    change p^k ∣ (t+1)*t at h
    by_cases ht : p ∣ t
    · have hn : ¬ p ∣ t+1 := by
        intro hnext
        exact hp.not_dvd_one (by simpa using Nat.dvd_sub hnext ht)
      have hd := ((hp.coprime_iff_not_dvd.mpr hn).pow_left k).dvd_of_dvd_mul_left h
      exact Or.inr (by simpa using (Nat.modEq_zero_iff_dvd.mpr hd).add_right 1)
    · have hd := ((hp.coprime_iff_not_dvd.mpr ht).pow_left k).dvd_of_dvd_mul_right h
      exact Or.inl (Nat.modEq_zero_iff_dvd.mpr hd)

private def powers23 : List (ℕ × ℕ) :=
  [(2,19),(3,9),(5,4),(7,3),(11,2),(13,1),(17,1),(19,1),(23,1)]

private def moduli23 := powers23.map (fun u => u.1^u.2)

/-- Replay of the 23! height gap from upstream reduction #86469, using Mathlib's CRT. -/
theorem known_factorial23_gap {n : ℕ} (hf : (23:ℕ).factorial ∣ n*(n-1)) :
    n ≤ 1 ∨ 103653573468630810625 ≤ n := by
  have hc : moduli23.Pairwise Nat.Coprime := by decide +kernel
  have hpos : ∀ q ∈ moduli23, 0 < q := by decide +kernel
  have htable : ∀ u ∈ powers23, u.1.Prime ∧ u.1^u.2 ∣ (23:ℕ).factorial := by decide +kernel
  have hr := all_residues n moduli23 hc hpos (by
    intro q hq
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hq
    exact split_prime_power (htable u hu).1 ((htable u hu).2.trans hf))
  have cert : (residues moduli23).all
      (fun r => decide (r ≤ 1 ∨ 103653573468630810625 ≤ r)) = true := by decide +kernel
  have hm : 103653573468630810625 ≤ moduli23.prod := by decide +kernel
  have result := of_decide_eq_true (List.all_eq_true.mp cert _ hr)
  by_contra! hc'
  rw [Nat.mod_eq_of_lt (by omega : n < moduli23.prod)] at result
  omega

end Erdos373FactorCount
