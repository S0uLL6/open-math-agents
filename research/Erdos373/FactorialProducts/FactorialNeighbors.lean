module

public import Mathlib.Data.Nat.Prime.Factorial
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Tactic.NormNum

public section

/-! Congruence classes excluded for the gap-two branch of the factorial product problem. -/

namespace Erdos373FactorialNeighbors

private theorem factorialProduct_eq_one_or_even (l : List ℕ) :
    (l.map Nat.factorial).prod = 1 ∨ 2 ∣ (l.map Nat.factorial).prod := by
  induction l with
  | nil => exact Or.inl rfl
  | cons a l ih =>
    change a.factorial * (l.map Nat.factorial).prod = 1 ∨
      2 ∣ a.factorial * (l.map Nat.factorial).prod
    by_cases ha : 2 ≤ a
    · exact Or.inr (dvd_mul_of_dvd_left (Nat.dvd_factorial (by decide) ha) _)
    · have ha' : a = 0 ∨ a = 1 := by omega
      rcases ha' with rfl | rfl <;> simpa using ih

private theorem largeIndex_of_prime_dvd {p : ℕ} (hp : p.Prime) (l : List ℕ)
    (h : p ∣ (l.map Nat.factorial).prod) : ∃ a ∈ l, p ≤ a := by
  induction l with
  | nil => exact (hp.not_dvd_one (by simpa using h)).elim
  | cons a l ih =>
    rcases hp.dvd_mul.mp h with ha | hl
    · exact ⟨a, List.mem_cons_self, hp.dvd_factorial.mp ha⟩
    · obtain ⟨b, hb, hb'⟩ := ih hl
      exact ⟨b, List.mem_cons_of_mem _ hb, hb'⟩

private theorem twice_factorial_dvd (k : ℕ) : k.factorial * 2 ∣ (k + 2).factorial := by
  have hpar : 2 ∣ k + 2 ∨ 2 ∣ k + 1 := by omega
  have h : 2 ∣ (k + 2) * (k + 1) := hpar.elim
    (fun hd => dvd_mul_of_dvd_left hd _) (fun hd => dvd_mul_of_dvd_right hd _)
  simpa [Nat.factorial_succ, Nat.mul_comm, Nat.mul_assoc, Nat.mul_left_comm] using
    (Nat.mul_dvd_mul_left k.factorial h)

/-- If the odd cofactor of k! has a prime exceeding k, the sole possible
cofactor in a product of factorials is k+1. -/
theorem odd_cofactor_rigidity {k z p : ℕ} (hz : ¬ 2 ∣ z) (hp : p.Prime)
    (hkp : k < p) (hpz : p ∣ z) (l : List ℕ)
    (h : k.factorial * z = (l.map Nat.factorial).prod) : z = k + 1 := by
  obtain ⟨a, ha, hpa⟩ := largeIndex_of_prime_dvd hp l
    (h ▸ dvd_mul_of_dvd_right hpz k.factorial)
  obtain ⟨s, t, rfl⟩ := List.append_of_mem ha
  let rest := ((s ++ t).map Nat.factorial).prod
  have hsplit : k.factorial * z = a.factorial * rest := by
    simpa [rest, List.map_append, List.prod_append, Nat.mul_comm, Nat.mul_assoc,
      Nat.mul_left_comm] using h
  have hak : a < k + 2 := by
    by_contra! hlarge
    have hd := (twice_factorial_dvd k).trans (Nat.factorial_dvd_factorial hlarge)
    exact hz (Nat.dvd_of_mul_dvd_mul_left (Nat.factorial_pos _)
      (hsplit.symm ▸ dvd_mul_of_dvd_left hd rest))
  have hak' : a = k + 1 := by omega
  rw [hak', Nat.factorial_succ] at hsplit
  have hz' : z = (k + 1) * rest := Nat.mul_left_cancel (Nat.factorial_pos k)
    (by simpa [Nat.mul_comm, Nat.mul_assoc, Nat.mul_left_comm] using hsplit)
  rcases factorialProduct_eq_one_or_even (s ++ t) with hone | heven
  · simpa [show rest = 1 from hone] using hz'
  · exact (hz (hz' ▸ dvd_mul_of_dvd_right heven (k + 1))).elim

private theorem excluded_odd_multiple {k c v : ℕ} (hc : ¬ 2 ∣ c)
    (hv : ¬ 2 ∣ v) (hvbig : k + 1 < v) (hcop : k.factorial.Coprime v)
    (l : List ℕ) : (k.factorial * c) * v ≠ (l.map Nat.factorial).prod := by
  intro h
  let p := v.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpv : p ∣ v := Nat.minFac_dvd v
  have hkp : k < p := by
    by_contra! hpk
    have hd := Nat.dvd_gcd (hp.dvd_factorial.mpr hpk) hpv
    exact hp.not_dvd_one (hcop.gcd_eq_one ▸ hd)
  have hodd : ¬ 2 ∣ c * v := fun hd => (Nat.prime_two.dvd_mul.mp hd).elim hc hv
  have hz := odd_cofactor_rigidity hodd hp hkp (dvd_mul_of_dvd_right hpv c) l
    (by simpa [Nat.mul_assoc] using h)
  have hcpos : 0 < c := by by_contra! hzero; exact hc (by simp [show c = 0 by omega])
  have hl := Nat.le_mul_of_pos_left v hcpos
  omega

private theorem factorial_bound {k : ℕ} (hk : 3 ≤ k) : k + 2 < k.factorial := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [Nat.factorial_succ]
    calc k + 1 + 2 < k.factorial + k.factorial := by omega
         _ = 2 * k.factorial := by omega
         _ ≤ (k + 1) * k.factorial := Nat.mul_le_mul_right _ (by omega)

/-- Both neighbors of every odd multiple of k!, for k ≥ 3, are excluded in
the triangular factorial-product problem. The inputs u(u−1) and (u+1)u
correspond to the residues k! and k!+1 modulo 2k!, respectively. -/
theorem odd_multiple_neighbors {k c : ℕ} (hk : 3 ≤ k) (hc : ¬ 2 ∣ c) (l : List ℕ) :
    let u := k.factorial * c
    u * (u - 1) ≠ (l.map Nat.factorial).prod ∧
    (u + 1) * u ≠ (l.map Nat.factorial).prod := by
  let u := k.factorial * c
  have huc : k.factorial ∣ u := Nat.dvd_mul_right _ _
  have hupos : 0 < c := by by_contra! hzero; exact hc (by simp [show c = 0 by omega])
  have hu : k + 2 < u := (factorial_bound hk).trans_le (Nat.le_mul_of_pos_right _ hupos)
  have huEven : 2 ∣ u := (Nat.dvd_factorial (by decide) (by omega : 2 ≤ k)).trans huc
  have hminus : (u - 1).Coprime u := by
    obtain ⟨j, hj⟩ : ∃ j, u = j + 1 := ⟨u-1, by omega⟩
    rw [hj]
    simp [Nat.Coprime]
  have hplus : u.Coprime (u + 1) := by simp [Nat.Coprime]
  constructor
  · apply excluded_odd_multiple hc (v := u - 1) (by omega) (by omega)
    exact Nat.Coprime.coprime_dvd_left huc hminus.symm
  · change (u + 1) * u ≠ _
    rw [Nat.mul_comm (u + 1) u]
    exact excluded_odd_multiple hc (by omega) (by omega)
      (Nat.Coprime.coprime_dvd_left huc hplus) l

end Erdos373FactorialNeighbors
