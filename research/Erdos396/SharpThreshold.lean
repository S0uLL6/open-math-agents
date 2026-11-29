module

public import SmoothBands

public section

namespace Erdos396.LocalCarries

open Finset

/-- Reading a carry from the parity of the quotient works at every level. -/
theorem carry_iff_odd_quotient {m d : ℕ} (hd : 0 < d) :
    d ≤ m % d + m % d ↔ (2*m/d)%2 = 1 := by
  rw [two_mul, Nat.add_div hd]
  split <;> omega

/-- The odd-primary lower threshold is attained for every exponent as a
single-prime carry condition. Further prime divisors of the triangular
number may impose additional restrictions on full divisibility. -/
theorem triangular_attains_primary_threshold {p : ℕ} (hp : p.Prime) (hodd : Odd p)
    (e : ℕ) :
    let Q := p^e
    let m := Q*((Q+1)/2)
    m.factorization p = e ∧ m.centralBinom.factorization p = e := by
  let Q := p^e
  let u := (Q+1)/2
  let m := Q*u
  change m.factorization p = e ∧ m.centralBinom.factorization p = e
  have hQ : 0 < Q := pow_pos hp.pos e
  have hoQ : Odd Q := hodd.pow
  obtain ⟨z, hz⟩ := hoQ
  have htwo : u+u=Q+1 := by dsimp [u]; omega
  have hm : 0 < m := Nat.mul_pos hQ (by omega)
  have htotal : m+m=Q*(Q+1) := by dsimp [m]; rw [← Nat.mul_add, htwo]
  have hp3 : 3 ≤ p := by
    obtain ⟨w,hw⟩ := hodd
    have := hp.two_le
    omega
  have hi : m+m < p^(2*e+1) := calc
    m+m = Q*(Q+1) := htotal
    _ < Q*(Q*p) := Nat.mul_lt_mul_of_pos_left
      (by have h := Nat.mul_le_mul_left Q hp3; omega) hQ
    _ = p^(2*e+1) := by dsimp [Q]; rw [two_mul, pow_succ, pow_add]; ac_rfl
  have hlog := Nat.log_lt_of_lt_pow (by omega : m+m≠0) hi
  have hset : Ico (e+1) (2*e+1) ⊆
      (Ico 1 (2*e+1)).filter (fun i => p^i ≤ m%p^i + m%p^i) := by
    intro i hi'
    obtain ⟨hel,hiu⟩ := mem_Ico.mp hi'
    apply mem_filter.mpr
    refine ⟨mem_Ico.mpr ⟨by omega,hiu⟩, (carry_iff_odd_quotient (pow_pos hp.pos _)).mpr ?_⟩
    let s := i-e
    have sep : 0 < s ∧ s ≤ e ∧ i=e+s := by dsimp [s]; omega
    have hs : 1 < p^s := (one_lt_pow_iff_of_nonneg (Nat.zero_le _) sep.1.ne').mpr hp.one_lt
    have hquot : 2*m/p^i = p^(e-s) := calc
      2*m/p^i = (Q*(Q+1))/(Q*p^s) := by rw [two_mul, htotal, sep.2.2, pow_add]
      _ = (Q+1)/p^s := Nat.mul_div_mul_left _ _ hQ
      _ = p^(e-s) := by
        have hsplit : Q = p^s*p^(e-s) := by
          rw [← pow_add, Nat.add_sub_of_le sep.2.1]
        rw [hsplit, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hs, Nat.add_zero]
    rw [hquot]
    exact Nat.odd_iff.mp (hodd.pow)
  have hcard := card_le_card hset
  rw [Nat.card_Ico, show 2*e+1-(e+1)=e by omega] at hcard
  have hk := Nat.factorization_choose' (n:=m) (k:=m) hp hlog
  have hc : e ≤ m.centralBinom.factorization p := by
    change e ≤ ((2*m).choose m).factorization p
    rwa [two_mul, hk]
  have he : e ≤ m.factorization p :=
    (hp.pow_dvd_iff_le_factorization hm.ne').mp (dvd_mul_right Q u)
  have hb := valuation_plus_carries_le_log hp hm
  rw [two_mul] at hb
  omega

end Erdos396.LocalCarries
