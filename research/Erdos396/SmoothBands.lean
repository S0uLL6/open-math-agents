module

public import MultiplierRemoval
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

public section

namespace Erdos396.LocalCarries

open Finset

/-- The first v_p(m) carry levels are unavailable when m is doubled. -/
theorem valuation_plus_carries_le_log {p m : ℕ} (hp : p.Prime) (hm : 0 < m) :
    m.factorization p + m.centralBinom.factorization p ≤ Nat.log p (2*m) := by
  let e := m.factorization p
  let l := Nat.log p (2*m)
  have hd : p^e ∣ m := (hp.pow_dvd_iff_le_factorization hm.ne').mpr (by rfl)
  have he : e ≤ l := Nat.le_log_of_pow_le hp.one_lt ((Nat.le_of_dvd hm hd).trans (by omega))
  have hsub : ((Ico 1 (l+1)).filter (fun i => p^i ≤ m%p^i + m%p^i)) ⊆ Ico (e+1) (l+1) := by
    intro i hi
    obtain ⟨hi, hc⟩ := mem_filter.mp hi
    refine mem_Ico.mpr ⟨?_, (mem_Ico.mp hi).2⟩
    by_contra! h
    have hv := Nat.mod_eq_zero_of_dvd ((pow_dvd_pow p (by omega : i ≤ e)).trans hd)
    rw [hv] at hc
    have := pow_pos hp.pos i
    omega
  have hc := card_le_card hsub
  rw [Nat.card_Ico] at hc
  have hlog : Nat.log p (m+m) < l+1 := by dsimp [l]; rw [two_mul]; omega
  have hk := Nat.factorization_choose' (n:=m) (k:=m) hp hlog
  change e + (Nat.choose (2*m) m).factorization p ≤ l
  rw [two_mul, hk]
  omega

/-- Every prime power dividing an ordinary successful site is square-root
smooth, counting the entire p-primary part. -/
theorem prime_power_smooth_at_site {p m e : ℕ} (hp : p.Prime) (hm : 0 < m)
    (he : p^e ∣ m) (hgood : m ∣ m.centralBinom) : (p^e)^2 ≤ 2*m := by
  have h1 := (hp.pow_dvd_iff_le_factorization hm.ne').mp he
  have h2 := (Nat.factorization_le_iff_dvd hm.ne' (Nat.centralBinom_ne_zero m)).mpr hgood p
  have h3 := valuation_plus_carries_le_log hp hm
  rw [← pow_mul]
  apply Nat.pow_le_of_le_log (by omega)
  omega

/-- For an odd prime, the sharp integer smoothness bound has an extra p^e
term because 2m/p^e is even whereas p^e is odd. -/
theorem sharp_odd_prime_power_bound {p m e : ℕ} (hp : p.Prime) (hodd : Odd p)
    (hm : 0 < m) (he : p^e ∣ m) (hgood : m ∣ m.centralBinom) :
    p^e * (p^e+1) ≤ 2*m := by
  have hsq := prime_power_smooth_at_site hp hm he hgood
  obtain ⟨u, hu⟩ := he
  have hp0 := pow_pos hp.pos e
  have hru : p^e ≤ 2*u := by
    apply Nat.le_of_mul_le_mul_left (a:=p^e)
    · calc
        _ = (p^e)^2 := (pow_two _).symm
        _ ≤ 2*m := hsq
        _ = p^e*(2*u) := by rw [hu]; ac_rfl
    · exact hp0
  obtain ⟨z, hz⟩ := hodd.pow (n:=e)
  have hplus : p^e+1 ≤ 2*u := by omega
  calc
    _ ≤ p^e*(2*u) := Nat.mul_le_mul_left _ hplus
    _ = 2*m := by rw [hu]; ac_rfl

/-- Above the cube root, a prime dividing m has exactly one possible carry
in binom(2m,m). Its valuation is the parity of one integer quotient. -/
theorem top_band_valuation {p m : ℕ} (hp : p.Prime) (hpm : p ∣ m)
    (hband : 2*m < p^3) : m.centralBinom.factorization p = (2*m / p^2) % 2 := by
  have hlog : Nat.log p (m+m) < 3 := Nat.log_lt_of_lt_pow' (by decide) (by omega)
  rw [Nat.centralBinom, two_mul, Nat.factorization_choose' hp hlog]
  have hset : Ico 1 3 = ({1,2} : Finset ℕ) := by decide
  rw [hset, Nat.add_div (pow_pos hp.pos 2)]
  have hzero := Nat.mod_eq_zero_of_dvd hpm
  by_cases h : p^2 ≤ m % p^2 + m % p^2
  · simp [Finset.filter_insert, Finset.filter_singleton, hp.ne_zero, h, hzero]
    omega
  · simp [Finset.filter_insert, Finset.filter_singleton, hp.ne_zero, h, hzero]
    omega

/-- A short forward shift does not change the quotient by p² when its initial
point is a multiple of p. -/
theorem short_shift_square_quotient {x p d : ℕ} (hpx : p ∣ x) (hd : d < p) :
    (x+d)/p^2 = x/p^2 := by
  obtain ⟨z, rfl⟩ := hpx
  have hp : 0 < p := by omega
  rw [pow_two, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
    Nat.mul_add_div hp, Nat.div_eq_of_lt hd, Nat.add_zero, Nat.mul_div_cancel_left _ hp]

/-- At every site m in a window ending at n, every prime in the upper band
can be tested against n itself, using the same forbidden annuli for the
whole window. -/
theorem top_band_at_right_endpoint {p m n : ℕ} (hp : p.Prime) (hpm : p ∣ m)
    (hmn : m ≤ n) (hshort : 2*(n-m) < p) (hband : 2*n < p^3) :
    m.centralBinom.factorization p = (2*n / p^2) % 2 := by
  rw [top_band_valuation hp hpm (by omega)]
  have hd := short_shift_square_quotient (x:=2*m) (hpm.trans (dvd_mul_left m 2)) hshort
  rw [show 2*m+2*(n-m) = 2*n by omega] at hd
  exact congrArg (fun z => z % 2) hd.symm

/-- Smoothness plus a genuine exclusion below the square root. The class
with floor(2n/p²)=2 cannot divide a successful site anywhere in the window. -/
theorem forbidden_second_annulus {p m n : ℕ} (hp : p.Prime) (hmn : m ≤ n)
    (hshort : 2*(n-m) < p) (hband : 2*n < p^3)
    (hlo : 2*p^2 ≤ 2*n) (hhi : 2*n < 3*p^2) (hgood : m ∣ m.centralBinom) :
    ¬p ∣ m := by
  intro hpm
  have hv := top_band_at_right_endpoint hp hpm hmn hshort hband
  have hq : 2*n / p^2 = 2 := by
    apply (Nat.div_eq_iff (pow_pos hp.pos 2)).mpr
    exact ⟨hlo, by omega⟩
  rw [hq] at hv
  have hpd := hpm.trans hgood
  have hp1 := (hp.dvd_iff_one_le_factorization (Nat.centralBinom_ne_zero m)).mp hpd
  omega

end Erdos396.LocalCarries
