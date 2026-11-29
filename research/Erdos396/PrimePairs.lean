module

public import SmoothBands

public section

namespace Erdos396.LocalCarries

/-- A base-p carry across p² suffices, irrespective of higher digits. -/
theorem dvd_of_square_level_carry {m p : ℕ} (hp : p.Prime)
    (hh : p^2 ≤ m % p^2 + m % p^2) : p ∣ m.centralBinom := by
  let b := max 3 (Nat.log p (m + m) + 1)
  have hlog : Nat.log p (m + m) < b := by dsimp [b]; omega
  apply (hp.dvd_iff_one_le_factorization (Nat.centralBinom_ne_zero m)).mpr
  rw [Nat.centralBinom, two_mul, Nat.factorization_choose' hp hlog]
  apply Finset.card_pos.mpr
  exact ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by decide, by dsimp [b]; omega⟩, hh⟩⟩

private theorem mul_carry {p t : ℕ} (hp : p.Prime) (ht : p ≤ 2*(t%p)) :
    p ∣ (p*t).centralBinom := by
  apply dvd_of_square_level_carry hp
  rw [pow_two, Nat.mul_mod_mul_left, ← Nat.mul_add]
  exact Nat.mul_le_mul_left _ (by omega)

private theorem scaled_square_quotient (p k q : ℕ) (hp : 0 < p) :
    (2*(k*(p*q)) / p^2) = 2*k*q/p := by
  rw [show 2*(k*(p*q)) = p*(2*k*q) by ring, pow_two, ← Nat.div_div_eq_div_mul,
    Nat.mul_div_cancel_left _ hp]

/-- Two nearby large factors create a deterministic no-carry obstruction.
The second factor q can be composite. If its distance from p is less than
p/(2k), both base-p digits of kq lie below the carry threshold. -/
theorem close_factors_obstruction {p q k : ℕ} (hp : p.Prime) (hpq : p ≤ q)
    (hk : 2*k < p) (hnear : 2*k*(q-p) < p) :
    ¬p ∣ (k*(p*q)).centralBinom := by
  have hq : q = p+(q-p) := by omega
  have he : 2*k*q = (2*k)*p + 2*k*(q-p) := by
    conv_lhs => rw [hq]
    ring
  have hup : 2*k*q < (2*k+1)*p := by rw [he, Nat.add_mul, Nat.one_mul]; omega
  have hband : 2*(k*(p*q)) < p^3 := calc
    _ = p * (2*k*q) := by ring
    _ < p * ((2*k+1)*p) := Nat.mul_lt_mul_of_pos_left hup hp.pos
    _ ≤ p * (p*p) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
    _ = p^3 := by ring
  have hdiv : p ∣ k*(p*q) := (dvd_mul_right p q).trans (dvd_mul_left (p*q) k)
  have hv := top_band_valuation hp hdiv hband
  rw [scaled_square_quotient _ _ _ hp.pos, he,
    show 2*k*p = p*(2*k) by ac_rfl, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt hnear, Nat.add_zero] at hv
  intro hd
  have hh := (hp.dvd_iff_one_le_factorization (Nat.centralBinom_ne_zero _)).mp hd
  omega

/-- A complete classification for a product of two distinct primes p<q.
Square-root smoothness alone permits the smaller ratios q/p which the lower
inequality excludes. -/
theorem semiprime_site_iff {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hlt : p < q) :
    p*q ∣ (p*q).centralBinom ↔ 3*p ≤ 2*q ∧ q ≤ 2*p := by
  constructor
  · intro hgood
    have hlow : 3*p ≤ 2*q := by
      by_contra! bad
      have hgt : 2 < p := by have := hp.two_le; omega
      have hf := close_factors_obstruction (k:=1) hp hlt.le (by omega) (by omega)
      exact hf (by simpa using (dvd_mul_right p q).trans hgood)
    have hqpow : q^1 ∣ p*q := by simp
    have hs := prime_power_smooth_at_site hq (Nat.mul_pos hp.pos hq.pos) hqpow hgood
    have high : q ≤ 2*p := by
      apply Nat.le_of_mul_le_mul_left (a:=q)
      · simpa [pow_one, pow_two, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hs
      · exact hq.pos
    exact ⟨hlow, high⟩
  · rintro ⟨hlow, hhigh⟩
    have hless : q < 2*p := by
      by_contra! hge
      have heq : q=2*p := by omega
      exact Nat.not_prime_mul (by decide) hp.ne_one (heq ▸ hq)
    have hrem : q%p = q-p := by
      rw [Nat.mod_eq_sub_mod hlt.le, Nat.mod_eq_of_lt (by omega)]
    have hd1 := mul_carry (t:=q) hp (by rw [hrem]; omega)
    have hd2 := mul_carry (t:=p) hq (by rwa [Nat.mod_eq_of_lt hlt])
    rw [Nat.mul_comm q p] at hd2
    exact ((Nat.coprime_primes hp hq).mpr hlt.ne).mul_dvd_of_dvd_of_dvd hd1 hd2

end Erdos396.LocalCarries
