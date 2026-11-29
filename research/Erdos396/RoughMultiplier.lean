module

public import LogarithmicBand

public section

namespace Erdos396.LocalCarries

open Finset

/-- Uniform control of full primary parts forces many distinct prime factors. -/
theorem omega_of_primary_bound {z u : ℕ} (hz : 1<z)
    (smooth : ∀ p : ℕ, p.Prime → p∣z → (p^(z.factorization p))^u≤z) :
    u≤z.primeFactors.card := by
  have total := Nat.prod_primeFactors_pow_factorization (by omega : z≠0)
  have prodle := Finset.prod_le_prod' (s:=z.primeFactors) (g:=fun _ => z)
    (fun p hp => smooth p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp))
  rw [Finset.prod_const,Finset.prod_pow,←total] at prodle
  by_contra! bad
  exact (Nat.not_lt_of_ge prodle) (Nat.pow_lt_pow_right hz bad)

/-- A multiplier repairing a failure must itself have a prime inside the
two-sided residual range. The exponent in the cutoff is the entire primary
part of the site, not just the prime. -/
theorem repair_requires_band_prime {m s z L B d u : ℕ}
    (hs : 0<s) (hsL : s≤L) (hz : 0<z) (form : m=s*z) (hd : 0<d)
    (small : ∀ p : ℕ, p.Prime → p≤L → m.factorization p≤m.centralBinom.factorization p)
    (band : ∀ p : ℕ, p.Prime → p∣z → B<p ∧ (p^(z.factorization p))^u≤z)
    (failure : ¬m∣m.centralBinom) (repaired : m∣d*m.centralBinom) :
    ∃ p : ℕ, p.Prime ∧ p∣d ∧ B<p ∧ (p^(m.factorization p))^u≤z ∧
      m.centralBinom.factorization p<m.factorization p := by
  have hm : 0<m := form ▸ Nat.mul_pos hs hz
  have missing : ¬∀ p : ℕ, m.factorization p≤m.centralBinom.factorization p :=
    fun all => failure ((Nat.factorization_le_iff_dvd hm.ne' (Nat.centralBinom_ne_zero m)).mp all)
  obtain ⟨p,hpFail⟩ := Classical.not_forall.mp missing
  have hdef := Nat.lt_of_not_ge hpFail
  have hp : p.Prime := by
    by_contra bad
    rw [Nat.factorization_eq_zero_of_not_prime m bad] at hdef
    omega
  have hlarge : L<p := Nat.lt_of_not_ge (fun h => hpFail (small p hp h))
  have hps : ¬p∣s := Nat.not_dvd_of_pos_of_lt hs (by omega)
  have hfac : m.factorization p=z.factorization p := by
    rw [form,Nat.factorization_mul hs.ne' hz.ne',Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hps,Nat.zero_add]
  have hit := (hp.dvd_iff_one_le_factorization hz.ne').mpr
    (by omega : 1≤z.factorization p)
  obtain ⟨hB,limit⟩ := band p hp hit
  have val := (Nat.factorization_le_iff_dvd hm.ne' (Nat.mul_ne_zero hd.ne'
    (Nat.centralBinom_ne_zero m))).mpr repaired p
  rw [Nat.factorization_mul hd.ne' (Nat.centralBinom_ne_zero m),Finsupp.add_apply] at val
  exact ⟨p,hp,(hp.dvd_iff_one_le_factorization hd.ne').mpr (by omega),hB,hfac ▸ limit,hdef⟩

/-- In every such window, a multiplier with no prime in the intermediate
band cannot repair even a single failing site. All small multipliers are
included. Each reduced cofactor has at least u distinct prime divisors. -/
theorem logarithmic_multiplier_windows (L u Q : ℕ) (hQ : 0<Q) :
    ∃ C B₀ : ℕ, 0<C ∧ ∀ B≥B₀, ∃ X : ℕ, ∃ z : ℕ→ℕ,
      2^B≤X ∧ X≤2^(C*B) ∧ L<X ∧ Q∣X ∧
      ∀ s : ℕ, 0<s → s≤L → X-s=s*z s ∧ u≤(z s).primeFactors.card ∧
      ∀ d : ℕ, 0<d → (∀ p : ℕ, p.Prime → p∣d → p≤B ∨ X<p^u) →
        (X-s∣d*(X-s).centralBinom ↔ X-s∣(X-s).centralBinom) := by
  obtain ⟨C,B₀,hC,family⟩ := logarithmic_residual_windows L u 0 Q hQ
  refine ⟨C,B₀,hC,?_⟩
  intro B hb
  obtain ⟨X,z,_,low,upper,far,modulus,sites,_⟩ := family B hb
  refine ⟨X,z,low,upper,far,modulus,?_⟩
  intro s hs hsL
  obtain ⟨hz,shape,small,band⟩ := sites s hs hsL
  refine ⟨shape,omega_of_primary_bound hz (fun p hp h => (band p hp h).2),?_⟩
  intro d hd spectrum
  refine ⟨?_,fun hb => hb.trans (dvd_mul_left _ d)⟩
  intro fixed
  by_contra fail
  obtain ⟨p,hp,hpd,hb,hprimary,hdef⟩ :=
    repair_requires_band_prime hs hsL (by omega : 0<z s) shape hd
      (by simpa using small) band fail fixed
  rcases spectrum p hp hpd with hlow | hlarge
  · omega
  · have hp1 : p≤p^((X-s).factorization p) := by
      simpa only [pow_one] using Nat.pow_le_pow_right hp.pos (by omega : 1≤(X-s).factorization p)
    have hzle := (Nat.le_mul_of_pos_left (z s) hs).trans (shape.symm.le.trans (Nat.sub_le _ _))
    exact (Nat.not_le_of_lt hlarge) (((Nat.pow_le_pow_left hp1 u).trans hprimary).trans hzle)

end Erdos396.LocalCarries
