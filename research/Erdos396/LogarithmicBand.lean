module

public import OrderWindows
public import Mathlib.NumberTheory.Primorial

public section

namespace Erdos396.LocalCarries

/-- After removing each offset s, the residual cofactors are pairwise coprime,
since their prime factors exceed the length of the window. -/
private theorem residuals_coprime {X L B : ℕ} (z : ℕ→ℕ) (hXL : L<X) (hLB : L≤B)
    (shape : ∀ s, 0<s → s≤L → X-s=s*z s)
    (rough : ∀ s, 0<s → s≤L → ∀ p, p.Prime → p∣z s → B<p) :
    ∀ s d : ℕ, 0<s → s<d → d≤L → (z s).Coprime (z d) := by
  intro s d hs lt hd
  by_contra bad
  obtain ⟨p,hp,hps,hpd⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
  have gap := rough s hs (by omega) p hp hps
  have ps : p∣X-s := (shape s hs (by omega)) ▸ (hps.trans (dvd_mul_left (z s) s))
  have pd : p∣X-d := (shape d (by omega) hd) ▸ (hpd.trans (dvd_mul_left (z d) d))
  have diff := Nat.dvd_sub ps pd
  rw [show X-s-(X-d)=d-s by omega] at diff
  exact (Nat.not_dvd_of_pos_of_lt (by omega : 0<d-s) (by omega : d-s<p)) diff

/-- Unbounded windows have no prime divisors in the range between L and a
growing B, with B at least a fixed multiple of log X. More strongly,
after division by the offset s, every entire prime-power factor of the
residual cofactor lies above B and has u-th power at most that cofactor. -/
theorem logarithmic_residual_windows (L u T Q : ℕ) (hQ : 0<Q) :
    ∃ C B₀ : ℕ, 0<C ∧ ∀ B≥B₀, ∃ X : ℕ, ∃ z : ℕ→ℕ,
      L≤B ∧ 2^B≤X ∧ X≤2^(C*B) ∧ L<X ∧ Q∣X ∧
      (∀ s, 0<s → s≤L → 1<z s ∧ X-s=s*z s ∧
        (∀ p : ℕ, p.Prime → p≤L →
          (X-s).factorization p + T ≤ (X-s).centralBinom.factorization p) ∧
        ∀ p : ℕ, p.Prime → p∣z s → B<p ∧ (p^((z s).factorization p))^u≤z s) ∧
      ∀ s d : ℕ, 0<s → s<d → d≤L → (z s).Coprime (z d) := by
  obtain ⟨D,R,hD,hR,local',patterns⟩ := fixed_site_exponents L u L T (Q*L.factorial)
    (Nat.mul_pos hQ (Nat.factorial_pos _))
  have base : Q*L.factorial∣D := by simpa using (local' 1 (by decide)).2.2.1
  refine ⟨1+3*R,max D L,by omega,?_⟩
  intro B hB
  have hDB : D≤B := (le_max_left ..).trans hB
  have hLB : L≤B := (le_max_right ..).trans hB
  let t := 2^B*primorial B
  have ht : 0<t := Nat.mul_pos (pow_pos (by decide : 0<2) _) (primorial_pos _)
  let X := D*t^R
  let z (s : ℕ) := X/s-1
  have hXt := (local' t ht)
  change L+1≤X ∧ R∣X ∧ Q*L.factorial∣X ∧ _ at hXt
  have hXL := hXt.1
  have hlow : 2^B≤X := calc
    2^B ≤ t := Nat.le_mul_of_pos_right _ (primorial_pos _)
    _ ≤ t^R := by simpa only [pow_one] using Nat.pow_le_pow_right ht hR
    _ ≤ X := Nat.le_mul_of_pos_left _ hD
  have htUpper : t≤2^(3*B) := calc
    t ≤ 2^B*4^B := Nat.mul_le_mul_left _ (primorial_le_four_pow _)
    _ = 2^(3*B) := by rw [show (4:ℕ)=2^2 by decide,←pow_mul,←pow_add]; congr 1; omega
  have hupper : X≤2^((1+3*R)*B) := calc
    X ≤ 2^B*(2^(3*B))^R := Nat.mul_le_mul
      (D.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) hDB))
      (Nat.pow_le_pow_left htUpper _)
    _ = 2^((1+3*R)*B) := by rw [←pow_mul,←pow_add]; congr 1; ring
  have info (s : ℕ) (hs : 0<s) (hsL : s≤L) :
      1<z s ∧ X-s=s*z s ∧
      ∀ p : ℕ, p.Prime → p∣z s → B<p ∧ (p^((z s).factorization p))^u≤z s := by
    obtain ⟨r,hr,hrR,ratio,form⟩ := patterns s hs hsL
    obtain ⟨y,hy,hform⟩ := form t ht
    have hphi := Nat.totient_pos.mpr hr
    have hr2 : 2≤r := by nlinarith
    have hy1 : 4≤y^r := (Nat.pow_le_pow_left hy 2).trans (Nat.pow_le_pow_right (by omega) hr2)
    have hz : z s=y^r-1 := by dsimp only [z,X]; rw [hform,Nat.mul_div_cancel_left _ hs]
    have hsite : X-s=s*z s := by
      change D*t^R-s=_; rw [hform,hz,Nat.mul_sub,Nat.mul_one]
    refine ⟨by omega,hsite,?_⟩
    intro p hp divides
    have hrough : B<p := by
      by_contra! hpB
      have hpT : p∣t := (hp.dvd_primorial_iff.mpr hpB).trans (dvd_mul_left (primorial B) (2^B))
      have hsD := ((Nat.dvd_factorial hs hsL).trans (dvd_mul_left L.factorial Q)).trans base
      obtain ⟨k,hk⟩ := hsD
      have has : X/s=k*t^R := by
        change D*t^R/s=_; rw [hk,Nat.mul_assoc,Nat.mul_div_cancel_left _ hs]
      have hquot : p∣X/s := has ▸ (hpT.trans (dvd_pow_self t hR.ne')).trans (dvd_mul_left (t^R) k)
      have qpos : 0<X/s := by dsimp only [X]; rw [hform,Nat.mul_div_cancel_left _ hs]; omega
      have add1 : z s+1=X/s := by dsimp only [z]; omega
      exact hp.not_dvd_one ((Nat.dvd_add_iff_right divides).mpr (add1 ▸ hquot))
    refine ⟨hrough,?_⟩
    have hrp : ¬p∣r := by
      intro h
      have hsum : p∣(X-s)+s := (Nat.sub_add_cancel (by omega : s≤X)).symm ▸
        ((h.trans hrR).trans hXt.2.1)
      have hm : p∣X-s := hsite ▸ divides.trans (dvd_mul_left (z s) s)
      exact (Nat.not_dvd_of_pos_of_lt hs (by omega : s<p)) ((Nat.dvd_add_iff_right hm).mpr hsum)
    have hit : p∣1*(y^r-1) := by simpa only [Nat.one_mul,←hz] using divides
    have hb := OMA.PrimorialScreen.primary_bound 1 y r u p (by decide) hp.one_lt hy hr hp hrp ratio hit
    simp only [Nat.one_mul,←hz] at hb
    rw [←pow_mul,Nat.mul_comm]
    exact Nat.pow_le_of_le_log (by omega : z s≠0) hb
  refine ⟨X,z,hLB,hlow,hupper,by omega,(dvd_mul_right Q _).trans hXt.2.2.1,?_,?_⟩
  · intro s hs hsL
    obtain ⟨pos,shape,large⟩ := info s hs hsL
    exact ⟨pos,shape,hXt.2.2.2 s hs hsL,large⟩
  · apply residuals_coprime z (by omega : L<X) hLB
    · exact fun s hs hsL => (info s hs hsL).2.1
    · exact fun s hs hsL p hp hd => ((info s hs hsL).2.2 p hp hd).1

end Erdos396.LocalCarries
