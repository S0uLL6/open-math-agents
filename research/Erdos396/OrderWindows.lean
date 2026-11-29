module

public import RootOrder

public section

namespace Erdos396.LocalCarries

/-- An arbitrary system of exact power shapes can be dilated once so that
all its sites also have prescribed small-prime carry surpluses. -/
theorem dilate_power_pattern {F R : ℕ} (hF : 0<F) (hR : 0<R)
    (L B T Q : ℕ) (hQ : 0<Q) :
    ∃ D : ℕ, 0<D ∧
      (∀ t>0, let X := D*t^R
        L+1≤X ∧ R∣X ∧ Q∣X ∧
        ∀ s, 0<s → s≤L → ∀ p : ℕ, p.Prime → p≤B →
          (X-s).factorization p + T ≤ (X-s).centralBinom.factorization p) ∧
      ∀ s r v : ℕ, 0<r → r∣R → F=s*v^r →
        ∀ t>0, ∃ y : ℕ, 2≤y ∧ D*t^R=s*y^r := by
  let E := L+(L+T)+1
  let V := Q*B.factorial^E
  let K := (L+2)*(R*V)
  let D := F*K^R
  have hV : 0<V := Nat.mul_pos hQ (pow_pos (Nat.factorial_pos _) _)
  have hKL : L+2≤K := Nat.le_mul_of_pos_right _ (Nat.mul_pos hR hV)
  have hK : 0<K := by omega
  have hD : 0<D := Nat.mul_pos hF (pow_pos hK _)
  have hdK : K∣D := (dvd_pow_self K hR.ne').trans (dvd_mul_left (K^R) F)
  have hdR : R∣K := (dvd_mul_right R V).trans (dvd_mul_left (R*V) (L+2))
  have hdV : V∣K := (dvd_mul_left V R).trans (dvd_mul_left (R*V) (L+2))
  refine ⟨D,hD,?_,?_⟩
  · intro t ht
    let X := D*t^R
    have hDX : D∣X := dvd_mul_right D (t^R)
    have hKX := hdK.trans hDX
    have hpos : 0<X := Nat.mul_pos hD (pow_pos ht _)
    have hle := Nat.le_of_dvd hpos hKX
    refine ⟨by omega,hdR.trans hKX,((dvd_mul_right Q _).trans hdV).trans hKX,?_⟩
    intro s hs hsL p hp hpB
    apply surplus_before_multiple (by omega : 0<X-s) hp hs hsL
    rw [Nat.sub_add_cancel (by omega : s≤X)]
    exact (pow_dvd_pow_of_dvd (Nat.dvd_factorial hp.pos hpB) E).trans
      (((dvd_mul_left (B.factorial^E) Q).trans hdV).trans hKX)
  · intro s r v hr hrR hFform
    obtain ⟨j,hj⟩ := hrR
    have hjpos : 0<j := by
      by_contra! hn
      have he : j=0 := by omega
      rw [he,Nat.mul_zero] at hj
      omega
    have hv : 0<v := by
      by_contra! hn
      have he : v=0 := by omega
      rw [he,zero_pow hr.ne',Nat.mul_zero] at hFform
      omega
    intro t ht
    let w := (K*t)^j
    have hkt : 2≤K*t := (by omega : 2≤K).trans (Nat.le_mul_of_pos_right _ ht)
    have hw : 2≤w := by
      have := Nat.pow_le_pow_right (by omega : 0<K*t) hjpos
      simpa only [pow_one] using hkt.trans (by simpa only [pow_one] using this)
    refine ⟨v*w, hw.trans (Nat.le_mul_of_pos_left _ hv), ?_⟩
    calc
      D*t^R = F*(K^R*t^R) := Nat.mul_assoc ..
      _ = F*(K*t)^R := congrArg (F*·) (mul_pow K t R).symm
      _ = (s*v^r)*((K*t)^j)^r := by rw [hFform,hj,←pow_mul,Nat.mul_comm j r]
      _ = s*(v^r*w^r) := Nat.mul_assoc ..
      _ = s*(v*w)^r := congrArg (s*·) (mul_pow v w r).symm

/-- Retain the common exponent and the per-site root exponents before taking
the small-prime dilation. Each site has a fixed exponent valid for every t
along the same progression. -/
theorem fixed_site_exponents (L u B T Q : ℕ) (hQ : 0<Q) :
    ∃ D R : ℕ, 0<D ∧ 0<R ∧
      (∀ t>0, let X := D*t^R
        L+1≤X ∧ R∣X ∧ Q∣X ∧
        ∀ s, 0<s → s≤L → ∀ p : ℕ, p.Prime → p≤B →
          (X-s).factorization p + T ≤ (X-s).centralBinom.factorization p) ∧
      (∀ s, 0<s → s≤L → ∃ r : ℕ, 0<r ∧ r∣R ∧ 2*(u+1)*r.totient≤r ∧
        ∀ t>0, ∃ y : ℕ, 2≤y ∧ D*t^R = s*y^r) := by
  obtain ⟨F,R,hF,hR,pat⟩ := OMA.PrimorialScreen.PowerPattern.power_pattern (2*(u+1))
    (OMA.PrimorialScreen.PowerPattern.new_block (2*(u+1))) L
  obtain ⟨D,hD,hlocal,reshape⟩ := dilate_power_pattern hF hR L B T Q hQ
  refine ⟨D,R,hD,hR,hlocal,?_⟩
  intro s hs hsL
  obtain ⟨r,v,hr,hrR,hrat,hFform⟩ := pat s hs hsL
  exact ⟨r,hr,hrR,hrat,reshape s r v hr hrR hFform⟩

/-- At a site of fixed exponent r, a primary part P with Pʳ≥X is confined
to primes p≡1 modulo a nontrivial divisor of r, hence of the common R.
This is a residue restriction shared across the whole polynomial family. -/
theorem large_primary_needs_shared_divisor {X s y r R p : ℕ}
    (hp : p.Prime) (hs : 0<s) (hsp : s<p) (hy : 2≤y) (hr : 0<r)
    (hrR : r∣R) (hRX : R∣X) (hshape : X=s*y^r) (hit : p∣X-s)
    (hlarge : X ≤ (p^((X-s).factorization p))^r) :
    ∃ ell : ℕ, ell.Prime ∧ ell∣r ∧ ell∣R ∧ ell∣p-1 := by
  have hpow : 1<y^r := Nat.one_lt_pow hr.ne' (by omega)
  have hform : X-s=s*(y^r-1) := by rw [hshape,Nat.mul_sub,Nat.mul_one]
  have hpos : 0<y^r-1 := by omega
  have hps : ¬p∣s := Nat.not_dvd_of_pos_of_lt hs hsp
  have hd := (hp.dvd_mul.mp (hform ▸ hit)).resolve_left hps
  have hpr : ¬p∣r := by
    intro h
    have hX := ((h.trans hrR).trans hRX)
    have hle : s≤X := by
      rw [hshape]; exact Nat.le_mul_of_pos_right _ (by omega)
    have has : p∣(X-s)+s := (Nat.sub_add_cancel hle).symm ▸ hX
    exact hps ((Nat.dvd_add_iff_right hit).mpr has)
  obtain ⟨i,hir,hip,_,_,hone⟩ := order_sensitive_primary_bound hp hy hr hpr hd
  have hiv : i≠1 := by
    intro he
    have hl := Nat.le_of_dvd (by omega : 0<y-1) (hone he)
    have hfac : (X-s).factorization p = (y^r-1).factorization p := by
      rw [hform,Nat.factorization_mul hs.ne' hpos.ne',Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd hps,Nat.zero_add]
    rw [hfac] at hlarge
    have hlt := Nat.pow_lt_pow_left (by omega :
      p^((y^r-1).factorization p)<y) hr.ne'
    have hyX : y^r≤X := by rw [hshape]; exact Nat.le_mul_of_pos_left _ hs
    omega
  obtain ⟨ell,hell,hdell⟩ := Nat.exists_prime_and_dvd hiv
  exact ⟨ell,hell,hdell.trans hir,(hdell.trans hir).trans hrR,hdell.trans hip⟩

end Erdos396.LocalCarries
