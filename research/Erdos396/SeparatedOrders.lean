module

public import OrderWindows

public section

namespace Erdos396.LocalCarries

private theorem positive_inverse {A B : ℕ} (hA : 0<A) (hB : 0<B) (co : A.Coprime B) :
    ∃ x y : ℕ, A*x+1=B*y := by
  have eqv := Nat.ModEq.pow_totient co.symm
  have htot := Nat.totient_pos.mpr hA
  have hb : 1≤B^A.totient := Nat.one_le_pow _ _ hB
  obtain ⟨x,hx⟩ := (Nat.modEq_iff_dvd' hb).mp eqv.symm
  obtain ⟨y,hy⟩ := dvd_pow_self B htot.ne'
  exact ⟨x,y,by omega⟩

/-- Retain coprimality in the inductive Balog–Wooley power-pattern
construction. The labels can all avoid any given modulus. Their prime
divisors belong to disjoint lists at distinct offsets. -/
theorem separated_power_pattern (C M L : ℕ) (hM : 0<M) :
    ∃ D R : ℕ, ∃ f : ℕ→ℕ, 0<D ∧ 0<R ∧ R.Coprime M ∧
      (∀ s : ℕ, 0<s → s≤L → 0<f s ∧ f s∣R ∧ C*(f s).totient≤f s ∧
        ∃ v : ℕ, D=s*v^(f s)) ∧
      ∀ s d : ℕ, 0<s → s<d → d≤L → (f s).Coprime (f d) := by
  induction L with
  | zero =>
    exact ⟨1,1,fun _ => 1,by decide,by decide,by simp,by omega,by omega⟩
  | succ L ih =>
    obtain ⟨D,R,f,hD,hR,avoid,old,disjoint⟩ := ih
    obtain ⟨r,hr,co,ratio⟩ := OMA.PrimorialScreen.PowerPattern.new_block C (R*M)
      (Nat.mul_pos hR hM)
    obtain ⟨previous,fresh⟩ := Nat.coprime_mul_iff_right.mp co
    obtain ⟨x,y,xy⟩ := positive_inverse hR hr previous.symm
    obtain ⟨v,w,vw⟩ := positive_inverse hr hR previous
    let N := D^(R*x+1)*(L+1)^(r*v+1)
    have left : N = D*(D^x*(L+1)^w)^R := by
      dsimp only [N]
      rw [vw,pow_succ,Nat.mul_comm R x,pow_mul,Nat.mul_comm R w,pow_mul,mul_pow]
      ring
    have right : N = (L+1)*(D^y*(L+1)^v)^r := by
      dsimp only [N]
      rw [xy,pow_succ,Nat.mul_comm r y,pow_mul,Nat.mul_comm r v,pow_mul,mul_pow]
      ring
    let g (s : ℕ) := if s=L+1 then r else f s
    refine ⟨N,R*r,g,by dsimp [N]; positivity,Nat.mul_pos hR hr,
      Nat.coprime_mul_iff_left.mpr ⟨avoid,fresh⟩,?_,?_⟩
    · intro s hs hsL
      by_cases last : s=L+1
      · subst s
        simpa only [g,if_pos rfl] using
          (show 0<r ∧ r∣R*r ∧ C*r.totient≤r ∧ ∃ v' : ℕ, N=(L+1)*v'^r from
            ⟨hr,dvd_mul_left r R,ratio,D^y*(L+1)^v,right⟩)
      · obtain ⟨hb,hbR,ratio',s',eq⟩ := old s hs (by omega)
        simp only [g,if_neg last]
        obtain ⟨z,hz⟩ := hbR
        refine ⟨hb,(show f s∣R from ⟨z,hz⟩).trans (dvd_mul_right R r),ratio',
          s'*(D^x*(L+1)^w)^z,?_⟩
        calc
          N = D*(D^x*(L+1)^w)^R := left
          _ = (s*s'^(f s))*(D^x*(L+1)^w)^(z*(f s)) := by rw [eq,hz,Nat.mul_comm (f s) z]
          _ = s*(s'*(D^x*(L+1)^w)^z)^(f s) := by rw [pow_mul,mul_pow]; ring
    · intro s d hs hsd hd
      have hsold : s ≠ L+1 := by omega
      by_cases hdlast : d=L+1
      · simp only [g,if_neg hsold,if_pos hdlast]
        exact Nat.Coprime.of_dvd_left (old s hs (by omega)).2.1 previous.symm
      · simpa only [g,if_neg hsold,if_neg hdlast] using disjoint s d hs hsd (by omega)

/-- On one progression of windows, each primary part which is too large for
the site label forces a prime divisor of p−1 from that site's own label.
The allowed lists are disjoint, and every prime in each list exceeds Z. -/
theorem separated_order_windows (L u B T Q Z : ℕ) (hQ : 0<Q) :
    ∃ D R : ℕ, ∃ f : ℕ→ℕ, 0<D ∧ 0<R ∧ R.Coprime Z.factorial ∧
      (∀ s d : ℕ, 0<s → s<d → d≤L → (f s).Coprime (f d)) ∧
      (∀ s : ℕ, 0<s → s≤L → 0<f s ∧ f s∣R ∧ 2*(u+1)*(f s).totient≤f s) ∧
      ∀ t>0, let X := D*t^R
        L+1≤X ∧ R∣X ∧ Q∣X ∧
        ∀ s : ℕ, 0<s → s≤L → ∀ p : ℕ, p.Prime →
          (p≤B → (X-s).factorization p + T ≤ (X-s).centralBinom.factorization p) ∧
          (L<p → p∣X-s → (p^((X-s).factorization p))^u≤X-s ∧
            (X≤(p^((X-s).factorization p))^(f s) →
              ∃ ell : ℕ, ell.Prime ∧ Z<ell ∧ ell∣f s ∧ ell∣p-1)) := by
  obtain ⟨F,R,f,hF,hR,rough,pat,separate⟩ :=
    separated_power_pattern (2*(u+1)) Z.factorial L (Nat.factorial_pos _)
  obtain ⟨D,hD,hlocal,reshape⟩ := dilate_power_pattern hF hR L B T Q hQ
  refine ⟨D,R,f,hD,hR,rough,separate,?_,?_⟩
  · intro s hs hsL
    exact ⟨(pat s hs hsL).1,(pat s hs hsL).2.1,(pat s hs hsL).2.2.1⟩
  · intro t ht
    obtain ⟨hx,hRX,hQX,hsmall⟩ := hlocal t ht
    refine ⟨hx,hRX,hQX,?_⟩
    intro s hs hsL p hp
    refine ⟨hsmall s hs hsL p hp,?_⟩
    intro hpl hit
    let X := D*t^R
    obtain ⟨hr,hrR,hrat,v,form⟩ := pat s hs hsL
    obtain ⟨y,hy,shape⟩ := reshape s (f s) v hr hrR form t ht
    have decomp : X-s = s*(y^(f s)-1) := by change D*t^R-s=_; rw [shape,Nat.mul_sub,Nat.mul_one]
    have hps : ¬p∣s := Nat.not_dvd_of_pos_of_lt hs (by omega)
    have hrp : ¬p∣f s := by
      intro h
      have sum := ((h.trans hrR).trans hRX)
      have hle : s≤X := by change L+1≤X at hx; omega
      have hd : p∣(X-s)+s := (Nat.sub_add_cancel hle).symm ▸ sum
      exact hps ((Nat.dvd_add_iff_right hit).mpr hd)
    constructor
    · have hb := OMA.PrimorialScreen.primary_bound s y (f s) u p hs (by omega) hy hr hp
        hrp hrat (decomp ▸ hit)
      change (p^((X-s).factorization p))^u≤X-s
      rw [decomp,←pow_mul,Nat.mul_comm]
      exact Nat.pow_le_of_le_log (by rw [←decomp]; change L+1≤X at hx; omega) hb
    · intro large
      obtain ⟨ell,hprime,hrtag,share,hdiv⟩ :=
        large_primary_needs_shared_divisor hp hs (by omega) hy hr hrR hRX shape hit large
      refine ⟨ell,hprime,?_,hrtag,hdiv⟩
      by_contra! leq
      have hellco : ell.Coprime Z.factorial := Nat.Coprime.of_dvd_left share rough
      exact (hprime.coprime_iff_not_dvd.mp hellco) (Nat.dvd_factorial hprime.pos leq)

end Erdos396.LocalCarries
