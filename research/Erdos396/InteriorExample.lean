module

public import OrderOneFailure

public section

namespace Erdos396.LocalCarries

/-- For any chosen position in a window, its exact cyclotomic power shape
can coexist with all the bounded-prime conditions at every position and a
simple middle prime at the chosen position with no carry. The cutoff B is
at least a constant multiple of log X. -/
theorem fixed_offset_interior_failure (L u T Q s : ℕ) (hQ : 0<Q) (hs : 0<s) (hsL : s≤L) :
    ∃ r C B₀ : ℕ, 0<r ∧ 2*(u+1)*r.totient≤r ∧ 0<C ∧
      ∀ B≥B₀, ∃ X y p : ℕ,
        L<X ∧ 2^B≤X ∧ X≤2^(C*B) ∧ X=s*y^r ∧ Q∣y ∧ r∣y ∧
        (∀ d : ℕ, 0<d → d≤L → ∀ q : ℕ, q.Prime → q≤B →
          (X-d).factorization q + T ≤ (X-d).centralBinom.factorization q) ∧
        (∀ q : ℕ, q.Prime → q∣y^r-1 → B<q ∧ (q^((y^r-1).factorization q))^u≤y^r-1) ∧
        p.Prime ∧ B<p ∧ y≡1 [MOD p] ∧ p^r<X ∧
        (X-s).factorization p=1 ∧ ¬p∣(X-s).centralBinom := by
  obtain ⟨r,hr,_,ratio⟩ := OMA.PrimorialScreen.PowerPattern.new_block (2*(u+1)) 1 (by decide)
  let E := L+(L+T)+1
  let A := 3+2*E
  let C := 1+(1+A*r+A)*r
  have hE : 0<E := by dsimp only [E]; omega
  refine ⟨r,C,max (max 2 L) (max (4*s) (r*Q)),hr,ratio,by dsimp [C]; positivity,?_⟩
  intro B hb
  have hLB : L≤B := (le_max_right 2 L).trans ((le_max_left ..).trans hb)
  have hSB : 4*s≤B := (le_max_left ..).trans ((le_max_right ..).trans hb)
  have hQB : r*Q≤B := (le_max_right ..).trans ((le_max_right ..).trans hb)
  have hB2 : 2≤B := (le_max_left 2 L).trans ((le_max_left ..).trans hb)
  let K := 2^B*((r*Q)*(primorial B)^E)
  have hpow : 0<2^B := pow_pos (by decide) _
  have hlow : 2^B≤K := Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.mul_pos hr hQ)
    (pow_pos (primorial_pos _) _))
  have hK : 2≤K := hB2.trans (B.lt_two_pow_self.le.trans hlow)
  obtain ⟨p,y,hp,pl,pu,kY,py,yup,congr,expo,bad⟩ := scaled_order_one_obstruction hs hr hK
  have kl : 1+K≤(1+K)^r := Nat.le_self_pow hr.ne' _
  have kg : K<p := by
    have := (Nat.le_mul_of_pos_left ((1+K)^r) (by omega : 0<2*s)).trans_lt pl
    omega
  have hy : 2≤y := hK.trans (Nat.le_of_dvd (by omega) kY)
  have yr1 : 1<y^r := Nat.one_lt_pow hr.ne' (by omega)
  let X := s*y^r
  have yX : y≤X := (Nat.le_self_pow hr.ne' y).trans (Nat.le_mul_of_pos_left _ hs)
  have hRQt : r*Q∣K := (dvd_mul_right _ ((primorial B)^E)).trans (dvd_mul_left _ (2^B))
  have rY := ((dvd_mul_right r Q).trans hRQt).trans kY
  have qY := ((dvd_mul_left Q r).trans hRQt).trans kY
  have pkL : (primorial B)^E∣K := (dvd_mul_left _ (r*Q)).trans (dvd_mul_left _ (2^B))
  have ydivX : y∣X := (dvd_pow_self y hr.ne').trans (dvd_mul_left (y^r) s)
  have power (q : ℕ) (hq : q.Prime) (le : q≤B) : q^E∣y :=
    ((pow_dvd_pow_of_dvd (hq.dvd_primorial_iff.mpr le) E).trans pkL).trans kY
  have lowX := hlow.trans (kg.le.trans (py.le.trans yX))
  have far : L<X := (hLB.trans_lt B.lt_two_pow_self).trans_le lowX
  have Kbound : K≤2^((2+2*E)*B) := calc
    K ≤ 2^B*(2^B*(4^B)^E) := Nat.mul_le_mul_left _ (Nat.mul_le_mul
      (hQB.trans B.lt_two_pow_self.le) (Nat.pow_le_pow_left (primorial_le_four_pow _) _))
    _ = _ := by
      rw [show (4:ℕ)=2^2 by decide,←pow_mul,←pow_mul,←pow_add,←pow_add]
      congr 1; ring
  have nextK : 1+K≤2^(A*B) := calc
    1+K ≤ 2^B*K := by
      have h := Nat.mul_le_mul_right K (hB2.trans B.lt_two_pow_self.le)
      omega
    _ ≤ 2^B*2^((2+2*E)*B) := Nat.mul_le_mul_left _ Kbound
    _ = _ := by rw [←pow_add]; dsimp only [A]; congr 1; ring
  have pbound : p≤2^((1+A*r)*B) := calc
    _ ≤ 4*s*(1+K)^r := pu
    _ ≤ 2^B*(2^(A*B))^r := Nat.mul_le_mul (hSB.trans B.lt_two_pow_self.le) (Nat.pow_le_pow_left nextK _)
    _ = _ := by rw [←pow_mul,←pow_add]; congr 1; ring
  have ybound : y≤2^((1+A*r+A)*B) := calc
    _ ≤ p*K := yup.le
    _ ≤ 2^((1+A*r)*B)*2^(A*B) := Nat.mul_le_mul pbound ((by omega : K≤1+K).trans nextK)
    _ = _ := by rw [←pow_add]; congr 1; ring
  have bound : X≤2^(C*B) := calc
    _ ≤ 2^B*(2^((1+A*r+A)*B))^r := Nat.mul_le_mul
      ((hsL.trans hLB).trans B.lt_two_pow_self.le) (Nat.pow_le_pow_left ybound _)
    _ = _ := by rw [←pow_mul,←pow_add]; dsimp only [C]; congr 1; ring
  have shape : X-s=s*(y^r-1) := by dsimp only [X]; rw [Nat.mul_sub,Nat.mul_one]
  have hps : ¬p∣s := Nat.not_dvd_of_pos_of_lt hs
    (((hsL.trans hLB).trans_lt B.lt_two_pow_self).trans_le (hlow.trans kg.le))
  refine ⟨X,y,p,far,lowX,bound,rfl,qY,rY,?_,?_,hp,
    (B.lt_two_pow_self.trans_le hlow).trans kg,congr,
    (Nat.pow_lt_pow_left py hr.ne').trans_le (Nat.le_mul_of_pos_left _ hs),?_,shape ▸ bad⟩
  · intro d hd hdL q hq le
    apply surplus_before_multiple (by omega : 0<X-d) hq hd hdL
    rw [Nat.sub_add_cancel (by omega : d≤X)]
    exact (power q hq le).trans ydivX
  · intro q hq hit
    have qnot : ¬q∣y := by
      intro qy
      have h := qy.trans (dvd_pow_self y hr.ne')
      have hplus : q∣(y^r-1)+1 := (show y^r-1+1=y^r by omega) ▸ h
      exact hq.not_dvd_one ((Nat.dvd_add_iff_right hit).mpr hplus)
    have beyond : B<q := by
      by_contra! le
      exact qnot ((dvd_pow_self q hE.ne').trans (power q hq le))
    have hb' := OMA.PrimorialScreen.primary_bound 1 y r u q (by decide) hq.one_lt hy hr hq
      (fun h => qnot (h.trans rY)) ratio (by simpa using hit)
    simp only [Nat.one_mul] at hb'
    refine ⟨beyond,?_⟩
    rw [←pow_mul,Nat.mul_comm]
    exact Nat.pow_le_of_le_log (by omega : y^r-1≠0) hb'
  · rw [shape,Nat.factorization_mul hs.ne' (by omega : y^r-1≠0),Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hps,Nat.zero_add,expo]

end Erdos396.LocalCarries
