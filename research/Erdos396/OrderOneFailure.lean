module

public import PowerSmoothFailure

public section

namespace Erdos396.LocalCarries

open Polynomial

private noncomputable def power_difference (c : ℕ) : ℕ → Polynomial ℕ
  | 0 => 0
  | r+1 => (1+C c*X)*power_difference c r+C c*X

private theorem power_difference_eval (c t r : ℕ) :
    (power_difference c r).eval t+1=(1+c*t)^r := by
  induction r with
  | zero => simp [power_difference]
  | succ r ih =>
    simp only [power_difference,eval_add,eval_mul,eval_one,eval_C,eval_X,
      pow_succ,←ih]
    ring

/-- A prescribed modulus K is compatible with a simple prime obstruction at
order one inside a perfect-power endpoint, even for arbitrarily large r. -/
theorem scaled_order_one_obstruction {s r K : ℕ} (hs : 0<s) (hr : 0<r) (hK : 2≤K) :
    ∃ p y : ℕ, p.Prime ∧ 2*s*(1+K)^r<p ∧ p≤4*s*(1+K)^r ∧
      K∣y ∧ p<y ∧ y<p*K ∧ y≡1 [MOD p] ∧
      (y^r-1).factorization p=1 ∧ ¬p∣(s*(y^r-1)).centralBinom := by
  let U := 2*s*(1+K)^r
  have hU : 0<U := by dsimp [U]; positivity
  obtain ⟨p,hp,over,under⟩ := Nat.exists_prime_lt_and_le_two_mul U hU.ne'
  have kl : 1+K ≤ (1+K)^r := Nat.le_self_pow hr.ne' _
  have baseLt : (1+K)^r < p := (Nat.le_mul_of_pos_left _ (by omega : 0<2*s)).trans_lt over
  have hkp : K<p := by omega
  have kpos : 0<K := by omega
  have co : p.Coprime K := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt kpos hkp)
  let rep := Nat.chineseRemainder co 1 0
  let y := rep.val
  have congr : y≡1 [MOD p] := rep.property.1
  have divides : K∣y := Nat.modEq_zero_iff_dvd.mp rep.property.2
  have bound : y<p*K := Nat.chineseRemainder_lt_mul co 1 0 hp.ne_zero kpos.ne'
  have ypos : 0<y := by
    by_contra! non
    have nil : y=0 := by omega
    rw [nil,Nat.ModEq,Nat.zero_mod,Nat.mod_eq_of_lt hp.one_lt] at congr
    omega
  have hy : 2≤y := hK.trans (Nat.le_of_dvd ypos divides)
  obtain ⟨c,cd⟩ := (Nat.modEq_iff_dvd' (by omega : 1≤y)).mp congr.symm
  have shape : y=1+c*p := by rw [Nat.mul_comm c p]; omega
  have hcp : 0<c := by
    by_contra! hn
    have hc0 : c=0 := by omega
    rw [hc0,Nat.zero_mul] at shape
    omega
  have hcK : c<K := by
    by_contra! too
    have := Nat.mul_le_mul_left p too
    omega
  have hpY : p<y := by
    have := Nat.le_mul_of_pos_left p hcp
    omega
  have yr := Nat.one_lt_pow hr.ne' (by omega : 1<y)
  have hit : p∣y^r-1 :=
    (Nat.modEq_iff_dvd' yr.le).mp (by simpa only [one_pow] using (congr.pow r).symm)
  have rlim : r<p := by
    have exp := Nat.lt_pow_self (n:=r) (by omega : 1<1+K)
    omega
  have hpr : ¬p∣r := Nat.not_dvd_of_pos_of_lt hr rlim
  obtain ⟨i,_,_,order,_,order1⟩ := order_sensitive_primary_bound hp hy hr hpr hit
  have residue : (y : ZMod p)=1 := by
    rw [←Nat.cast_one (R:=ZMod p),ZMod.natCast_eq_natCast_iff]
    exact congr
  have primary := order1 (by rw [order,residue,orderOf_one])
  have hfact : (y^r-1).factorization p = 1 := by
    have hpos := (hp.dvd_iff_one_le_factorization (by omega : y^r-1≠0)).mp hit
    by_contra ne
    have sqdiv : p^2∣y-1 := (pow_dvd_pow p (by omega : 2≤(y^r-1).factorization p)).trans primary
    rw [shape,Nat.add_sub_cancel_left,Nat.mul_comm c p,pow_two] at sqdiv
    have bad := Nat.dvd_of_mul_dvd_mul_left hp.pos sqdiv
    exact (Nat.not_dvd_of_pos_of_lt hcp (hcK.trans hkp)) bad
  have light : 2*(C s*power_difference c r).eval 1<p := by
    have eval1 := power_difference_eval c 1 r
    rw [Nat.mul_one] at eval1
    have compare := Nat.pow_le_pow_left (Nat.add_le_add_left hcK.le 1) r
    simp only [eval_mul,eval_C]
    rw [←Nat.mul_assoc]
    exact (Nat.mul_le_mul_left _ (by omega : (power_difference c r).eval 1≤(1+K)^r)).trans_lt over
  have eq : (power_difference c r).eval p=y^r-1 := by
    have step := power_difference_eval c p r
    rw [←shape] at step
    omega
  refine ⟨p,y,hp,over,?_,divides,hpY,bound,congr,hfact,?_⟩
  · calc
      _ ≤ 2*(2*s*(1+K)^r) := under
      _ = 4*s*(1+K)^r := by ring
  · have obstruction := polynomial_no_carry hp (C s*power_difference c r) light
    simpa only [eval_mul,eval_C,eq] using obstruction

/-- The unscaled obstruction at a perfectly powered endpoint. -/
theorem order_one_obstruction {r K : ℕ} (hr : 0<r) (hK : 2≤K) :
    ∃ p y : ℕ, p.Prime ∧ 2*(1+K)^r<p ∧ p≤4*(1+K)^r ∧
      K∣y ∧ p<y ∧ y<p*K ∧ y≡1 [MOD p] ∧
      (y^r-1).factorization p=1 ∧ ¬p∣(y^r-1).centralBinom := by
  simpa only [Nat.mul_one,Nat.one_mul] using scaled_order_one_obstruction (s:=1) (by decide) hr hK

/-- At length one even the actual cyclotomic construction can have an
unrepairable order-one prime while respecting its exact power shape,
modulus, local cutoff and full primary bounds at every prime. -/
theorem smooth_power_endpoints_can_fail (u B Q H : ℕ) (hQ : 0<Q) :
    ∃ r y p : ℕ, 0<r ∧ 2*(u+1)*r.totient≤r ∧ H<y ∧ Q∣y ∧ r∣y ∧
      p.Prime ∧ B<p ∧ y≡1 [MOD p] ∧ (y^r-1).factorization p=1 ∧
      ¬p∣(y^r-1).centralBinom ∧
      ∀ q : ℕ, q.Prime → q∣y^r-1 → B<q ∧ (q^((y^r-1).factorization q))^u≤y^r-1 := by
  obtain ⟨r,hr,_,ratio⟩ := OMA.PrimorialScreen.PowerPattern.new_block (2*(u+1)) 1 (by decide)
  let K := (2+B+H)*(r*(Q*primorial B))
  have hqp : 0<Q*primorial B := Nat.mul_pos hQ (primorial_pos _)
  have hlarge : 2+B+H≤K := Nat.le_mul_of_pos_right _ (Nat.mul_pos hr hqp)
  have hK : 2≤K := by omega
  obtain ⟨p,y,hp,lower,_,hd,py,_,congr,efail,bad⟩ := order_one_obstruction hr hK
  have hy := hK.trans (Nat.le_of_dvd (by omega : 0<y) hd)
  have hrK : r∣K := (dvd_mul_right r _).trans (dvd_mul_left _ (2+B+H))
  have hqK : Q*primorial B∣K := (dvd_mul_left _ r).trans (dvd_mul_left _ (2+B+H))
  have yl : K≤y := Nat.le_of_dvd (by omega) hd
  have pk : K<p := by have := Nat.le_self_pow (a:=1+K) hr.ne'; omega
  have rdiv := hrK.trans hd
  refine ⟨r,y,p,hr,ratio,by omega,((dvd_mul_right Q _).trans hqK).trans hd,rdiv,
    hp,by omega,congr,efail,bad,?_⟩
  intro q hq hit
  have powgt := Nat.one_lt_pow hr.ne' (show 1<y by omega)
  have qnot : ¬q∣y := by
    intro qy
    have qpow := qy.trans (dvd_pow_self y hr.ne')
    have add1 : q∣(y^r-1)+1 := (show y^r-1+1=y^r by omega) ▸ qpow
    exact hq.not_dvd_one ((Nat.dvd_add_iff_right hit).mpr add1)
  have beyond : B<q := by
    by_contra! small
    exact qnot ((((hq.dvd_primorial_iff.mpr small).trans (dvd_mul_left (primorial B) Q)).trans hqK).trans hd)
  have bound := OMA.PrimorialScreen.primary_bound 1 y r u q (by decide) hq.one_lt hy hr hq
    (fun h => qnot (h.trans rdiv)) ratio (by simpa only [Nat.one_mul] using hit)
  simp only [Nat.one_mul] at bound
  refine ⟨beyond,?_⟩
  rw [←pow_mul,Nat.mul_comm]
  exact Nat.pow_le_of_le_log (by omega : y^r-1≠0) bound

end Erdos396.LocalCarries
