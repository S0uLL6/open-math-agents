module

public import RootOrder
public import Mathlib.NumberTheory.Multiplicity

@[expose] public section

namespace Erdos396.LocalCarries

open Finset

/-- A nonzero linear term modulo p fixes the exact valuation in a
negative expansion modulo p^(2e). -/
theorem negative_block_valuation {p e b m : ℕ} (hp : p.Prime) (he : 0<e)
    (unit : ¬p∣b) (hm : 0<m) (near : p^(e+e)∣m+p^e*b) : m.factorization p=e := by
  have pp := pow_pos hp.pos e
  have first := (pow_dvd_pow p (by omega : e≤e+e)).trans near
  have part : p^e∣m := (Nat.dvd_add_iff_left (dvd_mul_right (p^e) b)).mpr first
  have lower := (hp.pow_dvd_iff_le_factorization hm.ne').mp part
  have upper : m.factorization p≤e := by
    by_contra! more
    have repeated := (hp.pow_dvd_iff_le_factorization hm.ne').mpr (show e+1≤m.factorization p by omega)
    have offset := (Nat.dvd_add_iff_right repeated).mpr
      ((pow_dvd_pow p (by omega : e+1≤e+e)).trans near)
    rw [pow_succ] at offset
    exact unit (Nat.dvd_of_mul_dvd_mul_left pp offset)
  exact Nat.le_antisymm upper lower

/-- A small negative correction in the first 2e base-p digits both fixes
the valuation and supplies e distinct carries in the next e levels. -/
theorem negative_digit_block {p e b m : ℕ} (hp : p.Prime) (he : 0<e)
    (hb : 0<b) (small : 2*b≤p) (hm : 0<m)
    (near : p^(e+e)∣m+p^e*b) :
    m.factorization p=e ∧ e≤m.centralBinom.factorization p := by
  have pp := pow_pos hp.pos e
  refine ⟨negative_block_valuation hp he (Nat.not_dvd_of_pos_of_lt hb (by omega)) hm near,?_⟩
  let bound := max (e+e+1) (Nat.log p (m+m)+1)
  have loglt : Nat.log p (m+m)<bound := by dsimp [bound];omega
  rw [Nat.centralBinom,two_mul,Nat.factorization_choose' hp loglt]
  have subset : Ico (e+1) (e+e+1) ⊆
      (Ico 1 bound).filter (fun i => p^i≤m%p^i+m%p^i) := by
    intro i hi
    obtain ⟨lo,up⟩ := Finset.mem_Ico.mp hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega,by dsimp [bound];omega⟩,?_⟩
    apply carry_before_multiple (Nat.mul_pos pp hb)
    · calc
        2*(p^e*b) = p^e*(2*b) := by ring
        _ ≤ p^e*p := Nat.mul_le_mul_left _ small
        _ = p^(e+1) := (pow_succ p e).symm
        _ ≤ p^i := Nat.pow_le_pow_right hp.pos lo
    · exact (pow_dvd_pow p (by omega : i≤e+e)).trans near
  simpa only [Nat.card_Ico,show e+e+1-(e+1)=e by omega] using Finset.card_le_card subset

private theorem negative_root_congruence {v h : ℕ} (hv : 0<v) (hh : 0<h) (even : Even h) :
    (v+1)^2 ∣ v^h-1+h*(v+1) := by
  have odd : Odd (h-1) := by obtain ⟨a,ea⟩ := even; exact ⟨a-1,by omega⟩
  have sign := even.neg_one_pow (α:=ℤ)
  have prev := odd.neg_one_pow (α:=ℤ)
  have data := sq_dvd_add_pow_sub_sub ((v:ℤ)+1) (-1:ℤ) h
  rw [show -(1:ℤ)+(v+1)=v by ring,prev,sign] at data
  have integral : ((v:ℤ)+1)^2 ∣ (v:ℤ)^h-1+(h:ℤ)*((v:ℤ)+1) := by
    rw [show (v:ℤ)^h-1+(h:ℤ)*(v+1)=(v:ℤ)^h-(-1)*((v:ℤ)+1)*(h:ℤ)-1 by ring]
    exact data
  rw [←Int.natCast_dvd_natCast]
  push_cast [Nat.cast_sub (Nat.one_le_pow _ _ hv)]
  exact integral

theorem negative_root_step {p e k s v h : ℕ} (hv : 1<v) (hh : 0<h) (even : Even h)
    (root : v+1=p^e*k) : p^(e+e) ∣ s*(v^h-1)+p^e*(s*h*k) := by
  have part : p^e∣v+1 := ⟨k,root⟩
  have sq := pow_dvd_pow_of_dvd part 2
  have val := sq.trans (negative_root_congruence (by omega) hh even)
  have withS := val.trans (dvd_mul_left (v^h-1+h*(v+1)) s)
  rw [show (p^e)^2=p^(e+e) by rw [pow_two,←pow_add],root] at withS
  rw [show s*(v^h-1)+p^e*(s*h*k)=s*(v^h-1+h*(p^e*k)) by ring]
  exact withS

/-- In the site s(v^h−1), an even power and a negative root modulo p^e
give a complete, positive valuation test whenever the cofactor of v+1 is
at most p/(2sh). No primality of that cofactor is required. -/
theorem negative_root_full_carries {p e k s v h : ℕ} (hp : p.Prime) (he : 0<e)
    (hs : 0<s) (hv : 1<v) (hh : 0<h) (even : Even h)
    (root : v+1=p^e*k) (small : 2*(s*h*k)≤p) :
    (s*(v^h-1)).factorization p=e ∧ e≤(s*(v^h-1)).centralBinom.factorization p := by
  have pp := pow_pos hp.pos e
  have kp : 0<k := by
    by_contra! bad
    rw [show k=0 by omega,Nat.mul_zero] at root
    omega
  have vh := Nat.one_lt_pow hh.ne' hv
  apply negative_digit_block hp he (Nat.mul_pos (Nat.mul_pos hs hh) kp) small
    (Nat.mul_pos hs (by omega))
  exact negative_root_step hv hh even root

/-- The primary part at a negative root is exactly that of v+1 when
the scale and even exponent are prime to p, regardless of the cofactor. -/
theorem negative_root_exact_valuation {s v h p : ℕ} (hp : p.Prime) (hs : 0<s)
    (hv : 1<v) (hh : 0<h) (even : Even h) (hit : p∣v+1) (ps : ¬p∣s) (ph : ¬p∣h) :
    (s*(v^h-1)).factorization p=(v+1).factorization p := by
  let e := (v+1).factorization p
  have he : 0<e := (hp.dvd_iff_one_le_factorization (by omega : v+1≠0)).mp hit
  obtain ⟨k,root⟩ := Nat.ordProj_dvd (v+1) p
  change v+1=p^e*k at root
  have pk : ¬p∣k := by
    intro divides
    have taller : p^(e+1)∣v+1 := by
      rw [root,pow_succ]
      exact Nat.mul_dvd_mul_left _ divides
    have value := (hp.pow_dvd_iff_le_factorization (by omega : v+1≠0)).mp taller
    change e+1≤e at value
    omega
  have unit : ¬p∣s*h*k := fun yes => (hp.dvd_mul.mp yes).elim (fun left => (hp.dvd_mul.mp left).elim ps ph) pk
  have vh := Nat.one_lt_pow hh.ne' hv
  exact negative_block_valuation hp he unit (Nat.mul_pos hs (by omega))
    (negative_root_step hv hh even root)

/-- A failing prime at a negative root must be strictly below the
primary-power bound furnished by the root cofactor. -/
theorem failing_negative_root_bound {s v h p : ℕ} (hp : p.Prime) (hs : 0<s)
    (hv : 1<v) (hh : 0<h) (even : Even h) (hit : p∣v+1)
    (bad : (s*(v^h-1)).centralBinom.factorization p < (s*(v^h-1)).factorization p) :
    p^((v+1).factorization p+1)<2*(s*h)*(v+1) := by
  let e := (v+1).factorization p
  have he : 0<e := (hp.dvd_iff_one_le_factorization (by omega : v+1≠0)).mp hit
  obtain ⟨k,root⟩ := Nat.ordProj_dvd (v+1) p
  change v+1=p^e*k at root
  by_contra! big
  have cancel : p^e*(2*(s*h*k)) ≤ p^e*p := calc
    _ = 2*(s*h)*(v+1) := by rw [root];ring
    _ ≤ p^(e+1) := big
    _ = _ := pow_succ ..
  have small := Nat.le_of_mul_le_mul_left cancel (pow_pos hp.pos e)
  obtain ⟨exactV,carries⟩ := negative_root_full_carries hp he hs hv hh even root small
  omega

/-- For a prime of multiplicative order 2d in the cyclotomic family,
a failure implies an explicit bound using just the negative half-order
divisor y^d+1, which can be much smaller than the whole site. -/
theorem failing_even_order_bound {s y r p d : ℕ} (hp : p.Prime) (hs : 0<s)
    (hy : 1<y) (hr : 0<r) (hd : 0<d) (order : orderOf (y : ZMod p)=2*d)
    (part : 2*d∣r)
    (bad : (s*(y^r-1)).centralBinom.factorization p<(s*(y^r-1)).factorization p) :
    p^((y^d+1).factorization p+1)<2*(s*(r/d))*(y^d+1) := by
  let : Fact p.Prime := ⟨hp⟩
  have square : ((y:ZMod p)^d)^2=1 := by
    rw [←pow_mul,Nat.mul_comm d 2,←order]; exact pow_orderOf_eq_one _
  have nonsquare : (y:ZMod p)^d≠1 := by
    intro one
    have div := orderOf_dvd_of_pow_eq_one one
    rw [order] at div
    have := Nat.le_of_dvd hd div
    omega
  have negative := (sq_eq_one_iff.mp square).resolve_left nonsquare
  have add : ((y^d+1:ℕ):ZMod p)=0 := by push_cast; rw [negative]; simp
  have hit := (ZMod.natCast_eq_zero_iff _ _).mp add
  obtain ⟨k,eq⟩ := part
  have kp : 0<k := by by_contra! no; rw [show k=0 by omega,Nat.mul_zero] at eq; omega
  have formula : r=d*(2*k) := by rw [eq];ring
  have quotient : r/d=2*k := by rw [formula,Nat.mul_div_cancel_left _ hd]
  have power : (y^d)^(2*k)=y^r := by rw [←pow_mul,←formula]
  have failed : (s*((y^d)^(2*k)-1)).centralBinom.factorization p<
      (s*((y^d)^(2*k)-1)).factorization p := by simpa only [power] using bad
  rw [quotient]
  exact failing_negative_root_bound hp hs (Nat.one_lt_pow hd.ne' hy) (by omega)
    (even_two_mul k) hit failed

/-- The same exclusion expressed using the actual site's primary part. -/
theorem failing_root_primary_bound {s v h p : ℕ} (hp : p.Prime) (hs : 0<s)
    (hv : 1<v) (hh : 0<h) (even : Even h) (hit : p∣v+1) (ps : ¬p∣s) (ph : ¬p∣h)
    (bad : (s*(v^h-1)).centralBinom.factorization p < (s*(v^h-1)).factorization p) :
    p*p^((s*(v^h-1)).factorization p)<2*(s*h)*(v+1) := by
  rw [negative_root_exact_valuation hp hs hv hh even hit ps ph,←pow_succ']
  exact failing_negative_root_bound hp hs hv hh even hit bad

end Erdos396.LocalCarries
