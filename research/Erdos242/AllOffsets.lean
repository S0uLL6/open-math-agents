module
public import MovingOffset
public import Mathlib.Data.Nat.Factorization.Basic
public section

namespace Erdos242Egyptian

private theorem principal_seed_equiv {p x m e : ℕ} (eq : 5*x=p+m)
    (c5 : m.Coprime 5) (cp : m.Coprime p) :
    m∣p*x+p^2*e ↔ m∣5*e+1 := by
  have hf {u v : ℕ} (h : m.Coprime u) : m∣u*v ↔ m∣v :=
    ⟨h.dvd_of_dvd_mul_left,fun hv => dvd_mul_of_dvd_right hv u⟩
  rw [← hf (v:=p*x+p^2*e) c5]
  rw [show 5*(p*x+p^2*e)=p^2*(5*e+1)+p*m by
    calc 5*(p*x+p^2*e) = p*(5*x)+p^2*(5*e) := by ring
         _ = _ := by rw [eq]; ring]
  rw [Nat.dvd_add_left (dvd_mul_left m p),hf (cp.pow_right 2)]

/-- At any permitted offset, only divisors of x² need be tested. The two
possible target congruences account for all ordered representations at x. -/
theorem arbitrary_offset_iff {a h : ℕ} (pp : (5*a+1).Prime) (hh : 0<h) (hle : h≤a) :
    (∃ y z, Represents (5*a+1) (a+h) y z) ↔
    ∃ e : ℕ, e∣(a+h)^2 ∧ (5*h-1∣5*e+1 ∨ 5*h-1∣a+h+e) := by
  let p := 5*a+1
  let x := a+h
  let m := 5*h-1
  have hb : m+1=5*h := by dsimp [m]; omega
  have hm : 3≤m := by omega
  have hmp : m<p := by dsimp [p]; omega
  have hx : 0<x := by dsimp [x]; omega
  have hxp : x<p := by dsimp [x,p]; omega
  have eq : 5*x=p+m := by dsimp [p,x]; omega
  have cp : m.Coprime p := (pp.coprime_iff_not_dvd.mpr (fun d => hmp.not_ge (Nat.le_of_dvd (by omega) d))).symm
  have c5 : m.Coprime 5 := ((show Nat.Prime 5 by decide).coprime_iff_not_dvd.mpr (by omega : ¬5∣m)).symm
  have ca := shift_coprime pp (by omega) hmp hx hxp eq
  change (∃ y z, Represents p x y z) ↔ ∃ e : ℕ, e∣x^2 ∧ (m∣5*e+1 ∨ m∣x+e)
  rw [coprime_factor_iff hm hmp hx eq ca]
  constructor
  · rintro ⟨d,hd,hit⟩
    rw [mul_pow] at hd
    obtain ⟨c,e,hc,he,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hd
    obtain ⟨i,hi,hci⟩ := (Nat.dvd_prime_pow pp).mp hc
    have hi0 : i=0 ∨ i=1 ∨ i=2 := by omega
    rcases hi0 with rfl|rfl|rfl
    · have hone : c=1 := by simpa using hci
      rw [hone,one_mul] at hit
      obtain ⟨v,hv⟩ := he
      have hs : e*(p^2*v)=(p*x)^2 := by rw [mul_pow,hv]; ring
      refine ⟨v,⟨e,by simpa [mul_comm] using hv⟩,Or.inl ?_⟩
      exact (principal_seed_equiv eq c5 cp).mp (conjugate_divisor ca hs hit)
    · have heq : c=p := by simpa using hci
      rw [heq,← Nat.mul_add] at hit
      exact ⟨e,he,Or.inr (cp.dvd_of_dvd_mul_left hit)⟩
    · rw [hci] at hit
      exact ⟨e,he,Or.inl ((principal_seed_equiv eq c5 cp).mp hit)⟩
  · rintro ⟨e,he,hs|hs⟩
    · exact ⟨p^2*e,by rw [mul_pow]; exact Nat.mul_dvd_mul dvd_rfl he,
        (principal_seed_equiv eq c5 cp).mpr hs⟩
    · refine ⟨p*e,by rw [mul_pow]; exact Nat.mul_dvd_mul (dvd_pow_self _ (by decide : 2≠0)) he, ?_⟩
      rw [←Nat.mul_add]
      exact dvd_mul_of_dvd_right hs _

/-- Among a pair of conjugate divisors in the exceptional residue one can
always use the smaller; equality is impossible when t is coprime to B and t>2. -/
theorem smaller_splitting_divisor {t B : ℕ} (ht : 2<t) (hb : 0<B) (cop : t.Coprime B)
    (w : ∃ d : ℕ, d∣B^2 ∧ t∣B+d) :
    ∃ e : ℕ, e<B ∧ e∣B^2 ∧ t∣B+e := by
  obtain ⟨d,⟨e,he⟩,hh⟩ := w
  rcases lt_trichotomy d B with h|eq|h
  · exact ⟨d,h,⟨e,he⟩,hh⟩
  · rw [eq,←two_mul] at hh
    have := Nat.le_of_dvd (by decide : 0<2) (cop.dvd_of_dvd_mul_right hh)
    omega
  · have small : e<B := by
      by_contra! hge
      have h1 := Nat.mul_lt_mul_of_pos_right h hb
      have h2 := Nat.mul_le_mul_left d hge
      nlinarith only [h1,h2,he]
    exact ⟨e,small,⟨d,by simpa [mul_comm] using he⟩,(conjugate_divisor cop he.symm hh)⟩

theorem dual_linear_coprime (a r : ℕ) (hr : 0<r) : (5*r-1).Coprime ((5*r-1)*a+r) := by
  let t := 5*r-1
  let B := t*a+r
  change t.Coprime B
  have ht : t+1=5*r := by dsimp [t]; omega
  have hn : 5*B=t*(5*a+1)+1 := by dsimp [B]; nlinarith only [ht]
  by_contra H
  obtain ⟨q,pq,qt,qB⟩ := Nat.Prime.not_coprime_iff_dvd.mp H
  have hd := dvd_mul_of_dvd_right qB 5
  rw [hn] at hd
  exact pq.not_dvd_one ((Nat.dvd_add_right (dvd_mul_of_dvd_left qt _)).mp hd)

/-- A specified smaller divisor of the dual form gives the exact offset
( e+r )/(5r−1); size estimates on the divisor carry over to x. -/
theorem offset_of_dual_factor {a r e : ℕ} (pp : (5*a+1).Prime) (hr : 0<r) :
    let t := 5*r-1
    let B := t*a+r
    e<B → e∣B^2 → t∣B+e → ∃ h : ℕ, 0<h ∧ h≤a ∧ t*h=e+r ∧
      ∃ y z, Represents (5*a+1) (a+h) y z := by
  let t := 5*r-1
  let B := t*a+r
  change e<B → e∣B^2 → t∣B+e → ∃ h : ℕ, 0<h ∧ h≤a ∧ t*h=e+r ∧ _
  intro es ed eh
  have ht : t+1=5*r := by dsimp [t]; omega
  have cop := dual_linear_coprime a r hr
  change t.Coprime B at cop
  have hseed : t∣e+r := by
    change t∣t*a+r+e at eh
    rw [Nat.add_assoc] at eh
    simpa [add_comm] using (Nat.dvd_add_right (dvd_mul_right t a)).mp eh
  obtain ⟨h,heh⟩ := hseed
  have hh : 0<h := by
    by_contra! hzero
    have : h=0 := by omega
    rw [this,mul_zero] at heh
    omega
  have hle : h≤a := by
    by_contra! hbad
    have hh' := Nat.mul_le_mul_left t hbad
    dsimp [B] at es
    rw [Nat.mul_succ] at hh'
    omega
  have tx : t*(a+h)=B+e := by dsimp [B]; rw [Nat.mul_add,←heh]; ring
  have det : e.Coprime (t^2) := ((cop.pow_right 2).coprime_dvd_right ed).symm.pow_right 2
  have e2 : e∣(a+h)^2 := by
    apply det.dvd_of_dvd_mul_left
    rw [←mul_pow,tx]
    obtain ⟨v,hv⟩ := ed
    exact ⟨v+2*B+e,by nlinarith only [hv]⟩
  have seed : 5*h-1∣5*e+1 := by
    refine ⟨t,?_⟩
    have hh' : 5*h-1+1=5*h := by omega
    nlinarith only [ht,heh,congrArg (fun b => b*t) hh']
  exact ⟨h,hh,hle,heh.symm,moving_seed_suffices pp hh hle e2 seed⟩

/-- For arbitrary r, choose an offset by factoring B=(5r−1)a+r, which is
fixed before the first denominator is chosen. -/
theorem moving_dual_divisor {a r : ℕ} (pp : (5*a+1).Prime) (hr : 0<r) :
    let t := 5*r-1
    let B := t*a+r
    (∃ d : ℕ, d∣B^2 ∧ t∣B+d) →
    ∃ h e : ℕ, 0<h ∧ h≤a ∧ e<B ∧ e∣B^2 ∧ t*h=e+r ∧
      ∃ y z, Represents (5*a+1) (a+h) y z := by
  intro t B w
  have ht : 2<t := by dsimp [t]; omega
  have hb : 0<B := by dsimp [B]; omega
  obtain ⟨e,es,ed,eh⟩ := smaller_splitting_divisor ht hb (dual_linear_coprime a r hr) w
  obtain ⟨h,hh,hle,values,rep⟩ := offset_of_dual_factor pp hr es ed eh
  exact ⟨h,e,hh,hle,es,ed,values,rep⟩

#print axioms offset_of_dual_factor
#print axioms arbitrary_offset_iff
#print axioms smaller_splitting_divisor
#print axioms moving_dual_divisor

end Erdos242Egyptian
