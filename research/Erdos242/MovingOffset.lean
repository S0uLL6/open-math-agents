module
public import GeneralCriterion
public import LeastDenominatorCriterion
public import Mathlib.Data.Nat.ModEq
public section

namespace Erdos242Egyptian

private theorem shift_coprime {p m x : ℕ} (hp : p.Prime) (hm : 0<m) (hmp : m<p)
    (hx : 0<x) (hxp : x<p) (eq : 5*x=p+m) : m.Coprime (p*x) := by
  have hpm : p.Coprime m := hp.coprime_iff_not_dvd.mpr fun d => hmp.not_ge (Nat.le_of_dvd hm d)
  apply hpm.symm.mul_right
  by_contra hn
  obtain ⟨r,pr,hrm,hrx⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
  have hs : r∣p+m := eq ▸ dvd_mul_of_dvd_right hrx 5
  have hpr := (Nat.prime_dvd_prime_iff_eq pr hp).mp ((Nat.dvd_add_left hrm).mp hs)
  exact hxp.not_ge (Nat.le_of_dvd hx (hpr ▸ hrx))

/-- A divisor of the *small* denominator squared can supply a solution via
a residue independent of p. The shift h may be chosen as a function of p. -/
theorem moving_seed_suffices {a h e : ℕ} (pp : (5*a+1).Prime) (hh : 0<h) (hle : h≤a)
    (he : e ∣ (a+h)^2) (seed : 5*h-1 ∣ 5*e+1) :
    ∃ y z, Represents (5*a+1) (a+h) y z := by
  let p := 5*a+1
  let x := a+h
  let m := 5*h-1
  have hb : m+1=5*h := by dsimp [m]; omega
  have hm : 3≤m := by omega
  have hmp : m<p := by dsimp [p]; omega
  have hx : 0<x := by dsimp [x]; omega
  have hxp : x<p := by dsimp [x,p]; omega
  have eq : 5*x=p+m := by dsimp [p,x]; omega
  have hc := shift_coprime pp (by omega) hmp hx hxp eq
  have mc : m.Coprime 5 :=
    ((show Nat.Prime 5 by decide).coprime_iff_not_dvd.mpr (by omega : ¬5∣m)).symm
  apply (coprime_factor_iff hm hmp hx eq hc).mpr
  refine ⟨p^2*e,by rw [mul_pow]; exact Nat.mul_dvd_mul dvd_rfl he, ?_⟩
  apply mc.dvd_of_dvd_mul_left
  rw [show 5*(p*x+p^2*e)=p^2*(5*e+1)+p*m by
    calc 5*(p*x+p^2*e) = p*(5*x)+p^2*(5*e) := by ring
         _ = _ := by rw [eq]; ring]
  exact dvd_add (dvd_mul_of_dvd_right seed (p^2)) (dvd_mul_left _ _)

/-- A prime 3 mod 4 dividing 4a+1 determines the sparse offset (q+1)/4,
irrespective of the registered divisor sieve on 5a+2. -/
theorem movable_three_divisor {a q : ℕ} (pp : (5*a+1).Prime)
    (pr : q.Prime) (hq : q%4=3) (hd : q∣4*a+1) :
    ∃ y z, Represents (5*a+1) (a+(q+1)/4) y z := by
  let h := (q+1)/4
  have hfour : 4*h=q+1 := by dsimp [h]; omega
  have hle : q≤4*a+1 := Nat.le_of_dvd (by omega) hd
  have c4 : q.Coprime 4 := by
    apply pr.coprime_iff_not_dvd.mpr
    intro d
    have dd : q∣2*2 := d
    have q2 := (Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp ((pr.dvd_mul.mp dd).elim id id)
    omega
  have hqx : q∣a+h := by
    apply c4.dvd_of_dvd_mul_left
    rw [show 4*(a+h)=(4*a+1)+q by omega]
    exact dvd_add hd dvd_rfl
  apply moving_seed_suffices (e:=q) pp (by omega) (by omega)
    (hqx.trans (dvd_pow_self _ (by decide : 2≠0)))
  exact ⟨4,by omega⟩

/-- If there is any witness prime at all, one has square at most 4a+1.
This gives a square-root bound on the first successful offset on this family. -/
theorem small_moving_offset {a : ℕ} (pp : (5*a+1).Prime)
    (wit : ∃ q : ℕ, q.Prime ∧ q%4=3 ∧ q∣4*a+1) :
    ∃ h : ℕ, 0<h ∧ h≤a ∧ (4*h-1)^2≤4*a+1 ∧
      ∃ y z, Represents (5*a+1) (a+h) y z := by
  classical
  let q := Nat.find wit
  obtain ⟨pr,hm,hdiv⟩ := Nat.find_spec wit
  change q.Prime at pr
  change q%4=3 at hm
  change q∣4*a+1 at hdiv
  obtain ⟨b,hb⟩ := hdiv
  have hmprod : ((q%4)*(b%4))%4=1 := by rw [←Nat.mul_mod,←hb]; omega
  rw [hm] at hmprod
  have hb3 : b%4=3 := by omega
  obtain ⟨r,rp,rd,r3⟩ := prime_three_of_mod_four b hb3
  have rwhole : r∣4*a+1 := by rw [hb]; exact dvd_mul_of_dvd_right rd _
  have qr : q≤r := Nat.find_min' wit ⟨rp,r3,rwhole⟩
  have rb : r≤b := Nat.le_of_dvd (by omega) rd
  have qq : q*q≤4*a+1 := by rw [hb]; exact Nat.mul_le_mul_left _ (qr.trans rb)
  let h := (q+1)/4
  have he : 4*h-1=q := by dsimp [h]; omega
  have qle := Nat.le_of_dvd (by omega : 0<4*a+1) (show q∣4*a+1 from ⟨b,hb⟩)
  refine ⟨h,by dsimp [h]; omega,by dsimp [h]; omega, ?_, ?_⟩
  · simpa [he,pow_two] using qq
  · exact movable_three_divisor pp pr hm ⟨b,hb⟩

#print axioms moving_seed_suffices
#print axioms movable_three_divisor
#print axioms small_moving_offset

end Erdos242Egyptian
