module
public import OffsetBound
public section

namespace Erdos242Egyptian

/-- A splitting divisor for the residual numerator cannot occur with m>x+1.
The possible equality m=x+1 uses the divisor 1. -/
theorem second_type_bound {m x : ℕ} (hm : 2<m) (hx : 0<x) (cop : m.Coprime x)
    (hit : ∃ d : ℕ, d∣x^2 ∧ m∣x+d) : m≤x+1 := by
  by_contra! H
  obtain ⟨e,hs,he,hd⟩ := smaller_splitting_divisor hm hx cop hit
  obtain ⟨k,hk⟩ := hd
  have hk1 : k=1 := by
    by_contra! hn
    by_cases hzero : k=0
    · rw [hzero,mul_zero] at hk
      omega
    · have h2 : 2≤k := by omega
      have := Nat.mul_le_mul_left m h2
      omega
  rw [hk1,mul_one] at hk
  have ec : e.Coprime x := Nat.add_coprime_iff_right (dvd_refl x) |>.mp (hk ▸ cop)
  have h1 := Nat.eq_one_of_dvd_coprimes (ec.pow_right 2) (dvd_refl e) he
  omega

private theorem dual_parameter_bound {a h e r : ℕ} (hh : 0<h) (ha : h≤a)
    (he : e≤(a+h)^2) (eq : (5*h-1)*r=e+h) :
    4*r≤(a+1)^2+1 := by
  let m := 5*h-1
  have hm : 0<m := by dsimp [m]; omega
  have bound : 4*((a+h)^2+h) ≤ m*((a+1)^2+1) := by
    dsimp [m]
    obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le hh
    obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le ha
    rw [hv,hu]
    rw [show 5*(1+u)-1=4+5*u by omega]
    ring_nf
    omega
  have heq : m*r=e+h := eq
  exact Nat.le_of_mul_le_mul_left (calc
    m*(4*r) = 4*(m*r) := by ring
    _ = 4*(e+h) := by rw [heq]
    _ ≤ 4*((a+h)^2+h) := by omega
    _ ≤ _ := bound) hm

/-- A finite pair of opposite divisor tests captures all solutions at once.
The second alternative uses B=pr−a. Its index r is chosen independently
of the first denominator and ranges up to an explicit quadratic bound. -/
theorem exact_two_families {a : ℕ} (pp : (5*a+1).Prime) :
    (∃ x y z, Represents (5*a+1) x y z) ↔
    (∃ h : ℕ, 0<h ∧ 4*h≤a+2 ∧ ∃ d : ℕ, d∣(a+h)^2 ∧ 5*h-1∣a+h+d) ∨
    (∃ r : ℕ, 0<r ∧ 4*r≤(a+1)^2+1 ∧
      ∃ d : ℕ, d∣((5*r-1)*a+r)^2 ∧ 5*r-1∣(5*r-1)*a+r+d) := by
  constructor
  · intro w
    obtain ⟨h,hh,hle,e,he,hit|hit⟩ := (representation_iff_finite_offsets pp).mp w
    · let m := 5*h-1
      obtain ⟨t,ht⟩ := hit
      have hm : m+1=5*h := by dsimp [m]; omega
      have ht0 : 5*e+1=m*t := ht
      have t4 : t%5=4 := by
        have hM : m%5=4 := by omega
        have hmod := congrArg (fun n : ℕ => n%5) ht0
        simp only [Nat.mul_mod m t 5,hM] at hmod
        omega
      let r := (t+1)/5
      have hrt : t+1=5*r := by dsimp [r]; omega
      have hr : 0<r := by omega
      have htr : 5*r-1=t := by omega
      let B := t*a+r
      have et : e+r=t*h := by nlinarith only [ht0,hrt,congrArg (fun b => b*t) hm]
      have er : (5*h-1)*r=e+h := by
        have hm' : 5*h-1+1=5*h := by omega
        nlinarith only [et,congrArg (fun b => b*h) hrt,congrArg (fun b => b*r) hm']
      have limit := dual_parameter_bound hh hle (Nat.le_of_dvd (by positivity) he) er
      have tx : B+e=t*(a+h) := by dsimp [B]; nlinarith only [et]
      have modB : t*(a+h) ≡ B [MOD e] := tx ▸ Nat.add_modEq_right
      have divB : e∣B^2 := (modB.pow 2).dvd_iff (dvd_refl e) |>.mp (by
        rw [mul_pow]; exact dvd_mul_of_dvd_right he _)
      refine Or.inr ⟨r,hr,limit,e,?_,?_⟩
      · rwa [htr]
      · rw [htr]
        exact ⟨a+h,tx⟩
    · have hb : 5*h-1+1=5*h := by omega
      have cp := shift_coprime (p:=5*a+1) (m:=5*h-1) (x:=a+h) pp
        (by omega) (by omega) (by omega) (by omega) (by omega)
      have hbound := second_type_bound (by omega : 2<5*h-1) (by omega : 0<a+h)
        (cp.coprime_dvd_right (dvd_mul_left _ _)) ⟨e,he,hit⟩
      exact Or.inl ⟨h,hh,by omega,e,he,hit⟩
  · rintro (⟨h,hh,hle,d,hd,hit⟩|⟨r,hr,_,w⟩)
    · have ha : h≤a := by omega
      exact ⟨a+h,(arbitrary_offset_iff pp hh ha).mpr ⟨d,hd,Or.inr hit⟩⟩
    · obtain ⟨h,e,_,_,_,_,_,repr⟩ := moving_dual_divisor pp hr w
      exact ⟨a+h,repr⟩

#print axioms second_type_bound
#print axioms exact_two_families

end Erdos242Egyptian
