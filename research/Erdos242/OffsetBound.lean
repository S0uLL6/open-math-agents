module
public import AllOffsets
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public section

namespace Erdos242Egyptian

theorem lone_multiple_data {p x u t : ℕ} (pr : p.Prime) (ht : 0<t)
    (hx : ¬p∣x) (hu : ¬p∣u) (eq : 5*t*(x*u) = p*(t*(x+u))+x*u) :
    ∃ c : ℕ, 0<c ∧ p*c+1=5*t ∧ c*(x*u)=t*(x+u) := by
  let s := 5*t-1
  have hs : s+1=5*t := by dsimp [s]; omega
  have he : s*(x*u) = p*(t*(x+u)) := by
    nlinarith only [eq,congrArg (fun b => b*(x*u)) hs]
  have dp : p∣s*(x*u) := ⟨t*(x+u),he⟩
  have ds : p∣s := (pr.dvd_mul.mp dp).resolve_right fun h => (pr.dvd_mul.mp h).elim hx hu
  obtain ⟨c,hc⟩ := ds
  have cpos : 0<c := by
    by_contra! z
    have : c=0 := by omega
    simp [this] at hc
    omega
  have key : c*(x*u)=t*(x+u) := Nat.mul_left_cancel pr.pos (by rw [←mul_assoc,←hc,he])
  exact ⟨c,cpos,hc ▸ hs,key⟩

private theorem lone_multiple {p x u t : ℕ} (pr : p.Prime) (ht : 0<t) (hxu : x<u)
    (hx : ¬p∣x) (hu : ¬p∣u) (eq : 5*t*(x*u) = p*(t*(x+u))+x*u) :
    5*x≤2*p+1 := by
  obtain ⟨c,cpos,hpc,key⟩ := lone_multiple_data pr ht hx hu eq
  have hsmall : c*x < 2*t := Nat.lt_of_mul_lt_mul_right (calc
    (c*x)*u = t*(x+u) := by rw [mul_assoc,key]
    _ < t*(u+u) := Nat.mul_lt_mul_of_pos_left (by omega) ht
    _ = (2*t)*u := by ring)
  by_contra! H
  have hn : 2*p+2≤5*x := by omega
  nlinarith only [Nat.mul_le_mul_left c hn,
    Nat.mul_lt_mul_of_pos_left hsmall (by decide : 0<5),hpc,cpos]

/-- Split the ordered representation according to which of its two larger
denominators are divisible by the prime p. -/
theorem representation_denominator_cases {p x y z : ℕ} (pr : p.Prime) (hne : p≠5)
    (rep : Represents p x y z) : 3*x≤p ∨
    ∃ u t : ℕ, 0<t ∧ x<u ∧ ¬p∣x ∧ ¬p∣u ∧ 5*t*(x*u)=p*(t*(x+u))+x*u := by
  obtain ⟨hx,hxy,hyz,eq⟩ := rep
  have hpq : (0:ℚ)<p := Nat.cast_pos.mpr pr.pos
  have hxq : (0:ℚ)<x := Nat.cast_pos.mpr hx
  have hyq : (0:ℚ)<y := Nat.cast_pos.mpr (by omega)
  have hzq : (0:ℚ)<z := Nat.cast_pos.mpr (by omega)
  have hyx : (1:ℚ)/y≤1/x := one_div_le_one_div_of_le hxq (by exact_mod_cast hxy.le)
  have hzx : (1:ℚ)/z≤1/x := one_div_le_one_div_of_le hxq (by exact_mod_cast (hxy.trans hyz).le)
  have maxX : (5:ℚ)/p≤3/x := by
    simp only [div_eq_mul_inv,one_mul] at eq hyx hzx ⊢
    linarith only [eq,hyx,hzx]
  have hx3 : 5*x≤3*p := by exact_mod_cast (div_le_div_iff₀ hpq hxq).mp maxX
  have hxp : x<p := by omega
  have hpx : ¬p∣x := fun d => hxp.not_ge (Nat.le_of_dvd hx d)
  have h5 : ¬p∣5 := fun h => hne ((Nat.prime_dvd_prime_iff_eq pr (by decide : Nat.Prime 5)).mp h)
  have E : 5*(x*(y*z))=p*(y*z+x*z+x*y) := by
    have H : (5:ℚ)*(x*(y*z))=(p:ℚ)*(y*z+x*z+x*y) := by
      field_simp at eq
      linear_combination eq
    exact_mod_cast H
  have hd : p∣5*(x*(y*z)) := ⟨_,E⟩
  have dyz := (pr.dvd_mul.mp ((pr.dvd_mul.mp hd).resolve_left h5)).resolve_left hpx
  by_cases dy : p∣y
  · by_cases dz : p∣z
    · have hpy : p≤y := Nat.le_of_dvd (by omega) dy
      have hpz : p≤z := Nat.le_of_dvd (by omega) dz
      have hy' : (1:ℚ)/y≤1/p := one_div_le_one_div_of_le hpq (by exact_mod_cast hpy)
      have hz' : (1:ℚ)/z≤1/p := one_div_le_one_div_of_le hpq (by exact_mod_cast hpz)
      have hrat : (3:ℚ)/p≤1/x := by
        simp only [div_eq_mul_inv,one_mul] at eq hy' hz' ⊢
        linarith only [eq,hy',hz']
      have hxle : 3*x≤p := by simpa using (show 3*x≤1*p by exact_mod_cast (div_le_div_iff₀ hpq hxq).mp hrat)
      exact Or.inl hxle
    · obtain ⟨t,ht⟩ := dy
      have tpos : 0<t := by
        by_contra! hn
        have hz : t=0 := by omega
        rw [hz,mul_zero] at ht
        omega
      refine Or.inr ⟨z,t,tpos,hxy.trans hyz,hpx,dz,?_⟩
      apply Nat.mul_left_cancel pr.pos
      rw [ht] at E
      nlinarith only [E]
  · obtain ⟨t,ht⟩ := (pr.dvd_mul.mp dyz).resolve_left dy
    have tpos : 0<t := by
      by_contra! hn
      have hz : t=0 := by omega
      rw [hz,mul_zero] at ht
      omega
    refine Or.inr ⟨y,t,tpos,hxy,hpx,dy,?_⟩
    apply Nat.mul_left_cancel pr.pos
    rw [ht] at E
    nlinarith only [E]

/-- For a prime denominator p≠5, every ordered representation has
5x ≤ 2p+1. A single p-divisible denominator pt forces p | 5t−1. -/
theorem first_denominator_bound {p x y z : ℕ} (pr : p.Prime) (hne : p≠5)
    (rep : Represents p x y z) : 5*x≤2*p+1 := by
  obtain h|⟨u,t,ht,hxu,hx,hu,eq⟩ := representation_denominator_cases pr hne rep
  · omega
  · exact lone_multiple pr ht hxu hx hu eq

/-- The entire open prime problem can use offsets 1,...,a when p=5a+1.
This is an exact finite divisor test using divisors of (a+h)² only. -/
theorem representation_iff_finite_offsets {a : ℕ} (pp : (5*a+1).Prime) :
    (∃ x y z, Represents (5*a+1) x y z) ↔
    ∃ h : ℕ, 0<h ∧ h≤a ∧ ∃ e : ℕ, e∣(a+h)^2 ∧
      (5*h-1∣5*e+1 ∨ 5*h-1∣a+h+e) := by
  constructor
  · rintro ⟨x,y,z,rep⟩
    have bound := first_denominator_bound pp (by omega) rep
    have hlt : 5*a+1 < 5*x := by
      obtain ⟨hx,hxy,hyz,he⟩ := rep
      have hpn : (0:ℚ)<5*a+1 := by positivity
      have hxn : (0:ℚ)<x := Nat.cast_pos.mpr hx
      have hyq : (0:ℚ)<y := Nat.cast_pos.mpr (by omega)
      have hzq : (0:ℚ)<z := Nat.cast_pos.mpr (by omega)
      have hypos : (0:ℚ)<1/y := by positivity
      have hzpos : (0:ℚ)<1/z := by positivity
      have hrat : (1:ℚ)/x < 5/(5*a+1) := by push_cast at he; linarith only [he,hypos,hzpos]
      have hh := (div_lt_div_iff₀ hxn hpn).mp hrat
      exact_mod_cast (by simpa using hh : (5:ℚ)*a+1<5*x)
    let h := x-a
    have hh : 0<h := by dsimp [h]; omega
    have hle : h≤a := by dsimp [h]; omega
    have he : a+h=x := by dsimp [h]; omega
    refine ⟨h,hh,hle,(arbitrary_offset_iff pp hh hle).mp ?_⟩
    exact ⟨y,z,he ▸ rep⟩
  · rintro ⟨h,hh,hle,H⟩
    exact ⟨a+h,(arbitrary_offset_iff pp hh hle).mpr H⟩

#print axioms first_denominator_bound
#print axioms representation_iff_finite_offsets

end Erdos242Egyptian
