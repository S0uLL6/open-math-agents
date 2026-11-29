module

public import DivisorPairs

@[expose] public section
namespace Erdos470PrimePairs

/-- The line of slope minus k² meeting the square hyperbola at its tangent has
a squared residual on its lower side. -/
theorem tangent_identity {s k a : ℕ} (ha : 2*k*a ≤ s) :
    s^2 = 4*a*(k*(s-k*a)) + (s-2*k*a)^2 := by
  let r := s-2*k*a
  have hs : s = k*a+k*a+r := by
    change s=k*a+k*a+(s-2*k*a)
    have h3 : 2*k*a=k*a+k*a := by ring
    omega
  have hb : s-k*a=k*a+r := by omega
  change s^2=4*a*(k*(s-k*a))+r^2
  rw [hb,hs]; ring

/-- This line gives the actual quotient and the required half-remainder test
exactly when its squared residual fits in the geometric window. -/
theorem tangent_quotient_iff {s F k a : ℕ} (hF : s^2=4*F+1) (ha : 2*k*a ≤ s) :
    (F/a=k*(s-k*a) ∧ 2*(F%a)<a) ↔ (s-2*k*a)^2<2*a := by
  let b := k*(s-k*a)
  have hline : s^2=4*a*b+(s-2*k*a)^2 := tangent_identity ha
  have hdiv := Nat.div_add_mod F a
  constructor
  · rintro ⟨hb,hr⟩
    change F/a=b at hb
    rw [hb] at hdiv
    nlinarith only [hdiv,hline,hF,hr]
  · intro hgap
    have hlo : b*a ≤ F := by
      by_contra! h
      nlinarith only [hline,hF,h,Nat.zero_le ((s-2*k*a)^2)]
    have hhi : F < (b+1)*a := by nlinarith only [hline,hF,hgap]
    have hb : F/a=b := Nat.div_eq_of_lt_le hlo hhi
    rw [hb] at hdiv
    exact ⟨hb,by nlinarith only [hdiv,hline,hF,hgap]⟩

/-- The two prime candidates along the progression have the same weighted sum. -/
theorem tangent_weighted_sum {s k a : ℕ} (ha : k*a ≤ s) :
    k^2*(s+2*a) + (s+2*(k*(s-k*a))) = (k+1)^2*s := by
  have h := Nat.sub_add_cancel ha
  calc
    _ = k^2*s+s+2*k*((s-k*a)+k*a) := by ring
    _ = _ := by rw [h]; ring

/-- For every slope k² with k≥2 this gives J+1 consecutive admissible lower
half-shifts. The upper half-shifts form an arithmetic progression of step k². -/
theorem tangent_block {s F k J : ℕ} (hF : s^2=4*F+1) (hk : 2 ≤ k)
    (hsize : 2*k*(2*k^2*(J+1)^2+J+1) ≤ s) :
    let A := s/(2*k)
    let B := k*(s-k*A)
    ∀ j ≤ J, let a := A-j
             let b := B+k^2*j
             0<a ∧ 2*a<s ∧ F/a=b ∧ 2*(F%a)<a ∧ k^2*(s+2*a)+(s+2*b)=(k+1)^2*s := by
  let A := s/(2*k)
  let B := k*(s-k*A)
  let R := s%(2*k)
  have hpos : 0 < 2*k := by omega
  have hA : 2*k^2*(J+1)^2+J+1 ≤ A := (Nat.le_div_iff_mul_le hpos).mpr
    (by simpa only [Nat.mul_comm (2*k)] using hsize)
  have hdec : 2*k*A+R=s := Nat.div_add_mod _ _
  have hR : R<2*k := Nat.mod_lt _ hpos
  have hkA : k*A ≤ s := by nlinarith only [hdec,Nat.zero_le R,Nat.zero_le (k*A)]
  have h4A : 4*A ≤ s := by
    have h := Nat.mul_le_mul_right A (show 4 ≤ 2*k by omega)
    omega
  dsimp only
  intro j hj
  let a := A-j
  have hjA : j ≤ A := by omega
  have haa : a+j=A := Nat.sub_add_cancel hjA
  have ha : 0<a := by omega
  have hsum := congrArg (fun x : ℕ => k*x) haa
  change k*(a+j)=k*A at hsum
  rw [Nat.mul_add] at hsum
  have hdelta : s-2*k*a=R+2*k*j := by
    have hlin := congrArg (fun x : ℕ => 2*k*x) haa
    change (2*k)*(a+j)=(2*k)*A at hlin
    rw [Nat.mul_add] at hlin; omega
  have hsmall : 2*k*a ≤ s := by
    have h := Nat.mul_le_mul_left (2*k) (show a ≤ A by omega)
    omega
  have hdb : s-2*k*a ≤ 2*k*(J+1) := by
    rw [hdelta, Nat.mul_succ]
    have h := Nat.mul_le_mul_left (2*k) hj
    omega
  have hdsq := Nat.pow_le_pow_left hdb 2
  rw [show (2*k*(J+1))^2=2*(2*k^2*(J+1)^2) by ring] at hdsq
  have hgap : (s-2*k*a)^2 < 2*a := by omega
  have hbase : s-k*a = (s-k*A)+k*j := by omega
  have heu : k*(s-k*a) = B+k^2*j := by rw [hbase]; dsimp [B]; ring
  obtain ⟨hb,hr⟩ := (tangent_quotient_iff hF hsmall).mpr hgap
  refine ⟨ha,by change 2*a<s; omega,hb.trans heu,hr,?_⟩
  change k^2*(s+2*a)+(s+2*(B+k^2*j))=(k+1)^2*s
  rw [← heu]; apply tangent_weighted_sum (by omega : k*a ≤ s)

/-- One prime representation on any of the interior blocks suffices for the
registered pair criterion. -/
theorem pairAt_of_tangent_block {s F k J : ℕ} (hs : Odd s) (hs2 : 2 ≤ s)
    (hF : s^2=4*F+1) (hk : 2 ≤ k) (hsize : 2*k*(2*k^2*(J+1)^2+J+1) ≤ s)
    (hj : ∃ j ≤ J, (s+2*(s/(2*k)-j)).Prime ∧
      (s+2*(k*(s-k*(s/(2*k)))+k^2*j)).Prime) : PairAt s := by
  obtain ⟨j,hj,hp,hq⟩ := hj
  obtain ⟨ha,has,hb,hr,_⟩ := tangent_block hF hk hsize j hj
  apply (pairAt_iff_half_remainder hs hs2 hF).mpr
  exact ⟨_,ha,has,hp,hb ▸ hq,hr⟩

/-- The interiors of the lower-sided tangent blocks with different slopes are
disjoint in a. At one half-shift the tangent quotient strictly increases in k. -/
theorem ordered_tangent_values {s a k l : ℕ} (ha : 0<a) (hkl : k<l) (hs : 2*l*a ≤ s) :
    k*(s-k*a)<l*(s-l*a) := by
  have hcmp := Nat.mul_lt_mul_of_pos_right (show k+l < 2*l by omega) ha
  have hstrict : (k+l)*a < s := by omega
  let r := s-(k+l)*a
  have hr : 0 < r := Nat.sub_pos_of_lt hstrict
  have hsum := Nat.sub_add_cancel hstrict.le
  change r+(k+l)*a=s at hsum
  rw [Nat.add_mul] at hsum
  have hleft : s-k*a=l*a+r := by omega
  have hright : s-l*a=k*a+r := by omega
  rw [hleft,hright]
  nlinarith only [Nat.mul_lt_mul_of_pos_right hkl hr]

/-- Two distinct lower tangent windows cannot represent the same half-shift. -/
theorem tangent_window_unique {s F a k l : ℕ} (hF : s^2=4*F+1) (ha : 0<a)
    (hk : 2*k*a≤s) (hl : 2*l*a≤s) (ek : (s-2*k*a)^2<2*a) (el : (s-2*l*a)^2<2*a) : k=l := by
  have bk := ((tangent_quotient_iff hF hk).mpr ek).1
  have bl := ((tangent_quotient_iff hF hl).mpr el).1
  rcases lt_trichotomy k l with h | h | h
  · have hlt := ordered_tangent_values ha h hl; omega
  · exact h
  · have hlt := ordered_tangent_values ha h hk; omega

/-- Any arithmetic run of admissible reciprocals has controlled length. It is
enough to test the two endpoints and the midpoint, even for a non-square slope. -/
theorem progression_curvature {F A B c h : ℕ}
    (hL : F/A=B+2*c*h) (hM : F/(A+h)=B+c*h) (hR : F/(A+2*h)=B)
    (rL : 2*(F%A)<A) (rR : 2*(F%(A+2*h))<A+2*h) : 2*c*h^2 < A+h := by
  have left := Nat.div_add_mod F A
  have middle := Nat.div_add_mod F (A+h)
  have right := Nat.div_add_mod F (A+2*h)
  rw [hL] at left; rw [hM] at middle; rw [hR] at right
  nlinarith only [left,middle,right,rL,rR,Nat.zero_le (F%(A+h))]

/-- In the lower-sided region for slope k² the curvature obstruction gives the
same square-root scale as the explicit construction, with a numerical constant. -/
theorem tangent_curvature_scale {s F A B k h : ℕ} (hk : 0<k) (hcenter : 2*k*(A+h)≤s)
    (hL : F/A=B+2*k^2*h) (hM : F/(A+h)=B+k^2*h) (hR : F/(A+2*h)=B)
    (rL : 2*(F%A)<A) (rR : 2*(F%(A+2*h))<A+2*h) : 4*k^3*h^2<s := by
  have hcur := progression_curvature hL hM hR rL rR
  have hmul := Nat.mul_lt_mul_of_pos_left hcur (show 0<2*k by omega)
  calc
    _ = 2*k*(2*k^2*h^2) := by ring
    _ < s := hmul.trans_le hcenter

end Erdos470PrimePairs
