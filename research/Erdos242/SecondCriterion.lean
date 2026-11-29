module
public import SecondDenominator
public import Mathlib.Algebra.GCDMonoid.Nat
public import Mathlib.Algebra.GCDMonoid.Basic
public section

namespace Erdos242Egyptian

/-- A representation with designated first denominator x forces a positive
divisor of (px)² equal to -px modulo the residual numerator. -/
theorem factor_of_represents {p x m y z : ℕ} (hp : 0 < p) (hm : 0 < m)
    (h5 : 5*x=p+m) (rep : Represents p x y z) :
    ∃ d : ℕ, 0 < d ∧ d ∣ (p*x)^2 ∧ m ∣ p*x+d := by
  obtain ⟨hx, hxy, hyz, hrat⟩ := rep
  have hpx : 0 < p*x := Nat.mul_pos hp hx
  have hy : 0 < y := by omega
  have hz : 0 < z := by omega
  have hp' : (p:ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hp)
  have hx' : (x:ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hx)
  have hy' : (y:ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hy)
  have hz' : (z:ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hz)
  have h5' : 5*(x:ℚ)=p+m := by exact_mod_cast h5
  have hfirst : (5:ℚ)/p = 1/x + m/(p*x) := by field_simp; linear_combination h5'
  have hr : (m:ℚ)/(p*x) = 1/y+1/z := by linarith
  have hprod' : (m:ℚ)*y*z=(p:ℚ)*x*(y+z) := by field_simp at hr; linear_combination hr
  have hprod : m*y*z = p*x*(y+z) := by exact_mod_cast hprod'
  let A := p*x
  change m*y*z = A*(y+z) at hprod
  have hAy : 0 < A*y := Nat.mul_pos hpx hy
  have hlt : A*z < m*y*z := by nlinarith only [hprod, hAy]
  have hA : A < m*y := Nat.lt_of_mul_lt_mul_right hlt
  have hAz : A < m*z := hA.trans (Nat.mul_lt_mul_of_pos_left hyz hm)
  let d := m*y-A
  let e := m*z-A
  have hd : d+A=m*y := by dsimp [d]; omega
  have he : e+A=m*z := by dsimp [e]; omega
  have e1 : (d+A)*(e+A) = m*(m*y*z) := by rw [hd, he]; ring
  have e2 : A*(d+A)+A*(e+A) = m*(A*(y+z)) := by rw [hd, he]; ring
  have e3 : d*e=A^2 := by rw [hprod] at e1; nlinarith only [e1, e2]
  exact ⟨d, by dsimp [d]; omega, ⟨e, e3.symm⟩, ⟨y, by change A+d=m*y; omega⟩⟩

private theorem products_one_mod_nine {a b : ℕ}
    (ha : ∀ d, d ∣ a → d%9=1) (hb : ∀ d, d ∣ b → d%9=1) :
    ∀ d, d ∣ a*b → d%9=1 := by
  intro d hd
  obtain ⟨u, v, hu, hv, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hd
  rw [Nat.mul_mod, ha u hu, hb v hv]

/-- Exact failure criterion for the second possible value x=(p+9)/5. -/
theorem second_denominator_iff {p : ℕ} (hp : p.Prime) (hsize : 9 < p)
    (hres : p % 420 = 1 ∨ p % 420 = 121 ∨ p % 420 = 181 ∨ p % 420 = 361) :
    (¬ ∃ y z, Represents p ((p+9)/5) y z) ↔
       p%9=1 ∧ ∀ r : ℕ, r ∣ (p+9)/10 → r%9=1 := by
  constructor
  · exact second_obstruction hsize hres
  · rintro ⟨hp9, half⟩ ⟨y, z, rep⟩
    let x := (p+9)/5
    let w := (p+9)/10
    have h5 : 5*x=p+9 := by dsimp [x]; rcases hres with h|h|h|h <;> omega
    have hw : x=2*w := by dsimp [x,w]; rcases hres with h|h|h|h <;> omega
    have hx9 : x%9=2 := by omega
    have hpx9 : (p*x)%9=2 := by rw [Nat.mul_mod, hp9, hx9]
    obtain ⟨d, _, hd, hm⟩ := factor_of_represents hp.pos (by decide : 0<9) h5 rep
    have hd7 : d%9=7 := by omega
    have primep : ∀ t, t ∣ p → t%9=1 := by
      intro t ht
      rcases (Nat.dvd_prime hp).mp ht with h|h
      · simp [h]
      · simpa [h] using hp9
    have allPw := products_one_mod_nine primep half
    have decomposition : (p*x)^2 = 4*((p*w)*(p*w)) := by rw [hw]; ring
    rw [decomposition] at hd
    obtain ⟨a, b, ha, hb, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hd
    have hb9 := products_one_mod_nine allPw allPw b hb
    rw [Nat.mul_mod, hb9] at hd7
    have ha4 := Nat.le_of_dvd (by decide : 0 < 4) ha
    omega

#print axioms factor_of_represents
#print axioms second_denominator_iff

end Erdos242Egyptian
