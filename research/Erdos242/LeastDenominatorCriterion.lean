module
public import LeadingDenominator
public import Mathlib.Data.Nat.Factorization.Induction
public section

namespace Erdos242Egyptian

theorem prime_three_of_mod_four :
    ∀ n : ℕ, n % 4 = 3 → ∃ r, r.Prime ∧ r ∣ n ∧ r % 4 = 3 := by
  apply Nat.recOnMul
  · intro h; contradiction
  · intro h; contradiction
  · intro p hp h
    exact ⟨p, hp, dvd_rfl, h⟩
  · intro a b ia ib h
    rw [Nat.mul_mod] at h
    by_cases ha : a % 4 = 3
    · obtain ⟨r, hr, hd, hm⟩ := ia ha
      exact ⟨r, hr, dvd_mul_of_dvd_left hd b, hm⟩
    · have hcases : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 := by omega
      have hb : b % 4 = 3 := by
        rcases hcases with hh|hh|hh <;> rw [hh] at h <;> omega
      obtain ⟨r, hr, hd, hm⟩ := ib hb
      exact ⟨r, hr, dvd_mul_of_dvd_right hd a, hm⟩

/-- Necessity of the divisor test at the minimal denominator. The usual
identity (4y-A)(4z-A)=A² is applied with A=px. -/
theorem prime_three_of_represents {p x y z : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1)
    (h5 : 5*x = p+4) (rep : Represents p x y z) :
    ∃ r : ℕ, r.Prime ∧ r ∣ x ∧ r % 4 = 3 := by
  obtain ⟨hx, hxy, hyz, hrat⟩ := rep
  have hpx : 0 < p*x := Nat.mul_pos hp.pos hx
  have hy : 0 < y := by omega
  have hz : 0 < z := by omega
  have hp' : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hx' : (x:ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hx)
  have hy' : (y:ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hy)
  have hz' : (z:ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hz)
  have h5' : 5*(x:ℚ) = p+4 := by exact_mod_cast h5
  have hfirst : (5:ℚ)/p = 1/x + 4/(p*x) := by
    field_simp
    linear_combination h5'
  have hegypt : (4:ℚ)/(p*x) = 1/y + 1/z := by linarith
  have hprod' : (4:ℚ)*y*z = (p:ℚ)*x*(y+z) := by
    field_simp at hegypt
    linear_combination hegypt
  have hprod : 4*y*z = p*x*(y+z) := by exact_mod_cast hprod'
  let A := p*x
  change 4*y*z = A*(y+z) at hprod
  have hAy : 0 < A*y := Nat.mul_pos hpx hy
  have hlt : A*z < 4*y*z := by nlinarith only [hprod, hAy]
  have hA : A < 4*y := Nat.lt_of_mul_lt_mul_right hlt
  have hAz : A < 4*z := by omega
  let u := 4*y-A
  let w := 4*z-A
  have hu : u+A = 4*y := by dsimp [u]; omega
  have hw : w+A = 4*z := by dsimp [w]; omega
  have e1 : (u+A)*(w+A) = 16*y*z := by rw [hu, hw]; ring
  have e2 : A*(u+A)+A*(w+A) = 4*(A*(y+z)) := by rw [hu, hw]; ring
  have e3 : u*w = A^2 := by nlinarith only [e1, e2, hprod]
  have hx4 : x % 4 = 1 := by omega
  have hA4 : A % 4 = 1 := by dsimp [A]; rw [Nat.mul_mod, hp4, hx4]
  have hu4 : u % 4 = 3 := by omega
  obtain ⟨r, hr, hrdu, hr4⟩ := prime_three_of_mod_four u hu4
  have hrd : r ∣ A^2 := by rw [← e3]; exact dvd_mul_of_dvd_left hrdu w
  rcases hr.dvd_mul.mp (hr.dvd_of_dvd_pow hrd : r ∣ p*x) with hrp|hrx
  · have eq := (Nat.prime_dvd_prime_iff_eq hr hp).mp hrp
    omega
  · exact ⟨r, hr, hrx, hr4⟩

/-- With the smallest possible first denominator, solvability is equivalent
to a prime 3 mod 4 dividing that denominator. -/
theorem least_denominator_iff {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hres : p % 420 = 1 ∨ p % 420 = 121 ∨ p % 420 = 181 ∨ p % 420 = 361) :
    (∃ y z, Represents p ((p+4)/5) y z) ↔
      ∃ r : ℕ, r.Prime ∧ r ∣ (p+4)/5 ∧ r % 4 = 3 := by
  have hp4 : p % 4 = 1 := by rcases hres with h|h|h|h <;> omega
  have h5 : 5*((p+4)/5) = p+4 := by rcases hres with h|h|h|h <;> omega
  constructor
  · rintro ⟨y, z, rep⟩
    exact prime_three_of_represents hp hp4 h5 rep
  · rintro ⟨r, _, hd, hr4⟩
    exact solve_of_divisor_three hp5 hp4 h5 hd hr4

#print axioms prime_three_of_mod_four
#print axioms prime_three_of_represents
#print axioms least_denominator_iff

end Erdos242Egyptian
