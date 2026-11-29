module
public import LeadingDenominator
public section

namespace Erdos242Egyptian

/-- A divisor pair of (px)² gives the two remaining denominators whenever
both factors have the opposite residue to px modulo 5x-p. -/
theorem factor_pair {p x m d e : ℕ} (hm : 0 < m) (hp : m < p) (hx : 0 < x)
    (h5 : 5*x = p+m) (hd : d < p*x) (hf : d*e=(p*x)^2)
    (hdy : m ∣ p*x+d) (hez : m ∣ p*x+e) :
    ∃ y z, Represents p x y z := by
  let A := p*x
  change d*e = A^2 at hf
  change d < A at hd
  obtain ⟨y, hy⟩ := hdy
  obtain ⟨z, hz⟩ := hez
  change A+d=m*y at hy
  change A+e=m*z at hz
  have hxy : x < y := by
    have ha : m*x < A := Nat.mul_lt_mul_of_pos_right hp hx
    exact Nat.lt_of_mul_lt_mul_left (show m*x < m*y by omega)
  have hde : d < e := by
    by_contra! he
    have hsmall := Nat.mul_le_mul_left d he
    have hsquare := Nat.mul_self_lt_mul_self hd
    nlinarith only [hf, hsmall, hsquare]
  have hyz : y < z := Nat.lt_of_mul_lt_mul_left (show m*y<m*z by omega)
  have hmprod : m*(m*y*z) = m*(A*(y+z)) := calc
    m*(m*y*z) = (m*y)*(m*z) := by ring
    _ = (A+d)*(A+e) := by rw [←hy, ←hz]
    _ = A*((A+d)+(A+e)) := by nlinarith only [hf]
    _ = m*(A*(y+z)) := by rw [hy, hz]; ring
  have hprod : m*y*z = p*x*(y+z) := Nat.mul_left_cancel hm hmprod
  have h5' : 5*(x:ℚ)=p+m := by exact_mod_cast h5
  have hprod' : (m:ℚ)*y*z=(p:ℚ)*x*(y+z) := by exact_mod_cast hprod
  have hp' : (p:ℚ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  have hx' : (x:ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hx)
  have hy' : (y:ℚ) ≠ 0 := by exact_mod_cast (show y ≠ 0 by omega)
  have hz' : (z:ℚ) ≠ 0 := by exact_mod_cast (show z ≠ 0 by omega)
  have hfirst : (5:ℚ)/p = 1/x + m/(p*x) := by field_simp; linear_combination h5'
  have hrest : (m:ℚ)/(p*x) = 1/y+1/z := by field_simp; linear_combination hprod'
  exact ⟨y, z, hx, hxy, hyz, by rw [hfirst, hrest]; ring⟩

/-- For the second denominator x=(p+9)/5, it is enough to find the
required residue among the divisors of x². Its paired divisor is automatic. -/
theorem solve_second_of_divisor {p x d : ℕ} (hp : 9 < p) (hp3 : p % 3 = 1)
    (h5 : 5*x=p+9) (hd : d ∣ x^2) (h9 : 9 ∣ p*x+d) :
    ∃ y z, Represents p x y z := by
  have hx : 0 < x := by omega
  have hxp : x < p := by omega
  have x2pos := Nat.pow_pos hx (n := 2)
  have hdx := Nat.le_of_dvd x2pos hd
  have hsmall : d < p*x := by
    have h := Nat.mul_lt_mul_of_pos_right hxp hx
    nlinarith only [h, hdx]
  have hxA : x^2 ∣ (p*x)^2 := by rw [mul_pow]; exact dvd_mul_left _ _
  obtain ⟨e, he⟩ := dvd_trans hd hxA
  apply factor_pair (m := 9) (d := d) (e := e) (by decide) hp hx h5 hsmall he.symm h9
  have hx3 : x%3=2 := by omega
  have ha3 : p*x % 3 = 2 := by rw [Nat.mul_mod, hp3, hx3]
  let A := p*x
  change 9 ∣ A+d at h9
  change 9 ∣ A+e
  change A%3=2 at ha3
  have eq : ((d%9)*(e%9))%9 = ((A%9)*(A%9))%9 := by
    rw [←Nat.mul_mod, ←Nat.mul_mod, ←he, pow_two]
  have modA : A%9=2 ∨ A%9=5 ∨ A%9=8 := by omega
  apply Nat.dvd_of_mod_eq_zero
  rcases modA with h|h|h
  · have hh : d%9=7 := by omega
    rw [hh, h] at eq
    omega
  · have hh : d%9=4 := by omega
    rw [hh, h] at eq
    omega
  · have hh : d%9=1 := by omega
    rw [hh, h] at eq
    omega

/-- Two of the three possible residues modulo nine have explicit
representations at the second denominator. -/
theorem second_four_or_seven_mod_nine {p x : ℕ} (hp : 9 < p)
    (h5 : 5*x=p+9) (hodd : p%4=1) (h9 : p%9=4 ∨ p%9=7) :
    ∃ y z, Represents p x y z := by
  have hx : 0 < x := by omega
  have hx2 : 2 ∣ x := Nat.dvd_of_mod_eq_zero (by omega)
  have hd4 : 4 ∣ x^2 := by simpa using (pow_dvd_pow_of_dvd hx2 2)
  rcases h9 with h|h
  · apply solve_second_of_divisor hp (by omega) h5 hd4
    have hx9 : x%9=8 := by omega
    have hpx : (p*x)%9=5 := by rw [Nat.mul_mod, h, hx9]
    omega
  · apply solve_second_of_divisor (d := 1) hp (by omega) h5 (one_dvd _)
    have hx9 : x%9=5 := by omega
    have hpx : (p*x)%9=8 := by rw [Nat.mul_mod, h, hx9]
    omega

/-- In the last class p=1 mod 9, every divisor of half the second
denominator that differs from 1 modulo 9 yields a solution. -/
theorem second_of_half_divisor {p x w r : ℕ} (hp : 9 < p) (h5 : 5*x=p+9)
    (hw : x=2*w) (hp9 : p%9=1) (hr : r ∣ w) (hr9 : r%9 ≠ 1) :
    ∃ y z, Represents p x y z := by
  have hx9 : x%9=2 := by omega
  have hw9 : w%9=1 := by omega
  obtain ⟨b, hb⟩ := hr
  have hpx : (p*x)%9=2 := by rw [Nat.mul_mod, hp9, hx9]
  have hbadd {d : ℕ} (hbase : d ∣ 4*r^2) (hm : d%9=7) :
      ∃ y z, Represents p x y z := by
    have whole : 4*r^2 ∣ x^2 := ⟨b^2, by rw [hw, hb]; ring⟩
    apply solve_second_of_divisor hp (by omega) h5 (dvd_trans hbase whole)
    omega
  have cop : ¬ 3 ∣ r := by
    intro h
    have : 3 ∣ w := dvd_trans h ⟨b, hb⟩
    omega
  have hs : r%9=2 ∨ r%9=4 ∨ r%9=5 ∨ r%9=7 ∨ r%9=8 := by omega
  rcases hs with h|h|h|h|h
  · apply hbadd (d := 4*r^2) dvd_rfl
    rw [pow_two, Nat.mul_mod, Nat.mul_mod r r, h]
  · apply hbadd (d := 4*r) ⟨r, by ring⟩
    rw [Nat.mul_mod, h]
  · apply hbadd (d := r^2) ⟨4, by ring⟩
    rw [pow_two, Nat.mul_mod, h]
  · exact hbadd (d := r) ⟨4*r, by ring⟩ h
  · apply hbadd (d := 2*r) ⟨2*r, by ring⟩
    rw [Nat.mul_mod, h]

/-- Therefore failure on a registered class forces p=1 mod 9 and all
divisors of (p+9)/10 to equal 1 mod 9. -/
theorem second_obstruction {p : ℕ} (hp : 9 < p)
    (hres : p % 420 = 1 ∨ p % 420 = 121 ∨ p % 420 = 181 ∨ p % 420 = 361)
    (hn : ¬ ∃ y z, Represents p ((p+9)/5) y z) :
    p%9=1 ∧ ∀ r : ℕ, r ∣ (p+9)/10 → r%9=1 := by
  have h5 : 5*((p+9)/5)=p+9 := by rcases hres with h|h|h|h <;> omega
  have hp4 : p%4=1 := by rcases hres with h|h|h|h <;> omega
  have hp3 : p%3=1 := by rcases hres with h|h|h|h <;> omega
  have hw : (p+9)/5=2*((p+9)/10) := by omega
  have hp9 : p%9=1 := by
    by_contra! h
    exact hn (second_four_or_seven_mod_nine hp h5 hp4 (by omega))
  refine ⟨hp9, ?_⟩
  intro r hr
  by_contra! h
  exact hn (second_of_half_divisor hp h5 hw hp9 hr h)

#print axioms factor_pair
#print axioms solve_second_of_divisor
#print axioms second_four_or_seven_mod_nine
#print axioms second_of_half_divisor
#print axioms second_obstruction

end Erdos242Egyptian
