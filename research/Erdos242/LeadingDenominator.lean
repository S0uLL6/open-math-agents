module
public import DivisorSieve
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public section

namespace Erdos242Egyptian

@[expose] def Represents (p x y z : ℕ) : Prop :=
  1 ≤ x ∧ x < y ∧ y < z ∧ (5/p : ℚ) = 1/x + 1/y + 1/z

/-- An integer certificate for three strictly increasing denominators. -/
theorem split_certificate {p x d e t : ℕ} (hp : 5 ≤ p) (hx : 0 < x)
    (hd : 0 < d) (he : 1 < e) (h5 : 5*x = p+4)
    (ha : p*x = d*e) (ht : 4*t = e+1) :
    Represents p x (d*t) (p*x*t) := by
  have htpos : 0 < t := by omega
  have hfour : 4*(d*t) = p*x+d := calc
    4*(d*t) = d*(4*t) := by ring
    _ = p*x+d := by rw [ht, ha]; ring
  have hpx : 5*x ≤ p*x := Nat.mul_le_mul_right x hp
  have dz : d < p*x := by
    rw [ha]
    simpa using Nat.mul_lt_mul_of_pos_left he hd
  refine ⟨hx, by omega, Nat.mul_lt_mul_of_pos_right dz htpos, ?_⟩
  push_cast
  have hp' : (p:ℚ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  have hx' : (x:ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hx)
  have hd' : (d:ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hd)
  have he' : (e:ℚ) ≠ 0 := by exact_mod_cast (show e ≠ 0 by omega)
  have ht' : (t:ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt htpos)
  have h5' : 5*(x:ℚ) = p+4 := by exact_mod_cast h5
  have ha' : (p:ℚ)*x = d*e := by exact_mod_cast ha
  have h4' : 4*(t:ℚ) = e+1 := by exact_mod_cast ht
  have hfirst : (5:ℚ)/p = 1/x + 4/(p*x) := by
    field_simp
    linear_combination h5'
  have hlast : (4:ℚ)/(p*x) = 1/(d*t) + 1/(p*x*t) := by
    rw [ha']
    field_simp
    linear_combination h4'
  calc
    (5:ℚ)/p = 1/x + 4/(p*x) := hfirst
    _ = 1/x + 1/(d*t) + 1/(p*x*t) := by rw [hlast]; ring

/-- A divisor congruent to three modulo four of the least possible
denominator gives an explicit ordered representation. -/
theorem solve_of_divisor_three {p x d : ℕ} (hp : 5 ≤ p)
    (hp4 : p % 4 = 1) (h5 : 5*x = p+4) (hd : d ∣ x) (hd4 : d % 4 = 3) :
    ∃ y z : ℕ, Represents p x y z := by
  have hx : 0 < x := by omega
  have hdpos : 0 < d := by omega
  obtain ⟨b, hb⟩ := hd
  have bpos : 0 < b := by by_contra! h; simp_all
  have ha : p*x = d*(p*b) := by rw [hb]; ring
  have hpb : p ≤ p*b := by simpa using Nat.mul_le_mul_left p bpos
  have hx4 : x % 4 = 1 := by omega
  have hm : (d % 4 * (b % 4)) % 4 = 1 := by rw [←Nat.mul_mod, ← hb, hx4]
  rw [hd4] at hm
  have hb4 : b % 4 = 3 := by omega
  have hpb4 : (p*b)%4 = 3 := by rw [Nat.mul_mod, hp4, hb4]
  exact ⟨_, _, split_certificate hp hx hdpos (by omega) h5 ha (t := (p*b+1)/4) (by omega)⟩

/-- The four registered residue classes make this divisor test sufficient
without using either primality of p or the sieve on p+1. -/
theorem registered_solve_of_divisor {p d : ℕ} (hp : 5 ≤ p)
    (hres : p % 420 = 1 ∨ p % 420 = 121 ∨ p % 420 = 181 ∨ p % 420 = 361)
    (hd : d ∣ (p+4)/5) (hd4 : d % 4 = 3) :
    ∃ x y z : ℕ, Represents p x y z := by
  refine ⟨(p+4)/5, solve_of_divisor_three hp ?_ ?_ hd hd4⟩
  all_goals rcases hres with h|h|h|h <;> omega

#print axioms split_certificate
#print axioms solve_of_divisor_three
#print axioms registered_solve_of_divisor

end Erdos242Egyptian
