module
public import ShiftedDualDivisors
public section

namespace Erdos242Egyptian

/-- A factorization of p−1 exposes a translated denominator at scale m.
Each divisor of the fixed scale contributes its own forbidden class
for every divisor of the variable cofactor. -/
theorem scaled_shifted_divisor {a m b c d : ℕ} (pp : (5*a+1).Prime)
    (hm : 1<m) (hm5 : ¬5∣m) (fact : 5*a=m*b)
    (hc : c∣m) (hd : d∣b+1) (target : 5*(m-1)∣d+c) :
    ∃ x y z, Represents (5*a+1) x y z := by
  obtain ⟨f,hf⟩ := hc
  let q := f*d
  have shift : 5*a+1+(m-1)=m*(b+1) := by
    rw [fact, Nat.mul_succ]
    omega
  have qd : q∣5*a+1+(m-1) := by
    rw [shift]
    exact Nat.mul_dvd_mul (hf ▸ dvd_mul_left f c) hd
  have hit : 5*(m-1)∣q+m := by
    have mul := target.trans (dvd_mul_left (d+c) f)
    rwa [mul_add, mul_comm f c, ←hf] at mul
  have p5 : Nat.Prime 5 := by decide
  have cop : q.Coprime 5 := by
    apply (p5.coprime_iff_not_dvd.mpr ?_).symm
    intro bad
    have qplus : 5∣q+m := (dvd_mul_right 5 (m-1)).trans hit
    exact hm5 ((Nat.dvd_add_right bad).mp qplus)
  have qlarge : 1<q := by
    have le := Nat.le_of_dvd (by omega : 0<q+m) hit
    omega
  obtain ⟨y,z,h⟩ := shifted_dual_divisor pp qlarge cop qd (by simpa [show q+(m-1)+1=q+m by omega] using hit)
  exact ⟨_,y,z,h⟩

/-- Every scale dividing 1260 contributes these simultaneous divisor
restrictions to a counterexample in the registered residual class. -/
theorem residual_scaled_shifted_avoids {k m l c d : ℕ} (pp : (1260*k+1).Prime)
    (fail : ¬∃ x y z, Represents (1260*k+1) x y z)
    (hm : 1<m) (hm5 : ¬5∣m) (scale : m*l=1260) (hc : c∣m) (hd : d∣l*k+1) :
    ¬5*(m-1)∣d+c := by
  intro target
  have eq : 5*(252*k)+1=1260*k+1 := by ring
  have fact : 5*(252*k)=m*(l*k) := by
    rw [←Nat.mul_assoc m l k,scale]
    ring
  obtain ⟨x,y,z,h⟩ := scaled_shifted_divisor (eq ▸ pp) hm hm5 fact hc hd target
  exact fail ⟨x,y,z,eq ▸ h⟩


#print axioms scaled_shifted_divisor
#print axioms residual_scaled_shifted_avoids
end Erdos242Egyptian
