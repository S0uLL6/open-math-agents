module
public import GeneralCriterion
public import ThirdCriterion
public import Mathlib.Data.Nat.ModEq
public section

namespace Erdos242Egyptian

/-- Nine of the eighteen nonzero classes modulo 19 have a representation
at the fourth possible denominator when p=1 modulo 20. -/
theorem fourth_nine_classes {p : ℕ} (hlarge : 19 < p) (h20 : p%20=1)
    (hclass : p%19=3 ∨ p%19=6 ∨ p%19=9 ∨ p%19=13 ∨ p%19=14 ∨
      p%19=15 ∨ p%19=16 ∨ p%19=17 ∨ p%19=18) :
    ∃ y z, Represents p ((p+19)/5) y z := by
  let x := (p+19)/5
  let w := (p+19)/20
  have hw : x=4*w := by dsimp [x,w]; omega
  have h5 : 5*x=p+19 := by dsimp [x]; omega
  have hw20 : 20*w=p+19 := by dsimp [w]; omega
  have hx : 0 < x := by omega
  have sel {r k j : ℕ} (hr : p%19=r) (hunit : 0<(4*r)%19)
      (hrpos : 0<r) (hk : k ∣ 16) (hj : j≤2)
      (cert : (r*(4*r)+k*r^j)%19=0) :
      ∃ y z, Represents p x y z := by
    have hpr : Nat.ModEq 19 p r := by unfold Nat.ModEq; omega
    have hwr : Nat.ModEq 19 w r := by unfold Nat.ModEq; omega
    have hxr : Nat.ModEq 19 x (4*r) := by rw [hw]; exact hwr.mul_left 4
    have hxrem : x%19=(4*r)%19 := hxr
    have pr19 : Nat.Prime 19 := by decide
    have cop : Nat.Coprime 19 (p*x) := by
      apply pr19.coprime_iff_not_dvd.mpr
      intro hd
      rcases pr19.dvd_mul.mp hd with h|h <;> omega
    apply (coprime_factor_iff (m:=19) (by decide) hlarge hx h5 cop).mpr
    have hdx : k*w^j ∣ x^2 := by
      rw [hw,mul_pow]
      exact Nat.mul_dvd_mul hk (pow_dvd_pow w hj)
    have hxA : x^2 ∣ (p*x)^2 := by rw [mul_pow]; exact dvd_mul_left _ _
    refine ⟨k*w^j, dvd_trans hdx hxA, Nat.dvd_of_mod_eq_zero ?_⟩
    have htotal : (p*x+k*w^j)%19=(r*(4*r)+k*r^j)%19 :=
      (hpr.mul hxr).add ((hwr.pow j).mul_left k)
    exact htotal.trans cert
  rcases hclass with h|h|h|h|h|h|h|h|h
  · exact sel (k:=2) (j:=0) h (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact sel (k:=8) (j:=0) h (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact sel (k:=2) (j:=1) h (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact sel (k:=8) (j:=0) h (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact sel (k:=1) (j:=1) h (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact sel (k:=16) (j:=1) h (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact sel (k:=2) (j:=0) h (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact sel (k:=8) (j:=1) h (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact sel (k:=4) (j:=1) h (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Any counterexample in the registered class survives only in nine
residue classes modulo 19, alongside all previous conditions. -/
theorem fourth_obstruction {p : ℕ} (pp : p.Prime) (hp : 19 < p) (h20 : p%20=1)
    (hn : ¬∃ x y z, Represents p x y z) :
    p%19=1 ∨ p%19=2 ∨ p%19=4 ∨ p%19=5 ∨ p%19=7 ∨
    p%19=8 ∨ p%19=10 ∨ p%19=11 ∨ p%19=12 := by
  have hnz : p%19≠0 := by
    intro h
    have eq := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 19) pp).mp
      (Nat.dvd_of_mod_eq_zero h)
    omega
  by_contra! h
  have classes : p%19=3 ∨ p%19=6 ∨ p%19=9 ∨ p%19=13 ∨ p%19=14 ∨
       p%19=15 ∨ p%19=16 ∨ p%19=17 ∨ p%19=18 := by omega
  exact hn ⟨_,fourth_nine_classes hp h20 classes⟩

#print axioms fourth_nine_classes
#print axioms fourth_obstruction

end Erdos242Egyptian
