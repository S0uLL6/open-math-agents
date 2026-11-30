module
public import AllOffsets
public import JointLocalSieve
public section

namespace Erdos242Egyptian

open Finset

/-- The fixed factor r and any divisor of the remaining cofactor give a
splitting divisor whenever their powers of degree at most two hit the target. -/
theorem opposite_cofactor_hit {r b q i j : ℕ} (pp : (5*(r*b)+1).Prime)
    (hr : 0<r) (qd : q ∣ (5*r-1)*b+1) (hi : i≤2) (hj : j≤2)
    (hit : 5*r-1 ∣ r+r^i*q^j) :
    ∃ x y z, Represents (5*(r*b)+1) x y z := by
  let t := 5*r-1
  let B := t*(r*b)+r
  have fac : B=r*(t*b+1) := by dsimp [B]; ring
  have dd : r^i*q^j ∣ B^2 := by
    rw [fac,mul_pow]
    exact Nat.mul_dvd_mul (pow_dvd_pow _ hi) (pow_dvd_pow_of_dvd_of_le qd hj)
  have same : B+r^i*q^j ≡ r+r^i*q^j [MOD t] := by
    have main : B ≡ r [MOD t] := by
      change (t*(r*b)+r)%t=r%t
      simp
    exact main.add_right _
  have dh : t ∣ B+r^i*q^j := (same.dvd_iff (dvd_refl t)).mpr hit
  obtain ⟨h,_,_,_,_,_,_,rep⟩ := moving_dual_divisor pp hr ⟨_,dd,dh⟩
  exact ⟨r*b+h,rep⟩

/-- Residues tested using the two copies of the fixed factor and of a
candidate divisor in the square of the dual form. -/
@[expose] def oppositeForbidden (r : ℕ) : Finset ℕ :=
  (range (5*r-1)).filter fun s =>
    ∃ i : Fin 3, ∃ j : Fin 3, 5*r-1 ∣ r+r^i.val*s^j.val

theorem opposite_cofactor_avoids {r b q : ℕ} (pp : (5*(r*b)+1).Prime)
    (hr : 0<r) (fail : ¬∃ x y z, Represents (5*(r*b)+1) x y z)
    (qd : q ∣ (5*r-1)*b+1) : q%(5*r-1)∉oppositeForbidden r := by
  intro x
  obtain ⟨i,j,hit⟩ := (mem_filter.mp x).2
  have lift : r+r^i.val*(q%(5*r-1))^j.val ≡ r+r^i.val*q^j.val [MOD 5*r-1] :=
    (((Nat.mod_modEq q (5*r-1)).pow j.val).mul_left (r^i.val)).add_left r
  exact fail (opposite_cofactor_hit (i:=i.val) (j:=j.val) pp hr qd (by omega) (by omega)
    ((lift.dvd_iff (dvd_refl _)).mp hit))

/-- All divisors of every cofactor indexed by a divisor of 252 satisfy the
corresponding fixed-factor restriction for a residual prime counterexample. -/
theorem residual_opposite_avoids {k : ℕ} (pp : (1260*k+1).Prime)
    (fail : ¬∃ x y z, Represents (1260*k+1) x y z)
    {r q : ℕ} (hr : 0<r) (dr : r∣252)
    (qd : q∣((5*r-1)*(252/r))*k+1) : q%(5*r-1)∉oppositeForbidden r := by
  have eq : 5*(r*(252/r*k))+1=1260*k+1 := by
    rw [←mul_assoc r (252/r) k, Nat.mul_div_cancel' dr]
    ring
  exact opposite_cofactor_avoids (eq ▸ pp) hr (eq ▸ fail) (by simpa only [←mul_assoc] using qd)

private theorem test_profiles :
    (∀ s : Fin 4, s.val.Coprime 4 → s.val ∉ oppositeForbidden 1 → s.val=1) ∧
    (∀ s : Fin 9, s.val.Coprime 9 → s.val ∉ oppositeForbidden 2 → s.val=1) ∧
    (∀ s : Fin 14, s.val.Coprime 14 → s.val ∉ oppositeForbidden 3 → s.val=1) ∧
    oppositeForbidden 7={13,21,27,29,33} := by
  decide +kernel

private theorem cofactor_mod_coprime {t b q : ℕ} (qd : q∣t*b+1) :
    (q%t).Coprime t := by
  have base : t.Coprime (t*b+1) := by
    rw [Nat.add_comm,Nat.coprime_add_mul_left_right]
    exact Nat.coprime_one_right _
  exact (Nat.mod_modEq q t).gcd_eq.trans (base.coprime_dvd_right qd).symm

/-- Four new independent affine factors obey simultaneous restrictions.
The variables quantified over all divisors also include composite divisors. -/
theorem residual_opposite_profiles {k : ℕ} (pp : (1260*k+1).Prime)
    (fail : ¬∃ x y z, Represents (1260*k+1) x y z) :
    (∀ q, q∣1008*k+1 → q%4=1) ∧
    (∀ q, q∣1134*k+1 → q%9=1) ∧
    (∀ q, q∣1176*k+1 → q%14=1) ∧
    (∀ q, q∣1224*k+1 → q%34∉({13,21,27,29,33}:Finset ℕ)) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro q qd
    exact test_profiles.1 ⟨q%4,Nat.mod_lt _ (by decide)⟩
      (cofactor_mod_coprime (by rwa [←mul_assoc] : q∣4*(252*k)+1))
      (residual_opposite_avoids pp fail (r:=1) (by decide) (by decide) qd)
  · intro q qd
    exact test_profiles.2.1 ⟨q%9,Nat.mod_lt _ (by decide)⟩
      (cofactor_mod_coprime (by rwa [←mul_assoc] : q∣9*(126*k)+1))
      (residual_opposite_avoids pp fail (r:=2) (by decide) (by decide) qd)
  · intro q qd
    exact test_profiles.2.2.1 ⟨q%14,Nat.mod_lt _ (by decide)⟩
      (cofactor_mod_coprime (by rwa [←mul_assoc] : q∣14*(84*k)+1))
      (residual_opposite_avoids pp fail (r:=3) (by decide) (by decide) qd)
  · intro q qd
    rw [←test_profiles.2.2.2]
    exact residual_opposite_avoids pp fail (r:=7) (by decide) (by decide) qd

#print axioms opposite_cofactor_hit
#print axioms opposite_cofactor_avoids
#print axioms residual_opposite_avoids
#print axioms residual_opposite_profiles

end Erdos242Egyptian
