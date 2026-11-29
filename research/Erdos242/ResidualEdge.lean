module
public import DiagonalGap
public import DivisorSieve
public import Mathlib.Tactic.NormNum.Prime
public section

namespace Erdos242Egyptian

set_option maxHeartbeats 2000000 in
private theorem small_edge_residues :
    ∀ s : Fin 17, ∀ d : Fin 252, ((5*s.val+4)*d.val*(d.val+1)+s.val+1)%252≠0 := by
  decide +kernel

/-- For the residual denominators 1260k+1 the factor s at the edge is at
least 17. This improves the universal quadratic gap coefficient 9 to 89/17. -/
theorem residual_quadratic_gap {k x y z : ℕ} (pp : (1260*k+1).Prime)
    (rep : Represents (1260*k+1) x y z) :
    let d := 504*k-x
    x≤504*k ∧ 17*(252*k)≤89*d*(d+1)+18 := by
  let a := 252*k
  have hn : 1260*k+1=5*a+1 := by dsimp [a]; omega
  rw [hn] at pp rep
  let d := 2*a-x
  have hd : 504*k-x=d := by dsimp [d,a]; omega
  have ha : 504*k=2*a := by dsimp [a]; omega
  change x≤504*k ∧ 17*a≤89*(504*k-x)*(504*k-x+1)+18
  rw [hd,ha]
  obtain ⟨hx,small|⟨s,g,_,prodsg,value,residue⟩⟩ := denominator_edge_shape pp rep
  · change a≤(d+1)^2 at small
    exact ⟨hx,by nlinarith only [small,Nat.zero_le (d^2)]⟩
  · change s*g=(2*d+1)^2 at prodsg
    change a=5*d*(d+1)+1+g at value
    change s*a=(5*s+4)*d*(d+1)+s+1 at residue
    have s17 : 17≤s := by
      by_contra! sm
      let D : Fin 252 := ⟨d%252,Nat.mod_lt _ (by decide)⟩
      have dm : d ≡ D.val [MOD 252] := (Nat.mod_modEq d 252).symm
      have congr := (((dm.mul_left (5*s+4)).mul (dm.add_right 1)).add_right s).add_right 1
      have dvd0 : 252∣(5*s+4)*d*(d+1)+s+1 := by
        rw [←residue]
        exact dvd_mul_of_dvd_right (dvd_mul_right 252 k) s
      exact small_edge_residues ⟨s,sm⟩ D <|
        Nat.mod_eq_zero_of_dvd ((congr.dvd_iff (dvd_refl 252)).mp dvd0)
    have hg := Nat.mul_le_mul_right g s17
    exact ⟨hx,by nlinarith only [hg,prodsg,value]⟩

/-- Equality in the sharpened estimate occurs for an actual prime satisfying
the registered proper-divisor sieve. The displayed representation is near
the largest possible first denominator. -/
theorem residual_edge_equality_example :
    Nat.Prime 121057021 ∧ Sieve 121057021 ∧ 121057021=1260*96077+1 ∧
    Represents 121057021 48420658 48424959 260855481558632454 ∧
    let d := 504*96077-48420658
    17*(252*96077)=89*d*(d+1)+18 := by
  have hp : Nat.Prime 121057021 := by norm_num
  have half : Nat.Prime 60528511 := by norm_num
  refine ⟨hp,(sieve_iff_half_divisors (v:=60528511) (by decide) (by decide)).mpr ?_,
    by decide,by norm_num [Represents],by decide⟩
  intro d hd
  rcases (Nat.dvd_prime half).mp hd with rfl|rfl <;> decide

#print axioms residual_quadratic_gap
#print axioms residual_edge_equality_example

end Erdos242Egyptian
