module
public import DualOffsets
public import InitialWindowBarrier
public section

namespace Erdos242Egyptian

open Finset

/-- When the moving dual index divides a, the fixed factor r cannot
produce a hit by itself. A cofactor with all factors in the identity class
therefore forces failure of the whole dual test. -/
theorem pure_opposite_misses {r b : ℕ} (hr : 0<r)
    (pure : PureFactors ((5*r-1)*b+1) (5*r-1)) :
    ¬∃ d : ℕ, d∣((5*r-1)*(r*b)+r)^2 ∧ 5*r-1∣(5*r-1)*(r*b)+r+d := by
  let t := 5*r-1
  let W := t*b+1
  let B := t*(r*b)+r
  have ht : 2<t := by dsimp [t]; omega
  have wp : 0<W := by dsimp [W]; omega
  have eq : B=r*W := by dsimp [B,W]; ring
  intro w
  obtain ⟨d,dB,hit⟩ := w
  change d∣B^2 at dB
  change t∣B+d at hit
  rw [eq,mul_pow] at dB
  obtain ⟨u,v,ur,vW,duv⟩ := exists_dvd_and_dvd_of_dvd_mul dB
  have principal : PureFactors (W^2) t := fun q qp hd => pure q qp (qp.dvd_of_dvd_pow hd)
  have ident := (pure_factors_iff_all_divisors (Nat.pow_pos wp) (by omega : 1<t)).mp principal v vW
  have vc : v ≡ 1 [MOD t] := by change v%t=1%t; rwa [Nat.mod_eq_of_lt (by omega : 1<t)]
  have dc : d ≡ u [MOD t] := by rw [duv]; simpa using vc.mul_left u
  have bc : B ≡ r [MOD t] := by change (t*(r*b)+r)%t=r%t; simp
  have hru : t∣r+u := ((bc.add dc).dvd_iff (dvd_refl t)).mp hit
  have cp : t.Coprime r := by simpa [t] using dual_linear_coprime 0 r hr
  have size := second_type_bound ht hr cp ⟨u,ur,hru⟩
  dsimp [t] at size
  omega

private def dualWindowCoefficients (H R : ℕ) : Finset ℕ :=
  windowCoefficients (max H R) ∪ (Icc 1 R).image (fun r => (5*r-1)*(windowScale (max H R)/r))

private theorem divides_window_scale {H r : ℕ} (hr : 0<r) (le : r≤H) : r∣windowScale H := by
  have f := Nat.dvd_factorial hr (by omega : r≤5*H+5)
  exact (f.trans (dvd_pow_self _ (by decide : 2≠0))).trans (dvd_mul_left _ _)

private theorem dual_coefficient_positive {H r : ℕ} (hr : 0<r) (le : r≤H) :
    0<(5*r-1)*(windowScale H/r) := by
  have cp : 0<windowScale H := Nat.mul_pos (by decide) (Nat.pow_pos (Nat.factorial_pos _))
  have div := divides_window_scale hr le
  exact Nat.mul_pos (by omega) (Nat.div_pos (Nat.le_of_dvd cp div) hr)

private theorem original_coefficients_positive {H c : ℕ} (hc : c∈windowCoefficients H) : 0<c := by
  have cp : 0<windowScale H := Nat.mul_pos (by decide) (Nat.pow_pos (Nat.factorial_pos _))
  have even : 2≤windowScale H := by
    dsimp [windowScale]
    have := Nat.pow_pos (Nat.factorial_pos (5*H+5)) (n:=2)
    omega
  simp only [windowCoefficients,mem_insert,mem_image,mem_Icc] at hc
  rcases hc with rfl|rfl|⟨h,⟨hp,hl⟩,rfl⟩
  · positivity
  · have : 0<windowScale H/2 := by omega
    positivity
  · exact Nat.div_pos (Nat.le_of_dvd cp (divides_window_scale (by omega) hl)) (by omega)

/-- The same prime-tuples hypothesis rules out every pair of fixed testing
windows, even when the second uses unrelated indices in the dual family. -/
theorem no_fixed_dual_and_offset_windows (tuples : CommonOnePrimeTuples) (H R M : ℕ) :
    ∃ a : ℕ, M<5*a+1 ∧ (5*a+1).Prime ∧ (5*a+1)%1260=1 ∧ Sieve (5*a+1) ∧
      (∀ h : ℕ, 0<h → h≤H → ¬∃ y z, Represents (5*a+1) (a+h) y z) ∧
      (∀ r : ℕ, 0<r → r≤R →
        ¬∃ d : ℕ, d∣((5*r-1)*a+r)^2 ∧ 5*r-1∣(5*r-1)*a+r+d) := by
  let U := max H R
  let C := windowScale U
  have cp : 0<C := Nat.mul_pos (by decide) (Nat.pow_pos (Nat.factorial_pos _))
  obtain ⟨k,kM,lines⟩ := tuples (dualWindowCoefficients H R) (by
    intro c hc
    rcases mem_union.mp hc with h|h
    · exact original_coefficients_positive h
    · obtain ⟨r,rr,rfl⟩ := mem_image.mp h
      obtain ⟨lp,up⟩ := mem_Icc.mp rr
      exact dual_coefficient_positive (by omega) (up.trans (le_max_right ..))) M
  obtain ⟨pp,res,sieve,miss⟩ := prime_lines_miss_window (H:=U) (by omega : 0<k)
    (fun c hc => lines c (mem_union_left _ hc))
  let a := C*k
  have large : M<5*a+1 := by have := Nat.le_mul_of_pos_left k cp; dsimp [a]; omega
  refine ⟨a,large,pp,res,sieve,fun h hp hl => miss h hp (hl.trans (le_max_left ..)),?_⟩
  intro r rp rR
  have rU : r≤U := rR.trans (le_max_right ..)
  have rd := divides_window_scale rp rU
  have eq : a=r*(C/r*k) := by dsimp [a]; rw [←mul_assoc,Nat.mul_div_cancel' rd]
  let W := (5*r-1)*(C/r*k)+1
  have pr : W.Prime := by
    dsimp [W]
    rw [←mul_assoc]
    exact lines _ (mem_union_right _ (mem_image.mpr ⟨r,mem_Icc.mpr ⟨by omega,rR⟩,rfl⟩))
  have pW : PureFactors W (5*r-1) := by
    intro q qp d
    rw [(Nat.prime_dvd_prime_iff_eq qp pr).mp d]
    dsimp [W]
    have one : 1<5*r-1 := by omega
    rw [Nat.add_comm,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt one]
  rw [eq]
  exact pure_opposite_misses rp pW

#print axioms pure_opposite_misses
#print axioms no_fixed_dual_and_offset_windows

end Erdos242Egyptian
