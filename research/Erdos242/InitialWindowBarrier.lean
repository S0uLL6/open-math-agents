module
public import AllOffsets
public import CompositeProfiles
public import Mathlib.Data.Nat.Factorial.Basic
public section

namespace Erdos242Egyptian

/-- When a is identically zero in the local factor test, no divisor of h²
hits either of the two required residues, for every possible h. -/
theorem base_offset_obstruction {h : ℕ} (hh : 0<h) :
    ¬∃ u : ℕ, u∣h^2 ∧ (5*h-1∣5*u+1 ∨ 5*h-1∣h+u) := by
  let m := 5*h-1
  have hm : m+1=5*h := by dsimp [m]; omega
  have cop : m.Coprime h := by
    by_contra H
    obtain ⟨q,pr,qm,qh⟩ := Nat.Prime.not_coprime_iff_dvd.mp H
    have hh' := dvd_mul_of_dvd_right qh 5
    rw [←hm] at hh'
    exact pr.not_dvd_one ((Nat.dvd_add_right qm).mp hh')
  have c5 : m.Coprime 5 := ((show Nat.Prime 5 by decide).coprime_iff_not_dvd.mpr (by omega : ¬5∣m)).symm
  rintro ⟨u,uh,hit⟩
  have one : m∣h+u := by
    rcases hit with hd|hd
    · apply c5.dvd_of_dvd_mul_left
      rw [show 5*(h+u)=m+(5*u+1) by omega]
      exact dvd_add dvd_rfl hd
    · exact hd
  obtain ⟨e,small,_,es⟩ := smaller_splitting_divisor (by omega) hh cop ⟨u,uh,one⟩
  have := Nat.le_of_dvd (by omega : 0<h+e) es
  omega

/-- A pure cofactor forces failure at the chosen offset. This proof is
uniform in h and imposes no finite-table hypothesis. -/
theorem pure_affine_offset_fails {a h W : ℕ} (pp : (5*a+1).Prime) (hh : 0<h) (ha : h≤a)
    (hw : 0<W) (eq : a+h=h*W) (am : 5*h-1∣a) (pure : PureFactors W (5*h-1)) :
    ¬∃ y z, Represents (5*a+1) (a+h) y z := by
  let m := 5*h-1
  have hm : 1<m := by dsimp [m]; omega
  intro w
  obtain ⟨e,ed,hit⟩ := (arbitrary_offset_iff pp hh ha).mp w
  rw [eq,mul_pow] at ed
  obtain ⟨u,v,ud,vd,ev⟩ := exists_dvd_and_dvd_of_dvd_mul ed
  have pw : PureFactors (W^2) m := fun q pr hd => pure q pr (pr.dvd_of_dvd_pow hd)
  have vm := (pure_factors_iff_all_divisors (Nat.pow_pos hw) hm).mp pw v vd
  have vc : v ≡ 1 [MOD m] := by change v%m=1%m; rwa [Nat.mod_eq_of_lt hm]
  have ec : e ≡ u [MOD m] := by rw [ev]; simpa using vc.mul_left u
  apply base_offset_obstruction hh
  refine ⟨u,ud,?_⟩
  rcases hit with residue|residue
  · exact Or.inl ((((ec.mul_left 5).add_right 1).dvd_iff (dvd_refl m)).mp residue)
  · have ac : a+h ≡ h [MOD m] := Nat.add_modEq_right_iff.mpr am
    exact Or.inr (((ac.add ec).dvd_iff (dvd_refl m)).mp residue)

@[expose] def windowScale (H : ℕ) := 504*((5*H+5).factorial)^2

@[expose] def windowCoefficients (H : ℕ) : Finset ℕ :=
  insert (5*windowScale H) <| insert (5*(windowScale H/2)) <|
    (Finset.Icc 1 H).image (fun h => windowScale H/h)

private theorem scale_divisible {H h : ℕ} (hh : 0<h) (hle : h≤H) :
    h*(5*h-1)∣windowScale H := by
  have dh := Nat.dvd_factorial hh (by omega : h≤5*H+5)
  have dm := Nat.dvd_factorial (by omega : 0<5*h-1) (by omega : 5*h-1≤5*H+5)
  have dd := Nat.mul_dvd_mul dh dm
  rw [←pow_two] at dd
  exact dvd_mul_of_dvd_right dd _

/-- Simultaneous primality of finitely many explicit linear forms produces
a prime satisfying the registration sieve that fails every offset through H. -/
theorem prime_lines_miss_window {H k : ℕ} (hk : 0<k)
    (lines : ∀ c∈windowCoefficients H, (c*k+1).Prime) :
    let a := windowScale H*k
    (5*a+1).Prime ∧ (5*a+1)%1260=1 ∧ Sieve (5*a+1) ∧
      ∀ h : ℕ, 0<h → h≤H → ¬∃ y z, Represents (5*a+1) (a+h) y z := by
  let C := windowScale H
  let a := C*k
  have cp : 0<C := Nat.mul_pos (by decide) (Nat.pow_pos (Nat.factorial_pos _))
  have double : 2*(C/2)=C := by
    dsimp [C,windowScale]
    omega
  have top := lines (5*C) (Finset.mem_insert_self ..)
  have pp : (5*a+1).Prime := by simpa [a,mul_assoc] using top
  have ph := lines (5*(C/2)) (Finset.mem_insert_of_mem (Finset.mem_insert_self ..))
  have v : 5*a+1+1=2*(5*(C/2)*k+1) := by dsimp [a]; nlinarith only [congrArg (fun c => c*k) double]
  have hv : (5*(C/2)*k+1)%5=1 := by rw [mul_assoc]; omega
  have sieve := (sieve_iff_half_divisors v hv).mpr (by
    intro d hd
    rcases (Nat.dvd_prime ph).mp hd with h|h
    · rw [h]
    · rwa [h])
  have cls : (5*a+1)%1260=1 := by
    dsimp [a,C,windowScale]
    rw [show 5*(504*((5*H+5).factorial)^2*k)=1260*(2*((5*H+5).factorial)^2*k) by ring]
    omega
  refine ⟨pp,cls,sieve,?_⟩
  intro h hp hh
  have scale := scale_divisible hp hh
  obtain ⟨u,cu⟩ := scale
  change C=h*(5*h-1)*u at cu
  have half : C/h=(5*h-1)*u := Nat.div_eq_of_eq_mul_right hp (by rw [cu]; ring)
  have hC : h≤C := Nat.le_of_dvd cp ⟨_,cu.trans (Nat.mul_assoc ..)⟩
  have ha : h≤a := hC.trans (Nat.le_mul_of_pos_right C hk)
  let W := C/h*k+1
  have cW : C/h∈windowCoefficients H := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
    (Finset.mem_image.mpr ⟨h,Finset.mem_Icc.mpr ⟨hp,hh⟩,rfl⟩))
  have pr : W.Prime := lines _ cW
  have allMod : W ≡ 1 [MOD 5*h-1] := by
    apply Nat.add_modEq_right_iff.mpr
    exact (show 5*h-1∣C/h from ⟨u,half⟩).trans (dvd_mul_right _ _)
  have win := pure_affine_offset_fails pp hp ha pr.pos (W:=W)
    (by dsimp [a,W]; rw [half]; nlinarith only [congrArg (fun c => c*k) cu])
    (by dsimp [a]; exact (show 5*h-1∣C by rw [cu]; exact (dvd_mul_left _ _).trans (dvd_mul_right _ _)).trans (dvd_mul_right _ _))
  apply win
  intro q pq dq
  have qe := (Nat.prime_dvd_prime_iff_eq pq pr).mp dq
  rw [qe]
  change W%(5*h-1)=1%(5*h-1) at allMod
  rwa [Nat.mod_eq_of_lt (by omega : 1<5*h-1)] at allMod

/-- The common-constant-one special case of Dickson's prime tuples conjecture.
Every finite family of positive slopes is admissible by taking k=0 modulo
any proposed local obstruction prime. -/
@[expose] def CommonOnePrimeTuples : Prop :=
  ∀ C : Finset ℕ, (∀ c∈C, 0<c) → ∀ N : ℕ, ∃ k : ℕ, N<k ∧ ∀ c∈C, (c*k+1).Prime

/-- Under the stated prime-tuples hypothesis no fixed bound on the earliest
successful offset can hold on the registered residual primes. -/
theorem no_fixed_window_of_prime_tuples (tuples : CommonOnePrimeTuples) (H N : ℕ) :
    ∃ a : ℕ, N<5*a+1 ∧ (5*a+1).Prime ∧ (5*a+1)%1260=1 ∧ Sieve (5*a+1) ∧
      ∀ h : ℕ, 0<h → h≤H → ¬∃ y z, Represents (5*a+1) (a+h) y z := by
  have cp : 0<windowScale H := Nat.mul_pos (by decide) (Nat.pow_pos (Nat.factorial_pos _))
  have even : 2≤windowScale H := by
    dsimp [windowScale]
    have := Nat.pow_pos (Nat.factorial_pos (5*H+5)) (n:=2)
    omega
  obtain ⟨k,hi,lines⟩ := tuples (windowCoefficients H) (by
    intro c hc
    simp only [windowCoefficients,Finset.mem_insert,Finset.mem_image,Finset.mem_Icc] at hc
    rcases hc with rfl|rfl|⟨h,⟨hp,hle⟩,rfl⟩
    · positivity
    · have : 0<windowScale H/2 := by omega
      positivity
    · exact Nat.div_pos (Nat.le_of_dvd cp ((dvd_mul_right h (5*h-1)).trans (scale_divisible hp hle))) hp) N
  have big := Nat.le_mul_of_pos_left k cp
  exact ⟨windowScale H*k,by omega,prime_lines_miss_window (by omega) lines⟩

#print axioms base_offset_obstruction
#print axioms pure_affine_offset_fails
#print axioms prime_lines_miss_window
#print axioms no_fixed_window_of_prime_tuples

end Erdos242Egyptian
