module

public import OddSquareCuts

@[expose] public section

open Function

namespace Erdos414.OrbitWidth

/-- The quotient by A has none of the primes used by any of three scales. -/
def ScaleRegular (A B C n : ℕ) : Prop :=
  A∣n ∧ A.Coprime (n/A) ∧ B.Coprime (n/A) ∧ C.Coprime (n/A)

instance (A B C n : ℕ) : Decidable (ScaleRegular A B C n) := by
  unfold ScaleRegular
  infer_instance

/-- Equality of divisor-count ratios synchronizes the two different scales;
Szczupak's doubling of odd orbits is the case A=1, B=2. -/
theorem matched_divisor_step {A B u v : ℕ} (pos : 0<A)
    (ratio : A*B.divisors.card=B*A.divisors.card)
    (ca : A.Coprime u) (cb : B.Coprime u) (edge : step (A*u)=A*v) :
    step (B*u)=B*v := by
  apply Nat.eq_of_mul_eq_mul_left pos
  calc
    A*step (B*u) = B*step (A*u) := by
      simp only [step,ca.card_divisors_mul,cb.card_divisors_mul,Nat.mul_add]
      rw [←Nat.mul_assoc A (B.divisors.card),ratio]
      ring
    _ = A*(B*v) := by rw [edge]; ring

/-- The finite orbit at the second scale is determined by the first up through the last regular index. -/
theorem matched_scale_prefix {A B u K : ℕ} (pos : 0<A)
    (ratio : A*B.divisors.card=B*A.divisors.card)
    (regular : ∀ k : ℕ, k≤K → let n := step^[k] (A*u)
      A∣n ∧ A.Coprime (n/A) ∧ B.Coprime (n/A)) (k : ℕ) (low : k≤K) :
    step^[k] (B*u)=B*((step^[k] (A*u))/A) := by
  induction k with
  | zero => simp [Nat.mul_div_cancel_left _ pos]
  | succ k ih =>
    let n := step^[k] (A*u)
    let m := step^[k+1] (A*u)
    obtain ⟨old,ca,cb⟩ := regular k (by omega)
    have new := (regular (k+1) low).1
    have oldEq : A*(n/A)=n := Nat.mul_div_cancel' old
    have newEq : A*(m/A)=m := Nat.mul_div_cancel' new
    have edge : step (A*(n/A))=A*(m/A) := by
      rw [oldEq,newEq]
      exact (iterate_succ_apply' step k (A*u)).symm
    rw [iterate_succ_apply' step k (B*u),ih (by omega)]
    exact matched_divisor_step pos ratio ca cb edge

private theorem disjoint_scale_values {B C u v : ℕ} (ne : B≠C)
    (cu : C.Coprime u) (bv : B.Coprime v) : B*u≠C*v := by
  intro eq
  have bdiv : B∣C*v := eq ▸ dvd_mul_right B u
  have cdiv : C∣B*u := eq.symm ▸ dvd_mul_right C v
  exact ne (Nat.dvd_antisymm (bv.dvd_of_dvd_mul_right bdiv) (cu.dvd_of_dvd_mul_right cdiv))

/-- An actual meeting gives an upper bound for the first failure of
coprimality or of divisibility on the base trajectory. -/
theorem paired_meeting_forces_scale_exit {A B C u i j : ℕ} (positive : 0<A)
    (rb : A*B.divisors.card=B*A.divisors.card) (rc : A*C.divisors.card=C*A.divisors.card)
    (ne : B≠C) (meeting : step^[i] (B*u)=step^[j] (C*u)) :
    ∃ k : ℕ, k≤max i j ∧ ¬ScaleRegular A B C (step^[k] (A*u)) := by
  by_contra! none
  have regular (k : ℕ) (hk : k≤max i j) : ScaleRegular A B C (step^[k] (A*u)) := none k hk
  have eqB := matched_scale_prefix positive rb (fun k hk =>
    ⟨(regular k hk).1,(regular k hk).2.1,(regular k hk).2.2.1⟩) i (le_max_left ..)
  have eqC := matched_scale_prefix positive rc (fun k hk =>
    ⟨(regular k hk).1,(regular k hk).2.1,(regular k hk).2.2.2⟩) j (le_max_right ..)
  rw [eqB,eqC] at meeting
  exact disjoint_scale_values ne (regular i (le_max_left ..)).2.2.2 (regular j (le_max_right ..)).2.2.1 meeting

/-- Two even scales suffice to force arbitrarily late arithmetic exits on
every positive base orbit, even when the base scale is odd. -/
theorem even_basin_forces_scale_exits (even : EvenBasin) {A B C : ℕ}
    (pa : 0<A) (pb : 0<B) (pc : 0<C) (eb : B%2=0) (ec : C%2=0)
    (rb : A*B.divisors.card=B*A.divisors.card) (rc : A*C.divisors.card=C*A.divisors.card)
    (ne : B≠C) (a J : ℕ) (pos : 0<a) :
    ∃ k : ℕ, J≤k ∧ ¬ScaleRegular A B C (step^[k] a) := by
  by_contra! never
  let y := step^[J] a
  have atStart := never J le_rfl
  let u := y/A
  have eq : A*u=y := Nat.mul_div_cancel' atStart.1
  have yPositive := iterate_lower pos J
  have up : 0<u := by
    apply Nat.pos_of_ne_zero
    intro uz
    rw [uz,Nat.mul_zero] at eq
    change a+J≤y at yPositive
    omega
  have inB := even (B*u) (Nat.mul_pos pb up) (by rw [Nat.mul_mod,eb]; simp)
  have inC := even (C*u) (Nat.mul_pos pc up) (by rw [Nat.mul_mod,ec]; simp)
  obtain ⟨i,j,common⟩ := orbitClass_eq_iff.mp
    ((orbitClass_eq_iff.mpr inB).trans (orbitClass_eq_iff.mpr inC).symm)
  obtain ⟨k,_,out⟩ := paired_meeting_forces_scale_exit pa rb rc ne common
  rw [eq] at out
  change ¬ScaleRegular A B C (step^[k] (step^[J] a)) at out
  rw [←iterate_add_apply] at out
  exact out (never _ (by omega))

private theorem nine_regular {n : ℕ} (odd : n%2=1) (nine : 9∣n) (no : ¬27∣n) :
    ScaleRegular 9 18 24 n := by
  obtain ⟨u,rfl⟩ := nine
  have co2 : (2:ℕ).Coprime u := Nat.coprime_two_left.mpr (Nat.odd_iff.mpr (by omega))
  have co3 : (3:ℕ).Coprime u := (by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr (by
    rintro ⟨v,rfl⟩; exact no ⟨v,by ring⟩)
  have co9 : (9:ℕ).Coprime u := co3.pow_left 2
  refine ⟨dvd_mul_right ..,?_⟩
  simp only [Nat.mul_div_cancel_left u (by decide : 0<9)]
  exact ⟨co9,co2.mul_left co9,(co2.pow_left 3).mul_left co3⟩

/-- Under even coalescence, an always-odd trajectory cannot settle at exact
3-adic valuation two. The odd base and the two incompatible even companions
have scales 9, 18 and 24, all with divisor-count ratio one third. -/
theorem odd_trap_leaves_nine (even : EvenBasin) {a : ℕ} (trap : AlwaysOdd a) (J : ℕ) :
    ∃ k : ℕ, J≤k ∧ (¬9∣step^[k] a ∨ 27∣step^[k] a) := by
  have start := trap 0
  change a%2=1 at start
  obtain ⟨k,hk,mismatch⟩ := even_basin_forces_scale_exits even
    (A:=9) (B:=18) (C:=24) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) a J (by omega)
  refine ⟨k,hk,?_⟩
  by_contra! no
  exact mismatch (nine_regular (trap k) no.1 no.2)

/-- A failure of this residue escape would produce two explicit disjoint even
orbits without assuming any preliminary coalescence or recurrent-return axiom. -/
theorem nine_trap_disjoint_companions (u : ℕ)
    (tail : ∀ k : ℕ, let n := step^[k] (9*u); n%2=1 ∧ 9∣n ∧ ¬27∣n) :
    ¬Meets (18*u) (24*u) := by
  rintro ⟨i,j,meeting⟩
  obtain ⟨k,_,bad⟩ := paired_meeting_forces_scale_exit
    (A:=9) (B:=18) (C:=24) (by decide) (by decide) (by decide) (by decide) meeting
  exact bad (nine_regular (tail k).1 (tail k).2.1 (tail k).2.2)

/-- The same arithmetic test applies to the main orbit and to all starts,
including trajectories which also visit even values. -/
theorem nine_or_forty_five_has_exit (even : EvenBasin) {a : ℕ} (pos : 0<a) (J : ℕ) :
    ∃ k : ℕ, J≤k ∧ step^[k] a%54≠9 ∧ step^[k] a%54≠45 := by
  obtain ⟨k,hk,mismatch⟩ := even_basin_forces_scale_exits even
    (A:=9) (B:=18) (C:=24) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) a J pos
  let n := step^[k] a
  have reg (res : n%54=9 ∨ n%54=45) : ScaleRegular 9 18 24 n := by
    have eq := Nat.div_add_mod n 54
    apply nine_regular
    · rcases res with h|h <;> omega
    · rcases res with h|h <;> exact ⟨n/9,by omega⟩
    · rintro ⟨v,ev⟩; rcases res with h|h <;> omega
  exact ⟨k,hk,fun h => mismatch (reg (Or.inl h)),fun h => mismatch (reg (Or.inr h))⟩

/-- A whole trajectory modulo 48 cannot stay forever in 8 or 40 under
even coalescence: the scales 8 and 12 have ratio one half. -/
theorem eight_or_forty_has_exit (even : EvenBasin) {a : ℕ} (pos : 0<a) (J : ℕ) :
    ∃ k : ℕ, J≤k ∧ step^[k] a%48≠8 ∧ step^[k] a%48≠40 := by
  obtain ⟨k,hk,mismatch⟩ := even_basin_forces_scale_exits even
    (A:=8) (B:=8) (C:=12) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) a J pos
  let n := step^[k] a
  have regular (res : n%48=8 ∨ n%48=40) : ScaleRegular 8 8 12 n := by
    have quot := Nat.div_add_mod n 48
    have odds : (n/8)%2=1 := by rcases res with h|h <;> omega
    have un : ¬3∣n/8 := by rintro ⟨v,eq⟩; rcases res with h|h <;> omega
    have cop2 : (2:ℕ).Coprime (n/8) := Nat.coprime_two_left.mpr (Nat.odd_iff.mpr odds)
    have cop3 : (3:ℕ).Coprime (n/8) := (by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr un
    exact ⟨by rcases res with h|h <;> exact ⟨n/8,by omega⟩,cop2.pow_left 3,cop2.pow_left 3,
      (cop2.pow_left 2).mul_left cop3⟩
  exact ⟨k,hk,fun h => mismatch (regular (Or.inl h)),fun h => mismatch (regular (Or.inr h))⟩

#print axioms matched_divisor_step
#print axioms paired_meeting_forces_scale_exit
#print axioms even_basin_forces_scale_exits
#print axioms odd_trap_leaves_nine
#print axioms nine_trap_disjoint_companions
#print axioms nine_or_forty_five_has_exit
#print axioms eight_or_forty_has_exit

end Erdos414.OrbitWidth
