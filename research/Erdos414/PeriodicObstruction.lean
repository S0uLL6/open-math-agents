module

public import CompressedSquares
public import Mathlib.NumberTheory.PrimesCongruentOne

@[expose] public section

open Function Finset

namespace Erdos414.OrbitWidth

def Invariant {α : Type*} (colour : ℕ → α) : Prop :=
  ∀ x : ℕ, 0<x → colour (step x)=colour x

private theorem prime_power_step {p : ℕ} (hp : p.Prime) (e : ℕ) :
    step (p^e)=p^e+(e+1) := by
  simp [step,Nat.divisors_prime_pow hp]

/-- Above every threshold the residue class of 1 has a direct successor in each class.
No periodicity assumptions on the orbit sequence are involved. -/
theorem residue_star (d b N : ℕ) (hd : 0<d) :
    ∃ x : ℕ, N≤x ∧ 0<x ∧ x ≡ 1 [MOD d] ∧ step x ≡ b [MOD d] := by
  obtain ⟨p,hp,large,mod⟩ := Nat.exists_prime_gt_modEq_one (N+1) hd.ne'
  let e := b+4*d-2
  have two : 2≤e := by dsimp [e]; omega
  have epos : e≠0 := by omega
  have pm : p^e ≡ 1 [MOD d] := by simpa using mod.pow e
  have eq : 1+(e+1)=b+4*d := by dsimp [e]; omega
  refine ⟨p^e,(show N≤p by omega).trans (Nat.le_self_pow epos p),Nat.pow_pos hp.pos,pm,?_⟩
  rw [prime_power_step hp]
  exact (pm.add_right _).trans (by rw [eq]; simp [Nat.ModEq])

private theorem invariant_iterate {α : Type*} {colour : ℕ → α} (inv : Invariant colour)
    {x : ℕ} (hx : 0<x) (i : ℕ) : colour (step^[i] x)=colour x := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [iterate_succ_apply', inv _ (by have bound := iterate_lower hx i; omega), ih]

/-- Every eventually periodic invariant of the divisor-successor dynamics is constant on
the positive integers. In particular no modulus and finite preperiod can separate orbits. -/
theorem periodic_invariant_constant {α : Type*} (colour pattern : ℕ → α) (d B : ℕ) (hd : 0<d)
    (inv : Invariant colour) (agrees : ∀ x : ℕ, B≤x → colour x=pattern (x%d))
    {a c : ℕ} (ha : 0<a) (hc : 0<c) : colour a=colour c := by
  have constant (b : ℕ) : pattern (b%d)=pattern (1%d) := by
    obtain ⟨x,large,pos,source,target⟩ := residue_star d b B hd
    have above : B≤step x := large.trans (Nat.le_add_right ..)
    change x%d=1%d at source
    change (step x)%d=b%d at target
    exact (congrArg pattern target).symm.trans ((agrees _ above).symm.trans
      ((inv _ pos).trans ((agrees _ large).trans (congrArg pattern source))))
  have stable (x : ℕ) (hx : 0<x) : colour x=pattern (1%d) := by
    have high := iterate_lower hx B
    exact (invariant_iterate inv hx B).symm.trans ((agrees _ (by omega)).trans (constant _))
  exact (stable a ha).trans (stable c hc).symm

private theorem two_prime_injective {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (pq : p≠q)
    {a b c d : ℕ} (eq : p^a*q^b=p^c*q^d) : a=c ∧ b=d := by
  have factor (r : ℕ) := congrArg (fun x : ℕ => x.factorization r) eq
  constructor
  · simpa [Nat.factorization_mul, hp.ne_zero,hq.ne_zero,hp.factorization_pow,hq.factorization_pow,
      pq,Ne.symm pq] using factor p
  · simpa [Nat.factorization_mul, hp.ne_zero,hq.ne_zero,hp.factorization_pow,hq.factorization_pow,
      pq,Ne.symm pq] using factor q

private theorem two_prime_count {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (pq : p≠q) (u v : ℕ) :
    (p^u*q^v).divisors.card=(u+1)*(v+1) := by
  have cop := ((Nat.coprime_primes hp hq).mpr pq).pow_left u |>.pow_right v
  simp [cop.card_divisors_mul,Nat.divisors_prime_pow hp,Nat.divisors_prime_pow hq]

/-- A square array of pairwise disjoint edges from residue 1 to residue b.
The sources are distinct multiples of stride and each edge remains in its own stride interval. -/
structure ResidueGrid (d b R X : ℕ) where
  stride : ℕ
  stride_pos : 0<stride
  source : Fin R × Fin R → ℕ
  injective : Injective source
  positive : ∀ i, 0<source i
  multiple : ∀ i, stride ∣ source i
  start_residue : ∀ i, source i ≡ 1 [MOD d]
  end_residue : ∀ i, step (source i) ≡ b [MOD d]
  short : ∀ i, step (source i)<source i+stride
  bound : ∀ i, step (source i)≤X

/-- For fixed d,b, at least R² disjoint such edges fit below 2^(L(R+1)) for every R. -/
theorem quadratic_residue_grids (d b : ℕ) (hd : 0<d) :
    ∃ L : ℕ, 0<L ∧ ∀ R : ℕ, Nonempty (ResidueGrid d b R (2^(L*(R+1)))) := by
  let a := b+4*d-2
  let K := (a+2*d+1)*(d+1)
  obtain ⟨p,hp,large,hpmod⟩ := Nat.exists_prime_gt_modEq_one (K+4) hd.ne'
  obtain ⟨q,hq,pq,hqmod⟩ := Nat.exists_prime_gt_modEq_one p hd.ne'
  let bound := p^(a+2*d)*q^d
  let L := 2*bound
  have Lpos : 0<L := Nat.mul_pos (by decide) (Nat.mul_pos (Nat.pow_pos hp.pos) (Nat.pow_pos hq.pos))
  refine ⟨L,Lpos,?_⟩
  intro R
  let u (i : Fin R) := a+d*(R+i.val+1)
  let v (i : Fin R) := d*i.val
  let source (z : Fin R × Fin R) := p^(u z.1)*q^(v z.2)
  have sourcePos (z : Fin R × Fin R) : 0<source z := Nat.mul_pos (Nat.pow_pos hp.pos) (Nat.pow_pos hq.pos)
  have value (z : Fin R × Fin R) : (source z).divisors.card=(u z.1+1)*(v z.2+1) :=
    two_prime_count hp hq pq.ne _ _
  have lower_u (i : Fin R) : R+1≤u i := by
    have h := Nat.le_mul_of_pos_left (R+i.val+1) hd
    dsimp [u]
    omega
  have upper_u (i : Fin R) : u i≤(a+2*d)*(R+1) := by
    apply (Nat.add_le_add (Nat.le_mul_of_pos_right a (Nat.succ_pos R))
      (Nat.mul_le_mul_left d (show R+i.val+1≤2*(R+1) by have := i.isLt; omega))).trans
    exact le_of_eq (by simp only [Nat.succ_eq_add_one]; ring)
  have upper_v (i : Fin R) : v i≤d*(R+1) := Nat.mul_le_mul_left d (by have := i.isLt; omega)
  have start (z : Fin R × Fin R) : source z ≡ 1 [MOD d] := by
    simpa [source] using (hpmod.pow (u z.1)).mul (hqmod.pow (v z.2))
  refine ⟨{ stride := p^(R+1), stride_pos := Nat.pow_pos hp.pos, source := source,
            injective := ?_, positive := sourcePos, multiple := ?_, start_residue := start,
            end_residue := ?_, short := ?_, bound := ?_ }⟩
  · intro w z eq
    obtain ⟨eu,ev⟩ := two_prime_injective hp hq pq.ne eq
    change a+d*(R+w.1.val+1)=a+d*(R+z.1.val+1) at eu
    change d*w.2.val=d*z.2.val at ev
    have uw := Nat.eq_of_mul_eq_mul_left hd (Nat.add_left_cancel eu)
    have vw := Nat.eq_of_mul_eq_mul_left hd ev
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext vw)
  · intro z
    exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow _ (lower_u z.1)) _
  · intro z
    have um : u z.1 ≡ a [MOD d] := by simp [u,Nat.ModEq,Nat.add_mod]
    have vm : v z.2 ≡ 0 [MOD d] := by simp [v,Nat.ModEq]
    have ct : (u z.1+1)*(v z.2+1) ≡ a+1 [MOD d] := by simpa using (um.add_right 1).mul (vm.add_right 1)
    have eq : 1+(a+1)=b+4*d := by dsimp [a]; omega
    rw [step,value]
    exact ((start z).add ct).trans (by rw [eq]; simp [Nat.ModEq])
  · intro z
    have hu : u z.1+1 ≤ (a+2*d+1)*(R+1) := by have := upper_u z.1; nlinarith
    have hv : v z.2+1 ≤ (d+1)*(R+1) := by have := upper_v z.2; nlinarith
    have pow : (R+1)^2≤4^R := by
      apply (Nat.pow_le_pow_left R.lt_two_pow_self.succ_le 2).trans
      rw [pow_two,←mul_pow]
      rfl
    have tau : (source z).divisors.card≤K*4^R := by
      rw [value]
      calc
        _ ≤ _ := Nat.mul_le_mul hu hv
        _ = K*(R+1)^2 := by dsimp [K]; ring
        _ ≤ _ := Nat.mul_le_mul_left _ pow
    have lt : K*4^R<p^(R+1) := by
      rw [pow_succ, Nat.mul_comm (p^R)]
      exact (Nat.mul_lt_mul_of_pos_right (show K<p by omega) (Nat.pow_pos (by decide : 0<4))).trans_le
        (Nat.mul_le_mul_left p (Nat.pow_le_pow_left (by omega : 4≤p) R))
    exact Nat.add_lt_add_left (tau.trans_lt lt) _
  · intro z
    have high : source z ≤ bound^(R+1) := by
      dsimp [source,bound]
      rw [mul_pow,←pow_mul,←pow_mul]
      exact Nat.mul_le_mul (Nat.pow_le_pow_right hp.pos (upper_u _)) (Nat.pow_le_pow_right hq.pos (upper_v _))
    have hstep : step (source z) ≤ 2*source z := by
      have h := Nat.card_divisors_le_self (source z)
      change source z+(source z).divisors.card≤2*source z
      omega
    apply hstep.trans
    calc
      _ ≤ 2^(R+1)*bound^(R+1) :=
        Nat.mul_le_mul (Nat.le_self_pow (Nat.succ_ne_zero _) 2) high
      _ = L^(R+1) := (mul_pow ..).symm
      _ ≤ (2^L)^(R+1) := Nat.pow_le_pow_left L.lt_two_pow_self.le _
      _ = _ := (pow_mul ..).symm

noncomputable def disagreements {α : Type*} (colour pattern : ℕ → α) (d X : ℕ) : Finset ℕ := by
  classical
  exact (Icc 1 X).filter fun z => colour z ≠ pattern (z%d)

private theorem mem_disagreements {α : Type*} {colour pattern : ℕ → α} {d X z : ℕ} :
    z∈disagreements colour pattern d X ↔ z∈Icc 1 X ∧ colour z≠pattern (z%d) := by
  classical
  exact mem_filter

private theorem grid_errors {α : Type*} {colour pattern : ℕ → α} {d b R X : ℕ}
    (grid : ResidueGrid d b R X) (inv : Invariant colour)
    (different : pattern (1%d) ≠ pattern (b%d)) :
    R^2 ≤ (disagreements colour pattern d X).card := by
  classical
  let pick (z : Fin R × Fin R) :=
    if colour (grid.source z) ≠ pattern (grid.source z%d) then grid.source z else step (grid.source z)
  have lo (z) : grid.source z≤pick z := by
    simp only [pick]; split
    · rfl
    · exact Nat.le_add_right ..
  have hi (z) : pick z<grid.source z+grid.stride := by
    simp only [pick]; split
    · have := grid.stride_pos; omega
    · exact grid.short z
  have member (z) : pick z∈disagreements colour pattern d X := by
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨(grid.positive z).trans_le (lo z),?_⟩,?_⟩
    · simp only [pick]; split
      · exact (Nat.le_add_right ..).trans (grid.bound z)
      · exact grid.bound z
    · simp only [pick]; split
      · exact ‹_›
      · rename_i same
        have e := not_ne_iff.mp same
        have hs : grid.source z%d=1%d := grid.start_residue z
        have he : step (grid.source z)%d=b%d := grid.end_residue z
        rw [inv _ (grid.positive z),e,hs,he]
        exact different
  have gap {w z} (less : grid.source w<grid.source z) :
      grid.source w+grid.stride≤grid.source z := by
    obtain ⟨a,ha⟩ := grid.multiple w
    obtain ⟨b,hb⟩ := grid.multiple z
    rw [ha,hb] at less ⊢
    have ab : a<b := (Nat.mul_lt_mul_left grid.stride_pos).mp less
    have next : a+1≤b := ab
    simpa only [Nat.mul_add,Nat.mul_one] using Nat.mul_le_mul_left grid.stride next
  have inj : Injective pick := by
    intro w z eq
    apply grid.injective
    rcases lt_trichotomy (grid.source w) (grid.source z) with less | same | greater
    · exact (ne_of_lt ((hi w).trans_le ((gap less).trans (lo z))) eq).elim
    · exact same
    · exact (ne_of_lt ((hi z).trans_le ((gap greater).trans (lo w))) eq.symm).elim
  have enough : (univ : Finset (Fin R × Fin R)).card ≤ (disagreements colour pattern d X).card :=
    card_le_card_of_injOn pick (fun z _ => member z) (fun _ _ _ _ eq => inj eq)
  simpa [pow_two] using enough

/-- Every nonconstant residue profile misclassifies at least quadratically many points in a
logarithmic parameter when compared to any actual invariant of the dynamics. -/
theorem nonconstant_profile_errors {α : Type*} (colour pattern : ℕ → α) (d b : ℕ) (hd : 0<d)
    (inv : Invariant colour) (different : pattern (1%d) ≠ pattern (b%d)) :
    ∃ L : ℕ, 0<L ∧ ∀ R, R^2 ≤ (disagreements colour pattern d (2^(L*(R+1)))).card := by
  obtain ⟨L,lp,grids⟩ := quadratic_residue_grids d b hd
  exact ⟨L,lp,fun R => (grids R).elim (fun grid => grid_errors grid inv different)⟩

private theorem iterate_square_upper (a i : ℕ) : step^[i] a ≤ (a+i)^2 := by
  induction i with
  | zero => simpa using Nat.le_self_pow (by decide : 2≠0) a
  | succ i ih =>
    rw [iterate_succ_apply']
    have upper := step_le_add (R:=a+i) (by simpa only [pow_two] using ih)
    exact upper.trans (by nlinarith)

private theorem strictly_advances {a : ℕ} (ha : 0<a) : StrictMono (fun i : ℕ => step^[i] a) := by
  apply strictMono_nat_of_lt_succ
  intro i
  have lower := iterate_lower ha i
  have nonzero : step^[i] a≠0 := by omega
  rw [iterate_succ_apply']
  change step^[i] a < step^[i] a+(step^[i] a).divisors.card
  have pos := card_pos.mpr ⟨1,Nat.one_mem_divisors.mpr nonzero⟩
  omega

private theorem constant_profile_errors {α : Type*} (colour pattern : ℕ → α) (d a : ℕ) (ha : 0<a)
    (inv : Invariant colour) (constant : ∀ b, pattern (b%d)=pattern (1%d))
    (different : colour a ≠ pattern (1%d)) :
    ∃ L : ℕ, 0<L ∧ ∀ R, R^2 ≤ (disagreements colour pattern d (2^(L*(R+1)))).card := by
  classical
  let B := (a+1)*4
  have bp : 0<B := Nat.mul_pos (Nat.succ_pos _) (by decide)
  refine ⟨2*B,by omega,?_⟩
  intro R
  have power : R^2 ≤ 4^R := by
    apply (Nat.pow_le_pow_left R.lt_two_pow_self.le 2).trans
    rw [pow_two,←mul_pow]
    rfl
  have sum : a+R^2 ≤ B^(R+1) := by
    calc
      _ ≤ a*4^R+4^R :=
        Nat.add_le_add (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))) power
      _ = (a+1)*4^R := by ring
      _ ≤ (a+1)^(R+1)*4^(R+1) := Nat.mul_le_mul (Nat.le_self_pow (Nat.succ_ne_zero _) _)
        (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
      _ = _ := (mul_pow ..).symm
  have cap : (a+R^2)^2 ≤ 2^((2*B)*(R+1)) := by
    calc
      _ ≤ (B^(R+1))^2 := Nat.pow_le_pow_left sum _
      _ ≤ ((2^B)^(R+1))^2 := Nat.pow_le_pow_left (Nat.pow_le_pow_left B.lt_two_pow_self.le _) _
      _ = _ := by simp only [←pow_mul]; congr 1; ring
  have enough : (range (R^2)).card≤(disagreements colour pattern d (2^((2*B)*(R+1)))).card := by
    apply card_le_card_of_injOn (fun i => step^[i] a)
    · intro i hm
      have low := iterate_lower ha i
      have im := mem_range.mp hm
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨(show 1≤step^[i] a by omega),?_⟩,?_⟩
      · exact (iterate_square_upper _ _).trans ((Nat.pow_le_pow_left (by omega) _).trans cap)
      · rw [invariant_iterate inv ha, constant]
        exact different
    · exact fun _ _ _ _ eq => (strictly_advances ha).injective eq
  simpa only [card_range] using enough

/-- Either the predictor and invariant are the same constant, or the discrepancy count grows
at least quadratically along explicitly exponentially bounded cutoffs. -/
theorem invariant_profile_dichotomy {α : Type*} (colour pattern : ℕ → α) (d : ℕ) (hd : 0<d)
    (inv : Invariant colour) :
    ((∀ a : ℕ, 0<a → colour a=pattern (1%d)) ∧ (∀ b : ℕ, pattern (b%d)=pattern (1%d))) ∨
      (∃ L : ℕ, 0<L ∧ ∀ R, R^2 ≤ (disagreements colour pattern d (2^(L*(R+1)))).card) := by
  classical
  by_cases constant : ∀ b : ℕ, pattern (b%d)=pattern (1%d)
  · by_cases all : ∀ a : ℕ, 0<a → colour a=pattern (1%d)
    · exact Or.inl ⟨all,constant⟩
    · push Not at all
      obtain ⟨a,ha,wrong⟩ := all
      exact Or.inr (constant_profile_errors colour pattern d a ha inv constant wrong)
  · push Not at constant
    obtain ⟨b,hb⟩ := constant
    exact Or.inr (nonconstant_profile_errors colour pattern d b hd inv hb.symm)

private theorem quadratic_beats_log (L K N : ℕ) (lp : 0<L) :
    ∃ R : ℕ, N≤2^(L*(R+1)) ∧ K*(L*(R+1)+1)<R^2 := by
  let C := K*(L+1)
  let R := N+2*C+1
  have rp : 0<R := Nat.succ_pos _
  have gt : 2*C<R := by dsimp [R]; omega
  have scale : R≤L*(R+1) := (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ lp)
  refine ⟨R, (show N≤R by dsimp [R]; omega).trans
    (R.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) scale)),?_⟩
  calc
    K*(L*(R+1)+1) ≤ C*(R+1) := by
      dsimp [C]
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (by nlinarith)
    _ ≤ C*(2*R) := Nat.mul_le_mul_left _ (by omega)
    _ = (2*C)*R := by ring
    _ < R^2 := by simpa only [pow_two] using Nat.mul_lt_mul_of_pos_right gt rp

theorem logarithmic_periodic_rigidity {α : Type*} (colour pattern : ℕ → α) (d : ℕ) (hd : 0<d)
    (inv : Invariant colour) (K N : ℕ)
    (small : ∀ X : ℕ, N≤X → (disagreements colour pattern d X).card≤K*(Nat.log 2 X+1)) :
    (∀ a : ℕ, 0<a → colour a=pattern (1%d)) ∧ (∀ b : ℕ, pattern (b%d)=pattern (1%d)) := by
  rcases invariant_profile_dichotomy colour pattern d hd inv with exact | ⟨L,lp,grid⟩
  · exact exact
  · obtain ⟨R,large,gt⟩ := quadratic_beats_log L K N lp
    have impossible := (grid R).trans (small _ large)
    rw [Nat.log_pow (by decide)] at impossible
    exact (gt.not_ge impossible).elim

def LogResidueModel {α : Type*} (colour : ℕ → α) : Prop :=
  ∃ d : ℕ, 0<d ∧ ∃ (pattern : ℕ → α) (K N : ℕ),
    ∀ X : ℕ, N≤X → (disagreements colour pattern d X).card≤K*(Nat.log 2 X+1)

private theorem basin_invariant : Invariant (fun x => Meets x 1) := by
  intro x hx
  apply propext
  have edge : orbitClass x=orbitClass (step x) := orbitClass_eq_iff.mpr ⟨1,0,rfl⟩
  simp only [←orbitClass_eq_iff,←edge]

private theorem tail_positive (all : ∀ n : ℕ, 200<n → Meets n 1) {x : ℕ} (hx : 0<x) : Meets x 1 := by
  have high := iterate_lower hx 201
  obtain ⟨i,j,eq⟩ := all (step^[201] x) (by omega)
  exact ⟨i+201,j,(iterate_add_apply step i 201 x).trans eq⟩

/-- An eventual residue prediction for the basin of 1 with merely O(log X) corrections
would force the complete registered conjecture. -/
theorem registered_iff_log_residue_model :
    (∀ n : ℕ, 200<n → Meets n 1) ↔ LogResidueModel (fun x => Meets x 1) := by
  classical
  constructor
  · intro all
    refine ⟨1,by decide,fun _ => True,0,0,?_⟩
    intro X _
    have empty : disagreements (fun x => Meets x 1) (fun _ => True) 1 X=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      have pos := (mem_Icc.mp (mem_disagreements.mp hx).1).1
      exact (mem_disagreements.mp hx).2 (propext ⟨fun _ => trivial,fun _ => tail_positive all pos⟩)
    simp [empty]
  · rintro ⟨d,hd,pattern,K,N,small⟩ n hn
    have eq := (logarithmic_periodic_rigidity _ _ d hd basin_invariant K N small).1
    have trueOne : Meets 1 1 := ⟨0,0,rfl⟩
    exact ((eq _ (by omega : 0<n)).trans (eq 1 (by decide)).symm).mpr trueOne

/-- One may discard every previously selected logarithmic test when establishing a
periodic rule. Such a rule on the remaining positive integers alone would settle the full tail. -/
theorem registered_iff_periodic_off_selected :
    (∀ n : ℕ, 200<n → Meets n 1) ↔
      ∃ d : ℕ, 0<d ∧ ∃ (pattern : ℕ → Prop) (N : ℕ), ∀ x : ℕ, N≤x →
        (∀ j : ℕ, x∉stagePairs j) → (Meets x 1 ↔ pattern (x%d)) := by
  classical
  constructor
  · intro all
    exact ⟨1,by decide,fun _ => True,1,fun _ hx _ => ⟨fun _ => trivial,fun _ => tail_positive all hx⟩⟩
  · rintro ⟨d,hd,pattern,N,off⟩
    apply registered_iff_log_residue_model.mpr
    refine ⟨d,hd,pattern,N+24,4,?_⟩
    intro X large
    have subset : disagreements (fun x => Meets x 1) pattern d X ⊆ range N ∪ logarithmicTests X := by
      intro x hx
      obtain ⟨rangeX,wrong⟩ := mem_disagreements.mp hx
      have cap := (mem_Icc.mp rangeX).2
      by_cases early : x<N
      · exact mem_union_left _ (mem_range.mpr early)
      · apply mem_union_right
        by_contra missing
        apply wrong
        apply propext (off x (by omega) ?_)
        exact fun j hj => missing (mem_logarithmicTests.mpr ⟨cap,j,hj⟩)
    calc
      _ ≤ (range N ∪ logarithmicTests X).card := card_le_card subset
      _ ≤ (range N).card+(logarithmicTests X).card := card_union_le _ _
      _ ≤ N+24*Nat.log 2 X := by simpa using Nat.add_le_add_left (logarithmic_pair_count X large) N
      _ ≤ _ := by nlinarith

#print axioms registered_iff_log_residue_model
#print axioms registered_iff_periodic_off_selected
#print axioms invariant_profile_dichotomy
#print axioms logarithmic_periodic_rigidity
#print axioms nonconstant_profile_errors
#print axioms quadratic_residue_grids
#print axioms residue_star
#print axioms periodic_invariant_constant

end Erdos414.OrbitWidth
