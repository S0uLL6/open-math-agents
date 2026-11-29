module

public import PowerResidues

@[expose] public section

open Finset Function

namespace Erdos414.OrbitWidth

theorem low_block_fits (p e : ℕ) (hp : 2≤p) (he : 2≤e) : e+1<p^e := by
  obtain ⟨f,rfl⟩ := Nat.exists_eq_add_of_le he
  apply lt_of_lt_of_le _ (Nat.pow_le_pow_left hp _)
  induction f with
  | zero => decide
  | succ f ih =>
    rw [show 2+(f+1)=2+f+1 by omega,pow_succ]
    omega

/-- Test a leading-digit rule at its empty low block and its low block encoding e+1. -/
def DiagonalSplit {α : Type*} (colour : ℕ → α) (recode : α → α) (base : α) (p e : ℕ) : Prop :=
  colour (p^e)=recode base ∧ colour (p^e+(e+1))=recode (colour (e+1))

theorem split_compresses_base {α : Type*} {colour : ℕ → α} {recode : α → α} {base : α}
    {p e : ℕ} (prime : p.Prime) (inv : Invariant colour)
    (split : DiagonalSplit colour recode base p e) : recode (colour (e+1))=recode base := by
  have advance := inv (p^e) (Nat.pow_pos prime.pos)
  have step_eq : step (p^e)=p^e+(e+1) := by simp [step,Nat.divisors_prime_pow prime]
  rw [step_eq] at advance
  exact split.2.symm.trans (advance.trans split.1)

theorem split_forces_base {α : Type*} {colour : ℕ → α} {recode : α → α} {base : α}
    {p e : ℕ} (prime : p.Prime) (inv : Invariant colour) (inj : Injective recode)
    (split : DiagonalSplit colour recode base p e) : colour (e+1)=base :=
  inj (split_compresses_base prime inv split)

noncomputable def badSplits {α : Type*} (colour : ℕ → α) (recode : α → α) (base : α)
    (p B X : ℕ) : Finset ℕ := by
  classical
  exact (Icc B X).filter fun e => e+1<p^e ∧ ¬DiagonalSplit colour recode base p e

private theorem mem_badSplits {α : Type*} {colour : ℕ → α} {recode : α → α} {base : α}
    {p B X e : ℕ} : e∈badSplits colour recode base p B X ↔
      e∈Icc B X ∧ e+1<p^e ∧ ¬DiagonalSplit colour recode base p e := by
  classical
  exact mem_filter

/-- Beyond any threshold B, an off-base orbit supplies R different failed digit splits
by a quadratic cutoff. All inspected digits fit strictly below the leading power. -/
theorem many_failed_digit_splits {α : Type*} (colour : ℕ → α) (recode : α → α) (base : α)
    {p a : ℕ} (prime : p.Prime) (ha : 0<a) (inv : Invariant colour) (inj : Injective recode)
    (outside : colour a≠base) (B : ℕ) :
    ∃ A : ℕ, B≤A ∧ ∀ R : ℕ, R≤(badSplits colour recode base p B ((A+R)^2)).card := by
  let A := step^[B+3] a
  have start : a+(B+3)≤A := iterate_lower ha (B+3)
  have high : B+3≤A := by omega
  have stable : colour A=colour a := invariant_iterate inv ha _
  have positive : 0<A := by omega
  let exponent (i : ℕ) := step^[i] A-1
  have lift (i : ℕ) : exponent i+1=step^[i] A := by
    have lower := iterate_lower positive i
    dsimp [exponent]
    omega
  have unique : Injective exponent := by
    intro i j eq
    exact (strictly_advances positive).injective
      ((lift i).symm.trans ((congrArg (·+1) eq).trans (lift j)))
  refine ⟨A,by omega,?_⟩
  intro R
  have enough : (range R).card ≤ (badSplits colour recode base p B ((A+R)^2)).card := by
    apply card_le_card_of_injOn exponent
    · intro i hm
      have before := mem_range.mp hm
      have lower := iterate_lower positive i
      have recover := lift i
      have fit := low_block_fits p (exponent i) prime.two_le (by omega)
      have upper := (iterate_square_upper A i).trans (Nat.pow_le_pow_left (by omega : A+i≤A+R) _)
      refine mem_badSplits.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,fit,?_⟩
      intro good
      have forced := split_forces_base prime inv inj good
      rw [recover,invariant_iterate inv positive,stable] at forced
      exact outside forced
    · exact fun _ _ _ _ eq => unique eq
  simpa only [card_range] using enough

theorem sparse_digit_rigidity {α : Type*} (colour : ℕ → α) (recode : α → α) (base : α)
    {p : ℕ} (prime : p.Prime) (inv : Invariant colour) (inj : Injective recode) (B N : ℕ)
    (small : ∀ X : ℕ, N≤X → (badSplits colour recode base p B X).card^3≤X) :
    ∀ a : ℕ, 0<a → colour a=base := by
  intro a ha
  by_contra outside
  obtain ⟨A,_,many⟩ := many_failed_digit_splits colour recode base prime ha inv inj outside B
  let R := A+N+5
  have rp : 0<R := by dsimp [R]; omega
  have five : 4<R := by dsimp [R]; omega
  have bound : (A+R)^2 ≤ (2*R)^2 := Nat.pow_le_pow_left (by dsimp only [R]; omega) _
  have large : N≤(A+R)^2 := (show N≤A+R by dsimp only [R]; omega).trans (Nat.le_self_pow (by decide) _)
  have impossible := (Nat.pow_le_pow_left (many R) 3).trans ((small _ large).trans bound)
  have strong : (2*R)^2 < R^3 := by
    calc
      _ = 4*R^2 := by ring
      _ < R*R^2 := Nat.mul_lt_mul_of_pos_right five (Nat.pow_pos rp)
      _ = _ := by ring
  exact strong.not_ge impossible

/-- A fixed prime base is enough. Only the empty low block and the block encoding e+1
are tested; exceptions of order X^(1/3) among exponent positions are allowed. -/
theorem registered_iff_sparse_digit_splits (p : ℕ) (prime : p.Prime) :
    (∀ n : ℕ, 200<n → Meets n 1) ↔
      ∃ (recode : Prop → Prop) (_ : Injective recode) (B N : ℕ),
        ∀ X : ℕ, N≤X → (badSplits (fun x => Meets x 1) recode True p B X).card^3≤X := by
  classical
  constructor
  · intro all
    refine ⟨id,injective_id,0,0,?_⟩
    intro X _
    have empty : badSplits (fun x => Meets x 1) id True p 0 X=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro e member
      have bad := (mem_badSplits.mp member).2.2
      apply bad
      have one := tail_positive all (Nat.pow_pos prime.pos (n:=e))
      have two := tail_positive all (Nat.succ_pos e)
      have both := tail_positive all (show 0<p^e+(e+1) by omega)
      exact ⟨propext ⟨fun _ => trivial,fun _ => one⟩,propext ⟨fun _ => two,fun _ => both⟩⟩
    simp [empty]
  · rintro ⟨recode,inj,B,N,small⟩ n hn
    have res := sparse_digit_rigidity (fun x => Meets x 1) recode True prime basin_invariant inj B N small
    exact (res n (by omega)).mpr trivial

#print axioms split_forces_base
#print axioms many_failed_digit_splits
#print axioms sparse_digit_rigidity
#print axioms registered_iff_sparse_digit_splits

end Erdos414.OrbitWidth
