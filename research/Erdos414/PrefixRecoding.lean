module

public import DigitObstruction

@[expose] public section

open Finset Function

namespace Erdos414.OrbitWidth

/-- On this entire leading-one block, its colours can be read from the low block alone. -/
def PrefixRule {α : Type*} (colour : ℕ → α) (recode : α → α) (p e : ℕ) : Prop :=
  ∀ t : ℕ, t<p^e → colour (p^e+t)=recode (colour t)

theorem visits_leading_block {a P : ℕ} (ha : 0<a) (below : a<P) :
    ∃ k t : ℕ, t<P ∧ step^[k] a=P+t := by
  obtain ⟨k,hx,advance⟩ := crosses ha (show a≤P-1 by omega)
  let x := step^[k] a
  have small : x≤P-1 := hx
  have beyond : P-1<step x := advance
  have jump : step x≤x+x := Nat.add_le_add_left (Nat.card_divisors_le_self x) x
  refine ⟨k+1,step x-P,by omega,?_⟩
  rw [iterate_succ_apply']
  change step x = _
  omega

private theorem diagonal_of_prefix {α : Type*} {colour : ℕ → α} {recode : α → α}
    {p e : ℕ} (prime : p.Prime) (high : 2≤e) (rule : PrefixRule colour recode p e) :
    DiagonalSplit colour recode (colour 0) p e := by
  exact ⟨by simpa using rule 0 (Nat.pow_pos prime.pos),
    rule (e+1) (low_block_fits p e prime.two_le high)⟩

/-- A fixed prefix recoding cannot distinguish two positive components. Neither
injectivity of the recoding nor finiteness of the alphabet is assumed. -/
theorem fixed_prefix_rigidity {α : Type*} (colour : ℕ → α) (recode : α → α)
    {p : ℕ} (prime : p.Prime) (inv : Invariant colour) (B : ℕ)
    (law : ∀ e : ℕ, B≤e → PrefixRule colour recode p e) :
    ∀ a : ℕ, 0<a → colour a=recode (colour 0) := by
  have collapse (a : ℕ) (ha : 0<a) : recode (colour a)=recode (colour 0) := by
    let A := step^[B+3] a
    have start : a+(B+3)≤A := iterate_lower ha _
    have high : 2≤A-1 := by omega
    have forced := split_compresses_base prime inv
      (diagonal_of_prefix prime high (law (A-1) (by omega)))
    have recover : A-1+1=A := by omega
    rw [recover,show colour A=colour a from invariant_iterate inv ha _] at forced
    exact forced
  intro a ha
  let e := a+B+3
  have high : 2≤e := by dsimp [e]; omega
  have fit := low_block_fits p e prime.two_le high
  have enough : a≤e := by dsimp [e]; omega
  obtain ⟨k,t,ht,eq⟩ := visits_leading_block ha (show a<p^e by omega)
  have map := law e (by dsimp [e]; omega) t ht
  rw [←eq,invariant_iterate inv ha] at map
  rcases eq_or_ne t 0 with rfl | h
  · exact map
  · exact map.trans (collapse t (Nat.pos_of_ne_zero h))

/-- On a finite palette of attained colours, each sufficiently high block contains
every colour. A successful recoding at such a block is automatically a permutation. -/
theorem large_prefix_injective {α : Type*} [Finite α] (colour : ℕ → α) {p : ℕ}
    (prime : p.Prime) (inv : Invariant colour) (represented : ∀ c : α, ∃ a : ℕ, 0<a ∧ colour a=c) :
    ∃ E : ℕ, ∀ e : ℕ, E≤e → ∀ recode : α → α, PrefixRule colour recode p e → Injective recode := by
  classical
  let : Fintype α := Fintype.ofFinite α
  choose first pos val using represented
  let M := (univ : Finset α).sup first
  refine ⟨M+2,?_⟩
  intro e large recode rule
  apply (Finite.injective_iff_surjective (f:=recode)).mpr
  intro c
  have capped : first c≤M := le_sup (mem_univ c)
  have fit := low_block_fits p e prime.two_le (by omega)
  obtain ⟨k,t,ht,eq⟩ := visits_leading_block (pos c) (show first c<p^e by omega)
  refine ⟨colour t,?_⟩
  rw [←rule t ht,←eq,invariant_iterate inv (pos c),val]

/-- A failed block admits *no* recoding, even if a different map can be selected
independently at every exponent. -/
noncomputable def failedPrefixBlocks {α : Type*} (colour : ℕ → α) (p B X : ℕ) : Finset ℕ := by
  classical
  exact (Icc B X).filter fun e => ¬∃ recode : α → α, PrefixRule colour recode p e

private theorem mem_failedPrefixBlocks {α : Type*} {colour : ℕ → α} {p B X e : ℕ} :
    e∈failedPrefixBlocks colour p B X ↔ e∈Icc B X ∧ ¬∃ recode : α → α, PrefixRule colour recode p e := by
  classical
  exact mem_filter

/-- A failed block has a concrete pair of low inputs tied in colour whose two
high-block copies have different colours. -/
theorem failed_prefix_iff_pair {α : Type*} (colour : ℕ → α) (p e : ℕ) :
    (¬∃ recode : α → α, PrefixRule colour recode p e) ↔
      ∃ x y : ℕ, x<p^e ∧ y<p^e ∧ colour x=colour y ∧ colour (p^e+x)≠colour (p^e+y) := by
  classical
  constructor
  · intro bad
    by_contra! noPair
    let recode (c : α) : α := if h : ∃ x : ℕ, x<p^e ∧ colour x=c then
      colour (p^e+h.choose) else colour 0
    apply bad
    refine ⟨recode,?_⟩
    intro x low
    have h : ∃ y : ℕ, y<p^e ∧ colour y=colour x := ⟨x,low,rfl⟩
    dsimp only [recode]
    rw [dif_pos h]
    exact noPair x h.choose low h.choose_spec.1 h.choose_spec.2.symm
  · rintro ⟨x,y,xl,yl,tie,clash⟩ ⟨recode,rule⟩
    exact clash ((rule x xl).trans ((congrArg recode tie).trans (rule y yl).symm))

theorem shifted_failure_mass {A X : ℕ} (positive : 0<A) (D : Finset ℕ)
    (covers : ∀ k : ℕ, step^[k] A≤X → step^[k] A-1∈D) :
    (X+1-A)^2 ≤ D.card*(X*(dyadicLevels X)^3) := by
  classical
  let U := (Icc 1 X).filter fun x => x-1∈D
  have budget := orbit_mass (X:=X) positive U (by
    intro k xmax
    have lower := iterate_lower positive k
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,xmax⟩,covers k xmax⟩)
  have count : U.card≤D.card := by
    apply card_le_card_of_injOn (fun x => x-1)
    · intro x hx
      exact (mem_filter.mp hx).2
    · intro x hx y hy eq
      have px := (mem_Icc.mp (mem_filter.mp hx).1).1
      have py := (mem_Icc.mp (mem_filter.mp hy).1).1
      dsimp at eq
      omega
  exact (Nat.pow_le_pow_left budget 2).trans ((subset_divisor_mass_sq X U (filter_subset ..)).trans
    (Nat.mul_le_mul_right _ count))

/-- If a positive orbit has a colour different from that of 0, the number of failed
exponent positions is at least (X+1-A)^2 divided by X(1+log₂ X)^3 at every cutoff X. -/
theorem adaptive_prefix_lower {α : Type*} [Finite α] (colour : ℕ → α) {p a : ℕ}
    (prime : p.Prime) (inv : Invariant colour) (represented : ∀ c : α, ∃ a : ℕ, 0<a ∧ colour a=c)
    (ha : 0<a) (outside : colour a≠colour 0) (B : ℕ) :
    ∃ A : ℕ, ∀ X : ℕ, (X+1-A)^2 ≤ (failedPrefixBlocks colour p B X).card*(X*(dyadicLevels X)^3) := by
  classical
  obtain ⟨E,permutation⟩ := large_prefix_injective colour prime inv represented
  let A := step^[B+E+3] a
  have start : a+(B+E+3)≤A := iterate_lower ha _
  have positive : 0<A := by omega
  have stable : colour A=colour a := invariant_iterate inv ha _
  refine ⟨A,?_⟩
  intro X
  apply shifted_failure_mass positive
  intro k xmax
  let x := step^[k] A
  have lower : A+k≤x := iterate_lower positive _
  have ceiling : x≤X := xmax
  have recover : x-1+1=x := by omega
  have high : 2≤x-1 := by omega
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩
  rintro ⟨recode,rule⟩
  have forced := split_forces_base prime inv (permutation (x-1) (by omega) recode rule)
    (diagonal_of_prefix prime high rule)
  rw [recover,show colour x=colour A from invariant_iterate inv positive _,stable] at forced
  exact outside forced

theorem mass_rejects_small {A X D : ℕ} (high : 2*A≤X)
    (lower : (X+1-A)^2≤D*(X*(dyadicLevels X)^3)) (small : 4*(dyadicLevels X)^3*D<X) : False := by
  have half : X≤2*(X+1-A) := by omega
  have contra : X*X<X*X := calc
    _ ≤ (2*(X+1-A))*(2*(X+1-A)) := Nat.mul_le_mul half half
    _ = 4*(X+1-A)^2 := by ring
    _ ≤ 4*(D*(X*(dyadicLevels X)^3)) := Nat.mul_le_mul_left 4 lower
    _ = X*(4*(dyadicLevels X)^3*D) := by ring
    _ < X*X := Nat.mul_lt_mul_of_pos_left small (by omega)
  exact contra.false

theorem adaptive_prefix_rigidity {α : Type*} [Finite α] (colour : ℕ → α) {p : ℕ}
    (prime : p.Prime) (inv : Invariant colour) (represented : ∀ c : α, ∃ a : ℕ, 0<a ∧ colour a=c)
    (B : ℕ) (few : ∀ T : ℕ, ∃ X : ℕ, T≤X ∧ 4*(dyadicLevels X)^3*(failedPrefixBlocks colour p B X).card<X) :
    ∀ a : ℕ, 0<a → colour a=colour 0 := by
  intro a ha
  by_contra outside
  obtain ⟨A,lower⟩ := adaptive_prefix_lower colour prime inv represented ha outside B
  obtain ⟨X,high,small⟩ := few (2*A)
  exact mass_rejects_small high (lower X) small

/-- The harmless value at zero is chosen to be the colour of the positive start 1. -/
def mainColour (n : ℕ) : Prop := n=0 ∨ Meets n 1

private theorem main_positive {n : ℕ} (ha : 0<n) : mainColour n ↔ Meets n 1 := by
  simp [mainColour,ha.ne']

private theorem main_invariant : Invariant mainColour := by
  intro n hn
  have next : 0<step n := Nat.add_pos_left hn _
  exact propext ((main_positive next).trans ((Iff.of_eq (basin_invariant n hn)).trans
    (main_positive hn).symm))

theorem registered_iff_sparse_adaptive_blocks (p : ℕ) (prime : p.Prime) :
    (∀ n : ℕ, 200<n → Meets n 1) ↔
      ∃ B : ℕ, ∀ T : ℕ, ∃ X : ℕ, T≤X ∧
        4*(dyadicLevels X)^3*(failedPrefixBlocks mainColour p B X).card<X := by
  classical
  constructor
  · intro all
    have everywhere (n : ℕ) : mainColour n := by
      rcases eq_or_ne n 0 with rfl | nz
      · exact Or.inl rfl
      · exact Or.inr (tail_positive all (Nat.pos_of_ne_zero nz))
    refine ⟨0,?_⟩
    intro T
    refine ⟨T+1,by omega,?_⟩
    have empty : failedPrefixBlocks mainColour p 0 (T+1)=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro e he
      obtain ⟨_,bad⟩ := mem_failedPrefixBlocks.mp he
      exact bad ⟨fun _ => True,fun x _ => propext ⟨fun _ => trivial,fun _ => everywhere _⟩⟩
    simp [empty]
  · rintro ⟨B,few⟩ n hn
    by_contra miss
    have yes : mainColour 1 := Or.inr ⟨0,0,rfl⟩
    have no : ¬mainColour n := fun hc => miss ((main_positive (by omega)).mp hc)
    have represented (c : Prop) : ∃ a : ℕ, 0<a ∧ mainColour a=c := by
      by_cases hc : c
      · exact ⟨1,by decide,propext ⟨fun _ => hc,fun _ => yes⟩⟩
      · exact ⟨n,by omega,propext ⟨fun h => (no h).elim,fun h => (hc h).elim⟩⟩
    have forced := adaptive_prefix_rigidity mainColour prime main_invariant represented B few n (by omega)
    exact no (forced.mpr (Or.inl rfl))

#print axioms visits_leading_block
#print axioms fixed_prefix_rigidity
#print axioms large_prefix_injective
#print axioms failed_prefix_iff_pair
#print axioms adaptive_prefix_lower
#print axioms adaptive_prefix_rigidity
#print axioms registered_iff_sparse_adaptive_blocks

end Erdos414.OrbitWidth
