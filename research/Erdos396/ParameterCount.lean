module

public import ParameterFibers
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace Erdos396.LocalCarries

open Finset

/-- In an interval of length N, a prescribed set of residues is visited at
most (N/z+1) times per residue, for any starting point. -/
theorem interval_residues_card (A N z : ℕ) (_hz : 0<z) (S : Finset ℕ) :
    ((Ico A (A+N)).filter (fun t => t%z∈S)).card≤(N/z+1)*S.card := by
  let B := (Ico A (A+N)).filter (fun t => t%z∈S)
  let f (t : ℕ) := ((t-A)/z,t%z)
  have into : ∀ t∈B, f t∈(range (N/z+1))×ˢ S := by
    intro t ht
    obtain ⟨ran,rem⟩ := Finset.mem_filter.mp ht
    obtain ⟨lo,hi⟩ := Finset.mem_Ico.mp ran
    have divBound : (t-A)/z≤N/z := Nat.div_le_div_right (by omega : t-A≤N)
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by change (t-A)/z<N/z+1; omega),rem⟩
  have inj : (B:Set ℕ).InjOn f := by
    intro a ha b hb eq
    have lo := (Finset.mem_Ico.mp (Finset.mem_filter.mp ha).1).1
    have lo' := (Finset.mem_Ico.mp (Finset.mem_filter.mp hb).1).1
    have eqd := congrArg Prod.fst eq
    have eqm := congrArg Prod.snd eq
    change (a-A)/z=(b-A)/z at eqd
    change a%z=b%z at eqm
    have sub : a-A≡b-A [MOD z] := Nat.ModEq.sub_right lo lo' (show a≡b [MOD z] from eqm)
    have av := Nat.mod_add_div (a-A) z
    have bv := Nat.mod_add_div (b-A) z
    change (a-A)%z=(b-A)%z at sub
    rw [eqd,sub] at av; omega
  simpa only [Finset.card_product,Finset.card_range] using Finset.card_le_card_of_injOn f into inj

/-- Effective finite union test for the existence of one common parameter,
with freely varying digit depths at the different primes. -/
theorem finite_parameter_window_avoiding (D R L A N : ℕ) (S : Finset ℕ) (depth : ℕ→ℕ) (Z : Finset ℕ)
    (hr : 0<R) (positive : ∀ t∈Ico A (A+N), L<D*t^R)
    (primes : ∀ p∈S, p.Prime ∧ p≠2 ∧ L<p)
    (budget : L*(∑ p∈S, (N/p^(2*depth p+1)+1)*R*(digitWeight p)^(depth p))+Z.card<N) :
    ∃ t∈Ico A (A+N), t∉Z ∧ ∀ s : ℕ, 0<s → s≤L → ∀ p∈S,
      (D*t^R-s).factorization p ≤ (D*t^R-s).centralBinom.factorization p := by
  classical
  let failures (s p : ℕ) := (Ico A (A+N)).filter (fun t =>
    t%p^(2*depth p+1)∈badParameterResidues D R s p (depth p))
  let excluded := (range L).biUnion (fun j => S.biUnion (fun p => failures (j+1) p))
  have bound (j : ℕ) (hj : j∈range L) (p : ℕ) (hp : p∈S) :
      (failures (j+1) p).card ≤ (N/p^(2*depth p+1)+1)*R*(digitWeight p)^(depth p) := by
    obtain ⟨prime,odd,large⟩ := primes p hp
    have jl := Finset.mem_range.mp hj
    have local' := badParameterResidues_card (D:=D) (h:=depth p) prime odd hr
      (by omega : 0<j+1) (by omega : j+1<p)
    exact (interval_residues_card A N _ (pow_pos prime.pos _) _).trans
      (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ local')
  have cb : excluded.card ≤ L*(∑ p∈S, (N/p^(2*depth p+1)+1)*R*(digitWeight p)^(depth p)) := calc
    _ ≤ ∑ j∈range L, (S.biUnion (fun p => failures (j+1) p)).card := Finset.card_biUnion_le
    _ ≤ ∑ j∈range L, ∑ p∈S, (N/p^(2*depth p+1)+1)*R*(digitWeight p)^(depth p) :=
      Finset.sum_le_sum (fun j hj => Finset.card_biUnion_le.trans (Finset.sum_le_sum (bound j hj)))
    _ = _ := by simp
  have card : (Ico A (A+N)).card=N := by simp
  have total : (excluded∪Z).card < (Ico A (A+N)).card := by
    rw [card]
    exact (Finset.card_union_le _ _).trans_lt ((Nat.add_le_add_right cb _).trans_lt budget)
  obtain ⟨t,ht,out⟩ := Finset.exists_mem_notMem_of_card_lt_card total
  rw [Finset.mem_union,not_or] at out
  refine ⟨t,ht,out.2,?_⟩
  intro s hs hsL p hp
  by_contra! bad
  have pos := positive t ht
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  apply out.1
  refine Finset.mem_biUnion.mpr ⟨j,Finset.mem_range.mpr (by omega),Finset.mem_biUnion.mpr
    ⟨p,hp,Finset.mem_filter.mpr ⟨ht,?_⟩⟩⟩
  exact mem_badParameterResidues (primes p hp).1 (by omega) bad

/-- Effective finite union test for the existence of one common parameter,
with freely varying digit depths at the different primes. -/
theorem finite_parameter_window (D R L A N : ℕ) (S : Finset ℕ) (depth : ℕ→ℕ)
    (hr : 0<R) (positive : ∀ t∈Ico A (A+N), L<D*t^R)
    (primes : ∀ p∈S, p.Prime ∧ p≠2 ∧ L<p)
    (budget : L*(∑ p∈S, (N/p^(2*depth p+1)+1)*R*(digitWeight p)^(depth p))<N) :
    ∃ t∈Ico A (A+N), ∀ s : ℕ, 0<s → s≤L → ∀ p∈S,
      (D*t^R-s).factorization p ≤ (D*t^R-s).centralBinom.factorization p := by
  obtain ⟨t,ht,_,good⟩ := finite_parameter_window_avoiding D R L A N S depth ∅ hr positive
    primes (by simpa using budget)
  exact ⟨t,ht,good⟩

/-- The contribution of one prime is exponentially small when its
forbidden digit mass is a fixed proportion of the radix block. -/
theorem relative_parameter_cost_with_mass {N R p h b W : ℕ} {rho : ℝ}
    (hp : 0<p) (hn : p^(b*h+1)≤N) (rate : (W:ℝ)≤rho*(p:ℝ)^b) :
    (((N/p^(b*h+1)+1)*R*W^h:ℕ):ℝ) ≤
      2*(N:ℝ)*(R:ℝ)*(1/(p:ℝ))*rho^h := by
  let z := p^(b*h+1)
  have hz : 0<z := pow_pos (by omega) _
  have divLe := Nat.div_mul_le_self N z
  have h2 : (N/z+1)*z ≤ 2*N := by rw [Nat.add_mul,Nat.one_mul]; omega
  have powered := pow_le_pow_left₀ (Nat.cast_nonneg _) rate h
  have Bbound : ((N/z+1:ℕ):ℝ)*(z:ℝ) ≤ 2*N := by exact_mod_cast h2
  have ppos : (0:ℝ)<p := by exact_mod_cast (by omega : 0<p)
  have zpos : (0:ℝ)<z := by exact_mod_cast hz
  push_cast
  calc
    _ ≤ (2*(N:ℝ)/(z:ℝ))*(R:ℝ)*((rho*(p:ℝ)^b)^h) := by
      apply mul_le_mul _ powered (by positivity) (by positivity)
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply (le_div_iff₀ zpos).mpr
      simpa using Bbound
    _ = _ := by
      dsimp only [z]
      push_cast
      rw [mul_pow,←pow_mul,pow_succ]
      field_simp

/-- The carry budget with two digit blocks for arbitrary valuations. -/
theorem relative_parameter_cost {N R p h : ℕ} (hp : 3≤p) (hn : p^(2*h+1)≤N) :
    (((N/p^(2*h+1)+1)*R*(digitWeight p)^h:ℕ):ℝ) ≤
      2*(N:ℝ)*(R:ℝ)*(1/(p:ℝ))*(4/5:ℝ)^h := by
  apply relative_parameter_cost_with_mass (by omega) hn
  have hr : 5*(digitWeight p:ℝ)≤4*(p:ℝ)^2 := by exact_mod_cast digitWeight_decay hp
  linarith

end Erdos396.LocalCarries
