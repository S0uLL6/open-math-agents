import SeedBudget.DyadicRay
import Mathlib.Data.Nat.Nth

namespace Erdos1052SeedBudget

open Finset

/-- A vertex where the relation between consecutive primes in the sorted
support fails to have the form p+1=2^b q. The minimum is never counted. -/
def DyadicBreak (Q : Set ℕ) (p : ℕ) : Prop :=
  p ∈ Q ∧ ∃ q ∈ Q, q < p ∧ (∀ r ∈ Q, q < r → r < p → False) ∧ ¬∃ b : ℕ, p+1=2^b*q

noncomputable def residualBreaks (n : ℕ) : Finset ℕ := by
  classical
  exact (residualSupport n).filter (DyadicBreak (residualSupport n : Set ℕ))

private theorem same_break {Q V : Set ℕ} {T p : ℕ} (size : p ≤ T)
    (agree : ∀ q ≤ T, q ∈ Q ↔ q ∈ V) (h : DyadicBreak Q p) : DyadicBreak V p := by
  obtain ⟨pm,q,qm,lt,gap,bad⟩ := h
  exact ⟨(agree p size).mp pm,q,(agree q (lt.le.trans size)).mp qm,lt,
    fun r hr gt small => gap r ((agree r (small.le.trans size)).mpr hr) gt small,bad⟩

/-- Infinitely many failures of the consecutive dyadic relation are needed
in any limiting forest having the required rational abundance. -/
theorem infinite_consecutive_breaks {Q : Set ℕ} (forest : InfiniteResidualForest Q) :
    {p | DyadicBreak Q p}.Infinite := by
  classical
  intro finite
  let K := finite.toFinset.sup id
  let F := supportWindow Q K
  let V := Q \ (F : Set ℕ)
  have inf : V.Infinite := forest.infinite.sdiff F.finite_toSet
  let ray := Nat.nth (fun q => q ∈ V)
  have asc : StrictMono ray := Nat.nth_strictMono inf
  have range_eq : Set.range ray=V := Nat.range_nth_of_infinite inf
  have on (i : ℕ) : ray i ∈ V := range_eq ▸ (show ray i ∈ Set.range ray from ⟨i,rfl⟩)
  have large (i : ℕ) : K < ray i := by
    have h := on i
    by_contra! small
    exact h.2 (mem_supportWindow.mpr ⟨small,h.1⟩)
  have cover : Q=(F:Set ℕ) ∪ Set.range ray := by
    rw [range_eq]
    ext q
    by_cases mem : q ∈ F
    · exact iff_of_true (mem_supportWindow.mp mem).2 (Or.inl mem)
    · constructor
      · exact fun h => Or.inr ⟨h,mem⟩
      · rintro (h|h)
        · exact (mem_supportWindow.mp h).2
        · exact h.1
  have link (i : ℕ) : ∃ b : ℕ, ray (i+1)+1=2^b*ray i := by
    by_contra bad
    have bp : DyadicBreak Q (ray (i+1)) := by
      refine ⟨(on _).1,ray i,(on i).1,asc (Nat.lt_succ_self i),?_,bad⟩
      intro r rm gt lt
      have vr : r ∈ V := ⟨rm,fun hf => (not_le_of_gt ((large i).trans gt)) (mem_supportWindow.mp hf).1⟩
      obtain ⟨j,eq⟩ := range_eq.symm ▸ vr
      rw [←eq] at gt lt
      have ij := asc.lt_iff_lt.mp gt
      have ji := asc.lt_iff_lt.mp lt
      omega
    have le : ray (i+1) ≤ K := le_sup (f := id) (finite.mem_toFinset.mpr bp)
    exact (not_le_of_gt (large _)) le
  choose b hb using link
  exact infinite_forest_not_one_ray forest F ray b asc cover
    (fun q h => (mem_supportWindow.mp h).1.trans_lt (large 0)) hb

/-- For each M a uniform bound exists for the entire registered subfamily
in which at most M consecutive pairs fail the dyadic successor relation.
There is no bound assumed on the lengths of the remaining runs. -/
theorem bounded_consecutive_breaks (M : ℕ) :
    ∃ A : ℕ, ∀ n : ℕ, RegisteredNumber n → (residualBreaks n).card ≤ M → padicValNat 2 n ≤ A := by
  classical
  by_contra! fail
  obtain ⟨Q,E,inf,recurs⟩ := supports_of_unbounded_family fail
  have forest := recurring_infinite_forest inf recurs.forget
  obtain ⟨S,sub,size⟩ := (infinite_consecutive_breaks forest).exists_subset_card_eq (M+1)
  obtain ⟨n,_,cap,_,agree⟩ := recurs (S.sup id) 0
  have incl : S ⊆ residualBreaks n := by
    intro p hp
    have b := same_break (le_sup (f := id) hp) (fun q l => (agree q l).1) (sub hp)
    unfold residualBreaks
    exact mem_filter.mpr ⟨b.1,b⟩
  have := (card_le_card incl).trans cap
  omega

abbrev consecutiveBreakCriterion : Prop :=
  ∃ M : ℕ, ∀ n : ℕ, RegisteredNumber n → (residualBreaks n).card ≤ M

theorem exact_H3_iff_consecutive_breaks :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 ↔ consecutiveBreakCriterion := by
  rw [exact_H3_iff_registered_bound]
  constructor
  · rintro ⟨A,h⟩
    refine ⟨A,?_⟩
    intro n good
    obtain ⟨pr,absent,bal⟩ := registered_support_balance good.1 good.2.1 good.2.2.1
    have count := card_two_budget pr (fun h => absent 2 h (by decide)) bal
    have sub : residualBreaks n ⊆ residualSupport n := by
      classical
      unfold residualBreaks
      exact filter_subset _ _
    exact (card_le_card sub).trans ((by omega : (residualSupport n).card ≤ padicValNat 2 n).trans (h n good))
  · rintro ⟨M,h⟩
    obtain ⟨A,limit⟩ := bounded_consecutive_breaks M
    exact ⟨A,fun n good => limit n good (h n good)⟩

end Erdos1052SeedBudget
