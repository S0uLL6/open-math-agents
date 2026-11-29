import SeedBudget.ExactCriterion
import SeedBudget.FiniteWindow
import Mathlib.Order.Filter.Ultrafilter.Basic

namespace Erdos1052SeedBudget

open Finset Filter ForestSix

/-- Every finite window of the same pair of supports is reproduced exactly
by admissible numbers with arbitrarily large exponent. -/
@[expose] def RecurringSupports (Q E : Set ℕ) : Prop :=
  ∀ T A : ℕ, ∃ n : ℕ, RegisteredNumber n ∧ A < padicValNat 2 n ∧
    ∀ q ≤ T, (q ∈ Q ↔ q ∈ residualSupport n) ∧ (q ∈ E ↔ q ∈ nonseedWithOneModThreeFactors n)

noncomputable def supportWindow (Q : Set ℕ) (T : ℕ) : Finset ℕ := by
  classical
  exact (range (T+1)).filter (· ∈ Q)

theorem mem_supportWindow {Q : Set ℕ} {T q : ℕ} : q ∈ supportWindow Q T ↔ q ≤ T ∧ q ∈ Q := by
  classical
  simp [supportWindow]

private theorem agree_window {Q : Set ℕ} {T : ℕ} {F : Finset ℕ}
    (h : ∀ q ≤ T, q ∈ Q ↔ q ∈ F) : supportWindow Q T = F.filter (· ≤ T) := by
  ext q
  rw [mem_supportWindow,mem_filter]
  constructor
  · exact fun ⟨size,mem⟩ => ⟨(h q size).mp mem,size⟩
  · exact fun ⟨mem,size⟩ => ⟨size,(h q size).mpr mem⟩

/-- Preserve an additional restriction on the numbers which realize each finite window. -/
@[expose] def RecurringWith (P : ℕ → Prop) (Q E : Set ℕ) : Prop :=
  ∀ T A : ℕ, ∃ n : ℕ, RegisteredNumber n ∧ P n ∧ A < padicValNat 2 n ∧
    ∀ q ≤ T, (q ∈ Q ↔ q ∈ residualSupport n) ∧ (q ∈ E ↔ q ∈ nonseedWithOneModThreeFactors n)

theorem RecurringWith.forget {P Q E} (recurs : RecurringWith P Q E) : RecurringSupports Q E := by
  intro T A
  obtain ⟨n,good,_,big,matchQ⟩ := recurs T A
  exact ⟨n,good,big,matchQ⟩

theorem supports_of_nested_families {P : ℕ → ℕ → Prop}
    (nested : ∀ i j n, i ≤ j → P j n → P i n)
    (fails : ∀ A : ℕ, ∃ n : ℕ, RegisteredNumber n ∧ P A n ∧ A < padicValNat 2 n) :
    ∃ Q E : Set ℕ, E.Infinite ∧ ∀ i, RecurringWith (P i) Q E := by
  classical
  choose f good prop grows using fails
  let U := hyperfilter ℕ
  let stable := fun (F : ℕ → Finset ℕ) => {q : ℕ | ∀ᶠ i in U, q ∈ F (f i)}
  let Q := stable residualSupport
  let E := stable nonseedWithOneModThreeFactors
  have agree (F : ℕ → Finset ℕ) (q : ℕ) : ∀ᶠ i in U, q ∈ stable F ↔ q ∈ F (f i) := by
    by_cases h : q ∈ stable F
    · exact (show ∀ᶠ i in U, q ∈ F (f i) from h).mono (fun i hi => iff_of_true h hi)
    · have neg : ∀ᶠ i in U, q ∉ F (f i) := Ultrafilter.eventually_not.mpr h
      exact neg.mono fun i hi => iff_of_false h hi
  have recur (k : ℕ) : RecurringWith (P k) Q E := by
    intro T A
    have within : ∀ᶠ i in U, ∀ q ∈ range (T+1),
        (q ∈ Q ↔ q ∈ residualSupport (f i)) ∧
        (q ∈ E ↔ q ∈ nonseedWithOneModThreeFactors (f i)) :=
      (eventually_all_finset _).mpr (fun q _ => (agree residualSupport q).and
        (agree nonseedWithOneModThreeFactors q))
    have big : ∀ᶠ i in U, max A k ≤ i := Nat.hyperfilter_le_atTop (eventually_ge_atTop _)
    obtain ⟨i,hi,hA⟩ := (within.and big).exists
    exact ⟨f i,good i,nested k i (f i) ((le_max_right _ _).trans hA) (prop i),((le_max_left _ _).trans hA).trans_lt (grows i),fun q lo => hi q (mem_range.mpr (by omega))⟩
  refine ⟨Q,E,?_,recur⟩
  intro finite
  obtain ⟨T,A,bound⟩ := successor_finite_window finite.toFinset.card
  obtain ⟨n,⟨perf,rep,exp,_,_,_⟩,_,big,agree⟩ := recur 0 T A
  have sizes := agree_window (fun q lo => (agree q lo).2)
  have sub : supportWindow E T ⊆ finite.toFinset := fun q h =>
    finite.mem_toFinset.mpr (mem_supportWindow.mp h).2
  exact (not_le_of_gt big) (bound n perf rep exp (sizes ▸ card_le_card sub))

theorem supports_of_unbounded_family {P : ℕ → Prop}
    (fails : ∀ A : ℕ, ∃ n : ℕ, RegisteredNumber n ∧ P n ∧ A < padicValNat 2 n) :
    ∃ Q E : Set ℕ, E.Infinite ∧ RecurringWith P Q E := by
  obtain ⟨Q,E,inf,recur⟩ := supports_of_nested_families (P := fun _ n => P n)
    (fun _ _ _ _ h => h) fails
  exact ⟨Q,E,inf,recur 0⟩

/-- The finite-window estimate prevents all clean primes from escaping to
infinity when taking a limit of admissible supports. -/
theorem exact_failure_iff_recurring_supports :
    ¬ OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 ↔
      ∃ Q E : Set ℕ, E.Infinite ∧ RecurringSupports Q E := by
  classical
  rw [exact_H3_iff_registered_bound]
  constructor
  · intro fail
    push Not at fail
    obtain ⟨Q,E,inf,recur⟩ := supports_of_unbounded_family (P := fun _ => True) (fun A => by
      obtain ⟨n,good,big⟩ := fail A
      exact ⟨n,good,trivial,big⟩)
    exact ⟨Q,E,inf,recur.forget⟩
  · rintro ⟨Q,E,_,recur⟩ ⟨A,bound⟩
    obtain ⟨n,good,big,_⟩ := recur 0 A
    exact (not_le_of_gt big) (bound n good)

/-- A necessary obstruction formulated solely in terms of a set of primes.
The upper and lower product conditions fix the supremum exactly in ℚ. -/
structure InfiniteResidualForest (Q : Set ℕ) : Prop where
  infinite : Q.Infinite
  prime : ∀ q ∈ Q, q.Prime
  excluded : ∀ q ∈ Q, q ∉ ({2,3,5,7,11,13,23,31} : Finset ℕ)
  seventeen : 17 ∈ Q
  pair : 47 ∈ Q ∨ 53 ∈ Q
  closed : ∀ p ∈ Q, ∀ q, q.Prime → q ≠ 2 → q ≠ 3 → q ∣ p+1 → q ∈ Q
  unique : ∀ q ∈ Q, ∀ p ∈ Q, ∀ r ∈ Q, q ∣ p+1 → q ∣ r+1 → p=r
  ternary : ∀ T, ∑ q ∈ supportWindow Q T, (q+1).factorization 3 ≤ 14
  below : ∀ T, (∏ q ∈ supportWindow Q T, abundance q) < (3^14:ℚ)/2^22
  approach : ∀ c : ℚ, c < (3^14:ℚ)/2^22 → ∃ T, c < ∏ q ∈ supportWindow Q T, abundance q

private theorem split_window_product (F : Finset ℕ) (T : ℕ) :
    (∏ q ∈ F, abundance q) =
      (∏ q ∈ F.filter (· ≤ T), abundance q) * (∏ q ∈ F.filter (fun q => T < q), abundance q) := by
  simpa only [not_le] using (prod_filter_mul_prod_filter_not F (· ≤ T) abundance).symm

private theorem whole_balance {n : ℕ} (h : RegisteredNumber n) :
    let w := ∏ q ∈ residualSupport n, abundance q
    let a := padicValNat 2 n
    let B : ℚ := 3^14/2^22
    w < B ∧ w*((2:ℚ)^a+1) = B*2^a := by
  obtain ⟨pr,_,bal⟩ := registered_support_balance h.1 h.2.1 h.2.2.1
  dsimp only
  have ratio := abundance_formula pr bal
  let w := ∏ q ∈ residualSupport n, abundance q
  let a := padicValNat 2 n
  let B : ℚ := 3^14/2^22
  change w < B ∧ w*((2:ℚ)^a+1) = B*2^a
  have eq : w*((2:ℚ)^a+1) = B*2^a := by
    dsimp [w,B,a]
    rw [ratio]
    field_simp
  refine ⟨?_,eq⟩
  have pos : 0 < w := prod_pos fun q hq => abundance_pos (pr q hq).two_le
  by_contra! no
  nlinarith [mul_le_mul_of_nonneg_right no (show (0:ℚ) ≤ 2^a by positivity)]

theorem recurring_infinite_forest {Q E : Set ℕ} (many : E.Infinite) (recurs : RecurringSupports Q E) :
    InfiniteResidualForest Q := by
  classical
  have info (q : ℕ) (hq : q ∈ Q) :
      q.Prime ∧ q ∉ ({2,3,5,7,11,13,23,31} : Finset ℕ) := by
    obtain ⟨n,h,_,matchQ⟩ := recurs q 0
    obtain ⟨pr,absent,_⟩ := registered_support_balance h.1 h.2.1 h.2.2.1
    have qn := ((matchQ q le_rfl).1).mp hq
    exact ⟨pr q qn,absent q qn⟩
  have sub : E ⊆ Q := by
    intro q hq
    obtain ⟨n,_,_,matchQ⟩ := recurs q 0
    have matchq := matchQ q le_rfl
    exact matchq.1.mpr (mem_uncharged_nonseed.mp (successor_subset n (matchq.2.mp hq))).1
  obtain ⟨n,hn,_,small⟩ := recurs 53 0
  have named := seventeen_registered hn.1 hn.2.1 hn.2.2.1
  have pair := fortyseven_or_fiftythree_registered hn.1 hn.2.1 hn.2.2.1
  refine ⟨many.mono sub,fun q h => (info q h).1,fun q h => (info q h).2,
    ((small 17 (by decide)).1).mpr named,
    pair.imp ((small 47 (by decide)).1).mpr ((small 53 le_rfl).1).mpr,?_,?_,?_,?_,?_⟩
  · intro p hp q qp n2 n3 dv
    obtain ⟨v,h,_,agree⟩ := recurs (max p q) 0
    obtain ⟨pr,absent,bal⟩ := registered_support_balance h.1 h.2.1 h.2.2.1
    obtain ⟨closed,_⟩ := residual_edges pr (fun mem => absent 3 mem (by decide)) bal
    exact ((agree q (le_max_right _ _)).1).mpr
      (closed q qp n2 n3 p (((agree p (le_max_left _ _)).1).mp hp) dv)
  · intro q hq p hp r hr dp dr
    obtain ⟨v,h,_,agree⟩ := recurs (max p r) 0
    obtain ⟨pr,absent,bal⟩ := registered_support_balance h.1 h.2.1 h.2.2.1
    obtain ⟨_,uniq⟩ := residual_edges pr (fun mem => absent 3 mem (by decide)) bal
    have ⟨qp,notin⟩ := info q hq
    exact uniq q qp (fun e => notin (by rw [e]; decide)) (fun e => notin (by rw [e]; decide))
      p (((agree p (le_max_left _ _)).1).mp hp) r (((agree r (le_max_right _ _)).1).mp hr) dp dr
  · intro T
    obtain ⟨v,h,_,agree⟩ := recurs T 0
    obtain ⟨pr,absent,bal⟩ := registered_support_balance h.1 h.2.1 h.2.2.1
    obtain ⟨budget,_⟩ := balance_coordinates pr (fun mem => absent 3 mem (by decide)) bal
    rw [agree_window (fun q sz => (agree q sz).1)]
    exact (sum_le_sum_of_subset (filter_subset _ _)).trans (by omega)
  · intro T
    obtain ⟨v,h,_,agree⟩ := recurs T 0
    obtain ⟨pr,_,_⟩ := registered_support_balance h.1 h.2.1 h.2.2.1
    have all (q : ℕ) (hq : q ∈ residualSupport v) : 1 ≤ abundance q := by
      rw [abundance_eq,le_div_iff₀ (by exact_mod_cast (pr q hq).pos)]
      linarith
    rw [agree_window (fun q sz => (agree q sz).1)]
    apply lt_of_le_of_lt _ (whole_balance h).1
    exact prod_le_prod_of_subset_of_one_le (filter_subset _ _) (fun q hq => (all q (mem_filter.mp hq).1).trans' zero_le_one)
      (fun q hq _ => all q hq)
  · intro c hc
    let B : ℚ := 3^14/2^22
    have cb : c < B := hc
    obtain ⟨m,hm⟩ := exists_nat_gt ((B+c)/(B-c))
    obtain ⟨T,tail⟩ := uniform_residual_tail m
    obtain ⟨v,h,grows,agree⟩ := recurs T m
    refine ⟨T,?_⟩
    rw [agree_window (fun q sz => (agree q sz).1)]
    let S := residualSupport v
    let w := ∏ q ∈ S, abundance q
    let s := ∏ q ∈ S.filter (· ≤ T), abundance q
    let u := ∏ q ∈ S.filter (fun q => T < q), abundance q
    let a := padicValNat 2 v
    obtain ⟨pr,_,_⟩ := registered_support_balance h.1 h.2.1 h.2.2.1
    have pos : 0 ≤ s := prod_nonneg fun q hq => (abundance_pos (pr q (mem_filter.mp hq).1).two_le).le
    obtain ⟨below,eq⟩ := whole_balance h
    change w < B at below
    change w*((2:ℚ)^a+1)=B*2^a at eq
    have tight := tail v h.1 h.2.1 h.2.2.1
    change u ≤ 1+1/((m:ℚ)+1) at tight
    have split : w=s*u := split_window_product S T
    have mp : (0:ℚ) < (m:ℚ)+1 := by positivity
    have ma : (m:ℚ) ≤ a := by exact_mod_cast grows.le
    have bern := one_add_mul_le_pow (a := (1:ℚ)) (by norm_num) a
    simp only [mul_one,one_add_one_eq_two] at bern
    have le : (m:ℚ)+1 ≤ (2:ℚ)^a := by linarith only [bern,ma]
    have small := mul_le_mul_of_nonneg_left le (sub_nonneg.mpr below.le)
    have gain := (div_lt_iff₀ (sub_pos.mpr cb)).mp hm
    change c < s
    by_contra! bad
    have prod := mul_le_mul_of_nonneg_left tight pos
    rw [←split,mul_add,mul_one,←div_eq_mul_one_div] at prod
    have inc : (w-s)*((m:ℚ)+1) ≤ s := (le_div_iff₀ mp).mp (by linarith only [prod])
    have caps := mul_le_mul_of_nonneg_right bad (show (0:ℚ) ≤ (m:ℚ)+2 by positivity)
    nlinarith only [small,inc,gain,eq,below,cb,caps]

/-- Ruling out this infinite product suffices for the exact registered H3.
This implication makes no assumption on the parity of the exponent. -/
theorem exact_of_no_infinite_forest (exclude : ¬ ∃ Q : Set ℕ, InfiniteResidualForest Q) :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 := by
  by_contra fail
  obtain ⟨Q,E,inf,recur⟩ := exact_failure_iff_recurring_supports.mp fail
  exact exclude ⟨Q,recurring_infinite_forest inf recur⟩

end Erdos1052SeedBudget
