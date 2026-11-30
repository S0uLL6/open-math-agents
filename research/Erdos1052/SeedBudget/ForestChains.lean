import SeedBudget.NonseedSupport

namespace Erdos1052SeedBudget

open Finset

/-- The length counts vertices. Each downward step goes to a smaller divisor
of the successor of its parent. -/
inductive SuccessorChain (S : Finset ℕ) : ℕ → ℕ → Prop
  | single {p} : p ∈ S → SuccessorChain S p 1
  | cons {p q k} : p ∈ S → q < p → q ∣ p+1 → SuccessorChain S q k → SuccessorChain S p (k+1)

theorem SuccessorChain.start {S p k} (h : SuccessorChain S p k) : p ∈ S := by
  cases h <;> assumption

theorem SuccessorChain.mono {S T p k} (h : SuccessorChain S p k) (sub : S ⊆ T) :
    SuccessorChain T p k := by
  induction h with
  | single hp => exact .single (sub hp)
  | cons hp lt dv _ ih => exact .cons (sub hp) lt dv ih

theorem SuccessorChain.length_le_card {S p k} (h : SuccessorChain S p k) : k ≤ S.card := by
  suffices h' : k ≤ (S.filter (· ≤ p)).card from h'.trans (card_le_card (filter_subset _ _))
  induction h with
  | single hp =>
    exact card_pos.mpr ⟨_,mem_filter.mpr ⟨hp,le_rfl⟩⟩
  | @cons p q k hp lt dv tail ih =>
    have mem : p ∈ S.filter (· ≤ p) := mem_filter.mpr ⟨hp,le_rfl⟩
    have sub : S.filter (· ≤ q) ⊆ (S.filter (· ≤ p)).erase p := by
      intro x hx
      obtain ⟨hx,le⟩ := mem_filter.mp hx
      exact mem_erase.mpr ⟨(le.trans_lt lt).ne,mem_filter.mpr ⟨hx,le.trans lt.le⟩⟩
    have le := ih.trans (card_le_card sub)
    rw [card_erase_of_mem mem] at le
    have := card_pos.mpr ⟨_,mem⟩
    omega

def terminalVertices (S : Finset ℕ) : Finset ℕ :=
  S.filter (fun p => ¬ ∃ q ∈ S, q < p ∧ q ∣ p+1)

theorem mem_terminalVertices {S : Finset ℕ} {p : ℕ} :
    p∈terminalVertices S ↔ p∈S ∧ ¬∃ q∈S, q<p ∧ q∣p+1 := by
  unfold terminalVertices
  exact mem_filter

/-- Removing all vertices without a parent shortens the maximum chain by
one. The remaining forest has no additional terminal vertices. -/
theorem forest_card_from_chains {S : Finset ℕ} {D : ℕ}
    (unique : ∀ q ∈ S, ∀ p ∈ S, ∀ r ∈ S, q ∣ p+1 → q ∣ r+1 → p=r)
    (depth : ∀ p k, SuccessorChain S p k → k ≤ D) :
    S.card ≤ D*(terminalVertices S).card := by
  classical
  induction D generalizing S with
  | zero =>
    have empty : S = ∅ := eq_empty_iff_forall_notMem.mpr (by
      intro p hp
      exact (by decide : ¬ 1 ≤ 0) (depth p 1 (.single hp)))
    simp [empty]
  | succ D ih =>
    let P := S.filter (fun q => ∃ p ∈ S, q < p ∧ q ∣ p+1)
    let I := S.filter (fun p => ∃ q ∈ S, q < p ∧ q ∣ p+1)
    have sub : P ⊆ S := filter_subset _ _
    have find (p : ℕ) (hp : p ∈ I) : ∃ q ∈ P, q ∣ p+1 := by
      obtain ⟨ps,q,qs,lt,dv⟩ := mem_filter.mp hp
      exact ⟨q,mem_filter.mpr ⟨qs,p,ps,lt,dv⟩,dv⟩
    choose! g hg using find
    have ci : I.card ≤ P.card := by
      apply card_le_card_of_injOn g (fun p hp => (hg p hp).1)
      intro p hp r hr eq
      exact unique _ (sub (hg p hp).1) _ (mem_filter.mp hp).1 _ (mem_filter.mp hr).1
        (hg p hp).2 (eq ▸ (hg r hr).2)
    have terms : terminalVertices P ⊆ terminalVertices S := by
      intro p hp
      obtain ⟨pp,no⟩ := mem_filter.mp hp
      refine mem_filter.mpr ⟨sub pp,?_⟩
      rintro ⟨q,qs,lt,dv⟩
      exact no ⟨q,mem_filter.mpr ⟨qs,p,sub pp,lt,dv⟩,lt,dv⟩
    have shorter (q k : ℕ) (path : SuccessorChain P q k) : k ≤ D := by
      obtain ⟨_,p,ps,lt,dv⟩ := mem_filter.mp path.start
      have := depth p (k+1) (.cons ps lt dv (path.mono sub))
      omega
    have bound := ih (S := P) (fun q h p hp r hr => unique q (sub h) p (sub hp) r (sub hr)) shorter
    have partition : I.card + (terminalVertices S).card = S.card :=
      card_filter_add_card_filter_not _
    calc
      S.card = I.card + (terminalVertices S).card := partition.symm
      _ ≤ D*(terminalVertices S).card + (terminalVertices S).card :=
        Nat.add_le_add_right (ci.trans (bound.trans (Nat.mul_le_mul_left _ (card_le_card terms)))) _
      _ = _ := (Nat.succ_mul _ _).symm

/-- Members of E whose successor is a power of two. -/
noncomputable def mersenneLeaves (n : ℕ) : Finset ℕ := by
  classical
  exact (nonseedWithOneModThreeFactors n).filter (fun p => ∃ k : ℕ, p+1=2^k)

theorem mem_mersenneLeaves {n q : ℕ} : q ∈ mersenneLeaves n ↔
    q ∈ nonseedWithOneModThreeFactors n ∧ ∃ k : ℕ, q+1=2^k := by
  classical
  unfold mersenneLeaves
  exact mem_filter

theorem mersenne_subset (n : ℕ) : mersenneLeaves n ⊆ nonseedWithOneModThreeFactors n := by
  classical
  unfold mersenneLeaves
  exact filter_subset _ _

private theorem support_sub (n : ℕ) : nonseedWithOneModThreeFactors n ⊆ residualSupport n :=
  fun _ hp => (mem_uncharged_nonseed.mp (successor_subset n hp)).1

theorem terminal_count_registered {n : ℕ} (perf : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3) (exp : n.factorization 3=19) :
    (terminalVertices (nonseedWithOneModThreeFactors n)).card ≤ (mersenneLeaves n).card+14 := by
  classical
  let E := nonseedWithOneModThreeFactors n
  let N := unchargedNonseed n
  let Q := residualSupport n
  let T := terminalVertices E
  let X := T \ mersenneLeaves n
  obtain ⟨pr,absent,bal⟩ := registered_support_balance perf rep exp
  have h3 : 3 ∉ Q := fun hp => absent 3 hp (by decide)
  obtain ⟨closed,uniq⟩ := residual_edges pr h3 bal
  obtain ⟨_,coords⟩ := balance_coordinates pr h3 bal
  have esub : E ⊆ Q := support_sub n
  have xt (p : ℕ) (hp : p ∈ X) : p ∈ T := (mem_sdiff.mp hp).1
  have xs (p : ℕ) (hp : p ∈ X) : p ∈ E := (mem_filter.mp (xt p hp)).1
  have find (p : ℕ) (hp : p ∈ X) : ∃ q ∈ N \ E, q ∣ p+1 := by
    have pq := esub (xs p hp)
    have oddFactor : ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q ∣ p+1 := by
      by_contra! none
      obtain ⟨k,hk⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_pow_of_no_odd_prime none
      exact (mem_sdiff.mp hp).2 (by
        unfold mersenneLeaves
        exact mem_filter.mpr ⟨xs p hp,k,hk⟩)
    obtain ⟨q,qp,n2,dv⟩ := oddFactor
    have res := (successor_factors (xs p hp) q (Nat.mem_primeFactors.mpr ⟨qp,dv,by omega⟩)).resolve_left n2
    have n3 : q ≠ 3 := by omega
    have qm := closed q qp n2 n3 p pq dv
    have pn2 : p ≠ 2 := fun eq => absent p pq (by rw [eq]; decide)
    have le := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_mul_le qp n2 (pr p pq) pn2 dv
    have q2 := qp.two_le
    have qe : q ∉ E := fun he => (mem_filter.mp (xt p hp)).2 ⟨q,he,by omega,dv⟩
    have ns : ¬ q ∣ 2^(padicValNat 2 n)+1 := by
      intro root
      have val := coords q n2 n3
      simp only [qm,if_true] at val
      have seed := qp.factorization_pos_of_dvd (by positivity) root
      have parent := qp.factorization_pos_of_dvd (Nat.succ_ne_zero p) dv
      have sumle := single_le_sum (f := fun r : ℕ => (r+1).factorization q) (fun _ _ => Nat.zero_le _) pq
      have bad : (2:ℕ) ≤ 1 := (Nat.add_le_add seed (parent.trans_le sumle)).trans val.le
      omega
    exact ⟨q,mem_sdiff.mpr ⟨mem_uncharged_nonseed.mpr ⟨qm,by omega,ns⟩,qe⟩,dv⟩
  choose! g hg using find
  have bound : X.card ≤ (N \ E).card := by
    apply card_le_card_of_injOn g (fun p hp => (hg p hp).1)
    intro p hp r hr eq
    have gn := (mem_sdiff.mp (hg p hp).1).1
    have gq : g p ∈ Q := (mem_uncharged_nonseed.mp gn).1
    have nn (v : ℕ) (bad : v ∈ ({2,3,5,7,11,13,23,31} : Finset ℕ)) : g p ≠ v :=
      fun e => absent _ gq (e ▸ bad)
    exact uniq _ (pr _ gq) (nn 2 (by decide)) (nn 3 (by decide)) _ (esub (xs p hp))
      _ (esub (xs r hr)) (hg p hp).2 (eq ▸ (hg r hr).2)
  have le := uncharged_count_from_successors perf rep exp
  have diff : (N \ E).card=N.card-E.card := card_sdiff_of_subset (successor_subset n)
  have split := card_le_card_sdiff_add_card (s := T) (t := mersenneLeaves n)
  change N.card ≤ E.card+14 at le
  change T.card ≤ _
  change T.card ≤ X.card + _ at split
  omega

theorem chain_count_registered {n D : ℕ} (perf : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3) (exp : n.factorization 3=19)
    (depth : ∀ p k, SuccessorChain (nonseedWithOneModThreeFactors n) p k → k ≤ D) :
    (nonseedWithOneModThreeFactors n).card ≤ D*((mersenneLeaves n).card+14) := by
  obtain ⟨pr,absent,bal⟩ := registered_support_balance perf rep exp
  have h3 : 3 ∉ residualSupport n := fun hp => absent 3 hp (by decide)
  obtain ⟨_,uniq⟩ := residual_edges pr h3 bal
  apply (forest_card_from_chains (D := D) _ depth).trans
  · exact Nat.mul_le_mul_left D (terminal_count_registered perf rep exp)
  · intro q hq p hp r hr
    have qs := support_sub n hq
    exact uniq q (pr q qs) (fun eq => absent q qs (by rw [eq]; decide))
      (fun eq => absent q qs (by rw [eq]; decide)) p (support_sub n hp) r (support_sub n hr)

end Erdos1052SeedBudget
