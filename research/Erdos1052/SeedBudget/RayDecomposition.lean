import SeedBudget.DyadicRay

namespace Erdos1052SeedBudget

open Finset

@[expose] def MersenneVertices (Q : Set ℕ) : Set ℕ := {p ∈ Q | ∃ k : ℕ, p+1=2^k}

@[expose] def ChargedVertices (Q : Set ℕ) : Set ℕ := {p ∈ Q | 3 ∣ p+1}

/-- All odd residual prime divisors occur only to the first power in a
successor, also after stabilizing the supports. -/
theorem recurring_simple_successors {Q E : Set ℕ} (recurs : RecurringSupports Q E) :
    ∀ p ∈ Q, ∀ q ∈ Q, ¬ q^2 ∣ p+1 := by
  intro p hp q hq sq
  obtain ⟨n,hn,_,agree⟩ := recurs (max p q) 0
  obtain ⟨pr,absent,bal⟩ := registered_support_balance hn.1 hn.2.1 hn.2.2.1
  let S := residualSupport n
  have pm : p ∈ S := ((agree p (le_max_left _ _)).1).mp hp
  have qm : q ∈ S := ((agree q (le_max_right _ _)).1).mp hq
  obtain ⟨_,coords⟩ := balance_coordinates pr (fun h => absent 3 h (by decide)) bal
  have val := coords q (fun e => absent q qm (by rw [e]; decide)) (fun e => absent q qm (by rw [e]; decide))
  change q ∈ residualSupport n at qm
  simp only [qm,if_true] at val
  have count : 2 ≤ (p+1).factorization q := ((pr q qm).pow_dvd_iff_le_factorization (Nat.succ_ne_zero p)).mp sq
  have le := single_le_sum (f := fun r : ℕ => (r+1).factorization q) (fun _ _ => Nat.zero_le _) pm
  have capped : (∑ r ∈ residualSupport n, (r+1).factorization q) ≤ 1 := by omega
  have bad : 2 ≤ 1 := (count.trans le).trans capped
  omega

theorem InfiniteResidualForest.charged_finite {Q : Set ℕ} (h : InfiniteResidualForest Q) :
    (ChargedVertices Q).Finite := by
  classical
  by_contra inf
  obtain ⟨S,sub,count⟩ := Set.Infinite.exists_subset_card_eq inf 15
  have incl : S ⊆ supportWindow Q (S.sup id) := fun q hq =>
    mem_supportWindow.mpr ⟨le_sup (f := id) hq,(sub hq).1⟩
  have bad : S.card ≤ 14 := calc
    _ = ∑ _q ∈ S, 1 := by simp
    _ ≤ ∑ q ∈ S, (q+1).factorization 3 := sum_le_sum fun q hq =>
      Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero q) (sub hq).2
    _ ≤ ∑ q ∈ supportWindow Q (S.sup id), (q+1).factorization 3 := sum_le_sum_of_subset incl
    _ ≤ _ := h.ternary _
  omega

private def hasChild (Q : Set ℕ) (p : ℕ) : Prop := ∃ q ∈ Q, q ∣ p+1

private noncomputable def childOf (Q : Set ℕ) (p : ℕ) : ℕ := by
  classical
  exact if h : hasChild Q p then h.choose else 0

private theorem child_spec {Q p} (h : hasChild Q p) : childOf Q p ∈ Q ∧ childOf Q p ∣ p+1 := by
  classical
  simpa [childOf,h] using h.choose_spec

private def terminalSet (Q : Set ℕ) : Set ℕ := {p ∈ Q | ¬hasChild Q p}

private def missedSet (Q : Set ℕ) : Set ℕ :=
  {q ∈ Q | ¬ ∃ p ∈ Q, hasChild Q p ∧ childOf Q p=q}

private theorem child_lt {Q : Set ℕ} (h : InfiniteResidualForest Q) {p q : ℕ}
    (pm : p ∈ Q) (qm : q ∈ Q) (dv : q ∣ p+1) : q < p := by
  have hp := h.prime p pm
  have hq := h.prime q qm
  have size := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_mul_le hq
    (fun e => h.excluded q qm (by rw [e]; decide)) hp (fun e => h.excluded p pm (by rw [e]; decide)) dv
  have := hq.two_le
  omega

private theorem finite_terminals {Q : Set ℕ} (h : InfiniteResidualForest Q) (hm : (MersenneVertices Q).Finite) :
    (terminalSet Q).Finite := by
  apply (hm.union h.charged_finite).subset
  rintro p ⟨pm,none⟩
  by_cases three : 3 ∣ p+1
  · exact Or.inr ⟨pm,three⟩
  · apply Or.inl
    refine ⟨pm,OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_pow_of_no_odd_prime ?_⟩
    intro q qp n2 dv
    have n3 : q ≠ 3 := fun e => three (e ▸ dv)
    exact none ⟨q,h.closed p pm q qp n2 n3 dv,dv⟩

/-- Points not used by a choice of one child per nonterminal inject in count
into the true leaves, even for an infinite forest. Apply the finite counting
argument in a window containing an arbitrary finite sample of missed points. -/
private theorem finite_missed {Q : Set ℕ} (h : InfiniteResidualForest Q) (term : (terminalSet Q).Finite) :
    (missedSet Q).Finite := by
  classical
  by_contra inf
  obtain ⟨F,sub,count⟩ := Set.Infinite.exists_subset_card_eq inf (term.toFinset.card+1)
  let S := supportWindow Q (F.sup id)
  let I := S.filter (hasChild Q)
  let J := S.filter (fun p => ¬ hasChild Q p)
  let C := I.image (childOf Q)
  have full (p : ℕ) (hp : p ∈ I) : p ∈ Q := (mem_supportWindow.mp (mem_filter.mp hp).1).2
  have used (p : ℕ) (hp : p ∈ I) := child_spec (mem_filter.mp hp).2
  have incl : C ⊆ S := by
    intro q hq
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
    have lt := child_lt h (full p hp) (used p hp).1 (used p hp).2
    exact mem_supportWindow.mpr ⟨lt.le.trans (mem_supportWindow.mp (mem_filter.mp hp).1).1,(used p hp).1⟩
  have eq : C.card = I.card := card_image_of_injOn (by
    intro p hp r hr same
    exact h.unique _ (used p hp).1 p (full p hp) r (full r hr) (used p hp).2 (same ▸ (used r hr).2))
  have rem : F ⊆ S \ C := by
    intro q hq
    have all := sub hq
    refine mem_sdiff.mpr ⟨mem_supportWindow.mpr ⟨le_sup (f := id) hq,all.1⟩,?_⟩
    rintro hc
    obtain ⟨p,hp,eqp⟩ := mem_image.mp hc
    exact all.2 ⟨p,full p hp,(mem_filter.mp hp).2,eqp⟩
  have total : I.card+J.card=S.card := card_filter_add_card_filter_not _
  have limit : J.card ≤ term.toFinset.card := card_le_card (fun p hp =>
    term.mem_toFinset.mpr ⟨(mem_supportWindow.mp (mem_filter.mp hp).1).2,(mem_filter.mp hp).2⟩)
  have sizes := card_le_card rem
  rw [card_sdiff_of_subset incl,eq] at sizes
  omega

@[expose] def ParentlessPrimes (Q : Set ℕ) : Set ℕ := {q ∈ Q | ∀ p ∈ Q, ¬q ∣ p+1}

theorem finite_parentless_primes {Q : Set ℕ} (forest : InfiniteResidualForest Q)
    (hm : (MersenneVertices Q).Finite) : (ParentlessPrimes Q).Finite := by
  apply (finite_missed forest (finite_terminals forest hm)).subset
  rintro q ⟨qm,none⟩
  refine ⟨qm,?_⟩
  rintro ⟨p,pm,hc,eq⟩
  exact none p pm (eq ▸ (child_spec hc).2)

private def hasParent (Q : Set ℕ) (q : ℕ) : Prop := ∃ p ∈ Q, q ∣ p+1

private noncomputable def parentOf (Q : Set ℕ) (q : ℕ) : ℕ := by
  classical
  exact if h : hasParent Q q then h.choose else 0

private theorem parent_spec {Q q} (h : hasParent Q q) : parentOf Q q ∈ Q ∧ q ∣ parentOf Q q+1 := by
  classical
  simpa [parentOf,h] using h.choose_spec

/-- With finitely many Mersenne leaves, every sufficiently large vertex
has a parent, whose successor consists of that vertex times a power of two. -/
theorem eventually_dyadic_parents {Q : Set ℕ} (forest : InfiniteResidualForest Q)
    (hm : (MersenneVertices Q).Finite) (simple : ∀ p ∈ Q, ∀ q ∈ Q, ¬ q^2 ∣ p+1) :
    ∃ K : ℕ, ∃ f b : ℕ → ℕ, ∀ q ∈ Q, K < q → f q ∈ Q ∧ q < f q ∧ f q+1=2^(b q)*q := by
  classical
  have missing := finite_missed forest (finite_terminals forest hm)
  let bad := missedSet Q ∪ parentOf Q '' missedSet Q ∪ ChargedVertices Q
  have finite : bad.Finite := (missing.union (missing.image _)).union forest.charged_finite
  let K := finite.toFinset.sup id
  have small {p} (hp : p ∈ bad) : p ≤ K := le_sup (f := id) (finite.mem_toFinset.mpr hp)
  refine ⟨K,parentOf Q,fun q => (parentOf Q q+1).factorization 2,?_⟩
  intro q qm big
  have selected : ∃ p ∈ Q, hasChild Q p ∧ childOf Q p=q := by
    by_contra no
    exact (not_le_of_gt big) (small (Or.inl (Or.inl ⟨qm,no⟩)))
  obtain ⟨p,pm,hc,eq⟩ := selected
  have dv : q ∣ p+1 := eq ▸ (child_spec hc).2
  have up := parent_spec (show hasParent Q q from ⟨p,pm,dv⟩)
  have peq := forest.unique q qm _ up.1 p pm up.2 dv
  dsimp only
  rw [peq]
  have lt := child_lt forest pm qm dv
  have notbad : p ∉ bad := fun mem => (not_le_of_gt (big.trans lt)) (small mem)
  have no3 : ¬ 3 ∣ p+1 := fun h3 => notbad (Or.inr ⟨pm,h3⟩)
  have only (r : ℕ) (rp : r.Prime) (nr : r ≠ 2) (div : r ∣ p+1) : r=q := by
    have rm := forest.closed p pm r rp nr (fun e => no3 (e ▸ div)) div
    have hit : r ∉ missedSet Q := by
      intro miss
      have use := parent_spec (show hasParent Q r from ⟨p,pm,div⟩)
      have who := forest.unique r rm _ use.1 p pm use.2 div
      exact notbad (Or.inl (Or.inr ⟨r,miss,who⟩))
    have selectedR : ∃ t ∈ Q, hasChild Q t ∧ childOf Q t=r := by
      by_contra no
      exact hit ⟨rm,no⟩
    obtain ⟨t,tm,ht,et⟩ := selectedR
    have same := forest.unique r rm t tm p pm (et ▸ (child_spec ht).2) div
    subst t
    exact et.symm.trans eq
  have qp := forest.prime q qm
  have n2 : q ≠ 2 := fun e => forest.excluded q qm (by rw [e]; decide)
  have pos : 0 < (p+1).factorization q := qp.factorization_pos_of_dvd (Nat.succ_ne_zero p) dv
  have low : ¬ 2 ≤ (p+1).factorization q := fun e =>
    simple p pm q qm ((qp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero p)).mpr e)
  have one : (p+1).factorization q=1 := by omega
  have p2 : p ≠ 2 := fun e => forest.excluded p pm (by rw [e]; decide)
  have two := even_iff_two_dvd.mp ((forest.prime p pm).odd_of_ne_two p2).add_one
  have factors : (p+1).primeFactors = {2,q} := by
    ext r
    simp only [mem_insert,mem_singleton]
    constructor
    · intro h
      obtain ⟨rp,div,_⟩ := Nat.mem_primeFactors.mp h
      exact or_iff_not_imp_left.mpr (fun nr => only r rp nr div)
    · rintro (rfl|rfl)
      · exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two,two,by omega⟩
      · exact Nat.mem_primeFactors.mpr ⟨qp,dv,by omega⟩
  have val := Nat.prod_primeFactors_pow_factorization (Nat.succ_ne_zero p)
  rw [factors,prod_pair n2.symm,one,pow_one] at val
  exact ⟨pm,lt,val⟩

/-- Every vertex is a prime in Q; each increasing step uses a single odd
factor in the successor, with no restriction on the size of the shift. -/
@[expose] def DyadicPrimeRay (Q : Set ℕ) (p : ℕ → ℕ) : Prop :=
  StrictMono p ∧ (∀ i, p i ∈ Q) ∧ (∀ i, p i % 3 = 1) ∧
    ∀ i, ∃ b : ℕ, Odd b ∧ p (i+1)+1=2^b*p i

/-- A finite core and a finite family of pairwise disjoint infinite prime
rays. All vertices of the core precede every ray. -/
structure FiniteRayPartition (Q : Set ℕ) where
  core : Finset ℕ
  starts : Finset ℕ
  ray : ℕ → ℕ → ℕ
  valid : ∀ r ∈ starts, DyadicPrimeRay Q (ray r)
  low : ∀ q ∈ core, ∀ r ∈ starts, q < ray r 0
  disjoint : ∀ r ∈ starts, ∀ s ∈ starts, r ≠ s → Disjoint (Set.range (ray r)) (Set.range (ray s))
  cover : ∀ q, q ∈ Q ↔ q ∈ core ∨ ∃ r ∈ starts, q ∈ Set.range (ray r)
  many : 2 ≤ starts.card

private theorem odd_shift {q p b : ℕ} (qr : q%3=1) (pr : p%3=1) (edge : p+1=2^b*q) : Odd b := by
  rcases Nat.even_or_odd b with even|odd
  · have cq := ZMod.natCast_mod q 3
    have cp := ZMod.natCast_mod p 3
    rw [qr] at cq
    rw [pr] at cp
    have eq := congrArg (fun z : ℕ => (z:ZMod 3)) edge
    push_cast at eq
    have shift : (2:ZMod 3)^b=1 := by rw [show (2:ZMod 3)=-1 by decide]; exact even.neg_one_pow
    rw [←cp,←cq,shift] at eq
    norm_num at eq
    exact False.elim ((by decide : ¬ (2:ZMod 3)=1) eq)
  · exact odd

private noncomputable def partition_from_parents {Q : Set ℕ} (forest : InfiniteResidualForest Q)
    (term : (terminalSet Q).Finite) {K : ℕ} {f b : ℕ → ℕ}
    (residue : ∀ q ∈ Q, K < q → q%3=1)
    (up : ∀ q ∈ Q, K < q → f q ∈ Q ∧ q < f q ∧ f q+1=2^(b q)*q) : FiniteRayPartition Q := by
  classical
  let high := fun q => q ∈ Q ∧ K < q
  have inject {q r : ℕ} (hq : high q) (hr : high r) (eq : f q=f r) : q=r := by
    have l := (up q hq.1 hq.2).2.2
    have t := (up r hr.1 hr.2).2.2
    have dv : q ∣ 2^(b r)*r := by rw [←t,←eq,l]; exact dvd_mul_left _ _
    have qp := forest.prime q hq.1
    rcases qp.dvd_mul.mp dv with d|d
    · have bad := (Nat.prime_dvd_prime_iff_eq qp Nat.prime_two).mp (qp.dvd_of_dvd_pow d)
      exact False.elim (forest.excluded q hq.1 (by rw [bad]; decide))
    · exact (Nat.prime_dvd_prime_iff_eq qp (forest.prime r hr.1)).mp d
  let ray := fun q i => f^[i] q
  have step (q i : ℕ) : ray q (i+1)=f (ray q i) := Function.iterate_succ_apply' _ _ _
  have inside {q : ℕ} (hq : high q) (i : ℕ) : high (ray q i) := by
    induction i with
    | zero => exact hq
    | succ i ih =>
      rw [step]
      have mem := up _ ih.1 ih.2
      exact ⟨mem.1,ih.2.trans mem.2.1⟩
  have asc {q : ℕ} (hq : high q) : StrictMono (ray q) := strictMono_nat_of_lt_succ (by
    intro i
    rw [step]
    exact (up _ (inside hq i).1 (inside hq i).2).2.1)
  have valid {q : ℕ} (hq : high q) : DyadicPrimeRay Q (ray q) := by
    have res (i : ℕ) := residue _ (inside hq i).1 (inside hq i).2
    refine ⟨asc hq,fun i => (inside hq i).1,res,?_⟩
    intro i
    have eq : ray q (i+1)+1=2^(b (ray q i))*ray q i := (step q i) ▸
      (up _ (inside hq i).1 (inside hq i).2).2.2
    exact ⟨_,odd_shift (res i) (res (i+1)) eq,eq⟩
  let bases := {q | high q ∧ ¬∃ r, high r ∧ f r=q}
  have finite : bases.Finite := by
    apply (term.union ((range (K+1)).finite_toSet.image (parentOf Q))).subset
    rintro q ⟨hq,base⟩
    by_cases empty : ¬hasChild Q q
    · exact Or.inl ⟨hq.1,empty⟩
    · obtain ⟨r,rm,dv⟩ := not_not.mp empty
      have small : r ≤ K := by
        by_contra! big
        have u := up r rm big
        have d : r ∣ f r+1 := u.2.2 ▸ dvd_mul_left _ _
        exact base ⟨r,⟨rm,big⟩,forest.unique r rm _ u.1 q hq.1 d dv⟩
      have u := parent_spec (show hasParent Q r from ⟨q,hq.1,dv⟩)
      exact Or.inr ⟨r,mem_range.mpr (by omega),forest.unique r rm _ u.1 q hq.1 u.2 dv⟩
  let F := supportWindow Q K
  let R := finite.toFinset
  have roots {r : ℕ} (hr : r ∈ R) : r ∈ bases := finite.mem_toFinset.mp hr
  have coverHigh (q : ℕ) (hq : high q) : ∃ r ∈ R, q ∈ Set.range (ray r) := by
    induction q using Nat.strong_induction_on with
    | h q ih =>
      by_cases root : q ∈ bases
      · exact ⟨q,finite.mem_toFinset.mpr root,0,rfl⟩
      · obtain ⟨p,hp,eq⟩ : ∃ p, high p ∧ f p=q := by
          by_contra none
          exact root ⟨hq,none⟩
        have lt := (up p hp.1 hp.2).2.1
        obtain ⟨r,hr,k,v⟩ := ih p (eq ▸ lt) hp
        exact ⟨r,hr,k+1,by rw [step,v,eq]⟩
  have cover (q : ℕ) : q ∈ Q ↔ q ∈ F ∨ ∃ r ∈ R, q ∈ Set.range (ray r) := by
    constructor
    · intro qm
      by_cases k : K < q
      · exact Or.inr (coverHigh q ⟨qm,k⟩)
      · exact Or.inl (mem_supportWindow.mpr ⟨by omega,qm⟩)
    · rintro (hf|⟨r,hr,k,rfl⟩)
      · exact (mem_supportWindow.mp hf).2
      · exact (inside (roots hr).1 k).1
  have low (q : ℕ) (hq : q ∈ F) (r : ℕ) (hr : r ∈ R) : q < ray r 0 :=
    (mem_supportWindow.mp hq).1.trans_lt (roots hr).1.2
  have start_unique {r s : ℕ} (hr : r ∈ bases) (hs : s ∈ bases)
      (j k : ℕ) (meet : ray r j=ray s k) : r=s := by
    induction j generalizing k with
    | zero =>
      cases k with
      | zero => exact meet
      | succ k => exact False.elim (hr.2 ⟨_,inside hs.1 k,((step s k).symm.trans meet.symm)⟩)
    | succ j ih =>
      cases k with
      | zero => exact False.elim (hs.2 ⟨_,inside hr.1 j,((step r j).symm.trans meet)⟩)
      | succ k =>
        rw [step,step] at meet
        exact ih k (inject (inside hr.1 j) (inside hs.1 k) meet)
  have many : 2 ≤ R.card := by
    by_contra! small
    obtain ⟨q,qm,big⟩ := forest.infinite.exists_gt K
    obtain ⟨r,hr,_⟩ := coverHigh q ⟨qm,big⟩
    have pos := card_pos.mpr ⟨r,hr⟩
    obtain ⟨s,eqR⟩ := card_eq_one.mp (show R.card=1 by omega)
    have rs : r=s := mem_singleton.mp (eqR ▸ hr)
    subst s
    have eq : Q=(F:Set ℕ) ∪ Set.range (ray r) := by
      ext q
      simpa only [eqR,mem_singleton,exists_eq_left,Set.mem_union,Finset.mem_coe] using cover q
    exact infinite_forest_not_one_ray forest F (ray r) (fun k => b (ray r k)) (asc (roots hr).1) eq
      (fun q h => low q h r hr) (fun i => (step r i) ▸ (up _ (inside (roots hr).1 i).1
        (inside (roots hr).1 i).2).2.2)
  refine ⟨F,R,ray,fun r hr => valid (roots hr).1,low,?_,cover,many⟩
  intro r hr s hs ne
  apply Set.disjoint_left.mpr
  rintro _ ⟨j,rfl⟩ ⟨k,meet⟩
  exact ne (start_unique (roots hr) (roots hs) j k meet.symm)

/-- If the Mersenne vertices are finite, the same infinite forest admits
a finite partition into a core and at least two infinite dyadic rays. -/
theorem finite_ray_partition {Q E : Set ℕ} (many : E.Infinite) (recur : RecurringSupports Q E)
    (hm : (MersenneVertices Q).Finite) : Nonempty (FiniteRayPartition Q) := by
  have forest := recurring_infinite_forest many recur
  obtain ⟨K,f,b,up⟩ := eventually_dyadic_parents forest hm (recurring_simple_successors recur)
  classical
  let C := forest.charged_finite.toFinset
  let T := max K (C.sup id)
  have res (q : ℕ) (qm : q ∈ Q) (big : T < q) : q%3=1 := by
    have no : ¬ 3 ∣ q+1 := by
      intro dv
      have mem : q ∈ C := forest.charged_finite.mem_toFinset.mpr ⟨qm,dv⟩
      exact (not_le_of_gt big) ((le_sup (f := id) mem).trans (le_max_right _ _))
    have n3 : q ≠ 3 := fun e => forest.excluded q qm (by rw [e]; decide)
    have mod : q%3 ≠ 0 := fun eq => n3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (forest.prime q qm)).mp
      (Nat.dvd_of_mod_eq_zero eq)).symm
    omega
  exact ⟨partition_from_parents forest (finite_terminals forest hm) res
    (fun q qm big => up q qm ((le_max_left _ _).trans_lt big))⟩

/-- A failure of the exact H3 requires either infinitely many Mersenne
primes in the same limiting forest, or two disjoint infinite dyadic rays in
that forest. The finite configurations all recur for unbounded exponents. -/
theorem exact_failure_mersenne_or_two_rays
    (fail : ¬ OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3) :
    ∃ Q E : Set ℕ, E.Infinite ∧ RecurringSupports Q E ∧ InfiniteResidualForest Q ∧
      ((MersenneVertices Q).Infinite ∨
       ∃ p r : ℕ → ℕ, DyadicPrimeRay Q p ∧ DyadicPrimeRay Q r ∧ Disjoint (Set.range p) (Set.range r)) := by
  classical
  obtain ⟨Q,E,inf,recur⟩ := exact_failure_iff_recurring_supports.mp fail
  have forest := recurring_infinite_forest inf recur
  refine ⟨Q,E,inf,recur,forest,?_⟩
  by_cases limited : (MersenneVertices Q).Finite
  · obtain ⟨P⟩ := finite_ray_partition inf recur limited
    obtain ⟨r,hr,s,hs,ne⟩ := one_lt_card.mp P.many
    exact Or.inr ⟨P.ray r,P.ray s,P.valid r hr,P.valid s hs,P.disjoint r hr s hs ne⟩
  · exact Or.inl limited

/-- The product truncated at the same index on each ray. -/
@[expose] def jointRayProduct {Q : Set ℕ} (P : FiniteRayPartition Q) (i : ℕ) : ℚ :=
  ∏ r ∈ P.starts, ∏ j ∈ range (i+1), ForestSix.abundance (P.ray r j)

/-- The rays in the finite decomposition have a rational *joint* supremum.
All finite-core factors have been removed. -/
theorem joint_ray_rational_sup {Q : Set ℕ} (forest : InfiniteResidualForest Q) (P : FiniteRayPartition Q) :
    let W := ∏ q ∈ P.core, ForestSix.abundance q
    let B := (3^14:ℚ)/2^22/W
    0 < B ∧ (∀ i, jointRayProduct P i < B) ∧ (∀ c : ℚ, c < B → ∃ i, c < jointRayProduct P i) := by
  classical
  let W := ∏ q ∈ P.core, ForestSix.abundance q
  let B : ℚ := 3^14/2^22
  let V := fun i r => (range (i+1)).image (P.ray r)
  let S := fun i => P.core ∪ P.starts.biUnion (V i)
  have inQ {i q} (hq : q ∈ S i) : q ∈ Q := by
    apply (P.cover q).mpr
    rcases mem_union.mp hq with hc|h
    · exact Or.inl hc
    · obtain ⟨r,hr,m⟩ := mem_biUnion.mp h
      obtain ⟨j,_,eq⟩ := mem_image.mp m
      exact Or.inr ⟨r,hr,j,eq⟩
  have upper (i : ℕ) : S i ⊆ supportWindow Q ((S i).sup id) :=
    fun q h => mem_supportWindow.mpr ⟨le_sup (f := id) h,inQ h⟩
  have lower (T : ℕ) : supportWindow Q T ⊆ S T := by
    intro q h
    obtain ⟨size,mem⟩ := mem_supportWindow.mp h
    rcases (P.cover q).mp mem with hc|⟨r,hr,j,rfl⟩
    · exact mem_union_left _ hc
    · have asc := (P.valid r hr).1
      have index (k : ℕ) : k ≤ P.ray r k := by
        induction k with
        | zero => exact Nat.zero_le _
        | succ k ih => exact (Nat.succ_le_succ ih).trans (asc (Nat.lt_succ_self k))
      exact mem_union_right _ (mem_biUnion.mpr ⟨r,hr,mem_image.mpr
        ⟨j,mem_range.mpr (Nat.lt_succ_of_le ((index j).trans size)),rfl⟩⟩)
  have split (i : ℕ) : (∏ q ∈ S i, ForestSix.abundance q) = W*jointRayProduct P i := by
    have d : Disjoint P.core (P.starts.biUnion (V i)) := disjoint_left.mpr (by
      intro q hc h
      obtain ⟨r,hr,hq⟩ := mem_biUnion.mp h
      obtain ⟨j,_,eq⟩ := mem_image.mp hq
      have le := (P.valid r hr).1.monotone (Nat.zero_le j)
      rw [eq] at le
      exact (not_lt_of_ge le) (P.low q hc r hr))
    have pairs : Set.PairwiseDisjoint (↑P.starts) (V i) := by
      intro r hr s hs ne
      apply disjoint_left.mpr
      intro q h1 h2
      obtain ⟨j,_,a⟩ := mem_image.mp h1
      obtain ⟨k,_,b⟩ := mem_image.mp h2
      exact Set.disjoint_left.mp (P.disjoint r hr s hs ne) ⟨j,a⟩ ⟨k,b⟩
    unfold S
    rw [prod_union d,prod_biUnion pairs]
    congr 1
    apply prod_congr rfl
    intro r hr
    rw [show V i r=(range (i+1)).image (P.ray r) from rfl,
      prod_image (fun j _ k _ e => (P.valid r hr).1.injective e)]
  have one (q : ℕ) (hq : q ∈ Q) : 1 ≤ ForestSix.abundance q := by
    rw [ForestSix.abundance_eq,le_div_iff₀ (by exact_mod_cast (forest.prime q hq).pos)]
    linarith
  have mono {X Y : Finset ℕ} (sub : X ⊆ Y) (ys : ∀ q ∈ Y, q ∈ Q) :
      (∏ q ∈ X, ForestSix.abundance q) ≤ ∏ q ∈ Y, ForestSix.abundance q :=
    prod_le_prod_of_subset_of_one_le sub (fun q h => zero_le_one.trans (one q (ys q (sub h))))
      (fun q h _ => one q (ys q h))
  have wp : 0 < W := prod_pos fun q h => ForestSix.abundance_pos
    (forest.prime q ((P.cover q).mpr (Or.inl h))).two_le
  change 0 < B/W ∧ (∀ i, jointRayProduct P i < B/W) ∧ _
  refine ⟨div_pos (by dsimp [B]; norm_num) wp,?_,?_⟩
  · intro i
    have h := (mono (upper i) (fun q h => (mem_supportWindow.mp h).2)).trans_lt (forest.below _)
    rw [split,mul_comm] at h
    exact (lt_div_iff₀ wp).mpr h
  · intro c hc
    obtain ⟨T,ht⟩ := forest.approach (c*W) ((lt_div_iff₀ wp).mp hc)
    have h := ht.trans_le (mono (lower T) fun _ h => inQ h)
    rw [split,mul_comm W] at h
    exact ⟨T,lt_of_mul_lt_mul_right h wp.le⟩

end Erdos1052SeedBudget
