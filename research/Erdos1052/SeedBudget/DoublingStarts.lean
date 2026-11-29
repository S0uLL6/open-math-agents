import SeedBudget.SevenModTwentyFour

namespace Erdos1052SeedBudget

open Finset

/-- Starting vertices of the maximal runs p ↦ 2p−1 in the residual support. -/
@[expose] noncomputable def doublingStarts (n : ℕ) : Finset ℕ := by
  classical
  let Q := residualSupport n
  exact Q.filter fun p => ¬∃ r ∈ Q, p+1=2*r

private theorem branching_count (Q R : Finset ℕ) (child : ℕ → Finset ℕ)
    (rsub : R ⊆ Q) (free : ∀ q ∈ R, ∀ p ∈ Q, q ∉ child p)
    (incl : ∀ p ∈ Q, child p ⊆ Q) (uniq : ∀ q, ∀ p ∈ Q, ∀ r ∈ Q, q ∈ child p → q ∈ child r → p=r) :
    (Q.filter (fun p => 2 ≤ (child p).card)).card + R.card ≤ (Q.filter (fun p => (child p).card=0)).card := by
  classical
  have dis : Set.PairwiseDisjoint (↑Q) child := by
    intro p hp r hr ne
    exact disjoint_left.mpr fun q qp qr => ne (uniq q p hp r hr qp qr)
  have sub : Q.biUnion child ⊆ Q \ R := fun q h => by
    obtain ⟨p,hp,hq⟩ := mem_biUnion.mp h
    exact mem_sdiff.mpr ⟨incl p hp hq,fun hit => free q hit p hp hq⟩
  have sizes := card_sdiff_add_card_eq_card rsub
  have all := card_le_card sub
  rw [card_biUnion dis] at all
  have le : (∑ p ∈ Q, ((if 2≤(child p).card then 1 else 0)+1)) ≤
      ∑ p ∈ Q, ((child p).card+(if (child p).card=0 then 1 else 0)) :=
    sum_le_sum fun p _ => by split <;> split <;> omega
  simp only [sum_add_distrib,←card_filter,sum_const,nsmul_eq_mul,mul_one,Nat.cast_id] at le
  omega

/-- Before all three registered sieves, the residual support splits into
at most 2M+42 runs p ↦ 2p−1, where M counts only simple seven divisors. -/
theorem starts_plus_roots (T : ℕ) (R : Finset ℕ) {n : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (repeatOdd : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (exponent : n.factorization 3=19)
    (rsub : R ⊆ (residualSupport n).filter (· ≤ T))
    (free : ∀ q ∈ R, ∀ p ∈ residualSupport n, ¬q ∣ p+1) :
    ((doublingStarts n).filter (· ≤ T)).card + R.card ≤ 2*((simpleSevenFactors n).filter (· ≤ T)).card+42 := by
  classical
  let F := residualSupport n
  let Q := F.filter (· ≤ T)
  let C := Q.filter fun p => 3 ∣ p+1
  let ch := fun p : ℕ => Q.filter fun r => r ∣ p+1
  let L := Q.filter fun p => (ch p).card=0
  let X := Q.filter fun p => 2 ≤ (ch p).card
  let H := Q.filter fun p => ∃ r ∈ C, r ∣ p+1
  let S := (simpleSevenFactors n).filter (· ≤ T)
  obtain ⟨fullPr,absent,bal⟩ := registered_support_balance perfect repeatOdd exponent
  have full : Q ⊆ F := filter_subset _ _
  have pr (p : ℕ) (pm : p ∈ Q) := fullPr p (full pm)
  have inS (p : ℕ) (pm : p ∈ Q) (good : SimpleSeven p) : p ∈ S :=
    mem_filter.mpr ⟨mem_filter.mpr ⟨residual_prime_factor (full pm),good⟩,(mem_filter.mp pm).2⟩
  have not2 (p : ℕ) (pm : p ∈ Q) : p≠2 := fun eq => absent p (full pm) (by rw [eq]; decide)
  have not3 (p : ℕ) (pm : p ∈ Q) : p≠3 := fun eq => absent p (full pm) (by rw [eq]; decide)
  have res (p : ℕ) (pm : p ∈ Q) (c : ¬3 ∣ p+1) : p%3=1 := by
    have np : ¬3∣p := fun dv => not3 p pm ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (pr p pm)).mp dv).symm
    omega
  have h3 : 3 ∉ F := fun h => absent 3 h (by decide)
  obtain ⟨budget,coords⟩ := balance_coordinates fullPr h3 bal
  obtain ⟨closedFull,uniqueFull⟩ := residual_edges fullPr h3 bal
  have closed (r : ℕ) (rp : r.Prime) (r2 : r≠2) (r3 : r≠3) (p : ℕ) (pm : p ∈ Q) (dv : r∣p+1) :
      r ∈ Q := by
    have sz := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_mul_le rp r2 (pr p pm) (not2 p pm) dv
    have lim := (mem_filter.mp pm).2
    exact mem_filter.mpr ⟨closedFull r rp r2 r3 p (full pm) dv,by omega⟩
  have uniq (r : ℕ) (rp : r.Prime) (r2 : r≠2) (r3 : r≠3) (p : ℕ) (pm : p ∈ Q)
      (v : ℕ) (vm : v ∈ Q) (dp : r∣p+1) (dv : r∣v+1) :=
    uniqueFull r rp r2 r3 p (full pm) v (full vm) dp dv
  change (2^(padicValNat 2 n)+1).factorization 3 + (∑ q ∈ F,(q+1).factorization 3) = 14 at budget
  have charge : C.card ≤ 14 := calc
    _ = ∑ _p ∈ C, 1 := by simp
    _ ≤ ∑ p ∈ C,(p+1).factorization 3 := sum_le_sum fun p h =>
      Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero p) (mem_filter.mp h).2
    _ ≤ ∑ p ∈ F,(p+1).factorization 3 := sum_le_sum_of_subset ((filter_subset _ _).trans full)
    _ ≤ 14 := by omega
  have terminal (p : ℕ) (pm : p ∈ Q) (empty : (ch p).card=0) (noc : ¬3 ∣ p+1) : p ∈ S := by
    obtain ⟨b,edge⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_pow_of_no_odd_prime (M:=p+1) (by
      intro r rp n2 dv
      have rm := closed r rp n2 (fun e => noc (e ▸ dv)) p pm dv
      have hit : r ∈ ch p := mem_filter.mpr ⟨rm,dv⟩
      rw [card_eq_zero.mp empty] at hit
      exact notMem_empty _ hit)
    have high : 3 ≤ b := by
      by_contra! h
      have := (pr p pm).two_le
      have := not3 p pm
      interval_cases b <;> norm_num at edge <;> omega
    have eight : 8 ∣ p+1 := edge ▸ (pow_dvd_pow 2 high)
    have r3 := res p pm noc
    exact inS p pm ⟨by omega,Or.inl ⟨b,edge⟩⟩
  have leaf : L.card ≤ C.card+S.card := by
    apply le_trans _ (card_union_le C S)
    apply card_le_card
    intro p h
    obtain ⟨pm,z⟩ := mem_filter.mp h
    by_cases c : 3 ∣ p+1
    · exact mem_union_left _ (mem_filter.mpr ⟨pm,c⟩)
    · exact mem_union_right _ (terminal p pm z c)
  have branch : X.card + R.card ≤ L.card := branching_count Q R ch rsub
    (fun q hq p hp hc => free q hq p (full hp) (mem_filter.mp hc).2) (fun _ _ => filter_subset _ _)
    (fun q p pm r rm a b => by
      obtain ⟨qm,dp⟩ := mem_filter.mp a
      exact uniq q (pr q qm) (not2 q qm) (not3 q qm) p pm r rm dp (mem_filter.mp b).2)
  have hh : H.card ≤ C.card := by
    have sel (p : ℕ) (h : p ∈ H) := (mem_filter.mp h).2
    let f := fun p => if h : p ∈ H then (sel p h).choose else 0
    have spec (p : ℕ) (hp : p ∈ H) : f p ∈ C ∧ f p ∣ p+1 := by
      simpa only [f,dif_pos hp] using (sel p hp).choose_spec
    apply card_le_card_of_injOn f (fun p hp => (spec p hp).1)
    intro p hp r hr eq
    have qm := (mem_filter.mp (spec p hp).1).1
    exact uniq _ (pr _ qm) (not2 _ qm) (not3 _ qm) _ (mem_filter.mp hp).1 _ (mem_filter.mp hr).1
      (spec p hp).2 (eq ▸ (spec r hr).2)
  have all : (doublingStarts n).filter (· ≤ T) ⊆ (C ∪ H) ∪ (X ∪ S) := by
    intro p h
    obtain ⟨base,lo⟩ := mem_filter.mp h
    obtain ⟨fm,fail⟩ := mem_filter.mp base
    have pm : p ∈ Q := mem_filter.mpr ⟨fm,lo⟩
    by_cases c : 3 ∣ p+1
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨pm,c⟩))
    by_cases hc : p ∈ H
    · exact mem_union_left _ (mem_union_right _ hc)
    by_cases bx : 2 ≤ (ch p).card
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨pm,bx⟩))
    apply mem_union_right _ (mem_union_right _ ?_)
    by_cases emp : (ch p).card=0
    · exact terminal p pm emp c
    obtain ⟨r,single⟩ := card_eq_one.mp (show (ch p).card=1 by omega)
    have hit : r ∈ ch p := single ▸ mem_singleton_self r
    obtain ⟨rm,dv⟩ := mem_filter.mp hit
    have rc : ¬3 ∣ r+1 := fun rc => hc (mem_filter.mpr ⟨pm,r,mem_filter.mpr ⟨rm,rc⟩,dv⟩)
    have factors : (p+1).primeFactors={2,r} := by
      ext t
      simp only [mem_insert,mem_singleton]
      constructor
      · intro inc
        obtain ⟨tp,td,_⟩ := Nat.mem_primeFactors.mp inc
        by_cases et : t=2
        · exact Or.inl et
        · have tm := closed t tp et (fun e => c (e ▸ td)) p pm td
          have tc : t ∈ ch p := mem_filter.mpr ⟨tm,td⟩
          exact Or.inr (mem_singleton.mp (single ▸ tc))
      · rintro (et|et)
        all_goals subst t
        · exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two,
            even_iff_two_dvd.mp ((pr p pm).odd_of_ne_two (not2 p pm)).add_one,Nat.succ_ne_zero _⟩
        · exact Nat.mem_primeFactors.mpr ⟨pr r rm,dv,Nat.succ_ne_zero _⟩
    have val := coords r (not2 r rm) (not3 r rm)
    rw [if_pos (full rm)] at val
    have term := single_le_sum (f := fun t : ℕ => (t+1).factorization r) (fun _ _ => Nat.zero_le _) (full pm)
    have pos := (pr r rm).factorization_pos_of_dvd (Nat.succ_ne_zero p) dv
    change (2^(padicValNat 2 n)+1).factorization r + (∑ t ∈ F,(t+1).factorization r)=1 at val
    have cap : (∑ t ∈ F,(t+1).factorization r) ≤ 1 := (Nat.le_add_left _ _).trans val.le
    change (p+1).factorization r ≤ ∑ t ∈ F,(t+1).factorization r at term
    have one : (p+1).factorization r=1 := le_antisymm (term.trans cap) pos
    have edge := Nat.prod_primeFactors_pow_factorization (Nat.succ_ne_zero p)
    rw [factors,prod_pair (not2 r rm).symm,one,pow_one] at edge
    let b := (p+1).factorization 2
    change p+1=2^b*r at edge
    have rp := res r rm rc
    have pp := res p pm c
    have high : 3 ≤ b := by
      by_contra! low
      interval_cases b
      · simp only [pow_zero,one_mul] at edge
        omega
      · exact fail ⟨r,full rm,by simpa only [pow_one] using edge⟩
      · norm_num at edge
        omega
    have e8 : 8 ∣ p+1 := edge ▸ dvd_mul_of_dvd_left (pow_dvd_pow 2 high) _
    exact inS p pm ⟨by omega,Or.inr ⟨b,r,pr r rm,rp,edge⟩⟩
  have upper := (card_le_card all).trans (card_union_le (C∪H) (X∪S))
  have l := card_union_le C H
  have r := card_union_le X S
  change ((doublingStarts n).filter (· ≤ T)).card + R.card ≤ 2*S.card+42
  omega

theorem doubling_starts_prefix_bound (T : ℕ) {n : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (repeatOdd : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (exponent : n.factorization 3=19) :
    ((doublingStarts n).filter (· ≤ T)).card ≤ 2*((simpleSevenFactors n).filter (· ≤ T)).card+42 := by
  simpa using starts_plus_roots T ∅ perfect repeatOdd exponent (empty_subset _) (by simp)

theorem doubling_starts_bound {n : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (repeatOdd : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (exponent : n.factorization 3=19) :
    (doublingStarts n).card ≤ 2*(simpleSevenFactors n).card+42 := by
  classical
  let B := doublingStarts n
  have eq : B.filter (· ≤ B.sup id) = B := filter_eq_self.mpr (fun _ h => le_sup (f := id) h)
  have lim := doubling_starts_prefix_bound (B.sup id) perfect repeatOdd exponent
  change (B.filter (· ≤ B.sup id)).card ≤ _ at lim
  rw [eq] at lim
  have sub := card_le_card (filter_subset (· ≤ B.sup id) (simpleSevenFactors n))
  change B.card ≤ _
  omega

end Erdos1052SeedBudget
