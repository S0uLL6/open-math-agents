import SeedBudget.EvenCells

namespace Erdos1052SeedBudget
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Omega

@[expose] noncomputable def seedRoots (n : ℕ) := (2^(padicValNat 2 n)+1).primeFactors.erase 3

theorem seed_root_position {n q : ℕ} (hn : RegisteredNumber n) (hq : q ∈ seedRoots n) :
    q ∈ residualSupport n ∧ ∀ p ∈ residualSupport n, ¬ q ∣ p+1 := by
  obtain ⟨pr,absent,bal⟩ := registered_support_balance hn.1 hn.2.1 hn.2.2.1
  have age := card_two_budget pr (fun h => absent 2 h (by decide)) bal
  have ev : 2 ∣ 2^(padicValNat 2 n) := dvd_pow_self 2 (by omega)
  obtain ⟨n3,f⟩ := mem_erase.mp hq
  obtain ⟨qp,div,nonzero⟩ := Nat.mem_primeFactors.mp f
  have n2 : q≠2 := by rintro rfl; omega
  have val := (balance_coordinates pr (fun h => absent 3 h (by decide)) bal).2 q n2 n3
  change (2^(padicValNat 2 n)+1).factorization q + (∑ p ∈ residualSupport n,(p+1).factorization q) =
    (if q ∈ residualSupport n then 1 else 0) at val
  have pos := qp.factorization_pos_of_dvd nonzero div
  have qm : q ∈ residualSupport n := by by_contra bad; simp [bad] at val; omega
  rw [if_pos qm] at val
  refine ⟨qm,?_⟩
  intro p pm dv
  have paid := qp.factorization_pos_of_dvd (Nat.succ_ne_zero p) dv
  have lim := single_le_sum (f := fun r : ℕ => (r+1).factorization q) (fun _ _ => Nat.zero_le _) pm
  have tot : 1 ≤ ∑ r ∈ residualSupport n,(r+1).factorization q := paid.trans_le lim
  change 0 < (2^(padicValNat 2 n)+1).factorization q at pos
  omega

private theorem marked_count {n : ℕ} :
    (simpleSevenFactors n).card ≤ (interiorFactors n).card+(seedRoots n).card := by
  classical
  let D := simpleSevenFactors n \ interiorFactors n
  have select (s : ℕ) (hs : s∈D) : ∃ q∈seedRoots n, ∃ j, q-1=2^j*(s-1) := by
    obtain ⟨sm,no⟩ := mem_sdiff.mp hs
    have test : EndsAtSeed (padicValNat 2 n) s := by
      by_contra h
      exact no (mem_interiorFactors.mpr ⟨sm,h⟩)
    obtain ⟨q,j,qp,_,q3,root,_,edge⟩ := test
    exact ⟨q,mem_erase.mpr ⟨q3,Nat.mem_primeFactors.mpr ⟨qp,root,by positivity⟩⟩,j,edge⟩
  choose! q mem j edge using select
  have seven {s} (h : s∈D) : s%24=7 := (mem_filter.mp (mem_sdiff.mp h).1).2.1
  have cap : D.card ≤ (seedRoots n).card := by
    apply card_le_card_of_injOn q mem
    intro s hs t ht eq
    exact same_mark (seven hs) (seven ht) ((edge s hs).symm.trans (eq ▸ edge t ht))
  have split := card_le_card_sdiff_add_card (s:=simpleSevenFactors n) (t:=interiorFactors n)
  change _ ≤ D.card+_ at split
  omega

theorem non_mersenne_starts {n : ℕ} (hn : RegisteredNumber n) :
    (doublingStarts n \ mersenneLeaves n).card ≤ 2*(interiorFactors n).card+55 := by
  classical
  let Q := residualSupport n
  let R := seedRoots n
  let T := Q.sup id
  have full : Q.filter (· ≤ T)=Q := filter_eq_self.mpr (fun _ h => le_sup (f:=id) h)
  have sub : R ⊆ Q := fun _ h => (seed_root_position hn h).1
  have cap := starts_plus_roots T R hn.1 hn.2.1 hn.2.2.1 (full ▸ sub)
    (fun _ h => (seed_root_position hn h).2)
  have sfull : (doublingStarts n).filter (· ≤ T)=doublingStarts n :=
    filter_eq_self.mpr (fun _ h => le_sup (f:=id) (mem_filter.mp h).1)
  rw [sfull] at cap
  have sc := card_le_card (filter_subset (· ≤ T) (simpleSevenFactors n))
  have marked := marked_count (n:=n)
  have upper := seed_factor_count_from_leaves hn.1 hn.2.1 hn.2.2.1
  have rr : R.card ≤ Ω (2^(padicValNat 2 n)+1) := by
    apply (card_le_card (erase_subset _ _)).trans
    rw [cardFactors_apply,←Nat.toFinset_factors]
    exact List.toFinset_card_le _
  have leaves : mersenneLeaves n ⊆ doublingStarts n := by
    intro s h
    obtain ⟨e,t,pure⟩ := mem_mersenneLeaves.mp h
    have res := (mem_uncharged_nonseed.mp (successor_subset n e)).1
    refine mem_filter.mpr ⟨res,?_⟩
    rintro ⟨r,rm,edge⟩
    obtain ⟨pr,absent,_⟩ := registered_support_balance hn.1 hn.2.1 hn.2.2.1
    have dv : r ∣ 2^t := pure ▸ edge ▸ dvd_mul_left r 2
    have eq := (Nat.prime_dvd_prime_iff_eq (pr r rm) Nat.prime_two).mp ((pr r rm).dvd_of_dvd_pow dv)
    exact absent r rm (by rw [eq]; decide)
  have part := card_sdiff_add_card_eq_card leaves
  change _ ≤ _+R.card at marked
  omega

@[expose] def ActualMersenneRun (n q : ℕ) : Prop := ∃ s ∈ mersenneLeaves n, ∃ j : ℕ,
    q=2^j*(s-1)+1 ∧ ∀ i≤j, 2^i*(s-1)+1 ∈ residualSupport n

open Classical in
/-- Counts seed roots without a complete run from a residual Mersenne leaf. -/
theorem exceptional_seed_runs {n : ℕ} (hn : RegisteredNumber n) :
    ((seedRoots n).filter (fun q => ¬ActualMersenneRun n q)).card ≤ 2*(interiorFactors n).card+55 := by
  classical
  let E := (seedRoots n).filter (fun q => ¬ActualMersenneRun n q)
  obtain ⟨pr,_,_⟩ := registered_support_balance hn.1 hn.2.1 hn.2.2.1
  have select (q : ℕ) (hq : q∈E) : ∃ s ∈ doublingStarts n \ mersenneLeaves n, ∃ j : ℕ,
      q=2^j*(s-1)+1 ∧ ∀ i≤j, 2^i*(s-1)+1 ∈ residualSupport n := by
    obtain ⟨root,bad⟩ := mem_filter.mp hq
    obtain ⟨s,sm,j,_,eq,all⟩ := actual_run pr (seed_root_position hn root).1
    exact ⟨s,mem_sdiff.mpr ⟨sm,fun h => bad ⟨s,h,j,eq,all⟩⟩,j,eq,all⟩
  choose! s mem j eq all using select
  have avoid (p : ℕ) (hp : p∈E) (q : ℕ) (hq : q∈E) (same : s p=s q) (lt : j p<j q) : False := by
    have mid := all q hq (j p+1) lt
    have div : p ∣ (2^(j p+1)*(s q-1)+1)+1 := by
      refine ⟨2,?_⟩
      rw [←same,pow_succ]
      calc
        _ = (2^(j p)*(s p-1)+1)*2 := by ring
        _ = _ := by rw [←eq p hp]
    exact (seed_root_position hn (mem_filter.mp hp).1).2 _ mid div
  have cap : E.card ≤ (doublingStarts n \ mersenneLeaves n).card := by
    apply card_le_card_of_injOn s mem
    intro p hp q hq same
    rcases lt_trichotomy (j p) (j q) with lt|je|gt
    · exact False.elim (avoid p hp q hq same lt)
    · exact (eq p hp).trans (by simpa only [same,je] using (eq q hq).symm)
    · exact False.elim (avoid q hq p hp same.symm gt)
  exact cap.trans (non_mersenne_starts hn)

/-- Four consecutive primes on a run, all four in the actual support. -/
@[expose] def FourRun (n q : ℕ) : Prop := ∃ s ∈ mersenneLeaves n, q+7=8*s ∧
    2*s-1 ∈ residualSupport n ∧ 4*s-3 ∈ residualSupport n

open Classical in
theorem four_run_count {n v : ℕ} (hn : RegisteredNumber n) (ov : Odd v)
    (form : padicValNat 2 n=4*v) :
    2^v.primeFactors.card ≤ 3*(interiorFactors n).card+68+
      ((seedRoots n).filter (FourRun n)).card := by
  classical
  let z := 2^(padicValNat 2 n)+1
  let L := (matchedPrimes z).filter (fun q => ¬32∣q-1)
  let E := (seedRoots n).filter (fun q => ¬ActualMersenneRun n q)
  let F := (seedRoots n).filter (FourRun n)
  have sub : L ⊆ E ∪ F := by
    intro q h
    obtain ⟨mem,small⟩ := mem_filter.mp h
    obtain ⟨f,ep⟩ := mem_filter.mp mem
    obtain ⟨s,m,j,seven,sp,_,edge⟩ := ep
    have le := Nat.mul_le_mul_right (s-1) (Nat.one_le_two_pow (n:=j))
    rw [one_mul,←edge] at le
    have qp := Nat.prime_of_mem_primeFactors f
    have root : q∈seedRoots n := mem_erase.mpr ⟨by omega,f⟩
    by_cases good : ActualMersenneRun n q
    · apply mem_union_right
      obtain ⟨t,mt,i,eq,all⟩ := good
      have mark := (mersenne_leaf_mark hn mt).2.1
      have dv := Nat.dvd_of_mem_primeFactors f
      change q∣2^(padicValNat 2 n)+1 at dv
      rw [form] at dv
      have ei := four_shift_eq_three qp (by omega) dv small mark (show q-1=2^i*(t-1) by omega)
      subst i
      have m1 := all 1 (by decide)
      have m2 := all 2 (by decide)
      norm_num at eq m1 m2
      apply mem_filter.mpr
      exact ⟨root,t,mt,by omega,by rwa [show 2*t-1=2*(t-1)+1 by omega],
        by rwa [show 4*t-3=4*(t-1)+1 by omega]⟩
    · exact mem_union_left _ (mem_filter.mpr ⟨root,good⟩)
  have upper := (card_le_card sub).trans (card_union_le E F)
  have bound := bounded_shift_count (e:=2) hn ov form
  change _ ≤ (interiorFactors n).card+13+L.card at bound
  have exc := exceptional_seed_runs hn
  change E.card≤_ at exc
  change _ ≤ _+F.card
  omega

end Erdos1052SeedBudget
