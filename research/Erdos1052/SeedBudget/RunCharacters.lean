import SeedBudget.RunResidues

namespace Erdos1052SeedBudget

open Finset

/- Each table sends a primitive root g modulo its input modulus to a
chosen cube or fifth root of unity. Nonunits go to zero. The kernel
checks multiplicativity on every pair of residues. -/

private def value9 (x : ZMod 9) : ZMod 7 :=
  (([0, 1, 2, 0, 4, 4, 0, 2, 1] : List ℕ).getD x.val 0 : ℕ)

private def chi9 : ZMod 9 →* ZMod 7 where
  toFun := value9
  map_one' := by decide
  map_mul' := by decide +kernel

private def value13 (x : ZMod 13) : ZMod 7 :=
  (([0, 1, 2, 2, 4, 1, 4, 4, 1, 4, 2, 2, 1] : List ℕ).getD x.val 0 : ℕ)

private def chi13 : ZMod 13 →* ZMod 7 where
  toFun := value13
  map_one' := by decide
  map_mul' := by decide +kernel

private def value25 (x : ZMod 25) : ZMod 11 :=
  (([0, 1, 3, 9, 9, 0, 5, 1, 5, 4, 0, 3, 4, 4, 3, 0, 4, 5, 1, 5, 0, 9, 9, 3, 1] : List ℕ).getD x.val 0 : ℕ)

private def chi25 : ZMod 25 →* ZMod 11 where
  toFun := value25
  map_one' := by decide
  map_mul' := by decide +kernel

private def value11 (x : ZMod 11) : ZMod 11 :=
  (([0, 1, 4, 9, 5, 3, 3, 5, 9, 4, 1] : List ℕ).getD x.val 0 : ℕ)

private def chi11 : ZMod 11 →* ZMod 11 where
  toFun := value11
  map_one' := by decide
  map_mul' := by decide +kernel

private def value31 (x : ZMod 31) : ZMod 11 :=
  (([0, 1, 5, 9, 3, 1, 1, 3, 4, 4, 5, 3, 5, 9, 4, 9, 9, 4, 9, 5, 3, 5, 4, 4, 3, 1, 1, 3, 9, 5, 1] : List ℕ).getD x.val 0 : ℕ)

private def chi31 : ZMod 31 →* ZMod 11 where
  toFun := value31
  map_one' := by decide
  map_mul' := by decide +kernel

private def value41 (x : ZMod 41) : ZMod 11 :=
  (([0, 1, 5, 1, 3, 3, 5, 9, 4, 1, 4, 4, 3, 5, 1, 3, 9, 4, 5, 9, 9, 9, 9, 5, 4, 9, 3, 1, 5, 3, 4, 4, 1, 4, 9, 5, 3, 3, 1, 5, 1] : List ℕ).getD x.val 0 : ℕ)

private def chi41 : ZMod 41 →* ZMod 11 where
  toFun := value41
  map_one' := by decide
  map_mul' := by decide +kernel

private def reduceResidue (m n : ℕ) (d : m∣n) : ZMod n →* ZMod m :=
  (ZMod.castHom d (ZMod m)).toMonoidHom

private def tagThree : ZMod 117 →* ZMod 7 :=
  (chi9.comp (reduceResidue 9 117 (by decide))) *
    (chi13.comp (reduceResidue 13 117 (by decide)))

private def tagFive : ZMod 349525 →* (ZMod 11 × ZMod 31) :=
  let c := (chi25.comp (reduceResidue 25 349525 (by decide))) *
    (chi11.comp (reduceResidue 11 349525 (by decide))) *
    (chi31.comp (reduceResidue 31 349525 (by decide))) *
    (chi41.comp (reduceResidue 41 349525 (by decide)))
  c.prod ((powMonoidHom (α:=ZMod 31) 15).comp (reduceResidue 31 349525 (by decide)))

private theorem four_min_shift {n v s j : ℕ} (hn : RegisteredNumber n)
    (form : padicValNat 2 n=4*v) (leaf : s∈mersenneLeaves n) (run : RunToSeed n s j) : 3≤j := by
  obtain ⟨_,mark,sp,_⟩ := mersenne_leaf_mark hn leaf
  obtain ⟨qp,div,_⟩ := Nat.mem_primeFactors.mp (mem_erase.mp run.1).2
  rw [form] at div
  have nz : runTerm s j≠2 := by
    have h := (registered_support_balance hn.1 hn.2.1 hn.2.2.1).2.1 _ (run.2 j le_rfl)
    rintro eq; exact h (eq ▸ (by decide : 2∈({2,3,5,7,11,13,23,31}:Finset ℕ)))
  by_contra! small
  have no : ¬32∣runTerm s j-1 := by
    rintro ⟨k,h⟩
    interval_cases j <;> norm_num [runTerm] at h <;> omega
  have edge : runTerm s j-1=2^j*(s-1) := by simp [runTerm]
  have := four_shift_eq_three qp nz div no mark edge
  omega

/-- A finite exponent table either makes every vertex 1, or exhibits
a forbidden vertex at position at most six and certifies the shorter
possible endpoints. -/
private theorem endpoint_character {m h k ell n v s j : ℕ} {G : Type*} [Monoid G]
    (tag : ZMod m →* G) (hn : RegisteredNumber n) (form : padicValNat 2 n=4*v)
    (leaf : s∈mersenneLeaves n) (run : RunToSeed n s j) (hp : 0<h) (h4 : 4∣h)
    (kp : k.Prime) (kmin : k<128) (kh : k∣h) (ep : ell.Prime)
    (exc : ell∈({2,3,5,7,11,13,23,31}:Finset ℕ))
    (pm : (2:ZMod m)^h=1) (pe : (2:ZMod ell)^h=1)
    (tab : ∀ r : Fin h, r.val%4=1 → r.val%k≠0 →
      (2:ZMod m)^r.val=2 ∨ ∃ z : Fin 7, (2:ZMod ell)^z.val*(2^r.val-2)+1=0 ∧
        ∀ (i : Fin (z.val)), (3 : ℕ) ≤ i.val → tag ((2 : ZMod m)^i.val*(2^r.val-2)+1)=1) :
    tag (runTerm s j)=1 := by
  obtain ⟨t,tmin,tp,pure⟩ := start_prime hn leaf run
  have sp := (mersenne_leaf_mark hn leaf).2.2.1
  have cut := period_cut pm t
  let r : Fin h := ⟨t%h,Nat.mod_lt _ hp⟩
  have prior := run_one_mod_five hn leaf run 0
  rw [run_cast sp.one_le pure 0,period_cut (show (2:ZMod 5)^4=1 by decide) t] at prior
  have val : (2:ZMod 5)^(t%4)=2 := by linear_combination prior
  have tf := (by decide : ∀ b : Fin 4, (2:ZMod 5)^b.val=2 → b.val=1)
    ⟨t%4,Nat.mod_lt _ (by decide)⟩ val
  have kt : t%k≠0 := by
    intro z
    have eq := (Nat.prime_dvd_prime_iff_eq kp tp).mp (Nat.dvd_of_mod_eq_zero z)
    omega
  rcases tab r (by simpa [r,Nat.mod_mod_of_dvd _ h4] using tf)
      (by simpa [r,Nat.mod_mod_of_dvd _ kh] using kt) with eq|⟨z,stop,short⟩
  · rw [run_cast sp.one_le pure j,cut,eq,sub_self,mul_zero,zero_add,map_one]
  · have lt : j<z.val := by
      by_contra! le
      exact forbid_zero hn run le ep exc (by rw [run_cast sp.one_le pure,period_cut pe t]; exact stop)
    rw [run_cast sp.one_le pure j,cut]
    exact short ⟨j,lt⟩ (four_min_shift hn form leaf run)

theorem four_mod_three_factor_budget {n v w : ℕ} (hn : RegisteredNumber n)
    (odd : Odd v) (form : padicValNat 2 n=4*v) (L : List ℕ) (fac : v=L.prod*w)
    (bad : ∀ p∈L, p%3≠0 ∧ p%3≠1) : L.length≤2*(interiorFactors n).card+55 := by
  apply four_character_budget (k:=3) tagThree hn odd form (by decide) (by decide)
    (by decide +kernel) _ L fac bad
  intro s j leaf run
  exact endpoint_character (h:=12) (k:=3) (ell:=13) tagThree hn form leaf run
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel)

theorem four_mod_five_factor_budget {n v w : ℕ} (hn : RegisteredNumber n)
    (odd : Odd v) (form : padicValNat 2 n=4*v) (L : List ℕ) (fac : v=L.prod*w)
    (bad : ∀ p∈L, p%5≠0 ∧ p%5≠1) : L.length≤2*(interiorFactors n).card+55 := by
  apply four_character_budget (k:=5) tagFive hn odd form (by decide) (by decide)
    (by decide +kernel) _ L fac bad
  intro s j leaf run
  exact endpoint_character (h:=20) (k:=5) (ell:=11) tagFive hn form leaf run
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel)

theorem even_distinct_residue_count {n e v : ℕ} (hn : RegisteredNumber n)
    (ep : 0<e) (odd : Odd v) (form : padicValNat 2 n=2^e*v) :
    v.primeFactors.card ≤ (v.primeFactors.filter (fun p => p%15=1)).card+
      4*(interiorFactors n).card+112 := by
  classical
  let bad (k : ℕ) := v.primeFactors.filter (fun p => p%k≠0 ∧ p%k≠1)
  have div (k : ℕ) : (bad k).toList.prod∣v := by
    rw [prod_toList]
    exact (prod_dvd_prod_of_subset _ _ id (filter_subset _ _)).trans (Nat.prod_primeFactors_dvd v)
  have test (k p : ℕ) (h : p∈(bad k).toList) : p%k≠0 ∧ p%k≠1 := (mem_filter.mp (mem_toList.mp h)).2
  obtain ⟨u,hu⟩ := div 3
  obtain ⟨w,hw⟩ := div 5
  have bounds : (bad 3).card≤2*(interiorFactors n).card+55 ∧
      (bad 5).card≤2*(interiorFactors n).card+55 := by
    rcases registered_even_split hn ep odd form with low|high
    · subst e
      exact ⟨by simpa using four_mod_three_factor_budget hn odd form (bad 3).toList hu (test 3),
        by simpa using four_mod_five_factor_budget hn odd form (bad 5).toList hw (test 5)⟩
    · exact ⟨by simpa using high_mod_three_factor_budget hn high odd form (bad 3).toList hu (test 3),
        by simpa using high_exponent_factor_budget hn high odd form (bad 5).toList hw (test 5)⟩
  let R := v.primeFactors.filter (fun p => p%15=1)
  let small : Finset ℕ := {3,5}
  have sub : v.primeFactors ⊆ ((R ∪ bad 3) ∪ bad 5) ∪ small := by
    intro p h
    have pp := Nat.prime_of_mem_primeFactors h
    by_cases d3 : p%3=0
    · exact mem_union_right _ (by rw [←(Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp
        (Nat.dvd_of_mod_eq_zero d3)]; decide)
    by_cases d5 : p%5=0
    · exact mem_union_right _ (by rw [←(Nat.prime_dvd_prime_iff_eq Nat.prime_five pp).mp
        (Nat.dvd_of_mod_eq_zero d5)]; decide)
    apply mem_union_left
    by_cases m5 : p%5=1
    · apply mem_union_left
      by_cases m3 : p%3=1
      · exact mem_union_left _ (mem_filter.mpr ⟨h,by omega⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨h,d3,m3⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨h,d5,m5⟩)
  have c := (card_le_card sub).trans (card_union_le _ _)
  have c' := card_union_le (R∪bad 3) (bad 5)
  have c'' := card_union_le R (bad 3)
  have sc : small.card=2 := by decide
  change _ ≤ R.card+_+_
  omega

/-- Uniform control of only the prime divisors 1 modulo 15 of the odd
cofactor suffices in every even branch of the exact registered H3. -/
theorem exact_H3_iff_interior_and_residue_fifteen :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 ↔
    ∃ M : ℕ, ∀ n, RegisteredNumber n → (interiorFactors n).card ≤ M ∧
      ∀ e v : ℕ, 0<e → Odd v → padicValNat 2 n=2^e*v →
        (v.primeFactors.filter (fun p => p%15=1)).card≤M := by
  classical
  rw [exact_H3_iff_interior_and_distinct_even]
  constructor
  · rintro ⟨M,all⟩
    refine ⟨M,fun n hn => ⟨(all n hn).1,fun e v ep odd form => ?_⟩⟩
    exact (card_le_card (filter_subset _ _)).trans ((all n hn).2 e v ep odd form)
  · rintro ⟨M,all⟩
    refine ⟨5*M+112,?_⟩
    intro n hn
    obtain ⟨mi,cap⟩ := all n hn
    refine ⟨by omega,?_⟩
    intro e v ep odd form
    have c := cap e v ep odd form
    have bd := even_distinct_residue_count hn ep odd form
    omega

end Erdos1052SeedBudget
