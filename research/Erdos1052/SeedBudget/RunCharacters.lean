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

/-- Extract a cubic character after projection to the three cube roots of
unity. Verifying the multiplication table uses only sixteen pairs. -/
private def cubeCode {m : ℕ} (r s : ZMod m) (a b : ZMod 7) (x : ZMod m) : ZMod 7 :=
  if x=1 then 1 else if x=r then a else if x=s then b else 0

private def cubeCharacter {m : ℕ} (e : ℕ) (r s : ZMod m) (a b : ZMod 7)
    (range : ∀ x : ZMod m, x^e ∈ [0,1,r,s])
    (table : ∀ x∈[0,1,r,s], ∀ y∈[0,1,r,s],
      cubeCode r s a b (x*y)=cubeCode r s a b x*cubeCode r s a b y) :
    ZMod m →* ZMod 7 where
  toFun x := cubeCode r s a b (x^e)
  map_one' := by simp [cubeCode]
  map_mul' x y := by rw [mul_pow]; exact table _ (range x) _ (range y)

private def chi19 : ZMod 19 →* ZMod 7 :=
  cubeCharacter 6 7 11 2 4 (by decide +kernel) (by decide +kernel)

private def chi37 : ZMod 37 →* ZMod 7 :=
  cubeCharacter 12 26 10 4 2 (by decide +kernel) (by decide +kernel)

private def chi73 : ZMod 73 →* ZMod 7 :=
  cubeCharacter 24 8 64 4 2 (by decide +kernel) (by decide +kernel)

private def chi109 : ZMod 109 →* ZMod 7 :=
  cubeCharacter 36 63 45 4 2 (by decide +kernel) (by decide +kernel)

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

private def tagNine : ZMod 5593771 →* ZMod 7 :=
  (chi19.comp (reduceResidue 19 5593771 (by decide))) *
    (chi37.comp (reduceResidue 37 5593771 (by decide))) *
    (chi73.comp (reduceResidue 73 5593771 (by decide))) *
    (chi109.comp (reduceResidue 109 5593771 (by decide)))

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
private theorem endpoint_character {m h k n v s j : ℕ} {G : Type*} [Monoid G]
    (tag : ZMod m →* G) (hn : RegisteredNumber n) (form : padicValNat 2 n=4*v)
    (leaf : s∈mersenneLeaves n) (run : RunToSeed n s j) (hp : 0<h) (h4 : 4∣h)
    (kp : k.Prime) (kmin : k<128) (kh : k∣h) (tests : List ℕ)
    (primes : ∀ ell∈tests, ell.Prime ∧ ell<8191 ∧ (2:ZMod ell)^h=1)
    (pm : (2:ZMod m)^h=1)
    (tab : ∀ r : Fin h, r.val%4=1 → r.val%k≠0 →
      (2:ZMod m)^r.val=2 ∨ ∃ z : Fin 8, (∃ ell∈tests, (2:ZMod ell)^z.val*(2^r.val-2)+1=0) ∧
        ∀ (i : Fin (z.val)), (3 : ℕ) ≤ i.val → tag ((2 : ZMod m)^i.val*(2^r.val-2)+1)=1) :
    tag (runTerm s j)=1 := by
  classical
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
      obtain ⟨ell,he,zero⟩ := stop
      obtain ⟨ep,small,pe⟩ := primes ell he
      have zero' : (runTerm s z.val : ZMod ell)=0 := by
        rw [run_cast sp.one_le pure,period_cut pe t]
        exact zero
      have prime := (registered_support_balance hn.1 hn.2.1 hn.2.2.1).1 _ (run.2 z.val le)
      have eq := (Nat.prime_dvd_prime_iff_eq ep prime).mp ((ZMod.natCast_eq_zero_iff _ _).mp zero')
      have big := complete_starts_large hn (mem_filter.mpr ⟨leaf,j,run⟩)
      have grow := Nat.mul_le_mul_right (s-1) (Nat.one_le_two_pow (n:=z.val))
      simp only [one_mul] at grow
      unfold runTerm at eq
      omega
    rw [run_cast sp.one_le pure j,cut]
    exact short ⟨j,lt⟩ (four_min_shift hn form leaf run)

private theorem endpoint_tagThree {n v s j : ℕ} (hn : RegisteredNumber n)
    (form : padicValNat 2 n=4*v) (leaf : s∈mersenneLeaves n) (run : RunToSeed n s j) :
    tagThree (runTerm s j)=1 :=
  endpoint_character (h:=12) (k:=3) tagThree hn form leaf run (by decide) (by decide)
    (by decide) (by decide) (by decide) [13] (by decide +kernel) (by decide) (by decide +kernel)

private theorem endpoint_tagFive {n v s j : ℕ} (hn : RegisteredNumber n)
    (form : padicValNat 2 n=4*v) (leaf : s∈mersenneLeaves n) (run : RunToSeed n s j) :
    tagFive (runTerm s j)=1 :=
  endpoint_character (h:=20) (k:=5) tagFive hn form leaf run (by decide) (by decide)
    (by decide) (by decide) (by decide) [11] (by decide +kernel) (by decide) (by decide +kernel)

private theorem endpoint_tagNine {n v s j : ℕ} (hn : RegisteredNumber n)
    (form : padicValNat 2 n=4*v) (leaf : s∈mersenneLeaves n) (run : RunToSeed n s j) :
    tagNine (runTerm s j)=1 :=
  endpoint_character (h:=36) (k:=3) tagNine hn form leaf run (by decide) (by decide)
    (by decide) (by decide) (by decide) [13,37] (by decide +kernel) (by decide) (by decide +kernel)

theorem four_mod_three_factor_budget {n v w : ℕ} (hn : RegisteredNumber n)
    (odd : Odd v) (form : padicValNat 2 n=4*v) (L : List ℕ) (fac : v=L.prod*w)
    (bad : ∀ p∈L, p%3≠0 ∧ p%3≠1) : L.length≤2*(interiorFactors n).card+55 := by
  apply four_character_budget (k:=3) tagThree hn odd form (by decide) (by decide)
    (by decide +kernel) _ L fac bad
  intro s j leaf run
  exact endpoint_tagThree hn form leaf run

theorem four_mod_five_factor_budget {n v w : ℕ} (hn : RegisteredNumber n)
    (odd : Odd v) (form : padicValNat 2 n=4*v) (L : List ℕ) (fac : v=L.prod*w)
    (bad : ∀ p∈L, p%5≠0 ∧ p%5≠1) : L.length≤2*(interiorFactors n).card+55 := by
  apply four_character_budget (k:=5) tagFive hn odd form (by decide) (by decide)
    (by decide +kernel) _ L fac bad
  intro s j leaf run
  exact endpoint_tagFive hn form leaf run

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


private theorem changed_tag {m k u p w : ℕ} {G : Type*} [Monoid G]
    (tag : ZMod m →* G) (per : (16:ZMod m)^k=1)
    (change : tag ((16:ZMod m)^(u%k*(p%k))+1)≠tag (16^(u%k)+1))
    (same : tag (w:ZMod m)=1) (eq : 2^(4*u*p)+1=(2^(4*u)+1)*w) : False := by
  have cut := period_cut per u
  have small : ((16:ZMod m)^(u%k))^k=1 := by
    rw [←pow_mul,mul_comm,pow_mul,per,one_pow]
  have h := congrArg (fun x : ℕ => tag (x : ZMod m)) eq
  push_cast at h
  rw [map_mul,same,mul_one] at h
  have four : (2:ZMod m)^4=16 := by norm_num
  simp only [pow_mul,four] at h
  apply change
  rw [pow_mul,←period_cut small p,←cut]
  exact h

/-- Each factor coprime to 45 and different from 1 modulo 45 consumes
one occurrence in the same exceptional seed budget, in every even branch. -/
theorem even_joint_factor_budget {n e v w : ℕ} (hn : RegisteredNumber n)
    (ep : 0<e) (odd : Odd v) (form : padicValNat 2 n=2^e*v)
    (L : List ℕ) (fac : v=L.prod*w)
    (bad : ∀ p∈L, p%3≠0 ∧ p%5≠0 ∧ p%45≠1) :
    L.length≤2*(interiorFactors n).card+55 := by
  classical
  have el : 2≤e := by rcases registered_even_split hn ep odd form with h|h <;> omega
  obtain ⟨f,hf⟩ := Nat.exists_eq_add_of_le el
  have base : 2^e=4*2^f := by rw [hf,pow_add]; rfl
  have full : padicValNat 2 n=4*(2^f*v) := by rw [form,base,mul_assoc]
  let accept (z : ℕ) := tagThree (z:ZMod 117)=1 ∧ tagFive (z:ZMod 349525)=1 ∧
    tagNine (z:ZMod 5593771)=1
  have closed (x y : ℕ) (hx : accept x) (hy : accept y) : accept (x*y) := by
    simp only [accept,Nat.cast_mul,map_mul,hx.1,hx.2.1,hx.2.2,hy.1,hy.2.1,hy.2.2,mul_one,and_self]
  have d := seed_div (odd.of_dvd_nat (fac ▸ dvd_mul_left _ _))
    (show padicValNat 2 n=(2^e*L.prod)*w by rw [form,fac,mul_assoc])
  have nonzero (q : ℕ) (pr : q.Prime) (ne : q≠2) : 2^f%q≠0 := by
    intro z
    exact ne ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp (pr.dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero z)))
  have count := changing_seed_layers (b:=2^e) (A:=accept)
    (good:=fun b => ∃ u, b=4*u ∧ u%3≠0 ∧ u%5≠0)
    (by simp [accept]) closed (fun s j leaf run => ⟨endpoint_tagThree hn full leaf run,
      endpoint_tagFive hn full leaf run,endpoint_tagNine hn full leaf run⟩)
    ⟨2^f,base,nonzero 3 Nat.prime_three (by decide),nonzero 5 Nat.prime_five (by decide)⟩ L (by
      intro p hp
      obtain ⟨p3,p5,p45⟩ := bad p hp
      have dv : p∣v := (List.dvd_prod hp).trans (fac ▸ dvd_mul_right _ _)
      refine ⟨odd.of_dvd_nat dv,?_⟩
      rintro b ⟨u,rfl,u3,u5⟩
      have mult (k : ℕ) (pr : k.Prime) (uu : u%k≠0) (pp : p%k≠0) : (u*p)%k≠0 := by
        intro z
        rcases pr.dvd_mul.mp (Nat.dvd_of_mod_eq_zero z) with h|h
        · exact uu (Nat.mod_eq_zero_of_dvd h)
        · exact pp (Nat.mod_eq_zero_of_dvd h)
      refine ⟨⟨u*p,by ring,mult 3 Nat.prime_three u3 p3,mult 5 Nat.prime_five u5 p5⟩,?_⟩
      intro z hz eq
      by_cases m3 : p%3=1
      · by_cases m5 : p%5=1
        · have nine : p%9=4 ∨ p%9=7 := by omega
          have table : ∀ i j : Fin 9, i.val%3≠0 → (j.val=4 ∨ j.val=7) →
              tagNine (16^(i.val*j.val)+1) ≠ tagNine (16^i.val+1) := by decide +kernel
          apply changed_tag (k:=9) tagNine (by decide) _ hz.2.2 eq
          exact table ⟨u%9,Nat.mod_lt _ (by decide)⟩ ⟨p%9,Nat.mod_lt _ (by decide)⟩ (by dsimp; omega) nine
        · have table : ∀ i j : Fin 5, i.val≠0 → j.val≠0 → j.val≠1 →
              tagFive (16^(i.val*j.val)+1) ≠ tagFive (16^i.val+1) := by decide +kernel
          exact changed_tag tagFive (by decide : (16:ZMod 349525)^5=1)
            (table ⟨u%5,Nat.mod_lt _ (by decide)⟩ ⟨p%5,Nat.mod_lt _ (by decide)⟩ u5 p5 m5) hz.2.1 eq
      · have table : ∀ i j : Fin 3, i.val≠0 → j.val≠0 → j.val≠1 →
            tagThree (16^(i.val*j.val)+1) ≠ tagThree (16^i.val+1) := by decide +kernel
        exact changed_tag tagThree (by decide : (16:ZMod 117)^3=1)
          (table ⟨u%3,Nat.mod_lt _ (by decide)⟩ ⟨p%3,Nat.mod_lt _ (by decide)⟩ u3 p3 m3) hz.1 eq) d
  have nod : ¬3∣2^(padicValNat 2 n)+1 := by
    intro hit
    have h := (ZMod.natCast_eq_zero_iff _ 3).mpr hit
    rw [full] at h
    push_cast at h
    rw [pow_mul,show (2:ZMod 3)^4=1 by decide,one_pow] at h
    exact (by decide : (1:ZMod 3)+1≠0) h
  have cap := (exceptional_weight_budget hn).1
  rw [Nat.factorization_eq_zero_of_not_dvd nod] at cap
  exact (count.trans (weight_mono (by positivity) (by positivity) d)).trans (by simpa using cap)

theorem even_one_mod_fortyfive {n e v : ℕ} (hn : RegisteredNumber n)
    (ep : 0<e) (odd : Odd v) (form : padicValNat 2 n=2^e*v) :
    v.primeFactors.card ≤ (v.primeFactors.filter (fun p => p%45=1)).card+
      2*(interiorFactors n).card+57 := by
  classical
  let B := v.primeFactors.filter (fun p => p%3≠0 ∧ p%5≠0 ∧ p%45≠1)
  let R := v.primeFactors.filter (fun p => p%45=1)
  let S : Finset ℕ := {3,5}
  obtain ⟨w,hw⟩ := (show B.toList.prod∣v by
    rw [prod_toList]
    exact (prod_dvd_prod_of_subset _ _ id (filter_subset _ _)).trans (Nat.prod_primeFactors_dvd v))
  have cap := even_joint_factor_budget hn ep odd form B.toList hw (fun p h => (mem_filter.mp (mem_toList.mp h)).2)
  simp only [length_toList] at cap
  have sub : v.primeFactors ⊆ R ∪ B ∪ S := by
    intro p h
    have pp := Nat.prime_of_mem_primeFactors h
    by_cases small : p∈S
    · exact mem_union_right _ small
    apply mem_union_left
    by_cases one : p%45=1
    · exact mem_union_left _ (mem_filter.mpr ⟨h,one⟩)
    apply mem_union_right
    refine mem_filter.mpr ⟨h,?_,?_,one⟩
    · intro dv
      have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp (Nat.dvd_of_mod_eq_zero dv)
      exact small (eq ▸ (by decide : 3∈S))
    · intro dv
      have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_five pp).mp (Nat.dvd_of_mod_eq_zero dv)
      exact small (eq ▸ (by decide : 5∈S))
  have sum := (card_le_card sub).trans (card_union_le _ _)
  have lim := card_union_le R B
  have sc : S.card=2 := by decide
  change _≤R.card+_+_
  omega

theorem exact_H3_iff_interior_and_residue_fortyfive :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 ↔
    ∃ M : ℕ, ∀ n, RegisteredNumber n → (interiorFactors n).card ≤ M ∧
      ∀ e v : ℕ, 0<e → Odd v → padicValNat 2 n=2^e*v →
        (v.primeFactors.filter (fun p => p%45=1)).card≤M := by
  classical
  rw [exact_H3_iff_interior_and_distinct_even]
  constructor
  · rintro ⟨M,all⟩
    refine ⟨M,fun n hn => ⟨(all n hn).1,fun e v ep odd form => ?_⟩⟩
    exact (card_le_card (filter_subset _ _)).trans ((all n hn).2 e v ep odd form)
  · rintro ⟨M,all⟩
    refine ⟨3*M+57,?_⟩
    intro n hn
    obtain ⟨mi,cap⟩ := all n hn
    refine ⟨by omega,?_⟩
    intro e v ep odd form
    have c := cap e v ep odd form
    have bd := even_one_mod_fortyfive hn ep odd form
    omega

end Erdos1052SeedBudget
