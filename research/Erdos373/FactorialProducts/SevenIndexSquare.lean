module

public import SevenPrimeBound

public section

namespace Erdos373SevenIndexSquare

open Finset Erdos373SevenLargePrime

/-- If a factorial index reaches four times the product of the primes in
an odd side, every prime factor of that side has even multiplicity. -/
theorem square_of_index_ge_four_radical {x y : ℕ} (hx : x ≠ 0) (odd : ¬2∣x)
    (adjacent : x+1=y ∨ y+1=x) (l : List ℕ) (prod : x*y=(l.map Nat.factorial).prod)
    {a : ℕ} (entry : a∈l) (large : 4*(∏ p∈x.primeFactors,p)≤a) :
    ∃ z : ℕ, x=z^2 := by
  classical
  obtain ⟨U,Usub,z,decomp⟩ := Erdos373SupportSquare.square_decomposition hx
  refine ⟨z, ?_⟩
  by_contra incompatible
  have nonempty : U.Nonempty := by
    rcases U.eq_empty_or_nonempty with h|h
    · exact (incompatible (by simpa [h] using decomp)).elim
    · exact h
  obtain ⟨r,member⟩ := nonempty
  let C := ∏ p∈x.primeFactors.erase r,p
  let d := ∏ p∈U.erase r,p
  let M := 4*C
  have rm : r∈x.primeFactors := Usub member
  have rp : r.Prime := Nat.prime_of_mem_primeFactors rm
  have rn2 : r≠2 := fun eq => odd (eq ▸ Nat.dvd_of_mem_primeFactors rm)
  have ro := rp.odd_of_ne_two rn2
  let : Fact r.Prime := ⟨rp⟩
  have cPos : 0<C := prod_pos fun q h => (Nat.prime_of_mem_primeFactors (mem_of_mem_erase h)).pos
  have m4 : 4≤M := Nat.mul_le_mul_left 4 cPos
  have tSub : U.erase r⊆x.primeFactors.erase r :=
    fun q h => mem_erase.mpr ⟨(mem_erase.mp h).1,Usub (mem_of_mem_erase h)⟩
  have dPos : 0<d := prod_pos fun q h => (Nat.prime_of_mem_primeFactors (mem_of_mem_erase (tSub h))).pos
  have dC : d∣C := prod_dvd_prod_of_subset _ _ (fun p => p) tSub
  have rC : ¬r∣C := by
    intro h
    obtain ⟨q,qm,rq⟩ := (rp.prime.dvd_finsetProd_iff id).mp h
    exact (mem_erase.mp qm).1 ((Nat.prime_dvd_prime_iff_eq rp
      (Nat.prime_of_mem_primeFactors (mem_of_mem_erase qm))).mp rq).symm
  have mNe : (M:ZMod r)≠0 := by
    intro eq
    have h := (ZMod.natCast_eq_zero_iff _ _).mp eq
    rcases rp.dvd_mul.mp h with h4|hC
    · have h2 : r∣2*2 := h4
      exact rn2 ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp
        ((rp.dvd_mul.mp h2).elim id id))
    · exact rC hC
  have charOdd : ringChar (ZMod r) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
  obtain ⟨b,nb⟩ := quadraticChar_exists_neg_one charOdd
  let j := ((b-1)/(M:ZMod r)).val
  let n := 1+M*j
  have nPos : 0<n := by dsimp [n]; omega
  have jLt : j<r := ZMod.val_lt _
  have rProd : r*C=∏ p∈x.primeFactors,p := mul_prod_erase _ id rm
  have nLe : n≤a := by
    calc
      n ≤ M*(j+1) := by dsimp [n]; rw [Nat.mul_add,Nat.mul_one]; omega
      _ ≤ M*r := Nat.mul_le_mul_left _ (by omega)
      _ = 4*(∏ p∈x.primeFactors,p) := by rw [←rProd,mul_comm r C,←mul_assoc]
      _ ≤ a := large
  have nMod : n%4=1 := by
    dsimp [n,M]
    rw [mul_assoc,Nat.add_mul_mod_self_left]
  have nOdd : Odd n := Nat.odd_iff.mpr (by omega)
  have nCast : (n:ZMod r)=b := by
    push_cast [n]
    rw [show (j:ZMod r)=(b-1)/(M:ZMod r) by exact ZMod.natCast_zmod_val _]
    rw [mul_comm,div_mul_cancel₀ _ mNe]
    ring
  have coprime : x.Coprime n := by
    by_contra h
    obtain ⟨q,qp,qx,qn⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    by_cases equal : q=r
    · subst q
      have bad : (n:ZMod r)=0 := (ZMod.natCast_eq_zero_iff _ _).mpr qn
      rw [nCast] at bad
      rw [bad,quadraticChar_zero] at nb
      contradiction
    · have qc : q∣C := dvd_prod_of_mem id (mem_erase.mpr ⟨equal,Nat.mem_primeFactors.mpr ⟨qp,qx,hx⟩⟩)
      have jm : q∣M*j := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right qc 4) j
      have one := Nat.dvd_sub qn jm
      exact qp.not_dvd_one ((show n-M*j=1 by dsimp [n]; omega) ▸ one)
  have nFact : n∣a.factorial := Nat.dvd_factorial nPos nLe
  have nProd : n∣x*y := prod ▸ (nFact.trans (List.dvd_prod (List.mem_map.mpr ⟨a,entry,rfl⟩)))
  have nY := coprime.symm.dvd_of_dvd_mul_left nProd
  have xSymbol := neighbor_jacobi adjacent nY nMod
  have shape : x=d*r*z^2 := by
    have h : r*d=(∏ p∈U,p) := mul_prod_erase _ id member
    rw [decomp,←h,mul_comm r d]
  have zx : z∣x := by rw [shape,pow_two,←mul_assoc]; exact dvd_mul_left _ _
  have gcdOne : (z:ℤ).gcd n=1 := by
    rw [Int.gcd_natCast_natCast]
    exact coprime.coprime_dvd_left zx
  have zSymbol : jacobiSym ((z:ℤ)^2) n = 1 := by
    rw [pow_two,jacobiSym.mul_left]
    rcases jacobiSym.eq_one_or_neg_one gcdOne with h|h <;> rw [h] <;> decide
  have dMod : n%(4*d)=1 := by
    obtain ⟨c,hc⟩ : 4*d∣M := Nat.mul_dvd_mul_left 4 dC
    dsimp [n]
    rw [hc,mul_assoc,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega : 1<4*d)]
  have dSymbol : jacobiSym (d:ℤ) n=1 := by
    rw [jacobiSym.mod_right' d nOdd,dMod,jacobiSym.one_right]
  have decomposed : (x:ℤ)=(d:ℤ)*r*(z:ℤ)^2 := by exact_mod_cast shape
  rw [decomposed,jacobiSym.mul_left,jacobiSym.mul_left,dSymbol,zSymbol,one_mul,mul_one] at xSymbol
  have target := (jacobiSym.quadratic_reciprocity_one_mod_four' ro nMod).symm.trans xSymbol
  rw [←jacobiSym.legendreSym.to_jacobiSym r] at target
  change quadraticChar (ZMod r) ((n:ℤ):ZMod r)=1 at target
  push_cast at target
  rw [nCast,nb] at target
  contradiction

#print axioms square_of_index_ge_four_radical

/-- A large factorial index forces a square on the upper side when the
supported neighbor is coprime to six. -/
theorem upper_square_of_index_ge_four_radical {x y : ℕ} (hx : 5<x) (cop : x.Coprime 6)
    (adjacent : x+1=y ∨ y+1=x) (l : List ℕ) (prod : x*y=(l.map Nat.factorial).prod)
    {a : ℕ} (entry : a∈l) (large : 4*(∏ p∈x.primeFactors,p)≤a) :
    (∃ z : ℕ, x=z^2) ∧ y+1=x := by
  have n2 := Nat.prime_two.coprime_iff_not_dvd.mp
    (cop.coprime_dvd_right (by decide : 2∣6)).symm
  obtain ⟨z,eq⟩ := square_of_index_ge_four_radical (by omega : x≠0) n2 adjacent l prod entry large
  refine ⟨⟨z,eq⟩,adjacent.resolve_left ?_⟩
  intro lower
  have rPos : 0 < ∏ p∈x.primeFactors,p := prod_pos fun p h => (Nat.prime_of_mem_primeFactors h).pos
  have a3 : 3≤a := (show 3≤4*(∏ p∈x.primeFactors,p) by omega).trans large
  have d : 3∣x*y := prod ▸ (Nat.dvd_factorial (by decide : 0<3) a3).trans
    (List.dvd_prod (List.mem_map.mpr ⟨a,entry,rfl⟩))
  have n3 := Nat.prime_three.coprime_iff_not_dvd.mp
    (cop.coprime_dvd_right (by decide : 3∣6)).symm
  have dy : 3∣y := (Nat.prime_three.dvd_mul.mp d).resolve_left n3
  have res : x%3=2 := by omega
  rw [eq,Nat.pow_mod] at res
  have r := Nat.mod_lt z (by decide : 0<3)
  interval_cases h : z%3 <;> simp_all

/-- For exactly seven prime divisors the radical threshold in the square test
is bounded by a uniform explicit constant. -/
theorem seven_prime_radical_bound {x y : ℕ} (hx : 99<x) (cop : x.Coprime 6)
    (adjacent : x+1=y ∨ y+1=x) (hc : x.Coprime y)
    (l : List ℕ) (ha : ∀ a∈l,2≤a) (prod : x*y=(l.map Nat.factorial).prod)
    (seven : x.primeFactors.card=7) :
    4*(∏ p∈x.primeFactors,p) ≤ 23959250058849271936000 := by
  classical
  rcases Erdos373SevenSupport.exceptional_support_of_seven hx cop (by omega) l ha prod seven with
    ⟨S,core,sub⟩ | exactSupport
  · have size : S.card=6 := (by decide : ∀ T∈Erdos373FactorialWeight.exceptionalSupports, (T:Finset ℕ).card=6) S core
    obtain ⟨r,rm,absent⟩ := Finset.exists_of_ssubset
      (Finset.ssubset_iff_subset_ne.mpr ⟨sub,fun e => by rw [e] at size; omega⟩)
    have support : x.primeFactors=insert r S := by
      symm
      apply Finset.eq_of_subset_of_card_le (Finset.insert_subset rm sub)
      rw [Finset.card_insert_of_notMem absent,size,seven]
    have rbound := Erdos373SevenPrimeBound.seventh_prime_bound (by omega : 5<x)
      adjacent hc core support l ha prod
    rw [support,prod_insert absent]
    calc
      4*(r*(∏ p∈S,p)) ≤ 4*(16*(4*(∏ p∈S,p))^2*(∏ p∈S,p)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ rbound)
      _ ≤ _ := (by decide : ∀ T∈Erdos373FactorialWeight.exceptionalSupports,
        4*(16*(4*(∏ p∈T,p))^2*(∏ p∈T,p))≤23959250058849271936000) S core
  · exact (by decide : ∀ T∈Erdos373SevenSupport.fullSeven,
      4*(∏ p∈T,p)≤23959250058849271936000) _ exactSupport

/-- Every factorial index below the upper-square branch is bounded
for a side coprime to six with exactly seven distinct prime divisors. -/
theorem seven_index_lt_of_not_upper_square {x y : ℕ} (hx : 99<x) (cop : x.Coprime 6)
    (adjacent : x+1=y ∨ y+1=x) (hc : x.Coprime y)
    (l : List ℕ) (ha : ∀ a∈l,2≤a) (prod : x*y=(l.map Nat.factorial).prod)
    (seven : x.primeFactors.card=7)
    (notUpperSquare : ¬((∃ z : ℕ, x=z^2) ∧ y+1=x))
    {a : ℕ} (entry : a∈l) :
    a < 23959250058849271936000 := by
  by_contra! h
  have rad := seven_prime_radical_bound hx cop adjacent hc l ha prod seven
  exact notUpperSquare (upper_square_of_index_ge_four_radical (by omega) cop adjacent l prod
    entry (rad.trans h))

#print axioms upper_square_of_index_ge_four_radical
#print axioms seven_prime_radical_bound
#print axioms seven_index_lt_of_not_upper_square

/-- With seven distinct prime divisors, the upper square can only use
primes below 512. This restriction does not require an index cutoff. -/
theorem upper_square_seven_primes_lt_512 {x y z : ℕ} (hx : 99<x) (cop : x.Coprime 6)
    (hz : x=z^2) (upper : y+1=x) (hc : x.Coprime y)
    (l : List ℕ) (ha : ∀ a∈l,2≤a) (prod : x*y=(l.map Nat.factorial).prod)
    (seven : x.primeFactors.card=7) {p : ℕ} (pm : p∈x.primeFactors) : p<512 := by
  classical
  have adjacent : x+1=y ∨ y+1=x := Or.inr upper
  rcases Erdos373SevenSupport.exceptional_support_of_seven hx cop (by omega) l ha prod seven with
    ⟨S,core,sub⟩ | exactSupport
  · have coreCap : ∀ q∈S,q<512 := (by decide : ∀ T∈Erdos373FactorialWeight.exceptionalSupports,
      ∀ q∈T,q<512) S core
    by_cases h : p∈S
    · exact coreCap p h
    have size : S.card=6 := (by decide : ∀ T∈Erdos373FactorialWeight.exceptionalSupports,
      (T:Finset ℕ).card=6) S core
    have support : x.primeFactors=insert p S := by
      symm
      apply Finset.eq_of_subset_of_card_le (Finset.insert_subset pm sub)
      rw [Finset.card_insert_of_notMem h,size,seven]
    have n2 := Nat.prime_two.coprime_iff_not_dvd.mp
      (cop.coprime_dvd_right (by decide : 2∣6)).symm
    exact Erdos373SevenPrimeBound.upper_square_extension_lt_512 (by omega) hz upper
      n2 hc core h support l ha prod
  · exact (by decide : ∀ T∈Erdos373SevenSupport.fullSeven, ∀ q∈T,q<512) _
      exactSupport p pm

/-- An index reaching the absolute threshold in the seven-prime case forces
the supported side to be an upper square with no prime divisor at least 512. -/
theorem seven_index_dichotomy {x y : ℕ} (hx : 99<x) (cop : x.Coprime 6)
    (adjacent : x+1=y ∨ y+1=x) (hc : x.Coprime y)
    (l : List ℕ) (ha : ∀ a∈l,2≤a) (prod : x*y=(l.map Nat.factorial).prod)
    (seven : x.primeFactors.card=7) :
    (∀ a∈l,a<23959250058849271936000) ∨
      ((∃ z : ℕ, x=z^2) ∧ y+1=x ∧ ∀ p∈x.primeFactors,p<512) := by
  classical
  by_cases all : ∀ a∈l,a<23959250058849271936000
  · exact Or.inl all
  push Not at all
  obtain ⟨a,am,ah⟩ := all
  have rad := seven_prime_radical_bound hx cop adjacent hc l ha prod seven
  obtain ⟨⟨z,shape⟩,upper⟩ := upper_square_of_index_ge_four_radical (by omega) cop adjacent l prod
    am (rad.trans ah)
  exact Or.inr ⟨⟨z,shape⟩,upper,fun _ pm => upper_square_seven_primes_lt_512
    hx cop shape upper hc l ha prod seven pm⟩

#print axioms upper_square_seven_primes_lt_512
#print axioms seven_index_dichotomy

/-- With seven distinct prime divisors, the upper square can only use
primes below 83. This restriction does not require an index cutoff. -/
theorem upper_square_seven_primes_lt_83 {x y z : ℕ} (hx : 99<x) (cop : x.Coprime 6)
    (hz : x=z^2) (upper : y+1=x) (hc : x.Coprime y)
    (l : List ℕ) (ha : ∀ a∈l,2≤a) (prod : x*y=(l.map Nat.factorial).prod)
    (seven : x.primeFactors.card=7) {p : ℕ} (pm : p∈x.primeFactors) : p<83 := by
  classical
  have adjacent : x+1=y ∨ y+1=x := Or.inr upper
  rcases Erdos373SevenSupport.exceptional_support_of_seven hx cop (by omega) l ha prod seven with
    ⟨S,core,sub⟩ | exactSupport
  · have coreCap : ∀ q∈S,q<83 := (by decide : ∀ T∈Erdos373FactorialWeight.exceptionalSupports,
      ∀ q∈T,q<83) S core
    by_cases h : p∈S
    · exact coreCap p h
    have size : S.card=6 := (by decide : ∀ T∈Erdos373FactorialWeight.exceptionalSupports,
      (T:Finset ℕ).card=6) S core
    have support : x.primeFactors=insert p S := by
      symm
      apply Finset.eq_of_subset_of_card_le (Finset.insert_subset pm sub)
      rw [Finset.card_insert_of_notMem h,size,seven]
    have n2 := Nat.prime_two.coprime_iff_not_dvd.mp
      (cop.coprime_dvd_right (by decide : 2∣6)).symm
    exact Erdos373SevenPrimeBound.upper_square_extension_lt_83 (by omega) hz upper
      n2 hc core h support l ha prod
  · exact (by decide : ∀ T∈Erdos373SevenSupport.fullSeven, ∀ q∈T,q<83) _
      exactSupport p pm

/-- An index reaching the absolute threshold in the seven-prime case forces
the supported side to be an upper square with no prime divisor at least 83. -/
theorem seven_index_dichotomy_lt_83 {x y : ℕ} (hx : 99<x) (cop : x.Coprime 6)
    (adjacent : x+1=y ∨ y+1=x) (hc : x.Coprime y)
    (l : List ℕ) (ha : ∀ a∈l,2≤a) (prod : x*y=(l.map Nat.factorial).prod)
    (seven : x.primeFactors.card=7) :
    (∀ a∈l,a<23959250058849271936000) ∨
      ((∃ z : ℕ, x=z^2) ∧ y+1=x ∧ ∀ p∈x.primeFactors,p<83) := by
  classical
  by_cases all : ∀ a∈l,a<23959250058849271936000
  · exact Or.inl all
  push Not at all
  obtain ⟨a,am,ah⟩ := all
  have rad := seven_prime_radical_bound hx cop adjacent hc l ha prod seven
  obtain ⟨⟨z,shape⟩,upper⟩ := upper_square_of_index_ge_four_radical (by omega) cop adjacent l prod
    am (rad.trans ah)
  exact Or.inr ⟨⟨z,shape⟩,upper,fun _ pm => upper_square_seven_primes_lt_83
    hx cop shape upper hc l ha prod seven pm⟩

#print axioms upper_square_seven_primes_lt_83
#print axioms seven_index_dichotomy_lt_83

/-- The remaining upper-square supports form a family of 54 explicit
sets, each with radical at most 225953035. -/
@[expose] def upperSquareSupports : Finset (Finset ℕ) :=
  (Erdos373FactorialWeight.exceptionalSupports.biUnion (fun S =>
    ((Icc 5 82).filter (fun p => p.Prime ∧ p∉S)).image (fun p => insert p S))) ∪
  Erdos373SevenSupport.fullSeven

theorem upperSquareSupports_certificate :
    upperSquareSupports.card=54 ∧
      ∀ S∈upperSquareSupports, (∏ p∈S,p)≤225953035 := by
  decide +kernel

theorem upper_square_support_mem {x y z : ℕ} (hx : 99<x) (cop : x.Coprime 6)
    (hz : x=z^2) (upper : y+1=x) (hc : x.Coprime y)
    (l : List ℕ) (ha : ∀ a∈l,2≤a) (prod : x*y=(l.map Nat.factorial).prod)
    (seven : x.primeFactors.card=7) :
    x.primeFactors∈upperSquareSupports := by
  classical
  rcases Erdos373SevenSupport.exceptional_support_of_seven hx cop (by omega) l ha prod seven with
    ⟨S,core,sub⟩ | exactSupport
  · have size : S.card=6 := (by decide : ∀ T∈Erdos373FactorialWeight.exceptionalSupports, (T:Finset ℕ).card=6) S core
    obtain ⟨r,rm,absent⟩ := Finset.exists_of_ssubset
      (Finset.ssubset_iff_subset_ne.mpr ⟨sub,fun e => by rw [e] at size; omega⟩)
    have support : x.primeFactors=insert r S := by
      symm
      apply Finset.eq_of_subset_of_card_le (Finset.insert_subset rm sub)
      rw [Finset.card_insert_of_notMem absent,size,seven]
    have rp := Nat.prime_of_mem_primeFactors rm
    have less := upper_square_seven_primes_lt_83 hx cop hz upper hc l ha prod seven rm
    have r2 : r≠2 := fun h => (Nat.prime_two.coprime_iff_not_dvd.mp
      (cop.coprime_dvd_right (by decide : 2∣6)).symm) (h ▸ Nat.dvd_of_mem_primeFactors rm)
    have r3 : r≠3 := fun h => (Nat.prime_three.coprime_iff_not_dvd.mp
      (cop.coprime_dvd_right (by decide : 3∣6)).symm) (h ▸ Nat.dvd_of_mem_primeFactors rm)
    have r4 : r≠4 := fun h => (by decide : ¬Nat.Prime 4) (h ▸ rp)
    have r5 : 5≤r := by
      have := rp.two_le
      omega
    apply mem_union_left
    apply mem_biUnion.mpr
    exact ⟨S,core,mem_image.mpr ⟨r,mem_filter.mpr ⟨mem_Icc.mpr ⟨r5,by omega⟩,rp,absent⟩,support.symm⟩⟩
  · exact mem_union_right _ exactSupport

#print axioms upperSquareSupports_certificate
#print axioms upper_square_support_mem

/-- These upper-square supports have an index cutoff of 255. -/
@[expose] def boundedUpperSquareSupports : Finset (Finset ℕ) :=
  Erdos373FactorialWeight.exceptionalSupports.biUnion (fun S =>
    ((Icc 5 82).filter (fun p => p.Prime ∧ p∉S ∧ Erdos373SevenPrimeBound.rangeThreshold S≤p)).image
      (fun p => insert p S))

@[expose] def unboundedIndexCandidateSupports : Finset (Finset ℕ) :=
  upperSquareSupports \ boundedUpperSquareSupports

theorem unboundedIndexCandidateSupports_card : unboundedIndexCandidateSupports.card=25 := by
  decide +kernel

theorem upper_square_large_index_support_mem {x y z a : ℕ} (hx : 99<x) (cop : x.Coprime 6)
    (hz : x=z^2) (upper : y+1=x) (hc : x.Coprime y)
    (l : List ℕ) (ha : ∀ a∈l,2≤a) (prod : x*y=(l.map Nat.factorial).prod)
    (seven : x.primeFactors.card=7) (mem : a∈l) (large : 256≤a) :
    x.primeFactors∈unboundedIndexCandidateSupports := by
  have known := upper_square_support_mem hx cop hz upper hc l ha prod seven
  refine mem_sdiff.mpr ⟨known,?_⟩
  intro bound
  obtain ⟨S,core,hS⟩ := mem_biUnion.mp bound
  obtain ⟨r,hr,hs⟩ := mem_image.mp hS
  obtain ⟨_,_,absent,rl⟩ := mem_filter.mp hr
  have odd := Nat.prime_two.coprime_iff_not_dvd.mp
    (cop.coprime_dvd_right (by decide : 2∣6)).symm
  exact (Erdos373SevenPrimeBound.upper_square_indices_lt_256
    (by omega) hz upper odd hc core absent hs.symm rl l ha prod a mem).not_ge large

theorem seven_index_dichotomy_25_supports {x y : ℕ} (hx : 99<x) (cop : x.Coprime 6)
    (adjacent : x+1=y ∨ y+1=x) (hc : x.Coprime y)
    (l : List ℕ) (ha : ∀ a∈l,2≤a) (prod : x*y=(l.map Nat.factorial).prod)
    (seven : x.primeFactors.card=7) :
    (∀ a∈l,a<23959250058849271936000) ∨
      ((∃ z : ℕ, x=z^2) ∧ y+1=x ∧ x.primeFactors∈unboundedIndexCandidateSupports) := by
  classical
  by_cases all : ∀ a∈l,a<23959250058849271936000
  · exact Or.inl all
  push Not at all
  obtain ⟨a,am,ah⟩ := all
  have rad := seven_prime_radical_bound hx cop adjacent hc l ha prod seven
  obtain ⟨⟨z,shape⟩,upper⟩ := upper_square_of_index_ge_four_radical (by omega) cop adjacent l prod
    am (rad.trans ah)
  exact Or.inr ⟨⟨z,shape⟩,upper,upper_square_large_index_support_mem hx cop shape upper hc l ha prod seven am (by omega)⟩

#print axioms unboundedIndexCandidateSupports_card
#print axioms upper_square_large_index_support_mem
#print axioms seven_index_dichotomy_25_supports

end Erdos373SevenIndexSquare
