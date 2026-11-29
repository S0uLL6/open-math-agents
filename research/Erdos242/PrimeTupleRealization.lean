module
public import PrimeResidueCover
public import Mathlib.Data.Nat.ChineseRemainder
public import Mathlib.NumberTheory.LSeries.PrimesInAP
public section

namespace Erdos242Egyptian

open Finset

/-- Every prime-eligible tuple actually occurs at arbitrarily large primes 1 modulo
1260, by the Chinese remainder theorem and Dirichlet's theorem. -/
theorem realize_prime_tuple {P : ℕ} (hP : SieveModulus P)
    {f : P.primeFactors → ℕ} (hf : f ∈ primeTuples P) (B : ℕ) :
    ∃ k, B < 1260*k+1 ∧ (1260*k+1).Prime ∧
      ∀ q : P.primeFactors, (1260*k+1)%q.val = f q := by
  classical
  let s := P.primeFactors
  let U := ∏ q ∈ s, q
  let a (q : ℕ) := if h : q ∈ s then f ⟨q,h⟩ else 1
  have hpos (q) (hq : q ∈ s) : 0 < q := Nat.pos_of_mem_primeFactors hq
  have hpair : Set.Pairwise (s : Set ℕ) (fun q r => q.Coprime r) := by
    intro q hq r hr hne
    have pr := Nat.prime_of_mem_primeFactors hq
    exact pr.coprime_iff_not_dvd.mpr fun d =>
      hne ((Nat.prime_dvd_prime_iff_eq pr (Nat.prime_of_mem_primeFactors hr)).mp d)
  let t := Nat.chineseRemainderOfFinset a id s (fun q hq => (hpos q hq).ne') hpair
  have ta (q) (hq : q ∈ s) : t.val ≡ f ⟨q,hq⟩ [MOD q] := by
    simpa [a,hq] using t.prop q hq
  have fsmall (q : P.primeFactors) : f q ≠ 0 ∧ f q < q.val := by
    have hm := Fintype.mem_piFinset.mp hf q
    exact ⟨(mem_erase.mp hm).1, mem_range.mp (mem_erase.mp hm).2⟩
  have htu : t.val.Coprime U := by
    apply Nat.coprime_prod_right_iff.mpr
    intro q hq
    have hs := fsmall ⟨q,hq⟩
    have htf : (f ⟨q,hq⟩).Coprime q := Nat.Coprime.symm <|
      (Nat.prime_of_mem_primeFactors hq).coprime_iff_not_dvd.mpr fun d =>
        hs.1 (Nat.eq_zero_of_dvd_of_lt d hs.2)
    exact (ta q hq).gcd_eq.trans htf
  have h5 : Nat.Coprime 5 P := by
    apply (show Nat.Prime 5 by decide).coprime_iff_not_dvd.mpr
    intro h
    have := hP.three _ (by decide : Nat.Prime 5) h
    omega
  have hbig : Nat.Coprime 1260 U :=
    Nat.Coprime.of_dvd_right (Nat.prod_primeFactors_dvd P) (show Nat.Coprime (5*252) P from h5.mul_left hP.cop)
  let b := Nat.chineseRemainder hbig 1 t.val
  have hbu : b.val.Coprime (1260*U) :=
    (show b.val.Coprime 1260 from b.prop.1.gcd_eq.trans (Nat.coprime_one_left _)).mul_right
      (show b.val.Coprime U from b.prop.2.gcd_eq.trans htu)
  have hU : 0 < U := prod_pos hpos
  obtain ⟨p,hpB,pr,hpb⟩ := Nat.forall_exists_prime_gt_and_modEq B (Nat.mul_pos (by decide) hU).ne' hbu
  have hpmod : p ≡ 1 [MOD 1260] := (hpb.of_dvd (dvd_mul_right _ _)).trans b.prop.1
  have hpU : p ≡ t.val [MOD U] := (hpb.of_dvd (dvd_mul_left _ _)).trans b.prop.2
  have heq : 1260*(p/1260)+1 = p := by
    change p%1260 = 1 at hpmod
    omega
  refine ⟨p/1260,by rwa [heq],by rwa [heq], ?_⟩
  intro q
  rw [heq]
  have hqU : q.val ∣ U := Finset.dvd_prod_of_mem id q.prop
  have hm := (hpU.of_dvd hqU).trans (ta q.val q.prop)
  change p%q.val = (f q)%q.val at hm
  simpa [Nat.mod_eq_of_lt (fsmall q).2] using hm

#print axioms realize_prime_tuple

end Erdos242Egyptian
