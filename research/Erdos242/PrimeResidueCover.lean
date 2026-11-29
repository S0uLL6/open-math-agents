module
public import LeastDensity
public import Mathlib.Data.Fintype.BigOperators
public section

namespace Erdos242Egyptian

open Finset

/-- The nonzero residues at each selected prime. They are the CRT classes accessible
to sufficiently large primes of the base progression 1 modulo 1260. -/
@[expose] def primeTuples (P : ℕ) : Finset (P.primeFactors → ℕ) :=
  Fintype.piFinset fun q => (range q.val).erase 0

/-- A tuple still uncovered by the least-denominator construction also avoids -4. -/
@[expose] def uncoveredTuples (P : ℕ) : Finset (P.primeFactors → ℕ) :=
  Fintype.piFinset fun q => ((range q.val).erase 0).erase (q.val-4)

theorem sieve_prime_gt_four {P q : ℕ} (hP : SieveModulus P) (hq : q ∈ P.primeFactors) :
    4 < q := by
  have pr := Nat.prime_of_mem_primeFactors hq
  have hd := Nat.dvd_of_mem_primeFactors hq
  have hm := hP.three q pr hd
  have hne : q ≠ 3 := by
    rintro rfl
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨3, Nat.prime_three, by decide, hd⟩) hP.cop
  omega

theorem prime_tuple_cards {P : ℕ} (hP : SieveModulus P) :
    (primeTuples P).card = ∏ q ∈ P.primeFactors, (q-1) ∧
    (uncoveredTuples P).card = ∏ q ∈ P.primeFactors, (q-2) := by
  classical
  constructor
  · rw [primeTuples,Fintype.card_piFinset,← P.primeFactors.attach_eq_univ,
      ← prod_attach (f := fun q : ℕ => q-1)]
    apply prod_congr rfl
    intro q _
    rw [card_erase_of_mem (mem_range.mpr (Nat.pos_of_mem_primeFactors q.prop)),card_range]
  · rw [uncoveredTuples,Fintype.card_piFinset,← P.primeFactors.attach_eq_univ,
      ← prod_attach (f := fun q : ℕ => q-2)]
    apply prod_congr rfl
    intro q _
    have hg := sieve_prime_gt_four hP q.prop
    have hin : q.val-4 ∈ (range q.val).erase 0 :=
      mem_erase.mpr ⟨by omega,mem_range.mpr (by omega)⟩
    rw [card_erase_of_mem hin,card_erase_of_mem (mem_range.mpr (by omega)),card_range]
    omega

/-- For each K there is a finite prime sieve that leaves at most a 1/K fraction even
of the prime-eligible residue tuples. -/
theorem sparse_prime_tuples (K : ℕ) :
    ∃ P, SieveModulus P ∧ K * (uncoveredTuples P).card ≤ (primeTuples P).card := by
  obtain ⟨P,hP,hsmall⟩ := sparse_sieve_periods K
  refine ⟨P,hP, ?_⟩
  obtain ⟨hA,hB⟩ := prime_tuple_cards hP
  rw [hA,hB]
  let A := ∏ q ∈ P.primeFactors, (q-1)
  let B := ∏ q ∈ P.primeFactors, (q-2)
  let U := ∏ q ∈ P.primeFactors, q
  have hU : 0 < U := prod_pos fun _ h => Nat.pos_of_mem_primeFactors h
  have hApos : 0 < A := prod_pos fun _ h => Nat.sub_pos_of_lt (Nat.prime_of_mem_primeFactors h).one_lt
  have hpair : B*U ≤ A*A := by
    dsimp [B,U,A]
    rw [← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_le_prod (by simp) fun q hq => ?_
    have hg := sieve_prime_gt_four hP hq
    have h1 : q-1+1=q := by omega
    have h2 : q-2+2=q := by omega
    nlinarith only [h1,h2]
  have heul : P.totient * U = P * A := Nat.totient_mul_prod_primeFactors P
  have hKA : K*A ≤ U := by
    refine Nat.le_of_mul_le_mul_left ?_ hP.pos
    · calc P*(K*A) = K*(P*A) := by ring
           _ = K*(P.totient*U) := by rw [heul]
           _ = (K*P.totient)*U := by ring
           _ ≤ P*U := Nat.mul_le_mul_right _ hsmall
  change K*B ≤ A
  refine Nat.le_of_mul_le_mul_right ?_ hApos
  · calc K*B*A = B*(K*A) := by ring
         _ ≤ B*U := Nat.mul_le_mul_left _ hKA
         _ ≤ A*A := hpair

/-- Every sufficiently large prime in 1 mod 1260 which fails at the least
denominator has its tuple in the uncovered set. -/
theorem uncovered_tuple_of_exception {P k : ℕ} (hP : SieveModulus P)
    (hp : (1260*k+1).Prime) (hlarge : P < 1260*k+1)
    (h : ¬∃ y z, Represents (1260*k+1) (252*k+1) y z) :
    (fun q : P.primeFactors => (1260*k+1)%q.val) ∈ uncoveredTuples P := by
  apply Fintype.mem_piFinset.mpr
  intro q
  have pr := Nat.prime_of_mem_primeFactors q.prop
  have hd := Nat.dvd_of_mem_primeFactors q.prop
  have hq := sieve_prime_gt_four hP q.prop
  have hl : q.val < 1260*k+1 := (Nat.le_of_dvd hP.pos hd).trans_lt hlarge
  have hn : (1260*k+1)%q.val ≠ 0 := fun hc =>
    hl.ne ((Nat.prime_dvd_prime_iff_eq pr hp).mp (Nat.dvd_of_mod_eq_zero hc))
  refine mem_erase.mpr ⟨?_,mem_erase.mpr ⟨hn,mem_range.mpr (Nat.mod_lt _ pr.pos)⟩⟩
  intro hrem
  have hmod : 1260*k+1 ≡ q.val-4 [MOD q.val] := by
    change _ = (q.val-4)%q.val
    rw [Nat.mod_eq_of_lt (by omega : q.val-4 < q.val), hrem]
  have hsum := hmod.add_right 4
  rw [Nat.sub_add_cancel (by omega : 4 ≤ q.val)] at hsum
  have hzero : (1260*k+1+4)%q.val = 0 := (show _ = q.val%q.val from hsum).trans (Nat.mod_self _)
  have hd5 : q.val ∣ 5*(252*k+1) := by
    rw [show 5*(252*k+1) = 1260*k+1+4 by ring]
    exact Nat.dvd_of_mod_eq_zero hzero
  rcases pr.dvd_mul.mp hd5 with h5|hx
  · have he := (Nat.prime_dvd_prime_iff_eq pr (by decide : Nat.Prime 5)).mp h5
    have := hP.three _ pr hd
    omega
  · exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨q.val,pr,hx,hd⟩) (exception_coprime hP h)

#print axioms sieve_prime_gt_four
#print axioms prime_tuple_cards
#print axioms sparse_prime_tuples
#print axioms uncovered_tuple_of_exception

end Erdos242Egyptian
