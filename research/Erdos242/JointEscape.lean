module
public import JointLocalSieve
public import PrimeTupleRealization
public section

namespace Erdos242Egyptian

open Finset

/-- Every fixed finite collection of the simultaneous sieve tests admits
arbitrarily large primes in 1 modulo 1260. This does not assert that those
primes satisfy the untruncated factor profiles. -/
theorem arbitrarily_large_prime_passes_finite_joint_sieve (B : ℕ) (Q : Finset ℕ)
    (hQ : ∀ q∈Q, q.Prime ∧ 14<q) :
    ∃ k, B<1260*k+1 ∧ (1260*k+1).Prime ∧
      ∀ q∈Q, (1260*k+1)%q∈jointClasses q := by
  let U := ∏ q ∈ Q, q
  have hU : 0<U := prod_pos fun q hq => (hQ q hq).1.pos
  have hz : 1260*U≠0 := (Nat.mul_pos (by decide) hU).ne'
  obtain ⟨p,hpb,hp,hm⟩ := Nat.forall_exists_prime_gt_and_modEq B hz (Nat.coprime_one_left _)
  have hbase : p%1260=1 := hm.of_dvd (dvd_mul_right _ _)
  have he : 1260*(p/1260)+1=p := by omega
  refine ⟨p/1260,by rwa [he],by rwa [he],?_⟩
  intro q hq
  have hd : q∣U := dvd_prod_of_mem id hq
  have hmod := hm.of_dvd (hd.trans (dvd_mul_left _ _))
  have hbig := (hQ q hq).2
  change p%q=1%q at hmod
  rw [he,hmod,Nat.mod_eq_of_lt (by omega)]
  exact identity_survives_joint (hQ q hq).1 hbig

#print axioms arbitrarily_large_prime_passes_finite_joint_sieve

end Erdos242Egyptian
