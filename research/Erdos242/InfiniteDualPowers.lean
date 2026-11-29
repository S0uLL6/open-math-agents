module
public import PrimeDualPowers
public import PrimeTupleRealization
public section

namespace Erdos242Egyptian

/-- Prime dual moduli with any requested 2-power in t−1 occur arbitrarily
far out. The modulus is chosen independently of the candidate denominator. -/
theorem unbounded_prime_dual_moduli (j cutoff : ℕ) :
    ∃ r t b : ℕ, 0<r ∧ cutoff<t ∧ t=5*r-1 ∧ t.Prime ∧ t-1=2^j*b := by
  let w := 2^j
  have c : Nat.Coprime 5 w := (show Nat.Coprime 5 2 by decide).pow_right j
  let z := Nat.chineseRemainder c 4 1
  have cu : z.val.Coprime (5*w) :=
    (show z.val.Coprime 5 from z.prop.1.gcd_eq.trans (by decide : Nat.Coprime 4 5)).mul_right
      (show z.val.Coprime w from z.prop.2.gcd_eq.trans (Nat.coprime_one_left w))
  have wpos : 0<w := by dsimp [w]; positivity
  obtain ⟨t,tbig,pt,zmod⟩ := Nat.forall_exists_prime_gt_and_modEq (max cutoff 5)
    (Nat.mul_pos (by decide : 0<5) wpos).ne' cu
  have t4 : t%5=4 := (zmod.of_dvd (dvd_mul_right _ _)).trans z.prop.1
  have tone : t ≡ 1 [MOD w] := (zmod.of_dvd (dvd_mul_left _ _)).trans z.prop.2
  have hd := (Nat.modEq_iff_dvd' (by omega : 1≤t)).mp tone.symm
  obtain ⟨b,hb⟩ := hd
  exact ⟨(t+1)/5,t,b,by omega,by omega,by omega,pt,hb⟩

/-- An exception satisfies a family of restrictions for arbitrarily sparse
multiplicative classes. Choosing j and the cutoff does not use a. -/
theorem exceptional_prime_power_moduli (j cutoff : ℕ) :
    ∃ r t b : ℕ, 0<r ∧ cutoff<t ∧ t=5*r-1 ∧ t.Prime ∧ t-1=2^j*b ∧
      ∀ a : ℕ, (5*a+1).Prime → (¬∃ x y z, Represents (5*a+1) x y z) →
        2*(t*a+r).primeFactorsList.countP (fun q => decide (q^b%t≠1))+2≤t-1 := by
  obtain ⟨r,t,b,hr,hi,ht,pr,hs⟩ := unbounded_prime_dual_moduli j cutoff
  exact ⟨r,t,b,hr,hi,ht,pr,hs,fun _ pp fail => prime_dual_power_bound pp fail hr ht pr hs⟩

#print axioms unbounded_prime_dual_moduli
#print axioms exceptional_prime_power_moduli

end Erdos242Egyptian
