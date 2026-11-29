import SeedBudget.FourDistinct
import SeedBudget.FourMultiplicity
import SeedBudget.NoCube

namespace Erdos1052SeedBudget
open Finset

/-- In every even branch of dyadic height at least two, the odd cofactor
is one or a power of a single prime. Only the height-two branch can have
multiplicity greater than two. -/
theorem even_cofactor_shape {n e v : ℕ} (hn : RegisteredNumber n)
    (height : 2 ≤ e) (odd : Odd v) (form : padicValNat 2 n = 2^e * v) :
    v = 1 ∨ ∃ p k : ℕ, p.Prime ∧ 1 ≤ k ∧ k ≤ (if e = 2 then 4 else 2) ∧ v = p^k := by
  by_cases low : e = 2
  · subst e
    have form4 : padicValNat 2 n = 4*v := by simpa using form
    by_cases one : v = 1
    · exact Or.inl one
    right
    obtain ⟨p, pp, pv⟩ := Nat.exists_prime_and_dvd one
    have nz : v ≠ 0 := by obtain ⟨b,hb⟩ := odd; omega
    have pm := Nat.mem_primeFactors.mpr ⟨pp,pv,nz⟩
    have ct := four_cofactor_at_most_one hn odd form4
    have eq : v.primeFactors = {p} := by
      ext q
      exact ⟨fun h => mem_singleton.mpr ((card_le_one.mp ct) q h p pm),
        fun h => (mem_singleton.mp h) ▸ pm⟩
    have prod := Nat.prod_primeFactors_pow_factorization nz
    rw [eq,prod_singleton] at prod
    refine ⟨p,v.factorization p,pp,pp.factorization_pos_of_dvd nz pv,?_,prod⟩
    change v.factorization p ≤ 4
    by_contra! large
    exact four_no_prime_fifth hn odd form4 pp (prod ▸ pow_dvd_pow p large)
  · have high : 3 ≤ e := by omega
    rcases higher_even_exponent_shape hn high odd form with one | ⟨p,k,pp,lo,_,pv⟩
    · exact Or.inl one
    refine Or.inr ⟨p,k,pp,lo,?_,pv⟩
    rw [if_neg low]
    by_contra! large
    exact dyadic_no_prime_cube hn high odd form pp (pv ▸ pow_dvd_pow p large)

end Erdos1052SeedBudget
