import SeedBudget.FourCofactor

namespace Erdos1052SeedBudget
open Finset

/-- Even in the exceptional four-times-odd branch every prime multiplicity
of the odd cofactor is at most four. -/
theorem four_no_prime_fifth {n v p : ℕ} (hn : RegisteredNumber n)
    (odd : Odd v) (form : padicValNat 2 n=4*v) (pp : p.Prime) : ¬p^5∣v := by
  by_cases five : p=5
  · subst p
    apply two_positive_layers (i:=1) (j:=3) hn odd form pp (by decide) (by decide) (by decide)
    intro k m
    simp only [mem_insert,mem_singleton] at m
    rcases m with rfl|rfl <;> decide
  · have nz : ¬5∣p := fun h => five ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) pp).mp h).symm
    have m := Nat.mod_lt p (by decide : 0<5)
    have res : p%5=1 ∨ p%5=2 ∨ p%5=3 ∨ p%5=4 := by omega
    apply two_positive_layers (i:=2) (j:=4) hn odd form pp (by decide) (by decide) (by decide)
    intro k mem
    have f : (4*p^k)%5=4 ∨ (4*p^k)%5=1 := by
      simp only [mem_insert,mem_singleton] at mem
      rw [Nat.mul_mod,Nat.pow_mod p k 5]
      rcases mem with rfl|rfl <;> rcases res with h|h|h|h <;> rw [h] <;> decide
    rcases f with first|other
    · exact Or.inr (Or.inl first)
    · exact Or.inr (Or.inr (by omega))

end Erdos1052SeedBudget
