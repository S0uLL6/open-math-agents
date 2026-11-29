module
public import SecondCriterion
public import ModuloSeven
public section

namespace Erdos242Egyptian

/-- Remaining necessary conditions on a counterexample after testing three
explicit choices of the smallest denominator. -/
@[expose] def Residual (p : ℕ) : Prop :=
  p%1260=1 ∧ (∀ d : ℕ, d ∣ (p+1)/2 → d%5=1) ∧
    (∀ d : ℕ, d ∣ (p+4)/5 → d%4=1) ∧
    (∀ d : ℕ, d ∣ (p+9)/10 → d%9=1)

theorem residual_of_counterexample {p : ℕ} (hp : 9 < p)
    (hres : p%420=1 ∨ p%420=121 ∨ p%420=181 ∨ p%420=361)
    (hs : Sieve p) (hn : ¬ ∃ x y z, Represents p x y z) : Residual p := by
  have firstclass : p%420=1 := by
    rcases hres with h|h
    · exact h
    · exact (hn (three_registered_classes h hs)).elim
  have h9 := second_obstruction hp hres
    (fun h => hn ⟨(p+9)/5, h⟩)
  refine ⟨by omega, (registered_half_sieve hres).mp hs, ?_, h9.2⟩
  intro d hd
  have hxodd : ((p+4)/5)%2=1 := by omega
  have hodd : ¬2 ∣ d := by
    intro h; have := dvd_trans h hd; omega
  by_contra! h
  exact hn (registered_solve_of_divisor (by omega) hres hd (by omega))

/-- The original problem over primes in the four sieve classes is
equivalent to eventual solvability solely on the simultaneous divisor
conditions. The choice of threshold accommodates all small primes. -/
theorem residual_iff :
    (∃ N : ℕ, ∀ p ≥ N, p.Prime →
      (p%420=1 ∨ p%420=121 ∨ p%420=181 ∨ p%420=361) → Sieve p →
      ∃ x y z, Represents p x y z) ↔
    (∃ N : ℕ, ∀ p ≥ N, p.Prime → Residual p →
      ∃ x y z, Represents p x y z) := by
  constructor
  · rintro ⟨N, hN⟩
    refine ⟨N, ?_⟩
    intro p hp pp h
    rcases h with ⟨h1260, hhalf, _, _⟩
    have hclass : p%420=1 ∨ p%420=121 ∨ p%420=181 ∨ p%420=361 := Or.inl (by omega)
    exact hN p hp pp hclass ((registered_half_sieve hclass).mpr hhalf)
  · rintro ⟨N, hN⟩
    refine ⟨max N 10, ?_⟩
    intro p hp pp hclass hs
    by_contra hn
    exact hn (hN p (by omega) pp (residual_of_counterexample (by omega) hclass hs hn))

#print axioms residual_of_counterexample
#print axioms residual_iff

end Erdos242Egyptian
