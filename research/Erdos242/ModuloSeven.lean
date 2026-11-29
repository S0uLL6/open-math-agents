module
public import SecondDenominator
public section

namespace Erdos242Egyptian

/-- The classes 121 and 361 have a representation with 5x-p=14;
the original divisor sieve excludes 181 outright. -/
theorem three_registered_classes {p : ℕ}
    (hres : p%420=121 ∨ p%420=181 ∨ p%420=361) (sieve : Sieve p) :
    ∃ x y z, Represents p x y z := by
  have hp : 14 < p := by rcases hres with h|h|h <;> omega
  let x := (p+14)/5
  have h5 : 5*x = p+14 := by dsimp [x]; rcases hres with h|h|h <;> omega
  have hx : 1 < x := by omega
  rcases hres with h|h|h
  · have div : 14 ∣ x+1 := by omega
    have hd : 14 ∣ p*x+p := by
      rw [show p*x+p = p*(x+1) by ring]
      exact dvd_mul_of_dvd_right div p
    have he : 14 ∣ p*x+p*x^2 := by
      rw [show p*x+p*x^2=p*x*(x+1) by ring]
      exact dvd_mul_of_dvd_right div (p*x)
    have hpX : p < p*x := by simpa using Nat.mul_lt_mul_of_pos_left hx (show 0 < p by omega)
    exact ⟨x, factor_pair (m := 14) (d := p) (e := p*x^2)
      (by decide) hp (by omega) h5 hpX (by ring) hd he⟩
  · exact (sieve 14 (by decide) (by omega) (by omega) (by decide)).elim
  · have hx14 : x%14=5 := by omega
    have hp14 : p%14=11 := by omega
    have hpx : (p*x)%14=13 := by rw [Nat.mul_mod, hp14, hx14]
    have hd : 14 ∣ p*x+1 := by omega
    have he : 14 ∣ p*x+(p*x)^2 := by
      rw [show p*x+(p*x)^2=p*x*(p*x+1) by ring]
      exact dvd_mul_of_dvd_right hd (p*x)
    have hlarge : 1 < p*x := by nlinarith [Nat.mul_le_mul_left p (show 2 ≤ x by omega)]
    exact ⟨x, factor_pair (m := 14) (d := 1) (e := (p*x)^2)
      (by decide) hp (by omega) h5 hlarge (by ring) hd he⟩

#print axioms three_registered_classes

end Erdos242Egyptian
