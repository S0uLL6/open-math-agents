module
public import SecondCriterion
public import Residual
public section

namespace Erdos242Egyptian

private theorem all_one_fourteen {a b : ℕ}
    (ha : ∀ d, d ∣ a → d%14=1) (hb : ∀ d, d ∣ b → d%14=1) :
    ∀ d, d ∣ a*b → d%14=1 := by
  intro d hd
  obtain ⟨u, v, hu, hv, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hd
  rw [Nat.mul_mod, ha u hu, hb v hv]

/-- For p=1 modulo 420 the third denominator x=(p+14)/5 is three times
w=(p+14)/15. Every nontrivial residue among the divisors of w works. -/
theorem third_of_divisor {p x w r : ℕ} (hp : 14 < p) (hp420 : p%420=1)
    (h5 : 5*x=p+14) (hw : x=3*w) (hr : r ∣ w) (hnot : r%14 ≠ 1) :
    ∃ y z, Represents p x y z := by
  have hx : 0 < x := by omega
  have hxp : x < p := by omega
  have hp14 : p%14=1 := by omega
  have hx14 : x%14=3 := by omega
  have hw14 : w%14=1 := by omega
  have hA : (p*x)%14=3 := by rw [Nat.mul_mod, hp14, hx14]
  obtain ⟨b, hb⟩ := hr
  have select {d : ℕ} (hh : d ∣ 9*r^2) (hd : d%14=11) :
      ∃ y z, Represents p x y z := by
    have hxdiv : 9*r^2 ∣ x^2 := ⟨b^2, by rw [hw, hb]; ring⟩
    have hdiv := dvd_trans hh hxdiv
    have hxA : x^2 ∣ (p*x)^2 := by rw [mul_pow]; exact dvd_mul_left _ _
    obtain ⟨e, he⟩ := dvd_trans hdiv hxA
    have eq : ((d%14)*(e%14))%14=((p*x)%14*((p*x)%14))%14 := by
      rw [←Nat.mul_mod, ←Nat.mul_mod, ←he, pow_two]
    rw [hd, hA] at eq
    have hsmall : d < p*x := by
      have hdx := Nat.le_of_dvd (Nat.pow_pos hx (n := 2)) hdiv
      have hlt := Nat.mul_lt_mul_of_pos_right hxp hx
      nlinarith only [hdx,hlt]
    exact factor_pair (m := 14) (d := d) (e := e) (by decide) hp hx h5 hsmall
      he.symm (by omega) (by omega)
  have htwo : ¬ 2 ∣ r := by
    intro h; have := dvd_trans h (show r ∣ w from ⟨b,hb⟩); omega
  have hseven : ¬ 7 ∣ r := by
    intro h; have := dvd_trans h (show r ∣ w from ⟨b,hb⟩); omega
  have cases : r%14=3 ∨ r%14=5 ∨ r%14=9 ∨ r%14=11 ∨ r%14=13 := by omega
  rcases cases with h|h|h|h|h
  · apply select (d := 9*r^2) dvd_rfl
    rw [pow_two, Nat.mul_mod, Nat.mul_mod r r, h]
  · apply select (d := r^2) ⟨9, by ring⟩
    rw [pow_two, Nat.mul_mod, h]
  · apply select (d := r^2) ⟨9, by ring⟩
    rw [pow_two, Nat.mul_mod, h]
  · exact select (d := r) ⟨9*r, by ring⟩ h
  · apply select (d := 3*r) ⟨3*r, by ring⟩
    rw [Nat.mul_mod, h]

/-- In the sole surviving class modulo 420, failure at x=(p+14)/5 is
equivalent to every divisor of (p+14)/15 being one modulo fourteen. -/
theorem third_denominator_iff {p : ℕ} (hp : p.Prime) (hsize : 14 < p)
    (h420 : p%420=1) :
    (¬ ∃ y z, Represents p ((p+14)/5) y z) ↔
    ∀ r : ℕ, r ∣ (p+14)/15 → r%14=1 := by
  let x := (p+14)/5
  let w := (p+14)/15
  have h5 : 5*x=p+14 := by dsimp [x]; omega
  have hw : x=3*w := by dsimp [x,w]; omega
  constructor
  · intro hn r hr
    by_contra! h
    exact hn (third_of_divisor hsize h420 h5 hw hr h)
  · rintro half ⟨y,z,rep⟩
    have hp14 : p%14=1 := by omega
    have hx14 : x%14=3 := by omega
    have hA : (p*x)%14=3 := by rw [Nat.mul_mod,hp14,hx14]
    obtain ⟨d, _, hd, hm⟩ := factor_of_represents hp.pos (by decide : 0<14) h5 rep
    have hd11 : d%14=11 := by omega
    have pp : ∀ t, t ∣ p → t%14=1 := by
      intro t ht
      rcases (Nat.dvd_prime hp).mp ht with h|h
      · simp [h]
      · simpa [h] using hp14
    have pw := all_one_fourteen pp half
    rw [show (p*x)^2=9*((p*w)*(p*w)) by rw [hw]; ring] at hd
    obtain ⟨a,b,ha,hb,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hd
    rw [Nat.mul_mod,all_one_fourteen pw pw b hb] at hd11
    have ha9 := Nat.le_of_dvd (by decide : 0<9) ha
    omega

/-- Restricting the earlier residual family by the third-denominator test
preserves the original eventual existence problem. -/
theorem third_residual_iff :
    (∃ N : ℕ, ∀ p ≥ N, p.Prime →
      (p%420=1 ∨ p%420=121 ∨ p%420=181 ∨ p%420=361) → Sieve p →
      ∃ x y z, Represents p x y z) ↔
    (∃ N : ℕ, ∀ p ≥ N, p.Prime → Residual p →
      (∀ r : ℕ, r ∣ (p+14)/15 → r%14=1) → ∃ x y z, Represents p x y z) := by
  rw [residual_iff]
  constructor
  · rintro ⟨N,hN⟩
    exact ⟨N, fun p hp h r _ => hN p hp h r⟩
  · rintro ⟨N,hN⟩
    refine ⟨max N 15, ?_⟩
    intro p hp pp res
    have h1260 := res.1
    have h420 : p%420=1 := by omega
    by_contra hn
    apply hn (hN p (by omega) pp res ?_)
    apply (third_denominator_iff pp (by omega) h420).mp
    exact fun h => hn ⟨_, h⟩

#print axioms third_of_divisor
#print axioms third_denominator_iff
#print axioms third_residual_iff

end Erdos242Egyptian
