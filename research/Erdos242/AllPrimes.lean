module
public import GeneralCriterion
public import Residual
public import Mathlib.Order.Filter.AtTopBot.Basic
public section

namespace Erdos242Egyptian

/-- The divisor construction from the accepted ancestor reduction, specialized
to numerator five. It has to be restated here because that lemma is private. -/
private theorem from_failed_sieve {p : ℕ} (neg : ¬Sieve p) :
    ∃ x y z, Represents p x y z := by
  unfold Sieve at neg
  push Not at neg
  obtain ⟨q,hq,hqp,⟨d,hd⟩,⟨c,hc⟩⟩ := neg
  have cpos : 0<c := by omega
  have dlarge : 1<d := by
    by_contra! h
    have bound := Nat.mul_le_mul_left q h
    omega
  have dsmall : d<p := by
    have bound := Nat.mul_le_mul_right d hq
    omega
  have ppos : 0<p := by omega
  have psmall : p<d*p := by simpa using Nat.mul_lt_mul_of_pos_right dlarge ppos
  refine ⟨d*c,p*c,d*p*c,Nat.mul_pos (by omega) cpos,
    Nat.mul_lt_mul_of_pos_right dsmall cpos,Nat.mul_lt_mul_of_pos_right psmall cpos,?_⟩
  have he1 : (q:ℚ)+1=5*c := by exact_mod_cast hc
  have he2 : (p:ℚ)+1=q*d := by exact_mod_cast hd
  have cn : (c:ℚ)≠0 := by exact_mod_cast (Nat.ne_of_gt cpos)
  have dn : (d:ℚ)≠0 := by exact_mod_cast (show d≠0 by omega)
  have pn : (p:ℚ)≠0 := by exact_mod_cast (Nat.ne_of_gt ppos)
  push_cast
  field_simp
  linear_combination -(d:ℚ)*he1-he2

private theorem unit_factor {p x m : ℕ} (hs : 10<p) (hm : 0<m) (hp : m<p)
    (h5 : 5*x=p+m) (div : m ∣ p*x+1) : ∃ x y z, Represents p x y z := by
  have hx : 0<x := by omega
  have big : 1 < p*x := by
    have := Nat.mul_le_mul_left p (show 1≤x by omega)
    omega
  have pair : m ∣ p*x+(p*x)^2 := by
    rw [show p*x+(p*x)^2=p*x*(p*x+1) by ring]
    exact dvd_mul_of_dvd_right div _
  exact ⟨x,factor_pair (d:=1) (e:=(p*x)^2) hm hp hx h5 big (by ring) div pair⟩

private theorem residues_61_241 {p : ℕ} (hp : 420<p) (res : p%420=61 ∨ p%420=241) :
    ∃ x y z, Represents p x y z := by
  let x := (p+14)/5
  have h5 : 5*x=p+14 := by dsimp[x]; rcases res with h|h <;> omega
  rcases res with h|h
  · let w := (p+14)/15
    have hw : x=3*w := by dsimp[x,w]; omega
    have hp14 : p%14=5 := by omega
    have hx14 : x%14=1 := by omega
    have hw14 : w%14=5 := by dsimp[w]; omega
    have ha : (p*x)%14=5 := by rw [Nat.mul_mod,hp14,hx14]
    have hb : (p*w)%14=11 := by rw [Nat.mul_mod,hp14,hw14]
    have he : ((p*w)^2)%14=9 := by rw [Nat.pow_mod,hb]
    have large : 9<p*x := by
      have := Nat.mul_le_mul_left p (show 1≤x by omega); omega
    exact ⟨x,factor_pair (m:=14) (d:=9) (e:=(p*w)^2) (by decide) (by omega)
      (by omega) h5 large (by rw [hw]; ring) (by omega) (by omega)⟩
  · have hp14 : p%14=3 := by omega
    have hx14 : x%14=9 := by omega
    have ha : (p*x)%14=13 := by rw [Nat.mul_mod,hp14,hx14]
    exact unit_factor (by omega) (by decide : 0<14) (by omega) h5 (by omega)

private theorem remaining_residues {p : ℕ} (h5 : p%5=1) (h4 : p%4=1) (h3 : p%3=1)
    (h7 : ¬7∣p) :
    p%420=1 ∨ p%420=121 ∨ p%420=181 ∨ p%420=361 ∨ p%420=61 ∨ p%420=241 := by
  have hr : p%60=1 := by omega
  have reduced : (p%420)%60=1 := (Nat.mod_mod_of_dvd p (by decide : 60∣420)).trans hr
  have hm7 : (p%420)%7=p%7 := Nat.mod_mod_of_dvd p (by decide : 7∣420)
  have skip : p%420≠301 := by intro h; rw [h] at hm7; omega
  omega

set_option maxHeartbeats 2000000 in
/-- Every prime above 420 either has a representation or satisfies the
four residues and the divisor sieve in the registered target. -/
theorem covers_all_primes {p : ℕ} (pp : p.Prime) (hp : 420<p) :
    (∃ x y z, Represents p x y z) ∨
      (p%420=1 ∨ p%420=121 ∨ p%420=181 ∨ p%420=361) ∧ Sieve p := by
  by_cases hs : Sieve p
  · have avoid {q : ℕ} (pq : q.Prime) (hlt : q<p) : ¬q ∣ p := by
      intro hd
      have equal := (Nat.prime_dvd_prime_iff_eq pq pp).mp hd
      omega
    have not2 := avoid (q:=2) (by decide) (by omega)
    have not3 := avoid (q:=3) (by decide) (by omega)
    have not5 := avoid (q:=5) (by decide) (by omega)
    have not7 := avoid (q:=7) (by decide) (by omega)
    have odd : p%2=1 := by omega
    have p5 : p%5=1 ∨ p%5=2 ∨ p%5=3 ∨ p%5=4 := by omega
    rcases p5 with a|a|a|a
    · have p4 : p%4=1 := by
        by_contra! h
        exact hs 4 (by decide) (by omega) (by omega) (by decide)
      have hf := (sieve_iff_half_divisors (v:=(p+1)/2) (by omega) (by omega)).mp hs
      have p3 : p%3=1 := by
        by_contra! h
        have hh := hf 3 (by omega)
        omega
      have hr : p%420=1 ∨ p%420=121 ∨ p%420=181 ∨ p%420=361 ∨
          p%420=61 ∨ p%420=241 := remaining_residues a p4 p3 not7
      rcases hr with h|h|h|h|h
      · exact Or.inr ⟨Or.inl h,hs⟩
      · exact Or.inr ⟨Or.inr (Or.inl h),hs⟩
      · exact Or.inr ⟨Or.inr (Or.inr (Or.inl h)),hs⟩
      · exact Or.inr ⟨Or.inr (Or.inr (Or.inr h)),hs⟩
      · exact Or.inl (residues_61_241 hp h)
    · let x := (p+3)/5
      have h5 : 5*x=p+3 := by dsimp[x]; omega
      have r : p%3=1 ∨ p%3=2 := by omega
      have ha : (p*x)%3=2 := by
        rcases r with r|r
        · have hx : x%3=2 := by omega
          rw [Nat.mul_mod,r,hx]
        · have hx : x%3=1 := by omega
          rw [Nat.mul_mod,r,hx]
      exact Or.inl (unit_factor (by omega) (by decide : 0<3) (by omega) h5 (by omega))
    · let x := (p+2)/5
      have h5 : 5*x=p+2 := by dsimp[x]; omega
      have hx : x%2=1 := by omega
      have ha : (p*x)%2=1 := by rw [Nat.mul_mod,odd,hx]
      exact Or.inl (unit_factor (by omega) (by decide : 0<2) (by omega) h5 (by omega))
    · have h5 : 5*((p+1)/5)=p+1 := by omega
      exact Or.inl (unit_factor (by omega) (by decide : 0<1) (by omega) h5 (one_dvd _))
  · exact Or.inl (from_failed_sieve hs)

/-- Solving this exact registered step is equivalent to producing three
distinct unit fractions for every sufficiently large prime denominator. -/
theorem all_primes_iff_registered :
    (∃ N : ℕ, ∀ p ≥ N, p.Prime → ∃ x y z, Represents p x y z) ↔
    (∃ N : ℕ, ∀ p ≥ N, p.Prime →
      (p%420=1 ∨ p%420=121 ∨ p%420=181 ∨ p%420=361) → Sieve p →
      ∃ x y z, Represents p x y z) := by
  constructor
  · rintro ⟨N,hN⟩
    exact ⟨N,fun p hp pp _ _ => hN p hp pp⟩
  · rintro ⟨N,hN⟩
    refine ⟨max N 421,?_⟩
    intro p hp pp
    rcases covers_all_primes pp (by omega) with h|⟨res,hs⟩
    · exact h
    · exact hN p (by omega) pp res hs

open Filter

/-- The left-hand side is the literal registered proposition. -/
theorem exact_registered_iff_sierpinski_primes :
    (∀ᶠ p : ℕ in atTop, p.Prime →
      (p%420=1 ∨ p%420=121 ∨ p%420=181 ∨ p%420=361) →
      (∀ q : ℕ, 2≤q → q≤p → q ∣ p+1 → ¬5 ∣ q+1) →
      ∃ x y z : ℕ, 1≤x ∧ x<y ∧ y<z ∧ (5/p : ℚ)=1/x+1/y+1/z) ↔
    (∀ᶠ p : ℕ in atTop, p.Prime →
      ∃ x y z : ℕ, 1≤x ∧ x<y ∧ y<z ∧ (5/p : ℚ)=1/x+1/y+1/z) := by
  rw [eventually_atTop,eventually_atTop]
  exact all_primes_iff_registered.symm

#print axioms exact_registered_iff_sierpinski_primes
#print axioms covers_all_primes
#print axioms all_primes_iff_registered

end Erdos242Egyptian
