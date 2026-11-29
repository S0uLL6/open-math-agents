module

public import Mathlib.NumberTheory.Bertrand
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Data.Nat.Prime.Factorial
public import Mathlib.Algebra.BigOperators.Group.List.Lemmas

public section

/-! The largest prime in a product of factorials can be counted exactly by
counting those factorials that contain it. -/

namespace Erdos373LargestPrime

/-- Every index lies below twice any prime bounding all prime factors of the product. -/
theorem index_below_twice {p : ℕ} (hp : p.Prime) (l : List ℕ)
    (hmax : ∀ q : ℕ, q.Prime → q ∣ (l.map Nat.factorial).prod → q ≤ p)
    {a : ℕ} (ha : a ∈ l) : a < 2 * p := by
  obtain ⟨q, hq, hpq, hqp⟩ := Nat.bertrand p hp.ne_zero
  by_contra! hlarge
  have hd : q ∣ a.factorial := hq.dvd_factorial.mpr (hqp.trans hlarge)
  have hmem : a.factorial ∈ l.map Nat.factorial := List.mem_map.mpr ⟨a, ha, rfl⟩
  exact (Nat.not_le_of_gt hpq) (hmax q hq (hd.trans (List.dvd_prod hmem)))

private theorem valuation_below_twice {p a : ℕ} (hp : p.Prime) (ha : a < 2*p) :
    padicValNat p a.factorial = if p ≤ a then 1 else 0 := by
  let : Fact p.Prime := ⟨hp⟩
  have hv := padicValNat_factorial_mul (p := p) (a/p)
  rw [padicValNat_mul_div_factorial] at hv
  by_cases hpa : p ≤ a
  · have hl : 1 ≤ a / p := (Nat.le_div_iff_mul_le hp.pos).mpr (by simpa using hpa)
    have hu : a / p < 2 := (Nat.div_lt_iff_lt_mul hp.pos).mpr ha
    simpa [hpa, show a / p = 1 by omega] using hv
  · simpa [hpa, Nat.div_eq_of_lt (by omega : a < p)] using hv

private theorem product_bound {p : ℕ} (hp : p.Prime) (l : List ℕ)
    (hsmall : ∀ a ∈ l, a < 2*p) :
    p.factorial ^ padicValNat p (l.map Nat.factorial).prod ∣ (l.map Nat.factorial).prod := by
  let : Fact p.Prime := ⟨hp⟩
  induction l with
  | nil => simp
  | cons a l ih =>
    have hl := ih (fun b hb => hsmall b (List.mem_cons_of_mem _ hb))
    have ha := valuation_below_twice hp (hsmall a List.mem_cons_self)
    have hd : p.factorial ^ padicValNat p a.factorial ∣ a.factorial := by
      rw [ha]
      by_cases hpa : p ≤ a
      · simpa [hpa] using Nat.factorial_dvd_factorial hpa
      · simp [hpa]
    have hpos : 0 < (l.map Nat.factorial).prod := List.prod_pos (by
      intro x hx
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp hx
      exact Nat.factorial_pos b)
    change p.factorial ^ padicValNat p (a.factorial * (l.map Nat.factorial).prod) ∣
      a.factorial * (l.map Nat.factorial).prod
    rw [padicValNat.mul (Nat.factorial_ne_zero a) hpos.ne', pow_add]
    exact Nat.mul_dvd_mul hd hl

/-- If p bounds all prime divisors, the entire p-adic exponent of the product
can be charged once to p! for every occurrence of p. -/
theorem factorial_pow_largest_primeVal {p : ℕ} (hp : p.Prime) (l : List ℕ)
    (hmax : ∀ q : ℕ, q.Prime → q ∣ (l.map Nat.factorial).prod → q ≤ p) :
    p.factorial ^ padicValNat p (l.map Nat.factorial).prod ∣ (l.map Nat.factorial).prod :=
  product_bound hp l (fun _ ha => index_below_twice hp l hmax ha)

/-- At the upper end of the prime support, the valuation counts exactly those
indices reaching p. -/
theorem primeVal_eq_number_of_high_indices {p : ℕ} (hp : p.Prime) (l : List ℕ)
    (hmax : ∀ q : ℕ, q.Prime → q ∣ (l.map Nat.factorial).prod → q ≤ p) :
    padicValNat p (l.map Nat.factorial).prod = l.countP (fun a => p ≤ a) := by
  let : Fact p.Prime := ⟨hp⟩
  induction l with
  | nil => simp
  | cons a l ih =>
    have htail : ∀ q : ℕ, q.Prime → q ∣ (l.map Nat.factorial).prod → q ≤ p :=
      fun q hq hd => hmax q hq (dvd_mul_of_dvd_right hd a.factorial)
    have hv := valuation_below_twice hp (index_below_twice hp (a::l) hmax List.mem_cons_self)
    have hpos : 0 < (l.map Nat.factorial).prod := List.prod_pos (by
      intro x hx
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp hx
      exact Nat.factorial_pos b)
    change padicValNat p (a.factorial * (l.map Nat.factorial).prod) = _
    rw [padicValNat.mul (Nat.factorial_ne_zero a) hpos.ne', hv, ih htail, List.countP_cons]
    simp [Nat.add_comm]

/-- A repeated largest prime forces the square of its factorial. -/
theorem factorial_square_dvd_of_largest_prime_square {p m : ℕ} (hp : p.Prime)
    (hm : m ≠ 0) (hrep : p^2 ∣ m)
    (hmax : ∀ q : ℕ, q.Prime → q ∣ m → q ≤ p) (l : List ℕ)
    (hprod : m = (l.map Nat.factorial).prod) : p.factorial ^ 2 ∣ m := by
  let : Fact p.Prime := ⟨hp⟩
  have he : 2 ≤ padicValNat p m := (padicValNat_dvd_iff_le hm).mp hrep
  have hbound : p.factorial ^ padicValNat p m ∣ m := by
    rw [hprod] at hmax ⊢
    exact factorial_pow_largest_primeVal hp l hmax
  exact (pow_dvd_pow p.factorial he).trans hbound

end Erdos373LargestPrime
