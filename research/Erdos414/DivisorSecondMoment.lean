module

public import OrbitWidth
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

public section

open Finset

namespace Erdos414.OrbitWidth

abbrev dyadicLevels (X : ℕ) := Nat.log 2 X + 1

private def encodePair (p : ℕ × ℕ) : ℕ × ℕ × ℕ :=
  let g := p.1.gcd p.2
  (g, p.1/g, p.2/g)

private theorem encoding_injective : Function.Injective encodePair := by
  let recover (q : ℕ × ℕ × ℕ) := (q.1*q.2.1, q.1*q.2.2)
  apply Function.LeftInverse.injective (g := recover)
  rintro ⟨a, b⟩
  exact Prod.ext (Nat.mul_div_cancel' (Nat.gcd_dvd_left a b))
    (Nat.mul_div_cancel' (Nat.gcd_dvd_right a b))

private def factorProduct (q : ℕ × ℕ × ℕ) := q.1*q.2.1*q.2.2

private theorem divisor_pairs {x X : ℕ} (hx : x ∈ Icc 1 X) :
    x.divisors.card ^ 2 ≤
      (((Icc 1 X) ×ˢ ((Icc 1 X) ×ˢ (Icc 1 X))).filter (fun q => factorProduct q ∣ x)).card := by
  let S := Icc 1 X
  have maps (p : ℕ × ℕ) (hp : p ∈ x.divisors ×ˢ x.divisors) :
      encodePair p ∈ (S ×ˢ (S ×ˢ S)).filter (fun q => factorProduct q ∣ x) := by
    obtain ⟨a,b⟩ := p
    obtain ⟨ha, hb⟩ := mem_product.mp hp
    have hA := Nat.dvd_of_mem_divisors ha
    have hB := Nat.dvd_of_mem_divisors hb
    have xx := mem_Icc.mp hx
    have ap := Nat.pos_of_dvd_of_pos hA xx.1
    have bp := Nat.pos_of_dvd_of_pos hB xx.1
    have ax := (Nat.le_of_dvd xx.1 hA).trans xx.2
    have bx := (Nat.le_of_dvd xx.1 hB).trans xx.2
    let g := a.gcd b
    have gp : 0 < g := Nat.gcd_pos_of_pos_left b ap
    have ga : g ≤ a := Nat.le_of_dvd ap (Nat.gcd_dvd_left a b)
    have gb : g ≤ b := Nat.le_of_dvd bp (Nat.gcd_dvd_right a b)
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨gp, ga.trans ax⟩,
      mem_product.mpr ⟨mem_Icc.mpr ⟨Nat.div_pos ga gp, (Nat.div_le_self a g).trans ax⟩,
        mem_Icc.mpr ⟨Nat.div_pos gb gp, (Nat.div_le_self b g).trans bx⟩⟩⟩, ?_⟩
    change (g * (a/g)) * (b/g) ∣ x
    rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left a b), ← Nat.mul_div_assoc a (Nat.gcd_dvd_right a b)]
    exact Nat.lcm_dvd hA hB
  have bound := card_le_card_of_injOn encodePair (s := x.divisors ×ˢ x.divisors)
    (t := (S ×ˢ (S ×ˢ S)).filter (fun q => factorProduct q ∣ x)) maps encoding_injective.injOn
  simpa only [card_product, pow_two, S] using bound

private theorem quotient_sum (t X : ℕ) :
    ∑ d ∈ Icc 1 X, t/d ≤ (dyadicLevels X)*t := by
  apply le_trans _ (block_sum t (dyadicLevels X))
  apply sum_le_sum_of_subset
  intro d hd
  have h := mem_Icc.mp hd
  exact mem_Ico.mpr ⟨h.1, h.2.trans_lt (Nat.lt_pow_succ_log_self (by decide) X)⟩

/-- An explicit, elementary upper bound for the sum of squared divisor counts.
A pair of divisors encodes three positive integers whose product is their lcm. -/
theorem divisor_second_moment (X : ℕ) :
    ∑ x ∈ Icc 1 X, x.divisors.card^2 ≤ X * (dyadicLevels X)^3 := by
  classical
  let S := Icc 1 X
  let triples := S ×ˢ (S ×ˢ S)
  let L := dyadicLevels X
  have bound₂ (z : ℕ) : ∑ u ∈ S, ∑ v ∈ S, z/u/v ≤ L * (L*z) := by
    calc
      _ ≤ ∑ u ∈ S, L*(z/u) := sum_le_sum (fun u _ => quotient_sum (z/u) X)
      _ = L*(∑ u ∈ S, z/u) := (mul_sum ..).symm
      _ ≤ _ := Nat.mul_le_mul_left _ (quotient_sum z X)
  calc
    _ ≤ ∑ x ∈ S, (triples.filter (fun q => factorProduct q ∣ x)).card :=
      sum_le_sum (fun x hx => divisor_pairs hx)
    _ = ∑ q ∈ triples, (S.filter (fun x => factorProduct q ∣ x)).card := by
      simp only [card_filter]
      rw [sum_comm]
    _ = ∑ q ∈ triples, X/(factorProduct q) := by
      apply sum_congr rfl
      intro q hq
      obtain ⟨hg, hu, hv⟩ := (show q.1 ∈ S ∧ q.2.1 ∈ S ∧ q.2.2 ∈ S by
        simpa only [triples, mem_product] using hq)
      exact count_multiples X _ (Nat.mul_pos (Nat.mul_pos (mem_Icc.mp hg).1 (mem_Icc.mp hu).1)
        (mem_Icc.mp hv).1)
    _ = ∑ g ∈ S, ∑ u ∈ S, ∑ v ∈ S, X/g/u/v := by
      simp only [triples, sum_product, factorProduct, Nat.div_div_eq_div_mul, Nat.mul_assoc]
    _ ≤ ∑ g ∈ S, L*(L*(X/g)) := sum_le_sum (fun g _ => bound₂ (X/g))
    _ = L*(L*∑ g ∈ S, X/g) := by rw [mul_sum, mul_sum]
    _ ≤ L*(L*(L*X)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (quotient_sum X X))
    _ = _ := by simp [L, pow_succ, Nat.mul_comm, Nat.mul_left_comm]

/-- Cauchy–Schwarz specialized to any proposed set of unmerged starts. -/
theorem subset_divisor_mass_sq (X : ℕ) (U : Finset ℕ) (hu : U ⊆ Icc 1 X) :
    (∑ x ∈ U, x.divisors.card)^2 ≤ U.card * (X * (dyadicLevels X)^3) := by
  have cs := sum_mul_sq_le_sq_mul_sq U (fun _ => (1 : ℕ)) (fun x => x.divisors.card)
  have upper := (sum_le_sum_of_subset (f := fun x : ℕ => x.divisors.card^2) hu).trans
    (divisor_second_moment X)
  exact (show (∑ x ∈ U, x.divisors.card)^2 ≤ U.card * ∑ x ∈ U, x.divisors.card^2 by
    simpa using cs).trans (Nat.mul_le_mul_left _ upper)

#print axioms divisor_second_moment
#print axioms subset_divisor_mass_sq

end Erdos414.OrbitWidth
