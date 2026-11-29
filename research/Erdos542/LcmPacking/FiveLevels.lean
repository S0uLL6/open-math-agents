module
public import Loss
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Algebra.BigOperators.Intervals

public section
open Finset
namespace Erdos542Packing

private def levelWeight (j : ℕ) : ℚ :=
  if j = 1 then 1 else if j = 2 then 1/2 else if j = 3 ∨ j = 4 then 1/6 else 0

private def weight (n m : ℕ) : ℚ := levelWeight (n / m) / m

private theorem weight_nonneg (n m : ℕ) : 0 ≤ weight n m := by
  unfold weight levelWeight
  split_ifs <;> positivity

private theorem local_coverage : ∀ j ∈ Icc 1 5,
    (1 : ℚ) ≤ ∑ k ∈ Icc 1 j, levelWeight (j/k) / k := by decide +kernel

private theorem paid (n a : ℕ) (hpos : 0 < a) (hle : a ≤ n) (hsix : n < 6*a) :
    (1 : ℚ) / a ≤ ∑ k ∈ Icc 1 (n/a), weight n (k*a) := by
  have hj : n / a ∈ Icc 1 5 := by
    apply mem_Icc.mpr
    have lo : 1 ≤ n / a := (Nat.le_div_iff_mul_le hpos).mpr (by simpa using hle)
    have hi : n / a < 6 := (Nat.div_lt_iff_lt_mul hpos).mpr hsix
    omega
  have hq : (0 : ℚ) < a := by exact_mod_cast hpos
  rw [div_le_iff₀ hq, sum_mul]
  apply (local_coverage _ hj).trans
  apply sum_le_sum
  intro k hk
  have hkq : (0 : ℚ) < k := by exact_mod_cast (mem_Icc.mp hk).1
  unfold weight
  rw [Nat.mul_comm k a, ← Nat.div_div_eq_div_mul, Nat.cast_mul]
  apply le_of_eq
  field_simp [ne_of_gt hq, ne_of_gt hkq]

theorem weighted_multiples (n a : ℕ) (hpos : 0 < a) (w : ℕ → ℚ) :
    (∑ k ∈ Icc 1 (n/a), w (k*a)) = ∑ m ∈ Icc 1 n, if a ∣ m then w m else 0 := by
  classical
  have he : (Icc 1 n).filter (a ∣ ·) = (Icc 1 (n/a)).image (· * a) := by
    ext m
    simp only [mem_filter, mem_Icc, mem_image]
    constructor
    · rintro ⟨⟨hm, hmn⟩, k, rfl⟩
      refine ⟨k, ⟨?_, (Nat.le_div_iff_mul_le hpos).mpr (by simpa [Nat.mul_comm] using hmn)⟩,
        Nat.mul_comm ..⟩
      by_contra! hk
      have : k=0 := by omega
      simp [this] at hm
    · rintro ⟨k, ⟨hk,hkn⟩, rfl⟩
      exact ⟨⟨Nat.mul_pos hk hpos,(Nat.le_div_iff_mul_le hpos).mp hkn⟩, dvd_mul_left a k⟩
  rw [← sum_filter, he, sum_image]
  intro x _ y _ h
  exact Nat.eq_of_mul_eq_mul_right hpos h

theorem demand_le_covered_weights {n : ℕ} (A : Finset ℕ) (hA : A ⊆ Icc 1 n)
    (sep : ∀ a ∈ A, ∀ c ∈ A, a ≠ c → n < a.lcm c)
    (w : ℕ → ℚ) (nonneg : ∀ m, 0 ≤ w m)
    (d : ℕ → ℚ) (covers : ∀ a ∈ A, d a ≤ ∑ k ∈ Icc 1 (n/a), w (k*a)) :
    (∑ a ∈ A, d a) ≤ ∑ m ∈ Icc 1 n, w m := by
  calc
    (∑ a ∈ A, d a) ≤
        ∑ a ∈ A, ∑ m ∈ Icc 1 n, if a ∣ m then w m else 0 := by
      apply sum_le_sum
      intro a ha
      have hmem := mem_Icc.mp (hA ha)
      rw [← weighted_multiples n a hmem.1]
      exact covers a ha
    _ ≤ _ := by
      rw [sum_comm]
      apply sum_le_sum
      intro m hm
      by_cases hx : ∃ a ∈ A, a ∣ m
      · obtain ⟨a,ha,hd⟩ := hx
        rw [sum_eq_single_of_mem a ha]
        · simp [hd]
        · intro c hc hca
          apply if_neg
          intro hcm
          exact (not_lt_of_ge ((Nat.le_of_dvd (mem_Icc.mp hm).1 (Nat.lcm_dvd hcm hd)).trans
            (mem_Icc.mp hm).2)) (sep c hc a ha hca)
      · have z : (∑ a ∈ A, if a ∣ m then w m else 0) = 0 := by
          apply sum_eq_zero
          intro a ha
          exact if_neg (fun hd => hx ⟨a,ha,hd⟩)
        rw [z]
        exact nonneg m

theorem sum_le_covered_weights {n : ℕ} (A : Finset ℕ) (hA : A ⊆ Icc 1 n)
    (sep : ∀ a ∈ A, ∀ c ∈ A, a ≠ c → n < a.lcm c)
    (w : ℕ → ℚ) (nonneg : ∀ m, 0 ≤ w m)
    (covers : ∀ a ∈ A, (1 : ℚ)/a ≤ ∑ k ∈ Icc 1 (n/a), w (k*a)) :
    (∑ a ∈ A, (1 : ℚ) / a) ≤ ∑ m ∈ Icc 1 n, w m :=
  demand_le_covered_weights A hA sep w nonneg (fun a => (1 : ℚ)/a) covers

private def cellCoefficient (i : ℕ) : ℚ :=
  if 30 ≤ i then 1 else if 20 ≤ i then 1/2 else if 12 ≤ i then 1/6 else 0

private def cell (n i : ℕ) : Finset ℕ :=
  Ioc ((i*n)/60) (((i+1)*n)/60)

private theorem cell_weight_sum (n i : ℕ) (hn : 0 < n)
    (hi : i < 60) :
    (∑ m ∈ cell n i, weight n m) ≤ (1 + 60/(n:ℚ)) * (cellCoefficient i / i) := by
  have hc : 0 ≤ cellCoefficient i := by unfold cellCoefficient; split_ifs <;> norm_num
  have hnq : (0 : ℚ) < n := by exact_mod_cast hn
  have hcard : (cell n i).card ≤ n/60 + 1 := by
    unfold cell
    rw [Nat.card_Ioc, Nat.add_mul, one_mul]
    omega
  have single (m : ℕ) (hm : m ∈ cell n i) :
      weight n m ≤ cellCoefficient i * 60 / ((i : ℚ) * n) := by
    have edge := mem_Ioc.mp hm
    have hpositive : 0 < m := by omega
    have lower : i*n < m*60 :=
      (Nat.div_lt_iff_lt_mul (by norm_num : 0 < 60)).mp edge.1
    have upper : m*60 ≤ (i+1)*n := (Nat.le_div_iff_mul_le (by norm_num : 0 < 60)).mp edge.2
    have hmn : m ≤ n := by
      have kk : i+1 ≤ 60 := by omega
      have := Nat.mul_le_mul_right n kk
      omega
    have jpos : 1 ≤ n / m := (Nat.le_div_iff_mul_le hpositive).mpr (by simpa using hmn)
    have hweight : levelWeight (n/m) ≤ cellCoefficient i := by
      by_cases h30 : 30 ≤ i
      · simp [cellCoefficient, h30, levelWeight]
        split_ifs <;> norm_num
      · have i30 : i + 1 ≤ 30 := by omega
        have l2 : 2 ≤ n/m := (Nat.le_div_iff_mul_le hpositive).mpr (by
          have := Nat.mul_le_mul_right n i30
          omega)
        by_cases h20 : 20 ≤ i
        · simp only [cellCoefficient, h30, h20, if_true, if_false, levelWeight, show n/m ≠ 1 by omega]
          split_ifs <;> norm_num
        · have i20 : i+1 ≤ 20 := by omega
          have l3 : 3 ≤ n/m := (Nat.le_div_iff_mul_le hpositive).mpr (by
            have := Nat.mul_le_mul_right n i20
            omega)
          by_cases h12 : 12 ≤ i
          · simp only [cellCoefficient, h30, h20, h12, if_true, if_false, levelWeight,
              show n/m ≠ 1 by omega, show n/m ≠ 2 by omega]
            split_ifs <;> norm_num
          · have i12 : i+1 ≤ 12 := by omega
            have l5 : 5 ≤ n/m := (Nat.le_div_iff_mul_le hpositive).mpr (by
              have := Nat.mul_le_mul_right n i12
              omega)
            simp [cellCoefficient, h30, h20, h12, levelWeight, show n/m ≠ 1 by omega,
              show n/m ≠ 2 by omega, show n/m ≠ 3 by omega, show n/m ≠ 4 by omega]
    have hmpos : (0 : ℚ) < m := by exact_mod_cast hpositive
    change levelWeight (n/m) / m ≤ _
    apply (div_le_div_of_nonneg_right hweight hmpos.le).trans
    by_cases hi0 : i = 0
    · subst i
      simp [cellCoefficient]
    have hiq : (0 : ℚ) < i := by exact_mod_cast Nat.pos_of_ne_zero hi0
    have hineq : (i : ℚ) * n ≤ (m : ℚ) * 60 := by exact_mod_cast lower.le
    rw [div_le_div_iff₀ hmpos (mul_pos hiq hnq)]
    nlinarith [mul_le_mul_of_nonneg_left hineq hc]
  have ih : 0 ≤ (cellCoefficient i * 60 / ((i : ℚ) * n)) := by positivity
  calc
    (∑ m ∈ cell n i, weight n m) ≤ ∑ _ ∈ cell n i, cellCoefficient i * 60 / ((i : ℚ) * n) :=
      sum_le_sum single
    _ ≤ ((n : ℚ)/60 + 1) * (cellCoefficient i * 60 / ((i : ℚ) * n)) := by
      rw [sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ ih
      have hc' : ((cell n i).card : ℚ) ≤ ((n/60 : ℕ) : ℚ) + 1 := by exact_mod_cast hcard
      have hn' : ((n/60 : ℕ) : ℚ) * 60 ≤ (n : ℚ) := by exact_mod_cast Nat.div_mul_le_self n 60
      linarith
    _ = _ := by
      by_cases hi0 : i = 0
      · subst i
        simp
      have hiq : (i : ℚ) ≠ 0 := by exact_mod_cast hi0
      field_simp [hiq, hnq.ne']

private theorem cells_partition (n : ℕ) (w : ℕ → ℚ) (K : ℕ) :
    ∑ i ∈ range K, ∑ m ∈ cell n i, w m = ∑ m ∈ Ioc 0 (K*n/60), w m := by
  induction K with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih]
    apply sum_Ioc_consecutive w (Nat.zero_le _)
    exact Nat.div_le_div_right (Nat.mul_le_mul_right n (Nat.le_succ _))

private theorem coefficient_bound :
    20060 * (∑ i ∈ range 60, cellCoefficient i / i) ≤ (20000 : ℚ) := by decide +kernel

/-- With no denominator at or below n/6, the five occupied multiplicity levels suffice. -/
theorem sixth_reciprocal {n : ℕ} (hn : 20000 ≤ n) (A : Finset ℕ) (hA : A ⊆ Icc 1 n)
    (sep : ∀ a ∈ A, ∀ c ∈ A, a ≠ c → n < a.lcm c) (hsix : ∀ a ∈ A, n < 6*a) :
    (∑ a ∈ A, (1 : ℚ) / a) ≤ 1 := by
  have hnp : 0 < n := by omega
  have hnq : (20000 : ℚ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℚ) < n := by exact_mod_cast hnp
  have f : (1 : ℚ) + 60/n ≤ 20060/20000 := by
    rw [show (20060 : ℚ)/20000 = 1 + 60/20000 by norm_num]
    apply add_le_add_right
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hnq
  have cn : 0 ≤ ∑ i ∈ range 60, cellCoefficient i / i := by
    apply sum_nonneg
    intro i hi
    unfold cellCoefficient
    split_ifs <;> positivity
  have k := cells_partition n (weight n) 60
  have hinterval : Icc 1 n = Ioc 0 n := by ext i; simp only [mem_Icc,mem_Ioc]; omega
  rw [show 60*n/60 = n by omega, ← hinterval] at k
  calc
    _ ≤ ∑ m ∈ Icc 1 n, weight n m := sum_le_covered_weights A hA sep (weight n) (weight_nonneg n) (fun a ha =>
      paid n a (mem_Icc.mp (hA ha)).1 (mem_Icc.mp (hA ha)).2 (hsix a ha))
    _ = ∑ i ∈ range 60, ∑ m ∈ cell n i, weight n m := k.symm
    _ ≤ ∑ i ∈ range 60, (1 + 60/(n:ℚ)) * (cellCoefficient i / i) :=
      sum_le_sum (fun i hi => cell_weight_sum n i hnp (mem_range.mp hi))
    _ = (1 + 60/(n:ℚ)) * ∑ i ∈ range 60, cellCoefficient i / i := (mul_sum ..).symm
    _ ≤ _ := (mul_le_mul_of_nonneg_right f cn).trans (by
      have := coefficient_bound
      linarith)

/-- The fractional-loss statement on the same infinite family. -/
theorem sixth_loss {n : ℕ} (hn : 20000 ≤ n) (A : Finset ℕ) (hA : A ⊆ Icc 1 n)
    (sep : ∀ a ∈ A, ∀ c ∈ A, a ≠ c → n < a.lcm c) (hsix : ∀ a ∈ A, n < 6*a) :
    ∑ a ∈ A, ((n % a : ℕ) : ℚ) / a ≤
      (((Icc 1 n).filter (fun m => ∀ a ∈ A, ¬ a ∣ m)).card : ℚ) :=
  loss_of_sum_le_one A hA sep (sixth_reciprocal hn A hA sep hsix)

/-- Above the cutoff, a counterexample with every a² > n must reach
the interval between the square root of n and n/6. -/
theorem sixth_obstruction {n : ℕ} (hn : 20000 ≤ n) (A : Finset ℕ) (hA : A ⊆ Icc 1 n)
    (sep : ∀ a ∈ A, ∀ c ∈ A, a ≠ c → n < a.lcm c) (large : ∀ a ∈ A, n < a*a)
    (failure : (((Icc 1 n).filter (fun m => ∀ a ∈ A, ¬ a ∣ m)).card : ℚ) <
      ∑ a ∈ A, ((n % a : ℕ) : ℚ) / a) :
    ∃ a ∈ A, n < a*a ∧ 6*a ≤ n := by
  by_contra! h
  exact (not_lt_of_ge (sixth_loss hn A hA sep (fun a ha => by
    have := h a ha (large a ha)
    omega))) failure

#print axioms sixth_reciprocal
#print axioms sixth_loss
#print axioms sixth_obstruction
end Erdos542Packing
