module
public import TenLevels
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Data.Nat.Sqrt

public section
open Finset
namespace Erdos542Packing.OddTail

open TenLevels

private def cut (j i : ℕ) := Ioc (i*j/24) ((i+1)*j/24)

private def lowerWeight (i : ℕ) : ℚ :=
  if 12 ≤ i then 4/3 else if 8 ≤ i then 1/3 else 0

private theorem lower_nonneg (i : ℕ) : 0 ≤ lowerWeight i := by
  unfold lowerWeight
  split_ifs <;> norm_num

private theorem sum_cuts (j K : ℕ) (f : ℕ → ℚ) :
    ∑ i ∈ range K, ∑ h ∈ cut j i, f h = ∑ h ∈ Ioc 0 (K*j/24), f h := by
  induction K with
  | zero => simp
  | succ i ih =>
    rw [sum_range_succ, ih]
    apply sum_Ioc_consecutive f (Nat.zero_le _)
    exact Nat.div_le_div_right (Nat.mul_le_mul_right j (Nat.le_succ _))

private theorem atomic (j i h : ℕ) (hj : 0<j) (hi : i<24) (hm : h∈cut j i) :
    24 * lowerWeight i / (((i:ℚ)+1)*j) ≤ cp (j/h) 0 / h := by
  have e := mem_Ioc.mp hm
  have hp : 0<h := by omega
  have lo : i*j < h*24 := (Nat.div_lt_iff_lt_mul (by decide : 0<24)).mp e.1
  have hi' : h*24 ≤ (i+1)*j := (Nat.le_div_iff_mul_le (by decide : 0<24)).mp e.2
  have hhj : h ≤ j := by
    have := Nat.mul_le_mul_right j (show i+1≤24 by omega)
    omega
  have coeff : lowerWeight i ≤ cp (j/h) 0 := by
    by_cases h12 : 12 ≤ i
    · have two : j/h<2 := (Nat.div_lt_iff_lt_mul hp).mpr (by
        have := Nat.mul_le_mul_right j h12
        omega)
      have one : 1 ≤ j/h := (Nat.le_div_iff_mul_le hp).mpr (by simpa using hhj)
      have qone : j/h=1 := by omega
      simp [lowerWeight,h12,cp,qone]
    · by_cases h8 : 8 ≤ i
      · have three : j/h<3 := (Nat.div_lt_iff_lt_mul hp).mpr (by
          have := Nat.mul_le_mul_right j h8
          omega)
        have two : 2 ≤ j/h := (Nat.le_div_iff_mul_le hp).mpr (by
          have := Nat.mul_le_mul_right j (show i+1≤12 by omega)
          omega)
        have two' : j/h=2 := by omega
        simp [lowerWeight,h12,h8,cp,two']
      · simp only [lowerWeight,h12,h8,if_false]
        simp only [cp,if_true]
        split_ifs <;> norm_num
  have ih : (0:ℚ)<(i:ℚ)+1 := by positivity
  have hpq : (0:ℚ)<h := by exact_mod_cast hp
  have hjq : (0:ℚ)<j := by exact_mod_cast hj
  have hu : (h:ℚ)*24 ≤ ((i:ℚ)+1)*j := by exact_mod_cast hi'
  apply (le_trans _ (div_le_div_of_nonneg_right coeff hpq.le))
  rw [div_le_div_iff₀ (mul_pos ih hjq) hpq]
  nlinarith [mul_le_mul_of_nonneg_left hu (lower_nonneg i)]

private def unitCharge (i : ℕ) : ℚ := 24*lowerWeight i/((i:ℚ)+1)

private def estimate (j : ℕ) : ℚ :=
  ∑ i ∈ range 24, ((cut j i).card : ℚ)*unitCharge i

private theorem cut_step (j i : ℕ) : (cut (j+24) i).card = (cut j i).card + 1 := by
  have h : i*j/24 ≤ (i+1)*j/24 := Nat.div_le_div_right (Nat.mul_le_mul_right j (Nat.le_succ _))
  simp only [cut, Nat.card_Ioc, Nat.mul_add]
  omega

private theorem estimate_step (j : ℕ) :
    estimate (j+24) = estimate j + ∑ i ∈ range 24, unitCharge i := by
  unfold estimate
  simp_rw [cut_step,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
  exact sum_add_distrib

private theorem slope : (24 : ℚ) ≤ ∑ i ∈ range 24, unitCharge i := by decide +kernel
private theorem initial : ∀ j ∈ Icc (19:ℕ) 42, (j : ℚ) ≤ estimate j := by decide +kernel
private theorem small : ∀ j ∈ Icc 1 18, (1 : ℚ) ≤ ∑ h ∈ Icc 1 j, cp (j/h) 0 / h := by decide +kernel

private theorem estimate_ge (j : ℕ) (hj : 19≤j) : (j:ℚ) ≤ estimate j := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases low : j≤42
    · exact initial _ (mem_Icc.mpr ⟨hj,low⟩)
    · have step := ih (j-24) (by omega) (by omega)
      have he : (j-24)+24=j := by omega
      have step' := estimate_step (j-24)
      rw [he] at step'
      have jq : ((j-24:ℕ):ℚ)+24=j := by exact_mod_cast he
      linarith [slope]

/-- Every even denominator is charged in full, regardless of its number of multiples. -/
theorem even_rows (j : ℕ) (hj : 0<j) : 1 ≤ ∑ h ∈ Icc 1 j, cp (j/h) 0 / h := by
  by_cases sm : j≤18
  · exact small _ (mem_Icc.mpr ⟨hj,sm⟩)
  have hjq : (0:ℚ)<j := by exact_mod_cast hj
  have all := sum_cuts j 24 (fun h => cp (j/h) 0 / h)
  have intv : Icc 1 j = Ioc 0 j := by ext h; simp only [mem_Icc,mem_Ioc]; omega
  rw [show 24*j/24=j by omega,← intv] at all
  calc
    (1:ℚ) ≤ estimate j / j := (le_div_iff₀ hjq).mpr (by simpa using estimate_ge j (by omega))
    _ = ∑ i ∈ range 24, ((cut j i).card:ℚ)*(unitCharge i/j) := by
      simp only [estimate, div_eq_mul_inv, sum_mul, mul_assoc]
    _ ≤ ∑ i ∈ range 24, ∑ h ∈ cut j i, cp (j/h) 0 / h := by
      apply sum_le_sum
      intro i hi
      rw [← nsmul_eq_mul,← sum_const]
      apply sum_le_sum
      intro h hh
      simpa only [unitCharge, div_div] using atomic j i h hj (mem_range.mp hi) hh
    _ = _ := all

private theorem three_quarter_rows (j r : ℕ) (hj : 0<j) :
    (3/4:ℚ) ≤ ∑ h ∈ Icc 1 j, cp (j/h) ((h*r)%2) / h := by
  calc
    (3/4:ℚ) ≤ (3/4:ℚ)*(∑ h ∈ Icc 1 j, cp (j/h) 0 / h) := by
      simpa using mul_le_mul_of_nonneg_left (even_rows j hj) (by norm_num : (0:ℚ)≤3/4)
    _ = ∑ h ∈ Icc 1 j, (3/4:ℚ)*(cp (j/h) 0/h) := mul_sum ..
    _ ≤ _ := by
      apply sum_le_sum
      intro h _
      rw [← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ (by positivity)
      simp only [cp,if_true]
      split_ifs <;> norm_num

private theorem pay {n a : ℕ} (ha : 0<a) {d : ℚ}
    (coverage : d ≤ ∑ k ∈ Icc 1 (n/a), cp ((n/a)/k) ((k*(a%2))%2) / k) :
    d/a ≤ ∑ k ∈ Icc 1 (n/a), w n (k*a) := by
  have hq : (0:ℚ)<a := by exact_mod_cast ha
  rw [div_le_iff₀ hq,sum_mul]
  apply coverage.trans
  apply sum_le_sum
  intro k hk
  have hkq : (0 : ℚ) < k := by exact_mod_cast (mem_Icc.mp hk).1
  have residue : (k*(a%2))%2 = (k*a)%2 := by
    rw [Nat.mul_mod k (a%2), Nat.mod_mod, ← Nat.mul_mod]
  unfold w
  rw [residue, show n/(k*a) = (n/a)/k by rw [Nat.div_div_eq_div_mul, Nat.mul_comm], Nat.cast_mul]
  apply le_of_eq
  field_simp [ne_of_gt hq, ne_of_gt hkq]

/-- The uncovered part of the reciprocal sum can only come from small odd denominators. -/
theorem reciprocal_tail {n : ℕ} (hn : 1000000 ≤ n) (A : Finset ℕ) (hA : A ⊆ Icc 1 n)
    (sep : ∀ a ∈ A, ∀ c ∈ A, a ≠ c → n < a.lcm c) :
    (∑ a ∈ A, (1:ℚ)/a) ≤ 3999/4000 +
      (∑ a ∈ A.filter (fun a => a%2=1 ∧ 11*a≤n), (1:ℚ)/a)/4 := by
  let d (a : ℕ) : ℚ := if a%2=1 ∧ 11*a≤n then (3/4:ℚ)/a else 1/a
  have cover (a : ℕ) (ha : a∈A) : d a ≤ ∑ k ∈ Icc 1 (n/a), w n (k*a) := by
    obtain ⟨hp,hle⟩ := mem_Icc.mp (hA ha)
    have hj : 1 ≤ n/a := (Nat.le_div_iff_mul_le hp).mpr (by simpa using hle)
    dsimp [d]
    split_ifs with bad
    · exact pay hp (three_quarter_rows (n/a) (a%2) hj)
    · by_cases sm : n<11*a
      · exact paid n a hp hle sm
      · have he : a%2=0 := by omega
        apply pay hp
        simpa [he] using even_rows (n/a) hj
  have upper := (demand_le_covered_weights A hA sep (w n) (w_nonneg n) d cover).trans (weight_budget hn)
  have identity : (∑ a ∈ A, (1:ℚ)/a) =
      (∑ a ∈ A, d a) + (∑ a ∈ A.filter (fun a => a%2=1 ∧ 11*a≤n), (1:ℚ)/a)/4 := by
    rw [sum_filter, div_eq_mul_inv, sum_mul, ← sum_add_distrib]
    apply sum_congr rfl
    intro a ha
    dsimp [d]
    split_ifs <;> ring
  linarith

/-- A counterexample must spend more than 1/1000 in distinct odd denominators at most n/11. -/
theorem odd_tail_obstruction {n : ℕ} (hn : 1000000 ≤ n) (A : Finset ℕ) (hA : A ⊆ Icc 1 n)
    (sep : ∀ a ∈ A, ∀ c ∈ A, a ≠ c → n < a.lcm c)
    (failure : (((Icc 1 n).filter (fun m => ∀ a ∈ A, ¬ a ∣ m)).card : ℚ) <
      ∑ a ∈ A, ((n % a : ℕ):ℚ)/a) :
    (1/1000:ℚ) < ∑ a ∈ A.filter (fun a => a%2=1 ∧ 11*a≤n), (1:ℚ)/a := by
  have gt : 1 < ∑ a ∈ A, (1:ℚ)/a := by
    by_contra! wrong
    exact (not_lt_of_ge (loss_of_sum_le_one A hA sep wrong)) failure
  linarith [reciprocal_tail hn A hA sep]

/-- The registered large-denominator condition makes the number of small odd terms grow at least
as fast as sqrt(n)/1000 in any sequence of counterexamples. -/
theorem odd_tail_card {n : ℕ} (hn : 1000000 ≤ n) (A : Finset ℕ) (hA : A ⊆ Icc 1 n)
    (sep : ∀ a ∈ A, ∀ c ∈ A, a ≠ c → n < a.lcm c) (large : ∀ a ∈ A, n < a*a)
    (failure : (((Icc 1 n).filter (fun m => ∀ a ∈ A, ¬ a ∣ m)).card : ℚ) <
      ∑ a ∈ A, ((n % a : ℕ):ℚ)/a) :
    n.sqrt+1 < 1000*(A.filter (fun a => a%2=1 ∧ 11*a≤n)).card := by
  let B := A.filter (fun a => a%2=1 ∧ 11*a≤n)
  have low := odd_tail_obstruction hn A hA sep failure
  have pos : (0:ℚ) < n.sqrt+1 := by positivity
  have high : (∑ a ∈ B, (1:ℚ)/a) ≤ (B.card : ℚ)/(n.sqrt+1) := by
    calc
      _ ≤ ∑ _ ∈ B, (1:ℚ)/(n.sqrt+1) := by
        apply sum_le_sum
        intro a ha
        have b : n.sqrt+1 ≤ a := (Nat.sqrt_lt.mpr (large a (mem_filter.mp ha).1))
        exact div_le_div_of_nonneg_left (by norm_num) pos (by exact_mod_cast b)
      _ = _ := by rw [sum_const,nsmul_eq_mul,mul_one_div]
  change (1/1000:ℚ) < ∑ a ∈ B, (1:ℚ)/a at low
  have strict := (lt_div_iff₀ pos).mp (low.trans_le high)
  have result : (n.sqrt:ℚ)+1 < 1000*(B.card:ℚ) := by linarith
  exact_mod_cast result

#print axioms even_rows
#print axioms reciprocal_tail
#print axioms odd_tail_obstruction
#print axioms odd_tail_card

end Erdos542Packing.OddTail
