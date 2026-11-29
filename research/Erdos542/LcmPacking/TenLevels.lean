module
public import FiveLevels
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Algebra.BigOperators.Intervals

public section
open Finset
namespace Erdos542Packing.TenLevels

@[expose] def cp (j r : ℕ) : ℚ :=
  let even := r=0
  if j=1 then (if even then 4/3 else 1)
  else if j=2 then 1/3
  else if j=4 then (if even then 1/18 else 1/6)
  else if j=6 then (if even then 1/15 else 2/15)
  else if j=8 ∨ j=9 then (if even then 0 else 29/630)
  else if j=10 then (if even then 0 else 31/420) else 0

@[expose] def w (n m : ℕ) : ℚ := cp (n / m) (m % 2) / m

theorem w_nonneg (n m : ℕ) : 0 ≤ w n m := by
  unfold w cp
  split_ifs <;> positivity

private theorem rows : ∀ j ∈ Icc 1 10, ∀ r ∈ range 2,
    (1 : ℚ) ≤ ∑ h ∈ Icc 1 j, cp (j/h) ((h*r)%2) / h := by decide +kernel

theorem paid (n a : ℕ) (hpos : 0 < a) (hle : a ≤ n) (hs : n < 11*a) :
    (1 : ℚ) / a ≤ ∑ k ∈ Icc 1 (n/a), w n (k*a) := by
  have hj : n/a ∈ Icc 1 10 := by
    have lo : 1 ≤ n/a := (Nat.le_div_iff_mul_le hpos).mpr (by simpa using hle)
    have hi : n/a < 11 := (Nat.div_lt_iff_lt_mul hpos).mpr hs
    exact mem_Icc.mpr ⟨lo,by omega⟩
  have hq : (0 : ℚ) < a := by exact_mod_cast hpos
  rw [div_le_iff₀ hq,sum_mul]
  apply (rows _ hj (a%2) (mem_range.mpr (Nat.mod_lt _ (by decide)))).trans
  apply sum_le_sum
  intro k hk
  have hkq : (0 : ℚ) < k := by exact_mod_cast (mem_Icc.mp hk).1
  have residue : (k*(a%2))%2 = (k*a)%2 := by
    rw [Nat.mul_mod k (a%2), Nat.mod_mod, ← Nat.mul_mod]
  unfold w
  rw [residue, show n/(k*a) = (n/a)/k by rw [Nat.div_div_eq_div_mul, Nat.mul_comm]]
  rw [Nat.cast_mul]
  apply le_of_eq
  field_simp [ne_of_gt hq, ne_of_gt hkq]


private def cell (n i : ℕ) := Ioc (i*n/210) ((i+1)*n/210)
private def part (n i r : ℕ) := (cell n i).filter (fun m => m%2=r)

private def env (i r : ℕ) : ℚ :=
  if 105 ≤ i then (if r=0 then 4/3 else 1)
  else if 70 ≤ i then 1/3
  else if 53 ≤ i then 0
  else if 42 ≤ i then (if r=0 then 1/18 else 1/6)
  else if 35 ≤ i then 0
  else if 30 ≤ i then (if r=0 then 1/15 else 2/15)
  else if 27 ≤ i then 0
  else if 21 ≤ i then (if r=0 then 0 else 29/630)
  else if 19 ≤ i then (if r=0 then 0 else 31/420)
  else 0

private theorem env_nonneg (i r : ℕ) : 0 ≤ env i r := by
  unfold env; split_ifs <;> norm_num

private theorem env_table : ∀ i ∈ range 210, ∀ j ∈ Icc 1 10, ∀ r ∈ range 2,
    i*j < 210 → 210 < (i+1)*(j+1) → cp j r ≤ env i r := by decide +kernel

private theorem env_bound {n m i r : ℕ} (hn : 0 < n) (hi : i<210) (hr : r<2)
    (pm : m ∈ part n i r) : w n m ≤ env i r * 210 / ((i:ℚ)*n) := by
  obtain ⟨hm,hres⟩ := mem_filter.mp pm
  have edge := mem_Ioc.mp hm
  have hpositive : 0 < m := by omega
  have lower : i*n < m*210 := (Nat.div_lt_iff_lt_mul (by decide : 0<210)).mp edge.1
  have upper : m*210 ≤ (i+1)*n := (Nat.le_div_iff_mul_le (by decide : 0<210)).mp edge.2
  have hmn : m ≤ n := by
    have := Nat.mul_le_mul_right n (show i+1≤210 by omega)
    omega
  let j := n / m
  have jp : 1 ≤ j := (Nat.le_div_iff_mul_le hpositive).mpr (by simpa using hmn)
  have hcp : cp j r ≤ env i r := by
    by_cases small : j≤10
    · have hjmul : j*m ≤ n := Nat.div_mul_le_self n m
      have hjs : n < (j+1)*m := (Nat.div_lt_iff_lt_mul hpositive).mp (show n/m<j+1 by dsimp [j];omega)
      have p1 : i*j < 210 := by
        apply (Nat.mul_lt_mul_right hpositive).mp
        calc (i*j)*m = i*(j*m) := Nat.mul_assoc ..
          _ ≤ i*n := Nat.mul_le_mul_left _ hjmul
          _ < m*210 := lower
          _ = 210*m := Nat.mul_comm ..
      have p2 : 210 < (i+1)*(j+1) := by
        apply (Nat.mul_lt_mul_right hn).mp
        calc 210*n < 210*((j+1)*m) := (Nat.mul_lt_mul_left (by decide : 0<210)).mpr hjs
          _ = (j+1)*(m*210) := by ring
          _ ≤ (j+1)*((i+1)*n) := Nat.mul_le_mul_left _ upper
          _ = ((i+1)*(j+1))*n := by ring
      exact env_table i (mem_range.mpr hi) j (mem_Icc.mpr ⟨jp,small⟩) r (mem_range.mpr hr) p1 p2
    · have z : cp j r = 0 := by
        simp [cp, show j≠1 by omega,show j≠2 by omega,show j≠4 by omega,show j≠6 by omega,
          show j≠8 by omega,show j≠9 by omega,show j≠10 by omega]
      rw [z]
      exact env_nonneg i r
  have hmpos : (0 : ℚ) < m := by exact_mod_cast hpositive
  change cp j (m % 2) / m ≤ _
  rw [hres]
  apply (div_le_div_of_nonneg_right hcp hmpos.le).trans
  by_cases iz : i=0
  · subst i
    simp [env]
  have hip : (0 : ℚ) < i := by exact_mod_cast Nat.pos_of_ne_zero iz
  have hnp : (0 : ℚ) < n := by exact_mod_cast hn
  have hineq : (i : ℚ) * n ≤ (m : ℚ) * 210 := by exact_mod_cast lower.le
  rw [div_le_div_iff₀ hmpos (mul_pos hip hnp)]
  nlinarith [mul_le_mul_of_nonneg_left hineq (env_nonneg i r)]

private theorem part_card (n i r : ℕ) :
    (part n i r).card ≤ n / 420 + 2 := by
  let l := i*n/210
  let u := (i+1)*n/210
  have reach : (part n i r).card ≤ (Icc (l/2) (u/2)).card := by
    apply card_le_card_of_injOn (fun m => m/2)
    · intro m hm
      have e := mem_Ioc.mp (mem_filter.mp hm).1
      apply mem_Icc.mpr
      exact ⟨Nat.div_le_div_right e.1.le, Nat.div_le_div_right e.2⟩
    · intro a ha b hb eqv
      have hx := (mem_filter.mp ha).2
      have hy := (mem_filter.mp hb).2
      change a/2=b/2 at eqv
      omega
  rw [Nat.card_Icc] at reach
  dsimp [l,u] at reach
  rw [Nat.add_mul, one_mul] at reach
  omega

private theorem charge_part (n i r : ℕ) (hn : 0<n) (hi : i<210) (hr : r<2) :
    (∑ m ∈ part n i r, w n m) ≤ (1+840/(n:ℚ)) * (env i r/(2*i)) := by
  have hnq : (0:ℚ)<n := by exact_mod_cast hn
  have ih : 0 ≤ env i r*210/((i:ℚ)*n) := by
    have := env_nonneg i r
    positivity
  calc
    _ ≤ ∑ _ ∈ part n i r, env i r*210/((i:ℚ)*n) :=
      sum_le_sum fun m hm => env_bound hn hi hr hm
    _ ≤ ((n:ℚ)/420+2) * (env i r*210/((i:ℚ)*n)) := by
      rw [sum_const,nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ ih
      have hc : ((part n i r).card:ℚ) ≤ ((n/420:ℕ):ℚ)+2 := by exact_mod_cast part_card n i r
      have hd : ((n/420:ℕ):ℚ)*420 ≤ (n:ℚ) := by exact_mod_cast Nat.div_mul_le_self n 420
      linarith
    _ = _ := by
      by_cases iz : i=0
      · subst i; simp
      have hip : (i:ℚ)≠0 := by exact_mod_cast iz
      field_simp [hip, hnq.ne']
      ring

private theorem partition (n K : ℕ) :
    ∑ i ∈ range K, ∑ m ∈ cell n i, w n m = ∑ m ∈ Ioc 0 (K*n/210), w n m := by
  induction K with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih]
    apply sum_Ioc_consecutive (w n) (Nat.zero_le _)
    exact Nat.div_le_div_right (Nat.mul_le_mul_right n (Nat.le_succ _))

private theorem two_parts (n i : ℕ) :
    (∑ m ∈ cell n i, w n m) =
      (∑ m ∈ part n i 0, w n m) + (∑ m ∈ part n i 1, w n m) := by
  have hz : (cell n i).filter (fun m => ¬ m%2=0) = part n i 1 := by
    ext m
    simp only [part, mem_filter]
    have hm2 := Nat.mod_lt m (by decide : 0<2)
    constructor
    · rintro ⟨hm, he⟩
      exact ⟨hm,by omega⟩
    · rintro ⟨hm, he⟩
      exact ⟨hm,by omega⟩
  unfold part
  have h := sum_filter_add_sum_filter_not (cell n i) (fun m => m%2=0) (w n)
  rw [hz] at h
  exact h.symm

private theorem mass :
    1000840 * (∑ i ∈ range 210, (env i 0 + env i 1) / (2*i)) ≤ (999750 : ℚ) := by decide +kernel

/-- The parity-sensitive charging scheme has a fixed reserve, independent of the set A. -/
theorem weight_budget {n : ℕ} (hn : 1000000 ≤ n) :
    (∑ m ∈ Icc 1 n, w n m) ≤ (3999/4000 : ℚ) := by
  have hnp : 0 < n := by omega
  have hnq : (1000000:ℚ) ≤ n := by exact_mod_cast hn
  have f : (1:ℚ)+840/n ≤ 1000840/1000000 := by
    rw [show (1000840:ℚ)/1000000 = 1 + 840/1000000 by norm_num]
    exact add_le_add_right (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hnq) _
  have pos : 0 ≤ ∑ i ∈ range 210, (env i 0 + env i 1) / (2*i) := by
    apply sum_nonneg
    intro i _
    have := env_nonneg i 0
    have := env_nonneg i 1
    positivity
  have ph := partition n 210
  have he : Icc 1 n = Ioc 0 n := by ext m; simp only [mem_Icc,mem_Ioc]; omega
  rw [show 210*n/210=n by omega, ← he] at ph
  calc
    _ = ∑ i ∈ range 210, ∑ m ∈ cell n i, w n m := ph.symm
    _ ≤ ∑ i ∈ range 210, (1+840/(n:ℚ))*((env i 0 + env i 1)/(2*i)) := by
      apply sum_le_sum
      intro i hi
      rw [two_parts]
      have h₀ := charge_part n i 0 hnp (mem_range.mp hi) (by decide)
      have h₁ := charge_part n i 1 hnp (mem_range.mp hi) (by decide)
      have eqn : (1+840/(n:ℚ))*((env i 0 + env i 1)/(2*i)) =
          (1+840/(n:ℚ))*(env i 0/(2*i)) + (1+840/(n:ℚ))*(env i 1/(2*i)) := by ring
      rw [eqn]
      exact add_le_add h₀ h₁
    _ = (1+840/(n:ℚ)) * (∑ i ∈ range 210, (env i 0 + env i 1)/(2*i)) := (mul_sum ..).symm
    _ ≤ _ := (mul_le_mul_of_nonneg_right f pos).trans (by have := mass; linarith)

/-- By accounting for the parity of multiples, ten levels cover every denominator larger than n/11. -/
theorem eleventh_reciprocal {n : ℕ} (hn : 1000000 ≤ n) (A : Finset ℕ) (hA : A ⊆ Icc 1 n)
    (sep : ∀ a ∈ A, ∀ c ∈ A, a ≠ c → n < a.lcm c) (hs : ∀ a ∈ A, n < 11*a) :
    (∑ a ∈ A, (1:ℚ)/a) ≤ 1 := by
  apply (sum_le_covered_weights A hA sep (w n) (w_nonneg n)
    (fun a ha => paid n a (mem_Icc.mp (hA ha)).1 (mem_Icc.mp (hA ha)).2 (hs a ha))).trans
  exact (weight_budget hn).trans (by norm_num)

theorem eleventh_loss {n : ℕ} (hn : 1000000 ≤ n) (A : Finset ℕ) (hA : A ⊆ Icc 1 n)
    (sep : ∀ a ∈ A, ∀ c ∈ A, a ≠ c → n < a.lcm c) (hs : ∀ a ∈ A, n < 11*a) :
    ∑ a ∈ A, ((n % a : ℕ):ℚ)/a ≤ (((Icc 1 n).filter (fun m => ∀ a ∈ A, ¬ a ∣ m)).card : ℚ) :=
  loss_of_sum_le_one A hA sep (eleventh_reciprocal hn A hA sep hs)

theorem eleventh_obstruction {n : ℕ} (hn : 1000000 ≤ n) (A : Finset ℕ) (hA : A ⊆ Icc 1 n)
    (sep : ∀ a ∈ A, ∀ c ∈ A, a ≠ c → n < a.lcm c) (large : ∀ a ∈ A, n < a*a)
    (failure : (((Icc 1 n).filter (fun m => ∀ a ∈ A, ¬ a ∣ m)).card : ℚ) <
      ∑ a ∈ A, ((n % a : ℕ):ℚ)/a) : ∃ a ∈ A, n < a*a ∧ 11*a ≤ n := by
  by_contra! h
  exact (not_lt_of_ge (eleventh_loss hn A hA sep (fun a ha => by
    have := h a ha (large a ha)
    omega))) failure

#print axioms eleventh_reciprocal
#print axioms eleventh_loss
#print axioms eleventh_obstruction
end Erdos542Packing.TenLevels
