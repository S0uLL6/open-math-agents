module

public import Mathlib.Data.Nat.Log
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Logic.Function.Iterate

public section

open Finset Function

namespace Erdos414.OrbitWidth

/-- The update in Erdős 414, using the same divisor finset as the registered statement. -/
abbrev step (n : ℕ) := n + n.divisors.card

/-- A family whose positive forward orbits are pairwise disjoint. -/
def Separated (starts : Finset ℕ) : Prop :=
  ∀ a ∈ starts, ∀ b ∈ starts, a ≠ b → ∀ i j : ℕ, step^[i] a ≠ step^[j] b

private theorem lt_step {a : ℕ} (ha : 0 < a) : a < step a := by
  have : 0 < a.divisors.card := card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr ha.ne'⟩
  change a < a + a.divisors.card
  omega

theorem iterate_lower {a : ℕ} (ha : 0 < a) (k : ℕ) :
    a + k ≤ step^[k] a := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iterate_succ_apply']
    have := lt_step (a := step^[k] a) (by omega)
    omega

/-- Every orbit starting at or below m crosses the cut (m,m+1) on one of its edges. -/
theorem crosses {a m : ℕ} (ha : 0 < a) (ham : a ≤ m) :
    ∃ k : ℕ, step^[k] a ≤ m ∧ m < step (step^[k] a) := by
  have ex : ∃ k : ℕ, m < step^[k] a := ⟨m, by have := iterate_lower ha m; omega⟩
  let k := Nat.find ex
  have hk : m < step^[k] a := Nat.find_spec ex
  have hk0 : k ≠ 0 := by
    intro h
    simp [h] at hk
    omega
  have hs : (k-1).succ = k := by omega
  refine ⟨k-1, ?_, ?_⟩
  · exact Nat.le_of_not_gt (Nat.find_min ex (show k-1 < k by omega))
  · simpa only [← iterate_succ_apply' step (k-1) a, hs] using hk

/-- At a cut, distinct orbit classes require distinct crossing vertices. -/
theorem width_at_cut {starts : Finset ℕ} (sep : Separated starts) {N m X : ℕ}
    (hs : starts ⊆ Icc 1 N) (hnm : N ≤ m) (hmx : m ≤ X) :
    starts.card ≤ ((Icc 1 X).filter (fun x => x ≤ m ∧ m < step x)).card := by
  classical
  let pick (a : ℕ) : ℕ :=
    if ex : ∃ k : ℕ, step^[k] a ≤ m ∧ m < step (step^[k] a) then Nat.find ex else 0
  have spec (a : ℕ) (ha : a ∈ starts) :
      step^[pick a] a ≤ m ∧ m < step (step^[pick a] a) := by
    have h := mem_Icc.mp (hs ha)
    have ex := crosses (show 0 < a by omega) (h.2.trans hnm)
    simpa [pick, ex] using Nat.find_spec ex
  apply card_le_card_of_injOn (fun a => step^[pick a] a)
  · intro a ha
    have h := mem_Icc.mp (hs ha)
    have hv := iterate_lower (show 0 < a by omega) (pick a)
    have hc := spec a ha
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(show 1 ≤ a from h.1).trans ((Nat.le_add_right a (pick a)).trans hv), hc.1.trans hmx⟩, hc⟩
  · intro a ha b hb he
    by_contra hn
    exact sep a ha b hb hn (pick a) (pick b) he

/-- All edges starting before the cut m whose endpoint lies strictly beyond m. -/
@[expose] def sources (m : ℕ) : Finset ℕ := (Icc 1 m).filter (fun x => m < step x)

theorem sources_eq {m X : ℕ} (hm : m ≤ X) :
    sources m = (Icc 1 X).filter (fun x => x ≤ m ∧ m < step x) := by
  ext x
  simp only [sources, mem_filter, mem_Icc]
  omega

theorem total_cut_sources (N X : ℕ) :
    ∑ m ∈ Ico N X, (sources m).card ≤ ∑ x ∈ Icc 1 X, x.divisors.card := by
  classical
  calc
    _ = ∑ m ∈ Ico N X, ((Icc 1 X).filter (fun x => x ≤ m ∧ m < step x)).card := by
      exact sum_congr rfl (fun m hm => congrArg card (sources_eq (mem_Ico.mp hm).2.le))
    _ = ∑ x ∈ Icc 1 X, ((Ico N X).filter (fun m => x ≤ m ∧ m < step x)).card := by
      simp only [card_filter]
      rw [sum_comm]
    _ ≤ ∑ x ∈ Icc 1 X, x.divisors.card := by
      apply sum_le_sum
      intro x hx
      have h : (Ico N X).filter (fun m => x ≤ m ∧ m < step x) ⊆ Ico x (step x) := by
        intro m hm
        exact mem_Ico.mpr (mem_filter.mp hm).2
      simpa [step] using card_le_card h

/-- Summing crossing edges over all cuts gives a bound by the total divisor count. -/
theorem summed_width {starts : Finset ℕ} (sep : Separated starts) {N X : ℕ}
    (hs : starts ⊆ Icc 1 N) :
    (X-N)*starts.card ≤ ∑ x ∈ Icc 1 X, x.divisors.card := by
  classical
  calc
    (X-N)*starts.card = ∑ _m ∈ Ico N X, starts.card := by simp
    _ ≤ ∑ m ∈ Ico N X, (sources m).card := by
      apply sum_le_sum
      intro m hm
      rw [sources_eq (X := X) (mem_Ico.mp hm).2.le]
      exact width_at_cut sep hs (mem_Ico.mp hm).1 (mem_Ico.mp hm).2.le
    _ ≤ _ := total_cut_sources N X

private theorem count_multiples (X d : ℕ) (hd : 0 < d) :
    ((Icc 1 X).filter (d ∣ ·)).card = X / d := by
  have eq : (Icc 1 X).filter (d ∣ ·) = (Icc 1 (X / d)).image (· * d) := by
    ext x
    simp only [mem_filter, mem_Icc, mem_image]
    constructor
    · rintro ⟨⟨hx, hxX⟩, k, rfl⟩
      refine ⟨k, ⟨?_, (Nat.le_div_iff_mul_le hd).mpr (by simpa [Nat.mul_comm] using hxX)⟩,
        Nat.mul_comm ..⟩
      by_contra! h
      have : k = 0 := by omega
      simp [this] at hx
    · rintro ⟨k, ⟨hk, hkX⟩, rfl⟩
      exact ⟨⟨Nat.mul_pos hk hd, (Nat.le_div_iff_mul_le hd).mp hkX⟩, dvd_mul_left d k⟩
  rw [eq, card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_right hd h)]
  simp

/-- The divisor summatory function as a sum over the possible divisors. -/
theorem divisor_mass (X : ℕ) :
    ∑ x ∈ Icc 1 X, x.divisors.card = ∑ d ∈ Icc 1 X, X / d := by
  classical
  calc
    _ = ∑ x ∈ Icc 1 X, ((Icc 1 X).filter (· ∣ x)).card := by
      apply sum_congr rfl
      intro x hx
      congr 1
      ext d
      simp only [Nat.mem_divisors, mem_filter, mem_Icc]
      have hx := mem_Icc.mp hx
      exact ⟨fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1 hx.1, (Nat.le_of_dvd hx.1 h.1).trans hx.2⟩, h.1⟩,
        fun h => ⟨h.2, by omega⟩⟩
    _ = ∑ d ∈ Icc 1 X, ((Icc 1 X).filter (d ∣ ·)).card := by
      simp only [card_filter]
      rw [sum_comm]
    _ = _ := sum_congr rfl (fun d hd => count_multiples X d (mem_Icc.mp hd).1)

private theorem block_sum (X k : ℕ) : ∑ d ∈ Ico 1 (2 ^ k), X / d ≤ k * X := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hp : 0 < 2 ^ k := Nat.pow_pos (by decide)
    have hh : 2 ^ k ≤ 2 ^ (k+1) := by rw [pow_succ]; omega
    rw [← sum_Ico_consecutive _ hp hh, Nat.succ_mul]
    apply Nat.add_le_add ih
    calc
      _ ≤ ∑ _d ∈ Ico (2^k) (2^(k+1)), X / 2^k :=
        sum_le_sum (fun d hd => Nat.div_le_div_left (mem_Ico.mp hd).1 hp)
      _ = 2^k * (X / 2^k) := by
        simp [pow_succ, Nat.mul_two]
      _ ≤ X := Nat.mul_div_le X _

theorem divisor_mass_le (X : ℕ) :
    ∑ x ∈ Icc 1 X, x.divisors.card ≤ (Nat.log 2 X + 1) * X := by
  rw [divisor_mass]
  apply le_trans _ (block_sum X (Nat.log 2 X + 1))
  apply sum_le_sum_of_subset_of_nonneg
  · intro d hd
    exact mem_Ico.mpr ⟨(mem_Icc.mp hd).1,
      (mem_Icc.mp hd).2.trans_lt (Nat.lt_pow_succ_log_self (by decide) X)⟩
  · simp

/-- Only logarithmically many disjoint forward orbits can start in [1,N]. -/
theorem logarithmic_width {starts : Finset ℕ} (sep : Separated starts) {N : ℕ}
    (hN : 0 < N) (hs : starts ⊆ Icc 1 N) :
    starts.card ≤ 2 * (Nat.log 2 (2*N) + 1) := by
  have h := (summed_width (X := 2*N) sep hs).trans (divisor_mass_le (2*N))
  apply Nat.le_of_mul_le_mul_left (c := N) _ hN
  have hn : 2*N-N = N := by omega
  rw [hn] at h
  simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using h

#print axioms width_at_cut
#print axioms summed_width
#print axioms logarithmic_width

end Erdos414.OrbitWidth
