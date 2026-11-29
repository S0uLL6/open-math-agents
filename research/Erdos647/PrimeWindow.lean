import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

namespace Erdos647Checkpoint

open ArithmeticFunction ArithmeticFunction.sigma

/-- The finite divisor-count condition in the exact registered step. -/
def GuardedWindow (n : ℕ) : Prop :=
  ∀ k : ℕ, 0 < k → k ≤ n →
    (k + 3)^6 ≤ 139^6 * (n - k) → σ 0 (n - k) ≤ k + 2

/-- The merged R1.H1 bound makes the guard equivalent to checking all shifts. -/
theorem guarded_window_iff_all_shifts
    (hbound : ∀ m : ℕ, (σ 0 m)^6 ≤ 139^6*m) (n : ℕ) :
    GuardedWindow n ↔ ∀ k : ℕ, 0 < k → k ≤ n → σ 0 (n-k) ≤ k+2 := by
  constructor
  · intro h k hk hkn
    by_contra! hfail
    have hpow := Nat.pow_le_pow_left (show k+3 ≤ σ 0 (n-k) by omega) 6
    exact (not_lt_of_ge (h k hk hkn (hpow.trans (hbound (n-k))))) hfail
  · intro h k hk hkn _
    exact h k hk hkn

/-- The fourteen shifts from the alternative upstream reduction. -/
def primeShifts : Finset ℕ := {1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 16, 18, 20, 24}

lemma four_divisors_of_nonsquare_composite {q : ℕ} (hq : 2 ≤ q)
    (hmod : q % 4 = 3) (hnp : ¬ q.Prime) :
    4 ≤ σ 0 q := by
  obtain ⟨a, b, ha, hb, hab⟩ := (Nat.not_prime_iff_exists_mul_eq hq).mp hnp
  have qa : 1 < a := by
    by_contra! h
    interval_cases a <;> simp_all
  have qb : 1 < b := by
    by_contra! h
    interval_cases b <;> simp_all
  have hne : a ≠ b := by
    intro he
    subst b
    have h := congrArg (· % 4) hab
    rw [Nat.mul_mod] at h
    change ((a % 4) * (a % 4)) % 4 = q % 4 at h
    rw [hmod] at h
    have hlt := Nat.mod_lt a (by decide : 0 < 4)
    interval_cases a % 4 <;> norm_num at h
  have hsubset : ({1, a, b, q} : Finset ℕ) ⊆ q.divisors := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with hd | hd | hd | hd <;> rw [hd]
    · exact Nat.one_mem_divisors.mpr (by omega)
    · exact Nat.mem_divisors.mpr ⟨hab ▸ dvd_mul_right a b, by omega⟩
    · exact Nat.mem_divisors.mpr ⟨hab ▸ dvd_mul_left b a, by omega⟩
    · exact Nat.mem_divisors.mpr ⟨dvd_refl q, by omega⟩
  rw [sigma_zero_apply]
  simpa (disch := simp <;> omega) only [Finset.card_insert_of_notMem, Finset.card_singleton]
    using Finset.card_le_card hsubset

/-- Pair divisors with their complementary factors to bound the divisor count. -/
lemma sigma_le_twice_sqrt (n : ℕ) : σ 0 n ≤ 2*n.sqrt := by
  let small := Finset.Icc 1 n.sqrt
  have hsub : n.divisors ⊆ small ∪ small.image (n / ·) := by
    intro d hd
    have hdpos := Nat.pos_of_mem_divisors hd
    obtain ⟨hdvd, hn⟩ := Nat.mem_divisors.mp hd
    obtain ⟨q, heq⟩ := hdvd
    have hqpos : 0 < q := by
      by_contra! h
      have hzero : q = 0 := by omega
      simp [hzero] at heq
      exact hn heq
    rcases Nat.le_sqrt_of_eq_mul heq with hdle | hqle
    · exact Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨hdpos, hdle⟩)
    · apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨q, Finset.mem_Icc.mpr ⟨hqpos, hqle⟩, by
        rw [heq, Nat.mul_div_cancel d hqpos]⟩
  have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hi : (small.image (n / ·)).card ≤ small.card := Finset.card_image_le
  have hs : small.card = n.sqrt := by simp [small, Nat.card_Icc]
  rw [sigma_zero_apply]
  omega

/-- These are exactly the positive shifts where the four-divisor floor
for a composite cofactor can alone exceed the cap. -/
theorem primeShifts_iff_four_divisor_floor {k : ℕ} (hk : 0 < k) :
    k ∈ primeShifts ↔ k+2 < 4*σ 0 k := by
  by_cases hlt : k < 64
  · have table : ∀ j : Fin 64, j.val ≠ 0 →
        (j.val ∈ primeShifts ↔ j.val+2 < 4*σ 0 j.val) := by decide
    exact table ⟨k, hlt⟩ hk.ne'
  · have hs : 8 ≤ k.sqrt := Nat.le_sqrt.mpr (by omega)
    have hmul : 8*k.sqrt ≤ k.sqrt*k.sqrt := Nat.mul_le_mul_right _ hs
    have hbound := hmul.trans (Nat.sqrt_le k)
    have hdiv := sigma_le_twice_sqrt k
    have hm : k ∉ primeShifts := by
      simp only [primeShifts, Finset.mem_insert, Finset.mem_singleton]
      omega
    simp only [hm, false_iff]
    omega

/-- On a coprime product, the divisor cap recognizes exactly the prime quotients
when the quotient is three modulo four and the cap lies between the prime and
composite divisor counts. -/
theorem divisor_cap_iff_prime {d q bound : ℕ} (hq : 2 ≤ q)
    (hmod : q % 4 = 3) (hc : d.Coprime q)
    (hlo : 2 * σ 0 d ≤ bound) (hhi : bound < 4 * σ 0 d) :
    σ 0 (d * q) ≤ bound ↔ q.Prime := by
  rw [isMultiplicative_sigma.map_mul_of_coprime hc]
  constructor
  · intro h
    by_contra hp
    have hl := Nat.mul_le_mul_left (σ 0 d) (four_divisors_of_nonsquare_composite hq hmod hp)
    omega
  · intro hp
    have hs : σ 0 q = 2 := by simpa using (sigma_zero_apply_prime_pow (i := 1) hp)
    simpa [hs, mul_comm] using hlo

lemma coprime_mul_sub_one {k a t : ℕ} (hk : k ∣ a) (hpos : 0 < a*t) :
    k.Coprime (a*t-1) := by
  have hcop : (a*t-1).Coprime (a*t) := by
    exact (Nat.coprime_self_sub_left (show 1 ≤ a*t by omega)).mpr (Nat.coprime_one_left _)
  exact hcop.symm.coprime_dvd_left (hk.trans (dvd_mul_right a t))

/-- In the progression n = 518400t, each selected inequality in the guarded
window is exactly one primality test. This applies to every positive t. -/
theorem shifted_cap_iff_prime {k t : ℕ} (hk : k ∈ primeShifts) (ht : 0 < t) :
    σ 0 (518400*t-k) ≤ k+2 ↔ ((518400/k)*t-1).Prime := by
  let a := 518400/k
  have hklt : k < 25 := by
    simp only [primeShifts, Finset.mem_insert, Finset.mem_singleton] at hk
    omega
  have data : ∀ j : Fin 25, j.val ∈ primeShifts →
      let b := 518400/j.val
      0 < j.val ∧ 4 ≤ b ∧ j.val*b = 518400 ∧ j.val ∣ b ∧ 4 ∣ b ∧
        2 * σ 0 j.val ≤ j.val+2 ∧ j.val+2 < 4 * σ 0 j.val := by decide
  have hdata := data ⟨k, hklt⟩ hk
  change 0 < k ∧ 4 ≤ a ∧ k*a = 518400 ∧ k ∣ a ∧ 4 ∣ a ∧
    2 * σ 0 k ≤ k+2 ∧ k+2 < 4 * σ 0 k at hdata
  obtain ⟨hkpos, hapos, hka, hkdvd, h4dvd, hlo, hhi⟩ := hdata
  have hat : a ≤ a*t := by simpa using Nat.mul_le_mul_left a ht
  have hfactor : 518400*t-k = k*(a*t-1) := by
    rw [Nat.mul_sub, Nat.mul_one, ← Nat.mul_assoc, hka]
  have hmod : (a*t-1)%4 = 3 := by
    have hzero : (a*t)%4 = 0 := Nat.mod_eq_zero_of_dvd (h4dvd.trans (dvd_mul_right a t))
    omega
  rw [hfactor]
  exact divisor_cap_iff_prime (by omega) hmod (coprime_mul_sub_one hkdvd (by omega)) hlo hhi

/-- These shifts always pass the sixth-power screening guard on this progression. -/
theorem prime_shift_passes_guard {k t : ℕ} (hk : k ∈ primeShifts) (ht : 0 < t) :
    0 < k ∧ k ≤ 518400*t ∧ (k+3)^6 ≤ 139^6*(518400*t-k) := by
  have hbase : 0 < k ∧ k ≤ 24 := by
    simp only [primeShifts, Finset.mem_insert, Finset.mem_singleton] at hk
    omega
  have ht' : 518400 ≤ 518400*t := by simpa using Nat.mul_le_mul_left 518400 ht
  have hpow := Nat.pow_le_pow_left (show k+3 ≤ 27 by omega) 6
  have hmono := Nat.mul_le_mul_left (139^6) (show 1 ≤ 518400*t-k by omega)
  refine ⟨hbase.1, by omega, ?_⟩
  calc
    (k+3)^6 ≤ 27^6 := hpow
    _ ≤ 139^6*1 := by decide
    _ ≤ 139^6*(518400*t-k) := hmono

/-- An exact split of the guarded window on the selected progression. -/
theorem window_iff_prime_tests_and_remaining {t : ℕ} (ht : 0 < t) :
    GuardedWindow (518400*t) ↔
      (∀ k ∈ primeShifts, ((518400/k)*t-1).Prime) ∧
      (∀ k : ℕ, 0 < k → k ≤ 518400*t → k ∉ primeShifts →
        (k+3)^6 ≤ 139^6*(518400*t-k) → σ 0 (518400*t-k) ≤ k+2) := by
  constructor
  · intro h
    refine ⟨?_, fun k hk hk' _ hg => h k hk hk' hg⟩
    intro k hk
    obtain ⟨hpos, hle, hg⟩ := prime_shift_passes_guard hk ht
    exact (shifted_cap_iff_prime hk ht).mp (h k hpos hle hg)
  · rintro ⟨hprime, hrest⟩ k hk hk' hg
    by_cases hm : k ∈ primeShifts
    · exact (shifted_cap_iff_prime hm ht).mpr (hprime k hm)
    · exact hrest k hk hk' hm hg

open scoped BigOperators in
/-- Any fixed finite set of possible prime divisors can be avoided in all of
the cofactor tests, by taking t to be a positive multiple of their product. -/
theorem finite_divisibility_filters_have_survivors (S : Finset ℕ)
    (hS : ∀ p ∈ S, 1 < p) (bound : ℕ) :
    ∃ t : ℕ, bound < t ∧ ∀ p ∈ S, ∀ a : ℕ, 0 < a → ¬ p ∣ a*t-1 := by
  let d := ∏ p ∈ S, p
  have hd : 0 < d := Finset.prod_pos fun p hp => by have := hS p hp; omega
  let t := d*(bound+1)
  have hl : bound < t := by
    dsimp [t]
    have := Nat.mul_le_mul_right (bound+1) (show 1 ≤ d by omega)
    omega
  refine ⟨t, hl, ?_⟩
  intro p hp a ha hbad
  have hpd : p ∣ d := Finset.dvd_prod_of_mem id hp
  have hpt : p ∣ t := hpd.trans (dvd_mul_right d _)
  have hpx : p ∣ a*t := dvd_mul_of_dvd_right hpt a
  have hapos : 0 < a*t := Nat.mul_pos ha (by omega)
  have hone : a*t-(a*t-1) = 1 := by omega
  have hpone := Nat.dvd_sub hpx hbad
  rw [hone] at hpone
  exact (ne_of_gt (hS p hp)) (Nat.dvd_one.mp hpone)

end Erdos647Checkpoint
