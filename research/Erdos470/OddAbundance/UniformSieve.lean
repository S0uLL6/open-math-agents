module

public import PrimePairs
public import Mathlib.Algebra.BigOperators.Associated
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Data.Nat.Sqrt

@[expose] public section
open Finset
namespace Erdos470PrimePairs

/-- Product of all primes used in a given finite sieve. -/
def sieveModulus (P : Finset ℕ) : ℕ := ∏ p ∈ P.filter Nat.Prime, p

private theorem sieveModulus_pos (P : Finset ℕ) : 0 < sieveModulus P := by
  apply Finset.prod_pos
  exact fun p hp => (mem_filter.mp hp).2.pos

/-- Offsets in the symmetric band whose two candidates survive the specified sieve. -/
def roughZeroGaps (P : Finset ℕ) (s D : ℕ) : Finset ℕ :=
  (Icc 1 D).filter fun d => d^2+d < s ∧ Odd d ∧
    ∀ p ∈ P, p.Prime → ¬p ∣ 2*s-d ∧ ¬p ∣ 2*s+d

/-- At each center, a whole progression of odd offsets avoids all local divisors.
The first offset is the product of the sieving primes not dividing the center. -/
theorem sieve_progression (P : Finset ℕ) (s : ℕ) :
    ∃ a, 0 < a ∧ a ≤ sieveModulus P ∧ ∀ j : ℕ,
      let d := a + 2 * sieveModulus P * j
      Odd d ∧ (d ≤ 2*s → ∀ p ∈ P, p.Prime → ¬p ∣ 2*s-d ∧ ¬p ∣ 2*s+d) := by
  let F := P.filter fun p => p.Prime ∧ ¬p ∣ 2*s
  let a := ∏ p ∈ F, p
  have ha : 0 < a := Finset.prod_pos fun p hp => (mem_filter.mp hp).2.1.pos
  have sub : F ⊆ P.filter Nat.Prime := fun _ h =>
    mem_filter.mpr ⟨(mem_filter.mp h).1, (mem_filter.mp h).2.1⟩
  have ale : a ≤ sieveModulus P := Nat.le_of_dvd (sieveModulus_pos P)
    (Finset.prod_dvd_prod_of_subset _ _ id sub)
  have excl {q : ℕ} (hq : q.Prime) (hqs : q ∣ 2*s) : ¬q ∣ a := by
    intro hqa
    obtain ⟨p, hp, hqp⟩ := (hq.prime.dvd_finsetProd_iff id).mp hqa
    obtain ⟨_, hp', hps⟩ := mem_filter.mp hp
    exact hps (((Nat.prime_dvd_prime_iff_eq hq hp').mp hqp) ▸ hqs)
  have aodd : Odd a := by
    have h2 := excl Nat.prime_two (dvd_mul_right 2 s)
    exact Nat.odd_iff.mpr (by omega)
  refine ⟨a, ha, ale, ?_⟩
  intro j
  dsimp only
  constructor
  · obtain ⟨b, hb⟩ := aodd
    exact ⟨b + sieveModulus P * j, by rw [hb]; ring⟩
  · intro hd p hp hprime
    have hm : p ∣ sieveModulus P := dvd_prod_of_mem id (mem_filter.mpr ⟨hp, hprime⟩)
    have hj : p ∣ 2 * sieveModulus P * j := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hm 2) j
    by_cases hps : p ∣ 2*s
    · have hnd : ¬p ∣ a + 2 * sieveModulus P * j :=
        fun h => excl hprime hps ((Nat.dvd_add_left hj).mp h)
      constructor
      · intro h
        exact hnd ((Nat.dvd_add_right h).mp (by rwa [Nat.sub_add_cancel hd]))
      · exact fun h => hnd ((Nat.dvd_add_right hps).mp h)
    · have ha' : p ∣ a := dvd_prod_of_mem id (mem_filter.mpr ⟨hp, hprime, hps⟩)
      have hpd := Nat.dvd_add ha' hj
      constructor
      · intro h
        exact hps (by simpa only [Nat.sub_add_cancel hd] using Nat.dvd_add h hpd)
      · exact fun h => hps ((Nat.dvd_add_left hpd).mp h)

/-- A positive fraction (up to the floor) of the offsets in any full symmetric
window survive every prime in the prescribed finite sieve, for every center. -/
theorem rough_gap_count (P : Finset ℕ) {s D : ℕ} (hD : D^2+D < s) :
    D / (2 * sieveModulus P) ≤ (roughZeroGaps P s D).card := by
  obtain ⟨a, ha, ale, hall⟩ := sieve_progression P s
  let step := 2 * sieveModulus P
  have hstep : 0 < step := Nat.mul_pos (by decide) (sieveModulus_pos P)
  have astep : a ≤ step := by dsimp [step]; omega
  let offset (j : ℕ) := a + step * j
  change D / step ≤ _
  rw [← Finset.card_range (D / step)]
  apply Finset.card_le_card_of_injOn offset
  · intro j hj
    have hjle : j+1 ≤ D / step := mem_range.mp hj
    have hmax : step * (j+1) ≤ D := (Nat.mul_le_mul_left step hjle).trans (Nat.mul_div_le ..)
    have doff : offset j ≤ D := by dsimp [offset]; rw [Nat.mul_succ] at hmax; omega
    have dpos : 0 < offset j := by dsimp [offset]; omega
    have dsq := Nat.pow_le_pow_left doff 2
    have dgap : (offset j)^2 + offset j < s := by omega
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨dpos, doff⟩, dgap, (hall j).1,
      (hall j).2 (show offset j ≤ 2*s by omega)⟩
  · intro j _ k _ he
    exact Nat.eq_of_mul_eq_mul_left hstep (Nat.add_left_cancel he)

/-- With the natural window extending to sqrt(s)-1, at least this many distinct
odd offsets d produce candidates 2s-d and 2s+d free of the sieving primes. -/
theorem sqrt_rough_gap_count (P : Finset ℕ) {s : ℕ} (hs : 0 < s) :
    (s.sqrt-1) / (2 * sieveModulus P) ≤ (roughZeroGaps P s (s.sqrt-1)).card := by
  apply rough_gap_count
  have hroot : 1 ≤ s.sqrt := Nat.le_sqrt'.mpr (by simpa using (show 1 ≤ s by omega))
  have hsq := Nat.sqrt_le' s
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hroot
  rw [hk] at hsq ⊢
  have h : 1 + k - 1 = k := by omega
  rw [h]
  nlinarith

/-- For every t at least the sieving primorial (and at least two), the registered
center has a positive symmetric offset surviving the entire sieve. -/
theorem every_large_t_survives (P : Finset ℕ) {t : ℕ} (ht : 2 ≤ t)
    (hP : sieveModulus P ≤ t) :
    ∃ d, 0 < d ∧ d ≤ sieveModulus P ∧
      d ∈ roughZeroGaps P (2*t^2-1) t := by
  obtain ⟨a, ha, ale, hall⟩ := sieve_progression P (2*t^2-1)
  have hat := ale.trans hP
  have hsq := Nat.pow_le_pow_left hat 2
  have hsub : 2*t^2-1+1 = 2*t^2 := Nat.sub_add_cancel (by nlinarith)
  have hgap : a^2+a < 2*t^2-1 := by nlinarith
  obtain ⟨hodd, hadmiss⟩ := hall 0
  simp only [Nat.mul_zero, Nat.add_zero] at hodd hadmiss
  exact ⟨a, ha, ale, mem_filter.mpr ⟨mem_Icc.mpr ⟨ha, hat⟩, hgap,
    hodd, hadmiss (by omega)⟩⟩

/-- Given a prime cutoff B and a requested number k of distinct pairs, this
explicit threshold works for every t, hence in particular for every odd t. -/
theorem registered_roughness_count (B k : ℕ) {t : ℕ}
    (ht : 2 ≤ t) (hcount : 2 * sieveModulus (range (B+1)) * k ≤ t) :
    k ≤ (roughZeroGaps (range (B+1)) (2*t^2-1) t).card := by
  have hsub : 2*t^2-1+1 = 2*t^2 := Nat.sub_add_cancel (by nlinarith)
  have hgap : t^2+t < 2*t^2-1 := by nlinarith
  apply le_trans _ (rough_gap_count (range (B+1)) hgap)
  exact (Nat.le_div_iff_mul_le (Nat.mul_pos (by decide) (sieveModulus_pos _))).mpr
    (by simpa only [Nat.mul_comm k] using hcount)

end Erdos470PrimePairs
