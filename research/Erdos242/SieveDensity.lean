module
public import LeastDenominatorCriterion
public import Mathlib.Algebra.BigOperators.Associated
public import Mathlib.Data.Nat.GCD.BigOperators
public import Mathlib.Data.Nat.Cast.Order.Field
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Tactic.FieldSimp
public section

namespace Erdos242Egyptian

open Finset

/-- New primes 3 modulo 4 which can enter one finite extension of the sieve. -/
def freshThree (M : ℕ) : Finset ℕ :=
  (range (4*M+1)).filter fun q => q.Prime ∧ q % 4 = 3 ∧ ¬q ∣ M

/-- Every reduced residue modulo odd M has a representative 3 modulo 4 below 4M.
Counting its prime divisors gives a lower bound on the sum of the fresh reciprocals. -/
theorem totient_le_sum_fresh {M : ℕ} (hM : 0 < M) (hodd : Nat.Coprime 4 M) :
    M.totient ≤ ∑ q ∈ freshThree M, 4*M/q := by
  classical
  let f (a : ℕ) := (Nat.chineseRemainder hodd 3 a).val
  let A := (range M).filter fun a => M.Coprime a
  let B (q : ℕ) := (range (4*M+1)).filter fun k => k ≠ 0 ∧ q ∣ k
  have image_le : A.image f ⊆ (freshThree M).biUnion B := by
    intro n hn
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hn
    obtain ⟨ha, hca⟩ := mem_filter.mp ha
    have hfour : f a % 4 = 3 := (Nat.chineseRemainder hodd 3 a).prop.1
    have hMa : f a ≡ a [MOD M] := (Nat.chineseRemainder hodd 3 a).prop.2
    have hcop : (f a).Coprime M := hMa.gcd_eq.trans hca.symm
    obtain ⟨q, hq, hqa, hq4⟩ := prime_three_of_mod_four _ hfour
    have hpos : 0 < f a := by omega
    have hlt : f a < 4*M := Nat.chineseRemainder_lt_mul _ _ _ (by decide) hM.ne'
    have hnq : ¬q ∣ M := fun h => hq.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hqa h)
    have hle : q ≤ f a := Nat.le_of_dvd hpos hqa
    apply mem_biUnion.mpr
    refine ⟨q, mem_filter.mpr ⟨mem_range.mpr (by omega), hq, hq4, hnq⟩, ?_⟩
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), hpos.ne', hqa⟩
  have inj : Set.InjOn f A := by
    intro a ha b hb hab
    have ham := (Nat.chineseRemainder hodd 3 a).prop.2
    have hbm := (Nat.chineseRemainder hodd 3 b).prop.2
    change f a % M = a % M at ham
    change f b % M = b % M at hbm
    rw [hab] at ham
    have hal := mem_range.mp (mem_filter.mp ha).1
    have hbl := mem_range.mp (mem_filter.mp hb).1
    simpa [Nat.mod_eq_of_lt hal, Nat.mod_eq_of_lt hbl] using ham.symm.trans hbm
  calc
    M.totient = (A.image f).card := by rw [Finset.card_image_of_injOn inj]; rfl
    _ ≤ ((freshThree M).biUnion B).card := card_le_card image_le
    _ ≤ ∑ q ∈ freshThree M, (B q).card := card_biUnion_le
    _ = _ := sum_congr rfl fun q _ => Nat.card_multiples' (4*M) q

/-- A period all of whose prime factors certify the least-denominator construction. -/
structure SieveModulus (P : ℕ) : Prop where
  pos : 0 < P
  cop : Nat.Coprime 252 P
  three : ∀ q, q.Prime → q ∣ P → q % 4 = 3

private theorem extendModulus {P : ℕ} (hp : SieveModulus P) {S : Finset ℕ}
    (hS : S ⊆ freshThree (21*P)) : SieveModulus (P * ∏ q ∈ S, q) := by
  have good {q} (hq : q ∈ S) : q.Prime ∧ q % 4 = 3 ∧ ¬q ∣ 21*P :=
    (mem_filter.mp (hS hq)).2
  refine ⟨Nat.mul_pos hp.pos (prod_pos fun q hq => (good hq).1.pos),
    hp.cop.mul_right (Nat.coprime_prod_right_iff.mpr fun q hq => ?_), ?_⟩
  · obtain ⟨pr, h4, hnd⟩ := good hq
    apply Nat.Coprime.symm
    apply pr.coprime_iff_not_dvd.mpr
    intro h
    have hq2 : ¬q ∣ 2 := fun d => by have := (Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp d; omega
    rw [show 252 = 2*(2*(3*21)) by decide] at h
    rcases pr.dvd_mul.mp h with h|h
    · exact hq2 h
    rcases pr.dvd_mul.mp h with h|h
    · exact hq2 h
    rcases pr.dvd_mul.mp h with h|h
    · exact hnd ((h.trans (by decide : 3 ∣ 21)).trans (dvd_mul_right _ _))
    · exact hnd (h.trans (dvd_mul_right _ _))
  · intro r pr hr
    rcases pr.dvd_mul.mp hr with h|h
    · exact hp.three _ pr h
    obtain ⟨q,hq,hrq⟩ := (pr.prime.dvd_finsetProd_iff id).mp h
    have eq := (Nat.prime_dvd_prime_iff_eq pr (good hq).1).mp hrq
    simpa [eq] using (good hq).2.1

private theorem extension_ratio {P : ℕ} (hp : SieveModulus P) (S : Finset ℕ)
    (hS : S ⊆ freshThree (21*P)) :
    ((P:ℚ) / P.totient) * (1 + ∑ q ∈ S, 1/(q:ℚ)) ≤
      ((P * ∏ q ∈ S, q : ℕ):ℚ) / (P * ∏ q ∈ S, q).totient := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert q S hn ih =>
    have hs : S ⊆ freshThree (21*P) := fun r hr => hS (mem_insert_of_mem hr)
    obtain ⟨pr, _, hnd⟩ := (mem_filter.mp (hS (mem_insert_self q S))).2
    have hprod : ¬q ∣ P * ∏ r ∈ S, r := by
      intro h
      rcases pr.dvd_mul.mp h with h|h
      · exact hnd (h.trans (dvd_mul_left _ _))
      · obtain ⟨r,hr,hqr⟩ := (pr.prime.dvd_finsetProd_iff id).mp h
        have eq := (Nat.prime_dvd_prime_iff_eq pr (mem_filter.mp (hs hr)).2.1).mp hqr
        exact hn (eq ▸ hr)
    have hpos : 0 < (P * ∏ r ∈ S, r).totient := Nat.totient_pos.mpr (extendModulus hp hs).pos
    have hq : (1:ℚ) < q := by exact_mod_cast pr.one_lt
    have hq0 : (0:ℚ) < q := by linarith
    have hqm : (0:ℚ) < q-1 := by linarith
    have hR : (0:ℚ) ≤ (P:ℚ) / P.totient := by positivity
    have hsum : (0:ℚ) ≤ ∑ r ∈ S, 1/(r:ℚ) := sum_nonneg fun _ _ => by positivity
    have hsplit : (q:ℚ) / ((q:ℚ)-1) ≥ 1 + 1/(q:ℚ) := by
      apply (le_div_iff₀ hqm).mpr
      field_simp
      nlinarith
    rw [prod_insert hn, sum_insert hn,
      show P * (q * ∏ r ∈ S, r) = q * (P * ∏ r ∈ S, r) by ring,
      Nat.totient_mul_of_prime_of_not_dvd pr hprod]
    push_cast [Nat.cast_sub pr.one_lt.le]
    calc
      _ ≤ ((P:ℚ) / P.totient) * (1 + ∑ r ∈ S, 1/(r:ℚ)) * (1+1/(q:ℚ)) := by
        rw [mul_assoc]
        apply mul_le_mul_of_nonneg_left _ hR
        nlinarith only [mul_nonneg hsum (by positivity : 0 ≤ 1/(q:ℚ))]
      _ ≤ _ := mul_le_mul (ih hs) hsplit (by positivity) (by positivity)
      _ = _ := by rw [div_mul_div_comm]; push_cast; congr 1 <;> ring

/-- Each period can be extended with a gain of at least 1/7 in inverse density. -/
theorem sieve_period_gain {P : ℕ} (hp : SieveModulus P) :
    ∃ T, SieveModulus T ∧ (P:ℚ)/P.totient + 1/7 ≤ (T:ℚ)/T.totient := by
  let Q := freshThree (21*P)
  have h21 : (21*P).totient = 12*P.totient := by
    rw [Nat.totient_mul (Nat.Coprime.of_dvd_left (by decide : 21 ∣ 252) hp.cop)]
    rfl
  have hcop : Nat.Coprime 4 (21*P) :=
    (show Nat.Coprime 4 21 by decide).mul_right (Nat.Coprime.of_dvd_left (by decide : 4 ∣ 252) hp.cop)
  have hcount := totient_le_sum_fresh (Nat.mul_pos (by decide) hp.pos) hcop
  rw [h21] at hcount
  have hsum : (12 * P.totient : ℚ) ≤ (84*P:ℚ) * ∑ q ∈ Q, 1/(q:ℚ) := calc
    (12 * P.totient : ℚ) ≤ ∑ q ∈ Q, ((4*(21*P)/q : ℕ):ℚ) := by exact_mod_cast hcount
    _ ≤ ∑ q ∈ Q, ((4*(21*P):ℕ):ℚ) / q :=
      sum_le_sum fun _ _ => Nat.cast_div_le
    _ = _ := by rw [mul_sum]; apply sum_congr rfl; intro q _; push_cast; ring
  refine ⟨_, extendModulus hp (Finset.Subset.rfl (s := Q)), ?_⟩
  apply le_trans _ (extension_ratio hp Q (fun _ h => h))
  have hphi : (0:ℚ) < P.totient := by exact_mod_cast Nat.totient_pos.mpr hp.pos
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hphi).mpr
  field_simp
  nlinarith only [hsum]

/-- There are finite admissible periods with arbitrarily small totient ratio. -/
theorem sparse_sieve_periods (N : ℕ) :
    ∃ P, SieveModulus P ∧ N * P.totient ≤ P := by
  have iter (k : ℕ) : ∃ P, SieveModulus P ∧ (k:ℚ)/7 ≤ (P:ℚ)/P.totient := by
    induction k with
    | zero => exact ⟨1, ⟨by decide, by decide, fun q pr h => False.elim (pr.not_dvd_one h)⟩, by simp⟩
    | succ k ih =>
      obtain ⟨P,hP,hk⟩ := ih
      obtain ⟨T,hT,hg⟩ := sieve_period_gain hP
      exact ⟨T,hT,by push_cast; linarith⟩
  obtain ⟨P,hP,h⟩ := iter (7*N)
  refine ⟨P,hP, ?_⟩
  have hphi : (0:ℚ) < P.totient := by exact_mod_cast Nat.totient_pos.mpr hP.pos
  have h' : (N:ℚ) ≤ (P:ℚ)/P.totient := by push_cast at h; linarith
  exact_mod_cast (le_div_iff₀ hphi).mp h'

#print axioms totient_le_sum_fresh
#print axioms sieve_period_gain
#print axioms sparse_sieve_periods

end Erdos242Egyptian
