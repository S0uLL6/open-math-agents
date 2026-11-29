import SeedBudget.SeedAbundance
import SeedBudget.ForestProduct
import Mathlib.Algebra.Order.Archimedean.Basic

namespace Erdos1052SeedBudget
open Finset ForestSix

/-- Products over a bounded number of positive integers have a uniform gap
when approaching a fixed target strictly from below. -/
theorem bounded_product_gap (B : ℚ) (M : ℕ) :
    ∃ δ : ℚ, 0 < δ ∧ ∀ T : Finset ℕ, T.card ≤ M → (∀ q ∈ T, 0 < q) →
      (∏ q ∈ T, abundance q) < B → (∏ q ∈ T, abundance q) + δ ≤ B := by
  classical
  let A := fun T : Finset ℕ => ∏ q ∈ T, abundance q
  have finite_gap (V : Finset (Finset ℕ)) :
      ∃ η : ℚ, 0 < η ∧ ∀ T ∈ V, A T < B → A T + η ≤ B := by
    induction V using Finset.induction_on with
    | empty => exact ⟨1,by norm_num,by simp⟩
    | insert S V _ ih =>
      obtain ⟨d,hd,use⟩ := ih
      by_cases hs : A S < B
      · refine ⟨min d (B-A S),lt_min hd (sub_pos.mpr hs),?_⟩
        intro T h ht
        rcases mem_insert.mp h with rfl | h
        · linarith [min_le_right d (B-A T)]
        · linarith [use T h ht,min_le_left d (B-A S)]
      · refine ⟨d,hd,?_⟩
        intro T h ht
        rcases mem_insert.mp h with rfl | h
        · exact (hs ht).elim
        · exact use T h ht
  induction M with
  | zero =>
    obtain ⟨d,hd,use⟩ := finite_gap {∅}
    refine ⟨d,hd,?_⟩
    intro T small _ lt
    have empty : T=∅ := card_eq_zero.mp (by omega)
    exact use T (by simp [empty]) lt
  | succ m ih =>
    obtain ⟨d,hd,gap⟩ := ih
    obtain ⟨K,hK⟩ := exists_nat_gt (2*B/d)
    obtain ⟨e,he,small_gap⟩ := finite_gap (range K).powerset
    refine ⟨min e (d/2),lt_min he (by positivity),?_⟩
    intro T size positive below
    by_cases large : ∃ q ∈ T, K ≤ q
    · obtain ⟨q,hq,large⟩ := large
      let U := T.erase q
      have uq : 0 < (q:ℚ) := by exact_mod_cast positive q hq
      have eq : A T = abundance q * A U := (mul_prod_erase _ _ hq).symm
      have val : A T = A U + A U/q := by rw [eq,abundance_eq]; field_simp
      have nonneg : 0 ≤ A U := prod_nonneg (fun i _ => by rw [abundance_eq]; positivity)
      have mon : A U ≤ A T := by rw [val]; exact le_add_of_nonneg_right (div_nonneg nonneg uq.le)
      change A T < B at below
      have count : U.card ≤ m := by rw [show U=T.erase q from rfl,card_erase_of_mem hq]; omega
      have gu := gap U count (fun i h => positive i (mem_of_mem_erase h)) (mon.trans_lt below)
      change A U + d ≤ B at gu
      have qr : (K:ℚ) ≤ q := by exact_mod_cast large
      have big := (div_lt_iff₀ hd).mp (hK.trans_le qr)
      have inc : A U/q ≤ d/2 := (div_le_iff₀ uq).mpr (by nlinarith [mon.trans below.le])
      change A T + min e (d/2) ≤ B
      linarith [min_le_right e (d/2)]
    · push Not at large
      have use := small_gap T (mem_powerset.mpr (fun i h => mem_range.mpr (large i h))) below
      change A T + min e (d/2) ≤ B
      linarith [min_le_left e (d/2)]

/-- For every rational c>1, the product of all the nontrivial seed primes is
eventually at most c on the prime and pure dyadic branches. -/
theorem seed_product_eventual {c : ℚ} (hc : 1 < c) :
    ∃ K : ℕ, ∀ a : ℕ, K ≤ a → (a.Prime ∨ ∃ e : ℕ, a=2^e) →
      let S : Finset ℕ := (2^a+1).primeFactors.filter (fun q => 3 < q)
      (∏ q ∈ S, ((q:ℚ)+1)/q) ≤ c := by
  have hε : 0 < c-1 := sub_pos.mpr hc
  obtain ⟨k,hk⟩ := exists_nat_gt (4/(c-1)^2+2)
  refine ⟨2*k+2,?_⟩
  intro a big branch
  have age : 0 < a := by omega
  obtain ⟨bound,card⟩ := seed_product_bound age branch
  apply le_of_pow_le_pow_left₀ (n := a) age.ne' (by linarith)
  apply bound.trans
  apply le_trans (b := (a:ℚ)+1)
  · exact add_le_add (by exact_mod_cast card) le_rfl
  let m := a/2
  have mk : k ≤ m := by dsimp [m]; omega
  have mpos : (0:ℚ) ≤ m := by positivity
  have L : 4/(c-1)^2 < (m:ℚ) := by
    have cast : (k:ℚ) ≤ m := by exact_mod_cast mk
    linarith
  have H := (div_lt_iff₀ (sq_pos_of_pos hε)).mp L
  have H2 := mul_le_mul_of_nonneg_left H.le mpos
  have remain : (a:ℚ) ≤ 2*m+1 := by exact_mod_cast (show a ≤ 2*m+1 by dsimp [m]; omega)
  have mm : (1:ℚ) ≤ m := by exact_mod_cast (show 1 ≤ m by dsimp [m]; omega)
  have bern := one_add_mul_le_pow (a := c-1) (by linarith) m
  rw [show 1+(c-1)=c by ring] at bern
  have sq := pow_le_pow_left₀ (by positivity : 0 ≤ 1+(m:ℚ)*(c-1)) bern 2
  rw [←pow_mul] at sq
  apply le_trans _ (sq.trans (pow_le_pow_right₀ hc.le (show m*2 ≤ a by dsimp [m]; omega)))
  nlinarith [mul_nonneg mpos hε.le]

end Erdos1052SeedBudget
