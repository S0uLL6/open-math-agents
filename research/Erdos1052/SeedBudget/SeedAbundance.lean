import SeedBudget.RootSize
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Data.Nat.Factorization.Basic

namespace Erdos1052SeedBudget
open Finset

/-- Among positive indices the initial interval maximizes this telescoping product. -/
private theorem ratio_product (T : Finset ℕ) (positive : ∀ t ∈ T, 0 < t) :
    (∏ t ∈ T, ((t:ℚ)+1)/t) ≤ T.card+1 := by
  classical
  induction T using induction_on_max with
  | empty => simp
  | insert t S largest ih =>
    have pos := positive t (mem_insert_self _ _)
    have tpos : (0:ℚ) < t := by exact_mod_cast pos
    have fresh : t ∉ S := fun h => (lt_irrefl t) (largest t h)
    have sub : S ⊆ Ico 1 t := fun i hi => mem_Ico.mpr ⟨positive i (mem_insert_of_mem hi),largest i hi⟩
    have bound := card_le_card sub
    rw [Nat.card_Ico] at bound
    have le : (S.card:ℚ)+1 ≤ t := by exact_mod_cast (show S.card+1 ≤ t by omega)
    rw [prod_insert fresh,card_insert_of_notMem fresh,Nat.cast_add_one]
    apply (mul_le_mul_of_nonneg_left (ih (fun i h => positive i (mem_insert_of_mem h))) (by positivity)).trans
    field_simp
    linarith

/-- If q = 2at+1, the contribution of q to the a-th power of the product
is at most (t+1)/t. -/
private theorem power_ratio {q a t : ℕ} (ha : 0 < a) (ht : 0 < t) (form : q=2*a*t+1) :
    (((q:ℚ)+1)/q)^a ≤ ((t:ℚ)+1)/t := by
  have qp : (0:ℚ)<q := by exact_mod_cast (by omega : 0<q)
  have tp : (0:ℚ)<t := by exact_mod_cast ht
  have t1 : (1:ℚ)≤t := by exact_mod_cast ht
  have ap : (0:ℚ)<a := by exact_mod_cast ha
  have eq : (q:ℚ)=2*a*t+1 := by exact_mod_cast form
  have den : (0:ℚ)<q+1 := by positivity
  have b := one_add_mul_le_pow (a := -(1/((q:ℚ)+1))) (by
    have small : (1:ℚ)/(q+1) ≤ 1 := (div_le_one den).mpr (by linarith)
    linarith) a
  have id : (1:ℚ) + -(1/((q:ℚ)+1)) = q/(q+1) := by field_simp; ring
  rw [id] at b
  have bot : (t:ℚ)/(t+1) ≤ 1 + a * -(1/((q:ℚ)+1)) := by
    have pd : (0:ℚ)<t+1 := by positivity
    field_simp
    nlinarith [mul_nonneg ap.le (sub_nonneg.mpr t1)]
  have invert := bot.trans b
  rw [div_pow,div_le_div_iff₀ (by positivity) (by positivity)] at invert
  rw [div_pow,div_le_div_iff₀ (by positivity) tp]
  linarith

/-- A progression bound independent of seed divisibility or primality. -/
theorem progression_product_bound {a : ℕ} (ha : 0 < a) (S : Finset ℕ)
    (admissible : ∀ q ∈ S, 1 < q ∧ 2*a ∣ q-1) :
    (∏ q ∈ S, ((q:ℚ)+1)/q)^a ≤ (S.card:ℚ)+1 := by
  classical
  let idx := fun q : ℕ => (q-1)/(2*a)
  have index (q : ℕ) (hq : q ∈ S) : q=2*a*idx q+1 ∧ 0 < idx q := by
    obtain ⟨large,div⟩ := admissible q hq
    have eq : 2*a*idx q = q-1 := Nat.mul_div_cancel' div
    refine ⟨by omega,?_⟩
    by_contra! bad
    have z : idx q=0 := by omega
    rw [z,mul_zero] at eq
    omega
  have inj : Set.InjOn idx (S:Set ℕ) := by
    intro q hq r hr er
    have eq := (index q hq).1
    rwa [er,←(index r hr).1] at eq
  have upper : (∏ q ∈ S, ((q:ℚ)+1)/q)^a ≤ (S.card:ℚ)+1 := by
    rw [←prod_pow]
    calc
      _ ≤ ∏ q ∈ S, (((idx q):ℚ)+1)/(idx q) := by
        apply prod_le_prod
        · intro q h; positivity
        · intro q h; exact power_ratio ha (index q h).2 (index q h).1
      _ = ∏ t ∈ S.image idx, ((t:ℚ)+1)/t := (prod_image (f := fun t : ℕ => ((t:ℚ)+1)/t) inj).symm
      _ ≤ ((S.image idx).card:ℚ)+1 := ratio_product _ (by
        intro t h
        obtain ⟨q,hq,rfl⟩ := mem_image.mp h
        exact (index q hq).2)
      _ = _ := by rw [card_image_of_injOn inj]
  exact upper

/-- The aggregate contribution of all nontrivial seed prime divisors, including
those that cost nothing at 3, tends to one on prime and pure dyadic exponents. -/
theorem seed_product_bound {a : ℕ} (ha : 0 < a) (branch : a.Prime ∨ ∃ e : ℕ, a=2^e) :
    let S : Finset ℕ := (2^a+1).primeFactors.filter (fun q => 3 < q)
    ((∏ q ∈ S, ((q:ℚ)+1)/q)^a ≤ (S.card:ℚ)+1) ∧ S.card ≤ a := by
  classical
  let S : Finset ℕ := (2^a+1).primeFactors.filter (fun q => 3 < q)
  have upper := progression_product_bound ha S (by
    intro q hq
    obtain ⟨h,large⟩ := mem_filter.mp hq
    obtain ⟨pr,root,_⟩ := Nat.mem_primeFactors.mp h
    have div : 2*a ∣ q-1 := by
      rcases branch with prime | ⟨e,he⟩
      · have ord := prime_power_root_size (k := 1) prime pr (by omega) (by omega) (by simpa using root)
        exact ord.1
      · have ord := dyadic_seed_order pr (by omega) (show 2^e ∣ a by rw [he]) root
        simpa [he,pow_succ,Nat.mul_comm] using ord
    exact ⟨by omega,div⟩)
  have exp : 2^S.card ≤ 2^a+1 := by
    have small : 2^S.card ≤ ∏ q ∈ S, q := by
      simpa using prod_le_prod (f := fun _ : ℕ => 2) (g := fun q : ℕ => q)
        (fun _ _ => Nat.zero_le _) (fun q (h : q ∈ S) => by have := (mem_filter.mp h).2; omega)
    have div : (∏ q ∈ S, q) ∣ 2^a+1 := (prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)).trans
      (Nat.prod_primeFactors_dvd _)
    exact small.trans (Nat.le_of_dvd (by positivity) div)
  refine ⟨upper,?_⟩
  change S.card ≤ a
  by_contra! bad
  have le := Nat.pow_le_pow_right (by decide : 0<2) (show a+1 ≤ S.card by omega)
  rw [pow_succ] at le
  have gt := Nat.pow_le_pow_right (by decide : 0<2) (show 1≤a by omega)
  omega

theorem million_growth {a : ℕ} (big : 1000000 ≤ a) : (a:ℚ)+1 ≤ (50001/50000:ℚ)^a := by
  let c : ℚ := 50001/50000
  change _ ≤ c^a
  induction a, big using Nat.le_induction with
  | base =>
    have bern := one_add_mul_le_pow (a := (1/50000:ℚ)) (by norm_num) 50000
    have le : (2:ℚ) ≤ c^50000 := by
      rw [show (1:ℚ)+1/50000=c by norm_num [c],
          show (1:ℚ)+(50000:ℕ)*(1/50000)=2 by norm_num] at bern
      exact bern
    have blocks := pow_le_pow_left₀ (by norm_num : (0:ℚ) ≤ 2) le 20
    rw [←pow_mul] at blocks
    exact le_trans (by norm_num : ((1000000:ℕ):ℚ)+1 ≤ (2:ℚ)^20) blocks
  | succ t large ih =>
    rw [pow_succ,Nat.cast_add_one]
    apply le_trans _ (mul_le_mul_of_nonneg_right ih (by norm_num [c]))
    have tlo : (1000000:ℚ) ≤ t := by exact_mod_cast large
    dsimp [c]
    linarith

/-- For prime or pure dyadic exponents at least one million, every prime
factor of the seed outside 2 and 3 together contributes at most 1.00002. -/
theorem seed_product_million {a : ℕ} (big : 1000000 ≤ a) (branch : a.Prime ∨ ∃ e : ℕ, a=2^e) :
    let S : Finset ℕ := (2^a+1).primeFactors.filter (fun q => 3 < q)
    (∏ q ∈ S, ((q:ℚ)+1)/q) ≤ 50001/50000 := by
  have pos : 0 < a := by omega
  obtain ⟨upper,card⟩ := seed_product_bound pos branch
  apply le_of_pow_le_pow_left₀ (n := a) pos.ne' (by norm_num)
  apply upper.trans
  apply le_trans _ (million_growth (a := a) big)
  exact add_le_add (by exact_mod_cast card) le_rfl

end Erdos1052SeedBudget
