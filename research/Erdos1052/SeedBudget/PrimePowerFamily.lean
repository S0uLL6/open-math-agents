import SeedBudget.PrimePowerBudget
import SeedBudget.ForestProduct
import SeedBudget.UnitaryPerfect

namespace Erdos1052SeedBudget
open Finset ForestSix

theorem prime_power_bound_registered {n p k : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (repeatOdd : ∀ q, q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n ↔ q=3) (exponent : n.factorization 3=19)
    (hp : p.Prime) (oddp : Odd p) (modp : p%3=2) (hk : 7 ≤ k)
    (form : padicValNat 2 n = p^k) :
    p < 14000 ∧ k ≤ 13 ∧ padicValNat 2 n ≤ 13999^13 := by
  classical
  obtain ⟨Q,pr,absent,bal⟩ := registered_balance perfect repeatOdd exponent
  rw [form] at bal
  have h3 : 3 ∉ Q := fun h => absent 3 h (by decide)
  obtain ⟨R,sub,card,roots,budget⟩ := large_seed_witnesses hp oddp modp pr h3 bal
  have kmax : k ≤ 13 := by omega
  suffices psmall : p < 14000 by
    exact ⟨psmall,kmax,form.le.trans ((Nat.pow_le_pow_left (by omega : p ≤ 13999) k).trans
      (Nat.pow_le_pow_right (by decide) kmax))⟩
  by_contra! pbig
  let S := Q \ R
  have ssub : S ⊆ Q := sdiff_subset
  obtain ⟨_,coords⟩ := balance_coordinates pr h3 bal
  have upper (q : ℕ) (n2 : q ≠ 2) (n3 : q ≠ 3) :
      (∑ r ∈ Q, (r+1).factorization q) ≤ 1 := by
    have h := coords q n2 n3
    split_ifs at h <;> omega
  have closed (q : ℕ) (prime : q.Prime) (n2 : q ≠ 2) (n3 : q ≠ 3) (r : ℕ)
      (hr : r ∈ S) (hd : q ∣ r+1) : q ∈ S := by
    have pos : 1 ≤ (r+1).factorization q := prime.factorization_pos_of_dvd (Nat.succ_ne_zero r) hd
    have le := single_le_sum (f := fun x : ℕ => (x+1).factorization q) (fun _ _ => Nat.zero_le _) (ssub hr)
    have qQ : q ∈ Q := by
      by_contra bad
      have h := coords q n2 n3
      simp only [bad, if_false] at h
      omega
    exact mem_sdiff.mpr ⟨qQ,fun h => (roots q h).2.2.2 r (ssub hr) hd⟩
  have uniq (q : ℕ) (prime : q.Prime) (n2 : q ≠ 2) (n3 : q ≠ 3)
      (r : ℕ) (hr : r ∈ S) (t : ℕ) (ht : t ∈ S) (dr : q ∣ r+1) (dt : q ∣ t+1) : r=t := by
    by_contra ne
    have contain : ({r,t}:Finset ℕ) ⊆ Q := by
      simp only [insert_subset_iff,singleton_subset_iff]
      exact ⟨ssub hr,ssub ht⟩
    have le := sum_le_sum_of_subset (f := fun x : ℕ => (x+1).factorization q) contain
    rw [sum_pair ne] at le
    have a : 1 ≤ (r+1).factorization q := prime.factorization_pos_of_dvd (Nat.succ_ne_zero r) dr
    have b : 1 ≤ (t+1).factorization q := prime.factorization_pos_of_dvd (Nat.succ_ne_zero t) dt
    have h := upper q n2 n3
    omega
  have rest := six_budget_bound (S := S) (fun q h => pr q (ssub h))
    (fun q h => absent q (ssub h)) closed uniq (by change (∑ q ∈ Q \ R, _) ≤ 6; omega)
  let C : ℚ := 28002/28001
  have rootBound : (∏ q ∈ R, abundance q) ≤ C^13 := by
    calc
      _ ≤ ∏ _q ∈ R, C := by
        apply prod_le_prod (fun q h => (abundance_pos (pr q (sub h)).two_le).le)
        intro q h
        have le := (roots q h).1
        have qmin : (28001:ℚ) ≤ q := by exact_mod_cast (by omega : 28001 ≤ q)
        rw [abundance_eq]
        change ((q:ℚ)+1)/q ≤ 28002/28001
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]
        linarith
      _ = C^R.card := by simp
      _ ≤ _ := pow_le_pow_right₀ (show 1 ≤ C by decide +kernel) (by omega)
  have total : (∏ q ∈ Q, abundance q) < (11398/10000)*C^13 := by
    rw [← prod_sdiff sub]
    exact mul_lt_mul_of_lt_of_le_of_pos_of_nonneg rest rootBound
      (prod_pos fun q h => abundance_pos (pr q (sub h)).two_le) (by norm_num)
  have den : (0 : ℚ) < ∏ q ∈ Q, (q:ℚ) :=
    prod_pos fun q h => by exact_mod_cast (pr q h).pos
  have val : (∏ q ∈ Q, abundance q) = (3^14:ℚ)*2^(p^k)/(2^22*(2^(p^k)+1)) := by
    have hb := congrArg (fun t : ℕ => (t:ℚ)) bal
    push_cast at hb
    simp only [abundance_eq]
    rw [prod_div_distrib, div_eq_div_iff den.ne' (by positivity)]
    linear_combination hb
  have age : 22 ≤ p^k := by
    calc 22 ≤ 2^7 := by decide
         _ ≤ p^7 := Nat.pow_le_pow_left hp.two_le 7
         _ ≤ p^k := Nat.pow_le_pow_right hp.pos hk
  have x : (2:ℚ)^22 ≤ 2^(p^k) := pow_le_pow_right₀ (by norm_num) age
  rw [val,div_lt_iff₀ (by positivity)] at total
  dsimp [C] at total
  norm_num at total x
  linarith

end Erdos1052SeedBudget
