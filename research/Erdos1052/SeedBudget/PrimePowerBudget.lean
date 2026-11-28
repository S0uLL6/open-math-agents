module

public import SeedBudget.LargeWitnesses
public import SeedBudget.OddBoundFromBalance

public section
namespace Erdos1052SeedBudget
open Finset

/-- A prime power with base 2 modulo 3 forces at least k distinct large roots.
They have no residual parents. Deleting them leaves the other successors a
budget of at most 13-k factors of 3. -/
theorem large_seed_witnesses {p k : ℕ} {Q : Finset ℕ} (hp : p.Prime) (oddp : Odd p)
    (modp : p%3=2) (prime : ∀ q ∈ Q, q.Prime) (h3 : 3 ∉ Q)
    (balance : 2^22*(2^(p^k)+1)*(∏ q ∈ Q, (q+1)) =
      2^(p^k)*3^14*(∏ q ∈ Q, q)) :
    ∃ R ⊆ Q, k ≤ R.card ∧
      (∀ q ∈ R, 2*p+1 ≤ q ∧ q%3=2 ∧ q ∣ 2^(p^k)+1 ∧ ∀ r ∈ Q, ¬ q ∣ r+1) ∧
      (∑ q ∈ Q \ R, (q+1).factorization 3) + R.card + 1 ≤ 14 := by
  classical
  let s := 2^(p^k)+1
  let R := s.primeFactors.filter (fun q => q%3=2)
  have sz : s ≠ 0 := by dsimp [s]; positivity
  have apos : 0 < p^k := Nat.pow_pos hp.pos
  have oddseed : s % 2 = 1 := by
    obtain ⟨u, hu⟩ := Nat.exists_eq_succ_of_ne_zero apos.ne'
    simp [s, hu, pow_succ, Nat.add_mod]
  obtain ⟨budget, coord⟩ := balance_coordinates prime h3 balance
  have info (q : ℕ) (hq : q ∈ R) : q.Prime ∧ q ∣ s ∧ q%3=2 ∧ q ≠ 2 ∧ q ≠ 3 := by
    obtain ⟨hF, hr⟩ := Finset.mem_filter.mp hq
    obtain ⟨pr, dvd, _⟩ := Nat.mem_primeFactors.mp hF
    refine ⟨pr, dvd, hr, ?_, by omega⟩
    rintro rfl
    have := Nat.mod_eq_zero_of_dvd dvd
    omega
  have basic (q : ℕ) (hq : q ∈ R) : q ∈ Q ∧ s.factorization q = 1 ∧
      (∑ r ∈ Q, (r+1).factorization q) = 0 := by
    obtain ⟨pr, dvd, _, n2, n3⟩ := info q hq
    have eq := coord q n2 n3
    change s.factorization q + _ = _ at eq
    have pos := pr.factorization_pos_of_dvd sz dvd
    by_cases hm : q ∈ Q
    · simp only [hm, if_true] at eq
      exact ⟨hm, by omega, by omega⟩
    · simp [hm] at eq
      omega
  have sub : R ⊆ Q := fun q hq => (basic q hq).1
  have weight : modThreeWeight s = R.card := by
    calc
      _ = ∑ q ∈ R, s.factorization q := by
        simp only [R, Finset.sum_filter, modThreeWeight, Finsupp.sum, Nat.support_factorization]
      _ = ∑ _q ∈ R, 1 := Finset.sum_congr rfl fun q hq => (basic q hq).2.1
      _ = R.card := by simp
  have hk := prime_power_seed_weight oddp modp k
  change k ≤ modThreeWeight s at hk
  refine ⟨R, sub, hk.trans weight.le, ?_, ?_⟩
  · intro q hq
    obtain ⟨pr, dvd, hm, n2, n3⟩ := info q hq
    refine ⟨(prime_power_root_size hp pr n2 n3 dvd).2, hm, dvd, ?_⟩
    intro r hr divides
    have pos := pr.factorization_pos_of_dvd (Nat.succ_ne_zero r) divides
    have le := Finset.single_le_sum (f := fun r : ℕ => (r+1).factorization q)
      (fun _ _ => Nat.zero_le _) hr
    rw [(basic q hq).2.2] at le
    exact (Nat.not_lt_of_ge le) pos
  · have cost : R.card ≤ ∑ q ∈ R, (q+1).factorization 3 := by
      calc
        _ = ∑ _q ∈ R, 1 := by simp
        _ ≤ _ := Finset.sum_le_sum fun q hq => Nat.prime_three.factorization_pos_of_dvd
          (Nat.succ_ne_zero q) (by have := (info q hq).2.2.1; omega)
    have eq : (∑ q ∈ Q \ R, (q+1).factorization 3) + (∑ q ∈ R, (q+1).factorization 3) =
        ∑ q ∈ Q, (q+1).factorization 3 := Finset.sum_sdiff sub
    have d : 3 ∣ s := by
      simpa [s] using Odd.nat_add_dvd_pow_add_pow 2 1 (oddp.pow (n := k))
    have pos := Nat.prime_three.factorization_pos_of_dvd sz d
    change s.factorization 3 + _ = 14 at budget
    omega

end Erdos1052SeedBudget
