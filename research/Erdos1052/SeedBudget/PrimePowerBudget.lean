module

public import SeedBudget.LargeWitnesses
public import SeedBudget.OddBoundFromBalance

public section
namespace Erdos1052SeedBudget
open Finset

/-- Transfer roots from an odd divisor of the exponent, retaining exactly m of
them so their abundance cost is controlled even if the seed has more roots. -/
theorem divisor_seed_witnesses {a d m B : ℕ} {Q : Finset ℕ} (oa : Odd a) (dd : d ∣ a)
    (weightBound : m ≤ modThreeWeight (2^d+1))
    (rootBound : ∀ q, q.Prime → q ≠ 2 → q ≠ 3 → q ∣ 2^d+1 → B ≤ q)
    (prime : ∀ q ∈ Q, q.Prime) (h3 : 3 ∉ Q)
    (balance : 2^22*(2^a+1)*(∏ q ∈ Q, (q+1)) = 2^a*3^14*(∏ q ∈ Q, q)) :
    ∃ R ⊆ Q, R.card = m ∧
      (∀ q ∈ R, B ≤ q ∧ q%3=2 ∧ q ∣ 2^a+1 ∧ ∀ r ∈ Q, ¬ q ∣ r+1) ∧
      (∑ q ∈ Q \ R, (q+1).factorization 3) + R.card + 1 ≤ 14 := by
  classical
  let s := 2^d+1
  have divides : s ∣ 2^a+1 := by
    obtain ⟨b,hb⟩ := dd
    have ob := oa.of_dvd_nat (hb ▸ dvd_mul_left b d)
    simpa [s,hb,pow_mul] using Odd.nat_add_dvd_pow_add_pow (2^d) 1 ob
  let R := s.primeFactors.filter (fun q => q%3=2)
  have sz : s ≠ 0 := by dsimp [s]; positivity
  have apos : 0 < d := Nat.pos_of_dvd_of_pos dd (by obtain ⟨j,hj⟩ := oa; omega)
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
    have small := (Nat.factorization_le_iff_dvd sz (by positivity)).mpr divides q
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
  obtain ⟨T,ts,ct⟩ := exists_subset_card_eq (weightBound.trans weight.le)
  have tq : T ⊆ Q := ts.trans sub
  refine ⟨T,tq,ct,?_,?_⟩
  · intro q hq
    obtain ⟨pr, dvd, hm, n2, n3⟩ := info q (ts hq)
    refine ⟨rootBound q pr n2 n3 dvd, hm, dvd.trans divides, ?_⟩
    intro r hr divides
    have pos := pr.factorization_pos_of_dvd (Nat.succ_ne_zero r) divides
    have le := Finset.single_le_sum (f := fun r : ℕ => (r+1).factorization q)
      (fun _ _ => Nat.zero_le _) hr
    rw [(basic q (ts hq)).2.2] at le
    exact (Nat.not_lt_of_ge le) pos
  · have cost : T.card ≤ ∑ q ∈ T, (q+1).factorization 3 := by
      calc
        _ = ∑ _q ∈ T, 1 := by simp
        _ ≤ _ := Finset.sum_le_sum fun q hq => Nat.prime_three.factorization_pos_of_dvd
          (Nat.succ_ne_zero q) (by have := (info q (ts hq)).2.2.1; omega)
    have eq : (∑ q ∈ Q \ T, (q+1).factorization 3) + (∑ q ∈ T, (q+1).factorization 3) =
        ∑ q ∈ Q, (q+1).factorization 3 := Finset.sum_sdiff tq
    have hdiv : 3 ∣ 2^a+1 := by simpa using Odd.nat_add_dvd_pow_add_pow 2 1 oa
    have pos := Nat.prime_three.factorization_pos_of_dvd (by positivity) hdiv
    omega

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
  obtain ⟨R,sub,card,h,b⟩ := divisor_seed_witnesses (oddp.pow (n := k)) dvd_rfl
    (prime_power_seed_weight oddp modp k)
    (fun q pr n2 n3 hd => (prime_power_root_size hp pr n2 n3 hd).2) prime h3 balance
  exact ⟨R,sub,card.ge,h,b⟩

end Erdos1052SeedBudget
