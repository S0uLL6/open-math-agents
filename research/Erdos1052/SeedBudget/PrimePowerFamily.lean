import SeedBudget.PrimePowerBudget
import SeedBudget.ForestProduct
import SeedBudget.UnitaryPerfect

namespace Erdos1052SeedBudget
open Finset ForestSix

/-- Deleting at most seven large terminal primes cannot leave a forest with
six or fewer powers of 3 in its successors. The exponent may be even. -/
theorem terminal_cut {Q R : Finset ℕ} {a : ℕ} (age : 22 ≤ a) (pr : ∀ q ∈ Q, q.Prime)
    (absent : ∀ q ∈ Q, q ∉ ({2,3,5,7,11,13,23,31} : Finset ℕ))
    (bal : 2^22*(2^a+1)*(∏ q ∈ Q, (q+1)) = 2^a*3^14*(∏ q ∈ Q, q))
    (sub : R ⊆ Q) (card : R.card ≤ 7) (size : ∀ q ∈ R, 14553 ≤ q)
    (terminal : ∀ q ∈ R, ∀ r ∈ Q, ¬ q ∣ r+1) :
    7 ≤ ∑ q ∈ Q \ R, (q+1).factorization 3 := by
  classical
  have h3 : 3 ∉ Q := fun h => absent 3 h (by decide)
  by_contra! budget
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
    exact mem_sdiff.mpr ⟨qQ,fun h => terminal q h r (ssub hr) hd⟩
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
    (fun q h => absent q (ssub h)) closed uniq (show (∑ q ∈ S, _) ≤ 6 by change (∑ q ∈ Q \ R, _) ≤ 6; omega)
  let C : ℚ := 14554/14553
  have rootBound : (∏ q ∈ R, abundance q) ≤ C^7 := by
    calc
      _ ≤ ∏ _q ∈ R, C := by
        apply prod_le_prod (fun q h => (abundance_pos (pr q (sub h)).two_le).le)
        intro q h
        have le := size q h
        have qmin : (14553:ℚ) ≤ q := by exact_mod_cast (by omega : 14553 ≤ q)
        rw [abundance_eq]
        change ((q:ℚ)+1)/q ≤ 14554/14553
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]
        linarith
      _ = C^R.card := by simp
      _ ≤ _ := pow_le_pow_right₀ (show 1 ≤ C by decide +kernel) (by omega)
  have total : (∏ q ∈ Q, abundance q) < (11398/10000)*C^7 := by
    rw [← prod_sdiff sub]
    exact mul_lt_mul_of_lt_of_le_of_pos_of_nonneg rest rootBound
      (prod_pos fun q h => abundance_pos (pr q (sub h)).two_le) (by norm_num)
  have den : (0 : ℚ) < ∏ q ∈ Q, (q:ℚ) :=
    prod_pos fun q h => by exact_mod_cast (pr q h).pos
  have val : (∏ q ∈ Q, abundance q) = (3^14:ℚ)*2^a/(2^22*(2^a+1)) := by
    have hb := congrArg (fun t : ℕ => (t:ℚ)) bal
    push_cast at hb
    simp only [abundance_eq]
    rw [prod_div_distrib, div_eq_div_iff den.ne' (by positivity)]
    linear_combination hb
  have x : (2:ℚ)^22 ≤ 2^a := pow_le_pow_right₀ (by norm_num) age
  rw [val,div_lt_iff₀ (by positivity)] at total
  dsimp [C] at total
  norm_num at total x
  linarith

/-- In an odd-exponent residual balance the large seed primes together spend at
most six powers of 3 through their successors, counting all multiplicities. -/
theorem large_seed_successor_cost {Q : Finset ℕ} {a : ℕ} (age : 22 ≤ a) (oa : Odd a)
    (pr : ∀ q ∈ Q, q.Prime) (absent : ∀ q ∈ Q, q ∉ ({2,3,5,7,11,13,23,31}:Finset ℕ))
    (bal : 2^22*(2^a+1)*(∏ q ∈ Q, (q+1)) = 2^a*3^14*(∏ q ∈ Q, q)) :
    (∑ q ∈ Q.filter (fun q => 14553 ≤ q ∧ q ∣ 2^a+1), (q+1).factorization 3) ≤ 6 := by
  classical
  let L := Q.filter (fun q => 14553 ≤ q ∧ q ∣ 2^a+1)
  let B := L.filter (fun q => 3 ∣ q+1)
  have lq : L ⊆ Q := filter_subset _ _
  have bl : B ⊆ L := filter_subset _ _
  have h3 : 3 ∉ Q := fun h => absent 3 h (by decide)
  obtain ⟨budget,coords⟩ := balance_coordinates pr h3 bal
  have ds : 3 ∣ 2^a+1 := by simpa using Odd.nat_add_dvd_pow_add_pow 2 1 oa
  have vs := Nat.prime_three.factorization_pos_of_dvd (by positivity) ds
  have entire : (∑ q ∈ Q, (q+1).factorization 3) ≤ 13 := by omega
  have upper (R : Finset ℕ) (sub : R ⊆ L) (card : R.card ≤ 7) :
      (∑ q ∈ R, (q+1).factorization 3) ≤ 6 := by
    have left := terminal_cut age pr absent bal (sub.trans lq) card
      (fun q h => (mem_filter.mp (sub h)).2.1) (by
        intro q h r hr hd
        obtain ⟨hq,hsize,root⟩ := mem_filter.mp (sub h)
        have coord := coords q (by omega) (by omega)
        have ps : 1 ≤ (2^a+1).factorization q := (pr q hq).factorization_pos_of_dvd (by positivity) root
        have pc : 1 ≤ (r+1).factorization q := (pr q hq).factorization_pos_of_dvd (by omega) hd
        have le := single_le_sum (f := fun x : ℕ => (x+1).factorization q)
          (fun _ _ => Nat.zero_le _) hr
        simp only [hq,if_true] at coord
        omega)
    have identity : (∑ q ∈ Q \ R, (q+1).factorization 3) + (∑ q ∈ R, (q+1).factorization 3)
        = ∑ q ∈ Q, (q+1).factorization 3 := sum_sdiff (sub.trans lq)
    omega
  have few : B.card ≤ 6 := by
    by_contra! many
    obtain ⟨R,rB,card⟩ := exists_subset_card_eq (show 7 ≤ B.card by omega)
    have small := upper R (rB.trans bl) card.le
    have count : R.card ≤ ∑ q ∈ R, (q+1).factorization 3 := by
      calc
        _ = ∑ _q ∈ R, 1 := by simp
        _ ≤ _ := sum_le_sum fun q h => Nat.prime_three.factorization_pos_of_dvd
          (Nat.succ_ne_zero q) (mem_filter.mp (rB h)).2
    omega
  have small := upper B bl (by omega)
  have eq : (∑ q ∈ B, (q+1).factorization 3) = ∑ q ∈ L, (q+1).factorization 3 := by
    apply sum_subset bl
    intro q hL hB
    exact Nat.factorization_eq_zero_of_not_dvd (fun h => hB (mem_filter.mpr ⟨hL,h⟩))
  change (∑ q ∈ L, (q+1).factorization 3) ≤ 6
  rwa [← eq]

/-- The seed of a divisor supported on primes at least 7276 has at most six
prime factors congruent to 2 modulo 3, counted with multiplicity. -/
theorem rough_seed_weight_registered {n a d : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (repeatOdd : ∀ q, q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n ↔ q=3) (exponent : n.factorization 3=19)
    (form : padicValNat 2 n = a) (oa : Odd a) (dd : d ∣ a)
    (rough : ∀ p, p.Prime → p ∣ d → 7276 ≤ p) : modThreeWeight (2^d+1) ≤ 6 := by
  classical
  by_contra! bad
  obtain ⟨Q,pr,absent,bal⟩ := registered_balance perfect repeatOdd exponent
  rw [form] at bal
  have h3 : 3 ∉ Q := fun h => absent 3 h (by decide)
  have lower : ∀ q, q.Prime → q ≠ 2 → q ≠ 3 → q ∣ 2^d+1 → 14553 ≤ q := by
    intro q hq n2 n3 hd
    obtain ⟨p,hp,hpd,hpq⟩ := seed_root_order hq n2 n3 hd
    have h := rough p hp hpd
    have le := Nat.le_of_dvd (Nat.sub_pos_of_lt hq.one_lt) hpq
    omega
  obtain ⟨R,sub,card,roots,budget⟩ := divisor_seed_witnesses oa dd
    (show 7 ≤ modThreeWeight (2^d+1) by omega) lower pr h3 bal
  have doneOne : d ≠ 1 := by rintro rfl; norm_num [modThreeWeight, Nat.prime_three.factorization] at bad
  obtain ⟨t,ht,hd⟩ := Nat.exists_prime_and_dvd doneOne
  have age : 22 ≤ a := by
    have := rough t ht hd
    have := Nat.le_of_dvd (show 0 < a by obtain ⟨i,hi⟩ := oa; omega) (hd.trans dd)
    omega
  have remaining := terminal_cut age pr absent bal sub card.le
    (fun q h => (roots q h).1) (fun q h => (roots q h).2.2.2)
  omega

/-- Counting with multiplicity, a divisor supported above the cutoff has at
most six prime factors congruent to 2 modulo 3. -/
theorem rough_divisor_weight_registered {n a d : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (repeatOdd : ∀ q, q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n ↔ q=3) (exponent : n.factorization 3=19)
    (form : padicValNat 2 n = a) (oa : Odd a) (dd : d ∣ a)
    (rough : ∀ p, p.Prime → p ∣ d → 7276 ≤ p) : modThreeWeight d ≤ 6 :=
  (odd_seed_weight (oa.of_dvd_nat dd)).trans
    (rough_seed_weight_registered perfect repeatOdd exponent form oa dd rough)

/-- High powers of an odd prime congruent to 2 modulo 3 are excluded even if
the exponent also has other prime factors. -/
theorem prime_divisor_bound_registered {n p k : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (repeatOdd : ∀ q, q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n ↔ q=3) (exponent : n.factorization 3=19)
    (hp : p.Prime) (op : Odd p) (hm : p%3=2) (hk : 7 ≤ k)
    (oa : Odd (padicValNat 2 n)) (divides : p^k ∣ padicValNat 2 n) : p < 7276 ∧ k ≤ 13 := by
  obtain ⟨Q,pr,absent,bal⟩ := registered_balance perfect repeatOdd exponent
  have h3 : 3 ∉ Q := fun h => absent 3 h (by decide)
  obtain ⟨R,_,card,_,budget⟩ := divisor_seed_witnesses oa divides (prime_power_seed_weight op hm k)
    (fun q hq n2 n3 hd => (prime_power_root_size hp hq n2 n3 hd).2) pr h3 bal
  refine ⟨?_,by omega⟩
  by_contra! big
  have h := rough_divisor_weight_registered perfect repeatOdd exponent rfl oa divides
    (fun q hq hd => by
      have e := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hd)
      simpa only [e] using big)
  have w : modThreeWeight (p^k) = k := by
    unfold modThreeWeight
    rw [hp.factorization_pow, Finsupp.sum_single_index]
    · simp [hm]
    · simp
  omega

theorem prime_power_bound_registered {n p k : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (repeatOdd : ∀ q, q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n ↔ q=3) (exponent : n.factorization 3=19)
    (hp : p.Prime) (oddp : Odd p) (modp : p%3=2) (hk : 7 ≤ k)
    (form : padicValNat 2 n = p^k) :
    p < 14000 ∧ k ≤ 13 ∧ padicValNat 2 n ≤ 13999^13 := by
  obtain ⟨bound,exp⟩ := prime_divisor_bound_registered perfect repeatOdd exponent hp oddp modp hk
    (form ▸ oddp.pow (n := k)) (form ▸ dvd_rfl)
  exact ⟨by omega,exp,form.le.trans ((Nat.pow_le_pow_left (by omega : p ≤ 13999) k).trans
      (Nat.pow_le_pow_right (by decide) exp))⟩

end Erdos1052SeedBudget
