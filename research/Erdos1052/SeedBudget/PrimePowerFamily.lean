import SeedBudget.PrimePowerBudget
import SeedBudget.Seventeen
import SeedBudget.SeedAbundance
import Mathlib.NumberTheory.Multiplicity
import SeedBudget.UnitaryPerfect

namespace Erdos1052SeedBudget
open Finset ForestSix


theorem residual_edges {Q : Finset ℕ} {a : ℕ} (pr : ∀ q ∈ Q, q.Prime)
    (h3 : 3 ∉ Q) (bal : 2^22*(2^a+1)*(∏ q ∈ Q, (q+1)) = 2^a*3^14*(∏ q ∈ Q, q)) :
    (∀ q, q.Prime → q ≠ 2 → q ≠ 3 → ∀ r ∈ Q, q ∣ r+1 → q ∈ Q) ∧
    (∀ q, q.Prime → q ≠ 2 → q ≠ 3 → ∀ r ∈ Q, ∀ t ∈ Q, q ∣ r+1 → q ∣ t+1 → r=t) := by
  classical
  obtain ⟨_,coords⟩ := balance_coordinates pr h3 bal
  have upper (q : ℕ) (n2 : q ≠ 2) (n3 : q ≠ 3) :
      (∑ r ∈ Q, (r+1).factorization q) ≤ 1 := by
    have h := coords q n2 n3
    split_ifs at h <;> omega
  have closed (q : ℕ) (prime : q.Prime) (n2 : q ≠ 2) (n3 : q ≠ 3) (r : ℕ)
      (hr : r ∈ Q) (hd : q ∣ r+1) : q ∈ Q := by
    have pos : 1 ≤ (r+1).factorization q := prime.factorization_pos_of_dvd (Nat.succ_ne_zero r) hd
    have le := single_le_sum (f := fun x : ℕ => (x+1).factorization q) (fun _ _ => Nat.zero_le _) hr
    by_contra bad
    have h := coords q n2 n3
    simp only [bad, if_false] at h
    omega
  have uniq (q : ℕ) (prime : q.Prime) (n2 : q ≠ 2) (n3 : q ≠ 3)
      (r : ℕ) (hr : r ∈ Q) (t : ℕ) (ht : t ∈ Q) (dr : q ∣ r+1) (dt : q ∣ t+1) : r=t := by
    by_contra ne
    have contain : ({r,t}:Finset ℕ) ⊆ Q := by
      simp only [insert_subset_iff,singleton_subset_iff]
      exact ⟨hr,ht⟩
    have le := sum_le_sum_of_subset (f := fun x : ℕ => (x+1).factorization q) contain
    rw [sum_pair ne] at le
    have a : 1 ≤ (r+1).factorization q := prime.factorization_pos_of_dvd (Nat.succ_ne_zero r) dr
    have b : 1 ≤ (t+1).factorization q := prime.factorization_pos_of_dvd (Nat.succ_ne_zero t) dt
    have h := upper q n2 n3
    omega
  exact ⟨closed,uniq⟩


theorem card_two_budget {a : ℕ} {Q : Finset ℕ} (pr : ∀ q ∈ Q, q.Prime)
    (h2 : 2 ∉ Q) (bal : 2^22*(2^a+1)*(∏ q ∈ Q, (q+1)) = 2^a*3^14*(∏ q ∈ Q, q)) :
    22 + Q.card ≤ a := by
  have two := balance_coordinate pr bal 2
  change _ = _ + _ + (if 2 ∈ Q then 1 else 0) at two
  simp only [Nat.prime_two.factorization_pow, Nat.prime_three.factorization_pow, Finsupp.single_apply] at two
  simp [h2] at two
  have paid : Q.card ≤ ∑ q ∈ Q,(q+1).factorization 2 := by
    calc
      _ = ∑ _q ∈ Q, 1 := by simp
      _ ≤ _ := sum_le_sum fun q h => Nat.prime_two.factorization_pos_of_dvd (Nat.succ_ne_zero q)
        (even_iff_two_dvd.mp ((pr q h).odd_of_ne_two (fun e => h2 (e ▸ h))).add_one)
  omega

private theorem residual_exponent_lower {a : ℕ} {Q : Finset ℕ} (pr : ∀ q ∈ Q, q.Prime)
    (h2 : 2 ∉ Q) (bal : 2^22*(2^a+1)*(∏ q ∈ Q, (q+1)) = 2^a*3^14*(∏ q ∈ Q, q)) :
    22 ≤ a := by
  have := card_two_budget pr h2 bal
  omega

theorem abundance_formula {Q : Finset ℕ} {a : ℕ} (pr : ∀ q ∈ Q, q.Prime)
    (bal : 2^22*(2^a+1)*(∏ q ∈ Q, (q+1)) = 2^a*3^14*(∏ q ∈ Q, q)) :
    (∏ q ∈ Q, abundance q) = (3^14:ℚ)*2^a/(2^22*(2^a+1)) := by
  have den : (0 : ℚ) < ∏ q ∈ Q, (q:ℚ) :=
    prod_pos fun q h => by exact_mod_cast (pr q h).pos
  have hb := congrArg (fun t : ℕ => (t:ℚ)) bal
  push_cast at hb
  simp only [abundance_eq]
  rw [prod_div_distrib, div_eq_div_iff den.ne' (by positivity)]
  linear_combination hb

private theorem abundance_lower {Q : Finset ℕ} {a : ℕ} (age : 22 ≤ a) (pr : ∀ q ∈ Q, q.Prime)
    (bal : 2^22*(2^a+1)*(∏ q ∈ Q, (q+1)) = 2^a*3^14*(∏ q ∈ Q, q)) :
    (3^14:ℚ)/(2^22+1) ≤ ∏ q ∈ Q, abundance q := by
  have val := abundance_formula pr bal
  have x : (2:ℚ)^22 ≤ 2^a := pow_le_pow_right₀ (by norm_num) age
  rw [val,div_le_div_iff₀ (by norm_num) (by positivity)]
  norm_num at x ⊢
  linarith

private theorem residual_seed_mono {n a : ℕ} (pr : ∀ q ∈ residualSupport n, q.Prime)
    (absent : ∀ q ∈ residualSupport n, q ∉ ({2,3,5,7,11,13,23,31}:Finset ℕ)) :
    let R := (residualSupport n).filter (fun q => q ∣ 2^a+1)
    let S : Finset ℕ := (2^a+1).primeFactors.filter (fun q => 3 < q)
    (∏ q ∈ R, abundance q) ≤ ∏ q ∈ S, abundance q := by
  let R := (residualSupport n).filter (fun q => q ∣ 2^a+1)
  let S : Finset ℕ := (2^a+1).primeFactors.filter (fun q => 3 < q)
  have le : R ⊆ S := by
    intro q h
    obtain ⟨hq,hd⟩ := mem_filter.mp h
    refine mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨pr q hq,hd,by positivity⟩,?_⟩
    have p := (pr q hq).two_le
    have n2 : q ≠ 2 := fun e => absent q hq (by rw [e]; decide)
    have n3 : q ≠ 3 := fun e => absent q hq (by rw [e]; decide)
    omega
  apply prod_le_prod_of_subset_of_one_le le (fun q h => (abundance_pos (pr q (mem_filter.mp h).1).two_le).le)
  intro q h _
  have q0 : 0 < q := by have := (mem_filter.mp h).2; omega
  rw [abundance_eq,le_div_iff₀ (by exact_mod_cast q0)]
  linarith

/-- Even after deleting every prime of the seed, the residual abundance stays
above 1.1403 for a large prime exponent or a large power of two. -/
theorem nonseed_abundance_registered {n a : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (repeatOdd : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3) (exponent : n.factorization 3=19)
    (form : padicValNat 2 n=a) (big : 1000000 ≤ a) (branch : a.Prime ∨ ∃ e : ℕ, a=2^e) :
    (11403/10000:ℚ) < ∏ q ∈ (residualSupport n).filter (fun q => ¬ q ∣ 2^a+1), abundance q := by
  classical
  let Q := residualSupport n
  let R := Q.filter (fun q => q ∣ 2^a+1)
  let S := (2^a+1).primeFactors.filter (fun q : ℕ => 3 < q)
  obtain ⟨pr,absent,bal⟩ := registered_support_balance perfect repeatOdd exponent
  rw [form] at bal
  have lower := abundance_lower (by omega : 22 ≤ a) pr bal
  have caps : (∏ q ∈ R, abundance q) ≤ 50001/50000 := by
    apply (residual_seed_mono (a := a) pr absent).trans
    simpa only [abundance_eq] using seed_product_million big branch
  rw [←prod_filter_mul_prod_filter_not Q (fun q => q ∣ 2^a+1)] at lower
  have bound := lower.trans (mul_le_mul_of_nonneg_right caps (prod_nonneg (fun q h =>
    (abundance_pos (pr q (mem_filter.mp h).1).two_le).le)))
  change (11403/10000:ℚ) < ∏ q ∈ Q.filter (fun q => ¬ q ∣ 2^a+1), abundance q
  norm_num at bound
  linarith

/-- The remaining simple support of every member of the exponent-19 family
contains the prime 17. -/
theorem seventeen_registered {n : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (repeatOdd : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3) (exponent : n.factorization 3=19) :
    17 ∈ residualSupport n := by
  obtain ⟨pr,absent,bal⟩ := registered_support_balance perfect repeatOdd exponent
  have h2 : 2 ∉ residualSupport n := fun h => absent 2 h (by decide)
  have h3 : 3 ∉ residualSupport n := fun h => absent 3 h (by decide)
  have lower := abundance_lower (residual_exponent_lower pr h2 bal) pr bal
  obtain ⟨budget,_⟩ := balance_coordinates pr h3 bal
  obtain ⟨closed,uniq⟩ := residual_edges pr h3 bal
  by_contra no
  apply (not_lt_of_ge lower) (Seventeen.absent_bound pr _ closed uniq (by omega))
  intro q h
  have neq : q ≠ 17 := fun e => no (e ▸ h)
  have other := absent q h
  simp only [mem_insert,mem_singleton] at other ⊢
  tauto

/-- At least one of the two simple primes 47 and 53 divides every member of
the registered exponent-19 family. -/
theorem fortyseven_or_fiftythree_registered {n : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (repeatOdd : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3) (exponent : n.factorization 3=19) :
    47 ∈ residualSupport n ∨ 53 ∈ residualSupport n := by
  obtain ⟨pr,absent,bal⟩ := registered_support_balance perfect repeatOdd exponent
  have h2 : 2 ∉ residualSupport n := fun h => absent 2 h (by decide)
  have h3 : 3 ∉ residualSupport n := fun h => absent 3 h (by decide)
  have lower := abundance_lower (residual_exponent_lower pr h2 bal) pr bal
  obtain ⟨budget,_⟩ := balance_coordinates pr h3 bal
  obtain ⟨closed,uniq⟩ := residual_edges pr h3 bal
  by_contra! pair
  apply (not_lt_of_ge lower) (Seventeen.absent_bound_cases (D₀ := {47,53}) (Or.inr rfl) _ pr absent closed uniq (by omega))
  intro q h mem
  simp only [mem_insert,mem_singleton] at mem
  rcases mem with rfl|rfl
  · exact pair.1 h
  · exact pair.2 h

/-- Cancel the now mandatory 17 and its successor 18 from the residual identity. -/
theorem balance_after_seventeen {n : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (repeatOdd : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3) (exponent : n.factorization 3=19) :
    let a := padicValNat 2 n
    let Q := (residualSupport n).erase 17
    2^23*(2^a+1)*(∏ q ∈ Q, (q+1)) = 2^a*3^12*17*(∏ q ∈ Q, q) := by
  obtain ⟨_,_,bal⟩ := registered_support_balance perfect repeatOdd exponent
  have h17 := seventeen_registered perfect repeatOdd exponent
  rw [←mul_prod_erase (residualSupport n) (fun q => q+1) h17,
    ←mul_prod_erase (residualSupport n) (fun q : ℕ => q) h17] at bal
  dsimp only
  norm_num at bal ⊢
  linarith only [bal]

private theorem seventeen_seed_iff (a : ℕ) : 17 ∣ 2^a+1 ↔ a%8=4 := by
  have split : a%8+8*(a/8) = a := Nat.mod_add_div a 8
  have periodic : 2^a ≡ 2^(a%8) [MOD 17] := by
    calc
      2^a = 2^(a%8)*(2^8)^(a/8) := by rw [←pow_mul,←pow_add,split]
      _ ≡ 2^(a%8)*1^(a/8) [MOD 17] := Nat.ModEq.mul_left _ ((by decide : 2^8 ≡ 1 [MOD 17]).pow _)
      _ = _ := by simp
  have eq := periodic.add_right 1
  have hrem : (a%8) < 8 := Nat.mod_lt _ (by decide)
  rw [Nat.dvd_iff_mod_eq_zero]
  change (2^a+1)%17 = (2^(a%8)+1)%17 at eq
  rw [eq]
  generalize a%8=t at *
  interval_cases t <;> decide

/-- In all residue classes except 4 mod 8 the mandatory 17 has a unique
residual parent, which is at least 67. -/
theorem parent_of_seventeen {n : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (repeatOdd : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3) (exponent : n.factorization 3=19)
    (residue : (padicValNat 2 n)%8 ≠ 4) :
    ∃! r, r ∈ residualSupport n ∧ 67 ≤ r ∧ 17 ∣ r+1 := by
  obtain ⟨pr,absent,bal⟩ := registered_support_balance perfect repeatOdd exponent
  have h3 : 3 ∉ residualSupport n := fun h => absent 3 h (by decide)
  have h17 := seventeen_registered perfect repeatOdd exponent
  obtain ⟨_,coords⟩ := balance_coordinates pr h3 bal
  obtain ⟨_,uniq⟩ := residual_edges pr h3 bal
  have coord := coords 17 (by decide) (by decide)
  have nr := fun h => residue ((seventeen_seed_iff _).mp h)
  rw [if_pos h17,Nat.factorization_eq_zero_of_not_dvd nr,zero_add] at coord
  have parent : ∃ r ∈ residualSupport n, 17 ∣ r+1 := by
    by_contra! bad
    have z : (∑ r ∈ residualSupport n, (r+1).factorization 17)=0 :=
      sum_eq_zero fun r h => Nat.factorization_eq_zero_of_not_dvd (bad r h)
    omega
  obtain ⟨r,hr,hd⟩ := parent
  have gap := Seventeen.mixed_growth (pr r hr) (fun e => absent r hr (by rw [e]; decide))
    (by decide : Nat.Prime 17) (by decide) hd (by decide)
  exact ⟨r,⟨hr,by omega,hd⟩,fun t ht => uniq 17 (by decide) (by decide) (by decide) t ht.1 r hr ht.2.2 hd⟩

/-- In the odd branch, 17 uses two successor factors of 3 and is never a
seed prime. This cost is additional to every seed factor congruent to 2 mod 3. -/
theorem odd_seed_disjoint_capacity {n a d : ℕ} {U : Finset ℕ}
    (perfect : Erdos1052.IsUnitaryPerfect n)
    (repeatOdd : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3) (exponent : n.factorization 3=19)
    (form : padicValNat 2 n=a) (odd : Odd a) (divides : d ∣ a) (subU : U ⊆ residualSupport n)
    (outside : ∀ q ∈ U, ¬ q ∣ 2^a+1) :
    (2^a+1).factorization 3 + modThreeWeight (2^d+1) + (∑ q ∈ U,(q+1).factorization 3) ≤ 14 := by
  classical
  obtain ⟨pr,absent,bal⟩ := registered_support_balance perfect repeatOdd exponent
  rw [form] at bal
  have h3 : 3 ∉ residualSupport n := fun h => absent 3 h (by decide)
  obtain ⟨total,_⟩ := balance_coordinates pr h3 bal
  obtain ⟨R,sub,card,roots,_⟩ := divisor_seed_witnesses (m := modThreeWeight (2^d+1)) (B := 0)
    odd divides le_rfl (by intros; omega) pr h3 bal
  have disjoint : U ⊆ residualSupport n \ R := by
    intro q hu
    exact mem_sdiff.mpr ⟨subU hu,fun hr => outside q hu (roots q hr).2.2.1⟩
  have le := sum_le_sum_of_subset (f := fun q : ℕ => (q+1).factorization 3) disjoint
  have paid : R.card ≤ ∑ r ∈ R, (r+1).factorization 3 := by
    calc
      _ = ∑ _q ∈ R, 1 := by simp
      _ ≤ _ := sum_le_sum fun r hr => Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero r)
        (by have := (roots r hr).2.1; omega)
  have id := sum_sdiff (f := fun q : ℕ => (q+1).factorization 3) sub
  omega

theorem odd_seed_named_capacity {n a d : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (repeatOdd : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3) (exponent : n.factorization 3=19)
    (form : padicValNat 2 n=a) (odd : Odd a) (divides : d ∣ a) :
    (2^a+1).factorization 3 + modThreeWeight (2^d+1) + (if 47 ∈ residualSupport n then 1 else 0) +
      (if 53 ∈ residualSupport n then 3 else 0) ≤ 12 := by
  classical
  let U := ({17,47,53}:Finset ℕ).filter (· ∈ residualSupport n)
  have h17 := seventeen_registered perfect repeatOdd exponent
  have upper := odd_seed_disjoint_capacity (U := U) perfect repeatOdd exponent form odd divides
    (fun q h => (mem_filter.mp h).2) (by
      intro q h root
      have mem := (mem_filter.mp h).1
      simp only [mem_insert,mem_singleton] at mem
      rcases mem with rfl|rfl|rfl
      · have := (seventeen_seed_iff a).mp root
        obtain ⟨k,hk⟩ := odd
        omega
      · have := seed_prime_mod_eight (by decide : Nat.Prime 47) (by decide) odd root
        omega
      · have := seed_prime_mod_eight (by decide : Nat.Prime 53) (by decide) odd root
        omega)
  have v17 : (17+1:ℕ).factorization 3=2 := by decide +kernel
  have v47 : (47+1:ℕ).factorization 3=1 := by decide +kernel
  have v53 : (53+1:ℕ).factorization 3=3 := by decide +kernel
  simp only [U,sum_filter,sum_insert (by decide : (17:ℕ) ∉ ({47,53}:Finset ℕ)),
    sum_insert (by decide : (47:ℕ) ∉ ({53}:Finset ℕ)),sum_singleton,h17,if_true,v17,v47,v53] at upper
  omega

theorem odd_seed_capacity_registered {n a d : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (repeatOdd : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3) (exponent : n.factorization 3=19)
    (form : padicValNat 2 n=a) (odd : Odd a) (divides : d ∣ a) :
    (2^a+1).factorization 3 + modThreeWeight (2^d+1) ≤ 12 := by
  have upper := odd_seed_named_capacity perfect repeatOdd exponent form odd divides
  omega

/-- The 3-adic exponent of a and its prime factors congruent to 2 mod 3
share a total allowance of eleven, counting multiplicities. -/
theorem odd_joint_capacity {n a : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (repeatOdd : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3) (exponent : n.factorization 3=19)
    (form : padicValNat 2 n=a) (odd : Odd a) :
    a.factorization 3 + modThreeWeight a ≤ 11 := by
  have upper := odd_seed_capacity_registered perfect repeatOdd exponent form odd (dvd_refl a)
  have lower := odd_seed_weight odd
  have lte := padicValNat.pow_add_pow (p := 3) (x := 2) (y := 1)
    (by decide : Odd 3) (by decide) (by decide) odd
  rw [one_pow] at lte
  rw [Nat.factorization_def _ Nat.prime_three] at upper ⊢
  have unit : padicValNat 3 (2+1)=1 := by decide +kernel
  omega

/-- A bound shared by the 3-adic multiplicity and all prime factors 2 mod 3
of an odd exponent. Presence of 53 reduces it by at least two more units. -/
theorem odd_joint_ten {n a : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (repeatOdd : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3) (exponent : n.factorization 3=19)
    (form : padicValNat 2 n=a) (odd : Odd a) :
    a.factorization 3 + modThreeWeight a ≤ 10 ∧
      (53 ∈ residualSupport n → a.factorization 3 + modThreeWeight a ≤ 8) := by
  have upper := odd_seed_named_capacity perfect repeatOdd exponent form odd (dvd_refl a)
  have lower := odd_seed_weight odd
  have pair := fortyseven_or_fiftythree_registered perfect repeatOdd exponent
  have lte := padicValNat.pow_add_pow (p := 3) (x := 2) (y := 1)
    (by decide : Odd 3) (by decide) (by decide) odd
  rw [one_pow] at lte
  rw [Nat.factorization_def _ Nat.prime_three] at upper
  simp only [Nat.factorization_def _ Nat.prime_three]
  have unit : padicValNat 3 (2+1)=1 := by decide +kernel
  by_cases l : 47 ∈ residualSupport n <;> by_cases r : 53 ∈ residualSupport n <;> simp_all <;> omega

/-- At most eleven prime factors congruent to 2 mod 3 occur in an odd exponent,
with multiplicity and without a lower cutoff on their size. -/
theorem odd_exponent_eleven {n a : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (repeatOdd : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3) (exponent : n.factorization 3=19)
    (form : padicValNat 2 n=a) (odd : Odd a) : modThreeWeight a ≤ 11 := by
  have upper := odd_seed_capacity_registered perfect repeatOdd exponent form odd (dvd_refl a)
  have lower := odd_seed_weight odd
  have ds : 3 ∣ 2^a+1 := by simpa using Odd.nat_add_dvd_pow_add_pow 2 1 odd
  have pos := Nat.prime_three.factorization_pos_of_dvd (by positivity) ds
  omega

/-- For the entire exponent-19 family, at least seven of the fourteen
residual powers of 3 are supplied by primes at most 150000. -/
theorem finite_capped_budget_registered {n : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (repeatOdd : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3) (exponent : n.factorization 3 = 19) :
    7 ≤ ∑ q ∈ (residualSupport n).filter (fun q => q ≤ 150000), cost q := by
  classical
  let Q := residualSupport n
  let S := Q.filter (fun q => q ≤ 150000)
  let a := padicValNat 2 n
  obtain ⟨pr,absent,bal⟩ := registered_support_balance perfect repeatOdd exponent
  have h2 : 2 ∉ Q := fun h => absent 2 h (by decide)
  have h3 : 3 ∉ Q := fun h => absent 3 h (by decide)
  have age := residual_exponent_lower pr h2 bal
  obtain ⟨budget,_⟩ := balance_coordinates pr h3 bal
  obtain ⟨closed,uniq⟩ := residual_edges pr h3 bal
  have tail := ForestSix.Cutoff.tail_cutoff pr h2 closed uniq (by omega)
  change 7 ≤ ∑ q ∈ S, cost q
  by_contra! small
  have sub : S ⊆ Q := filter_subset _ _
  have low := capped_six_budget_bound (S := S) (fun q h => pr q (sub h)) (fun q h => absent q (sub h))
    (by
      intro q hq n2 n3 r hr hd
      have gap := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_mul_le hq n2 (pr r (sub hr))
        (fun eq => h2 (eq ▸ sub hr)) hd
      have lim := (mem_filter.mp hr).2
      exact mem_filter.mpr ⟨closed q hq n2 n3 r (sub hr) hd,by omega⟩)
    (fun q hq n2 n3 r hr t ht => uniq q hq n2 n3 r (sub hr) t (sub ht)) (by omega)
  have lower := abundance_lower age pr bal
  change _ ≤ ∏ q ∈ Q, abundance q at lower
  rw [←prod_filter_mul_prod_filter_not Q (fun q => q ≤ 150000)] at lower
  simp only [not_le] at lower
  have all := mul_lt_mul_of_lt_of_le_of_pos_of_nonneg low tail
    (prod_pos fun q h => abundance_pos (pr q (mem_filter.mp h).1).two_le) (by norm_num)
  have contradiction := lower.trans_lt all
  exact (by decide +kernel : ¬ (3^14:ℚ)/(2^22+1) < 11398/10000*((1+2/150000)^32*(150001/149997))) contradiction

theorem finite_budget_registered {n : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (repeatOdd : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3) (exponent : n.factorization 3 = 19) :
    7 ≤ ∑ q ∈ (residualSupport n).filter (fun q => q ≤ 150000), (q+1).factorization 3 :=
  (finite_capped_budget_registered perfect repeatOdd exponent).trans (sum_le_sum fun q _ => cost_le q)

/-- Three distinct small residual primes must be 2 modulo 3. -/
theorem three_small_primes_registered {n : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (repeatOdd : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3) (exponent : n.factorization 3=19) :
    3 ≤ ((residualSupport n).filter (fun q => q ≤ 150000 ∧ 3 ∣ q+1)).card := by
  classical
  let S := (residualSupport n).filter (fun q => q ≤ 150000)
  let M := S.filter (fun q => 3 ∣ q+1)
  have total := finite_capped_budget_registered perfect repeatOdd exponent
  change 7 ≤ ∑ q ∈ S, cost q at total
  have eq : (∑ q ∈ M, cost q) = ∑ q ∈ S, cost q := by
    apply sum_subset (filter_subset _ _)
    intro q h hn
    have h3 : ¬ 3 ∣ q+1 := fun hd => hn (mem_filter.mpr ⟨h,hd⟩)
    simp [cost,h3,show ¬ 9 ∣ q+1 from fun h => h3 (dvd_trans (by decide : 3 ∣ 9) h),
      show ¬ 27 ∣ q+1 from fun h => h3 (dvd_trans (by decide : 3 ∣ 27) h)]
  have le : (∑ q ∈ M, cost q) ≤ M.card*3 := by
    calc
      _ ≤ ∑ _q ∈ M, 3 := sum_le_sum fun q _ => by unfold cost; split_ifs <;> decide
      _ = _ := by simp
  have meq : M = (residualSupport n).filter (fun q => q ≤ 150000 ∧ 3 ∣ q+1) := by
    ext q
    simp [M,S,and_assoc]
  rw [←meq]
  omega

/-- When the exponent is supported above 75000, or is divisible by 2^17,
every small residual prime has one and only one parent in the residual support. -/
theorem finite_parents_registered {n : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (repeatOdd : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3) (exponent : n.factorization 3=19)
    (branch : (∀ p, p.Prime → p ∣ padicValNat 2 n → 75000 ≤ p) ∨ 2^17 ∣ padicValNat 2 n) :
    ∀ q ∈ residualSupport n, q ≤ 150000 → ∃! r, r ∈ residualSupport n ∧ q ∣ r+1 := by
  obtain ⟨pr,absent,bal⟩ := registered_support_balance perfect repeatOdd exponent
  have h3 : 3 ∉ residualSupport n := fun h => absent 3 h (by decide)
  obtain ⟨_,coords⟩ := balance_coordinates pr h3 bal
  obtain ⟨_,unique⟩ := residual_edges pr h3 bal
  intro q hq small
  have n2 : q ≠ 2 := fun eq => absent q hq (by rw [eq]; decide)
  have n3 : q ≠ 3 := fun eq => absent q hq (by rw [eq]; decide)
  have positive := Nat.sub_pos_of_lt (pr q hq).one_lt
  have noRoot : ¬ q ∣ 2^(padicValNat 2 n)+1 := by
    intro root
    rcases branch with rough | dyadic
    · obtain ⟨p,hp,hd,div⟩ := seed_root_order (pr q hq) n2 n3 root
      have := rough p hp hd
      have := Nat.le_of_dvd positive div
      omega
    · have := Nat.le_of_dvd positive (dyadic_seed_order (pr q hq) n2 dyadic root)
      norm_num at this
      omega
  have coord := coords q n2 n3
  rw [if_pos hq,Nat.factorization_eq_zero_of_not_dvd noRoot,zero_add] at coord
  have found : ∃ r ∈ residualSupport n, q ∣ r+1 := by
    by_contra! bad
    have zero : (∑ r ∈ residualSupport n, (r+1).factorization q) = 0 :=
      sum_eq_zero fun r h => Nat.factorization_eq_zero_of_not_dvd (bad r h)
    omega
  obtain ⟨r,hr,hd⟩ := found
  exact ⟨r,⟨hr,hd⟩,fun t ht => unique q (pr q hq) n2 n3 t ht.1 r hr ht.2 hd⟩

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
  obtain ⟨closedQ,uniqQ⟩ := residual_edges pr h3 bal
  have closed (q : ℕ) (prime : q.Prime) (n2 : q ≠ 2) (n3 : q ≠ 3) (r : ℕ)
      (hr : r ∈ S) (hd : q ∣ r+1) : q ∈ S :=
    mem_sdiff.mpr ⟨closedQ q prime n2 n3 r (ssub hr) hd,fun h => terminal q h r (ssub hr) hd⟩
  have rest := six_budget_bound (S := S) (fun q h => pr q (ssub h))
    (fun q h => absent q (ssub h)) closed
    (fun q hq n2 n3 r hr t ht => uniqQ q hq n2 n3 r (ssub hr) t (ssub ht)) (show (∑ q ∈ S, _) ≤ 6 by change (∑ q ∈ Q \ R, _) ≤ 6; omega)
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
  have impossible := (abundance_lower age pr bal).trans_lt total
  exact (by decide +kernel : ¬ (3^14:ℚ)/(2^22+1) < (11398/10000)*((14554/14553)^7)) impossible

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

/-- The sharpened exponent bound allows arbitrary additional factors of a. -/
theorem high_power_divisor_registered {n p k : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (repeatOdd : ∀ q, q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n ↔ q=3) (exponent : n.factorization 3=19)
    (hp : p.Prime) (op : Odd p) (hm : p%3=2) (hk : 7 ≤ k)
    (oa : Odd (padicValNat 2 n)) (divides : p^k ∣ padicValNat 2 n) : p < 7276 ∧ k ≤ 11 := by
  have prev := prime_divisor_bound_registered perfect repeatOdd exponent hp op hm hk oa divides
  have cap := odd_seed_capacity_registered perfect repeatOdd exponent rfl oa divides
  have lower := prime_power_seed_weight op hm k
  have ds : 3 ∣ 2^(padicValNat 2 n)+1 := by simpa using Odd.nat_add_dvd_pow_add_pow 2 1 oa
  have pos := Nat.prime_three.factorization_pos_of_dvd (by positivity) ds
  exact ⟨prev.1,by omega⟩

theorem high_power_divisor_ten {n p k : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (repeatOdd : ∀ q, q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n ↔ q=3) (exponent : n.factorization 3=19)
    (hp : p.Prime) (op : Odd p) (hm : p%3=2) (hk : 7 ≤ k)
    (oa : Odd (padicValNat 2 n)) (divides : p^k ∣ padicValNat 2 n) : p < 7276 ∧ k ≤ 10 := by
  have prev := high_power_divisor_registered perfect repeatOdd exponent hp op hm hk oa divides
  have cap := odd_seed_named_capacity perfect repeatOdd exponent rfl oa divides
  have lower := prime_power_seed_weight op hm k
  have pair := fortyseven_or_fiftythree_registered perfect repeatOdd exponent
  have ds : 3 ∣ 2^(padicValNat 2 n)+1 := by simpa using Odd.nat_add_dvd_pow_add_pow 2 1 oa
  have pos := Nat.prime_three.factorization_pos_of_dvd (by positivity) ds
  by_cases l : 47 ∈ residualSupport n <;> by_cases r : 53 ∈ residualSupport n <;> simp_all <;> omega

/-- Explicit uniform bound for the odd prime-power branch with exponent at least seven. -/
theorem sharp_prime_power_registered {n p k : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (repeatOdd : ∀ q, q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n ↔ q=3) (exponent : n.factorization 3=19)
    (hp : p.Prime) (op : Odd p) (hm : p%3=2) (hk : 7 ≤ k)
    (form : padicValNat 2 n = p^k) :
    p < 7276 ∧ k ≤ 11 ∧ padicValNat 2 n ≤ 7275^11 := by
  obtain ⟨bound,w⟩ := high_power_divisor_registered perfect repeatOdd exponent hp op hm hk
    (form ▸ op.pow (n := k)) (form ▸ dvd_refl _)
  exact ⟨bound,w,form.le.trans ((Nat.pow_le_pow_left (by omega : p ≤ 7275) k).trans
    (Nat.pow_le_pow_right (by decide) w))⟩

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
