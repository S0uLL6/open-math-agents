module

public import SeedBudget.SeedCharge
public import SeedBudget.SeedResidue
public import SeedBudget.CyclotomicLayers
public import SeedBudget.SeedWeight

/-! A restriction on all odd exponents, using the exact exponent-19 residual balance. -/
public section
namespace Erdos1052SeedBudget
open Finset

private theorem valid_of_primes {ps : List ℕ} (hn : ps.Nodup)
    (hp : ∀ p ∈ ps, p.Prime ∧ 2 < p) : validLayers ps := by
  induction ps with
  | nil => trivial
  | cons p ps ih =>
    obtain ⟨prime, large⟩ := hp p (by simp)
    have tail (q : ℕ) (hq : q ∈ ps) := hp q (by simp [hq])
    refine ⟨prime, large, ?_, ih hn.of_cons tail⟩
    have no : p ∉ ps := (List.nodup_cons.mp hn).1
    clear ih hp hn
    induction ps with
    | nil => simpa using prime.not_dvd_one
    | cons q qs ih =>
      rw [List.prod_cons]
      intro h
      rcases prime.dvd_mul.mp h with h | h
      · have eq := (Nat.prime_dvd_prime_iff_eq prime (tail q (by simp)).1).mp h
        exact no (by simp [eq])
      · exact ih (fun v hv => tail v (by simp [hv])) (fun h => no (by simp [h])) h

theorem weight_lower {a : ℕ} (ha : Odd a) : 2 ^ a.primeFactors.card ≤ seedWeight (2^a+1) := by
  let ps := a.primeFactors.toList
  have hp (p : ℕ) (hm : p ∈ ps) : p.Prime ∧ 2 < p := by
    have hmem : p ∈ a.primeFactors := by simpa [ps] using hm
    obtain ⟨pr, dvd, _⟩ := Nat.mem_primeFactors.mp hmem
    have odd := ha.of_dvd_nat dvd
    have ge := pr.two_le
    obtain ⟨k, hk⟩ := odd
    exact ⟨pr, by omega⟩
  have hv := valid_of_primes (ps := ps) (Finset.nodup_toList _) hp
  let L := (layerIndices ps).map layerValue
  have hmod (n : ℕ) (hn : n ∈ L) : n%4 = 3 := by
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hn
    exact layerValue_mod_four hv hd
  have hl := weight_list hmod
  have len : L.length = 2 ^ a.primeFactors.card := by simp [L, layer_count, ps]
  have d : ps.prod ∣ a := by simpa [ps, Finset.prod_toList] using Nat.prod_primeFactors_dvd a
  obtain ⟨k, hk⟩ := d
  have hkodd : Odd k := ha.of_dvd_nat (hk ▸ dvd_mul_left _ _)
  have hd : 2 ^ ps.prod + 1 ∣ 2 ^ a + 1 := by
    have H := Odd.nat_add_dvd_pow_add_pow (2^ps.prod) 1 hkodd
    simpa [hk, pow_mul] using H
  change L.length ≤ seedWeight L.prod at hl
  rw [len, show L.prod = 2^ps.prod+1 from layerValue_product hv] at hl
  exact hl.trans (weight_dvd (by positivity) hd)

theorem balance_coordinate {a : ℕ} {Q : Finset ℕ}
    (prime : ∀ q ∈ Q, q.Prime)
    (balance : 2^22*(2^a+1)*(∏ q ∈ Q, (q+1)) = 2^a*3^14*(∏ q ∈ Q, q)) (p : ℕ) :
    (2^22).factorization p + (2^a+1).factorization p +
      (∑ q ∈ Q, (q+1).factorization p) = (2^a).factorization p + (3^14).factorization p +
      (if p ∈ Q then 1 else 0) := by
  have prod0 : (∏ q ∈ Q, q) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun q h => (prime q h).ne_zero)
  have succ0 : (∏ q ∈ Q, (q+1)) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun q _ => Nat.succ_ne_zero q)
  have coord (p : ℕ) := congrArg (fun x : ℕ => x.factorization p) balance
  have H := coord p
  change (2^22*(2^a+1)*(∏ q ∈ Q, (q+1))).factorization p =
    (2^a*3^14*(∏ q ∈ Q, q)).factorization p at H
  rw [Nat.factorization_mul (by positivity) succ0, Finsupp.add_apply,
      Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
      Nat.factorization_prod_apply (fun q _ => Nat.succ_ne_zero q),
      Nat.factorization_mul (by positivity) prod0, Finsupp.add_apply,
      Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
      Nat.factorization_prod_apply (fun q h => (prime q h).ne_zero)] at H
  have D : (∑ q ∈ Q, q.factorization p) = if p ∈ Q then 1 else 0 := by
    calc
      _ = ∑ q ∈ Q, if q = p then 1 else 0 := by
        apply Finset.sum_congr rfl
        intro q hq
        rw [(prime q hq).factorization, Finsupp.single_apply]
      _ = _ := Finset.sum_ite_eq' _ _ _
  rwa [D] at H

theorem balance_coordinates {a : ℕ} {Q : Finset ℕ}
    (prime : ∀ q ∈ Q, q.Prime) (h3 : 3 ∉ Q)
    (balance : 2^22*(2^a+1)*(∏ q ∈ Q, (q+1)) = 2^a*3^14*(∏ q ∈ Q, q)) :
    ((2^a+1).factorization 3 + (∑ q ∈ Q, (q+1).factorization 3) = 14) ∧
    (∀ p : ℕ, p ≠ 2 → p ≠ 3 → (2^a+1).factorization p + (∑ q ∈ Q, (q+1).factorization p) =
      if p ∈ Q then 1 else 0) := by
  have val := balance_coordinate prime balance
  constructor
  · have V := val 3
    simp only [Nat.prime_two.factorization_pow, Nat.prime_three.factorization_pow,
      Finsupp.single_apply] at V
    simpa [h3] using V
  · intro p h2 h3'
    have V := val p
    simp only [Nat.prime_two.factorization_pow, Nat.prime_three.factorization_pow,
      Finsupp.single_apply] at V
    simpa [Ne.symm h2, Ne.symm h3'] using V

/-- The odd-exponent seed uses at most fourteen primes 3 modulo 4, counted
with multiplicity. Its non-3 witnesses draw distinct units from successor valuations. -/
theorem weight_upper {a : ℕ} {Q : Finset ℕ} (ha : Odd a)
    (prime : ∀ q ∈ Q, q.Prime) (h3 : 3 ∉ Q)
    (balance : 2^22*(2^a+1)*(∏ q ∈ Q, (q+1)) = 2^a*3^14*(∏ q ∈ Q, q)) :
    seedWeight (2^a+1) ≤ 14 := by
  classical
  let s := 2^a+1
  let C (p : ℕ) := ∑ q ∈ Q, (q+1).factorization p
  obtain ⟨budget, simple⟩ := balance_coordinates prime h3 balance
  change s.factorization 3 + C 3 = 14 at budget
  change ∀ p : ℕ, p ≠ 2 → p ≠ 3 → s.factorization p + C p = if p ∈ Q then 1 else 0 at simple
  have one (p : ℕ) (h2 : p ≠ 2) (h3' : p ≠ 3) : s.factorization p + C p ≤ 1 := by
    rw [simple p h2 h3']; split <;> omega
  have contrib {r q : ℕ} (pr : r.Prime) (hq : q ∈ Q) (hd : r ∣ q+1) : 1 ≤ C r :=
    (show 1 ≤ (q+1).factorization r from pr.factorization_pos_of_dvd (Nat.succ_ne_zero _) hd).trans
      (Finset.single_le_sum (f := fun x => (x+1).factorization r) (fun _ _ => Nat.zero_le _) hq)
  let F := s.primeFactors.filter (fun p => p%4=3)
  let T := F.erase 3
  have root (q : ℕ) (hq : q ∈ T) : q ∈ Q ∧ q.Prime ∧ q ≠ 3 ∧ q%8=3 ∧ q ∣ s := by
    have he := Finset.mem_filter.mp (Finset.mem_of_mem_erase hq)
    obtain ⟨pr, dvd, hnz⟩ := Nat.mem_primeFactors.mp he.1
    have h3' := Finset.ne_of_mem_erase hq
    have hm : q%4=3 := he.2
    have h2 : q ≠ 2 := by omega
    have H := simple q h2 h3'
    have pos := pr.factorization_pos_of_dvd hnz dvd
    have mem : q ∈ Q := by by_contra h; simp [h] at H; omega
    have qm := seed_prime_mod_eight pr h2 ha dvd
    exact ⟨mem, pr, h3', by omega, dvd⟩
  have count : T.card ≤ C 3 := by
    apply charge_count root
    · intro r pr h2 h3' q hq hd
      have h := contrib pr hq hd
      have H := simple r h2 h3'
      by_contra bad
      simp [bad] at H
      omega
    · intro r pr h2 h3' q hq u hu hd hd'
      by_contra ne
      have subset : ({q,u} : Finset ℕ) ⊆ Q := by
        intro x hx
        rcases Finset.mem_insert.mp hx with e | hu'
        · exact e ▸ hq
        · exact (Finset.mem_singleton.mp hu') ▸ hu
      have H := Finset.sum_le_sum_of_subset (f := fun x => (x+1).factorization r) subset
      rw [Finset.sum_pair ne] at H
      have hq' : 1 ≤ (q+1).factorization r := pr.factorization_pos_of_dvd (Nat.succ_ne_zero _) hd
      have hu' : 1 ≤ (u+1).factorization r := pr.factorization_pos_of_dvd (Nat.succ_ne_zero _) hd'
      have cap := one r h2 h3'
      change _ ≤ C r at H
      omega
    · intro r pr h2 h3' hs q hq hd
      have pos := pr.factorization_pos_of_dvd (show s ≠ 0 by dsimp [s]; positivity) hs
      have h := contrib pr hq hd
      have cap := one r h2 h3'
      omega
  have sumT : (∑ p ∈ T, s.factorization p) = T.card := by
    calc
      _ = ∑ _p ∈ T, 1 := by
        apply Finset.sum_congr rfl
        intro p hp
        obtain ⟨_, pr, h3', hm, dvd⟩ := root p hp
        have cap := one p (by omega) h3'
        have pos := pr.factorization_pos_of_dvd (show s ≠ 0 by dsimp [s]; positivity) dvd
        omega
      _ = _ := by simp
  change seedWeight s ≤ 14
  rw [weight_sum]
  change (∑ p ∈ F, s.factorization p) ≤ 14
  by_cases h : 3 ∈ F
  · have H := F.sum_erase_add s.factorization h
    change (∑ p ∈ T, s.factorization p) + s.factorization 3 = _ at H
    omega
  · have H : T = F := Finset.erase_eq_of_notMem h
    rw [← H, sumT]
    omega

/-- An odd exponent in the exponent-19 residual balance has at most three distinct prime divisors. -/
theorem at_most_three {a : ℕ} {Q : Finset ℕ} (ha : Odd a)
    (prime : ∀ q ∈ Q, q.Prime) (h3 : 3 ∉ Q)
    (balance : 2^22*(2^a+1)*(∏ q ∈ Q, (q+1)) = 2^a*3^14*(∏ q ∈ Q, q)) :
    a.primeFactors.card ≤ 3 := by
  have upper := (weight_lower ha).trans (weight_upper ha prime h3 balance)
  by_contra! h
  have H := Nat.pow_le_pow_right (by decide : 0 < 2) (show 4 ≤ a.primeFactors.card by omega)
  omega

end Erdos1052SeedBudget
