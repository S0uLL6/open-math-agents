import SeedBudget.FiniteWindow

namespace Erdos1052SeedBudget

open Finset ForestSix

private theorem subset_abundance_below {n : ℕ} {S : Finset ℕ} (perf : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3) (exp : n.factorization 3=19)
    (sub : S ⊆ residualSupport n) : (∏ q ∈ S, abundance q) < (3^14:ℚ)/2^22 := by
  obtain ⟨pr,_,bal⟩ := registered_support_balance perf rep exp
  have one (q : ℕ) (hq : q ∈ residualSupport n) : 1 ≤ abundance q := by
    rw [abundance_eq,le_div_iff₀ (by exact_mod_cast (pr q hq).pos)]
    linarith
  apply lt_of_le_of_lt (prod_le_prod_of_subset_of_one_le sub
    (fun q h => zero_le_one.trans (one q (sub h))) (fun q h _ => one q h))
  rw [abundance_formula pr bal]
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  ring_nf
  norm_num

/-- Positivity of the integer numerator of the gap gives a precision
depending only on the product of the primes selected so far. -/
theorem extend_by_denominator {n : ℕ} {S : Finset ℕ} (perf : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3) (exp : n.factorization 3=19)
    (sub : S ⊆ residualSupport n)
    (big : 2*3^14*(∏ q ∈ S,q) ≤ 2^(padicValNat 2 n)) :
    ∃ r ∈ residualSupport n, r ∉ S ∧ r ≤ (2^29*(∏ q ∈ S,q))^2 := by
  obtain ⟨pr,_,_⟩ := registered_support_balance perf rep exp
  let N := ∏ q ∈ S, (q+1)
  let D := ∏ q ∈ S, q
  let m := 2*3^14*D
  have dpos : 0 < D := prod_pos (fun q hq => (pr q (sub hq)).pos)
  have dr : (0:ℚ) < D := by exact_mod_cast dpos
  have form : (∏ q ∈ S, abundance q)=(N:ℚ)/D := by
    simp only [N,D,Nat.cast_prod,Nat.cast_add,Nat.cast_one,abundance_eq,prod_div_distrib]
  have gap := subset_abundance_below perf rep exp sub
  rw [form,div_lt_div_iff₀ dr (by positivity)] at gap
  have integral : N*2^22+1 ≤ 3^14*D := Nat.succ_le_of_lt (by exact_mod_cast gap)
  have plus : (N:ℚ)*2^22+1 ≤ 3^14*D := by exact_mod_cast integral
  have clearance : 2*((3^14:ℚ)/2^22) ≤ (m:ℚ)*((3^14:ℚ)/2^22-∏ q ∈ S, abundance q) := by
    rw [form]
    dsimp [m]
    push_cast
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right plus dr.le]
  obtain ⟨r,rm,new,lim⟩ := finite_extension_registered perf rep exp sub clearance big
  refine ⟨r,rm,new,lim.trans ?_⟩
  change 1024*(m+1)^2 ≤ (2^29*D)^2
  have mult : 32*(m+1) ≤ 2^29*D := by dsimp [m]; omega
  calc
    _ = (32*(m+1))^2 := by ring
    _ ≤ _ := Nat.pow_le_pow_left mult 2

/-- The factor 2^29 absorbs both the threshold for detecting a new prime
and its product with all earlier selected primes. -/
theorem explicit_residual_exponent {n : ℕ} (perf : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3) (exp : n.factorization 3=19) :
    padicValNat 2 n < 29*3^(residualSupport n).card := by
  classical
  let Q := residualSupport n
  let a := padicValNat 2 n
  by_contra! bad
  change 29*3^Q.card ≤ a at bad
  have build (k : ℕ) (small : k ≤ Q.card+1) :
      ∃ S ⊆ Q, S.card=k ∧ 2^29*(∏ q ∈ S,q) ≤ 2^(29*3^k) := by
    induction k with
    | zero => exact ⟨∅,empty_subset _,by simp,by simp⟩
    | succ k ih =>
      obtain ⟨S,sub,count,prod⟩ := ih (by omega)
      have kQ : k ≤ Q.card := by omega
      have scale : 29*3^k ≤ a := (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) kQ)).trans bad
      have m : 2*3^14*(∏ q ∈ S,q) ≤ 2^a :=
        (Nat.mul_le_mul_right _ (by decide : 2*3^14 ≤ 2^29)).trans (prod.trans
          (Nat.pow_le_pow_right (by decide) scale))
      obtain ⟨r,rm,new,lim⟩ := extend_by_denominator perf rep exp sub m
      refine ⟨insert r S,insert_subset_iff.mpr ⟨rm,sub⟩,by simp [new,count],?_⟩
      rw [prod_insert new]
      let d := ∏ q ∈ S,q
      calc
        2^29*(r*d) = r*(2^29*d) := by ring
        _ ≤ (2^29*d)^2*(2^29*d) := Nat.mul_le_mul_right _ lim
        _ = (2^29*d)^3 := by ring
        _ ≤ (2^(29*3^k))^3 := Nat.pow_le_pow_left prod 3
        _ = _ := by rw [←pow_mul,pow_succ (3:ℕ) k,Nat.mul_assoc]
  obtain ⟨S,sub,count,_⟩ := build (Q.card+1) le_rfl
  have := card_le_card sub
  omega

/-- A completely explicit bound on the exact exponent from the sole
remaining successor count, uniform in n, prior to any registered sieves. -/
theorem explicit_successor_exponent {n : ℕ} (perf : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3) (exp : n.factorization 3=19) :
    padicValNat 2 n < 29*3^(2*(nonseedWithOneModThreeFactors n).card+56) := by
  have nc := residual_card_from_uncharged perf rep exp
  have ec := uncharged_count_from_successors perf rep exp
  exact (explicit_residual_exponent perf rep exp).trans_le
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega)))

end Erdos1052SeedBudget
