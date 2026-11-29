import SeedBudget.LayerLeaves

namespace Erdos1052SeedBudget

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Omega

/-- The odd factor of the successor of a residual vertex. -/
@[expose] def successorOddPart (q : ℕ) := (q+1) / 2^((q+1).factorization 2)

/-- Vertices with no odd factor in their successor. -/
@[expose] noncomputable def componentLeaves (n w : ℕ) : Finset ℕ :=
  (seedComponent n w).filter fun q => successorOddPart q = 1

private theorem successor_decomposition (q : ℕ) :
    2^((q+1).factorization 2) * successorOddPart q = q+1 :=
  Nat.ordProj_mul_ordCompl_eq_self (q+1) 2

private theorem successor_oddPart_pos (q : ℕ) : 0 < successorOddPart q :=
  Nat.ordCompl_pos 2 (Nat.succ_ne_zero q)

private theorem omega_finset_product (S : Finset ℕ) (f : ℕ → ℕ)
    (nz : ∀ q ∈ S, f q ≠ 0) : Ω (∏ q ∈ S, f q) = ∑ q ∈ S, Ω (f q) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert q S hq ih =>
    have hq0 := nz q (mem_insert_self q S)
    have rest : ∀ t ∈ S, f t ≠ 0 := fun t ht => nz t (mem_insert_of_mem ht)
    rw [prod_insert hq, sum_insert hq, cardFactors_mul hq0 (prod_ne_zero_iff.mpr rest), ih rest]

/-- In every component, its number of seed factors and all excess odd
successor factors together equal its number of leaves plus its ternary cost. -/
theorem component_branch_count {n w : ℕ} (hn : RegisteredNumber n)
    (div : w ∣ 2^(padicValNat 2 n)+1) :
    Ω w + (∑ q ∈ seedComponent n w, (Ω (successorOddPart q) - 1)) =
      componentCost n w + (componentLeaves n w).card := by
  classical
  let S := seedComponent n w
  have pr : ∀ q ∈ S, q.Prime := fun q h =>
    (registered_support_balance hn.1 hn.2.1 hn.2.2.1).1 q (mem_filter.mp h).1
  have w0 := ne_zero_of_dvd_ne_zero (Nat.succ_ne_zero _) div
  have bot : (∏ q ∈ S, q) ≠ 0 := prod_ne_zero_iff.mpr fun q h => (pr q h).ne_zero
  have top : (∏ q ∈ S, (q+1)) ≠ 0 := prod_ne_zero_iff.mpr fun q _ => Nat.succ_ne_zero q
  have eq := congrArg (fun v : ℕ => Ω v) (seed_component_balance hn div)
  change Ω (w*(∏ q ∈ S, (q+1))) =
    Ω (2^(∑ q ∈ S, (q+1).factorization 2) * 3^(componentCost n w) * (∏ q ∈ S, q)) at eq
  rw [cardFactors_mul w0 top, cardFactors_mul (by positivity) bot,
    cardFactors_mul (by positivity) (by positivity), cardFactors_apply_prime_pow Nat.prime_two,
    cardFactors_apply_prime_pow Nat.prime_three,
    omega_finset_product S (fun q => q+1) (fun q _ => Nat.succ_ne_zero q),
    omega_finset_product S (fun q => q) (fun q h => (pr q h).ne_zero)] at eq
  have botSum : (∑ q ∈ S, Ω q) = S.card := by
    calc
      _ = ∑ _q ∈ S, 1 := sum_congr rfl (fun q h => cardFactors_apply_prime (pr q h))
      _ = _ := by simp
  rw [botSum] at eq
  have split (q : ℕ) : Ω (q+1) = (q+1).factorization 2 + Ω (successorOddPart q) := by
    calc
      _ = Ω (2^((q+1).factorization 2)*successorOddPart q) := congrArg _ (successor_decomposition q).symm
      _ = _ := by rw [cardFactors_mul (by positivity) (successor_oddPart_pos q).ne',
        cardFactors_apply_prime_pow Nat.prime_two]
  rw [sum_congr rfl (fun q _ => split q), sum_add_distrib] at eq
  have count (q : ℕ) :
      Ω (successorOddPart q) + (if successorOddPart q=1 then 1 else 0) =
      1+(Ω (successorOddPart q)-1) := by
    by_cases h : successorOddPart q=1
    · simp [h]
    · have pos : 0 < Ω (successorOddPart q) :=
        cardFactors_pos_iff_one_lt.mpr (by have := successor_oddPart_pos q; omega)
      simp [h]
      omega
  have c := sum_congr (s₁:=S) rfl (fun q _ => count q)
  simp only [sum_add_distrib, ←card_filter, sum_const, nsmul_eq_mul, mul_one, Nat.cast_id] at c
  change Ω w + (∑ q ∈ S, (Ω (successorOddPart q) - 1)) =
      componentCost n w + (S.filter fun q => successorOddPart q=1).card
  omega

/-- A nontrivial free component with a single leaf has one prime root
and at most one odd prime factor, even counting multiplicities, at each successor. -/
theorem single_leaf_no_branch {n w : ℕ} (hn : RegisteredNumber n)
    (div : w ∣ 2^(padicValNat 2 n)+1) (big : 1 < w) (free : componentCost n w=0)
    (one : (componentLeaves n w).card=1) :
    w.Prime ∧ ∀ q ∈ seedComponent n w,
      successorOddPart q=1 ∨ (successorOddPart q).Prime := by
  have eq := component_branch_count hn div
  rw [free,one,zero_add] at eq
  have pos := cardFactors_pos_iff_one_lt.mpr big
  refine ⟨cardFactors_eq_one_iff_prime.mp (by omega),?_⟩
  intro q hq
  have le := single_le_sum (f:=fun r => Ω (successorOddPart r)-1) (fun _ _ => Nat.zero_le _) hq
  by_cases one : successorOddPart q=1
  · exact Or.inl one
  · have qpos : 0 < Ω (successorOddPart q) :=
      cardFactors_pos_iff_one_lt.mpr (by have := successor_oddPart_pos q; omega)
    exact Or.inr (cardFactors_eq_one_iff_prime.mp (by omega))

/-- The leaf budget also bounds all layer root factors with multiplicities. -/
theorem pure_layer_root_multiplicity {n u k w : ℕ} (hn : RegisteredNumber n)
    (hu : 3 ≤ u) (hk : 2 ≤ k) (eqn : (2^u+1)*w = 2^(u*k)+1)
    (div : w ∣ 2^(padicValNat 2 n)+1) (free : componentCost n w=0) :
    Ω w * (u+Ω w) ≤ u*(k-1) := by
  have eq := component_branch_count hn div
  rw [free,zero_add] at eq
  have le : Ω w ≤ (componentLeaves n w).card := by omega
  have cap := pure_layer_leaf_budget hn hu hk eqn div free (componentLeaves n w)
    (filter_subset _ _) (by
      intro s hs
      obtain ⟨_,h⟩ := mem_filter.mp hs
      exact ⟨(s+1).factorization 2, by simpa [h] using (successor_decomposition s).symm⟩)
  exact (Nat.mul_le_mul le (Nat.add_le_add_left le u)).trans cap

end Erdos1052SeedBudget
