import SeedBudget.SixPotential
import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

namespace Erdos1052SeedBudget.ForestSix
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (tail_bound mersenne_small two_pow_of_no_odd_prime)

/-- A set of pure leaves with minimum 8191 has a uniformly bounded product. -/
theorem pure_tail {T : Finset ℕ} (big : ∀ q ∈ T, 8191 ≤ q)
    (pure : ∀ q ∈ T, ∃ k : ℕ, q+1 = 2^k) : (∏ q ∈ T, potential q) ≤ 2048/2047 := by
  have h := tail_bound _ T 8191 rfl (by decide) big (by
    intro q hq r hr lt
    obtain ⟨i,hi⟩ := pure q hq
    obtain ⟨j,hj⟩ := pure r hr
    have ij : i < j := by
      by_contra! bad
      have := Nat.pow_le_pow_right (by decide : 0 < 2) bad
      omega
    have le := Nat.pow_le_pow_right (by decide : 0 < 2) (show i+1 ≤ j by omega)
    rw [pow_succ] at le
    omega)
  have le : (∏ q ∈ T, potential q) ≤ ∏ q ∈ T, geometric q :=
    prod_le_prod (fun q h => (potential_bounds (by have := big q h; omega : 2 ≤ q)).1.le)
      fun q h => (potential_bounds (by have := big q h; omega : 2 ≤ q)).2.2
  exact le.trans (h.trans (by norm_num))

theorem leaf_product {L : Finset ℕ} (pr : ∀ q ∈ L, q.Prime)
    (absent : ∀ q ∈ L, q ∉ ({2,3,5,7,11,23,31} : Finset ℕ))
    (leaf : ∀ q ∈ L, ∀ r, r.Prime → r ∣ q+1 → r=2 ∨ r=3) :
    (∏ q ∈ L, potential q) ≤ (∏ q ∈ exceptionalLeaves, leafCap q) * (2048/2047) := by
  classical
  let E := L.filter (· ∈ exceptionalLeaves)
  let U := L.filter (· ∉ exceptionalLeaves)
  let T := U.filter (fun q => ¬ 3 ∣ q+1 ∧ 8191 ≤ q)
  have pur {q} (hq : q ∈ L) (h3 : ¬ 3 ∣ q+1) : ∃ k : ℕ, q+1=2^k := by
    apply two_pow_of_no_odd_prime
    intro r hr r2 hd
    rcases leaf q hq r hr hd with e|rfl
    · exact r2 e
    · exact h3 hd
  have pos {q} (hq : q ∈ L) := (potential_bounds (pr q hq).two_le).1
  have boundE : (∏ q ∈ E, potential q) ≤ ∏ q ∈ exceptionalLeaves, leafCap q := by
    apply (prod_le_prod (fun q h => (pos (mem_filter.mp h).1).le)
      (fun q (_ : q ∈ E) => le_max_right 1 (potential q))).trans
    exact prod_le_prod_of_subset_of_one_le (fun q h => (mem_filter.mp h).2)
      (fun q _ => le_trans zero_le_one (le_max_left _ _)) (fun q _ _ => le_max_left _ _)
  have tail := pure_tail (T := T) (fun q h => (mem_filter.mp h).2.2)
    (fun q h => pur (mem_filter.mp (mem_filter.mp h).1).1 (mem_filter.mp h).2.1)
  have other (q : ℕ) (hu : q ∈ U) (ht : q ∉ T) : potential q ≤ 1 := by
    obtain ⟨hq,he⟩ := mem_filter.mp hu
    by_cases mixed : 3 ∣ q+1
    · by_cases large : 233 ≤ q
      · exact mixed_large large mixed
      · exact (small_mixed_values (pr q hq) (by omega) mixed (absent q hq) (leaf q hq)).resolve_left he
    · have smallq : q < 8191 := by
        by_contra! big
        exact ht (mem_filter.mpr ⟨hu,mixed,big⟩)
      obtain ⟨k,hk⟩ := pur hq mixed
      have options := mersenne_small (pr q hq) hk smallq
      have no := absent q hq
      simp only [mem_insert, mem_singleton] at no
      rcases options with rfl|rfl|rfl|rfl <;> exfalso <;> tauto
  have rest : (∏ q ∈ U \ T, potential q) ≤ 1 := prod_le_one
    (fun q h => (pos (mem_filter.mp (mem_sdiff.mp h).1).1).le)
    (fun q h => other q (mem_sdiff.mp h).1 (mem_sdiff.mp h).2)
  have ubU : (∏ q ∈ U, potential q) ≤ 2048/2047 := by
    rw [← prod_sdiff (show T ⊆ U from filter_subset _ _)]
    simpa using mul_le_mul rest tail (prod_nonneg fun q h =>
      (pos (mem_filter.mp (mem_filter.mp h).1).1).le) zero_le_one
  rw [← prod_filter_mul_prod_filter_not L (· ∈ exceptionalLeaves)]
  exact mul_le_mul boundE ubU (prod_nonneg fun q h => (pos (mem_filter.mp h).1).le)
    (prod_nonneg fun q _ => zero_le_one.trans (le_max_left _ _))

/- The cancellation argument is due to sturdy4days, ForestPotential.lean, f8bf0a017118c154ed92a70098ad57cf6bcb885d. -/
private theorem cancel_potential {S P : Finset ℕ} (sub : P ⊆ S) (child : ℕ → ℕ)
    (map : ∀ p ∈ P, child p ∈ S) (inj : Set.InjOn child (P : Set ℕ))
    (w f : ℕ → ℚ) (wpos : ∀ q ∈ S, 0 ≤ w q) (fpos : ∀ q ∈ S, 0 < f q)
    (base : ∀ q ∈ S, w q ≤ f q)
    (step : ∀ p ∈ P, w (child p) * f p ≤ f (child p)) :
    ∏ q ∈ S, w q ≤ ∏ q ∈ S \ P, f q := by
  classical
  let C := P.image child
  have csub : C ⊆ S := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    exact map a ha
  have idW : (∏ p ∈ P, w (child p))=∏ q ∈ C, w q := (prod_image inj).symm
  have idF : (∏ p ∈ P, f (child p))=∏ q ∈ C, f q := (prod_image inj).symm
  have bounds : (∏ q ∈ C, w q) * (∏ p ∈ P, f p) ≤ ∏ q ∈ C, f q := by
    rw [←idW,←idF,←prod_mul_distrib]
    apply prod_le_prod
    · intro p hp
      exact mul_nonneg (wpos _ (map p hp)) (fpos _ (sub hp)).le
    · exact step
  have extra : (∏ q ∈ S \ C, w q) ≤ ∏ q ∈ S \ C, f q :=
    prod_le_prod (fun q h => wpos _ (mem_sdiff.mp h).1) (fun q h => base _ (mem_sdiff.mp h).1)
  have t := mul_le_mul bounds extra (prod_nonneg (fun q h => wpos _ (mem_sdiff.mp h).1))
    (prod_nonneg (fun q h => (fpos _ (csub h)).le))
  have parts (v : ℕ → ℚ) {T : Finset ℕ} (h : T ⊆ S) :
      (∏ q ∈ T, v q) * (∏ q ∈ S \ T, v q) = ∏ q ∈ S, v q := by
    rw [mul_comm,prod_sdiff h]
  have tp : (∏ q ∈ S, w q)*(∏ p ∈ P, f p) ≤ ∏ q ∈ S, f q := by
    rw [←parts w csub,←parts f csub]
    calc
      _ = ((∏ q ∈ C, w q)*(∏ p ∈ P, f p))*(∏ q ∈ S \ C, w q) := by ring
      _ ≤ _ := t
  rw [←parts f sub,mul_comm (∏ q ∈ P, f q)] at tp
  exact le_of_mul_le_mul_right tp (prod_pos (fun q h => fpos _ (sub h)))

/-- Every closed residual forest with at most six factors of 3 in its successors
has abundancy strictly below 1.1398. -/
theorem six_budget_bound {S : Finset ℕ} (pr : ∀ p ∈ S, p.Prime)
    (absent : ∀ p ∈ S, p ∉ ({2,3,5,7,11,13,23,31} : Finset ℕ))
    (closure : ∀ q, q.Prime → q ≠ 2 → q ≠ 3 → ∀ p ∈ S, q ∣ p+1 → q ∈ S)
    (unique : ∀ q, q.Prime → q ≠ 2 → q ≠ 3 → ∀ p ∈ S, ∀ r ∈ S,
      q ∣ p+1 → q ∣ r+1 → p=r)
    (budget : (∑ p ∈ S, (p+1).factorization 3) ≤ 6) :
    (∏ p ∈ S, abundance p) < 11398/10000 := by
  classical
  obtain ⟨g,hg⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.exists_child {3}
  let P := S.filter (fun p => g p ≠ 1)
  have gc (p : ℕ) (hp : p ∈ P) : (g p).Prime ∧ g p ≠ 2 ∧ g p ≠ 3 := by
    simpa using (hg p).2.2.1 (mem_filter.mp hp).2
  have sub : P ⊆ S := filter_subset _ _
  have belongs (p : ℕ) (hp : p ∈ P) : g p ∈ S :=
    closure _ (gc p hp).1 (gc p hp).2.1 (gc p hp).2.2 p (sub hp) (hg p).1
  have inj : Set.InjOn g (P : Set ℕ) := by
    intro p hp r hr e
    exact unique _ (gc p hp).1 (gc p hp).2.1 (gc p hp).2.2 p (sub hp) r (sub hr)
      (hg p).1 (e ▸ (hg r).1)
  have notSupply {q p : ℕ} (hp : p ∈ S) (prime : q.Prime) (n2 : q ≠ 2) (n3 : q ≠ 3)
      (blocked : q ∈ ({2,3,5,7,11,13,23,31}:Finset ℕ)) : ¬ q ∣ p+1 :=
    fun hd => absent q (closure q prime n2 n3 p hp hd) blocked
  have edge (p : ℕ) (hp : p ∈ P) : abundance (g p) / penalty (g p) * potential p ≤ potential (g p) := by
    have hprime := pr p (sub hp)
    have p2 : p ≠ 2 := fun eq => absent p (sub hp) (by rw [eq]; decide)
    have gap := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_mul_le
      (gc p hp).1 (gc p hp).2.1 hprime p2 (hg p).1
    exact edge_bound (gc p hp).1.two_le hprime.two_le hprime (hg p).1 gap
      (notSupply (sub hp) (by decide) (by decide) (by decide) (by decide))
      (notSupply (sub hp) (by decide) (by decide) (by decide) (by decide))
      (notSupply (sub hp) (by decide) (by decide) (by decide) (by decide))
      (notSupply (sub hp) (by decide) (by decide) (by decide) (by decide))
  have cancel := cancel_potential sub g belongs inj (fun q => abundance q / penalty q) potential
    (fun q h => (div_pos (abundance_pos (pr q h).two_le) (penalty_pos q)).le)
    (fun q h => (potential_bounds (pr q h).two_le).1)
    (fun q h => (potential_bounds (pr q h).two_le).2.1) edge
  have leaves := leaf_product (L := S \ P) (fun q h => pr q (mem_sdiff.mp h).1)
    (fun q h hq => absent q (mem_sdiff.mp h).1 (by simp only [mem_insert,mem_singleton] at hq ⊢; tauto))
    (by
      intro q h r hr hd
      have g1 : g q = 1 := by
        by_contra hn
        exact (mem_sdiff.mp h).2 (mem_filter.mpr ⟨(mem_sdiff.mp h).1, hn⟩)
      by_cases e : r = 2
      · exact Or.inl e
      · exact Or.inr (mem_singleton.mp ((hg q).2.1 g1 r hr e hd)))
  have limit : (∏ q ∈ S, penalty q) ≤ rate^6 := by
    unfold penalty
    rw [prod_pow_eq_pow_sum]
    exact pow_le_pow_right₀ rate_ge_one ((sum_le_sum (fun q _ => cost_le q)).trans budget)
  rw [prod_div_distrib] at cancel
  have total := (div_le_iff₀ (prod_pos (fun q _ => penalty_pos q))).mp (cancel.trans leaves)
  have posCap : 0 ≤ (∏ q ∈ exceptionalLeaves, leafCap q) * (2048/2047) :=
    mul_nonneg (prod_nonneg fun q _ => zero_le_one.trans (le_max_left _ _)) (by norm_num)
  exact (total.trans (mul_le_mul_of_nonneg_left limit posCap)).trans_lt (by
    simpa only [mul_comm, mul_left_comm, mul_assoc] using exceptional_product)

end Erdos1052SeedBudget.ForestSix
