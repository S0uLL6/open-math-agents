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
theorem cancel_potential {S P : Finset ℕ} (sub : P ⊆ S) (child : ℕ → ℕ)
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

/-- Abundance as a function of the capped ternary budget of a closed forest. -/
theorem forest_budget_product {S : Finset ℕ} (pr : ∀ p ∈ S, p.Prime)
    (absent : ∀ p ∈ S, p ∉ ({2,3,5,7,11,13,23,31} : Finset ℕ))
    (closure : ∀ q, q.Prime → q ≠ 2 → q ≠ 3 → ∀ p ∈ S, q ∣ p+1 → q ∈ S)
    (unique : ∀ q, q.Prime → q ≠ 2 → q ≠ 3 → ∀ p ∈ S, ∀ r ∈ S,
      q ∣ p+1 → q ∣ r+1 → p=r)
    (budget : ℕ) (paid : (∑ p ∈ S, cost p) ≤ budget) :
    (∏ p ∈ S, abundance p) ≤ ((∏ q ∈ exceptionalLeaves, leafCap q) * (2048/2047)) * rate^budget := by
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
  have limit : (∏ q ∈ S, penalty q) ≤ rate^budget := by
    unfold penalty
    rw [prod_pow_eq_pow_sum]
    exact pow_le_pow_right₀ rate_ge_one paid
  rw [prod_div_distrib] at cancel
  have total := (div_le_iff₀ (prod_pos (fun q _ => penalty_pos q))).mp (cancel.trans leaves)
  have posCap : 0 ≤ (∏ q ∈ exceptionalLeaves, leafCap q) * (2048/2047) :=
    mul_nonneg (prod_nonneg fun q _ => zero_le_one.trans (le_max_left _ _)) (by norm_num)
  exact total.trans (mul_le_mul_of_nonneg_left limit posCap)

/-- Every closed residual forest with at most six factors of 3 in its successors
has abundancy strictly below 1.1398. -/
theorem capped_six_budget_bound {S : Finset ℕ} (pr : ∀ p ∈ S, p.Prime)
    (absent : ∀ p ∈ S, p ∉ ({2,3,5,7,11,13,23,31} : Finset ℕ))
    (closure : ∀ q, q.Prime → q ≠ 2 → q ≠ 3 → ∀ p ∈ S, q ∣ p+1 → q ∈ S)
    (unique : ∀ q, q.Prime → q ≠ 2 → q ≠ 3 → ∀ p ∈ S, ∀ r ∈ S,
      q ∣ p+1 → q ∣ r+1 → p=r)
    (budget : (∑ p ∈ S, cost p) ≤ 6) :
    (∏ p ∈ S, abundance p) < 11398/10000 := by
  exact (forest_budget_product pr absent closure unique 6 budget).trans_lt (by
    simpa only [mul_comm,mul_left_comm,mul_assoc] using exceptional_product)

theorem capped_two_budget_bound {S : Finset ℕ} (pr : ∀ p ∈ S, p.Prime)
    (absent : ∀ p ∈ S, p ∉ ({2,3,5,7,11,13,23,31} : Finset ℕ))
    (closure : ∀ q, q.Prime → q ≠ 2 → q ≠ 3 → ∀ p ∈ S, q ∣ p+1 → q ∈ S)
    (unique : ∀ q, q.Prime → q ≠ 2 → q ≠ 3 → ∀ p ∈ S, ∀ r ∈ S,
      q ∣ p+1 → q ∣ r+1 → p=r)
    (budget : (∑ p ∈ S, cost p) ≤ 2) :
    (∏ p ∈ S, abundance p) < 1102/1000 := by
  have upper := forest_budget_product pr absent closure unique 2 budget
  have num : rate^4 * (1102/1000 : ℚ) ≥ 11398/10000 := by norm_num [rate]
  have scale := mul_le_mul_of_nonneg_left upper (show 0≤rate^4 by positivity [rate_ge_one])
  have cap : (rate^4)*((∏ q∈exceptionalLeaves,leafCap q)*(2048/2047)*rate^2) < 11398/10000 := by
    calc
      _ = rate^6*(∏ q∈exceptionalLeaves,leafCap q)*(2048/2047) := by ring
      _ < _ := exceptional_product
  exact lt_of_mul_lt_mul_left ((scale.trans_lt cap).trans_le num) (by positivity [rate_ge_one])

theorem six_budget_bound {S : Finset ℕ} (pr : ∀ p ∈ S, p.Prime)
    (absent : ∀ p ∈ S, p ∉ ({2,3,5,7,11,13,23,31} : Finset ℕ))
    (closure : ∀ q, q.Prime → q ≠ 2 → q ≠ 3 → ∀ p ∈ S, q ∣ p+1 → q ∈ S)
    (unique : ∀ q, q.Prime → q ≠ 2 → q ≠ 3 → ∀ p ∈ S, ∀ r ∈ S,
      q ∣ p+1 → q ∣ r+1 → p=r)
    (budget : (∑ p ∈ S, (p+1).factorization 3) ≤ 6) :
    (∏ p ∈ S, abundance p) < 11398/10000 :=
  capped_six_budget_bound pr absent closure unique ((sum_le_sum (fun q _ => cost_le q)).trans budget)

namespace Cutoff

/- The threshold weight, potential, and propagation argument come from
sturdy4days, ForestPotential.lean, f8bf0a017118c154ed92a70098ad57cf6bcb885d. -/
def weight (T q : ℕ) : ℚ := if T < q then (q+1:ℚ)/q else 1
def potential (T q : ℕ) : ℚ := 1 + 2 / max (T:ℚ) (q-1:ℚ)

theorem potential_step {T q p : ℕ} (ht : 0 < T) (hq : 2 ≤ q) (h : 2*q ≤ p+1) :
    weight T q * potential T p ≤ potential T q := by
  have qle : q ≤ p := by omega
  have qt : (0:ℚ)<q := by exact_mod_cast (by omega : 0<q)
  have pt : (0:ℚ)<T := by exact_mod_cast ht
  have qbig : (1:ℚ)<q := by exact_mod_cast (show 1<q by omega)
  have q1 : (0:ℚ)<q-1 := sub_pos.mpr qbig
  have qr : (q:ℚ) ≤ p := by exact_mod_cast qle
  by_cases small : q ≤ T
  · rw [weight,if_neg (by omega),one_mul,potential,potential]
    apply add_le_add le_rfl
    apply div_le_div_of_nonneg_left (by norm_num) (lt_of_lt_of_le pt (le_max_left _ _))
    exact max_le_max_left _ (sub_le_sub_right qr 1)
  · have gt : (T:ℚ) ≤ q-1 := by
      have h : T+1≤q := by omega
      have hh : (T:ℚ)+1 ≤ q := by exact_mod_cast h
      linarith
    have gp : (T:ℚ) ≤ p-1 := gt.trans (sub_le_sub_right qr 1)
    have po : (0:ℚ)<p-1 := lt_of_lt_of_le pt gp
    have key : (2:ℚ)*q ≤ p+1 := by exact_mod_cast h
    rw [weight,if_pos (by omega),potential,potential,max_eq_right gp,max_eq_right gt]
    field_simp
    nlinarith [mul_nonneg (sub_nonneg.mpr key) (show (0:ℚ) ≤ q+1 by positivity)]

theorem tail_product {T : ℕ} (ht : 0 < T) {S P : Finset ℕ}
    (low : ∀ q ∈ S, 2 ≤ q) (sub : P ⊆ S) (child : ℕ → ℕ)
    (map : ∀ p ∈ P, child p ∈ S) (inj : Set.InjOn child (P : Set ℕ))
    (size : ∀ p ∈ P, 2*child p ≤ p+1) :
    ∏ q ∈ S, weight T q ≤ ∏ q ∈ S \ P, potential T q := by
  have ht' : (0:ℚ)<T := by exact_mod_cast ht
  apply cancel_potential sub child map inj
  · intro q hq
    unfold weight
    split <;> positivity
  · intro q hq
    have pos : (0:ℚ) < max (T:ℚ) (q-1:ℚ) := lt_of_lt_of_le ht' (le_max_left _ _)
    unfold potential
    positivity
  · intro q hq
    have hq2 := low _ hq
    have qr : (1:ℚ)<q := by exact_mod_cast (show 1<q by omega)
    by_cases small : q ≤ T
    · have pos : (0:ℚ) < max (T:ℚ) (q-1:ℚ) := lt_of_lt_of_le ht' (le_max_left _ _)
      simp only [weight,if_neg (by omega : ¬T<q),potential]
      linarith [div_nonneg (by norm_num : (0:ℚ)≤2) pos.le]
    · have qt : (T:ℚ)+1 ≤ q := by exact_mod_cast (show T+1≤q by omega)
      have d : (T:ℚ)≤q-1 := by linarith
      have pos : (0:ℚ)<q-1 := sub_pos.mpr qr
      have qq : (0:ℚ)<q := by linarith
      rw [weight,if_pos (by omega),potential,max_eq_right d]
      field_simp
      nlinarith
  · intro p hp
    exact potential_step ht (low _ (map _ hp)) (size _ hp)


private theorem potential_nonneg {T : ℕ} (ht : 0 < T) (q : ℕ) : 0 ≤ potential T q := by
  unfold potential
  have h : (0:ℚ) < max (T:ℚ) ((q:ℚ)-1) := lt_of_lt_of_le (by exact_mod_cast ht) (le_max_left _ _)
  positivity

private theorem bounded_leaves {T K : ℕ} (ht : 4 ≤ T) (powers : T+1 < 2^K) {L : Finset ℕ}
    (mixed : (L.filter (fun q => 3 ∣ q+1)).card ≤ 14)
    (pure : ∀ q ∈ L, ¬ 3 ∣ q+1 → ∃ k : ℕ, q+1 = 2^k) :
    ∏ q ∈ L, potential T q ≤ (1+2/(T:ℚ))^(14+K) * (((T:ℚ)+1)/(T-3:ℚ)) := by
  classical
  have positiveT : (0:ℚ) < T := by exact_mod_cast (show 0<T by omega)
  let M := L.filter (fun q => 3 ∣ q+1)
  let U := L.filter (fun q => ¬ 3 ∣ q+1)
  let A := U.filter (fun q => q ≤ T)
  let B := U.filter (fun q => ¬ q ≤ T)
  let C : ℚ := 1+2/T
  have cap (S : Finset ℕ) : (∏ q ∈ S, potential T q) ≤ C^S.card := by
    calc
      _ ≤ ∏ _q ∈ S, C := by
        apply prod_le_prod (fun q _ => potential_nonneg (by omega) q)
        intro q _
        unfold potential C
        apply add_le_add le_rfl
        exact div_le_div_of_nonneg_left (by norm_num) positiveT (le_max_left _ _)
      _ = _ := by simp
  have small : A.card ≤ K := by
    let candidates := (range K).image (fun k : ℕ => (2^k-1 : ℕ))
    have sub : A ⊆ candidates := by
      intro q h
      obtain ⟨hu,lo⟩ := mem_filter.mp h
      obtain ⟨hL,n3⟩ := mem_filter.mp hu
      obtain ⟨k,hk⟩ := pure q hL n3
      have klt : k < K := by
        by_contra! bad
        have big := Nat.pow_le_pow_right (by decide : 0 < 2) bad
        omega
      exact mem_image.mpr ⟨k,mem_range.mpr klt,by omega⟩
    exact (card_le_card sub).trans (card_image_le.trans (by simp))
  have large := tail_bound _ B T rfl ht
    (fun q h => by have := (mem_filter.mp h).2; omega) (by
      intro q hq r hr lt
      obtain ⟨i,hi⟩ := pure q (mem_filter.mp (mem_filter.mp hq).1).1 (mem_filter.mp (mem_filter.mp hq).1).2
      obtain ⟨j,hj⟩ := pure r (mem_filter.mp (mem_filter.mp hr).1).1 (mem_filter.mp (mem_filter.mp hr).1).2
      have ij : i < j := by
        by_contra! bad
        have := Nat.pow_le_pow_right (by decide : 0 < 2) bad
        omega
      have le := Nat.pow_le_pow_right (by decide : 0 < 2) (show i+1 ≤ j by omega)
      rw [pow_succ] at le
      omega)
  have boundB : (∏ q ∈ B, potential T q) ≤ ((T:ℚ)+1)/(T-3:ℚ) := by
    refine le_trans (prod_le_prod (fun q _ => potential_nonneg (by omega) q) ?_) large
    intro q h
    have lt : T < q := by have := (mem_filter.mp h).2; omega
    have qr : (T:ℚ)+1 ≤ q := by exact_mod_cast lt
    unfold potential
    rw [max_eq_right (by linarith : (T:ℚ) ≤ q-1)]
    have pos : (0:ℚ) < q-1 := by linarith
    apply le_of_eq
    field_simp
    ring
  have total : (∏ q ∈ L, potential T q) =
      ((∏ q ∈ M, potential T q)*(∏ q ∈ A, potential T q))*(∏ q ∈ B, potential T q) := by
    rw [mul_assoc]
    change _ = (∏ q ∈ M, _) * ((∏ q ∈ U.filter _, _) * (∏ q ∈ U.filter _, _))
    rw [prod_filter_mul_prod_filter_not]
    exact (prod_filter_mul_prod_filter_not _ _ _).symm
  rw [total]
  apply mul_le_mul _ boundB (prod_nonneg fun q _ => potential_nonneg (by omega) q) (by positivity)
  have h := mul_le_mul (cap M) (cap A) (prod_nonneg fun q _ => potential_nonneg (by omega) q) (by dsimp [C]; positivity)
  rw [←pow_add] at h
  exact h.trans (pow_le_pow_right₀ (by dsimp [C]; exact le_add_of_nonneg_right (by positivity)) (by change M.card ≤ 14 at mixed; omega))

/-- A variable tail cutoff. Only the mixed terminals and the possible small
Mersenne exponents contribute to the exponent of the first factor. -/
theorem tail_cutoff_general {T K : ℕ} (ht : 4 ≤ T) (powers : T+1 < 2^K) {S : Finset ℕ} (pr : ∀ p ∈ S, p.Prime) (h2 : 2 ∉ S)
    (closure : ∀ q, q.Prime → q ≠ 2 → q ≠ 3 → ∀ p ∈ S, q ∣ p+1 → q ∈ S)
    (unique : ∀ q, q.Prime → q ≠ 2 → q ≠ 3 → ∀ p ∈ S, ∀ r ∈ S, q ∣ p+1 → q ∣ r+1 → p=r)
    (budget : (∑ p ∈ S, (p+1).factorization 3) ≤ 14) :
    (∏ q ∈ S.filter (fun q => T < q), abundance q) ≤ (1+2/(T:ℚ))^(14+K)*(((T:ℚ)+1)/(T-3:ℚ)) := by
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

  have branches := tail_product (T := T) (by omega) (fun q h => (pr q h).two_le)
    sub g belongs inj (fun p h => OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_mul_le
      (gc p h).1 (gc p h).2.1 (pr p (sub h)) (fun e => h2 (e ▸ sub h)) (hg p).1)
  let L := S \ P
  have mixed : (L.filter (fun q => 3 ∣ q+1)).card ≤ 14 := by
    calc
      _ = ∑ _q ∈ L.filter (fun q => 3 ∣ q+1), 1 := by simp
      _ ≤ ∑ q ∈ L.filter (fun q => 3 ∣ q+1), (q+1).factorization 3 := by
        apply sum_le_sum
        intro q h
        exact Nat.prime_three.factorization_pos_of_dvd (by omega) (mem_filter.mp h).2
      _ ≤ ∑ q ∈ S, (q+1).factorization 3 := sum_le_sum_of_subset ((filter_subset _ _).trans sdiff_subset)
      _ ≤ _ := budget
  have bound := bounded_leaves ht powers mixed (by
    intro q h n3
    have g1 : g q = 1 := by
      by_contra hn
      exact (mem_sdiff.mp h).2 (mem_filter.mpr ⟨(mem_sdiff.mp h).1, hn⟩)
    apply two_pow_of_no_odd_prime
    intro r hr n2 hd
    exact n3 ((mem_singleton.mp ((hg q).2.1 g1 r hr n2 hd)) ▸ hd))
  rw [prod_filter]
  simpa only [weight, abundance_eq] using branches.trans bound

/-- Uniform abundance of the part above 150000, with no parity restriction on the exponent. -/
theorem tail_cutoff {S : Finset ℕ} (pr : ∀ p ∈ S, p.Prime) (h2 : 2 ∉ S)
    (closure : ∀ q, q.Prime → q ≠ 2 → q ≠ 3 → ∀ p ∈ S, q ∣ p+1 → q ∈ S)
    (unique : ∀ q, q.Prime → q ≠ 2 → q ≠ 3 → ∀ p ∈ S, ∀ r ∈ S, q ∣ p+1 → q ∣ r+1 → p=r)
    (budget : (∑ p ∈ S, (p+1).factorization 3) ≤ 14) :
    (∏ q ∈ S.filter (fun q => 150000 < q), abundance q) ≤ (1+2/150000:ℚ)^32*(150001/149997) :=
by
  have bound := tail_cutoff_general (T := 150000) (K := 18) (by decide) (by decide) pr h2 closure unique budget
  convert bound using 1
  norm_num

end Cutoff
end Erdos1052SeedBudget.ForestSix
