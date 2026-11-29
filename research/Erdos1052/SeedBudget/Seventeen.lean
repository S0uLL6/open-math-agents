import SeedBudget.ForestProduct

/-! A certificate for the mandatory residual prime 17 in the exponent-19 family.
The numerical necessity was found by sturdy4days. The following proof discounts
the leaves alone and bounds each mixed chain using a single growth inequality.
-/
namespace Erdos1052SeedBudget.ForestSix.Seventeen
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (mersenne_small two_pow_of_no_odd_prime tail_bound)

/- ParentChoice.lean and ForestPotential.lean by sturdy4days, f8bf0a017118c154ed92a70098ad57cf6bcb885d. -/
theorem double_child_dvd {p q : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ p+1) : 2*q ∣ p+1 :=
  ((Nat.coprime_primes Nat.prime_two hq).mpr (by omega)).mul_dvd_of_dvd_of_dvd
    (even_iff_two_dvd.mp (hp.odd_of_ne_two hp2).add_one) hd

/-- A child equal to minus one modulo three costs a factor of at least four in the next step. -/
theorem mixed_growth {p q : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hq : q.Prime) (hq5 : 5 ≤ q) (hd : q ∣ p+1) (h3 : q % 3 = 2) : 4*q ≤ p+1 := by
  obtain ⟨k,hk⟩ := double_child_dvd hp hp2 hq hq5 hd
  have hk0 : k ≠ 0 := by
    rintro rfl
    simp at hk
  have hk1 : k ≠ 1 := by
    rintro rfl
    rw [mul_one] at hk
    have hdp : 3 ∣ p := by omega
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hdp
    omega
  have hm := Nat.mul_le_mul_left (2*q) (show 2 ≤ k by omega)
  omega

theorem mixed_chain_bound {q p : ℕ} (qlo : 2 ≤ q) (gap : 4*q ≤ p+1) :
    ((q+1:ℚ)/q)*((p+1:ℚ)/(p-1:ℚ)) ≤ (2*q+2:ℚ)/(2*q-1:ℚ) := by
  have qq : (0:ℚ)<q := by exact_mod_cast (show 0<q by omega)
  have q2 : (1:ℚ)<2*q := by exact_mod_cast (show 1<2*q by omega)
  have pp : (1:ℚ)<p := by exact_mod_cast (show 1<p by omega)
  have g : (4:ℚ)*q ≤ p+1 := by exact_mod_cast gap
  have qd : (0:ℚ)<2*q-1 := sub_pos.mpr q2
  have pd : (0:ℚ)<p-1 := sub_pos.mpr pp
  rw [div_mul_div_comm,div_le_div_iff₀ (mul_pos qq pd) qd]
  nlinarith [mul_nonneg (sub_nonneg.mpr g) (show (0:ℚ)≤q+1 by positivity)]


private def mixedCap (q : ℕ) : ℚ := (2*q+2:ℚ)/(2*q-1:ℚ)
private def plain (q : ℕ) : ℚ := if q%3=2 then mixedCap q else geometric q
private def discount (q : ℕ) : ℚ := (1251/1250:ℚ)^cost q
private def exceptions : Finset ℕ := {17,47,53,71,107,127,191,383,431,647,863,971,1151}
private def allowanceNum : ℕ → ℕ
  | 17 => 17684
  | 67 => 2718
  | 107 => 1784
  | 127 => 1538
  | 191 => 328
  | 401 => 223
  | 641 => 223
  | 761 => 223
  | _ => 0
private def allowance (q : ℕ) : ℚ := 1 + (allowanceNum q : ℚ)/1000000
private def special : Finset ℕ := {17,67,107,127,191,401,641,761}
private def chain (q : ℕ) : ℚ :=
  if q ∈ special then min (plain q) (abundance q * allowance q) else plain q
private def cap (q : ℕ) : ℚ := max 1 (chain q/discount q)

private theorem plain_bounds {q : ℕ} (hq : 2 ≤ q) :
    0 < plain q ∧ abundance q ≤ plain q ∧ plain q ≤ geometric q := by
  have big : (1:ℚ)<q := by exact_mod_cast (by omega : 1 < q)
  have pos := abundance_pos hq
  have whole := abundance_le_geometric hq
  by_cases mix : q%3=2
  · rw [plain,if_pos mix,mixedCap]
    have lo : abundance q ≤ (2*q+2:ℚ)/(2*q-1:ℚ) := by
      rw [abundance_eq,div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    refine ⟨pos.trans_le lo,lo,?_⟩
    unfold geometric
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  · rw [plain,if_neg mix]
    exact ⟨pos.trans_le whole,whole,le_rfl⟩

private theorem chain_le_plain (q : ℕ) : chain q ≤ plain q := by
  unfold chain
  split_ifs <;> simp

private theorem chain_bounds {q : ℕ} (hq : 2 ≤ q) :
    0 < chain q ∧ abundance q ≤ chain q ∧ chain q ≤ geometric q := by
  have facts := plain_bounds hq
  have allowance_one : 1 ≤ allowance q := by unfold allowance; exact le_add_of_nonneg_right (by positivity)
  have paid := le_mul_of_one_le_right (abundance_pos hq).le allowance_one
  have lo : abundance q ≤ chain q := by
    unfold chain
    split_ifs <;> simp [facts.2.1,paid]
  exact ⟨(abundance_pos hq).trans_le lo,lo,(chain_le_plain q).trans facts.2.2⟩

private def parentTest (q k : ℕ) : Prop :=
  let p := q*k-1
  (¬ 5 ∣ p+1) → (¬ 7 ∣ p+1) → (¬ 11 ∣ p+1) → (¬ 13 ∣ p+1) → p.Prime → chain p ≤ allowance q
private instance (q k : ℕ) : Decidable (parentTest q k) := by unfold parentTest; infer_instance

private theorem parents17 : ∀ k : Fin 7, parentTest 17 k := by decide +kernel
private theorem parents67 : ∀ k : Fin 12, parentTest 67 k := by decide +kernel
private theorem parents107 : ∀ k : Fin 11, parentTest 107 k := by decide +kernel
private theorem parents127 : ∀ k : Fin 11, parentTest 127 k := by decide +kernel
private theorem parents191 : ∀ k : Fin 32, parentTest 191 k := by
  intro ⟨k,hk⟩
  change parentTest 191 k
  interval_cases k
  · decide +kernel
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)) hp)
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide)) hp)
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)) hp)
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 7) (by decide) (by decide) (by decide)) hp)
  · decide +kernel
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide)) hp)
  · decide +kernel
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide)) hp)
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)) hp)
  · decide +kernel
  · decide +kernel
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 29) (by decide) (by decide) (by decide)) hp)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide)) hp)
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)) hp)
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 7) (by decide) (by decide) (by decide)) hp)
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)) hp)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)) hp)
  · intro _ _ _ _ _; decide +kernel
  · decide +kernel
  · decide +kernel
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)) hp)
  · decide +kernel
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)) hp)
  · decide +kernel
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)) hp)
private theorem parents401 : ∀ k : Fin 23, parentTest 401 k := by
  intro ⟨k,hk⟩
  change parentTest 401 k
  interval_cases k
  · decide +kernel
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)) hp)
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide)) hp)
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)) hp)
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 7) (by decide) (by decide) (by decide)) hp)
  · decide +kernel
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide)) hp)
  · decide +kernel
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide)) hp)
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)) hp)
  · decide +kernel
  · decide +kernel
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 17) (by decide) (by decide) (by decide)) hp)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide)) hp)
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)) hp)
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 7) (by decide) (by decide) (by decide)) hp)
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)) hp)
  · decide +kernel
  · decide +kernel
  · decide +kernel
private theorem parents641 : ∀ k : Fin 14, parentTest 641 k := by
  intro ⟨k,hk⟩
  change parentTest 641 k
  interval_cases k
  · decide +kernel
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)) hp)
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide)) hp)
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)) hp)
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 11) (by decide) (by decide) (by decide)) hp)
  · decide +kernel
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide)) hp)
  · decide +kernel
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide)) hp)
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)) hp)
  · decide +kernel
  · decide +kernel
  · intro _ _ _ _ _; decide +kernel
  · decide +kernel
private theorem parents761 : ∀ k : Fin 12, parentTest 761 k := by
  intro ⟨k,hk⟩
  change parentTest 761 k
  interval_cases k
  · decide +kernel
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)) hp)
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide)) hp)
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)) hp)
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 17) (by decide) (by decide) (by decide)) hp)
  · decide +kernel
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide)) hp)
  · decide +kernel
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide)) hp)
  · intro _ _ _ _ hp
    exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)) hp)
  · decide +kernel
  · decide +kernel

private theorem finite_parents {q k : ℕ} (hq : q ∈ special) : parentTest q k := by
  simp only [special,mem_insert,mem_singleton] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · by_cases h : k < 7
    · exact parents17 ⟨k,h⟩
    · intro _ _ _ _ _
      exact ((chain_bounds (q := 17*k-1) (by omega)).2.2.trans
        (geometric_anti (q := 116) (by decide) (by omega))).trans (by decide +kernel)
  · by_cases h : k < 12
    · exact parents67 ⟨k,h⟩
    · intro _ _ _ _ _
      exact ((chain_bounds (q := 67*k-1) (by omega)).2.2.trans
        (geometric_anti (q := 738) (by decide) (by omega))).trans (by decide +kernel)
  · by_cases h : k < 11
    · exact parents107 ⟨k,h⟩
    · intro _ _ _ _ _
      exact ((chain_bounds (q := 107*k-1) (by omega)).2.2.trans
        (geometric_anti (q := 1124) (by decide) (by omega))).trans (by decide +kernel)
  · by_cases h : k < 11
    · exact parents127 ⟨k,h⟩
    · intro _ _ _ _ _
      exact ((chain_bounds (q := 127*k-1) (by omega)).2.2.trans
        (geometric_anti (q := 1303) (by decide) (by omega))).trans (by decide +kernel)
  · by_cases h : k < 32
    · exact parents191 ⟨k,h⟩
    · intro _ _ _ _ _
      exact ((chain_bounds (q := 191*k-1) (by omega)).2.2.trans
        (geometric_anti (q := 6100) (by decide) (by omega))).trans (by decide +kernel)
  · by_cases h : k < 23
    · exact parents401 ⟨k,h⟩
    · intro _ _ _ _ _
      exact ((chain_bounds (q := 401*k-1) (by omega)).2.2.trans
        (geometric_anti (q := 8971) (by decide) (by omega))).trans (by decide +kernel)
  · by_cases h : k < 14
    · exact parents641 ⟨k,h⟩
    · intro _ _ _ _ _
      exact ((chain_bounds (q := 641*k-1) (by omega)).2.2.trans
        (geometric_anti (q := 8971) (by decide) (by omega))).trans (by decide +kernel)
  · by_cases h : k < 12
    · exact parents761 ⟨k,h⟩
    · intro _ _ _ _ _
      exact ((chain_bounds (q := 761*k-1) (by omega)).2.2.trans
        (geometric_anti (q := 8971) (by decide) (by omega))).trans (by decide +kernel)

private theorem discount_pos (q : ℕ) : 0 < discount q := by unfold discount; positivity

private theorem big_mixed {q : ℕ} (big : 1876 ≤ q) (mix : 3 ∣ q+1) : chain q/discount q ≤ 1 := by
  apply (div_le_one (discount_pos q)).mpr
  have c : 1 ≤ cost q := by unfold cost; split_ifs <;> omega
  have le : (1251/1250 : ℚ) ≤ discount q := by
    simpa [discount] using pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 1251/1250) c
  have qr : (1876:ℚ) ≤ q := by exact_mod_cast big
  apply (chain_le_plain q).trans
  rw [plain,if_pos (by omega),mixedCap]
  apply le_trans _ le
  rw [div_le_div_iff₀ (by linarith) (by norm_num)]
  linarith

set_option maxRecDepth 8192 in
private theorem small_mixed {q : ℕ} (prime : q.Prime) (size : q < 1876) (mix : 3 ∣ q+1)
    (exclude : q ∉ ({2,3,5,7,11,13,23,31}: Finset ℕ))
    (leaf : ∀ r, r.Prime → r ∣ q+1 → r=2 ∨ r=3) : q ∈ exceptions := by
  have n2 : q ≠ 2 := fun eq => exclude (by rw [eq]; decide)
  have two := even_iff_two_dvd.mp (prime.odd_of_ne_two n2).add_one
  have support : (q+1).primeFactors = ({2,3}:Finset ℕ) := by
    ext r
    constructor
    · intro h
      simpa only [mem_insert,mem_singleton] using leaf r (Nat.prime_of_mem_primeFactors h) (Nat.dvd_of_mem_primeFactors h)
    · intro h
      simp only [mem_insert,mem_singleton] at h
      rcases h with rfl|rfl
      · exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two,two,by omega⟩
      · exact Nat.mem_primeFactors.mpr ⟨Nat.prime_three,mix,by omega⟩
  have form := Nat.prod_primeFactors_pow_factorization (Nat.succ_ne_zero q)
  rw [support,prod_pair (by decide : (2:ℕ) ≠ 3)] at form
  let u := (q+1).factorization 2
  let v := (q+1).factorization 3
  change q+1 = 2^u*3^v at form
  have small2 : u < 11 := by
    by_contra! bad
    have := Nat.pow_le_pow_right (by decide : 0 < 2) bad
    have := Nat.le_of_dvd (show 0 < q+1 by omega) (show 2^u ∣ q+1 by rw [form]; exact dvd_mul_right _ _)
    omega
  have small3 : v < 7 := by
    by_contra! bad
    have := Nat.pow_le_pow_right (by decide : 0 < 3) bad
    have := Nat.le_of_dvd (show 0 < q+1 by omega) (show 3^v ∣ q+1 by rw [form]; exact dvd_mul_left _ _)
    omega
  have cert : ∀ i : Fin 11, ∀ j : Fin 7, let n := 2^(i:ℕ)*3^(j:ℕ)-1
      n < 1876 → 3 ∣ n+1 → n ∉ ({2,3,5,7,11,13,23,31}:Finset ℕ) → n.Prime → n ∈ exceptions := by decide +kernel
  have h := cert ⟨u,small2⟩ ⟨v,small3⟩
  change 2^u*3^v-1 < 1876 → _ → _ → _ → 2^u*3^v-1 ∈ exceptions at h
  rw [show 2^u*3^v-1=q by omega] at h
  exact h size mix exclude prime

private theorem leaves_bound {L D₀ : Finset ℕ}
    (pattern : D₀ = {17} ∨ D₀ = {47,53}) (missing : ∀ q ∈ L, q ∉ D₀) (pr : ∀ q ∈ L, q.Prime)
    (absent : ∀ q ∈ L, q ∉ ({2,3,5,7,11,13,23,31}:Finset ℕ))
    (leaf : ∀ q ∈ L, ∀ r, r.Prime → r ∣ q+1 → r=2 ∨ r=3)
    (budget : (∑ q ∈ L, (q+1).factorization 3) ≤ 14) :
    (∏ q ∈ L, chain q) < (3^14:ℚ)/(2^22+1) := by
  classical
  let E := L.filter (· ∈ exceptions)
  let U := L.filter (· ∉ exceptions)
  let T := U.filter (fun q => ¬ 3 ∣ q+1 ∧ 8191 ≤ q)
  let D := fun q => chain q / discount q
  have pur {q} (hq : q ∈ L) (n3 : ¬ 3 ∣ q+1) : ∃ k : ℕ, q+1=2^k := by
    apply two_pow_of_no_odd_prime
    intro r hr n2 hd
    rcases leaf q hq r hr hd with e|rfl
    · exact n2 e
    · exact n3 hd
  have pos {q} (hq : q ∈ L) : 0 ≤ D q :=
    (div_pos (chain_bounds (pr q hq).two_le).1 (discount_pos q)).le
  have boundE : (∏ q ∈ E, D q) ≤ ∏ q ∈ exceptions \ D₀, cap q := by
    apply (prod_le_prod (fun q h => pos (mem_filter.mp h).1)
      (fun q (_ : q ∈ E) => le_max_right 1 (D q))).trans
    exact prod_le_prod_of_subset_of_one_le (fun q h => mem_sdiff.mpr ⟨(mem_filter.mp h).2,missing q (mem_filter.mp h).1⟩)
      (fun q _ => zero_le_one.trans (le_max_left _ _)) (fun q _ _ => le_max_left _ _)
  have large := tail_bound _ T 8191 rfl (by decide) (fun q h => (mem_filter.mp h).2.2) (by
    intro q hq r hr lt
    obtain ⟨i,hi⟩ := pur (mem_filter.mp (mem_filter.mp hq).1).1 (mem_filter.mp hq).2.1
    obtain ⟨j,hj⟩ := pur (mem_filter.mp (mem_filter.mp hr).1).1 (mem_filter.mp hr).2.1
    have ij : i < j := by
      by_contra! bad
      have := Nat.pow_le_pow_right (by decide : 0 < 2) bad
      omega
    have le := Nat.pow_le_pow_right (by decide : 0 < 2) (show i+1 ≤ j by omega)
    rw [pow_succ] at le
    omega)
  have tail : (∏ q ∈ T, D q) ≤ 2048/2047 := by
    refine le_trans (prod_le_prod (fun q h => pos (mem_filter.mp (mem_filter.mp h).1).1) ?_) (large.trans (by norm_num))
    intro q h
    have facts := chain_bounds (pr q (mem_filter.mp (mem_filter.mp h).1).1).two_le
    exact (div_le_self facts.1.le (one_le_pow₀ (by norm_num : (1:ℚ) ≤ 1251/1250))).trans facts.2.2
  have rest : (∏ q ∈ U \ T, D q) ≤ 1 := by
    apply prod_le_one (fun q h => pos (mem_filter.mp (mem_sdiff.mp h).1).1)
    intro q h
    obtain ⟨hu,ht⟩ := mem_sdiff.mp h
    obtain ⟨hq,he⟩ := mem_filter.mp hu
    by_cases mix : 3 ∣ q+1
    · by_cases big : 1876 ≤ q
      · exact big_mixed big mix
      · exact False.elim (he (small_mixed (pr q hq) (by omega) mix (absent q hq) (leaf q hq)))
    · have lt : q < 8191 := by
        by_contra! large
        exact ht (mem_filter.mpr ⟨hu,mix,large⟩)
      obtain ⟨k,hk⟩ := pur hq mix
      have opts := mersenne_small (pr q hq) hk lt
      have no := absent q hq
      rcases opts with rfl|rfl|rfl|rfl <;> exfalso <;> first | exact no (by decide) | exact he (by decide)
  have boundU : (∏ q ∈ U, D q) ≤ 2048/2047 := by
    rw [←prod_sdiff (show T ⊆ U from filter_subset _ _)]
    simpa using mul_le_mul rest tail (prod_nonneg (fun q h => pos (mem_filter.mp (mem_filter.mp h).1).1)) zero_le_one
  have raw : (∏ q ∈ L, D q) ≤ (∏ q ∈ exceptions \ D₀, cap q)*(2048/2047) := by
    rw [←prod_filter_mul_prod_filter_not L (· ∈ exceptions)]
    exact mul_le_mul boundE boundU (prod_nonneg fun q h => pos (mem_filter.mp h).1)
      (prod_nonneg fun q _ => zero_le_one.trans (le_max_left _ _))
  dsimp only [D] at raw
  rw [prod_div_distrib] at raw
  have h := (div_le_iff₀ (prod_pos fun q _ => discount_pos q)).mp raw
  have weight : (∏ q ∈ L, discount q) ≤ (1251/1250:ℚ)^14 := by
    unfold discount
    rw [prod_pow_eq_pow_sum]
    exact pow_le_pow_right₀ (by norm_num) ((sum_le_sum fun q _ => cost_le q).trans budget)
  exact (h.trans (mul_le_mul_of_nonneg_left weight (mul_nonneg
    (prod_nonneg fun q _ => zero_le_one.trans (le_max_left _ _)) (by norm_num)))).trans_lt (by rcases pattern with rfl | rfl <;> decide +kernel)

/-- Without 17, or without both 47 and 53, a residual forest cannot attain
the required abundance even when spending all fourteen successor factors of 3. -/
theorem absent_bound_cases {S D₀ : Finset ℕ} (pattern : D₀ = {17} ∨ D₀ = {47,53})
    (missing : ∀ q ∈ S, q ∉ D₀) (pr : ∀ p ∈ S, p.Prime)
    (absent : ∀ p ∈ S, p ∉ ({2,3,5,7,11,13,23,31} : Finset ℕ))
    (closure : ∀ q, q.Prime → q ≠ 2 → q ≠ 3 → ∀ p ∈ S, q ∣ p+1 → q ∈ S)
    (unique : ∀ q, q.Prime → q ≠ 2 → q ≠ 3 → ∀ p ∈ S, ∀ r ∈ S, q ∣ p+1 → q ∣ r+1 → p=r)
    (budget : (∑ q ∈ S, (q+1).factorization 3) ≤ 14) :
    (∏ q ∈ S, abundance q) < (3^14:ℚ)/(2^22+1) := by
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

  have large {q} (h : q ∈ S) : 5 ≤ q := by
    have prime := pr q h
    have no := absent q h
    by_contra! bad
    interval_cases q <;> first | exact no (by decide) | exact absurd prime (by decide)
  have step (p : ℕ) (h : p ∈ P) : abundance (g p)*chain p ≤ chain (g p) := by
    have parent := pr p (sub h)
    have child := gc p h
    have ne2 : p ≠ 2 := by have := large (sub h); omega
    have base := mul_le_mul_of_nonneg_left (chain_bounds parent.two_le).2.2 (abundance_pos child.1.two_le).le
    have ordinary : abundance (g p)*chain p ≤ plain (g p) := by
      apply base.trans
      by_cases mixed : g p %3 = 2
      · rw [plain,if_pos mixed]
        exact mixed_chain_bound child.1.two_le (mixed_growth parent ne2 child.1 (large (belongs p h)) (hg p).1 mixed)
      · rw [plain,if_neg mixed]
        exact geometric_step child.1.two_le (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_mul_le
          child.1 child.2.1 parent ne2 (hg p).1)
    change _ ≤ (if g p ∈ special then min _ _ else _)
    split_ifs with refined
    · apply le_min ordinary
      obtain ⟨k,hk⟩ := (hg p).1
      have eq : g p*k-1=p := by omega
      have test := finite_parents (k := k) refined
      change (¬ 5 ∣ g p*k-1+1) → (¬ 7 ∣ g p*k-1+1) → (¬ 11 ∣ g p*k-1+1) →
        (¬ 13 ∣ g p*k-1+1) → (g p*k-1).Prime → chain (g p*k-1) ≤ allowance (g p) at test
      rw [eq] at test
      have blocked (r : ℕ) (hr : r.Prime) (n2 : r ≠ 2) (n3 : r ≠ 3)
          (skip : r ∈ ({2,3,5,7,11,13,23,31}:Finset ℕ)) : ¬ r ∣ p+1 :=
        fun hd => absent r (closure r hr n2 n3 p (sub h) hd) skip
      exact mul_le_mul_of_nonneg_left (test
        (blocked 5 (by decide) (by decide) (by decide) (by decide))
        (blocked 7 (by decide) (by decide) (by decide) (by decide))
        (blocked 11 (by decide) (by decide) (by decide) (by decide))
        (blocked 13 (by decide) (by decide) (by decide) (by decide)) parent)
        (abundance_pos child.1.two_le).le
    · exact ordinary
  apply (cancel_potential sub g belongs inj abundance chain
    (fun q h => (abundance_pos (pr q h).two_le).le) (fun q h => (chain_bounds (pr q h).two_le).1)
    (fun q h => (chain_bounds (pr q h).two_le).2.1) step).trans_lt
  apply leaves_bound pattern (fun q h => missing q (mem_sdiff.mp h).1) (fun q h => pr q (mem_sdiff.mp h).1) (fun q h => absent q (mem_sdiff.mp h).1) _ ((sum_le_sum_of_subset sdiff_subset).trans budget)
  intro q h r hr hd
  have g1 : g q = 1 := by
    by_contra hn
    exact (mem_sdiff.mp h).2 (mem_filter.mpr ⟨(mem_sdiff.mp h).1, hn⟩)
  by_cases n2 : r = 2
  · exact Or.inl n2
  · exact Or.inr (mem_singleton.mp ((hg q).2.1 g1 r hr n2 hd))

theorem absent_bound {S : Finset ℕ} (pr : ∀ p ∈ S, p.Prime)
    (absent : ∀ p ∈ S, p ∉ ({2,3,5,7,11,13,17,23,31} : Finset ℕ))
    (closure : ∀ q, q.Prime → q ≠ 2 → q ≠ 3 → ∀ p ∈ S, q ∣ p+1 → q ∈ S)
    (unique : ∀ q, q.Prime → q ≠ 2 → q ≠ 3 → ∀ p ∈ S, ∀ r ∈ S, q ∣ p+1 → q ∣ r+1 → p=r)
    (budget : (∑ q ∈ S, (q+1).factorization 3) ≤ 14) :
    (∏ q ∈ S, abundance q) < (3^14:ℚ)/(2^22+1) := by
  apply absent_bound_cases (D₀ := {17}) (Or.inl rfl) _ pr _ closure unique budget
  · intro q h h17
    obtain rfl := mem_singleton.mp h17
    exact absent 17 h (by decide)
  · intro q h
    have facts := absent q h
    simp only [mem_insert,mem_singleton] at facts ⊢
    tauto

end Erdos1052SeedBudget.ForestSix.Seventeen
