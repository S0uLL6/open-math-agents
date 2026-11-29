module

public import PrimePowerNeighbors
public import Mathlib.Data.Nat.Factorization.PrimePow

public section

/-! Classifying factorial products whose even neighbor is a power of two. -/

namespace Erdos373TwoPowerNeighbors

open Erdos373PrimePowerNeighbors

private theorem odd_budget {k : ℕ} (l : List ℕ) (hcap : ∀ a ∈ l, a ≤ k) :
    (l.map Nat.factorial).prod ∣
      2^l.length * k.factorial ^ padicValNat 3 (l.map Nat.factorial).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have hl := ih (fun b hb => hcap b (List.mem_cons_of_mem _ hb))
    have ha : a.factorial ∣ 2 * k.factorial ^ padicValNat 3 a.factorial := by
      by_cases h3 : 3 ≤ a
      · have hv : 1 ≤ padicValNat 3 a.factorial := (padicValNat_dvd_iff_le
            (Nat.factorial_ne_zero a)).mp (by simpa using (Nat.prime_three.dvd_factorial.mpr h3))
        have hd : k.factorial ^ 1 ∣ k.factorial ^ padicValNat 3 a.factorial :=
          pow_dvd_pow k.factorial hv
        simp only [pow_one] at hd
        exact (Nat.factorial_dvd_factorial (hcap a List.mem_cons_self)).trans
          (dvd_mul_of_dvd_right hd 2)
      · have hs : a = 0 ∨ a = 1 ∨ a = 2 := by omega
        rcases hs with rfl | rfl | rfl <;> simp [Nat.factorial]
    change a.factorial * (l.map Nat.factorial).prod ∣
      2 ^ (l.length+1) * k.factorial ^ padicValNat 3 (a.factorial * (l.map Nat.factorial).prod)
    rw [padicValNat.mul (Nat.factorial_ne_zero a) (factorialProduct_pos l).ne', pow_add, pow_succ]
    simpa [pow_add, Nat.mul_comm, Nat.mul_assoc, Nat.mul_left_comm] using Nat.mul_dvd_mul ha hl

/-- The odd member t divides a factorial power bounded just by its three-adic valuation. -/
theorem odd_neighbor_dvd_factorial_power {e t : ℕ} (ht : ¬ 2 ∣ t) (l : List ℕ)
    (hprod : 2^e * t = (l.map Nat.factorial).prod) :
    t ∣ (3 * padicValNat 3 t + 2).factorial ^ padicValNat 3 t := by
  let s := padicValNat 3 t
  let k := 3*s+2
  have ht0 : t ≠ 0 := by rintro rfl; exact ht (by decide)
  have hval : padicValNat 3 (l.map Nat.factorial).prod = s := by
    rw [← hprod, padicValNat.mul (by positivity) ht0, padicValNat.pow,
      padicValNat.eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 2)]
    simp [s]
  have hcap : ∀ a ∈ l, a ≤ k := by
    intro a ha
    have hd : a.factorial ∣ (l.map Nat.factorial).prod :=
      List.dvd_prod (List.mem_map.mpr ⟨a, ha, rfl⟩)
    have hv := valuation_mono_of_dvd (p := 3) (factorialProduct_pos l).ne' hd
    rw [hval] at hv
    have hh := padicValNat_factorial_mul (p := 3) (a/3)
    rw [padicValNat_mul_div_factorial] at hh
    dsimp [k]
    omega
  have hbudget := odd_budget l hcap
  rw [hval, ← hprod] at hbudget
  have htdiv : t ∣ 2^l.length * k.factorial^s :=
    (Nat.dvd_mul_left t (2^e)).trans hbudget
  exact ((Nat.prime_two.coprime_iff_not_dvd.mpr ht).symm.pow_right l.length).dvd_of_dvd_mul_left htdiv

private theorem three_part_bound {e t : ℕ} (he : e ≠ 0)
    (ht : t + 1 = 2^e ∨ 2^e + 1 = t) : 3^(padicValNat 3 t - 1) ≤ e := by
  let m := 4^e-1
  have hm : m ≠ 0 := Nat.sub_ne_zero_of_lt (Nat.one_lt_pow he (by decide))
  have hm_eq : m = (2^e + 1) * (2^e - 1) := by
    have hbase : (4:ℕ)^e = (2^e)^2 := by
      rw [show (4:ℕ) = 2^2 by decide, ← pow_mul, Nat.mul_comm 2 e, pow_mul]
    simpa [m, hbase] using (Nat.pow_two_sub_pow_two (2^e) 1)
  have hdiv : t ∣ m := by
    rw [hm_eq]
    rcases ht with h | h
    · exact dvd_mul_of_dvd_right (dvd_of_eq (by omega)) _
    · exact dvd_mul_of_dvd_left (dvd_of_eq h.symm) _
  have hbound := valuation_mono_of_dvd (p := 3) hm hdiv
  have hlte := padicValNat.pow_sub_pow (p := 3) (by decide : Odd (3:ℕ))
    (by decide : 1 < (4:ℕ)) (by decide) (by decide) he
  have hmval : padicValNat 3 m = 1 + padicValNat 3 e := by
    simpa [m, padicValNat.self (by decide : 1 < (3:ℕ))] using hlte
  have hs : padicValNat 3 t - 1 ≤ padicValNat 3 e := by omega
  exact (Nat.pow_le_pow_right (by decide) hs).trans
    (Nat.le_of_dvd (Nat.pos_of_ne_zero he) pow_padicValNat_dvd)

private theorem factorial_upper (k : ℕ) : k.factorial ≤ 2^(k*k) := by
  rw [pow_mul]
  exact k.factorial_le_pow.trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)

private theorem exponent_upper {e t s : ℕ}
    (ht : t + 1 = 2^e ∨ 2^e + 1 = t) (hd : t ∣ (3*s+2).factorial^s) :
    e ≤ (3*s+2)^2*s+1 := by
  let k := 3*s+2
  have hsize := Nat.le_of_dvd (pow_pos (Nat.factorial_pos _) _) hd
  have hExp : (3*s+2).factorial^s ≤ 2^((3*s+2)^2*s) := by
    rw [pow_mul, pow_two]
    exact Nat.pow_le_pow_left (factorial_upper _) s
  have htwo : 1 ≤ (2:ℕ)^((3*s+2)^2*s) := Nat.one_le_pow _ 2 (by decide)
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp
  rw [pow_succ]
  rcases ht with h | h <;> omega

private theorem three_exp_growth {s : ℕ} (hs : 10 ≤ s) :
    (3*s+2)^2*s+1 < 3^(s-1) := by
  induction s, hs using Nat.le_induction with
  | base => decide
  | succ s hs ih =>
    rw [show s+1-1 = (s-1)+1 by omega, pow_succ]
    calc (3*(s+1)+2)^2*(s+1)+1 ≤ ((3*s+2)^2*s+1)*3 := by
           obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hs
           nlinarith only [Nat.zero_le u, Nat.zero_le (u^2), Nat.zero_le (u^3)]
         _ < 3^(s-1)*3 := by omega

private def admissible (e t : ℕ) : Bool :=
  let s := padicValNat 3 t
  let m := 2^e*t
  decide (t ∣ (3*s+2).factorial^s ∧ (7 ∣ m → (7 : ℕ).factorial ∣ m))

private def known (e t : ℕ) : Bool :=
  let n := max (2^e) t
  decide (n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 9 ∨ n = 16)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem small_check : ∀ i : Fin 926, i.val ≠ 0 →
    (admissible i (2^i.val - 1) → known i (2^i.val - 1)) ∧
    (admissible i (2^i.val + 1) → known i (2^i.val + 1)) := by
  decide +kernel

/-- Possible upper neighbors when the even member is a power of two. -/
theorem twoPower_pairs {e t : ℕ} (he : e ≠ 0) (ht : t + 1 = 2^e ∨ 2^e + 1 = t)
    (l : List ℕ) (hprod : 2^e * t = (l.map Nat.factorial).prod) :
    let n := max (2^e) t
    n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 9 ∨ n = 16 := by
  let s := padicValNat 3 t
  have hpow : 1 < (2:ℕ)^e := Nat.one_lt_pow he (by decide)
  have heven : 2 ∣ (2:ℕ)^e := dvd_pow_self 2 he
  have hodd : ¬ 2 ∣ t := by rcases ht with h | h <;> omega
  have hd := odd_neighbor_dvd_factorial_power hodd l hprod
  have hemax := exponent_upper ht hd
  have hemin := three_part_bound he ht
  have hs : s ≤ 9 := by
    by_contra! h
    exact (Nat.not_lt_of_ge (hemin.trans hemax)) (three_exp_growth (by omega : 10 ≤ s))
  have htbound : t ≤ (29:ℕ).factorial^9 := calc
    t ≤ (3*s+2).factorial^s := Nat.le_of_dvd (pow_pos (Nat.factorial_pos _) _) hd
    _ ≤ (29:ℕ).factorial^s := Nat.pow_le_pow_left (Nat.factorial_le (by omega)) _
    _ ≤ (29:ℕ).factorial^9 := Nat.pow_le_pow_right (Nat.factorial_pos _) hs
  have hlim : (29:ℕ).factorial^9+1 < 2^926 := by decide +kernel
  have hsmall : e < 926 := (Nat.pow_lt_pow_iff_right (by decide : 1 < (2:ℕ))).mp
    (by rcases ht with h | h <;> omega)
  have hadm : admissible e t := by
    unfold admissible
    apply decide_eq_true
    refine ⟨hd, fun hd7 => ?_⟩
    rw [hprod] at hd7 ⊢
    exact prime_factorial_dvd (by decide) l hd7
  obtain ⟨hminus, hplus⟩ := small_check ⟨e, hsmall⟩ he
  have result : known e t := by
    rcases ht with h | h
    · obtain rfl : t = 2^e - 1 := by omega
      exact hminus hadm
    · obtain rfl : t = 2^e + 1 := h.symm
      exact hplus hadm
  exact of_decide_eq_true result


theorem gapTwo_twoPower_classification {n e : ℕ} (hn : 1 < n) (he : e ≠ 0)
    (hside : n = 2^e ∨ n - 1 = 2^e) :
    (∃ l : List ℕ, n * (n - 1) = (l.map Nat.factorial).prod) ↔
    n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 9 ∨ n = 16 := by
  constructor
  · rintro ⟨l, hl⟩
    rcases hside with h | h
    · have nh : n - 1 + 1 = 2^e := by omega
      have heq := congrArg (· * (n - 1)) h
      have hcase := twoPower_pairs he (Or.inl nh) l (heq ▸ hl)
      simpa [← h, Nat.max_eq_left (by omega : n - 1 ≤ n)] using hcase
    · have nh : 2^e + 1 = n := by omega
      have heq : n * (n - 1) = 2^e * n := by rw [← h, Nat.mul_comm]
      have hcase := twoPower_pairs he (Or.inr nh) l (heq ▸ hl)
      simpa [← h, Nat.max_eq_right (by omega : n - 1 ≤ n)] using hcase
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact ⟨[2], by decide⟩
    · exact ⟨[3], by decide⟩
    · exact ⟨[3,2], by decide⟩
    · exact ⟨[3,3,2], by decide⟩
    · exact ⟨[5,2], by decide⟩

private theorem gapTwo_bounded_twoPower {n e : ℕ} (hn : 1 < n) (he : e ≠ 0)
    (hside : n = 2^e ∨ n - 1 = 2^e) (l : List ℕ) (hl : n * (n - 1) = (l.map Nat.factorial).prod)
    (hcap : ∀ a ∈ l, a ≤ n - 2) : n = 9 ∨ n = 16 := by
  rcases (gapTwo_twoPower_classification hn he hside).mp ⟨l, hl⟩ with h | h | h | h | h
  · subst n
    exact (no_prime_of_small_indices Nat.prime_two l (fun a ha => by have := hcap a ha; omega)
      (hl ▸ (by decide : 2 ∣ 2 * (2 - 1)))).elim
  · subst n
    exact (no_prime_of_small_indices Nat.prime_three l (fun a ha => by have := hcap a ha; omega)
      (hl ▸ (by decide : 3 ∣ 3 * (3 - 1)))).elim
  · subst n
    exact (no_prime_of_small_indices Nat.prime_three l (fun a ha => by have := hcap a ha; omega)
      (hl ▸ (by decide : 3 ∣ 4 * (4 - 1)))).elim
  · exact Or.inl h
  · exact Or.inr h

/-- With the official list conditions and a prime power on either side of
the consecutive pair, the only possible upper neighbors are 9 and 16. -/
theorem gapTwo_bounded_primePower_classification {n p r : ℕ} (hn : 1 < n)
    (hp : p.Prime) (hr : r ≠ 0) (hside : n = p^r ∨ n - 1 = p^r) :
    (∃ l : List ℕ, n * (n - 1) = (l.map Nat.factorial).prod ∧
      l.Pairwise (· ≥ ·) ∧ (∀ a ∈ l, 1 < a) ∧ (∀ a ∈ l, a ≤ n - 2)) ↔
    n = 9 ∨ n = 16 := by
  constructor
  · intro h
    rcases hp.eq_two_or_odd with rfl | hodd
    · obtain ⟨l, hl, _, _, hcap⟩ := h
      exact gapTwo_bounded_twoPower hn hr hside l hl hcap
    · exact Or.inl ((gapTwo_bounded_odd_primePower_classification hn hp (by omega) hr hside).mp h)
  · rintro (rfl | rfl)
    · refine ⟨[3, 3, 2], by decide, by decide, ?_, ?_⟩ <;> simp
    · refine ⟨[5, 2], by decide, by decide, ?_, ?_⟩ <;> simp


/-- In any gap-two candidate above 16, each neighbor separately has at least
two distinct prime divisors. -/
theorem two_distinct_primes_on_each_side {n : ℕ} (hn : 16 < n) (l : List ℕ)
    (hprod : n * (n - 1) = (l.map Nat.factorial).prod) (hsort : l.Pairwise (· ≥ ·))
    (hlo : ∀ a ∈ l, 1 < a) (hhi : ∀ a ∈ l, a ≤ n - 2) :
    1 < n.primeFactors.card ∧ 1 < (n - 1).primeFactors.card := by
  have hfree (x : ℕ) (hx : n = x ∨ n - 1 = x) : ¬ IsPrimePow x := by
    intro hpw
    obtain ⟨p, r, hp, hr, hpow⟩ := (isPrimePow_nat_iff x).mp hpw
    have hside : n = p^r ∨ n - 1 = p^r := hpow.symm ▸ hx
    have hsol := (gapTwo_bounded_primePower_classification (by omega : 1 < n)
      hp hr.ne' hside).mp ⟨l, hprod, hsort, hlo, hhi⟩
    omega
  exact ⟨Finset.one_lt_card_iff_nontrivial.mpr
      ((Nat.not_isPrimePow_iff_nontrivial_of_two_le (by omega : 2 ≤ n)).mp (hfree n (Or.inl rfl))),
    Finset.one_lt_card_iff_nontrivial.mpr
      ((Nat.not_isPrimePow_iff_nontrivial_of_two_le (by omega : 2 ≤ n - 1)).mp
        (hfree (n - 1) (Or.inr rfl)))⟩

end Erdos373TwoPowerNeighbors
