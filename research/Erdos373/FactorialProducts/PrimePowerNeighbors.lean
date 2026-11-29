module

public import Mathlib.NumberTheory.Multiplicity
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Data.Nat.Prime.Factorial
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Tactic.Linarith

public section

/-! Exclusion of an odd prime power on one side of a consecutive pair whose
product is a product of factorials. -/

namespace Erdos373PrimePowerNeighbors

private theorem primeVal_factorial_antitone {q p : ℕ} (hq : q.Prime) (hp : p.Prime)
    (hqp : q ≤ p) (a : ℕ) : padicValNat p a.factorial ≤ padicValNat q a.factorial := by
  let : Fact q.Prime := ⟨hq⟩
  let : Fact p.Prime := ⟨hp⟩
  let b := max (Nat.log q a) (Nat.log p a) + 1
  rw [padicValNat_factorial (by dsimp [b]; omega : Nat.log p a < b),
    padicValNat_factorial (by dsimp [b]; omega : Nat.log q a < b)]
  exact Finset.sum_le_sum fun i _ =>
    Nat.div_le_div_left (Nat.pow_le_pow_left hqp i) (pow_pos hq.pos _)

theorem factorialProduct_pos (l : List ℕ) : 0 < (l.map Nat.factorial).prod := by
  induction l with
  | nil => decide
  | cons a l ih => exact Nat.mul_pos (Nat.factorial_pos _) ih

/-- Prime exponents in a product of factorials decrease weakly as the prime grows. -/
theorem primeVal_factorialProduct_antitone {q p : ℕ} (hq : q.Prime) (hp : p.Prime)
    (hqp : q ≤ p) (l : List ℕ) :
    padicValNat p (l.map Nat.factorial).prod ≤ padicValNat q (l.map Nat.factorial).prod := by
  let : Fact q.Prime := ⟨hq⟩
  let : Fact p.Prime := ⟨hp⟩
  induction l with
  | nil => simp
  | cons a l ih =>
    change padicValNat p (a.factorial * (l.map Nat.factorial).prod) ≤
      padicValNat q (a.factorial * (l.map Nat.factorial).prod)
    rw [padicValNat.mul (p := p) (Nat.factorial_ne_zero a) (factorialProduct_pos l).ne',
      padicValNat.mul (p := q) (Nat.factorial_ne_zero _) (factorialProduct_pos l).ne']
    exact Nat.add_le_add (primeVal_factorial_antitone hq hp hqp a) ih

theorem valuation_mono_of_dvd {p a b : ℕ} [Fact p.Prime] (hb : b ≠ 0)
    (hab : a ∣ b) : padicValNat p a ≤ padicValNat p b :=
  (padicValNat_dvd_iff_le hb).mp (pow_padicValNat_dvd.trans hab)

private theorem dyadicPart_le (a : ℕ) (ha : 0 < a) : 2 ^ padicValNat 2 a ≤ a :=
  Nat.le_of_dvd ha pow_padicValNat_dvd

private theorem dyadicPart_le_two {a : ℕ} (ha : a ≠ 0) (hfour : ¬ 4 ∣ a) :
    2 ^ padicValNat 2 a ≤ 2 := by
  have hv : ¬ 2 ≤ padicValNat 2 a :=
    fun h => hfour ((padicValNat_dvd_iff_le ha).mpr h : 2 ^ 2 ∣ a)
  exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : padicValNat 2 a ≤ 1)

private theorem twoPart_product_pm_one {p : ℕ} (hp : 1 < p) (hodd : ¬ 2 ∣ p) :
    2 ^ padicValNat 2 (p + 1) * 2 ^ padicValNat 2 (p - 1) ≤ 2 * (p + 1) := by
  by_cases hp4 : 4 ∣ p + 1
  · have hminus := dyadicPart_le_two (by omega : p - 1 ≠ 0) (by omega : ¬ 4 ∣ p - 1)
    simpa [Nat.mul_comm] using (Nat.mul_le_mul (dyadicPart_le (p + 1) (by omega)) hminus)
  · exact Nat.mul_le_mul (dyadicPart_le_two (by omega) hp4)
      ((dyadicPart_le (p - 1) (by omega)).trans (by omega))

/-- The power of two in either neighbor of p^r is at most 2(p+1)r.
Apply the even-exponent lifting formula to p^(2r)−1, which contains both neighbors. -/
theorem dyadicPart_of_primePower_neighbor {p r t : ℕ} (hp : 1 < p)
    (hodd : ¬ 2 ∣ p) (hr : r ≠ 0) (ht : t + 1 = p^r ∨ p^r + 1 = t) :
    2 ^ padicValNat 2 t ≤ 2 * (p + 1) * r := by
  let m := p ^ (r * 2) - 1
  have hm : m ≠ 0 := Nat.sub_ne_zero_of_lt (Nat.one_lt_pow (by omega) hp)
  have hm_eq : m = (p ^ r + 1) * (p ^ r - 1) := by
    simpa [m, pow_mul] using (Nat.pow_two_sub_pow_two (p^r) 1)
  have hdiv : t ∣ m := by
    rw [hm_eq]
    rcases ht with h | h
    · exact dvd_mul_of_dvd_right (dvd_of_eq (by omega)) _
    · exact dvd_mul_of_dvd_left (dvd_of_eq h.symm) _
  have hval := valuation_mono_of_dvd (p := 2) hm hdiv
  have heven : Even (r * 2) := ⟨r, by omega⟩
  have hlte := padicValNat.pow_two_sub_one hp hodd (by omega : r*2 ≠ 0) heven
  have hr2 : padicValNat 2 (r * 2) = padicValNat 2 r + 1 := by
    rw [padicValNat.mul hr (by decide), padicValNat.self (by decide)]
  have hmval : padicValNat 2 m =
      padicValNat 2 (p + 1) + padicValNat 2 (p - 1) + padicValNat 2 r := by
    change padicValNat 2 (p^(r*2)-1) = _
    omega
  calc 2 ^ padicValNat 2 t ≤ 2 ^ padicValNat 2 m := Nat.pow_le_pow_right (by decide) hval
       _ = (2 ^ padicValNat 2 (p + 1) * 2 ^ padicValNat 2 (p - 1)) *
           2 ^ padicValNat 2 r := by rw [hmval, pow_add, pow_add]
       _ ≤ 2 * (p + 1) * r :=
           Nat.mul_le_mul (twoPart_product_pm_one hp hodd) (dyadicPart_le r (by omega))

private theorem exponential_gap {e : ℕ} (he : 9 ≤ e) : 4 * (e + 1) * e < 2 ^ e := by
  induction e, he using Nat.le_induction with
  | base => decide
  | succ e he ih =>
    rw [pow_succ]
    calc 4 * (e + 1 + 1) * (e + 1) ≤ (4 * (e + 1) * e) * 2 := by
           nlinarith [Nat.zero_le (e * (e - 2)), Nat.sub_add_cancel (by omega : 2 ≤ e)]
         _ < 2 ^ e * 2 := by omega

/-- In the gap-two problem a 512-divisible triangular product cannot have an
odd prime power for a neighbor. The hypothesis p! ∣ p^r t is supplied directly
by the official statement. -/
theorem exclude_odd_primePower {p r t : ℕ} (hp : p.Prime) (hodd : ¬ 2 ∣ p)
    (hr : r ≠ 0) (ht : t + 1 = p^r ∨ p^r + 1 = t) (h512 : 512 ∣ p^r * t)
    (hfac : p.factorial ∣ p^r * t) (l : List ℕ) :
    p^r * t ≠ (l.map Nat.factorial).prod := by
  intro heq
  let : Fact p.Prime := ⟨hp⟩
  let e := padicValNat 2 t
  have hpr : 1 < p^r := Nat.one_lt_pow hr hp.one_lt
  have htpos : 0 < t := by rcases ht with h | h <;> omega
  have htotal : p^r*t ≠ 0 := Nat.mul_ne_zero (by positivity) htpos.ne'
  have heqVal : padicValNat 2 (p^r*t) = e := by
    rw [padicValNat.mul (by positivity) htpos.ne', padicValNat.pow,
      padicValNat.eq_zero_of_not_dvd hodd]
    simp [e]
  have h9 : 9 ≤ e := heqVal ▸ (padicValNat_dvd_iff_le htotal).mp
    (show (2 : ℕ)^9 ∣ p^r * t from h512)
  have hrVal := (padicValNat_dvd_iff_le (p := p) htotal).mp (Nat.dvd_mul_right (p^r) t)
  have hv := primeVal_factorialProduct_antitone Nat.prime_two hp hp.two_le l
  rw [← heq, heqVal] at hv
  have hre : r ≤ e := hrVal.trans hv
  have hh := padicValNat_factorial_mul (p := 2) (p/2)
  rw [padicValNat_mul_div_factorial] at hh
  have hd := valuation_mono_of_dvd (p := 2) htotal hfac
  rw [heqVal] at hd
  have hpCap : p + 1 ≤ 2 * (e + 1) := by omega
  have hu := dyadicPart_of_primePower_neighbor hp.one_lt hodd hr ht
  have hbound : 2 * (p + 1) * r ≤ 4 * (e + 1) * e := by
    calc 2 * (p + 1) * r ≤ (2 * (2 * (e + 1))) * e :=
           Nat.mul_le_mul (Nat.mul_le_mul_left 2 hpCap) hre
         _ = _ := by ring
  exact (Nat.not_lt_of_ge (hu.trans hbound)) (exponential_gap h9)


/-- The odd-prime-power case in the exact notation and divisibility assumptions
of Erdos373.erdos_373.variants.maximal_solution.R1.H2.R1.H2. -/
theorem gapTwo_primePower_case {n p r : ℕ} (hn : 1 < n)
    (h8192 : 8192 ∣ n * (n - 1))
    (hfac : ∀ q : ℕ, q.Prime → q ∣ n * (n - 1) → q.factorial ∣ n * (n - 1))
    (hp : p.Prime) (hodd : ¬ 2 ∣ p) (hr : r ≠ 0)
    (hside : n = p^r ∨ n - 1 = p^r) (l : List ℕ) :
    n * (n - 1) ≠ (l.map Nat.factorial).prod := by
  obtain ⟨t, ht, hmul⟩ : ∃ t, (t + 1 = p^r ∨ p^r + 1 = t) ∧
      n * (n - 1) = p^r * t := by
    rcases hside with h | h
    · exact ⟨n - 1, Or.inl (by omega), congrArg (· * (n - 1)) h⟩
    · refine ⟨n, Or.inr (by omega), ?_⟩
      rw [← h, Nat.mul_comm]
  have hpd : p ∣ n * (n - 1) := hmul.symm ▸ dvd_mul_of_dvd_left (dvd_pow_self p hr) t
  have hf := hfac p hp hpd
  have h512 := (by decide : 512 ∣ 8192).trans h8192
  rw [hmul] at hf h512 ⊢
  exact exclude_odd_primePower hp hodd hr ht h512 hf l


private theorem strict_three_two_factorial {a : ℕ} (ha : 4 ≤ a) :
    padicValNat 3 a.factorial < padicValNat 2 a.factorial := by
  have h2 := padicValNat_factorial_mul (p := 2) (a/2)
  have h3 := padicValNat_factorial_mul (p := 3) (a/3)
  rw [padicValNat_mul_div_factorial] at h2 h3
  have hcomp := primeVal_factorial_antitone Nat.prime_two Nat.prime_three (by decide) (a/3)
  have hdiv := Nat.factorial_dvd_factorial (by omega : a/3 ≤ a/2)
  have hval := valuation_mono_of_dvd (p := 2) (Nat.factorial_ne_zero _) hdiv
  omega

private theorem strict_three_two_of_five {l : List ℕ}
    (hd : 5 ∣ (l.map Nat.factorial).prod) :
    padicValNat 3 (l.map Nat.factorial).prod < padicValNat 2 (l.map Nat.factorial).prod := by
  induction l with
  | nil => simp at hd
  | cons a l ih =>
    have h3 : (3 : ℕ).Prime := Nat.prime_three
    have h5 : (5 : ℕ).Prime := by decide
    change padicValNat 3 (a.factorial * (l.map Nat.factorial).prod) <
      padicValNat 2 (a.factorial * (l.map Nat.factorial).prod)
    rw [padicValNat.mul (p := 3) (Nat.factorial_ne_zero a) (factorialProduct_pos l).ne',
      padicValNat.mul (p := 2) (Nat.factorial_ne_zero a) (factorialProduct_pos l).ne']
    rcases h5.dvd_mul.mp hd with h | h
    · have hlarge := h5.dvd_factorial.mp h
      exact Nat.add_lt_add_of_lt_of_le (strict_three_two_factorial (by omega))
        (primeVal_factorialProduct_antitone Nat.prime_two h3 (by decide) l)
    · exact Nat.add_lt_add_of_le_of_lt (primeVal_factorial_antitone Nat.prime_two h3 (by decide) a)
        (ih h)

-- The prime-factorial divisibility condition also follows from the product
-- representation. This is the elementary condition used by the parent reduction.
theorem prime_factorial_dvd {p : ℕ} (hp : p.Prime) (l : List ℕ)
    (hd : p ∣ (l.map Nat.factorial).prod) : p.factorial ∣ (l.map Nat.factorial).prod := by
  induction l with
  | nil => exact (hp.not_dvd_one (by simpa using hd)).elim
  | cons a l ih =>
    rcases hp.dvd_mul.mp hd with ha | hl
    · exact dvd_mul_of_dvd_left (Nat.factorial_dvd_factorial (hp.dvd_factorial.mp ha)) _
    · exact dvd_mul_of_dvd_right (ih hl) _

private def admissible (p r t : ℕ) : Bool :=
  let m := p^r * t
  decide (p.factorial ∣ m ∧ r ≤ padicValNat 2 m ∧
    padicValNat 5 m ≤ padicValNat 3 m ∧ (5 ∣ m → padicValNat 3 m < padicValNat 2 m))

private def smallPair (p r t : ℕ) : Bool :=
  decide ((p^r = 3 ∧ (t = 2 ∨ t = 4)) ∨ (p^r = 9 ∧ t = 8))

private theorem small_check : ∀ (q : Fin 18) (j : Fin 9),
    q.val.Prime → ¬ 2 ∣ q.val → j.val ≠ 0 →
    (admissible q j (q.val^j.val - 1) → smallPair q j (q.val^j.val - 1)) ∧
    (admissible q j (q.val^j.val + 1) → smallPair q j (q.val^j.val + 1)) := by
  decide +kernel

/-- The unordered adjacent pairs whose product is factorial-representable
and whose odd member is an odd prime power are (2,3), (3,4) and (8,9). -/
theorem odd_primePower_pairs {p r t : ℕ} (hp : p.Prime) (hodd : ¬ 2 ∣ p) (hr : r ≠ 0)
    (ht : t + 1 = p^r ∨ p^r + 1 = t) (l : List ℕ)
    (hprod : p^r * t = (l.map Nat.factorial).prod) :
    (p^r = 3 ∧ (t = 2 ∨ t = 4)) ∨ (p^r = 9 ∧ t = 8) := by
  let : Fact p.Prime := ⟨hp⟩
  let m := p^r * t
  have hmprod : m = (l.map Nat.factorial).prod := hprod
  have hm : m ≠ 0 := hmprod.symm ▸ (factorialProduct_pos l).ne'
  have hfac : p.factorial ∣ m := hmprod.symm ▸ prime_factorial_dvd hp l
    (hprod ▸ dvd_mul_of_dvd_left (dvd_pow_self p hr) t)
  have e_small : padicValNat 2 m < 9 := by
    by_contra! he
    have h512 := (padicValNat_dvd_iff_le (p := 2) hm).mpr he
    exact exclude_odd_primePower hp hodd hr ht h512 hfac l hprod
  have hdp := (padicValNat_dvd_iff_le (p := p) hm).mp (show p^r ∣ m from Nat.dvd_mul_right _ _)
  have hva := primeVal_factorialProduct_antitone Nat.prime_two hp hp.two_le l
  rw [← hprod] at hva
  have hrle : r ≤ padicValNat 2 m := hdp.trans hva
  have hh := padicValNat_factorial_mul (p := 2) (p/2)
  rw [padicValNat_mul_div_factorial] at hh
  have hcap := valuation_mono_of_dvd (p := 2) hm hfac
  have hpbd : p < 18 := by omega
  have hrbd : r < 9 := by omega
  have hadm : admissible p r t := by
    unfold admissible
    apply decide_eq_true
    exact ⟨hfac, hrle,
      hprod.symm ▸ primeVal_factorialProduct_antitone Nat.prime_three (by decide : (5:ℕ).Prime)
        (by decide) l,
      fun hd => hprod.symm ▸ strict_three_two_of_five (hprod ▸ hd)⟩
  obtain ⟨hminus, hplus⟩ := small_check ⟨p, hpbd⟩ ⟨r, hrbd⟩ hp hodd hr
  have hresult : smallPair p r t := by
    rcases ht with h | h
    · obtain rfl : t = p^r - 1 := by omega
      exact hminus hadm
    · obtain rfl : t = p^r + 1 := h.symm
      exact hplus hadm
  exact of_decide_eq_true hresult

theorem gapTwo_odd_primePower_classification {n p r : ℕ} (hn : 1 < n)
    (hp : p.Prime) (hodd : ¬ 2 ∣ p) (hr : r ≠ 0) (hside : n = p^r ∨ n - 1 = p^r) :
    (∃ l : List ℕ, n * (n - 1) = (l.map Nat.factorial).prod) ↔
    n = 3 ∨ n = 4 ∨ n = 9 := by
  constructor
  · rintro ⟨l, hl⟩
    rcases hside with h | h
    · have nh : (n - 1) + 1 = p^r := by omega
      have heq := congrArg (· * (n - 1)) h
      have hcase := odd_primePower_pairs hp hodd hr (Or.inl nh) l (heq ▸ hl)
      omega
    · have nh : p^r + 1 = n := by omega
      have heq : n * (n - 1) = p^r * n := by rw [← h, Nat.mul_comm]
      have hcase := odd_primePower_pairs hp hodd hr (Or.inr nh) l (heq ▸ hl)
      omega
  · rintro (rfl | rfl | rfl)
    · exact ⟨[3], by decide⟩
    · exact ⟨[3,2], by decide⟩
    · exact ⟨[3,3,2], by decide⟩


theorem no_prime_of_small_indices {p : ℕ} (hp : p.Prime) (l : List ℕ)
    (hsmall : ∀ a ∈ l, a < p) : ¬ p ∣ (l.map Nat.factorial).prod := by
  induction l with
  | nil => exact hp.not_dvd_one
  | cons a l ih =>
    intro hd
    rcases hp.dvd_mul.mp hd with ha | ht
    · exact (Nat.not_le_of_lt (hsmall a List.mem_cons_self)) (hp.dvd_factorial.mp ha)
    · exact ih (fun b hb => hsmall b (List.mem_cons_of_mem _ hb)) ht

/-- With the official upper bound on indices, (8,9) is the sole surviving pair. -/
theorem gapTwo_bounded_odd_primePower_classification {n p r : ℕ} (hn : 1 < n)
    (hp : p.Prime) (hodd : ¬ 2 ∣ p) (hr : r ≠ 0) (hside : n = p^r ∨ n - 1 = p^r) :
    (∃ l : List ℕ, n * (n - 1) = (l.map Nat.factorial).prod ∧
      l.Pairwise (· ≥ ·) ∧ (∀ a ∈ l, 1 < a) ∧ (∀ a ∈ l, a ≤ n - 2)) ↔ n = 9 := by
  constructor
  · rintro ⟨l, hl, _, _, hcap⟩
    rcases (gapTwo_odd_primePower_classification hn hp hodd hr hside).mp ⟨l, hl⟩ with h | h | h
    · subst n
      exact (no_prime_of_small_indices Nat.prime_three l (fun a ha => by have := hcap a ha; omega)
        (hl ▸ (by decide : 3 ∣ 3 * (3 - 1)))).elim
    · subst n
      exact (no_prime_of_small_indices Nat.prime_three l (fun a ha => by have := hcap a ha; omega)
        (hl ▸ (by decide : 3 ∣ 4 * (4 - 1)))).elim
    · exact h
  · rintro rfl
    refine ⟨[3, 3, 2], by decide, by decide, ?_, ?_⟩ <;> simp

end Erdos373PrimePowerNeighbors
