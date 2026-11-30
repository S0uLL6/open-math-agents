module

public import FactorialWeightCert
public import PrimePowerNeighbors
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Positivity
public import Mathlib.Data.Finset.Powerset

public section

/-! Sharp limits on the amount of a factorial carried by four or five primes
other than 2 and 3. -/

namespace Erdos373FactorialWeight

open Finset
open Erdos373PrimePowerNeighbors

/-- Product of the full primary parts of m belonging to the primes in S. -/
@[expose] def supportPart (S : Finset ℕ) (m : ℕ) : ℕ :=
  ∏ p ∈ S, p ^ padicValNat p m

private theorem square_le_dyadic {p : ℕ} (hp : 7 ≤ p) : p^2 ≤ 2^(p-1) := by
  induction p, hp using Nat.le_induction with
  | base => decide
  | succ p hp ih =>
    have hstep : (p+1)^2 ≤ p^2*2 := by
      obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hp
      nlinarith [Nat.zero_le (k*k)]
    rw [show p+1-1 = (p-1)+1 by omega,pow_succ]
    exact hstep.trans (Nat.mul_le_mul_right 2 ih)

private theorem tail_square_bound (S : Finset ℕ) (a : ℕ) (ha : 0 < a)
    (hs : ∀ p ∈ S, p.Prime ∧ 7 ≤ p) : (supportPart S a.factorial)^2 ≤ (2^a)^S.card := by
  have each (p : ℕ) (hp : p ∈ S) : (p^(padicValNat p a.factorial))^2 ≤ 2^a := by
    obtain ⟨hpr,h7⟩ := hs p hp
    let : Fact p.Prime := ⟨hpr⟩
    calc (p^(padicValNat p a.factorial))^2 = (p^2)^(padicValNat p a.factorial) := by
           rw [← pow_mul, ← pow_mul, Nat.mul_comm]
         _ ≤ (2^(p-1))^(padicValNat p a.factorial) := Nat.pow_le_pow_left (square_le_dyadic h7) _
         _ ≤ 2^a := by
           rw [← pow_mul]
           exact Nat.pow_le_pow_right (by decide)
             (sub_one_mul_padicValNat_factorial_lt_of_ne_zero p ha.ne').le
  calc (supportPart S a.factorial)^2 = ∏ p ∈ S, (p^(padicValNat p a.factorial))^2 :=
         (Finset.prod_pow _ _ _).symm
       _ ≤ ∏ _p ∈ S, 2^a := Finset.prod_le_prod' each
       _ = _ := by simp

set_option maxRecDepth 4096 in
private theorem large_factorial (a : ℕ) (ha : 180 ≤ a) : 2*64^a ≤ a.factorial := by
  induction a, ha using Nat.le_induction with
  | base => decide
  | succ a ha ih =>
    rw [pow_succ,Nat.factorial_succ]
    calc 2*(64^a*64) = (2*64^a)*64 := (Nat.mul_assoc _ _ _).symm
         _ ≤ a.factorial*(a+1) := Nat.mul_le_mul ih (by omega)
         _ = (a+1)*a.factorial := Nat.mul_comm _ _

private theorem weight_large (S : Finset ℕ) (a : ℕ) (ha : 180 ≤ a)
    (hs : ∀ p ∈ S, p.Prime ∧ 5 ≤ p) (hcard : S.card ≤ 5) :
    2*(supportPart S a.factorial)^2 ≤ a.factorial := by
  have hS7 (p : ℕ) (hp : p ∈ S) (h5 : p ≠ 5) : p.Prime ∧ 7 ≤ p := by
    obtain ⟨hpr,hlo⟩ := hs p hp
    refine ⟨hpr,?_⟩
    by_contra! hh
    exact (by decide : ¬ Nat.Prime 6) ((show p = 6 by omega) ▸ hpr)
  have hbound : (supportPart S a.factorial)^2 ≤ (2^a)^6 := by
    by_cases h5 : 5 ∈ S
    · let : Fact (Nat.Prime 5) := ⟨by decide⟩
      have hd : 5^padicValNat 5 a.factorial ≤ 2^a := calc
        _ ≤ (2^4)^padicValNat 5 a.factorial := Nat.pow_le_pow_left (by decide) _
        _ ≤ 2^a := by
          rw [← pow_mul]
          exact Nat.pow_le_pow_right (by decide)
            (sub_one_mul_padicValNat_factorial_lt_of_ne_zero 5 (by omega : a ≠ 0)).le
      have ht := tail_square_bound (S.erase 5) a (by omega) (fun p h =>
        hS7 p (Finset.mem_erase.mp h).2 (Finset.mem_erase.mp h).1)
      have hspl : supportPart S a.factorial = 5^padicValNat 5 a.factorial *
          supportPart (S.erase 5) a.factorial := by
        unfold supportPart
        nth_rw 1 [← Finset.insert_erase h5]
        rw [Finset.prod_insert (Finset.notMem_erase _ _)]
      rw [hspl,mul_pow]
      have hc : (S.erase 5).card ≤ 4 := by rw [Finset.card_erase_of_mem h5]; omega
      exact (Nat.mul_le_mul (Nat.pow_le_pow_left hd 2) (ht.trans (Nat.pow_le_pow_right (by positivity) hc))).trans_eq
        (pow_add _ 2 4).symm
    · exact (tail_square_bound S a (by omega) (fun p hp => hS7 p hp (fun h => h5 (h ▸ hp)))).trans
        (Nat.pow_le_pow_right (by positivity) (by omega : S.card ≤ 6))
  have heq : (2^a)^6 = 64^a := by rw [← pow_mul, Nat.mul_comm, pow_mul]; rfl
  exact (Nat.mul_le_mul_left 2 (hbound.trans_eq heq)).trans (large_factorial a ha)

private theorem valuation_short {a p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (ha : a < 180) :
    padicValNat p a.factorial = a/p + a/p/p + a/p/p/p := by
  let : Fact p.Prime := ⟨hp⟩
  have h1 : a/p < 36 := (Nat.div_lt_iff_lt_mul hp.pos).mpr (by omega)
  have h2 : a/p/p < 8 := (Nat.div_lt_iff_lt_mul hp.pos).mpr (by omega)
  have h3 : a/p/p/p < 2 := (Nat.div_lt_iff_lt_mul hp.pos).mpr (by omega)
  have hz : padicValNat p (a/p/p/p).factorial = 0 :=
    padicValNat.eq_zero_of_not_dvd (fun h => (by omega : ¬p ≤ a/p/p/p) (hp.dvd_factorial.mp h))
  have h4 := padicValNat_factorial_mul (p := p) (a/p)
  have h5' := padicValNat_factorial_mul (p := p) (a/p/p)
  have h6 := padicValNat_factorial_mul (p := p) (a/p/p/p)
  rw [padicValNat_mul_div_factorial] at h4 h5' h6
  omega

private theorem indicator_product (S U : Finset ℕ) (h : S ⊆ U) (f : ℕ → ℕ) :
    (∏ p ∈ U, if p ∈ S then f p else 1) = ∏ p ∈ S, f p := by
  calc _ = ∏ p ∈ S, if p ∈ S then f p else 1 :=
         (Finset.prod_subset h (fun p _ hh => by simp [hh])).symm
       _ = _ := Finset.prod_congr rfl (fun p hp => by simp [hp])

/-- Replacing a set's low weights by t and adjoining every weight above t
bounds its product using only its cardinality. -/
private theorem threshold_product (S H : Finset ℕ) (f : ℕ → ℕ) {d t : ℕ}
    (ht : 0 < t) (hcard : S.card ≤ d) (hlow : ∀ p ∈ S, p ∉ H → f p ≤ t)
    (hhigh : ∀ p ∈ H, t ≤ f p) :
    (∏ p ∈ S, f p)*t^H.card ≤ (∏ p ∈ H, f p)*t^d := by
  let U := S ∪ H
  have hs : S ⊆ U := Finset.subset_union_left
  have hh : H ⊆ U := Finset.subset_union_right
  have hpt (p : ℕ) (_ : p ∈ U) :
      (if p ∈ S then f p else 1)*(if p ∈ H then t else 1) ≤
        (if p ∈ H then f p else 1)*(if p ∈ S then t else 1) := by
    by_cases hS : p ∈ S <;> by_cases hH : p ∈ H
    · simp [hS,hH]
    · simpa [hS,hH] using hlow p hS hH
    · simpa [hS,hH] using hhigh p hH
    · simp [hS,hH]
  have hprod := Finset.prod_le_prod' hpt
  simp only [Finset.prod_mul_distrib, indicator_product S U hs, indicator_product H U hh,
    Finset.prod_const] at hprod
  exact hprod.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right ht hcard))

set_option maxRecDepth 4096 in
private theorem small_prime_list : ∀ p : Fin 180, 5 ≤ p.val → p.val.Prime → p.val ∈ trialPrimes := by
  decide

theorem from_certificate {d C D a : ℕ} (ha : a < 180) (hcert : certificate d C D a)
    (S : Finset ℕ) (hs : ∀ p ∈ S, p.Prime ∧ 5 ≤ p) (hcard : S.card ≤ d) :
    C*(supportPart S a.factorial)^2 ≤ D*a.factorial := by
  let t := threshold d a
  let H := above a t
  have ht : 0 < t := Nat.lt_of_lt_of_le (by decide : 0 < 1) (Nat.le_max_left _ _)
  have hlow (p : ℕ) (hp : p ∈ S) (hnot : p ∉ H) : shortWeight a p ≤ t := by
    by_contra! hlarge
    have hmem : p ∈ trialPrimes := by
      by_cases hsmall : p < 180
      · exact small_prime_list ⟨p,hsmall⟩ (hs p hp).2 (hs p hp).1
      · have hz : a/p = 0 := Nat.div_eq_of_lt (by omega)
        have hone : shortWeight a p = 1 := by simp [shortWeight,hz]
        omega
    exact hnot (Finset.mem_filter.mpr ⟨by simpa using hmem,hlarge⟩)
  have hhigh (p : ℕ) (hp : p ∈ H) : t ≤ shortWeight a p := (Finset.mem_filter.mp hp).2.le
  have hpart : supportPart S a.factorial = ∏ p ∈ S, shortWeight a p := by
    exact Finset.prod_congr rfl (fun p hp => by
      rw [valuation_short (hs p hp).1 (hs p hp).2 ha]; rfl)
  have hbound := threshold_product S H (shortWeight a) ht hcard hlow hhigh
  have hc : C*((∏ p ∈ H, shortWeight a p)*t^d)^2 ≤ D*a.factorial*(t^H.card)^2 := hcert
  have h := (Nat.mul_le_mul_left C (Nat.pow_le_pow_left hbound 2)).trans hc
  rw [← hpart, mul_pow, ← Nat.mul_assoc] at h
  exact Nat.le_of_mul_le_mul_right h (pow_pos (pow_pos ht _) _)

/-- Sharp bound for any set of at most four primes other than 2 and 3. -/
theorem four_prime_weight (a : ℕ) (ha : 2 ≤ a) (S : Finset ℕ)
    (hs : ∀ p ∈ S, p.Prime ∧ 5 ≤ p) (hcard : S.card ≤ 4) :
    1492992*(supportPart S a.factorial)^2 ≤ 875875*a.factorial := by
  by_cases hsmall : a < 180
  · exact from_certificate hsmall (short_four ⟨a,hsmall⟩ ha) S hs hcard
  · have h := weight_large S a (by omega) hs (by omega)
    omega

/-- Sharp bound for any set of at most five primes other than 2 and 3. -/
theorem five_prime_weight (a : ℕ) (ha : 2 ≤ a) (S : Finset ℕ)
    (hs : ∀ p ∈ S, p.Prime ∧ 5 ≤ p) (hcard : S.card ≤ 5) :
    23887872*(supportPart S a.factorial)^2 ≤ 14889875*a.factorial := by
  by_cases hsmall : a < 180
  · exact from_certificate hsmall (short_five ⟨a,hsmall⟩ ha) S hs hcard
  · have h := weight_large S a (by omega) hs hcard
    omega

theorem small_part_eq {a : ℕ} (ha : a < 180) (S : Finset ℕ)
    (hs : ∀ p ∈ S, p.Prime ∧ 5 ≤ p) :
    supportPart S a.factorial = ∏ p ∈ S, shortWeight a p := by
  exact Finset.prod_congr rfl (fun p hp => by
    rw [valuation_short (hs p hp).1 (hs p hp).2 ha]; rfl)

/-- Both constants are attained. The corresponding opposite factors are
1,492,992 at 15! and 23,887,872 at 17!. -/
theorem attained_weights :
    supportPart {5,7,11,13} (Nat.factorial 15) = 875875 ∧
    Nat.factorial 15 = 875875*1492992 ∧
    supportPart {5,7,11,13,17} (Nat.factorial 17) = 14889875 ∧
    Nat.factorial 17 = 14889875*23887872 := by
  have h4 : ∀ p ∈ ({5,7,11,13} : Finset ℕ), p.Prime ∧ 5 ≤ p := by
    intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> decide
  have h5 : ∀ p ∈ ({5,7,11,13,17} : Finset ℕ), p.Prime ∧ 5 ≤ p := by
    intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> decide
  rw [small_part_eq (by decide : 15 < 180) _ h4,small_part_eq (by decide : 17 < 180) _ h5]
  decide

theorem supportPart_mul {S : Finset ℕ} (hs : ∀ p ∈ S, p.Prime) {a b : ℕ}
    (ha : a ≠ 0) (hb : b ≠ 0) : supportPart S (a*b) = supportPart S a * supportPart S b := by
  unfold supportPart
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  let : Fact p.Prime := ⟨hs p hp⟩
  rw [padicValNat.mul ha hb,pow_add]

/-- The ratios multiply over a list. This applies each sharp per-factor
constant once for every nontrivial factorial in the representation. -/
theorem list_weight {S : Finset ℕ} {C D : ℕ} (hs : ∀ p ∈ S, p.Prime)
    (hbound : ∀ a : ℕ, 2 ≤ a → C*(supportPart S a.factorial)^2 ≤ D*a.factorial)
    (l : List ℕ) (hlo : ∀ a ∈ l, 2 ≤ a) :
    C^l.length*(supportPart S (l.map Nat.factorial).prod)^2 ≤
      D^l.length*(l.map Nat.factorial).prod := by
  induction l with
  | nil => simp [supportPart]
  | cons a l ih =>
    have h1 := hbound a (hlo a List.mem_cons_self)
    have h2 := ih (fun b hb => hlo b (List.mem_cons_of_mem _ hb))
    change C^(l.length+1)*(supportPart S (a.factorial*(l.map Nat.factorial).prod))^2 ≤ _
    rw [supportPart_mul hs (Nat.factorial_ne_zero _) (factorialProduct_pos l).ne',mul_pow,pow_succ]
    calc C^l.length*C*((supportPart S a.factorial)^2*(supportPart S (l.map Nat.factorial).prod)^2) =
          (C*(supportPart S a.factorial)^2)*(C^l.length*(supportPart S (l.map Nat.factorial).prod)^2) := by ring
         _ ≤ (D*a.factorial)*(D^l.length*(l.map Nat.factorial).prod) := Nat.mul_le_mul h1 h2
         _ = _ := by simp only [List.length_cons,List.map_cons,List.prod_cons,pow_succ]; ring

private theorem side_le_part {x M : ℕ} (hx : x ≠ 0) (hM : M ≠ 0) (hxM : x ∣ M) :
    x ≤ supportPart x.primeFactors M := by
  calc x = ∏ p ∈ x.primeFactors, p^x.factorization p := Nat.prod_primeFactors_pow_factorization hx
       _ ≤ _ := by
         apply Finset.prod_le_prod'
         intro p hp
         have hpr := Nat.prime_of_mem_primeFactors hp
         let : Fact p.Prime := ⟨hpr⟩
         rw [Nat.factorization_def x hpr]
         exact Nat.pow_le_pow_right hpr.pos (valuation_mono_of_dvd hM hxM)

/-- A side coprime to 6 in a product of consecutive neighbors must have at
least six distinct prime factors. Only y ≤ x+1 and x>2 are needed. -/
theorem six_distinct_primes {x y : ℕ} (hx : 2 < x) (hc : x.Coprime 6) (hy : y ≤ x+1)
    (l : List ℕ) (hlo : ∀ a ∈ l, 2 ≤ a) (hm : x*y = (l.map Nat.factorial).prod) :
    6 ≤ x.primeFactors.card := by
  by_contra! hsmall
  let S := x.primeFactors
  have hs (p : ℕ) (hp : p ∈ S) : p.Prime ∧ 5 ≤ p := by
    have hpr := Nat.prime_of_mem_primeFactors hp
    refine ⟨hpr,?_⟩
    have hn := hpr.coprime_iff_not_dvd.mp (hc.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hp))
    by_contra! hlow
    interval_cases p <;> first | exact absurd hpr (by decide) | exact hn (by decide)
  have hsingle (a : ℕ) (ha : 2 ≤ a) : 3*(supportPart S a.factorial)^2 ≤ 2*a.factorial := by
    have h := five_prime_weight a ha S hs (by change x.primeFactors.card ≤ 5; omega)
    omega
  have hab := list_weight (fun p hp => (hs p hp).1) hsingle l hlo
  rw [← hm] at hab
  have hM : x*y ≠ 0 := hm ▸ (factorialProduct_pos l).ne'
  have hpart := side_le_part (by omega : x ≠ 0) hM (Nat.dvd_mul_right x y)
  have hlen : l ≠ [] := by
    rintro rfl
    change x*y = 1 at hm
    have hd : x ∣ 1 := hm ▸ Nat.dvd_mul_right _ _
    have := Nat.le_of_dvd (by decide : 0 < 1) hd
    omega
  have hratio : 3*2^l.length ≤ 2*3^l.length := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (List.length_pos_iff.mpr hlen).ne'
    rw [hk,pow_succ,pow_succ]
    have ht := Nat.mul_le_mul_right 6 (Nat.pow_le_pow_left (by decide : 2 ≤ 3) k)
    omega
  have htransfer : 3*x^2 ≤ 2*(x*y) := by
    apply fun h => Nat.le_of_mul_le_mul_left h (pow_pos (by decide : 0 < 2) l.length)
    calc 2^l.length*(3*x^2) = (3*2^l.length)*x^2 := by ring
         _ ≤ (2*3^l.length)*(supportPart S (x*y))^2 := Nat.mul_le_mul hratio (Nat.pow_le_pow_left hpart 2)
         _ = 2*(3^l.length*(supportPart S (x*y))^2) := Nat.mul_assoc _ _ _
         _ ≤ 2*(2^l.length*(x*y)) := Nat.mul_le_mul_left 2 hab
         _ = 2^l.length*(2*(x*y)) := by ring
  have hbad : 2*(x*y) < 3*x^2 := calc
    2*(x*y) = x*(2*y) := by ring
    _ < x*(3*x) := (Nat.mul_lt_mul_left (by omega : 0 < x)).mpr (by omega)
    _ = 3*x^2 := by ring
  omega

/-- Applied directly to either member of the pair in the registered step. -/
theorem six_on_coprime_neighbor {n x : ℕ} (hn : 3 < n) (hside : x = n ∨ x = n-1)
    (hc : x.Coprime 6) (l : List ℕ) (hlo : ∀ a ∈ l, 1 < a)
    (hm : n*(n-1) = (l.map Nat.factorial).prod) : 6 ≤ x.primeFactors.card := by
  rcases hside with rfl | rfl
  · exact six_distinct_primes (by omega) hc (by omega) l hlo hm
  · exact six_distinct_primes (by omega) hc (by omega) l hlo ((Nat.mul_comm (n-1) n).trans hm)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
/-- With six primes the complement is still larger throughout the full
range before 21!. The sharp ratio in this range occurs at 20!. -/
theorem six_prime_weight_before_twenty_one {a : ℕ} (ha : 2 ≤ a) (hmax : a ≤ 20)
    (S : Finset ℕ) (hs : ∀ p ∈ S, p.Prime ∧ 5 ≤ p) (hcard : S.card ≤ 6) :
    1719926784*(supportPart S a.factorial)^2 ≤ 1414538125*a.factorial := by
  have finite : ∀ i : Fin 21, 2 ≤ i.val → certificate 6 1719926784 1414538125 i := by decide
  exact from_certificate (by omega) (finite ⟨a,by omega⟩ ha) S hs hcard

/-- The six-prime bound on indices at most 20 is attained at 20!. -/
theorem attained_six_before_twenty_one :
    supportPart {5,7,11,13,17,19} (Nat.factorial 20) = 1414538125 ∧
    Nat.factorial 20 = 1414538125*1719926784 := by
  have hs : ∀ p ∈ ({5,7,11,13,17,19} : Finset ℕ), p.Prime ∧ 5 ≤ p := by
    intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  rw [small_part_eq (by decide : 20 < 180) _ hs]
  decide

/-- At six primes the support can outweigh its complement already in 21!. -/
theorem six_prime_obstruction :
    Nat.factorial 21 = (5^4*7^3*11*13*17*19) * (2^18*3^9) ∧
    2^18*3^9 < 5^4*7^3*11*13*17*19 := by decide

private def exceptionalIndices : Finset ℕ := {21,22,23,25,26}

private def firstSeven : Finset ℕ := {5,7,11,13,17,19,23}

/-- All six-prime supports for which an individual factorial can contribute
more than 99/100 of its complementary factor. -/
@[expose] def exceptionalSupports : Finset (Finset ℕ) :=
  {{5,7,11,13,17,19},{5,7,11,17,19,23},{5,7,11,13,19,23},{5,7,11,13,17,23}}

private theorem eighth_le_dyadic {p : ℕ} (hp : 11 ≤ p) :
    p^8 ≤ 2^(3*(p-1)) := by
  induction p, hp using Nat.le_induction with
  | base => decide
  | succ p hp ih =>
    have hrat : (p+1)*11 ≤ p*12 := by omega
    have hpow := Nat.pow_le_pow_left hrat 8
    rw [mul_pow,mul_pow] at hpow
    have hratio : 12^8 ≤ 8*11^8 := by decide
    have hstep : (p+1)^8 ≤ p^8*8 := by
      apply Nat.le_of_mul_le_mul_right _ (by decide : 0 < 11^8)
      exact hpow.trans ((Nat.mul_le_mul_left (p^8) hratio).trans_eq (Nat.mul_assoc _ _ _).symm)
    rw [show 3*(p+1-1)=3*(p-1)+3 by omega,pow_add]
    exact hstep.trans (Nat.mul_le_mul_right 8 ih)

theorem seven_support_eighth (a : ℕ) (ha : 0 < a) (S : Finset ℕ)
    (hs : ∀ p ∈ S, p.Prime ∧ 5 ≤ p) (hcard : S.card ≤ 7) :
    (supportPart S a.factorial)^8 ≤ (2^a)^24 := by
  let c (p : ℕ) := 3 + (if p=5 then 2 else 0) + (if p=7 then 1 else 0)
  have hp8 (p : ℕ) (hm : p ∈ S) : p^8 ≤ 2^(c p*(p-1)) := by
    have ⟨hprime,h5⟩ := hs p hm
    by_cases h : 11 ≤ p
    · simpa [c, show p ≠ 5 by omega, show p ≠ 7 by omega] using eighth_le_dyadic h
    · interval_cases p <;> first | decide | exact False.elim (by contradiction)
  have hterm (p : ℕ) (hm : p ∈ S) :
      (p^padicValNat p a.factorial)^8 ≤ (2^a)^(c p) := by
    let : Fact p.Prime := ⟨(hs p hm).1⟩
    rw [← pow_mul, Nat.mul_comm (padicValNat p a.factorial) 8, pow_mul]
    refine (Nat.pow_le_pow_left (hp8 p hm) _).trans ?_
    rw [← pow_mul, ← pow_mul, Nat.mul_assoc (c p), Nat.mul_comm a]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _
      (sub_one_mul_padicValNat_factorial_lt_of_ne_zero p (by omega : a ≠ 0)).le)
  have hsum : ∑ p ∈ S, c p ≤ 24 := by
    have e : ∑ p ∈ S, c p = 3*S.card + (if 5∈S then 2 else 0) + (if 7∈S then 1 else 0) := by
      simp [c, Finset.sum_add_distrib, mul_comm]
    rw [e]
    split <;> split <;> omega
  rw [supportPart, ← Finset.prod_pow]
  refine (Finset.prod_le_prod' hterm).trans ?_
  rw [Finset.prod_pow_eq_pow_sum]
  exact Nat.pow_le_pow_right (by positivity) hsum

theorem large_seven_support (a : ℕ) (ha : 180 ≤ a) (S : Finset ℕ)
    (hs : ∀ p ∈ S, p.Prime ∧ 5 ≤ p) (hcard : S.card ≤ 7) :
    2*(supportPart S a.factorial)^2 ≤ a.factorial := by
  have hp := seven_support_eighth a (by omega) S hs hcard
  have hp' : ((supportPart S a.factorial)^2)^4 ≤ (64^a)^4 := by
    rw [← pow_mul]
    convert hp using 1
    rw [← pow_mul, ← pow_mul, show 64=(2:ℕ)^6 by decide, ← pow_mul]
    congr 1
    omega
  have hp'' : (supportPart S a.factorial)^2 ≤ 64^a := by
    by_contra! h
    exact (Nat.pow_lt_pow_left h (by decide : 4 ≠ 0)).not_ge hp'
  exact (Nat.mul_le_mul_left 2 hp'').trans (large_factorial a ha)

theorem large_six_support (a : ℕ) (ha : 180 ≤ a) (S : Finset ℕ)
    (hs : ∀ p ∈ S, p.Prime ∧ 5 ≤ p) (hcard : S.card ≤ 6) :
    2*(supportPart S a.factorial)^2 ≤ a.factorial :=
  large_seven_support a ha S hs (hcard.trans (by decide))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem outside_exceptional_indices : ∀ a : Fin 180, 2 ≤ a.val →
    a.val ∉ exceptionalIndices → certificate 6 100 99 a := by decide

set_option maxRecDepth 4096 in
private theorem early_support_check : ∀ a : Fin 27, a.val ∈ exceptionalIndices →
    ∀ T ∈ firstSeven.powersetCard 6,
      100*(∏ p ∈ T, shortWeight a p)^2 ≤ 99*a.val.factorial ∨ T ∈ exceptionalSupports := by
  decide

private theorem small_prime_mem_firstSeven : ∀ p : Fin 27, p.val.Prime → 5 ≤ p.val →
    p.val ∈ firstSeven := by decide

/-- Outside four specified supports, every factorial has a strict uniform
advantage on the complementary side. -/
theorem nonexceptional_six_prime_weight (a : ℕ) (ha : 2 ≤ a) (S : Finset ℕ)
    (hs : ∀ p ∈ S, p.Prime ∧ 5 ≤ p) (hcard : S.card ≤ 6) (hn : S ∉ exceptionalSupports) :
    100*(supportPart S a.factorial)^2 ≤ 99*a.factorial := by
  by_cases hlarge : 180 ≤ a
  · have h := large_six_support a hlarge S hs hcard
    omega
  by_cases he : a ∈ exceptionalIndices
  · have e : a ≤ 26 := by
      simp [exceptionalIndices] at he
      omega
    let T := S ∩ firstSeven
    have hT : T ⊆ S := Finset.inter_subset_left
    have hsplit : supportPart T a.factorial = supportPart S a.factorial := by
      apply Finset.prod_subset hT
      intro p hp hn
      have hgt : a < p := by
        by_contra! hle
        exact hn (Finset.mem_inter.mpr ⟨hp, small_prime_mem_firstSeven
          ⟨p,by omega⟩ (hs p hp).1 (hs p hp).2⟩)
      rw [padicValNat.eq_zero_of_not_dvd fun hd => hgt.not_ge ((hs p hp).1.dvd_factorial.mp hd),pow_zero]
    by_cases hsmall : T.card ≤ 5
    · have ht := five_prime_weight a ha T (fun p hp => hs p (hT hp)) hsmall
      rw [hsplit] at ht
      omega
    · have hTc : T.card = 6 := by have := Finset.card_le_card hT; omega
      have hTS : T = S := Finset.eq_of_subset_of_card_le hT (hTc ▸ hcard)
      have h := early_support_check ⟨a,by omega⟩ he T
        (Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right,hTc⟩)
      rw [← small_part_eq (by omega : a<180) T (fun p hp => hs p (hT hp)), hTS] at h
      exact h.resolve_right hn
  · exact from_certificate (by omega) (outside_exceptional_indices ⟨a,by omega⟩ ha he) S hs hcard

/-- If every factorial in the list has a uniform complementary advantage
on the support of x, the product cannot have a neighbor y≤x+1. -/
theorem side_weight_contradiction {x y : ℕ} (hx : 99<x) (hy : y≤x+1)
    (l : List ℕ) (hlo : ∀ a∈l, 2≤a) (hm : x*y=(l.map Nat.factorial).prod)
    (hsingle : ∀ a : ℕ, 2≤a → 100*(supportPart x.primeFactors a.factorial)^2≤99*a.factorial) :
    False := by
  let S := x.primeFactors
  have hab := list_weight (fun _ hp => Nat.prime_of_mem_primeFactors hp) hsingle l hlo
  rw [←hm] at hab
  have hM : x*y ≠ 0 := hm ▸ (factorialProduct_pos l).ne'
  have hpart := side_le_part (by omega : x ≠ 0) hM (Nat.dvd_mul_right x y)
  have hlen : l ≠ [] := by
    rintro rfl
    change x*y = 1 at hm
    have hd : x ∣ 1 := hm ▸ Nat.dvd_mul_right _ _
    have := Nat.le_of_dvd (by decide : 0 < 1) hd
    omega
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (List.length_pos_iff.mpr hlen).ne'
  have hratio : 100*99^l.length ≤ 99*100^l.length := by
    rw [hk,pow_succ,pow_succ]
    have ht := Nat.mul_le_mul_right (100*99) (Nat.pow_le_pow_left (by decide : 99 ≤ 100) k)
    omega
  have htransfer : 100*x^2 ≤ 99*(x*y) := by
    apply fun h => Nat.le_of_mul_le_mul_left h (pow_pos (by decide : 0 < 99) l.length)
    calc 99^l.length*(100*x^2) = (100*99^l.length)*x^2 := by ring
         _ ≤ (99*100^l.length)*(supportPart S (x*y))^2 := Nat.mul_le_mul hratio (Nat.pow_le_pow_left hpart 2)
         _ = 99*(100^l.length*(supportPart S (x*y))^2) := Nat.mul_assoc _ _ _
         _ ≤ 99*(99^l.length*(x*y)) := Nat.mul_le_mul_left 99 hab
         _ = 99^l.length*(99*(x*y)) := by ring
  have hbad : 99*(x*y) < 100*x^2 := calc
    99*(x*y) = x*(99*y) := by ring
    _ < x*(100*x) := (Nat.mul_lt_mul_left (by omega : 0 < x)).mpr (by omega)
    _ = 100*x^2 := by ring
  omega

/-- For a large consecutive factorial product, a side coprime to 6 with
exactly six distinct prime divisors has one of four explicit supports. -/
theorem exceptional_support_of_six {x y : ℕ} (hx : 99 < x) (hc : x.Coprime 6) (hy : y ≤ x+1)
    (l : List ℕ) (hlo : ∀ a ∈ l, 2 ≤ a) (hm : x*y = (l.map Nat.factorial).prod)
    (hcard : x.primeFactors.card = 6) : x.primeFactors ∈ exceptionalSupports := by
  by_contra hn
  let S := x.primeFactors
  have hs (p : ℕ) (hp : p ∈ S) : p.Prime ∧ 5 ≤ p := by
    have hpr := Nat.prime_of_mem_primeFactors hp
    refine ⟨hpr,?_⟩
    have hnot := hpr.coprime_iff_not_dvd.mp (hc.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hp))
    by_contra! hlow
    interval_cases p <;> first | exact absurd hpr (by decide) | exact hnot (by decide)
  have hsingle (a : ℕ) (ha : 2 ≤ a) :
      100*(supportPart S a.factorial)^2 ≤ 99*a.factorial :=
    nonexceptional_six_prime_weight a ha S hs hcard.le hn
  exact side_weight_contradiction hx hy l hlo hm hsingle

end Erdos373FactorialWeight
