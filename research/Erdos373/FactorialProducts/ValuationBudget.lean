module

public import RoughFactor
public import TwoPowerNeighbors
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Tactic.IntervalCases

public section

/-! Divisibility and restrictions on the prime support of either member of a
consecutive pair whose product is a product of factorials. -/

namespace Erdos373ValuationBudget

open Finset
open Erdos373PrimePowerNeighbors

/-- The index of the stabilizer of an unordered partition into b blocks of size q
is an integer. The binomial recurrence proves its integrality directly. -/
theorem block_factorials_dvd {q : ℕ} (hq : q ≠ 0) (b : ℕ) :
    q.factorial^b * b.factorial ∣ (b*q).factorial := by
  induction b with
  | zero => simp
  | succ b ih =>
    obtain ⟨u, hu⟩ := ih
    refine ⟨u * (b*q+q-1).choose (q-1), ?_⟩
    rw [Nat.succ_mul, ← Nat.add_choose_mul_factorial_mul_factorial, Nat.choose_mul_add hq, hu,
      pow_succ, Nat.factorial_succ b]
    ring

/-- Every q-adic factor in a! can carry one complete copy of q!, including the
contributions of higher powers of q. -/
theorem factorial_pow_primeVal_factorial {q : ℕ} (hq : q.Prime) (a : ℕ) :
    q.factorial ^ padicValNat q a.factorial ∣ a.factorial := by
  let : Fact q.Prime := ⟨hq⟩
  induction a using Nat.strong_induction_on with
  | h a ih =>
    obtain rfl | ha := Nat.eq_zero_or_pos a
    · simp
    have hsmall := ih (a/q) (Nat.div_lt_self ha hq.one_lt)
    have hv := padicValNat_factorial_mul (p := q) (a/q)
    rw [padicValNat_mul_div_factorial] at hv
    rw [hv, pow_add, Nat.mul_comm]
    exact ((Nat.mul_dvd_mul_left (q.factorial^(a/q)) hsmall).trans
      (block_factorials_dvd hq.ne_zero (a/q))).trans
      (Nat.factorial_dvd_factorial (Nat.div_mul_le_self a q))

/-- Simultaneous necessary conditions for every prime of a product of factorials. -/
theorem factorial_pow_primeVal {q : ℕ} (hq : q.Prime) (l : List ℕ) :
    q.factorial ^ padicValNat q (l.map Nat.factorial).prod ∣ (l.map Nat.factorial).prod := by
  let : Fact q.Prime := ⟨hq⟩
  induction l with
  | nil => simp
  | cons a l ih =>
    change q.factorial ^ padicValNat q (a.factorial*(l.map Nat.factorial).prod) ∣ _
    rw [padicValNat.mul (Nat.factorial_ne_zero _) (factorialProduct_pos l).ne', pow_add]
    exact Nat.mul_dvd_mul (factorial_pow_primeVal_factorial hq a) ih

/-- A divisor x of M spends v_r(q!) copies of r for each q in x, for any two
primes. The coefficient v_r(q!) is attained at M=q!. -/
theorem valuation_budget {r q x M : ℕ} (hr : r.Prime) (hq : q.Prime)
    (hd : x ∣ M) (l : List ℕ) (hm : M = (l.map Nat.factorial).prod) :
    padicValNat q x * padicValNat r q.factorial ≤ padicValNat r M := by
  let : Fact r.Prime := ⟨hr⟩
  let : Fact q.Prime := ⟨hq⟩
  have hm0 := hm ▸ (factorialProduct_pos l).ne'
  have hqM := valuation_mono_of_dvd (p := q) hm0 hd
  have hb : q.factorial ^ padicValNat q M ∣ M := hm ▸ factorial_pow_primeVal hq l
  have h := valuation_mono_of_dvd (p := r) hm0 hb
  rw [padicValNat.pow] at h
  exact (Nat.mul_le_mul_right _ hqM).trans h

/-- If q divides x and a divisor of q! is coprime to x, its whole forced power
is allocated to the other side y. -/
theorem complementary_power_dvd {q c x y e : ℕ} (hq : q.Prime) (he : q^e ∣ x)
    (hc : c ∣ q.factorial) (hcop : x.Coprime c) (l : List ℕ)
    (hm : x*y = (l.map Nat.factorial).prod) : c^e ∣ y := by
  let : Fact q.Prime := ⟨hq⟩
  have hM : x*y ≠ 0 := hm ▸ (factorialProduct_pos l).ne'
  have hqM := (padicValNat_dvd_iff_le hM).mp (dvd_mul_of_dvd_left he y)
  have hd : q.factorial ^ padicValNat q (x*y) ∣ x*y := hm ▸ factorial_pow_primeVal hq l
  exact (hcop.pow_right e).symm.dvd_of_dvd_mul_left
    (((pow_dvd_pow_of_dvd hc e).trans (pow_dvd_pow q.factorial hqM)).trans hd)

/-- The prime support of a divisor larger than the r-primary part of M must
contain an individual prime whose d-th power exceeds the r-primary part of q!.
Here d bounds the number of distinct primes, with no bound on exponents. -/
theorem prime_support_budget {r x M d : ℕ} (hr : r.Prime) (hx : x ≠ 0) (hd : x ∣ M)
    (hd0 : d ≠ 0) (hcard : x.primeFactors.card ≤ d) (hsize : r^padicValNat r M < x)
    (l : List ℕ) (hm : M = (l.map Nat.factorial).prod) :
    ∃ q ∈ x.primeFactors, r^padicValNat r q.factorial < q^d := by
  by_contra! h
  have hterm (q : ℕ) (hq : q ∈ x.primeFactors) :
      (q ^ x.factorization q)^d ≤ r^padicValNat r M := by
    have hp := Nat.prime_of_mem_primeFactors hq
    rw [Nat.factorization_def x hp]
    calc (q^padicValNat q x)^d = (q^d)^padicValNat q x := by
            rw [← pow_mul, ← pow_mul, Nat.mul_comm]
         _ ≤ (r^padicValNat r q.factorial)^padicValNat q x := Nat.pow_le_pow_left (h q hq) _
         _ ≤ r^padicValNat r M := by
            rw [← pow_mul, Nat.mul_comm]
            exact Nat.pow_le_pow_right hr.pos (valuation_budget hr hp hd l hm)
  have hfinal : x^d ≤ (r^padicValNat r M)^d := calc
    x^d = ∏ q ∈ x.primeFactors, (q ^ x.factorization q)^d := by
      rw [Finset.prod_pow, ← Nat.prod_primeFactors_pow_factorization hx]
    _ ≤ ∏ _q ∈ x.primeFactors, r^padicValNat r M := Finset.prod_le_prod' hterm
    _ = (r^padicValNat r M)^x.primeFactors.card := by simp
    _ ≤ _ := Nat.pow_le_pow_right (Nat.pow_pos hr.pos) hcard
  exact (Nat.not_le_of_gt (Nat.pow_lt_pow_left hsize hd0)) hfinal

/-- A certificate recording a divisor of a! supported on 2 and 3. -/
private def supportedDivisor (a c : ℕ) : Prop :=
  1 < c ∧ c ∣ a.factorial ∧ ∃ k : ℕ, c ∣ 6^k

private theorem extend_six {a c : ℕ} (h : supportedDivisor a c) :
    supportedDivisor (a+6) (144*c) := by
  obtain ⟨hc, hfac, k, hk⟩ := h
  refine ⟨by omega, ?_, k+4, ?_⟩
  · rw [Nat.mul_comm]
    exact (Nat.mul_dvd_mul hfac (by decide : 144 ∣ Nat.factorial 6)).trans
      (Nat.factorial_mul_factorial_dvd_factorial_add a 6)
  · rw [Nat.mul_comm, pow_add]
    exact Nat.mul_dvd_mul hk (by decide : 144 ∣ 6^4)

/-- Beginning at 7, a {2,3}-supported factorial divisor dominates a^(15/6). -/
private theorem from_seven (a : ℕ) (ha : 7 ≤ a) :
    ∃ c, supportedDivisor a c ∧ a^15 ≤ c^6 := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
    by_cases hsmall : a < 13
    · by_cases h7 : a = 7
      · subst a
        exact ⟨144, ⟨by decide, by decide, 4, by decide⟩, by decide⟩
      · exact ⟨1152, ⟨by decide,
           (by decide : 1152 ∣ Nat.factorial 8).trans (Nat.factorial_dvd_factorial (by omega)),
           7, by decide⟩,
           (Nat.pow_le_pow_left (by omega : a ≤ 12) 15).trans (by decide)⟩
    · let b := a-6
      have hb : 7 ≤ b := by dsimp [b]; omega
      have hab : a = b+6 := by dsimp [b]; omega
      obtain ⟨c,hc,hpow⟩ := ih b (by omega) hb
      refine ⟨144*c, hab ▸ extend_six hc, ?_⟩
      calc a^15 ≤ (2*b)^15 := Nat.pow_le_pow_left (by omega) _
           _ = 2^15*b^15 := mul_pow _ _ _
           _ ≤ 144^6*c^6 := Nat.mul_le_mul (by decide) hpow
           _ = (144*c)^6 := (mul_pow _ _ _).symm

private theorem from_five (a : ℕ) (ha : 5 ≤ a) :
    ∃ c, supportedDivisor a c ∧ 2*a^15 ≤ c^8 := by
  by_cases h : 7 ≤ a
  · obtain ⟨c,hc,hpow⟩ := from_seven a h
    have hc2 : 2 ≤ c^2 := by
      have hl := Nat.pow_le_pow_left (show 2 ≤ c from hc.1) 2
      omega
    exact ⟨c,hc, (Nat.mul_le_mul hc2 hpow).trans_eq (pow_add c 2 6).symm⟩
  · obtain rfl | rfl : a = 5 ∨ a = 6 := by omega
    · exact ⟨24, ⟨by decide, by decide, 3, by decide⟩, by decide⟩
    · exact ⟨144, ⟨by decide, by decide, 4, by decide⟩, by decide⟩

private theorem from_fifty_nine (a : ℕ) (ha : 59 ≤ a) :
    ∃ c, supportedDivisor a c ∧ a^15 ≤ c := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
    by_cases hsmall : a < 65
    · exact ⟨2^54*3^27, ⟨by decide,
          (by decide : 2^54*3^27 ∣ Nat.factorial 59).trans (Nat.factorial_dvd_factorial ha),
          54, by decide⟩,
          (Nat.pow_le_pow_left (by omega : a ≤ 64) 15).trans (by decide)⟩
    · let b := a-6
      have hb : 59 ≤ b := by dsimp [b]; omega
      have hab : a = b+6 := by dsimp [b]; omega
      obtain ⟨c,hc,hpow⟩ := ih b (by omega) hb
      refine ⟨144*c, hab ▸ extend_six hc, ?_⟩
      apply fun ht => Nat.le_of_mul_le_mul_left ht (by decide : 0 < 3^15)
      calc 3^15*a^15 = (3*a)^15 := (mul_pow _ _ _).symm
           _ ≤ (4*b)^15 := Nat.pow_le_pow_left (by omega) _
           _ = 4^15*b^15 := mul_pow _ _ _
           _ ≤ (3^15*144)*c := Nat.mul_le_mul (by decide) hpow
           _ = 3^15*(144*c) := Nat.mul_assoc _ _ _

private theorem term_bound {p c u w k x y : ℕ} (hp : p.Prime) (hd : p^u ∣ x)
    (hc : supportedDivisor p c) (hcost : k*p^15 ≤ c^w) (hcop : x.Coprime 6)
    (l : List ℕ) (hm : x*y = (l.map Nat.factorial).prod) :
    k^u * (p^u)^15 ≤ y^w := by
  obtain ⟨_,hfac,j,hj⟩ := hc
  have hdiv := complementary_power_dvd hp hd hfac
    (Nat.Coprime.of_dvd_right hj (hcop.pow_right j)) l hm
  have hy : 0 < y := by
    have hpos : 0 < x*y := hm ▸ factorialProduct_pos l
    exact (Nat.pos_of_mul_pos_left hpos)
  calc k^u*(p^u)^15 = (k*p^15)^u := by rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm u]
       _ ≤ (c^w)^u := Nat.pow_le_pow_left hcost _
       _ = (c^u)^w := by rw [← pow_mul, ← pow_mul, Nat.mul_comm w]
       _ ≤ y^w := Nat.pow_le_pow_left (Nat.le_of_dvd hy hdiv) _

private theorem fifteen_gap {x y : ℕ} (hx : 22 ≤ x) (hy : y ≤ x+1) :
    y^15 < 2*x^15 := by
  apply (Nat.mul_lt_mul_left (by decide : 0 < 22^15)).mp
  calc 22^15*y^15 = (22*y)^15 := (mul_pow _ _ _).symm
       _ ≤ (23*x)^15 := Nat.pow_le_pow_left (by omega) _
       _ = 23^15*x^15 := mul_pow _ _ _
       _ < (22^15*2)*x^15 := Nat.mul_lt_mul_of_pos_right (by decide) (pow_pos (by omega) _)
       _ = 22^15*(2*x^15) := Nat.mul_assoc _ _ _

private theorem first_two {p q u v x y : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp5 : 5 ≤ p) (hq7 : 7 ≤ q) (hu : u ≠ 0) (hdp : p^u ∣ x) (hdq : q^v ∣ x)
    (hcop : x.Coprime 6) (l : List ℕ) (hm : x*y = (l.map Nat.factorial).prod) :
    2*(p^u*q^v)^15 ≤ y^14 := by
  obtain ⟨c,hc,hpow⟩ := from_five p hp5
  obtain ⟨d,hc',hpow'⟩ := from_seven q hq7
  have hpbound := term_bound hp hdp hc hpow hcop l hm
  have hqbound := term_bound (k := 1) hq hdq hc' (by simpa using hpow') hcop l hm
  have h2 : 2 ≤ 2^u := Nat.le_self_pow hu _
  simp only [one_pow, one_mul] at hqbound
  calc 2*(p^u*q^v)^15 = (2*(p^u)^15)*(q^v)^15 := by rw [mul_pow]; ring
       _ ≤ (2^u*(p^u)^15)*(q^v)^15 :=
         Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h2)
       _ ≤ y^8*y^6 := Nat.mul_le_mul hpbound hqbound
       _ = y^14 := (pow_add _ 8 6).symm

/-- A member coprime to 6 cannot be supported on two primes >=5 and >=7.
No lower bound on n, divisibility by 8192 or ordering of the factorials is used. -/
theorem exclude_two_primes_coprime_six {p q u v x y : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp5 : 5 ≤ p) (hq7 : 7 ≤ q) (hu : u ≠ 0) (hv : v ≠ 0)
    (hx : x = p^u*q^v) (hcop : x.Coprime 6) (hy : y ≤ x+1) (l : List ℕ) :
    x*y ≠ (l.map Nat.factorial).prod := by
  intro hm
  have hpq := Nat.mul_le_mul (hp5.trans (Nat.le_self_pow hu p)) (hq7.trans (Nat.le_self_pow hv q))
  have hgap := fifteen_gap (x := x) (by omega) hy
  have hbound := first_two hp hq hp5 hq7 hu (hx ▸ Nat.dvd_mul_right _ _)
    (hx ▸ Nat.dvd_mul_left _ _) hcop l hm
  rw [← hx] at hbound
  have hypos : 0 < y := Nat.pos_of_mul_pos_left (hm ▸ factorialProduct_pos l)
  exact (Nat.not_le_of_gt hgap) (hbound.trans (Nat.pow_le_pow_right hypos (by decide : 14 ≤ 15)))

/-- For three distinct primes in increasing order on a side coprime to 6,
the largest is at most 53. All three multiplicities are unrestricted. -/
theorem three_prime_neighbor {p q r u v w x y : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hp5 : 5 ≤ p) (hq7 : 7 ≤ q) (hu : u ≠ 0) (hv : v ≠ 0)
    (hx : x = p^u*q^v*r^w) (hcop : x.Coprime 6) (hy : y ≤ x+1) (l : List ℕ)
    (hm : x*y = (l.map Nat.factorial).prod) (hw : w ≠ 0) : r ≤ 53 := by
  by_contra! hlarge
  have hr59 : 59 ≤ r := by
    by_contra! h
    interval_cases r <;> exact absurd hr (by decide)
  obtain ⟨c,hc,hpow⟩ := from_fifty_nine r hr59
  have hpq := Nat.mul_le_mul (hp5.trans (Nat.le_self_pow hu p)) (hq7.trans (Nat.le_self_pow hv q))
  have hr1 : 1 ≤ r^w := hr.one_lt.le.trans (Nat.le_self_pow hw _)
  have hlargeX : 22 ≤ x := by
    have ht := Nat.mul_le_mul hpq hr1
    omega
  have hgap := fifteen_gap hlargeX hy
  have hd : p^u*q^v ∣ x := hx ▸ Nat.dvd_mul_right _ _
  have hfirst := first_two hp hq hp5 hq7 hu ((Nat.dvd_mul_right _ _).trans hd)
    ((Nat.dvd_mul_left _ _).trans hd) hcop l hm
  have hlast := term_bound (w := 1) (k := 1) hr (hx ▸ Nat.dvd_mul_left _ _ : r^w ∣ x)
    hc (by simpa using hpow) hcop l hm
  simp only [one_pow, one_mul, pow_one] at hlast
  have hfinal : 2*x^15 ≤ y^15 := calc
    2*x^15 = (2*(p^u*q^v)^15)*(r^w)^15 := by rw [hx, mul_pow, Nat.mul_assoc]
    _ ≤ y^14*y := Nat.mul_le_mul hfirst hlast
    _ = y^15 := (pow_succ y 14).symm
  exact (Nat.not_le_of_gt hgap) hfinal

private theorem first_prime_minimum {x p : ℕ} (hcop : x.Coprime 6) (hp : p ∈ x.primeFactors) :
    5 ≤ p := by
  have hpr := Nat.prime_of_mem_primeFactors hp
  have hn := hpr.coprime_iff_not_dvd.mp
    (hcop.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hp))
  by_contra! hsmall
  interval_cases p <;> first | exact absurd hpr (by decide) | exact hn (by decide)

private theorem second_prime_minimum {p q : ℕ} (hp5 : 5 ≤ p) (hpq : p < q) (hq : q.Prime) :
    7 ≤ q := by
  by_contra! hsmall
  have he : q = 6 := by omega
  exact (by decide : ¬Nat.Prime 6) (he ▸ hq)

private theorem exponent_ne_zero {x p : ℕ} (hx : x ≠ 0) (hp : p ∈ x.primeFactors) :
    x.factorization p ≠ 0 :=
  ((Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hx (Nat.dvd_of_mem_primeFactors hp)).ne'

/-- A corollary expressed directly with the support of x, so that a
factorization into prime powers need not be supplied. -/
theorem no_two_prime_support_coprime_six {x y : ℕ} (hx : x ≠ 0) (hcop : x.Coprime 6)
    (hy : y ≤ x+1) (l : List ℕ) (hm : x*y = (l.map Nat.factorial).prod) :
    x.primeFactors.card ≠ 2 := by
  intro hcard
  have bad {p q : ℕ} (hpq : p < q) (hs : x.primeFactors = {p,q}) : False := by
    have hp : p ∈ x.primeFactors := hs ▸ (by simp)
    have hq : q ∈ x.primeFactors := hs ▸ (by simp)
    have hp5 := first_prime_minimum hcop hp
    have hq7 := second_prime_minimum hp5 hpq (Nat.prime_of_mem_primeFactors hq)
    have hrep := Nat.prod_primeFactors_pow_factorization hx
    rw [hs, Finset.prod_insert (by simpa using hpq.ne), Finset.prod_singleton] at hrep
    exact exclude_two_primes_coprime_six (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq) hp5 hq7
      (exponent_ne_zero hx hp) (exponent_ne_zero hx hq) hrep hcop hy l hm
  obtain ⟨p,q,hne,hs⟩ := Finset.card_eq_two.mp hcard
  rcases lt_or_gt_of_ne hne with h | h
  · exact bad h hs
  · exact bad h (hs.trans (Finset.pair_comm _ _))

/-- Every element of a three-prime support on a side coprime to 6 lies below 54. -/
theorem three_prime_support_le {x y : ℕ} (hx : x ≠ 0) (hcop : x.Coprime 6)
    (hy : y ≤ x+1) (l : List ℕ) (hm : x*y = (l.map Nat.factorial).prod)
    (hcard : x.primeFactors.card = 3) {r : ℕ} (hr : r ∈ x.primeFactors) : r ≤ 53 := by
  have hpair : (x.primeFactors.erase r).card = 2 := by rw [Finset.card_erase_of_mem hr,hcard]
  obtain ⟨p,q,hne,hs⟩ := Finset.card_eq_two.mp hpair
  have bound {p q : ℕ} (hpq : p < q) (hs : x.primeFactors.erase r = {p,q}) : r ≤ 53 := by
    have hp' : p ∈ x.primeFactors.erase r := by rw [hs]; simp
    have hq' : q ∈ x.primeFactors.erase r := by rw [hs]; simp
    have hp := Finset.mem_of_mem_erase hp'
    have hq := Finset.mem_of_mem_erase hq'
    have hp5 := first_prime_minimum hcop hp
    have hq7 := second_prime_minimum hp5 hpq (Nat.prime_of_mem_primeFactors hq)
    have hrep : x = p^x.factorization p * q^x.factorization q * r^x.factorization r := calc
      x = ∏ j ∈ x.primeFactors, j^x.factorization j := Nat.prod_primeFactors_pow_factorization hx
      _ = _ := by
        rw [← Finset.insert_erase hr, Finset.prod_insert (Finset.notMem_erase r _),hs,
          Finset.prod_insert (by simpa using hpq.ne),Finset.prod_singleton]
        ring
    exact three_prime_neighbor (Nat.prime_of_mem_primeFactors hp) (Nat.prime_of_mem_primeFactors hq)
      (Nat.prime_of_mem_primeFactors hr) hp5 hq7 (exponent_ne_zero hx hp) (exponent_ne_zero hx hq)
      hrep hcop hy l hm (exponent_ne_zero hx hr)
  rcases lt_or_gt_of_ne hne with h | h
  · exact bound h hs
  · exact bound h (hs.trans (Finset.pair_comm _ _))

/-- Under the registered index conditions, an odd side with at most two
distinct primes has to be divisible by 3 as soon as n>16. -/
theorem three_dvd_odd_neighbor {n x : ℕ} (hn : 16 < n) (hside : x = n ∨ x = n-1)
    (hodd : ¬2 ∣ x) (hcard : x.primeFactors.card ≤ 2)
    (l : List ℕ) (hm : n*(n-1) = (l.map Nat.factorial).prod)
    (hsort : l.Pairwise (· ≥ ·)) (hlo : ∀ a ∈ l, 1 < a) (hhi : ∀ a ∈ l, a ≤ n-2) :
    3 ∣ x := by
  by_contra hthree
  have hcop : x.Coprime 6 := by
    rw [show 6 = 2*3 by decide, Nat.coprime_mul_iff_right]
    exact ⟨(Nat.prime_two.coprime_iff_not_dvd.mpr hodd).symm,
      (Nat.prime_three.coprime_iff_not_dvd.mpr hthree).symm⟩
  have hh := Erdos373TwoPowerNeighbors.two_distinct_primes_on_each_side hn l hm hsort hlo hhi
  rcases hside with rfl | rfl
  · exact no_two_prime_support_coprime_six (by omega) hcop (by omega) l hm (by omega)
  · have hm' := (Nat.mul_comm (n-1) n).trans hm
    exact no_two_prime_support_coprime_six (by omega) hcop (by omega) l hm' (by omega)

/-- Common upper multiple for the small-prime part of every factorial product
having two-adic valuation E. -/
def dyadicBound (t E : ℕ) : ℕ :=
  ∏ q ∈ (Finset.range (t+1)).filter Nat.Prime, q^(E / padicValNat 2 q.factorial)

open Erdos373RoughFactor in
/-- In particular this is a common bound for the product of the small-prime
parts of both neighbors, in the notation of the earlier lower bound. -/
theorem joint_small_part_dvd {x y : ℕ} (t : ℕ) (l : List ℕ)
    (hm : x*y = (l.map Nat.factorial).prod) :
    (smallPrimeFactors t x).prod*(smallPrimeFactors t y).prod ∣
      dyadicBound t (padicValNat 2 (x*y)) := by
  let M := x*y
  let s := smallPrimeFactors t M
  let z := s.prod
  have hM : 0 < M := by
    change 0 < x*y
    rw [hm]
    exact factorialProduct_pos l
  have hsplit : (smallPrimeFactors t x).prod*(smallPrimeFactors t y).prod = z := by
    have hperm := (Nat.perm_primeFactorsList_mul (Nat.pos_of_mul_pos_right hM).ne'
      (Nat.pos_of_mul_pos_left hM).ne').filter (fun q => decide (q ≤ t))
    simpa [z,s,M,smallPrimeFactors] using hperm.prod_eq.symm
  rw [hsplit]
  have hprime (p : ℕ) (hp : p ∈ s) : p.Prime :=
    Nat.prime_of_mem_primeFactorsList (List.mem_filter.mp hp).1
  have hz : z ≠ 0 := (List.prod_pos (fun p hp => (hprime p hp).pos)).ne'
  have hperm := Nat.primeFactorsList_unique (n := z) (l := s) rfl hprime
  have hsub : z.primeFactors ⊆ (Finset.range (t+1)).filter Nat.Prime := by
    intro p hp
    have hps : p ∈ s := hperm.mem_iff.mpr (Nat.mem_primeFactors_iff_mem_primeFactorsList.mp hp)
    have ht := of_decide_eq_true (List.mem_filter.mp hps).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hprime p hps⟩
  have hd : z ∣ M := by
    have hsublist : List.Sublist s M.primeFactorsList := List.filter_sublist
    simpa [z, Nat.prod_primeFactorsList hM.ne'] using hsublist.prod_dvd_prod
  have hbud (p : ℕ) (hp : p ∈ z.primeFactors) :
      p^z.factorization p ∣ p^(padicValNat 2 M / padicValNat 2 p.factorial) := by
    have hpr := Nat.prime_of_mem_primeFactors hp
    have htwo : 2^1 ∣ p.factorial := by
      simpa using (Nat.prime_two.dvd_factorial.mpr hpr.two_le)
    have hpos := (padicValNat_dvd_iff_le (Nat.factorial_ne_zero p)).mp htwo
    apply pow_dvd_pow
    rw [Nat.factorization_def z hpr]
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (valuation_budget Nat.prime_two hpr hd l hm)
  exact (Nat.prod_primeFactors_pow_factorization hz) ▸
    ((Finset.prod_dvd_prod_of_dvd _ _ hbud).trans (Finset.prod_dvd_prod_of_subset _ _ _ hsub))

/-- The combined upper multiple contains 2^L itself, so it cannot contradict
the earlier length bound just by multiplying the two side inequalities. -/
theorem length_power_dvd_joint_bound {t : ℕ} (ht : 2 ≤ t) (l : List ℕ)
    (hlo : ∀ a ∈ l, 1 < a) :
    2^l.length ∣ dyadicBound t (padicValNat 2 (l.map Nat.factorial).prod) := by
  have hpow : 2^l.length ∣ (l.map Nat.factorial).prod := by
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.length_cons, pow_succ, Nat.mul_comm]
      exact Nat.mul_dvd_mul (Nat.prime_two.dvd_factorial.mpr (hlo a List.mem_cons_self))
        (ih (fun b hb => hlo b (List.mem_cons_of_mem _ hb)))
  let E := padicValNat 2 (l.map Nat.factorial).prod
  have he := (padicValNat_dvd_iff_le (factorialProduct_pos l).ne').mp hpow
  have hmem : 2 ∈ (Finset.range (t+1)).filter Nat.Prime :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Nat.prime_two⟩
  have hdiv := Finset.dvd_prod_of_mem (fun q : ℕ => q^(E / padicValNat 2 q.factorial)) hmem
  exact (pow_dvd_pow 2 he).trans (by simpa [dyadicBound,E,show padicValNat 2 (Nat.factorial 2) = 1 by simpa only [show Nat.factorial 2 = 2 by decide] using (padicValNat_self (p := 2))] using hdiv)

end Erdos373ValuationBudget
