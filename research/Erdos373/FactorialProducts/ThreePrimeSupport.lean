module

public import ValuationBudget
public import Mathlib.Data.Finset.Sort

public section

/-! Four possible three-prime supports on a neighbor coprime to 6. -/

namespace Erdos373ThreePrimeSupport

open Erdos373PrimePowerNeighbors Erdos373ValuationBudget

/-- A factorial divisor supported on primes that go to the opposite neighbor. -/
private def certificate (base a c : ℕ) : Prop :=
  c ∣ a.factorial ∧ ∃ j : ℕ, c ∣ base^j

private theorem first_cost (a : ℕ) (hlo : 5 ≤ a) (hhi : a ≤ 53) :
    ∃ c, certificate 6 a c ∧ 2*a^58 ≤ c^30 := by
  by_cases h5 : a = 5
  · subst a
    exact ⟨24,⟨by decide,3,by decide⟩,by decide⟩
  by_cases h11 : 11 ≤ a
  · exact ⟨20736,⟨(by decide : 20736 ∣ Nat.factorial 11).trans
      (Nat.factorial_dvd_factorial h11),8,by decide⟩,
      (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hhi 58)).trans (by decide)⟩
  · exact ⟨144,⟨(by decide : 144 ∣ Nat.factorial 6).trans
      (Nat.factorial_dvd_factorial (by omega)),4,by decide⟩,
      (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (by omega : a ≤ 10) 58)).trans (by decide)⟩

private theorem higher_cost (a : ℕ) (hlo : 11 ≤ a) (hhi : a ≤ 53) :
    ∃ c, certificate 6 a c ∧ a^58 ≤ c^14 := by
  by_cases h11 : a = 11
  · subst a
    exact ⟨20736,⟨by decide,8,by decide⟩,by decide⟩
  by_cases h17 : 17 ≤ a
  · exact ⟨2^15*3^6,⟨(by decide : 2^15*3^6 ∣ Nat.factorial 17).trans
      (Nat.factorial_dvd_factorial h17),15,by decide⟩,
      (Nat.pow_le_pow_left hhi 58).trans (by decide)⟩
  · exact ⟨2^10*3^5,⟨(by decide : 2^10*3^5 ∣ Nat.factorial 12).trans
      (Nat.factorial_dvd_factorial (by omega)),10,by decide⟩,
      (Nat.pow_le_pow_left (by omega : a ≤ 16) 58).trans (by decide)⟩

private abbrev otherPrimes : ℕ := 2*3*11*13*17*19

private theorem last_cost (r : ℕ) (hr : r.Prime) (hlo : 23 ≤ r) (hhi : r ≤ 53) :
    ∃ c, certificate otherPrimes r c ∧ r^43 ≤ c^4 := by
  by_cases h29 : 29 ≤ r
  · let c : ℕ := 2^25*3^13*11^2*13^2*17*19
    exact ⟨c,⟨(by decide : c ∣ Nat.factorial 29).trans
      (Nat.factorial_dvd_factorial h29),25,by decide⟩,
      (Nat.pow_le_pow_left hhi 43).trans (by decide)⟩
  · have he : r = 23 := by interval_cases r <;> first | rfl | exact absurd hr (by decide)
    subst r
    exact ⟨2^19*3^9*11^2*13*17*19,⟨by decide,19,by decide⟩,by decide⟩

private theorem allocation {p c base k D w u x y : ℕ} (hp : p.Prime) (hd : p^u ∣ x)
    (hc : certificate base p c) (hcop : x.Coprime base) (hcost : k*p^D ≤ c^w)
    (l : List ℕ) (hm : x*y = (l.map Nat.factorial).prod) : k^u*(p^u)^D ≤ y^w := by
  obtain ⟨hfac,j,hj⟩ := hc
  have hdiv := complementary_power_dvd hp hd hfac (Nat.Coprime.of_dvd_right hj (hcop.pow_right j)) l hm
  have hy : 0 < y := Nat.pos_of_mul_pos_left (hm ▸ factorialProduct_pos l)
  calc k^u*(p^u)^D = (k*p^D)^u := by rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm u]
       _ ≤ (c^w)^u := Nat.pow_le_pow_left hcost _
       _ = (c^u)^w := by rw [← pow_mul, ← pow_mul, Nat.mul_comm w]
       _ ≤ y^w := Nat.pow_le_pow_left (Nat.le_of_dvd hy hdiv) _

private theorem close_power {D x y : ℕ} (hx : 100 ≤ x) (hy : y ≤ x+1)
    (hgap : 101^D < 100^D*2) : y^D < 2*x^D := by
  apply (Nat.mul_lt_mul_left (pow_pos (by decide : 0 < 100) D)).mp
  calc 100^D*y^D = (100*y)^D := (mul_pow _ _ _).symm
       _ ≤ (101*x)^D := Nat.pow_le_pow_left (by omega) _
       _ = 101^D*x^D := mul_pow _ _ _
       _ < (100^D*2)*x^D := Nat.mul_lt_mul_of_pos_right hgap (pow_pos (by omega) _)
       _ = 100^D*(2*x^D) := Nat.mul_assoc _ _ _

private theorem three_weights {a b c u D e f g x y : ℕ} (hu : u ≠ 0) (hx : x = a*b*c)
    (ht : e+f+g = D) (ha : 2^u*a^D ≤ y^e) (hb : b^D ≤ y^f) (hc : c^D ≤ y^g) :
    2*x^D ≤ y^D := by
  have h2 : 2 ≤ 2^u := Nat.le_self_pow hu _
  calc 2*x^D = (2*a^D)*b^D*c^D := by rw [hx,mul_pow,mul_pow]; ring
       _ ≤ (2^u*a^D)*b^D*c^D :=
         Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h2))
       _ ≤ y^e*y^f*y^g := Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc
       _ = y^D := by rw [← pow_add, ← pow_add, ht]

/-- A three-prime neighbor coprime to 6 must have support {5,7,r} where
r is one of 11, 13, 17, 19. The statement makes no sufficiency claim. -/
theorem four_possible_supports {p q r u v w x y : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hp5 : 5 ≤ p) (hpq : p < q) (hqr : q < r)
    (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) (hx : x = p^u*q^v*r^w)
    (hcop : x.Coprime 6) (hy : y ≤ x+1) (l : List ℕ) (hm : x*y = (l.map Nat.factorial).prod) :
    p = 5 ∧ q = 7 ∧ (r = 11 ∨ r = 13 ∨ r = 17 ∨ r = 19) := by
  have hq7 : 7 ≤ q := by
    by_contra! h
    exact (by decide : ¬ Nat.Prime 6) (show Nat.Prime 6 from (show q = 6 by omega) ▸ hq)
  have hr53 := three_prime_neighbor hp hq hr hp5 hq7 hu hv hx hcop hy l hm hw
  have hdp : p^u ∣ x := (Nat.dvd_mul_right _ _).trans (hx ▸ Nat.dvd_mul_right _ _ : p^u*q^v ∣ x)
  have hdq : q^v ∣ x := (Nat.dvd_mul_left _ _).trans (hx ▸ Nat.dvd_mul_right _ _ : p^u*q^v ∣ x)
  have hdr : r^w ∣ x := hx ▸ Nat.dvd_mul_left _ _
  have hX : 100 ≤ x := by
    have h := Nat.mul_le_mul (Nat.mul_le_mul (hp5.trans (Nat.le_self_pow hu p))
      (hq7.trans (Nat.le_self_pow hv q))) ((show 7 ≤ r by omega).trans (Nat.le_self_pow hw r))
    omega
  have hqsmall : q < 11 := by
    by_contra! h11
    obtain ⟨c1,hc1,he1⟩ := first_cost p hp5 (by omega)
    obtain ⟨c2,hc2,he2⟩ := higher_cost q h11 (by omega)
    obtain ⟨c3,hc3,he3⟩ := higher_cost r (by omega) hr53
    have h1 := allocation hp hdp hc1 hcop he1 l hm
    have h2 := allocation (k := 1) hq hdq hc2 hcop (by simpa using he2) l hm
    have h3 := allocation (k := 1) hr hdr hc3 hcop (by simpa using he3) l hm
    simp only [one_pow,one_mul] at h2 h3
    exact (Nat.not_le_of_gt (close_power (D := 58) hX hy (by decide)))
      (three_weights hu hx (by decide) h1 h2 h3)
  have hqeq : q = 7 := by interval_cases q <;> first | rfl | exact absurd hq (by decide)
  have hp6 : p ≤ 6 := by omega
  have hpeq : p = 5 := by interval_cases p <;> first | rfl | exact absurd hp (by decide)
  subst p
  subst q
  refine ⟨rfl,rfl,?_⟩
  have hrsmall : r < 23 := by
    by_contra! h23
    obtain ⟨c,hc,he⟩ := last_cost r hr h23 hr53
    have hro : r.Coprime otherPrimes := by
      apply hr.coprime_iff_not_dvd.mpr
      intro h
      simp only [otherPrimes, hr.dvd_mul] at h
      rcases h with (((((h | h) | h) | h) | h) | h) <;>
        have := Nat.le_of_dvd (by decide) h <;> omega
    have hxother : x.Coprime otherPrimes := by
      rw [hx]
      exact (((by decide : Nat.Coprime 5 otherPrimes).pow_left u).mul_left
        ((by decide : Nat.Coprime 7 otherPrimes).pow_left v)).mul_left (hro.pow_left w)
    have h1 := allocation hp hdp (by exact ⟨by decide,3,by decide⟩ : certificate 6 5 24)
      hcop (by decide : 2*5^43 ≤ 24^22) l hm
    have h2 := allocation hq hdq (by exact ⟨by decide,4,by decide⟩ : certificate 6 7 144)
      hcop (by decide : 1*7^43 ≤ 144^17) l hm
    have h3 := allocation (k := 1) hr hdr hc hxother (by simpa using he) l hm
    simp only [one_pow,one_mul] at h2 h3
    exact (Nat.not_le_of_gt (close_power (D := 43) hX hy (by decide)))
      (three_weights hu hx (by decide) h1 h2 h3)
  interval_cases r <;> tauto

/-- The part contributed by the three indicated primes. -/
def threePart (r m : ℕ) : ℕ :=
  5^padicValNat 5 m * 7^padicValNat 7 m * r^padicValNat r m

private theorem threePart_mul {r a b : ℕ} (hr : r.Prime) (ha : a ≠ 0) (hb : b ≠ 0) :
    threePart r (a*b) = threePart r a * threePart r b := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  let : Fact r.Prime := ⟨hr⟩
  simp only [threePart,padicValNat.mul ha hb,pow_add]
  ring

private theorem factorial_large (a : ℕ) (ha : 50 ≤ a) : 2*16^a ≤ a.factorial := by
  induction a, ha using Nat.le_induction with
  | base => decide
  | succ a ha ih =>
    rw [pow_succ,Nat.factorial_succ]
    calc 2*(16^a*16) = (2*16^a)*16 := (Nat.mul_assoc _ _ _).symm
         _ ≤ a.factorial*(a+1) := Nat.mul_le_mul ih (by omega)
         _ = (a+1)*a.factorial := Nat.mul_comm _ _

private theorem large_balance {r a : ℕ} (hr : r.Prime) (hrlo : 11 ≤ r) (hrhi : r ≤ 19)
    (ha : 50 ≤ a) : 2*(threePart r a.factorial)^2 ≤ a.factorial := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  let : Fact r.Prime := ⟨hr⟩
  let e5 := padicValNat 5 a.factorial
  let e7 := padicValNat 7 a.factorial
  let er := padicValNat r a.factorial
  have h5 : 4*e5 ≤ a := (sub_one_mul_padicValNat_factorial_lt_of_ne_zero 5 (by omega : a ≠ 0)).le
  have h7 : 6*e7 ≤ a := (sub_one_mul_padicValNat_factorial_lt_of_ne_zero 7 (by omega : a ≠ 0)).le
  have hr10 : 10*er ≤ a := (Nat.mul_le_mul_right er (by omega : 10 ≤ r-1)).trans
    (sub_one_mul_padicValNat_factorial_lt_of_ne_zero r (by omega : a ≠ 0)).le
  have hpow : threePart r a.factorial ≤ 2^(3*e5+3*e7+5*er) := by
    change 5^e5*7^e7*r^er ≤ _
    rw [pow_add, pow_add, pow_mul, pow_mul, pow_mul]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _)
      (Nat.pow_le_pow_left (by decide) _)) (Nat.pow_le_pow_left (by omega) _)
  have hs : (threePart r a.factorial)^2 ≤ 16^a := calc
    (threePart r a.factorial)^2 ≤ (2^(3*e5+3*e7+5*er))^2 := Nat.pow_le_pow_left hpow _
    _ = 2^((3*e5+3*e7+5*er)*2) := (pow_mul _ _ _).symm
    _ ≤ 2^(4*a) := Nat.pow_le_pow_right (by decide) (by omega)
    _ = 16^a := pow_mul _ _ _
  exact (Nat.mul_le_mul_left 2 hs).trans (factorial_large a ha)

private theorem short_valuation {a q : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q) (ha : a < 50) :
    padicValNat q a.factorial = a/q + a/q/q := by
  let : Fact q.Prime := ⟨hq⟩
  have hdiv : a/q < 10 := (Nat.div_lt_iff_lt_mul hq.pos).mpr (by omega)
  have hdiv' : a/q/q < 2 := (Nat.div_lt_iff_lt_mul hq.pos).mpr (by omega)
  have hz : padicValNat q (a/q/q).factorial = 0 :=
    padicValNat.eq_zero_of_not_dvd (fun h => (by omega : ¬ q ≤ a/q/q) (hq.dvd_factorial.mp h))
  have h1 := padicValNat_factorial_mul (p := q) (a/q)
  have h2 := padicValNat_factorial_mul (p := q) (a/q/q)
  rw [padicValNat_mul_div_factorial] at h1 h2
  omega

private def shortBalance (r : ℕ) : Prop :=
  ∀ a : Fin 50, 2 ≤ a.val →
    2*(5^(a.val/5+a.val/5/5)*7^(a.val/7+a.val/7/7)*r^(a.val/r+a.val/r/r))^2 ≤ a.val.factorial

private instance (r : ℕ) : Decidable (shortBalance r) := by unfold shortBalance; infer_instance

/-- Even the best allocation to the three indicated primes has square at
most half the factorial. -/
theorem factorial_balance {r a : ℕ} (hr : r.Prime) (hcase : r=11 ∨ r=13 ∨ r=17 ∨ r=19)
    (ha : 2 ≤ a) : 2*(threePart r a.factorial)^2 ≤ a.factorial := by
  by_cases h50 : 50 ≤ a
  · exact large_balance hr (by omega) (by omega) h50
  · have hchecked : shortBalance 11 ∧ shortBalance 13 ∧ shortBalance 17 ∧ shortBalance 19 := by decide
    have hchosen : shortBalance r := by rcases hcase with rfl | rfl | rfl | rfl <;> tauto
    simp only [threePart, short_valuation (by decide : Nat.Prime 5) (by decide) (by omega : a < 50),
      short_valuation (by decide : Nat.Prime 7) (by decide) (by omega : a < 50),
      short_valuation hr (by omega) (by omega : a < 50)]
    exact hchosen ⟨a,by omega⟩ ha

private theorem list_balance {r : ℕ} (hr : r.Prime) (hcase : r=11 ∨ r=13 ∨ r=17 ∨ r=19)
    (l : List ℕ) (hlo : ∀ a ∈ l, 2 ≤ a) :
    2^l.length*(threePart r (l.map Nat.factorial).prod)^2 ≤ (l.map Nat.factorial).prod := by
  induction l with
  | nil => simp [threePart]
  | cons a l ih =>
    have h1 := factorial_balance hr hcase (hlo a List.mem_cons_self)
    have h2 := ih (fun b hb => hlo b (List.mem_cons_of_mem _ hb))
    change 2^(l.length+1)*(threePart r (a.factorial*(l.map Nat.factorial).prod))^2 ≤ _
    rw [threePart_mul hr (Nat.factorial_ne_zero _) (factorialProduct_pos l).ne',pow_succ,mul_pow]
    calc 2^l.length*2*((threePart r a.factorial)^2*(threePart r (l.map Nat.factorial).prod)^2) =
           (2*(threePart r a.factorial)^2)*(2^l.length*(threePart r (l.map Nat.factorial).prod)^2) := by ring
         _ ≤ _ := Nat.mul_le_mul h1 h2

/-- All three-prime supports on an adjacent side coprime to 6 are excluded. -/
theorem exclude_three_primes {p q r u v w x y : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hp5 : 5 ≤ p) (hpq : p < q) (hqr : q < r)
    (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) (hx : x = p^u*q^v*r^w)
    (hcop : x.Coprime 6) (hy : y ≤ x+1) (l : List ℕ) (hlo : ∀ a ∈ l, 2 ≤ a) :
    x*y ≠ (l.map Nat.factorial).prod := by
  intro hm
  obtain ⟨rfl,rfl,hcase⟩ := four_possible_supports hp hq hr hp5 hpq hqr hu hv hw hx hcop hy l hm
  have hM0 : x*y ≠ 0 := hm ▸ (factorialProduct_pos l).ne'
  have hX : 1 < x := by
    have hd : 5^u ∣ x := (Nat.dvd_mul_right _ _).trans (hx ▸ Nat.dvd_mul_right _ _ : 5^u*7^v ∣ x)
    have hpos := Nat.pos_of_mul_pos_right (Nat.pos_of_ne_zero hM0)
    have h5 := (Nat.le_self_pow hu 5).trans (Nat.le_of_dvd hpos hd)
    omega
  have hbig : x ≤ threePart r (x*y) := by
    have hmul : 5^u*7^v ∣ x*y := (hx ▸ Nat.dvd_mul_right _ _ : 5^u*7^v ∣ x).trans (Nat.dvd_mul_right _ _)
    have hrpow : r^w ∣ x*y := (hx ▸ Nat.dvd_mul_left _ _ : r^w ∣ x).trans (Nat.dvd_mul_right _ _)
    have each {a e : ℕ} (ha : a.Prime) (he : a^e ∣ x*y) : a^e ≤ a^padicValNat a (x*y) := by
      let : Fact a.Prime := ⟨ha⟩
      exact Nat.pow_le_pow_right ha.pos ((padicValNat_dvd_iff_le hM0).mp he)
    calc x = 5^u*7^v*r^w := hx
         _ ≤ threePart r (x*y) := Nat.mul_le_mul
           (Nat.mul_le_mul (each hp ((Nat.dvd_mul_right _ _).trans hmul))
             (each hq ((Nat.dvd_mul_left _ _).trans hmul))) (each hr hrpow)
  have hn : l ≠ [] := by
    rintro rfl
    change x*y = 1 at hm
    have hxone : x ∣ 1 := hm ▸ Nat.dvd_mul_right _ _
    exact (by omega : ¬x ≤ 1) (Nat.le_of_dvd (by decide) hxone)
  have hlen : 2 ≤ 2^l.length := Nat.le_self_pow (List.length_pos_iff.mpr hn).ne' _
  have hbal := list_balance hr hcase l hlo
  rw [← hm] at hbal
  have hcontra := (Nat.mul_le_mul hlen (Nat.pow_le_pow_left hbig 2)).trans hbal
  have hstrict : x*y < 2*x^2 := calc
    x*y < x*(2*x) := (Nat.mul_lt_mul_left (by omega : 0 < x)).mpr (by omega)
    _ = 2*x^2 := by ring
  omega

/-- The same exclusion directly in terms of the number of distinct primes. -/
theorem no_three_prime_support {x y : ℕ} (hx : x ≠ 0) (hcop : x.Coprime 6) (hy : y ≤ x+1)
    (l : List ℕ) (hm : x*y = (l.map Nat.factorial).prod) (hlo : ∀ a ∈ l, 2 ≤ a) :
    x.primeFactors.card ≠ 3 := by
  intro hcard
  let e := x.primeFactors.orderEmbOfFin hcard
  let p := e 0
  let q := e 1
  let r := e 2
  have hp := x.primeFactors.orderEmbOfFin_mem hcard 0
  have hq := x.primeFactors.orderEmbOfFin_mem hcard 1
  have hr := x.primeFactors.orderEmbOfFin_mem hcard 2
  change p ∈ x.primeFactors at hp
  change q ∈ x.primeFactors at hq
  change r ∈ x.primeFactors at hr
  have hpq : p < q := e.strictMono (by decide : (0 : Fin 3) < 1)
  have hqr : q < r := e.strictMono (by decide : (1 : Fin 3) < 2)
  have hset : ({p,q,r} : Finset ℕ) = x.primeFactors :=
    Finset.eq_of_subset_of_card_le (by
      intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl | rfl <;> assumption)
      (by simp [hcard,hpq.ne,hqr.ne,(hpq.trans hqr).ne])
  have hrep := Nat.prod_primeFactors_pow_factorization hx
  rw [← hset, Finset.prod_insert (by simp [hpq.ne,(hpq.trans hqr).ne]),
    Finset.prod_insert (by simpa using hqr.ne), Finset.prod_singleton, ← Nat.mul_assoc] at hrep
  have hpositive (a : ℕ) (ha : a ∈ x.primeFactors) : x.factorization a ≠ 0 :=
    ((Nat.prime_of_mem_primeFactors ha).factorization_pos_of_dvd hx (Nat.dvd_of_mem_primeFactors ha)).ne'
  have hpr := Nat.prime_of_mem_primeFactors hp
  have hp5 : 5 ≤ p := by
    have hnd := hpr.coprime_iff_not_dvd.mp (hcop.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hp))
    by_contra! hh
    interval_cases p <;> first | exact absurd hpr (by decide) | exact hnd (by decide)
  exact exclude_three_primes hpr (Nat.prime_of_mem_primeFactors hq) (Nat.prime_of_mem_primeFactors hr)
    hp5 hpq hqr (hpositive p hp) (hpositive q hq) (hpositive r hr) hrep hcop hy l hlo hm

/-- In the registered problem, if 2 and 3 both go to one side, at least four
different primes go to the opposite side. Their multiplicities are arbitrary. -/
theorem four_distinct_primes_of_coprime_six {n x : ℕ} (hn : 16 < n) (hside : x = n ∨ x = n-1)
    (hcop : x.Coprime 6) (l : List ℕ) (hm : n*(n-1) = (l.map Nat.factorial).prod)
    (hsort : l.Pairwise (· ≥ ·)) (hlo : ∀ a ∈ l, 1 < a) (hhi : ∀ a ∈ l, a ≤ n-2) :
    4 ≤ x.primeFactors.card := by
  have h2 := Erdos373TwoPowerNeighbors.two_distinct_primes_on_each_side hn l hm hsort hlo hhi
  rcases hside with rfl | rfl
  · have hex2 := no_two_prime_support_coprime_six (by omega) hcop (by omega) l hm
    have hex3 := no_three_prime_support (by omega) hcop (by omega) l hm hlo
    omega
  · have hswap := (Nat.mul_comm (n-1) n).trans hm
    have hex2 := no_two_prime_support_coprime_six (by omega) hcop (by omega) l hswap
    have hex3 := no_three_prime_support (by omega) hcop (by omega) l hswap hlo
    omega

/-- The factor-of-two inequality used for three primes first encounters
a concrete obstruction at four primes. The two displayed cofactors of 15!
are the portions on {5,7,11,13} and on {2,3}, respectively. -/
theorem four_prime_balance_obstruction :
    Nat.factorial 15 = 875875*1492992 ∧ 875875 = 5^3*7^2*11*13 ∧
      1492992 = 2^11*3^6 ∧ Nat.factorial 15 < 2*875875^2 := by decide

end Erdos373ThreePrimeSupport
