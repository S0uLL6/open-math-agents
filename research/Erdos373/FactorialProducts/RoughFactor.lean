module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Data.Nat.Prime.Factorial
public import Mathlib.Data.Nat.Factors
public import Mathlib.Data.Nat.GCD.BigOperators
public import LargestPrime
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.List
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

public section

/-! How the least prime factor of either neighbor restricts the largest factorial index. -/

namespace Erdos373RoughFactor

private theorem self_power_bound (a : ℕ) : a^a ≤ 3^a * a.factorial := by
  induction a with
  | zero => decide
  | succ a ih =>
    by_cases hzero : a = 0
    · subst a; decide
    have haR : 0 < (a : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hzero
    have hR := (Real.one_add_inv_pow_le_exp (n := a)).trans Real.exp_one_lt_three.le
    have hfrac : 1 + (a : ℝ)⁻¹ = (a+1)/a := by
      field_simp
    rw [hfrac, div_pow] at hR
    have ratio : (a+1)^a ≤ 3*(a^a) := by
      exact_mod_cast (div_le_iff₀ (pow_pos haR a)).mp hR
    calc (a+1)^(a+1) = (a+1)^a*(a+1) := pow_succ _ _
         _ ≤ (3*a^a)*(a+1) := Nat.mul_le_mul_right _ ratio
         _ ≤ (3*(3^a*a.factorial))*(a+1) :=
           Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 ih)
         _ = 3^(a+1)*(a+1).factorial := by rw [pow_succ, Nat.factorial_succ]; ring

private theorem double_power_le {w a : ℕ} (h : w < a) : 2*w^a ≤ a^a := by
  obtain ⟨i, rfl⟩ : ∃ i, a = i+1 := ⟨a-1, by omega⟩
  have hb := pow_add_mul_le_add_pow (a := w) (b := 1) (Nat.zero_le _) (Nat.zero_le _) (i+1)
  have hterm : w^(i+1) ≤ (i+1)*w^i := by
    rw [pow_succ, Nat.mul_comm (w^i) w]
    exact Nat.mul_le_mul_right _ (by omega)
  have hs : 2*w^(i+1) ≤ (w+1)^(i+1) := by
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, Nat.cast_id,
      Nat.mul_one] at hb
    omega
  exact hs.trans (Nat.pow_le_pow_left h _)

private theorem useful_factorial {a b : ℕ} (hab : 3*b^2 < a) :
    2*(b^a)^2 ≤ a.factorial := by
  have hdouble := double_power_le hab
  have hbnd := hdouble.trans (self_power_bound a)
  apply Nat.le_of_mul_le_mul_left (c := 3^a) _ (by positivity)
  calc 3^a * (2*(b^a)^2) = 2*(3*b^2)^a := by
         rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm a 2]
         ring
       _ ≤ 3^a*a.factorial := hbnd

/-- Bisect the factorial k times. The part in the terminal blocks is coprime
to x, and the product of the splitting binomial coefficients is at most (2^k)^a. -/
private theorem split_factorial {x t : ℕ} (hx : x.Coprime t.factorial) (k a : ℕ)
    (hcap : a ≤ 2^k*t) :
    ∃ u v : ℕ, a.factorial = u*v ∧ x.Coprime u ∧ v ≤ (2^k)^a := by
  induction k generalizing a with
  | zero =>
    have hat : a ≤ t := by simpa using hcap
    exact ⟨a.factorial, 1, by simp, Nat.Coprime.coprime_dvd_right
      (Nat.factorial_dvd_factorial hat) hx, by simp⟩
  | succ k ih =>
    let i := a/2
    let j := a-i
    have hij : i+j = a := by dsimp [i,j]; omega
    have h2 : a ≤ (2^k*t)*2 := by simpa [pow_succ, Nat.mul_comm, Nat.mul_assoc,
      Nat.mul_left_comm] using hcap
    have hi : i ≤ 2^k*t := by dsimp [i]; omega
    have hj : j ≤ 2^k*t := by dsimp [i,j]; omega
    obtain ⟨u,v,hu,huco,hv⟩ := ih i hi
    obtain ⟨s,r,hs,hsco,hr⟩ := ih j hj
    refine ⟨u*s, a.choose i*(v*r), ?_, huco.mul_right hsco, ?_⟩
    · have hchoose := Nat.choose_mul_factorial_mul_factorial (by dsimp [i]; omega : i ≤ a)
      change a.choose i*i.factorial*j.factorial = a.factorial at hchoose
      rw [← hchoose, hu, hs]
      ring
    · calc a.choose i*(v*r) ≤ 2^a*((2^k)^i*(2^k)^j) :=
             Nat.mul_le_mul (Nat.choose_le_two_pow a i) (Nat.mul_le_mul hv hr)
           _ = (2^(k+1))^a := by rw [← pow_add, hij, pow_succ, mul_pow]; ring

private theorem dyadic_scale {a t : ℕ} (ht : 0 < t) (hta : t < a) :
    ∃ k : ℕ, a ≤ 2^k*t ∧ 2^k*t < 2*a := by
  have existsK : ∃ k : ℕ, a ≤ 2^k*t :=
    ⟨a, (Nat.lt_two_pow_self (n := a)).le.trans (Nat.le_mul_of_pos_right _ ht)⟩
  let k := Nat.find existsK
  have hk : a ≤ 2^k*t := Nat.find_spec existsK
  refine ⟨k, hk, ?_⟩
  have hkpos : k ≠ 0 := by rintro hz; simp [hz] at hk; omega
  obtain ⟨j, hj⟩ : ∃ j, k = j+1 := ⟨k-1, by omega⟩
  have hlt : j < Nat.find existsK := by change j < k; omega
  have prev := Nat.find_min existsK hlt
  change ¬ a ≤ 2^j*t at prev
  rw [hj, pow_succ]
  calc 2^j*2*t = 2*(2^j*t) := by ring
       _ < 2*a := by omega

private theorem scale_square {a b t : ℕ} (hb : b*t < 2*a)
    (ht : 12*a ≤ t^2) : 3*b^2 < a := by
  have hsq := Nat.pow_lt_pow_left hb (by decide : (2:ℕ) ≠ 0)
  have hmult := Nat.mul_le_mul_left (b^2) ht
  apply Nat.lt_of_mul_lt_mul_left (a := 4*a)
  calc 4*a*(3*b^2) ≤ b^2*t^2 := by nlinarith only [hmult]
       _ < 4*a*a := by nlinarith only [hsq]

private theorem factor_imbalance {x t a : ℕ} (hx : x.Coprime t.factorial)
    (hlo : 1 < a) (hsq : 12*a ≤ t^2) :
    ∃ u v : ℕ, a.factorial = u*v ∧ x.Coprime u ∧ 2*v ≤ u := by
  by_cases hsmall : a ≤ t
  · exact ⟨a.factorial, 1, by simp,
      Nat.Coprime.coprime_dvd_right (Nat.factorial_dvd_factorial hsmall) hx,
      (by change 2 ≤ a.factorial; exact Nat.one_lt_factorial.mpr hlo)⟩
  have ht : 0 < t := by by_contra! ht; simp [show t = 0 by omega] at hsq; omega
  obtain ⟨k, hk, hku⟩ := dyadic_scale ht (by omega : t < a)
  obtain ⟨u, v, huv, hcop, hv⟩ := split_factorial hx k a hk
  have hfac := useful_factorial (scale_square hku hsq)
  have hv2 : 2*v^2 ≤ a.factorial :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hv 2)).trans hfac
  have hvpos : 0 < v := by
    by_contra! hvzero
    have zero : a.factorial = 0 := by simp [huv, show v = 0 by omega]
    exact Nat.factorial_ne_zero a zero
  refine ⟨u, v, huv, hcop, Nat.le_of_mul_le_mul_right ?_ hvpos⟩
  calc 2*v*v = 2*v^2 := by ring
       _ ≤ a.factorial := hv2
       _ = u*v := huv

private theorem product_imbalance {x t : ℕ} (hc : x.Coprime t.factorial) (s : List ℕ)
    (hs : ∀ a ∈ s, 1 < a ∧ 12*a ≤ t^2) :
    ∃ u v : ℕ, (s.map Nat.factorial).prod = u*v ∧ x.Coprime u ∧ 2^s.length*v ≤ u := by
  induction s with
  | nil => exact ⟨1, 1, by simp, by simp, by simp⟩
  | cons a s ih =>
    have hh := hs a List.mem_cons_self
    obtain ⟨u,v,hfac,hco,hvu⟩ := factor_imbalance hc hh.1 hh.2
    obtain ⟨o,z,hrest,hco',hzo⟩ := ih (fun b hb => hs b (List.mem_cons_of_mem _ hb))
    refine ⟨u*o, v*z, ?_, hco.mul_right hco', ?_⟩
    · change a.factorial*(s.map Nat.factorial).prod = _
      rw [hfac,hrest]
      ring
    · calc 2^(s.length+1)*(v*z) = (2*v)*(2^s.length*z) := by rw [pow_succ]; ring
           _ ≤ u*o := Nat.mul_le_mul hvu hzo

/-- If x has no prime factor up to t and its cofactor is smaller than 2x, some
factorial index must exceed t²/12. This holds without any numerical cutoff. -/
theorem rough_factor_forces_large_index {x y t : ℕ} (hx : 1 < x) (hy : y < 2*x)
    (hc : x.Coprime t.factorial) (l : List ℕ) (hlo : ∀ a ∈ l, 1 < a)
    (hprod : x*y = (l.map Nat.factorial).prod) : ∃ a ∈ l, t^2 < 12*a := by
  by_contra! hsmall
  obtain ⟨u,v,huv,hcop,hvu⟩ := product_imbalance hc l (fun a ha => ⟨hlo a ha,hsmall a ha⟩)
  have hmul := hprod.trans huv
  have hd : x ∣ v := hcop.dvd_of_dvd_mul_left (hmul ▸ Nat.dvd_mul_right x y)
  have hpos : 0 < (l.map Nat.factorial).prod := List.prod_pos (by
    intro n hn
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hn
    exact Nat.factorial_pos q)
  have hvpos : 0 < v := by by_contra! h; simp [huv,show v = 0 by omega] at hpos
  have hle := Nat.le_of_dvd hvpos hd
  have hl : l ≠ [] := by
    rintro rfl
    change x*y = 1 at hprod
    have hone : x ∣ 1 := hprod ▸ Nat.dvd_mul_right x y
    have := Nat.le_of_dvd (by decide : 0 < 1) hone
    omega
  have htwo : 2 ≤ (2:ℕ)^l.length :=
    Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show 1 ≤ l.length from List.length_pos_iff.mpr hl)
  have hcost : 2*x ≤ u := (Nat.mul_le_mul htwo hle).trans hvu
  have bad := (Nat.mul_le_mul hcost hle).trans_eq hmul.symm
  have strict : x*y < (2*x)*x := by
    rw [Nat.mul_comm (2*x) x]
    exact (Nat.mul_lt_mul_left (by omega : 0 < x)).mpr hy
  omega

/-- The largest factorial index in a gap-two representation bounds the least prime
factor of each neighbor, separately. -/
theorem least_prime_on_each_side {n K : ℕ} (hn : 2 < n) (l : List ℕ)
    (hprod : n*(n-1) = (l.map Nat.factorial).prod) (hlo : ∀ a ∈ l, 1 < a)
    (hmax : ∀ a ∈ l, a ≤ K) :
    (n.minFac-1)^2 < 12*K ∧ ((n-1).minFac-1)^2 < 12*K := by
  have each {x y : ℕ} (hx : 1 < x) (hy : y < 2*x)
      (hm : x*y = (l.map Nat.factorial).prod) : (x.minFac-1)^2 < 12*K := by
    have hxco := (Nat.coprime_factorial_iff (by omega : x ≠ 1)).mpr
      (show x.minFac-1 < x.minFac by have := Nat.minFac_pos x; omega)
    obtain ⟨a, ha, hbound⟩ := rough_factor_forces_large_index hx hy hxco l hlo hm
    exact hbound.trans_le (Nat.mul_le_mul_left 12 (hmax a ha))
  exact ⟨each (x := n) (y := n-1) (by omega) (by omega) hprod,
    each (x := n-1) (y := n) (by omega) (by omega) (by rw [Nat.mul_comm (n-1) n]; exact hprod)⟩


/-- A least prime factor s forces the larger factorial (floor((s−1)²/12)+1)! to
divide the product, even when the prime-factorial hypotheses were not assumed. -/
theorem forced_factorial {x y : ℕ} (hx : 1 < x) (hy : y < 2*x)
    (l : List ℕ) (hlo : ∀ a ∈ l, 1 < a) (hm : x*y = (l.map Nat.factorial).prod) :
    (((x.minFac-1)^2)/12 + 1).factorial ∣ x*y := by
  have hc := (Nat.coprime_factorial_iff (by omega : x ≠ 1)).mpr
    (show x.minFac-1 < x.minFac by have := Nat.minFac_pos x; omega)
  obtain ⟨a, ha, hbig⟩ := rough_factor_forces_large_index hx hy hc l hlo hm
  have hd : a.factorial ∣ (l.map Nat.factorial).prod :=
    List.dvd_prod (List.mem_map.mpr ⟨a, ha, rfl⟩)
  rw [hm]
  exact (Nat.factorial_dvd_factorial (by omega)).trans hd

/-- If P bounds the prime divisors of the triangular product, both neighbors
have a prime factor s satisfying (s−1)² < 24P. -/
theorem least_prime_relative_to_largest {n P : ℕ} (hn : 2 < n) (hp : P.Prime)
    (hP : ∀ p : ℕ, p.Prime → p ∣ n*(n-1) → p ≤ P) (l : List ℕ)
    (hprod : n*(n-1) = (l.map Nat.factorial).prod) (hlo : ∀ a ∈ l, 1 < a) :
    (n.minFac-1)^2 < 24*P ∧ ((n-1).minFac-1)^2 < 24*P := by
  have ht q hq hd := hP q hq (hprod.symm ▸ hd)
  have hcap (a : ℕ) (ha : a ∈ l) : a ≤ 2*P :=
    (Erdos373LargestPrime.index_below_twice hp l ht ha).le
  have ⟨h1,h2⟩ := least_prime_on_each_side hn l hprod hlo hcap
  constructor <;> omega

/-- A divisor r coprime to t! needs an adequately large cofactor z inside
its own neighbor: its partner y is too close to carry the smooth portions alone. -/
theorem cofactor_of_rough_divisor {x y r z t : ℕ} (hx : 0 < x) (hy : y < 2*x)
    (hsplit : x = z*r) (hr : r.Coprime t.factorial) (l : List ℕ)
    (hprod : x*y = (l.map Nat.factorial).prod)
    (hcap : ∀ a ∈ l, 1 < a ∧ 12*a ≤ t^2) : 2^l.length < 2*z^2 := by
  obtain ⟨u,v,huv,hcop,hsize⟩ := product_imbalance hr l hcap
  have hmul := hprod.trans huv
  have hd : r ∣ v := hcop.dvd_of_dvd_mul_left
    (hmul ▸ dvd_mul_of_dvd_left (hsplit.symm ▸ Nat.dvd_mul_left r z) y)
  have hpos : 0 < (l.map Nat.factorial).prod := List.prod_pos (by
    intro q hq
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hq
    exact Nat.factorial_pos j)
  have hvpos : 0 < v := by by_contra! h; simp [huv,show v = 0 by omega] at hpos
  have hv := Nat.le_of_dvd hvpos hd
  have hleft : (2^l.length)*r ≤ u := (Nat.mul_le_mul_left _ hv).trans hsize
  have hbound := (Nat.mul_le_mul hleft hv).trans_eq hmul.symm
  have hlt := (Nat.mul_lt_mul_left hx).mpr hy
  apply Nat.lt_of_mul_lt_mul_right (a := r^2)
  calc 2^l.length*r^2 ≤ x*y := by nlinarith only [hbound]
       _ < x*(2*x) := hlt
       _ = (2*z^2)*r^2 := by rw [hsplit]; ring

/-- The factors, with multiplicities, from primes up to the cutoff. -/
@[expose] def smallPrimeFactors (t x : ℕ) : List ℕ := x.primeFactorsList.filter (fun q => q ≤ t)

private theorem filter_parts (t : ℕ) (l : List ℕ) :
    l.prod = (l.filter (fun q => q ≤ t)).prod * (l.filter (fun q => t < q)).prod := by
  induction l with
  | nil => simp
  | cons q l ih =>
    by_cases h : q ≤ t
    · simp [h, Nat.not_lt_of_ge h, ih, Nat.mul_assoc]
    · simp [h, Nat.lt_of_not_ge h, ih, Nat.mul_left_comm]

/-- The small-prime part of either neighbor is large compared with the
number of factorials, provided the cutoff satisfies 12K ≤ t². -/
theorem small_prime_part_lower {x y t : ℕ} (hx : 0 < x) (hy : y < 2*x) (l : List ℕ)
    (hprod : x*y = (l.map Nat.factorial).prod) (hcap : ∀ a ∈ l, 1 < a ∧ 12*a ≤ t^2) :
    2^l.length < 2*(smallPrimeFactors t x).prod^2 := by
  let r := (x.primeFactorsList.filter (fun q => t < q)).prod
  have hsplit : x = (smallPrimeFactors t x).prod*r := by
    simpa [r,smallPrimeFactors,Nat.prod_primeFactorsList hx.ne'] using filter_parts t x.primeFactorsList
  have hr : r.Coprime t.factorial := Nat.coprime_list_prod_left_iff.mpr (by
    intro q hq
    obtain ⟨hmem,hgt⟩ := List.mem_filter.mp hq
    exact (Nat.prime_of_mem_primeFactorsList hmem).coprime_factorial_of_lt (of_decide_eq_true hgt))
  exact cofactor_of_rough_divisor hx hy hsplit hr l hprod hcap

theorem small_prime_part_on_each_side {n t K : ℕ} (hn : 2 < n) (ht : 12*K ≤ t^2)
    (l : List ℕ) (hprod : n*(n-1) = (l.map Nat.factorial).prod)
    (hlo : ∀ a ∈ l, 1 < a) (hmax : ∀ a ∈ l, a ≤ K) :
    2^l.length < 2*(smallPrimeFactors t n).prod^2 ∧
    2^l.length < 2*(smallPrimeFactors t (n-1)).prod^2 := by
  have hcap (a : ℕ) (ha : a ∈ l) : 1 < a ∧ 12*a ≤ t^2 :=
    ⟨hlo a ha,(Nat.mul_le_mul_left 12 (hmax a ha)).trans ht⟩
  exact ⟨small_prime_part_lower (x := n) (y := n-1) (by omega) (by omega) l hprod hcap,
    small_prime_part_lower (x := n-1) (y := n) (by omega) (by omega) l
      (by rw [Nat.mul_comm (n-1) n]; exact hprod) hcap⟩


/-- For any cutoff with t² ≥ 24P, the smooth parts control even the multiplicity
of the largest prime P, wholly assigned to one of the neighbors. -/
theorem largest_prime_exponent_vs_small_parts {n P t : ℕ} (hn : 2 < n) (hp : P.Prime)
    (hP : ∀ p : ℕ, p.Prime → p ∣ n*(n-1) → p ≤ P) (ht : 24*P ≤ t^2)
    (l : List ℕ) (hprod : n*(n-1) = (l.map Nat.factorial).prod) (hlo : ∀ a ∈ l, 1 < a) :
    2 ^ padicValNat P (n*(n-1)) < 2*(smallPrimeFactors t n).prod^2 ∧
    2 ^ padicValNat P (n*(n-1)) < 2*(smallPrimeFactors t (n-1)).prod^2 := by
  have hL q hq hd := hP q hq (hprod.symm ▸ hd)
  have hcap (a : ℕ) (ha : a ∈ l) : a ≤ 2*P :=
    (Erdos373LargestPrime.index_below_twice hp l hL ha).le
  have hexp : padicValNat P (n*(n-1)) ≤ l.length := by
    rw [hprod, Erdos373LargestPrime.primeVal_eq_number_of_high_indices hp l hL]
    exact List.countP_le_length
  have hpw := Nat.pow_le_pow_right (by decide : 0 < 2) hexp
  have ⟨hu,hv⟩ := small_prime_part_on_each_side hn (by omega : 12*(2*P) ≤ t^2) l hprod hlo hcap
  exact ⟨hpw.trans_lt hu, hpw.trans_lt hv⟩

/-- If all prime factors up to the cutoff on one side contribute a product at
most three, the factorization contains at most four factorials. -/
theorem four_terms_of_small_part {x y t : ℕ} (hx : 0 < x) (hy : y < 2*x) (l : List ℕ)
    (hprod : x*y = (l.map Nat.factorial).prod) (hcap : ∀ a ∈ l, 1 < a ∧ 12*a ≤ t^2)
    (hs : (smallPrimeFactors t x).prod ≤ 3) : l.length ≤ 4 := by
  have hstrict := small_prime_part_lower hx hy l hprod hcap
  have hu := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hs 2)
  by_contra! hf
  have hl := Nat.pow_le_pow_right (by decide : 0 < 2) (show 5 ≤ l.length by omega)
  omega

end Erdos373RoughFactor
