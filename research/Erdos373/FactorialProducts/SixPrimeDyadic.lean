module

public import SixPrimeSquare

public section

namespace Erdos373SixPrime

open Finset Erdos373FactorialWeight Erdos373PrimePowerNeighbors

set_option maxHeartbeats 3000000
set_option exponentiation.threshold 4096

/-- Keeping eighth powers gives a sufficiently sharp large-index estimate. -/
private theorem part_eighth_bound {a : ℕ} (ha : 0 < a) : (part a)^8 ≤ 2^(18*a) := by
  let e := fun p => padicValNat p a.factorial
  have val (p : ℕ) (hp : p.Prime) : (p-1)*e p ≤ a := by
    let : Fact p.Prime := ⟨hp⟩
    exact (sub_one_mul_padicValNat_factorial_lt_of_ne_zero p ha.ne').le
  have h5 := val 5 (by decide)
  have h7 := val 7 (by decide)
  have h11 := val 11 (by decide)
  have h13 := val 13 (by decide)
  have h17 := val 17 (by decide)
  have h19 := val 19 (by decide)
  norm_num at h5 h7 h11 h13 h17 h19
  have pw (p k : ℕ) (h : p^8 ≤ 2^k) : (p^e p)^8 ≤ 2^(k*e p) := by
    calc (p^e p)^8 = (p^8)^e p := by rw [← pow_mul,← pow_mul,Nat.mul_comm (e p) 8]
         _ ≤ (2^k)^e p := Nat.pow_le_pow_left h _
         _ = 2^(k*e p) := (pow_mul _ _ _).symm
  let b := 19*e 5+23*e 7+28*e 11+30*e 13+33*e 17+34*e 19
  calc (part a)^8 = (5^e 5)^8*((7^e 7)^8*((11^e 11)^8*((13^e 13)^8*((17^e 17)^8*(19^e 19)^8)))) := by
         simp [part,supportPart,support,e,mul_pow]
       _ ≤ 2^(19*e 5)*(2^(23*e 7)*(2^(28*e 11)*(2^(30*e 13)*(2^(33*e 17)*2^(34*e 19))))) :=
         Nat.mul_le_mul (pw 5 19 (by decide)) (Nat.mul_le_mul (pw 7 23 (by decide))
           (Nat.mul_le_mul (pw 11 28 (by decide)) (Nat.mul_le_mul (pw 13 30 (by decide))
             (Nat.mul_le_mul (pw 17 33 (by decide)) (pw 19 34 (by decide))))))
       _ = 2^b := by simp only [b,pow_add]; ring
       _ ≤ 2^(18*a) := Nat.pow_le_pow_right (by decide) (by dsimp [b]; omega)

@[expose] def partialTwo : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, a => a/2+partialTwo k (a/2)

theorem partialTwo_le (k a : ℕ) : partialTwo k a ≤ padicValNat 2 a.factorial := by
  induction k generalizing a with
  | zero => simp [partialTwo]
  | succ k ih =>
    have hv := padicValNat_factorial_mul (p := 2) (a/2)
    rw [padicValNat_mul_div_factorial] at hv
    have := ih (a/2)
    simp only [partialTwo]
    omega

private theorem large_two_valuation {a : ℕ} (ha : 180 ≤ a) :
    30*a+48 ≤ 32*padicValNat 2 a.factorial := by
  have h := partialTwo_le 5 a
  simp only [partialTwo] at h
  omega

set_option maxRecDepth 4096 in
private theorem large_factorial_margin {a : ℕ} (ha : 180 ≤ a) : 4096*64^a ≤ a.factorial := by
  induction a, ha using Nat.le_induction with
  | base => decide
  | succ a ha ih =>
    rw [pow_succ,← Nat.mul_assoc,Nat.factorial_succ,Nat.mul_comm (a+1)]
    exact Nat.mul_le_mul ih (by omega)

@[expose] def squareScale (a : ℕ) := if 60 ≤ a then 2^24 else 1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem small_dyadic_certificate : ∀ a : Fin 180, 2 ≤ a.val →
    squareScale a*(smallPart a)^6 ≤ 2^(8*partialTwo 8 a)*a.val.factorial := by decide

/-- The large-index estimate uses only the eighth-power bound on the
chosen supported factor. -/
theorem large_dyadic_generator {a U : ℕ} (h180 : 180 ≤ a) (hp : U^8 ≤ 2^(18*a)) :
    squareScale a*U^6 ≤ 2^(8*padicValNat 2 a.factorial)*a.factorial := by
  have hv := large_two_valuation h180
  have hscale : squareScale a=2^24 := if_pos (by omega)
  rw [hscale]
  apply (Nat.pow_le_pow_iff_left (by decide : 4 ≠ 0)).mp
  let v := padicValNat 2 a.factorial
  calc (2^24*U^6)^4 = 2^96*(U^8)^3 := by simp only [mul_pow,← pow_mul]
       _ ≤ 2^96*(2^(18*a))^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp _)
       _ = 2^(54*a+96) := by rw [←pow_mul,←pow_add]; congr 1; omega
       _ ≤ 2^(32*v+24*a+48) := Nat.pow_le_pow_right (by decide) (by dsimp [v]; omega)
       _ = (2^(8*v)*(4096*64^a))^4 := by
         have he : 4096*64^a = 2^(12+6*a) := by rw [pow_add,pow_mul]; rfl
         rw [he,←pow_add,←pow_mul]; congr 1; omega
       _ ≤ (2^(8*v)*a.factorial)^4 := Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (large_factorial_margin h180)) _

/-- Each generator can pay for six copies of its supported part with the
factorial itself and eight copies of its dyadic part. At 60 or above it
has an extra factor 2^24. -/
theorem dyadic_generator {a : ℕ} (ha : 2 ≤ a) :
    squareScale a*(part a)^6 ≤ 2^(8*padicValNat 2 a.factorial)*a.factorial := by
  by_cases h : a<180
  · rw [part_small h]
    exact (small_dyadic_certificate ⟨a,h⟩ ha).trans (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (partialTwo_le 8 a))))
  · exact large_dyadic_generator (by omega) (part_eighth_bound (by omega))

theorem weighted_dyadic_list (S : Finset ℕ) (scale : ℕ → ℕ) (d u : ℕ) (hs : ∀ p ∈ S,p.Prime)
    (hgen : ∀ a : ℕ, 2 ≤ a → scale a*(supportPart S a.factorial)^u ≤
      2^(d*padicValNat 2 a.factorial)*a.factorial)
    (l : List ℕ) (ha : ∀ a ∈ l, 2 ≤ a) :
    (l.map scale).prod*(supportPart S (l.map Nat.factorial).prod)^u ≤
      2^(d*padicValNat 2 (l.map Nat.factorial).prod)*(l.map Nat.factorial).prod := by
  induction l with
  | nil => simp [supportPart]
  | cons a l ih =>
    have h := hgen a (ha a List.mem_cons_self)
    have hr := ih (fun b hb => ha b (List.mem_cons_of_mem _ hb))
    change (scale a*(l.map scale).prod)*
      (supportPart S (a.factorial*(l.map Nat.factorial).prod))^u ≤ _
    rw [supportPart_mul hs
      (Nat.factorial_ne_zero _) (factorialProduct_pos l).ne',mul_pow]
    calc _ = (scale a*(supportPart S a.factorial)^u)*((l.map scale).prod*(supportPart S (l.map Nat.factorial).prod)^u) := by ring
         _ ≤ (2^(d*padicValNat 2 a.factorial)*a.factorial)*
           (2^(d*padicValNat 2 (l.map Nat.factorial).prod)*(l.map Nat.factorial).prod) := Nat.mul_le_mul h hr
         _ = _ := by
           simp only [List.map_cons,List.prod_cons,padicValNat.mul (Nat.factorial_ne_zero _) (factorialProduct_pos l).ne',Nat.mul_add,pow_add]
           ring

theorem dyadic_list (S : Finset ℕ) (hs : ∀ p ∈ S,p.Prime)
    (hgen : ∀ a : ℕ, 2 ≤ a → squareScale a*(supportPart S a.factorial)^6 ≤
      2^(8*padicValNat 2 a.factorial)*a.factorial)
    (l : List ℕ) (ha : ∀ a ∈ l, 2 ≤ a) :
    (l.map squareScale).prod*(supportPart S (l.map Nat.factorial).prod)^6 ≤
      2^(8*padicValNat 2 (l.map Nat.factorial).prod)*(l.map Nat.factorial).prod :=
  weighted_dyadic_list S squareScale 8 6 hs hgen l ha

/-- For a square upper neighbor, the dyadic inequality rules out an index of 60
or more whenever all generators satisfy its weighted estimate. -/
theorem index_lt_sixty_of_dyadic_list {x y z a : ℕ} (hx : 5 < x) (hz : x=z^2)
    (hupper : y+1=x) (hxodd : ¬2 ∣ x) (l : List ℕ) (hal : a∈l)
    (hw : (l.map squareScale).prod*x^6 ≤ 2^(8*padicValNat 2 y)*(x*y)) : a<60 := by
  by_contra! h60
  have hzodd : ¬2 ∣ z := fun hd => hxodd (hz ▸ dvd_pow hd (by decide : 2≠0))
  have hzone : 1<z := by by_contra! hh; interval_cases z <;> simp_all
  have ht : 2^padicValNat 2 y ≤ 8*z := by
    have h := dyadicPart_of_primePower_neighbor hzone hzodd (by decide : 2≠0) (Or.inl (hupper.trans hz))
    omega
  have hscale : 2^24 ≤ (l.map squareScale).prod := by
    have hpos : ∀ t : List ℕ, 0<(t.map squareScale).prod := by
      intro t
      induction t with
      | nil => decide
      | cons b t ih => exact Nat.mul_pos (by unfold squareScale; split <;> decide) ih
    have hdiv := List.dvd_prod (List.mem_map.mpr ⟨a,hal,rfl⟩ : squareScale a ∈ l.map squareScale)
    exact Nat.le_of_dvd (hpos l) (by simpa [squareScale,h60] using hdiv)
  have hours : 2^24*x^6 ≤ (2^padicValNat 2 y)^8*(x*y) := calc
    _ ≤ (l.map squareScale).prod*x^6 := Nat.mul_le_mul_right _ hscale
    _ ≤ _ := by rwa [←pow_mul,Nat.mul_comm (padicValNat 2 y) 8]
  have hstep := hours.trans (Nat.mul_le_mul_right (x*y) (Nat.pow_le_pow_left ht 8))
  have hel : (8*z)^8=2^24*x^4 := by rw [hz,mul_pow,←pow_mul]; rfl
  rw [hel] at hstep
  have hxy : x*y<x^2 := by rw [pow_two]; exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  have hlt := Nat.mul_lt_mul_of_pos_left hxy (show 0<2^24*x^4 by positivity)
  have he : (2^24*x^4)*x^2=2^24*x^6 := by ring
  omega

/-- An arbitrarily long consecutive factorization on these six primes has
no factorial of index 60 or greater. -/
theorem index_lt_sixty {x y a : ℕ} (hx : 5 < x) (hadj : x+1=y ∨ y+1=x)
    (hs : x.primeFactors=support) (hc : x.Coprime y) (l : List ℕ)
    (ha : ∀ a ∈ l, 2 ≤ a) (hm : x*y=(l.map Nat.factorial).prod) (hal : a∈l) : a<60 := by
  by_contra! h60
  obtain ⟨⟨z,hz⟩,hupper⟩ := square_of_large_index hadj hs l hm hal (by omega)
  have hp : 0<x*y := hm ▸ factorialProduct_pos l
  have hy := Nat.pos_of_mul_pos_left hp
  have hxodd : ¬2 ∣ x := by
    intro hd
    have hall := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,hd,(by omega : x≠0)⟩
    rw [hs] at hall
    exact (by decide : 2∉support) hall
  have hv : padicValNat 2 (x*y) = padicValNat 2 y := by
    rw [padicValNat.mul (by omega : x≠0) hy.ne',padicValNat.eq_zero_of_not_dvd hxodd,Nat.zero_add]
  have hw := dyadic_list support (fun p hp => (support_primes p hp).1)
    (fun _ ha => dyadic_generator ha) l ha
  rw [←hm,split_identifies_side (by omega) hy.ne' hs hc,hv] at hw
  exact h60.not_gt (index_lt_sixty_of_dyadic_list hx hz hupper hxodd l hal hw)

end Erdos373SixPrime
