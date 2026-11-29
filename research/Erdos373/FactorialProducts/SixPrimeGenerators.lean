module

public import FactorialWeight
public import SixPrimeGeneratorsCert

public section

/-! Reversing factorials for the fixed support {5,7,11,13,17,19}. -/

namespace Erdos373SixPrime

open Finset Erdos373FactorialWeight Erdos373PrimePowerNeighbors

/-- The part of a! on the fixed six primes. -/
@[expose] def part (a : ℕ) : ℕ := supportPart support a.factorial

theorem support_primes : ∀ p ∈ support, p.Prime ∧ 5 ≤ p := by
  intro p hp
  simp only [support,Finset.mem_insert,Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem part_small {a : ℕ} (ha : a < 180) : part a = smallPart a :=
  small_part_eq ha support support_primes

private theorem part_large_bound {a : ℕ} (ha : 180 ≤ a) : (part a)^2 ≤ 64^a := by
  let e := fun p => padicValNat p a.factorial
  have val (p : ℕ) (hp : p.Prime) : (p-1)*e p ≤ a := by
    let : Fact p.Prime := ⟨hp⟩
    exact (sub_one_mul_padicValNat_factorial_lt_of_ne_zero p (by omega : a ≠ 0)).le
  have h5 := val 5 (by decide)
  have h7 := val 7 (by decide)
  have h11 := val 11 (by decide)
  have h13 := val 13 (by decide)
  have h17 := val 17 (by decide)
  have h19 := val 19 (by decide)
  norm_num at h5 h7 h11 h13 h17 h19
  have pw (p k : ℕ) (h : p ≤ 2^k) : p^e p ≤ 2^(k*e p) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left h _
  let b := 3*e 5+3*e 7+4*e 11+4*e 13+5*e 17+5*e 19
  have hpart : part a ≤ 2^b := by
    calc part a = 5^e 5*(7^e 7*(11^e 11*(13^e 13*(17^e 17*19^e 19)))) := by
             simp [part,supportPart,support,e]
         _ ≤ 2^(3*e 5)*(2^(3*e 7)*(2^(4*e 11)*(2^(4*e 13)*(2^(5*e 17)*2^(5*e 19))))) :=
             Nat.mul_le_mul (pw 5 3 (by decide)) (Nat.mul_le_mul (pw 7 3 (by decide))
               (Nat.mul_le_mul (pw 11 4 (by decide)) (Nat.mul_le_mul (pw 13 4 (by decide))
                 (Nat.mul_le_mul (pw 17 5 (by decide)) (pw 19 5 (by decide))))))
         _ = 2^b := by simp only [b,pow_add]; ring
  calc (part a)^2 ≤ (2^b)^2 := Nat.pow_le_pow_left hpart _
       _ = 2^(b*2) := (pow_mul _ _ _).symm
       _ ≤ 2^(6*a) := Nat.pow_le_pow_right (by decide) (by dsimp [b]; omega)
       _ = 64^a := pow_mul _ _ _

set_option maxRecDepth 4096 in
private theorem factorial_large {a : ℕ} (ha : 180 ≤ a) :
    6^27*64^a ≤ 5^27*a.factorial := by
  induction a, ha using Nat.le_induction with
  | base => decide
  | succ a ha ih =>
    rw [pow_succ,Nat.factorial_succ]
    calc 6^27*(64^a*64) = (6^27*64^a)*64 := (Nat.mul_assoc _ _ _).symm
         _ ≤ (5^27*a.factorial)*(a+1) := Nat.mul_le_mul ih (by omega)
         _ = 5^27*((a+1)*a.factorial) := by ring

private theorem large_cost {a : ℕ} (ha : 180 ≤ a) : cost a = 27 ∧ credit a = 0 := by
  simp only [cost, credit]
  split <;> try omega
  all_goals split <;> omega

/-- Every factorial incurs a cost or contributes a credit measured in
powers of 6/5. The complement carries all other primes. -/
theorem generator_weight {a : ℕ} (ha : 2 ≤ a) :
    (6^cost a*5^credit a)*(part a)^2 ≤ (5^cost a*6^credit a)*a.factorial := by
  by_cases h : a < 180
  · rw [part_small h]
    exact small_weight_certificate ⟨a,h⟩ ha
  · have hh : 180 ≤ a := by omega
    obtain ⟨hcost,hcredit⟩ := large_cost hh
    simp only [hcost,hcredit,pow_zero,Nat.mul_one]
    exact (Nat.mul_le_mul_left _ (part_large_bound hh)).trans (factorial_large hh)

/-- There are exactly three indices on which the specified six primes outweigh
the complementary part of the factorial. -/
theorem reversing_indices {a : ℕ} (ha : 2 ≤ a) :
    a.factorial < (part a)^2 ↔ a = 21 ∨ a = 22 ∨ a = 26 := by
  by_cases h : a < 180
  · rw [part_small h]
    simpa [reverses,or_assoc] using small_reverse_certificate ⟨a,h⟩ ha
  · have hh : 180 ≤ a := by omega
    obtain ⟨hcost,hcredit⟩ := large_cost hh
    have hw := generator_weight ha
    simp only [hcost,hcredit,pow_zero,Nat.mul_one] at hw
    have hc := Nat.mul_le_mul_right ((part a)^2) (by decide : 5^27 ≤ 6^27)
    have hle := Nat.le_of_mul_le_mul_left (hc.trans hw) (by decide : 0 < 5^27)
    omega

@[expose] def total (f : ℕ → ℕ) (l : List ℕ) : ℕ := (l.map f).sum

theorem list_generator_weight (l : List ℕ) (ha : ∀ a ∈ l, 2 ≤ a) :
    (6^total cost l*5^total credit l)*(supportPart support (l.map Nat.factorial).prod)^2 ≤
      (5^total cost l*6^total credit l)*(l.map Nat.factorial).prod := by
  induction l with
  | nil => simp [total,supportPart]
  | cons a l ih =>
    have hh := generator_weight (ha a List.mem_cons_self)
    have hrest := ih (fun b hb => ha b (List.mem_cons_of_mem _ hb))
    change (6^(cost a+total cost l)*5^(credit a+total credit l))*
      (supportPart support (a.factorial*(l.map Nat.factorial).prod))^2 ≤ _
    rw [supportPart_mul (fun p hp => (support_primes p hp).1)
      (Nat.factorial_ne_zero _) (factorialProduct_pos l).ne',mul_pow,pow_add,pow_add]
    calc _ = ((6^cost a*5^credit a)*(part a)^2)*
          ((6^total cost l*5^total credit l)*(supportPart support (l.map Nat.factorial).prod)^2) := by
            unfold part; ring
         _ ≤ ((5^cost a*6^credit a)*a.factorial)*
           ((5^total cost l*6^total credit l)*(l.map Nat.factorial).prod) := Nat.mul_le_mul hh hrest
         _ = _ := by simp only [total,List.map_cons,List.sum_cons,List.prod_cons,pow_add]; ring

/-- The smooth portion of xy is exactly x when the six primes comprise
its support and the two factors are coprime. -/
theorem split_identifies_side {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hside : x.primeFactors = support) (hc : x.Coprime y) :
    supportPart support (x*y) = x := by
  rw [← hside]
  refine (Finset.prod_congr rfl (g := fun p => p^x.factorization p) (fun p hp => ?_)).trans
    (Nat.prod_primeFactors_pow_factorization hx).symm
  have hpr := Nat.prime_of_mem_primeFactors hp
  let : Fact p.Prime := ⟨hpr⟩
  have hn := hpr.coprime_iff_not_dvd.mp (hc.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hp))
  rw [Nat.factorization_def x hpr, padicValNat.mul hx hy,padicValNat.eq_zero_of_not_dvd hn,Nat.add_zero]

/-- All complementary costs have to be paid by the three reversing indices.
Repeated indices count separately; their credits are respectively 4, 13 and 7. -/
theorem cost_le_credit {x y : ℕ} (hx : 5 < x) (hy : y ≤ x+1)
    (hside : x.primeFactors = support) (hc : x.Coprime y) (l : List ℕ)
    (ha : ∀ a ∈ l, 2 ≤ a) (hm : x*y = (l.map Nat.factorial).prod) :
    total cost l ≤ total credit l := by
  have hM : 0 < x*y := hm ▸ factorialProduct_pos l
  have hb := list_generator_weight l ha
  rw [← hm, split_identifies_side (by omega) (Nat.pos_of_mul_pos_left hM).ne' hside hc] at hb
  by_contra! h
  let k := total cost l - total credit l - 1
  have he : total cost l = total credit l+(k+1) := by dsimp [k]; omega
  have hraw : 6^(k+1)*x ≤ 5^(k+1)*y := by
    rw [he] at hb
    simp only [pow_add] at hb
    apply fun hh => Nat.le_of_mul_le_mul_left hh
      (show 0 < (6^(total credit l)*5^(total credit l))*x from
        Nat.mul_pos (Nat.mul_pos (by positivity) (by positivity)) (by omega))
    calc (6^(total credit l)*5^(total credit l)*x)*(6^(k+1)*x) =
           (6^(total credit l)*6^(k+1)*5^(total credit l))*x^2 := by ring
         _ ≤ (5^(total credit l)*5^(k+1)*6^(total credit l))*(x*y) := by simpa only [pow_add] using hb
         _ = _ := by ring
  rw [pow_succ,pow_succ] at hraw
  have hle : 6*x ≤ 5*y := by
    apply fun hh => Nat.le_of_mul_le_mul_left hh (show 0 < 5^k by positivity)
    calc 5^k*(6*x) ≤ 6^k*(6*x) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) k)
         _ ≤ 5^k*(5*y) := by simpa only [Nat.mul_assoc] using hraw
  omega

end Erdos373SixPrime
