module

public import SixPrimeGenerators

public section

namespace Erdos373SixPrime

open Finset Erdos373FactorialWeight Erdos373PrimePowerNeighbors

/-- Upper binary logarithmic credits at the three reversing indices. -/
@[expose] def binaryCredit : ℕ → ℕ
  | 21 => 1
  | 22 => 4
  | 26 => 2
  | _ => 0

/-- Using bounds on the *squares* of individual primes avoids rounding up
both copies separately. -/
theorem part_square_le_thirtytwo {a : ℕ} (ha : 0 < a) : (part a)^2 ≤ 32^a := by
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
  have pw (p k : ℕ) (h : p^2 ≤ 2^k) : (p^e p)^2 ≤ 2^(k*e p) := by
    calc (p^e p)^2 = (p^2)^e p := by rw [← pow_mul,← pow_mul,Nat.mul_comm (e p) 2]
         _ ≤ (2^k)^e p := Nat.pow_le_pow_left h _
         _ = 2^(k*e p) := (pow_mul _ _ _).symm
  let b := 5*e 5+6*e 7+7*e 11+8*e 13+9*e 17+9*e 19
  calc (part a)^2 = (5^e 5)^2*((7^e 7)^2*((11^e 11)^2*((13^e 13)^2*((17^e 17)^2*(19^e 19)^2)))) := by
         simp [part,supportPart,support,e,mul_pow]
       _ ≤ 2^(5*e 5)*(2^(6*e 7)*(2^(7*e 11)*(2^(8*e 13)*(2^(9*e 17)*2^(9*e 19))))) :=
         Nat.mul_le_mul (pw 5 5 (by decide)) (Nat.mul_le_mul (pw 7 6 (by decide))
           (Nat.mul_le_mul (pw 11 7 (by decide)) (Nat.mul_le_mul (pw 13 8 (by decide))
             (Nat.mul_le_mul (pw 17 9 (by decide)) (pw 19 9 (by decide))))))
       _ = 2^b := by simp only [b,pow_add]; ring
       _ ≤ 2^(5*a) := Nat.pow_le_pow_right (by decide) (by dsimp [b]; omega)
       _ = 32^a := pow_mul _ _ _

set_option maxRecDepth 4096 in
private theorem sixtyfour_le_factorial {a : ℕ} (ha : 180 ≤ a) : 64^a ≤ a.factorial := by
  induction a, ha using Nat.le_induction with
  | base => decide
  | succ a ha ih =>
    rw [pow_succ,Nat.factorial_succ,Nat.mul_comm (a+1)]
    exact Nat.mul_le_mul ih (by omega)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2500000 in
private theorem small_binary_weight : ∀ a : Fin 180, 2 ≤ a.val →
    2^(a.val-28)*(smallPart a)^2 ≤ 2^binaryCredit a*a.val.factorial := by decide

/-- Each index above 28 pays at least one binary unit per additional index.
This lower bound has no upper cutoff on the index. -/
theorem binary_weight {a : ℕ} (ha : 2 ≤ a) :
    2^(a-28)*(part a)^2 ≤ 2^binaryCredit a*a.factorial := by
  by_cases h : a < 180
  · rw [part_small h]
    exact small_binary_weight ⟨a,h⟩ ha
  · calc 2^(a-28)*(part a)^2 ≤ 2^a*32^a :=
           Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega)) (part_square_le_thirtytwo (by omega))
         _ = 64^a := (Nat.mul_pow 2 32 a).symm
         _ ≤ a.factorial := sixtyfour_le_factorial (by omega)
         _ ≤ 2^binaryCredit a*a.factorial := Nat.le_mul_of_pos_left _ (by positivity)

/-- Reducing the universal offset 28 by one already fails at 35!. -/
theorem binary_offset_witness :
    (2^binaryCredit 35)*Nat.factorial 35 < 2^(35-27)*(part 35)^2 := by
  rw [part_small (by decide : 35 < 180)]
  decide

private theorem binary_list_weight (l : List ℕ) (ha : ∀ a ∈ l, 2 ≤ a) :
    2^(total (fun a => a-28) l)*(supportPart support (l.map Nat.factorial).prod)^2 ≤
      2^(total binaryCredit l)*(l.map Nat.factorial).prod := by
  induction l with
  | nil => simp [total,supportPart]
  | cons a l ih =>
    have h := binary_weight (ha a List.mem_cons_self)
    have hr := ih (fun b hb => ha b (List.mem_cons_of_mem _ hb))
    change 2^(a-28+total (fun b => b-28) l)*
      (supportPart support (a.factorial*(l.map Nat.factorial).prod))^2 ≤ _
    rw [supportPart_mul (fun p hp => (support_primes p hp).1)
      (Nat.factorial_ne_zero _) (factorialProduct_pos l).ne',mul_pow,pow_add]
    calc _ = (2^(a-28)*(part a)^2)*
          (2^(total (fun b => b-28) l)*(supportPart support (l.map Nat.factorial).prod)^2) := by
            unfold part; ring
         _ ≤ (2^binaryCredit a*a.factorial)*(2^(total binaryCredit l)*(l.map Nat.factorial).prod) :=
           Nat.mul_le_mul h hr
         _ = _ := by simp only [total,List.map_cons,List.sum_cons,List.prod_cons,pow_add]; ring

private theorem binary_credit_counts (l : List ℕ) :
    total binaryCredit l = l.count 21 + 4*l.count 22 + 2*l.count 26 := by
  induction l with
  | nil => simp [total]
  | cons a l ih =>
    change binaryCredit a+total binaryCredit l = _
    rw [ih]
    by_cases h1 : a = 21 <;> by_cases h2 : a = 22 <;> by_cases h3 : a = 26 <;>
      simp_all [binaryCredit] <;> omega

/-- Sum of all positive excesses over index 28; this controls every index
and the number of large factorials simultaneously. -/
theorem index_excess_sum {x y : ℕ} (hx : 1 < x) (hy : y ≤ x+1)
    (hside : x.primeFactors = support) (hc : x.Coprime y) (l : List ℕ)
    (ha : ∀ a ∈ l, 2 ≤ a) (hm : x*y = (l.map Nat.factorial).prod) :
    total (fun a => a-28) l ≤ l.count 21+4*l.count 22+2*l.count 26 := by
  rw [← binary_credit_counts]
  have hpos : 0 < x*y := hm ▸ factorialProduct_pos l
  have hw := binary_list_weight l ha
  rw [← hm,split_identifies_side (by omega) (Nat.pos_of_mul_pos_left hpos).ne' hside hc] at hw
  by_contra! bad
  have p : 2^(total binaryCredit l + 1) ≤ 2^(total (fun a => a-28) l) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have h : (2^(total binaryCredit l)*x)*(2*x) ≤ (2^(total binaryCredit l)*x)*y := calc
    _ = 2^(total binaryCredit l + 1)*x^2 := by rw [pow_succ]; ring
    _ ≤ 2^(total (fun a => a-28) l)*x^2 := Nat.mul_le_mul_right _ p
    _ ≤ 2^(total binaryCredit l)*(x*y) := hw
    _ = _ := (Nat.mul_assoc _ _ _).symm
  have hh := Nat.le_of_mul_le_mul_left h (show 0 < 2^(total binaryCredit l)*x by positivity)
  omega

/-- In particular each factorial's index is bounded linearly by the three
exceptional multiplicities, with the most expensive one being 22!. -/
theorem index_le_counts {x y : ℕ} (hx : 1 < x) (hy : y ≤ x+1)
    (hside : x.primeFactors = support) (hc : x.Coprime y) (l : List ℕ)
    (ha : ∀ a ∈ l, 2 ≤ a) (hm : x*y = (l.map Nat.factorial).prod) {a : ℕ} (hal : a ∈ l) :
    a ≤ 28+l.count 21+4*l.count 22+2*l.count 26 := by
  have hs := index_excess_sum hx hy hside hc l ha hm
  have hmemb : ∀ (t : List ℕ), a ∈ t → a-28 ≤ total (fun v => v-28) t := by
    intro t
    induction t with
    | nil => simp
    | cons b t ih =>
      intro h
      change _ ≤ b-28+total (fun v => v-28) t
      rcases List.mem_cons.mp h with rfl | h
      · omega
      · have := ih h; omega
  have := hmemb l hal
  omega

end Erdos373SixPrime
