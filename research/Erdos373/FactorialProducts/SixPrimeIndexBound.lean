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

private theorem excess_mem_le_sum {a : ℕ} {l : List ℕ} (ha : a ∈ l) :
    a-28 ≤ total (fun v => v-28) l := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    change _ ≤ b-28+total (fun v => v-28) l
    rcases List.mem_cons.mp ha with rfl | h
    · omega
    · have := ih h; omega

/-- In particular each factorial's index is bounded linearly by the three
exceptional multiplicities, with the most expensive one being 22!. -/
theorem index_le_counts {x y : ℕ} (hx : 1 < x) (hy : y ≤ x+1)
    (hside : x.primeFactors = support) (hc : x.Coprime y) (l : List ℕ)
    (ha : ∀ a ∈ l, 2 ≤ a) (hm : x*y = (l.map Nat.factorial).prod) {a : ℕ} (hal : a ∈ l) :
    a ≤ 28+l.count 21+4*l.count 22+2*l.count 26 := by
  have hs := index_excess_sum hx hy hside hc l ha hm
  have := excess_mem_le_sum hal
  omega

private theorem reverse_count_cons (a : ℕ) (l : List ℕ) :
    (a::l).count 21+(a::l).count 22+(a::l).count 26 =
      (if reverses a then 1 else 0)+(l.count 21+l.count 22+l.count 26) := by
  by_cases h1 : a = 21 <;> by_cases h2 : a = 22 <;> by_cases h3 : a = 26 <;>
    simp_all [reverses] <;> omega

private theorem reversing_power_dvd_product (l : List ℕ) :
    modulus^(l.count 21+l.count 22+l.count 26) ∣ (l.map Nat.factorial).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [reverse_count_cons,pow_add,List.map_cons,List.prod_cons]
    apply Nat.mul_dvd_mul _ ih
    by_cases hr : reverses a = true
    · have h : a=21 ∨ a=22 ∨ a=26 := by simpa [reverses,or_assoc] using hr
      rcases h with rfl | rfl | rfl <;> decide
    · simp [hr]

/-- Every occurrence contributes the complete 2- and 3-part of 21!, all of
which belongs to the complementary neighbor. -/
theorem reversing_power_dvd_neighbor {x y : ℕ} (hside : x.primeFactors = support)
    (l : List ℕ) (hm : x*y=(l.map Nat.factorial).prod) :
    modulus^(l.count 21+l.count 22+l.count 26) ∣ y := by
  have hpos : 0 < x*y := hm ▸ factorialProduct_pos l
  have hn (p : ℕ) (hp : p.Prime) (hsmall : p < 5) : ¬p ∣ x := by
    intro hx
    have hmem := Nat.mem_primeFactors.mpr ⟨hp,hx,(Nat.pos_of_mul_pos_right hpos).ne'⟩
    rw [hside] at hmem
    have := (support_primes p hmem).2
    omega
  have hcop : modulus.Coprime x :=
    ((Nat.prime_two.coprime_iff_not_dvd.mpr (hn 2 Nat.prime_two (by decide))).pow_left 18).mul_left
      ((Nat.prime_three.coprime_iff_not_dvd.mpr (hn 3 Nat.prime_three (by decide))).pow_left 9)
  exact (hcop.pow_left _).dvd_of_dvd_mul_left (hm ▸ reversing_power_dvd_product l)

/-- The modulus grows with the number of reversing occurrences and one
fixed choice of sign works simultaneously at 2 and 3. -/
theorem reversing_power_dvd_sign {x y : ℕ} (hadj : x+1=y ∨ y+1=x)
    (hside : x.primeFactors = support) (l : List ℕ) (hm : x*y=(l.map Nat.factorial).prod) :
    modulus^(l.count 21+l.count 22+l.count 26) ∣ x+1 ∨
      modulus^(l.count 21+l.count 22+l.count 26) ∣ x-1 := by
  have hd := reversing_power_dvd_neighbor hside l hm
  rcases hadj with h | h
  · exact Or.inl (h ▸ hd)
  · right; simpa [← h] using hd

/-- A bound on all excesses in terms of the complementary neighbor alone. -/
theorem excess_power_le_neighbor {x y : ℕ} (hx : 1 < x) (hy : y ≤ x+1)
    (hside : x.primeFactors = support) (hc : x.Coprime y) (l : List ℕ)
    (ha : ∀ a ∈ l, 2 ≤ a) (hm : x*y = (l.map Nat.factorial).prod) :
    modulus^(total (fun a => a-28) l) ≤ y^4 := by
  let r := l.count 21+l.count 22+l.count 26
  have hpos : 0 < x*y := hm ▸ factorialProduct_pos l
  have hd : modulus^r ≤ y := Nat.le_of_dvd (Nat.pos_of_mul_pos_left hpos)
    (reversing_power_dvd_neighbor hside l hm)
  have hi := index_excess_sum hx hy hside hc l ha hm
  calc modulus^(total (fun a => a-28) l) ≤ modulus^(r*4) :=
         Nat.pow_le_pow_right (by decide) (by dsimp [r]; omega)
       _ = (modulus^r)^4 := pow_mul _ _ _
       _ ≤ y^4 := Nat.pow_le_pow_left hd _

/-- In particular `(2^18*3^9)^(a-28) ≤ y^4` for each individual index. -/
theorem index_power_le_neighbor {x y : ℕ} (hx : 1 < x) (hy : y ≤ x+1)
    (hside : x.primeFactors = support) (hc : x.Coprime y) (l : List ℕ)
    (ha : ∀ a ∈ l, 2 ≤ a) (hm : x*y = (l.map Nat.factorial).prod) {a : ℕ} (hal : a ∈ l) :
    modulus^(a-28) ≤ y^4 :=
  (Nat.pow_le_pow_right (by decide : 0 < modulus) (excess_mem_le_sum hal)).trans
    (excess_power_le_neighbor hx hy hside hc l ha hm)

end Erdos373SixPrime
