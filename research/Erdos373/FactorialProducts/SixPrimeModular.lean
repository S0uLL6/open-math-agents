module

public import SixPrimeGenerators
public import Mathlib.Data.Nat.ModEq

public section

namespace Erdos373SixPrime

open Erdos373FactorialWeight Erdos373PrimePowerNeighbors

private def without (a : ℕ) (l : List ℕ) := l.filter (fun p => p != a)

private theorem split_product (f : ℕ → ℕ) (a : ℕ) (l : List ℕ) :
    (l.map f).prod = f a ^ l.count a * ((without a l).map f).prod := by
  induction l with
  | nil => simp [without]
  | cons p l ih =>
    by_cases h : p = a
    · subst p
      simp only [without,List.filter_cons,List.map_cons,List.prod_cons,List.count_cons]
      simp [ih,without,pow_succ,Nat.mul_comm,Nat.mul_assoc]
    · simp [without,h,ih,Nat.mul_left_comm]

private theorem split_sum (f : ℕ → ℕ) (a : ℕ) (l : List ℕ) :
    total f l = l.count a*f a + total f (without a l) := by
  induction l with
  | nil => simp [without,total]
  | cons p l ih =>
    change f p+total f l = _
    by_cases h : p = a
    · subst p
      simp [without,ih,Nat.succ_mul,Nat.add_assoc,Nat.add_comm]
    · simp [without,h,total] at ih ⊢
      omega

private theorem loss_bounds {a : ℕ} (ha : a ∈ losses) :
    0 < cost a ∧ 2 ≤ a ∧ a < 29 := by
  have hh : ∀ b ∈ losses, 0 < cost b ∧ 2 ≤ b ∧ b < 29 := by decide
  exact hh a ha

private theorem residue_correct {a : ℕ} (ha : a ∈ losses) :
    residue a = part a % modulus := by
  obtain ⟨_,h2,h29⟩ := loss_bounds ha
  rw [part_small (by omega)]
  exact residue_table ⟨a,h29⟩ h2

private theorem sound {candidates : List ℕ} (hc : ∀ p ∈ candidates, p ∈ losses)
    (l : List ℕ) (hin : ∀ p ∈ l, p ∈ candidates) {b r : ℕ} (hcost : total cost l ≤ b)
    (hr : r < modulus) (hs : avoidsSigns candidates b r = true) :
    (r*(l.map part).prod)%modulus ≠ 1 ∧ (r*(l.map part).prod)%modulus+1 ≠ modulus := by
  induction candidates generalizing l b r with
  | nil =>
    have hl : l = [] := by
      cases l with
      | nil => rfl
      | cons x l => exact False.elim (by simpa using hin x List.mem_cons_self)
    subst l
    simpa [avoidsSigns,Nat.mod_eq_of_lt hr] using hs
  | cons a candidates ih =>
    have ha := hc a List.mem_cons_self
    have hpos := (loss_bounds ha).1
    let k := l.count a
    let rest := without a l
    have hspl : total cost l = k*cost a + total cost rest := split_sum cost a l
    have hfuel : k < b/cost a+1 := by
      have hle := (Nat.le_div_iff_mul_le hpos).mpr (by omega : k*cost a ≤ b)
      omega
    have hb : total cost rest ≤ b-k*cost a := by omega
    have hrest (p : ℕ) (hp : p ∈ rest) : p ∈ candidates := by
      have ⟨hmem,hne⟩ := List.mem_filter.mp hp
      exact (List.mem_cons.mp (hin p hmem)).resolve_left (by simpa using hne)
    have htest := (List.all_eq_true.mp hs) k (List.mem_range.mpr hfuel)
    have hh := ih (fun p hp => hc p (List.mem_cons_of_mem _ hp)) rest hrest hb
      (Nat.mod_lt _ (by decide : 0 < modulus)) htest
    have hpow : (residue a)^k ≡ (part a)^k [MOD modulus] := by
      rw [residue_correct ha]
      exact (Nat.mod_modEq _ _).pow k
    have hcong :
        ((r*(residue a)^k)%modulus)*(rest.map part).prod ≡ r*(l.map part).prod [MOD modulus] := by
      have hm := (Nat.mod_modEq (r*(residue a)^k) modulus).trans
        ((Nat.ModEq.refl r).mul hpow)
      convert hm.mul (Nat.ModEq.refl (rest.map part).prod) using 1
      rw [split_product part a l]
      exact (Nat.mul_assoc _ _ _).symm
    change _ % modulus = _ % modulus at hcong
    rwa [hcong] at hh

private def remaining (l : List ℕ) := l.filter (fun a => !(reverses a))

theorem credit_counts (l : List ℕ) :
    total credit l = 4*l.count 21 + 13*l.count 22 + 7*l.count 26 := by
  induction l with
  | nil => simp [total]
  | cons a l ih =>
    change credit a+total credit l = _
    rw [ih]
    by_cases h1 : a = 21 <;> by_cases h2 : a = 22 <;> by_cases h3 : a = 26 <;>
      simp_all [credit] <;> omega

private theorem remaining_cost (l : List ℕ) : total cost (remaining l) = total cost l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases h1 : a = 21 <;> by_cases h2 : a = 22 <;> by_cases h3 : a = 26 <;>
      simp_all [remaining,reverses,total,cost]

private theorem remaining_product (l : List ℕ) :
    (l.map part).prod =
      ((part 21)^l.count 21*(part 22)^l.count 22*(part 26)^l.count 26)*
      ((remaining l).map part).prod := by
  induction l with
  | nil => simp [remaining]
  | cons a l ih =>
    by_cases h1 : a = 21 <;> by_cases h2 : a = 22 <;> by_cases h3 : a = 26 <;>
      simp_all [remaining,reverses,pow_succ,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]

private theorem cost_allowed {a : ℕ} (ha : 2 ≤ a) (hn : reverses a = false) (hcost : cost a ≤ 26) :
    a ∈ losses := by
  by_cases h : a < 29
  · have hh : ∀ i : Fin 29, 2 ≤ i.val → reverses i = false → cost i ≤ 26 → i.val ∈ losses := by decide
    exact hh ⟨a,h⟩ ha hn hcost
  · unfold cost at hcost
    split at hcost <;> omega

private theorem total_mem_le (f : ℕ → ℕ) {l : List ℕ} {a : ℕ} (ha : a ∈ l) :
    f a ≤ total f l := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    change f a ≤ f b+total f l
    rcases List.mem_cons.mp ha with rfl | h
    · omega
    · have := ih h; omega

private theorem prod_identifies_side {x y : ℕ} (hx : 0 < x) (hy : 0 < y)
    (hside : x.primeFactors = support) (hc : x.Coprime y)
    (l : List ℕ) (hm : x*y = (l.map Nat.factorial).prod) :
    (l.map part).prod = x := by
  suffices he : (l.map part).prod = supportPart support (l.map Nat.factorial).prod by
    exact he.trans (hm ▸ split_identifies_side hx.ne' hy.ne' hside hc)
  clear hm
  induction l with
  | nil => simp [supportPart]
  | cons a l ih =>
    change part a*(l.map part).prod = supportPart support (a.factorial*(l.map Nat.factorial).prod)
    rw [ih,supportPart_mul (fun p hp => (support_primes p hp).1)
      (Nat.factorial_ne_zero _) (factorialProduct_pos l).ne']
    rfl

private theorem adjacent_signs {x y : ℕ} (hadj : x+1=y ∨ y+1=x) (hd : modulus ∣ y) :
    x % modulus = 1 ∨ x % modulus+1 = modulus := by
  have hm0 := Nat.mod_eq_zero_of_dvd hd
  rcases hadj with h | h
  · have hrem : x % modulus < modulus := Nat.mod_lt _ (by decide)
    have hz : (x%modulus+1)%modulus = 0 := calc
      _ = (x+1)%modulus := Nat.mod_add_mod _ _ _
      _ = 0 := h ▸ hm0
    by_cases hh : x%modulus+1 < modulus
    · rw [Nat.mod_eq_of_lt hh] at hz
      omega
    · right; omega
  · left
    rw [← h,Nat.add_mod,hm0]
    decide

private theorem reverse_forces_modulus {x y : ℕ} (hside : x.primeFactors = support)
    (l : List ℕ) (hm : x*y=(l.map Nat.factorial).prod)
    (hnot : 0 < l.count 21+l.count 22+l.count 26) : modulus ∣ y := by
  have h21 : ∃ a ∈ l, 21 ≤ a := by
    by_cases h1 : 0 < l.count 21
    · exact ⟨21,List.count_pos_iff.mp h1,by decide⟩
    by_cases h2 : 0 < l.count 22
    · exact ⟨22,List.count_pos_iff.mp h2,by decide⟩
    · exact ⟨26,List.count_pos_iff.mp (by omega),by decide⟩
  obtain ⟨a,ha,hle⟩ := h21
  have hd : modulus ∣ x*y := hm ▸ ((by decide : modulus ∣ Nat.factorial 21).trans
    ((Nat.factorial_dvd_factorial hle).trans (List.dvd_prod (List.mem_map.mpr ⟨a,ha,rfl⟩))))
  have hn (p : ℕ) (hp : p.Prime) (hsmall : p < 5) : ¬p ∣ x := by
    intro hx
    have hM : x*y ≠ 0 := hm ▸ (factorialProduct_pos l).ne'
    have hx' : x ≠ 0 := (Nat.pos_of_mul_pos_right (Nat.pos_of_ne_zero hM)).ne'
    have hmem := (Nat.mem_primeFactors.mpr ⟨hp,hx,hx'⟩)
    rw [hside] at hmem
    have := (support_primes p hmem).2
    omega
  have hcop : modulus.Coprime x := ((Nat.prime_two.coprime_iff_not_dvd.mpr (hn 2 Nat.prime_two (by decide))).pow_left 18).mul_left
    ((Nat.prime_three.coprime_iff_not_dvd.mpr (hn 3 Nat.prime_three (by decide))).pow_left 9)
  exact hcop.dvd_of_dvd_mul_left hd

/-- Any kernel-checked row of the modular certificate excludes that triple of
reversing multiplicities from a consecutive split. -/
theorem excludes_sieved_counts {x y : ℕ} (hx : 5 < x) (hadj : x+1=y ∨ y+1=x)
    (hside : x.primeFactors = support) (hc : x.Coprime y) (l : List ℕ)
    (ha : ∀ a ∈ l, 2 ≤ a) (hm : x*y=(l.map Nat.factorial).prod)
    (hcpos : 0 < l.count 21+l.count 22+l.count 26) (hbudget : total credit l ≤ 26)
    (hcheck : avoidsSigns losses (total credit l)
      (initialResidue (l.count 21) (l.count 22) (l.count 26)) = true) : False := by
  have hcost := cost_le_credit hx (by omega) hside hc l ha hm
  let r := initialResidue (l.count 21) (l.count 22) (l.count 26)
  have hrem (a : ℕ) (hmr : a ∈ remaining l) : a ∈ losses := by
    obtain ⟨hl,hrev⟩ := List.mem_filter.mp hmr
    exact cost_allowed (ha a hl) (by simpa using hrev) ((total_mem_le cost hl).trans (hcost.trans hbudget))
  have hr : r < modulus := Nat.mod_lt _ (by decide)
  have hh := sound (fun p hp => hp) (remaining l) hrem ((remaining_cost l) ▸ hcost) hr hcheck
  have hprod := prod_identifies_side (by omega : 0 < x) (by omega : 0 < y) hside hc l hm
  have he : (r*((remaining l).map part).prod)%modulus = x%modulus := by
    have hprod' := (remaining_product l).symm.trans hprod
    rw [← hprod']
    dsimp [r,initialResidue]
    rw [← part_small (by decide : 21 < 180), ← part_small (by decide : 22 < 180),
      ← part_small (by decide : 26 < 180)]
    exact (Nat.mod_modEq _ _).mul (Nat.ModEq.refl _)
  rw [he] at hh
  exact (adjacent_signs hadj (reverse_forces_modulus hside l hm hcpos)).elim hh.1 hh.2

/-- The signed congruence rejects every list with just one reversing
factorial, even with arbitrary repetitions and ordering of the other terms. -/
theorem two_or_more_reversals {x y : ℕ} (hx : 5 < x) (hadj : x+1=y ∨ y+1=x)
    (hside : x.primeFactors = support) (hc : x.Coprime y) (l : List ℕ)
    (ha : ∀ a ∈ l, 2 ≤ a) (hm : x*y=(l.map Nat.factorial).prod) :
    2 ≤ l.count 21+l.count 22+l.count 26 := by
  have hnon : l ≠ [] := by
    rintro rfl
    change x*y = 1 at hm
    have := Nat.le_of_dvd (by decide : 0 < 1) (hm ▸ Nat.dvd_mul_right x y : x ∣ 1)
    omega
  have hpositive : 0 < l.count 21+l.count 22+l.count 26 := by
    by_contra! hz
    have hb := cost_le_credit hx (by omega) hside hc l ha hm
    rw [credit_counts] at hb
    obtain ⟨a,han⟩ := List.exists_mem_of_ne_nil l hnon
    have hle := total_mem_le cost han
    have hzero : cost a = 0 := by omega
    have hre : a=21 ∨ a=22 ∨ a=26 := by
      unfold cost at hzero
      split at hzero <;> omega
    rcases hre with rfl | rfl | rfl <;> have := List.count_pos_iff.mpr han <;> omega
  by_contra! hsmall
  have hbudget := credit_counts l
  apply excludes_sieved_counts hx hadj hside hc l ha hm hpositive (by omega)
  rw [hbudget]
  exact one_reversal_sieve ⟨l.count 21,by omega⟩ ⟨l.count 22,by omega⟩ ⟨l.count 26,by omega⟩ (by change l.count 21+l.count 22+l.count 26 = 1; omega)

end Erdos373SixPrime
