module
public import JointLevels
public import Mathlib.Data.Nat.Prime.Basic

public section
open Finset
namespace Erdos542Packing.ParityStrip
open QuotientProfile DistinctLevels JointLevels

@[expose] def reduced (a : ℕ) : ℕ := if a%2=0 then a/2 else a
@[expose] def charge (n a : ℕ) : ℚ := top (n/a)/a + (stripMass (n/(reduced a))/(reduced a))/2
@[expose] def parity (A : Finset ℕ) (r : ℕ) : Finset ℕ := A.filter (fun a => a%2=r)

private theorem reduced_pos {a : ℕ} (ha : 0<a) : 0<reduced a := by
  unfold reduced
  split_ifs <;> omega

private theorem separates (a m : ℕ) : reduced a∣m ↔ a∣2*m := by
  unfold reduced
  by_cases even : a%2=0
  · rw [if_pos even]
    have back : 2*(a/2)=a := by omega
    exact (Nat.mul_dvd_mul_iff_left (by decide : 0<2)).symm.trans (by rw [back])
  · rw [if_neg even]
    have cp : a.Coprime 2 := Nat.coprime_two_right.mpr ⟨a/2,by omega⟩
    exact cp.dvd_mul_left.symm

theorem doubled_row_mass (n a : ℕ) (pos : 0<a) :
    stripMass (n/(reduced a))/(reduced a) =
      ∑ m∈strip n, if a∣2*m then (1:ℚ)/m else 0 := by
  rw [strip_row_mass n (reduced a) (reduced_pos pos)]
  apply sum_congr rfl
  intro m _
  simp only [separates]

/-- The integers 2m for n/3 < m ≤ n/2 can each be occupied by at most one denominator. -/
theorem doubled_strip {n : ℕ} (A : Finset ℕ) (hA : A ⊆ Icc 1 n)
    (sep : ∀ a ∈ A, ∀ b ∈ A, a≠b → n<a.lcm b) :
    (∑ a ∈ A, stripMass (n/(reduced a))/(reduced a)) ≤ stripMass n := by
  calc
    _ = ∑ a ∈ A, ∑ m ∈ strip n, if a∣2*m then (1:ℚ)/m else 0 := by
      apply sum_congr rfl
      intro a ha
      exact doubled_row_mass n a (mem_Icc.mp (hA ha)).1
    _ ≤ _ := by
      rw [sum_comm]
      apply sum_le_sum
      intro m hm
      have bounds := mem_Ioc.mp hm
      have p : 0<2*m := by omega
      have lo : 2*m≤n := by omega
      by_cases used : ∃ a ∈ A, a∣2*m
      · obtain ⟨a,ha,hd⟩ := used
        rw [sum_eq_single_of_mem a ha]
        · simp [hd]
        · intro b hb ne
          apply if_neg
          intro hb'
          exact (not_lt_of_ge ((Nat.le_of_dvd p (Nat.lcm_dvd hb' hd)).trans lo)) (sep b hb a ha ne)
      · have z : (∑ a ∈ A, if a∣2*m then (1:ℚ)/m else 0)=0 :=
          sum_eq_zero (fun a ha => if_neg (fun hd => used ⟨a,ha,hd⟩))
        rw [z]
        positivity

theorem charge_capacity {n : ℕ} (A : Finset ℕ) (hA : A ⊆ Icc 1 n)
    (sep : ∀ a ∈ A, ∀ b ∈ A, a≠b → n<a.lcm b) :
    (∑ a ∈ A, charge n a) ≤ price n := by
  have h := add_le_add (quotient_charge A hA sep)
    (mul_le_mul_of_nonneg_left (doubled_strip A hA sep) (by norm_num : (0:ℚ)≤1/2))
  rw [mul_sum,← sum_add_distrib] at h
  unfold charge
  simpa [price,div_eq_mul_inv,mul_comm] using h

theorem charge_bound {n : ℕ} (hn : 1000000≤n) (A : Finset ℕ) (hA : A ⊆ Icc 1 n)
    (sep : ∀ a ∈ A, ∀ b ∈ A, a≠b → n<a.lcm b) :
    (∑ a ∈ A, charge n a) ≤ 904/1000 :=
  (charge_capacity A hA sep).trans (price_budget hn)

@[expose] def allowance (j : ℕ) : ℚ := if j=4 then 1/6 else if j=6 then 1/60 else if j=10 then 1/50 else 0

theorem even_budget {j t : ℕ} (jp : 0<j) (s : t=2*j ∨ t=2*j+1) :
    1-allowance j ≤ top j + stripMass t := by
  by_cases small : j≤39
  · have table : ∀ j ∈ Icc 1 39, ∀ r ∈ range 2,
        1-allowance j ≤ top j + stripMass (2*j+r) := by decide +kernel
    rcases s with e|e
    · simpa [e] using table j (mem_Icc.mpr ⟨jp,small⟩) 0 (by decide)
    · simpa [e] using table j (mem_Icc.mpr ⟨jp,small⟩) 1 (by decide)
  have jt := (show (17/25:ℚ)≤top 40 by decide +kernel).trans (even_lower (j:=j) (k:=20) (by omega))
  have jrq : (0:ℚ)<j := by exact_mod_cast jp
  have st : t/2=j := by omega
  have strip_low : (8/25:ℚ)≤stripMass t := by
    calc
      (8/25:ℚ) ≤ ((strip t).card:ℚ)*(1/j) := by
        rw [mul_one_div,le_div_iff₀ jrq]
        have ints : 8*j ≤ 25*(strip t).card := by rw [strip,Nat.card_Ioc]; omega
        have rat : (8:ℚ)*j≤25*((strip t).card:ℚ) := by exact_mod_cast ints
        linarith
      _ = ∑ _ ∈ strip t, (1:ℚ)/j := by rw [sum_const,nsmul_eq_mul]
      _ ≤ _ := by
        apply sum_le_sum
        intro a ha
        have e := mem_Ioc.mp ha
        exact div_le_div_of_nonneg_left (by norm_num) (by exact_mod_cast (by omega : 0<a))
          (by exact_mod_cast (by omega : a≤j))
  rw [allowance,if_neg (by omega),if_neg (by omega),if_neg (by omega)]
  linarith

theorem even_excess {n a : ℕ} (ap : 0<a) (an : a≤n) (even : a%2=0) :
    (1:ℚ)/a - charge n a ≤ allowance (n/a)/a := by
  let d := a/2
  have dp : 0<d := by dsimp [d]; omega
  have da : d*2=a := by dsimp [d]; omega
  have jll : (n/d)/2=n/a := by rw [Nat.div_div_eq_div_mul,da]
  have jpos : 0<n/a := (Nat.le_div_iff_mul_le ap).mpr (by simpa using an)
  have h := even_budget jpos (by omega : n/d=2*(n/a) ∨ n/d=2*(n/a)+1)
  have dq : (d:ℚ)*2=a := by exact_mod_cast da
  have aq : (0:ℚ)<a := by exact_mod_cast ap
  have pc : (stripMass (n/d)/d)/2 = stripMass (n/d)/a := by rw [div_div,dq]
  unfold charge reduced
  rw [if_pos even]
  change (1:ℚ)/a-(top (n/a)/a+(stripMass (n/d)/d)/2) ≤ _
  rw [pc,← add_div,← sub_div]
  exact div_le_div_of_nonneg_right (by linarith) aq.le

theorem odd_excess {n a : ℕ} (odd : a%2=1) :
    (1:ℚ)/a-charge n a = (1-price (n/a))/a := by
  rw [charge,reduced,if_neg (by omega : ¬a%2=0),price]
  ring

/-- Successive elements of a fixed-parity quotient class differ by at least two. -/
theorem parity_mass {n j : ℕ} (hn : 1000000≤n) (jp : 0<j) (A : Finset ℕ)
    (hA : A ⊆ Icc 1 n) (large : ∀ a ∈ A, n<a*a) (r : ℕ) :
    (∑ a ∈ row n j (parity A r), (1:ℚ)/a) ≤ 1/(2*(j:ℚ))+1/1000 := by
  let S := row n j (parity A r)
  by_cases ne : S.Nonempty
  swap
  · have z := not_nonempty_iff_eq_empty.mp ne
    change (∑ a ∈ S, (1:ℚ)/a) ≤ _
    rw [z,sum_empty]
    positivity
  let b := S.min' ne
  have bm := S.min'_mem ne
  change b∈S at bm
  obtain ⟨br,bj⟩ := mem_filter.mp bm
  obtain ⟨bA,be⟩ := mem_filter.mp br
  have bp := (mem_Icc.mp (hA bA)).1
  have big : 1000≤b := by
    by_contra! small
    have le : b*b ≤ 999*999 := Nat.mul_le_mul (by omega) (by omega)
    have := large b bA
    omega
  have bounds (a : ℕ) (ha : a∈S) : b≤a ∧ a≤n/j ∧ a%2=r := by
    obtain ⟨ar,aj⟩ := mem_filter.mp ha
    have eq := (mem_filter.mp ar).2
    have div := Nat.div_mul_le_self n a
    rw [aj] at div
    exact ⟨S.min'_le a ha,(Nat.le_div_iff_mul_le jp).mpr (by simpa [Nat.mul_comm] using div),eq⟩
  let f (a : ℕ) := (a-b)/2
  have inj : Set.InjOn f (↑S) := by
    intro a ha c hc eq
    have u := bounds a ha
    have v := bounds c hc
    change (a-b)/2=(c-b)/2 at eq
    omega
  have inc : S.image f ⊆ range ((n/j-b)/2+1) := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    have u := bounds a ha
    apply mem_range.mpr
    dsimp [f]
    omega
  have card := card_le_card inc
  rw [card_image_of_injOn inj,card_range] at card
  have c : (S.card:ℚ)≤(((n/j-b)/2:ℕ):ℚ)+1 := by exact_mod_cast card
  have wid : (j:ℚ)*((n/j-b:ℕ):ℚ) ≤ b := by exact_mod_cast (row_width jp bp bj).le
  have width : (2:ℚ)*(((n/j-b)/2:ℕ):ℚ) ≤ ((n/j-b:ℕ):ℚ) := by
    exact_mod_cast (by omega : 2*((n/j-b)/2)≤n/j-b)
  have bq : (0:ℚ)<b := by exact_mod_cast bp
  have jq : (0:ℚ)<j := by exact_mod_cast jp
  change (∑ a ∈ S, (1:ℚ)/a) ≤ _
  calc
    _ ≤ ∑ _ ∈ S, (1:ℚ)/b := sum_le_sum (fun a ha => div_le_div_of_nonneg_left (by norm_num) bq (by exact_mod_cast (bounds a ha).1))
    _ = (S.card:ℚ)/b := by rw [sum_const,nsmul_eq_mul,mul_one_div]
    _ ≤ ((((n/j-b)/2:ℕ):ℚ)+1)/b := div_le_div_of_nonneg_right c bq.le
    _ ≤ _ := by
      rw [add_div]
      apply add_le_add
      · rw [div_le_div_iff₀ bq (by positivity : (0:ℚ)<2*j)]
        nlinarith [mul_le_mul_of_nonneg_left width jq.le]
      · exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by exact_mod_cast big)

#print axioms doubled_strip
#print axioms even_excess
#print axioms parity_mass

end Erdos542Packing.ParityStrip
