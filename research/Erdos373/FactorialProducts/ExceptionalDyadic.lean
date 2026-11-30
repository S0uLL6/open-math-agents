module

public import SupportSquare
public import SixPrimeDyadic
public import SixPrimeSecondSupport

public section

namespace Erdos373ExceptionalDyadic
set_option exponentiation.threshold 4096

open Finset Erdos373PrimePowerNeighbors Erdos373FactorialWeight
open Erdos373SixPrime (squareScale partialTwo partialTwo_le large_dyadic_generator
  dyadic_list index_lt_sixty_of_dyadic_list)

/-- Three of the four exceptional supports satisfy the same dyadic
estimate at every index. The remaining support fails it at 26!. -/
@[expose] def certifiedSupports : Finset (Finset ℕ) :=
  {{5,7,11,13,17,19},{5,7,11,17,19,23},{5,7,11,13,17,23}}

private def rise (p : ℕ) : ℕ :=
  if p=5 then 19 else if p=7 then 23 else if p=11 then 28 else
  if p=13 then 30 else if p=17 then 33 else if p=19 then 34 else 37

private def coefficient (p : ℕ) := rise p*(7920/(p-1))

private theorem support_properties :
    ∀ S ∈ exceptionalSupports, (∑ p ∈ S, coefficient p) ≤ 18*7920 ∧
      ∀ p ∈ S, p.Prime ∧ 5 ≤ p ∧ p^8 ≤ 2^(rise p) ∧ (7920/(p-1))*(p-1)=7920 := by
  decide

theorem support_power_bound {S : Finset ℕ} (k m : ℕ) (r : ℕ → ℕ)
    (hsum : (∑ p ∈ S, r p*(7920/(p-1))) ≤ m*7920)
    (props : ∀ p ∈ S, p.Prime ∧ 5 ≤ p ∧ p^k ≤ 2^(r p) ∧ (7920/(p-1))*(p-1)=7920)
    {a : ℕ} (ha : 0<a) : (supportPart S a.factorial)^k ≤ 2^(m*a) := by
  let v (p : ℕ) := padicValNat p a.factorial
  have hw (p : ℕ) (hp : p ∈ S) : (p^v p)^k ≤ 2^(r p*v p) := by
    calc _ = (p^k)^v p := by rw [←pow_mul,←pow_mul,Nat.mul_comm (v p) k]
         _ ≤ (2^(r p))^v p := Nat.pow_le_pow_left (props p hp).2.2.1 _
         _ = _ := (pow_mul _ _ _).symm
  have hterm (p : ℕ) (hp : p ∈ S) : 7920 * (r p * v p) ≤ (r p*(7920/(p-1)))*a := by
    let : Fact p.Prime := ⟨(props p hp).1⟩
    have hv : (p-1)*v p ≤ a := (sub_one_mul_padicValNat_factorial_lt_of_ne_zero p ha.ne').le
    have he := (props p hp).2.2.2
    calc _ = (r p*(7920/(p-1)))*((p-1)*v p) := by
           rw [Nat.mul_assoc, ← Nat.mul_assoc (7920/(p-1)) (p-1) (v p),he]
           ring
         _ ≤ _ := Nat.mul_le_mul_left _ hv
  have hbudget : (∑ p ∈ S, r p*v p) ≤ m*a := by
    have h := Finset.sum_le_sum hterm
    rw [← Finset.mul_sum, ← Finset.sum_mul] at h
    have hle := h.trans (Nat.mul_le_mul_right a hsum)
    rw [Nat.mul_comm m 7920,Nat.mul_assoc] at hle
    exact Nat.le_of_mul_le_mul_left hle (by decide : 0<7920)
  change (∏ p ∈ S,p^v p)^k ≤ 2^(m*a)
  rw [← Finset.prod_pow]
  refine (Finset.prod_le_prod' hw).trans ?_
  rw [Finset.prod_pow_eq_pow_sum]
  exact Nat.pow_le_pow_right (by decide) hbudget

theorem eighth_bound {S : Finset ℕ} (hs : S ∈ exceptionalSupports) {a : ℕ} (ha : 0<a) :
    (supportPart S a.factorial)^8 ≤ 2^(18*a) := by
  obtain ⟨hsum,props⟩ := support_properties S hs
  exact support_power_bound 8 18 rise hsum props ha

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem small_dyadic_certificate : ∀ S ∈ certifiedSupports,
    ∀ a : Fin 180, 2 ≤ a.val →
      squareScale a*(∏ p ∈ S, shortWeight a p)^6 ≤ 2^(8*partialTwo 8 a)*a.val.factorial := by decide

private theorem certified_is_exceptional : certifiedSupports ⊆ exceptionalSupports := by decide

private theorem weight {S : Finset ℕ} (hs : S ∈ certifiedSupports) {a : ℕ} (ha : 2 ≤ a) :
    squareScale a*(supportPart S a.factorial)^6 ≤ 2^(8*padicValNat 2 a.factorial)*a.factorial := by
  have hef := certified_is_exceptional hs
  by_cases h : a<180
  · have hprime (p : ℕ) (hp : p∈S) : p.Prime ∧ 5 ≤ p :=
      ⟨((support_properties S hef).2 p hp).1,((support_properties S hef).2 p hp).2.1⟩
    rw [small_part_eq h S hprime]
    exact (small_dyadic_certificate S hs ⟨a,h⟩ ha).trans (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (partialTwo_le 8 a))))
  · exact large_dyadic_generator (by omega) (eighth_bound hef (by omega))

theorem unscaled_weight {S : Finset ℕ} (hs : S ∈ certifiedSupports) {a : ℕ} (ha : 2 ≤ a) :
    (supportPart S a.factorial)^6 ≤ 2^(8*padicValNat 2 a.factorial)*a.factorial := by
  have hscale : 1 ≤ squareScale a := by unfold squareScale; split <;> decide
  exact (Nat.le_mul_of_pos_left _ hscale).trans (weight hs ha)

theorem supportPart_eq {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) (hc : x.Coprime y) :
    supportPart x.primeFactors (x*y) = x := by
  refine (Finset.prod_congr rfl (g := fun p => p^x.factorization p) (fun p hp => ?_)).trans
    (Nat.prod_primeFactors_pow_factorization hx).symm
  have hpr := Nat.prime_of_mem_primeFactors hp
  let : Fact p.Prime := ⟨hpr⟩
  have hn := hpr.coprime_iff_not_dvd.mp (hc.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hp))
  rw [Nat.factorization_def x hpr,padicValNat.mul hx hy,padicValNat.eq_zero_of_not_dvd hn,Nat.add_zero]

/-- On the three certified supports all factorial indices are at most 59. -/
theorem index_lt_sixty {x y a : ℕ} (hx : 5<x) (hadj : x+1=y ∨ y+1=x) (hc : x.Coprime y)
    (hs : x.primeFactors ∈ certifiedSupports)
    (l : List ℕ) (ha : ∀ a ∈ l, 2≤a) (hm : x*y=(l.map Nat.factorial).prod) (hal : a∈l) : a<60 := by
  by_contra! h60
  obtain ⟨⟨z,hz⟩,hupper⟩ := Erdos373SupportSquare.square_after_43 hadj
    (certified_is_exceptional hs) l hm hal (by omega)
  have hy : y ≠ 0 := by omega
  have hxodd : ¬2 ∣ x := by
    intro hd
    have hmem := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,hd,(by omega : x≠0)⟩
    exact ((support_properties _ (certified_is_exceptional hs)).2 2 hmem).2.1.not_gt (by decide)
  have hv : padicValNat 2 (x*y) = padicValNat 2 y := by
    rw [padicValNat.mul (by omega : x≠0) hy,padicValNat.eq_zero_of_not_dvd hxodd,Nat.zero_add]
  have hw := dyadic_list x.primeFactors (fun _ => Nat.prime_of_mem_primeFactors)
    (fun _ h => weight hs h) l ha
  rw [←hm,supportPart_eq (by omega) hy hc,hv] at hw
  exact h60.not_gt (index_lt_sixty_of_dyadic_list hx hz hupper hxodd l hal hw)

theorem prime_appears {p : ℕ} (hp : p.Prime) (l : List ℕ)
    (hd : p ∣ (l.map Nat.factorial).prod) : ∃ a ∈ l, p ≤ a := by
  induction l with
  | nil => exact False.elim (hp.not_dvd_one hd)
  | cons a l ih =>
    rcases hp.dvd_mul.mp hd with hf | hr
    · exact ⟨a,List.mem_cons_self,hp.dvd_factorial.mp hf⟩
    · obtain ⟨b,hb,hle⟩ := ih hr
      exact ⟨b,List.mem_cons_of_mem _ hb,hle⟩

/-- The support {5,7,11,17,19,23} is excluded by the published bound for
100-smooth neighbors, supplied as an explicit hypothesis. -/
theorem exclude_second_support
    (hclass : ∀ n : ℕ, 10000000 < n → (∀ p : ℕ, p.Prime → p ∣ n*(n-1) → p < 101) →
      n ≤ 9591468737351909376)
    {x y : ℕ} (hx : 99<x) (hadj : x+1=y ∨ y+1=x) (hc : x.Coprime y)
    (hs : x.primeFactors = Erdos373SecondSupport.support)
    (l : List ℕ) (ha : ∀ a ∈ l, 2≤a) (hm : x*y=(l.map Nat.factorial).prod) : False := by
  let n := max x y
  have hbig : y ≤ n := Nat.le_max_right _ _
  have hlarge := Erdos373SecondSupport.large_partner hx hadj hc hs l ha hm
  have he : n*(n-1)=x*y := by
    rcases hadj with h | h
    · subst y
      simp [n,Nat.mul_comm]
    · subst x
      simp [n]
  have hcert : x.primeFactors ∈ certifiedSupports := hs ▸ (by decide)
  have hcap := hclass n (by omega) fun p hp hd => by
    rw [he,hm] at hd
    obtain ⟨a,hal,hle⟩ := prime_appears hp l hd
    have := index_lt_sixty (by omega) hadj hc hcert l ha hm hal
    omega
  omega

end Erdos373ExceptionalDyadic
