module

public import FactorialWeight

public section

namespace Erdos373SecondSupport

open Finset Erdos373FactorialWeight Erdos373PrimePowerNeighbors

@[expose] def support : Finset ℕ := {5,7,11,17,19,23}

@[expose] def reverses (a : ℕ) : Bool := a == 23 || a == 25

private theorem primes : ∀ p ∈ support, p.Prime ∧ 5 ≤ p := by decide

set_option maxRecDepth 4096 in
private theorem small_cert : ∀ a : Fin 180, 2 ≤ a.val →
    2*(∏ p ∈ support, shortWeight a p)^2 ≤ (if reverses a then 3 else 1)*a.val.factorial := by
  decide

private theorem weight {a : ℕ} (ha : 2 ≤ a) :
    2*(supportPart support a.factorial)^2 ≤ (if reverses a then 3 else 1)*a.factorial := by
  by_cases h : a < 180
  · rw [small_part_eq h support primes]
    exact small_cert ⟨a,h⟩ ha
  · have hn : reverses a = false := by simp [reverses, show a ≠ 23 by omega,show a ≠ 25 by omega]
    simpa [hn] using large_six_support a (by omega) support primes (by decide)

private theorem list_weight (l : List ℕ) (ha : ∀ a ∈ l, 2 ≤ a) :
    2^l.length*(supportPart support (l.map Nat.factorial).prod)^2 ≤
      3^(l.countP reverses)*(l.map Nat.factorial).prod := by
  induction l with
  | nil => simp [supportPart]
  | cons a l ih =>
    have h := weight (ha a List.mem_cons_self)
    have hrest := ih (fun b hb => ha b (List.mem_cons_of_mem _ hb))
    have hc : (if reverses a then 3 else 1 : ℕ) = 3^(if reverses a then 1 else 0) := by
      split <;> decide
    rw [hc] at h
    have he := Nat.mul_le_mul h hrest
    simp only [List.map_cons,List.prod_cons,List.length_cons,List.countP_cons,pow_succ,pow_add]
    rw [supportPart_mul (fun p hp => (primes p hp).1)
      (Nat.factorial_ne_zero _) (factorialProduct_pos l).ne',mul_pow]
    convert he using 1 <;> ring

private theorem supportPart_eq {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hc : x.Coprime y) (hs : x.primeFactors=support) :
    supportPart support (x*y) = x := by
  rw [← hs]
  refine (Finset.prod_congr rfl (g := fun p => p^x.factorization p) (fun p hp => ?_)).trans
    (Nat.prod_primeFactors_pow_factorization hx).symm
  have hpr := Nat.prime_of_mem_primeFactors hp
  let : Fact p.Prime := ⟨hpr⟩
  have hd := hpr.coprime_iff_not_dvd.mp (hc.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hp))
  rw [Nat.factorization_def x hpr,padicValNat.mul hx hy,padicValNat.eq_zero_of_not_dvd hd,Nat.add_zero]

/-- A consecutive split on the second exceptional support requires at least
two occurrences of the reversing terms 23! and 25!. -/
theorem two_reversals {x y : ℕ} (hx : 99 < x) (hadj : x+1=y ∨ y+1=x)
    (hc : x.Coprime y) (hs : x.primeFactors=support)
    (l : List ℕ) (ha : ∀ a ∈ l, 2 ≤ a) (hm : x*y=(l.map Nat.factorial).prod) :
    2 ≤ l.countP reverses := by
  have hy : y ≠ 0 := by omega
  have hlim : y ≤ x+1 := by omega
  have hsplit := supportPart_eq (by omega : x≠0) hy hc hs
  have hw := list_weight l ha
  rw [←hm,hsplit] at hw
  have hcontr : 3*(x*y) < 4*x^2 := by
    have h := (Nat.mul_lt_mul_left (by omega : 0 < x)).mpr (show 3*y < 4*x by omega)
    convert h using 1 <;> ring
  have hcontr' : x*y < 2*x^2 := by
    have h := (Nat.mul_lt_mul_left (by omega : 0 < x)).mpr (show y < 2*x by omega)
    convert h using 1 ; ring
  by_contra! hfew
  by_cases hlarge : 2 ≤ l.length
  · have left := Nat.mul_le_mul_right (x^2) (Nat.pow_le_pow_right (by decide : 0<2) hlarge)
    have right := Nat.mul_le_mul_right (x*y)
      (Nat.pow_le_pow_right (by decide : 0<3) (show l.countP reverses ≤ 1 by omega))
    exact hcontr.not_ge ((left.trans hw).trans right)
  rcases l with _ | ⟨a,l⟩
  · simp at hm
    omega
  · change ¬ 2 ≤ l.length + 1 at hlarge
    have hl : l = [] := List.length_eq_zero_iff.mp (by omega)
    subst l
    by_cases hn : reverses a = true
    · have hcases : a=23 ∨ a=25 := by simpa [reverses] using hn
      have hm' : x*y=a.factorial := by simpa using hm
      have hpart : x = ∏ p ∈ support, shortWeight a p := by
        rw [←hsplit,hm']
        exact small_part_eq (by omega) support primes
      have hres : x%8=3 := by
        rw [hpart]
        rcases hcases with rfl|rfl <;> decide
      have h8 : 8 ∣ y := by
        have hc8 : (8:ℕ).Coprime x := by
          rw [show (8:ℕ)=2^3 by decide, Nat.coprime_pow_left_iff (by decide : 0<3)]
          exact Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
        refine hc8.dvd_of_dvd_mul_left (hm'.symm ▸ ?_)
        rcases hcases with rfl|rfl <;> decide
      have hmod := Nat.mod_eq_zero_of_dvd h8
      rcases hadj with z|z
      · rw [←z, Nat.add_mod, hres] at hmod
        contradiction
      · rw [←z,Nat.add_mod,hmod] at hres
        contradiction
    · have hz : reverses a = false := by cases h : reverses a <;> simp_all
      simp [hz] at hw
      exact hcontr'.not_ge (by simpa using hw)

/-- The two occurrences impose a numeric lower bound on the partner. -/
theorem large_partner {x y : ℕ} (hx : 99 < x) (hadj : x+1=y ∨ y+1=x)
    (hc : x.Coprime y) (hs : x.primeFactors=support)
    (l : List ℕ) (ha : ∀ a ∈ l, 2 ≤ a) (hm : x*y=(l.map Nat.factorial).prod) :
    9591468737351909376 < y := by
  let d : ℕ := 2^18*3^9
  have hd (t : List ℕ) : d^(t.countP reverses) ∣ (t.map Nat.factorial).prod := by
    induction t with
    | nil => simp
    | cons a t ih =>
      simp only [List.countP_cons,List.map_cons,List.prod_cons,pow_add]
      by_cases hb : reverses a = true
      · have hcases : a=23 ∨ a=25 := by simpa [reverses] using hb
        have hdiv : d ∣ a.factorial := by rcases hcases with rfl|rfl <;> decide
        simpa [hb,Nat.mul_comm] using (Nat.mul_dvd_mul hdiv ih)
      · have hz : reverses a = false := by cases h : reverses a <;> simp_all
        simpa [hz] using (Nat.mul_dvd_mul (one_dvd a.factorial) ih)
  have hcop : d.Coprime x := by
    by_contra hn
    obtain ⟨p,hp,hda,hdx⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
    have hmem := Nat.mem_primeFactors.mpr ⟨hp,hdx,(by omega : x≠0)⟩
    rw [hs] at hmem
    have he : ∀ p ∈ support, ¬p ∣ d := by decide
    exact he p hmem hda
  have hn := two_reversals hx hadj hc hs l ha hm
  have key : d^2 ∣ y := hcop.pow_left 2 |>.dvd_of_dvd_mul_left
    (hm ▸ (pow_dvd_pow d hn).trans (hd l))
  exact (show 9591468737351909376 < d^2 by decide).trans_le
    (Nat.le_of_dvd (by omega) key)

end Erdos373SecondSupport
