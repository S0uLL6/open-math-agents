module

public import DyadicTrap
public import Mathlib.Data.Nat.Factorization.Induction

@[expose] public section

open Finset Function

namespace Erdos414.OrbitWidth

theorem odd_product_args {a b : ℕ} (odd : (a*b)%2=1) : a%2=1 ∧ b%2=1 := by
  have table : ∀ i j : Fin 2, (i.val*j.val)%2=1 → i.val=1 ∧ j.val=1 := by decide
  exact table ⟨a%2,Nat.mod_lt _ (by decide)⟩ ⟨b%2,Nat.mod_lt _ (by decide)⟩ (by rwa [←Nat.mul_mod])

private theorem two_product_args {a b : ℕ} (two : (a*b)%4=2) :
    (a%4=2 ∧ b%2=1) ∨ (a%2=1 ∧ b%4=2) := by
  have table : ∀ i j : Fin 4, (i.val*j.val)%4=2 →
      (i.val=2 ∧ j.val%2=1) ∨ (i.val%2=1 ∧ j.val=2) := by decide
  have finite := table ⟨a%4,Nat.mod_lt _ (by decide)⟩ ⟨b%4,Nat.mod_lt _ (by decide)⟩ (by rwa [←Nat.mul_mod])
  simpa only [show a%4%2=a%2 by omega,show b%4%2=b%2 by omega] using finite

/-- Odd divisor count forces a square. Divisor count two modulo four forces
a prime times a square. Both source families can be enumerated arithmetically. -/
theorem low_divisor_shape (n : ℕ) :
    (n.divisors.card%2=1 → ∃ s : ℕ, n=s^2) ∧
    (n.divisors.card%4=2 → ∃ p s : ℕ, p.Prime ∧ n=p*s^2) := by
  induction n using Nat.recOnPrimeCoprime with
  | zero => simp
  | prime_pow p k hp =>
    simp only [Nat.divisors_prime_pow hp,card_map,card_range]
    constructor
    · intro residue
      refine ⟨p^(k/2),?_⟩
      rw [←pow_mul,show k/2*2=k by omega]
    · intro residue
      refine ⟨p,p^(k/2),hp,?_⟩
      rw [←pow_mul,←pow_succ',show k/2*2+1=k by omega]
  | coprime a b _ _ cop ha hb =>
    rw [cop.card_divisors_mul]
    constructor
    · intro h
      obtain ⟨ao,bo⟩ := odd_product_args h
      obtain ⟨s,es⟩ := ha.1 ao
      obtain ⟨t,et⟩ := hb.1 bo
      exact ⟨s*t,by rw [es,et,mul_pow]⟩
    · intro h
      rcases two_product_args h with ⟨ae,bo⟩ | ⟨ao,be⟩
      · obtain ⟨p,s,prime,es⟩ := ha.2 ae
        obtain ⟨t,et⟩ := hb.1 bo
        exact ⟨p,s*t,prime,by rw [es,et]; ring⟩
      · obtain ⟨s,es⟩ := ha.1 ao
        obtain ⟨p,t,prime,et⟩ := hb.2 be
        exact ⟨p,s*t,prime,by rw [es,et]; ring⟩

/-- The number of prime factors of the root, with multiplicities, determines the
divisor count of a nonzero square modulo four. -/
theorem square_tau_mod_four (n : ℕ) (positive : 0<n) :
    Nat.ModEq 4 (n^2).divisors.card (2*n.primeFactorsList.length+1) := by
  induction n using Nat.recOnPrimeCoprime with
  | zero => omega
  | prime_pow p k hp =>
    rw [←pow_mul,Nat.divisors_prime_pow hp,card_map,card_range,hp.primeFactorsList_pow,List.length_replicate]
    rw [Nat.mul_comm k 2]
  | coprime a b ha hb cop ia ib =>
    have split := cop.pow_left 2 |>.pow_right 2
    rw [mul_pow,split.card_divisors_mul]
    have length := (Nat.perm_primeFactorsList_mul (by omega : a≠0) (by omega : b≠0)).length_eq
    rw [List.length_append] at length
    rw [length]
    apply ((ia (by omega)).mul (ib (by omega))).trans
    let u := a.primeFactorsList.length
    let v := b.primeFactorsList.length
    change (2*u+1)*(2*v+1)%4=(2*(u+v)+1)%4
    rw [show (2*u+1)*(2*v+1)=4*(u*v)+(2*(u+v)+1) by ring]
    simp

theorem odd_square_residue {s : ℕ} (odd : s%2=1) : s^2%4=1 := by
  obtain ⟨k,eq⟩ := Nat.odd_iff.mpr odd
  rw [eq,show (2*k+1)^2=4*(k^2+k)+1 by ring]
  simp

/-- An odd square returns directly to zero modulo four exactly when the total
number of prime factors of its root is odd. Otherwise its successor is two modulo four. -/
theorem odd_square_successor {s : ℕ} (odd : s%2=1) :
    (step (s^2)%4=0 ↔ s.primeFactorsList.length%2=1) ∧
    (step (s^2)%4=2 ↔ s.primeFactorsList.length%2=0) := by
  have square := odd_square_residue odd
  have tau := square_tau_mod_four s (by omega)
  change (s^2).divisors.card%4=(2*s.primeFactorsList.length+1)%4 at tau
  unfold step
  omega

def HitsOddSquare (a : ℕ) : Prop := ∃ j s : ℕ, s%2=1 ∧ step^[j] a=s^2

theorem first_odd_square_of_escape {a : ℕ} (odd : a%2=1) (exit : ∃ k : ℕ, step^[k] a%2=0) :
    ∃ j s : ℕ, s%2=1 ∧ step^[j] a=s^2 ∧ ∀ t : ℕ, t<j → step^[t] a%2=1 := by
  let k := Nat.find exit
  have even : step^[k] a%2=0 := Nat.find_spec exit
  have kp : 0<k := by
    by_contra! hz
    have zero : k=0 := by omega
    rw [zero] at even
    change a%2=0 at even
    omega
  let v := step^[k-1] a
  have before : v%2=1 := by
    by_contra! other
    have small : k≤k-1 := Nat.find_min' exit (show step^[k-1] a%2=0 by change v%2=0; omega)
    omega
  have edge : step v=step^[k] a := by
    change step (step^[k-1] a)=_
    rw [←iterate_succ_apply' step (k-1) a,show (k-1).succ=k by omega]
  have next : step v%2=0 := edge ▸ even
  change (v+v.divisors.card)%2=0 at next
  obtain ⟨s,eq⟩ := (low_divisor_shape v).1 (by omega)
  have two := before
  rw [eq,pow_two,Nat.mul_mod] at two
  have so := odd_product_args (show (s*s)%2=1 by rwa [Nat.mul_mod])
  refine ⟨k-1,s,so.1,eq,?_⟩
  intro t ht
  by_contra! other
  have h : k≤t := Nat.find_min' exit (show step^[t] a%2=0 by omega)
  omega

theorem odd_escape_iff_square {a : ℕ} (odd : a%2=1) :
    (∃ k : ℕ, step^[k] a%2=0) ↔ HitsOddSquare a := by
  constructor
  · intro exit
    obtain ⟨j,s,so,eq,_⟩ := first_odd_square_of_escape odd exit
    exact ⟨j,s,so,eq⟩
  · rintro ⟨j,s,so,eq⟩
    have ar := odd_square_successor so
    have either := Nat.mod_two_eq_zero_or_one s.primeFactorsList.length
    refine ⟨j+1,?_⟩
    rw [iterate_succ_apply',eq]
    rcases either with h | h
    · have := ar.2.mpr h; omega
    · have := ar.1.mpr h; omega

/-- The target is literally an arithmetic family of two-mod-four integers. -/
def HitsDoubledSquare (a : ℕ) : Prop := ∃ j s : ℕ, s%2=1 ∧ step^[j] a=2*s^2

theorem paired_square_iff {a : ℕ} (odd : a%2=1) :
    HitsDoubledSquare (2*a) ↔ ¬AlwaysOdd a := by
  constructor
  · rintro ⟨j,s,so,eq⟩ trapped
    rw [double_trapped_iterate trapped] at eq
    have hits : HitsOddSquare a := ⟨j,s,so,by omega⟩
    obtain ⟨i,even⟩ := (odd_escape_iff_square odd).mpr hits
    have := trapped i
    omega
  · intro noTrap
    obtain ⟨j,s,so,eq,prior⟩ := first_odd_square_of_escape odd (find_even_of_not_odd noTrap)
    exact ⟨j,s,so,by rw [finite_double_at prior,eq]⟩

#print axioms low_divisor_shape
#print axioms square_tau_mod_four
#print axioms odd_square_successor
#print axioms first_odd_square_of_escape
#print axioms paired_square_iff

end Erdos414.OrbitWidth
