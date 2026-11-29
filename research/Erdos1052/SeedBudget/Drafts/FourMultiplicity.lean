import SeedBudget.DyadicCofactor

namespace Erdos1052SeedBudget
open Finset

private theorem two_positive_layers_four {n v p i j : ℕ} (hn : RegisteredNumber n)
    (odd : Odd v) (form : padicValNat 2 n=4*v) (pp : p.Prime)
    (lo : 1 ≤ i) (later : i<j) (bound : j≤4)
    (ob : ∀ k∈({i,j}:Finset ℕ), (4*p^k)%3=2 ∨ (4*p^k)%5=4 ∨ (4*p^k)%10=6) :
    ¬p^5∣v := by
  intro dv
  have pv := (dvd_pow_self p (by decide : 5≠0)).trans dv
  have op := odd.of_dvd_nat pv
  let z := 2^(padicValNat 2 n)+1
  have divides (k : ℕ) (hk : k≤5) : 2^(4*p^k)+1∣z := by
    obtain ⟨b,hb⟩ := (pow_dvd_pow p hk).trans dv
    exact seed_div (odd.of_dvd_nat (hb ▸ dvd_mul_left b (p^k))) (by rw [form,hb,mul_assoc])
  have paid (k : ℕ) (m : k∈({i,j}:Finset ℕ)) (kl : 1≤k) (ku : k≤4) :
      componentCost n (2^(4*p^k)+1)<componentCost n (2^(4*p^(k+1))+1) ∧
      componentCost n (2^(4*p^(k+1))+1)=14 := by
    have f : 4*p^(k+1)=4*p^k*p := by ring
    have big : 8≤4*p^k := by
      have h := Nat.pow_le_pow_right pp.pos kl
      rw [pow_one] at h
      have := pp.two_le
      omega
    obtain ⟨w,key⟩ := seed_div op f
    have hit := (dvd_of_eq key.symm).trans (divides _ (by omega))
    have equal : (2^(4*p^k)+1)*w=2^((4*p^k)*p)+1 := by rw [←key,f]
    have pos := layer_positive_of_congruences hn big (ob k m) pp.two_le equal ((dvd_mul_left w _).trans hit)
    have add := componentCost_mul hn hit
    rw [←key] at add
    have top := layer_costs hn (by omega : 5≤4*p^k) pp.pos equal (f ▸ divides _ (by omega : k+1≤9))
    rw [←f] at top
    omega
  have h₁ := (paid i (mem_insert_self _ _) lo (by omega)).2
  have h₂ := (paid j (mem_insert_of_mem (mem_singleton_self _)) (by omega) bound).1
  have f : 4*p^j=(4*p^(i+1))*p^(j-(i+1)) := by
    rw [mul_assoc,←pow_add,Nat.add_sub_of_le (by omega)]
  have sub := seed_div (b:=4*p^(i+1)) op.pow f
  have mono := componentCost_mono hn sub (divides j (by omega))
  have top := componentCost_le hn (divides (j+1) (by omega))
  omega

/-- Even in the exceptional four-times-odd branch every prime multiplicity
of the odd cofactor is at most four. -/
theorem four_no_prime_fifth {n v p : ℕ} (hn : RegisteredNumber n)
    (odd : Odd v) (form : padicValNat 2 n=4*v) (pp : p.Prime) : ¬p^5∣v := by
  by_cases five : p=5
  · subst p
    apply two_positive_layers_four (i:=1) (j:=3) hn odd form pp (by decide) (by decide) (by decide)
    intro k m
    simp only [mem_insert,mem_singleton] at m
    rcases m with rfl|rfl <;> decide
  · have nz : ¬5∣p := fun h => five ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) pp).mp h).symm
    have m := Nat.mod_lt p (by decide : 0<5)
    have res : p%5=1 ∨ p%5=2 ∨ p%5=3 ∨ p%5=4 := by omega
    apply two_positive_layers_four (i:=2) (j:=4) hn odd form pp (by decide) (by decide) (by decide)
    intro k mem
    have f : (4*p^k)%5=4 ∨ (4*p^k)%5=1 := by
      simp only [mem_insert,mem_singleton] at mem
      rw [Nat.mul_mod,Nat.pow_mod p k 5]
      rcases mem with rfl|rfl <;> rcases res with h|h|h|h <;> rw [h] <;> decide
    rcases f with first|other
    · exact Or.inr (Or.inl first)
    · exact Or.inr (Or.inr (by omega))

end Erdos1052SeedBudget
