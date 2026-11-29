module

public import SixPrimeDyadic

public section

namespace Erdos373SixPrime

/-- The published upper bound for consecutive 100-smooth neighbors in the
form needed here. This is the second conjunct of the accepted secondary
reduction's H1, retained as an explicit input. -/
@[expose] def SmoothNeighborBound : Prop :=
  ∀ n : ℕ, 10000000 < n → (∀ p : ℕ, p.Prime → p ∣ n*(n-1) → p < 101) →
    n ≤ 9591468737351909376

private theorem prime_appears {p : ℕ} (hp : p.Prime) (l : List ℕ)
    (hd : p ∣ (l.map Nat.factorial).prod) : ∃ a ∈ l, p ≤ a := by
  induction l with
  | nil => exact False.elim (hp.not_dvd_one hd)
  | cons a l ih =>
    rcases hp.dvd_mul.mp hd with hf | hr
    · exact ⟨a,List.mem_cons_self,hp.dvd_factorial.mp hf⟩
    · obtain ⟨b,hb,hle⟩ := ih hr
      exact ⟨b,List.mem_cons_of_mem _ hb,hle⟩

/-- The first six-prime support is incompatible with every consecutive
factorial product once the published smooth-neighbor bound is supplied. -/
theorem exclude_support_of_smooth_bound (hclass : SmoothNeighborBound) {x y : ℕ}
    (hx : 5<x) (hadj : x+1=y ∨ y+1=x) (hs : x.primeFactors=support) (hc : x.Coprime y)
    (l : List ℕ) (ha : ∀ a ∈ l, 2 ≤ a) (hm : x*y=(l.map Nat.factorial).prod) : False := by
  let n := max x y
  have hbig : y ≤ n := Nat.le_max_right _ _
  have he : n*(n-1)=x*y := by
    rcases hadj with h | h
    · subst y
      simp [n,Nat.mul_comm]
    · subst x
      simp [n]
  have hr := two_or_more_reversals hx hadj hs hc l ha hm
  have hd : modulus^2 ∣ y := (pow_dvd_pow modulus hr).trans (reversing_power_dvd_neighbor hs l hm)
  have hpos : 0 < x*y := hm ▸ Erdos373PrimePowerNeighbors.factorialProduct_pos l
  have hle := Nat.le_of_dvd (Nat.pos_of_mul_pos_left hpos) hd
  have hnum : 9591468737351909376 < modulus^2 := by decide
  have hcap := hclass n (by omega) fun p hp hpdiv => by
    rw [he,hm] at hpdiv
    obtain ⟨a,hal,hle⟩ := prime_appears hp l hpdiv
    have := index_lt_sixty hx hadj hs hc l ha hm hal
    omega
  omega

/-- The same pointwise obstruction genuinely arises on the next six-prime
support obtained by replacing 19 with 23. -/
theorem neighboring_support_witness : Nat.factorial 26 <
    (Erdos373FactorialWeight.supportPart {5,7,11,13,17,23} (Nat.factorial 26))^2 := by
  have hs : ∀ p ∈ ({5,7,11,13,17,23} : Finset ℕ), p.Prime ∧ 5≤p := by decide
  rw [Erdos373FactorialWeight.small_part_eq (by decide : 26<180) _ hs]
  decide

end Erdos373SixPrime
