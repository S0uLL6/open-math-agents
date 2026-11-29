import SeedBudget.CubicLayer
import SeedBudget.FermatHeight

namespace Erdos1052SeedBudget

set_option maxRecDepth 8192 in
/-- Every registered exponent divisible by three is either explicitly
bounded or is exactly three times a power of two. -/
theorem three_divides_exponent_shape {n : ℕ} (hn : RegisteredNumber n)
    (hit : 3 ∣ padicValNat 2 n) :
    padicValNat 2 n ≤ 850403524641 ∨
      ∃ e : ℕ, 39 ≤ e ∧ padicValNat 2 n = 2^e*3 := by
  by_cases small : padicValNat 2 n ≤ 850403524641
  · exact Or.inl small
  right
  obtain ⟨e,v,ov,form⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : padicValNat 2 n ≠ 0)
  have vd : 3 ∣ v := ((show Nat.Coprime 3 2 by decide).pow_right e).dvd_of_dvd_mul_left
    (form ▸ hit)
  have high : 3 ≤ e := by
    by_contra! low
    interval_cases e
    · norm_num at form
      obtain ⟨p,hp⟩ := vd
      have op := ov.of_dvd_nat (hp ▸ dvd_mul_left p 3)
      have bound := triple_factor_bound hn op (form.trans hp)
      norm_num at bound
      omega
    · have bad := hn.2.2.2.2.1 2 (by decide)
      obtain ⟨t,h⟩ := ov
      norm_num at form bad
      omega
    · have bad := hn.2.2.2.1 12 (by decide +kernel)
      obtain ⟨t,h⟩ := ov
      norm_num at form bad
      omega
  rcases higher_even_exponent_shape hn high ov form with one | ⟨p,k,pp,pos,_,vk⟩
  · omega
  have pd := Nat.prime_three.dvd_of_dvd_pow (vk ▸ vd)
  have pe := (Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp pd
  subst p
  have single : k=1 := by
    by_contra bad
    apply higher_even_no_nine hn high ov form
    rw [vk]
    exact pow_dvd_pow 3 (by omega : 2 ≤ k)
  rw [single,pow_one] at vk
  subst v
  refine ⟨e,?_,form⟩
  by_contra! low
  have upper := Nat.pow_le_pow_right (by decide : 0 < 2) (show e ≤ 38 by omega)
  norm_num at upper
  omega

/-- Completion of the seven-unit table would bound all exponents divisible
by three explicitly, without bounding any unknown odd prime. -/
theorem three_divides_bound_of_table (closed : SevenWindow.searchClosed 57 4 ∅=true)
    {n : ℕ} (hn : RegisteredNumber n) (hit : 3 ∣ padicValNat 2 n) :
    padicValNat 2 n ≤ 3*2^60 := by
  rcases three_divides_exponent_shape hn hit with small | ⟨e,large,form⟩
  · exact small.trans (by decide)
  have member := mixed_even_shortlist_of_table closed hn (by decide : Odd 3) (by decide) form (by omega)
  have height : e ≤ 60 := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at member
    omega
  have upper := Nat.pow_le_pow_right (by decide : 0 < 2) height
  rw [form,Nat.mul_comm]
  exact Nat.mul_le_mul_left 3 upper

end Erdos1052SeedBudget
