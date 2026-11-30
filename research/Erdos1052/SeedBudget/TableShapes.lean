import SeedBudget.FermatHeight
import SeedBudget.EvenCofactorShape
import SeedBudget.ThreeExponent

namespace Erdos1052SeedBudget

/-- The completed table reduces positive mixed even exponents to four
times one odd prime power of multiplicity at most four. -/
theorem even_exponent_shape_of_table (closed : SevenWindow.searchClosed 57 4 ∅=true)
    {n : ℕ} (hn : RegisteredNumber n) (ev : Even (padicValNat 2 n)) (pos : 0<padicValNat 2 n) :
    (∃ e : ℕ, padicValNat 2 n=2^e) ∨
    ∃ p k : ℕ, p.Prime ∧ Odd p ∧ 1≤k ∧ k≤4 ∧ padicValNat 2 n=4*p^k := by
  obtain ⟨e,v,odd,form⟩ := Nat.exists_eq_two_pow_mul_odd pos.ne'
  by_cases one : v=1
  · exact .inl ⟨e,by simpa [one] using form⟩
  have ep : 1≤e := by
    by_contra! h
    have e0 : e=0 := by omega
    have vo : Odd (padicValNat 2 n) := by simpa [form,e0] using odd
    exact (Nat.not_even_iff_odd.mpr vo) ev
  have vmin : 2≤v := by have := odd.pos; omega
  have low := mixed_even_only_four_of_table closed hn odd vmin form ep
  subst e
  rcases even_cofactor_shape hn (by decide : 2≤2) odd form with eq|⟨p,k,pp,lo,hi,vk⟩
  · exact (one eq).elim
  have op := odd.of_dvd_nat (vk ▸ dvd_pow_self p (by omega : k≠0))
  exact .inr ⟨p,k,pp,op,lo,by simpa using hi,by simpa [vk] using form⟩

/-- Conditional on the computed search equality, only three shapes require
an exponent bound for the exact registered H3. -/
theorem exact_H3_iff_three_shapes_of_table (closed : SevenWindow.searchClosed 57 4 ∅=true) :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 ↔
      ∃ B : ℕ, ∀ n, RegisteredNumber n → 2≤(seedRoots n).card →
        ((padicValNat 2 n).Prime ∨ (∃ e : ℕ, padicValNat 2 n=2^e) ∨
          (∃ p k : ℕ, p.Prime ∧ Odd p ∧ 1≤k ∧ k≤4 ∧ padicValNat 2 n=4*p^k)) →
        padicValNat 2 n≤B := by
  constructor
  · intro solved
    obtain ⟨B,h⟩ := exact_H3_iff_two_seed_roots.mp solved
    exact ⟨B,fun n hn roots _ => h n hn roots⟩
  · rintro ⟨B,h⟩
    apply (exact_H3_iff_even_prime_of_table closed).mpr
    refine ⟨B,fun n hn roots sh => ?_⟩
    rcases sh with ev|pp
    · by_cases pos : 0<padicValNat 2 n
      · exact h n hn roots (.inr (even_exponent_shape_of_table closed hn ev pos))
      · omega
    · exact h n hn roots (.inl pp)

theorem three_divides_sharp_bound_of_table (closed : SevenWindow.searchClosed 57 4 ∅=true)
    {n : ℕ} (hn : RegisteredNumber n) (hit : 3 ∣ padicValNat 2 n) :
    padicValNat 2 n ≤ 850403524641 := by
  rcases three_divides_exponent_shape hn hit with small | ⟨e,high,form⟩
  · exact small
  have eq := mixed_even_only_four_of_table closed hn (by decide : Odd 3)
    (by decide : 2≤3) form (by omega)
  omega

end Erdos1052SeedBudget
