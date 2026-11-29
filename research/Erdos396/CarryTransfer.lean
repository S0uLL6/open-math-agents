module

public import NegativeRoots

@[expose] public section

namespace Erdos396.LocalCarries

open Finset

/-- A missing carry in the low digits of b supplies the complementary
carry in a number congruent to −p^e b modulo p^(2e). -/
theorem complementary_carry {p e b m i : ℕ} (hp : p.Prime) (unit : ¬p∣b)
    (lo : 0 < i) (up : i ≤ e) (near : p^(e+e)∣m+p^e*b)
    (missing : b%p^i+b%p^i<p^i) :
    p^(e+i) ≤ m%p^(e+i)+m%p^(e+i) := by
  have rp : 0<b%p^i := by
    apply Nat.pos_of_ne_zero
    exact fun zero => unit ((dvd_pow_self p lo.ne').trans (Nat.dvd_of_mod_eq_zero zero))
  have offset : 0<p^e*(b%p^i) := Nat.mul_pos (pow_pos hp.pos _) rp
  apply carry_before_multiple offset
  · rw [pow_add,show 2*(p^e*(b%p^i))=p^e*(b%p^i+b%p^i) by ring]
    exact Nat.mul_le_mul_left _ missing.le
  · have shift : m+p^e*(b%p^i) ≡ m+p^e*b [MOD p^(e+i)] := by
      rw [pow_add]; exact ((Nat.mod_modEq b (p^i)).mul_left' (p^e)).add_left m
    exact (shift.dvd_iff (dvd_refl _)).mpr
      ((pow_dvd_pow p (Nat.add_le_add_left up e)).trans near)

/-- The missing valuation of m at this negative root is charged to the
central binomial at the normalized cofactor b. -/
theorem complementary_valuation {p e b m : ℕ} (hp : p.Prime) (unit : ¬p∣b)
    (near : p^(e+e)∣m+p^e*b) :
    e≤m.centralBinom.factorization p+b.centralBinom.factorization p := by
  classical
  let I := Ico 1 (e+1)
  let has (i : ℕ) := p^i≤b%p^i+b%p^i
  have split : (I.filter has).card+(I.filter (fun i => ¬has i)).card=e := by
    rw [Finset.card_filter_add_card_filter_not]
    simp [I]
  have positive : (I.filter has).card ≤ b.centralBinom.factorization p := by
    let bound := max (e+1) (Nat.log p (b+b)+1)
    have loglt : Nat.log p (b+b)<bound := by dsimp only [bound];omega
    rw [Nat.centralBinom,two_mul,Nat.factorization_choose' hp loglt]
    apply Finset.card_le_card
    intro i hi
    obtain ⟨ran,carry⟩ := Finset.mem_filter.mp hi
    obtain ⟨lo,up⟩ := Finset.mem_Ico.mp ran
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨lo,by dsimp only [bound];omega⟩,carry⟩
  have negative : (I.filter (fun i => ¬has i)).card ≤ m.centralBinom.factorization p := by
    let bound := max (e+e+1) (Nat.log p (m+m)+1)
    have loglt : Nat.log p (m+m)<bound := by dsimp only [bound];omega
    rw [Nat.centralBinom,two_mul,Nat.factorization_choose' hp loglt]
    apply Finset.card_le_card_of_injOn (fun i => e+i)
    · intro i hi
      obtain ⟨ran,no⟩ := Finset.mem_filter.mp hi
      obtain ⟨lo,up⟩ := Finset.mem_Ico.mp ran
      have level : e+i∈Ico 1 bound := Finset.mem_Ico.mpr ⟨by omega,by dsimp only [bound];omega⟩
      refine Finset.mem_filter.mpr ⟨level,?_⟩
      exact complementary_carry (e:=e) (i:=i) hp unit lo (by omega) near (Nat.lt_of_not_ge no)
    · intro i _ j _ eq
      exact Nat.add_left_cancel eq
  omega

/-- Every deficit in the whole primary part of an even negative-root
site is bounded by the binomial valuation of a smaller cofactor. -/
theorem negative_root_defect_transfer {p e k s v h : ℕ} (hp : p.Prime) (hs : 0<s)
    (hv : 1<v) (hh : 0<h) (even : Even h) (he : 0<e)
    (root : v+1=p^e*k) (unit : ¬p∣s*h*k) :
    (s*(v^h-1)).factorization p ≤ (s*(v^h-1)).centralBinom.factorization p+
      (s*h*k).centralBinom.factorization p := by
  have vh := Nat.one_lt_pow hh.ne' hv
  have near := negative_root_step hv hh even root (s:=s)
  rw [negative_block_valuation hp he unit (Nat.mul_pos hs (by omega)) near]
  exact complementary_valuation hp unit near

/-- A bad primary factor at a negative root must divide the central
binomial at the explicit cofactor s h (v+1)/p^e. -/
theorem failing_negative_root_needs_carry {p e k s v h : ℕ} (hp : p.Prime) (hs : 0<s)
    (hv : 1<v) (hh : 0<h) (even : Even h) (he : 0<e)
    (root : v+1=p^e*k) (unit : ¬p∣s*h*k)
    (failed : (s*(v^h-1)).centralBinom.factorization p<(s*(v^h-1)).factorization p) :
    p∣(s*h*k).centralBinom := by
  have balance := negative_root_defect_transfer hp hs hv hh even he root unit
  exact (hp.dvd_iff_one_le_factorization (Nat.centralBinom_ne_zero _)).mpr (by omega)

end Erdos396.LocalCarries
