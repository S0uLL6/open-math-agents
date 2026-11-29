module

public import PolynomialFailure

public section

namespace Erdos396.LocalCarries

open Finset Polynomial

/-- The full q-primary part of a product of distinct integers in an interval:
all but at most one of the individual q-primary parts divide a nonzero
difference bounded by W. -/
theorem short_product_primary {S : Finset ℕ} (nonempty : S.Nonempty)
    (g : ℕ→ℕ) {N W : ℕ} (hW : 0<W) (pos : ∀ i∈S, 0<g i)
    (span : ∀ i∈S, N≤g i ∧ g i≤N+W)
    (inject : ∀ i∈S, ∀ j∈S, g i=g j → i=j) (q : ℕ) :
    q^((∏ i∈S, g i).factorization q)≤(N+W)*W^S.card := by
  classical
  obtain ⟨a,ha,hmax⟩ := Finset.exists_max_image S (fun i => (g i).factorization q) nonempty
  let h (i : ℕ) := q^((g i).factorization q)
  have maxbound : h a≤N+W :=
    (Nat.le_of_dvd (pos a ha) (Nat.ordProj_dvd (g a) q)).trans (span a ha).2
  have other (i : ℕ) (hi : i∈S.erase a) : h i≤W := by
    obtain ⟨ne,inS⟩ := Finset.mem_erase.mp hi
    have diff : g i≠g a := fun he => ne (inject i inS a ha he)
    have d1 : h i∣g i := Nat.ordProj_dvd _ _
    have d2 : h i∣g a := (pow_dvd_pow q (hmax i inS)).trans (Nat.ordProj_dvd _ _)
    have ip := span i inS
    have ap := span a ha
    rcases lt_or_gt_of_ne diff with lo|gt
    · exact (Nat.le_of_dvd (by omega : 0<g a-g i) (Nat.dvd_sub d2 d1)).trans (by omega)
    · exact (Nat.le_of_dvd (by omega : 0<g i-g a) (Nat.dvd_sub d1 d2)).trans (by omega)
  have compare : ∏ i∈S.erase a, h i≤W^(S.erase a).card := by
    simpa only [Finset.prod_const] using (Finset.prod_le_prod' (g:=fun _ => W) other)
  rw [Nat.factorization_prod_apply (fun i hi => (pos i hi).ne'),←Finset.prod_pow_eq_pow_sum]
  change ∏ i∈S, h i ≤ _
  rw [←Finset.mul_prod_erase S h ha]
  exact Nat.mul_le_mul maxbound (compare.trans (Nat.pow_le_pow_right hW (Finset.card_erase_le ..)))

/-- On every shifted product of short arithmetic progressions beginning at
the prime p, the digit polynomial has small coefficients in base p once
p dominates the fixed width. -/
theorem short_progression_no_carry {p A k : ℕ} (hp : p.Prime)
    (wide : 2*(1+k*A)^(k+1)<p) :
    ¬p∣(∏ i∈Finset.range (k+1), (p+i*A)).centralBinom := by
  let f : Polynomial ℕ := ∏ i∈Finset.range (k+1), (X+C (i*A))
  have ev (t : ℕ) : f.eval t=∏ i∈Finset.range (k+1), (t+i*A) := by
    dsimp only [f]
    rw [eval_prod]
    exact Finset.prod_congr rfl (fun i _ => by simp)
  have mass : ∏ i∈Finset.range (k+1), (1+i*A) ≤ (1+k*A)^(k+1) := by
    have h := Finset.prod_le_prod' (s:=Finset.range (k+1)) (f:=fun i => 1+i*A) (g:=fun _ => 1+k*A)
      (fun i hi => Nat.add_le_add_left (Nat.mul_le_mul_right A (Nat.le_of_lt_succ (Finset.mem_range.mp hi))) 1)
    simpa using h
  rw [←ev]
  exact polynomial_no_carry hp f ((Nat.mul_le_mul_left 2 ((ev 1).le.trans mass)).trans_lt wide)

end Erdos396.LocalCarries
