module

public import UniformSieve
public import Mathlib.Data.Int.CardIntervalMod
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.FieldSimp

@[expose] public section
open Finset
namespace Erdos470PrimePairs
namespace Sieve

/-- Surviving offsets in one residue class and in the interval (0,D]. -/
def slice (D : ℕ) (P : Finset ℕ) (bad : ℕ → Finset ℕ) (m a : ℕ) : Finset ℕ :=
  (Ioc 0 D).filter fun x => x ≡ a [MOD m] ∧ ∀ p ∈ P, x % p ∉ bad p

def density (P : Finset ℕ) (bad : ℕ → Finset ℕ) : ℚ :=
  ∏ p ∈ P, (1 - ((bad p).card : ℚ)/p)

def errorBound (P : Finset ℕ) (bad : ℕ → Finset ℕ) : ℚ :=
  ∏ p ∈ P, (1 + ((bad p).card : ℚ))

private theorem single_class_error (D m a : ℕ) (hm : 0 < m) :
    |((((Ioc 0 D).filter fun x => x ≡ a [MOD m]).card : ℕ) : ℚ) - (D : ℚ)/m| ≤ 1 := by
  let u := ((D : ℚ)-a)/m
  let v := (-(a : ℚ))/m
  have hm' : 0 < (m : ℚ) := by exact_mod_cast hm
  have hvu : v ≤ u := by dsimp [v,u]; gcongr; linarith [Nat.cast_nonneg (α := ℚ) D]
  have he := Nat.Ioc_filter_modEq_card 0 D hm a
  simp only [Nat.cast_zero, zero_sub] at he
  change _ = max (⌊u⌋ - ⌊v⌋) 0 at he
  rw [max_eq_left (sub_nonneg.mpr (Int.floor_mono hvu))] at he
  have hc : ((((Ioc 0 D).filter fun x => x ≡ a [MOD m]).card : ℕ) : ℚ) =
      (⌊u⌋ : ℚ) - (⌊v⌋ : ℚ) := by exact_mod_cast he
  have huv : (D : ℚ)/m = u-v := by dsimp [u,v]; ring
  rw [hc,huv]
  exact abs_le.mpr ⟨by linarith [Int.floor_le v, Int.lt_floor_add_one u],
    by linarith [Int.floor_le u, Int.lt_floor_add_one v]⟩

private theorem partition (D : ℕ) (P : Finset ℕ) (bad : ℕ → Finset ℕ) {m p : ℕ}
    (a : ℕ) (co : m.Coprime p) (hr : ∀ r ∈ bad p, r < p) :
    (slice D (insert p P) bad m a).card +
      ∑ r ∈ bad p, (slice D P bad (m*p) (Nat.chineseRemainder co a r)).card =
      (slice D P bad m a).card := by
  let A := slice D P bad m a
  have insert_eq : slice D (insert p P) bad m a = A.filter (fun x => x % p ∉ bad p) := by
    ext x; simp [A, slice]; tauto
  have fiber (r : ℕ) (hr' : r ∈ bad p) :
      slice D P bad (m*p) (Nat.chineseRemainder co a r) = A.filter (fun x => x % p = r) := by
    ext x
    let cr := Nat.chineseRemainder co a r
    have he : x ≡ cr.val [MOD m*p] ↔ x ≡ a [MOD m] ∧ x % p = r := by
      have hres : x ≡ r [MOD p] ↔ x % p = r := by simp [Nat.ModEq, Nat.mod_eq_of_lt (hr r hr')]
      rw [← hres]
      exact ⟨fun h => ⟨(h.of_mul_right p).trans cr.prop.1, (h.of_mul_left m).trans cr.prop.2⟩,
        fun h => Nat.chineseRemainder_modEq_unique co h.1 h.2⟩
    simp only [slice, A, mem_filter]
    change _ ∧ (x ≡ cr.val [MOD m*p] ∧ _) ↔ _
    rw [he]; tauto
  rw [insert_eq, Finset.sum_congr rfl (fun r hr' => congrArg Finset.card (fiber r hr')),
    Finset.sum_card_fiberwise_eq_card_filter, Nat.add_comm]
  exact Finset.card_filter_add_card_filter_not (fun x => x % p ∈ bad p)

/-- Inclusion–exclusion in one residue class. The discrepancy depends only on the
numbers of forbidden residues and is uniform in the interval length and moduli. -/
theorem slice_discrepancy (D : ℕ) (P : Finset ℕ) (bad : ℕ → Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hr : ∀ p ∈ P, ∀ r ∈ bad p, r < p)
    (m a : ℕ) (hm : 0 < m) (hco : ∀ p ∈ P, m.Coprime p) :
    |((slice D P bad m a).card : ℚ) - (D : ℚ)/m*density P bad| ≤ errorBound P bad := by
  induction P using Finset.induction_on generalizing m a with
  | empty =>
    simpa [slice,density,errorBound] using single_class_error D m a hm
  | @insert p P hp ih =>
    have pp := hP p (mem_insert_self ..)
    have hpP : ∀ q ∈ P, q.Prime := fun q hq => hP q (mem_insert_of_mem hq)
    have hrP : ∀ q ∈ P, ∀ r ∈ bad q, r < q := fun q hq => hr q (mem_insert_of_mem hq)
    have hcoP : ∀ q ∈ P, m.Coprime q := fun q hq => hco q (mem_insert_of_mem hq)
    have cp := hco p (mem_insert_self ..)
    have hco' : ∀ q ∈ P, (m*p).Coprime q := fun q hq => Nat.coprime_mul_iff_left.mpr
      ⟨hcoP q hq, (Nat.coprime_primes pp (hpP _ hq)).mpr (fun h => hp (h ▸ hq))⟩
    let z (r : ℕ) := (Nat.chineseRemainder cp a r).val
    let C (r : ℕ) : ℚ := (slice D P bad (m*p) (z r)).card
    let M : ℚ := (D : ℚ)/(m*p : ℕ)*density P bad
    let E := errorBound P bad
    have hsum : |∑ r ∈ bad p, (C r - M)| ≤ (bad p).card*E := by
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      calc
        _ ≤ ∑ _r ∈ bad p, E := Finset.sum_le_sum fun r _ =>
          ih hpP hrP (m*p) (z r) (Nat.mul_pos hm pp.pos) hco'
        _ = _ := by simp
    have hsingle := ih hpP hrP m a hm hcoP
    have hsplit : ((slice D (insert p P) bad m a).card : ℚ) + ∑ r ∈ bad p, C r =
        ((slice D P bad m a).card : ℚ) := by
      dsimp [C,z]; exact_mod_cast partition D P bad a cp (hr p (mem_insert_self ..))
    have hid : (D : ℚ)/m*density (insert p P) bad =
        (D : ℚ)/m*density P bad - (bad p).card*M := by
      rw [density, prod_insert hp]
      change _ = (D : ℚ)/m*(∏ q ∈ P, _) - _
      dsimp [M,density]; push_cast; ring
    have hed : ((slice D (insert p P) bad m a).card : ℚ) - (D : ℚ)/m*density (insert p P) bad =
        ((slice D P bad m a).card - (D : ℚ)/m*density P bad) - ∑ r ∈ bad p, (C r - M) := by
      rw [hid, Finset.sum_sub_distrib]; simp only [sum_const, nsmul_eq_mul]; linarith
    rw [hed]
    apply (abs_sub _ _).trans
    apply (add_le_add hsingle hsum).trans
    dsimp [E,errorBound]; rw [prod_insert hp]; ring_nf; rfl

end Sieve
end Erdos470PrimePairs
