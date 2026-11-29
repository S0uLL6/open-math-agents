import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.SetTheory.Cardinal.Finite

/-! Parity of antipodally reversed ordered-type cells, including for arbitrary color maps. -/

namespace Erdos835Links

open Finset

/-- Compare each member with its mate in an enumeration of the finite set. -/
private theorem even_of_free_involution {V : Type*} [Finite V] (f : V → V)
    (hf : Function.Involutive f) (hfree : ∀ a, f a ≠ a) : Even (Nat.card V) := by
  classical
  let := Fintype.ofFinite V
  let rank := Fintype.equivFin V
  let L := univ.filter fun a : V => rank a < rank (f a)
  let R := univ.filter fun a : V => rank (f a) < rank a
  have hcard : L.card = R.card := by
    apply card_bij (fun a _ => f a)
    · intro a ha
      have hx := (mem_filter.mp (show a ∈ L from ha)).2
      exact mem_filter.mpr ⟨mem_univ _, by rw [hf]; exact hx⟩
    · exact fun _ _ _ _ he => hf.injective he
    · intro b hb
      have hx := (mem_filter.mp (show b ∈ R from hb)).2
      exact ⟨f b, mem_filter.mpr ⟨mem_univ _, by rw [hf]; exact hx⟩, hf b⟩
  have hother : univ.filter (fun a : V => ¬ rank a < rank (f a)) = R := by
    ext a
    simp only [R, mem_filter, mem_univ, true_and, not_lt]
    exact ⟨fun h => lt_of_le_of_ne h (fun he => hfree a (rank.injective he)), le_of_lt⟩
  have hsum := (univ : Finset V).card_filter_add_card_filter_not (fun a => rank a < rank (f a))
  change L.card + (univ.filter fun a : V => ¬ rank a < rank (f a)).card = _ at hsum
  rw [hother, ← hcard, card_univ, ← Nat.card_eq_fintype_card] at hsum
  exact ⟨L.card, hsum.symm⟩

/-- These are ordered pairs of blocks, with type (a,b) followed by (b,a). -/
abbrev ReverseCell {C : Type*} (m : ℕ) (c : Finset (Fin (2*m)) → C) (a b : C) (r : ℕ) :=
  {z : Finset (Fin (2*m)) × Finset (Fin (2*m)) //
    z.1.card = m ∧ z.2.card = m ∧ (z.1 ∩ z.2).card = m-r ∧
    c z.1 = a ∧ c z.1ᶜ = b ∧ c z.2 = b ∧ c z.2ᶜ = a}

/-- (A,B) ↦ (Bᶜ,Aᶜ) is free on a reversed type cell at distance less than the rank. -/
theorem reverse_cell_even {C : Type*} (m : ℕ) (c : Finset (Fin (2*m)) → C) (a b : C)
    {r : ℕ} (hr : r < m) : Even (Nat.card (ReverseCell m c a b r)) := by
  classical
  let flip (z : ReverseCell m c a b r) : ReverseCell m c a b r := by
    refine ⟨(z.val.2ᶜ, z.val.1ᶜ), ?_⟩
    obtain ⟨⟨A,B⟩,hA,hB,hI,h₁,h₂,h₃,h₄⟩ := z
    refine ⟨?_, ?_, ?_, h₄, ?_, h₂, ?_⟩
    · change Bᶜ.card = m
      rw [card_compl, Fintype.card_fin, hB]
      omega
    · change Aᶜ.card = m
      rw [card_compl, Fintype.card_fin, hA]
      omega
    · change (Bᶜ ∩ Aᶜ).card = m-r
      rw [← compl_union, card_compl, Fintype.card_fin]
      have h := card_union_add_card_inter B A
      rw [inter_comm B A, hI, hB, hA] at h
      omega
    · simpa using h₃
    · simpa using h₁
  apply even_of_free_involution flip
  · intro z
    apply Subtype.ext
    change ((z.val.1ᶜ)ᶜ, (z.val.2ᶜ)ᶜ) = z.val
    simp
  · intro z hz
    have h : z.val.1ᶜ = z.val.2 := congrArg (fun y : ReverseCell m c a b r => y.val.2) hz
    have hcard := z.property.2.2.1
    rw [← h] at hcard
    simp at hcard
    omega

/-- In a uniform five-orbit model the reversed neighbor cell would have odd size. -/
theorem uniform_pair_obstruction (reversed crossed disjoint : ℕ)
    (hother : crossed + 14 * disjoint = 14 * 570285)
    (hopposite : reversed + 15 * crossed = 15 * 570285) (hp : Even reversed) : False := by
  obtain ⟨n, hn⟩ := hp
  omega

#print axioms reverse_cell_even
#print axioms uniform_pair_obstruction

end Erdos835Links
