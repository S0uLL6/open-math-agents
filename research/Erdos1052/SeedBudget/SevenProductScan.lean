import SeedBudget.SevenSearch

namespace Erdos1052SeedBudget
namespace SevenWindow
open Finset HalfForest

/-- Scan products of sublists without constructing a powerset or deduplicating images. -/
@[expose] def productScan (pass : ℕ → Bool) (g : ℕ) : List ℕ → Bool
  | [] => pass g
  | q :: rest => productScan pass g rest && productScan pass (g * q) rest

theorem productScan_cons {pass : ℕ → Bool} {g q : ℕ} {rest : List ℕ}
    (without : productScan pass g rest = true)
    (withFactor : productScan pass (g * q) rest = true) :
    productScan pass g (q :: rest) = true := by
  simp [productScan, without, withFactor]

theorem productScan_sound (pass : ℕ → Bool) (g : ℕ) (xs : List ℕ) (T : Finset ℕ)
    (sub : T ⊆ xs.toFinset) (scan : productScan pass g xs = true) :
    pass (g * ∏ q ∈ T, q) = true := by
  classical
  induction xs generalizing g T with
  | nil =>
      have empty : T = ∅ := Finset.eq_empty_of_forall_notMem fun q hq => by simpa using sub hq
      simpa [empty, productScan] using scan
  | cons q xs ih =>
      simp only [productScan, Bool.and_eq_true] at scan
      by_cases member : q ∈ T
      · have smaller : T.erase q ⊆ xs.toFinset := by
          intro r hr
          have hne := Finset.ne_of_mem_erase hr
          simpa [List.toFinset_cons, hne] using sub (Finset.mem_of_mem_erase hr)
        have prod : (∏ r ∈ T, r) = q * ∏ r ∈ T.erase q, r := by
          symm
          exact Finset.mul_prod_erase T (fun r : ℕ => r) member
        rw [prod, ← mul_assoc]
        exact ih _ _ smaller scan.2
      · have smaller : T ⊆ xs.toFinset := by
          intro r hr
          have hne : r ≠ q := fun h => member (h ▸ hr)
          simpa [List.toFinset_cons, hne] using sub hr
        exact ih _ _ smaller scan.1

/-- Accept every inadmissible product and every candidate already in the cover. -/
@[expose] def productCovered (L c : ℕ) (cover : Finset ℕ) (prod : ℕ) : Bool :=
  let g := 3^c * prod
  let q := g * 2^((2^(L+1))/g).log2-1
  decide ((2^L < q ∧ q ≤ 2^(L+1) ∧ possiblePrime L q = true) → q ∈ cover)

theorem candidates_subset_productScan {L : ℕ} {P C : Finset ℕ} {xs : List ℕ}
    (avail : available P = xs.toFinset)
    (scan : ∀ c < 8 - spent P, productScan (productCovered L c C) 1 xs = true) :
    candidates L P ⊆ C := by
  classical
  intro q hq
  obtain ⟨hit, good⟩ := Finset.mem_filter.mp hq
  obtain ⟨⟨T, c⟩, tmem, rfl⟩ := Finset.mem_image.mp hit
  obtain ⟨small, cost⟩ := Finset.mem_product.mp tmem
  have sub : T ⊆ xs.toFinset := by
    rw [← avail]
    exact Finset.mem_powerset.mp small
  have checked := productScan_sound _ _ _ T sub (scan c (Finset.mem_range.mp cost))
  simp only [one_mul, productCovered, decide_eq_true_eq] at checked
  exact checked good

end SevenWindow
end Erdos1052SeedBudget
