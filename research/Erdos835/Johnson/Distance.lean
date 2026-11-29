import research.Erdos835.Johnson.TraceColors

/-! Absolute distance distributions of each actual color. -/

namespace Erdos835Links

open Finset

/-- The faces of one middle block omit each label except its direct and antipodal colors exactly once. -/
private theorem face_label_sum {k : ℕ} (hk : 3 ≤ k) (ho : Odd (k+1)) (c d : Paint k)
    (w : Witness k c d) (A : Finset (Ground k)) (ha : A.card = k-1) (l : Fin (k+1)) :
    ∑ x ∈ A, (if d (A.erase x) = l then (1 : ℤ) else 0) =
      if l ≠ c Aᶜ ∧ l ≠ c A then 1 else 0 := by
  let f (x : Ground k) := d (A.erase x)
  have hi := missing_on_block_injective hk ho c d w A ha
  have hc := w.2.1 A ha
  have he : A.image f = ((univ : Finset (Fin (k+1))).erase (c A)).erase (c Aᶜ) := by
    apply eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      have hn := w.2.2 (A.erase x) A (by rw [card_erase_of_mem hx, ha]; omega) ha (erase_subset _ _)
      exact mem_erase.mpr ⟨Ne.symm hn.2, mem_erase.mpr ⟨Ne.symm hn.1, mem_univ _⟩⟩
    · rw [card_image_of_injOn hi, card_erase_of_mem (mem_erase.mpr ⟨Ne.symm hc, mem_univ _⟩),
        card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, ha]; omega
  calc
    _ = ∑ y ∈ A.image f, (if y = l then (1 : ℤ) else 0) := (sum_image hi).symm
    _ = _ := by simp [he, mem_erase]

private theorem sum_trace_weight {k : ℕ} (hk : 3 ≤ k) (ho : Odd (k+1)) (c d : Paint k)
    (w : Witness k c d) (A : Finset (Ground k)) (ha : A.card = k-1) (l : Fin (k+1))
    (j : ℕ) :
    ∑ I ∈ A.powersetCard j, traceWeight c d A I l =
      ((k-1).choose j : ℤ) * (if c A = l then 1 else 0) +
      ((k-2).choose j : ℤ) * (if l ≠ c Aᶜ ∧ l ≠ c A then 1 else 0) := by
  let K := A.powersetCard j
  let v (x : Ground k) : ℤ := if d (A.erase x) = l then 1 else 0
  have external (I : Finset (Ground k)) : ∑ x ∈ A \ I, v x = ∑ x ∈ A, if x ∉ I then v x else 0 := by
    have he : A \ I = A.filter (fun x => x ∉ I) := by ext x; simp [mem_sdiff]
    rw [he, sum_filter]
  have count (x : Ground k) (hx : x ∈ A) : K.filter (fun I => x ∉ I) = (A.erase x).powersetCard j := by
    ext I
    simp only [K,mem_filter,mem_powersetCard,subset_erase]
    tauto
  have sumx (x : Ground k) (hx : x ∈ A) : ∑ I ∈ K, (if x ∉ I then v x else 0) =
      ((k-2).choose j : ℤ) * v x := by
    rw [← sum_filter, count x hx, sum_const, nsmul_eq_mul, card_powersetCard, card_erase_of_mem hx]
    rw [ha, show k-1-1 = k-2 by omega]
  have hdm : ∑ x ∈ A, v x = if l ≠ c Aᶜ ∧ l ≠ c A then (1:ℤ) else 0 :=
    face_label_sum hk ho c d w A ha l
  change (∑ I ∈ K, ((if c A = l then (1:ℤ) else 0) + ∑ x ∈ A \ I, v x)) = _
  simp_rw [external]
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, sum_comm, sum_congr rfl sumx, ← mul_sum, hdm]
  dsimp only [K]; rw [card_powersetCard, ha]

/-- The absolute shell population is determined solely by the distance and the
colors of the center and its complement. This also covers both endpoint layers. -/
theorem unsigned_shell {k : ℕ} (hk : 3 ≤ k) (ho : Odd (k+1)) (c d : Paint k)
    (w : Witness k c d) (A : Finset (Ground k)) (ha : A.card = k-1) (l : Fin (k+1))
    (i : ℕ) (hi : i ≤ k-1) :
    let C : ℤ := (k-1).choose i
    let D : ℤ := (k-2).choose (k-1-i)
    let p : ℤ := (k+1 : ℕ)
    p * ((colorBlocks k c l).filter (fun B => (A ∩ B).card = k-1-i)).card =
      C*C + (-1 : ℤ)^i * (p * (C*(if c A = l then 1 else 0) +
        D*(if l ≠ c Aᶜ ∧ l ≠ c A then 1 else 0)) - C*(i+1)) := by
  let K := A.powersetCard (k-1-i)
  let N (I : Finset (Ground k)) := (((colorBlocks k c l).filter (fun B => A ∩ B = I)).card : ℤ)
  let p : ℤ := (k+1 : ℕ)
  let C : ℤ := (k-1).choose i
  have hcard : (K.card : ℤ) = C := by rw [card_powersetCard, ha, Nat.choose_symm hi]
  have hw := sum_trace_weight hk ho c d w A ha l (k-1-i)
  rw [Nat.choose_symm hi] at hw
  have point (I : Finset (Ground k)) (hI : I ∈ K) : p * N I = C + (-1 : ℤ)^i *
      (p * traceWeight c d A I l - ((i : ℤ)+1)) := by
    obtain ⟨hia, hIc⟩ := mem_powersetCard.mp hI
    have ht := exact_trace_quota hk ho c d w l A I ha hia
    have dd : (A \ I).card = i := by rw [card_sdiff_of_subset hia, ha,hIc]; omega
    simpa only [dd] using ht
  have hsum := sum_congr (s₁ := K) rfl point
  rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_sub_distrib, ← mul_sum,
    sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, hcard, hw] at hsum
  dsimp only
  rw [partition_by_trace]
  exact hsum

/-- The color of the center occurs zero times on its neighbors, the color of its
complement occurs m times, and any other color occurs m−1 times, where m=k−1. -/
theorem neighbor_color_count {k : ℕ} (hk : 3 ≤ k) (ho : Odd (k+1)) (c d : Paint k)
    (w : Witness k c d) (A : Finset (Ground k)) (ha : A.card = k-1) (l : Fin (k+1)) :
    ((colorBlocks k c l).filter (fun B => (A ∩ B).card = k-2)).card =
      if c A = l then 0 else if c Aᶜ = l then k-1 else k-2 := by
  have hs := unsigned_shell hk ho c d w A ha l 1 (by omega)
  dsimp only at hs
  rw [Nat.choose_one_right, show k-1-1 = k-2 by omega, Nat.choose_self, pow_one] at hs
  have hp : ((k+1 : ℕ) : ℤ) ≠ 0 := by omega
  have hm : ((k-1 : ℕ) : ℤ) = (k : ℤ)-1 := by omega
  have hf : ((k-2 : ℕ) : ℤ) = (k : ℤ)-2 := by omega
  apply (Nat.cast_inj (R := ℤ)).mp
  apply mul_left_cancel₀ hp
  rw [hs]
  by_cases h₁ : c A = l <;> by_cases h₂ : c Aᶜ = l
  · exact False.elim (w.2.1 A ha (h₁.trans h₂.symm))
  · simp [h₁, hm]; ring
  · simp [h₁, h₂, hm]; ring
  · simp [h₁, h₂, Ne.symm h₁, Ne.symm h₂, hm, hf]; ring

#print axioms unsigned_shell
#print axioms neighbor_color_count

end Erdos835Links
