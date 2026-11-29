import research.Erdos835.Johnson.TraceQuota

/-! Identify which labels gain an extra block on a trace. -/

namespace Erdos835Links

open Finset
open OMA.R_Erdos835_johnson_chromaticNumber_R2_H1_R1_H1_R1 (missing_is_proper)

/-- The facets of a block are pairwise adjacent in the lower Johnson graph. -/
theorem face_colors_injective {k : ℕ} (hk : 3 ≤ k) (d : Paint k) (hd : ProperFaces d)
    (A : Finset (Ground k)) (ha : A.card = k-1) :
    Set.InjOn (fun x => d (A.erase x)) A := by
  intro x hx y hy he
  by_contra hne
  have hx' : (A.erase x).card = k-2 := by rw [card_erase_of_mem hx, ha]; omega
  have hy' : (A.erase y).card = k-2 := by rw [card_erase_of_mem hy, ha]; omega
  have heq : A.erase x ∩ A.erase y = (A.erase x).erase y := by
    ext a; simp only [mem_inter, mem_erase]; tauto
  apply hd _ _ hx' hy' _ he
  rw [heq, card_erase_of_mem (mem_erase.mpr ⟨Ne.symm hne, hy⟩), hx']; omega

/-- The missing labels of the faces of one block are pairwise distinct. -/
theorem missing_on_block_injective {k : ℕ} (hk : 3 ≤ k) (ho : Odd (k+1)) (c d : Paint k)
    (w : Witness k c d) (A : Finset (Ground k)) (ha : A.card = k-1) :
    Set.InjOn (fun x => d (A.erase x)) A :=
  face_colors_injective hk d
    (missing_is_proper hk ho c d w.1 (fun T S ht hs hsub => (w.2.2 T S ht hs hsub).1)) A ha

private theorem avoids_center {k : ℕ} (hk : 3 ≤ k) (c d : Paint k) (w : Witness k c d)
    (A : Finset (Ground k)) (ha : A.card = k-1) (x : Ground k) (hx : x ∈ A) :
    c A ≠ d (A.erase x) ∧ c Aᶜ ≠ d (A.erase x) :=
  w.2.2 _ _ (by rw [card_erase_of_mem hx, ha]; omega) ha (erase_subset _ _)

def traceLabels {k : ℕ} (c d : Paint k) (A I : Finset (Ground k)) : Finset (Fin (k+1)) :=
  insert (c A) ((A \ I).image (fun x => d (A.erase x)))

/-- A trace with u deleted points has exactly u+1 distinguished colors. -/
theorem trace_labels_card {k : ℕ} (hk : 3 ≤ k) (ho : Odd (k+1)) (c d : Paint k)
    (w : Witness k c d) (A I : Finset (Ground k)) (ha : A.card = k-1) :
    (traceLabels c d A I).card = (A \ I).card+1 := by
  have hn : c A ∉ (A \ I).image (fun x => d (A.erase x)) := by
    rintro h; obtain ⟨x,hx,he⟩ := mem_image.mp h
    exact (avoids_center hk c d w A ha x (mem_sdiff.mp hx).1).1 he.symm
  have hi : Set.InjOn (fun x => d (A.erase x)) (A \ I : Finset _) := fun _ hx _ hy =>
    missing_on_block_injective hk ho c d w A ha (mem_sdiff.mp hx).1 (mem_sdiff.mp hy).1
  rw [traceLabels, card_insert_of_notMem hn, card_image_of_injOn hi]

/-- The weight in the exact quota is one on those labels and zero elsewhere. -/
theorem trace_weight_indicator {k : ℕ} (hk : 3 ≤ k) (ho : Odd (k+1)) (c d : Paint k)
    (w : Witness k c d) (A I : Finset (Ground k)) (ha : A.card = k-1) (l : Fin (k+1)) :
    traceWeight c d A I l = if l ∈ traceLabels c d A I then 1 else 0 := by
  let E := A \ I
  let L := E.image (fun x => d (A.erase x))
  have hj : Set.InjOn (fun x => d (A.erase x)) E := fun _ hx _ hy =>
    missing_on_block_injective hk ho c d w A ha (mem_sdiff.mp hx).1 (mem_sdiff.mp hy).1
  have eq : ∑ x ∈ E, (if d (A.erase x) = l then (1 : ℤ) else 0) = if l ∈ L then 1 else 0 := by
    calc
      _ = ∑ t ∈ L, (if t = l then (1 : ℤ) else 0) := (sum_image hj).symm
      _ = _ := by simp
  change (if c A = l then (1 : ℤ) else 0) + (∑ x ∈ E, _) = if l ∈ insert (c A) L then 1 else 0
  rw [eq]
  by_cases he : c A = l
  · have hn : l ∉ L := by
      rintro hm; obtain ⟨x,hx,hx'⟩ := mem_image.mp hm
      exact (avoids_center hk c d w A ha x (mem_sdiff.mp hx).1).1 (he.trans hx'.symm)
    simp [he, hn]
  · simp [he, Ne.symm he]

/-- An individual trace population is determined by its size and the membership bit. -/
theorem trace_quota_indicator {k : ℕ} (hk : 3 ≤ k) (ho : Odd (k+1)) (c d : Paint k)
    (w : Witness k c d) (A I : Finset (Ground k)) (ha : A.card = k-1) (hi : I ⊆ A) (l : Fin (k+1)) :
    ((k+1 : ℕ) : ℤ) * ((colorBlocks k c l).filter (fun B => A ∩ B = I)).card =
      ((k-1).choose (A \ I).card : ℤ) + (-1 : ℤ)^(A \ I).card *
        ((if l ∈ traceLabels c d A I then ((k+1 : ℕ) : ℤ) else 0) - ((A \ I).card + 1)) := by
  rw [exact_trace_quota hk ho c d w l A I ha hi, trace_weight_indicator hk ho c d w A I ha l]
  split <;> simp

#print axioms missing_on_block_injective
#print axioms trace_labels_card
#print axioms trace_weight_indicator
#print axioms trace_quota_indicator

end Erdos835Links
