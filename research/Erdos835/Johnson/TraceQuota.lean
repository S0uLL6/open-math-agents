import research.Erdos835.Johnson.Spectrum
import OMAReductions.R_Erdos835_johnson_chromaticNumber_R2_H1_R1
import Mathlib.Tactic.Ring

/-! The unsigned color difference on every exact trace, including the individual
missing colors of the faces of the center. -/

namespace Erdos835Links

open Finset
open OMA.R_Erdos835_erdos_835_variants_johnson_R2_H1_R1_H1_R1 (alternating_counts top_count)

/-- Only the full set and its one-point deletions contribute to this sum. -/
theorem two_top_ranks {α : Type*} [DecidableEq α] (E : Finset α) (f : Finset α → ℤ)
    (zero : ∀ J ⊆ E, J.card+1 < E.card → f J = 0) :
    ∑ J ∈ E.powerset, f J = f E + ∑ x ∈ E, f (E.erase x) := by
  let V := E.image (fun x => E.erase x)
  have proper (x) (hx : x ∈ E) : E.erase x ≠ E := by
    intro he; have hn := notMem_erase x E; rw [he] at hn; exact hn hx
  have noTop : E ∉ V := by rintro hm; obtain ⟨x,hx,he⟩ := mem_image.mp hm; exact proper x hx he
  have inj : Set.InjOn (fun x => E.erase x) E := by
    intro x hx y _ he
    by_contra hne
    have hm : x ∈ E.erase y := mem_erase.mpr ⟨hne, hx⟩
    change E.erase x = E.erase y at he
    rw [← he] at hm
    exact (notMem_erase x E) hm
  have sub : insert E V ⊆ E.powerset := by
    intro J hJ; rcases mem_insert.mp hJ with rfl | hj
    · exact mem_powerset.mpr Subset.rfl
    · obtain ⟨x, _, rfl⟩ := mem_image.mp hj; exact mem_powerset.mpr (erase_subset _ _)
  rw [← sum_subset sub (fun J hj hn => ?_), sum_insert noTop, sum_image inj]
  have hJ := mem_powerset.mp hj
  apply zero J hJ
  have hne : J ≠ E := fun he => hn (he ▸ mem_insert_self _ _)
  have hlt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hJ,hne⟩)
  by_contra! hbad
  obtain ⟨x,hx,he⟩ := exists_insert hJ (by omega)
  have hxE : x ∈ E := he ▸ mem_insert_self _ _
  have hJE : E.erase x = J := by rw [← he, erase_insert hx]
  exact hn (mem_insert_of_mem (mem_image.mpr ⟨x, hxE, hJE⟩))

/-- Integer indicator difference of two labels at one color. -/
def delta {n : ℕ} (v a b : Fin n) : ℤ :=
  (if v = a then 1 else 0) - (if v = b then 1 else 0)

/-- Counts for two actual colors on an exact intersection differ by the sign
and the colors attached to the center and its specified codimension-one faces. -/
theorem trace_color_difference {k : ℕ} (hk : 3 ≤ k) (ho : Odd (k+1)) (c d : Paint k)
    (w : Witness k c d) (a b : Fin (k+1)) (A I : Finset (Ground k)) (ha : A.card = k-1)
    (hi : I ⊆ A) :
    (((colorBlocks k c a).filter (fun B => A ∩ B = I)).card : ℤ) -
      ((colorBlocks k c b).filter (fun B => A ∩ B = I)).card =
      (-1 : ℤ)^(A \ I).card * (delta (c A) a b + ∑ x ∈ A \ I, delta (d (A.erase x)) a b) := by
  let E := A \ I
  let F := colorBlocks k c a
  let G := colorBlocks k c b
  let f (J : Finset (Ground k)) := (-1 : ℤ)^J.card *
    (((F.filter ((I ∪ J) ⊆ ·)).card : ℤ) - (G.filter ((I ∪ J) ⊆ ·)).card)
  have merge : I ∪ E = A := union_sdiff_of_subset hi
  have ecard := card_sdiff_add_card_eq_card hi
  have vanish (J : Finset (Ground k)) (hJ : J ⊆ E) (hlt : J.card+1 < E.card) : f J = 0 := by
    have dis : Disjoint I J := disjoint_left.mpr fun _ hx hJx => (mem_sdiff.mp (hJ hJx)).2 hx
    have hcard : (I ∪ J).card ≤ k-3 := by
      rw [card_union_of_disjoint dis]
      change J.card + 1 < (A \ I).card at hlt
      omega
    simp only [f, F, G, lower_color_counts hk ho c d w a b (I ∪ J) hcard, sub_self, mul_zero]
  have top : f E = (-1 : ℤ)^E.card * delta (c A) a b := by
    simp only [f, F, G, merge, top_count (fun B h => ((mem_colorBlocks c a B).mp h).1) ha,
      top_count (fun B h => ((mem_colorBlocks c b B).mp h).1) ha, mem_colorBlocks, ha, true_and, delta]
  have links := links_of_witness hk c d w
  have near (x : Ground k) (hx : x ∈ E) : f (E.erase x) = (-1 : ℤ)^E.card * delta (d (A.erase x)) a b := by
    obtain ⟨hxa,hxi⟩ := mem_sdiff.mp (show x ∈ A \ I from hx)
    have heq : I ∪ E.erase x = A.erase x := by
      ext y
      simp only [E, mem_union, mem_erase, mem_sdiff]
      have hI : y ∈ I → y ∈ A := fun hy => hi hy
      have hN : y ∈ I → y ≠ x := fun hy he => hxi (he ▸ hy)
      tauto
    have hA : (A.erase x).card = k-2 := by rw [card_erase_of_mem hxa,ha]; omega
    have hdiff : ((F.filter ((A.erase x) ⊆ ·)).card : ℤ) - (G.filter ((A.erase x) ⊆ ·)).card =
        -delta (d (A.erase x)) a b := by
      rw [show F = colorBlocks k c a from rfl, show G = colorBlocks k c b from rfl,
        face_color_count hk c d (fun R hR => (links R hR).leftRow) _ hA,
        face_color_count hk c d (fun R hR => (links R hR).leftRow) _ hA]
      by_cases h1 : a = d (A.erase x) <;> by_cases h2 : b = d (A.erase x) <;>
        simp [delta, h1, h2, eq_comm]
    have hpred : (E.erase x).card + 1 = E.card := card_erase_add_one hx
    dsimp only [f]
    rw [heq, hdiff, ← hpred, pow_succ]
    ring
  change ((F.filter (fun B => A ∩ B = I)).card : ℤ) - (G.filter (fun B => A ∩ B = I)).card = _
  rw [← alternating_counts F A I hi, ← alternating_counts G A I hi, ← sum_sub_distrib]
  simp only [← mul_sub]
  change ∑ J ∈ E.powerset, f J = _
  rw [two_top_ranks E f vanish, top, sum_congr rfl near, ← mul_sum, ← mul_add]

/-- The center label and the missing labels on the faces indexed by the deleted points. -/
def traceWeight {k : ℕ} (c d : Paint k) (A I : Finset (Ground k)) (l : Fin (k+1)) : ℤ :=
  (if c A = l then 1 else 0) + ∑ x ∈ A \ I, (if d (A.erase x) = l then 1 else 0)

private theorem ground_trace_total {n m : ℕ} (h : n = 2*m) (A I : Finset (Fin n))
    (ha : A.card = m) (hi : I ⊆ A) :
    ((univ : Finset (Finset (Fin n))).filter (fun B => B.card = m ∧ A ∩ B = I)).card =
      m.choose (m-I.card) := by
  subst n
  exact OMA.R_Erdos835_johnson_chromaticNumber_R2_H1_R1.trace_size ha hi

/-- The exact population of each individual color in every exact trace fiber. -/
theorem exact_trace_quota {k : ℕ} (hk : 3 ≤ k) (ho : Odd (k+1)) (c d : Paint k)
    (w : Witness k c d) (l : Fin (k+1)) (A I : Finset (Ground k)) (ha : A.card = k-1) (hi : I ⊆ A) :
    ((k+1 : ℕ) : ℤ) * ((colorBlocks k c l).filter (fun B => A ∩ B = I)).card =
      ((k-1).choose (A \ I).card : ℤ) + (-1 : ℤ)^(A \ I).card *
        (((k+1 : ℕ) : ℤ) * traceWeight c d A I l - ((A \ I).card + 1)) := by
  let E := A \ I
  let N (j : Fin (k+1)) := (((colorBlocks k c j).filter (fun B => A ∩ B = I)).card : ℤ)
  let W := traceWeight c d A I
  let U := (univ : Finset (Finset (Ground k))).filter (fun B => B.card = k-1 ∧ A ∩ B = I)
  have hf (j : Fin (k+1)) : U.filter (fun B => c B = j) = (colorBlocks k c j).filter (fun B => A ∩ B = I) := by
    ext B
    simp only [U, mem_filter, mem_univ, true_and, mem_colorBlocks]
    tauto
  have hu := ground_trace_total (n := 2*k-2) (m := k-1) (by omega) A I ha hi
  have hu' : U.card = (k-1).choose E.card := by
    rw [show E.card = k-1-I.card by rw [card_sdiff_of_subset hi, ha]]
    exact hu
  have hN : ∑ j : Fin (k+1), N j = ((k-1).choose E.card : ℤ) := by
    have hsum := sum_card_fiberwise_eq_card_filter U (univ : Finset (Fin (k+1))) c
    simp only [hf, mem_univ, filter_true, hu'] at hsum
    dsimp only [N]
    exact_mod_cast hsum
  have hW : ∑ j : Fin (k+1), W j = (E.card : ℤ)+1 := by
    unfold W traceWeight
    rw [sum_add_distrib, sum_comm]
    simp [E, add_comm]
  have diff (j : Fin (k+1)) : N l - N j = (-1 : ℤ)^E.card * (W l - W j) := by
    rw [show N l - N j = _ from trace_color_difference hk ho c d w l j A I ha hi]
    congr 1
    unfold W traceWeight delta
    rw [sum_sub_distrib]
    ring
  have hs : ∑ j : Fin (k+1), (N l - N j) = ∑ j : Fin (k+1), (-1 : ℤ)^E.card * (W l - W j) :=
    sum_congr rfl (fun j _ => diff j)
  rw [sum_sub_distrib, ← mul_sum, sum_sub_distrib, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul,
    card_univ, Fintype.card_fin, hN, hW] at hs
  change ((k+1 : ℕ) : ℤ) * N l = ((k-1).choose E.card : ℤ) + (-1 : ℤ)^E.card *
    (((k+1 : ℕ) : ℤ) * W l - ((E.card : ℤ)+1))
  omega

#print axioms trace_color_difference
#print axioms exact_trace_quota

end Erdos835Links
