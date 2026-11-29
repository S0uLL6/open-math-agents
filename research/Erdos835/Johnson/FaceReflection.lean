import research.Erdos835.Johnson.Antipodes

/-! The two vacant face colors agree at complementary blocks even before
trying to orient the flag graph. -/

namespace Erdos835Links

open Finset
open OMA.R_Erdos835_erdos_835_variants_johnson_R2_H1_R1_H1_R1
  (alternating_counts proper_counts top_count)

private theorem as_facet {α : Type*} [DecidableEq α] {r : ℕ} {T A : Finset α}
    (hT : T.card = r) (hA : A.card = r+1) (hsub : T ⊆ A) :
    ∃ x ∈ A, A.erase x = T := by
  obtain ⟨x,hx,hins⟩ := exists_insert hsub (by omega)
  exact ⟨x, hins ▸ mem_insert_self _ _, by rw [← hins, erase_insert hx]⟩

private theorem facet_sum {α : Type*} [DecidableEq α] {r : ℕ} {F : Finset (Finset α)}
    (hF : ∀ B ∈ F, B.card = r) (A : Finset α) (hA : A.card = r+1) :
    ∑ x ∈ A, (if A.erase x ∈ F then (1 : ℤ) else 0) = ((F.filter (· ⊆ A)).card : ℤ) := by
  let P := A.filter (fun x => A.erase x ∈ F)
  have hmap : P.image (fun x => A.erase x) = F.filter (· ⊆ A) := by
    ext B
    constructor
    · intro hb
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
      exact mem_filter.mpr ⟨(mem_filter.mp hx).2, erase_subset _ _⟩
    · intro hb
      obtain ⟨hf,hsub⟩ := mem_filter.mp hb
      obtain ⟨x,hx,he⟩ := as_facet (hF B hf) hA hsub
      exact mem_image.mpr ⟨x,mem_filter.mpr ⟨hx, he ▸ hf⟩,he⟩
  have inj : Set.InjOn (fun x => A.erase x) P := by
    intro x hx y _ he
    by_contra hn
    have hm : x ∈ A.erase y := mem_erase.mpr ⟨hn,(mem_filter.mp hx).1⟩
    change A.erase x = A.erase y at he
    exact (notMem_erase x A) (he.symm ▸ hm)
  rw [← hmap, card_image_of_injOn inj, ← sum_filter]
  simp [P]

/-- At a center one rank above the blocks, all proper moments of the two
families cancel. The first surviving rank has the indicated reflection sign. -/
theorem trade_facet_reflection {α : Type*} [Fintype α] [DecidableEq α] {r : ℕ}
    {F G : Finset (Finset α)} (hF : ∀ B ∈ F, B.card = r) (hG : ∀ B ∈ G, B.card = r)
    (balance : ∀ T : Finset α, T.card = r-1 →
      (F.filter (T ⊆ ·)).card = (G.filter (T ⊆ ·)).card)
    (A : Finset α) (hA : A.card = r+1) :
    ((F.filter (· ⊆ Aᶜ)).card : ℤ) - (G.filter (· ⊆ Aᶜ)).card =
      (-1 : ℤ)^r * (((F.filter (· ⊆ A)).card : ℤ) - (G.filter (· ⊆ A)).card) := by
  have disj (P : Finset (Finset α)) :
      P.filter (fun B => A ∩ B = ∅) = P.filter (· ⊆ Aᶜ) := by
    ext B
    simp only [mem_filter]
    refine and_congr_right fun _ => ⟨fun hh x hx => mem_compl.mpr (fun ha => ?_), fun sub => ?_⟩
    · have hi : x ∈ A ∩ B := mem_inter.mpr ⟨ha,hx⟩
      simp [hh] at hi
    · apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact (mem_compl.mp (sub (mem_inter.mp hx).2)) (mem_inter.mp hx).1
  have mob (P : Finset (Finset α)) := alternating_counts P A ∅ (empty_subset _)
  simp only [sdiff_empty, empty_union, disj] at mob
  let term (J : Finset α) := (-1 : ℤ)^J.card *
    (((F.filter (J ⊆ ·)).card : ℤ) - (G.filter (J ⊆ ·)).card)
  have lower (J : Finset α) (_ : J ⊆ A) (hj : J.card+1 < A.card) : term J = 0 := by
    simp only [term, proper_counts hF hG balance J (by omega), sub_self, mul_zero]
  have emptyTop (P : Finset (Finset α)) (rank : ∀ B ∈ P, B.card = r) : P.filter (A ⊆ ·) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro B hb
    have h₁ := card_le_card (mem_filter.mp hb).2
    have h₂ := rank B (mem_filter.mp hb).1
    omega
  have top : term A = 0 := by simp [term, emptyTop F hF, emptyTop G hG]
  have near (x : α) (hx : x ∈ A) :
      term (A.erase x) = (-1 : ℤ)^r * ((if A.erase x ∈ F then 1 else 0) -
        (if A.erase x ∈ G then 1 else 0)) := by
    have h : (A.erase x).card = r := by rw [card_erase_of_mem hx,hA]; omega
    dsimp only [term]
    rw [h,top_count hF h,top_count hG h]
  rw [← mob F, ← mob G, ← sum_sub_distrib]
  simp only [← mul_sub]
  change ∑ J ∈ A.powerset, term J = _
  rw [two_top_ranks A term lower, top, zero_add, sum_congr rfl near, ← mul_sum,
    sum_sub_distrib, facet_sum hF A hA, facet_sum hG A hA]

def faceBlocks {k : ℕ} (d : Paint k) (l : Fin (k+1)) : Finset (Finset (Ground k)) :=
  ((univ : Finset (Ground k)).powersetCard (k-2)).filter (fun T => d T = l)

@[simp] theorem mem_faceBlocks {k : ℕ} (d : Paint k) (l : Fin (k+1)) (T : Finset (Ground k)) :
    T ∈ faceBlocks d l ↔ T.card = k-2 ∧ d T = l := by
  simp [faceBlocks, mem_powersetCard]

private theorem proper_faces_cover {k : ℕ} (hk : 3 ≤ k) (d : Paint k) (hd : ProperFaces d)
    (l : Fin (k+1)) (R : Finset (Ground k)) (hR : R.card = k-3) :
    ((faceBlocks d l).filter (R ⊆ ·)).card = 1 := by
  obtain ⟨u,hu⟩ := (proper_face_row hk d hd R hR).surjective l
  have uf : u.val ∉ R := mem_compl.mp u.property
  refine card_eq_one.mpr ⟨insert u.val R, eq_singleton_iff_unique_mem.mpr ⟨?_,?_⟩⟩
  · exact mem_filter.mpr ⟨(mem_faceBlocks _ _ _).mpr
      ⟨by rw [card_insert_of_notMem uf,hR]; omega,hu⟩,subset_insert _ _⟩
  · intro B hb
    obtain ⟨hbf,hsub⟩ := mem_filter.mp hb
    obtain ⟨rank,col⟩ := (mem_faceBlocks _ _ _).mp hbf
    obtain ⟨x,hx,he⟩ := exists_insert hsub (by omega)
    let v : Outside R := ⟨x,mem_compl.mpr hx⟩
    have hv : v = u := (proper_face_row hk d hd R hR).injective ((he ▸ col).trans hu.symm)
    exact he.symm.trans (congrArg (fun a : Outside R => insert a.val R) hv)

theorem proper_faces_inside {k : ℕ} (hk : 3 ≤ k) (d : Paint k) (hd : ProperFaces d)
    (l : Fin (k+1)) (A : Finset (Ground k)) (hA : A.card = k-1) :
    ((faceBlocks d l).filter (· ⊆ A)).card = if l ∈ vacancies d A then 0 else 1 := by
  have hr : A.card = k-2+1 := by omega
  have h := facet_sum (F := faceBlocks d l) (fun B hb => ((mem_faceBlocks d l B).mp hb).1) A hr
  have same (x) (hx : x ∈ A) : (if A.erase x ∈ faceBlocks d l then (1 : ℤ) else 0) =
      if d (A.erase x) = l then 1 else 0 := by
    have hh : (A.erase x).card = k-2 := by rw [card_erase_of_mem hx,hA]; omega
    simp [hh]
  rw [sum_congr rfl same] at h
  have changeVars : ∑ x ∈ A, (if d (A.erase x) = l then (1 : ℤ) else 0) =
      ∑ j ∈ A.image (fun x => d (A.erase x)), (if j = l then 1 else 0) :=
    (sum_image (f := fun j => if j = l then (1 : ℤ) else 0) (face_colors_injective hk d hd A hA)).symm
  rw [changeVars] at h
  apply (Nat.cast_inj (R := ℤ)).mp
  rw [← h]
  by_cases hl : l ∈ A.image (fun x => d (A.erase x)) <;> simp [vacancies,hl]

/-- All lower-layer face colors occur equally often. -/
theorem proper_face_volume {k : ℕ} (hk : 3 ≤ k) (d : Paint k) (hd : ProperFaces d)
    (l : Fin (k+1)) : (k+1) * (faceBlocks d l).card = (2*k-2).choose (k-2) := by
  let U := (univ : Finset (Ground k)).powersetCard (k-2)
  have ht := sum_card_fiberwise_eq_card_filter U (univ : Finset (Fin (k+1))) d
  have total : ∑ j : Fin (k+1), (faceBlocks d j).card = (2*k-2).choose (k-2) := by
    simpa [faceBlocks,U,Ground] using ht
  have same (j : Fin (k+1)) : (faceBlocks d j).card = (faceBlocks d l).card := by
    have hc (R : Finset (Ground k)) (hr : R.card = k-2-1) :
        ((faceBlocks d j).filter (R ⊆ ·)).card = ((faceBlocks d l).filter (R ⊆ ·)).card :=
      (proper_faces_cover hk d hd j R (by omega)).trans (proper_faces_cover hk d hd l R (by omega)).symm
    have h := proper_counts
      (fun B (hb : B ∈ faceBlocks d j) => ((mem_faceBlocks d j B).mp hb).1)
      (fun B (hb : B ∈ faceBlocks d l) => ((mem_faceBlocks d l B).mp hb).1)
      hc ∅ (by simp; omega)
    simpa using h
  rw [← total, sum_const_nat (fun j _ => same j), card_univ, Fintype.card_fin]

/-- Every proper face coloring, whether liftable or not, has precisely the
same vacant labels at opposite middle blocks in the registered parity. -/
theorem proper_vacancies_complement {k : ℕ} (hk : 3 ≤ k) (ho : Odd (k+1))
    (d : Paint k) (hd : ProperFaces d) (A : Finset (Ground k)) (hA : A.card = k-1) :
    vacancies d Aᶜ = vacancies d A := by
  have forward (B : Finset (Ground k)) (hB : B.card = k-1) :
      vacancies d B ⊆ vacancies d Bᶜ := by
    have hC : Bᶜ.card = k-1 := by rw [card_compl,Fintype.card_fin,hB]; omega
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < B.card by omega)
    let b := d (B.erase x)
    have used : b ∉ vacancies d B := by
      intro h
      exact (mem_compl.mp h) (mem_image.mpr ⟨x,hx,rfl⟩)
    intro a ha
    by_contra han
    have cov (T : Finset (Ground k)) (hT : T.card = k-2-1) :
        ((faceBlocks d a).filter (T ⊆ ·)).card = ((faceBlocks d b).filter (T ⊆ ·)).card :=
      (proper_faces_cover hk d hd a T (by omega)).trans (proper_faces_cover hk d hd b T (by omega)).symm
    have even : Even (k-2) := by obtain ⟨n,hn⟩ := ho; exact ⟨n-1,by omega⟩
    have h := trade_facet_reflection (F := faceBlocks d a) (G := faceBlocks d b)
      (fun T ht => ((mem_faceBlocks d a T).mp ht).1) (fun T ht => ((mem_faceBlocks d b T).mp ht).1)
      cov B (by omega)
    simp only [proper_faces_inside hk d hd _ B hB,proper_faces_inside hk d hd _ Bᶜ hC,
      even.neg_one_pow, if_pos ha, if_neg han, if_neg used, one_mul] at h
    split_ifs at h <;> omega
  have hC : Aᶜ.card = k-1 := by rw [card_compl,Fintype.card_fin,hA]; omega
  exact (show vacancies d Aᶜ ⊆ vacancies d A by simpa only [compl_compl] using forward Aᶜ hC).antisymm
    (forward A hA)

#print axioms trade_facet_reflection
#print axioms proper_vacancies_complement
#print axioms proper_face_volume

end Erdos835Links
