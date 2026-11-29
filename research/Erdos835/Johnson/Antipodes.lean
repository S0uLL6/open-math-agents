import research.Erdos835.Johnson.EdgeFlags

/-! At middle rank, the ordinary Johnson constraints already force the
antipodal sides of every flag. -/

namespace Erdos835Links

open Finset
open OMA.R_Erdos835_erdos_835_variants_johnson_R2_H1_R1_H1_R1
    (trade_trace top_count steiner_trade_size)
open OMA.R_Erdos835_johnson_chromaticNumber_R2_H1_R1_H1_R1 (missing_is_proper)

section Trade

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- At middle rank the only block disjoint from A is Aᶜ. -/
private theorem disjoint_layer {m : ℕ} (ground : Fintype.card α = 2*m)
    {F : Finset (Finset α)} (hF : ∀ B ∈ F, B.card = m) (A : Finset α) (hA : A.card = m) :
    (((F.filter (fun B => A ∩ B = ∅)).card : ℤ)) = if Aᶜ ∈ F then 1 else 0 := by
  have hC : Aᶜ.card = m := by rw [card_compl, ground, hA]; omega
  have eqFilter : F.filter (fun B => A ∩ B = ∅) = F.filter (Aᶜ ⊆ ·) := by
    ext B
    simp only [mem_filter]
    refine and_congr_right fun hb => ⟨fun he => ?_, fun hsub => ?_⟩
    · have sub : B ⊆ Aᶜ := by
        intro x hx
        apply mem_compl.mpr
        intro hxa
        have hmem : x ∈ A ∩ B := mem_inter.mpr ⟨hxa,hx⟩
        simp [he] at hmem
      exact (eq_of_subset_of_card_le sub (by rw [hF B hb,hC])).symm.subset
    · have he := eq_of_subset_of_card_le hsub (by rw [hF B hb,hC])
      rw [← he]
      simp
  rw [eqFilter, top_count hF hC]

/-- Complement acts on a signed middle-layer trade with sign (−1)^m. -/
theorem trade_antipodal_sign {m : ℕ} (ground : Fintype.card α = 2*m)
    {F G : Finset (Finset α)} (hF : ∀ B ∈ F, B.card = m) (hG : ∀ B ∈ G, B.card = m)
    (balance : ∀ T : Finset α, T.card = m-1 →
      (F.filter (T ⊆ ·)).card = (G.filter (T ⊆ ·)).card) (A : Finset α) (hA : A.card = m) :
    (if Aᶜ ∈ F then (1 : ℤ) else 0) - (if Aᶜ ∈ G then 1 else 0) =
      (-1 : ℤ)^m * ((if A ∈ F then 1 else 0) - (if A ∈ G then 1 else 0)) := by
  have h := trade_trace hF hG balance A ∅ hA (empty_subset _)
  simpa only [disjoint_layer ground hF A hA, disjoint_layer ground hG A hA,
    card_empty, Nat.sub_zero] using h

end Trade

def ProperBlocks {k : ℕ} (f : Paint k) : Prop :=
  ∀ A B, A.card = k-1 → B.card = k-1 → (A ∩ B).card + 1 = k-1 → f A ≠ f B

def AvoidsFace {k : ℕ} (f d : Paint k) : Prop :=
  ∀ T A, T.card = k-2 → A.card = k-1 → T ⊆ A → f A ≠ d T

/-- Two disjoint proper choices from the same face lists must be each other's
antipodal colors when the middle rank is odd. -/
theorem proper_choices_are_antipodal {k : ℕ} (hk : 3 ≤ k) (ho : Odd (k+1))
    (f g d : Paint k) (hf : ProperBlocks f) (hg : ProperBlocks g)
    (mf : AvoidsFace f d) (mg : AvoidsFace g d)
    (sep : ∀ A, A.card = k-1 → f A ≠ g A) (A : Finset (Ground k)) (hA : A.card = k-1) :
    g A = f Aᶜ := by
  let l := g A
  let F := colorBlocks k f l
  let G := colorBlocks k g l
  have eqFaces (T : Finset (Ground k)) (ht : T.card = k-1-1) :
      (F.filter (T ⊆ ·)).card = (G.filter (T ⊆ ·)).card := by
    have hh : T.card = k-2 := by omega
    exact (face_color_count hk f d (table_row hk f d hf mf) T hh l).trans
      (face_color_count hk g d (table_row hk g d hg mg) T hh l).symm
  have gr : Fintype.card (Ground k) = 2*(k-1) := by rw [Fintype.card_fin]; omega
  have hc : Aᶜ.card = k-1 := by rw [card_compl, gr,hA]; omega
  have hm : Odd (k-1) := by obtain ⟨n,hn⟩ := ho; exact ⟨n-1, by omega⟩
  have h := trade_antipodal_sign gr (F := F) (G := G)
    (fun B hb => ((mem_colorBlocks f l B).mp hb).1) (fun B hb => ((mem_colorBlocks g l B).mp hb).1)
    eqFaces A hA
  by_contra contra
  simp only [F, G, mem_colorBlocks, hA, hc, true_and, l, Ne.symm contra, sep A hA,
    hm.neg_one_pow, if_false, if_true] at h
  split_ifs at h <;> omega

/-- This graph has the internal flag edges and ordinary Johnson edges only. -/
structure OrdinaryFlags {k : ℕ} (d : Paint k) (s : Finset (Ground k) → Fin (k+1) → Bool) : Prop where
  within : ∀ A, A.card = k-1 → ∀ x ∈ vacancies d A, ∀ y ∈ vacancies d A, x ≠ y → s A x ≠ s A y
  across : ∀ A B, A.card = k-1 → B.card = k-1 → (A ∩ B).card + 1 = k-1 →
    ∀ x ∈ vacancies d A, x ∈ vacancies d B → s A x ≠ s B x

/-- Every proper lower-layer coloring has exactly two available labels on each block. -/
theorem proper_has_two_vacancies {k : ℕ} (hk : 3 ≤ k) (d : Paint k) (hd : ProperFaces d)
    (A : Finset (Ground k)) (hA : A.card = k-1) : (vacancies d A).card = 2 := by
  rw [vacancies, card_compl, card_image_of_injOn (face_colors_injective hk d hd A hA),
    Fintype.card_fin, hA]
  omega

/-- Each individual bipartition of the ordinary flags fixes the actual color
on one side and the antipodal color on the other. -/
theorem realize_ordinary_flags {k : ℕ} (hk : 3 ≤ k) (ho : Odd (k+1)) (d : Paint k)
    (hd : ProperFaces d) (s : Finset (Ground k) → Fin (k+1) → Bool) (hs : OrdinaryFlags d s) :
    ∃ c : Paint k, Witness k c d ∧ ∀ A, A.card = k-1 →
      s A (c A) = true ∧ s A (c Aᶜ) = false := by
  classical
  have pick (A : Finset (Ground k)) (hA : A.card = k-1) (b : Bool) :
      ∃ l ∈ vacancies d A, s A l = b := by
    obtain ⟨u,v,huv,he⟩ := card_eq_two.mp (proper_has_two_vacancies hk d hd A hA)
    have hu : u ∈ vacancies d A := by simp [he]
    have hv : v ∈ vacancies d A := by simp [he]
    have diff := hs.within A hA u hu v hv huv
    by_cases eq : s A u = b
    · exact ⟨u,hu,eq⟩
    · exact ⟨v,hv, by cases h₁ : s A u <;> cases h₂ : s A v <;> cases b <;> simp_all⟩
  let f (b : Bool) : Paint k := fun A =>
    if hA : A.card = k-1 then (pick A hA b).choose else 0
  have chosen (b : Bool) (A : Finset (Ground k)) (hA : A.card = k-1) :
      f b A ∈ vacancies d A ∧ s A (f b A) = b := by
    simpa only [f, dif_pos hA] using (pick A hA b).choose_spec
  have proper (b : Bool) : ProperBlocks (f b) := by
    intro A B hA hB he heq
    have p := chosen b A hA
    have q := chosen b B hB
    rw [← heq] at q
    exact hs.across A B hA hB he (f b A) p.1 q.1 (p.2.trans q.2.symm)
  have miss (b : Bool) : AvoidsFace (f b) d := by
    intro T A hT hA ht he
    obtain ⟨x,hx,hins⟩ := exists_insert ht (by omega)
    have hface : d T ∈ A.image (fun y => d (A.erase y)) := by
      subst A
      exact mem_image.mpr ⟨x, mem_insert_self _ _, by rw [erase_insert hx]⟩
    exact (mem_compl.mp (chosen b A hA).1) (he.symm ▸ hface)
  have sep (A : Finset (Ground k)) (hA : A.card = k-1) : f true A ≠ f false A := by
    intro he
    have ht := (chosen true A hA).2
    rw [he, (chosen false A hA).2] at ht
    contradiction
  have anti := proper_choices_are_antipodal hk ho (f true) (f false) d
    (proper _) (proper _) (miss _) (miss _) sep
  refine ⟨f true, ⟨proper _, fun A hA => (anti A hA) ▸ sep A hA, ?_⟩, ?_⟩
  · intro T A hT hA hsub
    exact ⟨miss true T A hT hA hsub, (anti A hA) ▸ miss false T A hT hA hsub⟩
  · intro A hA
    exact ⟨(chosen true A hA).2, (anti A hA) ▸ (chosen false A hA).2⟩

/-- All ordinary two-colorings already have opposite sides across every
antipodal pair carrying the same flag label. -/
theorem ordinary_antipodal_sides {k : ℕ} (hk : 3 ≤ k) (ho : Odd (k+1)) (d : Paint k)
    (hd : ProperFaces d) (s : Finset (Ground k) → Fin (k+1) → Bool) (hs : OrdinaryFlags d s)
    (A : Finset (Ground k)) (hA : A.card = k-1) (l : Fin (k+1)) (hl : l ∈ vacancies d A) :
    l ∈ vacancies d Aᶜ ∧ s A l ≠ s Aᶜ l := by
  obtain ⟨c,w,hc⟩ := realize_ordinary_flags hk ho d hd s hs
  have hC : Aᶜ.card = k-1 := by rw [card_compl,Fintype.card_fin,hA]; omega
  have p := hc A hA
  have q := hc Aᶜ hC
  rw [compl_compl] at q
  rw [vacancies_eq_pair hk ho c d w A hA, mem_insert, mem_singleton] at hl
  rw [vacancies_eq_pair hk ho c d w Aᶜ hC, compl_compl]
  rcases hl with rfl | rfl <;> simp [p.1,p.2,q.1,q.2]

/-- For a fixed d the complement constraints follow from properness on its
face layer and bipartiteness using only ordinary flag edges. -/
theorem witness_iff_ordinary_flags {k : ℕ} (hk : 3 ≤ k) (ho : Odd (k+1)) (d : Paint k) :
    (∃ c : Paint k, Witness k c d) ↔ ProperFaces d ∧ ∃ s, OrdinaryFlags d s := by
  constructor
  · rintro ⟨c,w⟩
    have hd := missing_is_proper hk ho c d w.1 (fun T S ht hs hsub => (w.2.2 T S ht hs hsub).1)
    obtain ⟨_,s,hs⟩ := (witness_iff_flag_coloring hk ho d).1 ⟨c,w⟩
    exact ⟨hd,s,hs.within,fun A B hA hB he => hs.across A B hA hB (Or.inl he)⟩
  · rintro ⟨hd,s,hs⟩
    obtain ⟨c,w,_⟩ := realize_ordinary_flags hk ho d hd s hs
    exact ⟨c,w⟩

theorem registered_iff_ordinary_obstruction :
    OMA.R_Erdos835_johnson_chromaticNumber_R2_H1_R1_H1_R1.H2 ↔
      ∀ k : ℕ, 16 ≤ k → (k+1).Prime → ∀ d : Paint k, ProperFaces d → ¬ ∃ s, OrdinaryFlags d s := by
  constructor
  · intro h k hk hp d hd hf
    obtain ⟨c,w⟩ := (witness_iff_ordinary_flags (by omega) (hp.odd_of_ne_two (by omega)) d).2 ⟨hd,hf⟩
    exact h k hk hp ⟨c,d,w⟩
  · intro h k hk hp hw
    obtain ⟨c,d,w⟩ := hw
    obtain ⟨hd,hf⟩ := (witness_iff_ordinary_flags (by omega) (hp.odd_of_ne_two (by omega)) d).1 ⟨c,w⟩
    exact h k hk hp d hd hf

#print axioms trade_antipodal_sign
#print axioms proper_choices_are_antipodal
#print axioms proper_has_two_vacancies
#print axioms realize_ordinary_flags
#print axioms ordinary_antipodal_sides
#print axioms witness_iff_ordinary_flags
#print axioms registered_iff_ordinary_obstruction

end Erdos835Links
