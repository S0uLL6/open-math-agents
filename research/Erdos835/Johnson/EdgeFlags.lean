import research.Erdos835.Johnson.TraceColors
import Mathlib.Data.Nat.Prime.Basic

/-! The face colors determine unordered lists on the middle layer. Lifting
those lists to an actual color map is equivalent to a graph two-coloring. -/

namespace Erdos835Links

open Finset

/-- Colors that are missing from all codimension-one faces of a block. -/
def vacancies {k : ℕ} (d : Paint k) (A : Finset (Ground k)) : Finset (Fin (k+1)) :=
  (A.image (fun x => d (A.erase x)))ᶜ

private theorem middle_compl {k : ℕ} (hk : 3 ≤ k) {A : Finset (Ground k)} (hA : A.card = k-1) :
    Aᶜ.card = k-1 := by
  rw [card_compl, Fintype.card_fin, hA]
  omega

theorem vacancies_eq_pair {k : ℕ} (hk : 3 ≤ k) (ho : Odd (k+1)) (c d : Paint k)
    (w : Witness k c d) (A : Finset (Ground k)) (hA : A.card = k-1) :
    vacancies d A = {c A, c Aᶜ} := by
  have sep := w.2.1 A hA
  have two : (vacancies d A).card = 2 := by
    rw [vacancies, card_compl, Fintype.card_fin, card_image_of_injOn
      (missing_on_block_injective hk ho c d w A hA), hA]
    omega
  symm
  apply eq_of_subset_of_card_le _ (by simp [two, sep])
  intro l hl
  rw [vacancies, mem_compl]
  rintro him
  obtain ⟨x,hx,he⟩ := mem_image.mp him
  have hface := w.2.2 (A.erase x) A (by rw [card_erase_of_mem hx, hA]; omega) hA (erase_subset x A)
  simp only [mem_insert, mem_singleton] at hl
  rcases hl with hl | hl
  · exact hface.1 (hl.symm.trans he.symm)
  · exact hface.2 (hl.symm.trans he.symm)

/-- Two blocks are linked if they are consecutive in the Johnson graph or antipodes. -/
def flagLink {k : ℕ} (A B : Finset (Ground k)) : Prop :=
  (A ∩ B).card + 1 = k-1 ∨ B = Aᶜ

/-- A flag is an incidence (A,l) with l in the vacancy list at A. Each listed
constraint requires different Boolean colors at the two incident flags. -/
structure FlagColoring {k : ℕ} (d : Paint k) (s : Finset (Ground k) → Fin (k+1) → Bool) : Prop where
  within : ∀ A, A.card = k-1 → ∀ x ∈ vacancies d A, ∀ y ∈ vacancies d A,
    x ≠ y → s A x ≠ s A y
  across : ∀ A B, A.card = k-1 → B.card = k-1 → flagLink A B →
    ∀ x ∈ vacancies d A, x ∈ vacancies d B → s A x ≠ s B x

private theorem reflected_adj {k : ℕ} (hk : 3 ≤ k) {A B : Finset (Ground k)}
    (hA : A.card = k-1) (hB : B.card = k-1) (hab : (A ∩ B).card + 1 = k-1) :
    (Aᶜ ∩ Bᶜ).card + 1 = k-1 := by
  rw [← compl_union, card_compl, Fintype.card_fin]
  have := card_union_add_card_inter A B
  omega

private theorem side_disagrees {C : Type*} [DecidableEq C] {a b u v x : C}
    (ha : a ≠ u) (hb : b ≠ v) (hx : x = a ∨ x = b) (hy : x = u ∨ x = v) :
    decide (x = a) ≠ decide (x = u) := by
  by_cases hl : x = a <;> by_cases hr : x = u <;> simp_all

/-- Fixed face data lift exactly when their two-element lists agree on
antipodes and the flag graph is bipartite. -/
theorem witness_iff_flag_coloring {k : ℕ} (hk : 3 ≤ k) (ho : Odd (k+1)) (d : Paint k) :
    (∃ c : Paint k, Witness k c d) ↔
      (∀ A : Finset (Ground k), A.card = k-1 →
        (vacancies d A).card = 2 ∧ vacancies d Aᶜ = vacancies d A) ∧
      ∃ s, FlagColoring d s := by
  classical
  constructor
  · rintro ⟨c,w⟩
    have lists := vacancies_eq_pair hk ho c d w
    refine ⟨?_, fun A l => decide (l = c A), ?_, ?_⟩
    · intro A hA
      rw [lists A hA, lists Aᶜ (middle_compl hk hA), compl_compl]
      exact ⟨by simp [w.2.1 A hA], pair_comm _ _⟩
    · intro A hA x hx y hy hxy
      rw [lists A hA] at hx hy
      simp only [mem_insert, mem_singleton] at hx hy
      by_cases h : x = c A <;> by_cases h' : y = c A <;> simp_all
    · intro A B hA hB hlink x hx hy
      rw [lists A hA] at hx
      rw [lists B hB] at hy
      simp only [mem_insert, mem_singleton] at hx hy
      apply side_disagrees _ _ hx hy
      · rcases hlink with he | rfl
        · exact w.1 A B hA hB he
        · exact w.2.1 A hA
      · rcases hlink with he | rfl
        · exact w.1 Aᶜ Bᶜ (middle_compl hk hA) (middle_compl hk hB) (reflected_adj hk hA hB he)
        · simpa using Ne.symm (w.2.1 A hA)
  · rintro ⟨hlist,s,hs⟩
    have choice (A : Finset (Ground k)) (hA : A.card = k-1) :
        ∃ l ∈ vacancies d A, s A l = true := by
      obtain ⟨u,v,huv,hl⟩ := card_eq_two.mp (hlist A hA).1
      have hu : u ∈ vacancies d A := by simp [hl]
      have hv : v ∈ vacancies d A := by simp [hl]
      have hdiff := hs.within A hA u hu v hv huv
      by_cases h : s A u = true
      · exact ⟨u,hu,h⟩
      · exact ⟨v,hv, by cases ha : s A u <;> cases hb : s A v <;> simp_all⟩
    let c : Paint k := fun A =>
      if hA : A.card = k-1 then (choice A hA).choose else 0
    have picked (A : Finset (Ground k)) (hA : A.card = k-1) :
        c A ∈ vacancies d A ∧ s A (c A) = true := by
      simpa only [c, dif_pos hA] using (choice A hA).choose_spec
    have apart (A B : Finset (Ground k)) (hA : A.card = k-1) (hB : B.card = k-1)
        (hab : flagLink A B) : c A ≠ c B := by
      intro he
      have h₁ := picked A hA
      have h₂ := picked B hB
      rw [← he] at h₂
      exact hs.across A B hA hB hab (c A) h₁.1 h₂.1 (h₁.2.trans h₂.2.symm)
    refine ⟨c, fun A B hA hB he => apart A B hA hB (Or.inl he),
      fun A hA => apart A Aᶜ hA (middle_compl hk hA) (Or.inr rfl), ?_⟩
    intro T A hT hA hsub
    obtain ⟨x,hx,hins⟩ := exists_insert hsub (by omega)
    have hface : d T ∈ A.image (fun y => d (A.erase y)) := by
      subst A
      exact mem_image.mpr ⟨x, mem_insert_self _ _, by rw [erase_insert hx]⟩
    have p := (picked A hA).1
    have q := (picked Aᶜ (middle_compl hk hA)).1
    rw [(hlist A hA).2] at q
    exact ⟨fun he => (mem_compl.mp p) (he.symm ▸ hface), fun he => (mem_compl.mp q) (he.symm ▸ hface)⟩

/-- H2 phrased using only the face data and bipartiteness. -/
theorem registered_iff_flag_obstruction :
    OMA.R_Erdos835_johnson_chromaticNumber_R2_H1_R1_H1_R1.H2 ↔
      ∀ k : ℕ, 16 ≤ k → (k+1).Prime → ∀ d : Paint k,
        (∀ A : Finset (Ground k), A.card = k-1 →
          (vacancies d A).card = 2 ∧ vacancies d Aᶜ = vacancies d A) →
        ¬ ∃ s, FlagColoring d s := by
  constructor
  · intro h k hk hp d lists sides
    obtain ⟨c,w⟩ := (witness_iff_flag_coloring (by omega) (hp.odd_of_ne_two (by omega)) d).2
      ⟨lists,sides⟩
    exact h k hk hp ⟨c,d,w⟩
  · intro h k hk hp hw
    obtain ⟨c,d,w⟩ := hw
    obtain ⟨lists,sides⟩ :=
      (witness_iff_flag_coloring (by omega) (hp.odd_of_ne_two (by omega)) d).1 ⟨c,w⟩
    exact h k hk hp d lists sides

private theorem bool_other {a b c : Bool} (hab : a ≠ b) (hac : a ≠ c) : b = c := by
  cases a <;> cases b <;> cases c <;> simp_all

/-- The flag cycle (A,u), (X,u), (X,v), (B,v), (B,z), (Y,z), (Y,u)
has length seven. Thus two common neighbors cannot connect the same vacant
label of A to different vacant labels of B. The statement also applies to
nonadjacent centers and to antipodal links. -/
theorem no_crossed_diamond {k : ℕ} {d : Paint k} {s} (hs : FlagColoring d s)
    {A B X Y : Finset (Ground k)} (hA : A.card = k-1) (hB : B.card = k-1)
    (hX : X.card = k-1) (hY : Y.card = k-1)
    (hAX : flagLink A X) (hAY : flagLink A Y) (hBX : flagLink B X) (hBY : flagLink B Y)
    {u v z : Fin (k+1)} (huv : u ≠ v) (huz : u ≠ z) (hvz : v ≠ z)
    (hau : u ∈ vacancies d A) (hxu : u ∈ vacancies d X) (hyu : u ∈ vacancies d Y)
    (hbv : v ∈ vacancies d B) (hxv : v ∈ vacancies d X)
    (hbz : z ∈ vacancies d B) (hyz : z ∈ vacancies d Y) : False := by
  have hop₁ : s X u = s Y u := bool_other (hs.across A X hA hX hAX u hau hxu)
    (hs.across A Y hA hY hAY u hau hyu)
  have hx := hs.within X hX u hxu v hxv huv
  have hy := hs.within Y hY u hyu z hyz huz
  rw [← hop₁] at hy
  have hop₂ : s X v = s Y z := bool_other hx hy
  have hb₁ := Ne.symm (hs.across B X hB hX hBX v hbv hxv)
  have hb₂ := Ne.symm (hs.across B Y hB hY hBY z hbz hyz)
  rw [← hop₂] at hb₂
  exact hs.within B hB v hbv z hbz hvz (bool_other hb₁ hb₂)

#print axioms vacancies_eq_pair
#print axioms witness_iff_flag_coloring
#print axioms no_crossed_diamond
#print axioms registered_iff_flag_obstruction

end Erdos835Links
