import research.Erdos835.Johnson.VacantComponents

/-! Gluing the two choices of side for each monochromatic component. -/

namespace Erdos835Links

open Finset

/-- The ordinary edges relevant to a single label. -/
def sameLabelEdge {k : ℕ} (d : Paint k) (l : Fin (k+1)) (A B : Finset (Ground k)) : Prop :=
  A ∈ vacantBlocks d l ∧ B ∈ vacantBlocks d l ∧ (A ∩ B).card + 1 = k-1

/-- Walking between ordinary adjacent blocks while retaining the named vacant label. -/
abbrev labelPath {k : ℕ} (d : Paint k) (l : Fin (k+1)) :=
  Relation.ReflTransGen (sameLabelEdge d l)

def ColorsEachLabel {k : ℕ} (d : Paint k) (base : Finset (Ground k) → Fin (k+1) → Bool) : Prop :=
  ∀ l A B, sameLabelEdge d l A B → base A l ≠ base B l

private theorem bool_agreement (p q u v : Bool) (he : p ≠ q) (ht : u ≠ v) :
    (p = u ↔ q = v) := by cases p <;> cases q <;> cases u <;> cases v <;> simp_all

private theorem same_phase :
    ∀ p q r s : Bool, (p = q ↔ r = s) → (p != q) = (r != s) := by decide

private theorem agrees_along {k : ℕ} (d : Paint k) {s t : Finset (Ground k) → Fin (k+1) → Bool}
    (hs : ColorsEachLabel d s) (ht : ColorsEachLabel d t)
    (l : Fin (k+1)) {A B : Finset (Ground k)} (p : labelPath d l A B) :
    (s A l = t A l ↔ s B l = t B l) := by
  induction p with
  | refl => rfl
  | tail p edge ih => exact ih.trans (bool_agreement _ _ _ _ (hs _ _ _ edge) (ht _ _ _ edge))

private theorem each_of_ordinary {k : ℕ} {d : Paint k} {s} (hs : OrdinaryFlags d s) :
    ColorsEachLabel d s := by
  intro l A B he
  obtain ⟨a,b,adj⟩ := he
  obtain ⟨ra,la⟩ := (mem_vacantBlocks d l A).mp a
  obtain ⟨rb,lb⟩ := (mem_vacantBlocks d l B).mp b
  exact hs.across A B ra rb adj l la lb

/-- A phase is constant on each one-label component. Switching a chosen base
coloring by those phases has to give opposite sides to the two flags of a block. -/
structure ComponentPhases {k : ℕ} (d : Paint k) (base phase : Finset (Ground k) → Fin (k+1) → Bool)
    : Prop where
  constant : ∀ l A B, labelPath d l A B → phase A l = phase B l
  opposite : ∀ A, A.card = k-1 → ∀ l ∈ vacancies d A, ∀ j ∈ vacancies d A, l ≠ j →
    (base A l != phase A l) ≠ (base A j != phase A j)

/-- Given a bipartition for each individual label, all remaining constraints
are exactly the Boolean phase equations, one bit per connected component. -/
theorem witness_iff_component_phases {k : ℕ} (hk : 3 ≤ k) (ho : Odd (k+1))
    (d : Paint k) (hd : ProperFaces d) (base : Finset (Ground k) → Fin (k+1) → Bool)
    (hb : ColorsEachLabel d base) :
    (∃ c : Paint k, Witness k c d) ↔ ∃ phase, ComponentPhases d base phase := by
  constructor
  · intro w
    obtain ⟨_,s,hs⟩ := (witness_iff_ordinary_flags hk ho d).1 w
    refine ⟨fun A l => base A l != s A l, ?_, ?_⟩
    · intro l A B p
      have he := agrees_along d hb (each_of_ordinary hs) l p
      exact same_phase _ _ _ _ he
    · intro A ra l hl j hj ne
      have hh := hs.within A ra l hl j hj ne
      cases h₁ : base A l <;> cases h₂ : base A j <;>
        cases h₃ : s A l <;> cases h₄ : s A j <;> simp_all
  · rintro ⟨phase,hp⟩
    apply (witness_iff_ordinary_flags hk ho d).2
    refine ⟨hd,fun A l => base A l != phase A l,hp.opposite,?_⟩
    intro A B ra rb adj l la lb
    have edge : sameLabelEdge d l A B :=
      ⟨(mem_vacantBlocks d l A).mpr ⟨ra,la⟩,(mem_vacantBlocks d l B).mpr ⟨rb,lb⟩,adj⟩
    have cp := hp.constant l A B (Relation.ReflTransGen.single edge)
    have di := hb l A B edge
    rw [cp]
    cases he : phase B l <;> cases a : base A l <;> cases b : base B l <;> simp_all

private theorem relative_sign :
    ∀ a b c d p q r s : Bool, a ≠ b → c ≠ d → (a = p ↔ c = r) → (b = q ↔ d = s) →
      (p = q ↔ r = s) := by decide

/-- Two blocks coupling the same two label components must impose the same
relative sign in every global lift. This includes arbitrarily distant blocks. -/
theorem parallel_couplings_agree {k : ℕ} (hk : 3 ≤ k) (ho : Odd (k+1)) (d : Paint k)
    (base : Finset (Ground k) → Fin (k+1) → Bool) (hb : ColorsEachLabel d base)
    (hw : ∃ c : Paint k, Witness k c d) {A B : Finset (Ground k)}
    (ra : A.card = k-1) (rb : B.card = k-1) {l j : Fin (k+1)} (ne : l ≠ j)
    (la : l ∈ vacancies d A) (ja : j ∈ vacancies d A)
    (lb : l ∈ vacancies d B) (jb : j ∈ vacancies d B)
    (left : labelPath d l A B) (right : labelPath d j A B) :
    (base A l = base A j ↔ base B l = base B j) := by
  obtain ⟨_,s,hs⟩ := (witness_iff_ordinary_flags hk ho d).1 hw
  exact relative_sign _ _ _ _ _ _ _ _ (hs.within A ra l la j ja ne) (hs.within B rb l lb j jb ne)
    (agrees_along d (each_of_ordinary hs) hb l left) (agrees_along d (each_of_ordinary hs) hb j right)

/-- In a union of whole connected components of the mixed graph, each
vertex has precisely half of its canonical incidences on the true side.
The sum of all right-hand-side parity equations is therefore even. -/
theorem canonical_sign_total {ι : Type*} (parts : Finset ι) (degree selected : ι → ℕ) (edges : ℕ)
    (half : ∀ C ∈ parts, degree C = 2 * selected C)
    (handshake : ∑ C ∈ parts, degree C = 2 * edges) : Even (edges + ∑ C ∈ parts, selected C) := by
  have hh : ∑ C ∈ parts, degree C = 2 * ∑ C ∈ parts, selected C := by
    rw [sum_congr rfl half, ← mul_sum]
  exact ⟨edges,by omega⟩

#print axioms witness_iff_component_phases
#print axioms parallel_couplings_agree
#print axioms canonical_sign_total

end Erdos835Links
