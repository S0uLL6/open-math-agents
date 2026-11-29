import research.Erdos835.Johnson.Local17

/-! Realization of one link by maps on the original finite subsets. -/

namespace Erdos835Links

open Finset Function

/-- Extend any single-valued partial assignment to a total map. -/
theorem extend_partial {X C : Type*} [Nonempty C] (P : X → C → Prop)
    (single : ∀ x i j, P x i → P x j → i = j) :
    ∃ f : X → C, ∀ x i, P x i → f x = i := by
  classical
  let f (x : X) : C := if hx : ∃ i, P x i then hx.choose else Classical.choice inferInstance
  refine ⟨f, ?_⟩
  intro x i hi
  have hex : ∃ j, P x j := ⟨i, hi⟩
  rw [show f x = hex.choose from dif_pos hex]
  exact single x _ _ hex.choose_spec hi

section Root

variable {α C : Type*} [Fintype α] [DecidableEq α] (R : Finset α)

private def block (x y : Outside R) : Finset α := insert y.val (insert x.val R)

private theorem block_mem (x u v : Outside R) (h : x.val ∈ block R u v) : x = u ∨ x = v := by
  rcases mem_insert.mp h with he | h'
  · exact .inr (Subtype.ext he)
  rcases mem_insert.mp h' with he | hr
  · exact .inl (Subtype.ext he)
  · exact False.elim ((mem_compl.mp x.property) hr)

private theorem block_symmetric_value (F : Outside R → Outside R → C)
    (hsym : ∀ u v, F u v = F v u) {x y u v : Outside R}
    (hxy : x ≠ y) (he : block R x y = block R u v) : F x y = F u v := by
  have hx := block_mem R x u v (he ▸ mem_insert_of_mem (mem_insert_self _ _))
  have hy := block_mem R y u v (he ▸ mem_insert_self _ _)
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact False.elim (hxy rfl)
  · rfl
  · exact hsym _ _
  · exact False.elim (hxy rfl)

private theorem block_ne_compl (hr : R.Nonempty) (x y u v : Outside R) :
    block R x y ≠ (block R u v)ᶜ := by
  obtain ⟨z, hz⟩ := hr
  intro he
  have h₁ : z ∈ block R x y := mem_insert_of_mem (mem_insert_of_mem hz)
  have h₂ : z ∈ block R u v := mem_insert_of_mem (mem_insert_of_mem hz)
  exact (mem_compl.mp (he ▸ h₁)) h₂

/-- Arbitrary paired tables at one nonempty root extend to total set-color maps
realizing that root. Other roots may put further conditions on the same maps. -/
theorem realize_link [Nonempty C] (hr : R.Nonempty) (L M : Outside R → Outside R → C)
    (p : PairedTables L M) : ∃ c d : Finset α → C,
      table c d R = L ∧ table (fun S => c Sᶜ) d R = M := by
  let edge (F : Outside R → Outside R → C) (S : Finset α) (i : C) : Prop :=
    ∃ x y, x ≠ y ∧ block R x y = S ∧ F x y = i
  have inside (F : Outside R → Outside R → C) (hsym : ∀ x y, F x y = F y x)
      {S i j} (hi : edge F S i) (hj : edge F S j) : i = j := by
    obtain ⟨x, y, hxy, hxys, rfl⟩ := hi
    obtain ⟨u, v, _, huvs, rfl⟩ := hj
    exact block_symmetric_value R F hsym hxy (hxys.trans huvs.symm)
  have separate {S i j} (hi : edge L S i) (hj : edge M Sᶜ j) : False := by
    obtain ⟨x, y, _, rfl, _⟩ := hi
    obtain ⟨u, v, _, hu, _⟩ := hj
    exact block_ne_compl R hr u v x y hu
  obtain ⟨c, hc⟩ := extend_partial (fun S i => edge L S i ∨ edge M Sᶜ i) (by
    intro S i j hi hj
    rcases hi with hi | hi <;> rcases hj with hj | hj
    · exact inside L p.leftSymm hi hj
    · exact False.elim (separate hi hj)
    · exact False.elim (separate hj hi)
    · exact inside M p.rightSymm hi hj)
  obtain ⟨d, hd⟩ := extend_partial (fun T i => ∃ x : Outside R, insert x.val R = T ∧ L x x = i) (by
    rintro T i j ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    have he := hx.trans hy.symm
    have hm : x.val ∈ insert y.val R := he ▸ mem_insert_self _ _
    have heq : x = y := Subtype.ext ((mem_insert.mp hm).resolve_right (mem_compl.mp x.property))
    rw [heq])
  have hd' (x : Outside R) : d (insert x.val R) = L x x := hd _ _ ⟨x, rfl, rfl⟩
  refine ⟨c, d, ?_, ?_⟩
  · funext x y
    by_cases hxy : x = y
    · subst y
      rw [table, if_pos rfl, hd']
    · rw [table, if_neg hxy]
      exact hc _ _ (.inl ⟨x, y, hxy, rfl, rfl⟩)
  · funext x y
    by_cases hxy : x = y
    · subst y
      rw [table, if_pos rfl, hd', p.diagonal]
    · rw [table, if_neg hxy]
      apply hc _ _
      right
      rw [compl_compl]
      exact ⟨x, y, hxy, rfl, rfl⟩

end Root

/-- For every prescribed 13-subset of the original 30 points, total maps on
subsets satisfy both link conditions at that root when k=16. -/
theorem single_root_16 (R : Finset (Fin 30)) (hR : R.card = 13) :
    ∃ c d : Finset (Fin 30) → Fin 17,
      PairedTables (table c d R) (table (fun S => c Sᶜ) d R) := by
  let e : Outside R ≃ Fin 17 := Finset.equivFinOfCardEq (by rw [card_compl, Fintype.card_fin, hR])
  let L (x y : Outside R) := midpointTable (e x) (e y)
  let M (x y : Outside R) := starterTable (e x) (e y)
  have hj := local17.1
  have pair : PairedTables L M := ⟨fun x y => hj.leftSymm _ _, fun x y => hj.rightSymm _ _,
    fun x => (hj.leftRow (e x)).comp e.bijective, fun x => (hj.rightRow (e x)).comp e.bijective,
    fun x => hj.diagonal (e x), fun x y hxy => hj.offDiagonal _ _ (fun he => hxy (e.injective he))⟩
  obtain ⟨c, d, hc, hd⟩ := realize_link R (card_pos.mp (by omega)) L M pair
  exact ⟨c, d, hc ▸ hd ▸ pair⟩

#print axioms realize_link
#print axioms single_root_16

end Erdos835Links
