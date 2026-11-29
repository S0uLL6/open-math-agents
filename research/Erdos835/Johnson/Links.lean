import Mathlib.Data.Fintype.EquivFin

/-! A local form of the two-point restriction in Erdős problem 835. -/

namespace Erdos835Links

open Finset Function

/-- The three conditions on the two color maps in the registered H2. -/
def Witness (k : ℕ) (c d : Finset (Fin (2*k - 2)) → Fin (k+1)) : Prop :=
  (∀ S T, S.card = k-1 → T.card = k-1 → (S ∩ T).card + 1 = k-1 → c S ≠ c T) ∧
  (∀ S, S.card = k-1 → c S ≠ c Sᶜ) ∧
  (∀ T S : Finset (Fin (2*k - 2)), T.card = k-2 → S.card = k-1 → T ⊆ S →
    c S ≠ d T ∧ c Sᶜ ≠ d T)

/-- Two symmetric Latin squares with a common diagonal and no off-diagonal agreement. -/
structure PairedTables {V C : Type*} (L M : V → V → C) : Prop where
  leftSymm : ∀ x y, L x y = L y x
  rightSymm : ∀ x y, M x y = M y x
  leftRow : ∀ x, Bijective (L x)
  rightRow : ∀ x, Bijective (M x)
  diagonal : ∀ x, L x x = M x x
  offDiagonal : ∀ x y, x ≠ y → L x y ≠ M x y

section Finite

variable {α C : Type*} [Fintype α] [DecidableEq α]

abbrev Outside (R : Finset α) := ↥(Rᶜ : Finset α)

/-- Outside the diagonal, use the color of the block with both extra points.
On the diagonal use the specified missing color for the one-point extension. -/
def table (f d : Finset α → C) (R : Finset α) (x y : Outside R) : C :=
  if x = y then d (insert x.val R) else f (insert y.val (insert x.val R))

private theorem table_comm (f d : Finset α → C) (R : Finset α) (x y : Outside R) :
    table f d R x y = table f d R y x := by
  by_cases h : x = y
  · subst y; rfl
  · simp only [table, if_neg h, if_neg (Ne.symm h), insert_comm]

omit [Fintype α] in
private theorem insert_inter (T : Finset α) {a b : α} (ha : a ∉ T) (hab : a ≠ b) :
    insert a T ∩ insert b T = T := by
  rw [insert_inter_of_notMem (by simp [ha, hab])]
  exact inter_eq_left.mpr (subset_insert _ _)

omit [Fintype α] in
theorem exists_insert {T S : Finset α} (hts : T ⊆ S) (hs : T.card + 1 = S.card) :
    ∃ x, x ∉ T ∧ insert x T = S := by
  have hd : (S \ T).card = 1 := by rw [card_sdiff_of_subset hts]; omega
  obtain ⟨x, hx⟩ := card_eq_one.mp hd
  have hx' : x ∈ S \ T := hx.symm ▸ mem_singleton_self x
  have ⟨hxs, hxt⟩ := mem_sdiff.mp hx'
  exact ⟨x, hxt, eq_of_subset_of_card_le (insert_subset hxs hts)
    (by rw [card_insert_of_notMem hxt, hs])⟩

end Finite

variable {k : ℕ}

private theorem compl_proper (hk : 3 ≤ k) (c : Finset (Fin (2*k-2)) → Fin (k+1))
    (hc : ∀ S T, S.card = k-1 → T.card = k-1 → (S ∩ T).card + 1 = k-1 → c S ≠ c T) :
    ∀ S T, S.card = k-1 → T.card = k-1 → (S ∩ T).card + 1 = k-1 → c Sᶜ ≠ c Tᶜ := by
  intro S T hs ht hi
  apply hc
  · rw [card_compl, Fintype.card_fin, hs]; omega
  · rw [card_compl, Fintype.card_fin, ht]; omega
  · rw [← compl_union, card_compl, Fintype.card_fin]
    have := card_union_add_card_inter S T
    omega

/-- A proper block coloring avoiding the prescribed face color gives bijective link rows. -/
theorem table_row (hk : 3 ≤ k) (f d : Finset (Fin (2*k-2)) → Fin (k+1))
    (proper : ∀ S T, S.card = k-1 → T.card = k-1 → (S ∩ T).card + 1 = k-1 → f S ≠ f T)
    (missing : ∀ T S, T.card = k-2 → S.card = k-1 → T ⊆ S → f S ≠ d T)
    (R : Finset (Fin (2*k-2))) (hR : R.card = k-3) (x : Outside R) :
    Bijective (table f d R x) := by
  have fresh (a : Outside R) : a.val ∉ R := mem_compl.mp a.property
  have hxcard : (insert x.val R).card = k-2 := by rw [card_insert_of_notMem (fresh x), hR]; omega
  have outside {y : Outside R} (hxy : x ≠ y) : y.val ∉ insert x.val R := by
    simp only [mem_insert, not_or]
    exact ⟨fun h => hxy (Subtype.ext h.symm), fresh y⟩
  have blockcard {y : Outside R} (hxy : x ≠ y) : (insert y.val (insert x.val R)).card = k-1 := by
    rw [card_insert_of_notMem (outside hxy), hxcard]; omega
  have hoff {y : Outside R} (hxy : x ≠ y) : f (insert y.val (insert x.val R)) ≠ d (insert x.val R) :=
    missing _ _ hxcard (blockcard hxy) (subset_insert _ _)
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩
  · intro y z he
    by_contra hyz
    by_cases hxy : x = y
    · subst y
      exact (Ne.symm (hoff hyz)) (by simpa [table, hyz] using he)
    by_cases hxz : x = z
    · subst z
      exact hoff hxy (by simpa [table, hxy] using he)
    apply proper _ _ (blockcard hxy) (blockcard hxz) _ (by simpa only [table, if_neg hxy, if_neg hxz] using he)
    rw [insert_inter _ (outside hxy) (fun h => hyz (Subtype.ext h)), hxcard]
    omega
  · change Fintype.card ↥(Rᶜ : Finset _) = _
    rw [Fintype.card_coe, card_compl, Fintype.card_fin, Fintype.card_fin, hR]; omega

/-- The two tables are determined by the same global colors on every root. -/
def HasLinks (k : ℕ) (c d : Finset (Fin (2*k - 2)) → Fin (k+1)) : Prop :=
  ∀ R : Finset (Fin (2*k-2)), R.card = k-3 →
    PairedTables (table c d R) (table (fun S => c Sᶜ) d R)

theorem links_of_witness (hk : 3 ≤ k) (c d : Finset (Fin (2*k-2)) → Fin (k+1))
    (h : Witness k c d) : HasLinks k c d := by
  obtain ⟨hp, ha, hm⟩ := h
  intro R hR
  refine ⟨table_comm _ _ R, table_comm _ _ R, table_row hk c d hp (fun T S u v w => (hm T S u v w).1) R hR,
    table_row hk (fun S => c Sᶜ) d (compl_proper hk c hp) (fun T S u v w => (hm T S u v w).2) R hR, ?_, ?_⟩
  · intro x; simp [table]
  · intro x y hxy
    simp only [table, if_neg hxy]
    apply ha
    have hnx : x.val ∉ R := mem_compl.mp x.property
    have hny : y.val ∉ insert x.val R := by
      simp only [mem_insert, not_or]
      exact ⟨fun h => hxy (Subtype.ext h.symm), mem_compl.mp y.property⟩
    rw [card_insert_of_notMem hny, card_insert_of_notMem hnx, hR]; omega

private theorem star_of_links (hk : 3 ≤ k) (c d : Finset (Fin (2*k-2)) → Fin (k+1))
    (h : HasLinks k c d) (T : Finset (Fin (2*k-2))) (hT : T.card = k-2) :
    (∀ a b, a ∉ T → b ∉ T → a ≠ b → c (insert a T) ≠ c (insert b T)) ∧
    (∀ a, a ∉ T → c (insert a T) ≠ c (insert a T)ᶜ ∧
      c (insert a T) ≠ d T ∧ c (insert a T)ᶜ ≠ d T) := by
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < T.card by omega)
  let R := T.erase x
  have hR : R.card = k-3 := by rw [card_erase_of_mem hx, hT]; omega
  let X : Outside R := ⟨x, mem_compl.mpr (notMem_erase _ _)⟩
  let Y (a : Fin (2*k-2)) (ha : a ∉ T) : Outside R :=
    ⟨a, mem_compl.mpr (fun hm => ha (mem_of_mem_erase hm))⟩
  have hs : insert X.val R = T := insert_erase hx
  have hxy (a : Fin (2*k-2)) (ha : a ∉ T) : X ≠ Y a ha := by
    intro he
    have hid : x = a := congrArg Subtype.val he
    exact ha (hid ▸ hx)
  have diag (f : Finset (Fin (2*k-2)) → Fin (k+1)) : table f d R X X = d T := by
    rw [table, if_pos rfl, hs]
  have edge (f : Finset (Fin (2*k-2)) → Fin (k+1)) (a : Fin (2*k-2)) (ha : a ∉ T) :
      table f d R X (Y a ha) = f (insert a T) := by
    rw [table, if_neg (hxy a ha), hs]
  have pair := h R hR
  constructor
  · intro a b ha hb hab he
    have he' : table c d R X (Y a ha) = table c d R X (Y b hb) := by rwa [edge c a ha, edge c b hb]
    exact hab (congrArg Subtype.val ((pair.leftRow X).1 he'))
  · intro a ha
    have sep := pair.offDiagonal X (Y a ha) (hxy a ha)
    rw [edge c a ha, edge (fun S => c Sᶜ) a ha] at sep
    refine ⟨sep, ?_, ?_⟩
    · intro he
      have he' : table c d R X X = table c d R X (Y a ha) := by rw [diag, edge c a ha, he]
      exact hxy a ha ((pair.leftRow X).1 he')
    · intro he
      have he' : table (fun S => c Sᶜ) d R X X = table (fun S => c Sᶜ) d R X (Y a ha) := by
        rw [diag, edge (fun S => c Sᶜ) a ha, he]
      exact hxy a ha ((pair.rightRow X).1 he')

/-- The overlapping links retain all three requirements of the registered witness. -/
theorem witness_of_links (hk : 3 ≤ k) (c d : Finset (Fin (2*k-2)) → Fin (k+1))
    (h : HasLinks k c d) : Witness k c d := by
  refine ⟨?_, ?_, ?_⟩
  · intro S T hs ht hi
    let U := S ∩ T
    have hu : U.card = k-2 := by change (S ∩ T).card = k-2; omega
    obtain ⟨a, ha, has⟩ := exists_insert (show U ⊆ S from inter_subset_left) (by omega)
    obtain ⟨b, hb, hbt⟩ := exists_insert (show U ⊆ T from inter_subset_right) (by omega)
    have hne : a ≠ b := by
      intro hEq
      have he : S = T := has.symm.trans (hEq ▸ hbt)
      rw [he, inter_self, ht] at hi
      omega
    rw [← has, ← hbt]
    exact (star_of_links hk c d h U hu).1 a b ha hb hne
  · intro S hs
    obtain ⟨a, ha⟩ := card_pos.mp (show 0 < S.card by omega)
    let T := S.erase a
    have ht : T.card = k-2 := by rw [card_erase_of_mem ha, hs]; omega
    have hv := ((star_of_links hk c d h T ht).2 a (notMem_erase _ _)).1
    simpa only [T, insert_erase ha] using hv
  · intro T S ht hs hts
    obtain ⟨a, ha, hS⟩ := exists_insert hts (by omega)
    rw [← hS]
    exact ((star_of_links hk c d h T ht).2 a ha).2

/-- This equivalence holds starting at k=3 and does not use primality. -/
theorem witness_iff_links (hk : 3 ≤ k) (c d : Finset (Fin (2*k-2)) → Fin (k+1)) :
    Witness k c d ↔ HasLinks k c d := ⟨links_of_witness hk c d, witness_of_links hk c d⟩

#print axioms witness_iff_links

end Erdos835Links
