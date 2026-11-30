import research.Erdos835.Johnson.MatchingIntersections

/-! The minimum normal form on the first registered ground set, derived
from distance parity and the exact size of each vacancy star. -/

namespace Erdos835Links

open Finset

theorem swap_inter_card {α : Type*} [DecidableEq α] (A B : Finset α) {x y : α}
    (hx : x ∈ A) (hy : y ∉ A) (same : x ∈ B ↔ y ∈ B) :
    (insert y (A.erase x) ∩ B).card = (A ∩ B).card := by
  by_cases xb : x ∈ B
  · have yb := same.mp xb
    have eq : insert y (A.erase x) ∩ B = insert y ((A ∩ B).erase x) := by
      ext z
      simp only [mem_inter,mem_insert,mem_erase]
      grind
    rw [eq,card_insert_of_notMem (fun h => hy (mem_inter.mp (mem_of_mem_erase h)).1),
      card_erase_of_mem (mem_inter.mpr ⟨hx,xb⟩)]
    have hpos := card_pos.mpr (show (A ∩ B).Nonempty from ⟨x,mem_inter.mpr ⟨hx,xb⟩⟩)
    omega
  · have yb : y ∉ B := fun h => xb (same.mpr h)
    congr 1
    ext z
    simp only [mem_inter,mem_insert,mem_erase]
    grind

private theorem distance_side_injective (n : ℕ) : Function.Injective (fun b => distanceSide b n) := by
  intro b c h
  by_cases he : Even n <;> simpa [distanceSide,he] using h

/-- The other vacant block through a one-point deletion supplies a single
exchange, with the two bipartition values opposite. -/
theorem vacancy_exchange {k : ℕ} (hk : 3 ≤ k) (d : Paint k) (hd : ProperFaces d)
    {l : Fin (k+1)} {Q : Finset (Finset (Ground k))} {s : Finset (Ground k) → Bool}
    (fam : BipartiteVacantFamily d l Q s)
    (A : Finset (Ground k)) (aQ : A ∈ Q) (x : Ground k) (xa : x ∈ A) :
    ∃ y ∉ A, insert y (A.erase x) ∈ Q ∧ s A ≠ s (insert y (A.erase x)) := by
  classical
  let T := A.erase x
  let V := (vacantBlocks d l).filter (T ⊆ ·)
  have hA := ((mem_vacantBlocks d l A).mp (fam.contained aQ)).1
  have hT : T.card = k-2 := by rw [card_erase_of_mem xa,hA]; omega
  have av : A ∈ V := mem_filter.mpr ⟨fam.contained aQ,erase_subset _ _⟩
  have two : V.card = 2 := by
    have h := vacant_star_count hk d hd l T hT
    change V.card = _ at h
    have pos := card_pos.mpr (show V.Nonempty from ⟨A,av⟩)
    split_ifs at h <;> omega
  obtain ⟨u,v,ne,eq⟩ := card_eq_two.mp two
  have another : ∃ C ∈ V, C ≠ A := by
    by_cases ha : u = A
    · exact ⟨v,by simp [eq],fun hv => ne (ha.trans hv.symm)⟩
    · exact ⟨u,by simp [eq],ha⟩
  obtain ⟨C,cv,ca⟩ := another
  obtain ⟨cl,sub⟩ := mem_filter.mp cv
  have hC := ((mem_vacantBlocks d l C).mp cl).1
  obtain ⟨y,yt,hy⟩ := exists_insert sub (by omega)
  have ya : y ∉ A := by
    intro yy
    have ex : y = x := by by_contra neq; exact yt (mem_erase.mpr ⟨neq,yy⟩)
    exact ca (hy.symm.trans (ex ▸ insert_erase xa))
  have he : A ∩ C = T := by
    rw [← hy]
    ext z
    simp only [T,mem_inter,mem_insert,mem_erase]
    grind
  have adj : (A ∩ C).card+1 = k-1 := by rw [he,hT]; omega
  have cq := fam.closed A aQ C cl adj
  have ac := fam.proper A aQ C cq adj
  exact ⟨y,ya,hy ▸ cq,hy ▸ ac⟩

/-- The neighbor obtained by removing x supplies a point y outside A.
Every member of the minimum family contains exactly one of x and y. -/
theorem minimum_point_mate {k : ℕ} (hk : 3 ≤ k) (d : Paint k) (hd : ProperFaces d)
    {l : Fin (k+1)} {Q : Finset (Finset (Ground k))} {s : Finset (Ground k) → Bool}
    (fam : BipartiteVacantFamily d l Q s) (minimum : Q.card = 2^(k-1))
    (A : Finset (Ground k)) (aQ : A ∈ Q) (x : Ground k) (xa : x ∈ A) :
    ∃ y ∉ A, insert y (A.erase x) ∈ Q ∧ ∀ B ∈ Q, (x ∈ B ↔ y ∉ B) := by
  classical
  obtain ⟨y,ya,cq,ac⟩ := vacancy_exchange hk d hd fam A aQ x xa
  let C := insert y (A.erase x)
  have hA := ((mem_vacantBlocks d l A).mp (fam.contained aQ)).1
  have hC := ((mem_vacantBlocks d l C).mp (fam.contained cq)).1
  refine ⟨y,ya,cq,?_⟩
  intro B bq
  have impossible (same : x ∈ B ↔ y ∈ B) : False := by
    have eqc : (C ∩ B).card = (A ∩ B).card := swap_inter_card A B xa ya same
    have p := minimum_distance_side hk d hd _ _ _ fam minimum aQ bq
    have q := minimum_distance_side hk d hd _ _ _ fam minimum cq bq
    rw [hC,eqc] at q
    rw [hA] at p
    exact ac (distance_side_injective _ (p.symm.trans q))
  tauto

private theorem one_of_pair {α : Type*} [DecidableEq α] (B : Finset α) {x y : α} (ne : x ≠ y) :
    (({x,y} : Finset α).filter (· ∈ B)).card = 1 ↔ (x ∈ B ↔ y ∉ B) := by
  by_cases hx : x ∈ B <;> by_cases hy : y ∈ B <;> simp [filter_insert,filter_singleton,hx,hy,ne]

/-- Universal exchange partners inject the family into the root powerset.
At the known lower bound the family fills the matching cube. -/
theorem pair_cube_of_mates {k : ℕ} (hk : 1 ≤ k)
    (Q : Finset (Finset (Ground k))) (A : Finset (Ground k))
    (ra : A.card = k-1) (lower : 2^(k-1) ≤ Q.card)
    (pair : ∀ x : ↥A, ∃ y ∉ A, insert y (A.erase x.val) ∈ Q ∧ ∀ B ∈ Q, (x.val ∈ B ↔ y ∉ B)) :
    (∃ p : Ground k → Fin (k-1), Pairing p ∧ ∀ B, B ∈ Q ↔ Transversal p B) ∧
      Q.card = 2^(k-1) := by
  classical
  let mate (x : ↥A) : ↥(Aᶜ : Finset _) := ⟨(pair x).choose,mem_compl.mpr (pair x).choose_spec.1⟩
  have fresh (x : ↥A) : (mate x).val ∉ A := mem_compl.mp (mate x).property
  have swapped (x : ↥A) : insert (mate x).val (A.erase x.val) ∈ Q := (pair x).choose_spec.2.1
  have mates (x : ↥A) {B} (hb : B ∈ Q) : (x.val ∈ B ↔ (mate x).val ∉ B) := (pair x).choose_spec.2.2 B hb
  have inj : Function.Injective mate := by
    intro x z he
    by_contra ne
    have zx : z.val ≠ x.val := fun h => ne (Subtype.ext h.symm)
    have hz : z.val ∈ insert (mate x).val (A.erase x.val) := mem_insert_of_mem (mem_erase.mpr ⟨zx,z.property⟩)
    have hn := (mates z (swapped x)).mp hz
    rw [← he] at hn
    exact hn (mem_insert_self _ _)
  have bij : Function.Bijective mate := (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨inj,by rw [Fintype.card_coe,Fintype.card_coe,card_compl,Fintype.card_fin,ra]; omega⟩
  let partner := Equiv.ofBijective mate bij
  let idx : ↥A ≃ Fin (k-1) := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,ra])
  let p (v : Ground k) : Fin (k-1) :=
    if h : v ∈ A then idx ⟨v,h⟩ else idx (partner.symm ⟨v,mem_compl.mpr h⟩)
  have ispair (x : ↥A) (v : Ground k) : p v = idx x ↔ v = x.val ∨ v = (mate x).val := by
    by_cases hv : v ∈ A
    · simp only [p,dif_pos hv,idx.apply_eq_iff_eq]
      constructor
      · intro hh; exact Or.inl (congrArg Subtype.val hh)
      · rintro (vv|vv)
        · exact Subtype.ext vv
        · exact False.elim (fresh x (vv ▸ hv))
    · simp only [p,dif_neg hv,idx.apply_eq_iff_eq]
      let w : ↥(Aᶜ : Finset _) := ⟨v,mem_compl.mpr hv⟩
      change partner.symm w = x ↔ _
      constructor
      · intro hh
        exact Or.inr (congrArg Subtype.val ((partner.apply_symm_apply w).symm.trans (congrArg partner hh)))
      · rintro (vv|vv)
        · exact False.elim (hv (vv ▸ x.property))
        · exact partner.injective ((partner.apply_symm_apply w).trans (Subtype.ext vv))
  have distinct (x : ↥A) : x.val ≠ (mate x).val := fun eq => fresh x (eq ▸ x.property)
  have paired : Pairing p := by
    intro i
    obtain ⟨x,rfl⟩ := idx.surjective i
    have e : univ.filter (fun v => p v = idx x) = {x.val,(mate x).val} := by
      ext v; simp [ispair]
    rw [e]
    simp [distinct x]
  have criterion (B : Finset (Ground k)) :
      Transversal p B ↔ ∀ x : ↥A, (x.val ∈ B ↔ (mate x).val ∉ B) := by
    have e (x : ↥A) : B.filter (fun v => p v = idx x) =
        ({x.val,(mate x).val} : Finset _).filter (· ∈ B) := by
      ext v; simp [ispair,and_comm]
    constructor
    · intro h x
      have c := h (idx x)
      rw [e,one_of_pair B (distinct x)] at c
      exact c
    · intro h i
      obtain ⟨x,rfl⟩ := idx.surjective i
      rw [e,one_of_pair B (distinct x)]
      exact h x
  have inside (B : Finset (Ground k)) (hb : B ∈ Q) : Transversal p B := (criterion B).2 (fun x => mates x hb)
  have unique (B C : Finset (Ground k)) (tb : Transversal p B) (tc : Transversal p C)
      (eq : A ∩ B = A ∩ C) : B = C := by
    have same (v) (hv : v ∈ A) : v ∈ B ↔ v ∈ C := by
      have e : v ∈ A ∩ B ↔ v ∈ A ∩ C := by rw [eq]
      simpa [hv] using e
    ext v
    by_cases hv : v ∈ A
    · exact same v hv
    · let w : ↥(Aᶜ : Finset _) := ⟨v,mem_compl.mpr hv⟩
      let x := partner.symm w
      have e : (mate x).val = v := congrArg Subtype.val (partner.apply_symm_apply w)
      have hb := (criterion B).1 tb x
      have hc := (criterion C).1 tc x
      have av := same x.val x.property
      rw [e] at hb hc
      tauto
  have hi : Set.InjOn (A ∩ ·) Q := fun B hb C hc eq => unique B C (inside B hb) (inside C hc) eq
  have image_eq : Q.image (A ∩ ·) = A.powerset := by
    apply eq_of_subset_of_card_le
    · intro I hi; obtain ⟨B,_,rfl⟩ := mem_image.mp hi; exact mem_powerset.mpr inter_subset_left
    · rw [card_image_of_injOn hi,card_powerset,ra]
      exact lower
  constructor
  · refine ⟨p,paired,fun B => ⟨inside B,?_⟩⟩
    intro tb
    have seen : A ∩ B ∈ Q.image (A ∩ ·) := image_eq.symm ▸ mem_powerset.mpr inter_subset_left
    obtain ⟨C,hc,eq⟩ := mem_image.mp seen
    exact unique C B (inside C hc) tb eq ▸ hc
  · rw [← card_image_of_injOn hi,image_eq,card_powerset,ra]

/-- In the middle uniform case every minimum support is a whole matching cube. -/
theorem minimum_is_pair_cube {k : ℕ} (hk : 3 ≤ k) (d : Paint k) (hd : ProperFaces d)
    {l : Fin (k+1)} {Q : Finset (Finset (Ground k))} {s : Finset (Ground k) → Bool}
    (fam : BipartiteVacantFamily d l Q s) (minimum : Q.card = 2^(k-1)) :
    ∃ p : Ground k → Fin (k-1), Pairing p ∧ ∀ B, B ∈ Q ↔ Transversal p B := by
  obtain ⟨A,ha⟩ := card_pos.mp (show 0 < Q.card by rw [minimum]; positivity)
  have ra : A.card = k-1 := ((mem_vacantBlocks d l A).mp (fam.contained ha)).1
  exact (pair_cube_of_mates (by omega : 1 ≤ k) Q A ra minimum.ge
    (fun x => minimum_point_mate hk d hd fam minimum A ha x.val x.property)).1

theorem pair_cube_of_mates_16 (Q : Finset (Finset (Ground 16))) (A : Finset (Ground 16))
    (ra : A.card = 15) (lower : 32768 ≤ Q.card)
    (pair : ∀ x : ↥A, ∃ y ∉ A, insert y (A.erase x.val) ∈ Q ∧ ∀ B ∈ Q, (x.val ∈ B ↔ y ∉ B)) :
    IsPairCube Q ∧ Q.card = 32768 :=
  pair_cube_of_mates (k := 16) (by decide) Q A ra lower pair

theorem minimum_is_pair_cube_16 (d : Paint 16) (hd : ProperFaces d)
    {l : Fin 17} {Q : Finset (Finset (Ground 16))} {s : Finset (Ground 16) → Bool}
    (fam : BipartiteVacantFamily d l Q s) (minimum : Q.card = 32768) : IsPairCube Q :=
  minimum_is_pair_cube (k := 16) (by decide) d hd fam minimum

/-- Among bipartite components for a fixed label, no two disjoint ones
can both attain the minimum support. -/
theorem minimum_components_meet_16 (d : Paint 16) (hd : ProperFaces d)
    {l : Fin 17} {Q R : Finset (Finset (Ground 16))} {s t : Finset (Ground 16) → Bool}
    (fq : BipartiteVacantFamily d l Q s) (fr : BipartiteVacantFamily d l R t)
    (qm : Q.card = 32768) (rm : R.card = 32768) : ¬Disjoint Q R :=
  disjoint_pair_cubes_impossible (minimum_is_pair_cube_16 d hd fq qm) (minimum_is_pair_cube_16 d hd fr rm)

/-- This intermediate bound isolates the first forbidden interval.
VolumeGap proves that interval for the present families. -/
theorem component_bound_with_gap_16 (d : Paint 16) (hd : ProperFaces d) (l : Fin 17)
    (parts : Finset (Finset (Finset (Ground 16))))
    (disj : (↑parts : Set (Finset (Finset (Ground 16)))).PairwiseDisjoint id)
    (valid : ∀ Q ∈ parts, ∃ side, BipartiteVacantFamily d l Q side)
    (gap : ∀ Q ∈ parts, Q.card = 32768 ∨ 49152 ≤ Q.card) : parts.card ≤ 371 := by
  have sub : parts.biUnion id ⊆ vacantBlocks d l := by
    intro A ha
    obtain ⟨Q,hq,hA⟩ := mem_biUnion.mp ha
    obtain ⟨_,fam⟩ := valid Q hq
    exact fam.contained hA
  have volume := card_le_card sub
  rw [card_biUnion disj,vacancy_volume_16 d hd l] at volume
  apply component_bound_from_normal_form_16 parts disj volume
  intro Q hq
  obtain ⟨_,fam⟩ := valid Q hq
  rcases gap Q hq with small | large
  · exact Or.inl ⟨small,minimum_is_pair_cube_16 d hd fam small⟩
  · exact Or.inr large

#print axioms vacancy_exchange
#print axioms minimum_point_mate
#print axioms pair_cube_of_mates
#print axioms minimum_is_pair_cube
#print axioms pair_cube_of_mates_16
#print axioms minimum_is_pair_cube_16
#print axioms minimum_components_meet_16
#print axioms component_bound_with_gap_16

end Erdos835Links
