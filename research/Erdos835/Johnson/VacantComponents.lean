import research.Erdos835.Johnson.FaceReflection
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Ordinary adjacency on the middle blocks vacant at one fixed color. -/

namespace Erdos835Links

open Finset

/-- Count vacant one-point extensions using only properness of d. -/
theorem vacant_extension_points {k : ℕ} (hk : 3 ≤ k) (d : Paint k) (hd : ProperFaces d)
    (l : Fin (k+1)) (T : Finset (Ground k)) (hT : T.card = k-2) :
    (Tᶜ.filter (fun z => l ∈ vacancies d (insert z T))).card = if l = d T then 0 else 2 := by
  classical
  by_cases same : l = d T
  · rw [if_pos same, card_eq_zero]
    apply eq_empty_iff_forall_notMem.mpr
    intro z hz
    have out := mem_compl.mp (mem_filter.mp hz).1
    exact (mem_compl.mp (mem_filter.mp hz).2) (mem_image.mpr
      ⟨z,mem_insert_self _ _, by rw [erase_insert out, same]⟩)
  rw [if_neg same]
  have insertErase (y z : Ground k) (hy : y ∈ T) (hz : z ∉ T) :
      (insert z T).erase y = insert z (T.erase y) := by
    have hne : z ≠ y := fun e => hz (e ▸ hy)
    ext b
    simp only [mem_insert,mem_erase]
    grind
  have partner (y : Ground k) (hy : y ∈ T) :
      ∃! z, z ∉ T ∧ d (insert z (T.erase y)) = l := by
    let R := T.erase y
    have hR : R.card = k-3 := by rw [card_erase_of_mem hy,hT]; omega
    have hb := proper_face_row hk d hd R hR
    obtain ⟨v,hv⟩ := hb.surjective l
    have hne : v.val ≠ y := by
      intro he
      change d (insert v.val (T.erase y)) = l at hv
      rw [he,insert_erase hy] at hv
      exact same hv.symm
    have out : v.val ∉ T := fun h => (mem_compl.mp v.property) (mem_erase.mpr ⟨hne,h⟩)
    refine ⟨v.val,⟨out,hv⟩,?_⟩
    intro z hz
    let w : Outside R := ⟨z,mem_compl.mpr (fun e => hz.1 (mem_of_mem_erase e))⟩
    exact congrArg Subtype.val (show w = v from hb.injective (hz.2.trans hv.symm))
  let mate (y : Ground k) := if hy : y ∈ T then (partner y hy).choose else y
  have spec (y : Ground k) (hy : y ∈ T) : mate y ∉ T ∧ d (insert (mate y) (T.erase y)) = l := by
    simpa only [mate,dif_pos hy] using (partner y hy).choose_spec.1
  have unique (y : Ground k) (hy : y ∈ T) (z : Ground k) (hz : z ∉ T)
      (hcol : d (insert z (T.erase y)) = l) : z = mate y := by
    simpa only [mate,dif_pos hy] using (partner y hy).choose_spec.2 z ⟨hz,hcol⟩
  have injective : Set.InjOn mate T := by
    intro y hy v hv he
    have hys := spec y hy
    have hvs := spec v hv
    rw [← he] at hvs
    have hS : (insert (mate y) T).card = k-1 := by rw [card_insert_of_notMem hys.1,hT]; omega
    apply face_colors_injective hk d hd (insert (mate y) T) hS (mem_insert_of_mem hy) (mem_insert_of_mem hv)
    change d ((insert (mate y) T).erase y) = d ((insert (mate y) T).erase v)
    rw [insertErase y (mate y) hy hys.1, insertErase v (mate y) hv hys.1, hys.2, hvs.2]
  have hit : T.image mate = Tᶜ.filter (fun z => l ∉ vacancies d (insert z T)) := by
    ext z
    constructor
    · intro hz
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
      have hs := spec y hy
      refine mem_filter.mpr ⟨mem_compl.mpr hs.1, fun h => (mem_compl.mp h) ?_⟩
      exact mem_image.mpr ⟨y,mem_insert_of_mem hy, by rw [insertErase y (mate y) hy hs.1,hs.2]⟩
    · intro hz
      have out := mem_compl.mp (mem_filter.mp hz).1
      have used := (mem_filter.mp hz).2
      simp only [vacancies, mem_compl,not_not] at used
      obtain ⟨y,hy,hcol⟩ := mem_image.mp used
      have hne : y ≠ z := by
        intro he
        rw [he,erase_insert out] at hcol
        exact same hcol.symm
      have hyT := (mem_insert.mp hy).resolve_left hne
      rw [insertErase y z hyT out] at hcol
      exact mem_image.mpr ⟨y,hyT,(unique y hyT z out hcol).symm⟩
  have cnt := Tᶜ.card_filter_add_card_filter_not (fun z => l ∈ vacancies d (insert z T))
  rw [← hit, card_image_of_injOn injective, card_compl, Fintype.card_fin, hT] at cnt
  omega

def vacantBlocks {k : ℕ} (d : Paint k) (l : Fin (k+1)) : Finset (Finset (Ground k)) :=
  ((univ : Finset (Ground k)).powersetCard (k-1)).filter (fun A => l ∈ vacancies d A)

@[simp] theorem mem_vacantBlocks {k : ℕ} (d : Paint k) (l : Fin (k+1)) (A : Finset (Ground k)) :
    A ∈ vacantBlocks d l ↔ A.card = k-1 ∧ l ∈ vacancies d A := by
  simp [vacantBlocks,mem_powersetCard]

theorem vacant_star_count {k : ℕ} (hk : 3 ≤ k) (d : Paint k) (hd : ProperFaces d)
    (l : Fin (k+1)) (T : Finset (Ground k)) (hT : T.card = k-2) :
    ((vacantBlocks d l).filter (T ⊆ ·)).card = if l = d T then 0 else 2 := by
  rw [← vacant_extension_points hk d hd l T hT]
  symm
  apply card_bij (fun z _ => insert z T)
  · intro z hz
    obtain ⟨hout,hv⟩ := mem_filter.mp hz
    have hr : (insert z T).card = k-1 := by rw [card_insert_of_notMem (mem_compl.mp hout),hT]; omega
    exact mem_filter.mpr ⟨(mem_vacantBlocks _ _ _).mpr ⟨hr,hv⟩,subset_insert _ _⟩
  · intro x hx y _ hxy
    have hm : x ∈ insert y T := hxy ▸ mem_insert_self x T
    exact (mem_insert.mp hm).resolve_right (mem_compl.mp (mem_filter.mp hx).1)
  · intro B hb
    obtain ⟨hv,hsub⟩ := mem_filter.mp hb
    obtain ⟨hr,hcol⟩ := (mem_vacantBlocks _ _ _).mp hv
    obtain ⟨x,hx,he⟩ := exists_insert hsub (by omega)
    exact ⟨x,mem_filter.mpr ⟨mem_compl.mpr hx,he ▸ hcol⟩,he⟩

/-- A union of components of the ordinary Johnson graph on blocks with vacant
label l, equipped with a proper coloring by two sides. -/
structure BipartiteVacantFamily {k : ℕ} (d : Paint k) (l : Fin (k+1))
    (Q : Finset (Finset (Ground k))) (side : Finset (Ground k) → Bool) : Prop where
  contained : Q ⊆ vacantBlocks d l
  closed : ∀ A ∈ Q, ∀ B ∈ vacantBlocks d l, (A ∩ B).card + 1 = k-1 → B ∈ Q
  proper : ∀ A ∈ Q, ∀ B ∈ Q, (A ∩ B).card + 1 = k-1 → side A ≠ side B

private theorem same_star_adjacent {k : ℕ} (hk : 3 ≤ k) {T A B : Finset (Ground k)}
    (hT : T.card = k-2) (hA : A.card = k-1) (hB : B.card = k-1)
    (ha : T ⊆ A) (hb : T ⊆ B) (hne : A ≠ B) : (A ∩ B).card + 1 = k-1 := by
  have low := card_le_card (subset_inter ha hb)
  have high := card_le_card (inter_subset_left (s₁ := A) (s₂ := B))
  by_contra no
  have eqA : A ∩ B = A := eq_of_subset_of_card_le inter_subset_left (by omega)
  have eqB : A ∩ B = B := eq_of_subset_of_card_le inter_subset_right (by omega)
  exact hne (eqA.symm.trans eqB)

private theorem two_member_sides {α : Type*} [DecidableEq α] (side : α → Bool)
    {u v : α} (hs : side u ≠ side v) :
    (({u,v} : Finset α).filter (fun x => side x = true)).card =
      (({u,v} : Finset α).filter (fun x => side x = false)).card := by
  cases hu : side u <;> cases hv : side v <;> simp [hu,hv,filter_insert,filter_singleton] at *

theorem vacant_family_balance {k : ℕ} (hk : 3 ≤ k) (d : Paint k) (hd : ProperFaces d)
    (l : Fin (k+1)) (Q : Finset (Finset (Ground k))) (side : Finset (Ground k) → Bool)
    (fam : BipartiteVacantFamily d l Q side) (T : Finset (Ground k)) (hT : T.card = k-2) :
    ((Q.filter (fun A => side A = true)).filter (T ⊆ ·)).card =
      ((Q.filter (fun A => side A = false)).filter (T ⊆ ·)).card := by
  classical
  let E := (vacantBlocks d l).filter (T ⊆ ·)
  by_cases hit : ∃ A ∈ Q, T ⊆ A
  · obtain ⟨A,ha,hTa⟩ := hit
    have hAv := fam.contained ha
    have hAr := ((mem_vacantBlocks d l A).mp hAv).1
    have hAE : A ∈ E := mem_filter.mpr ⟨hAv,hTa⟩
    have includes : E ⊆ Q := by
      intro B hB
      by_cases he : A = B
      · exact he ▸ ha
      obtain ⟨hv,hTB⟩ := mem_filter.mp (show B ∈ E from hB)
      exact fam.closed A ha B hv (same_star_adjacent hk hT hAr
        ((mem_vacantBlocks d l B).mp hv).1 hTa hTB he)
    have two : E.card = 2 := by
      have n := vacant_star_count hk d hd l T hT
      have pos := card_pos.mpr (show E.Nonempty from ⟨A,hAE⟩)
      change E.card = _ at n
      split_ifs at n <;> omega
    obtain ⟨u,v,hn,he⟩ := card_eq_two.mp two
    have hu : u ∈ E := by simp [he]
    have hv : v ∈ E := by simp [he]
    have pair := same_star_adjacent hk hT
      ((mem_vacantBlocks d l u).mp (mem_filter.mp hu).1).1
      ((mem_vacantBlocks d l v).mp (mem_filter.mp hv).1).1
      (mem_filter.mp hu).2 (mem_filter.mp hv).2 hn
    have eq (b : Bool) :
        (Q.filter (fun A => side A = b)).filter (T ⊆ ·) = E.filter (fun A => side A = b) := by
      ext B
      simp only [mem_filter]
      constructor
      · rintro ⟨⟨hq,hs⟩,ht⟩
        exact ⟨mem_filter.mpr ⟨fam.contained hq,ht⟩,hs⟩
      · rintro ⟨hb,hbside⟩
        exact ⟨⟨includes hb,hbside⟩,(mem_filter.mp hb).2⟩
    rw [eq true,eq false,he]
    exact two_member_sides side (fam.proper u (includes hu) v (includes hv) pair)
  · have empty (b : Bool) : (Q.filter (fun A => side A = b)).filter (T ⊆ ·) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro B hb
      exact hit ⟨B,(mem_filter.mp (mem_filter.mp hb).1).1,(mem_filter.mp hb).2⟩
    rw [empty true,empty false]

/-- In each bipartite ordinary component, complements stay in the same
component, lie on opposite sides for odd m, and at least 2^m blocks occur. -/
theorem vacant_component_obstruction {k : ℕ} (hk : 3 ≤ k) (ho : Odd (k+1))
    (d : Paint k) (hd : ProperFaces d) (l : Fin (k+1))
    (Q : Finset (Finset (Ground k))) (side : Finset (Ground k) → Bool)
    (fam : BipartiteVacantFamily d l Q side) (A : Finset (Ground k)) (hA : A ∈ Q) :
    Aᶜ ∈ Q ∧ side Aᶜ ≠ side A ∧ 2^(k-1) ≤ Q.card := by
  classical
  let F := Q.filter (fun B => side B = true)
  let G := Q.filter (fun B => side B = false)
  have rank (b : Bool) (B : Finset (Ground k)) (hb : B ∈ Q.filter (fun X => side X = b)) :
      B.card = k-1 := ((mem_vacantBlocks d l B).mp (fam.contained (mem_filter.mp hb).1)).1
  have bal (T : Finset (Ground k)) (hT : T.card = k-1-1) :
      (F.filter (T ⊆ ·)).card = (G.filter (T ⊆ ·)).card :=
    vacant_family_balance hk d hd l Q side fam T (by omega)
  have ground : Fintype.card (Ground k) = 2*(k-1) := by rw [Fintype.card_fin]; omega
  have hAr := ((mem_vacantBlocks d l A).mp (fam.contained hA)).1
  have odd : Odd (k-1) := by obtain ⟨n,hn⟩ := ho; exact ⟨n-1,by omega⟩
  have sign := trade_antipodal_sign ground (rank true) (rank false) bal A hAr
  have ant : Aᶜ ∈ Q ∧ side Aᶜ ≠ side A := by
    by_cases qc : Aᶜ ∈ Q <;> cases a : side A <;> cases b : side Aᶜ <;>
      simp [mem_filter,hA,qc,a,b,odd.neg_one_pow] at sign ⊢
  have cover : F ∪ G = Q := by
    ext B
    cases h : side B <;> simp [F,G,h]
  refine ⟨ant.1,ant.2,?_⟩
  cases ha : side A
  · have vol :=
      OMA.R_Erdos835_erdos_835_variants_johnson_R2_H1_R1_H1_R1.steiner_trade_size
        (rank false) (rank true) (fun T ht => (bal T ht).symm)
        (show A ∈ G by simp [G,hA,ha]) (show A ∉ F by simp [F,ha])
    change 2^(k-1) ≤ (G ∪ F).card at vol
    simpa only [union_comm G F,cover] using vol
  · have vol :=
      OMA.R_Erdos835_erdos_835_variants_johnson_R2_H1_R1_H1_R1.steiner_trade_size
        (rank true) (rank false) bal (show A ∈ F by simp [F,hA,ha])
        (show A ∉ G by simp [G,ha])
    change 2^(k-1) ≤ (F ∪ G).card at vol
    simpa only [cover] using vol

/-- Taking the representative that contains x in every antipodal pair
selects exactly half of each side of this component. -/
theorem component_point_quarter {k : ℕ} (hk : 3 ≤ k) (ho : Odd (k+1))
    (d : Paint k) (hd : ProperFaces d) (l : Fin (k+1))
    (Q : Finset (Finset (Ground k))) (side : Finset (Ground k) → Bool)
    (fam : BipartiteVacantFamily d l Q side) (x : Ground k) :
    4 * ((Q.filter (fun B => side B = true)).filter (x ∈ ·)).card = Q.card := by
  classical
  let F := Q.filter (fun B => side B = true)
  let G := Q.filter (fun B => side B = false)
  have rank (b : Bool) (B : Finset (Ground k)) (hb : B ∈ Q.filter (fun X => side X = b)) :
      B.card = k-1 := ((mem_vacantBlocks d l B).mp (fam.contained (mem_filter.mp hb).1)).1
  have bal (T : Finset (Ground k)) (hT : T.card = k-1-1) :
      (F.filter (T ⊆ ·)).card = (G.filter (T ⊆ ·)).card :=
    vacant_family_balance hk d hd l Q side fam T (by omega)
  have lower := OMA.R_Erdos835_erdos_835_variants_johnson_R2_H1_R1_H1_R1.proper_counts
    (rank true) (rank false) bal
  have same : F.card = G.card := by simpa using lower ∅ (by simp; omega)
  have point : (F.filter (x ∈ ·)).card = (G.filter (x ∈ ·)).card := by
    simpa using lower {x} (by simp; omega)
  have flip (B : Finset (Ground k)) (hb : B ∈ Q) : Bᶜ ∈ Q ∧ side Bᶜ = !(side B) := by
    have h := vacant_component_obstruction hk ho d hd l Q side fam B hb
    exact ⟨h.1,by cases h₁ : side B <;> cases h₂ : side Bᶜ <;> simp_all⟩
  have complement_bij : (F.filter (x ∉ ·)).card = (G.filter (x ∈ ·)).card := by
    apply card_bij (fun B _ => Bᶜ)
    · intro B hb
      obtain ⟨hF,hx⟩ := mem_filter.mp hb
      obtain ⟨hq,ht⟩ := mem_filter.mp (show B ∈ F from hF)
      have ec := flip B hq
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨ec.1,by simp [ec.2,ht]⟩,mem_compl.mpr hx⟩
    · intro A _ B _ he
      simpa using congrArg (fun q : Finset (Ground k) => qᶜ) he
    · intro B hb
      obtain ⟨hG,hx⟩ := mem_filter.mp hb
      obtain ⟨hq,hf⟩ := mem_filter.mp (show B ∈ G from hG)
      have ec := flip B hq
      refine ⟨Bᶜ,mem_filter.mpr ⟨mem_filter.mpr ⟨ec.1,?_⟩,?_⟩,compl_compl _⟩
      · simp [ec.2,hf]
      · simpa using hx
  have allocation : F.card + G.card = Q.card := by
    simpa [F,G] using Q.card_filter_add_card_filter_not (fun B => side B = true)
  have split := F.card_filter_add_card_filter_not (fun B => x ∈ B)
  change 4 * (F.filter (x ∈ ·)).card = Q.card
  omega

/-- A nonvacant block contains exactly one face with the prescribed label,
and each such face has k middle-layer extensions. -/
theorem vacancy_volume {k : ℕ} (hk : 3 ≤ k) (d : Paint k) (hd : ProperFaces d) (l : Fin (k+1)) :
    (vacantBlocks d l).card + k * (faceBlocks d l).card = (2*k-2).choose (k-1) := by
  let U := (univ : Finset (Ground k)).powersetCard (k-1)
  let F := faceBlocks d l
  have total (T : Finset (Ground k)) (ht : T ∈ F) :
      (U.filter (T ⊆ ·)).card = k := by
    have hr := ((mem_faceBlocks d l T).mp ht).1
    rw [card_filter_powersetCard_subset T _ _ (subset_univ _) (by omega),card_univ,
      Fintype.card_fin,hr,show 2*k-2-(k-2) = k by omega,show k-1-(k-2) = 1 by omega,
      Nat.choose_one_right]
  have sum_all : ∑ A ∈ U, (F.filter (· ⊆ A)).card = k * F.card := by
    calc
      _ = ∑ A ∈ U, ∑ T ∈ F, (if T ⊆ A then (1 : ℕ) else 0) := by
        apply sum_congr rfl
        intro A _
        rw [← sum_filter]
        simp
      _ = ∑ T ∈ F, ∑ A ∈ U, (if T ⊆ A then (1 : ℕ) else 0) := sum_comm
      _ = ∑ _T ∈ F, k := by
        apply sum_congr rfl
        intro T ht
        rw [← sum_filter]
        simpa using total T ht
      _ = _ := by simp [Nat.mul_comm]
  have each (A : Finset (Ground k)) (ha : A ∈ U) :
      (F.filter (· ⊆ A)).card = if l ∉ vacancies d A then 1 else 0 := by
    rw [proper_faces_inside hk d hd l A (mem_powersetCard.mp ha).2]
    split_ifs <;> rfl
  rw [sum_congr rfl each, ← sum_filter, sum_const, nsmul_eq_mul, mul_one] at sum_all
  have split := U.card_filter_add_card_filter_not (fun A => l ∈ vacancies d A)
  change (vacantBlocks d l).card + (U.filter (fun A => l ∉ vacancies d A)).card = _ at split
  rw [← sum_all]
  simpa [U,Ground] using split

theorem vacancy_volume_16 (d : Paint 16) (hd : ProperFaces d) (l : Fin 17) :
    (vacantBlocks d l).card = 18249120 := by
  have f := proper_face_volume (k := 16) (by decide) d hd l
  have v := vacancy_volume (k := 16) (by decide) d hd l
  change 17 * _ = Nat.choose 30 14 at f
  change _ + 16 * _ = Nat.choose 30 15 at v
  rw [Nat.choose_eq_descFactorial_div_factorial] at f v
  norm_num [Nat.descFactorial,Nat.factorial] at f v
  omega

/-- At k=16 at most 556 pairwise disjoint nonempty bipartite components can
occur for any fixed missing label. -/
theorem bipartite_component_count_16 (d : Paint 16) (hd : ProperFaces d) (l : Fin 17)
    (parts : Finset (Finset (Finset (Ground 16)))) (disj : (↑parts : Set (Finset (Finset (Ground 16)))).PairwiseDisjoint id)
    (valid : ∀ Q ∈ parts, Q.Nonempty ∧ ∃ side, BipartiteVacantFamily d l Q side) :
    parts.card ≤ 556 := by
  have sub : parts.biUnion id ⊆ vacantBlocks d l := by
    intro A ha
    obtain ⟨Q,hq,hA⟩ := mem_biUnion.mp ha
    obtain ⟨_,side,fam⟩ := valid Q hq
    exact fam.contained hA
  have size (Q : Finset (Finset (Ground 16))) (hq : Q ∈ parts) : 32768 ≤ Q.card := by
    obtain ⟨⟨A,hA⟩,side,fam⟩ := valid Q hq
    exact (vacant_component_obstruction (k := 16) (by decide) (by exact ⟨8,rfl⟩)
      d hd l Q side fam A hA).2.2
  have bound : parts.card * 32768 ≤ (vacantBlocks d l).card := calc
    _ = ∑ _Q ∈ parts, 32768 := by simp
    _ ≤ ∑ Q ∈ parts, Q.card := sum_le_sum size
    _ = (parts.biUnion id).card := (card_biUnion disj).symm
    _ ≤ _ := card_le_card sub
  rw [vacancy_volume_16 d hd l] at bound
  omega

#print axioms vacant_extension_points
#print axioms vacant_star_count
#print axioms vacant_family_balance
#print axioms vacant_component_obstruction
#print axioms component_point_quarter
#print axioms vacancy_volume
#print axioms vacancy_volume_16
#print axioms bipartite_component_count_16

end Erdos835Links
