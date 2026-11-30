import research.Erdos835.Johnson.MatchingFaces

namespace Erdos835Links

open Finset

/-- Exchanging one point flips exactly the affected membership indicators in
the error row. Identical membership on the exchanged points is the defect. -/
theorem exchange_error_xor {α : Type*} [DecidableEq α]
    (Q : Finset (Finset α)) (s : Finset α → Bool) {A B : Finset α} {x y : α}
    (xa : x ∈ A) (ya : y ∉ A) (bq : B ∈ Q)
    (opp : s A ≠ s (insert y (A.erase x))) :
    (¬(B ∈ distanceErrors Q s A ↔ B ∈ distanceErrors Q s (insert y (A.erase x)))) ↔
      (x ∈ B ↔ y ∈ B) := by
  let C := insert y (A.erase x)
  have ca : C.card = A.card := by
    dsimp [C]
    rw [card_insert_of_notMem (fun h => ya (mem_of_mem_erase h)),card_erase_of_mem xa]
    have := card_pos.mpr (show A.Nonempty from ⟨x,xa⟩)
    omega
  have positive : 0 < A.card := card_pos.mpr ⟨x,xa⟩
  have ib : (A ∩ B).card ≤ A.card := card_le_card inter_subset_left
  have icb : (C ∩ B).card ≤ C.card := card_le_card inter_subset_left
  have parity_row (P R : ℕ) :
      (¬ (s B ≠ distanceSide (s A) P ↔ s B ≠ distanceSide (s C) R)) ↔
      (Even P ↔ Even R) := by
    change s A ≠ s C at opp
    by_cases ep : Even P <;> by_cases er : Even R <;>
      cases sa : s A <;> cases sc : s C <;> cases sb : s B <;>
      simp_all [distanceSide, Nat.even_iff]
  change (¬(B ∈ distanceErrors Q s A ↔ B ∈ distanceErrors Q s C)) ↔ _
  simp only [distanceErrors,mem_filter,bq,true_and,parity_row]
  by_cases xb : x ∈ B <;> by_cases yb : y ∈ B
  · rw [ca,swap_inter_card A B xa ya (by simp [xb,yb])]
    simp [xb,yb]
  · have eq : C ∩ B = (A ∩ B).erase x := by
      ext z
      simp only [C,mem_inter,mem_insert,mem_erase]
      grind
    have inc := card_pos.mpr (show (A ∩ B).Nonempty from ⟨x,mem_inter.mpr ⟨xa,xb⟩⟩)
    rw [ca,eq,card_erase_of_mem (mem_inter.mpr ⟨xa,xb⟩)]
    simp [xb,yb,Nat.even_iff]
    omega
  · have eq : C ∩ B = insert y (A ∩ B) := by
      ext z
      simp only [C,mem_inter,mem_insert,mem_erase]
      grind
    have ni : y ∉ A ∩ B := fun h => ya (mem_inter.mp h).1
    rw [eq,card_insert_of_notMem ni] at icb ⊢
    rw [ca] at icb ⊢
    simp [xb,yb,Nat.even_iff]
    omega
  · rw [ca,swap_inter_card A B xa ya (by simp [xb,yb])]
    simp [xb,yb]

/-- A nondefective exchange leaves the complete error row unchanged. -/
theorem exchange_error_eq_of_split {α : Type*} [DecidableEq α]
    (Q : Finset (Finset α)) (s : Finset α → Bool) {A : Finset α} {x y : α}
    (xa : x ∈ A) (ya : y ∉ A) (opp : s A ≠ s (insert y (A.erase x)))
    (split : ∀ B ∈ Q, x ∈ B ↔ y ∉ B) :
    distanceErrors Q s A = distanceErrors Q s (insert y (A.erase x)) := by
  ext B
  by_cases bq : B ∈ Q
  · by_contra diff
    have same := (exchange_error_xor Q s xa ya bq opp).mp diff
    have other := split B bq
    tauto
  · simp [distanceErrors,bq]

/-- At the first possible gap, a defective exchange attains equality in the
two-section bound. Its coincidence set is the disjoint union of both error rows. -/
theorem equality_exchange_saturation_16 (d : Paint 16) (hd : ProperFaces d)
    {l : Fin 17} {Q : Finset (Finset (Ground 16))} {s : Finset (Ground 16) → Bool}
    (fam : BipartiteVacantFamily d l Q s) (size : Q.card = 49152)
    {A : Finset (Ground 16)} (aq : A ∈ Q)
    {x y : Ground 16} (xa : x ∈ A) (ya : y ∉ A)
    (cq : insert y (A.erase x) ∈ Q) (opp : s A ≠ s (insert y (A.erase x)))
    (witness : ∃ B ∈ Q, x ∈ B ↔ y ∈ B) :
      (∀ B ∈ distanceErrors Q s A, x ∈ B ↔ y ∈ B) ∧
      (Q.filter (fun B => x ∈ B ∧ y ∈ B)).card = 8192 := by
  have acount := distance_error_count (by decide) d hd l Q s fam A aq
  have ccount := distance_error_count (by decide) d hd l Q s fam _ cq
  norm_num at acount ccount
  let T := Q.filter (fun B => x ∈ B ↔ y ∈ B)
  let U := distanceErrors Q s A ∪ distanceErrors Q s (insert y (A.erase x))
  have tu : T ⊆ U := by
    intro B mb
    obtain ⟨bq,same⟩ := mem_filter.mp mb
    have error := (exchange_error_xor Q s xa ya bq opp).2 same
    change B ∈ distanceErrors Q s A ∪ distanceErrors Q s (insert y (A.erase x))
    by_cases h : B ∈ distanceErrors Q s A
    · exact mem_union_left _ h
    · exact mem_union_right _ (by tauto)
  obtain ⟨B,bq,same⟩ := witness
  have min := many_coincident (k:=16) (by decide) (by decide) d hd fam x y
    (fun e => ya (e ▸ xa)) bq same
  norm_num at min
  change 16384 ≤ T.card at min
  have max : U.card ≤ 16384 := by
    have bound := card_union_le (distanceErrors Q s A) (distanceErrors Q s (insert y (A.erase x)))
    change U.card ≤ _ at bound
    omega
  have eq : T = U := eq_of_subset_of_card_le tu (max.trans min)
  have tc : T.card = 16384 := by
    have := (card_le_card tu).trans max
    omega
  constructor
  · intro C hc
    have mem : C ∈ U := mem_union_left _ hc
    have ht : C ∈ T := eq.symm ▸ mem
    exact (mem_filter.mp ht).2
  · let Y := Q.filter (fun C => x ∈ C ∧ y ∈ C)
    let N := Q.filter (fun C => x ∉ C ∧ y ∉ C)
    have closed (C : Finset (Ground 16)) (hc : C ∈ Q) : Cᶜ ∈ Q :=
      (vacant_component_obstruction (by decide) (by decide) d hd l Q s fam C hc).1
    have cells := (two_point_cells Q closed x y).1
    have identity : T = Y ∪ N := by ext C; simp only [T,Y,N,mem_filter,mem_union]; tauto
    have disj : Disjoint Y N := disjoint_left.mpr (fun _ yh nh =>
      (mem_filter.mp nh).2.1 (mem_filter.mp yh).2.1)
    rw [identity,card_union_of_disjoint disj] at tc
    change Y.card = N.card at cells
    change Y.card = 8192
    omega

/-- For odd middle rank the discrepancy set is itself closed under
complementation, even though each of the individual sides is exchanged. -/
theorem error_set_complement_closed {k : ℕ} (hk : 3 ≤ k) (ho : Odd (k+1))
    (d : Paint k) (hd : ProperFaces d)
    {l : Fin (k+1)} {Q : Finset (Finset (Ground k))} {s : Finset (Ground k) → Bool}
    (fam : BipartiteVacantFamily d l Q s) {A B : Finset (Ground k)} (aq : A ∈ Q)
    (error : B ∈ distanceErrors Q s A) : Bᶜ ∈ distanceErrors Q s A := by
  obtain ⟨bq,no⟩ := mem_filter.mp error
  have ⟨bc, flip, _⟩ := vacant_component_obstruction hk ho d hd l Q s fam B bq
  have rank := ((mem_vacantBlocks d l A).mp (fam.contained aq)).1
  have odd : Odd A.card := by
    obtain ⟨t,ht⟩ := ho
    exact ⟨t-1,by omega⟩
  have eq : A ∩ Bᶜ = A \ B := by ext x; simp [mem_sdiff]
  have pair := card_sdiff_add_card_inter A B
  rw [← eq] at pair
  have par : Even (A.card-(A ∩ Bᶜ).card) ↔ ¬Even (A.card-(A ∩ B).card) := by
    simp only [Nat.even_iff,Nat.odd_iff] at odd ⊢
    omega
  apply mem_filter.mpr
  refine ⟨bc,?_⟩
  change s B ≠ distanceSide (s A) (A.card - (A ∩ B).card) at no
  by_cases e : Even (A.card - (A ∩ B).card)
  · have ne := mt par.mp (not_not.mpr e)
    cases ba : s B <;> cases bb : s Bᶜ <;> cases aa : s A <;>
      simp_all [distanceSide]
  · have ee := par.mpr e
    cases ba : s B <;> cases bb : s Bᶜ <;> cases aa : s A <;>
      simp_all [distanceSide]

/-- An occupied section attaining its trade minimum is parametrized by the
traces on its root outside the section. -/
theorem minimal_section_traces {k : ℕ} (hk : 3 ≤ k) (d : Paint k) (hd : ProperFaces d)
    {l : Fin (k+1)} {Q : Finset (Finset (Ground k))} {s : Finset (Ground k) → Bool}
    (fam : BipartiteVacantFamily d l Q s) {B I : Finset (Ground k)} (bq : B ∈ Q) (sub : I ⊆ B)
    (size : (Q.filter (I ⊆ ·)).card = 2^(B.card-I.card)) :
    ((Q.filter (I ⊆ ·)).image ((B \ I) ∩ ·) = (B \ I).powerset) ∧
    Set.InjOn ((B \ I) ∩ ·) (Q.filter (I ⊆ ·)) := by
  let P := Q.filter (I ⊆ ·)
  let R := B \ I
  let trace (C : Finset (Ground k)) := R ∩ C
  have eq : P.image trace = R.powerset := by
    ext J
    constructor
    · rintro hi
      obtain ⟨C,_,rfl⟩ := mem_image.mp hi
      exact mem_powerset.mpr inter_subset_left
    · intro jR
      have js := mem_powerset.mp jR
      obtain ⟨C,cq,tc⟩ := vacancy_every_trace hk d hd fam bq (J ∪ I)
        (union_subset (js.trans sdiff_subset) sub)
      have ic : I ⊆ C := fun x xi => (mem_inter.mp (tc.symm ▸ mem_union_right J xi)).2
      apply mem_image.mpr
      refine ⟨C,mem_filter.mpr ⟨cq,ic⟩,?_⟩
      ext x
      have t : x ∈ B ∩ C ↔ x ∈ J ∪ I := by rw [tc]
      have h : x ∈ J → x ∈ B ∧ x ∉ I := fun h => mem_sdiff.mp (js h)
      simp only [trace,R,mem_inter,mem_sdiff,mem_union] at t ⊢
      tauto
  refine ⟨eq,card_image_iff.mp ?_⟩
  rw [eq,card_powerset,card_sdiff_of_subset sub]
  exact size.symm

private def togglePoint {α : Type*} [DecidableEq α] (a : α) (J : Finset α) :=
  if a ∈ J then J.erase a else insert a J

private theorem toggle_mem {α : Type*} [DecidableEq α] {a x : α} (J : Finset α) :
    x ∈ togglePoint a J ↔ if x = a then x ∉ J else x ∈ J := by
  by_cases h : a ∈ J <;> by_cases ex : x = a <;> simp [togglePoint,h,ex,mem_erase,mem_insert]

private theorem toggle_twice {α : Type*} [DecidableEq α] (a : α) (J : Finset α) :
    togglePoint a (togglePoint a J) = J := by
  ext x
  by_cases h : x = a <;> simp [toggle_mem,h]

private theorem coincidence_half_powerset {α : Type*} [DecidableEq α] {R : Finset α} {a b : α}
    (aR : a ∈ R) (ne : a ≠ b) :
    2*(R.powerset.filter (fun J => a ∈ J ↔ b ∈ J)).card = R.powerset.card := by
  let P := R.powerset.filter (fun J => a ∈ J ↔ b ∈ J)
  let N := R.powerset.filter (fun J => ¬(a ∈ J ↔ b ∈ J))
  have maps (J : Finset α) (jR : J ⊆ R) : togglePoint a J ⊆ R := by
    intro x hx
    have dec := (toggle_mem J).mp hx
    by_cases h : x=a
    · exact h.symm ▸ aR
    · exact jR (by simpa [h] using dec)
  have coincidence (J : Finset α) : (a ∈ togglePoint a J ↔ b ∈ togglePoint a J) ↔
      ¬(a ∈ J ↔ b ∈ J) := by
    rw [toggle_mem, toggle_mem]
    simp only [if_neg ne.symm]
    tauto
  have eq : P.card = N.card := by
    apply card_bij (fun J _ => togglePoint a J)
    · intro J jP
      obtain ⟨jr,hj⟩ := mem_filter.mp jP
      exact mem_filter.mpr ⟨mem_powerset.mpr (maps J (mem_powerset.mp jr)),
        fun h => ((coincidence J).mp h) hj⟩
    · intro J _ K _ he
      simpa only [toggle_twice] using congrArg (togglePoint a) he
    · intro K kN
      obtain ⟨kr,hk⟩ := mem_filter.mp kN
      exact ⟨togglePoint a K,mem_filter.mpr
        ⟨mem_powerset.mpr (maps K (mem_powerset.mp kr)),(coincidence K).mpr hk⟩,toggle_twice a K⟩
  have total := (R.powerset).card_filter_add_card_filter_not (fun J => a ∈ J ↔ b ∈ J)
  change P.card+N.card=R.powerset.card at total
  change 2*P.card=R.powerset.card
  omega

private theorem coincidence_half_section {k : ℕ} (hk : 3 ≤ k) (d : Paint k) (hd : ProperFaces d)
    {l : Fin (k+1)} {Q : Finset (Finset (Ground k))} {s : Finset (Ground k) → Bool}
    (fam : BipartiteVacantFamily d l Q s) {B I : Finset (Ground k)} (bq : B ∈ Q) (sub : I ⊆ B)
    (size : (Q.filter (I ⊆ ·)).card = 2^(B.card-I.card)) {a b : Ground k}
    (aR : a ∈ B \ I) (bR : b ∈ B \ I) (ne : a ≠ b) :
    2*((Q.filter (I ⊆ ·)).filter (fun C => a ∈ C ↔ b ∈ C)).card = (Q.filter (I ⊆ ·)).card := by
  let P := Q.filter (I ⊆ ·)
  let R := B \ I
  let trace (C : Finset (Ground k)) := R ∩ C
  obtain ⟨eq,inj⟩ := minimal_section_traces hk d hd fam bq sub size
  change P.image trace = _ at eq
  change Set.InjOn trace P at inj
  let Y := P.filter (fun C => a ∈ C ↔ b ∈ C)
  have char (C : Finset (Ground k)) :
      (a ∈ trace C ↔ b ∈ trace C) ↔ (a ∈ C ↔ b ∈ C) := by
    simp [trace,aR,bR,R]
  have same : Y.image trace = R.powerset.filter (fun J => a ∈ J ↔ b ∈ J) := by
    ext J
    constructor
    · intro h
      obtain ⟨C,hC,rfl⟩ := mem_image.mp h
      obtain ⟨cp,good⟩ := mem_filter.mp hC
      exact mem_filter.mpr ⟨eq ▸ mem_image.mpr ⟨C,cp,rfl⟩,(char C).mpr good⟩
    · intro h
      obtain ⟨jr,good⟩ := mem_filter.mp h
      obtain ⟨C,cp,rfl⟩ := mem_image.mp (eq.symm ▸ jr)
      exact mem_image.mpr ⟨C,mem_filter.mpr ⟨cp,(char C).mp good⟩,rfl⟩
  have half := coincidence_half_powerset aR ne
  rw [← same,card_image_of_injOn (inj.mono (show Y ⊆ P from filter_subset _ _))] at half
  rw [← eq,card_image_of_injOn inj] at half
  exact half

/-- The both-present portion of an error row is half its size. -/
private theorem errors_both_half_16 (d : Paint 16) (hd : ProperFaces d)
    {l : Fin 17} {Q : Finset (Finset (Ground 16))} {s : Finset (Ground 16) → Bool}
    (fam : BipartiteVacantFamily d l Q s) {A : Finset (Ground 16)} (aq : A ∈ Q)
    {a b : Ground 16} (same : ∀ C ∈ distanceErrors Q s A, a ∈ C ↔ b ∈ C) :
    2*((distanceErrors Q s A).filter (fun C => a ∈ C ∧ b ∈ C)).card =
      (distanceErrors Q s A).card := by
  let E := distanceErrors Q s A
  let Y := E.filter (fun C => a ∈ C ∧ b ∈ C)
  let N := E.filter (fun C => a ∉ C ∧ b ∉ C)
  have closed : ∀ C ∈ E, Cᶜ ∈ E := fun _ hc =>
    error_set_complement_closed (by decide) (by decide) d hd fam aq hc
  have diag := (two_point_cells E closed a b).1
  have cover : Y ∪ N = E := by
    ext C
    simp only [Y,N,mem_union,mem_filter]
    by_cases e : C ∈ E
    · have t := same C e
      tauto
    · tauto
  have disj : Disjoint Y N := disjoint_left.mpr (fun _ yh nh =>
    (mem_filter.mp nh).2.1 (mem_filter.mp yh).2.1)
  have total := card_union_of_disjoint disj
  rw [cover] at total
  change Y.card=N.card at diag
  change 2*Y.card=E.card
  omega

/-- A two-point section of first-gap size detects all errors of the root
in that section, via any other defective pair fully contained in the
chosen section block. -/
theorem saturated_section_detects_errors_16 (d : Paint 16) (hd : ProperFaces d)
    {l : Fin 17} {Q : Finset (Finset (Ground 16))} {s : Finset (Ground 16) → Bool}
    (fam : BipartiteVacantFamily d l Q s) (size : Q.card = 49152)
    {A B : Finset (Ground 16)} (aq : A ∈ Q) (bq : B ∈ Q) {a b x y : Ground 16}
    (ne : a ≠ b) (hne : x ≠ y) (sub : ({a,b} : Finset _) ⊆ B)
    (sx : x ∈ B \ ({a,b} : Finset _)) (sy : y ∈ B \ ({a,b} : Finset _))
    (hsec : (Q.filter (fun C => a ∈ C ∧ b ∈ C)).card = 8192)
    (same : ∀ C ∈ distanceErrors Q s A, a ∈ C ↔ b ∈ C)
    (also : ∀ C ∈ distanceErrors Q s A, x ∈ C ↔ y ∈ C) :
    ((Q.filter (fun C => a ∈ C ∧ b ∈ C)).filter (fun C => x ∈ C ↔ y ∈ C)) =
      (distanceErrors Q s A).filter (fun C => a ∈ C ∧ b ∈ C) := by
  let P := Q.filter (fun C => a ∈ C ∧ b ∈ C)
  let E := distanceErrors Q s A
  let D := P.filter (fun C => x ∈ C ↔ y ∈ C)
  let Y := E.filter (fun C => a ∈ C ∧ b ∈ C)
  have rank := ((mem_vacantBlocks d l B).mp (fam.contained bq)).1
  have bid : B.card = 15 := by simpa using rank
  have er := distance_error_count (by decide) d hd l Q s fam A aq
  norm_num at er
  have min : (Q.filter (({a,b} : Finset _) ⊆ ·)).card = 2^(B.card-({a,b} : Finset _).card) := by
    rw [bid,card_pair ne]
    simpa [insert_subset_iff,singleton_subset_iff] using hsec
  have half := coincidence_half_section (by decide) d hd fam bq sub min sx sy hne
  simp only [insert_subset_iff,singleton_subset_iff] at half
  have half' := errors_both_half_16 d hd fam aq same
  change 2*D.card=P.card at half
  change 2*Y.card=E.card at half'
  change P.card = 8192 at hsec
  change Q.card = 32768 + 2*E.card at er
  have sub' : Y ⊆ D := by
    intro C hC
    obtain ⟨he,ha⟩ := mem_filter.mp hC
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp he).1,ha⟩,also C he⟩
  exact (eq_of_subset_of_card_le sub' (by omega)).symm

/-- In a first-gap family a single error cannot contain both points of
three disjoint pairs on which all errors coincide, if the first section
already attains its minimum. -/
theorem first_gap_no_three_double_pairs_16 (d : Paint 16) (hd : ProperFaces d)
    {l : Fin 17} {Q : Finset (Finset (Ground 16))} {s : Finset (Ground 16) → Bool}
    (fam : BipartiteVacantFamily d l Q s) (size : Q.card = 49152)
    {A B : Finset (Ground 16)} (aq : A ∈ Q) (bq : B ∈ Q)
    {a b x y u v : Ground 16} (ne : a ≠ b) (xy : x ≠ y) (uv : u ≠ v)
    (sub : ({a,b} : Finset _) ⊆ B)
    (sx : x ∈ B \ ({a,b} : Finset _)) (sy : y ∈ B \ ({a,b} : Finset _))
    (su : u ∈ B \ ({a,b} : Finset _)) (sv : v ∈ B \ ({a,b} : Finset _))
    (ux : u ≠ x) (uy : u ≠ y)
    (hsec : (Q.filter (fun C => a ∈ C ∧ b ∈ C)).card = 8192)
    (same : ∀ C ∈ distanceErrors Q s A, a ∈ C ↔ b ∈ C)
    (also : ∀ C ∈ distanceErrors Q s A, x ∈ C ↔ y ∈ C)
    (third : ∀ C ∈ distanceErrors Q s A, u ∈ C ↔ v ∈ C) : False := by
  let I : Finset (Ground 16) := {a,b}
  let P := Q.filter (I ⊆ ·)
  have rank : B.card = 15 := ((mem_vacantBlocks d l B).mp (fam.contained bq)).1
  have min : P.card = 2^(B.card-I.card) := by
    rw [rank,show I.card=2 from card_pair ne]
    simpa [P,I,insert_subset_iff,singleton_subset_iff] using hsec
  obtain ⟨onto,_⟩ := minimal_section_traces (by decide) d hd fam bq sub min
  have single : ({u} : Finset _) ⊆ B \ I := singleton_subset_iff.mpr su
  have j : ({u} : Finset _) ∈ P.image ((B \ I) ∩ ·) := by
    rw [onto]; exact mem_powerset.mpr single
  obtain ⟨C,cp,trace⟩ := mem_image.mp j
  have both : a ∈ C ∧ b ∈ C := by
    simpa only [P,I,mem_filter,insert_subset_iff,singleton_subset_iff] using (mem_filter.mp cp).2
  have on (z : Ground 16) (hz : z ∈ B \ I) : z ∈ C ↔ z=u := by
    have eq : z ∈ (B \ I) ∩ C ↔ z ∈ ({u} : Finset _) := by rw [trace]
    simpa [hz] using eq
  have coincident : x ∈ C ↔ y ∈ C := by
    rw [on x sx,on y sy]
    simp [ux.symm,uy.symm]
  have char := saturated_section_detects_errors_16 d hd fam size aq bq ne xy sub sx sy hsec same also
  have cm : C ∈ ((Q.filter (fun D => a ∈ D ∧ b ∈ D)).filter (fun D => x ∈ D ↔ y ∈ D)) :=
    mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp cp).1,both⟩,coincident⟩
  rw [char] at cm
  have conflict := third C (mem_filter.mp cm).1
  exact uv.symm ((on v sv).mp (conflict.mp ((on u su).mpr rfl)))

/-- The exchanges at a block of a single-label component give a bijection
between its inside and outside points. -/
theorem root_exchange_matching_16 (d : Paint 16) (hd : ProperFaces d)
    {l : Fin 17} {Q : Finset (Finset (Ground 16))} {s : Finset (Ground 16) → Bool}
    (fam : BipartiteVacantFamily d l Q s) {A : Finset (Ground 16)} (aq : A ∈ Q) :
    ∃ mate : ↥A ≃ ↥(Aᶜ : Finset (Ground 16)), ∀ x : ↥A,
      insert (mate x).val (A.erase x.val) ∈ Q ∧ s A ≠ s (insert (mate x).val (A.erase x.val)) := by
  classical
  have pick (x : ↥A) := vacancy_exchange (by decide) d hd fam A aq x.val x.property
  let mate (x : ↥A) : ↥(Aᶜ : Finset (Ground 16)) :=
    ⟨(pick x).choose,mem_compl.mpr (pick x).choose_spec.1⟩
  have fresh (x : ↥A) : (mate x).val ∉ A := (pick x).choose_spec.1
  have swapped (x : ↥A) : insert (mate x).val (A.erase x.val) ∈ Q ∧
      s A ≠ s (insert (mate x).val (A.erase x.val)) := (pick x).choose_spec.2
  have rank : A.card = 15 := ((mem_vacantBlocks d l A).mp (fam.contained aq)).1
  have inj : Function.Injective mate := by
    intro x y h
    by_contra ne
    let z := (mate x).val
    let C := insert z (A.erase x.val)
    let D := insert z (A.erase y.val)
    have cq : C ∈ Q := (swapped x).1
    have dq : D ∈ Q := by have p := (swapped y).1; rw [← h] at p; exact p
    have zA : z ∉ A := fresh x
    have xy : x.val ≠ y.val := fun h => ne (Subtype.ext h)
    have cl : A ≠ C := fun e => zA (e.symm ▸ mem_insert_self _ _)
    have dl : A ≠ D := fun e => zA (e.symm ▸ mem_insert_self _ _)
    have cd : C ≠ D := by
      intro e
      have xd : x.val ∈ D := mem_insert_of_mem (mem_erase.mpr ⟨xy,x.property⟩)
      have xc : x.val ∈ C := e.symm ▸ xd
      have zz : x.val ≠ z := fun e => zA (e ▸ x.property)
      simp [C,zz] at xc
    let T : Finset (Ground 16) := (insert z A)ᶜ
    have rT : T.card = 14 := by
      dsimp [T]
      rw [card_compl,card_insert_of_notMem zA,rank]
      decide
    let V := (vacantBlocks d l).filter (T ⊆ ·)
    have inV (B : Finset (Ground 16)) (bq : B ∈ Q) (sub : B ⊆ insert z A) : Bᶜ ∈ V := by
      have closed := (vacant_component_obstruction (by decide) (by decide) d hd l Q s fam B bq).1
      refine mem_filter.mpr ⟨fam.contained closed,?_⟩
      intro p hp
      exact mem_compl.mpr (fun hit => (mem_compl.mp hp) (sub hit))
    have av := inV A aq (subset_insert _ _)
    have cv := inV C cq (insert_subset_insert _ (erase_subset _ _))
    have dv := inV D dq (insert_subset_insert _ (erase_subset _ _))
    have lo : 3 ≤ V.card := by
      apply (two_lt_card_iff).mpr
      refine ⟨Aᶜ,Cᶜ,Dᶜ,av,cv,dv,?_,?_,?_⟩
      · intro e; exact cl (by simpa using congrArg (fun B : Finset (Ground 16) => Bᶜ) e)
      · intro e; exact dl (by simpa using congrArg (fun B : Finset (Ground 16) => Bᶜ) e)
      · intro e; exact cd (by simpa using congrArg (fun B : Finset (Ground 16) => Bᶜ) e)
    have hi := vacant_star_count (by decide) d hd l T rT
    change V.card = _ at hi
    split_ifs at hi <;> omega
  have bij : Function.Bijective mate := (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨inj,by rw [Fintype.card_coe,Fintype.card_coe,card_compl,Fintype.card_fin,rank]⟩
  exact ⟨Equiv.ofBijective mate bij,swapped⟩

theorem coincidence_count_matching_16 {A B : Finset (Ground 16)} (a15 : A.card = 15)
    (b15 : B.card = 15) (mate : ↥A ≃ ↥(Aᶜ : Finset (Ground 16))) :
    ((Finset.univ : Finset ↥A).filter (fun x => x.val ∈ B ↔ (mate x).val ∈ B)).card =
      2*((Finset.univ : Finset ↥A).filter (fun x => x.val ∈ B ∧ (mate x).val ∈ B)).card := by
  let U := (Finset.univ : Finset ↥A).filter (fun x => x.val ∈ B)
  let V := (Finset.univ : Finset ↥A).filter (fun x => (mate x).val ∈ B)
  let P := U ∩ V
  let N := Finset.univ \ (U ∪ V)
  let D := (Finset.univ : Finset ↥A).filter (fun x => x.val ∈ B ↔ (mate x).val ∈ B)
  have uc : U.card = (A ∩ B).card := by
    apply card_bij (fun x _ => x.val)
    · intro x hx
      exact mem_inter.mpr ⟨x.property,(mem_filter.mp hx).2⟩
    · exact fun x _ y _ he => Subtype.ext he
    · intro x hx
      obtain ⟨xa,xb⟩ := mem_inter.mp hx
      exact ⟨⟨x,xa⟩,mem_filter.mpr ⟨mem_univ _,xb⟩,rfl⟩
  have vc : V.card = ((Aᶜ : Finset (Ground 16)) ∩ B).card := by
    apply card_bij (fun x _ => (mate x).val)
    · intro x hx
      exact mem_inter.mpr ⟨(mate x).property,(mem_filter.mp hx).2⟩
    · exact fun x _ y _ he => mate.injective (Subtype.ext he)
    · intro x hx
      obtain ⟨xa,xb⟩ := mem_inter.mp hx
      let y : ↥(Aᶜ : Finset (Ground 16)) := ⟨x,xa⟩
      let w := mate.symm y
      have e : (mate w).val=x := congrArg Subtype.val (mate.apply_symm_apply y)
      exact ⟨w,mem_filter.mpr ⟨mem_univ _,e.symm ▸ xb⟩,e⟩
  have partition : (A ∩ B) ∪ ((Aᶜ : Finset (Ground 16)) ∩ B) = B := by
    ext x
    simp
    tauto
  have dis : Disjoint (A ∩ B) ((Aᶜ : Finset (Ground 16)) ∩ B) := disjoint_left.mpr
    (fun _ u v => (mem_compl.mp (mem_inter.mp v).1) ((mem_inter.mp u).1))
  have uv : U.card + V.card = 15 := by
    rw [uc,vc,← card_union_of_disjoint dis,partition,b15]
  have total := card_union_add_card_inter U V
  have nus := card_sdiff_of_subset (subset_univ (U ∪ V))
  rw [card_univ,Fintype.card_coe,a15] at nus
  have e : D=P ∪ N := by
    ext x
    simp only [D,P,N,U,V,mem_filter,mem_univ,true_and,mem_union,mem_inter,mem_sdiff]
    tauto
  have pn : Disjoint P N := disjoint_left.mpr fun _ pin nin =>
    ((mem_sdiff.mp nin).2 (mem_union_left _ (mem_inter.mp pin).1))
  have count := card_union_of_disjoint pn
  rw [←e] at count
  have pc : P=(Finset.univ : Finset ↥A).filter (fun x => x.val ∈ B ∧ (mate x).val ∈ B) := by
    ext x; simp [P,U,V]
  rw [← pc]
  change D.card=2*P.card
  change (U ∪ V).card+P.card=U.card+V.card at total
  change N.card=15-(U ∪ V).card at nus
  omega

/-- Every first-gap family would have at most four defective exchanges at
every block. This follows without assuming a published trade normal form. -/
theorem first_gap_defective_degree_16 (d : Paint 16) (hd : ProperFaces d)
    {l : Fin 17} {Q : Finset (Finset (Ground 16))} {s : Finset (Ground 16) → Bool}
    (fam : BipartiteVacantFamily d l Q s) (size : Q.card=49152)
    {A : Finset (Ground 16)} (aq : A ∈ Q) (mate : ↥A ≃ ↥(Aᶜ : Finset (Ground 16)))
    (swap : ∀ x : ↥A, insert (mate x).val (A.erase x.val) ∈ Q ∧
      s A ≠ s (insert (mate x).val (A.erase x.val))) :
    ((Finset.univ : Finset ↥A).filter
      (fun x => ∃ B ∈ Q, x.val ∈ B ↔ (mate x).val ∈ B)).card ≤ 4 := by
  classical
  let E := distanceErrors Q s A
  have ec := distance_error_count (by decide) d hd l Q s fam A aq
  norm_num at ec
  have pos : 0 < E.card := by
    change Q.card=32768+2*E.card at ec
    omega
  obtain ⟨B,be⟩ := card_pos.mp pos
  have bq := (mem_filter.mp be).1
  have a15 : A.card=15 := ((mem_vacantBlocks d l A).mp (fam.contained aq)).1
  have b15 : B.card=15 := ((mem_vacantBlocks d l B).mp (fam.contained bq)).1
  have fresh (x : ↥A) : (mate x).val ∉ A := mem_compl.mp (mate x).property
  have saturation (x : ↥A) (w : ∃ C ∈ Q, x.val ∈ C ↔ (mate x).val ∈ C) :=
    equality_exchange_saturation_16 d hd fam size aq x.property (fresh x)
      (swap x).1 (swap x).2 w
  have defeq : (Finset.univ : Finset ↥A).filter
      (fun x => ∃ C ∈ Q, x.val ∈ C ↔ (mate x).val ∈ C) =
      Finset.univ.filter (fun x => x.val ∈ B ↔ (mate x).val ∈ B) := by
    ext x
    simp only [mem_filter,mem_univ,true_and]
    exact ⟨fun w => (saturation x w).1 B be,fun h => ⟨B,bq,h⟩⟩
  rw [defeq,coincidence_count_matching_16 a15 b15 mate]
  suffices small : ((Finset.univ : Finset ↥A).filter
      (fun x => x.val ∈ B ∧ (mate x).val ∈ B)).card ≤ 2 by omega
  by_contra! many
  obtain ⟨i,j,k,ib,jb,kb,ij,ik,jk⟩ := (two_lt_card_iff).mp many
  have iboth := (mem_filter.mp ib).2
  have jboth := (mem_filter.mp jb).2
  have kboth := (mem_filter.mp kb).2
  have sat (x : ↥A) (h : x.val ∈ B ∧ (mate x).val ∈ B) :=
    saturation x ⟨B,bq,by simp [h.1,h.2]⟩
  have inOutside (x : ↥A) (h : x.val ∈ B ∧ (mate x).val ∈ B) (xn : x ≠ i) :
      x.val ∈ B \ ({i.val,(mate i).val} : Finset _) ∧
      (mate x).val ∈ B \ ({i.val,(mate i).val} : Finset _) := by
    have ne : x.val ≠ i.val := fun e => xn (Subtype.ext e)
    have nmate : (mate x).val ≠ (mate i).val := fun e => xn (mate.injective (Subtype.ext e))
    have cross1 : x.val ≠ (mate i).val := fun e => (fresh i) (e ▸ x.property)
    have cross2 : (mate x).val ≠ i.val := fun e => (fresh x) (e.symm ▸ i.property)
    exact ⟨by simp [mem_sdiff,h.1,ne,cross1],by simp [mem_sdiff,h.2,cross2,nmate]⟩
  have distinct (x : ↥A) : x.val ≠ (mate x).val := fun e => (fresh x) (e ▸ x.property)
  exact first_gap_no_three_double_pairs_16 d hd fam size aq bq (distinct i) (distinct j) (distinct k)
    (by simpa only [insert_subset_iff,singleton_subset_iff] using iboth)
    (inOutside j jboth ij.symm).1 (inOutside j jboth ij.symm).2
    (inOutside k kboth ik.symm).1 (inOutside k kboth ik.symm).2
    (fun e => jk (Subtype.ext e.symm)) (fun e => (fresh j) (e ▸ k.property))
    (sat i iboth).2 (sat i iboth).1 (sat j jboth).1 (sat k kboth).1

#print axioms root_exchange_matching_16
#print axioms first_gap_defective_degree_16
#print axioms saturated_section_detects_errors_16
#print axioms first_gap_no_three_double_pairs_16
#print axioms minimal_section_traces
#print axioms equality_exchange_saturation_16
#print axioms error_set_complement_closed
#print axioms exchange_error_xor
#print axioms exchange_error_eq_of_split

end Erdos835Links
