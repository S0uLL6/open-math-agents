import research.Erdos835.Johnson.SecondFloor

namespace Erdos835Links

open Finset
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

private theorem trace_count_with_mask {Q : Finset (Finset (Ground 16))}
    (d : Paint 16) (hd : ProperFaces d) {l : Fin 17} {s : Finset (Ground 16) → Bool}
    (fam : BipartiteVacantFamily d l Q s) {B K : Finset (Ground 16)} (bq : B ∈ Q)
    (kb : K ⊆ B) (V : Finset (Finset (Ground 16))) (vk : ∀ I ∈ V, I ⊆ K) :
    V.card * 2^(15-K.card) ≤ (Q.filter (fun C => K ∩ C ∈ V)).card := by
  classical
  let R := B \ K
  let M := V ×ˢ R.powerset
  let f (v : Finset (Ground 16) × Finset (Ground 16)) := v.1 ∪ v.2
  let N := Q.filter (fun C => K ∩ C ∈ V)
  have first (I J : Finset (Ground 16)) (ik : I ⊆ K) (jr : J ⊆ R) :
      K ∩ (I ∪ J) = I := by
    ext x
    have h₁ := @ik x
    have h₂ (h : x ∈ J) := (mem_sdiff.mp (jr h)).2
    simp only [mem_inter,mem_union]
    tauto
  have second (I J : Finset (Ground 16)) (ik : I ⊆ K) (jr : J ⊆ R) :
      R ∩ (I ∪ J) = J := by
    ext x
    have h₁ (h : x ∈ R) := (mem_sdiff.mp h).2
    have h₂ := @ik x
    have h₃ := @jr x
    simp only [mem_inter,mem_union]
    tauto
  have mif : M.image f ⊆ N.image (B ∩ ·) := by
    intro I hi
    obtain ⟨⟨U,J⟩,mem,rfl⟩ := mem_image.mp hi
    obtain ⟨uv,hj⟩ := mem_product.mp mem
    have jr := mem_powerset.mp hj
    have ik := vk U uv
    have jb : J ⊆ B := jr.trans sdiff_subset
    obtain ⟨C,cq,tr⟩ := vacancy_every_trace (by decide) d hd fam bq (U ∪ J)
      (union_subset (ik.trans kb) jb)
    have seek : K ∩ C = U := by
      calc
        K ∩ C = K ∩ (B ∩ C) := by rw [← inter_assoc,inter_eq_left.mpr kb]
        _ = U := by rw [tr,first U J ik jr]
    exact mem_image.mpr ⟨C,mem_filter.mpr ⟨cq,seek.symm ▸ uv⟩,tr⟩
  have inject : Set.InjOn f M := by
    intro ⟨I,J⟩ h ⟨I',J'⟩ h' equality
    obtain ⟨iv,jr⟩ := mem_product.mp h
    obtain ⟨iv',jr'⟩ := mem_product.mp h'
    change I ∪ J = I' ∪ J' at equality
    have a := congrArg (K ∩ ·) equality
    have b := congrArg (R ∩ ·) equality
    rw [first I J (vk I iv) (mem_powerset.mp jr),first I' J' (vk I' iv') (mem_powerset.mp jr')] at a
    rw [second I J (vk I iv) (mem_powerset.mp jr),second I' J' (vk I' iv') (mem_powerset.mp jr')] at b
    exact Prod.ext a b
  have bound := (card_le_card mif).trans card_image_le
  rw [card_image_of_injOn inject] at bound
  change (V ×ˢ (B \ K).powerset).card ≤ _ at bound
  have rank : B.card = 15 := ((mem_vacantBlocks d l B).mp (fam.contained bq)).1
  rwa [card_product,card_powerset,card_sdiff_of_subset kb,rank] at bound

private theorem defect_bounds (d : Paint 16) (hd : ProperFaces d)
    {l : Fin 17} {Q : Finset (Finset (Ground 16))} {s : Finset (Ground 16) → Bool}
    (fam : BipartiteVacantFamily d l Q s) {A : Finset (Ground 16)} (aq : A ∈ Q)
    {x y : Ground 16} (xa : x ∈ A) (ya : y ∉ A)
    (cq : insert y (A.erase x) ∈ Q) (opp : s A ≠ s (insert y (A.erase x)))
    (witness : ∃ B ∈ Q, x ∈ B ↔ y ∈ B) :
    (Q.filter (fun B => x∈B ↔ y∈B)).card ≤ Q.card-32768 ∧
    8192 ≤ ((distanceErrors Q s A).filter (fun B => x∈B ↔ y∈B)).card ∧
    2*((distanceErrors Q s A).filter (fun B => ¬(x∈B ↔ y∈B))).card ≤ Q.card-49152 := by
  classical
  let E := distanceErrors Q s A
  let F := distanceErrors Q s (insert y (A.erase x))
  let P (B : Finset (Ground 16)) := x ∈ B ↔ y ∈ B
  let T := Q.filter P
  let Y := E.filter P
  let Z := F.filter P
  have pair (B : Finset (Ground 16)) (bq : B∈Q) :
      (¬(B∈E ↔ B∈F)) ↔ P B :=
    exchange_error_xor Q s xa ya bq opp
  have eq : Y ∪ Z = T := by
    ext B
    have ess : B∈E → B∈Q := fun h => (mem_filter.mp h).1
    have fss : B∈F → B∈Q := fun h => (mem_filter.mp h).1
    simp only [Y,Z,T,mem_union,mem_filter]
    by_cases bq : B∈Q
    · have h := pair B bq
      tauto
    · tauto
  have disj : Disjoint Y Z := disjoint_left.mpr (by
    intro B bY bZ
    obtain ⟨e,t⟩ := mem_filter.mp bY
    obtain ⟨f,_⟩ := mem_filter.mp bZ
    exact ((pair B (mem_filter.mp e).1).mpr t) (iff_of_true e f))
  have agree : E.filter (fun B => ¬P B) = F.filter (fun B => ¬P B) := by
    ext B
    have ess : B∈E → B∈Q := fun h => (mem_filter.mp h).1
    have fss : B∈F → B∈Q := fun h => (mem_filter.mp h).1
    simp only [mem_filter]
    by_cases bq : B∈Q
    · have h := pair B bq
      tauto
    · tauto
  have count := card_union_of_disjoint disj
  rw [eq] at count
  have ep := E.card_filter_add_card_filter_not P
  have fp := F.card_filter_add_card_filter_not P
  rw [← agree] at fp
  change Y.card + (E.filter fun B => ¬P B).card = E.card at ep
  change Z.card + (E.filter fun B => ¬P B).card = F.card at fp
  have ea := distance_error_count (by decide) d hd l Q s fam A aq
  have ec := distance_error_count (by decide) d hd l Q s fam _ cq
  norm_num at ea ec
  change Q.card = 32768+2*E.card at ea
  change Q.card = 32768+2*F.card at ec
  obtain ⟨B,bq,same⟩ := witness
  have minimum := many_coincident (k:=16) (by decide) (by decide) d hd fam x y
    (fun e => ya (e ▸ xa)) bq same
  norm_num at minimum
  change 16384 ≤ T.card at minimum
  change T.card ≤ _ ∧ 8192 ≤ Y.card ∧ 2*(E.filter fun B => ¬P B).card ≤ _
  omega

private theorem section_has_split (d : Paint 16) (hd : ProperFaces d)
    {l : Fin 17} {Q : Finset (Finset (Ground 16))} {s : Finset (Ground 16) → Bool}
    (fam : BipartiteVacantFamily d l Q s) {B : Finset (Ground 16)} (bq : B∈Q)
    {a b x y : Ground 16} (ha : a∈B) (hb : b∈B) (hx : x∈B) (hy : y∈B)
    (ab : a≠b) (ax : a≠x) (ay : a≠y) (bx : b≠x) (by' : b≠y) (xy : x≠y) :
    4096 ≤ (Q.filter (fun C => (a∈C ∧ b∈C) ∧ ¬(x∈C ↔ y∈C))).card := by
  classical
  let K : Finset (Ground 16) := {a,b,x,y}
  let I : Finset (Ground 16) := {a,b,x}
  let J : Finset (Ground 16) := {a,b,y}
  let V : Finset (Finset (Ground 16)) := {I,J}
  have kb : K ⊆ B := by simp [K,ha,hb,hx,hy,insert_subset_iff,singleton_subset_iff]
  have vk : ∀ M∈V, M⊆K := by
    intro M hm
    simp only [V,mem_insert,mem_singleton] at hm
    rcases hm with rfl|rfl <;> simp [I,J,K,insert_subset_iff,singleton_subset_iff]
  have kc : K.card = 4 := by
    simp [K,card_insert_of_notMem,ab,ax,ay,bx,by',xy]
  have ij : I ≠ J := by
    intro e
    have xj : x∈J := e ▸ (by simp [I] : x∈I)
    simp [J,ax.symm,bx.symm,xy] at xj
  have bound := trace_count_with_mask d hd fam bq kb V vk
  rw [show V.card = 2 from card_pair ij,kc] at bound
  norm_num at bound
  apply bound.trans (card_le_card ?_)
  intro C hc
  obtain ⟨cq,t⟩ := mem_filter.mp hc
  have atPoint {M : Finset (Ground 16)} (e : K ∩ C = M) {z : Ground 16} (zk : z∈K) :
      z∈C ↔ z∈M := by rw [←e]; simp [zk]
  have ak : a∈K := by simp [K]
  have bk : b∈K := by simp [K]
  have xk : x∈K := by simp [K]
  have yk : y∈K := by simp [K]
  simp only [V,mem_insert,mem_singleton] at t
  refine mem_filter.mpr ⟨cq,?_⟩
  rcases t with e|e
  · rw [atPoint e ak,atPoint e bk,atPoint e xk,atPoint e yk]
    simp [I,ay.symm,by'.symm,xy.symm]
  · rw [atPoint e ak,atPoint e bk,atPoint e xk,atPoint e yk]
    simp [J,ax.symm,bx.symm,xy]

private theorem section_has_two_patterns (d : Paint 16) (hd : ProperFaces d)
    {l : Fin 17} {Q : Finset (Finset (Ground 16))} {s : Finset (Ground 16) → Bool}
    (fam : BipartiteVacantFamily d l Q s) {B : Finset (Ground 16)} (bq : B∈Q)
    {a b x y u v : Ground 16} (ha : a∈B) (hb : b∈B) (hx : x∈B) (hy : y∈B)
    (hu : u∈B) (hv : v∈B) (ab : a≠b) (ax : a≠x) (ay : a≠y) (au : a≠u) (av : a≠v)
    (bx : b≠x) (by' : b≠y) (bu : b≠u) (bv : b≠v)
    (xy : x≠y) (xu : x≠u) (xv : x≠v) (yu : y≠u) (yv : y≠v) (uv : u≠v) :
    2048 ≤ (Q.filter (fun C => ((a∈C ∧ b∈C) ∧ (x∈C ↔ y∈C)) ∧ ¬(u∈C ↔ v∈C))).card := by
  classical
  let K : Finset (Ground 16) := {a,b,x,y,u,v}
  let I : Finset (Ground 16) := {a,b,u}
  let J : Finset (Ground 16) := {a,b,v}
  let U : Finset (Ground 16) := {a,b,x,y,u}
  let W : Finset (Ground 16) := {a,b,x,y,v}
  let V : Finset (Finset (Ground 16)) := {I,J,U,W}
  have kb : K ⊆ B := by simp [K,ha,hb,hx,hy,hu,hv,insert_subset_iff,singleton_subset_iff]
  have vk : ∀ M∈V, M⊆K := by
    intro M hm
    simp only [V,mem_insert,mem_singleton] at hm
    rcases hm with rfl|rfl|rfl|rfl <;> simp [I,J,U,W,K,insert_subset_iff,singleton_subset_iff]
  have kc : K.card = 6 := by
    simp [K,card_insert_of_notMem,ab,ax,ay,au,av,bx,by',bu,bv,xy,xu,xv,yu,yv,uv]
  have ij : I ≠ J := by
    intro e
    have h : u∈J := e ▸ (by simp [I] : u∈I)
    simp [J,au.symm,bu.symm,uv] at h
  have iu : I ≠ U := by
    intro e
    have h : x∈I := e.symm ▸ (by simp [U] : x∈U)
    simp [I,ax.symm,bx.symm,xu] at h
  have iw : I ≠ W := by
    intro e
    have h : x∈I := e.symm ▸ (by simp [W] : x∈W)
    simp [I,ax.symm,bx.symm,xu] at h
  have ju : J ≠ U := by
    intro e
    have h : x∈J := e.symm ▸ (by simp [U] : x∈U)
    simp [J,ax.symm,bx.symm,xv] at h
  have jw : J ≠ W := by
    intro e
    have h : x∈J := e.symm ▸ (by simp [W] : x∈W)
    simp [J,ax.symm,bx.symm,xv] at h
  have uw : U ≠ W := by
    intro e
    have h : u∈W := e ▸ (by simp [U] : u∈U)
    simp [W,au.symm,bu.symm,xu.symm,yu.symm,uv] at h
  have vc : V.card = 4 := by
    simp [V,card_insert_of_notMem,ij,iu,iw,ju,jw,uw]
  have bound := trace_count_with_mask d hd fam bq kb V vk
  rw [vc,kc] at bound
  norm_num at bound
  apply bound.trans (card_le_card ?_)
  intro C hc
  obtain ⟨cq,t⟩ := mem_filter.mp hc
  have atPoint {M : Finset (Ground 16)} (e : K ∩ C = M) {z : Ground 16} (zk : z∈K) :
      z∈C ↔ z∈M := by rw [←e]; simp [zk]
  have ak : a∈K := by simp [K]
  have bk : b∈K := by simp [K]
  have xk : x∈K := by simp [K]
  have yk : y∈K := by simp [K]
  have uk : u∈K := by simp [K]
  have vk' : v∈K := by simp [K]
  simp only [V,mem_insert,mem_singleton] at t
  refine mem_filter.mpr ⟨cq,?_⟩
  rcases t with e|e|e|e <;>
    rw [atPoint e ak,atPoint e bk,atPoint e xk,atPoint e yk,atPoint e uk,atPoint e vk'] <;>
    simp [I,J,U,W,ax.symm,bx.symm,ay.symm,by'.symm,xu,xv,yu,yv,
      au.symm,bu.symm,av.symm,bv.symm,xu.symm,yu.symm,xv.symm,yv.symm,uv,uv.symm]

private theorem coincidence_double {P : Finset (Finset (Ground 16))}
    (closed : ∀ C∈P, Cᶜ∈P) (a b : Ground 16) :
    (P.filter (fun C => a∈C ↔ b∈C)).card =
      2*(P.filter (fun C => a∈C ∧ b∈C)).card := by
  let Y := P.filter (fun C => a∈C ∧ b∈C)
  let N := P.filter (fun C => a∉C ∧ b∉C)
  have cells := (two_point_cells P closed a b).1
  have eq : P.filter (fun C => a∈C ↔ b∈C) = Y ∪ N := by
    ext C
    simp only [Y,N,mem_union,mem_filter]
    tauto
  have disj : Disjoint Y N := disjoint_left.mpr (fun C chy chn =>
    (mem_filter.mp chn).2.1 (mem_filter.mp chy).2.1)
  rw [eq,card_union_of_disjoint disj]
  change Y.card=N.card at cells
  change Y.card+N.card=2*Y.card
  omega

private theorem no_three_double_pairs (d : Paint 16) (hd : ProperFaces d)
    {l : Fin 17} {Q : Finset (Finset (Ground 16))} {s : Finset (Ground 16) → Bool}
    (fam : BipartiteVacantFamily d l Q s) (small : Q.card ≤ 51196)
    {A B : Finset (Ground 16)} (aq : A∈Q) (bq : B∈Q)
    {a b x y u v : Ground 16} (ha : a∈B) (hb : b∈B) (hx : x∈B) (hy : y∈B)
    (hu : u∈B) (hv : v∈B) (ab : a≠b) (ax : a≠x) (ay : a≠y) (au : a≠u) (av : a≠v)
    (bx : b≠x) (by' : b≠y) (bu : b≠u) (bv : b≠v)
    (xy : x≠y) (xu : x≠u) (xv : x≠v) (yu : y≠u) (yv : y≠v) (uv : u≠v)
    (popA : (Q.filter (fun C => a∈C ↔ b∈C)).card ≤ Q.card-32768)
    (agreeA : 8192 ≤ ((distanceErrors Q s A).filter (fun C => a∈C ↔ b∈C)).card)
    (lossX : 2*((distanceErrors Q s A).filter (fun C => ¬(x∈C ↔ y∈C))).card ≤ Q.card-49152)
    (lossU : 2*((distanceErrors Q s A).filter (fun C => ¬(u∈C ↔ v∈C))).card ≤ Q.card-49152) :
    False := by
  classical
  let E := distanceErrors Q s A
  let P (C : Finset (Ground 16)) := a∈C ∧ b∈C
  let X (C : Finset (Ground 16)) := x∈C ↔ y∈C
  let U (C : Finset (Ground 16)) := u∈C ↔ v∈C
  let S := Q.filter P
  let D := S.filter X
  let Y := E.filter P
  let Z := Y.filter X
  have qc (C : Finset (Ground 16)) (hq : C∈Q) : Cᶜ∈Q :=
    (vacant_component_obstruction (by decide) (by decide) d hd l Q s fam C hq).1
  have ec (C : Finset (Ground 16)) (he : C∈E) : Cᶜ∈E :=
    error_set_complement_closed (by decide) (by decide) d hd fam aq he
  rw [coincidence_double qc a b] at popA
  rw [coincidence_double ec a b] at agreeA
  change 2*S.card ≤ _ at popA
  change 8192 ≤ 2*Y.card at agreeA
  have sx := section_has_split d hd fam bq ha hb hx hy ab ax ay bx by' xy
  rw [← filter_filter] at sx
  change 4096 ≤ (S.filter fun C => ¬X C).card at sx
  have ds := S.card_filter_add_card_filter_not X
  change D.card+(S.filter fun C => ¬X C).card=S.card at ds
  have yD : Z = D ∩ E := by
    ext C
    have es : C∈E → C∈Q := fun he => (mem_filter.mp he).1
    simp only [Z,Y,D,S,mem_filter,mem_inter]
    constructor
    · rintro ⟨⟨ce,cp⟩,cx⟩
      exact ⟨⟨⟨es ce,cp⟩,cx⟩,ce⟩
    · rintro ⟨⟨⟨_,cp⟩,cx⟩,ce⟩
      exact ⟨⟨ce,cp⟩,cx⟩
  have local_loss (F : Finset (Finset (Ground 16))) (closed : ∀ C∈F, Cᶜ∈F) :
      2*(F.filter P).card ≤ F.card := by
    change 2*(F.filter (fun C => a∈C ∧ b∈C)).card ≤ F.card
    rw [← coincidence_double closed a b]
    exact card_filter_le _ _
  have split_closed (q r : Ground 16) :
      ∀ C∈ E.filter (fun B => ¬(q∈B ↔ r∈B)),
        Cᶜ∈E.filter (fun B => ¬(q∈B ↔ r∈B)) := by
    intro C hc
    obtain ⟨ce,cs⟩ := mem_filter.mp hc
    refine mem_filter.mpr ⟨ec C ce,?_⟩
    simp only [mem_compl]
    intro h
    apply cs
    exact ⟨fun hq => Classical.byContradiction (fun nr => h.mpr nr hq),
      fun hr => Classical.byContradiction (fun nq => h.mp nq hr)⟩
  have sxLoss := local_loss (E.filter fun C => ¬X C) (split_closed x y)
  have suLoss := local_loss (E.filter fun C => ¬U C) (split_closed u v)
  have reorder (W : Finset (Ground 16) → Prop) [DecidablePred W] :
      (E.filter W).filter P = Y.filter W := by
    ext C
    simp only [Y,mem_filter]
    exact ⟨fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩,fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩⟩
  rw [reorder (fun C => ¬X C)] at sxLoss
  rw [reorder (fun C => ¬U C)] at suLoss
  have zy := Y.card_filter_add_card_filter_not X
  change Z.card+(Y.filter fun C => ¬X C).card=Y.card at zy
  have diff := card_sdiff_add_card_inter D E
  rw [← yD] at diff
  have cross := section_has_two_patterns d hd fam bq ha hb hx hy hu hv ab ax ay au av
    bx by' bu bv xy xu xv yu yv uv
  rw [← filter_filter,← filter_filter] at cross
  change 2048 ≤ (D.filter fun C => ¬U C).card at cross
  have containment : (D.filter fun C => ¬U C) ⊆ (D \ E) ∪ (Y.filter fun C => ¬U C) := by
    intro C hc
    obtain ⟨cd,cu⟩ := mem_filter.mp hc
    by_cases ce : C∈E
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨ce,(mem_filter.mp (mem_filter.mp cd).1).2⟩,cu⟩)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨cd,ce⟩)
  have upper := (card_le_card containment).trans (card_union_le _ _)
  change (D.filter fun C => ¬U C).card ≤ (D \ E).card+(Y.filter fun C => ¬U C).card at upper
  change 2*(E.filter fun C => ¬X C).card ≤ Q.card-49152 at lossX
  change 2*(E.filter fun C => ¬U C).card ≤ Q.card-49152 at lossU
  omega

private theorem near_gap_coincidences (d : Paint 16) (hd : ProperFaces d)
    {l : Fin 17} {Q : Finset (Finset (Ground 16))} {s : Finset (Ground 16) → Bool}
    (fam : BipartiteVacantFamily d l Q s) (small : Q.card ≤ 51196)
    {A : Finset (Ground 16)} (aq : A∈Q) (mate : ↥A ≃ ↥(Aᶜ : Finset (Ground 16)))
    (swap : ∀ x : ↥A, insert (mate x).val (A.erase x.val) ∈ Q ∧
      s A ≠ s (insert (mate x).val (A.erase x.val))) {B : Finset (Ground 16)} (bq : B∈Q) :
    ((Finset.univ : Finset ↥A).filter (fun x => x.val∈B ↔ (mate x).val∈B)).card ≤ 4 := by
  classical
  have a15 : A.card = 15 := ((mem_vacantBlocks d l A).mp (fam.contained aq)).1
  have b15 : B.card = 15 := ((mem_vacantBlocks d l B).mp (fam.contained bq)).1
  rw [coincidence_count_matching_16 a15 b15 mate]
  suffices smallB : ((Finset.univ : Finset ↥A).filter
      (fun x => x.val∈B ∧ (mate x).val∈B)).card ≤ 2 by omega
  by_contra! many
  obtain ⟨i,j,k,ib,jb,kb,ij,ik,jk⟩ := (two_lt_card_iff).mp many
  have ih := (mem_filter.mp ib).2
  have jh := (mem_filter.mp jb).2
  have kh := (mem_filter.mp kb).2
  have fresh (z : ↥A) : (mate z).val ∉ A := mem_compl.mp (mate z).property
  have cross (z w : ↥A) : z.val ≠ (mate w).val := fun e => fresh w (e ▸ z.property)
  have inside {z w : ↥A} (ne : z≠w) : z.val ≠ w.val := fun e => ne (Subtype.ext e)
  have outside {z w : ↥A} (ne : z≠w) : (mate z).val ≠ (mate w).val :=
    fun e => ne (mate.injective (Subtype.ext e))
  have bounded (z : ↥A) (h : z.val∈B ∧ (mate z).val∈B) :=
    defect_bounds d hd fam aq z.property (fresh z) (swap z).1 (swap z).2
      ⟨B,bq,iff_of_true h.1 h.2⟩
  exact no_three_double_pairs d hd fam small aq bq ih.1 ih.2 jh.1 jh.2 kh.1 kh.2
    (cross i i) (inside ij) (cross i j) (inside ik) (cross i k)
    (cross j i).symm (outside ij) (cross k i).symm (outside ik)
    (cross j j) (inside jk) (cross j k) (cross k j).symm (outside jk) (cross k k)
    (bounded i ih).1 (bounded i ih).2.1 (bounded j jh).2.2 (bounded k kh).2.2

private theorem sum_coincidences {A : Finset (Ground 16)}
    (mate : ↥A ≃ ↥(Aᶜ : Finset (Ground 16))) (P : Finset (Finset (Ground 16))) :
    (∑ B ∈ P, ((univ : Finset ↥A).filter (fun x => x.val∈B ↔ (mate x).val∈B)).card) =
      ∑ x : ↥A, (P.filter (fun B => x.val∈B ↔ (mate x).val∈B)).card := by
  classical
  calc
    _ = ∑ B ∈ P, ∑ x : ↥A, if (x.val∈B ↔ (mate x).val∈B) then (1:ℕ) else 0 :=
      sum_congr rfl (fun _ _ => natCast_card_filter (R:=ℕ) _ _)
    _ = ∑ x : ↥A, ∑ B ∈ P, if (x.val∈B ↔ (mate x).val∈B) then (1:ℕ) else 0 := sum_comm
    _ = _ := sum_congr rfl (fun _ _ => (natCast_card_filter (R:=ℕ) _ _).symm)

/-- In the low-volume interval up through 50,516 blocks, the exchange matching
at any root of a bipartite vacancy family can have at most four defective pairs. -/
theorem near_gap_defective_degree_16 (d : Paint 16) (hd : ProperFaces d)
    {l : Fin 17} {Q : Finset (Finset (Ground 16))} {s : Finset (Ground 16) → Bool}
    (fam : BipartiteVacantFamily d l Q s) (small : Q.card ≤ 51196)
    {A : Finset (Ground 16)} (aq : A∈Q) (mate : ↥A ≃ ↥(Aᶜ : Finset (Ground 16)))
    (swap : ∀ x : ↥A, insert (mate x).val (A.erase x.val) ∈ Q ∧
      s A ≠ s (insert (mate x).val (A.erase x.val))) :
    ((univ : Finset ↥A).filter (fun x => ∃ B∈Q, x.val∈B ↔ (mate x).val∈B)).card ≤ 4 := by
  classical
  let E := distanceErrors Q s A
  let D : Finset ↥A := univ.filter (fun x => ∃ B∈Q, x.val∈B ↔ (mate x).val∈B)
  let C (B : Finset (Ground 16)) := (univ : Finset ↥A).filter (fun x => x.val∈B ↔ (mate x).val∈B)
  let T (x : ↥A) := E.filter (fun B => x.val∈B ↔ (mate x).val∈B)
  have lower (x : ↥A) :
      (if x∈D then 8192 else 0) ≤ (T x).card := by
    by_cases h : x∈D
    · rw [if_pos h]
      have fresh := mem_compl.mp (mate x).property
      exact (defect_bounds d hd fam aq x.property fresh (swap x).1 (swap x).2
        (mem_filter.mp h).2).2.1
    · simp [h]
  have sm := sum_le_sum (s:=(univ : Finset ↥A)) (fun x _ => lower x)
  rw [← sum_filter,show (univ : Finset ↥A).filter (·∈D)=D by ext x; simp] at sm
  have sd : D.card*8192 ≤ ∑ x : ↥A, (T x).card := by simpa [Nat.mul_comm] using sm
  have upper : (∑ B ∈ E, (C B).card) ≤ ∑ B ∈ E, (4:ℕ) :=
    sum_le_sum (fun B h => near_gap_coincidences d hd fam small aq mate swap (mem_filter.mp h).1)
  rw [sum_coincidences mate E] at upper
  change (∑ x : ↥A, (T x).card) ≤ _ at upper
  have total : D.card*8192 ≤ E.card*4 :=
    sd.trans (by simpa [Nat.mul_comm] using upper)
  have count := distance_error_count (by decide) d hd l Q s fam A aq
  norm_num at count
  change Q.card = 32768+2*E.card at count
  change D.card≤4
  omega

#print axioms near_gap_defective_degree_16

/-- At rank fifteen the coincidence estimates exclude the entire low-volume interval. -/
theorem genuine_component_floor_51200 (d : Paint 16) (hd : ProperFaces d)
    {l : Fin 17} {Q : Finset (Finset (Ground 16))} {s : Finset (Ground 16) → Bool}
    (fam : BipartiteVacantFamily d l Q s) (nonempty : Q.Nonempty) :
    51200 ≤ Q.card := by
  classical
  have quarter := component_point_quarter (by decide) (by decide) d hd l Q s fam (0 : Ground 16)
  suffices Q.card > 51196 by omega
  by_contra! small
  obtain ⟨A,aq⟩ := nonempty
  have a15 : A.card = 15 := ((mem_vacantBlocks d l A).mp (fam.contained aq)).1
  obtain ⟨mate,sw⟩ := root_exchange_matching_16 d hd fam aq
  obtain ⟨p,hp,trans⟩ := exchange_matching_map_16 a15 mate
  let E := distanceErrors Q s A
  let D : Finset ↥A := univ.filter (fun x => ∃ B∈Q, x.val∈B ↔ (mate x).val∈B)
  let C (B : Finset (Ground 16)) := (univ : Finset ↥A).filter (fun x => x.val∈B ↔ (mate x).val∈B)
  let H := E.filter (fun B => 4 ≤ (C B).card)
  let V := Q.filter (Transversal p)
  let N := Q.filter (fun B => ¬Transversal p B)
  have upperD : D.card ≤ 4 := near_gap_defective_degree_16 d hd fam small aq mate sw
  have parity (B : Finset (Ground 16)) (bq : B∈Q) : Even (C B).card := by
    have b15 : B.card = 15 := ((mem_vacantBlocks d l B).mp (fam.contained bq)).1
    change Even ((univ : Finset ↥A).filter (fun x => x.val∈B ↔ (mate x).val∈B)).card
    rw [coincidence_count_matching_16 a15 b15 mate]
    exact even_two_mul _
  have charN (B : Finset (Ground 16)) (bq : B∈Q) : B∈N ↔ 0 < (C B).card := by
    rw [card_pos]
    have c : (C B).Nonempty ↔ ∃ x : ↥A, x.val∈B ↔ (mate x).val∈B := by
      simp [C,Finset.Nonempty]
    rw [c,show B∈N ↔ ¬Transversal p B by simp [N,bq],trans B]
    push Not
    exact exists_congr (fun _ => by tauto)
  have hq : H ⊆ Q := fun B h => (mem_filter.mp (mem_filter.mp h).1).1
  have nq : N ⊆ Q := filter_subset _ _
  have hN : H ⊆ N := by
    intro B bh
    exact (charN B (hq bh)).mpr (by have q := (mem_filter.mp bh).2; omega)
  have upper (x : ↥A) :
      (Q.filter (fun B => x.val∈B ↔ (mate x).val∈B)).card ≤
        if x∈D then Q.card-32768 else 0 := by
    by_cases h : x∈D
    · rw [if_pos h]
      exact (defect_bounds d hd fam aq x.property (mem_compl.mp (mate x).property)
        (sw x).1 (sw x).2 (mem_filter.mp h).2).1
    · rw [if_neg h]
      apply Nat.le_of_eq
      rw [card_eq_zero]
      apply eq_empty_iff_forall_notMem.mpr
      intro B bh
      exact h (mem_filter.mpr ⟨mem_univ _,B,(mem_filter.mp bh).1,(mem_filter.mp bh).2⟩)
  have sm := sum_le_sum (s:=(univ : Finset ↥A)) (fun x _ => upper x)
  rw [← sum_filter,show (univ : Finset ↥A).filter (·∈D)=D by ext x; simp] at sm
  have totalQ : (∑ B ∈ Q, (C B).card) ≤ D.card*(Q.card-32768) := by
    dsimp only [C]
    rw [sum_coincidences mate Q]
    simpa [Nat.mul_comm] using sm
  have weighted (B : Finset (Ground 16)) (bq : B∈Q) :
      (if B∈N then 2 else 0) + (if B∈H then 2 else 0) ≤ (C B).card := by
    by_cases bh : B∈H
    · have bn := hN bh
      have four := (mem_filter.mp bh).2
      simpa [bn,bh] using four
    · by_cases bn : B∈N
      · have one := (charN B bq).mp bn
        have two : 2 ≤ (C B).card := by obtain ⟨t,ht⟩ := parity B bq; omega
        simpa [bn,bh] using two
      · simp [bn,bh]
  have weight := sum_le_sum weighted
  rw [sum_add_distrib,← sum_filter,← sum_filter,
    show Q.filter (·∈N)=N by ext B; simp only [mem_filter]; exact and_iff_right_of_imp (fun h => nq h),
    show Q.filter (·∈H)=H by ext B; simp only [mem_filter]; exact and_iff_right_of_imp (fun h => hq h)] at weight
  have counts : 2*N.card+2*H.card ≤ D.card*(Q.card-32768) := by
    simpa [Nat.mul_comm] using weight.trans totalQ
  have equal : V.card+N.card=Q.card := Q.card_filter_add_card_filter_not (Transversal p)
  have does : V ⊆ (vacantBlocks d l).filter (Transversal p) := by
    intro B hb
    obtain ⟨bq,btrans⟩ := mem_filter.mp hb
    exact mem_filter.mpr ⟨fam.contained bq,btrans⟩
  have cap := (card_le_card does).trans (vacancy_transversal_cap_16 p hp d hd l)
  have initial := genuine_component_floor_16 d hd fam ⟨A,aq⟩
  by_cases many : D.card=4
  · have lower (x : ↥A) :
        (if x∈D then 8192 else 0) ≤ (E.filter (fun B => x.val∈B ↔ (mate x).val∈B)).card := by
      by_cases h : x∈D
      · rw [if_pos h]
        exact (defect_bounds d hd fam aq x.property (mem_compl.mp (mate x).property)
          (sw x).1 (sw x).2 (mem_filter.mp h).2).2.1
      · simp [h]
    have sn := sum_le_sum (s:=(univ : Finset ↥A)) (fun x _ => lower x)
    rw [← sum_filter,show (univ : Finset ↥A).filter (·∈D)=D by ext x; simp] at sn
    have lowE : 32768 ≤ ∑ B ∈ E, (C B).card := by
      dsimp only [C]
      rw [sum_coincidences mate E]
      simpa [many] using sn
    have perError (B : Finset (Ground 16)) (be : B∈E) :
        (C B).card ≤ 2 + if B∈H then 2 else 0 := by
      have bq := (mem_filter.mp be).1
      by_cases bh : B∈H
      · have h := near_gap_coincidences d hd fam small aq mate sw bq
        simpa [C,bh] using h
      · have notFour : ¬4 ≤ (C B).card := fun h => bh (mem_filter.mpr ⟨be,h⟩)
        have two : (C B).card ≤ 2 := by obtain ⟨t,ht⟩ := parity B bq; omega
        simpa [bh] using two
    have se := sum_le_sum perError
    rw [sum_add_distrib,← sum_filter,
      show E.filter (·∈H)=H by ext B; simp only [mem_filter]; exact and_iff_right_of_imp (fun h => (mem_filter.mp h).1)] at se
    have bigH : 32768 ≤ 2*E.card+2*H.card :=
      lowE.trans (by simpa [Nat.mul_comm] using se)
    have er := distance_error_count (by decide) d hd l Q s fam A aq
    norm_num at er
    change Q.card=32768+2*E.card at er
    rw [many] at counts
    omega
  · have d3 : D.card ≤ 3 := by omega
    have bound := counts.trans (Nat.mul_le_mul_right (Q.card-32768) d3)
    omega

theorem genuine_error_floor_9216 (d : Paint 16) (hd : ProperFaces d)
    {l : Fin 17} {Q : Finset (Finset (Ground 16))} {s : Finset (Ground 16) → Bool}
    (fam : BipartiteVacantFamily d l Q s) {A : Finset (Ground 16)} (aq : A∈Q) :
    9216 ≤ (distanceErrors Q s A).card := by
  have lower := genuine_component_floor_51200 d hd fam ⟨A,aq⟩
  have errors := distance_error_count (by decide) d hd l Q s fam A aq
  norm_num at errors
  omega

#print axioms genuine_component_floor_51200
#print axioms genuine_error_floor_9216

theorem bipartite_component_count_356 (d : Paint 16) (hd : ProperFaces d) (l : Fin 17)
    (parts : Finset (Finset (Finset (Ground 16))))
    (disj : (↑parts : Set (Finset (Finset (Ground 16)))).PairwiseDisjoint id)
    (valid : ∀ Q ∈ parts, Q.Nonempty ∧ ∃ side, BipartiteVacantFamily d l Q side) :
    parts.card ≤ 356 := by
  have sub : parts.biUnion id ⊆ vacantBlocks d l := by
    intro A ha
    obtain ⟨Q,hq,hA⟩ := mem_biUnion.mp ha
    obtain ⟨_,side,fam⟩ := valid Q hq
    exact fam.contained hA
  have size (Q : Finset (Finset (Ground 16))) (hq : Q ∈ parts) : 51200 ≤ Q.card := by
    obtain ⟨hn,side,fam⟩ := valid Q hq
    exact genuine_component_floor_51200 d hd fam hn
  have bound : parts.card * 51200 ≤ (vacantBlocks d l).card := calc
    _ = ∑ _Q ∈ parts, 51200 := by simp
    _ ≤ ∑ Q ∈ parts, Q.card := sum_le_sum size
    _ = (parts.biUnion id).card := (card_biUnion disj).symm
    _ ≤ _ := card_le_card sub
  rw [vacancy_volume_16 d hd l] at bound
  omega

#print axioms bipartite_component_count_356

end Erdos835Links
