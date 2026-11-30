import research.Erdos835.Johnson.MinimumCubes
import research.Erdos835.Johnson.MixedSigns

namespace Erdos835Links

open Finset
set_option maxRecDepth 4000
set_option maxHeartbeats 2000000

private theorem card_of_independent_flips {ι β : Type*} [DecidableEq ι]
    (R : Finset ι) (test : ι → β → Prop) [∀ i, DecidablePred (test i)]
    (flip : ι → β → β) (inv : ∀ i, Function.Involutive (flip i))
    (toggle : ∀ i b, test i (flip i b) ↔ ¬test i b)
    (keep : ∀ i j, i ≠ j → ∀ b, test j (flip i b) ↔ test j b)
    (Q : Finset β) (closed : ∀ i∈R, ∀ b∈Q, flip i b∈Q) :
    2^R.card ∣ Q.card := by
  classical
  induction R using Finset.induction_on generalizing Q with
  | empty => simp
  | @insert i R fresh ih =>
    let P := Q.filter (test i)
    let N := Q.filter (fun b => ¬test i b)
    have next : ∀ j∈R, ∀ b∈P, flip j b∈P := by
      intro j hj b bp
      obtain ⟨bq,bi⟩ := mem_filter.mp bp
      have ne : j≠i := fun e => fresh (e ▸ hj)
      exact mem_filter.mpr ⟨closed j (mem_insert_of_mem hj) b bq,(keep j i ne b).mpr bi⟩
    have eq : P.card=N.card := by
      apply card_bijective (flip i) (inv i).bijective
      intro b
      constructor
      · intro bp
        obtain ⟨bq,bi⟩ := mem_filter.mp bp
        exact mem_filter.mpr ⟨closed i (mem_insert_self ..) b bq,
          fun h => (toggle i b).mp h bi⟩
      · intro bn
        obtain ⟨bq,bi⟩ := mem_filter.mp bn
        have bQ := closed i (mem_insert_self ..) (flip i b) bq
        rw [inv i b] at bQ
        exact mem_filter.mpr ⟨bQ,by by_contra neg; exact bi ((toggle i b).mpr neg)⟩
    have total := Q.card_filter_add_card_filter_not (test i)
    change P.card+N.card=Q.card at total
    have size : Q.card=2*P.card := by omega
    rw [card_insert_of_notMem fresh,pow_succ,size,mul_comm 2]
    exact Nat.mul_dvd_mul_right (ih P next) 2

private theorem map_swap_mem {α : Type*} [DecidableEq α] (a b x : α) (C : Finset α) :
    x∈C.map (Equiv.swap a b).toEmbedding ↔ Equiv.swap a b x∈C := by
  rw [mem_map_equiv,Equiv.symm_swap]

private theorem rigid_block_flip {k : ℕ} (hk : 3≤k) (d : Paint k) (hd : ProperFaces d)
    {l : Fin (k+1)} {Q : Finset (Finset (Ground k))} {s : Finset (Ground k) → Bool}
    (fam : BipartiteVacantFamily d l Q s) {a b : Ground k}
    (split : ∀ C∈Q, a∈C ↔ b∉C) {C : Finset (Ground k)} (cq : C∈Q) :
    C.map (Equiv.swap a b).toEmbedding∈Q := by
  classical
  have move {x y : Ground k} (xc : x∈C) (yc : y∉C)
      (split' : ∀ B∈Q, x∈B ↔ y∉B) :
      C.map (Equiv.swap x y).toEmbedding∈Q := by
    obtain ⟨z,zc,dq,_⟩ := vacancy_exchange hk d hd fam C cq x xc
    have xx : x∉insert z (C.erase x) := by
      simp only [mem_insert,mem_erase,not_or]
      exact ⟨fun e => zc (e ▸ xc),fun h => h.1 rfl⟩
    have yd : y∈insert z (C.erase x) := by
      by_contra yn
      exact xx ((split' _ dq).mpr yn)
    have yz : y=z := by
      rcases mem_insert.mp yd with yz|ye
      · exact yz
      · exact (yc (mem_of_mem_erase ye)).elim
    subst z
    have eq : C.map (Equiv.swap x y).toEmbedding=insert y (C.erase x) := by
      ext e
      rw [map_swap_mem]
      by_cases ex : e=x
      · subst e
        rw [Equiv.swap_apply_left]
        simp [yc,show x≠y from fun e => yc (e ▸ xc)]
      · by_cases ey : e=y
        · subst e
          rw [Equiv.swap_apply_right]
          simp [xc]
        · rw [Equiv.swap_apply_of_ne_of_ne ex ey]
          simp [mem_insert,mem_erase,ex,ey]
    rwa [eq]
  by_cases ac : a∈C
  · exact move ac ((split C cq).mp ac) split
  · have bc : b∈C := by by_contra h; exact ac ((split C cq).mpr h)
    rw [Equiv.swap_comm]
    apply move bc ac
    intro B bq
    constructor
    · exact fun by' ax => ((split B bq).mp ax) by'
    · exact fun ax => by by_contra by'; exact ax ((split B bq).mpr by')

/-- Rigid mate pairs give independent point exchanges, and their number
is a power-of-two divisor of the component's size. -/
theorem rigid_partner_pow_dvd {k : ℕ} (hk : 3≤k) (d : Paint k) (hd : ProperFaces d)
    {l : Fin (k+1)} {Q : Finset (Finset (Ground k))} {s : Finset (Ground k) → Bool}
    (fam : BipartiteVacantFamily d l Q s) (A : Finset (Ground k))
    (mate : ↥A ≃ ↥(Aᶜ : Finset (Ground k))) (R : Finset ↥A)
    (rigid : ∀ i∈R, ∀ B∈Q, i.val∈B ↔ (mate i).val∉B) :
    2^R.card ∣ Q.card := by
  classical
  let test (i : ↥A) (B : Finset (Ground k)) := i.val∈B
  let flip (i : ↥A) (B : Finset (Ground k)) :=
    B.map (Equiv.swap i.val (mate i).val).toEmbedding
  have inv (i : ↥A) : Function.Involutive (flip i) := by
    intro B
    ext z
    change z ∈ (B.map (Equiv.swap i.val (mate i).val).toEmbedding).map
      (Equiv.swap i.val (mate i).val).toEmbedding ↔ _
    rw [map_swap_mem,map_swap_mem,Equiv.swap_apply_self]
  have keep (i j : ↥A) (ne : i≠j) (B : Finset (Ground k)) :
      test j (flip i B) ↔ test j B := by
    have ji : j.val≠i.val := fun e => ne (Subtype.ext e.symm)
    have jm : j.val≠(mate i).val := fun e => (mem_compl.mp (mate i).property) (e ▸ j.property)
    change j.val∈B.map (Equiv.swap i.val (mate i).val).toEmbedding ↔ j.val∈B
    rw [map_swap_mem,Equiv.swap_apply_of_ne_of_ne ji jm]
  -- Use the rigid family to make each toggled bit global on that family.
  have stable : ∀ i∈R, ∀ B∈Q, flip i B∈Q := by
    intro i ir B bq
    exact rigid_block_flip hk d hd fam (rigid i ir) bq
  -- Restrict the carrier so that every flip belonging to R is defined on it.
  let perm (i : ↥R) (B : ↥Q) : ↥Q := ⟨flip i.val B.val, stable i.val i.property B.val B.property⟩
  have ip (i : ↥R) : Function.Involutive (perm i) :=
    fun B => Subtype.ext (inv i.val B.val)
  have toggle (i : ↥R) (B : ↥Q) :
      test i.val (perm i B).val ↔ ¬test i.val B.val := by
    change i.val.val∈B.val.map (Equiv.swap i.val.val (mate i.val).val).toEmbedding ↔ _
    rw [map_swap_mem,Equiv.swap_apply_left]
    constructor
    · exact fun h hi => ((rigid i.val i.property B.val B.property).mp hi) h
    · exact fun h => by by_contra hm; exact h ((rigid i.val i.property B.val B.property).mpr hm)
  have bound := card_of_independent_flips (univ : Finset ↥R)
    (fun (i : ↥R) (B : ↥Q) => test i.val B.val) perm ip toggle
    (fun i j ne B => keep i.val j.val (fun h => ne (Subtype.ext h)) B.val)
    (univ : Finset ↥Q) (fun _ _ _ _ => mem_univ _)
  simpa using bound

/-- The complement of the defective positions in any root matching
determines a power of two dividing the family size. -/
theorem vacancy_volume_dvd_by_defects {k : ℕ} (hk : 3≤k)
    (d : Paint k) (hd : ProperFaces d) {l : Fin (k+1)} {Q : Finset (Finset (Ground k))}
    {s : Finset (Ground k) → Bool} (fam : BipartiteVacantFamily d l Q s)
    {A : Finset (Ground k)} (aq : A∈Q) (mate : ↥A ≃ ↥(Aᶜ : Finset (Ground k))) :
    2^((k-1) - ((univ : Finset ↥A).filter
      (fun i => ∃ B∈Q, i.val∈B ↔ (mate i).val∈B)).card) ∣ Q.card := by
  classical
  let bad (i : ↥A) := ∃ B∈Q, i.val∈B ↔ (mate i).val∈B
  let U : Finset ↥A := univ
  let R := U.filter fun i => ¬bad i
  have rigid (i : ↥A) (ir : i∈R) (B : Finset (Ground k)) (bq : B∈Q) :
      i.val∈B ↔ (mate i).val∉B := by
    have no := (mem_filter.mp ir).2
    constructor
    · intro hi hj
      exact no ⟨B,bq,iff_of_true hi hj⟩
    · intro hj
      by_contra hi
      exact no ⟨B,bq,iff_of_false hi hj⟩
  have ranks := ((mem_vacantBlocks d l A).mp (fam.contained aq)).1
  have total : U.card=k-1 := by simp [U,ranks]
  have half := U.card_filter_add_card_filter_not bad
  have size : R.card=(k-1)-(U.filter bad).card := by
    change (U.filter bad).card+R.card=U.card at half
    omega
  have result := rigid_partner_pow_dvd hk d hd fam A mate R rigid
  rw [size] at result
  exact result

private theorem label_path_symm {k : ℕ} {d : Paint k} {l : Fin (k+1)}
    {A B : Finset (Ground k)} (path : labelPath d l A B) : labelPath d l B A := by
  induction path with
  | refl => exact Relation.ReflTransGen.refl
  | tail p ed ih =>
    exact (Relation.ReflTransGen.single (show sameLabelEdge d l _ _ from
      ⟨ed.2.1,ed.1,by simpa [inter_comm] using ed.2.2⟩)).trans ih

open Classical in
/-- The finite family of blocks connected to a given vacant block. -/
noncomputable def actualVacancyComponent {k : ℕ} (d : Paint k) (l : Fin (k+1))
    (A : Finset (Ground k)) : Finset (Finset (Ground k)) :=
  (vacantBlocks d l).filter fun B => labelPath d l A B

private theorem image_biUnion_of_cover {β : Type*} [DecidableEq β]
    (V : Finset β) (F : β → Finset β)
    (sub : ∀ A∈V, F A ⊆ V) (self : ∀ A∈V, A∈F A) :
    (V.image F).biUnion id = V := by
  ext B
  constructor
  · intro h
    obtain ⟨Q,hq,hb⟩ := mem_biUnion.mp h
    obtain ⟨A,ha,rfl⟩ := mem_image.mp hq
    exact sub A ha hb
  · intro h
    exact mem_biUnion.mpr ⟨F B,mem_image_of_mem F h,self B h⟩

/-- At rank fifteen, a bipartition of a label's vacancy graph forces
some component to have at least ten defective pairs at every root
exchange matching. -/
theorem rank15_component_has_ten_defects (d : Paint 16) (hd : ProperFaces d) (l : Fin 17)
    (s : Finset (Ground 16) → Bool)
    (proper : ∀ A B, sameLabelEdge d l A B → s A ≠ s B) :
    ∃ A∈vacantBlocks d l, ∀ B∈actualVacancyComponent d l A,
      ∀ mate : ↥B ≃ ↥(Bᶜ : Finset (Ground 16)),
        10 ≤ ((univ : Finset ↥B).filter
          (fun i => ∃ C∈actualVacancyComponent d l A, i.val∈C ↔ (mate i).val∈C)).card := by
  classical
  let V := vacantBlocks d l
  let F := actualVacancyComponent d l
  let parts := V.image F
  have inF {A B} : B∈F A ↔ B∈V ∧ labelPath d l A B := by
    unfold F actualVacancyComponent
    exact mem_filter
  have disj : (↑parts : Set (Finset (Finset (Ground 16)))).PairwiseDisjoint id := by
    intro Q hQ R hR ne
    obtain ⟨A,_,rfl⟩ := mem_image.mp (show Q∈parts from hQ)
    obtain ⟨B,_,rfl⟩ := mem_image.mp (show R∈parts from hR)
    apply disjoint_left.mpr
    intro C hc hc'
    have ab := (inF.mp hc).2.trans (label_path_symm (inF.mp hc').2)
    apply ne
    ext D
    rw [inF,inF]
    exact and_congr_right (fun _ => ⟨fun h => (label_path_symm ab).trans h,fun h => ab.trans h⟩)
  have cover : parts.biUnion id=V := image_biUnion_of_cover V F
    (fun _ _ _ h => (inF.mp h).1)
    (fun _ h => inF.mpr ⟨h,Relation.ReflTransGen.refl⟩)
  have total : ∑ Q∈parts,Q.card = 18249120 := by
    change (∑ Q∈parts,(id Q).card)=18249120
    rw [← card_biUnion disj,cover]
    exact vacancy_volume_16 d hd l
  obtain ⟨Q,hq,ob⟩ := exceptional_residue_16 parts Finset.card total
  obtain ⟨A,ha,rfl⟩ := mem_image.mp hq
  refine ⟨A,ha,?_⟩
  have fam : BipartiteVacantFamily d l (F A) s := by
    refine ⟨fun _ h => (inF.mp h).1,?_,?_⟩
    · intro X hx Y hy xy
      have path := (inF.mp hx).2
      exact inF.mpr ⟨hy,path.tail ⟨(inF.mp hx).1,hy,xy⟩⟩
    · intro X hx Y hy xy
      exact proper X Y ⟨(inF.mp hx).1,(inF.mp hy).1,xy⟩
  intro B hb mate
  let b := ((univ : Finset ↥B).filter
    (fun i => ∃ C∈F A, i.val∈C ↔ (mate i).val∈C)).card
  change 10≤b
  by_contra! low
  have fac := vacancy_volume_dvd_by_defects (by decide) d hd fam hb mate
  change 2^(15-b)∣(F A).card at fac
  have six : 6≤15-b := by omega
  exact ob ((pow_dvd_pow (2:ℕ) six).trans fac)

#print axioms rigid_partner_pow_dvd
#print axioms vacancy_volume_dvd_by_defects
#print axioms rank15_component_has_ten_defects

end Erdos835Links
