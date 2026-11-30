import research.Erdos835.Johnson.MatchingFaces

namespace Erdos835Links

open Finset

private theorem rank_transversal (p : MatchingMap) {A : Finset (Ground 16)}
    (hA : Transversal p A) : A.card=15 := by
  have sum := sum_card_fiberwise_eq_card_filter A (univ : Finset (PairIndexAt 16)) p
  unfold Transversal at hA
  rw [sum_const_nat (fun i _ => hA i)] at sum
  simpa using sum.symm

private theorem matching_card_le (p : MatchingMap) (hp : Pairing p)
    (F : Finset (Finset (Ground 16))) (full : ∀ A ∈ F, Transversal p A) : F.card≤32768 := by
  classical
  have pick (i : PairIndexAt 16) : ∃ x : Ground 16, p x = i := by
    have card := hp i
    obtain ⟨x,hx⟩ := card_pos.mp (show 0<((Finset.univ : Finset (Ground 16)).filter (fun x => p x=i)).card by omega)
    exact ⟨x,(mem_filter.mp hx).2⟩
  choose rep hrep using pick
  let code (A : Finset (Ground 16)) := (Finset.univ : Finset (PairIndexAt 16)).filter (fun i => rep i∈A)
  have inj : Set.InjOn code F := by
    intro A aF B bF eq
    have forward (C D : Finset (Ground 16)) (cF : C ∈ F) (dF : D ∈ F) (same : code C = code D) :
        C ⊆ D := by
      intro x xc
      by_contra! xd
      let i := p x
      let K := (Finset.univ : Finset (Ground 16)).filter (fun z => p z=i)
      have ck := hp i
      have cU := full C cF i
      have dU := full D dF i
      obtain ⟨y,yh⟩ := card_eq_one.mp dU
      have yd : y ∈ D.filter (fun z => p z=i) := yh ▸ mem_singleton_self _
      have xy : x ≠ y := fun r => xd (r.symm ▸ (mem_filter.mp yd).1)
      have either : rep i=x ∨ rep i=y := by
        by_contra! no
        have e : 2 < K.card := two_lt_card_iff.mpr
          ⟨x,y,rep i,mem_filter.mpr ⟨mem_univ _,rfl⟩,
            mem_filter.mpr ⟨mem_univ _,(mem_filter.mp yd).2⟩,
            mem_filter.mpr ⟨mem_univ _,hrep i⟩,xy,no.1.symm,no.2.symm⟩
        change K.card=2 at ck
        omega
      have code_eq : rep i ∈ C ↔ rep i ∈ D := by
        have iff : i ∈ code C ↔ i ∈ code D := by rw [same]
        simpa [code] using iff
      rcases either with r|r
      · rw [r] at code_eq
        exact xd (code_eq.mp xc)
      · have yc := code_eq.mpr (r.symm ▸ (mem_filter.mp yd).1)
        obtain ⟨z,sz⟩ := card_eq_one.mp cU
        have h1 : x ∈ C.filter (fun z => p z=i) := mem_filter.mpr ⟨xc,rfl⟩
        have h2 : rep i ∈ C.filter (fun z => p z=i) := mem_filter.mpr ⟨yc,hrep i⟩
        rw [sz,mem_singleton] at h1 h2
        exact xy ((h1.trans h2.symm).trans r)
    exact Subset.antisymm (forward A B aF bF eq) (forward B A bF aF eq.symm)
  refine (card_le_card_of_injOn code (t:=(Finset.univ : Finset (PairIndexAt 16)).powerset) ?_ inj).trans ?_
  · intro A _
    exact mem_powerset.mpr (subset_univ _)
  · rw [card_powerset,card_univ,Fintype.card_fin]
    decide

private theorem matching_two_extensions (p : MatchingMap) (hp : Pairing p)
    (T : Finset (Ground 16)) (rank : T.card = 14) (none : (fullPairs p T).card=0) :
    ∃ A B : Finset (Ground 16), A ≠ B ∧ Transversal p A ∧ Transversal p B ∧ T⊆A ∧ T⊆B := by
  obtain ⟨A,ha,ta⟩ := partial_transversal_extends_16 p hp T rank none
  have ar := rank_transversal p ha
  obtain ⟨x,xt,xe⟩ := exists_insert ta (by omega)
  let i := p x
  have hc := hp i
  obtain ⟨a,b,ab,eq⟩ := card_eq_two.mp hc
  have xx : x=a ∨ x=b := by
    have mem : x ∈ (Finset.univ : Finset (Ground 16)).filter (fun z => p z=i) :=
      mem_filter.mpr ⟨mem_univ _,rfl⟩
    simpa only [eq,mem_insert,mem_singleton] using mem
  have other : ∃ y : Ground 16, y ≠ x ∧ p y=i := by
    have ka : a ∈ (Finset.univ : Finset (Ground 16)).filter (fun z => p z=i) := by rw [eq]; simp
    have kb : b ∈ (Finset.univ : Finset (Ground 16)).filter (fun z => p z=i) := by rw [eq]; simp
    rcases xx with xa|xb
    · exact ⟨b,fun r => ab (xa.symm.trans r.symm),(mem_filter.mp kb).2⟩
    · exact ⟨a,fun r => ab (r.trans xb),(mem_filter.mp ka).2⟩
  obtain ⟨y,yx,py⟩ := other
  have xa : x ∈ A := xe ▸ mem_insert_self _ _
  have ya : y ∉ A := by
    intro mem
    obtain ⟨z,one⟩ := card_eq_one.mp (ha i)
    have xz : x ∈ A.filter (fun z => p z=i) := mem_filter.mpr ⟨xa,rfl⟩
    have yz : y ∈ A.filter (fun z => p z=i) := mem_filter.mpr ⟨mem,py⟩
    rw [one,mem_singleton] at xz yz
    exact yx (yz.trans xz.symm)
  let B := insert y T
  have hB : Transversal p B := by
    intro j
    change (filter (fun z => p z=j) (insert y T)).card=1
    by_cases ji : j=i
    · subst j
      have no : T.filter (fun z => p z=i) = ∅ := by
        have one := ha i
        rw [←xe,filter_insert,if_pos rfl,card_insert_of_notMem (fun m => xt (mem_filter.mp m).1)] at one
        exact card_eq_zero.mp (by omega)
      rw [filter_insert,if_pos py,no]
      simp
    · have old := ha j
      rw [←xe,filter_insert,if_neg (Ne.symm ji)] at old
      rw [filter_insert,if_neg (fun r => ji (r.symm.trans py))]
      exact old
  exact ⟨A,B,fun e => ya (e.symm ▸ mem_insert_self y T),ha,hB,ta,subset_insert _ _⟩

set_option maxRecDepth 12000 in
open Classical in
/-- Every perfect matching at rank 15 has at most 15,968 transversals
vacant for any given face color. -/
theorem vacancy_transversal_cap_16 (p : MatchingMap) (hp : Pairing p)
    (d : Paint 16) (hd : ProperFaces d) (l : Fin 17) :
    ((vacantBlocks d l).filter (Transversal p)).card ≤ 15968 := by
  classical
  let Z := matchingFaces d l p 0
  let C := (Finset.univ : Finset (Finset (Ground 16))).filter (Transversal p)
  let V := (vacantBlocks d l).filter (Transversal p)
  let U := C \ V
  have pick (T : ↥Z) : ∃ A B : Finset (Ground 16), A ≠ B ∧ Transversal p A ∧ Transversal p B ∧
      T.val ⊆ A ∧ T.val ⊆ B := by
    obtain ⟨mem,extreme⟩ := mem_filter.mp T.property
    have rank := ((mem_faceBlocks d l T.val).mp mem).1
    exact matching_two_extensions p hp T.val rank extreme
  choose A B hAB hA hB hTA hTB using pick
  have out (T : ↥Z) (W : Finset (Ground 16)) (hw : Transversal p W) (sub : T.val ⊆ W) : W ∈ U := by
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,hw⟩,?_⟩
    intro vv
    have vac := ((mem_vacantBlocks d l W).mp (mem_filter.mp vv).1).2
    have f := proper_faces_inside (by decide) d hd l W (rank_transversal p hw)
    rw [if_pos vac] at f
    have t : T.val ∈ (faceBlocks d l).filter (· ⊆ W) := mem_filter.mpr ⟨(mem_filter.mp T.property).1,sub⟩
    have pos := card_pos.mpr ⟨_,t⟩
    omega
  let pickW (t : ↥Z × Bool) : Finset (Ground 16) := if t.2 then A t.1 else B t.1
  have valid (t : ↥Z × Bool) : t.1.val ⊆ pickW t ∧ Transversal p (pickW t) := by
    cases t with
    | mk T b => cases b <;> simp [pickW,hTA,hTB,hA,hB]
  have inj : Function.Injective pickW := by
    intro t r eq
    have tf := (mem_filter.mp t.1.property).1
    have rf := (mem_filter.mp r.1.property).1
    let W := pickW t
    have tW : t.1.val ⊆ W := (valid t).1
    have rW : r.1.val ⊆ W := by dsimp [W]; rw [eq]; exact (valid r).1
    have bound := proper_faces_inside (by decide) d hd l W (rank_transversal p (valid t).2)
    let P := (faceBlocks d l).filter (· ⊆ W)
    have small : P.card≤1 := by change P.card=_ at bound; split_ifs at bound <;> omega
    have tr : t.1=r.1 := Subtype.ext ((card_le_one.mp small) _ (mem_filter.mpr ⟨tf,tW⟩)
      _ (mem_filter.mpr ⟨rf,rW⟩))
    rcases t with ⟨T,tb⟩
    rcases r with ⟨R,rb⟩
    change T=R at tr
    subst R
    cases tb <;> cases rb <;> simp_all [pickW,Ne.symm (hAB T)]
  have lo := card_le_card_of_injOn pickW (s:=(Finset.univ : Finset (↥Z × Bool)))
    (t:=U) (fun t _ => out t.1 _ (valid t).2 (valid t).1) inj.injOn
  simp only [card_univ,Fintype.card_prod,Fintype.card_coe,Fintype.card_bool] at lo
  have all := matching_card_le p hp C (fun _ h => (mem_filter.mp h).2)
  have sub : V ⊆ C := fun _ h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩
  have count := card_sdiff_of_subset sub
  have lower := matching_face_lower_16 p hp d hd l
  change 8400≤Z.card at lower
  change U.card=C.card-V.card at count
  change V.card≤15968
  have cv := card_le_card sub
  omega

#print axioms vacancy_transversal_cap_16

end Erdos835Links
