import research.Erdos835.Johnson.VolumeGap
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Finset.Pi

/-! Extremal matching-face counts at arbitrary even values of the registered parameter. -/

namespace Erdos835Links

open Finset
open OMA.R_Erdos835_erdos_835_variants_johnson_R2_H1_R1_H1_R1 (proper_counts)

abbrev PairIndexAt (k : ℕ) := Fin (k-1)
abbrev MatchingMapAt (k : ℕ) := Ground k → PairIndexAt k

def pairUnionAt {k : ℕ} (p : MatchingMapAt k) (I : Finset (PairIndexAt k)) : Finset (Ground k) :=
  univ.filter (fun x => p x ∈ I)

noncomputable def fullPairsAt {k : ℕ} (p : MatchingMapAt k) (T : Finset (Ground k)) : Finset (PairIndexAt k) := by
  classical
  exact univ.filter (fun i => ∀ x, p x = i → x ∈ T)

theorem union_size_at {k : ℕ} (p : MatchingMapAt k) (hp : Pairing p) (I : Finset (PairIndexAt k)) :
    (pairUnionAt p I).card = 2*I.card := by
  rw [pairUnionAt, ← sum_card_fiberwise_eq_card_filter univ I p, sum_const_nat (fun i _ => hp i),Nat.mul_comm]

theorem union_sub_at {k : ℕ} (p : MatchingMapAt k) (T : Finset (Ground k)) (I : Finset (PairIndexAt k)) :
    pairUnionAt p I ⊆ T ↔ I ⊆ fullPairsAt p T := by
  constructor
  · intro h i hi
    refine mem_filter.mpr ⟨mem_univ _,fun x hx => h (mem_filter.mpr ⟨mem_univ _,hx ▸ hi⟩)⟩
  · intro h x hx
    exact (mem_filter.mp (h (mem_filter.mp hx).2)).2 x rfl

noncomputable def faceMomentAt {k : ℕ} (p : MatchingMapAt k) (d : Paint k) (l : Fin (k+1)) (j : ℕ) : ℕ :=
  ∑ T ∈ faceBlocks d l, (fullPairsAt p T).card.choose j

theorem expand_moment_at {k : ℕ} (p : MatchingMapAt k)
    (d : Paint k) (l : Fin (k+1)) (j : ℕ) :
    faceMomentAt p d l j =
      ∑ I ∈ (univ : Finset (PairIndexAt k)).powersetCard j,
        ((faceBlocks d l).filter (pairUnionAt p I ⊆ ·)).card := by
  classical
  let H := (univ : Finset (PairIndexAt k)).powersetCard j
  let F := faceBlocks d l
  have families (T : Finset (Ground k)) :
      H.filter (fun I => pairUnionAt p I ⊆ T) = (fullPairsAt p T).powersetCard j := by
    ext I
    simp [H,mem_powersetCard,union_sub_at,and_comm]
  calc
    _ = ∑ T ∈ F, ∑ I ∈ H, (if pairUnionAt p I ⊆ T then 1 else 0) := by
      apply sum_congr rfl
      intro T _
      rw [← sum_filter]
      simp [families]
    _ = ∑ I ∈ H, ∑ T ∈ F, (if pairUnionAt p I ⊆ T then 1 else 0) := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro I _
      rw [← sum_filter]
      simp [F]

private theorem face_moment_eq_at {k : ℕ} (hk : 3 ≤ k) (p : MatchingMapAt k)
    (hp : Pairing p) (d : Paint k) (hd : ProperFaces d) (a b : Fin (k+1)) (j : ℕ)
    (hj : 2*j ≤ k-3) :
    faceMomentAt p d a j = faceMomentAt p d b j := by
  rw [expand_moment_at,expand_moment_at]
  apply sum_congr rfl
  intro I hi
  apply proper_counts (k := k-2) (fun B hb => ((mem_faceBlocks d a B).mp hb).1)
    (fun B hb => ((mem_faceBlocks d b B).mp hb).1)
  · intro R hr
    exact (proper_faces_cover hk d hd a R (by omega)).trans
      (proper_faces_cover hk d hd b R (by omega)).symm
  · rw [union_size_at p hp,(mem_powersetCard.mp hi).2]
    omega

noncomputable def matchingFacesAt {k : ℕ} (d : Paint k) (a : Fin (k+1)) (p : MatchingMapAt k) (t : ℕ) :=
  (faceBlocks d a).filter (fun T => (fullPairsAt p T).card = t)

private theorem alternating_atom (h r : ℕ) (le : h ≤ r) :
    (∑ j ∈ range r, ((-1 : ℤ)^j * h.choose j)) =
      (if h = 0 then 1 else 0) - (-1 : ℤ)^r * (if h = r then 1 else 0) := by
  have terms : (∑ j ∈ range (r+1), ((-1 : ℤ)^j * h.choose j)) =
      ∑ j ∈ range (h+1), ((-1 : ℤ)^j * h.choose j) := by
    symm
    apply sum_subset (range_subset_range.mpr (by omega))
    intro j hj hn
    rw [mem_range,not_lt] at hn
    simp [Nat.choose_eq_zero_of_lt (by omega : h < j)]
  rw [Int.alternating_sum_range_choose,sum_range_succ] at terms
  have last : (h.choose r : ℤ) = if h = r then 1 else 0 := by
    split_ifs with hr
    · simp [hr]
    · simp [Nat.choose_eq_zero_of_lt (lt_of_le_of_ne le hr)]
  rw [last] at terms
  exact eq_sub_of_add_eq terms

/-- The alternating combination of the two extremal matching cells is the
same for all face labels, without fixing the rank or the matching. -/
theorem matching_extremal_difference {k r : ℕ} (hk : 3 ≤ k) (kr : k-2 = 2*r)
    (p : MatchingMapAt k) (hp : Pairing p) (d : Paint k) (hd : ProperFaces d)
    (a b : Fin (k+1)) :
    ((matchingFacesAt d a p 0).card : ℤ) - (-1 : ℤ)^r * (matchingFacesAt d a p r).card =
      ((matchingFacesAt d b p 0).card : ℤ) - (-1 : ℤ)^r * (matchingFacesAt d b p r).card := by
  have calc_faces (l : Fin (k+1)) :
      ((matchingFacesAt d l p 0).card : ℤ) - (-1 : ℤ)^r * (matchingFacesAt d l p r).card =
        ∑ j ∈ range r, ((-1 : ℤ)^j * faceMomentAt p d l j) := by
    let F := faceBlocks d l
    let h (T : Finset (Ground k)) := (fullPairsAt p T).card
    have bound (T : Finset (Ground k)) (ht : T ∈ F) : h T ≤ r := by
      have bd := card_le_card ((union_sub_at p T _).2 Subset.rfl)
      rw [union_size_at p hp,((mem_faceBlocks d l T).mp ht).1,kr] at bd
      change 2*(h T) ≤ 2*r at bd
      omega
    have cell (j : ℕ) : (∑ T ∈ F, (if h T = j then (1 : ℤ) else 0)) =
        (matchingFacesAt d l p j).card := by
      rw [← sum_filter]
      simp [F,h,matchingFacesAt]
    simp_rw [faceMomentAt, Nat.cast_sum, mul_sum]
    rw [sum_comm]
    change _ = ∑ T ∈ F, ∑ j ∈ range r, ((-1 : ℤ)^j * (h T).choose j)
    rw [← cell 0,← cell r,mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro T ht
    exact (alternating_atom _ _ (bound T ht)).symm
  rw [calc_faces a,calc_faces b]
  apply sum_congr rfl
  intro j hj
  rw [face_moment_eq_at hk p hp d hd a b j (by have := mem_range.mp hj; omega)]

#print axioms matching_extremal_difference


theorem complete_faces_bound {k r : ℕ} (kr : k-2 = 2*r)
    (p : MatchingMapAt k) (hp : Pairing p) (d : Paint k) (l : Fin (k+1)) :
    (matchingFacesAt d l p r).card ≤ (k-1).choose r := by
  classical
  let F := matchingFacesAt d l p r
  have recover (T : Finset (Ground k)) (ht : T ∈ F) : pairUnionAt p (fullPairsAt p T) = T := by
    apply eq_of_subset_of_card_le ((union_sub_at p T _).2 Subset.rfl)
    obtain ⟨tf,c⟩ := mem_filter.mp ht
    have rank := ((mem_faceBlocks d l T).mp tf).1
    rw [union_size_at p hp,c,rank,kr]
  have inj : Set.InjOn (fullPairsAt p) F := fun T ht S hs he =>
    (recover T ht).symm.trans ((congrArg (pairUnionAt p) he).trans (recover S hs))
  have sub : F.image (fullPairsAt p) ⊆ (univ : Finset (PairIndexAt k)).powersetCard r := by
    intro J hj
    obtain ⟨T,ht,rfl⟩ := mem_image.mp hj
    exact mem_powersetCard.mpr ⟨subset_univ _,(mem_filter.mp ht).2⟩
  simpa [card_image_of_injOn inj,F] using card_le_card sub

private theorem zero_pairs_iff_inj {k : ℕ} (p : MatchingMapAt k) (hp : Pairing p)
    (T : Finset (Ground k)) : (fullPairsAt p T).card = 0 ↔ Set.InjOn p T := by
  constructor
  · intro none x hx y hy eq
    by_contra ne
    let fiber := (univ : Finset (Ground k)).filter (fun z => p z = p x)
    have sub : ({x,y} : Finset _) ⊆ fiber := by
      rw [insert_subset_iff,singleton_subset_iff]
      exact ⟨mem_filter.mpr ⟨mem_univ _,rfl⟩,mem_filter.mpr ⟨mem_univ _,eq.symm⟩⟩
    have all : ({x,y} : Finset _) = fiber :=
      eq_of_subset_of_card_le sub (by rw [card_pair ne]; exact (hp (p x)).le)
    have whole : p x ∈ fullPairsAt p T := by
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      intro z hz
      have hf : z ∈ fiber := mem_filter.mpr ⟨mem_univ _,hz⟩
      rw [← all,mem_insert,mem_singleton] at hf
      rcases hf with rfl | rfl <;> assumption
    exact notMem_empty _ (card_eq_zero.mp none ▸ whole)
  · intro inj
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    have every := (mem_filter.mp hi).2
    obtain ⟨x,y,ne,eq⟩ := card_eq_two.mp (hp i)
    have pf (z : Ground k) (hz : z ∈ ({x,y} : Finset _)) : p z = i := by
      have hf : z ∈ (univ : Finset (Ground k)).filter (fun v => p v = i) := eq.symm ▸ hz
      exact (mem_filter.mp hf).2
    have hx := pf x (mem_insert_self _ _)
    have hy := pf y (mem_insert_of_mem (mem_singleton_self _))
    exact ne (inj (every x hx) (every y hy) (hx.trans hy.symm))

private theorem partial_transversal_count {k : ℕ} (hk : 3 ≤ k)
    (p : MatchingMapAt k) (hp : Pairing p) :
    (k-1) * 2^(k-2) ≤ (((univ : Finset (Ground k)).powersetCard (k-2)).filter
      (fun T => (fullPairsAt p T).card = 0)).card := by
  classical
  let J (i : PairIndexAt k) := univ.erase i
  let fiber (i : PairIndexAt k) := (univ : Finset (Ground k)).filter (fun x => p x = i)
  let choice (i : PairIndexAt k) := (J i).pi fiber
  let pick (i : PairIndexAt k) (f : ∀ j ∈ J i, Ground k) :=
    (J i).attach.image (fun j => f j.val j.property)
  let C (i : PairIndexAt k) := (choice i).image (pick i)
  have picked {i f j} (hf : f ∈ choice i) (hj : j ∈ J i) : p (f j hj) = j :=
    (mem_filter.mp ((mem_pi.mp hf) j hj)).2
  have inject {i : PairIndexAt k} {f g : ∀ j ∈ J i, Ground k}
      (hf : f ∈ choice i) (hg : g ∈ choice i) (eq : pick i f = pick i g) : f = g := by
    funext j hj
    have hit : f j hj ∈ pick i g := eq ▸ mem_image.mpr ⟨⟨j,hj⟩,mem_attach _ _,rfl⟩
    obtain ⟨a,_,he⟩ := mem_image.mp hit
    have pa := (picked hg a.property).symm.trans ((congrArg p he).trans (picked hf hj))
    have ea : a = ⟨j,hj⟩ := Subtype.ext pa
    subst a
    exact he.symm
  have images {i : PairIndexAt k} {T : Finset (Ground k)} (hT : T ∈ C i) :
      T.image p = J i := by
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hT
    dsimp only [pick]
    rw [image_image]
    ext j
    constructor
    · intro hj
      obtain ⟨a,_,ha⟩ := mem_image.mp hj
      exact ((picked hf a.property).symm.trans ha) ▸ a.property
    · intro hj
      exact mem_image.mpr ⟨⟨j,hj⟩,mem_attach _ _,picked hf hj⟩
  have jcard (i : PairIndexAt k) : (J i).card = k-2 := by
    simp [J]
    omega
  have counts (i : PairIndexAt k) : (C i).card = 2^(k-2) := by
    dsimp only [C]
    rw [card_image_of_injOn (fun _ h₁ _ h₂ e => inject h₁ h₂ e)]
    dsimp only [choice]
    rw [card_pi,prod_congr rfl (fun j _ => hp j),prod_const,jcard]
  let U := (univ : Finset (PairIndexAt k)).biUnion C
  have disjoint : (↑(univ : Finset (PairIndexAt k)) : Set (PairIndexAt k)).PairwiseDisjoint C := by
    intro i _ j _ ne
    apply disjoint_left.mpr
    intro T hi hj
    have eq := (images hi).symm.trans (images hj)
    have hit : i ∈ J j := mem_erase.mpr ⟨ne,mem_univ i⟩
    have bad : i ∈ J i := eq.symm ▸ hit
    exact (notMem_erase i univ) bad
  have total : U.card = (k-1) * 2^(k-2) := by
    dsimp only [U]
    rw [card_biUnion disjoint,sum_const_nat (fun i _ => counts i),card_univ,Fintype.card_fin]
  have sub : U ⊆ (((univ : Finset (Ground k)).powersetCard (k-2)).filter
      (fun T => (fullPairsAt p T).card = 0)) := by
    intro T ht
    obtain ⟨i,_,hit⟩ := mem_biUnion.mp ht
    have hIm := images hit
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hit
    have size : (pick i f).card = k-2 := by
      apply le_antisymm
      · exact card_image_le.trans (by rw [card_attach,jcard])
      · exact (by rw [hIm,jcard] : k-2 ≤ ((pick i f).image p).card).trans card_image_le
    have pinj : Set.InjOn p (pick i f) :=
      card_image_iff.mp (by rw [size,hIm,jcard])
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,size⟩,
      (zero_pairs_iff_inj p hp _).mpr pinj⟩
  rw [← total]
  exact card_le_card sub

private theorem half_pascal_lower {r : ℕ} (hr : 2 ≤ r) :
    3 * (2*r+1).choose r ≤ 2 * 2^(2*r) := by
  let n := 2*r+1
  have adj := Nat.choose_succ_right_eq n (r-1)
  rw [show r-1+1 = r by omega,show n-(r-1) = r+2 by dsimp [n]; omega] at adj
  have near : n.choose r ≤ 2*n.choose (r-1) := by nlinarith
  have sub : ({r,r-1} : Finset ℕ) ⊆ range (r+1) := by
    simp [insert_subset_iff,singleton_subset_iff,mem_range, show r-1 < r+1 by omega]
  have le := sum_le_sum_of_subset (f := n.choose) sub
  rw [sum_insert (by simp; omega),sum_singleton] at le
  rw [Nat.sum_range_choose_halfway] at le
  rw [show 4 = 2^2 by decide,← pow_mul] at le
  change 3 * n.choose r ≤ 2 * 2^(2*r)
  omega

/-- Every label occurs on a partial transversal of each perfect matching
at every even parameter in the registered range. -/
theorem positive_matching_faces {k r : ℕ} (hk : 3 ≤ k) (hr : 2 ≤ r) (kr : k-2 = 2*r)
    (p : MatchingMapAt k) (hp : Pairing p) (d : Paint k) (hd : ProperFaces d) (l : Fin (k+1)) :
    (matchingFacesAt d l p 0).Nonempty := by
  classical
  by_contra! missing
  have zero : (matchingFacesAt d l p 0).card = 0 :=
    card_eq_zero.mpr missing
  let n := k-1
  have nn : n = 2*r+1 := by dsimp [n]; omega
  have cells (a : Fin (k+1)) : (matchingFacesAt d a p 0).card ≤ n.choose r := by
    have identity := matching_extremal_difference hk kr p hp d hd a l
    rw [zero,Nat.cast_zero] at identity
    have x := complete_faces_bound kr p hp d a
    have y := complete_faces_bound kr p hp d l
    have xi : ((matchingFacesAt d a p r).card : ℤ) ≤ n.choose r := by exact_mod_cast x
    have yi : ((matchingFacesAt d l p r).card : ℤ) ≤ n.choose r := by exact_mod_cast y
    have zi : ((matchingFacesAt d a p 0).card : ℤ) ≤ n.choose r := by
      rcases Nat.even_or_odd r with e | o
      · rw [e.neg_one_pow] at identity
        linarith
      · rw [o.neg_one_pow] at identity
        linarith
    exact_mod_cast zi
  let P := ((univ : Finset (Ground k)).powersetCard (k-2)).filter
      (fun T => (fullPairsAt p T).card = 0)
  have same (a : Fin (k+1)) : P.filter (d · = a) = matchingFacesAt d a p 0 := by
    ext T
    simp [P,matchingFacesAt,mem_powersetCard,mem_faceBlocks,and_comm,and_left_comm]
  have total := sum_card_fiberwise_eq_card_filter P (univ : Finset (Fin (k+1))) d
  simp only [mem_univ,filter_true,same] at total
  have up : P.card ≤ (k+1)*n.choose r := by
    rw [← total]
    calc
      _ ≤ ∑ a ∈ (univ : Finset (Fin (k+1))), n.choose r := sum_le_sum fun a _ => cells a
      _ = _ := by simp
  have lo := partial_transversal_count hk p hp
  change n * 2^(k-2) ≤ P.card at lo
  have pas := half_pascal_lower hr
  rw [← nn,← kr] at pas
  have nn4 : 4 < n := by omega
  have powpos : (0 : ℕ) < 2^(k-2) := by positivity
  have chpos : 0 < n.choose r := Nat.choose_pos (by omega)
  have k_eq : k+1 = n+2 := by omega
  rw [k_eq] at up
  nlinarith [Nat.mul_le_mul_left n pas, Nat.mul_lt_mul_of_pos_right nn4 chpos]

#print axioms positive_matching_faces

private theorem transversal_of_cover_at {k : ℕ} (p : MatchingMapAt k) (A : Finset (Ground k))
    (inj : Set.InjOn p A) (cover : A.image p = univ) : Transversal p A := by
  intro i
  have hi : i ∈ A.image p := cover ▸ mem_univ i
  obtain ⟨x,hx,eq⟩ := mem_image.mp hi
  apply card_eq_one.mpr
  refine ⟨x,eq_singleton_iff_unique_mem.mpr ⟨mem_filter.mpr ⟨hx,eq⟩,?_⟩⟩
  intro y hy
  exact inj (mem_filter.mp hy).1 hx ((mem_filter.mp hy).2.trans eq.symm)

/-- A fourteen-face hitting each pair at most once extends to a transversal. -/
theorem partial_transversal_extends {k : ℕ} (hk : 3 ≤ k) (p : MatchingMapAt k) (hp : Pairing p) (T : Finset (Ground k))
    (rank : T.card = k-2) (none : (fullPairsAt p T).card = 0) :
    ∃ A : Finset (Ground k), Transversal p A ∧ T ⊆ A := by
  have inj := (zero_pairs_iff_inj p hp T).mp none
  have size : (T.image p).card = k-2 := (card_image_of_injOn inj).trans rank
  have rest : ((T.image p)ᶜ : Finset (PairIndexAt k)).card = 1 := by rw [card_compl,Fintype.card_fin,size]; omega
  obtain ⟨i,missing⟩ := card_eq_one.mp rest
  have absent : i ∉ T.image p := mem_compl.mp (by rw [missing]; exact mem_singleton_self _)
  have pos := card_pos.mp (show 0 < ((univ : Finset (Ground k)).filter (fun x => p x = i)).card by rw [hp i]; decide)
  obtain ⟨x,hx⟩ := pos
  have px := (mem_filter.mp hx).2
  have fresh : x ∉ T := fun xt => absent (mem_image.mpr ⟨x,xt,px⟩)
  have image_eq : (insert x T).image p = univ := by
    rw [image_insert,px]
    ext j
    simp only [mem_insert,mem_univ,iff_true]
    by_cases jT : j ∈ T.image p
    · exact Or.inr jT
    · have jj := mem_compl.mpr jT
      rw [missing,mem_singleton] at jj
      exact Or.inl jj
  have image_inj : Set.InjOn p (↑(insert x T) : Set (Ground k)) := by
    apply (card_image_iff).mp
    rw [image_eq,card_univ,Fintype.card_fin,card_insert_of_notMem fresh,rank]
    omega
  exact ⟨insert x T,transversal_of_cover_at p _ image_inj image_eq,subset_insert _ _⟩


/-- A proper face map makes every perfect matching cube meet a face
of each label. A single-label vacancy component cannot be the cube. -/
theorem no_vacant_pair_cube {k r : ℕ} (hk : 3 ≤ k) (hr : 2 ≤ r) (kr : k-2 = 2*r)
    (d : Paint k) (hd : ProperFaces d) (l : Fin (k+1))
    (Q : Finset (Finset (Ground k))) (contains : Q ⊆ vacantBlocks d l) :
    ¬ (∃ p : MatchingMapAt k, Pairing p ∧ ∀ B, B ∈ Q ↔ Transversal p B) := by
  rintro ⟨p,hp,cube⟩
  obtain ⟨T,ht⟩ := positive_matching_faces hk hr kr p hp d hd l
  obtain ⟨tf,zero⟩ := mem_filter.mp ht
  have rank := ((mem_faceBlocks d l T).mp tf).1
  obtain ⟨A,ta,sub⟩ := partial_transversal_extends hk p hp T rank zero
  have ⟨ra,va⟩ := (mem_vacantBlocks d l A).mp (contains ((cube A).2 ta))
  have inside := proper_faces_inside hk d hd l A ra
  rw [if_pos va] at inside
  exact notMem_empty T (card_eq_zero.mp inside ▸ (mem_filter.mpr ⟨tf,sub⟩))

/-- Throughout the registered size and parity range, every bipartite
vacancy component has at least 3/2 times the minimum trade support. -/
theorem genuine_component_floor {k : ℕ} (hk : 16 ≤ k) (ho : Odd (k+1))
    (d : Paint k) (hd : ProperFaces d)
    {l : Fin (k+1)} {Q : Finset (Finset (Ground k))} {s : Finset (Ground k) → Bool}
    (fam : BipartiteVacantFamily d l Q s) (nonempty : Q.Nonempty) :
    6 * 2^(k-3) ≤ Q.card := by
  have k3 : 3 ≤ k := by omega
  rcases first_component_gap k3 ho d hd fam nonempty with small | large
  · obtain ⟨r,e⟩ := ho
    have kr : k-2 = 2*(r-1) := by omega
    have hr : 2 ≤ r-1 := by omega
    exact False.elim (no_vacant_pair_cube k3 hr kr d hd l Q fam.contained
      (minimum_is_pair_cube k3 d hd fam small))
  · rw [show k-1 = k-3+2 by omega,pow_add,show (2:ℕ)^2=4 by decide,
      show k-3+2-2=k-3 by omega] at large
    omega

/-- Each root has at least one quarter of the minimum trade support
in partners whose sign disagrees with Johnson-distance parity. -/
theorem genuine_error_floor {k : ℕ} (hk : 16 ≤ k) (ho : Odd (k+1))
    (d : Paint k) (hd : ProperFaces d)
    {l : Fin (k+1)} {Q : Finset (Finset (Ground k))} {s : Finset (Ground k) → Bool}
    (fam : BipartiteVacantFamily d l Q s) {A : Finset (Ground k)} (aq : A ∈ Q) :
    2^(k-3) ≤ (distanceErrors Q s A).card := by
  have floor := genuine_component_floor hk ho d hd fam ⟨A,aq⟩
  have row := distance_error_count (by omega : 3 ≤ k) d hd l Q s fam A aq
  rw [show k-1 = k-3+2 by omega,pow_add,show (2:ℕ)^2=4 by decide] at row
  omega

#print axioms genuine_error_floor
#print axioms partial_transversal_extends
#print axioms no_vacant_pair_cube
#print axioms genuine_component_floor

end Erdos835Links
