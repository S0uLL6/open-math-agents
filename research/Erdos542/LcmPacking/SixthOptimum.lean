module
public import SixthLayer
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset

public section
open Finset
namespace Erdos542Packing.SixthOptimum
open QuotientProfile JointLevels ParityStrip VacantStrip SixthLayer

@[expose] def gain (n a : ℕ) : ℚ := 1/a-charge n a

@[expose] def separated (n : ℕ) (D : Finset ℕ) : Prop :=
  ∀ a∈D, ∀ b∈D, a≠b → n<a.lcm b

instance separated_decidable (n : ℕ) (D : Finset ℕ) : Decidable (separated n D) := by
  unfold separated
  infer_instance

/-- Positive candidates disjoint from the fixed core, through quotient six. -/
@[expose] def candidates (n : ℕ) (B : Finset ℕ) : Finset ℕ :=
  (Ioc (n/7) n).filter (fun a => 0<gain n a ∧ ∀ b∈B, n<a.lcm b)

@[expose] def keys (n : ℕ) (B : Finset ℕ) : Finset (ℕ →₀ ℕ) :=
  (candidates n B).image roughKey

@[expose] def fiber (n : ℕ) (B : Finset ℕ) (k : ℕ →₀ ℕ) : Finset ℕ :=
  (candidates n B).filter (fun a => roughKey a=k)

@[expose] def weights (n : ℕ) (D : Finset ℕ) : Finset ℚ :=
  (D.powerset.filter (separated n)).image (fun S => ∑ a∈S,gain n a)

theorem weights_nonempty (n : ℕ) (D : Finset ℕ) : (weights n D).Nonempty :=
  ⟨0,mem_image.mpr ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp [separated]⟩,by simp⟩⟩

@[expose] def best (n : ℕ) (D : Finset ℕ) : ℚ :=
  (weights n D).max' (weights_nonempty n D)

@[expose] def score (n : ℕ) (B : Finset ℕ) : ℚ :=
  value n B+∑ k∈keys n B,best n (fiber n B k)

theorem best_upper {n : ℕ} {D T : Finset ℕ} (sub : T⊆D) (sep : separated n T) :
    (∑ a∈T,gain n a)≤best n D := by
  exact le_max' (weights n D) _ (mem_image.mpr ⟨T,mem_filter.mpr ⟨mem_powerset.mpr sub,sep⟩,rfl⟩)

theorem best_attains (n : ℕ) (D : Finset ℕ) :
    ∃ T⊆D, separated n T ∧ (∑ a∈T,gain n a)=best n D := by
  obtain ⟨T,tm,eq⟩ := mem_image.mp ((weights n D).max'_mem (weights_nonempty n D))
  exact ⟨T, mem_powerset.mp (mem_filter.mp tm).1,(mem_filter.mp tm).2,eq⟩

private theorem candidate_bounds {n a : ℕ} {B : Finset ℕ} (h : a∈candidates n B) :
    a∈Icc 1 n ∧ n<7*a := by
  have e := mem_Ioc.mp (mem_filter.mp h).1
  exact ⟨mem_Icc.mpr ⟨by omega,e.2⟩,by omega⟩

theorem candidate_levels {n a : ℕ} {B : Finset ℕ} (h : a∈candidates n B) :
    n/a=3 ∨ n/a=4 ∨ n/a=6 := by
  obtain ⟨ab,h7⟩ := candidate_bounds h
  obtain ⟨ap,an⟩ := mem_Icc.mp ab
  have pos : 0<a := by omega
  have g := (mem_filter.mp h).2.1
  change (0:ℚ)<1/a-charge n a at g
  have h3 : 3*a≤n := by
    by_contra! bad
    linarith [shallow_paid pos an bad]
  have ne5 : n/a≠5 := fun eq => (not_lt_of_ge (sub_nonpos.mpr (FourthLayer.fifth_paid pos eq))) g
  have lower := (Nat.le_div_iff_mul_le pos).mpr h3
  have upper := (Nat.div_lt_iff_lt_mul pos).mpr h7
  omega

/-- For a fixed core, the maximum through quotient six separates by the
prime-to-30 profiles. Local maxima are attained simultaneously. -/
theorem attains {n : ℕ} {B : Finset ℕ} (hB : B⊆Icc 1 n)
    (sep : separated n B) :
    ∃ A : Finset ℕ, B⊆A ∧ A⊆Icc 1 n ∧ separated n A ∧
      (∀ a∈A, a∉B → n<7*a) ∧ (∑ a∈A,(1:ℚ)/a)=score n B := by
  classical
  choose T opt using fun k => best_attains n (fiber n B k)
  let D := (keys n B).biUnion T
  let C := B∪D
  have df {a : ℕ} (ha : a∈D) : a∈candidates n B := by
    obtain ⟨k,_,hm⟩ := mem_biUnion.mp ha
    exact (mem_filter.mp ((opt k).1 hm)).1
  have hD : Disjoint B D := by
    apply disjoint_left.mpr
    intro a ha hm
    have clash := (mem_filter.mp (df hm)).2.2 a ha
    have bound := (mem_Icc.mp (candidate_bounds (df hm)).1).2
    rw [Nat.lcm_self] at clash
    exact (not_lt_of_ge bound) clash
  have diff : (keys n B : Set (ℕ →₀ ℕ)).PairwiseDisjoint T := by
    intro k hk l hl ne
    apply disjoint_left.mpr
    intro a ha hb
    exact ne (((mem_filter.mp ((opt k).1 ha)).2).symm.trans ((mem_filter.mp ((opt l).1 hb)).2))
  have cs : C⊆Icc 1 n := union_subset hB (fun a ha => (candidate_bounds (df ha)).1)
  have cv : separated n C := by
    intro a am b bm ne
    rcases mem_union.mp am with ab|aD <;> rcases mem_union.mp bm with bb|bD
    · exact sep a ab b bb ne
    · rw [Nat.lcm_comm]
      exact (mem_filter.mp (df bD)).2.2 a ab
    · exact (mem_filter.mp (df aD)).2.2 b bb
    · obtain ⟨k,_,ak⟩ := mem_biUnion.mp aD
      obtain ⟨l,_,bl⟩ := mem_biUnion.mp bD
      by_cases eq : k=l
      · subst l
        exact (opt k).2.1 a ak b bl ne
      · by_contra! collision
        have ax := candidate_bounds (df aD)
        have bx := candidate_bounds (df bD)
        have same := same_rough_of_conflict (by have := (mem_Icc.mp ax.1).1; omega)
          (by have := (mem_Icc.mp bx.1).1; omega) ax.2 bx.2 collision
        exact eq (((mem_filter.mp ((opt k).1 ak)).2).symm.trans
          (same.trans (mem_filter.mp ((opt l).1 bl)).2))
  let A := OptimalTail.completion n C
  have h := OptimalTail.admissible cs cv
  refine ⟨A,subset_trans subset_union_left (OptimalTail.contains n C),h.1,h.2.1,?_,?_⟩
  · intro a ha out
    by_cases inside : a∈C
    · exact (candidate_bounds (df ((mem_union.mp inside).resolve_left out))).2
    · have shallow := OptimalTail.other_shallow ha inside
      omega
  · rw [OptimalTail.attains cs cv,score]
    change price n+(∑ a∈B∪D,gain n a) = (price n+∑ b∈B,gain n b)+_
    rw [sum_union hD,add_assoc]
    congr 1
    rw [show D=(keys n B).biUnion T by rfl,sum_biUnion diff]
    congr 1
    exact sum_congr rfl (fun k _ => (opt k).2.2)

theorem upper_of_positive_deep {n : ℕ} {A B : Finset ℕ} (incl : B⊆A) (hA : A⊆Icc 1 n)
    (sep : separated n A) (deep : ∀ a∈A, a∉B → 0<gain n a → n<7*a) :
    (∑ a∈A,(1:ℚ)/a)≤score n B := by
  classical
  let D := (A \ B).filter (fun a => 0<gain n a)
  have active : D⊆candidates n B := by
    intro a ha
    obtain ⟨am,bonus⟩ := mem_filter.mp ha
    obtain ⟨aa,out⟩ := mem_sdiff.mp am
    have e := mem_Icc.mp (hA aa)
    have hi := deep a aa out bonus
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,e.2⟩,bonus,
      fun b hb => sep a aa b (incl hb) (fun eq => out (eq ▸ hb))⟩
  have maps {a : ℕ} (ha : a∈D) : roughKey a∈keys n B := mem_image_of_mem _ (active ha)
  have extra : (∑ a∈A \ B,gain n a) ≤ ∑ k∈keys n B,best n (fiber n B k) := by
    calc
      _ ≤ ∑ a∈A \ B,if 0<gain n a then gain n a else 0 := by
        apply sum_le_sum
        intro a _
        split <;> linarith
      _ = ∑ a∈D,gain n a := (sum_filter ..).symm
      _ = ∑ k∈keys n B, ∑ a∈D.filter (fun a => roughKey a=k),gain n a :=
        (sum_fiberwise_of_maps_to (fun _ ha => maps ha) _).symm
      _ ≤ _ := by
        apply sum_le_sum
        intro k _
        apply best_upper
        · intro a ha
          exact mem_filter.mpr ⟨active (mem_filter.mp ha).1,(mem_filter.mp ha).2⟩
        · intro a ha b hb ne
          exact sep a ((mem_sdiff.mp (mem_filter.mp (mem_filter.mp ha).1).1).1) b
            ((mem_sdiff.mp (mem_filter.mp (mem_filter.mp hb).1).1).1) ne
  have parts := sum_sdiff incl (f:=gain n)
  have all : (∑ a∈A,gain n a) = (∑ a∈A,(1:ℚ)/a)-∑ a∈A,charge n a := sum_sub_distrib ..
  change (∑ a∈A,(1:ℚ)/a)≤price n+(∑ a∈B,gain n a)+_
  linarith [charge_capacity A hA sep]

theorem upper {n : ℕ} {A B : Finset ℕ} (incl : B⊆A) (hA : A⊆Icc 1 n)
    (sep : separated n A) (deep : ∀ a∈A, a∉B → n<7*a) :
    (∑ a∈A,(1:ℚ)/a)≤score n B :=
  upper_of_positive_deep incl hA sep (fun a ha out _ => deep a ha out)

#print axioms upper_of_positive_deep
#print axioms candidate_levels
#print axioms attains
#print axioms upper
end Erdos542Packing.SixthOptimum
