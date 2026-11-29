module
public import OddBand
public import Mathlib.Data.Nat.Prime.Basic

public section
open Finset
namespace Erdos542Packing.SaturatedBand
open QuotientProfile OddBand

/-- Two quotient classes with no cross-class collisions. -/
@[expose] def middle (t : ℕ) := Ioc (140*t) (156*t)
@[expose] def seed (t : ℕ) := band t ∪ middle t
@[expose] def full (t : ℕ) := seed t ∪ unused (338*t) (seed t)

private theorem small_multiple {n q x : ℕ} (hop : n<3*q) (xp : 0<x) (small : x≤n) (dvd : q∣x) :
    x=q ∨ x=2*q := by
  obtain ⟨k,rfl⟩ := dvd
  have qp : 0<q := by omega
  have kp : k≠0 := by intro zero; simp [zero] at xp
  have klt : k<3 := by
    by_contra! h
    have := Nat.mul_le_mul_left q h
    rw [Nat.mul_comm q 3] at this
    omega
  rcases (by omega : k=1 ∨ k=2) with e|e <;> simp [e,Nat.mul_comm]

private theorem unique_top {n q x : ℕ} (hop : n<2*q) (xp : 0<x) (small : x≤n) (dvd : q∣x) :
    x=q := by
  rcases small_multiple (by omega : n<3*q) xp small dvd with h|h
  · exact h
  · omega

private theorem middle_level {t q : ℕ} (hq : q ∈ middle t) : (338*t)/q=2 := by
  have h := mem_Ioc.mp hq
  have qp : 0<q := by omega
  have g : 2≤(338*t)/q := (Nat.le_div_iff_mul_le qp).mpr (by omega)
  have l : (338*t)/q<3 := (Nat.div_lt_iff_lt_mul qp).mpr (by omega)
  omega

private theorem incompatible {t b q : ℕ} (hb : b∈band t) (hq : q∈middle t) : ¬b∣q := by
  have b' := edges hb
  have q' := mem_Ioc.mp hq
  rintro ⟨k,rfl⟩
  by_cases small : k≤5
  · have := Nat.mul_le_mul_left b small
    omega
  · have := Nat.mul_le_mul_left b (show 6≤k by omega)
    omega

private theorem cross {t b q : ℕ} (hb : b∈band t) (hq : q∈middle t) :
    338*t < b.lcm q := by
  by_contra! le
  have b' := edges hb
  have q' := mem_Ioc.mp hq
  have xp : 0<b.lcm q := Nat.lcm_pos (by omega) (by omega)
  have h := small_multiple (by omega : 338*t<3*q) xp le (Nat.dvd_lcm_right b q)
  have hd := Nat.dvd_lcm_left b q
  rcases h with h|h <;> rw [h] at hd
  · exact incompatible hb hq hd
  · have cop : b.Coprime 2 := Nat.coprime_two_right.mpr (⟨b/2,by omega⟩)
    exact incompatible hb hq (cop.dvd_mul_left.mp hd)

private theorem seed_valid {t : ℕ} (ht : 0<t) :
    seed t ⊆ Icc 1 (338*t) ∧
    (∀ a ∈ seed t, ∀ b ∈ seed t, a≠b → 338*t<a.lcm b) := by
  obtain ⟨hb,sep,_,_⟩ := band_admissible ht
  constructor
  · intro b h
    rcases mem_union.mp h with h|h
    · exact hb h
    · have := mem_Ioc.mp h
      exact mem_Icc.mpr ⟨by omega,by omega⟩
  · intro a ha b h ne
    rcases mem_union.mp ha with ha|ha <;> rcases mem_union.mp h with h|h
    · exact sep a ha b h ne
    · exact cross ha h
    · rw [Nat.lcm_comm]
      exact cross h ha
    · by_contra! le
      have a' := mem_Ioc.mp ha
      have b' := mem_Ioc.mp h
      have xp := Nat.lcm_pos (by omega : 0<a) (by omega : 0<b)
      have x := small_multiple (by omega : 338*t<3*a) xp le (Nat.dvd_lcm_left a b)
      have y := small_multiple (by omega : 338*t<3*b) xp le (Nat.dvd_lcm_right a b)
      omega

private theorem complete_valid {n : ℕ} {A : Finset ℕ} (hA : A ⊆ Icc 1 n)
    (sep : ∀ a ∈ A, ∀ b ∈ A, a≠b → n<a.lcm b) :
    (A ∪ unused n A) ⊆ Icc 1 n ∧
    (∀ a ∈ (A ∪ unused n A), ∀ b ∈ (A ∪ unused n A), a≠b → n<a.lcm b) ∧
    unused n (A ∪ unused n A) = ∅ := by
  have lim : A ∪ unused n A ⊆ Icc 1 n :=
    union_subset hA (fun _ hm => (mem_filter.mp hm).1)
  have meet (a : ℕ) (ha : a∈A ∪ unused n A) (m : ℕ) (hm : m∈unused n A) (ne : a≠m) :
      n<a.lcm m := by
    by_contra! le
    have m' := mem_filter.mp hm
    have xp := Nat.lcm_pos (mem_Icc.mp (lim ha)).1 (mem_Icc.mp m'.1).1
    have he := unique_top (by omega : n<2*m) xp le (Nat.dvd_lcm_right a m)
    have hd := Nat.dvd_lcm_left a m
    rw [he] at hd
    rcases mem_union.mp ha with h|h
    · exact m'.2.2 a h hd
    · have a' := mem_filter.mp h
      exact ne (unique_top (by omega : n<2*a) (mem_Icc.mp m'.1).1 (mem_Icc.mp m'.1).2 hd).symm
  refine ⟨lim,?_,?_⟩
  · intro a ha b hb ne
    by_cases ub : b∈unused n A
    · exact meet a ha b ub ne
    by_cases ua : a∈unused n A
    · rw [Nat.lcm_comm]
      exact meet b hb a ua (Ne.symm ne)
    exact sep a ((mem_union.mp ha).resolve_right ua) b ((mem_union.mp hb).resolve_right ub) ne
  · apply eq_empty_of_forall_notMem
    intro m hm
    have h := mem_filter.mp hm
    have mu : m∈unused n A := mem_filter.mpr ⟨h.1,h.2.1,
      fun a ha => h.2.2 a (mem_union_left _ ha)⟩
    exact h.2.2 m (mem_union_right _ mu) (dvd_refl _)

private theorem mid_card (t : ℕ) : (middle t).card=16*t := by
  rw [middle,Nat.card_Ioc]
  omega

/-- Saturating the upper half gives genuine admissible examples meeting both count obstructions. -/
theorem saturated_obstructions {t : ℕ} (ht : 0<t) :
    full t ⊆ Icc 1 (338*t) ∧
    (∀ a ∈ full t, ∀ b ∈ full t, a≠b → 338*t<a.lcm b) ∧
    (∀ a ∈ full t, 338*t<a*a) ∧
    (∃ a ∈ full t, 4*a≤338*t) ∧
    unused (338*t) (full t) = ∅ ∧
    (1/28:ℚ) < ∑ a ∈ (full t).filter (fun a => a%2=1 ∧ 11*a≤338*t), (1:ℚ)/a ∧
    ((full t).filter (fun a => ((338*t)/a)%2=1)).card <
      18* ((full t).filter (fun a => ((338*t)/a)%2=0)).card := by
  obtain ⟨lim,sep,z⟩ := complete_valid (seed_valid ht).1 (seed_valid ht).2
  obtain ⟨_,_,props,⟨a,ha,small⟩⟩ := band_admissible ht
  refine ⟨lim,sep,?_,⟨a,mem_union_left _ (mem_union_left _ ha),small⟩,z,?_,?_⟩
  · intro b hb
    rcases mem_union.mp hb with hs|hu
    · rcases mem_union.mp hs with h|h
      · exact (props b h).1
      · have hmid := mem_Ioc.mp h
        have g := Nat.mul_le_mul_left b (by omega : 3≤b)
        omega
    · have hi := (mem_filter.mp hu).2.1
      have g := Nat.mul_le_mul_left b (by omega : 2≤b)
      omega
  · apply (band_mass ht).trans_le
    apply sum_le_sum_of_subset_of_nonneg
    · intro b hb
      have h := props b hb
      exact mem_filter.mpr ⟨mem_union_left _ (mem_union_left _ hb),h.2.2.1,h.2.1⟩
    · intros; positivity
  · have o : (full t).filter (fun a => ((338*t)/a)%2=1) ⊆ Ioc (169*t) (338*t) := by
      intro b hb
      have h := mem_filter.mp hb
      rcases mem_union.mp h.1 with hs|hu
      · rcases mem_union.mp hs with s|s
        · have := (props b s).2.2.2
          omega
        · have := middle_level s
          omega
      · have m := mem_filter.mp hu
        have e := mem_Icc.mp m.1
        exact mem_Ioc.mpr ⟨by omega,e.2⟩
    have e : middle t ⊆ (full t).filter (fun a => ((338*t)/a)%2=0) := by
      intro b hb
      exact mem_filter.mpr ⟨mem_union_left _ (mem_union_right _ hb),by rw [middle_level hb]⟩
    have he := card_le_card e
    have ho := card_le_card o
    rw [Nat.card_Ioc] at ho
    rw [mid_card] at he
    omega

private theorem uniform {S : Finset ℕ} (k : ℕ) (kp : 0<k) (lo : ∀ b ∈ S, k≤b) :
    (∑ b ∈ S, (1:ℚ)/b) ≤ (S.card:ℚ)/k := by
  calc
    _ ≤ ∑ _ ∈ S, (1:ℚ)/k := sum_le_sum (fun b hb =>
      div_le_div_of_nonneg_left (by norm_num) (by exact_mod_cast kp) (by exact_mod_cast lo b hb))
    _ = _ := by rw [sum_const,nsmul_eq_mul,mul_one_div]

/-- The examples satisfying both necessary conditions still obey the desired reciprocal bound. -/
theorem saturated_below_one {t : ℕ} (ht : 0<t) : (∑ a ∈ full t, (1:ℚ)/a)<1 := by
  have dt : Disjoint (band t) (middle t) := by
    apply disjoint_left.mpr
    intro b hb hm
    have := edges hb
    have := mem_Ioc.mp hm
    omega
  have du : Disjoint (seed t) (unused (338*t) (seed t)) := by
    apply disjoint_left.mpr
    intro a ha hu
    exact (mem_filter.mp hu).2.2 a ha (dvd_refl _)
  have lbound := uniform (26*t) (by omega : 0<26*t) (fun b (hb : b∈band t) => (edges hb).1.le)
  have mbound := uniform (140*t) (by omega : 0<140*t) (fun b (hb : b∈middle t) => (mem_Ioc.mp hb).1.le)
  have ubound : (∑ b ∈ unused (338*t) (seed t), (1:ℚ)/b) ≤ top (338*t) := by
    apply sum_le_sum_of_subset_of_nonneg
    · intro b hb
      have h := mem_filter.mp hb
      exact mem_Ioc.mpr ⟨h.2.1,(mem_Icc.mp h.1).2⟩
    · intros; positivity
  have htop := row_compare 5 (338*t) (by omega) (by decide)
  have five : top 5=47/60 := by decide +kernel
  rw [five] at htop
  rw [band_card] at lbound
  rw [mid_card] at mbound
  have qt : (t:ℚ)≠0 := by exact_mod_cast (by omega : t≠0)
  push_cast at lbound mbound
  rw [show (t:ℚ)/(26*t)=1/26 by field_simp] at lbound
  rw [show (16:ℚ)*t/(140*t)=4/35 by field_simp; ring] at mbound
  rw [full,sum_union du,seed,sum_union dt]
  unfold seed at ubound
  linarith

#print axioms saturated_obstructions
#print axioms saturated_below_one

end Erdos542Packing.SaturatedBand
