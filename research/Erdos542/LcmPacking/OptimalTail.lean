module
public import VacantStrip
public import SaturatedBand

public section
open Finset
namespace Erdos542Packing.OptimalTail
open QuotientProfile JointLevels ParityStrip VacantStrip

@[expose] def first (n : ℕ) (B : Finset ℕ) := B ∪ middle n B
@[expose] def completion (n : ℕ) (B : Finset ℕ) := first n B ∪ unused n (first n B)

private theorem middle_bounds {n m : ℕ} {B : Finset ℕ} (h : m∈middle n B) :
    0<m ∧ 2*m≤n ∧ n<3*m ∧ n/m=2 := by
  have e := mem_Ioc.mp (mem_filter.mp h).1
  have p : 0<m := by omega
  have l : 2≤n/m := (Nat.le_div_iff_mul_le p).mpr (by omega)
  have u : n/m<3 := (Nat.div_lt_iff_lt_mul p).mpr (by omega)
  omega

private theorem middle_disjoint (n : ℕ) (B : Finset ℕ) : Disjoint B (middle n B) := by
  apply disjoint_left.mpr
  intro b hb m
  exact (mem_filter.mp m).2 b hb (dvd_mul_left b 2)

private theorem top_disjoint (n : ℕ) (B : Finset ℕ) : Disjoint B (unused n B) := by
  apply disjoint_left.mpr
  intro b hb m
  exact (mem_filter.mp m).2.2 b hb (dvd_refl b)

private theorem first_valid {n : ℕ} {B : Finset ℕ} (hB : B⊆Icc 1 n)
    (sep : ∀ a∈B, ∀ b∈B, a≠b → n<a.lcm b) :
    first n B ⊆ Icc 1 n ∧ ∀ a∈first n B, ∀ b∈first n B, a≠b → n<a.lcm b := by
  have valid : first n B⊆Icc 1 n := union_subset hB (fun m hm => by
    have e := middle_bounds hm
    exact mem_Icc.mpr ⟨by omega,by omega⟩)
  have cross {b m : ℕ} (hb : b∈B) (hm : m∈middle n B) : n<b.lcm m := by
    by_contra! small
    have me := middle_bounds hm
    have pos := Nat.lcm_pos (mem_Icc.mp (hB hb)).1 me.1
    have forms := SaturatedBand.small_multiple me.2.2.1 pos small (Nat.dvd_lcm_right b m)
    have dv := Nat.dvd_lcm_left b m
    apply (mem_filter.mp hm).2 b hb
    rcases forms with e|e <;> rw [e] at dv
    · exact dvd_trans dv (dvd_mul_left m 2)
    · exact dv
  refine ⟨valid,?_⟩
  intro a ha b hb diff
  rcases mem_union.mp ha with ab|am <;> rcases mem_union.mp hb with bb|bm
  · exact sep a ab b bb diff
  · exact cross ab bm
  · rw [Nat.lcm_comm]; exact cross bb am
  · by_contra! small
    have ea := middle_bounds am
    have eb := middle_bounds bm
    have pos := Nat.lcm_pos ea.1 eb.1
    have ax := SaturatedBand.small_multiple ea.2.2.1 pos small (Nat.dvd_lcm_left a b)
    have bx := SaturatedBand.small_multiple eb.2.2.1 pos small (Nat.dvd_lcm_right a b)
    omega

theorem admissible {n : ℕ} {B : Finset ℕ} (hB : B⊆Icc 1 n)
    (sep : ∀ a∈B, ∀ b∈B, a≠b → n<a.lcm b) :
    completion n B ⊆ Icc 1 n ∧
      (∀ a∈completion n B, ∀ b∈completion n B, a≠b → n<a.lcm b) ∧
      unused n (completion n B)=∅ :=
  SaturatedBand.complete_valid (first_valid hB sep).1 (first_valid hB sep).2

theorem contains (n : ℕ) (B : Finset ℕ) : B ⊆ completion n B :=
  subset_trans subset_union_left subset_union_left

theorem other_shallow {n a : ℕ} {B : Finset ℕ} (ha : a∈completion n B) (out : a∉B) :
    n<3*a := by
  rcases mem_union.mp ha with f|u
  · exact (middle_bounds ((mem_union.mp f).resolve_left out)).2.2.1
  · have e := mem_filter.mp u
    omega

theorem filled_strip (n : ℕ) (B : Finset ℕ) : middle n (completion n B)=∅ := by
  apply eq_empty_of_forall_notMem
  intro m hm
  have info := mem_filter.mp hm
  have free : m∈middle n B := mem_filter.mpr ⟨info.1,fun b hb => info.2 b (contains n B hb)⟩
  have into : m∈completion n B := mem_union_left _ (mem_union_right _ free)
  exact info.2 m into (dvd_mul_left m 2)

/-- The two saturation steps attain the dual value for every admissible fixed core. -/
theorem attains {n : ℕ} {B : Finset ℕ} (hB : B⊆Icc 1 n)
    (sep : ∀ a∈B, ∀ b∈B, a≠b → n<a.lcm b) :
    (∑ a∈completion n B,(1:ℚ)/a) = value n B := by
  let M := middle n B
  let F := first n B
  have fvalid := first_valid hB sep
  have e := quotient_balance F fvalid.1 fvalid.2
  have mid : (∑ a∈M,top (n/a)/a) = (1/2:ℚ)*(∑ a∈M,(1:ℚ)/a) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro a h
    rw [(middle_bounds h).2.2.2,show top 2=1/2 by decide +kernel,mul_one_div]
  have used : (∑ a∈F,top (n/a)/a) =
      (∑ a∈B,top (n/a)/a)+(1/2:ℚ)*(∑ a∈M,(1:ℚ)/a) := by
    rw [show F=B∪M by rfl,sum_union (middle_disjoint n B),mid]
  have firstmass : (∑ a∈F,(1:ℚ)/a) = (∑ a∈B,(1:ℚ)/a)+(∑ a∈M,(1:ℚ)/a) :=
    sum_union (middle_disjoint n B)
  have total : (∑ a∈completion n B,(1:ℚ)/a) = (∑ a∈F,(1:ℚ)/a)+(∑ a∈unused n F,(1:ℚ)/a) :=
    sum_union (top_disjoint n F)
  have v := vacancy_balance B hB sep
  change (∑ a∈B,charge n a)+(∑ a∈unused n B,(1:ℚ)/a)+(1/2)*(∑ a∈M,(1:ℚ)/a)=price n at v
  unfold value
  rw [sum_sub_distrib]
  linarith [quotient_balance B hB sep]

#print axioms admissible
#print axioms filled_strip
#print axioms attains

end Erdos542Packing.OptimalTail
