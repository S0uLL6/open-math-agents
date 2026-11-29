import research.Erdos835.Johnson.DistanceParity
import Mathlib.Combinatorics.Hall.Finite

/-! A common transversal for two perfect pairings, and consequences of the
simple-trade normal form and volume gaps at k=16. -/

namespace Erdos835Links

open Finset

def Pairing {α ι : Type*} [Fintype α] [DecidableEq ι] (p : α → ι) : Prop :=
  ∀ i, ((univ : Finset α).filter (fun x => p x = i)).card = 2

def Transversal {α ι : Type*} [DecidableEq ι] (p : α → ι) (A : Finset α) : Prop :=
  ∀ i, (A.filter (fun x => p x = i)).card = 1

/-- The pair-index incidence graph is a regular bipartite multigraph. Hall
produces a set meeting each pair of both partitions in precisely one point. -/
theorem two_pairings_meet {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq α] [DecidableEq ι]
    (p q : α → ι) (hp : Pairing p) (hq : Pairing q) :
    ∃ A : Finset α, Transversal p A ∧ Transversal q A := by
  classical
  let neighbors (i : ι) := ((univ : Finset α).filter (fun x => p x = i)).image q
  have count (g : α → ι) (pg : Pairing g) (S : Finset ι) :
      ((univ : Finset α).filter (fun x => g x ∈ S)).card = 2*S.card := by
    rw [← sum_card_fiberwise_eq_card_filter univ S g, sum_const_nat (fun i _ => pg i), Nat.mul_comm]
  have hall (S : Finset ι) : S.card ≤ (S.biUnion neighbors).card := by
    have sub : (univ : Finset α).filter (fun x => p x ∈ S) ⊆
        univ.filter (fun x => q x ∈ S.biUnion neighbors) := by
      intro x hx
      refine mem_filter.mpr ⟨mem_univ _,mem_biUnion.mpr ⟨p x,(mem_filter.mp hx).2,?_⟩⟩
      exact mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,rfl⟩,rfl⟩
    have h := card_le_card sub
    rw [count p hp S,count q hq] at h
    omega
  obtain ⟨f,hi,hf⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' neighbors).mp hall
  have sur : Function.Surjective f := (Finite.injective_iff_surjective).mp hi
  have representative (i : ι) : ∃ x, p x = i ∧ q x = f i := by
    obtain ⟨x,hx,he⟩ := mem_image.mp (hf i)
    exact ⟨x,(mem_filter.mp hx).2,he⟩
  let choose (i : ι) := (representative i).choose
  have spec (i : ι) : p (choose i) = i ∧ q (choose i) = f i := (representative i).choose_spec
  let A := (univ : Finset ι).image choose
  have inside (i : ι) : choose i ∈ A := mem_image.mpr ⟨i,mem_univ _,rfl⟩
  refine ⟨A,?_,?_⟩
  · intro i
    apply card_eq_one.mpr
    refine ⟨choose i,eq_singleton_iff_unique_mem.mpr ⟨mem_filter.mpr ⟨inside i,(spec i).1⟩,?_⟩⟩
    intro b hb
    obtain ⟨hba,e⟩ := mem_filter.mp hb
    obtain ⟨j,_,rfl⟩ := mem_image.mp hba
    exact congrArg choose ((spec j).1.symm.trans e)
  · intro i
    obtain ⟨j,hj⟩ := sur i
    apply card_eq_one.mpr
    refine ⟨choose j,eq_singleton_iff_unique_mem.mpr
      ⟨mem_filter.mpr ⟨inside j,(spec j).2.trans hj⟩,?_⟩⟩
    intro b hb
    obtain ⟨hba,e⟩ := mem_filter.mp hb
    obtain ⟨z,_,rfl⟩ := mem_image.mp hba
    exact congrArg choose (hi ((spec z).2.symm.trans (e.trans hj.symm)))

/-- The published minimum-volume normal form specializes to this condition
for uniform rank 15 on 30 points. -/
def IsPairCube (Q : Finset (Finset (Ground 16))) : Prop :=
  ∃ p : Ground 16 → Fin 15, Pairing p ∧ ∀ A, A ∈ Q ↔ Transversal p A

theorem disjoint_pair_cubes_impossible {Q R : Finset (Finset (Ground 16))}
    (hq : IsPairCube Q) (hr : IsPairCube R) : ¬Disjoint Q R := by
  obtain ⟨p,pp,hp⟩ := hq
  obtain ⟨q,qq,hr⟩ := hr
  obtain ⟨A,ap,aq⟩ := two_pairings_meet p q pp qq
  exact fun h => disjoint_left.mp h ((hp A).2 ap) ((hr A).2 aq)

/-- This counting lemma isolates a cubic minimum and the first volume gap.
Both inputs are proved for the present bipartite families in later modules. -/
theorem component_bound_from_normal_form_16 (parts : Finset (Finset (Finset (Ground 16))))
    (disj : (↑parts : Set (Finset (Finset (Ground 16)))).PairwiseDisjoint id)
    (volume : ∑ Q ∈ parts, Q.card ≤ 18249120)
    (spectrum : ∀ Q ∈ parts, (Q.card = 32768 ∧ IsPairCube Q) ∨ 49152 ≤ Q.card) :
    parts.card ≤ 371 := by
  by_cases hex : ∃ Q ∈ parts, Q.card = 32768
  · obtain ⟨C,hc,cm⟩ := hex
    have cube : IsPairCube C := by rcases spectrum C hc with hh | hh; exact hh.2; omega
    have lower (Q) (hq : Q ∈ parts.erase C) : 49152 ≤ Q.card := by
      obtain ⟨ne,hin⟩ := mem_erase.mp hq
      rcases spectrum Q hin with hh | hh
      · exact False.elim (disjoint_pair_cubes_impossible hh.2 cube (disj hin hc ne))
      · exact hh
    have bd : (parts.erase C).card * 49152 ≤ ∑ Q ∈ parts.erase C, Q.card := calc
      _ = ∑ _Q ∈ parts.erase C, (49152 : ℕ) := by simp
      _ ≤ _ := sum_le_sum lower
    rw [card_erase_of_mem hc] at bd
    have hsum := sum_erase_add parts (fun Q : Finset (Finset (Ground 16)) => Q.card) hc
    omega
  · have low (Q) (hq : Q ∈ parts) : 49152 ≤ Q.card := by
      rcases spectrum Q hq with hh | hh
      · exact False.elim (hex ⟨Q,hq,hh.1⟩)
      · exact hh
    have bd : parts.card * 49152 ≤ ∑ Q ∈ parts, Q.card := calc
      _ = ∑ _Q ∈ parts, (49152 : ℕ) := by simp
      _ ≤ _ := sum_le_sum low
    omega

/-- Without any volume classification the global total forces at least one
component size not divisible by 64. -/
theorem exceptional_residue_16 {ι : Type*} (parts : Finset ι) (size : ι → ℕ)
    (total : ∑ i ∈ parts, size i = 18249120) : ∃ i ∈ parts, ¬64 ∣ size i := by
  by_contra! all
  have h : 64 ∣ ∑ i ∈ parts, size i := Finset.dvd_sum all
  rw [total] at h
  omega

/-- The small-volume gaps theorem forces this exception almost to twice
the minimum. The volume spectrum itself remains an explicit premise. -/
theorem large_exception_from_spectrum_16 {ι : Type*} (parts : Finset ι) (size : ι → ℕ)
    (total : ∑ i ∈ parts, size i = 18249120)
    (spectrum : ∀ i ∈ parts, size i < 65536 → ∃ e : ℕ, size i + 2^e = 65536) :
    ∃ i ∈ parts, 65504 ≤ size i ∧ ¬64 ∣ size i := by
  obtain ⟨i,hi,nd⟩ := exceptional_residue_16 parts size total
  refine ⟨i,hi,?_,nd⟩
  by_contra! small
  obtain ⟨e,he⟩ := spectrum i hi (by omega)
  have large : 6 ≤ e := by
    by_contra! low
    have h : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 ∨ e = 4 ∨ e = 5 := by omega
    rcases h with h | h | h | h | h | h <;> rw [h] at he <;> norm_num at he <;> omega
  let v := e-6
  have eq : e = 6+v := by dsimp [v]; omega
  have hpow : 2^e = 64*2^v := by rw [eq,pow_add]; rfl
  rw [hpow] at he
  omega

#print axioms two_pairings_meet
#print axioms disjoint_pair_cubes_impossible
#print axioms component_bound_from_normal_form_16
#print axioms exceptional_residue_16
#print axioms large_exception_from_spectrum_16

end Erdos835Links
