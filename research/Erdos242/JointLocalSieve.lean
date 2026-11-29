module
public import JointFactors
public import Mathlib.Data.Nat.Totient
public section

namespace Erdos242Egyptian

open Finset

/-- Offsets forbidden by primality, the registered sieve, and the prescribed
first, second and third denominators, respectively. -/
@[expose] def jointOffsets (q : ℕ) : Finset ℕ :=
  insert 0 ((if q%5=1 then ∅ else {1}) ∪ (if q%4=1 then ∅ else {4}) ∪
    (if q%9=1 then ∅ else {9}) ∪ (if q%14=1 then ∅ else {14}))

@[expose] def localWeight (q : ℕ) : ℕ :=
  1+(if q%5=1 then 0 else 1)+(if q%4=1 then 0 else 1)+
    (if q%9=1 then 0 else 1)+(if q%14=1 then 0 else 1)

private theorem offsets_iff {q d : ℕ} : d ∈ jointOffsets q ↔
    d=0 ∨ (d=1 ∧ q%5≠1) ∨ (d=4 ∧ q%4≠1) ∨
    (d=9 ∧ q%9≠1) ∨ (d=14 ∧ q%14≠1) := by
  unfold jointOffsets
  split_ifs <;> simp_all

theorem joint_offsets_card (q : ℕ) : (jointOffsets q).card = localWeight q := by
  unfold jointOffsets localWeight
  split_ifs <;> decide

/-- The sign is encoded by an ordinary natural residue in [0,q). -/
@[expose] def negativeResidue (q d : ℕ) : ℕ := if d=0 then 0 else q-d

@[expose] def jointClasses (q : ℕ) : Finset ℕ :=
  range q \ (jointOffsets q).image (negativeResidue q)

theorem remaining_slots_card {q : ℕ} (hq : 0<q) (S : Finset ℕ) (hb : ∀ d∈S, d<q) :
    ((range q) \ S.image (negativeResidue q)).card = q-S.card := by
  have hinj : Set.InjOn (negativeResidue q) S := by
    intro a ha b hh he
    have := hb a ha
    have := hb b hh
    unfold negativeResidue at he
    split_ifs at he <;> omega
  have hsub : S.image (negativeResidue q) ⊆ range q := by
    intro r hr
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hr
    have := hb d hd
    apply mem_range.mpr
    unfold negativeResidue
    split <;> omega
  rw [card_sdiff_of_subset hsub,card_range,card_image_of_injOn hinj]

theorem joint_classes_card {q : ℕ} (hq : 14<q) :
    (jointClasses q).card = q-localWeight q := by
  rw [jointClasses,remaining_slots_card (by omega),joint_offsets_card]
  intro d hd
  have := offsets_iff.mp hd
  omega

theorem divides_at_negative {p q d : ℕ} (hd : d<q)
    (he : p%q=negativeResidue q d) : q∣p+d := by
  by_cases hz : d=0
  · subst d
    simpa [negativeResidue] using Nat.dvd_of_mod_eq_zero (show p%q=0 by simpa [negativeResidue] using he)
  have hm : p ≡ q-d [MOD q] := by
    change p%q=(q-d)%q
    rw [Nat.mod_eq_of_lt (by omega : q-d<q)]
    simpa [negativeResidue,hz] using he
  have hs := hm.add_right d
  rw [Nat.sub_add_cancel hd.le] at hs
  exact Nat.dvd_of_mod_eq_zero (hs.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl q)))

/-- Local restrictions from the four cofactor profiles at an auxiliary prime
which does not divide the main denominator. -/
theorem joint_allowed_of_profiles {k q : ℕ}
    (h5 : PureFactors (630*k+1) 5) (h4 : PureFactors (252*k+1) 4)
    (h9 : PureFactors (126*k+1) 9) (h14 : PureFactors (84*k+1) 14)
    (pr : q.Prime) (hq : 14<q) (hn : ¬q∣1260*k+1) :
    (1260*k+1)%q ∈ jointClasses q := by
  have h15 : 15<q := by
    have hn : q≠15 := fun h => by subst q; exact (by decide : ¬Nat.Prime 15) pr
    omega
  apply mem_sdiff.mpr
  refine ⟨mem_range.mpr (Nat.mod_lt _ pr.pos), ?_⟩
  intro hm
  obtain ⟨d,dd,he⟩ := mem_image.mp hm
  have ht : d<q := by have := offsets_iff.mp dd; omega
  have hd := divides_at_negative ht he.symm
  have localTest {c w m : ℕ} (hw : PureFactors w m) (hc : 0<c) (small : c<q)
      (mult : q ∣ c*w) : q%m=1 := by
    rcases pr.dvd_mul.mp mult with h|h
    · exact (small.not_ge (Nat.le_of_dvd hc h)).elim
    · exact hw _ pr h
  rcases offsets_iff.mp dd with rfl|⟨rfl,hh⟩|⟨rfl,hh⟩|⟨rfl,hh⟩|⟨rfl,hh⟩
  · exact hn (by simpa using hd)
  · exact hh (localTest h5 (c:=2) (by decide) (by omega) (by convert hd using 1; ring))
  · exact hh (localTest h4 (c:=5) (by decide) (by omega) (by convert hd using 1; ring))
  · exact hh (localTest h9 (c:=10) (by decide) (by omega) (by convert hd using 1; ring))
  · exact hh (localTest h14 (c:=15) (by decide) h15 (by convert hd using 1; ring))

/-- Every registered prime failing the three prescribed denominators survives
all the local sieves away from that prime. -/
theorem joint_allowed_of_failure {k q : ℕ} (hk : 0<k) (hp : (1260*k+1).Prime)
    (hs : Sieve (1260*k+1)) (hf : FirstThreeFail k)
    (pr : q.Prime) (hq : 14<q) (hne : q≠1260*k+1) :
    (1260*k+1)%q ∈ jointClasses q := by
  obtain ⟨h5,h4,h9,h14⟩ := (joint_prime_factor_iff hk hp).mp ⟨hs,hf⟩
  exact joint_allowed_of_profiles h5 h4 h9 h14 pr hq
    (fun h => hne ((Nat.prime_dvd_prime_iff_eq pr hp).mp h))

theorem zero_outside_joint (q : ℕ) : 0∉jointClasses q := by
  intro h
  have h0 : 0∈jointOffsets q := offsets_iff.mpr (Or.inl rfl)
  exact (mem_sdiff.mp h).2 (mem_image.mpr ⟨0,h0,by simp [negativeResidue]⟩)

/-- The identity residue survives regardless of the local weight. -/
theorem identity_survives_joint {q : ℕ} (pr : q.Prime) (hq : 14<q) : 1∈jointClasses q := by
  have hne : q≠15 := fun h => by subst q; exact (by decide : ¬Nat.Prime 15) pr
  apply mem_sdiff.mpr
  refine ⟨mem_range.mpr (by omega), ?_⟩
  intro h
  obtain ⟨d,hd,he⟩ := mem_image.mp h
  have := offsets_iff.mp hd
  unfold negativeResidue at he
  split_ifs at he; omega

/-- Exact local sieve dimension numerator and denominator over the reduced
residues of the common conductor 1260. -/
theorem joint_dimension :
    ((range 1260).filter (Nat.Coprime 1260)).card = 288 ∧
    (∑ r ∈ (range 1260).filter (Nat.Coprime 1260), localWeight r) = 1128 := by
  decide +kernel

#print axioms joint_offsets_card
#print axioms remaining_slots_card
#print axioms joint_classes_card
#print axioms joint_allowed_of_failure
#print axioms identity_survives_joint
#print axioms joint_dimension

end Erdos242Egyptian
