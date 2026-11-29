module
public import JointCounts
public section

namespace Erdos242Egyptian

open Finset

@[expose] def pairedOffsets (q : ℕ) : Finset ℕ :=
  (if q%4=1 then ∅ else {4}) ∪ (if q%9=1 then ∅ else {9})

@[expose] def pairedWeight (q : ℕ) : ℕ :=
  (if q%4=1 then 0 else 1) + (if q%9=1 then 0 else 1)

@[expose] def pairedClasses (q : ℕ) : Finset ℕ :=
  range q \ (pairedOffsets q).image (negativeResidue q)

private theorem paired_offsets_iff {q d : ℕ} : d∈pairedOffsets q ↔
    (d=4 ∧ q%4≠1) ∨ (d=9 ∧ q%9≠1) := by
  unfold pairedOffsets
  split_ifs <;> simp_all

theorem paired_classes_card {q : ℕ} (hq : 9<q) :
    (pairedClasses q).card=q-pairedWeight q := by
  have hc : (pairedOffsets q).card = pairedWeight q := by
    unfold pairedOffsets pairedWeight
    split_ifs <;> decide
  rw [pairedClasses,remaining_slots_card (by omega),hc]
  intro d hd
  have := paired_offsets_iff.mp hd
  omega

theorem zero_in_paired {q : ℕ} (hq : 9<q) : 0∈pairedClasses q := by
  apply mem_sdiff.mpr
  refine ⟨mem_range.mpr (by omega),?_⟩
  intro h
  obtain ⟨d,hd,he⟩ := mem_image.mp h
  have := paired_offsets_iff.mp hd
  unfold negativeResidue at he
  split_ifs at he <;> omega

theorem paired_allowed {k q : ℕ} (h : PairedProfile k) (pr : q.Prime) (hq : 10<q) :
    (1260*k+1)%q ∈ pairedClasses q := by
  apply mem_sdiff.mpr
  refine ⟨mem_range.mpr (Nat.mod_lt _ pr.pos),?_⟩
  intro hh
  obtain ⟨d,hd,he⟩ := mem_image.mp hh
  rcases paired_offsets_iff.mp hd with ⟨rfl,hfour⟩|⟨rfl,hnine⟩
  · have hc := divides_at_negative (by omega : 4<q) he.symm
    have hd5 : q∣5*(252*k+1) := by convert hc using 1; ring
    rcases pr.dvd_mul.mp hd5 with hf|hw
    · have := Nat.le_of_dvd (by decide : 0<5) hf
      omega
    · exact hfour (h.1 q pr hw)
  · have hc := divides_at_negative (by omega : 9<q) he.symm
    have hd10 : q∣10*(126*k+1) := by convert hc using 1; ring
    rcases pr.dvd_mul.mp hd10 with hf|hw
    · have := Nat.le_of_dvd (by decide : 0<10) hf
      omega
    · exact hnine (h.2 q pr hw)

theorem paired_dimension : ((range 36).filter (Nat.Coprime 36)).card=12 ∧
    (∑ r ∈ (range 36).filter (Nat.Coprime 36), pairedWeight r)=16 := by
  decide +kernel

noncomputable def pairedCandidates (N : ℕ) : Finset ℕ := by
  classical
  exact (range N).filter fun k => PairedProfile k

/-- Bound for all integer parameters satisfying the first two factor profiles,
whether or not 1260k+1 is prime or satisfies the registered sieve. -/
theorem paired_exception_count (N : ℕ) (Q : Finset ℕ)
    (hQ : ∀ q∈Q, q.Prime ∧ 14<q) :
    (pairedCandidates N).card ≤
    (N/(∏ q ∈ Q, q)+1) * ∏ q ∈ Q, (q-pairedWeight q) := by
  classical
  have hcop (q) (hq : q∈Q) : Nat.Coprime 1260 q :=
    coprime_1260_of_prime_gt (hQ q hq).1 (hQ q hq).2
  have ha := finite_local_count (A:=pairedCandidates N) pairedClasses
    (filter_subset ..) (fun q hq => (hQ q hq).1) hcop (by
      intro k hk q hq
      obtain ⟨pr,hg⟩ := hQ q hq
      exact paired_allowed (mem_filter.mp hk).2 pr (by omega))
  simpa only [prod_congr rfl (fun q hq => paired_classes_card (lt_trans (by decide : 9<14) (hQ q hq).2))] using ha

#print axioms paired_classes_card
#print axioms paired_allowed
#print axioms paired_dimension
#print axioms paired_exception_count

end Erdos242Egyptian
