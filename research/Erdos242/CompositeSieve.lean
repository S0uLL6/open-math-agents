module
public import CompositeProfiles
public import PairedSieve
public section

namespace Erdos242Egyptian

open Finset

@[expose] def PairFail (k : ℕ) : Prop :=
  (¬∃ y z, Represents (1260*k+1) (252*k+1) y z) ∧
  (¬∃ y z, Represents (1260*k+1) (252*k+2) y z)

@[expose] def pairCompositeClasses (q : ℕ) : Finset ℕ :=
  if q%36=1 then pairedClasses q else (pairedClasses q).erase 0

@[expose] def jointCompositeClasses (q : ℕ) : Finset ℕ :=
  if q%252=1 then insert 0 (jointClasses q) else jointClasses q

@[expose] def pairCompositeWeight (q : ℕ) : ℕ :=
  pairedWeight q + if q%36=1 then 0 else 1

@[expose] def jointCompositeWeight (q : ℕ) : ℕ :=
  if q%252=1 then localWeight q - 1 else localWeight q

theorem composite_class_cards {q : ℕ} (hq : 14<q) :
    (pairCompositeClasses q).card=q-pairCompositeWeight q ∧
    (jointCompositeClasses q).card=q-jointCompositeWeight q := by
  have hbase : 1≤localWeight q ∧ localWeight q≤5 := by unfold localWeight; split_ifs <;> decide
  constructor
  · unfold pairCompositeClasses pairCompositeWeight
    split_ifs
    · simpa using paired_classes_card (q:=q) (by omega)
    · rw [card_erase_of_mem (zero_in_paired (by omega)),paired_classes_card (by omega)]
      omega
  · unfold jointCompositeClasses jointCompositeWeight
    split_ifs
    · rw [card_insert_of_notMem (zero_outside_joint _),joint_classes_card hq]
      omega
    · exact joint_classes_card hq

theorem pair_composite_allowed {k q : ℕ} (hk : 0<k) (hf : PairFail k)
    (pr : q.Prime) (hq : 14<q) : (1260*k+1)%q ∈ pairCompositeClasses q := by
  obtain ⟨hn,hw⟩ := (composite_pair_iff hk).mp hf
  have hy := paired_allowed hw pr (by omega)
  unfold pairCompositeClasses
  split_ifs with h
  · exact hy
  · exact mem_erase.mpr ⟨fun hh => h (hn q pr (Nat.dvd_of_mod_eq_zero hh)),hy⟩

theorem joint_composite_allowed {k q : ℕ} (hk : 0<k) (hs : Sieve (1260*k+1))
    (hf : FirstThreeFail k) (pr : q.Prime) (hq : 14<q) :
    (1260*k+1)%q ∈ jointCompositeClasses q := by
  obtain ⟨hn,⟨h4,h9⟩,h14⟩ := (composite_three_iff hk).mp hf
  have hm : (1260*k+1)%420=1 := by omega
  have h5 := (registered_half_sieve (Or.inl hm)).mp hs
  rw [show (1260*k+1+1)/2 = 630*k+1 by omega,←pure_factors_iff_all_divisors (by omega) (by decide)] at h5
  unfold jointCompositeClasses
  by_cases hd : q∣1260*k+1
  · simp [hn q pr hd,Nat.mod_eq_zero_of_dvd hd]
  · have hy := joint_allowed_of_profiles h5 h4 h9 h14 pr hq hd
    split_ifs
    · exact mem_insert_of_mem hy
    · exact hy

/-- Mean weights are 9/4 for the first two failures and 281/72 for the first
three failures with the original sieve. Both refer to all integer parameters. -/
theorem composite_dimensions :
    (∑ r ∈ (range 36).filter (Nat.Coprime 36), pairCompositeWeight r) = 27 ∧
    (∑ r ∈ (range 1260).filter (Nat.Coprime 1260), jointCompositeWeight r) = 1124 := by
  decide +kernel

noncomputable def failedPairBelow (N : ℕ) : Finset ℕ := by
  classical
  exact (range N).filter fun k => 0<k ∧ PairFail k

noncomputable def failedJointBelow (N : ℕ) : Finset ℕ := by
  classical
  exact (range N).filter fun k => 0<k ∧ Sieve (1260*k+1) ∧ FirstThreeFail k

theorem composite_finite_bounds (N : ℕ) (Q : Finset ℕ)
    (hQ : ∀ q∈Q, q.Prime ∧ 14<q) :
    (failedPairBelow N).card ≤ (N/(∏ q ∈ Q, q)+1) * ∏ q ∈ Q, (q-pairCompositeWeight q) ∧
    (failedJointBelow N).card ≤ (N/(∏ q ∈ Q, q)+1) * ∏ q ∈ Q, (q-jointCompositeWeight q) := by
  classical
  have cop (q) (hq : q∈Q) : Nat.Coprime 1260 q := coprime_1260_of_prime_gt (hQ q hq).1 (hQ q hq).2
  constructor
  · have ha := finite_local_count (A:=failedPairBelow N) pairCompositeClasses
      (filter_subset ..) (fun q hq => (hQ q hq).1) cop (by
        intro k hk q hq
        obtain ⟨hk,hf⟩ := (mem_filter.mp hk).2
        exact pair_composite_allowed hk hf (hQ q hq).1 (hQ q hq).2)
    simpa only [prod_congr rfl (fun q hq => (composite_class_cards (hQ q hq).2).1)] using ha
  · have ha := finite_local_count (A:=failedJointBelow N) jointCompositeClasses
      (filter_subset ..) (fun q hq => (hQ q hq).1) cop (by
        intro k hk q hq
        obtain ⟨hk,hs,hf⟩ := (mem_filter.mp hk).2
        exact joint_composite_allowed hk hs hf (hQ q hq).1 (hQ q hq).2)
    simpa only [prod_congr rfl (fun q hq => (composite_class_cards (hQ q hq).2).2)] using ha

#print axioms composite_class_cards
#print axioms pair_composite_allowed
#print axioms joint_composite_allowed
#print axioms composite_dimensions
#print axioms composite_finite_bounds

end Erdos242Egyptian
