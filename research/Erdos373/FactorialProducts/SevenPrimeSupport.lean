module

public import FactorialWeight

public section

namespace Erdos373SevenSupport

open Finset Erdos373PrimePowerNeighbors Erdos373FactorialWeight

/-- Seven-prime supports with a weighted exception that uses all seven primes. -/
@[expose] def fullSeven : Finset (Finset ℕ) :=
  {{5,7,11,13,17,19,23}, {5,7,11,13,17,19,29}, {5,7,11,13,17,23,29},
   {5,7,11,13,19,23,29}, {5,7,11,13,17,19,31}, {5,7,11,13,17,23,31},
   {5,7,11,13,17,29,31}}

@[expose] def sevenCandidate (S : Finset ℕ) : Prop :=
  (∃ T ∈ exceptionalSupports, T ⊆ S) ∨ S∈fullSeven

instance (S : Finset ℕ) : Decidable (sevenCandidate S) := by
  unfold sevenCandidate
  infer_instance

private def indices : Finset ℕ := {21,22,23,24,25,26,27,28,29,30,35}

private def firstNine : Finset ℕ := {5,7,11,13,17,19,23,29,31}

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem outside_indices : ∀ a : Fin 180, 2≤a.val → a.val ∉ indices →
    certificate 7 100 99 a := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
private theorem inside_indices : ∀ a∈indices, ∀ k : Fin 2,
    ∀ T ∈ firstNine.powersetCard (6+k.val),
      100*(∏ p ∈ T,shortWeight a p)^2 ≤ 99*a.factorial ∨ sevenCandidate T := by
  decide

private theorem first_nine_primes : ∀ p : Fin 36, p.val.Prime → 5≤p.val →
    p.val∈firstNine := by decide

theorem noncandidate_seven_prime_weight (a : ℕ) (ha : 2≤a) (S : Finset ℕ)
    (hs : ∀ p ∈ S, p.Prime ∧ 5≤p) (hcard : S.card≤7) (hno : ¬sevenCandidate S) :
    100*(supportPart S a.factorial)^2 ≤ 99*a.factorial := by
  by_cases hlarge : 180≤a
  · have h := large_seven_support a hlarge S hs hcard
    omega
  by_cases hidx : a∈indices
  · have h35 : a≤35 := by simp [indices] at hidx; omega
    let T := S ∩ firstNine
    have hT : T⊆S := Finset.inter_subset_left
    have hsplit : supportPart T a.factorial = supportPart S a.factorial := by
      apply Finset.prod_subset hT
      intro p hp hnot
      have hpgt : a<p := by
        by_contra! hle
        exact hnot (Finset.mem_inter.mpr ⟨hp,first_nine_primes
          ⟨p,by omega⟩ (hs p hp).1 (hs p hp).2⟩)
      rw [padicValNat.eq_zero_of_not_dvd (fun hd => hpgt.not_ge ((hs p hp).1.dvd_factorial.mp hd)),pow_zero]
    have cap := (Finset.card_le_card hT).trans hcard
    by_cases tiny : T.card≤5
    · have ht := five_prime_weight a ha T (fun p hp => hs p (hT hp)) tiny
      rw [hsplit] at ht
      omega
    have hcardT : T.card=6+(T.card-6) := by omega
    have ht := inside_indices a hidx ⟨T.card-6,by omega⟩ T
      (Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right,hcardT⟩)
    rcases ht with weight | candidate
    · rw [←small_part_eq (by omega : a<180) T (fun p hp => hs p (hT hp)),hsplit] at weight
      exact weight
    · exfalso
      apply hno
      rcases candidate with ⟨U,hU,sub⟩ | full
      · exact Or.inl ⟨U,hU,sub.trans hT⟩
      · have full_card : ∀ U∈fullSeven, (U:Finset ℕ).card=7 := by decide
        have same := Finset.eq_of_subset_of_card_le hT ((full_card T full) ▸ hcard)
        exact Or.inr (same ▸ full)
  · exact from_certificate (by omega) (outside_indices ⟨a,by omega⟩ ha hidx) S hs hcard

/-- For a large consecutive factorial product, a side coprime to 6 with
exactly seven distinct prime divisors lies in the certified support families. -/
theorem exceptional_support_of_seven {x y : ℕ} (hx : 99 < x) (hc : x.Coprime 6) (hy : y ≤ x+1)
    (l : List ℕ) (hlo : ∀ a ∈ l, 2 ≤ a) (hm : x*y = (l.map Nat.factorial).prod)
    (hcard : x.primeFactors.card = 7) : sevenCandidate x.primeFactors := by
  by_contra hn
  let S := x.primeFactors
  have hs (p : ℕ) (hp : p ∈ S) : p.Prime ∧ 5 ≤ p := by
    have hpr := Nat.prime_of_mem_primeFactors hp
    refine ⟨hpr,?_⟩
    have hnot := hpr.coprime_iff_not_dvd.mp (hc.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hp))
    by_contra! hlow
    interval_cases p <;> first | exact absurd hpr (by decide) | exact hnot (by decide)
  have hsingle (a : ℕ) (ha : 2 ≤ a) :
      100*(supportPart S a.factorial)^2 ≤ 99*a.factorial :=
    noncandidate_seven_prime_weight a ha S hs hcard.le hn
  exact side_weight_contradiction hx hy l hlo hm hsingle

theorem contains_first_three {S : Finset ℕ} (h : sevenCandidate S) : {5,7,11}⊆S := by
  rcases h with ⟨T,hT,sub⟩ | full
  · exact ((by decide : ∀ U∈exceptionalSupports, ({5,7,11}:Finset ℕ)⊆U) T hT).trans sub
  · exact (by decide : ∀ U∈fullSeven, ({5,7,11}:Finset ℕ)⊆U) S full

theorem obligatory_divisor_of_seven {x y : ℕ} (hx : 99<x) (hc : x.Coprime 6)
    (hy : y≤x+1) (l : List ℕ) (ha : ∀ a∈l, 2≤a)
    (hm : x*y=(l.map Nat.factorial).prod) (hn : x.primeFactors.card=7) : 385∣x := by
  have h := contains_first_three (exceptional_support_of_seven hx hc hy l ha hm hn)
  have h5 := Nat.dvd_of_mem_primeFactors (h (by decide : 5∈({5,7,11}:Finset ℕ)))
  have h7 := Nat.dvd_of_mem_primeFactors (h (by decide : 7∈({5,7,11}:Finset ℕ)))
  have h11 := Nat.dvd_of_mem_primeFactors (h (by decide : 11∈({5,7,11}:Finset ℕ)))
  have h35 := (by decide : (5:ℕ).Coprime 7).mul_dvd_of_dvd_of_dvd h5 h7
  exact (by decide : (35:ℕ).Coprime 11).mul_dvd_of_dvd_of_dvd h35 h11

end Erdos373SevenSupport
