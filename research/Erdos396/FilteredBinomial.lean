module

public import DenseWindows
public import CommonBinomial

@[expose] public section

namespace Erdos396.LocalCarries

open Finset

/-- At aligned simple windows the ordinary binomial is squarefree. Every
one of its prime divisors in the pretested range divides the endpoint
central binomial. -/
theorem filtered_choose {L T C X : ℕ} (align : binomialAlignment L∣X) (hX : L<X)
    (sites : SimplePowerWindow L T C X) : Squarefree ((X-1).choose L) ∧
    ∀ p : ℕ, p.Prime → p^C≤X → p∣(X-1).choose L → p∣X.centralBinom := by
  rw [←blockFactor_product align hX]
  constructor
  · apply Finset.squarefree_prod_of_pairwise_isCoprime
    · intro i hi j hj ne
      exact Nat.coprime_iff_isRelPrime.mp (blockFactor_coprime align hX
        (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) ne)
    · intro i hi
      have si : i+1≤L := Finset.mem_range.mp hi
      obtain ⟨shape,pos,rough,_⟩ := blockFactor_data align hX (Nat.succ_pos i) si
      apply (Nat.squarefree_iff_factorization_le_one pos.ne').mpr
      intro p
      by_cases hp : p.Prime
      · by_cases hit : p∣blockFactor X (i+1)
        · have lp := rough p hp hit
          have mpos : 0<X-(i+1) := by omega
          have incl : blockFactor X (i+1)∣X-(i+1) := by rw [shape]; exact dvd_mul_left _ _
          have le := ((Nat.factorization_le_iff_dvd pos.ne' mpos.ne').mpr incl) p
          exact le.trans ((sites (i+1) (by omega) si).2.2 p hp (by omega))
        · simp [Nat.factorization_eq_zero_of_not_dvd hit]
      · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  · intro p hp cutoff hit
    obtain ⟨i,hi,vis⟩ := (hp.prime.dvd_finsetProd_iff _).mp hit
    have si : i+1≤L := Finset.mem_range.mp hi
    obtain ⟨shape,_,rough,_⟩ := blockFactor_data align hX (Nat.succ_pos i) si
    have big := rough p hp vis
    have seen : p∣X-(i+1) := by rw [shape]; exact vis.trans (dvd_mul_left _ _)
    have mpos : 0<X-(i+1) := by omega
    have enough := (sites (i+1) (by omega) si).2.1 p hp cutoff
    have base := (hp.dvd_iff_one_le_factorization mpos.ne').mp seen
    have same := centralBinom_shift_valuation hp seen (i+1) (by omega)
    rw [Nat.sub_add_cancel (by omega : i+1≤X)] at same
    exact (hp.dvd_iff_one_le_factorization (Nat.centralBinom_ne_zero _)).mpr
      (same ▸ base.trans enough)

/-- For each length there is a fixed progression with positive dyadic
density on which the registered pointwise tests become a single inclusion
of the remaining prime factors of binom(X-1,L). -/
theorem dense_single_choose (L Q : ℕ) (hQ : 0<Q) :
    let C:=2*(2*digitDepth L 1+1)+1
    ∃ M N₀ : ℕ, 0<M ∧ Q∣M ∧ ∀ N≥N₀, ∃ W : Finset ℕ,
      W⊆Ico N (N+N) ∧ N<4*W.card ∧ ∀ t∈W,
      Squarefree ((M*t-1).choose L) ∧
      (∀ p : ℕ, p.Prime → p^C≤M*t → p∣(M*t-1).choose L → p∣(M*t).centralBinom) ∧
      ((∀ s : ℕ, 0<s → s≤L → M*t-s∣(M*t-s).centralBinom) ↔
        ∀ p : ℕ, p.Prime → M*t<p^C → p∣(M*t-1).choose L → p∣(M*t).centralBinom) := by
  let C := 2*(2*digitDepth L 1+1)+1
  have alignPos : 0<binomialAlignment L := pow_pos (Nat.factorial_pos _) _
  obtain ⟨M,N₀,mp,modM,lm,all⟩ := dense_simple_power_windows L 0 (Q*binomialAlignment L)
    (Nat.mul_pos hQ alignPos)
  refine ⟨M,max N₀ 1,mp,(dvd_mul_right Q _).trans modM,?_⟩
  intro N large
  obtain ⟨W,rangeW,sizeW,sites⟩ := all N ((le_max_left ..).trans large)
  refine ⟨W,rangeW,sizeW,?_⟩
  intro t ht
  have align := ((dvd_mul_left (binomialAlignment L) Q).trans modM).trans (dvd_mul_right M t)
  have tpos := ((le_max_right N₀ 1).trans large).trans (Finset.mem_Ico.mp (rangeW ht)).1
  have lx := lm.trans_le (Nat.le_mul_of_pos_right M tpos)
  obtain ⟨sf,local'⟩ := filtered_choose align lx (sites t ht)
  refine ⟨sf,local',?_⟩
  rw [aligned_window_iff_single_choose align lx]
  constructor
  · exact fun h p _ _ visit => visit.trans h
  · intro high
    have pos := Nat.choose_pos (show L≤M*t-1 by omega)
    apply (Nat.factorization_le_iff_dvd pos.ne' (Nat.centralBinom_ne_zero _)).mp
    intro p
    by_cases hp : p.Prime
    · by_cases hit : p∣(M*t-1).choose L
      · by_cases low : p^C≤M*t
        · exact ((Nat.squarefree_iff_factorization_le_one pos.ne').mp sf p).trans
            ((hp.dvd_iff_one_le_factorization (Nat.centralBinom_ne_zero _)).mp (local' p hp low hit))
        · exact ((Nat.squarefree_iff_factorization_le_one pos.ne').mp sf p).trans
            ((hp.dvd_iff_one_le_factorization (Nat.centralBinom_ne_zero _)).mp (high p hp (Nat.lt_of_not_ge low) hit))
      · simp [Nat.factorization_eq_zero_of_not_dvd hit]
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

end Erdos396.LocalCarries
