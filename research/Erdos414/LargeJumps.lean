module

public import LocalFrontier
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Prime.Infinite

public section

open Finset Function

namespace Erdos414.OrbitWidth

/-- A full residue class of terminal positions with a prescribed block of large divisor counts
just behind each of its positive representatives. -/
private theorem divisor_block (K L : ℕ) :
    ∃ D : ℕ, 0 < D ∧ ∃ c : ℕ, ∀ m : ℕ, L ≤ m → m ≡ c [MOD D] →
      ∀ i : ℕ, i < L → K < (m-i).divisors.card := by
  induction L with
  | zero => exact ⟨1, by decide, 0, fun _ _ _ i hi => by omega⟩
  | succ L ih =>
    obtain ⟨D, hd, c, hblock⟩ := ih
    obtain ⟨p, hdp, hp⟩ := Nat.exists_infinite_primes (D+1)
    have cop : D.Coprime (p ^ K) :=
      (hp.coprime_iff_not_dvd.mpr (fun hh => (Nat.le_of_dvd hd hh).not_gt (by omega))).symm.pow_right K
    let u := Nat.chineseRemainder cop c L
    refine ⟨D * p^K, Nat.mul_pos hd (Nat.pow_pos hp.pos), u.val, ?_⟩
    intro m hm hmod i hi
    by_cases h : i < L
    · exact hblock m (by omega) ((hmod.of_dvd (dvd_mul_right D _)).trans u.property.1) i h
    · have hEq : i = L := by omega
      subst i
      have residue : m ≡ L [MOD p ^ K] :=
        (hmod.of_dvd (dvd_mul_left _ D)).trans u.property.2
      have hdvd := (Nat.modEq_iff_dvd' (show L ≤ m by omega)).mp residue.symm
      have hcards := card_le_card (Nat.divisors_subset_of_dvd (show m-L ≠ 0 by omega) hdvd)
      simpa [Nat.divisors_prime_pow hp] using hcards

/-- On a whole arithmetic progression of cuts, every crossing orbit takes a jump longer than K.
The same cuts work simultaneously for all positive starting points below them. -/
theorem large_jump_progression (K : ℕ) :
    ∃ D : ℕ, 0 < D ∧ ∃ c : ℕ, ∀ m : ℕ, K ≤ m → m ≡ c [MOD D] →
      ∀ x ∈ sources m, K < x.divisors.card := by
  obtain ⟨D, hd, c, hb⟩ := divisor_block K K
  refine ⟨D, hd, c, ?_⟩
  intro m hm hmod x hx
  obtain ⟨hx, hcross⟩ := mem_filter.mp hx
  obtain ⟨hpos, hle⟩ := mem_Icc.mp hx
  change m < x + x.divisors.card at hcross
  by_cases close : m-x < K
  · have h := hb m hm hmod (m-x) close
    have he : m-(m-x) = x := by omega
    rwa [he] at h
  · omega

/-- For a fixed threshold K, the waiting time for a jump longer than K is bounded
uniformly over all starts and all starting times. Its source lies within the same additive bound. -/
theorem uniform_large_jump_wait (K : ℕ) :
    ∃ C : ℕ, ∀ a : ℕ, 0 < a → ∀ T : ℕ, ∃ i : ℕ, T ≤ i ∧ i ≤ T+C ∧
      step^[i] a ≤ step^[T] a+C ∧ K < (step^[i] a).divisors.card := by
  obtain ⟨D, hd, c, hprog⟩ := large_jump_progression K
  refine ⟨K+2*D, ?_⟩
  intro a ha T
  let start := step^[T] a
  let m := D*((start+K)/D+1) + c%D
  have lower := Nat.lt_mul_div_succ (start+K) hd
  have upper := Nat.mul_div_le (start+K) D
  have rem := Nat.mod_lt c hd
  have hmin : start+K ≤ m := by dsimp only [m]; omega
  have hmax : m ≤ start + (K+2*D) := by dsimp only [m]; rw [Nat.mul_add]; omega
  have hstart : 1 ≤ start := by
    have h : a+T ≤ start := iterate_lower ha T
    omega
  have hmod : m ≡ c [MOD D] := by simp [m, Nat.ModEq, Nat.add_mod]
  obtain ⟨index, hi⟩ := cut_map m
  obtain ⟨hsrc, hiter⟩ := hi start (mem_Icc.mpr ⟨hstart, by omega⟩)
  have h := hprog m (by omega) hmod _ hsrc
  have hxm := (mem_Icc.mp (mem_filter.mp hsrc).1).2
  refine ⟨index start+T, by omega, by omega, ?_, ?_⟩
  · simpa only [iterate_add_apply, start] using hxm.trans hmax
  · simpa only [iterate_add_apply, start] using h

/-- An orbit has arbitrarily large jumps arbitrarily late. -/
theorem arbitrarily_large_jumps {a : ℕ} (ha : 0 < a) (K T : ℕ) :
    ∃ i : ℕ, T ≤ i ∧ K < (step^[i] a).divisors.card := by
  obtain ⟨C, h⟩ := uniform_large_jump_wait K
  obtain ⟨i, hi, _, _, hx⟩ := h a ha T
  exact ⟨i, hi, hx⟩

/-- At most one new source per unit of forward displacement can enter the crossing set. -/
private theorem source_growth {m b : ℕ} (hmb : m ≤ b) :
    (sources b).card ≤ (sources m).card + (b-m) := by
  have sub : sources b ⊆ sources m ∪ Ioc m b := by
    intro x hx
    obtain ⟨h, hxstep⟩ := mem_filter.mp hx
    obtain ⟨hp, hxb⟩ := mem_Icc.mp h
    by_cases hm : x ≤ m
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨hp, hm⟩, hmb.trans_lt hxstep⟩)
    · exact mem_union_right _ (mem_Ioc.mpr ⟨Nat.lt_of_not_ge hm, hxb⟩)
  simpa using (card_le_card sub).trans (card_union_le _ _)

/-- The logarithmically small frontiers and periodic barriers can be imposed simultaneously.
For each fixed K the same additive constant works in all short windows. -/
theorem sparse_high_jump_cut (K : ℕ) :
    ∃ C : ℕ, ∀ N : ℕ, K ≤ N → ∃ b ∈ Ico N (N+radius N+C),
      (sources b).card ≤ localWidth N+C ∧ ∀ x ∈ sources b, K < x.divisors.card := by
  obtain ⟨D, hd, c, hprog⟩ := large_jump_progression K
  refine ⟨2*D, ?_⟩
  intro N hK
  obtain ⟨m, hm, hsmall⟩ := sparse_cut_near N
  let b := D*(m/D+1) + c%D
  have hmn := mem_Ico.mp hm
  have hb : m ≤ b := by
    have h := Nat.lt_mul_div_succ m hd
    dsimp only [b]
    omega
  have hbd : b ≤ m+2*D := by
    have h := Nat.mul_div_le m D
    have r := Nat.mod_lt c hd
    dsimp only [b]
    rw [Nat.mul_add]
    omega
  have heq : b ≡ c [MOD D] := by simp [b, Nat.ModEq, Nat.add_mod]
  refine ⟨b, mem_Ico.mpr ⟨hmn.1.trans hb, by omega⟩, ?_,
    hprog b (hK.trans (hmn.1.trans hb)) heq⟩
  exact (source_growth hb).trans (Nat.add_le_add hsmall (by omega))

/-- To prove the registered tail statement one may restrict to starts of divisor count exceeding
any prescribed fixed threshold. -/
theorem registered_iff_large_jumps (K : ℕ) :
    (∀ n : ℕ, 200 < n → Meets n 1) ↔
    (∀ n : ℕ, 200 < n → K < n.divisors.card → Meets n 1) := by
  constructor
  · exact fun h n hn _ => h n hn
  · intro h n hn
    obtain ⟨i, _, hlarge⟩ := arbitrarily_large_jumps (show 0 < n by omega) K 0
    have hn' := iterate_lower (show 0 < n by omega) i
    obtain ⟨j, k, hjk⟩ := h _ (by omega) hlarge
    exact ⟨j+i, k, by simpa only [iterate_add_apply] using hjk⟩

#print axioms registered_iff_large_jumps
#print axioms sparse_high_jump_cut
#print axioms uniform_large_jump_wait
#print axioms large_jump_progression
#print axioms arbitrarily_large_jumps

end Erdos414.OrbitWidth
