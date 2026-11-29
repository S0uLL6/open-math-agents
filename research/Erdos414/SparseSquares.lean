module

public import SquareBarrier
public import CubicDivisorBound

@[expose] public section

open Finset Function

namespace Erdos414.OrbitWidth

private theorem linear_le_two_pow (e : ℕ) : e+1 ≤ 2^e := by
  induction e with
  | zero => simp
  | succ e ih => rw [pow_succ]; omega

private theorem local_subpower {b p : ℕ} (hb : 0<b) (hp : p.Prime) (e : ℕ) :
    (e+1)^b ≤ (if p<2^b then b^b else 1)*p^e := by
  split
  · calc
      (e+1)^b ≤ (b*(e/b+1))^b := Nat.pow_le_pow_left (Nat.lt_mul_div_succ e hb) _
      _ ≤ (b*2^(e/b))^b :=
        Nat.pow_le_pow_left (Nat.mul_le_mul_left b (linear_le_two_pow _)) _
      _ = b^b*2^(e/b*b) := by rw [mul_pow, pow_mul]
      _ ≤ b^b*2^e := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self ..))
      _ ≤ b^b*p^e := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp.two_le _)
  · rename_i large
    simp only [one_mul]
    calc
      (e+1)^b ≤ (2^e)^b := Nat.pow_le_pow_left (linear_le_two_pow _) _
      _ = (2^b)^e := by rw [← pow_mul, Nat.mul_comm, pow_mul]
      _ ≤ p^e := Nat.pow_le_pow_left (by omega) _

/-- An explicit elementary subpower estimate, valid for each positive integral exponent. -/
theorem divisor_subpower (n b : ℕ) (hb : 0<b) :
    n.divisors.card^b ≤ (b^b)^(2^b)*n := by
  classical
  rcases eq_or_ne n 0 with rfl | hn
  · simp [hb.ne']
  rw [Nat.card_divisors hn, ← prod_pow]
  have size : (n.primeFactors.filter fun p => p<2^b).card ≤ 2^b := by
    have sub : (n.primeFactors.filter fun p => p<2^b) ⊆ range (2^b) :=
      fun _ hm => mem_range.mpr (mem_filter.mp hm).2
    simpa using card_le_card sub
  calc
    _ ≤ ∏ p ∈ n.primeFactors, (if p<2^b then b^b else 1)*p^(n.factorization p) :=
      prod_le_prod' (fun p hp => local_subpower hb (Nat.prime_of_mem_primeFactors hp) _)
    _ = (b^b)^(n.primeFactors.filter fun p => p<2^b).card * n := by
      rw [prod_mul_distrib, ← Finset.prod_filter, prod_const,
        ← Nat.prod_primeFactors_pow_factorization hn]
    _ ≤ _ := Nat.mul_le_mul_right n (Nat.pow_le_pow_right (Nat.pow_pos hb) size)

def sparseRoot (b j : ℕ) := (2^j)^b
def sparseRadius (b j : ℕ) := b^(2^b)*4^j

private theorem root_square (b j : ℕ) : sparseRoot b j*sparseRoot b j=(4^j)^b := by
  rw [sparseRoot,←mul_pow,←mul_pow, show (2:ℕ)*2=4 by decide]

/-- The band at square (2^j)^(2b) needs at most b^(2^b)·4^j distance-two checks. -/
theorem sparse_square_barrier {b j Y : ℕ} (hb : 0<b)
    (hY : (4^j)^b+sparseRadius b j ≤ Y)
    (pairs : ∀ r : ℕ, (4^j)^b≤r → r+2≤(4^j)^b+sparseRadius b j → pairBy Y r (r+2))
    {a : ℕ} (ha : 0<a) (inside : a≤(4^j)^b) : reachesOneBy Y a := by
  have root : 0<sparseRoot b j := Nat.pow_pos (Nat.pow_pos (by decide))
  apply same_parity_short_barrier (k:=sparseRoot b j) root (by rwa [root_square]) ?_
    (by simpa only [root_square] using pairs) ha (by rwa [root_square])
  intro x hx
  rw [root_square] at hx
  have h := (divisor_subpower x b hb).trans (Nat.mul_le_mul_left ((b^b)^(2^b)) hx)
  have radius : (b^b)^(2^b)*(4^j)^b = (sparseRadius b j)^b := by
    simp only [sparseRadius, mul_pow, ←pow_mul]
    rw [Nat.mul_comm b (2^b)]
  rw [radius] at h
  exact (Nat.pow_le_pow_iff_left hb.ne').mp h

/-- A prescribed set of starting points for distance-two tests, independent of the orbits. -/
def sparsePairs (b j : ℕ) := Ico ((4^j)^b) ((4^j)^b+sparseRadius b j)

def sparseThrough (b J : ℕ) := (range (J+1)).biUnion (sparsePairs b)

theorem sparse_through_card (b J : ℕ) :
    (sparseThrough b J).card ≤ 2*b^(2^b)*4^J := by
  have count (j : ℕ) : (sparsePairs b j).card=sparseRadius b j := by simp [sparsePairs]
  induction J with
  | zero => simp [sparseThrough, count, sparseRadius]; omega
  | succ J ih =>
    have expand : sparseThrough b (J+1)=sparsePairs b (J+1) ∪ sparseThrough b J := by
      simp only [sparseThrough, range_add_one (n:=J+1), biUnion_insert]
    rw [expand]
    apply (card_union_le _ _).trans
    rw [count]
    unfold sparseRadius
    rw [pow_succ]
    have bound := Nat.add_le_add_left ih (b^(2^b)*(4^J*4))
    exact bound.trans (by ring_nf; omega)

private theorem pair_mono {Y Z a b : ℕ} (le : Y≤Z) (proof : pairBy Y a b) : pairBy Z a b := by
  obtain ⟨i, hi, j, hj, eq, hv⟩ := proof
  exact ⟨i,mem_range.mpr (by have := mem_range.mp hi; omega),
    j,mem_range.mpr (by have := mem_range.mp hj; omega),eq,hv.trans le⟩

private theorem finite_pair_bound (S : Finset ℕ) (h : ∀ r∈S, Meets r (r+2)) :
    ∃ Y : ℕ, ∀ r∈S, pairBy Y r (r+2) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a S ha ih =>
    obtain ⟨Y, hY⟩ := ih (fun r hr => h r (mem_insert_of_mem hr))
    obtain ⟨i,j,he⟩ := h a (mem_insert_self ..)
    let Z := max (max i j) (max Y (step^[i] a))
    refine ⟨Z, ?_⟩
    intro r hr
    rcases mem_insert.mp hr with rfl | hs
    · exact ⟨i,mem_range.mpr (by dsimp [Z]; omega),j,mem_range.mpr (by dsimp [Z]; omega),
        he, by dsimp [Z]; omega⟩
    · exact pair_mono (by dsimp [Z]; omega) (hY _ hs)

theorem meets_of_sparse_band {b j a : ℕ} (hb : 0<b) (ha : 0<a) (inside : a≤(4^j)^b)
    (tests : ∀ r∈sparsePairs b j, Meets r (r+2)) : Meets a 1 := by
  obtain ⟨Y, hY⟩ := finite_pair_bound (sparsePairs b j) tests
  let W := (4^j)^b+sparseRadius b j
  obtain ⟨i,_,l,_,eq,_⟩ := sparse_square_barrier (b:=b) (j:=j) hb
    (Y:=max Y W) (le_max_right ..) (fun r low high =>
      pair_mono (le_max_left ..) (hY r (mem_Ico.mpr ⟨low,by omega⟩))) ha inside
  exact ⟨i,l,eq⟩

private theorem le_four_pow (n : ℕ) : n≤4^n :=
  (Nat.le_succ n).trans ((linear_le_two_pow n).trans (Nat.pow_le_pow_left (by decide : 2≤4) n))

/-- For each fixed b>0 the full registered tail is equivalent to testing only distance-two
pairs on explicit geometric square bands. Up to the J-th band the number of tests is at
most 2 b^(2^b) 4^J, whereas the covered range ends at (4^J)^b. -/
theorem registered_iff_sparse_square_pairs (b : ℕ) (hb : 0<b) :
    (∀ n : ℕ, 200<n → Meets n 1) ↔
      (∀ j : ℕ, ∀ r∈sparsePairs b j, Meets r (r+2)) := by
  constructor
  · intro all j r hr
    have positive : 0<r := (Nat.pow_pos (Nat.pow_pos (by decide))).trans_le (mem_Ico.mp hr).1
    have main (x : ℕ) (hx : 0<x) : orbitClass x=orbitClass 1 := by
      have high := iterate_lower hx 201
      obtain ⟨i,j,he⟩ := all (step^[201] x) (by omega)
      exact orbitClass_eq_iff.mpr ⟨i+201,j,(iterate_add_apply step i 201 x).trans he⟩
    exact orbitClass_eq_iff.mp ((main r positive).trans (main (r+2) (by omega)).symm)
  · intro tests n hn
    exact meets_of_sparse_band hb (by omega : 0<n)
      ((le_four_pow n).trans (Nat.le_self_pow hb.ne' _)) (tests n)

def diagonalBase (b : ℕ) := 4^(4^b)
def diagonalPairs (j : ℕ) := sparsePairs (j+1) (4^(j+1))
def diagonalThrough (J : ℕ) := (range (J+1)).biUnion diagonalPairs

private theorem constant_le_base (b : ℕ) : b^(2^b)≤diagonalBase b := by
  have base : b≤2^b := (Nat.le_succ b).trans (linear_le_two_pow b)
  calc
    b^(2^b) ≤ (2^b)^(2^b) := Nat.pow_le_pow_left base _
    _ = 2^(b*2^b) := (pow_mul ..).symm
    _ ≤ 2^(2^b*2^b) := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ base)
    _ = 2^(4^b) := by rw [← mul_pow, show (2:ℕ)*2=4 by decide]
    _ ≤ diagonalBase b := Nat.pow_le_pow_left (by decide : 2≤4) _

/-- At every stage b≥3t the total number of selected pairs, raised to the t-th power,
is at most the start of that stage's band. This is one fixed family for every t. -/
theorem diagonal_card_power (J t : ℕ) (late : 3*t ≤ J+1) :
    (diagonalThrough J).card^t ≤ (diagonalBase (J+1))^(J+1) := by
  let B := diagonalBase (J+1)
  have basePos : 0<B := by exact Nat.pow_pos (by decide)
  have bound (j : ℕ) (hj : j∈range (J+1)) : (diagonalPairs j).card≤B^2 := by
    have le := mem_range.mp hj
    have monotone : diagonalBase (j+1) ≤ B :=
      Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) (by omega))
    have size : (diagonalPairs j).card=(j+1)^(2^(j+1))*diagonalBase (j+1) := by
      simp [diagonalPairs,sparsePairs,sparseRadius,diagonalBase]
    rw [size,pow_two]
    exact Nat.mul_le_mul ((constant_le_base _).trans monotone) monotone
  have steps : J+1 ≤ B := (le_four_pow (J+1)).trans (le_four_pow (4^(J+1)))
  have count : (diagonalThrough J).card≤B^3 := by
    calc
      _ ≤ ∑ j∈range (J+1), (diagonalPairs j).card := card_biUnion_le
      _ ≤ ∑ _j∈range (J+1), B^2 := sum_le_sum bound
      _ = (J+1)*B^2 := by simp
      _ ≤ B*B^2 := Nat.mul_le_mul_right _ steps
      _ = B^3 := by ring
  calc
    _ ≤ (B^3)^t := Nat.pow_le_pow_left count t
    _ = B^(3*t) := (pow_mul ..).symm
    _ ≤ _ := Nat.pow_le_pow_right basePos late

def diagonalCut (j : ℕ) := (diagonalBase (j+1))^(j+1)

private theorem index_le_cut (j : ℕ) : j+1≤diagonalCut j :=
  ((le_four_pow (j+1)).trans (le_four_pow (4^(j+1)))).trans
    (Nat.le_self_pow (Nat.succ_ne_zero _) _)

def testedBelow (X : ℕ) := (diagonalThrough X).filter fun r => r≤X

theorem mem_testedBelow {r X : ℕ} :
    r∈testedBelow X ↔ r≤X ∧ ∃ j : ℕ, r∈diagonalPairs j := by
  constructor
  · intro member
    obtain ⟨bands,limit⟩ := mem_filter.mp member
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp bands
    exact ⟨limit,j,hj⟩
  · rintro ⟨limit,j,member⟩
    have lower : diagonalCut j≤r := (mem_Ico.mp member).1
    have size := index_le_cut j
    exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨j,mem_range.mpr (by omega),member⟩,limit⟩

/-- A bound at every large cutoff X, without restricting X to the geometric subsequence. -/
theorem tested_below_power (t X : ℕ) (large : diagonalCut (3*t)≤X) :
    (testedBelow X).card^t ≤ X := by
  let eligible := (range (X+1)).filter fun j => diagonalCut j≤X
  have witness : 3*t ∈ eligible := mem_filter.mpr ⟨mem_range.mpr (by
    have := index_le_cut (3*t); omega),large⟩
  have nonempty : eligible.Nonempty := ⟨_,witness⟩
  let J := eligible.max' nonempty
  have top : J∈eligible := max'_mem ..
  have top_le : diagonalCut J≤X := (mem_filter.mp top).2
  have late : 3*t≤J := le_max' _ _ witness
  have cover : testedBelow X ⊆ diagonalThrough J := by
    intro r member
    obtain ⟨limit,j,mj⟩ := mem_testedBelow.mp member
    have low : diagonalCut j≤r := (mem_Ico.mp mj).1
    have eligible_j : j∈eligible := mem_filter.mpr ⟨mem_range.mpr (by
      have := index_le_cut j; omega),low.trans limit⟩
    exact mem_biUnion.mpr ⟨j,mem_range.mpr (Nat.lt_succ_of_le (le_max' _ _ eligible_j)),mj⟩
  exact (Nat.pow_le_pow_left (card_le_card cover) _).trans
    ((diagonal_card_power J t (by omega)).trans top_le)

/-- The exact registered question is equivalent to pairwise coalescence at the prescribed
distance-two pairs of a single subpolynomial-size family. No tested orbit must be labelled. -/
theorem registered_iff_diagonal_pairs :
    (∀ n : ℕ, 200<n → Meets n 1) ↔
      (∀ j : ℕ, ∀ r∈diagonalPairs j, Meets r (r+2)) := by
  constructor
  · intro all j
    exact (registered_iff_sparse_square_pairs (j+1) (by omega)).mp all (4^(j+1))
  · intro tests n hn
    have inside : n ≤ (diagonalBase (n+1))^(n+1) :=
      (Nat.le_succ n).trans (((le_four_pow (n+1)).trans (le_four_pow (4^(n+1)))).trans
        (Nat.le_self_pow (by omega) _))
    exact meets_of_sparse_band (b:=n+1) (j:=4^(n+1)) (by omega) (by omega : 0<n) inside (tests n)

#print axioms tested_below_power
#print axioms diagonal_card_power
#print axioms registered_iff_diagonal_pairs
#print axioms sparse_through_card
#print axioms registered_iff_sparse_square_pairs
#print axioms divisor_subpower
#print axioms sparse_square_barrier

end Erdos414.OrbitWidth
