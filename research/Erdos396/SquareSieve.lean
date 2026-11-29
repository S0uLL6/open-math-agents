module

public import LocalCarries
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Tactic.Linarith

public section

namespace Erdos396.LocalCarries

open Finset

/-- An exact floor inequality, useful for bounding the tail of the reciprocal
square sum without real numbers or asymptotics. -/
theorem quotient_square_step (N b : ℕ) (hb : 0 < b) :
    N / (b + 1) ^ 2 + N / (b + 1) ≤ N / b := by
  let k := N / (b + 1)
  have hq : N / (b + 1) ^ 2 = k / (b + 1) := by
    dsimp [k]; rw [Nat.div_div_eq_div_mul, pow_two]
  have h0 := Nat.div_mul_le_self k (b + 1)
  have h1 := Nat.div_mul_le_self N (b + 1)
  change k * (b + 1) ≤ N at h1
  rw [hq]
  apply (Nat.le_div_iff_mul_le hb).mpr
  calc
    (k / (b + 1) + k) * b = k / (b + 1) * b + k * b := Nat.add_mul ..
    _ ≤ k + k * b := (Nat.add_le_add_right
      ((Nat.mul_le_mul_left _ (Nat.le_succ b)).trans h0) _)
    _ = k * (b + 1) := by rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
    _ ≤ N := h1

/-- The sum over any finite number of denominators above B is bounded by
floor(N/B). -/
theorem quotient_square_tail (N B H : ℕ) (hB : 0 < B) :
    (∑ i ∈ range H, N / (B + i + 1) ^ 2) + N / (B + H) ≤ N / B := by
  induction H with
  | zero => simp
  | succ H ih =>
    rw [sum_range_succ]
    have hh := quotient_square_step N (B + H) (by omega)
    rw [show B + (H + 1) = B + H + 1 by omega, Nat.add_assoc]
    exact (Nat.add_le_add_left hh _).trans ih

/-- The times t≤N for which the prime square p² divides tM−s. -/
def primeSquareHits (M s p N : ℕ) : Finset ℕ :=
  (Icc 1 N).filter (fun t => p.Prime ∧ p ^ 2 ∣ t * M - s)

@[simp] theorem mem_primeSquareHits {t M s p N : ℕ} :
    t ∈ primeSquareHits M s p N ↔ t ∈ Icc 1 N ∧ p.Prime ∧ p^2 ∣ t*M-s :=
  mem_filter

theorem primeSquareHits_of_not_prime {p : ℕ} (hp : ¬p.Prime) (M s N : ℕ) :
    primeSquareHits M s p N = ∅ := by simp [primeSquareHits, hp]

private theorem progression_card (M s q N : ℕ) (hsM : s ≤ M) (hc : q.Coprime M) :
    ((Icc 1 N).filter (fun t => q ∣ t * M - s)).card ≤ N / q + 1 := by
  let f : ℕ → ℕ := fun t => t / q
  let S := (Icc 1 N).filter (fun t => q ∣ t * M - s)
  have mems {t : ℕ} (ht : t ∈ S) : (1 ≤ t ∧ t ≤ N) ∧ q ∣ t * M - s := by
    simpa [S] using ht
  have hm {t : ℕ} (ht : t ∈ S) : s ≡ t * M [MOD q] := by
    have h := mems ht
    exact (Nat.modEq_iff_dvd' (hsM.trans (Nat.le_mul_of_pos_left _ h.1.1))).mpr h.2
  have hto : Set.MapsTo f (↑S : Set ℕ) (↑(range (N / q + 1)) : Set ℕ) := by
    intro t ht
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (mems ht).1.2))
  have hinj : (↑S : Set ℕ).InjOn f := by
    intro t ht u hu he
    have hcong : t ≡ u [MOD q] :=
      Nat.ModEq.cancel_right_of_coprime hc ((hm ht).symm.trans (hm hu))
    change t % q = u % q at hcong
    change t / q = u / q at he
    have et := Nat.mod_add_div t q
    have eu := Nat.mod_add_div u q
    rw [hcong, he] at et
    omega
  simpa only [card_range] using card_le_card_of_injOn f hto hinj

theorem primeSquareHits_card {M s p N : ℕ} (hs : 0 < s) (hsM : s ≤ M) (hsp : s < p) :
    (primeSquareHits M s p N).card ≤ N / p ^ 2 + 1 := by
  by_cases hp : p.Prime
  · by_cases hpM : p ∣ M
    · have he : primeSquareHits M s p N = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro t ht
        obtain ⟨ht, _, hdiv⟩ := mem_filter.mp ht
        have htpos := (mem_Icc.mp ht).1
        have hsprod := hsM.trans (Nat.le_mul_of_pos_left M htpos)
        have hpd : p ∣ t * M := hpM.trans (dvd_mul_left M t)
        have hsub : p ∣ t * M - s := (dvd_pow_self p (by decide : 2 ≠ 0)).trans hdiv
        have hsum : p ∣ (t * M - s) + s := (Nat.sub_add_cancel hsprod).symm ▸ hpd
        exact (Nat.not_dvd_of_pos_of_lt hs hsp) ((Nat.dvd_add_iff_right hsub).mpr hsum)
      simp [he]
    · have hc : (p ^ 2).Coprime M := (hp.coprime_iff_not_dvd.mpr hpM).pow_left _
      simpa [primeSquareHits, hp] using progression_card M s (p ^ 2) N hsM hc
  · simp [primeSquareHits, hp]

/-- The parameters t excluded because some tM−s (1 ≤ s ≤ L) is divisible by
the square of a prime in (B,B+H]. -/
def squareHits (M L B H N : ℕ) : Finset ℕ :=
  (range L).biUnion (fun j => (range H).biUnion (fun i => primeSquareHits M (j + 1) (B + i + 1) N))

theorem mem_squareHits_of_witness {M L B H N t s p : ℕ} (ht : t ∈ Icc 1 N)
    (hs : 0 < s) (hsL : s ≤ L) (hp : p.Prime) (hpB : B < p) (hpu : p ≤ H)
    (hd : p^2 ∣ t*M-s) : t ∈ squareHits M L B H N := by
  apply mem_biUnion.mpr
  refine ⟨s - 1, mem_range.mpr (by omega), mem_biUnion.mpr ?_⟩
  refine ⟨p - (B + 1), mem_range.mpr (by omega), ?_⟩
  rw [show B + (p - (B + 1)) + 1 = p by omega, show s - 1 + 1 = s by omega]
  exact mem_primeSquareHits.mpr ⟨ht, hp, hd⟩

/-- The error term L·H counts incomplete periods; the main term has an exact
integer bound L·⌊N/B⌋. -/
theorem squareHits_card {M L B : ℕ} (hB : 0 < B) (hLB : L ≤ B) (hLM : L ≤ M)
    (N H : ℕ) : (squareHits M L B H N).card ≤ L * (N / B + H) := by
  have site {j : ℕ} (hj : j ∈ range L) :
      ((range H).biUnion (fun i => primeSquareHits M (j + 1) (B + i + 1) N)).card ≤ N / B + H := by
    have hjL := mem_range.mp hj
    calc
      _ ≤ ∑ i ∈ range H, (primeSquareHits M (j + 1) (B + i + 1) N).card := card_biUnion_le
      _ ≤ ∑ i ∈ range H, (N / (B + i + 1)^2 + 1) :=
        sum_le_sum (fun i _ => primeSquareHits_card (by omega) (by omega) (by omega))
      _ ≤ N / B + H := by
        rw [sum_add_distrib]
        simp only [sum_const, card_range, smul_eq_mul, Nat.mul_one]
        exact Nat.add_le_add_right ((Nat.le_add_right _ _).trans
          (quotient_square_tail N B H hB)) H
  calc
    _ ≤ ∑ j ∈ range L, ((range H).biUnion (fun i => primeSquareHits M (j + 1) (B + i + 1) N)).card :=
      card_biUnion_le
    _ ≤ ∑ _ ∈ range L, (N / B + H) := sum_le_sum (fun _ hj => site hj)
    _ = _ := by simp

/-- No prime above B occurs twice in any of the L numbers immediately before
tM, for arbitrarily large t. The proof covers all prime squares in the
interval, including those larger than the parameter t. -/
theorem exists_squarefree_above {M L B : ℕ} (hLM : L < M) (hB : 4 * L + 1 ≤ B)
    (A : ℕ) : ∃ t > A, ∀ s, 0 < s → s ≤ L → ∀ p, p.Prime → B < p →
      ¬p ^ 2 ∣ t * M - s := by
  let R := 4 * (A + L + 1)
  let H := M * R
  let N := H * R
  have hM : 0 < M := by omega
  have hR : 0 < R := by dsimp [R]; omega
  have hH : 0 < H := Nat.mul_pos hM hR
  have hA : 2 * A < N := by
    have := Nat.le_mul_of_pos_left R hH
    dsimp [N]
    dsimp [R] at *
    omega
  have hR4 : 4 * L ≤ R := by dsimp [R]; omega
  have hfirst : 4 * (L * (N / B)) ≤ N := by
    rw [← Nat.mul_assoc]
    exact (Nat.mul_le_mul_right _ (by omega : 4 * L ≤ B)).trans
      (by simpa [Nat.mul_comm] using Nat.div_mul_le_self N B)
  have hsecond : 4 * (L * H) ≤ N := by
    rw [← Nat.mul_assoc]
    exact (Nat.mul_le_mul_right H hR4).trans_eq (Nat.mul_comm R H)
  have hcard := squareHits_card (by omega : 0 < B) (by omega : L ≤ B) hLM.le N H
  rw [Nat.mul_add] at hcard
  have hless : (squareHits M L B H N).card < (Ioc A N).card := by
    rw [Nat.card_Ioc]
    omega
  obtain ⟨t, ht, hgood⟩ := exists_mem_notMem_of_card_lt_card hless
  obtain ⟨htA, htN⟩ := mem_Ioc.mp ht
  have htpos : 0 < t := by omega
  refine ⟨t, htA, ?_⟩
  intro s hs hsL p hp hpB hbad
  have hsprod : s < t * M := (hsL.trans_lt hLM).trans_le (Nat.le_mul_of_pos_left M htpos)
  have hp2 : p ^ 2 ≤ H ^ 2 := calc
    _ ≤ t * M - s := Nat.le_of_dvd (by omega) hbad
    _ ≤ t * M := Nat.sub_le _ _
    _ ≤ N * M := Nat.mul_le_mul_right M htN
    _ = H ^ 2 := by dsimp [N,H]; rw [pow_two]; ac_rfl
  have hpH : p ≤ H := (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp hp2
  exact hgood (mem_squareHits_of_witness (mem_Icc.mpr ⟨htpos, htN⟩) hs hsL hp hpB hpH hbad)

/-- The small-prime surplus and the global square-divisor sieve hold on the
same arbitrarily far-out block. Thus all primes that can still prevent
ordinary divisibility occur to exponent exactly one in their site. -/
theorem local_blocks_without_repeated_bad_primes (B L T A : ℕ) :
    ∃ a ≥ A, ∀ j < L, ∀ p : ℕ, p.Prime →
      ((p ≤ max B (4 * L + 1) →
         (a + j + 1).factorization p + T ≤ (a + j + 1).centralBinom.factorization p) ∧
       (max B (4 * L + 1) < p → (a + j + 1).factorization p ≤ 1)) := by
  let C := max B (4 * L + 1)
  let E := L + (L + T) + 1
  let M := (L + 1) * C.factorial ^ E
  have hpow : 0 < C.factorial ^ E := pow_pos (Nat.factorial_pos _) _
  have hLM : L < M := (Nat.lt_succ_self _).trans_le (Nat.le_mul_of_pos_right _ hpow)
  obtain ⟨t, ht, hfree⟩ := exists_squarefree_above hLM (Nat.le_max_right B (4 * L + 1))
    (A + L + 1)
  let m := t * M
  let a := m - L - 1
  have htm : t ≤ m := Nat.le_mul_of_pos_right t (by omega : 0 < M)
  have hma : a + L + 1 = m := by dsimp [a]; omega
  refine ⟨a, by dsimp [a]; omega, ?_⟩
  intro j hj p hp
  let n := a + j + 1
  let s := L - j
  have hn : 0 < n := by dsimp [n]; omega
  have hs : 0 < s := by dsimp [s]; omega
  have hsL : s ≤ L := Nat.sub_le _ _
  have hns : n + s = m := by dsimp [n,s]; omega
  constructor
  · intro hpC
    apply surplus_before_multiple (n := n) hn hp hs hsL
    rw [hns]
    exact (pow_dvd_pow_of_dvd (Nat.dvd_factorial hp.pos hpC) E).trans
      ((dvd_mul_left (C.factorial ^ E) (L + 1)).trans (dvd_mul_left M t))
  · intro hCp
    have hsq := hfree s hs hsL p hp hCp
    have hnm : t * M - s = n := by change m - s = n; omega
    rw [hnm, hp.pow_dvd_iff_le_factorization hn.ne'] at hsq
    change n.factorization p ≤ 1
    omega

end Erdos396.LocalCarries
