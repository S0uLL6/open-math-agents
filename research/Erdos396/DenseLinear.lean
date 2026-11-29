module

public import PowerCutoff
public import SquareSieve
public import Mathlib.Data.Nat.Sqrt

@[expose] public section

namespace Erdos396.LocalCarries

open Finset

/-- On a linear progression, large prime squares at all sites occupy at
most one quarter of a dyadic interval's length. The threshold is fixed. -/
theorem square_quarter {M L N B : ℕ} (hLM : L≤M) (hB : 16*L+1≤B)
    (hN : 128*L^2*M≤N) :
    4*(squareHits M L B (Nat.sqrt (2*N*M)) (2*N)).card≤N := by
  let U := Nat.sqrt (2*N*M)
  have root : U^2≤2*N*M := Nat.sqrt_le' _
  have term : 8*(L*U)≤N := (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp (calc
    (8*(L*U))^2 = (64*L^2)*U^2 := by ring
    _ ≤ (64*L^2)*(2*N*M) := Nat.mul_le_mul_left _ root
    _ = (128*L^2*M)*N := by ring
    _ ≤ N*N := Nat.mul_le_mul_right _ hN
    _ = N^2 := by ring)
  have combined : (16*L)*((2*N)/B) ≤ 2*N := calc
    _ ≤ B*((2*N)/B) := Nat.mul_le_mul_right _ (by omega)
    _ ≤ _ := by rw [Nat.mul_comm]; exact Nat.div_mul_le_self _ _
  rw [Nat.mul_assoc] at combined
  have cap := squareHits_card (by omega : 0<B) (by omega : L≤B) hLM (2*N) U
  rw [Nat.mul_add] at cap
  change 4*(squareHits M L B U (2*N)).card≤N
  omega

/-- More than one quarter of an interval remains available after imposing
both the growing carry cutoff and the fixed square-divisor sieve. -/
theorem linear_interval_avoiding (M L J N B : ℕ) (Z : Finset ℕ) (hLM : L<M)
    (hB : 16*L+1≤B) (hN : 128*L^2*M≤N)
    (fit : (2^(2^J))^(2*digitDepth L 1+1)≤N) (avoid : 4*Z.card≤N) :
    ∃ t∈Ico N (N+N), t∉Z ∧ ∀ s : ℕ, 0<s → s≤L →
      (∀ p : ℕ, p.Prime → p≠2 → L<p → p<2^(2^J) →
        (M*t-s).factorization p ≤ (M*t-s).centralBinom.factorization p) ∧
      (∀ p : ℕ, p.Prime → B<p → (M*t-s).factorization p ≤ 1) := by
  let U := Nat.sqrt (2*N*M)
  let E := squareHits M L B U (2*N)
  have sqs : 4*E.card≤N := square_quarter hLM.le hB hN
  have union : 2*(E∪Z).card≤N := by
    have count := Finset.card_union_le E Z
    omega
  have npos : 0<N := (by positivity : 0<(2^(2^J))^(2*digitDepth L 1+1)).trans_le fit
  have positive (t : ℕ) (ht : t∈Ico N (N+N)) : L<M*t^1 := by
    rw [pow_one]
    exact hLM.trans_le (Nat.le_mul_of_pos_right _ (npos.trans_le (Finset.mem_Ico.mp ht).1))
  obtain ⟨t,ht,far,good⟩ := parameter_power_cutoff_avoiding M 1 L J N N (E∪Z)
    (by decide) fit union positive
  rw [Finset.mem_union,not_or] at far
  have tpos := npos.trans_le (Finset.mem_Ico.mp ht).1
  have endp : L<M*t := by simpa using positive t ht
  refine ⟨t,ht,far.2,?_⟩
  intro s hs hsL
  refine ⟨by simpa using good s hs hsL,?_⟩
  intro p hp big
  have mp : 0<M*t-s := by omega
  by_contra! excess
  have sq := (hp.pow_dvd_iff_le_factorization mp.ne').mpr (show 2≤(M*t-s).factorization p by omega)
  have bound : p≤U := Nat.le_sqrt'.mpr (calc
    p^2 ≤ M*t-s := Nat.le_of_dvd mp sq
    _ ≤ M*t := Nat.sub_le _ _
    _ = t*M := Nat.mul_comm .. 
    _ ≤ 2*N*M := Nat.mul_le_mul_right _ (by have := (Finset.mem_Ico.mp ht).2; omega))
  have tupper : t≤2*N := by have := (Finset.mem_Ico.mp ht).2; omega
  rw [Nat.mul_comm M t] at sq
  exact far.1 (mem_squareHits_of_witness (Finset.mem_Icc.mpr ⟨tpos,tupper⟩) hs hsL hp big bound sq)

end Erdos396.LocalCarries
