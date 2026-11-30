module

public import AffineCutoff
public import NestedEndpoints

@[expose] public section

namespace Erdos396.LocalCarries

open Finset

def repairDepth (L R : ℕ) := 2+(2*digitDepth L R+4)*R

/-- The exponent cutoff from the logarithmic digit budget with kernel bound G. -/
def logRepairDepth (L R G : ℕ) := 2+(2*logDigitDepth L G+4)*R

/-- Repair all old factors and settle eligible new primes using a uniform
bound G on the size of the local kernels of exponentiation. -/
theorem repaired_power_window_of_fibers_at_depth {X R L : ℕ} (hX : L<X) (rp : 0<R) (rx : R∣X)
    (align : binomialAlignment L∣X) (A G H : ℕ) (eligible : ℕ → Prop)
    (decay : (4/5:ℝ)^H<1/(32*((L:ℝ)+1)*((G:ℝ)+1)))
    (fiber : ∀ p : ℕ, p.Prime → eligible p → ∀ k>0, R.gcd (p^k).totient≤G) :
    ∃ u>A, ∀ s : ℕ, 0<s → s≤L →
      (X-s∣X*u^R-s) ∧ (X-s∣(X*u^R-s).centralBinom) ∧
      (X-s).Coprime ((X*u^R-s)/(X-s)) ∧
      ∀ p : ℕ, p.Prime → eligible p → p^(2+(2*H+4)*R)≤X*u^R →
        (X*u^R-s).factorization p≤(X*u^R-s).centralBinom.factorization p := by
  obtain ⟨a,d,ap,dp,only,success⟩ := all_old_repair_progression hX rx
  let J := A+a+d+X+3
  let B := 2^(2^J)
  let E := 2*H+1
  let N := B^E
  have j2 := J.lt_two_pow_self
  have jb := (2^J).lt_two_pow_self
  have constants : A+a+d+X+3<B := by dsimp only [B,J] at *;omega
  have posB : 0<B := by omega
  have Ep : 0<E := by dsimp [E];omega
  have pn : 0<N := pow_pos posB _
  have boundN : B≤N := Nat.le_self_pow Ep.ne' B
  have positive (i : ℕ) (_ : i∈Ico N (N+N)) : L<X*(a+d*i)^R :=
    hX.trans_le (Nat.le_mul_of_pos_right _ (pow_pos (by omega) R))
  obtain ⟨t,ht,small⟩ := affine_parameter_cutoff_of_fibers_at_depth X R L J N N a d G H
    eligible rp le_rfl decay positive fiber
  let u := a+d*t
  obtain ⟨low,high⟩ := Finset.mem_Ico.mp ht
  have tu : t≤u := (Nat.le_mul_of_pos_left _ dp).trans (by dsimp only [u];omega)
  have large : A<u := by omega
  have up : 0<u := by omega
  have lx := hX.trans_le (Nat.le_mul_of_pos_right X (pow_pos up R))
  have ub : u≤B^(E+3) := calc
    u ≤ B+B*(N+N) := Nat.add_le_add (by omega) (Nat.mul_le_mul (by omega) high.le)
    _ ≤ (B*(B*B))*N := by
      have b3 : 3≤B := by omega
      have bn : B≤B*N := Nat.le_mul_of_pos_right _ pn
      have bound : 3*(B*N)≤(B*(B*B))*N := calc
        _ ≤ B*(B*N) := Nat.mul_le_mul_right _ b3
        _ ≤ B*(B*(B*N)) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ posB)
        _ = _ := by ring
      rw [Nat.mul_add]
      omega
    _ = B^(E+3) := by dsimp only [N]; rw [pow_add];ring
  have full : X*u^R<B^(2+(2*H+4)*R) := calc
    _ ≤ B*(B^(E+3))^R := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left ub R)
    _ = B^(1+(E+3)*R) := by rw [pow_add B 1 ((E+3)*R),pow_one,pow_mul]
    _ < B^(2+(2*H+4)*R) := by
      apply Nat.pow_lt_pow_right (by omega)
      have ef : E+3=2*H+4 := rfl
      rw [ef]; omega
  have ext := aligned_extension_at hX up align (success t)
  refine ⟨u,large,?_⟩
  intro s hs hsL
  obtain ⟨div,passed,cop⟩ := ext s hs hsL
  refine ⟨div,passed,cop,?_⟩
  intro p hp allowed cutoff
  by_cases low : p≤2*L
  · have align' := align.trans (dvd_mul_right X (u^R))
    exact (blockFactor_data align' lx hs hsL).2.2.2 p hp low
  have big : L<p := by omega
  have odd : p≠2 := by omega
  by_cases badMod : p∣d
  · obtain ⟨_,s₀,sp,sl,hit⟩ := only p hp badMod
    obtain ⟨same,pass⟩ := success t s₀ sp sl p hp big hit
    have vpos := (hp.dvd_iff_one_le_factorization (by omega : X-s₀≠0)).mp hit
    have hit' : p∣X*u^R-s₀ := (hp.dvd_iff_one_le_factorization (by omega : X*u^R-s₀≠0)).mpr
      (by change 1≤(X*(a+d*t)^R-s₀).factorization p;omega)
    by_cases equal : s=s₀
    · subst s; exact same ▸ pass
    by_cases visit : p∣X*u^R-s
    · rcases lt_or_gt_of_ne equal with a1 | a2
      · have diff := Nat.dvd_sub visit hit'
        rw [show X*u^R-s-(X*u^R-s₀)=s₀-s by omega] at diff
        have := Nat.le_of_dvd (by omega : 0<s₀-s) diff
        omega
      · have diff := Nat.dvd_sub hit' visit
        rw [show X*u^R-s₀-(X*u^R-s)=s-s₀ by omega] at diff
        have := Nat.le_of_dvd (by omega : 0<s-s₀) diff
        omega
    · simp [Nat.factorization_eq_zero_of_not_dvd visit]
  · have below : p<B := Nat.lt_of_not_ge (fun largeP => full.not_ge
      ((Nat.pow_le_pow_left largeP _).trans cutoff))
    exact small s hs hsL p hp odd big below badMod allowed

/-- The original linear-depth repair theorem. -/
theorem repaired_power_window_of_fibers {X R L : ℕ} (hX : L<X) (rp : 0<R) (rx : R∣X)
    (align : binomialAlignment L∣X) (A G : ℕ) (eligible : ℕ → Prop)
    (fiber : ∀ p : ℕ, p.Prime → eligible p → ∀ k>0, R.gcd (p^k).totient≤G) :
    ∃ u>A, ∀ s : ℕ, 0<s → s≤L →
      (X-s∣X*u^R-s) ∧ (X-s∣(X*u^R-s).centralBinom) ∧
      (X-s).Coprime ((X*u^R-s)/(X-s)) ∧
      ∀ p : ℕ, p.Prime → eligible p → p^(2+(2*digitDepth L G+4)*R)≤X*u^R →
        (X*u^R-s).factorization p≤(X*u^R-s).centralBinom.factorization p := by
  exact repaired_power_window_of_fibers_at_depth hX rp rx align A G _ eligible
    (digitDepth_decay L G) fiber

/-- Repair all old factors and settle every visiting prime in the original
degree-dependent range. -/
theorem repaired_power_window {X R L : ℕ} (hX : L<X) (rp : 0<R) (rx : R∣X)
    (align : binomialAlignment L∣X) (A : ℕ) :
    ∃ u>A, ∀ s : ℕ, 0<s → s≤L →
      (X-s∣X*u^R-s) ∧ (X-s∣(X*u^R-s).centralBinom) ∧
      (X-s).Coprime ((X*u^R-s)/(X-s)) ∧
      ∀ p : ℕ, p.Prime → p^(repairDepth L R)≤X*u^R →
        (X*u^R-s).factorization p≤(X*u^R-s).centralBinom.factorization p := by
  obtain ⟨u,hu,pass⟩ := repaired_power_window_of_fibers hX rp rx align A R
    (fun _ => True) (fun _ _ _ _ _ => Nat.gcd_le_left _ rp)
  refine ⟨u,hu,?_⟩
  intro s hs hl
  obtain ⟨div,coefficient,co,local'⟩ := pass s hs hl
  exact ⟨div,coefficient,co,fun p hp bound => local' p hp trivial bound⟩

/-- Primes dividing R can only hit the bounded offsets and are covered
directly by the alignment. At regular primes the kernel bound applies. -/
private theorem repaired_power_window_bounded_gcd_at_depth {X R L : ℕ} (hX : L<X) (rp : 0<R) (rx : R∣X)
    (align : binomialAlignment L∣X) (A G H : ℕ)
    (decay : (4/5:ℝ)^H<1/(32*((L:ℝ)+1)*((G:ℝ)+1))) :
    ∃ u>A, ∀ s : ℕ, 0<s → s≤L →
      (X-s∣X*u^R-s) ∧ (X-s∣(X*u^R-s).centralBinom) ∧
      (X-s).Coprime ((X*u^R-s)/(X-s)) ∧
      ∀ p : ℕ, p.Prime → R.gcd (p-1)≤G → p^(2+(2*H+4)*R)≤X*u^R →
        (X*u^R-s).factorization p≤(X*u^R-s).centralBinom.factorization p := by
  obtain ⟨u,hu,pass⟩ := repaired_power_window_of_fibers_at_depth hX rp rx align A G H
    (fun p => ¬p∣R ∧ R.gcd (p-1)≤G) decay (fun p hp cond k hk =>
      (regular_power_gcd hp hk cond.1).trans_le cond.2)
  refine ⟨u,hu,?_⟩
  intro s hs hl
  obtain ⟨div,coefficient,co,local'⟩ := pass s hs hl
  refine ⟨div,coefficient,co,?_⟩
  intro p hp smallG bound
  by_cases away : p∣R
  · have px : p∣X*u^R := away.trans (rx.trans (dvd_mul_right X _))
    have up : 0<u := by omega
    have lt' := hX.trans_le (Nat.le_mul_of_pos_right X (pow_pos up R))
    by_cases small : p≤2*L
    · exact (blockFactor_data (align.trans (dvd_mul_right X _)) lt' hs hl).2.2.2 p hp small
    · have skip : ¬p∣X*u^R-s := by
        intro hit
        have divides := Nat.dvd_sub px hit
        rw [show X*u^R-(X*u^R-s)=s by omega] at divides
        exact (Nat.not_dvd_of_pos_of_lt hs (by omega)) divides
      simp [Nat.factorization_eq_zero_of_not_dvd skip]
  · exact local' p hp ⟨away,smallG⟩ bound

/-- The bounded-kernel estimate using the original depth. -/
theorem repaired_power_window_bounded_gcd {X R L : ℕ} (hX : L<X) (rp : 0<R) (rx : R∣X)
    (align : binomialAlignment L∣X) (A G : ℕ) :
    ∃ u>A, ∀ s : ℕ, 0<s → s≤L →
      (X-s∣X*u^R-s) ∧ (X-s∣(X*u^R-s).centralBinom) ∧
      (X-s).Coprime ((X*u^R-s)/(X-s)) ∧
      ∀ p : ℕ, p.Prime → R.gcd (p-1)≤G → p^(2+(2*digitDepth L G+4)*R)≤X*u^R →
        (X*u^R-s).factorization p≤(X*u^R-s).centralBinom.factorization p := by
  exact repaired_power_window_bounded_gcd_at_depth hX rp rx align A G _ (digitDepth_decay L G)

/-- A logarithmic depth in the local kernel bound sharpens the base range
of the simultaneous repair. -/
theorem repaired_logarithmic_window_bounded_gcd {X R L : ℕ} (hX : L<X) (rp : 0<R) (rx : R∣X)
    (align : binomialAlignment L∣X) (A G : ℕ) :
    ∃ u>A, ∀ s : ℕ, 0<s → s≤L →
      (X-s∣X*u^R-s) ∧ (X-s∣(X*u^R-s).centralBinom) ∧
      (X-s).Coprime ((X*u^R-s)/(X-s)) ∧
      ∀ p : ℕ, p.Prime → R.gcd (p-1)≤G → p^(logRepairDepth L R G)≤X*u^R →
        (X*u^R-s).factorization p≤(X*u^R-s).centralBinom.factorization p := by
  exact repaired_power_window_bounded_gcd_at_depth hX rp rx align A G _ (logDigitDepth_decay L G)

/-- This choice of the local kernel bound works for every prime. -/
theorem repaired_logarithmic_window {X R L : ℕ} (hX : L<X) (rp : 0<R) (rx : R∣X)
    (align : binomialAlignment L∣X) (A : ℕ) :
    ∃ u>A, ∀ s : ℕ, 0<s → s≤L →
      (X-s∣X*u^R-s) ∧ (X-s∣(X*u^R-s).centralBinom) ∧
      (X-s).Coprime ((X*u^R-s)/(X-s)) ∧
      ∀ p : ℕ, p.Prime → p^(logRepairDepth L R R)≤X*u^R →
        (X*u^R-s).factorization p≤(X*u^R-s).centralBinom.factorization p := by
  obtain ⟨u,hu,pass⟩ := repaired_logarithmic_window_bounded_gcd hX rp rx align A R
  refine ⟨u,hu,?_⟩
  intro s hs hl
  obtain ⟨div,coefficient,co,local'⟩ := pass s hs hl
  exact ⟨div,coefficient,co,fun p hp bound => local' p hp (Nat.gcd_le_left _ rp) bound⟩

/-- At the primes where the power map permutes units, the small-prime
sieve uses a digit depth depending only on length. -/
theorem repaired_power_window_coprime {X R L : ℕ} (hX : L<X) (rp : 0<R) (rx : R∣X)
    (align : binomialAlignment L∣X) (A : ℕ) :
    ∃ u>A, ∀ s : ℕ, 0<s → s≤L →
      (X-s∣X*u^R-s) ∧ (X-s∣(X*u^R-s).centralBinom) ∧
      (X-s).Coprime ((X*u^R-s)/(X-s)) ∧
      ∀ p : ℕ, p.Prime → R.Coprime (p-1) → p^(2+(2*digitDepth L 1+4)*R)≤X*u^R →
        (X*u^R-s).factorization p≤(X*u^R-s).centralBinom.factorization p := by
  obtain ⟨u,hu,pass⟩ := repaired_power_window_bounded_gcd hX rp rx align A 1
  refine ⟨u,hu,?_⟩
  intro s hs hl
  obtain ⟨div,coefficient,co,local'⟩ := pass s hs hl
  exact ⟨div,coefficient,co,fun p hp coP bound => local' p hp coP.le bound⟩


end Erdos396.LocalCarries
