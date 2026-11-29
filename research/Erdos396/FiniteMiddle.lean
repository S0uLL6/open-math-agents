module

public import BoundedInterior

@[expose] public section

namespace Erdos396.LocalCarries

open Finset

/-- The middle-prime candidates are determined before inspecting any
binomial coefficient. -/
def middleFactors (m X C : ℕ) : Finset ℕ := m.primeFactors.filter (fun p => X<p^C)

/-- The complete, finite list of Kummer carry levels for a middle prime. -/
def boundedCarries (C p m : ℕ) : ℕ :=
  ((Ico 1 (C+1)).filter (fun i => p^i≤m%p^i+m%p^i)).card

theorem boundedCarries_exact {m X C p : ℕ} (hm : 0<m) (hX : m≤X)
    (hp : p.Prime) (large : X<p^C) :
    m.centralBinom.factorization p=boundedCarries C p m := by
  have upper : m+m<p^(C+1) := calc
    m+m ≤ 2*X := by omega
    _ < 2*p^C := Nat.mul_lt_mul_of_pos_left large (by decide)
    _ ≤ p*p^C := Nat.mul_le_mul_right _ hp.two_le
    _ = p^(C+1) := (pow_succ' p C).symm
  have logb := Nat.log_lt_of_lt_pow (by omega : m+m≠0) upper
  simpa only [Nat.centralBinom,two_mul,boundedCarries] using Nat.factorization_choose' hp (n:=m) (k:=m) logb

/-- At most C−1 candidate factors, with multiplicity, can occur at a site
of size at most X. This does not presume the outcome of their carry tests. -/
theorem middle_multiplicity_lt {m X C : ℕ} (hm : 0<m) (mx : m≤X) (hC : 0<C) :
    (∑ p∈middleFactors m X C, m.factorization p)<C := by
  let S := middleFactors m X C
  by_cases he : S.Nonempty
  · let q := S.min' he
    have member : q∈S := Finset.min'_mem S he
    obtain ⟨prime,large⟩ := Finset.mem_filter.mp member
    have qp := Nat.prime_of_mem_primeFactors prime
    have below : q^(∑ p∈S, m.factorization p)≤m := calc
      _ = ∏ p∈S, q^(m.factorization p) := (Finset.prod_pow_eq_pow_sum ..).symm
      _ ≤ ∏ p∈S, p^(m.factorization p) := Finset.prod_le_prod' (fun p hp =>
        Nat.pow_le_pow_left (Finset.min'_le S p hp) _)
      _ ≤ ∏ p∈m.primeFactors, p^(m.factorization p) := by
        apply Finset.prod_le_prod_of_subset_of_one_le' (Finset.filter_subset _ _)
        intro p hp _
        exact Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors hp).pos
      _ = m := (Nat.prod_primeFactors_pow_factorization hm.ne').symm
    exact Nat.lt_of_not_ge (fun too => ((below.trans mx).trans_lt large).not_ge (Nat.pow_le_pow_right qp.pos too))
  · change (∑ p∈S, m.factorization p)<C
    simpa [Finset.not_nonempty_iff_eq_empty.mp he] using hC

theorem site_iff_finite_middle {m X C : ℕ} (hm : 0<m) (mx : m≤X)
    (local' : ∀ p : ℕ, p.Prime → p^C≤X →
      m.factorization p≤m.centralBinom.factorization p) :
    (m∣m.centralBinom) ↔ ∀ p∈middleFactors m X C, m.factorization p≤boundedCarries C p m := by
  constructor
  · intro yes p hp
    obtain ⟨hit,big⟩ := Finset.mem_filter.mp hp
    rw [←boundedCarries_exact hm mx (Nat.prime_of_mem_primeFactors hit) big]
    exact (Nat.factorization_le_iff_dvd hm.ne' (Nat.centralBinom_ne_zero m)).mpr yes p
  · intro middle
    apply (Nat.factorization_le_iff_dvd hm.ne' (Nat.centralBinom_ne_zero m)).mp
    intro p
    by_cases hp : p∈m.primeFactors
    · have prime := Nat.prime_of_mem_primeFactors hp
      by_cases minor : p^C≤X
      · exact local' p prime minor
      · have big := Nat.lt_of_not_ge minor
        rw [boundedCarries_exact hm mx prime big]
        exact middle p (Finset.mem_filter.mpr ⟨hp,big⟩)
    · have z : m.factorization p=0 := by
        rw [←Finsupp.notMem_support_iff,Nat.support_factorization]; exact hp
      simp [z]

/-- Arbitrarily far out, for fixed L and u, testing finite bounded digit
patterns in uniformly few actual prime factors decides every site at once. -/
theorem uniformly_finite_window_tests (L u : ℕ) :
    ∃ C : ℕ, 0<C ∧ ∀ A : ℕ, ∃ X>A, L<X ∧
      (∀ s : ℕ, 0<s → s≤L →
        (∑ p∈middleFactors (X-s) X C, (X-s).factorization p)<C ∧
        ∀ p∈middleFactors (X-s) X C, (p^((X-s).factorization p))^u≤X-s) ∧
      ((∀ s : ℕ, 0<s → s≤L → X-s∣(X-s).centralBinom) ↔
        ∀ s : ℕ, 0<s → s≤L → ∀ p∈middleFactors (X-s) X C,
          (X-s).factorization p≤boundedCarries C p (X-s)) := by
  obtain ⟨C,hC,windows⟩ := bounded_interior_windows L u 0 1 (by decide)
  refine ⟨C,hC,?_⟩
  intro A
  obtain ⟨X,b,huge,hLX,hLb,bound,_,sites⟩ := windows (max A (L^C))
  have LX : L^C<X := (le_max_right ..).trans_lt huge
  refine ⟨X,(le_max_left ..).trans_lt huge,hLX,?_,?_⟩
  · intro s hs hsL
    refine ⟨middle_multiplicity_lt (by omega : 0<X-s) (Nat.sub_le ..) hC,?_⟩
    intro p hp
    obtain ⟨visit,big⟩ := Finset.mem_filter.mp hp
    have prime := Nat.prime_of_mem_primeFactors visit
    have outside : L<p := Nat.lt_of_not_ge fun small =>
      (big.trans_le (Nat.pow_le_pow_left small C)).not_ge LX.le
    have ps := Nat.not_dvd_of_pos_of_lt hs (hsL.trans_lt outside)
    obtain ⟨z,shape,_,_,band⟩ := sites s hs hsL
    have hitm := Nat.dvd_of_mem_primeFactors visit
    have hz : 0<z := by
      by_contra! no
      have z0 : z=0 := by omega
      rw [z0,Nat.mul_zero] at shape
      omega
    have hitz := (prime.dvd_mul.mp (shape ▸ hitm)).resolve_left ps
    have fac : (X-s).factorization p=z.factorization p := by
      rw [shape,Nat.factorization_mul hs.ne' hz.ne',Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd ps,Nat.zero_add]
    rw [fac]
    exact (band p prime hitz).2.trans (shape ▸ Nat.le_mul_of_pos_left _ hs)
  · have eq (s : ℕ) (hs : 0<s) (hsL : s≤L) :
        (X-s∣(X-s).centralBinom) ↔ ∀ p∈middleFactors (X-s) X C,
          (X-s).factorization p≤boundedCarries C p (X-s) := by
      obtain ⟨_,_,_,local',_⟩ := sites s hs hsL
      exact site_iff_finite_middle (by omega : 0<X-s) (Nat.sub_le _ _) local'
    exact ⟨fun h s hs hsL => (eq s hs hsL).mp (h s hs hsL),
      fun h s hs hsL => (eq s hs hsL).mpr (h s hs hsL)⟩

end Erdos396.LocalCarries
