module

public import PrimaryLift
public import CommonBinomial

@[expose] public section

namespace Erdos396.LocalCarries

open Finset

/-- Local consequences of retaining the old primary valuations and giving
them enough carries. -/
theorem aligned_extension_at {X R L u : ℕ} (hX : L<X) (up : 0<u)
    (align : binomialAlignment L∣X)
    (raised : ∀ s : ℕ, 0<s → s≤L → ∀ p : ℕ, p.Prime → L<p → p∣X-s →
      (X*u^R-s).factorization p=(X-s).factorization p ∧
      (X-s).factorization p≤(X*u^R-s).centralBinom.factorization p) :
    ∀ s : ℕ, 0<s → s≤L →
      (X-s∣X*u^R-s) ∧ (X-s∣(X*u^R-s).centralBinom) ∧
      (X-s).Coprime ((X*u^R-s)/(X-s)) := by
  have xx := Nat.le_mul_of_pos_right X (pow_pos up R)
  have align' := align.trans (dvd_mul_right X (u^R))
  have lx := hX.trans_le xx
  intro s hs hsL
  let m := X-s
  let n := X*u^R-s
  have mp : 0<m := by dsimp only [m];omega
  have np : 0<n := by dsimp only [n];omega
  have vals {p : ℕ} (hp : p.Prime) (old : p∣m) :
      n.factorization p=m.factorization p ∧ m.factorization p≤n.centralBinom.factorization p := by
    by_cases big : L<p
    · exact raised s hs hsL p hp big old
    · obtain ⟨form,zp,rough,_⟩ := blockFactor_data align hX hs hsL
      obtain ⟨next,zp',rough',pass⟩ := blockFactor_data align' lx hs hsL
      have a : ¬p∣blockFactor X s := fun v => big (by have := rough p hp v;omega)
      have b : ¬p∣blockFactor (X*u^R) s := fun v => big (by have := rough' p hp v;omega)
      have val : n.factorization p=m.factorization p := by
        dsimp only [n,m]
        rw [form,next,Nat.factorization_mul hs.ne' zp.ne',Nat.factorization_mul hs.ne' zp'.ne',
          Finsupp.add_apply,Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd a,
          Nat.factorization_eq_zero_of_not_dvd b]
      exact ⟨val,val ▸ pass p hp (by omega)⟩
  have div : m∣n := by
    apply (Nat.factorization_le_iff_dvd mp.ne' np.ne').mp
    intro p
    by_cases old : p∣m
    · by_cases hp : p.Prime
      · exact (vals hp old).1.ge
      · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
    · simp [Nat.factorization_eq_zero_of_not_dvd old]
  have divides : m∣n.centralBinom := by
    apply (Nat.factorization_le_iff_dvd mp.ne' (Nat.centralBinom_ne_zero _)).mp
    intro p
    by_cases old : p∣m
    · by_cases hp : p.Prime
      · exact (vals hp old).2
      · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
    · simp [Nat.factorization_eq_zero_of_not_dvd old]
  refine ⟨div,divides,?_⟩
  change m.Coprime (n/m)
  by_contra common
  obtain ⟨p,hp,old,fresh⟩ := Nat.Prime.not_coprime_iff_dvd.mp common
  have quot := Nat.div_pos (Nat.le_of_dvd np div) mp
  have e := (hp.dvd_iff_one_le_factorization quot.ne').mp fresh
  rw [Nat.factorization_div div] at e
  change 1≤n.factorization p-m.factorization p at e
  have eq := (vals hp old).1
  omega

/-- Along a single power family each previous site divides its new site
and its new central binomial. Every old factor retains its multiplicity. -/
theorem aligned_primary_extension {X R L : ℕ} (hX : L<X) (rx : R∣X)
    (align : binomialAlignment L∣X) (A : ℕ) :
    ∃ u>A, ∀ s : ℕ, 0<s → s≤L →
      (X-s∣X*u^R-s) ∧ (X-s∣(X*u^R-s).centralBinom) ∧
      (X-s).Coprime ((X*u^R-s)/(X-s)) := by
  obtain ⟨u,large,raised⟩ := repair_all_old_sites hX rx A
  exact ⟨u,large,aligned_extension_at hX (by omega) align raised⟩

/-- The full old ordinary binomial coefficient divides both the new
ordinary coefficient and the *single* new central one. -/
theorem nested_single_choose {X R L : ℕ} (hX : L<X) (rx : R∣X)
    (align : binomialAlignment L∣X) (A : ℕ) :
    ∃ u>A, ((X-1).choose L∣(X*u^R-1).choose L) ∧
      ((X-1).choose L∣(X*u^R).centralBinom) ∧
      (∀ s : ℕ, 0<s → s≤L → (X-s).Coprime ((X*u^R-s)/(X-s))) := by
  obtain ⟨u,large,sites⟩ := aligned_primary_extension hX rx align A
  have up : 0<u := by omega
  have lx := hX.trans_le (Nat.le_mul_of_pos_right X (pow_pos up R))
  have align' := align.trans (dvd_mul_right X (u^R))
  refine ⟨u,large,?_,?_,fun s hs hsL => (sites s hs hsL).2.2⟩
  · rw [←blockFactor_product align hX,←blockFactor_product align' lx]
    apply Finset.prod_dvd_prod_of_dvd
    intro i hi
    have si : i+1≤L := Finset.mem_range.mp hi
    have div := (sites (i+1) (Nat.succ_pos _) si).1
    rw [(blockFactor_data align hX (Nat.succ_pos i) si).1,
      (blockFactor_data align' lx (Nat.succ_pos i) si).1] at div
    exact Nat.dvd_of_mul_dvd_mul_left (Nat.succ_pos i) div
  · rw [←blockFactor_product align hX]
    apply Finset.prod_dvd_of_isRelPrime
    · intro i hi j hj neq
      exact Nat.coprime_iff_isRelPrime.mp
        (blockFactor_coprime align hX (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) neq)
    · intro i hi
      have si : i+1≤L := Finset.mem_range.mp hi
      obtain ⟨form,zp,rough,_⟩ := blockFactor_data align hX (Nat.succ_pos i) si
      obtain ⟨div,good,_⟩ := sites (i+1) (Nat.succ_pos _) si
      have part : blockFactor X (i+1)∣X-(i+1) := by rw [form];exact dvd_mul_left _ _
      have np : 0<X*u^R-(i+1) := by omega
      apply (Nat.factorization_le_iff_dvd zp.ne' (Nat.centralBinom_ne_zero _)).mp
      intro p
      by_cases hp : p.Prime
      · by_cases visit : p∣blockFactor X (i+1)
        · have big := rough p hp visit
          have seen := (visit.trans part).trans div
          have eq := centralBinom_shift_valuation hp seen (i+1) (by omega)
          rw [Nat.sub_add_cancel (by omega : i+1≤X*u^R)] at eq
          rw [eq]
          exact (Nat.factorization_le_iff_dvd zp.ne' (Nat.centralBinom_ne_zero _)).mpr (part.trans good) p
        · simp [Nat.factorization_eq_zero_of_not_dvd visit]
      · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

end Erdos396.LocalCarries
