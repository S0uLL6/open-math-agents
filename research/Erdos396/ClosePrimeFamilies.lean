module

public import PrimePairs
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.NumberTheory.SumPrimeReciprocals
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

public section

namespace Erdos396.LocalCarries

open Filter

/-- Arbitrarily far out, two primes have any prescribed relative proximity.
Otherwise the reciprocals of consecutive primes would eventually decrease
geometrically, contradicting Euler's divergence theorem. -/
theorem arbitrarily_close_primes (b A : ℕ) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ A < p ∧ p < q ∧ b*(q-p) < p := by
  by_contra h
  let P := Nat.nth Nat.Prime
  have hprime (i : ℕ) : (P i).Prime := Nat.prime_nth_prime i
  have hmono : StrictMono P := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hg (i : ℕ) (hi : A ≤ i) : (b+1)*P i ≤ b*P (i+1) := by
    have hpA := Nat.add_two_le_nth_prime i
    change i+2≤P i at hpA
    have hij := hmono (Nat.lt_succ_self i)
    have hng : P i ≤ b*(P (i+1)-P i) := Nat.le_of_not_gt (fun bad =>
      h ⟨P i, P (i+1), hprime i, hprime _, by omega, hij, bad⟩)
    calc
      (b+1)*P i = b*P i + P i := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ b*P i + b*(P (i+1)-P i) := Nat.add_le_add_left hng _
      _ = b*P (i+1) := by rw [← Nat.mul_add, Nat.add_sub_of_le hij.le]
  have hf : Summable (fun i => (1 : ℝ)/(P i)) := by
    have hb : (0 : ℝ)<(b:ℝ)+1 := by positivity
    apply summable_of_ratio_norm_eventually_le (r:=(b:ℝ)/((b:ℝ)+1))
      ((div_lt_one hb).mpr (by linarith))
    filter_upwards [eventually_ge_atTop A] with i hi
    have h0 : (0 : ℝ) < (P i : ℝ) := by exact_mod_cast (hprime i).pos
    have h1 : (0 : ℝ) < (P (i+1) : ℝ) := by exact_mod_cast (hprime _).pos
    have hr : ((b:ℝ)+1)*(P i : ℝ) ≤ (b:ℝ)*(P (i+1) : ℝ) := by exact_mod_cast hg i hi
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    field_simp
    nlinarith
  let F : ℕ → Nat.Primes := fun i => ⟨P i,hprime i⟩
  have hbij : Function.Bijective F := by
    constructor
    · intro i j hij
      exact hmono.injective (congrArg Subtype.val hij)
    · intro p
      obtain ⟨i, hi⟩ := Nat.subset_range_nth (p:=Nat.Prime) p.property
      exact ⟨i, Subtype.ext hi⟩
  let eqv := Equiv.ofBijective F hbij
  apply Nat.Primes.not_summable_one_div
  exact eqv.summable_iff.mp hf

/-- Arbitrarily large squarefree semiprimes meet the square-root bound at
every prime power dividing them and nevertheless fail central-binomial
divisibility. -/
theorem arbitrarily_large_smooth_semiprime_failures (A : ℕ) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ A < p ∧ p < q ∧ q^2 ≤ 2*(p*q) ∧
      ¬p*q ∣ (p*q).centralBinom := by
  obtain ⟨p,q,hp,hq,hA,hpq,hnear⟩ := arbitrarily_close_primes 2 A
  have hlo : 2*q < 3*p := by omega
  have hle : q ≤ 2*p := by omega
  refine ⟨p,q,hp,hq,hA,hpq,?_,?_⟩
  · calc
      q^2 = q*q := pow_two _
      _ ≤ (2*p)*q := Nat.mul_le_mul_right _ hle
      _ = _ := Nat.mul_assoc ..
  · exact fun hg => (Nat.not_le_of_lt hlo) ((semiprime_site_iff hp hq hpq).mp hg).1

/-- For every fixed cofactor k the obstruction from close prime factors
persists at arbitrarily large primes. -/
theorem close_pair_obstructions_unbounded (k A : ℕ) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ A<p ∧ p<q ∧ ¬p ∣ (k*(p*q)).centralBinom := by
  obtain ⟨p,q,hp,hq,hA,hpq,hnear⟩ := arbitrarily_close_primes (2*k) (A+2*k)
  exact ⟨p,q,hp,hq,by omega,hpq,close_factors_obstruction hp hpq.le (by omega) hnear⟩

/-- Even when smoothness is imposed on every prime power in a site, there
are arbitrarily large sites whose central binomial fails divisibility. -/
theorem prime_power_smooth_failures (A : ℕ) :
    ∃ m>A, (∀ p e : ℕ, p.Prime → p^e ∣ m → (p^e)^2 ≤ 2*m) ∧ ¬m ∣ m.centralBinom := by
  obtain ⟨p,q,hp,hq,hA,hpq,hq2,hbad⟩ := arbitrarily_large_smooth_semiprime_failures A
  have hm : 0 < p*q := Nat.mul_pos hp.pos hq.pos
  have hfree : Squarefree (p*q) := (Nat.squarefree_mul ((Nat.coprime_primes hp hq).mpr hpq.ne)).mpr
    ⟨hp.prime.squarefree, hq.prime.squarefree⟩
  refine ⟨p*q, hA.trans_le (Nat.le_mul_of_pos_right _ hq.pos), ?_, hbad⟩
  intro r e hr he
  have hve := (hr.pow_dvd_iff_le_factorization hm.ne').mp he
  have he1 := (Nat.squarefree_iff_factorization_le_one hm.ne').mp hfree r
  rcases Nat.eq_zero_or_pos e with he0 | hepos
  · simp [he0]; omega
  · have e1 : e=1 := by omega
    rw [e1, pow_one] at he ⊢
    rcases hr.dvd_mul.mp he with hd | hd
    · rw [(Nat.prime_dvd_prime_iff_eq hr hp).mp hd]
      exact (Nat.pow_le_pow_left hpq.le _).trans hq2
    · rwa [(Nat.prime_dvd_prime_iff_eq hr hq).mp hd]

end Erdos396.LocalCarries
