module

public import FourthSieve
public import Mathlib.Data.Nat.Log
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.PrimeCounting

@[expose] public section
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Omega

namespace Erdos470PrimePairs.Sieve

private theorem budget_le_power (b : ℕ) :
    20*((2*b+1)*3^b+2) ≤ 8^(b+2) := by
  have linear : 2*b+1≤2^(b+1) := by
    induction b with
    | zero => decide
    | succ b ih =>
      rw [pow_succ]
      omega
  rcases b.eq_zero_or_pos with rfl|bp
  · decide
  have h := Nat.mul_le_mul_right (3^b) linear
  rw [pow_succ, mul_comm (2^b) 2, mul_assoc, ←mul_pow] at h
  change (2*b+1)*3^b ≤ 2*6^b at h
  have monotone : 6^b≤8^b := Nat.pow_le_pow_left (by decide) _
  have pos : 8≤8^b := by exact Nat.le_self_pow (by omega) 8
  rw [pow_add]
  omega

private theorem factor_pow_bound {b n : ℕ} (nn : n≠0)
    (rough : ∀ q, q.Prime → q∣n → b<q) : (b+1)^(Ω n) ≤ n := by
  have auxiliary (L : List ℕ) (bound : ∀ q∈L, b+1≤q) : (b+1)^L.length≤L.prod := by
    induction L with
    | nil => simp
    | cons k L ih =>
      simp only [List.length_cons,List.prod_cons,pow_succ]
      have rest := ih (fun q h => bound q (List.mem_cons_of_mem _ h))
      exact (Nat.mul_le_mul rest (bound k (by simp))).trans_eq (mul_comm _ _)
  calc
    (b+1)^(Ω n) = (b+1)^n.primeFactorsList.length := rfl
    _ ≤ n.primeFactorsList.prod := auxiliary _ fun q h =>
      rough q (Nat.prime_of_mem_primeFactorsList h) (Nat.dvd_of_mem_primeFactorsList h)
    _ = n := Nat.prod_primeFactorsList nn

private theorem odd_prefix_count (B : ℕ) :
    ((Icc 1 B).filter (fun p : ℕ => p.Prime ∧ p≠2)).card≤B.primeCounting := by
  rw [Nat.primeCounting,Nat.primeCounting',Nat.count_eq_card_filter_range]
  apply card_le_card
  intro p h
  obtain ⟨i,pr,_⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨mem_range.mpr (by have := (mem_Icc.mp i).2; omega),pr⟩

/-- At a permitted cutoff, the full affine window supplies a
quantitative number of surviving offsets. -/
theorem prime_budget_rough_offset_count {t B : ℕ} (ht : 8^5≤t) (B3 : 3≤B)
    (budget : B.primeCounting≤Nat.log 8 t-2) :
    let b := Nat.log 8 t-2
    let P := (Icc 1 B).filter (fun p : ℕ => p.Prime ∧ p≠2)
    (t:ℚ)/(4*(2*(b:ℚ)+1)) ≤ (fourthOffsets t (t/5-1) P).card := by
  let b := Nat.log 8 t-2
  let P := (Icc 1 B).filter (fun p : ℕ => p.Prime ∧ p≠2)
  let J := t/5-1
  have loglo : 5≤Nat.log 8 t := Nat.le_log_of_pow_le (by decide) ht
  have bpow : 8^(b+2)≤t := by
    dsimp only [b]
    rw [Nat.sub_add_cancel (by omega)]
    exact Nat.pow_log_le_self 8 (by omega)
  have pr (p : ℕ) (mem : p∈P) : p.Prime ∧ p≠2 := (mem_filter.mp mem).2
  have three : 3∈P := mem_filter.mpr ⟨mem_Icc.mpr ⟨by decide,B3⟩,by decide⟩
  have count : P.card≤b := (odd_prefix_count B).trans budget
  have erase : (P.erase 3).card≤b := (card_le_card (erase_subset _ _)).trans count
  have win : 5*(J+1)≤t := by dsimp [J]; omega
  have discrepancy := fourth_count_lower_bound win P pr three
  have hcard : (P.card:ℚ)≤b := by exact_mod_cast count
  have err : (3:ℚ)^(P.erase 3).card≤3^b := pow_le_pow_right₀ (by norm_num) erase
  have raw := (budget_le_power b).trans bpow
  have rawQ : 20*((2*(b:ℚ)+1)*3^b+2)≤t := by exact_mod_cast raw
  have near : (t:ℚ)≤5*J+9 := by exact_mod_cast (show t≤5*J+9 by dsimp [J]; omega)
  let C : ℚ := (fourthOffsets t J P).card
  have C0 : 0≤C := by dsimp [C]; positivity
  have lower : 2*(J:ℚ)≤(C+2*(3:ℚ)^(P.erase 3).card)*(2*P.card+1) :=
    (div_le_iff₀ (by positivity)).mp discrepancy
  have error : (2*(3:ℚ)^(P.erase 3).card)*(2*P.card+1)≤2*3^b*(2*(b:ℚ)+1) :=
    mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  have weight : C*(2*(P.card:ℚ)+1)≤C*(2*(b:ℚ)+1) :=
    mul_le_mul_of_nonneg_left (by linarith) C0
  change (t:ℚ)/(4*(2*(b:ℚ)+1))≤C
  apply (div_le_iff₀ (by positivity)).mpr
  nlinarith only [lower,error,weight,rawQ,near,show 32768≤(t:ℚ) by exact_mod_cast ht]

/-- Sieve through any cutoff whose prime count fits in the logarithmic
budget. The numerical size of the cutoff need not fit in that budget. -/
theorem prime_budget_rough_pair {t B : ℕ} (ho : Odd t) (ht : 8^5≤t) (B3 : 3≤B)
    (budget : B.primeCounting ≤ Nat.log 8 t-2) :
    let s := 2*t^2-1
    let F := t^2*(t^2-1)
    ∃ a, 0<a ∧ 2*a<s ∧ 2*(F%a)<a ∧
      (∀ q, q.Prime → q∣(s+2*a)*(s+2*(F/a)) → B<q) ∧
      Ω ((s+2*a)*(s+2*(F/a)))≤Nat.log (B+1) (21*t^4) := by
  let b := Nat.log 8 t-2
  let P := (Icc 1 B).filter (fun p : ℕ => p.Prime ∧ p≠2)
  let J := (2*P.card+1)*3^(P.erase 3).card+1
  have loglo : 5≤Nat.log 8 t := Nat.le_log_of_pow_le (by decide) ht
  have bpow : 8^(b+2)≤t := by
    dsimp only [b]
    rw [Nat.sub_add_cancel (by omega)]
    exact Nat.pow_log_le_self 8 (by omega)
  have pr (p : ℕ) (mem : p∈P) : p.Prime ∧ p≠2 := (mem_filter.mp mem).2
  have three : 3∈P := mem_filter.mpr ⟨mem_Icc.mpr ⟨by decide,B3⟩,by decide⟩
  have count : P.card≤b := (odd_prefix_count B).trans budget
  have erase : (P.erase 3).card≤b := (card_le_card (erase_subset _ _)).trans count
  have window : 5*(J+1)≤t := by
    have h3 : 3^(P.erase 3).card≤3^b := Nat.pow_le_pow_right (by decide) erase
    have comp : (2*P.card+1)*3^(P.erase 3).card≤(2*b+1)*3^b :=
      Nat.mul_le_mul (by omega) h3
    have h := (budget_le_power b).trans bpow
    dsimp only [J]
    omega
  have hit : (fourthOffsets t J P).Nonempty := by
    by_contra h
    have hz := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp h)
    have hlow := fourth_count_lower_bound window P pr three
    rw [hz,Nat.cast_zero,zero_add] at hlow
    have hbad := (div_le_iff₀ (by positivity)).mp hlow
    have hJ : (J:ℚ)=(2*(P.card:ℚ)+1)*3^(P.erase 3).card+1 := by
      dsimp [J]
      push_cast
      ring
    nlinarith only [hbad,hJ]
  obtain ⟨j,member⟩ := hit
  obtain ⟨rangeHit,rough⟩ := mem_filter.mp member
  have jle := (mem_Ioc.mp rangeHit).2
  obtain ⟨apos,alt,_,ar,ab,cd⟩ := registered_slope_four window ho j jle
  let s := 2*t^2-1
  let F := t^2*(t^2-1)
  let a := s/4-j
  let u := s+2*a
  let v := s+2*(F/a)
  change u=3*t^2-2-2*j at ab
  change v=6*t^2-1+8*j at cd
  have sp : 0<s := by
    dsimp [s]
    have := Nat.pow_le_pow_left (by omega : 2≤t) 2
    omega
  have unu : u≠0 := by dsimp [u]; omega
  have unv : v≠0 := by dsimp [v]; omega
  have ru (q : ℕ) (pq : q.Prime) (factor : q∣u*v) : B<q := by
    by_contra! h
    by_cases q2 : q=2
    · subst q
      have sodd : 2∣s+1 := by
        dsimp [s]
        rw [Nat.sub_add_cancel (by omega : 1≤2*t^2)]
        exact dvd_mul_right 2 _
      rcases Nat.prime_two.dvd_mul.mp factor with x|x <;> dsimp [u,v] at x <;> omega
    · have mem : q∈P := mem_filter.mpr ⟨mem_Icc.mpr ⟨pq.one_lt.le,h⟩,pq,q2⟩
      have r := rough q mem
      change ¬q∣3*t^2-2-2*j ∧ ¬q∣6*t^2-1+8*j at r
      rw [←ab,←cd] at r
      exact (pq.dvd_mul.mp factor).elim r.1 r.2
  have uv : u*v≤21*t^4 := by
    have j8 : 8*j≤t^2 := by
      have twice : 2*t≤t^2 := by
        have := Nat.mul_le_mul_right t (show 2≤t by omega)
        simpa only [pow_two,mul_comm] using this
      omega
    have uhi : u≤3*t^2 := by omega
    have vhi : v≤7*t^2 := by omega
    calc
      _ ≤ (3*t^2)*(7*t^2) := Nat.mul_le_mul uhi vhi
      _ = _ := by ring
  refine ⟨a,apos,alt,ar,ru,?_⟩
  exact Nat.le_log_of_pow_le (by omega) ((factor_pow_bound (Nat.mul_ne_zero unu unv) ru).trans uv)

/-- The elementary cutoff follows without any estimate on prime density. -/
theorem logarithmic_rough_pair {t : ℕ} (ho : Odd t) (ht : 8^5≤t) :
    let B := Nat.log 8 t-2
    let s := 2*t^2-1
    let F := t^2*(t^2-1)
    ∃ a, 0<a ∧ 2*a<s ∧ 2*(F%a)<a ∧
      (∀ q, q.Prime → q∣(s+2*a)*(s+2*(F/a)) → B<q) ∧
      Ω ((s+2*a)*(s+2*(F/a)))≤Nat.log (B+1) (21*t^4) := by
  let B := Nat.log 8 t-2
  have loglo : 5≤Nat.log 8 t := Nat.le_log_of_pow_le (by decide) ht
  have B3 : 3≤B := by dsimp [B]; omega
  apply prime_budget_rough_pair ho ht B3
  change B.primeCounting≤B
  rw [Nat.primeCounting,Nat.primeCounting',Nat.count_eq_card_filter_range]
  have sub : ((range (B+1)).filter Nat.Prime)⊆(range (B+1)).erase 0 := by
    intro p h
    exact mem_erase.mpr ⟨(mem_filter.mp h).2.ne_zero,(mem_filter.mp h).1⟩
  exact (card_le_card sub).trans (by simp)

#print axioms prime_budget_rough_offset_count
#print axioms prime_budget_rough_pair
#print axioms logarithmic_rough_pair

end Erdos470PrimePairs.Sieve
