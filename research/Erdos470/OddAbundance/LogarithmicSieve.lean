module

public import FourthSieve
public import Mathlib.Data.Nat.Log
public import Mathlib.NumberTheory.ArithmeticFunction.Misc

@[expose] public section
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Omega

namespace Erdos470PrimePairs.Sieve

private theorem budget_le_power (b : ℕ) :
    5*((2*b+1)*3^b+2) ≤ 8^(b+2) := by
  have linear : 2*b+1≤2^(b+1) := by
    induction b with
    | zero => decide
    | succ b ih =>
      rw [pow_succ]
      omega
  have h := Nat.mul_le_mul_right (3^b) linear
  rw [pow_succ, mul_comm (2^b) 2, mul_assoc, ←mul_pow] at h
  change (2*b+1)*3^b ≤ 2*6^b at h
  have monotone : 6^b≤8^b := Nat.pow_le_pow_left (by decide) _
  have pos : 0<8^b := by positivity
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

/-- The roughness cutoff grows with the input. The combined two entries have
at most logarithmically many prime factors in this growing base. -/
theorem logarithmic_rough_pair {t : ℕ} (ho : Odd t) (ht : 8^5≤t) :
    let B := Nat.log 8 t-2
    let s := 2*t^2-1
    let F := t^2*(t^2-1)
    ∃ a, 0<a ∧ 2*a<s ∧ 2*(F%a)<a ∧
      (∀ q, q.Prime → q∣(s+2*a)*(s+2*(F/a)) → B<q) ∧
      Ω ((s+2*a)*(s+2*(F/a)))≤Nat.log (B+1) (21*t^4) := by
  let B := Nat.log 8 t-2
  let P := (Icc 1 B).filter (fun p : ℕ => p.Prime ∧ p≠2)
  let J := (2*P.card+1)*3^(P.erase 3).card+1
  have loglo : 5≤Nat.log 8 t := Nat.le_log_of_pow_le (by decide) ht
  have B3 : 3≤B := by dsimp [B]; omega
  have Bpow : 8^(B+2)≤t := by
    dsimp only [B]
    rw [Nat.sub_add_cancel (by omega)]
    exact Nat.pow_log_le_self 8 (by omega)
  have pr (p : ℕ) (mem : p∈P) : p.Prime ∧ p≠2 := (mem_filter.mp mem).2
  have three : 3∈P := mem_filter.mpr ⟨mem_Icc.mpr ⟨by decide,B3⟩,by decide⟩
  have count : P.card≤B := by
    have c := card_le_card (filter_subset (fun p : ℕ => p.Prime ∧ p≠2) (Icc 1 B))
    simpa only [Nat.card_Icc,Nat.add_sub_cancel] using c
  have erase : (P.erase 3).card≤B := (card_le_card (erase_subset _ _)).trans count
  have window : 5*(J+1)≤t := by
    have h3 : 3^(P.erase 3).card≤3^B := Nat.pow_le_pow_right (by decide) erase
    have comp : (2*P.card+1)*3^(P.erase 3).card≤(2*B+1)*3^B :=
      Nat.mul_le_mul (by omega) h3
    have h := (budget_le_power B).trans Bpow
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

#print axioms logarithmic_rough_pair

end Erdos470PrimePairs.Sieve
