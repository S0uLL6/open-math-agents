module

public import FactorCount
public import FactorialResidues
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum.Prime

public section

namespace Erdos373FactorCount

private def oddPrimes : List ℕ := [19,17,13,11,7,5,3]

private def possible (n : ℕ) : Bool :=
  let m := n*(n-1)
  decide (10000000 < n) && decide (8192 ∣ m) &&
    oddPrimes.all (fun p => decide (p ∣ m → p.factorial ∣ m))

private def covered (n : ℕ) : Bool := !(possible n) || (n == 132890625)

private def safe (x : ℕ) : Bool := covered x && covered (x+1)

/-- Enumerate multiplicities for each permitted prime up to the remaining factor count. -/
private def covers : List ℕ → ℕ → ℕ → Bool
  | [], _, x => safe x
  | _ :: _, 0, x => safe x
  | p :: ps, b+1, x =>
    (List.range (b+2)).all (fun j => covers ps (b+1-j) (x*p^j))

private theorem peel (p : ℕ) (l : List ℕ) :
    l.prod = p ^ l.count p * (l.filter (fun a => a != p)).prod ∧
    l.length = l.count p + (l.filter (fun a => a != p)).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases h : a = p
    · subst a
      simp [pow_succ, Nat.mul_comm, Nat.mul_assoc, ih.1, ih.2]
      omega
    · simp [h, Nat.mul_left_comm, ih.1, ih.2, Nat.add_comm, Nat.add_left_comm]

private theorem covers_sound (ps factors : List ℕ) (b x : ℕ)
    (hc : covers ps b x = true) (hsize : factors.length ≤ b)
    (hallowed : ∀ p ∈ factors, p ∈ ps) : safe (x * factors.prod) = true := by
  induction ps generalizing factors b x with
  | nil =>
    have hf : factors = [] := by
      cases factors with
      | nil => rfl
      | cons a fs => exact (List.not_mem_nil (hallowed a List.mem_cons_self)).elim
    simpa [hf, covers] using hc
  | cons p ps ih =>
    cases b with
    | zero =>
      have hf : factors = [] := List.length_eq_zero_iff.mp (by omega)
      simpa [hf, covers] using hc
    | succ b =>
      obtain ⟨hprod, hlen⟩ := peel p factors
      have hj : factors.count p ∈ List.range (b+2) := List.mem_range.mpr (by omega)
      have hit := List.all_eq_true.mp hc (factors.count p) hj
      have hsubset : ∀ a ∈ factors.filter (fun a => a != p), a ∈ ps := by
        intro a ha
        obtain ⟨ham, hne⟩ := List.mem_filter.mp ha
        rcases List.mem_cons.mp (hallowed a ham) with h | h
        · simp [h] at hne
        · exact h
      have verified := ih _ _ _ hit (by omega) hsubset
      simpa [hprod, Nat.mul_assoc] using verified

private theorem possible_of_hypotheses {n : ℕ} (hn : 10000000 < n) (h8192 : 8192 ∣ n*(n-1))
    (hfac : ∀ q : ℕ, q.Prime → q ∣ n*(n-1) → q.factorial ∣ n*(n-1)) : possible n = true := by
  have primes : ∀ p ∈ oddPrimes, Nat.Prime p := by decide
  simp only [possible, decide_eq_true hn, decide_eq_true h8192, Bool.true_and]
  exact List.all_eq_true.mpr (fun p hp => decide_eq_true (hfac p (primes p hp)))

private theorem exceptional_impossible {n : ℕ}
    (hfac : ∀ q : ℕ, q.Prime → q ∣ n*(n-1) → q.factorial ∣ n*(n-1)) :
    n ≠ 132890625 := by
  rintro rfl
  have hp : Nat.Prime 8111 := by norm_num
  have hd : 8111 ∣ (132890625 : ℕ)*(132890625-1) := by decide +kernel
  have hbad : ¬ (19:ℕ).factorial ∣ 132890625*(132890625-1) := by decide +kernel
  exact hbad ((Nat.factorial_dvd_factorial (by decide : 19 ≤ 8111)).trans (hfac 8111 hp hd))

private theorem even_side_count {n m : ℕ} (hn : 10000000 < n)
    (hside : m = n ∨ m = n-1) (he : 2 ∣ m) (h8192 : 8192 ∣ n*(n-1)) :
    14 ≤ ArithmeticFunction.cardFactors m := by
  have hd : 8192 ∣ m := by
    rcases hside with h | h
    · rw [h] at he ⊢
      have hodd : ¬ 2 ∣ n-1 := by omega
      exact ((Nat.prime_two.coprime_iff_not_dvd.mpr hodd).pow_left 13).dvd_of_dvd_mul_right h8192
    · rw [h] at he ⊢
      have hodd : ¬ 2 ∣ n := by omega
      exact ((Nat.prime_two.coprime_iff_not_dvd.mpr hodd).pow_left 13).dvd_of_dvd_mul_left h8192
  obtain ⟨k, hk⟩ := hd
  have hk2 : 1 < k := by rcases hside with h | h <;> omega
  rw [hk, ArithmeticFunction.cardFactors_mul (by decide) (by omega),
    show (8192:ℕ) = 2^13 by decide, ArithmeticFunction.cardFactors_apply_prime_pow Nat.prime_two]
  have h := ArithmeticFunction.cardFactors_pos_iff_one_lt.mpr hk2
  omega

private theorem split_cover {p b x : ℕ} {ps : List ℕ}
    (cert : ∀ j : Fin (b+2), covers ps (b+1-j.val) (x*p^j.val) = true) :
    covers (p :: ps) (b+1) x = true :=
  List.all_eq_true.mpr (fun j hj => cert ⟨j,List.mem_range.mp hj⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem verified : covers oddPrimes 13 1 = true := by
  unfold oddPrimes
  apply split_cover
  intro j
  fin_cases j <;> first
    | apply split_cover
      intro k
      fin_cases k <;> first
        | apply split_cover
          intro u
          fin_cases u <;> decide +kernel
        | decide +kernel
    | decide +kernel

/-- Under the registered numerical hypotheses, each neighbor contains at least
fourteen prime factors counted with multiplicity. -/
theorem fourteen_each_side {n : ℕ} (hn : 10000000 < n) (h8192 : 8192 ∣ n*(n-1))
    (hfac : ∀ q : ℕ, q.Prime → q ∣ n*(n-1) → q.factorial ∣ n*(n-1)) :
    14 ≤ ArithmeticFunction.cardFactors n ∧ 14 ≤ ArithmeticFunction.cardFactors (n-1) := by
  have each (m : ℕ) (hside : m = n ∨ m = n-1) : 14 ≤ ArithmeticFunction.cardFactors m := by
    by_cases he : 2 ∣ m
    · exact even_side_count hn hside he h8192
    by_contra! hc
    have hm : 1 < m := by rcases hside with h | h <;> omega
    obtain ⟨p, hp, hp_mem, hplist, hmp, hfacp, hbound⟩ :=
      largest_prime_of_factor_count hm hside hfac (by omega : ArithmeticFunction.cardFactors m ≤ 13)
    have pcheck : ∀ j : Fin 53, j.val.Prime → j.val.factorial ≤ j.val^13*(j.val^13+1) →
        j.val ≤ 31 := by decide +kernel
    have h31 : p ≤ 31 := pcheck ⟨p,by omega⟩ hp hfacp
    have hp23 : p < 23 := by
      by_contra! h
      have hd := Nat.dvd_of_mem_primeFactors hp_mem
      have hdM : p ∣ n*(n-1) := by
        rcases hside with hh | hh
        · exact dvd_mul_of_dvd_left (hh ▸ hd) _
        · exact dvd_mul_of_dvd_right (hh ▸ hd) _
      have hgap := known_factorial23_gap ((Nat.factorial_dvd_factorial h).trans (hfac p hp hdM))
      have hupper := hmp.trans (Nat.pow_le_pow_left h31 13)
      rcases hside with hh | hh <;> omega
    have subset (q : ℕ) (hq : q ∈ m.primeFactorsList) : q ∈ oddPrimes := by
      have hq23 := (hplist q hq).trans_lt hp23
      have hprime := Nat.prime_of_mem_primeFactorsList hq
      have hq2 : q ≠ 2 := fun eq => he (eq ▸ Nat.dvd_of_mem_primeFactorsList hq)
      have table : ∀ j : Fin 23, j.val.Prime → j.val ≠ 2 → j.val ∈ oddPrimes := by decide
      exact table ⟨q,by omega⟩ hprime hq2
    have ht := covers_sound oddPrimes m.primeFactorsList 13 1 verified
      (show m.primeFactorsList.length ≤ 13 by change ArithmeticFunction.cardFactors m ≤ 13; omega) subset
    rw [Nat.prod_primeFactorsList (by omega : m ≠ 0), Nat.one_mul] at ht
    have hpossible := possible_of_hypotheses hn h8192 hfac
    have hex := exceptional_impossible hfac
    have hr : covered n = false := by simp [covered, hpossible, hex]
    rcases hside with hh | hh
    · rw [hh] at ht
      simp [safe, hr] at ht
    · rw [hh] at ht
      simp [safe, hr, show n-1+1 = n by omega] at ht
  exact ⟨each n (Or.inl rfl), each (n-1) (Or.inr rfl)⟩

end Erdos373FactorCount
