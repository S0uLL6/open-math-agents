import SeedBudget.SeedDescent

/-! Short certificates for the three residue sieves of the registered
ancestors. These reproduce their conclusions directly in the residual forest. -/
namespace Erdos1052SeedBudget

open Finset

private def forbidden : Finset ℕ := {5,7,11,13,23,31}

private def certifiedPrimes : Finset ℕ := {5,7,11,13,17,19,23,29,31,41,43,59,61,83,97,131,137,139,151,163,179,193,199,227,241,251,257,307,347,353,379,439,449,467,499,547,571,587,619,643,683,877,883,967,977,1033,1049,1097,1193,1217,1259,1279,1511,1549,1553,1579,1627,1699,1753,1777,1811,1889,2203,2273,2557,2731,2833,3049,3769,4643,5113,5297,5801,6043,6563,7537,11953,12391,13499,15073,15107,21569,24781,26959,30841,43691,59393,60427,61681,64067,65537,75041,137089,161753,174763,238451,252169,274177,290657,297371,340337,504337,647011,666427,858001,1681003,3350209,6700417,7327657,15790321}

set_option maxHeartbeats 2000000 in
private theorem prime_certified {q : ℕ} (h : q∈certifiedPrimes) : q.Prime := by
  simp only [certifiedPrimes,mem_insert,mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num

private def badTail (p : ℕ) : List ℕ → Bool
  | [] => decide (p∈forbidden)
  | q::qs => decide (q∈certifiedPrimes ∧ 3<q ∧ q∣p+1) && badTail q qs

private def pathTable : ℕ → List ℕ
  | 2 | 10 | 14 | 18 | 22 | 26 | 34 | 38 | 46 | 62 | 74 | 82 | 86 | 94 | 106 | 118 | 122 | 134 | 142 | 146 => [5]
  | 5 | 25 | 35 | 45 | 55 | 65 | 85 | 95 | 115 | 155 => [11]
  | 7 | 77 | 91 | 119 | 133 | 147 => [43,11]
  | 8 | 56 | 152 => [257,43,11]
  | 9 | 27 | 63 => [19,5]
  | 11 | 33 | 121 | 143 => [683,19,5]
  | 12 => [241,11]
  | 13 | 39 => [2731,683,19,5]
  | 16 | 80 => [65537,11]
  | 17 => [43691,11]
  | 19 => [174763,43691,11]
  | 20 => [61681,30841,7]
  | 24 => [97,7]
  | 28 => [15790321,5801,967,11]
  | 29 => [59,5]
  | 32 => [6700417,3350209,5]
  | 37 => [1777,7]
  | 41 | 123 => [83,7]
  | 44 => [353,59,5]
  | 48 => [193,97,7]
  | 51 => [307,7]
  | 52 => [858001,19,5]
  | 57 => [571,11]
  | 59 => [2833,13]
  | 64 => [274177,137089,5]
  | 67 => [7327657,13]
  | 69 => [139,5]
  | 73 => [1753,877,439,5]
  | 76 => [1217,7]
  | 83 => [499,5]
  | 89 => [179,5]
  | 97 => [1553,7]
  | 107 => [643,7]
  | 112 => [449,5]
  | 113 => [227,19,5]
  | 116 => [59393,19,5]
  | 124 => [290657,251,7]
  | 129 => [1033,11]
  | 131 => [1049,5]
  | 137 => [1097,61,31]
  | 141 => [1681003,13]
  | 149 => [1193,199,5]
  | 157 => [15073,7537,3769,5]
  | 159 => [6043,1511,7]
  | 173 => [347,29,5]
  | 181 => [1811,151,19,5]
  | 193 => [6563,547,137,23]
  | 211 => [4643,43,11]
  | 213 => [5113,2557,1279,5]
  | 227 => [297371,24781,12391,1549,5]
  | 233 => [467,13]
  | 236 => [1889,5]
  | 237 => [647011,161753,26959,5]
  | 239 => [340337,131,11]
  | 244 => [977,163,41,7]
  | 251 => [238451,31]
  | 263 => [1579,5]
  | 268 => [75041,11]
  | 271 => [1627,11]
  | 283 => [1699,5]
  | 284 => [2273,379,5]
  | 293 => [587,7]
  | 309 => [619,5]
  | 311 => [64067,19,5]
  | 316 => [504337,252169,5]
  | 327 => [666427,7]
  | 331 => [5297,883,13]
  | 332 => [11953,43,11]
  | 337 => [21569,5]
  | 367 => [2203,19,5]
  | 373 => [60427,15107,1259,5]
  | 381 => [3049,5]
  | 397 => [13499,5]
  | _ => []

private def certificateWorks (d : ℕ) : Bool :=
  if d=68 then decide (17^2∣2^d+1)
  else match pathTable d with
    | [] => false
    | q::qs => decide (q∈certifiedPrimes ∧ 3<q ∧ q∣2^d+1) && badTail q qs

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem sieve_table :
    (∀ d∈({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ), certificateWorks d=true) ∧
    (∀ d∈({2, 8, 16} : Finset ℕ), certificateWorks d=true) ∧
    (∀ d∈({5, 7, 9, 11, 13, 17, 19, 41, 44, 73, 89, 107, 113, 129, 137, 159, 173, 181, 193, 211,
        213, 227, 233, 236, 237, 239, 244, 251, 263, 268, 271, 283, 284, 293, 309, 311, 316, 327,
        331, 332, 337, 367, 373, 381, 397} : Finset ℕ), certificateWorks d=true) := by decide +kernel

private theorem badTail_excludes {Q : Finset ℕ}
    (absent : ∀ p∈Q, p∉forbidden)
    (down : ∀ p∈Q, ∀ q : ℕ, q.Prime → 3<q → q∣p+1 → q∈Q)
    {p : ℕ} (hm : p∈Q) (qs : List ℕ) : badTail p qs=true → False := by
  induction qs generalizing p with
  | nil => simpa [badTail] using absent p hm
  | cons q qs ih =>
    simp only [badTail,Bool.and_eq_true,decide_eq_true_eq]
    rintro ⟨⟨pr,large,div⟩,tail⟩
    exact ih (down p hm q (prime_certified pr) large div) tail

/-- Every actual unitary perfect number with sole repeated odd prime 3 at
exponent 19 satisfies all three registered sieves. -/
theorem registered_of_unitary {n : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (exp : n.factorization 3=19) :
    RegisteredNumber n := by
  let Q := residualSupport n
  let a := padicValNat 2 n
  obtain ⟨pr,ex,bal⟩ := registered_support_balance perfect rep exp
  have coord := (balance_coordinates pr (fun h => ex 3 h (by decide)) bal).2
  have absent (p : ℕ) (h : p∈Q) : p∉forbidden := by
    intro hit
    have absent' := ex p h
    simp only [forbidden,mem_insert,mem_singleton] at hit
    rcases hit with rfl|rfl|rfl|rfl|rfl|rfl <;> exact absent' (by decide)
  have root (p : ℕ) (pp : p.Prime) (big : 3<p) (dv : p∣2^a+1) : p∈Q := by
    have eq := coord p (by omega) (by omega)
    have pos := pp.factorization_pos_of_dvd (Nat.succ_ne_zero _) dv
    by_contra bad
    change p∉residualSupport n at bad
    rw [if_neg bad] at eq
    change 0<(2^(padicValNat 2 n)+1).factorization p at pos
    omega
  have down (p : ℕ) (hm : p∈Q) (q : ℕ) (qp : q.Prime) (big : 3<q) (dv : q∣p+1) : q∈Q := by
    have eq := coord q (by omega) (by omega)
    have pos := qp.factorization_pos_of_dvd (Nat.succ_ne_zero _) dv
    have le := single_le_sum (f:=fun p : ℕ => (p+1).factorization q) (fun _ _ => Nat.zero_le _) hm
    by_contra bad
    change q∉residualSupport n at bad
    rw [if_neg bad] at eq
    have tot : 1≤∑ x∈residualSupport n,(x+1).factorization q := pos.trans_le le
    omega
  have kill (d : ℕ) (test : certificateWorks d=true) : a%(2*d)≠d := by
    intro mod
    have div : 2^d+1∣2^a+1 := by
      let z := a/(2*d)
      apply seed_div (w:=2*z+1) (by exact ⟨z,by omega⟩)
      have eq := Nat.mod_add_div a (2*d)
      rw [mod] at eq
      change d+2*d*z=a at eq
      rw [←eq]; ring
    by_cases spec : d=68
    · subst d
      have sq : 17^2∣2^a+1 := (show 17^2∣2^68+1 by decide +kernel).trans div
      have two := (Nat.Prime.pow_dvd_iff_le_factorization (by decide : Nat.Prime 17)
        (Nat.succ_ne_zero _)).mp sq
      have eq := coord 17 (by decide) (by decide)
      change 2≤(2^(padicValNat 2 n)+1).factorization 17 at two
      split at eq <;> omega
    · simp only [certificateWorks,if_neg spec] at test
      cases h : pathTable d with
      | nil => simp [h] at test
      | cons q qs =>
        simp only [h,Bool.and_eq_true,decide_eq_true_eq] at test
        obtain ⟨⟨qp,qbig,qd⟩,tail⟩ := test
        exact badTail_excludes absent down (root q (prime_certified qp) qbig (qd.trans div)) qs tail
  exact ⟨perfect,rep,exp,fun d h => kill d (sieve_table.1 d h),
    fun d h => kill d (sieve_table.2.1 d h),fun d h => kill d (sieve_table.2.2 d h)⟩

end Erdos1052SeedBudget
