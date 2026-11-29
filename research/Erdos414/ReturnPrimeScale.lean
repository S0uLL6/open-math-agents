module

public import ReturnDensity

@[expose] public section

open Finset Filter Function

namespace Erdos414.OrbitWidth

private theorem prime_scale : ∃ N C : ℕ, ∀ n m : ℕ, N≤n → 2^m≤n → m*n.primeCounting≤C*n := by
  have l2 : 0<Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨C,round⟩ := exists_nat_ge ((Real.log 4+1)/Real.log 2)
  have coeff : Real.log 4+1≤C*Real.log 2 := (div_le_iff₀ l2).mp round
  have cast : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  obtain ⟨N,upper⟩ := eventually_atTop.mp (cast.eventually
    (Chebyshev.eventually_primeCounting_le (ε:=1) (by norm_num)))
  refine ⟨max N 2,C,?_⟩
  intro n m beyond powers
  have big := (le_max_right N 2).trans beyond
  have hn : (1:ℝ)<n := by exact_mod_cast (show 1<n by omega)
  have lp := Real.log_pos hn
  have cheb : (n.primeCounting:ℝ)≤(Real.log 4+1)*n/Real.log n := by
    simpa using upper n ((le_max_left N 2).trans beyond)
  have lg : (m:ℝ)*Real.log 2 ≤ Real.log n := by
    have realPow : (2:ℝ)^m≤n := by exact_mod_cast powers
    simpa only [Real.log_pow] using Real.log_le_log (by positivity) realPow
  have numer : (m:ℝ)*(Real.log 4+1)≤C*Real.log n := calc
    _ ≤ m*(C*Real.log 2) := mul_le_mul_of_nonneg_left coeff (by positivity)
    _ = C*(m*Real.log 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left lg (by positivity)
  have result : (m:ℝ)*n.primeCounting≤(C:ℝ)*n := calc
    _ ≤ m*((Real.log 4+1)*n/Real.log n) := mul_le_mul_of_nonneg_left cheb (by positivity)
    _ = (m*(Real.log 4+1)*n)/Real.log n := by ring
    _ ≤ _ := by
      apply (div_le_iff₀ lp).mpr
      calc
        _ ≤ (C*Real.log n)*n := mul_le_mul_of_nonneg_right numer (by positivity)
        _ = _ := by ring
  exact_mod_cast result

private theorem all_square_denominators (X K : ℕ) : ∑ i∈range K, X/(i+1)^2 ≤ 2*X := by
  cases K with
  | zero => simp
  | succ K =>
    rw [sum_range_succ']
    simp only [zero_add,one_pow,Nat.div_one]
    have h := tail_square_bound X 1 K (by decide)
    have rest : (∑ i∈range K, X/(i+1+1)^2)≤X := by
      simpa only [Nat.add_comm 1 _,Nat.div_one] using (Nat.le_add_right _ _).trans h
    omega

/-- A dyadic sieve for the arithmetic sources which can start a nonreturning
excursion: their number through X is bounded by a constant times X/(1+log₂ X). -/
theorem logarithmic_source_saving :
    ∃ N C : ℕ, ∀ X : ℕ, N≤X → dyadicLevels X*(returnSourcesBelow X).card≤C*X := by
  obtain ⟨N,C,primes⟩ := prime_scale
  refine ⟨2^(3*(N+3)),4*(2*C+2),?_⟩
  intro X large
  let L := Nat.log 2 X
  let m := L/3
  have height : 3*(N+3)≤L := Nat.le_log_of_pow_le (by decide) large
  have positive : 0<m := by dsimp [m]; omega
  have limit : m≤2^m := m.lt_two_pow_self.le
  have ss : 2^m*m^2≤X := calc
    _ ≤ 2^m*(2^m)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left limit _)
    _ = 2^(3*m) := by rw [←pow_succ',←pow_mul,Nat.mul_comm m 3]
    _ ≤ 2^L := Nat.pow_le_pow_right (by decide) (by dsimp [m]; omega)
    _ ≤ X := Nat.pow_log_le_self 2 (by have p : 0<2^(3*(N+3)) := Nat.pow_pos (by decide); omega)
  have dense (i : ℕ) (hin : i∈range m) :
      m*(X/(i+1)^2).primeCounting≤C*(X/(i+1)^2) := by
    have low := mem_range.mp hin
    have dpos : 0<(i+1)^2 := Nat.pow_pos (Nat.succ_pos i)
    have denom := Nat.pow_le_pow_left (show i+1≤m by omega) 2
    have atScale : 2^m≤X/(i+1)^2 :=
      (Nat.le_div_iff_mul_le dpos).mpr ((Nat.mul_le_mul_left (2^m) denom).trans ss)
    exact primes _ _ ((show N≤m by dsimp [m]; omega).trans (limit.trans atScale)) atScale
  have small : m*(∑ i∈range m, (X/(i+1)^2).primeCounting)≤2*C*X := calc
    _ = _ := mul_sum ..
    _ ≤ ∑ i∈range m, C*(X/(i+1)^2) := sum_le_sum dense
    _ = C*(∑ i∈range m, X/(i+1)^2) := (mul_sum ..).symm
    _ ≤ C*(2*X) := Nat.mul_le_mul_left _ (all_square_denominators ..)
    _ = _ := by ring
  have root : m≤X.sqrt := Nat.le_sqrt'.mpr
    ((Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide : 0<2))).trans ss)
  have rootTerm := (Nat.mul_le_mul_right X.sqrt root).trans (Nat.sqrt_le X)
  have tail := Nat.mul_div_le X m
  have total : m*(returnSourcesBelow X).card≤(2*C+2)*X := calc
    _ ≤ m*(X.sqrt+(∑ i∈range m, (X/(i+1)^2).primeCounting)+X/m) :=
      Nat.mul_le_mul_left m (source_count_split X m positive)
    _ = m*X.sqrt + m*(∑ i∈range m, (X/(i+1)^2).primeCounting) + m*(X/m) := by simp only [Nat.mul_add]
    _ ≤ X+2*C*X+X := Nat.add_le_add (Nat.add_le_add rootTerm small) tail
    _ = _ := by ring
  have scale : dyadicLevels X≤4*m := by change L+1≤4*(L/3); omega
  exact (Nat.mul_le_mul_right _ scale).trans (by
    rw [Nat.mul_assoc 4 m,Nat.mul_assoc 4 (2*C+2)]
    exact Nat.mul_le_mul_left 4 total)

theorem logarithmic_paired_seed_saving :
    ∃ N C : ℕ, ∀ X : ℕ, N≤X → dyadicLevels X*(pairedSeedsBelow X).card≤C*X := by
  obtain ⟨N,C,source⟩ := logarithmic_source_saving
  refine ⟨N,C,?_⟩
  intro X high
  exact (Nat.mul_le_mul_left _ ((card_filter_le ..).trans card_image_le)).trans (source X high)

/-- No case of the primality family gets lost to a collision with another p. -/
theorem odd_primes_in_paired_tests (X : ℕ) :
    X.primeCounting≤(pairedSeedsBelow (4*X+6)).card+1 := by
  have subset : (X.primesLE.erase 2).card≤(pairedSeedsBelow (4*X+6)).card := by
    apply card_le_card_of_injOn (fun p : ℕ => 4*p+6)
    · intro p member
      obtain ⟨ne,rest⟩ := mem_erase.mp member
      obtain ⟨bound,prime⟩ := Nat.mem_primesLE.mp rest
      have odd : p%2=1 := Nat.odd_iff.mp (prime.odd_of_ne_two ne)
      obtain ⟨gate,eq⟩ := odd_prime_source prime odd
      exact mem_paired_seeds.mpr ⟨by change 4*p+6≤4*X+6; omega,4*p,by have := prime.pos; omega,gate,eq⟩
    · intro x _ y _ eq
      dsimp at eq
      omega
  have covered : X.primesLE⊆insert 2 (X.primesLE.erase 2) := by
    intro p mem
    by_cases e : p=2
    · simp [e]
    · exact mem_insert_of_mem (mem_erase.mpr ⟨e,mem⟩)
  have all := (card_le_card covered).trans (card_insert_le ..)
  rw [Nat.primesLE_card_eq_primeCounting] at all
  omega

private theorem double_linear_le_pow (k : ℕ) (large : 3≤k) : 2*k+2≤2^k := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le large
  induction r with
  | zero => decide
  | succ r ih =>
    rw [show 3+(r+1)=3+r+1 by omega,pow_succ]
    omega

/-- An integer version of the lower Chebyshev estimate sufficient to compare
the number of the candidate seeds with X/log X in the opposite direction. -/
theorem explicit_prime_lower (n : ℕ) (large : 6≤n) :
    n≤2*dyadicLevels n*n.primeCounting := by
  have npos : (1:ℝ)<n := by exact_mod_cast (show 1<n by omega)
  have lp := Real.log_pos npos
  have l2 : 0<Real.log 2 := Real.log_pos (by norm_num)
  have low := (div_le_iff₀ lp).mp (Chebyshev.pi_ge n)
  have natural : n+1≤2^(n/2) := by have h := double_linear_le_pow (n/2) (by omega); omega
  have realPow : (n:ℝ)+1 ≤ (2:ℝ)^(n/2) := by exact_mod_cast natural
  have upper : Real.log ((n:ℝ)+1)≤((n/2:ℕ):ℝ)*Real.log 2 := by
    simpa only [Real.log_pow] using Real.log_le_log (by positivity) realPow
  have half : (2:ℝ)*((n/2:ℕ):ℝ)≤n := by exact_mod_cast (show 2*(n/2)≤n by omega)
  have halfLog := mul_le_mul_of_nonneg_right half l2.le
  have finite : (n:ℝ)≤(2:ℝ)^(dyadicLevels n) := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1<2) n).le
  have logUpper : Real.log n≤(dyadicLevels n:ℝ)*Real.log 2 := by
    simpa only [Real.log_pow] using Real.log_le_log (by positivity) finite
  have lpMax := mul_le_mul_of_nonneg_left logUpper (show 0≤(n.primeCounting:ℝ) by positivity)
  have final : (n:ℝ)*Real.log 2≤(2*(dyadicLevels n:ℝ)*(n.primeCounting:ℝ))*Real.log 2 := by nlinarith
  exact_mod_cast (le_of_mul_le_mul_right final l2)

theorem paired_seeds_monotone {X Y : ℕ} (le : X≤Y) : pairedSeedsBelow X⊆pairedSeedsBelow Y := by
  intro z hz
  obtain ⟨limit,ht⟩ := mem_paired_seeds.mp hz
  exact mem_paired_seeds.mpr ⟨limit.trans le,ht⟩

/-- A uniform effective lower bound for the whole preselected arithmetic family.
The tests actually visited by orbit 1 can be fewer. -/
theorem logarithmic_paired_seed_lower (X : ℕ) (large : 42≤X) :
    X≤20*dyadicLevels X*(pairedSeedsBelow X).card := by
  let n := (X-6)/4
  have high : 9≤n := by dsimp [n]; omega
  have window : 4*n+6≤X := by dsimp [n]; omega
  have size : X≤5*n := by dsimp [n]; omega
  have mono := card_le_card (paired_seeds_monotone window)
  have lift := odd_primes_in_paired_tests n
  have atLeast : 0<(pairedSeedsBelow X).card := by
    apply card_pos.mpr
    obtain ⟨gate,eq⟩ := odd_prime_source (p:=3) (by decide) (by decide)
    exact ⟨18,mem_paired_seeds.mpr ⟨by omega,12,by decide,gate,eq⟩⟩
  have count : n.primeCounting≤2*(pairedSeedsBelow X).card := by omega
  have levels : dyadicLevels n≤dyadicLevels X := Nat.succ_le_succ (Nat.log_mono_right (by omega))
  calc
    X ≤ 5*n := size
    _ ≤ 5*(2*dyadicLevels n*n.primeCounting) := Nat.mul_le_mul_left 5 (explicit_prime_lower n (by omega))
    _ ≤ 5*((2*dyadicLevels X)*(2*(pairedSeedsBelow X).card)) :=
      Nat.mul_le_mul_left 5 (Nat.mul_le_mul (Nat.mul_le_mul_left 2 levels) count)
    _ = _ := by ring

#print axioms explicit_prime_lower
#print axioms logarithmic_paired_seed_lower
#print axioms logarithmic_source_saving
#print axioms logarithmic_paired_seed_saving
#print axioms odd_primes_in_paired_tests

end Erdos414.OrbitWidth
