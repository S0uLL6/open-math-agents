import SeedBudget.RayDecomposition

namespace Erdos1052SeedBudget

open Finset

/-- A nontrivial odd prime divisor of the seed has exponent one and
cannot be supplied by any residual successor. -/
private theorem seed_root_info {n q : ℕ} (hn : RegisteredNumber n) (qp : q.Prime) (n3 : q ≠ 3)
    (root : q ∣ 2^(padicValNat 2 n)+1) :
    q ∈ residualSupport n ∧ (2^(padicValNat 2 n)+1).factorization q ≤ 1 ∧
    ∀ p ∈ residualSupport n, ¬ q ∣ p+1 := by
  obtain ⟨pr,absent,bal⟩ := registered_support_balance hn.1 hn.2.1 hn.2.2.1
  have age := card_two_budget pr (fun h => absent 2 h (by decide)) bal
  have even : 2 ∣ 2^(padicValNat 2 n) := dvd_pow_self 2 (by omega)
  have n2 : q ≠ 2 := by rintro rfl; omega
  obtain ⟨_,coords⟩ := balance_coordinates pr (fun h => absent 3 h (by decide)) bal
  have val := coords q n2 n3
  have pos := qp.factorization_pos_of_dvd (by positivity) root
  have qm : q ∈ residualSupport n := by by_contra no; rw [if_neg no] at val; omega
  rw [if_pos qm] at val
  refine ⟨qm,by omega,?_⟩
  intro p pm dv
  have paid := qp.factorization_pos_of_dvd (Nat.succ_ne_zero p) dv
  have lim := single_le_sum (f := fun r : ℕ => (r+1).factorization q) (fun _ _ => Nat.zero_le _) pm
  have plus : 1 ≤ ∑ r ∈ residualSupport n, (r+1).factorization q := paid.trans_le lim
  omega

/-- If the limiting forest contains only finitely many Mersenne primes,
all integers dividing the seeds in every recurring finite window have one
common size bound. The finite set of parentless primes is the only possible
source of their prime factors other than 3. -/
theorem bounded_recurring_seed_divisors {Q E : Set ℕ} (forest : InfiniteResidualForest Q)
    (hm : (MersenneVertices Q).Finite) :
    ∃ B : ℕ, ∀ m : ℕ, RecurringWith (fun n => m ∣ 2^(padicValNat 2 n)+1) Q E → m ≤ B := by
  classical
  have finite := finite_parentless_primes forest hm
  let F := insert 3 finite.toFinset
  let v := fun q : ℕ => if q=3 then 3^14 else max 1 q
  refine ⟨∏ q ∈ F,v q,?_⟩
  intro m recur
  obtain ⟨n,hn,dv,_,_⟩ := recur 0 0
  have nz : m ≠ 0 := by rintro rfl; simp at dv
  have fac := (Nat.factorization_le_iff_dvd nz (by positivity)).mpr dv
  have row (q : ℕ) (h : q ∈ m.primeFactors) : q ∈ F ∧ q^(m.factorization q) ≤ v q := by
    obtain ⟨qp,div,_⟩ := Nat.mem_primeFactors.mp h
    by_cases e : q=3
    · subst q
      obtain ⟨pr,absent,bal⟩ := registered_support_balance hn.1 hn.2.1 hn.2.2.1
      obtain ⟨budget,_⟩ := balance_coordinates pr (fun mem => absent 3 mem (by decide)) bal
      have le := fac 3
      have cap : m.factorization 3 ≤ 14 := by omega
      exact ⟨mem_insert_self _ _,by simpa only [v,if_pos rfl] using Nat.pow_le_pow_right (by decide : 0 < 3) cap⟩
    · have par : q ∈ ParentlessPrimes Q := by
        obtain ⟨z,hz,mz,_,matchZ⟩ := recur q 0
        have hit := seed_root_info hz qp e (div.trans mz)
        refine ⟨((matchZ q le_rfl).1).mpr hit.1,?_⟩
        intro p pm supplied
        obtain ⟨t,ht,mt,_,matchT⟩ := recur p 0
        have line := seed_root_info ht qp e (div.trans mt)
        exact line.2.2 p (((matchT p le_rfl).1).mp pm) supplied
      have lim := (fac q).trans (seed_root_info hn qp e (div.trans dv)).2.1
      refine ⟨mem_insert_of_mem (finite.mem_toFinset.mpr par),?_⟩
      have one : m.factorization q=1 := le_antisymm lim (qp.factorization_pos_of_dvd nz div)
      simp [v,e,one]
  calc
    m = ∏ q ∈ m.primeFactors,q^(m.factorization q) := (Nat.prod_primeFactors_pow_factorization nz)
    _ ≤ ∏ q ∈ m.primeFactors,v q := prod_le_prod' (fun q h => (row q h).2)
    _ ≤ ∏ q ∈ F,v q := prod_le_prod_of_subset_of_one_le (fun q h => (row q h).1)
      (fun _ _ => Nat.zero_le _) (fun q _ _ => by dsimp [v]; split <;> omega)

/-- An unbounded nested divisibility chain inside the seeds forces
infinitely many Mersenne primes in one and the same recurring support. -/
theorem nested_seeds_force_mersenne_forest {g : ℕ → ℕ} (grows : StrictMono g)
    (nested : ∀ i j : ℕ, i ≤ j → g i ∣ g j)
    (examples : ∀ A : ℕ, ∃ n : ℕ, RegisteredNumber n ∧ g A ∣ 2^(padicValNat 2 n)+1 ∧ A < padicValNat 2 n) :
    ∃ Q E : Set ℕ, E.Infinite ∧ RecurringSupports Q E ∧ (MersenneVertices Q).Infinite := by
  classical
  obtain ⟨Q,E,many,recur⟩ := supports_of_nested_families
    (P := fun i n => g i ∣ 2^(padicValNat 2 n)+1)
    (fun i j _ ij h => (nested i j ij).trans h) examples
  have simple := (recur 0).forget
  refine ⟨Q,E,many,simple,?_⟩
  intro finite
  obtain ⟨B,limit⟩ := bounded_recurring_seed_divisors (recurring_infinite_forest many simple) finite
  exact (not_le_of_gt (show B < g (B+1) from grows.id_le (B+1))) (limit _ (recur (B+1)))

/-- With fixed multiplier u, arbitrarily high powers of one odd prime in a
with odd remaining cofactor force infinitely many Mersenne vertices in the
same limiting support. The prime can be in either residue class modulo 3. -/
theorem odd_prime_powers_force_mersenne_forest {u p : ℕ} (up : 0 < u)
    (pp : p.Prime) (op : Odd p)
    (examples : ∀ k : ℕ, ∃ n t : ℕ, RegisteredNumber n ∧ Odd t ∧
      padicValNat 2 n = (u*p^k)*t) :
    ∃ Q E : Set ℕ, E.Infinite ∧ RecurringSupports Q E ∧ (MersenneVertices Q).Infinite := by
  let g := fun k : ℕ => 2^(u*p^k)+1
  have liftSeed (x t : ℕ) (ot : Odd t) : 2^x+1 ∣ 2^(x*t)+1 := by
    simpa [pow_mul] using Odd.nat_add_dvd_pow_add_pow (2^x) 1 ot
  apply nested_seeds_force_mersenne_forest (g := g)
  · apply strictMono_nat_of_lt_succ
    intro k
    have inc := Nat.pow_lt_pow_right pp.one_lt (Nat.lt_succ_self k)
    exact Nat.add_lt_add_right (Nat.pow_lt_pow_right (by decide : 1 < 2)
      (Nat.mul_lt_mul_of_pos_left inc up)) 1
  · intro i j ij
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le ij
    dsimp [g]
    rw [pow_add,← mul_assoc]
    exact liftSeed _ _ (op.pow)
  · intro k
    obtain ⟨n,t,hn,ot,eq⟩ := examples k
    refine ⟨n,hn,?_,?_⟩
    · rw [eq]
      exact liftSeed _ _ ot
    · rw [eq]
      have small : k < p^k := (Nat.lt_two_pow_self (n := k)).trans_le (Nat.pow_le_pow_left pp.two_le k)
      have h1 : p^k ≤ u*p^k := by simpa using Nat.mul_le_mul_right (p^k) up
      have h2 : u*p^k ≤ (u*p^k)*t := by
        simpa using Nat.mul_le_mul_left (u*p^k) (show 1 ≤ t from ot.pos)
      exact small.trans_le (h1.trans h2)

end Erdos1052SeedBudget
