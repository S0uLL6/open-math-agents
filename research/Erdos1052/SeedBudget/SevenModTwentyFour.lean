import SeedBudget.RayDecomposition

namespace Erdos1052SeedBudget

open Finset

/-- The odd part of the successor is 1 or a single prime that is 1 modulo 3. -/
@[expose] def SimpleSeven (q : ℕ) : Prop := q%24=7 ∧
  ((∃ b : ℕ, q+1=2^b) ∨ ∃ b r : ℕ, r.Prime ∧ r%3=1 ∧ q+1=2^b*r)

private theorem eight_of_shift {b : ℕ} (h : 3 ≤ b) : 8 ∣ 2^b :=
  pow_dvd_pow 2 h

/-- Every recurring limiting support has infinitely many primes 7 modulo
24 with at most one odd factor in their successor. This covers both the
Mersenne alternative and every eventual dyadic ray. -/
theorem recurring_seven_mod_twentyfour {Q E : Set ℕ} (inf : E.Infinite)
    (recurs : RecurringSupports Q E) : {q ∈ Q | SimpleSeven q}.Infinite := by
  classical
  let forest := recurring_infinite_forest inf recurs
  intro finite
  let K := finite.toFinset.sup id
  have mark {q : ℕ} (qm : q ∈ Q) (good : SimpleSeven q) : q ≤ K :=
    le_sup (f := id) (finite.mem_toFinset.mpr ⟨qm,good⟩)
  have hm : (MersenneVertices Q).Finite := by
    apply ((Set.finite_le_nat (max K 7)).union forest.charged_finite).subset
    intro q ⟨qm,b,edge⟩
    by_cases small : q ≤ max K 7
    · exact Or.inl small
    · right
      refine ⟨qm,?_⟩
      by_contra no
      have p3 : ¬ 3 ∣ q := by
        intro div
        have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (forest.prime q qm)).mp div
        omega
      have bp : 3 ≤ b := by
        by_contra! h
        interval_cases b <;> norm_num at edge <;> omega
      have d8 : 8 ∣ q+1 := edge ▸ eight_of_shift bp
      have qmod : q%3=1 := by omega
      have res : q%24=7 := by omega
      have le := mark qm ⟨res,Or.inl ⟨b,edge⟩⟩
      omega
  obtain ⟨P⟩ := finite_ray_partition inf recurs hm
  obtain ⟨r,hr⟩ := card_pos.mp (show 0 < P.starts.card from (by decide : 0<2).trans_le P.many)
  let p := P.ray r
  have ray : DyadicPrimeRay Q p := P.valid r hr
  have pr (i : ℕ) := forest.prime (p i) (ray.2.1 i)
  choose b bo edge using ray.2.2.2
  have one (i : ℕ) (large : K ≤ i) : b i=1 := by
    by_contra no
    obtain ⟨z,ez⟩ := bo i
    have high : 3 ≤ b i := by omega
    have d8 : 8 ∣ p (i+1)+1 := (edge i) ▸ dvd_mul_of_dvd_left (eight_of_shift high) _
    have mod3 := ray.2.2.1 (i+1)
    have res : p (i+1)%24=7 := by omega
    have le := mark (ray.2.1 _) ⟨res,Or.inr ⟨b i,p i,pr i,ray.2.2.1 i,edge i⟩⟩
    exact (Nat.not_succ_le_self i) (((ray.1.id_le (i+1)).trans le).trans large)
  apply no_periodic_prime_ray pr (fun i eq => forest.excluded _ (ray.2.1 i) (by rw [eq]; decide))
    ray.1 edge (i := K) (t := 1) (by decide)
  intro j
  rw [one _ (by omega),one _ (by omega)]

@[expose] noncomputable def simpleSevenFactors (n : ℕ) : Finset ℕ := by
  classical
  exact n.primeFactors.filter SimpleSeven

/-- Uniform even when the sizes of all the counted primes vary with n. -/
theorem bounded_seven_mod_twentyfour (M : ℕ) :
    ∃ A : ℕ, ∀ n : ℕ, RegisteredNumber n → (simpleSevenFactors n).card ≤ M →
      padicValNat 2 n ≤ A := by
  classical
  by_contra! fail
  obtain ⟨Q,E,inf,recurs⟩ := supports_of_unbounded_family fail
  obtain ⟨S,sub,size⟩ := (recurring_seven_mod_twentyfour inf recurs.forget).exists_subset_card_eq (M+1)
  obtain ⟨n,_,cap,_,agree⟩ := recurs (S.sup id) 0
  have incl : S ⊆ simpleSevenFactors n := by
    intro q hq
    have h := sub hq
    exact mem_filter.mpr ⟨residual_prime_factor (((agree q (le_sup (f := id) hq)).1).mp h.1),h.2⟩
  have lim := (card_le_card incl).trans cap
  omega

/-- For each M there is one finite window, independent of n, in which
more than M distinct simple seven divisors are forced at all large exponents. -/
theorem seven_mod_twentyfour_window (M : ℕ) : ∃ T A : ℕ, ∀ n : ℕ,
    RegisteredNumber n → A < padicValNat 2 n →
      M < ((simpleSevenFactors n).filter (· ≤ T)).card := by
  classical
  by_contra! fail
  let P := fun i n : ℕ => ((simpleSevenFactors n).filter (· ≤ i)).card ≤ M
  have nested (i j n : ℕ) (ij : i ≤ j) (pj : P j n) : P i n := by
    apply le_trans _ pj
    apply card_le_card
    intro q hq
    obtain ⟨mem,lo⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨mem,lo.trans ij⟩
  have witness (i : ℕ) : ∃ n, RegisteredNumber n ∧ P i n ∧ i < padicValNat 2 n := by
    obtain ⟨n,hn,large,cap⟩ := fail i i
    exact ⟨n,hn,cap,large⟩
  obtain ⟨Q,E,inf,recur⟩ := supports_of_nested_families nested witness
  obtain ⟨S,sub,size⟩ := (recurring_seven_mod_twentyfour inf (recur 0).forget).exists_subset_card_eq (M+1)
  let T := S.sup id
  obtain ⟨n,_,cap,_,agree⟩ := recur T T 0
  have incl : S ⊆ (simpleSevenFactors n).filter (· ≤ T) := by
    intro q hq
    have sq := sub hq
    have qle : q ≤ T := le_sup (f := id) hq
    refine mem_filter.mpr ⟨?_,qle⟩
    exact mem_filter.mpr ⟨residual_prime_factor (((agree q qle).1).mp sq.1),sq.2⟩
  have lim := (card_le_card incl).trans cap
  omega

/-- Any fixed predicate between the simple seven primes and all prime
factors gives an exact version of the registered H3 count criterion. -/
theorem exact_H3_iff_prime_factor_count (P : ℕ → Prop) [DecidablePred P]
    (incl : ∀ q, SimpleSeven q → P q) :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 ↔
      ∃ M : ℕ, ∀ n : ℕ, RegisteredNumber n → (n.primeFactors.filter P).card ≤ M := by
  classical
  rw [exact_H3_iff_registered_bound]
  constructor
  · rintro ⟨A,limit⟩
    refine ⟨A+12,?_⟩
    intro n good
    obtain ⟨pr,absent,bal⟩ := registered_support_balance good.1 good.2.1 good.2.2.1
    have count := card_two_budget pr (fun h => absent 2 h (by decide)) bal
    have cap := primeFactors_card_from_residual n
    have bound := limit n good
    have sub := card_le_card (filter_subset P n.primeFactors)
    omega
  · rintro ⟨M,bound⟩
    obtain ⟨A,limit⟩ := bounded_seven_mod_twentyfour M
    refine ⟨A,?_⟩
    intro n good
    apply limit n good
    apply le_trans _ (bound n good)
    apply card_le_card
    intro q hq
    obtain ⟨mem,pred⟩ := mem_filter.mp (show q ∈ n.primeFactors.filter SimpleSeven from hq)
    exact mem_filter.mpr ⟨mem,incl q pred⟩

/-- No successor tests or auxiliary forest are needed in this equivalence. -/
theorem exact_H3_iff_seven_mod_twentyfour :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 ↔
      ∃ M : ℕ, ∀ n : ℕ, RegisteredNumber n → (n.primeFactors.filter (fun q => q%24=7)).card ≤ M :=
  exact_H3_iff_prime_factor_count _ (fun _ h => h.1)

end Erdos1052SeedBudget
