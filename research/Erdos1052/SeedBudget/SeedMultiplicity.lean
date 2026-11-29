import SeedBudget.ForestChains
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Int.NatAbs

namespace Erdos1052SeedBudget

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Omega

/-- Every odd prime factor of the multiplier makes a strictly larger odd
power seed, divisible by the preceding seed. Multiplicities are counted. -/
theorem odd_multiplier_seed_factors {u d : ℕ} (up : 0 < u) (odd : Odd d) :
    Ω d + 1 ≤ Ω (2^(u*d)+1) := by
  induction d using induction_on_primes with
  | zero => simp at odd
  | one =>
    rw [cardFactors_one,zero_add,mul_one]
    have h := cardFactors_pos_iff_one_lt.mpr (show 1 < 2^u+1 by have := Nat.two_pow_pos u; omega)
    omega
  | prime_mul p d pr ih =>
    obtain ⟨op,od⟩ := Nat.odd_mul.mp odd
    have dp : 0 < d := od.pos
    let X := 2^(u*d)
    have X1 : 1 < X := Nat.one_lt_pow (Nat.mul_ne_zero up.ne' dp.ne') (by decide)
    have dv : X+1 ∣ X^p+1 := by simpa using Odd.nat_add_dvd_pow_add_pow X 1 op
    obtain ⟨c,hc⟩ := dv
    have gt : X < X^p := by
      simpa only [pow_one] using (Nat.pow_lt_pow_right X1 (show 1 < p from pr.one_lt))
    have c1 : 1 < c := by
      by_contra! small
      have := Nat.mul_le_mul_left (X+1) small
      omega
    have prod : 2^(u*(p*d))+1=(X+1)*c := by
      rw [show u*(p*d)=(u*d)*p by ring,pow_mul]
      exact hc
    rw [prod,cardFactors_mul (Nat.succ_ne_zero X) (by omega : c ≠ 0),cardFactors_mul pr.ne_zero dp.ne',cardFactors_apply_prime pr]
    change 1+Ω d+1 ≤ Ω (X+1)+Ω c
    have first := ih od
    change Ω d+1 ≤ Ω (X+1) at first
    have last := cardFactors_pos_iff_one_lt.mpr c1
    omega

private theorem pure_member {n q k : ℕ} (pr : q.Prime) (qm : q ∈ residualSupport n)
    (large : 3 < q) (pure : q+1=2^k) : q ∈ mersenneLeaves n := by
  have only {r : ℕ} (rp : r.Prime) (dv : r ∣ q+1) : r=2 :=
    (Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp (rp.dvd_of_dvd_pow (pure ▸ dv))
  have unpaid : ¬ 3 ∣ q+1 := fun d => (by decide : (3:ℕ) ≠ 2) (only Nat.prime_three d)
  apply mem_mersenneLeaves.mpr
  refine ⟨mem_successor_of_factors (mem_uncharged_nonseed.mpr ⟨qm,unpaid,?_⟩) ?_,k,pure⟩
  · exact fun root => seed_not_mersenne pr large root pure
  · exact fun r hr => Or.inl (only (Nat.prime_of_mem_primeFactors hr) (Nat.dvd_of_mem_primeFactors hr))

/-- The seed's powers of 3 and its distinct other roots use the same
budget as the mixed and Mersenne terminals, with one extra unit paid by 17. -/
theorem seed_factor_count_from_leaves {n : ℕ} (perf : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3) (exp : n.factorization 3=19) :
    Ω (2^(padicValNat 2 n)+1) ≤ (mersenneLeaves n).card+13 := by
  classical
  let Q := residualSupport n
  let a := padicValNat 2 n
  let seed := 2^a+1
  let R := seed.primeFactors.erase 3
  let M := Q.filter (fun q => 3 ∣ q+1)
  obtain ⟨pr,absent,bal⟩ := registered_support_balance perf rep exp
  have no2 : 2 ∉ Q := fun h => absent 2 h (by decide)
  have no3 : 3 ∉ Q := fun h => absent 3 h (by decide)
  have age := card_two_budget pr no2 bal
  change 22+Q.card ≤ a at age
  have ev : 2 ∣ 2^a := dvd_pow_self 2 (by omega)
  have odds : ¬ 2 ∣ seed := by dsimp [seed]; omega
  obtain ⟨budget,coords⟩ := balance_coordinates pr no3 bal
  obtain ⟨closed,uniq⟩ := residual_edges pr no3 bal
  have position (q : ℕ) (h : q ∈ R) : q ∈ Q ∧ seed.factorization q=1 ∧ ∀ p ∈ Q, ¬ q ∣ p+1 := by
    have f := mem_of_mem_erase h
    have qp := Nat.prime_of_mem_primeFactors f
    have div := Nat.dvd_of_mem_primeFactors f
    have n2 : q ≠ 2 := fun e => odds (e ▸ div)
    have val := coords q n2 (ne_of_mem_erase h)
    change seed.factorization q + (∑ p ∈ Q, (p+1).factorization q) = (if q ∈ Q then 1 else 0) at val
    have pos := qp.factorization_pos_of_dvd (by dsimp [seed]; positivity) div
    have qm : q ∈ Q := by by_contra bad; simp [bad] at val; omega
    rw [if_pos qm] at val
    refine ⟨qm,by omega,?_⟩
    intro p pm dv
    have paid := qp.factorization_pos_of_dvd (Nat.succ_ne_zero p) dv
    have lim := single_le_sum (f := fun r : ℕ => (r+1).factorization q) (fun _ _ => Nat.zero_le _) pm
    have tot : 1 ≤ ∑ r ∈ Q, (r+1).factorization q := paid.trans_le lim
    omega
  have sumR : (∑ q ∈ R,seed.factorization q)=R.card := by
    calc
      _ = ∑ _q ∈ R, 1 := sum_congr rfl (fun q h => (position q h).2.1)
      _ = _ := by simp
  have total : Ω seed ≤ seed.factorization 3+R.card := by
    rw [cardFactors_eq_sum_factorization]
    change (∑ q ∈ seed.primeFactors,seed.factorization q) ≤ _
    by_cases h : 3 ∈ seed.primeFactors
    · have e := sum_erase_add (s := seed.primeFactors) (fun q => seed.factorization q) h
      change (∑ q ∈ R,seed.factorization q)+_= _ at e
      omega
    · have eq : R=seed.primeFactors := erase_eq_of_notMem h
      rw [←eq,sumR]
      omega
  obtain ⟨g,hg⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.exists_child {3}
  let I := Q.filter (fun p => g p ≠ 1)
  let C := I.image g
  have take (p : ℕ) (h : p ∈ I) : (g p).Prime ∧ g p ≠ 2 ∧ g p ≠ 3 := by
    simpa using (hg p).2.2.1 (mem_filter.mp h).2
  have csub : C ⊆ Q := by
    intro q h
    obtain ⟨p,hp,rfl⟩ := mem_image.mp h
    obtain ⟨qp,n2,n3⟩ := take p hp
    exact closed _ qp n2 n3 p (mem_filter.mp hp).1 (hg p).1
  have ci : C.card=I.card := card_image_of_injOn (by
    intro p hp r hr eq
    obtain ⟨qp,n2,n3⟩ := take p hp
    exact uniq _ qp n2 n3 p (mem_filter.mp hp).1 r (mem_filter.mp hr).1 (hg p).1 (eq ▸ (hg r).1))
  have roots : R ⊆ Q \ C := by
    intro q h
    obtain ⟨qm,_,endpt⟩ := position q h
    refine mem_sdiff.mpr ⟨qm,?_⟩
    rintro used
    obtain ⟨p,hp,rfl⟩ := mem_image.mp used
    exact endpt p (mem_filter.mp hp).1 (hg p).1
  have leaves : Q \ I ⊆ mersenneLeaves n ∪ M := by
    intro p hp
    obtain ⟨pm,not⟩ := mem_sdiff.mp hp
    by_cases charged : 3 ∣ p+1
    · exact mem_union_right _ (mem_filter.mpr ⟨pm,charged⟩)
    · have gone : g p=1 := by by_contra hn; exact not (mem_filter.mpr ⟨pm,hn⟩)
      obtain ⟨k,hk⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_pow_of_no_odd_prime (M := p+1)
        (fun r rp n2 dv => charged ((mem_singleton.mp ((hg p).2.1 gone r rp n2 dv)) ▸ dv))
      have pbig : 3 < p := by
        have := (pr p pm).two_le
        have n2 : p ≠ 2 := fun e => no2 (e ▸ pm)
        have n3 : p ≠ 3 := fun e => no3 (e ▸ pm)
        omega
      exact mem_union_left _ (pure_member (pr p pm) pm pbig hk)
  have cut := (card_le_card leaves).trans (card_union_le _ _)
  rw [card_sdiff_of_subset (filter_subset _ _)] at cut
  have size := card_le_card roots
  rw [card_sdiff_of_subset csub,ci] at size
  have paid : seed.factorization 3+M.card+1 ≤ 14 := by
    have m17 : 17 ∈ M := mem_filter.mpr ⟨seventeen_registered perf rep exp,by decide⟩
    have rest : (M.erase 17).card ≤ ∑ p ∈ M.erase 17,(p+1).factorization 3 := calc
      _ = ∑ _p ∈ M.erase 17, 1 := by simp
      _ ≤ _ := sum_le_sum fun p h => Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero p)
        (mem_filter.mp (mem_of_mem_erase h)).2
    rw [card_erase_of_mem m17] at rest
    have sep := sum_erase_add (s := M) (fun p => (p+1).factorization 3) m17
    have two : (17+1:ℕ).factorization 3=2 := by decide +kernel
    rw [two] at sep
    have bound := sum_le_sum_of_subset (f := fun p => (p+1).factorization 3) (show M ⊆ Q from filter_subset _ _)
    change seed.factorization 3+(∑ p ∈ Q, (p+1).factorization 3)=14 at budget
    omega
  change Q.card-I.card ≤ (mersenneLeaves n).card+M.card at cut
  change Ω seed ≤ _
  omega

theorem odd_multiplier_registered {n u d : ℕ} (perf : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3) (exp : n.factorization 3=19)
    (form : padicValNat 2 n=u*d) (odd : Odd d) : Ω d ≤ (mersenneLeaves n).card+12 := by
  obtain ⟨pr,absent,bal⟩ := registered_support_balance perf rep exp
  have age := card_two_budget pr (fun h => absent 2 h (by decide)) bal
  have up : 0<u := by
    by_contra! bad
    rw [show u=0 by omega,zero_mul] at form
    omega
  have lift := odd_multiplier_seed_factors up odd
  have limit := seed_factor_count_from_leaves perf rep exp
  rw [form] at limit
  omega

/-- The even cyclotomic indices of 2d supply at least one nontrivial
integer factor for every divisor of the odd multiplier d. -/
theorem divisor_count_seed {u d : ℕ} (up : 0 < u) (od : Odd d) :
    d.divisors.card ≤ Ω (2^(u*d)+1) := by
  classical
  let x : ℕ := 2^u
  let V := (2*d).divisors \ d.divisors
  let f := fun i => (Polynomial.cyclotomic i ℤ).eval (x:ℤ)
  let g := fun i => (f i).natAbs
  have dp := od.pos
  have x1 : 1 < x := Nat.one_lt_pow up.ne' (by decide)
  have more (i : ℕ) (hi : i ∈ V) : 1 < g i := by
    obtain ⟨h,not⟩ := mem_sdiff.mp hi
    have pos := Nat.pos_of_mem_divisors h
    have n1 : i ≠ 1 := by rintro rfl; exact not (Nat.mem_divisors.mpr ⟨one_dvd _,dp.ne'⟩)
    have val := Polynomial.sub_one_lt_natAbs_cyclotomic_eval (n := i) (q := x) (by omega) (by omega)
    exact (show 1 ≤ x-1 by omega).trans_lt val
  have ev := congrArg (Polynomial.eval (x:ℤ))
    (Polynomial.X_pow_sub_one_mul_prod_cyclotomic_eq_X_pow_sub_one_of_dvd ℤ (dvd_mul_left d 2)
      (by positivity : 2*d ≠ 0))
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_one, Polynomial.eval_prod] at ev
  have xp : (1:ℤ) < (x:ℤ)^d := by exact_mod_cast Nat.one_lt_pow dp.ne' x1
  have prod : (∏ i ∈ V, f i)=(x:ℤ)^d+1 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr xp.ne')
    change ((x:ℤ)^d-1)*(∏ i ∈ V,f i)=_ at ev
    rw [ev,two_mul,pow_add]
    ring
  have prodN : (∏ i ∈ V,g i)=x^d+1 := by
    have nat := congrArg Int.natAbs prod
    calc
      _ = (∏ i ∈ V,f i).natAbs := (map_prod Int.natAbsHom f V).symm
      _ = ((x:ℤ)^d+1).natAbs := nat
      _ = _ := by
        rw [show (x:ℤ)^d+1=((x^d+1:ℕ):ℤ) by push_cast; rfl]
        exact Int.natAbs_natCast _
  have gap (S : Finset ℕ) (nontrivial : ∀ i ∈ S, 1 < g i) : S.card ≤ Ω (∏ i ∈ S,g i) := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert q S nq ih =>
      have hq := nontrivial q (mem_insert_self _ _)
      have rest (i : ℕ) (hi : i ∈ S) := nontrivial i (mem_insert_of_mem hi)
      rw [card_insert_of_notMem nq,prod_insert nq,cardFactors_mul (by omega)
        ((prod_pos fun i hi => (show 0 < g i from (by decide : 0<1).trans (rest i hi))).ne')]
      have tail := ih rest
      have one := cardFactors_pos_iff_one_lt.mpr hq
      omega
  have inj : d.divisors.card ≤ V.card := by
    apply card_le_card_of_injOn (fun r => 2*r)
    · intro r hr
      have dv := (Nat.mem_divisors.mp hr).1
      apply mem_sdiff.mpr
      refine ⟨Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul_left _ dv,by positivity⟩,?_⟩
      intro old
      have even : 2 ∣ d := (dvd_mul_right 2 r).trans (Nat.mem_divisors.mp old).1
      exact od.not_two_dvd_nat even
    · intro r _ t _ eq
      exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) eq
  have bound := inj.trans (gap V more)
  rw [prodN] at bound
  simpa only [x,pow_mul] using bound

theorem odd_divisor_count_registered {n d : ℕ} (perf : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3) (exp : n.factorization 3=19)
    (dv : d ∣ padicValNat 2 n) (od : Odd d) :
    d.divisors.card ≤ (mersenneLeaves n).card+13 := by
  obtain ⟨u,hu⟩ := dv
  obtain ⟨pr,absent,bal⟩ := registered_support_balance perf rep exp
  have age := card_two_budget pr (fun h => absent 2 h (by decide)) bal
  have up : 0 < u := by
    by_contra! bad
    rw [show u=0 by omega,mul_zero] at hu
    omega
  have lim := seed_factor_count_from_leaves perf rep exp
  rw [hu,mul_comm d u] at lim
  exact (divisor_count_seed up od).trans lim

/-- Unbounded divisor counts of the odd parts in this family would imply
that there are infinitely many Mersenne primes. -/
theorem mersenne_infinite_of_unbounded_divisors (unbounded : ∀ M : ℕ, ∃ n d : ℕ,
    Erdos1052.IsUnitaryPerfect n ∧ (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3) ∧
    n.factorization 3=19 ∧ d ∣ padicValNat 2 n ∧ Odd d ∧ M < d.divisors.card) :
    {q : ℕ | q.Prime ∧ ∃ k : ℕ, q+1=2^k}.Infinite := by
  classical
  intro finite
  obtain ⟨n,d,perf,rep,exp,dv,odd,big⟩ := unbounded (finite.toFinset.card+13)
  obtain ⟨pr,_,_⟩ := registered_support_balance perf rep exp
  have sub : mersenneLeaves n ⊆ finite.toFinset := by
    intro q h
    obtain ⟨clean,pure⟩ := mem_mersenneLeaves.mp h
    exact finite.mem_toFinset.mpr ⟨pr q (mem_uncharged_nonseed.mp (successor_subset n clean)).1,pure⟩
  have limit := odd_divisor_count_registered perf rep exp dv odd
  have count := card_le_card sub
  omega

end Erdos1052SeedBudget
