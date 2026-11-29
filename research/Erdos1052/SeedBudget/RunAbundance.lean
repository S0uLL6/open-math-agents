import SeedBudget.ActualRuns

namespace Erdos1052SeedBudget

open Finset ForestSix
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (tail_bound mersenne_small)

@[expose] def runTerm (s i : ℕ) := 2^i*(s-1)+1

theorem run_telescope {s : ℕ} (hs : 2≤s) (k : ℕ) :
    (∏ i ∈ range (k+1), abundance (runTerm s i)) * (runTerm s k : ℚ) =
      (2:ℚ)^k*((s:ℚ)+1) := by
  have pos (i : ℕ) : (0:ℚ)<runTerm s i := by unfold runTerm; positivity
  induction k with
  | zero =>
    have h : runTerm s 0=s := by simp [runTerm]; omega
    simp [h,abundance_eq,Nat.ne_of_gt (by omega : 0<s)]
  | succ k ih =>
    have step : ((runTerm s (k+1):ℕ):ℚ)+1=2*(runTerm s k:ℚ) := by
      exact_mod_cast (show runTerm s (k+1)+1=2*runTerm s k by simp [runTerm,pow_succ]; ring)
    rw [prod_range_succ,abundance_eq,mul_assoc,div_mul_cancel₀ _ (pos _).ne',step,pow_succ]
    linear_combination 2*ih

@[expose] def RunToSeed (n s j : ℕ) : Prop :=
  runTerm s j ∈ seedRoots n ∧ ∀ i≤j, runTerm s i ∈ residualSupport n

open Classical in
@[expose] noncomputable def completeStarts (n : ℕ) :=
  (mersenneLeaves n).filter (fun s => ∃ j, RunToSeed n s j)

open Classical in
@[expose] noncomputable def completeVertices (n : ℕ) :=
  (residualSupport n).filter (fun q => ∃ s ∈ mersenneLeaves n, ∃ j, RunToSeed n s j ∧
    ∃ i≤j, q=runTerm s i)

theorem complete_starts_large {n s : ℕ} (hn : RegisteredNumber n) (hm : s ∈ completeStarts n) :
    8191≤s := by
  classical
  obtain ⟨leaf,j,root,all⟩ := mem_filter.mp hm
  obtain ⟨_,seven,sp,t,_,pure⟩ := mersenne_leaf_mark hn leaf
  obtain ⟨pr,absent,_⟩ := registered_support_balance hn.1 hn.2.1 hn.2.2.1
  have h0 : runTerm s 0=s := by simp [runTerm]; omega
  have sm := all 0 (Nat.zero_le _)
  rw [h0] at sm
  have exc := absent s sm
  by_contra! small
  rcases mersenne_small sp pure small with h|h|h|h
  · subst s; exact exc (by decide)
  · subst s; exact exc (by decide)
  · subst s; exact exc (by decide)
  · subst s
    cases j with
    | zero =>
      have dv := Nat.dvd_of_mem_primeFactors (mem_erase.mp root).2
      exact seed_not_mersenne sp (by decide) (by simpa only [h0] using dv) pure
    | succ j =>
      exact (by norm_num : ¬Nat.Prime 253) (pr _ (all 1 (by omega)))

/-- The entire contribution of every complete Mersenne run ending in a seed root.
The bound depends only on the least permitted starting prime. -/
theorem complete_run_product {n A : ℕ} (hn : RegisteredNumber n) (ha : 4≤A)
    (lower : ∀ s ∈ completeStarts n, A≤s) :
    (∏ q ∈ completeVertices n, abundance q) ≤ ((A:ℚ)+1)/((A:ℚ)-3) := by
  classical
  let S := completeStarts n
  let K := (residualSupport n).sup id
  let V (s : ℕ) := (range (K+1)).image (runTerm s)
  have minS {s} (h : s∈S) : 2≤s := by have := lower s h; omega
  have mark {s} (h : s∈S) := mersenne_leaf_mark hn (s:=s) (mem_filter.mp h).1
  have incl : completeVertices n ⊆ S.biUnion V := by
    intro q h
    obtain ⟨qm,s,sm,j,run,i,ij,eq⟩ := mem_filter.mp h
    have le : q≤K := le_sup (f:=id) qm
    have base := minS (s:=s) (mem_filter.mpr ⟨sm,j,run⟩)
    have pw : i<2^i := Nat.lt_two_pow_self
    have grow := Nat.mul_le_mul_left (2^i) (by omega : 1≤s-1)
    simp only [mul_one] at grow
    exact mem_biUnion.mpr ⟨s,mem_filter.mpr ⟨sm,j,run⟩,mem_image.mpr
      ⟨i,mem_range.mpr (by unfold runTerm at eq; omega),eq.symm⟩⟩
  have pn {q} (h : q∈S.biUnion V) : 1≤abundance q := by
    obtain ⟨s,_,mem⟩ := mem_biUnion.mp h
    obtain ⟨i,_,rfl⟩ := mem_image.mp mem
    rw [abundance_eq,le_div_iff₀ (show (0:ℚ)<runTerm s i by unfold runTerm; positivity)]
    linarith
  have pairs : Set.PairwiseDisjoint (↑S) V := by
    intro s hs t ht ne
    apply disjoint_left.mpr
    intro q h1 h2
    obtain ⟨i,_,ei⟩ := mem_image.mp h1
    obtain ⟨j,_,ej⟩ := mem_image.mp h2
    exact ne (same_mark (mark hs).2.1 (mark ht).2.1
      (Nat.add_right_cancel (ei.trans ej.symm) : 2^i*(s-1)=2^j*(t-1)))
  have unitBound (s : ℕ) (h : s∈S) : (∏ q∈V s, abundance q)≤geometric s := by
    have low := minS h
    have inc : StrictMono (runTerm s) := by
      intro i j lt
      unfold runTerm
      exact Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right (by decide) lt) (by omega)) _
    rw [show V s=(range (K+1)).image (runTerm s) from rfl,prod_image (fun i _ j _ e => inc.injective e)]
    have val := run_telescope low K
    have e : (runTerm s K:ℚ) = 2^K*((s:ℚ)-1)+1 := by
      unfold runTerm
      push_cast [Nat.cast_sub (by omega : 1≤s)]
      rfl
    rw [geometric,le_div_iff₀ (show 0<(s:ℚ)-1 by apply sub_pos.mpr; exact_mod_cast (by omega : 1<s))]
    have den : (0:ℚ)<runTerm s K := by unfold runTerm; positivity
    apply le_of_mul_le_mul_right (a := (runTerm s K:ℚ)) _ den
    rw [mul_right_comm, val,e]
    nlinarith only [show 0≤(s:ℚ)+1 by positivity]
  have sparse (s : ℕ) (hs : s∈S) (t : ℕ) (ht : t∈S) (lt : s<t) : 2*s+1≤t := by
    obtain ⟨i,_,ei⟩ := (mark hs).2.2.2
    obtain ⟨j,_,ej⟩ := (mark ht).2.2.2
    have ij : i<j := by
      by_contra! bad
      have := Nat.pow_le_pow_right (by decide : 0<2) bad
      omega
    have le := Nat.pow_le_pow_right (by decide : 0<2) (show i+1≤j by omega)
    rw [pow_succ] at le
    omega
  calc
    _ ≤ ∏ q ∈ S.biUnion V, abundance q := prod_le_prod_of_subset_of_one_le incl
      (fun q h => zero_le_one.trans (pn (incl h))) (fun q h _ => pn h)
    _ = _ := prod_biUnion pairs
    _ ≤ ∏ s ∈ S, geometric s := prod_le_prod
      (fun s _ => prod_nonneg fun q h => by
        obtain ⟨i,_,rfl⟩ := mem_image.mp h
        unfold abundance runTerm
        positivity) unitBound
    _ ≤ _ := tail_bound _ S A rfl ha lower sparse

/-- At shift one the putative root is 5 modulo 8. Odd exponents exclude
that class, and the registered sieve excludes dyadic valuation one. -/
theorem registered_run_min_shift {n s j : ℕ} (hn : RegisteredNumber n)
    (leaf : s∈mersenneLeaves n) (run : RunToSeed n s j) : 2≤j := by
  obtain ⟨_,seven,sp,t,_,pure⟩ := mersenne_leaf_mark hn leaf
  obtain ⟨_,mf⟩ := mem_erase.mp run.1
  have qp := Nat.prime_of_mem_primeFactors mf
  have root := Nat.dvd_of_mem_primeFactors mf
  let a := padicValNat 2 n
  change runTerm s j ∣ 2^a+1 at root
  have sieve := hn.2.2.2.2.1 2 (by decide)
  change a%4≠2 at sieve
  by_contra! low
  interval_cases j
  · have eq : runTerm s 0=s := by simp [runTerm]; omega
    rw [eq] at root
    exact seed_not_mersenne sp (by omega) root pure
  · have eq : runTerm s 1=2*(s-1)+1 := by simp [runTerm]
    have mod8 : runTerm s 1%8=5 := by rw [eq]; omega
    have neq : runTerm s 1≠2 := by omega
    rcases Nat.even_or_odd a with even|odd
    · have dv : 2^2∣a := by obtain ⟨k,h⟩ := even; exact ⟨a/4,by omega⟩
      obtain ⟨k,h⟩ := dyadic_seed_order qp neq dv root
      norm_num at h
      omega
    · rcases seed_prime_mod_eight qp neq odd root with h|h <;> omega

/-- Small divisors for the three positions of a run. Only prime
Mersenne exponents between 13 and 127 need a certificate. -/
private theorem small_run_factor :
    ∀ t : Fin 128, 13≤t.val → t.val.Prime →
      ∃ d ∈ ([5,11,23,37,47,157,181,199,547,743,6361] : List ℕ),
        ∃ i ∈ ([0,1,2] : List ℕ), 1<d ∧ d<runTerm (2^t.val-1) i ∧
          runTerm (2^t.val-1) i % d=0 := by decide +kernel

theorem complete_start_exponent {n s t : ℕ} (hn : RegisteredNumber n)
    (hm : s ∈ completeStarts n) (pure : s+1=2^t) : 128≤t := by
  classical
  have low := complete_starts_large hn hm
  have t13 : 13≤t := by
    by_contra! small
    have le := Nat.pow_le_pow_right (by decide : 0<2) (show t≤12 by omega)
    norm_num at le
    omega
  by_contra! small
  have eq : 2^t-1=s := by omega
  obtain ⟨leaf,j,run⟩ := mem_filter.mp hm
  have p := (mersenne_leaf_mark hn leaf).2.2.1
  have tp := (Nat.prime_of_pow_sub_one_prime (by omega : t≠1) (eq ▸ p : (2^t-1).Prime)).2
  obtain ⟨d,_,i,hi,dl,du,dv⟩ := small_run_factor ⟨t,small⟩ t13 tp
  have shift := registered_run_min_shift hn leaf run
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  have pos := run.2 i (by rcases hi with h|h|h <;> omega)
  have pr := (registered_support_balance hn.1 hn.2.1 hn.2.2.1).1 _ pos
  change d<runTerm (2^t-1) i at du
  change runTerm (2^t-1) i%d=0 at dv
  rw [eq] at du dv
  rcases (Nat.dvd_prime pr).mp (Nat.dvd_of_mod_eq_zero dv) with h|h <;> omega

theorem all_complete_abundance {n : ℕ} (hn : RegisteredNumber n) :
    (∏ q ∈ completeVertices n, abundance q) ≤ (2^128:ℚ)/(2^128-4) := by
  classical
  have bd := complete_run_product (A:=2^128-1) hn (by decide) (by
    intro s h
    obtain ⟨t,_,p⟩ := (mersenne_leaf_mark hn (mem_filter.mp h).1).2.2.2
    have le := Nat.pow_le_pow_right (by decide : 0<2) (complete_start_exponent hn h p)
    omega)
  exact bd.trans (by norm_num)

theorem stripped_run_abundance {n : ℕ} (hn : RegisteredNumber n) :
    (11403484/10000000:ℚ) < ∏ q ∈ residualSupport n \ completeVertices n, abundance q := by
  classical
  obtain ⟨pr,absent,bal⟩ := registered_support_balance hn.1 hn.2.1 hn.2.2.1
  have budget := card_two_budget pr (fun h => absent 2 h (by decide)) bal
  have age : 22≤padicValNat 2 n := by omega
  have low : (3^14:ℚ)/(2^22+1) ≤ ∏ q ∈ residualSupport n, abundance q := by
    rw [abundance_formula pr bal,div_le_div_iff₀ (by norm_num) (by positivity)]
    have x : (2:ℚ)^22≤2^(padicValNat 2 n) := pow_le_pow_right₀ (by norm_num) age
    norm_num at x ⊢
    linarith
  have sub : completeVertices n ⊆ residualSupport n := filter_subset _ _
  rw [←prod_sdiff sub] at low
  have pos : 0≤∏ q ∈ residualSupport n \ completeVertices n, abundance q :=
    prod_nonneg fun q h => (abundance_pos (pr _ (mem_sdiff.mp h).1).two_le).le
  have upper := mul_le_mul_of_nonneg_left (all_complete_abundance hn) pos
  exact lt_of_not_ge (fun small => (by norm_num :
    ¬(3^14:ℚ)/(2^22+1) ≤ (11403484/10000000)*(2^128/(2^128-4)))
      (low.trans (upper.trans (mul_le_mul_of_nonneg_right small (by norm_num)))))

end Erdos1052SeedBudget
