import SeedBudget.InteriorOnly

namespace Erdos1052SeedBudget

open Finset ForestSix

open Classical in
/-- Follow the unique larger supplier of a residual prime up to a seed root. -/
noncomputable def componentRoot (n p : ℕ) : ℕ :=
  if h : ∃ r ∈ residualSupport n, p < r ∧ p ∣ r+1 then componentRoot n h.choose else p
termination_by (residualSupport n).sup id + 1 - p
decreasing_by
  have hr := h.choose_spec
  have bound := Finset.le_sup (f := id) hr.1
  change h.choose ≤ _ at bound
  omega

theorem componentRoot_of_seed {n p : ℕ} (hn : RegisteredNumber n) (root : p ∈ seedRoots n) :
    componentRoot n p = p := by
  rw [componentRoot]
  split
  · rename_i h
    obtain ⟨r,hr,_,d⟩ := h
    exact ((seed_root_position hn root).2 r hr d).elim
  · rfl

theorem componentRoot_of_edge {n p r : ℕ} (hn : RegisteredNumber n)
    (pm : p ∈ residualSupport n) (rm : r ∈ residualSupport n) (edge : p ∣ r+1) :
    componentRoot n p = componentRoot n r := by
  obtain ⟨pr,ex,bal⟩ := registered_support_balance hn.1 hn.2.1 hn.2.2.1
  have p2 : p≠2 := fun e => ex _ (e ▸ pm) (by decide)
  have p3 : p≠3 := fun e => ex _ (e ▸ pm) (by decide)
  have r2 : r≠2 := fun e => ex _ (e ▸ rm) (by decide)
  have gap := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_mul_le
    (pr p pm) p2 (pr r rm) r2 edge
  have pp := (pr p pm).two_le
  have h : ∃ k ∈ residualSupport n, p<k ∧ p ∣ k+1 := ⟨r,rm,by omega,edge⟩
  rw [componentRoot, dif_pos h]
  congr 1
  exact (residual_edges pr (fun m => ex 3 m (by decide)) bal).2 p (pr p pm) p2 p3
    _ h.choose_spec.1 r rm h.choose_spec.2.2 edge

open Classical in
@[expose] noncomputable def seedComponent (n d : ℕ) : Finset ℕ :=
  (residualSupport n).filter (fun p => componentRoot n p ∣ d)

theorem componentRoot_mem {n p : ℕ} (hn : RegisteredNumber n) (pm : p ∈ residualSupport n) :
    componentRoot n p ∈ seedRoots n := by
  classical
  obtain ⟨pr,ex,bal⟩ := registered_support_balance hn.1 hn.2.1 hn.2.2.1
  by_cases root : p∈seedRoots n
  · rwa [componentRoot_of_seed hn root]
  · have p2 : p≠2 := fun e => ex _ (e ▸ pm) (by decide)
    have p3 : p≠3 := fun e => ex _ (e ▸ pm) (by decide)
    have nd : ¬ p∣2^(padicValNat 2 n)+1 := fun d =>
      root (mem_erase.mpr ⟨p3,Nat.mem_primeFactors.mpr ⟨pr p pm,d,by positivity⟩⟩)
    have co := (balance_coordinates pr (fun m => ex 3 m (by decide)) bal).2 p p2 p3
    rw [Nat.factorization_eq_zero_of_not_dvd nd,zero_add,if_pos pm] at co
    have pos : 0 < ∑ r∈residualSupport n,(r+1).factorization p := by omega
    obtain ⟨r,hr,hrp⟩ := (sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp pos
    have edge : p∣r+1 := by
      by_contra h
      rw [Nat.factorization_eq_zero_of_not_dvd h] at hrp
      omega
    rw [componentRoot_of_edge hn pm hr edge]
    exact componentRoot_mem hn hr
termination_by (residualSupport n).sup id + 1 - p
decreasing_by
  have m := Finset.le_sup (f := id) hr
  change r ≤ _ at m
  have gap := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_mul_le
    (pr p pm) p2 (pr r hr) (fun e => ex _ (e ▸ hr) (by decide)) edge
  have := (pr p pm).two_le
  omega

@[expose] noncomputable def componentCost (n d : ℕ) :=
  d.factorization 3 + ∑ q∈seedComponent n d, (q+1).factorization 3

private theorem component_coordinate {n d : ℕ} (hn : RegisteredNumber n)
    (div : d ∣ 2^(padicValNat 2 n)+1) (p : ℕ) (p2 : p≠2) (p3 : p≠3) :
    d.factorization p + (∑ q∈seedComponent n d,(q+1).factorization p) =
      if p∈seedComponent n d then 1 else 0 := by
  classical
  let Q := residualSupport n
  let S := seedComponent n d
  let z := 2^(padicValNat 2 n)+1
  have z0 : z≠0 := Nat.succ_ne_zero _
  have d0 : d≠0 := ne_zero_of_dvd_ne_zero z0 div
  have sub : S⊆Q := filter_subset _ _
  obtain ⟨pr,ex,bal⟩ := registered_support_balance hn.1 hn.2.1 hn.2.2.1
  obtain ⟨closed,_⟩ := residual_edges pr (fun m => ex 3 m (by decide)) bal
  have co := (balance_coordinates pr (fun m => ex 3 m (by decide)) bal).2 p p2 p3
  change z.factorization p + (∑ q∈Q,(q+1).factorization p) = _ at co
  change d.factorization p + (∑ q∈S,(q+1).factorization p) = if p∈S then 1 else 0
  by_cases prime : p.Prime
  · have asRoot (hit : p∣z) : p∈seedRoots n :=
      mem_erase.mpr ⟨p3,Nat.mem_primeFactors.mpr ⟨prime,hit,z0⟩⟩
    by_cases inS : p∈S
    · rw [if_pos inS]
      rw [if_pos (sub inS)] at co
      have eq : d.factorization p=z.factorization p := by
        by_cases hit : p∣z
        · have hm := (mem_filter.mp inS).2
          change componentRoot n p ∣ d at hm
          rw [componentRoot_of_seed hn (asRoot hit)] at hm
          have lo := prime.factorization_pos_of_dvd d0 hm
          have le := (Nat.factorization_le_iff_dvd d0 z0).mpr div p
          omega
        · rw [Nat.factorization_eq_zero_of_not_dvd hit,
            Nat.factorization_eq_zero_of_not_dvd (fun h => hit (h.trans div))]
      have same : (∑ q∈S,(q+1).factorization p) = ∑ q∈Q,(q+1).factorization p := by
        apply sum_subset sub
        intro q qm outside
        apply Nat.factorization_eq_zero_of_not_dvd
        intro h
        have re := componentRoot_of_edge hn (sub inS) qm h
        apply outside
        exact mem_filter.mpr ⟨qm,re ▸ (mem_filter.mp inS).2⟩
      rwa [eq,same]
    · rw [if_neg inS]
      have nd : ¬p∣d := by
        intro h
        have root := asRoot (h.trans div)
        apply inS
        exact mem_filter.mpr ⟨(seed_root_position hn root).1,by
          rwa [componentRoot_of_seed hn root]⟩
      rw [Nat.factorization_eq_zero_of_not_dvd nd,zero_add]
      apply sum_eq_zero
      intro q hq
      apply Nat.factorization_eq_zero_of_not_dvd
      intro h
      have pm := closed p prime p2 p3 q (sub hq) h
      have eq := componentRoot_of_edge hn pm (sub hq) h
      exact inS (mem_filter.mpr ⟨pm,eq.symm ▸ (mem_filter.mp hq).2⟩)
  · have out : p∉S := fun hp => prime (pr p (sub hp))
    simp [out,Nat.factorization_eq_zero_of_not_prime _ prime]

/-- The full descendant components of the roots of any seed divisor telescope.
The formula keeps the entire odd numerator at 3, even for branching trees. -/
theorem seed_component_balance {n d : ℕ} (hn : RegisteredNumber n)
    (div : d ∣ 2^(padicValNat 2 n)+1) :
    d*(∏ q∈seedComponent n d,(q+1)) =
      2^(∑ q∈seedComponent n d,(q+1).factorization 2) *
      3^(componentCost n d) * (∏ q∈seedComponent n d,q) := by
  classical
  let S := seedComponent n d
  obtain ⟨pr,ex,bal⟩ := registered_support_balance hn.1 hn.2.1 hn.2.2.1
  have sub : S⊆residualSupport n := filter_subset _ _
  have d0 := ne_zero_of_dvd_ne_zero (by positivity : 2^(padicValNat 2 n)+1≠0) div
  have bot : (∏ q∈S,q)≠0 := prod_ne_zero_iff.mpr (fun q h => (pr q (sub h)).ne_zero)
  have top : (∏ q∈S,(q+1))≠0 := prod_ne_zero_iff.mpr (fun q _ => Nat.succ_ne_zero q)
  change d*(∏ q∈S,(q+1)) = 2^(∑ q∈S,(q+1).factorization 2)*3^(componentCost n d)*(∏ q∈S,q)
  apply Nat.eq_of_factorization_eq (Nat.mul_ne_zero d0 top) (Nat.mul_ne_zero (by positivity) bot)
  intro p
  have support : (∑ q∈S,q.factorization p) = if p∈S then 1 else 0 := by
    calc
      _ = ∑ q∈S,if q=p then 1 else 0 := sum_congr rfl (fun q h => by rw [(pr q (sub h)).factorization,Finsupp.single_apply])
      _ = _ := sum_ite_eq' _ _ _
  rw [Nat.factorization_mul d0 top,Finsupp.add_apply,
    Nat.factorization_prod_apply (fun q _ => Nat.succ_ne_zero q),
    Nat.factorization_mul (by positivity) bot,Finsupp.add_apply,
    Nat.factorization_mul (by positivity) (by positivity),Finsupp.add_apply,
    Nat.factorization_prod_apply (fun q h => (pr q (sub h)).ne_zero),support,
    Nat.prime_two.factorization_pow,Nat.prime_three.factorization_pow,Finsupp.single_apply,Finsupp.single_apply]
  by_cases p2 : p=2
  · subst p
    have age := card_two_budget pr (fun m => ex 2 m (by decide)) bal
    have de := dvd_pow_self 2 (by omega : padicValNat 2 n≠0)
    have nd : ¬2∣d := fun h => (show ¬2∣2^(padicValNat 2 n)+1 by omega) (h.trans div)
    have no : 2∉S := fun h => ex 2 (sub h) (by decide)
    simp [Nat.factorization_eq_zero_of_not_dvd nd,no]
  · by_cases p3 : p=3
    · subst p
      have no : 3∉S := fun h => ex 3 (sub h) (by decide)
      simp [no,componentCost,S]
    · simpa [Ne.symm p2,Ne.symm p3,S] using component_coordinate hn div p p2 p3

theorem componentCost_le {n d : ℕ} (hn : RegisteredNumber n)
    (div : d ∣ 2^(padicValNat 2 n)+1) : componentCost n d ≤ 14 := by
  obtain ⟨pr,ex,bal⟩ := registered_support_balance hn.1 hn.2.1 hn.2.2.1
  have co := (balance_coordinates pr (fun m => ex 3 m (by decide)) bal).1
  have z0 : 2^(padicValNat 2 n)+1≠0 := Nat.succ_ne_zero _
  have val := (Nat.factorization_le_iff_dvd (ne_zero_of_dvd_ne_zero z0 div) z0).mpr div 3
  have sub : seedComponent n d ⊆ residualSupport n := filter_subset _ _
  exact (Nat.add_le_add val (sum_le_sum_of_subset (f := fun q => (q+1).factorization 3) sub)).trans co.le

theorem componentCost_mul {n d e : ℕ} (hn : RegisteredNumber n)
    (div : d*e ∣ 2^(padicValNat 2 n)+1) :
    componentCost n (d*e)=componentCost n d+componentCost n e := by
  classical
  let z := 2^(padicValNat 2 n)+1
  have z0 : z≠0 := Nat.succ_ne_zero _
  have both := ne_zero_of_dvd_ne_zero z0 div
  obtain ⟨d0,e0⟩ := mul_ne_zero_iff.mp both
  obtain ⟨pr,ex,bal⟩ := registered_support_balance hn.1 hn.2.1 hn.2.2.1
  have union : seedComponent n (d*e)=seedComponent n d ∪ seedComponent n e := by
    ext p
    simp only [seedComponent,mem_filter,mem_union]
    by_cases m : p∈residualSupport n
    · have qp := Nat.prime_of_mem_primeFactors (mem_of_mem_erase (componentRoot_mem hn m))
      simp [m,qp.dvd_mul]
    · simp [m]
  have disj : Disjoint (seedComponent n d) (seedComponent n e) := by
    apply disjoint_left.mpr
    intro p h k
    let q := componentRoot n p
    have root := componentRoot_mem hn (mem_filter.mp h).1
    have dm : q∣d := (mem_filter.mp h).2
    have em : q∣e := (mem_filter.mp k).2
    have qp := Nat.prime_of_mem_primeFactors (mem_of_mem_erase root)
    have no2 : q≠2 := fun a => ex 2 (a ▸ (seed_root_position hn root).1) (by decide)
    have val := (balance_coordinates pr (fun m => ex 3 m (by decide)) bal).2 q no2 (ne_of_mem_erase root)
    have lo := (Nat.factorization_le_iff_dvd both z0).mpr div q
    rw [Nat.factorization_mul d0 e0,Finsupp.add_apply] at lo
    have a := qp.factorization_pos_of_dvd d0 dm
    have b := qp.factorization_pos_of_dvd e0 em
    change (d.factorization q+e.factorization q)≤(2^(padicValNat 2 n)+1).factorization q at lo
    change 0<d.factorization q at a
    change 0<e.factorization q at b
    split at val <;> omega
  unfold componentCost
  rw [union,sum_union disj,Nat.factorization_mul d0 e0,Finsupp.add_apply]
  omega

theorem componentCost_mono {n d e : ℕ} (hn : RegisteredNumber n)
    (de : d∣e) (ez : e∣2^(padicValNat 2 n)+1) : componentCost n d≤componentCost n e := by
  obtain ⟨k,rfl⟩ := de
  rw [componentCost_mul hn ez]
  omega

theorem component_bounds {n d : ℕ} (hn : RegisteredNumber n)
    (div : d ∣ 2^(padicValNat 2 n)+1) :
    ∃ b : ℕ, d ≤ 2^b*3^(componentCost n d) ∧
      (2^b*3^(componentCost n d))*2^22 < d*3^14 := by
  classical
  let S := seedComponent n d
  let b := ∑ p∈S,(p+1).factorization 2
  let num := 2^b*3^(componentCost n d)
  let D := ∏ p∈S,p
  let N := ∏ p∈S,(p+1)
  let a := padicValNat 2 n
  have bal : d*N=num*D := seed_component_balance hn div
  obtain ⟨pr,_,full⟩ := registered_support_balance hn.1 hn.2.1 hn.2.2.1
  have sub : S⊆residualSupport n := filter_subset _ _
  have dp : 0<D := prod_pos fun p h => (pr p (sub h)).pos
  have top : D≤N := prod_le_prod' (fun p _ => Nat.le_succ p)
  have low : d*D ≤ num*D := bal ▸ (Nat.mul_le_mul_left d top)
  refine ⟨b,Nat.le_of_mul_le_mul_right low dp,?_⟩
  have each {p : ℕ} (h : p∈residualSupport n) : 1≤abundance p := by
    rw [abundance_eq,le_div_iff₀ (by exact_mod_cast (pr p h).pos : (0:ℚ)<p)]
    linarith
  have subA := prod_le_prod_of_subset_of_one_le (f:=abundance) sub
    (fun q h => zero_le_one.trans (each (sub h))) (fun q h _ => each h)
  rw [abundance_formula pr full] at subA
  have lt : (∏ p∈S,abundance p) < (3:ℚ)^14/2^22 := by
    apply subA.trans_lt
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    ring_nf
    linarith
  have dr : (0:ℚ)<D := by exact_mod_cast dp
  have eq : (∏ p∈S,abundance p)=(N:ℚ)/D := by
    simp [N,D,abundance_eq,prod_div_distrib]
  rw [eq,div_lt_div_iff₀ dr (by positivity)] at lt
  have ltN : N*2^22<D*3^14 := by rw [mul_comm D]; exact_mod_cast lt
  have dpos := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero (Nat.succ_ne_zero _) div)
  have strict := Nat.mul_lt_mul_of_pos_left ltN dpos
  change num*2^22 < d*3^14
  apply Nat.lt_of_mul_lt_mul_right (a:=D)
  calc
    num*2^22*D = (num*D)*2^22 := by ring
    _ = d*(N*2^22) := by rw [←bal]; ring
    _ < d*(D*3^14) := strict
    _ = d*3^14*D := by ring

end Erdos1052SeedBudget
