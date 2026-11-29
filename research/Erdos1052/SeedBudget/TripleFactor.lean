import SeedBudget.HalfGap

namespace Erdos1052SeedBudget
open Finset ForestSix

private theorem component_split {n d e : ℕ} (hn : RegisteredNumber n) (div : d*e∣2^(padicValNat 2 n)+1) :
    seedComponent n (d*e)=seedComponent n d ∪ seedComponent n e ∧ Disjoint (seedComponent n d) (seedComponent n e) := by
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
  exact ⟨union,disj⟩

private theorem den_cap (k : ℕ) :
    (∏ q∈Icc 1 (2^k : ℕ),q) ≤ (2:ℕ)^(k*2^k) := by
  calc
    _ ≤ ∏ _q∈Icc 1 (2^k : ℕ),(2^k:ℕ) := prod_le_prod' (fun q h => (mem_Icc.mp h).2)
    _ = _ := by rw [prod_const,Nat.card_Icc,←pow_mul]; simp

private theorem scale_large {D K p : ℕ} (bound : D≤2^K) (large : K+12≤p) : 2187*D<2^p := by
  have pow := Nat.pow_le_pow_right (by decide : 0<2) large
  rw [pow_add] at pow
  change 2^K*4096≤2^p at pow
  have pos := Nat.two_pow_pos K
  omega

/-- The original finite table gives an explicit uniform bound in the entire 3p branch. -/
theorem triple_factor_bound {n p : ℕ} (hn : RegisteredNumber n) (odd : Odd p)
    (form : padicValNat 2 n=3*p) : p<33*2^33+12 := by
  classical
  by_contra! huge
  have large : 64≤p := by omega
  let X := 2^p
  let d := X+1
  let e := X^2-X+1
  have xp : 1≤X := Nat.one_le_two_pow
  have xx : X≤X^2 := by nlinarith
  have e_id : e+X=X^2+1 := by dsimp [e]; omega
  have cube : padicValNat 2 n=p*3 := by omega
  have key : d*e=2^(padicValNat 2 n)+1 := by
    rw [cube,pow_mul]; change (X+1)*e=X^3+1
    nlinarith [congrArg (X*·) e_id]
  have hit := dvd_of_eq key
  obtain ⟨un,dj⟩ := component_split hn hit
  obtain ⟨_,ab⟩ := proper_odd_subseed_balance hn (by omega : 6≤p) odd (by decide : Odd 3) (by decide) cube
  have no : 17∉seedComponent n e := by
    apply disjoint_left.mp dj
    by_contra miss
    exact HalfForest.absent_seventeen_half_exclusion (HalfForest.component_admissible hn miss
      (proper_odd_subseed_balance hn (by omega : 6≤p) odd (by decide : Odd 3) (by decide) cube).1) large ab
  have xd : 3∣d := by simpa [d,X] using Odd.nat_add_dvd_pow_add_pow 2 1 odd
  have ed : 3∣e := by
    have mod : X%3=2 := by change 3∣X+1 at xd; omega
    have eq := congrArg (·%3) e_id
    rw [Nat.add_mod e X, Nat.add_mod (X^2) 1, Nat.pow_mod X 2 3, mod] at eq
    norm_num at eq
    omega
  have cost := componentCost_mul hn hit
  rw [key,total_component_cost hn] at cost
  have base := proper_odd_subseed_cost hn (by omega : 6≤p) odd (by decide : Odd 3) (by decide) cube
  change componentCost n d=7 at base
  have ep : 0<e := by dsimp [e]; omega
  have tern := Nat.prime_three.factorization_pos_of_dvd ep.ne' ed
  have budget : (∑ r∈seedComponent n e,(r+1).factorization 3)≤6 := by
    change 14=componentCost n d+(e.factorization 3+_) at cost
    omega
  have hS := HalfForest.component_admissible hn no budget
  let A : ℚ := ∏ r∈seedComponent n d,abundance r
  let B : ℚ := ∏ r∈seedComponent n e,abundance r
  let x : ℚ := 2^p
  have whole : seedComponent n (d*e)=residualSupport n := by
    rw [key]; ext r
    exact ⟨fun h => (mem_filter.mp h).1,fun h => mem_filter.mpr ⟨h,Nat.dvd_of_mem_primeFactors (mem_erase.mp (componentRoot_mem hn h)).2⟩⟩
  obtain ⟨pr,_,bal⟩ := registered_support_balance hn.1 hn.2.1 hn.2.2.1
  have prod := abundance_formula pr bal
  rw [←whole,un,prod_union dj,cube,pow_mul] at prod
  change A*B=3^14*x^3/(2^22*(x^3+1)) at prod
  change A*(x+1)*2048=2187*x at ab
  have xpos : 0<x := by dsimp [x]; positivity
  have identity : B*2048*(x^3+1)=2187*x^2*(x+1) := by
    field_simp at prod
    apply (mul_left_cancel₀ (show (2187:ℚ)*x≠0 by positivity))
    linear_combination (x+1) * prod - B*2048*(x^3+1)*ab
  have one : 1≤x := by dsimp only [x]; exact one_le_pow₀ (by norm_num)
  have x2 : 1≤x^2 := by nlinarith [sq_nonneg (x-1)]
  have denpos : 0<x^3+1 := by positivity
  have lo : 2187≤B*2048 := by
    apply le_of_mul_le_mul_right (a:=x^3+1) _ denpos
    nlinarith only [identity,x2]
  have gap : 2187*(HalfForest.gapDen:ℚ)<x := by
    have D : HalfForest.gapDen≤2^(33*2^33) := by unfold HalfForest.gapDen; exact den_cap 33
    dsimp only [x]
    exact_mod_cast scale_large D huge
  have gd : (0:ℚ)<HalfForest.gapDen := by exact_mod_cast HalfForest.gapDen_pos
  have hi : B*2048<2187+1/(HalfForest.gapDen:ℚ) := by
    apply (lt_of_mul_lt_mul_right (a:=x^3+1) _ denpos.le)
    rw [identity]
    field_simp [gd.ne']
    nlinarith only [mul_lt_mul_of_pos_right gap (sq_pos_of_pos xpos),gd]
  apply HalfForest.two_sided_exclusion hS _ hi
  change 2187*(2:ℚ)^64/(2048*(2^64+1))≤B
  apply (div_le_iff₀ (by positivity)).mpr
  nlinarith only [mul_le_mul_of_nonneg_right lo (show (0:ℚ)≤2^64+1 by positivity)]

/-- The odd two-root cases that still need exponent bounds are primes and prime squares. -/
theorem exact_H3_iff_even_prime_square :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 ↔
      ∃ B : ℕ, ∀ n, RegisteredNumber n → 2≤(seedRoots n).card →
        (Even (padicValNat 2 n) ∨ (padicValNat 2 n).Prime ∨
          ∃ p : ℕ,p.Prime ∧ padicValNat 2 n=p*p) → padicValNat 2 n≤B := by
  constructor
  · intro sol
    obtain ⟨B,h⟩ := exact_H3_iff_two_seed_roots.mp sol
    exact ⟨B,fun n hn r _ => h n hn r⟩
  · rintro ⟨B,h⟩
    apply exact_H3_iff_two_seed_roots.mpr
    refine ⟨max B (3*(33*2^33+12)),fun n hn r => ?_⟩
    have use := fun c => (h n hn r c).trans (le_max_left B (3*(33*2^33+12)))
    rcases Nat.even_or_odd (padicValNat 2 n) with e|o
    · exact use (Or.inl e)
    rcases odd_exponent_three_forms hn o with pr|⟨p,pp,big,sq|tr⟩
    · exact use (Or.inr (Or.inl pr))
    · exact use (Or.inr (Or.inr ⟨p,pp,sq⟩))
    · have hb := triple_factor_bound hn (pp.odd_of_ne_two (by omega)) tr
      rw [tr]
      exact (Nat.mul_le_mul_left 3 hb.le).trans (le_max_right _ _)

end Erdos1052SeedBudget
