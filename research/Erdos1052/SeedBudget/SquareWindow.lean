import SeedBudget.SevenCertificate
import SeedBudget.DyadicCofactor

namespace Erdos1052SeedBudget
open Finset ForestSix

private theorem seven_base_abundance {n u : ℕ} (hn : RegisteredNumber n) (big : 6≤u)
    (hit : 2^u+1∣2^(padicValNat 2 n)+1) (cost : componentCost n (2^u+1)=7) :
    (∏ p∈seedComponent n (2^u+1),abundance p)*((2:ℚ)^u+1)*2048=2187*2^u := by
  let w := 2^u+1
  let S := seedComponent n w
  let A : ℚ := ∏ p∈S,abundance p
  let b := ∑ p∈S,(p+1).factorization 2
  have eq := component_abundance hn hit
  rw [cost] at eq
  push_cast at eq
  change A*((2:ℚ)^u+1)=2^b*2187 at eq
  obtain ⟨lo,hi⟩ := component_interval (w:=w) hn
  change 1≤A at lo
  change A<2 at hi
  have xp : (64:ℚ)≤2^u := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) big
  have lower := mul_le_mul_of_nonneg_right lo (by positivity : (0:ℚ)≤2^u+1)
  have upper := mul_lt_mul_of_pos_right hi (by positivity : (0:ℚ)<2^u+1)
  have shape : b+11=u := by
    by_contra ort
    rcases lt_or_gt_of_ne ort with lt|gt
    · have e := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) (by omega : b+12≤u)
      rw [pow_add] at e; norm_num at e
      linarith [show (0:ℚ)<2^b by positivity]
    · have e := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) (by omega : u≤b+10)
      rw [pow_add] at e; norm_num at e
      linarith
  change A*((2:ℚ)^u+1)*2048=_
  rw [eq,←shape,pow_add]
  ring

theorem seven_subfactor_bound_of_table (tableClosed : SevenWindow.searchClosed 57 4 ∅=true)
    {n p k : ℕ} (hn : RegisteredNumber n) (ok : Odd k) (k2 : 2≤k)
    (form : padicValNat 2 n=p*k) (seven : componentCost n (2^p+1)=7) : p<61*61*68+12 := by
  classical
  by_contra! hp
  obtain ⟨w,hw⟩ := seed_div ok form
  have key := hw.symm
  have big : 64≤p := by omega
  let d := 2^p+1
  let S := seedComponent n w
  have hit : d*w∣2^(padicValNat 2 n)+1 := dvd_of_eq key
  obtain ⟨un,dj⟩ := component_split hn hit
  have ab := seven_base_abundance hn (by omega : 6≤p) (seed_div ok form) seven
  have no : 17∉S := by
    apply disjoint_left.mp dj
    by_contra miss
    have budget : (∑ q∈seedComponent n d,(q+1).factorization 3)≤7 := by
      change d.factorization 3+(∑ q∈seedComponent n d,(q+1).factorization 3)=7 at seven
      omega
    apply SevenWindow.two_sided_exclusion tableClosed (SevenWindow.component_admissible hn miss budget)
    · apply (div_le_iff₀ (by positivity)).mpr
      apply le_of_mul_le_mul_right (a:=(2:ℚ)^p+1) _ (by positivity)
      have x64 : (2:ℚ)^64≤2^p := pow_le_pow_right₀ (by norm_num) big
      nlinarith only [congrArg (·*((2:ℚ)^64+1)) ab,x64]
    · have gd : (0:ℚ)<SevenWindow.gapDen := by exact_mod_cast SevenWindow.gapDen_pos
      apply lt_of_le_of_lt _ (lt_add_of_pos_right _ (one_div_pos.mpr gd))
      apply le_of_mul_le_mul_right (a:=(2:ℚ)^p+1) _ (by positivity)
      linarith only [ab,show ((∏ q∈seedComponent n d,abundance q)*2048)*((2:ℚ)^p+1)=
        (∏ q∈seedComponent n (2^p+1),abundance q)*(2^p+1)*2048 by dsimp [d]; ring]
  have cost := componentCost_mul hn hit
  rw [key,total_component_cost hn] at cost
  change componentCost n d=7 at seven
  change 14=componentCost n d+(w.factorization 3+∑ t∈S,(t+1).factorization 3) at cost
  have adm := SevenWindow.component_admissible hn no (show (∑ t∈S,(t+1).factorization 3)≤7 by omega)
  let A : ℚ := ∏ t∈seedComponent n d,abundance t
  let B : ℚ := ∏ t∈S,abundance t
  let x : ℚ := 2^p
  let y : ℚ := 2^(padicValNat 2 n)
  have whole : seedComponent n (d*w)=residualSupport n := by
    rw [key]; ext t
    exact ⟨fun h => (mem_filter.mp h).1,fun h => mem_filter.mpr ⟨h,Nat.dvd_of_mem_primeFactors (mem_erase.mp (componentRoot_mem hn h)).2⟩⟩
  obtain ⟨pr,_,bal⟩ := registered_support_balance hn.1 hn.2.1 hn.2.2.1
  have prod := abundance_formula pr bal
  rw [←whole,un,prod_union dj] at prod
  change A*B=3^14*y/(2^22*(y+1)) at prod
  change A*(x+1)*2048=2187*x at ab
  have xp : 0<x := by dsimp [x]; positivity
  have yp : 0<y := by dsimp [y]; positivity
  have xy : x≤y := by
    apply pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2)
    rw [form]; exact Nat.le_mul_of_pos_right _ (by omega)
  have eq : B*2048*(x*(y+1))=2187*y*(x+1) := by
    field_simp at prod
    linear_combination ((x+1)*prod-B*(y+1)*2048*ab)/2187
  have lo : 2187≤B*2048 := by
    apply le_of_mul_le_mul_right (a:=x*(y+1)) _ (by positivity)
    rw [eq]; nlinarith only [xy]
  have gap : 2187*(SevenWindow.gapDen:ℚ)<x := by
    have D : SevenWindow.gapDen≤2^(61*61*68) := by unfold SevenWindow.gapDen; exact le_rfl
    dsimp only [x]
    exact_mod_cast half_scale_large D hp
  have gd : (0:ℚ)<SevenWindow.gapDen := by exact_mod_cast SevenWindow.gapDen_pos
  have hi : B*2048<2187+1/(SevenWindow.gapDen:ℚ) := by
    apply lt_of_mul_lt_mul_right (a:=x*(y+1)) _ (by positivity)
    rw [eq]; field_simp [gd.ne']
    nlinarith only [mul_lt_mul_of_pos_right gap yp,mul_pos gd xp,xp]
  apply SevenWindow.two_sided_exclusion tableClosed adm _ hi
  change 2187*(2:ℚ)^64/(2048*(2^64+1))≤B
  apply (div_le_iff₀ (by positivity)).mpr
  nlinarith only [mul_le_mul_of_nonneg_right lo (show (0:ℚ)≤2^64+1 by positivity)]

theorem odd_subfactor_bound_of_table (tableClosed : SevenWindow.searchClosed 57 4 ∅=true)
    {n p k : ℕ} (hn : RegisteredNumber n) (op : Odd p) (ok : Odd k) (k2 : 2≤k)
    (form : padicValNat 2 n=p*k) : p<61*61*68+12 := by
  by_cases big : 6≤p
  · exact seven_subfactor_bound_of_table tableClosed hn ok k2 form (proper_odd_subseed_cost hn big op ok k2 form)
  · omega

theorem mixed_even_height_sharp_of_table (tableClosed : SevenWindow.searchClosed 57 4 ∅=true)
    {n e v : ℕ} (hn : RegisteredNumber n) (ov : Odd v) (v2 : 2≤v)
    (form : padicValNat 2 n=2^e*v) : e≤17 := by
  by_contra! hi
  have bound := seven_subfactor_bound_of_table tableClosed hn ov v2 form (dyadic_base_seven hn (by omega) ov v2 form)
  have big := Nat.pow_le_pow_right (by decide : 0<2) (show 18≤e by omega)
  omega

theorem mixed_even_height_of_table (tableClosed : SevenWindow.searchClosed 57 4 ∅=true)
    {n e v : ℕ} (hn : RegisteredNumber n) (ov : Odd v) (v2 : 2≤v)
    (form : padicValNat 2 n=2^e*v) : e≤66 :=
  (mixed_even_height_sharp_of_table tableClosed hn ov v2 form).trans (by decide)

theorem exact_H3_iff_even_prime_of_table (tableClosed : SevenWindow.searchClosed 57 4 ∅=true) :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 ↔
      ∃ B : ℕ, ∀ n, RegisteredNumber n → 2≤(seedRoots n).card →
        (Even (padicValNat 2 n) ∨ (padicValNat 2 n).Prime) → padicValNat 2 n≤B := by
  constructor
  · intro sol
    obtain ⟨B,h⟩ := exact_H3_iff_two_seed_roots.mp sol
    exact ⟨B,fun n hn roots _ => h n hn roots⟩
  · rintro ⟨B,h⟩
    apply exact_H3_iff_even_prime_square.mpr
    refine ⟨max B ((61*61*68+12)^2),fun n hn roots shape => ?_⟩
    rcases shape with ev|pr|⟨p,pp,form⟩
    · exact (h n hn roots (Or.inl ev)).trans (le_max_left _ _)
    · exact (h n hn roots (Or.inr pr)).trans (le_max_left _ _)
    have hb : p≤61*61*68+12 := by
      by_cases eq : p=2
      · omega
      have op := pp.odd_of_ne_two eq
      exact (odd_subfactor_bound_of_table tableClosed hn op op pp.two_le form).le
    rw [form,←pow_two]
    exact (Nat.pow_le_pow_left hb 2).trans (le_max_right _ _)

end Erdos1052SeedBudget
