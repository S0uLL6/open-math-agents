import SeedBudget.RunCharacters

namespace Erdos1052SeedBudget

open Finset ForestSix
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (tail_bound)

@[expose] def layerEndpoint (t j : ℕ) := runTerm (2^t-1) j
private def ratioAt (t j : ℕ) : ℚ := (2:ℚ)^(t+j)/(layerEndpoint t j:ℚ)

private theorem endpoint_pos (t j : ℕ) : 0<layerEndpoint t j := Nat.succ_pos _

private theorem ratio_bounds {t j : ℕ} (ht : 3≤t) :
    1+1/(2:ℚ)^t < ratioAt t j ∧ ratioAt t j ≤ geometric (2^t-1) := by
  have big := Nat.pow_le_pow_right (by decide : 0<2) ht
  have a : (8:ℚ)≤2^t := by exact_mod_cast big
  have d : (1:ℚ)≤2^j := one_le_pow₀ (by norm_num)
  have form : (layerEndpoint t j:ℚ) = 2^j*((2:ℚ)^t-2)+1 := by
    unfold layerEndpoint runTerm
    push_cast [Nat.cast_sub (by omega : 1≤2^t),Nat.cast_sub (by omega : 1≤2^t-1)]
    ring
  have pos : (0:ℚ)<layerEndpoint t j := by exact_mod_cast endpoint_pos t j
  constructor
  · rw [ratioAt,lt_div_iff₀ pos,pow_add]
    have help : (layerEndpoint t j:ℚ) ≤ 2^j*((2:ℚ)^t-1) := by rw [form]; linarith
    have x : 0<(2:ℚ)^t := by positivity
    have strict : (1+1/(2:ℚ)^t)*((2:ℚ)^t-1) < 2^t := by field_simp; nlinarith
    calc
      _ ≤ (1+1/(2:ℚ)^t)*(2^j*((2:ℚ)^t-1)) := mul_le_mul_of_nonneg_left help (by positivity)
      _ = ((1+1/(2:ℚ)^t)*((2:ℚ)^t-1))*2^j := by ring
      _ < _ := mul_lt_mul_of_pos_right strict (by positivity)
  · rw [ratioAt,geometric,Nat.cast_sub (by omega : 1≤2^t),Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one,
      div_le_div_iff₀ pos (by linarith),form,pow_add]
    nlinarith only [a]

private theorem ratio_cap {T : Finset ℕ} (j : ℕ → ℕ) {r : ℕ} (rmin : 3≤r) (lo : ∀ t∈T,r≤t) :
    (∏ t∈T,ratioAt t (j t)) ≤ (2:ℚ)^r/(2^r-4) := by
  let s (t : ℕ) := 2^t-1
  have bound {t : ℕ} (h : 3≤t) : 8≤2^t := Nat.pow_le_pow_right (by decide : 0<2) h
  have ne {t : ℕ} : 1≤2^t := Nat.one_le_two_pow
  have inc : StrictMono s := by
    intro i k lt
    have d := Nat.pow_lt_pow_right (by decide : 1<2) lt
    have pos := Nat.two_pow_pos i
    dsimp [s]
    omega
  have hdr : 4≤s r := by dsimp [s]; have := bound rmin; omega
  have lower (q : ℕ) (h : q∈T.image s) : s r≤q := by
    obtain ⟨t,ht,rfl⟩ := mem_image.mp h
    exact inc.monotone (lo t ht)
  have sparse (q : ℕ) (hq : q∈T.image s) (v : ℕ) (hv : v∈T.image s) (lt : q<v) : 2*q+1≤v := by
    obtain ⟨t,_,rfl⟩ := mem_image.mp hq
    obtain ⟨k,_,rfl⟩ := mem_image.mp hv
    have le := Nat.pow_le_pow_right (by decide : 0<2) (show t+1≤k from inc.lt_iff_lt.mp lt)
    rw [pow_succ] at le
    dsimp [s]
    have := @ne t
    omega
  have cap := tail_bound _ (T.image s) (s r) rfl hdr lower sparse
  rw [prod_image (fun i _ k _ h => inc.injective h)] at cap
  have prods := prod_le_prod (fun t (_ : t∈T) => by unfold ratioAt; positivity)
    (fun t ht => (ratio_bounds (j:=j t) (rmin.trans (lo t ht))).2)
  apply prods.trans
  change (∏ t∈T,((s t:ℚ)+1)/((s t:ℚ)-1))≤_
  apply cap.trans
  dsimp [s]
  push_cast [Nat.cast_sub (@ne r)]
  ring_nf
  exact le_rfl

/-- A seed quotient supported entirely on complete Mersenne runs must
use the run with Mersenne exponent exactly u+1. -/
theorem pure_layer_start {u p : ℕ} (even : Even u) (umin : 4≤u) (pmin : 3≤p)
    (T : Finset ℕ) (j : ℕ → ℕ) (odd : ∀ t∈T,Odd t) (minimum : ∀ t∈T,4≤t)
    (layer : (2^u+1)*(∏ t∈T,layerEndpoint t (j t))=2^(u*p)+1) : u+1∈T := by
  let B := ∑ t∈T,(t+j t)
  let C := u*(p-1)
  let P : ℚ := ∏ t∈T,(layerEndpoint t (j t):ℚ)
  let x : ℚ := 2^u
  let y : ℚ := 2^C
  have pos : 0<P := prod_pos fun t _ => by exact_mod_cast endpoint_pos t (j t)
  have prod : (∏ t∈T,ratioAt t (j t)) = (2:ℚ)^B/P := by
    simp only [ratioAt,B,P,prod_div_distrib,prod_pow_eq_pow_sum]
  have xb : 16≤x := by dsimp [x]; exact_mod_cast (Nat.pow_le_pow_right (by decide : 0<2) umin)
  have uy : u≤C := by
    have le := Nat.mul_le_mul_left u (show 1≤p-1 by omega)
    simpa [C] using le
  have yb : x≤y := pow_le_pow_right₀ (by norm_num) uy
  have cp : u*p=u+C := by
    dsimp [C]
    calc
      u*p = u*(1+(p-1)) := by congr 1; omega
      _ = _ := by ring
  have eq : (x+1)*P=x*y+1 := by
    dsimp [P,x,y]
    have cast := congrArg (fun z : ℕ => (z:ℚ)) layer
    push_cast at cast
    rwa [cp,pow_add] at cast
  have ylow : 1+3/(4*x)<y/P := by
    rw [lt_div_iff₀ pos]
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left yb (show 0≤x by linarith),
      mul_pos (show 0<x by linarith) (show 0<y-5 by linarith)]
  have yup : y/P<1+1/x := by
    rw [div_lt_iff₀ pos]
    field_simp
    nlinarith
  have one (t : ℕ) (h : t∈T) : 1≤ratioAt t (j t) :=
    (show 1≤1+1/(2:ℚ)^t by linarith [show (0:ℚ)≤1/2^t by positivity]).trans ((ratio_bounds (j:=j t) (by have := minimum t h; omega : 3≤t)).1.le)
  have bot := one_le_prod one
  rw [prod] at bot
  have top := ratio_cap j (by decide : 3≤4) minimum
  rw [prod] at top
  norm_num at top
  have betweenB : P≤(2:ℚ)^B ∧ (2:ℚ)^B<2*P := by
    constructor
    · simpa using (le_div_iff₀ pos).mp bot
    · exact (div_lt_iff₀ pos).mp (top.trans_lt (by norm_num))
  have betweenC : P≤y ∧ y<2*P := by
    constructor
    · have h : 1≤y/P := by
        have nn : 0≤(3:ℚ)/(4*x) := by positivity
        linarith
      simpa using (le_div_iff₀ pos).mp h
    · have h : 1/x<1 := (div_lt_one (by linarith)).mpr (by linarith)
      exact (div_lt_iff₀ pos).mp (by linarith)
  have same : B=C := by
    rcases lt_trichotomy B C with h|h|h
    · have le := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) (show B+1≤C by omega)
      rw [pow_succ] at le
      change _ ≤ y at le
      linarith
    · exact h
    · have le := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) (show C+1≤B by omega)
      rw [pow_succ] at le
      change y*2 ≤ _ at le
      linarith
  rw [same] at prod
  change (∏ t∈T,ratioAt t (j t))=y/P at prod
  have lower (t : ℕ) (ht : t∈T) : u<t := by
    by_contra! le
    have sub : ({t}:Finset ℕ) ⊆ T := singleton_subset_iff.mpr ht
    have lim := prod_le_prod_of_subset_of_one_le (f:=fun k => ratioAt k (j k)) sub
      (fun k h => zero_le_one.trans (one k (sub h))) (fun k h _ => one k h)
    simp only [prod_singleton] at lim
    rw [prod] at lim
    have size : (2:ℚ)^t ≤ x := pow_le_pow_right₀ (by norm_num) le
    have rev := one_div_le_one_div_of_le (by positivity : 0<(2:ℚ)^t) size
    have bump := (ratio_bounds (j:=j t) (by have := minimum t ht; omega : 3≤t)).1
    linarith
  by_contra no
  have gap (t : ℕ) (ht : t∈T) : u+3≤t := by
    obtain ⟨k,hk⟩ := even
    obtain ⟨l,hl⟩ := odd t ht
    have low := lower t ht
    have ne : t≠u+1 := by rintro rfl; exact no ht
    omega
  have small := ratio_cap j (by omega : 3≤u+3) gap
  rw [prod,pow_add] at small
  change y/P ≤ x*2^3/(x*2^3-4) at small
  have imp : x*2^3/(x*2^3-4)<1+3/(4*x) := by
    rw [div_lt_iff₀ (by linarith)]
    field_simp
    nlinarith
  linarith

end Erdos1052SeedBudget
