module

public import SixPrimeFourthSupport
public import SixPrimeClosure

public section

namespace Erdos373ThirdSupport

open Finset Erdos373PrimePowerNeighbors Erdos373FactorialWeight
open Erdos373SixPrime (total)

@[expose] def support : Finset ℕ := {5,7,11,13,19,23}

private def candidates : List ℕ := [2,3,5,7,14,15,23,25,27,28]

private def cost (a : ℕ) : ℕ :=
  if a=2 then 5 else if a=3 then 13 else if a=5 then 11 else if a=7 then 10 else
  if a=14 then 7 else if a=15 then 3 else if a=23 then 1 else if a=25 then 1 else
  if a=27 then 11 else if a=28 then 7 else 14

private def modulus : ℕ := 2^18*3^9

private def part (a : ℕ) := supportPart support a.factorial

private def smallPart (a : ℕ) := ∏ p ∈ support, shortWeight a p

private theorem primes : ∀ p ∈ support, p.Prime ∧ 5 ≤ p := by decide

private theorem cost_positive (a : ℕ) : 0<cost a := by
  unfold cost
  split_ifs <;> decide

private theorem candidate_of_cost {a : ℕ} (h : cost a≤13) : a∈candidates := by
  unfold cost at h
  split_ifs at h <;> simp_all [candidates]

private theorem candidate_small {a : ℕ} (h : a∈candidates) : a<180 := by
  simp [candidates] at h
  omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem small_cert : ∀ a : Fin 180, 2 ≤ a.val → a.val ≠ 26 →
    8^cost a*(smallPart a)^2 ≤ 7^cost a*a.val.factorial := by decide

set_option maxRecDepth 4096 in
private theorem large_factorial (a : ℕ) (ha : 180 ≤ a) :
    8^14*64^a ≤ 7^14*a.factorial := by
  induction a, ha using Nat.le_induction with
  | base => decide
  | succ a h ih =>
    rw [Nat.factorial_succ,pow_succ]
    calc 8^14*(64^a*64) = (8^14*64^a)*64 := (Nat.mul_assoc _ _ _).symm
         _ ≤ (7^14*a.factorial)*(a+1) := Nat.mul_le_mul ih (by omega)
         _ = 7^14*((a+1)*a.factorial) := by ring

private theorem part_small {a : ℕ} (ha : a<180) : part a = smallPart a :=
  small_part_eq ha support primes

private theorem bound {a : ℕ} (ha : 2 ≤ a) (hne : a ≠ 26) :
    8^cost a*(part a)^2 ≤ 7^cost a*a.factorial := by
  by_cases hs : a<180
  · rw [part_small hs]
    exact small_cert ⟨a,hs⟩ ha hne
  · have h := Erdos373ExceptionalDyadic.eighth_bound
      (by decide : support ∈ exceptionalSupports) (by omega : 0<a)
    change (part a)^8 ≤ 2^(18*a) at h
    have large : (part a)^2 ≤ 64^a := by
      have he : (64^a)^4 = 2^(24*a) := by
        rw [show (64:ℕ)=2^6 by decide, ←pow_mul, ←pow_mul]
        congr 1
        omega
      apply (Nat.pow_le_pow_iff_left (by decide : 4 ≠ 0)).mp
      rw [he,←pow_mul]
      exact h.trans (Nat.pow_le_pow_right (by decide) (by omega))
    have hc : cost a = 14 := by
      unfold cost
      split_ifs <;> omega
    rw [hc]
    exact (Nat.mul_le_mul_left _ large).trans (large_factorial a (by omega))

private theorem total_weight (t : List ℕ) (ha : ∀ a∈t,2≤a) (hne : 26 ∉ t) :
    8^total cost t*(supportPart support (t.map Nat.factorial).prod)^2 ≤
      7^total cost t*(t.map Nat.factorial).prod := by
  induction t with
  | nil => simp [total,supportPart]
  | cons a t ih =>
    have head := bound (ha a List.mem_cons_self) (fun e => hne (e ▸ List.mem_cons_self))
    have tail := ih (fun b hb => ha b (List.mem_cons_of_mem _ hb)) (fun hb => hne (List.mem_cons_of_mem _ hb))
    simp only [total,List.map_cons,List.sum_cons,List.prod_cons,pow_add]
    rw [supportPart_mul (fun p hp => (primes p hp).1)
      (Nat.factorial_ne_zero _) (factorialProduct_pos t).ne',mul_pow]
    convert Nat.mul_le_mul head tail using 1 <;> (try unfold part) <;> simp only [total] <;> ring

private theorem cost_bound_of_weight {x y D b : ℕ} (hx : 0<x) (hy : y≤x+1)
    (close : D*7^(b+1)*(x+1) < 8^(b+1)*x)
    {c : ℕ} (hw : 8^c*x^2 ≤ D*7^c*(x*y)) : c≤b := by
  by_contra! hh
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show b+1≤c by omega)
  have hk7 : 7^k≤8^k := Nat.pow_le_pow_left (by decide) _
  have low : 7^k*(8^(b+1)*x^2) ≤ 8^k*(8^(b+1)*x^2) :=
    Nat.mul_le_mul_right _ hk7
  have le : 7^k*(8^(b+1)*x^2) ≤ 7^k*(D*7^(b+1)*(x*y)) := by
    rw [hk,pow_add,pow_add] at hw
    exact low.trans (by simpa only [pow_add, Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using hw)
  have cmp := Nat.le_of_mul_le_mul_left le (pow_pos (by decide) _)
  have opposed := Nat.mul_lt_mul_of_pos_right
    ((Nat.mul_le_mul_left (D*7^(b+1)) hy).trans_lt close) hx
  exact (not_lt_of_ge cmp) (by simpa only [pow_two,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using opposed)

private theorem total_pos {t : List ℕ} (hn : t ≠ []) : 0<total cost t := by
  cases t with
  | nil => contradiction
  | cons a t =>
    change 0 < cost a + total cost t
    have := cost_positive a
    omega

private theorem cost_le_total {t : List ℕ} {a : ℕ} (hm : a∈t) : cost a≤total cost t := by
  induction t with
  | nil => simp at hm
  | cons b t ih =>
    change cost a ≤ cost b + total cost t
    rcases List.mem_cons.mp hm with rfl | hm
    · omega
    · have := ih hm; omega

private def without (a : ℕ) (l : List ℕ) := l.filter (fun p => p != a)

private theorem split_product (f : ℕ → ℕ) (a : ℕ) (l : List ℕ) :
    (l.map f).prod = f a ^ l.count a * ((without a l).map f).prod := by
  induction l with
  | nil => simp [without]
  | cons p l ih =>
    by_cases h : p = a
    · subst p
      simp only [without,List.filter_cons,List.map_cons,List.prod_cons,List.count_cons]
      simp [ih,without,pow_succ,Nat.mul_comm,Nat.mul_assoc]
    · simp [without,h,ih,Nat.mul_left_comm]

private theorem split_sum (f : ℕ → ℕ) (a : ℕ) (l : List ℕ) :
    total f l = l.count a*f a + total f (without a l) := by
  induction l with
  | nil => simp [without,total]
  | cons p l ih =>
    change f p+total f l = _
    by_cases h : p = a
    · subst p
      simp [without,ih,Nat.succ_mul,Nat.add_assoc,Nat.add_comm]
    · simp [without,h,total] at ih ⊢
      omega

private def avoids : List ℕ → ℕ → ℕ → Bool
  | [], _, r => !(r == 1 || r == modulus-1)
  | a::t, b, r => (List.range (b/cost a+1)).all fun k =>
      avoids t (b-k*cost a) ((r*(smallPart a%modulus)^k)%modulus)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem certificate : avoids candidates 13 (smallPart 26 % modulus) = true := by decide

private theorem sound {choices : List ℕ} (hc : ∀ a∈choices,a∈candidates)
    (t : List ℕ) (hin : ∀ a∈t,a∈choices) {b r : ℕ}
    (hcost : total cost t≤b) (hr : r<modulus) (h : avoids choices b r=true) :
    (r*(t.map part).prod)%modulus ≠ 1 ∧ (r*(t.map part).prod)%modulus ≠ modulus-1 := by
  induction choices generalizing t b r with
  | nil =>
    have ht : t=[] := by
      cases t with
      | nil => rfl
      | cons a t => exact False.elim (by simpa using hin a List.mem_cons_self)
    subst t
    simpa [avoids,Nat.mod_eq_of_lt hr] using h
  | cons a choices ih =>
    have ha := hc a List.mem_cons_self
    let k := t.count a
    let rest := without a t
    have hspl : total cost t = k*cost a + total cost rest := split_sum cost a t
    have hfuel : k < b/cost a+1 := by
      have hle := (Nat.le_div_iff_mul_le (cost_positive a)).mpr (by omega : k*cost a ≤ b)
      omega
    have hb : total cost rest ≤ b-k*cost a := by omega
    have hrest (p : ℕ) (hp : p ∈ rest) : p ∈ choices := by
      obtain ⟨hmem,hne⟩ := List.mem_filter.mp hp
      exact (List.mem_cons.mp (hin p hmem)).resolve_left (by simpa using hne)
    have hh := ih (fun p hp => hc p (List.mem_cons_of_mem _ hp)) rest hrest hb
      (Nat.mod_lt _ (by decide : 0 < modulus))
      ((List.all_eq_true.mp h) k (List.mem_range.mpr hfuel))
    have hpow : (smallPart a%modulus)^k ≡ (part a)^k [MOD modulus] := by
      rw [part_small (candidate_small ha)]
      exact (Nat.mod_modEq _ _).pow k
    have hcong :
        ((r*(smallPart a%modulus)^k)%modulus)*(rest.map part).prod ≡ r*(t.map part).prod [MOD modulus] := by
      have hm := (Nat.mod_modEq (r*(smallPart a%modulus)^k) modulus).trans
        ((Nat.ModEq.refl r).mul hpow)
      convert hm.mul (Nat.ModEq.refl (rest.map part).prod) using 1
      rw [split_product part a t]
      exact (Nat.mul_assoc _ _ _).symm
    change _ % modulus = _ % modulus at hcong
    rwa [hcong] at hh

private theorem sideValue {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hs : x.primeFactors = support) (hc : x.Coprime y) : supportPart support (x*y) = x := by
  rw [←hs]
  exact Erdos373ExceptionalDyadic.supportPart_eq hx hy hc

private theorem adjacent_signs {x y : ℕ} (hadj : x+1=y ∨ y+1=x) (hd : modulus ∣ y) :
    x%modulus=1 ∨ x%modulus=modulus-1 := by
  have hm := Nat.mod_eq_zero_of_dvd hd
  rcases hadj with h|h
  · right
    have hrem := Nat.mod_lt x (by decide : 0<modulus)
    have he : (x%modulus+1)%modulus=0 := by
      rw [Nat.mod_add_mod,h,hm]
    by_cases small : x%modulus+1<modulus
    · rw [Nat.mod_eq_of_lt small] at he
      omega
    · omega
  · left
    rw [←h,Nat.add_mod,hm]
    decide

private theorem modulus_coprime {x : ℕ} (hx : x ≠ 0) (hs : x.primeFactors=support) :
    modulus.Coprime x := by
  by_contra hn
  obtain ⟨p,hp,hd,xp⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
  have hmem := Nat.mem_primeFactors.mpr ⟨hp,xp,hx⟩
  rw [hs] at hmem
  exact (by decide : ∀ p ∈ support, ¬p ∣ modulus) p hmem hd

private theorem mapped_parts (t : List ℕ) :
    supportPart support (t.map Nat.factorial).prod = (t.map part).prod := by
  induction t with
  | nil => simp [supportPart]
  | cons a t ih =>
    simp only [List.map_cons,List.prod_cons]
    rw [supportPart_mul (fun p hp => (primes p hp).1)
      (Nat.factorial_ne_zero _) (factorialProduct_pos t).ne',ih]
    rfl

/-- The remaining exceptional support requires at least two copies of 26!. -/
theorem twice_twenty_six {x y : ℕ} (hx : 99<x) (hadj : x+1=y ∨ y+1=x)
    (hs : x.primeFactors=support) (hc : x.Coprime y)
    (l : List ℕ) (ha : ∀ a∈l, 2≤a) (hm : x*y=(l.map Nat.factorial).prod) :
    2 ≤ l.count 26 := by
  have hy : y ≠ 0 := by omega
  have hsx := sideValue (by omega : x ≠ 0) hy hs hc
  have hocc : 26 ∈ l := by
    by_contra! hn
    have hwt := total_weight l ha hn
    rw [←hm,hsx] at hwt
    have hcost : total cost l≤0 := cost_bound_of_weight (y:=y) (by omega) (by omega)
      (by norm_num; omega : 1*7^(0+1)*(x+1) < 8^(0+1)*x) (by simpa using hwt)
    have hl : l ≠ [] := by
      rintro rfl
      change x*y=1 at hm
      have hmul := Nat.le_mul_of_pos_right x (by omega : 0<y)
      omega
    have := total_pos hl
    omega
  by_contra! hcount
  let t := l.erase 26
  have hperm : l.Perm (26::t) := List.perm_cons_erase hocc
  have htc : 26 ∉ t := by
    intro h
    have := List.count_pos_iff.mpr h
    rw [List.count_erase_self] at this
    omega
  have hta (a : ℕ) (hm : a∈t) : 2≤a :=
    ha a (hperm.mem_iff.mpr (List.mem_cons_of_mem 26 hm))
  have hmt : x*y=Nat.factorial 26*(t.map Nat.factorial).prod :=
    hm.trans (hperm.map Nat.factorial).prod_eq
  have hu : x = part 26*supportPart support (t.map Nat.factorial).prod := by
    rw [←hsx,hmt,supportPart_mul (fun p hp => (primes p hp).1)
      (Nat.factorial_ne_zero _) (factorialProduct_pos t).ne']
    rfl
  have rev_bound : (part 26)^2 ≤ 6*Nat.factorial 26 := by
    rw [part_small (by decide)]
    decide
  have hw : 8^total cost t*x^2 ≤ 6*7^total cost t*(x*y) := by
    have raw := Nat.mul_le_mul rev_bound (total_weight t hta htc)
    rw [hmt,hu,mul_pow]
    convert raw using 1 <;> ring
  have hcost : total cost t≤13 := cost_bound_of_weight (y:=y) (by omega) (by omega)
    (by norm_num; omega : 6*7^(13+1)*(x+1) < 8^(13+1)*x) hw
  have hin (a : ℕ) (ha : a∈t) : a∈candidates :=
    candidate_of_cost ((cost_le_total ha).trans hcost)
  have hu' : x=smallPart 26*(t.map part).prod := by
    rw [hu,part_small (by decide),mapped_parts]
  have hydiv := (modulus_coprime (by omega) hs).dvd_of_dvd_mul_left
    (hmt ▸ (dvd_mul_of_dvd_left (by decide : modulus∣Nat.factorial 26) _))
  have hfalse := sound (fun _ h => h) t hin hcost (Nat.mod_lt _ (by decide)) certificate
  have hres := (Nat.mod_modEq (smallPart 26) modulus).mul
    (Nat.ModEq.refl ((t.map part).prod) (n:=modulus))
  change _ % modulus = _ % modulus at hres
  rw [hres,←hu'] at hfalse
  exact (adjacent_signs hadj hydiv).elim hfalse.1 hfalse.2


private def rise (p : ℕ) : ℕ :=
  if p=5 then 38 else if p=7 then 45 else if p=11 then 56 else
  if p=13 then 60 else if p=19 then 68 else 73

private theorem sixteenth_bound {a : ℕ} (ha : 0<a) : (part a)^16 ≤ 2^(35*a) :=
  Erdos373ExceptionalDyadic.support_power_bound 16 35 rise (by decide) (by decide) ha

open Erdos373SixPrime (partialTwo partialTwo_le weighted_dyadic_list)

private def scale (a : ℕ) := if 60≤a then 2^30 else 1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
set_option exponentiation.threshold 4096 in
private theorem small_dyadic_certificate : ∀ a : Fin 180, 2≤a.val →
    scale a*(smallPart a)^7 ≤ 2^(10*partialTwo 8 a)*a.val.factorial := by decide

set_option maxHeartbeats 3000000 in
private theorem dyadic_generator {a : ℕ} (ha : 2≤a) :
    scale a*(part a)^7 ≤ 2^(10*padicValNat 2 a.factorial)*a.factorial := by
  by_cases hs : a<180
  · rw [part_small hs]
    exact (small_dyadic_certificate ⟨a,hs⟩ ha).trans (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (partialTwo_le 8 a))))
  · let v := padicValNat 2 a.factorial
    have hv := partialTwo_le 6 a
    simp only [partialTwo] at hv
    have exponent : 245*a+480 ≤ 160*v+96*a := by dsimp [v]; omega
    have factBound : 64^a ≤ a.factorial := by
      apply fun h => Nat.le_of_mul_le_mul_left h (by decide : 0<(7:ℕ)^14)
      exact (Nat.mul_le_mul_right _ (by decide : 7^14≤8^14)).trans (large_factorial a (by omega))
    rw [scale,if_pos (by omega : 60≤a)]
    apply (Nat.pow_le_pow_iff_left (by decide : 16≠0)).mp
    calc (2^30*(part a)^7)^16 = 2^480*((part a)^16)^7 := by simp only [mul_pow,←pow_mul]
         _ ≤ 2^480*(2^(35*a))^7 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (sixteenth_bound (by omega)) _)
         _ = 2^(245*a+480) := by rw [←pow_mul,←pow_add]; congr 1; omega
         _ ≤ 2^(160*v+96*a) := Nat.pow_le_pow_right (by decide) exponent
         _ = (2^(10*v)*64^a)^16 := by
           rw [show (64:ℕ)=2^6 by decide,←pow_mul,←pow_add,←pow_mul]
           congr 1
           omega
         _ ≤ (2^(10*v)*a.factorial)^16 := Nat.pow_le_pow_left (Nat.mul_le_mul_left _ factBound) _

theorem unscaled_weight {a : ℕ} (ha : 2 ≤ a) :
    (supportPart support a.factorial)^7 ≤ 2^(10*padicValNat 2 a.factorial)*a.factorial := by
  have hscale : 1 ≤ scale a := by unfold scale; split <;> decide
  exact (Nat.le_mul_of_pos_left _ hscale).trans (dyadic_generator ha)

/-- The last support also has an absolute cap of 59 on the factorial indices. -/
theorem index_lt_sixty {x y a : ℕ} (hx : 99<x) (hadj : x+1=y ∨ y+1=x)
    (hc : x.Coprime y) (hs : x.primeFactors=support) (l : List ℕ)
    (ha : ∀ a∈l, 2≤a) (hm : x*y=(l.map Nat.factorial).prod) (hal : a∈l) : a<60 := by
  by_contra! h60
  have hexc : x.primeFactors∈exceptionalSupports := hs ▸ (by decide)
  obtain ⟨⟨z,hz⟩,hupper⟩ := Erdos373SupportSquare.square_after_43 hadj hexc l hm hal (by omega)
  have hy : y ≠ 0 := by omega
  have hxodd : ¬2 ∣ x := by
    intro h
    have hp := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,h,(by omega : x≠0)⟩
    rw [hs] at hp
    exact (by decide : 2∉support) hp
  have hv : padicValNat 2 (x*y) = padicValNat 2 y := by
    rw [padicValNat.mul (by omega : x≠0) hy,padicValNat.eq_zero_of_not_dvd hxodd,Nat.zero_add]
  have hw := weighted_dyadic_list support scale 10 7
    (fun p hp => (primes p hp).1) (fun _ ha => dyadic_generator ha) l ha
  rw [←hm,sideValue (by omega) hy hs hc,hv] at hw
  have hzodd : ¬2 ∣ z := fun h => hxodd (hz ▸ dvd_pow h (by decide : 2≠0))
  have hzone : 1<z := by by_contra! hh; interval_cases z <;> simp_all
  have htwo : 2^padicValNat 2 y ≤ 8*z := by
    have h := dyadicPart_of_primePower_neighbor hzone hzodd (by decide : 2≠0) (Or.inl (hupper.trans hz))
    omega
  have hp : 0<(l.map scale).prod := by
    clear ha hal hw hm
    induction l with
    | nil => decide
    | cons a t ih =>
      exact Nat.mul_pos (by unfold scale; split <;> decide) ih
  have hd := List.dvd_prod (List.mem_map.mpr ⟨a,hal,rfl⟩ : scale a ∈ l.map scale)
  have hscale : 2^30 ≤ (l.map scale).prod :=
    Nat.le_of_dvd hp (by simpa [scale,h60] using hd)
  have hel : (8*z)^10=(2^30)*x^5 := by rw [hz,mul_pow,←pow_mul]; rfl
  have main : 2^30*x^7 ≤ (2^30*x^5)*(x*y) := calc
    _ ≤ (l.map scale).prod*x^7 := Nat.mul_le_mul_right _ hscale
    _ ≤ (2^padicValNat 2 y)^10*(x*y) := by rwa [←pow_mul,Nat.mul_comm (padicValNat 2 y) 10]
    _ ≤ (8*z)^10*(x*y) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left htwo _)
    _ = _ := by rw [hel]
  have hlt : x*y < x^2 := by rw [pow_two]; exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  have bad := Nat.mul_lt_mul_of_pos_left hlt (show 0 < 2^30*x^5 by positivity)
  have opposed : (2^30*x^5)*(x*y) < 2^30*x^7 := calc
    _ < (2^30*x^5)*x^2 := bad
    _ = _ := by ring
  exact (not_lt_of_ge main) opposed

/-- The third exceptional support is excluded by the smooth-neighbor bound
already used for the first two supports. -/
theorem exclude_third_support
    (hclass : ∀ n : ℕ, 10000000 < n → (∀ p : ℕ, p.Prime → p ∣ n*(n-1) → p < 101) →
      n ≤ 9591468737351909376)
    {x y : ℕ} (hx : 99<x) (hadj : x+1=y ∨ y+1=x) (hc : x.Coprime y)
    (hs : x.primeFactors = support)
    (l : List ℕ) (ha : ∀ a ∈ l, 2≤a) (hm : x*y=(l.map Nat.factorial).prod) : False := by
  let n := max x y
  have hbig : y ≤ n := Nat.le_max_right _ _
  have htwo := twice_twenty_six hx hadj hs hc l ha hm
  have hmem : 26 ∈ l := List.count_pos_iff.mp (by omega)
  have hmem' : 26 ∈ l.erase 26 := List.count_pos_iff.mp (by rw [List.count_erase_self]; omega)
  have hperm : l.Perm (26::26::(l.erase 26).erase 26) :=
    (List.perm_cons_erase hmem).trans ((List.perm_cons_erase hmem').cons 26)
  have hsplit : x*y=Nat.factorial 26*(Nat.factorial 26*(((l.erase 26).erase 26).map Nat.factorial).prod) :=
    hm.trans ((hperm.map Nat.factorial).prod_eq)
  have hmod : modulus^2 ∣ x*y := by
    rw [hsplit,pow_two,←Nat.mul_assoc]
    exact dvd_mul_of_dvd_left (Nat.mul_dvd_mul (by decide) (by decide)) _
  have hmod' : modulus^2 ∣ y :=
    ((modulus_coprime (by omega) hs).pow_left 2).dvd_of_dvd_mul_left hmod
  have hlarge := Nat.le_of_dvd (by omega : 0<y) hmod'
  have hconst : 9591468737351909376 < modulus^2 := by decide
  have he : n*(n-1)=x*y := by
    rcases hadj with h | h
    · subst y
      simp [n,Nat.mul_comm]
    · subst x
      simp [n]
  have hcap := hclass n (by omega) fun p hp hd => by
    rw [he,hm] at hd
    obtain ⟨a,hal,hle⟩ := Erdos373ExceptionalDyadic.prime_appears hp l hd
    have := index_lt_sixty hx hadj hc hs l ha hm hal
    omega
  omega


/-- With the published 100-smooth bound, every qualifying side coprime to six
has at least seven distinct prime divisors. -/
theorem seven_distinct_primes_of_smooth_bound
    (hclass : Erdos373SixPrime.SmoothNeighborBound)
    {x y : ℕ} (hx : 99<x) (hadj : x+1=y ∨ y+1=x)
    (hc : x.Coprime y) (hsix : x.Coprime 6) (l : List ℕ)
    (ha : ∀ a∈l, 2≤a) (hm : x*y=(l.map Nat.factorial).prod) :
    7≤x.primeFactors.card := by
  have low := six_distinct_primes (by omega : 2<x) hsix (by omega : y≤x+1) l ha hm
  by_contra! small
  have hs := exceptional_support_of_six hx hsix (by omega : y≤x+1) l ha hm (by omega)
  simp only [exceptionalSupports,Finset.mem_insert,Finset.mem_singleton] at hs
  rcases hs with h | h | h | h
  · exact Erdos373SixPrime.exclude_support_of_smooth_bound hclass (by omega) hadj h hc l ha hm
  · exact Erdos373ExceptionalDyadic.exclude_second_support hclass hx hadj hc h l ha hm
  · exact exclude_third_support hclass hx hadj hc h l ha hm
  · exact Erdos373FourthSupport.exclude_fourth_support hclass hx hadj hc h l ha hm

end Erdos373ThirdSupport
