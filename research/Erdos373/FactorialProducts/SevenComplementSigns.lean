module

public import SevenSplitSigns

public section

namespace Erdos373SevenComplementSigns

open Finset Erdos373FactorialWeight Erdos373SevenIndexSquare
open Erdos373SixPrime (partialTwo partialTwo_le)

@[expose] def testedPrimes : Finset ℕ := {5,7,11,13,17,19,23}

private theorem testedPrime_bounds : ∀ q∈testedPrimes, q.Prime ∧ 5≤q ∧ q≤23 ∧ 2^q≤q^6 := by
  decide +kernel

private def coeff (p : ℕ) : ℕ :=
  if p=5 then 19 else if p=7 then 15 else if p=11 then 12 else
  if p=13 then 10 else if p=17 then 9 else if p=19 then 8 else 7

private theorem support_bounds : ∀ S∈upperSquareSupports,
    (∑ p∈S, coeff p)≤80 ∧ S.card≤7 ∧
      ∀ p∈S, p.Prime ∧ 5≤p ∧ p^32≤2^(coeff p*(p-1)) := by
  decide +kernel

private theorem support_pow {S : Finset ℕ} (hS : S∈upperSquareSupports) {a : ℕ} (ha : 0<a) :
    (supportPart S a.factorial)^32 ≤ 2^(80*a) := by
  have checked := support_bounds S hS
  have bound (p : ℕ) (hp : p∈S) : (p^padicValNat p a.factorial)^32≤(2^a)^(coeff p) := by
    let : Fact p.Prime := ⟨(checked.2.2 p hp).1⟩
    rw [←pow_mul,Nat.mul_comm (padicValNat p a.factorial) 32,pow_mul]
    apply (Nat.pow_le_pow_left (checked.2.2 p hp).2.2 _).trans
    rw [←pow_mul,←pow_mul,Nat.mul_assoc,Nat.mul_comm a]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _
      (sub_one_mul_padicValNat_factorial_lt_of_ne_zero p ha.ne').le)
  unfold supportPart
  rw [←Finset.prod_pow]
  refine (Finset.prod_le_prod' bound).trans ?_
  rw [Finset.prod_pow_eq_pow_sum,←pow_mul,Nat.mul_comm 80 a]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left a checked.1)

private def pairPart (q x : ℕ) : ℕ := 2^padicValNat 2 x * q^padicValNat q x

private theorem pairPart_mul {q : ℕ} (hq : q.Prime) {x y : ℕ} (hx : x≠0) (hy : y≠0) :
    pairPart q (x*y)=pairPart q x*pairPart q y := by
  let : Fact q.Prime := ⟨hq⟩
  simp only [pairPart,padicValNat.mul hx hy,pow_add]
  ring

private def partialVal (p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, a => a/p+partialVal p k (a/p)

private theorem partial_le {p : ℕ} (hp : p.Prime) (k a : ℕ) :
    partialVal p k a≤padicValNat p a.factorial := by
  let : Fact p.Prime := ⟨hp⟩
  induction k generalizing a with
  | zero => simp [partialVal]
  | succ k ih =>
    have hv := padicValNat_factorial_mul (p:=p) (a/p)
    rw [padicValNat_mul_div_factorial] at hv
    have := ih (a/p)
    simp only [partialVal]
    omega

private def cap (a : ℕ) : ℕ :=
  let t := threshold 7 a
  let S := above a t
  (∏ p∈S, shortWeight a p)*t^(7-S.card)

private def shortTest (a : ℕ) : Prop :=
  certificate 7 a.factorial ((cap a)^2) a ∧
    ∀ q∈testedPrimes, (cap a)^5≤(2^(partialTwo 8 a)*q^(partialVal q 5 a))^6*a.factorial

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option exponentiation.threshold 4096 in
private theorem short_2 : ∀ a : Fin 12, shortTest (a.val+2) := by
  unfold shortTest
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option exponentiation.threshold 4096 in
private theorem short_14 : ∀ a : Fin 12, shortTest (a.val+14) := by
  unfold shortTest
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option exponentiation.threshold 4096 in
private theorem short_26 : ∀ a : Fin 12, shortTest (a.val+26) := by
  unfold shortTest
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option exponentiation.threshold 4096 in
private theorem short_38 : ∀ a : Fin 12, shortTest (a.val+38) := by
  unfold shortTest
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option exponentiation.threshold 4096 in
private theorem short_50 : ∀ a : Fin 12, shortTest (a.val+50) := by
  unfold shortTest
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option exponentiation.threshold 4096 in
private theorem short_62 : ∀ a : Fin 12, shortTest (a.val+62) := by
  unfold shortTest
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option exponentiation.threshold 4096 in
private theorem short_74 : ∀ a : Fin 12, shortTest (a.val+74) := by
  unfold shortTest
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option exponentiation.threshold 4096 in
private theorem short_86 : ∀ a : Fin 12, shortTest (a.val+86) := by
  unfold shortTest
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option exponentiation.threshold 4096 in
private theorem short_98 : ∀ a : Fin 12, shortTest (a.val+98) := by
  unfold shortTest
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option exponentiation.threshold 4096 in
private theorem short_110 : ∀ a : Fin 12, shortTest (a.val+110) := by
  unfold shortTest
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option exponentiation.threshold 4096 in
private theorem short_122 : ∀ a : Fin 12, shortTest (a.val+122) := by
  unfold shortTest
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option exponentiation.threshold 4096 in
private theorem short_134 : ∀ a : Fin 12, shortTest (a.val+134) := by
  unfold shortTest
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option exponentiation.threshold 4096 in
private theorem short_146 : ∀ a : Fin 12, shortTest (a.val+146) := by
  unfold shortTest
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option exponentiation.threshold 4096 in
private theorem short_158 : ∀ a : Fin 12, shortTest (a.val+158) := by
  unfold shortTest
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option exponentiation.threshold 4096 in
private theorem short_170 : ∀ a : Fin 10, shortTest (a.val+170) := by
  unfold shortTest
  decide +kernel

private theorem short_checked {a : ℕ} (amin : 2≤a) (ha : a<180) : shortTest a := by
  by_cases h : a<14
  · simpa [show a-2+2=a by omega] using short_2 ⟨a-2,by omega⟩
  by_cases h : a<26
  · simpa [show a-14+14=a by omega] using short_14 ⟨a-14,by omega⟩
  by_cases h : a<38
  · simpa [show a-26+26=a by omega] using short_26 ⟨a-26,by omega⟩
  by_cases h : a<50
  · simpa [show a-38+38=a by omega] using short_38 ⟨a-38,by omega⟩
  by_cases h : a<62
  · simpa [show a-50+50=a by omega] using short_50 ⟨a-50,by omega⟩
  by_cases h : a<74
  · simpa [show a-62+62=a by omega] using short_62 ⟨a-62,by omega⟩
  by_cases h : a<86
  · simpa [show a-74+74=a by omega] using short_74 ⟨a-74,by omega⟩
  by_cases h : a<98
  · simpa [show a-86+86=a by omega] using short_86 ⟨a-86,by omega⟩
  by_cases h : a<110
  · simpa [show a-98+98=a by omega] using short_98 ⟨a-98,by omega⟩
  by_cases h : a<122
  · simpa [show a-110+110=a by omega] using short_110 ⟨a-110,by omega⟩
  by_cases h : a<134
  · simpa [show a-122+122=a by omega] using short_122 ⟨a-122,by omega⟩
  by_cases h : a<146
  · simpa [show a-134+134=a by omega] using short_134 ⟨a-134,by omega⟩
  by_cases h : a<158
  · simpa [show a-146+146=a by omega] using short_146 ⟨a-146,by omega⟩
  by_cases h : a<170
  · simpa [show a-158+158=a by omega] using short_158 ⟨a-158,by omega⟩
  simpa [show a-170+170=a by omega] using short_170 ⟨a-170,by omega⟩

set_option maxRecDepth 4096 in
set_option exponentiation.threshold 4096 in
private theorem factorial_lower {a : ℕ} (ha : 180≤a) : 2^(6*a)≤a.factorial := by
  induction a,ha using Nat.le_induction with
  | base => decide
  | succ a ha ih =>
    rw [Nat.mul_succ,pow_add,Nat.factorial_succ,Nat.mul_comm (a+1)]
    exact Nat.mul_le_mul ih (by omega)

private def scale (a : ℕ) : ℕ := if 180≤a then 4096 else 1

set_option exponentiation.threshold 4096 in
private theorem generator {a q : ℕ} (ha : 2≤a) (hq : q∈testedPrimes)
    {S : Finset ℕ} (hS : S∈upperSquareSupports) :
    scale a*(supportPart S a.factorial)^5 ≤ (pairPart q a.factorial)^6*a.factorial := by
  have qb := testedPrime_bounds q hq
  unfold scale
  split_ifs with large
  · let t := padicValNat 2 a.factorial
    let u := padicValNat q a.factorial
    have ht : 63*a≤64*t+384 := by
      have h := partialTwo_le 6 a
      simp only [partialTwo] at h
      dsimp [t]
      omega
    have hqv : a≤q*u+22 := by
      have hsmall := partial_le qb.1 1 a
      simp only [partialVal,add_zero] at hsmall
      have hmul := Nat.mul_le_mul_left q hsmall
      have hm := Nat.mod_add_div a q
      have hlt := Nat.mod_lt a qb.1.pos
      dsimp [u]
      omega
    have hpw : (pairPart q a.factorial)^6 ≥ 2^(6*t+q*u) := by
      change 2^(6*t+q*u)≤(2^t*q^u)^6
      rw [pow_add,mul_pow,←pow_mul,←pow_mul,Nat.mul_comm t 6,
        pow_mul 2 q u,Nat.mul_comm u 6,pow_mul q 6 u]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left qb.2.2.2 _)
    apply (Nat.pow_le_pow_iff_left (by decide : 32≠0)).mp
    calc
      _ = (2^384)*((supportPart S a.factorial)^32)^5 := by
        rw [mul_pow,←pow_mul,←pow_mul,show 5*32=32*5 by decide]
        rfl
      _ ≤ 2^384*(2^(80*a))^5 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (support_pow hS (by omega)) _)
      _ ≤ 2^((6*t+q*u+6*a)*32) := by
        rw [←pow_mul,←pow_add]
        exact Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ ((pairPart q a.factorial)^6*a.factorial)^32 := by
        rw [pow_mul,pow_add]
        exact Nat.pow_le_pow_left (Nat.mul_le_mul hpw (factorial_lower large)) _
  · have check := short_checked ha (by omega : a<180)
    have checked := support_bounds S hS
    have bound := from_certificate (by omega : a<180) check.1 S
      (fun p hp => ⟨(checked.2.2 p hp).1,(checked.2.2 p hp).2.1⟩) checked.2.1
    rw [Nat.mul_comm ((cap a)^2) a.factorial] at bound
    have ltCap := (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
      (Nat.le_of_mul_le_mul_left bound (Nat.factorial_pos a))
    rw [one_mul]
    exact (Nat.pow_le_pow_left ltCap 5).trans ((check.2 q hq).trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
        (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (partialTwo_le 8 a))
          (Nat.pow_le_pow_right qb.1.pos (partial_le qb.1 5 a))) 6)))

private theorem aggregate {S : Finset ℕ} (hS : S∈upperSquareSupports) {q : ℕ}
    (hq : q∈testedPrimes) (l : List ℕ) (ha : ∀ a∈l,2≤a) :
    (l.map scale).prod*(supportPart S (l.map Nat.factorial).prod)^5 ≤
      (pairPart q (l.map Nat.factorial).prod)^6*(l.map Nat.factorial).prod := by
  induction l with
  | nil => simp [supportPart,pairPart]
  | cons a l ih =>
    have h := generator (ha a List.mem_cons_self) hq hS
    have hr := ih fun b hb => ha b (List.mem_cons_of_mem _ hb)
    simp only [List.map_cons,List.prod_cons]
    have pos := (Erdos373PrimePowerNeighbors.factorialProduct_pos l).ne'
    rw [supportPart_mul (fun p hp => (support_bounds S hS).2.2 p hp |>.1)
      (Nat.factorial_ne_zero _) pos,pairPart_mul (testedPrime_bounds q hq).1 (Nat.factorial_ne_zero _) pos,mul_pow,mul_pow]
    calc
      _ = (scale a*(supportPart S a.factorial)^5)*
          ((l.map scale).prod*(supportPart S (l.map Nat.factorial).prod)^5) := by ring
      _ ≤ (pairPart q a.factorial)^6*a.factorial*
          ((pairPart q (l.map Nat.factorial).prod)^6*(l.map Nat.factorial).prod) :=
        Nat.mul_le_mul h hr
      _ = _ := by ring

private theorem pairPart_le_same_factor {q hi lo : ℕ} (hq : q.Prime) (q5 : 5≤q)
    (hh : 0<hi) (hl : lo%4=2) (notLo : ¬q∣lo) :
    pairPart q (hi*lo)≤2*hi := by
  let : Fact q.Prime := ⟨hq⟩
  have loPos : 0<lo := by omega
  have vtwo : padicValNat 2 lo=1 := by
    have one : 1≤padicValNat 2 lo :=
      (padicValNat_dvd_iff_le loPos.ne').mp (by norm_num; omega)
    by_contra! bad
    have d : 2^2∣lo := (padicValNat_dvd_iff_le loPos.ne').mpr (by omega)
    norm_num at d
    omega
  rw [pairPart_mul hq hh.ne' loPos.ne',show pairPart q lo=2 by
    simp [pairPart,vtwo,padicValNat.eq_zero_of_not_dvd notLo]]
  have dvd2 : 2^padicValNat 2 hi∣hi := (padicValNat_dvd_iff_le hh.ne').mpr le_rfl
  have dvdq : q^padicValNat q hi∣hi := (padicValNat_dvd_iff_le hh.ne').mpr le_rfl
  have baseCop : (2:ℕ).Coprime q :=
    (hq.coprime_iff_not_dvd.mpr fun d => (by omega : ¬q≤2) (Nat.le_of_dvd (by decide) d)).symm
  have cap := Nat.le_of_dvd hh ((baseCop.pow _ _).mul_dvd_of_dvd_of_dvd dvd2 dvdq)
  rw [mul_comm]
  exact Nat.mul_le_mul_left 2 cap

/-- Missing small odd prime powers are entirely on the same square factor
as the three-part, opposite the larger two-part. -/
theorem tested_complement_on_low_factor {x y z a : ℕ} (hx : 99<x) (copSix : x.Coprime 6)
    (square : x=z^2) (upper : y+1=x) (cop : x.Coprime y) (seven : x.primeFactors.card=7)
    (l : List ℕ) (ha : ∀ b∈l,2≤b) (prod : x*y=(l.map Nat.factorial).prod)
    (am : a∈l) (large : 180≤a) :
    (z%12=5 ∧ ∀ q∈testedPrimes, q∉x.primeFactors → q^padicValNat q y∣z+1) ∨
    (z%12=7 ∧ ∀ q∈testedPrimes, q∉x.primeFactors → q^padicValNat q y∣z-1) := by
  have hx0 : x≠0 := by omega
  have hy0 : y≠0 := by omega
  have oddX := Nat.prime_two.coprime_iff_not_dvd.mp
    (copSix.coprime_dvd_right (by decide : 2∣6)).symm
  have zlarge : 1<z := by by_contra! h; interval_cases z <;> simp_all
  have sy : y=(z-1)*(z+1) := by
    have eqn : (z-1)*(z+1)+1=z^2 := by
      rw [Nat.sub_mul,one_mul,Nat.mul_add,mul_one,pow_two]
      have zSquarePos : 0<z*z := Nat.mul_pos (by omega) (by omega)
      omega
    omega
  have support := upper_square_support_mem hx copSix square upper cop l ha prod seven
  have scalePos (b : ℕ) : 0<scale b := by unfold scale; split <;> decide
  have scaleBound : 4096≤(l.map scale).prod := by
    have pos := List.prod_pos (s:=l.map scale) (by
      intro b hb
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hb
      exact scalePos j)
    have dvd : scale a∣(l.map scale).prod := List.dvd_prod (List.mem_map.mpr ⟨a,am,rfl⟩)
    exact Nat.le_of_dvd pos (by simpa [scale,large] using dvd)
  have bound {q : ℕ} (hq : q∈testedPrimes) (absent : q∉x.primeFactors) :
      ¬pairPart q y≤4*z := by
    intro bad
    have qp := (testedPrime_bounds q hq).1
    have nq : ¬q∣x := fun h => absent (Nat.mem_primeFactors.mpr ⟨qp,h,hx0⟩)
    have h := aggregate support hq l ha
    have pairX : pairPart q x=1 := by
      simp [pairPart,padicValNat.eq_zero_of_not_dvd oddX,padicValNat.eq_zero_of_not_dvd nq]
    rw [←prod,Erdos373ExceptionalDyadic.supportPart_eq hx0 hy0 cop,
      pairPart_mul qp hx0 hy0,pairX,one_mul] at h
    have est := ((Nat.mul_le_mul_right (x^5) scaleBound).trans h).trans
      (Nat.mul_le_mul_right (x*y) (Nat.pow_le_pow_left bad 6))
    have eq : (4*z)^6=4096*x^3 := by rw [square]; ring
    rw [eq,mul_assoc] at est
    have strict : x^3*(x*y)<x^5 := by
      rw [show x^3*(x*y)=x^4*y by ring,show x^5=x^4*x by ring]
      exact Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
    exact est.not_gt (Nat.mul_lt_mul_of_pos_left strict (by decide))
  have low {q hi lo : ℕ} (hq : q∈testedPrimes) (absent : q∉x.primeFactors)
      (smallTwo : lo%4=2) (prodY : y=hi*lo) (hh : 0<hi) (hiBound : hi≤z+1)
      (difference : hi-lo=2 ∨ lo-hi=2) : q^padicValNat q y∣lo := by
    have qb := testedPrime_bounds q hq
    let : Fact q.Prime := ⟨qb.1⟩
    have hasQ : q∣lo := by
      by_contra! no
      have b := pairPart_le_same_factor qb.1 qb.2.1 hh smallTwo no
      rw [←prodY] at b
      exact bound hq absent (b.trans (by omega))
    have notHi : ¬q∣hi := by
      intro d
      have d2 : q∣2 := by
        rcases difference with h|h
        · exact h ▸ Nat.dvd_sub d hasQ
        · exact h ▸ Nat.dvd_sub hasQ d
      have := Nat.le_of_dvd (by decide : 0<2) d2
      omega
    have loPos : 0<lo := by omega
    rw [prodY,padicValNat.mul hh.ne' loPos.ne',padicValNat.eq_zero_of_not_dvd notHi,zero_add]
    exact (padicValNat_dvd_iff_le loPos.ne').mpr le_rfl
  rcases Erdos373SevenSplitSigns.root_mod_twelve_of_large_index (by omega) copSix square upper cop
    seven.le l ha prod am large with sign|sign
  · exact .inl ⟨sign,fun q hq nq => low hq nq (by omega) sy (by omega) (by omega) (Or.inr (by omega))⟩
  · exact .inr ⟨sign,fun q hq nq => low hq nq (by omega) (sy.trans (mul_comm _ _))
      (by omega) (by omega) (Or.inl (by omega))⟩


@[expose] def groupedPrimes (x : ℕ) : Finset ℕ := insert 3 (testedPrimes \ x.primeFactors)

private theorem groupedPrime {x p : ℕ} (hp : p∈groupedPrimes x) : p.Prime ∧ p≠2 := by
  rcases mem_insert.mp hp with rfl|entry
  · exact ⟨Nat.prime_three,by decide⟩
  · have h := testedPrime_bounds p (mem_sdiff.mp entry).1
    exact ⟨h.1,by omega⟩

private theorem supportPart_dvd_of_terms {y z : ℕ} {S : Finset ℕ}
    (pr : ∀ p∈S,p.Prime) (terms : ∀ p∈S,p^padicValNat p y∣z) :
    supportPart S y∣z := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [supportPart]
  | @insert p S absent ih =>
    rw [supportPart,Finset.prod_insert absent]
    have prep : ∀ q∈S,q.Prime := fun q h => pr q (mem_insert_of_mem h)
    have cp : (p^padicValNat p y).Coprime (∏ q∈S,q^padicValNat q y) :=
      Nat.coprime_prod_right_iff.mpr (fun q h => Nat.coprime_pow_primes _ _
        (pr p (mem_insert_self _ _)) (prep q h) (ne_of_mem_of_not_mem h absent).symm)
    exact cp.mul_dvd_of_dvd_of_dvd (terms p (mem_insert_self _ _))
      (ih prep (fun q h => terms q (mem_insert_of_mem h)))

/-- The entire known small-prime contribution, including a factor two,
divides the square factor with the smaller two-adic valuation. -/
theorem grouped_complement_divides_low_factor {x y z a : ℕ} (hx : 99<x) (copSix : x.Coprime 6)
    (square : x=z^2) (upper : y+1=x) (cop : x.Coprime y) (seven : x.primeFactors.card=7)
    (l : List ℕ) (ha : ∀ b∈l,2≤b) (prod : x*y=(l.map Nat.factorial).prod)
    (am : a∈l) (large : 180≤a) :
    (z%12=5 ∧ 2*supportPart (groupedPrimes x) y∣z+1) ∨
    (z%12=7 ∧ 2*supportPart (groupedPrimes x) y∣z-1) := by
  have zlarge : 1<z := by by_contra! h; interval_cases z <;> simp_all
  have sy : y=(z-1)*(z+1) := by
    have eqn : (z-1)*(z+1)+1=z^2 := by
      rw [Nat.sub_mul,one_mul,Nat.mul_add,mul_one,pow_two]
      have zSquarePos : 0<z*z := Nat.mul_pos (by omega) (by omega)
      omega
    omega
  have group {hi lo : ℕ} (hy : y=hi*lo) (hp : 0<hi) (lp : 0<lo)
      (even : 2∣lo) (hi3 : ¬3∣hi)
      (all : ∀ q∈testedPrimes, q∉x.primeFactors → q^padicValNat q y∣lo) :
      2*supportPart (groupedPrimes x) y∣lo := by
    have vthree : 3^padicValNat 3 y∣lo := by
      rw [hy,padicValNat.mul hp.ne' lp.ne',padicValNat.eq_zero_of_not_dvd hi3,zero_add]
      exact (padicValNat_dvd_iff_le lp.ne').mpr le_rfl
    have terms (q : ℕ) (entry : q∈groupedPrimes x) : q^padicValNat q y∣lo := by
      rcases mem_insert.mp entry with rfl|h
      · exact vthree
      · exact all q (mem_sdiff.mp h).1 (mem_sdiff.mp h).2
    have div := supportPart_dvd_of_terms (fun p hp => (groupedPrime hp).1) terms
    have cp : (2:ℕ).Coprime (supportPart (groupedPrimes x) y) :=
      Nat.coprime_prod_right_iff.mpr (fun q h => ((Nat.coprime_primes Nat.prime_two
        (groupedPrime h).1).mpr (groupedPrime h).2.symm).pow_right _)
    exact cp.mul_dvd_of_dvd_of_dvd even div
  rcases tested_complement_on_low_factor hx copSix square upper cop seven l ha prod am large
    with ⟨sign,all⟩|⟨sign,all⟩
  · exact .inl ⟨sign,group sy (by omega) (by omega) (by omega) (by omega) all⟩
  · exact .inr ⟨sign,group (sy.trans (mul_comm _ _)) (by omega) (by omega) (by omega) (by omega) all⟩

#print axioms tested_complement_on_low_factor
#print axioms grouped_complement_divides_low_factor

end Erdos373SevenComplementSigns
