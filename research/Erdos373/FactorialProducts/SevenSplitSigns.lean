module

public import SevenReversingBudget

public section

namespace Erdos373SevenSplitSigns

open Finset Erdos373FactorialWeight
open Erdos373SixPrime (partialTwo partialTwo_le)

private def partialThree : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, a => a/3+partialThree k (a/3)

private theorem partialThree_le (k a : ℕ) : partialThree k a≤padicValNat 3 a.factorial := by
  induction k generalizing a with
  | zero => simp [partialThree]
  | succ k ih =>
    have hv := padicValNat_factorial_mul (p := 3) (a/3)
    rw [padicValNat_mul_div_factorial] at hv
    have := ih (a/3)
    simp only [partialThree]
    omega

private def splitPart (x : ℕ) : ℕ := 2^padicValNat 2 x * 3^padicValNat 3 x

private theorem splitPart_mul {x y : ℕ} (hx : x≠0) (hy : y≠0) :
    splitPart (x*y)=splitPart x*splitPart y := by
  simp only [splitPart,padicValNat.mul hx hy,pow_add]
  ring

private def cap (a : ℕ) : ℕ :=
  let t := threshold 7 a
  let S := above a t
  (∏ p∈S, shortWeight a p)*t^(7-S.card)

private def shortTest (a : ℕ) : Prop :=
  certificate 7 a.factorial ((cap a)^2) a ∧
    (cap a)^3 ≤ ((2^(partialTwo 8 a))*(3^(partialThree 5 a)))^2*a.factorial

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
set_option exponentiation.threshold 4096 in
private theorem short_2 : ∀ a : Fin 12, shortTest (a.val+2) := by
  unfold shortTest
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
set_option exponentiation.threshold 4096 in
private theorem short_14 : ∀ a : Fin 12, shortTest (a.val+14) := by
  unfold shortTest
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
set_option exponentiation.threshold 4096 in
private theorem short_26 : ∀ a : Fin 12, shortTest (a.val+26) := by
  unfold shortTest
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
set_option exponentiation.threshold 4096 in
private theorem short_38 : ∀ a : Fin 12, shortTest (a.val+38) := by
  unfold shortTest
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
set_option exponentiation.threshold 4096 in
private theorem short_50 : ∀ a : Fin 12, shortTest (a.val+50) := by
  unfold shortTest
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
set_option exponentiation.threshold 4096 in
private theorem short_62 : ∀ a : Fin 12, shortTest (a.val+62) := by
  unfold shortTest
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
set_option exponentiation.threshold 4096 in
private theorem short_74 : ∀ a : Fin 12, shortTest (a.val+74) := by
  unfold shortTest
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
set_option exponentiation.threshold 4096 in
private theorem short_86 : ∀ a : Fin 12, shortTest (a.val+86) := by
  unfold shortTest
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
set_option exponentiation.threshold 4096 in
private theorem short_98 : ∀ a : Fin 12, shortTest (a.val+98) := by
  unfold shortTest
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
set_option exponentiation.threshold 4096 in
private theorem short_110 : ∀ a : Fin 12, shortTest (a.val+110) := by
  unfold shortTest
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
set_option exponentiation.threshold 4096 in
private theorem short_122 : ∀ a : Fin 12, shortTest (a.val+122) := by
  unfold shortTest
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
set_option exponentiation.threshold 4096 in
private theorem short_134 : ∀ a : Fin 12, shortTest (a.val+134) := by
  unfold shortTest
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
set_option exponentiation.threshold 4096 in
private theorem short_146 : ∀ a : Fin 12, shortTest (a.val+146) := by
  unfold shortTest
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
set_option exponentiation.threshold 4096 in
private theorem short_158 : ∀ a : Fin 12, shortTest (a.val+158) := by
  unfold shortTest
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
set_option exponentiation.threshold 4096 in
private theorem short_170 : ∀ a : Fin 10, shortTest (a.val+170) := by
  unfold shortTest
  decide +kernel

private theorem short_checked {a : ℕ} (amin : 2≤a) (ha : a<180) : shortTest a := by
  by_cases h2 : a<14
  · simpa [show a-2+2=a by omega] using short_2 ⟨a-2,by omega⟩
  by_cases h14 : a<26
  · simpa [show a-14+14=a by omega] using short_14 ⟨a-14,by omega⟩
  by_cases h26 : a<38
  · simpa [show a-26+26=a by omega] using short_26 ⟨a-26,by omega⟩
  by_cases h38 : a<50
  · simpa [show a-38+38=a by omega] using short_38 ⟨a-38,by omega⟩
  by_cases h50 : a<62
  · simpa [show a-50+50=a by omega] using short_50 ⟨a-50,by omega⟩
  by_cases h62 : a<74
  · simpa [show a-62+62=a by omega] using short_62 ⟨a-62,by omega⟩
  by_cases h74 : a<86
  · simpa [show a-74+74=a by omega] using short_74 ⟨a-74,by omega⟩
  by_cases h86 : a<98
  · simpa [show a-86+86=a by omega] using short_86 ⟨a-86,by omega⟩
  by_cases h98 : a<110
  · simpa [show a-98+98=a by omega] using short_98 ⟨a-98,by omega⟩
  by_cases h110 : a<122
  · simpa [show a-110+110=a by omega] using short_110 ⟨a-110,by omega⟩
  by_cases h122 : a<134
  · simpa [show a-122+122=a by omega] using short_122 ⟨a-122,by omega⟩
  by_cases h134 : a<146
  · simpa [show a-134+134=a by omega] using short_134 ⟨a-134,by omega⟩
  by_cases h146 : a<158
  · simpa [show a-146+146=a by omega] using short_146 ⟨a-146,by omega⟩
  by_cases h158 : a<170
  · simpa [show a-158+158=a by omega] using short_158 ⟨a-158,by omega⟩
  simpa [show a-170+170=a by omega] using short_170 ⟨a-170,by omega⟩

private theorem generator {a : ℕ} (ha : 2≤a) (S : Finset ℕ)
    (hs : ∀ p∈S,p.Prime ∧ 5≤p) (hcard : S.card≤7) :
    (if 180≤a then 16 else 1)*(supportPart S a.factorial)^3≤
      (splitPart a.factorial)^2*a.factorial := by
  split_ifs with large
  · have hpow := seven_support_eighth a (by omega) S hs hcard
    have hpart : supportPart S a.factorial≤2^(3*a) := by
      apply (Nat.pow_le_pow_iff_left (by decide : 8≠0)).mp
      simpa only [←pow_mul,show 3*a*8=a*24 by ring] using hpow
    let t := padicValNat 2 a.factorial
    let u := padicValNat 3 a.factorial
    have ht : 63*a≤64*t+384 := by
      have h := partialTwo_le 6 a
      simp only [partialTwo] at h
      dsimp [t]
      omega
    have hu : 4*a≤9*u+16 := by
      have h := partialThree_le 2 a
      simp only [partialThree] at h
      dsimp [u]
      omega
    have expo : 4+3*a≤2*t+3*u := by omega
    have lower : 16*(supportPart S a.factorial)≤(splitPart a.factorial)^2 := calc
      _ ≤ 16 * 2^(3*a) := Nat.mul_le_mul_left _ hpart
      _ = 2^(4+3*a) := by rw [pow_add]; rfl
      _ ≤ 2^(2*t+3*u) := Nat.pow_le_pow_right (by decide) expo
      _ ≤ (splitPart a.factorial)^2 := by
        change 2^(2*t+3*u)≤(2^t*3^u)^2
        rw [pow_add,mul_pow,←pow_mul,←pow_mul,Nat.mul_comm t 2,
          pow_mul 2 3 u,Nat.mul_comm u 2,pow_mul 3 2 u]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
    have smallEnough : (supportPart S a.factorial)^2 ≤ a.factorial := by
      have h := large_seven_support a large S hs hcard
      omega
    rw [show (3:ℕ)=1+2 by decide,pow_add,pow_one,←mul_assoc]
    exact Nat.mul_le_mul lower smallEnough
  · have check := short_checked ha (by omega : a<180)
    have bound := from_certificate (by omega : a<180) check.1 S hs hcard
    rw [Nat.mul_comm ((cap a)^2) a.factorial] at bound
    have ltCap := (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
      (Nat.le_of_mul_le_mul_left bound (Nat.factorial_pos a))
    rw [one_mul]
    exact (Nat.pow_le_pow_left ltCap 3).trans (check.2.trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
        (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (partialTwo_le 8 a))
          (Nat.pow_le_pow_right (by decide) (partialThree_le 5 a))) 2)))

private def scale (a : ℕ) : ℕ := if 180≤a then 16 else 1

private theorem aggregate (S : Finset ℕ) (hs : ∀ p∈S,p.Prime ∧ 5≤p) (hcard : S.card≤7)
    (l : List ℕ) (ha : ∀ a∈l,2≤a) :
    (l.map scale).prod*(supportPart S (l.map Nat.factorial).prod)^3 ≤
      (splitPart (l.map Nat.factorial).prod)^2*(l.map Nat.factorial).prod := by
  induction l with
  | nil => simp [supportPart,splitPart]
  | cons a l ih =>
    have h := generator (ha a List.mem_cons_self) S hs hcard
    have hr := ih fun b hb => ha b (List.mem_cons_of_mem _ hb)
    simp only [List.map_cons,List.prod_cons]
    have pos := (Erdos373PrimePowerNeighbors.factorialProduct_pos l).ne'
    rw [supportPart_mul (fun p hp => (hs p hp).1) (Nat.factorial_ne_zero _) pos,
      splitPart_mul (Nat.factorial_ne_zero _) pos,mul_pow,mul_pow]
    calc
      _ = (scale a*(supportPart S a.factorial)^3)*
          ((l.map scale).prod*(supportPart S (l.map Nat.factorial).prod)^3) := by ring
      _ ≤ (splitPart a.factorial)^2*a.factorial*
          ((splitPart (l.map Nat.factorial).prod)^2*(l.map Nat.factorial).prod) :=
        Nat.mul_le_mul h hr
      _ = _ := by ring

private theorem exact_one_at_two {b : ℕ} (h : b%4=2) :
    padicValNat 2 b=1 := by
  have nz : b≠0 := by omega
  have one : 1≤padicValNat 2 b :=
    (padicValNat_dvd_iff_le nz).mp (by norm_num; omega)
  by_contra! bad
  have two : 2≤padicValNat 2 b := by omega
  have d : 2^2∣b := (padicValNat_dvd_iff_le nz).mpr two
  norm_num at d
  omega

private theorem splitPart_le_same_factor {hi lo : ℕ} (hh : 0<hi) (hl : lo%4=2)
    (h3 : ¬3∣lo) : splitPart (hi*lo)≤2*hi := by
  have loPos : 0<lo := by omega
  have val := exact_one_at_two hl
  rw [splitPart_mul hh.ne' loPos.ne',show splitPart lo=2 by
    rw [splitPart,val,padicValNat.eq_zero_of_not_dvd h3]; decide]
  have dvd2 : 2^padicValNat 2 hi∣hi := (padicValNat_dvd_iff_le hh.ne').mpr le_rfl
  have dvd3 : 3^padicValNat 3 hi∣hi := (padicValNat_dvd_iff_le hh.ne').mpr le_rfl
  have cop : (2^padicValNat 2 hi).Coprime (3^padicValNat 3 hi) :=
    (by decide : (2:ℕ).Coprime 3).pow _ _
  have cap := Nat.le_of_dvd hh (cop.mul_dvd_of_dvd_of_dvd dvd2 dvd3)
  rw [mul_comm]
  exact Nat.mul_le_mul_left 2 cap

/-- If an upper neighbor is an odd square on at most seven primes
at least five, the larger two-part and the three-part of its lower
neighbor belong to opposite factors of the difference of squares. -/
theorem root_mod_twelve_of_large_index {x y z a : ℕ} (hx : 5<x) (copSix : x.Coprime 6)
    (square : x=z^2) (upper : y+1=x) (cop : x.Coprime y) (hcard : x.primeFactors.card≤7)
    (l : List ℕ) (ha : ∀ b∈l,2≤b) (prod : x*y=(l.map Nat.factorial).prod)
    (am : a∈l) (large : 180≤a) : z%12=5 ∨ z%12=7 := by
  have oddX := Nat.prime_two.coprime_iff_not_dvd.mp
    (copSix.coprime_dvd_right (by decide : 2∣6)).symm
  have noThree := Nat.prime_three.coprime_iff_not_dvd.mp
    (copSix.coprime_dvd_right (by decide : 3∣6)).symm
  have odd : ¬2∣z := fun h => oddX (square ▸ dvd_pow h (by decide : 2≠0))
  have three : ¬3∣z := fun h => noThree (square ▸ dvd_pow h (by decide : 2≠0))
  have zlarge : 1<z := by by_contra! h; interval_cases z <;> simp_all
  have sy : y=(z-1)*(z+1) := by
    have eqn : (z-1)*(z+1)+1=z^2 := by
      rw [Nat.sub_mul,one_mul,Nat.mul_add,mul_one,pow_two]
      have zSquarePos : 0<z*z := Nat.mul_pos (by omega) (by omega)
      omega
    omega
  have hs (p : ℕ) (hp : p∈x.primeFactors) : p.Prime ∧ 5≤p := by
    have prime := Nat.prime_of_mem_primeFactors hp
    refine ⟨prime,?_⟩
    have notDvd := prime.coprime_iff_not_dvd.mp (copSix.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hp))
    by_contra! low
    interval_cases p <;> first | exact absurd prime (by decide) | exact notDvd (by decide)
  have h := aggregate x.primeFactors hs hcard l ha
  have splitX : splitPart x=1 := by
    rw [splitPart,padicValNat.eq_zero_of_not_dvd oddX,padicValNat.eq_zero_of_not_dvd noThree]
    decide
  rw [←prod,Erdos373ExceptionalDyadic.supportPart_eq (by omega) (by omega) cop,
    splitPart_mul (by omega) (by omega),splitX,one_mul] at h
  have pos : ∀ t : List ℕ, 0 < (t.map scale).prod := by
    intro t
    induction t with
    | nil => decide
    | cons b t ih => exact Nat.mul_pos (by unfold scale; split <;> decide) ih
  have dvd : scale a∣(l.map scale).prod := List.dvd_prod (List.mem_map.mpr ⟨a,am,rfl⟩)
  have hscale : 16≤(l.map scale).prod := Nat.le_of_dvd (pos l) (by simpa [scale,large] using dvd)
  have lower : ¬splitPart y≤4*z := by
    intro bad
    have first := (Nat.mul_le_mul_right (x^3) hscale).trans h
    have cap := first.trans (Nat.mul_le_mul_right (x*y) (Nat.pow_le_pow_left bad 2))
    have eq : (4*z)^2=16*x := by rw [square]; ring
    rw [eq,mul_assoc] at cap
    have strict : x*(x*y)<x^3 := by
      rw [pow_succ' x 2,pow_two]
      exact Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left (by omega) (by omega)) (by omega)
    exact cap.not_gt (Nat.mul_lt_mul_of_pos_left strict (by decide))
  by_contra! bad
  have choices : z%12=1 ∨ z%12=11 := by omega
  rcases choices with s|s
  · have sy' : y=(z-1)*(z+1) := sy
    have b := splitPart_le_same_factor (hi:=z-1) (lo:=z+1) (by omega) (by omega) (by omega)
    rw [←sy'] at b
    exact lower (b.trans (by omega))
  · have sy' : y=(z+1)*(z-1) := by rw [sy,mul_comm]
    have b := splitPart_le_same_factor (hi:=z+1) (lo:=z-1) (by omega) (by omega) (by omega)
    rw [←sy'] at b
    exact lower (b.trans (by omega))

/-- On at most seven primes at least five, an upper fourth power has
no factorial index above 179. -/
theorem indices_lt_180_of_fourth_power {x y w a : ℕ} (hx : 5<x) (copSix : x.Coprime 6)
    (fourth : x=w^4) (upper : y+1=x) (cop : x.Coprime y) (hcard : x.primeFactors.card≤7)
    (l : List ℕ) (ha : ∀ b∈l,2≤b) (prod : x*y=(l.map Nat.factorial).prod)
    (am : a∈l) : a<180 := by
  by_contra! large
  have square : x=(w^2)^2 := by rw [fourth,←pow_mul]
  have res := root_mod_twelve_of_large_index hx copSix square upper cop hcard l ha prod am large
  rw [Nat.pow_mod] at res
  have wres := Nat.mod_lt w (by decide : 0<12)
  interval_cases h : w%12 <;> simp_all

#print axioms root_mod_twelve_of_large_index
#print axioms indices_lt_180_of_fourth_power

end Erdos373SevenSplitSigns
