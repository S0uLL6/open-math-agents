module

public import SevenIndexSquare

public section

namespace Erdos373SevenFractionalWeight

open Finset Erdos373FactorialWeight
open Erdos373SixPrime (partialTwo partialTwo_le)

@[expose] def supportA : Finset ℕ := {5,7,11,13,17,19,59}
@[expose] def supportB : Finset ℕ := {5,7,11,13,19,23,59}

/-- Two additional supports admit a bound using a fractional weight on the
dyadic contribution. -/
@[expose] def fractionalSupports : Finset (Finset ℕ) := {supportA,supportB}

private def weight (S : Finset ℕ) : ℕ := if S=supportA then 8 else 14
private def exponentBound (S : Finset ℕ) : ℕ := if S=supportA then 74 else 73

private def rise (p : ℕ) : ℕ :=
  if p=5 then 75 else if p=7 then 90 else if p=11 then 111 else if p=13 then 119 else
  if p=17 then 131 else if p=19 then 136 else if p=23 then 145 else 189

private theorem support_cert :
    ∀ S∈fractionalSupports,
      (∑ p∈S,rise p*(229680/(p-1)))≤exponentBound S*229680 ∧
      ∀ p∈S,p.Prime ∧ 5≤p ∧ p^32≤2^(rise p) ∧ (229680/(p-1))*(p-1)=229680 := by
  decide +kernel

private theorem part_bound {S : Finset ℕ} (hs : S∈fractionalSupports) {a : ℕ}
    (ha : 0<a) : (supportPart S a.factorial)^32 ≤ 2^(exponentBound S*a) := by
  have hcert := support_cert S hs
  let v (p : ℕ) := padicValNat p a.factorial
  have base (p : ℕ) (hp : p∈S) : (p^v p)^32≤2^(rise p*v p) := by
    rw [←pow_mul, Nat.mul_comm (v p) 32, pow_mul, pow_mul]
    exact Nat.pow_le_pow_left (hcert.2 p hp).2.2.1 _
  have term (p : ℕ) (hp : p∈S) :
      229680*(rise p*v p) ≤ (rise p*(229680/(p-1)))*a := by
    let : Fact p.Prime := ⟨(hcert.2 p hp).1⟩
    have hv : (p-1)*v p ≤ a := (sub_one_mul_padicValNat_factorial_lt_of_ne_zero p ha.ne').le
    calc
      _ = (rise p*(229680/(p-1)))*((p-1)*v p) := by
        rw [Nat.mul_assoc,←Nat.mul_assoc (229680/(p-1)) (p-1), (hcert.2 p hp).2.2.2]
        ring
      _ ≤ _ := Nat.mul_le_mul_left _ hv
  have sumBound : (∑ p∈S,rise p*v p) ≤ exponentBound S*a := by
    have h := Finset.sum_le_sum term
    rw [←Finset.mul_sum,←Finset.sum_mul] at h
    have h' := h.trans (Nat.mul_le_mul_right a hcert.1)
    rw [Nat.mul_comm (exponentBound S) 229680,Nat.mul_assoc] at h'
    exact Nat.le_of_mul_le_mul_left h' (by decide : 0<229680)
  change (∏ p∈S,p^v p)^32≤_
  rw [←Finset.prod_pow]
  refine (Finset.prod_le_prod' base).trans ?_
  rw [Finset.prod_pow_eq_pow_sum]
  exact Nat.pow_le_pow_right (by decide) sumBound

set_option maxRecDepth 4096 in
set_option exponentiation.threshold 4096 in
private theorem factorial_square_lower {a : ℕ} (ha : 256≤a) : 2^(13*a)≤a.factorial^2 := by
  induction a,ha using Nat.le_induction with
  | base => decide
  | succ a ha ih =>
    rw [show 13*(a+1)=13*a+13 by omega,pow_add,Nat.factorial_succ,mul_pow,Nat.mul_comm ((a+1)^2)]
    exact Nat.mul_le_mul ih ((by decide : 2^13≤128^2).trans (Nat.pow_le_pow_left (by omega) 2))

private theorem tail_generator {S : Finset ℕ} (hs : S∈fractionalSupports) {a : ℕ}
    (ha : 256≤a) : 2^(6*weight S)*(supportPart S a.factorial)^(weight S+6)≤
      2^(2*weight S*padicValNat 2 a.factorial)*a.factorial^3 := by
  let m := weight S
  let k := exponentBound S
  let t := padicValNat 2 a.factorial
  change 2^(6*m)*(supportPart S a.factorial)^(m+6) ≤ 2^(2*m*t)*a.factorial^3
  have valBound : 63*a≤64*t+384 := by
    have h := partialTwo_le 6 a
    simp only [partialTwo] at h
    dsimp [t]
    omega
  have exponents : (6*m)*32+k*a*(m+6)≤(2*m*t)*32+13*a*48 := by
    have h : S=supportA ∨ S=supportB := by simpa [fractionalSupports] using hs
    have ne : supportB≠supportA := by decide
    rcases h with h|h <;> simp [m,k,weight,exponentBound,h,ne] <;> omega
  apply (Nat.pow_le_pow_iff_left (by decide : 32≠0)).mp
  calc
    _ = 2^((6*m)*32)*((supportPart S a.factorial)^32)^(m+6) := by
      rw [mul_pow,←pow_mul,←pow_mul,Nat.mul_comm (m+6) 32,pow_mul _ 32]
    _ ≤ 2^((6*m)*32)*(2^(k*a))^(m+6) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (part_bound hs (by omega)) _)
    _ = 2^((6*m)*32+k*a*(m+6)) := by rw [←pow_mul,←pow_add]
    _ ≤ 2^((2*m*t)*32+13*a*48) := Nat.pow_le_pow_right (by decide) exponents
    _ = (2^(2*m*t))^32*(2^(13*a))^48 := by rw [pow_add,pow_mul _ (2*m*t),pow_mul _ (13*a)]
    _ ≤ (2^(2*m*t))^32*(a.factorial^2)^48 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (factorial_square_lower ha) _)
    _ = _ := by rw [mul_pow,←pow_mul a.factorial 2 48,←pow_mul a.factorial 3 32]

private theorem valuation_lt_256 {a p : ℕ} (hp : p.Prime) (h5 : 5≤p) (ha : a<256) :
    padicValNat p a.factorial = a/p + a/p/p + a/p/p/p := by
  let : Fact p.Prime := ⟨hp⟩
  have h1 : a/p < 52 := (Nat.div_lt_iff_lt_mul hp.pos).mpr (by omega)
  have h2 : a/p/p < 11 := (Nat.div_lt_iff_lt_mul hp.pos).mpr (by omega)
  have h3 : a/p/p/p < 3 := (Nat.div_lt_iff_lt_mul hp.pos).mpr (by omega)
  have hz : padicValNat p (a/p/p/p).factorial = 0 :=
    padicValNat.eq_zero_of_not_dvd (fun h => (by omega : ¬p≤a/p/p/p) (hp.dvd_factorial.mp h))
  have h4 := padicValNat_factorial_mul (p := p) (a/p)
  have h5' := padicValNat_factorial_mul (p := p) (a/p/p)
  have h6 := padicValNat_factorial_mul (p := p) (a/p/p/p)
  rw [padicValNat_mul_div_factorial] at h4 h5' h6
  omega

private def shortTest (a : ℕ) (S : Finset ℕ) : Prop :=
  (∏ p∈S,shortWeight a p)^(weight S+6)≤2^(2*weight S*partialTwo 8 a)*a.factorial^3

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
set_option exponentiation.threshold 4096 in
private theorem short_2 :
    ∀ S∈fractionalSupports, ∀ a : Fin 16, shortTest (a.val+2) S := by
  unfold shortTest
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
set_option exponentiation.threshold 4096 in
private theorem short_18 :
    ∀ S∈fractionalSupports, ∀ a : Fin 16, shortTest (a.val+18) S := by
  unfold shortTest
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
set_option exponentiation.threshold 4096 in
private theorem short_34 :
    ∀ S∈fractionalSupports, ∀ a : Fin 16, shortTest (a.val+34) S := by
  unfold shortTest
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
set_option exponentiation.threshold 4096 in
private theorem short_50 :
    ∀ S∈fractionalSupports, ∀ a : Fin 16, shortTest (a.val+50) S := by
  unfold shortTest
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
set_option exponentiation.threshold 4096 in
private theorem short_66 :
    ∀ S∈fractionalSupports, ∀ a : Fin 16, shortTest (a.val+66) S := by
  unfold shortTest
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
set_option exponentiation.threshold 4096 in
private theorem short_82 :
    ∀ S∈fractionalSupports, ∀ a : Fin 16, shortTest (a.val+82) S := by
  unfold shortTest
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
set_option exponentiation.threshold 4096 in
private theorem short_98 :
    ∀ S∈fractionalSupports, ∀ a : Fin 16, shortTest (a.val+98) S := by
  unfold shortTest
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
set_option exponentiation.threshold 4096 in
private theorem short_114 :
    ∀ S∈fractionalSupports, ∀ a : Fin 16, shortTest (a.val+114) S := by
  unfold shortTest
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
set_option exponentiation.threshold 4096 in
private theorem short_130 :
    ∀ S∈fractionalSupports, ∀ a : Fin 16, shortTest (a.val+130) S := by
  unfold shortTest
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
set_option exponentiation.threshold 4096 in
private theorem short_146 :
    ∀ S∈fractionalSupports, ∀ a : Fin 16, shortTest (a.val+146) S := by
  unfold shortTest
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
set_option exponentiation.threshold 4096 in
private theorem short_162 :
    ∀ S∈fractionalSupports, ∀ a : Fin 16, shortTest (a.val+162) S := by
  unfold shortTest
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
set_option exponentiation.threshold 4096 in
private theorem short_178 :
    ∀ S∈fractionalSupports, ∀ a : Fin 16, shortTest (a.val+178) S := by
  unfold shortTest
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
set_option exponentiation.threshold 4096 in
private theorem short_194 :
    ∀ S∈fractionalSupports, ∀ a : Fin 16, shortTest (a.val+194) S := by
  unfold shortTest
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
set_option exponentiation.threshold 4096 in
private theorem short_210 :
    ∀ S∈fractionalSupports, ∀ a : Fin 16, shortTest (a.val+210) S := by
  unfold shortTest
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
set_option exponentiation.threshold 4096 in
private theorem short_226 :
    ∀ S∈fractionalSupports, ∀ a : Fin 16, shortTest (a.val+226) S := by
  unfold shortTest
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
set_option exponentiation.threshold 4096 in
private theorem short_242 :
    ∀ S∈fractionalSupports, ∀ a : Fin 14, shortTest (a.val+242) S := by
  unfold shortTest
  decide +kernel

private theorem short_checked {S : Finset ℕ} (hs : S∈fractionalSupports) {a : ℕ}
    (amin : 2≤a) (ha : a<256) : shortTest a S := by
  by_cases h2 : a<18
  · simpa [show a-2+2=a by omega] using short_2 S hs ⟨a-2,by omega⟩
  by_cases h18 : a<34
  · simpa [show a-18+18=a by omega] using short_18 S hs ⟨a-18,by omega⟩
  by_cases h34 : a<50
  · simpa [show a-34+34=a by omega] using short_34 S hs ⟨a-34,by omega⟩
  by_cases h50 : a<66
  · simpa [show a-50+50=a by omega] using short_50 S hs ⟨a-50,by omega⟩
  by_cases h66 : a<82
  · simpa [show a-66+66=a by omega] using short_66 S hs ⟨a-66,by omega⟩
  by_cases h82 : a<98
  · simpa [show a-82+82=a by omega] using short_82 S hs ⟨a-82,by omega⟩
  by_cases h98 : a<114
  · simpa [show a-98+98=a by omega] using short_98 S hs ⟨a-98,by omega⟩
  by_cases h114 : a<130
  · simpa [show a-114+114=a by omega] using short_114 S hs ⟨a-114,by omega⟩
  by_cases h130 : a<146
  · simpa [show a-130+130=a by omega] using short_130 S hs ⟨a-130,by omega⟩
  by_cases h146 : a<162
  · simpa [show a-146+146=a by omega] using short_146 S hs ⟨a-146,by omega⟩
  by_cases h162 : a<178
  · simpa [show a-162+162=a by omega] using short_162 S hs ⟨a-162,by omega⟩
  by_cases h178 : a<194
  · simpa [show a-178+178=a by omega] using short_178 S hs ⟨a-178,by omega⟩
  by_cases h194 : a<210
  · simpa [show a-194+194=a by omega] using short_194 S hs ⟨a-194,by omega⟩
  by_cases h210 : a<226
  · simpa [show a-210+210=a by omega] using short_210 S hs ⟨a-210,by omega⟩
  by_cases h226 : a<242
  · simpa [show a-226+226=a by omega] using short_226 S hs ⟨a-226,by omega⟩
  simpa [show a-242+242=a by omega] using short_242 S hs ⟨a-242,by omega⟩

private theorem generators {S : Finset ℕ} (hs : S∈fractionalSupports)
    {a : ℕ} (ha : 2≤a) :
    (if 256≤a then 2^(6*weight S) else 1)*(supportPart S a.factorial)^(weight S+6) ≤
      2^(2*weight S*padicValNat 2 a.factorial)*a.factorial^3 := by
  split_ifs with h
  · exact tail_generator hs h
  · rw [one_mul,show supportPart S a.factorial=∏ p∈S,shortWeight a p from
      Finset.prod_congr rfl (fun p hp => by
        rw [valuation_lt_256 ((support_cert S hs).2 p hp).1
          ((support_cert S hs).2 p hp).2.1 (by omega)]
        rfl)]
    exact (short_checked hs ha (by omega)).trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
        (Nat.mul_le_mul_left _ (partialTwo_le 8 a))))

private theorem weighted_list (S : Finset ℕ) (m : ℕ) (scale : ℕ → ℕ)
    (hs : ∀ p∈S,p.Prime)
    (gen : ∀ a : ℕ, 2≤a → scale a*(supportPart S a.factorial)^(m+6)≤
      2^(2*m*padicValNat 2 a.factorial)*a.factorial^3)
    (l : List ℕ) (ha : ∀ a∈l,2≤a) :
    (l.map scale).prod*(supportPart S (l.map Nat.factorial).prod)^(m+6) ≤
      2^(2*m*padicValNat 2 (l.map Nat.factorial).prod)*(l.map Nat.factorial).prod^3 := by
  induction l with
  | nil => simp [supportPart]
  | cons a l ih =>
    have h := gen a (ha a List.mem_cons_self)
    have hr := ih fun b hb => ha b (List.mem_cons_of_mem _ hb)
    change (scale a*(l.map scale).prod)*
      (supportPart S (a.factorial*(l.map Nat.factorial).prod))^(m+6) ≤ _
    rw [supportPart_mul hs
      (Nat.factorial_ne_zero _) (Erdos373PrimePowerNeighbors.factorialProduct_pos l).ne',mul_pow]
    calc
      _ = (scale a*(supportPart S a.factorial)^(m+6))*
          ((l.map scale).prod*(supportPart S (l.map Nat.factorial).prod)^(m+6)) := by ring
      _ ≤ (2^(2*m*padicValNat 2 a.factorial)*a.factorial^3)*
          (2^(2*m*padicValNat 2 (l.map Nat.factorial).prod)*(l.map Nat.factorial).prod^3) :=
        Nat.mul_le_mul h hr
      _ = _ := by
        simp only [List.map_cons,List.prod_cons,padicValNat.mul (Nat.factorial_ne_zero _)
          (Erdos373PrimePowerNeighbors.factorialProduct_pos l).ne',Nat.mul_add,pow_add,mul_pow]
        ring

theorem indices_lt_256 {x y z : ℕ} (hx : 5<x) (square : x=z^2) (upper : y+1=x)
    (odd : ¬2∣x) (hc : x.Coprime y) (hs : x.primeFactors∈fractionalSupports)
    (l : List ℕ) (ha : ∀ a∈l,2≤a) (prod : x*y=(l.map Nat.factorial).prod) :
    ∀ a∈l,a<256 := by
  intro a am
  by_contra! large
  let m := weight x.primeFactors
  let scale (b : ℕ) := if 256≤b then 2^(6*m) else 1
  have hgen := weighted_list x.primeFactors m scale
    (fun _ => Nat.prime_of_mem_primeFactors) (fun _ hb => generators hs hb) l ha
  have hv : padicValNat 2 (x*y)=padicValNat 2 y := by
    rw [padicValNat.mul (by omega : x≠0) (by omega : y≠0),
      padicValNat.eq_zero_of_not_dvd odd,Nat.zero_add]
  rw [←prod,Erdos373ExceptionalDyadic.supportPart_eq (by omega) (by omega) hc,hv] at hgen
  have hpos : ∀ t : List ℕ, 0 < (t.map scale).prod := by
    intro t
    induction t with
    | nil => simp
    | cons b t ih =>
      have hb : 0<scale b := by unfold scale; split <;> positivity
      exact Nat.mul_pos hb ih
  have dvd : scale a∣(l.map scale).prod := List.dvd_prod (List.mem_map.mpr ⟨a,am,rfl⟩)
  have hscale : 2^(6*m)≤(l.map scale).prod :=
    Nat.le_of_dvd (hpos l) (by simpa [scale,large] using dvd)
  have zodd : ¬2∣z := fun h => odd (square ▸ dvd_pow h (by decide : 2≠0))
  have zlarge : 1<z := by by_contra! h; interval_cases z <;> simp_all
  have dyadic : 2^padicValNat 2 y≤8*z := by
    have h := Erdos373PrimePowerNeighbors.dyadicPart_of_primePower_neighbor zlarge zodd
      (by decide : 2≠0) (Or.inl (upper.trans square))
    omega
  have expEq : (8*z)^(2*m)=2^(6*m)*x^m := by
    rw [square,mul_pow,←pow_mul,show (8:ℕ)=2^3 by decide,←pow_mul]
    congr 2
    omega
  have H : 2^(6*m)*x^(m+6)≤(2^(6*m)*x^m)*(x*y)^3 := calc
    _ ≤ (l.map scale).prod*x^(m+6) := Nat.mul_le_mul_right _ hscale
    _ ≤ (2^padicValNat 2 y)^(2*m)*(x*y)^3 := by
      rwa [←pow_mul,Nat.mul_comm (padicValNat 2 y)]
    _ ≤ _ := by rw [←expEq]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left dyadic _)
  have lt : x*y < x^2 := by rw [pow_two]; exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  have strict : (2^(6*m)*x^m)*(x*y)^3 < (2^(6*m)*x^m)*(x^2)^3 :=
    Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left lt (by decide)) (by positivity)
  rw [←pow_mul, mul_assoc (2^(6*m)) (x^m) (x^(2*3)),←pow_add] at strict
  exact H.not_gt strict

open Erdos373SevenIndexSquare

/-- An index at least the radical bound now leaves only 23 upper-square supports. -/
@[expose] def residualSupports : Finset (Finset ℕ) :=
  unboundedIndexCandidateSupports \ fractionalSupports

theorem residualSupports_card : residualSupports.card=23 := by
  decide +kernel

theorem seven_index_dichotomy_23_supports {x y : ℕ} (hx : 99<x) (cop : x.Coprime 6)
    (adjacent : x+1=y ∨ y+1=x) (hc : x.Coprime y)
    (l : List ℕ) (ha : ∀ a∈l,2≤a) (prod : x*y=(l.map Nat.factorial).prod)
    (seven : x.primeFactors.card=7) :
    (∀ a∈l,a<23959250058849271936000) ∨
      ((∃ z : ℕ, x=z^2) ∧ y+1=x ∧ x.primeFactors∈residualSupports) := by
  rcases seven_index_dichotomy_25_supports hx cop adjacent hc l ha prod seven with all | h
  · exact Or.inl all
  obtain ⟨⟨z,square⟩,upper,mem⟩ := h
  by_cases selected : x.primeFactors∈fractionalSupports
  · have odd := Nat.prime_two.coprime_iff_not_dvd.mp
      (cop.coprime_dvd_right (by decide : 2∣6)).symm
    exact Or.inl fun a am => (indices_lt_256 (by omega) square upper odd hc selected l ha prod a am).trans (by decide)
  · exact Or.inr ⟨⟨z,square⟩,upper,mem_sdiff.mpr ⟨mem,selected⟩⟩

#print axioms residualSupports_card
#print axioms indices_lt_256
#print axioms seven_index_dichotomy_23_supports

end Erdos373SevenFractionalWeight
