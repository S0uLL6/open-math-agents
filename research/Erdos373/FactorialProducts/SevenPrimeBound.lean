module

public import SevenLargePrime
public import SevenPrimeSupport
public import SixPrimeThirdSupport

public section

namespace Erdos373SevenPrimeBound

open Finset Erdos373FactorialWeight

private theorem factorial_lower {a : ℕ} (ha : 2^49≤a) : 2^(24*a)≤a.factorial := by
  let b := a/2
  have hb : b≤a := by dsimp [b]; omega
  have bas : 2^48≤b := by dsimp [b]; omega
  calc
    2^(24*a) ≤ 2^(48*(a-b)) := Nat.pow_le_pow_right (by decide) (by dsimp [b]; omega)
    _ = (2^48)^(a-b) := by rw [pow_mul]
    _ ≤ b^(a-b) := Nat.pow_le_pow_left bas _
    _ ≤ b.factorial*b^(a-b) := Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)
    _ ≤ a.factorial := Nat.factorial_mul_pow_sub_le_factorial hb

private theorem large_generator {a m : ℕ} (ha : 2^49≤a) (hm : m≤5) {U : Finset ℕ}
    (prime : ∀ p∈U,p.Prime ∧ 5≤p) (seven : U.card≤7) :
    2^(6*m)*(supportPart U a.factorial)^(m+2) ≤ a.factorial := by
  have hp := seven_support_eighth a (by omega) U prime seven
  have es : 6*m+a*(m+2)*3≤24*a := by
    have left : 6*m≤30 := by omega
    have right : a*(m+2)≤a*7 := Nat.mul_le_mul_left a (by omega)
    omega
  apply (Nat.pow_le_pow_iff_left (by decide : 8≠0)).mp
  calc
    (2^(6*m)*(supportPart U a.factorial)^(m+2))^8
        = 2^(6*m*8)*((supportPart U a.factorial)^8)^(m+2) := by
          rw [mul_pow,←pow_mul,←pow_mul,Nat.mul_comm (m+2) 8,pow_mul  _ 8]
    _ ≤ 2^(6*m*8)*((2^a)^24)^(m+2) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp _)
    _ = 2^(6*m*8+a*24*(m+2)) := by rw [←pow_mul,←pow_mul,←pow_add,Nat.mul_assoc a 24]
    _ ≤ (2^(24*a))^8 := by
          rw [←pow_mul]
          apply Nat.pow_le_pow_right (by decide)
          rw [show 6*m*8+a*24*(m+2)=(6*m+a*(m+2)*3)*8 by ring]
          exact Nat.mul_le_mul_right _ es
    _ ≤ a.factorial^8 := Nat.pow_le_pow_left (factorial_lower ha) _

private theorem support_below {a r : ℕ} (ar : a<r) (prime : r.Prime) (S : Finset ℕ) :
    supportPart (insert r S) a.factorial = supportPart S a.factorial := by
  symm
  apply Finset.prod_subset (subset_insert r S)
  intro q qm notmem
  have eq := (mem_insert.mp qm).resolve_right notmem
  subst q
  rw [padicValNat.eq_zero_of_not_dvd (fun h => ar.not_ge (prime.dvd_factorial.mp h)),pow_zero]

private theorem dyadic_contradiction {x y z r m : ℕ} (hx : 5<x) (hz : x=z^2)
    (upper : y+1=x) (odd : ¬2∣x) (l : List ℕ) (hc : x.Coprime y)
    (prod : x*y=(l.map Nat.factorial).prod) (ha : ∀ a∈l,2≤a) (large : ∃ a∈l,r≤a)
    (low : ∀ a, 2≤a → (if r≤a then 2^(6*m) else 1)*
      (supportPart x.primeFactors a.factorial)^(m+2) ≤ 2^(2*m*padicValNat 2 a.factorial)*a.factorial) :
    False := by
  let scale (a : ℕ) := if r≤a then 2^(6*m) else 1
  have hw := Erdos373SixPrime.weighted_dyadic_list x.primeFactors scale (2*m) (m+2)
    (fun _ => Nat.prime_of_mem_primeFactors) low l ha
  have hv : padicValNat 2 (x*y) = padicValNat 2 y := by
    rw [padicValNat.mul (by omega : x≠0) (by omega : y≠0),
      padicValNat.eq_zero_of_not_dvd odd,Nat.zero_add]
  rw [←prod,Erdos373ExceptionalDyadic.supportPart_eq (by omega) (by omega) hc,hv] at hw
  obtain ⟨a,al,ar⟩ := large
  have hscale : 2^(6*m) ≤ (l.map scale).prod := by
    have hpos : ∀ t : List ℕ, 0<(t.map scale).prod := by
      intro t
      induction t with
      | nil => simp
      | cons b t ih =>
        have hb : 0<scale b := by unfold scale; split <;> positivity
        exact Nat.mul_pos hb ih
    have hdiv := List.dvd_prod (List.mem_map.mpr ⟨a,al,rfl⟩ : scale a ∈ l.map scale)
    exact Nat.le_of_dvd (hpos l) (by simpa [scale,ar] using hdiv)
  have zodd : ¬2∣z := fun h => odd (hz ▸ dvd_pow h (by decide : 2≠0))
  have hz1 : 1<z := by by_contra! hh; interval_cases z <;> simp_all
  have htwo : 2^padicValNat 2 y≤8*z := by
    have h := Erdos373PrimePowerNeighbors.dyadicPart_of_primePower_neighbor hz1 zodd
      (by decide : 2≠0) (Or.inl (upper.trans hz))
    omega
  have hel : (8*z)^(2*m)=2^(6*m)*x^m := by
    rw [hz,mul_pow,←pow_mul,show (8:ℕ)=2^3 by decide,←pow_mul]
    congr 2
    omega
  have main : 2^(6*m)*x^(m+2)≤(2^(6*m)*x^m)*(x*y) := calc
    _ ≤ (l.map scale).prod*x^(m+2) := Nat.mul_le_mul_right _ hscale
    _ ≤ (2^padicValNat 2 y)^(2*m)*(x*y) := by rwa [←pow_mul,Nat.mul_comm (padicValNat 2 y)]
    _ ≤ (8*z)^(2*m)*(x*y) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left htwo _)
    _ = _ := by rw [hel]
  have hxy : x*y<x^2 := by rw [pow_two]; exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  have hlt := Nat.mul_lt_mul_of_pos_left hxy (show 0<2^(6*m)*x^m by positivity)
  rw [mul_assoc (2^(6*m)) (x^m) (x^2),←pow_add] at hlt
  exact main.not_gt hlt

/-- The additional seventh prime in an extension of one of the four exceptional
six-prime supports has an effective absolute bound. -/
theorem seventh_prime_bound {x y r : ℕ} (hx : 5<x) (adj : x+1=y ∨ y+1=x) (hc : x.Coprime y)
    {S : Finset ℕ} (core : S∈exceptionalSupports) (support : x.primeFactors=insert r S)
    (l : List ℕ) (ha : ∀ a∈l,2≤a) (prod : x*y=(l.map Nat.factorial).prod) :
    r≤16*(4*(∏ p∈S,p))^2 := by
  by_contra! hlarge
  obtain ⟨⟨z,hz⟩,upper⟩ := Erdos373SevenLargePrime.large_extension_forces_upper_square
    (by omega : x≠0) adj core support hlarge l prod
  have cap : 2^49≤r := by
    have h : ∀ T∈exceptionalSupports, 2^49≤16*(4*(∏ p∈T,p))^2 := by decide
    exact (h S core).trans hlarge.le
  have rp : r.Prime := Nat.prime_of_mem_primeFactors (support ▸ mem_insert_self _ _)
  have odd : ¬2∣x := by
    intro h
    have hm := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,h,(by omega : x≠0)⟩
    rw [support] at hm
    exact (mem_insert.mp hm).elim (fun eq => by omega)
      (fun hS => (by decide : ∀ T∈exceptionalSupports, (2:ℕ)∉T) S core hS)
  have primeU : ∀ p∈x.primeFactors,p.Prime ∧ 5≤p := by
    intro p hp
    refine ⟨Nat.prime_of_mem_primeFactors hp,?_⟩
    rw [support] at hp
    exact (mem_insert.mp hp).elim (fun eq => by omega)
      (fun hS => (by decide : ∀ T∈exceptionalSupports, ∀ q∈T,5≤q) S core p hS)
  have cardU : x.primeFactors.card≤7 := by
    have h : S.card=6 := (by decide : ∀ T∈exceptionalSupports, (T:Finset ℕ).card=6) S core
    rw [support]
    have hi := card_insert_le r S
    omega
  have large : ∃ a∈l,r≤a := Erdos373ExceptionalDyadic.prime_appears rp l
    (prod ▸ dvd_mul_of_dvd_left (Nat.dvd_of_mem_primeFactors (support ▸ mem_insert_self _ _)) y)
  have reduce (m : ℕ) (m5 : m≤5)
      (small : ∀ a,2≤a → (supportPart S a.factorial)^(m+2)≤
        2^(2*m*padicValNat 2 a.factorial)*a.factorial) : False := by
    apply dyadic_contradiction hx hz upper odd l hc prod ha large
    intro a amin
    split_ifs with ar
    · exact (large_generator (cap.trans ar) m5 primeU cardU).trans
        (Nat.le_mul_of_pos_left _ (by positivity))
    · rw [one_mul,support,support_below (by omega) rp]
      exact small a amin
  have coreSplit : S∈Erdos373ExceptionalDyadic.certifiedSupports ∨ S=Erdos373ThirdSupport.support :=
    (by decide : ∀ T∈exceptionalSupports,
      T∈Erdos373ExceptionalDyadic.certifiedSupports ∨ T=Erdos373ThirdSupport.support) S core
  rcases coreSplit with others | third
  · exact reduce 4 (by decide) (fun _ h => Erdos373ExceptionalDyadic.unscaled_weight others h)
  · exact reduce 5 (by decide) (fun a h => third.symm ▸ Erdos373ThirdSupport.unscaled_weight h)

/-- All primes on a side coprime to six with exactly seven prime factors are
bounded by a single explicit number. -/
theorem all_seven_primes_bounded {x y : ℕ} (hx : 99<x) (cop : x.Coprime 6)
    (adj : x+1=y ∨ y+1=x) (hc : x.Coprime y) (l : List ℕ) (ha : ∀ a∈l,2≤a)
    (prod : x*y=(l.map Nat.factorial).prod) (seven : x.primeFactors.card=7)
    {p : ℕ} (mem : p∈x.primeFactors) : p≤2094219219769600 := by
  rcases Erdos373SevenSupport.exceptional_support_of_seven hx cop (by omega) l ha prod seven with
    ⟨S,core,subset⟩ | exactSupport
  · have size : S.card=6 := (by decide : ∀ T∈exceptionalSupports, (T:Finset ℕ).card=6) S core
    have within : ∀ q∈S,q≤2094219219769600 :=
      (by decide : ∀ T∈exceptionalSupports, ∀ q∈T,q≤2094219219769600) S core
    by_cases known : p∈S
    · exact within p known
    · have support : x.primeFactors=insert p S := by
        symm
        apply Finset.eq_of_subset_of_card_le (Finset.insert_subset mem subset)
        rw [Finset.card_insert_of_notMem known,size,seven]
      have bound := seventh_prime_bound (by omega : 5<x) adj hc core support l ha prod
      exact bound.trans ((by decide : ∀ T∈exceptionalSupports,
        16*(4*(∏ q∈T,q))^2≤2094219219769600) S core)
  · exact (by decide : ∀ T∈Erdos373SevenSupport.fullSeven, ∀ q∈T,q≤2094219219769600)
      x.primeFactors exactSupport p mem

#print axioms seventh_prime_bound
#print axioms all_seven_primes_bounded

set_option maxRecDepth 4096 in
set_option exponentiation.threshold 4096 in
private theorem factorial_ge_seven_power {a : ℕ} (large : 512≤a) : 2^(7*a)≤a.factorial := by
  induction a, large using Nat.le_induction with
  | base => decide
  | succ a ha ih =>
    rw [show 7*(a+1)=7*a+7 by omega,pow_add,Nat.factorial_succ,Nat.mul_comm (a+1)]
    exact Nat.mul_le_mul ih (by omega)

private theorem prime_power_le_dyadic {r : ℕ} (large : 61≤r) : r^8≤2^(r-1) := by
  induction r, large using Nat.le_induction with
  | base => decide
  | succ r hr ih =>
    have h : 61*(r+1)≤62*r := by omega
    have h' := Nat.pow_le_pow_left h 8
    rw [mul_pow,mul_pow] at h'
    have angle : 62^8≤61^8*2 := by decide
    have h'' := h'.trans (Nat.mul_le_mul_right (r^8) angle)
    rw [mul_assoc] at h''
    have step := Nat.le_of_mul_le_mul_left h'' (by decide : (0:ℕ)<61^8)
    have bound := step.trans (Nat.mul_le_mul_left 2 ih)
    rw [mul_comm 2,←pow_succ] at bound
    simpa only [Nat.sub_add_cancel (by omega : 1≤r),Nat.add_sub_cancel] using bound

private theorem extension_eighth {r a : ℕ} (rp : r.Prime) (large : 61≤r) (aPos : 0<a)
    {S : Finset ℕ} (core : S∈exceptionalSupports) (absent : r∉S) :
    (supportPart (insert r S) a.factorial)^8 ≤ 2^(19*a) := by
  let v := padicValNat r a.factorial
  let : Fact r.Prime := ⟨rp⟩
  have val : (r-1)*v ≤ a := (sub_one_mul_padicValNat_factorial_lt_of_ne_zero r aPos.ne').le
  have factor : (r^v)^8≤2^a := by
    calc
      _ = (r^8)^v := by rw [←pow_mul,←pow_mul,Nat.mul_comm v 8]
      _ ≤ (2^(r-1))^v := Nat.pow_le_pow_left (prime_power_le_dyadic large) _
      _ = 2^((r-1)*v) := (pow_mul _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by decide) val
  unfold supportPart
  rw [prod_insert absent,mul_pow]
  change (r^v)^8*(supportPart S a.factorial)^8≤_
  calc
    _ ≤ 2^a*2^(18*a) := Nat.mul_le_mul factor (Erdos373ExceptionalDyadic.eighth_bound core aPos)
    _ = _ := by rw [←pow_add]; congr 1; omega

private theorem extended_generator {a r m : ℕ} (ha : 512≤a) (hm : m=4 ∨ m=5)
    (rp : r.Prime) (rl : 61≤r) {S : Finset ℕ} (core : S∈exceptionalSupports) (absent : r∉S) :
    2^(6*m)*(supportPart (insert r S) a.factorial)^(m+2) ≤
      2^(2*m*padicValNat 2 a.factorial)*a.factorial := by
  let v := padicValNat 2 a.factorial
  have t := Erdos373SixPrime.partialTwo_le 6 a
  simp only [Erdos373SixPrime.partialTwo] at t
  have val : 63*a≤64*v+384 := by dsimp [v]; omega
  have es : 8*(6*m)+19*a*(m+2)≤8*(2*m*v+7*a) := by rcases hm with rfl|rfl <;> omega
  have power := extension_eighth rp rl (by omega : 0<a) core absent
  apply (Nat.pow_le_pow_iff_left (by decide : 8≠0)).mp
  calc
    (2^(6*m)*(supportPart (insert r S) a.factorial)^(m+2))^8
        = 2^(6*m*8)*((supportPart (insert r S) a.factorial)^8)^(m+2) := by
          rw [mul_pow,←pow_mul,←pow_mul,Nat.mul_comm (m+2) 8,pow_mul _ 8]
    _ ≤ 2^(6*m*8)*(2^(19*a))^(m+2) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left power _)
    _ = 2^(6*m*8+19*a*(m+2)) := by rw [←pow_mul,←pow_add]
    _ ≤ (2^(2*m*v)*2^(7*a))^8 := by
          rw [←pow_add,←pow_mul,Nat.mul_comm (2*m*v+7*a) 8]
          exact Nat.pow_le_pow_right (by decide) (by simpa only [Nat.mul_comm 8 (6*m)] using es)
    _ ≤ (2^(2*m*v)*a.factorial)^8 :=
      Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (factorial_ge_seven_power ha)) _

/-- An exceptional core extended by a prime r at least 512 cannot occur
on the upper square in a consecutive factorial product. -/
theorem upper_square_extension_lt_512 {x y z r : ℕ} (hx : 5<x) (hz : x=z^2) (upper : y+1=x)
    (odd : ¬2∣x) (hc : x.Coprime y) {S : Finset ℕ}
    (core : S∈exceptionalSupports) (absent : r∉S) (support : x.primeFactors=insert r S)
    (l : List ℕ) (ha : ∀ a∈l,2≤a) (prod : x*y=(l.map Nat.factorial).prod) :
    r<512 := by
  by_contra! large
  have mem : r∈x.primeFactors := support ▸ mem_insert_self _ _
  have rp := Nat.prime_of_mem_primeFactors mem
  have hit : ∃ a∈l,r≤a := Erdos373ExceptionalDyadic.prime_appears rp l
    (prod ▸ dvd_mul_of_dvd_left (Nat.dvd_of_mem_primeFactors mem) y)
  have reduce (m : ℕ) (hm : m=4 ∨ m=5)
      (small : ∀ a,2≤a → (supportPart S a.factorial)^(m+2)≤
        2^(2*m*padicValNat 2 a.factorial)*a.factorial) : False := by
    apply dyadic_contradiction hx hz upper odd l hc prod ha hit
    intro a amin
    rw [support]
    split_ifs with ar
    · exact extended_generator (large.trans ar) hm rp (by omega) core absent
    · rw [one_mul,support_below (by omega) rp]
      exact small a amin
  have coreSplit : S∈Erdos373ExceptionalDyadic.certifiedSupports ∨ S=Erdos373ThirdSupport.support :=
    (by decide : ∀ T∈exceptionalSupports,
      T∈Erdos373ExceptionalDyadic.certifiedSupports ∨ T=Erdos373ThirdSupport.support) S core
  rcases coreSplit with others | third
  · exact reduce 4 (Or.inl rfl) (fun _ h => Erdos373ExceptionalDyadic.unscaled_weight others h)
  · exact reduce 5 (Or.inr rfl) (fun a h => third.symm ▸ Erdos373ThirdSupport.unscaled_weight h)

#print axioms upper_square_extension_lt_512

private def coreRise32 (p : ℕ) : ℕ :=
  if p=5 then 75 else if p=7 then 90 else if p=11 then 111 else
  if p=13 then 119 else if p=17 then 131 else if p=19 then 136 else 145

private theorem core_power_parameters :
    ∀ S∈exceptionalSupports,
      (∑ p∈S,coreRise32 p*(7920/(p-1))) ≤
        (if S=Erdos373ThirdSupport.support then 69 else 71)*7920 ∧
      ∀ p∈S,p.Prime ∧ 5≤p ∧ p^32≤2^(coreRise32 p) ∧ (7920/(p-1))*(p-1)=7920 := by
  decide +kernel

private theorem wide_base_power {r : ℕ} (large : 83≤r) : r^32≤2^(3*(r-1)) := by
  induction r, large using Nat.le_induction with
  | base => decide
  | succ r hr ih =>
    have h : 83*(r+1)≤84*r := by omega
    have h' := Nat.pow_le_pow_left h 32
    rw [mul_pow,mul_pow] at h'
    have angle : 84^32≤83^32*8 := by decide
    have h'' := h'.trans (Nat.mul_le_mul_right (r^32) angle)
    rw [mul_assoc] at h''
    have step := Nat.le_of_mul_le_mul_left h'' (by decide : (0:ℕ)<83^32)
    calc
      (r+1)^32 ≤ 8*r^32 := step
      _ ≤ 8*2^(3*(r-1)) := Nat.mul_le_mul_left _ ih
      _ = 2^(3*((r+1)-1)) := by
        rw [show (8:ℕ)=2^3 by decide,←pow_add]
        congr 1
        omega

set_option maxRecDepth 4096 in
set_option exponentiation.threshold 4096 in
private theorem factorial_square_lower {a : ℕ} (large : 256≤a) : 2^(13*a)≤a.factorial^2 := by
  induction a, large using Nat.le_induction with
  | base => decide
  | succ a ha ih =>
    rw [show 13*(a+1)=13*a+13 by omega,pow_add,Nat.factorial_succ,mul_pow,
      Nat.mul_comm ((a+1)^2)]
    have pos : 128≤a+1 := by omega
    exact Nat.mul_le_mul ih ((by decide : 2^13≤128^2).trans (Nat.pow_le_pow_left pos 2))

private theorem tail_generator {S : Finset ℕ} {a r m : ℕ} (ha : 256≤a)
    (rp : r.Prime) (rl : 83≤r) (core : S∈exceptionalSupports) (absent : r∉S)
    (casesM : (m=4 ∧ S≠Erdos373ThirdSupport.support) ∨ (m=5 ∧ S=Erdos373ThirdSupport.support)) :
    2^(6*m)*(supportPart (insert r S) a.factorial)^(m+2) ≤
      2^(2*m*padicValNat 2 a.factorial)*a.factorial := by
  let K := if S=Erdos373ThirdSupport.support then 69 else 71
  obtain ⟨coef,props⟩ := core_power_parameters S core
  have sb := Erdos373ExceptionalDyadic.support_power_bound 32 K coreRise32 coef props
    (by omega : 0<a)
  let v := padicValNat r a.factorial
  let : Fact r.Prime := ⟨rp⟩
  have val : (r-1)*v≤a := (sub_one_mul_padicValNat_factorial_lt_of_ne_zero r (by omega)).le
  have rb : (r^v)^32 ≤ 2^(3*a) := by
    calc
      _ = (r^32)^v := by rw [←pow_mul,←pow_mul,Nat.mul_comm v 32]
      _ ≤ (2^(3*(r-1)))^v := Nat.pow_le_pow_left (wide_base_power rl) _
      _ = 2^(3*((r-1)*v)) := by rw [←pow_mul,Nat.mul_assoc]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ val)
  have all : (supportPart (insert r S) a.factorial)^32 ≤ 2^((K+3)*a) := by
    unfold supportPart at ⊢
    rw [prod_insert absent,mul_pow]
    change (r^v)^32*(supportPart S a.factorial)^32≤_
    calc
      _ ≤ 2^(3*a)*2^(K*a) := Nat.mul_le_mul rb sb
      _ = _ := by rw [←pow_add,Nat.add_mul,Nat.add_comm (3*a)]
  let t := padicValNat 2 a.factorial
  have tbound := Erdos373SixPrime.partialTwo_le 6 a
  simp only [Erdos373SixPrime.partialTwo] at tbound
  have valTwo : 63*a≤64*t+384 := by dsimp [t]; omega
  have exponents : (6*m)*32+(K+3)*a*(m+2)≤(2*m*t)*32+13*a*16 := by
    rcases casesM with ⟨rfl,h⟩|⟨rfl,h⟩
    · simp [K,h]; omega
    · simp [K,h]; omega
  apply (Nat.pow_le_pow_iff_left (by decide : 32≠0)).mp
  calc
    _ = 2^((6*m)*32)*((supportPart (insert r S) a.factorial)^32)^(m+2) := by
      rw [mul_pow,←pow_mul,←pow_mul,Nat.mul_comm (m+2) 32,pow_mul _ 32]
    _ ≤ 2^((6*m)*32)*(2^((K+3)*a))^(m+2) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left all _)
    _ = 2^((6*m)*32+(K+3)*a*(m+2)) := by rw [←pow_mul,←pow_add]
    _ ≤ 2^((2*m*t)*32+13*a*16) := Nat.pow_le_pow_right (by decide) exponents
    _ = (2^(2*m*t))^32*(2^(13*a))^16 := by rw [pow_add,pow_mul _ (2*m*t),pow_mul _ (13*a)]
    _ ≤ (2^(2*m*t))^32*(a.factorial^2)^16 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (factorial_square_lower ha) _)
    _ = _ := by
      symm
      rw [mul_pow, ←pow_mul, ←pow_mul]

private theorem short_valuation {a p : ℕ} (hp : p.Prime) (h5 : 5≤p) (ha : a<256) :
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

private def shortTest (a m : ℕ) (S : Finset ℕ) : Prop :=
    2^(6*m)*((∏ p∈S,shortWeight a p)*a^(a/83))^(m+2) ≤
      2^(2*m*Erdos373SixPrime.partialTwo 8 a)*a.factorial

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem short_checked_83 :
    ∀ S∈exceptionalSupports, ∀ a : Fin 16,
      shortTest (a.val+83) (if S=Erdos373ThirdSupport.support then 5 else 4) S := by
  unfold shortTest
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem short_checked_99 :
    ∀ S∈exceptionalSupports, ∀ a : Fin 16,
      shortTest (a.val+99) (if S=Erdos373ThirdSupport.support then 5 else 4) S := by
  unfold shortTest
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem short_checked_115 :
    ∀ S∈exceptionalSupports, ∀ a : Fin 16,
      shortTest (a.val+115) (if S=Erdos373ThirdSupport.support then 5 else 4) S := by
  unfold shortTest
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem short_checked_131 :
    ∀ S∈exceptionalSupports, ∀ a : Fin 16,
      shortTest (a.val+131) (if S=Erdos373ThirdSupport.support then 5 else 4) S := by
  unfold shortTest
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem short_checked_147 :
    ∀ S∈exceptionalSupports, ∀ a : Fin 16,
      shortTest (a.val+147) (if S=Erdos373ThirdSupport.support then 5 else 4) S := by
  unfold shortTest
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem short_checked_163 :
    ∀ S∈exceptionalSupports, ∀ a : Fin 16,
      shortTest (a.val+163) (if S=Erdos373ThirdSupport.support then 5 else 4) S := by
  unfold shortTest
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem short_checked_179 :
    ∀ S∈exceptionalSupports, ∀ a : Fin 16,
      shortTest (a.val+179) (if S=Erdos373ThirdSupport.support then 5 else 4) S := by
  unfold shortTest
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem short_checked_195 :
    ∀ S∈exceptionalSupports, ∀ a : Fin 16,
      shortTest (a.val+195) (if S=Erdos373ThirdSupport.support then 5 else 4) S := by
  unfold shortTest
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem short_checked_211 :
    ∀ S∈exceptionalSupports, ∀ a : Fin 16,
      shortTest (a.val+211) (if S=Erdos373ThirdSupport.support then 5 else 4) S := by
  unfold shortTest
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem short_checked_227 :
    ∀ S∈exceptionalSupports, ∀ a : Fin 16,
      shortTest (a.val+227) (if S=Erdos373ThirdSupport.support then 5 else 4) S := by
  unfold shortTest
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem short_checked_243 :
    ∀ S∈exceptionalSupports, ∀ a : Fin 13,
      shortTest (a.val+243) (if S=Erdos373ThirdSupport.support then 5 else 4) S := by
  unfold shortTest
  decide +kernel

private theorem short_checked (S : Finset ℕ) (core : S∈exceptionalSupports)
    (a : ℕ) (lo : 83≤a) (hi : a<256) :
    shortTest a (if S=Erdos373ThirdSupport.support then 5 else 4) S := by
  by_cases h83 : a<99
  · have x := short_checked_83 S core ⟨a-83,by omega⟩
    have eq : a-83+83=a := by omega
    simpa only [eq] using x
  by_cases h99 : a<115
  · have x := short_checked_99 S core ⟨a-99,by omega⟩
    have eq : a-99+99=a := by omega
    simpa only [eq] using x
  by_cases h115 : a<131
  · have x := short_checked_115 S core ⟨a-115,by omega⟩
    have eq : a-115+115=a := by omega
    simpa only [eq] using x
  by_cases h131 : a<147
  · have x := short_checked_131 S core ⟨a-131,by omega⟩
    have eq : a-131+131=a := by omega
    simpa only [eq] using x
  by_cases h147 : a<163
  · have x := short_checked_147 S core ⟨a-147,by omega⟩
    have eq : a-147+147=a := by omega
    simpa only [eq] using x
  by_cases h163 : a<179
  · have x := short_checked_163 S core ⟨a-163,by omega⟩
    have eq : a-163+163=a := by omega
    simpa only [eq] using x
  by_cases h179 : a<195
  · have x := short_checked_179 S core ⟨a-179,by omega⟩
    have eq : a-179+179=a := by omega
    simpa only [eq] using x
  by_cases h195 : a<211
  · have x := short_checked_195 S core ⟨a-195,by omega⟩
    have eq : a-195+195=a := by omega
    simpa only [eq] using x
  by_cases h211 : a<227
  · have x := short_checked_211 S core ⟨a-211,by omega⟩
    have eq : a-211+211=a := by omega
    simpa only [eq] using x
  by_cases h227 : a<243
  · have x := short_checked_227 S core ⟨a-227,by omega⟩
    have eq : a-227+227=a := by omega
    simpa only [eq] using x
  have x := short_checked_243 S core ⟨a-243,by omega⟩
  have eq : a-243+243=a := by omega
  simpa only [eq] using x

private theorem short_generator {S : Finset ℕ} {a r m : ℕ} (ra : r≤a) (ha : a<256)
    (rp : r.Prime) (rl : 83≤r) (core : S∈exceptionalSupports) (absent : r∉S)
    (casesM : (m=4 ∧ S≠Erdos373ThirdSupport.support) ∨ (m=5 ∧ S=Erdos373ThirdSupport.support)) :
    2^(6*m)*(supportPart (insert r S) a.factorial)^(m+2) ≤
      2^(2*m*padicValNat 2 a.factorial)*a.factorial := by
  let : Fact r.Prime := ⟨rp⟩
  have h : a/r < 4 := (Nat.div_lt_iff_lt_mul rp.pos).mpr (by omega)
  have hz : padicValNat r (a/r).factorial = 0 :=
    padicValNat.eq_zero_of_not_dvd (fun d => (by omega : ¬r≤a/r) (rp.dvd_factorial.mp d))
  have vr := padicValNat_factorial_mul (p:=r) (a/r)
  rw [padicValNat_mul_div_factorial,hz,zero_add] at vr
  have factor : r^padicValNat r a.factorial≤a^(a/83) :=
    (Nat.pow_le_pow_left ra _).trans (Nat.pow_le_pow_right (by omega : 0<a)
      (vr ▸ Nat.div_le_div_left rl (by decide : 0<83)))
  obtain ⟨_,pr⟩ := core_power_parameters S core
  have partEq : supportPart S a.factorial = ∏ p∈S,shortWeight a p := by
    exact prod_congr rfl (fun p hp => by rw [show padicValNat p a.factorial=
      a/p+a/p/p+a/p/p/p from short_valuation (pr p hp).1 (pr p hp).2.1 ha]; rfl)
  have check := short_checked S core a (rl.trans ra) ha
  have showM : (if S=Erdos373ThirdSupport.support then 5 else 4)=m := by
    rcases casesM with ⟨rfl,h⟩|⟨rfl,h⟩ <;> simp [h]
  rw [showM] at check
  unfold shortTest at check
  rw [←partEq] at check
  have cap : supportPart (insert r S) a.factorial≤supportPart S a.factorial*a^(a/83) := by
    unfold supportPart at ⊢
    rw [prod_insert absent,mul_comm (r^padicValNat r a.factorial)]
    exact Nat.mul_le_mul_left _ factor
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left cap _)).trans
    (check.trans (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (Erdos373SixPrime.partialTwo_le 8 a)))))

theorem upper_square_extension_lt_83 {x y z r : ℕ} (hx : 5<x) (hz : x=z^2) (upper : y+1=x)
    (odd : ¬2∣x) (hc : x.Coprime y) {S : Finset ℕ}
    (core : S∈exceptionalSupports) (absent : r∉S) (support : x.primeFactors=insert r S)
    (l : List ℕ) (ha : ∀ a∈l,2≤a) (prod : x*y=(l.map Nat.factorial).prod) :
    r<83 := by
  by_contra! large
  have mem : r∈x.primeFactors := support ▸ mem_insert_self _ _
  have rp := Nat.prime_of_mem_primeFactors mem
  have hit : ∃ a∈l,r≤a := Erdos373ExceptionalDyadic.prime_appears rp l
    (prod ▸ dvd_mul_of_dvd_left (Nat.dvd_of_mem_primeFactors mem) y)
  have reduce (m : ℕ) (hm : (m=4 ∧ S≠Erdos373ThirdSupport.support) ∨ (m=5 ∧ S=Erdos373ThirdSupport.support))
      (small : ∀ a,2≤a → (supportPart S a.factorial)^(m+2)≤
        2^(2*m*padicValNat 2 a.factorial)*a.factorial) : False := by
    apply dyadic_contradiction hx hz upper odd l hc prod ha hit
    intro a amin
    rw [support]
    split_ifs with ar
    · by_cases big : 256≤a
      · exact tail_generator big rp large core absent hm
      · exact short_generator ar (by omega) rp large core absent hm
    · rw [one_mul,support_below (by omega) rp]
      exact small a amin
  have coreSplit : S∈Erdos373ExceptionalDyadic.certifiedSupports ∨ S=Erdos373ThirdSupport.support :=
    (by decide : ∀ T∈exceptionalSupports,
      T∈Erdos373ExceptionalDyadic.certifiedSupports ∨ T=Erdos373ThirdSupport.support) S core
  rcases coreSplit with others | third
  · exact reduce 4 (Or.inl ⟨rfl,fun e => (by decide : Erdos373ThirdSupport.support ∉ Erdos373ExceptionalDyadic.certifiedSupports) (e ▸ others)⟩) (fun _ h => Erdos373ExceptionalDyadic.unscaled_weight others h)
  · exact reduce 5 (Or.inr ⟨rfl,third⟩) (fun a h => third.symm ▸ Erdos373ThirdSupport.unscaled_weight h)

#print axioms upper_square_extension_lt_83

@[expose] def rangeThreshold (S : Finset ℕ) : ℕ :=
  if S={5,7,11,17,19,23} then 29 else if S={5,7,11,13,17,23} then 59 else 61

private def rangeM (S : Finset ℕ) : ℕ :=
  if S={5,7,11,17,19,23} then 2 else if S={5,7,11,13,17,19} then 3 else
    if S=Erdos373ThirdSupport.support then 5 else 4

private def rangeC (S : Finset ℕ) : ℕ :=
  if S={5,7,11,17,19,23} then 6 else 4

private theorem range_parameters :
    ∀ S∈exceptionalSupports,
      (rangeM S=2 ∧ rangeC S=6 ∧ S≠Erdos373ThirdSupport.support) ∨
      ((rangeM S=3 ∨ rangeM S=4) ∧ rangeC S=4 ∧ S≠Erdos373ThirdSupport.support) ∨
      (rangeM S=5 ∧ rangeC S=4 ∧ S=Erdos373ThirdSupport.support) := by decide

private theorem range_threshold_properties :
    ∀ S∈exceptionalSupports, 29≤rangeThreshold S ∧ 3≤rangeC S ∧
      (rangeThreshold S)^32≤2^(rangeC S*(rangeThreshold S-1)) := by decide

private theorem range_prime_power {r R c : ℕ} (large : R≤r) (minR : 29≤R)
    (minC : 3≤c) (base : R^32≤2^(c*(R-1))) : r^32≤2^(c*(r-1)) := by
  induction r,large using Nat.le_induction with
  | base => exact base
  | succ r hr ih =>
    have rat : 29*(r+1)≤30*r := by omega
    have rat' := Nat.pow_le_pow_left rat 32
    rw [mul_pow,mul_pow] at rat'
    have angle : 30^32≤29^32*2^c := (by decide : 30^32≤29^32*2^3).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) minC))
    have angle' := rat'.trans (Nat.mul_le_mul_right (r^32) angle)
    rw [mul_assoc] at angle'
    have grow := Nat.le_of_mul_le_mul_left angle' (by decide : (0:ℕ)<29^32)
    calc
      (r+1)^32 ≤ 2^c*r^32 := grow
      _ ≤ 2^c*2^(c*(r-1)) := Nat.mul_le_mul_left _ ih
      _ = 2^(c*((r+1)-1)) := by
        rw [←pow_add,show (r+1)-1=r by omega]
        congr 1
        calc
          _ = c*(1+(r-1)) := by ring
          _ = c*r := by congr 1; omega

private theorem range_tail_generator {S : Finset ℕ} {a r : ℕ} (ha : 256≤a)
    (rp : r.Prime) (rl : rangeThreshold S≤r) (core : S∈exceptionalSupports) (absent : r∉S)
    : let m := rangeM S
      2^(6*m)*(supportPart (insert r S) a.factorial)^(m+2) ≤
        2^(2*m*padicValNat 2 a.factorial)*a.factorial := by
  let m := rangeM S
  let C := rangeC S
  change 2^(6*m)*(supportPart (insert r S) a.factorial)^(m+2) ≤
    2^(2*m*padicValNat 2 a.factorial)*a.factorial
  have triple := range_threshold_properties S core
  have casesM := range_parameters S core
  change (m=2 ∧ C=6 ∧ S≠Erdos373ThirdSupport.support) ∨
    ((m=3 ∨ m=4) ∧ C=4 ∧ S≠Erdos373ThirdSupport.support) ∨
    (m=5 ∧ C=4 ∧ S=Erdos373ThirdSupport.support) at casesM
  let K := if S=Erdos373ThirdSupport.support then 69 else 71
  obtain ⟨coef,props⟩ := core_power_parameters S core
  have sb := Erdos373ExceptionalDyadic.support_power_bound 32 K coreRise32 coef props
    (by omega : 0<a)
  let v := padicValNat r a.factorial
  let : Fact r.Prime := ⟨rp⟩
  have val : (r-1)*v≤a := (sub_one_mul_padicValNat_factorial_lt_of_ne_zero r (by omega)).le
  have rb : (r^v)^32 ≤ 2^(C*a) := by
    calc
      _ = (r^32)^v := by rw [←pow_mul,←pow_mul,Nat.mul_comm v 32]
      _ ≤ (2^(C*(r-1)))^v := Nat.pow_le_pow_left (range_prime_power rl triple.1 triple.2.1 triple.2.2) _
      _ = 2^(C*((r-1)*v)) := by rw [←pow_mul,Nat.mul_assoc]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ val)
  have all : (supportPart (insert r S) a.factorial)^32 ≤ 2^((K+C)*a) := by
    unfold supportPart at ⊢
    rw [prod_insert absent,mul_pow]
    change (r^v)^32*(supportPart S a.factorial)^32≤_
    calc
      _ ≤ 2^(C*a)*2^(K*a) := Nat.mul_le_mul rb sb
      _ = _ := by rw [←pow_add,Nat.add_mul,Nat.add_comm (C*a)]
  let t := padicValNat 2 a.factorial
  have tbound := Erdos373SixPrime.partialTwo_le 6 a
  simp only [Erdos373SixPrime.partialTwo] at tbound
  have valTwo : 63*a≤64*t+384 := by dsimp [t]; omega
  have exponents : (6*m)*32+(K+C)*a*(m+2)≤(2*m*t)*32+13*a*16 := by
    rcases casesM with ⟨eq,ec,hs⟩ | ⟨eq|eq,ec,hs⟩ | ⟨eq,ec,hs⟩ <;>
      rw [eq,ec] <;> simp [K,hs] <;> omega
  apply (Nat.pow_le_pow_iff_left (by decide : 32≠0)).mp
  calc
    _ = 2^((6*m)*32)*((supportPart (insert r S) a.factorial)^32)^(m+2) := by
      rw [mul_pow,←pow_mul,←pow_mul,Nat.mul_comm (m+2) 32,pow_mul _ 32]
    _ ≤ 2^((6*m)*32)*(2^((K+C)*a))^(m+2) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left all _)
    _ = 2^((6*m)*32+(K+C)*a*(m+2)) := by rw [←pow_mul,←pow_add]
    _ ≤ 2^((2*m*t)*32+13*a*16) := Nat.pow_le_pow_right (by decide) exponents
    _ = (2^(2*m*t))^32*(2^(13*a))^16 := by rw [pow_add,pow_mul _ (2*m*t),pow_mul _ (13*a)]
    _ ≤ (2^(2*m*t))^32*(a.factorial^2)^16 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (factorial_square_lower ha) _)
    _ = _ := by
      symm
      rw [mul_pow, ←pow_mul, ←pow_mul]

private def rangeShortTest (a : ℕ) (S : Finset ℕ) : Prop :=
    let m := rangeM S
    ((∏ p∈S,shortWeight a p)*a^(a/rangeThreshold S))^(m+2) ≤
      2^(2*m*Erdos373SixPrime.partialTwo 8 a)*a.factorial

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem range_checked_2 :
    ∀ S∈exceptionalSupports, ∀ a : Fin 16, rangeShortTest (a.val+2) S := by
  unfold rangeShortTest
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem range_checked_18 :
    ∀ S∈exceptionalSupports, ∀ a : Fin 16, rangeShortTest (a.val+18) S := by
  unfold rangeShortTest
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem range_checked_34 :
    ∀ S∈exceptionalSupports, ∀ a : Fin 16, rangeShortTest (a.val+34) S := by
  unfold rangeShortTest
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem range_checked_50 :
    ∀ S∈exceptionalSupports, ∀ a : Fin 16, rangeShortTest (a.val+50) S := by
  unfold rangeShortTest
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem range_checked_66 :
    ∀ S∈exceptionalSupports, ∀ a : Fin 16, rangeShortTest (a.val+66) S := by
  unfold rangeShortTest
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem range_checked_82 :
    ∀ S∈exceptionalSupports, ∀ a : Fin 16, rangeShortTest (a.val+82) S := by
  unfold rangeShortTest
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem range_checked_98 :
    ∀ S∈exceptionalSupports, ∀ a : Fin 16, rangeShortTest (a.val+98) S := by
  unfold rangeShortTest
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem range_checked_114 :
    ∀ S∈exceptionalSupports, ∀ a : Fin 16, rangeShortTest (a.val+114) S := by
  unfold rangeShortTest
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem range_checked_130 :
    ∀ S∈exceptionalSupports, ∀ a : Fin 16, rangeShortTest (a.val+130) S := by
  unfold rangeShortTest
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem range_checked_146 :
    ∀ S∈exceptionalSupports, ∀ a : Fin 16, rangeShortTest (a.val+146) S := by
  unfold rangeShortTest
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem range_checked_162 :
    ∀ S∈exceptionalSupports, ∀ a : Fin 16, rangeShortTest (a.val+162) S := by
  unfold rangeShortTest
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem range_checked_178 :
    ∀ S∈exceptionalSupports, ∀ a : Fin 16, rangeShortTest (a.val+178) S := by
  unfold rangeShortTest
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem range_checked_194 :
    ∀ S∈exceptionalSupports, ∀ a : Fin 16, rangeShortTest (a.val+194) S := by
  unfold rangeShortTest
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem range_checked_210 :
    ∀ S∈exceptionalSupports, ∀ a : Fin 16, rangeShortTest (a.val+210) S := by
  unfold rangeShortTest
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem range_checked_226 :
    ∀ S∈exceptionalSupports, ∀ a : Fin 16, rangeShortTest (a.val+226) S := by
  unfold rangeShortTest
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem range_checked_242 :
    ∀ S∈exceptionalSupports, ∀ a : Fin 14, rangeShortTest (a.val+242) S := by
  unfold rangeShortTest
  decide +kernel

private theorem range_checked (S : Finset ℕ) (core : S∈exceptionalSupports)
    (a : ℕ) (lo : 2≤a) (hi : a<256) : rangeShortTest a S := by
  by_cases h2 : a<18
  · have x := range_checked_2 S core ⟨a-2,by omega⟩
    have eq : a-2+2=a := by omega
    simpa only [eq] using x
  by_cases h18 : a<34
  · have x := range_checked_18 S core ⟨a-18,by omega⟩
    have eq : a-18+18=a := by omega
    simpa only [eq] using x
  by_cases h34 : a<50
  · have x := range_checked_34 S core ⟨a-34,by omega⟩
    have eq : a-34+34=a := by omega
    simpa only [eq] using x
  by_cases h50 : a<66
  · have x := range_checked_50 S core ⟨a-50,by omega⟩
    have eq : a-50+50=a := by omega
    simpa only [eq] using x
  by_cases h66 : a<82
  · have x := range_checked_66 S core ⟨a-66,by omega⟩
    have eq : a-66+66=a := by omega
    simpa only [eq] using x
  by_cases h82 : a<98
  · have x := range_checked_82 S core ⟨a-82,by omega⟩
    have eq : a-82+82=a := by omega
    simpa only [eq] using x
  by_cases h98 : a<114
  · have x := range_checked_98 S core ⟨a-98,by omega⟩
    have eq : a-98+98=a := by omega
    simpa only [eq] using x
  by_cases h114 : a<130
  · have x := range_checked_114 S core ⟨a-114,by omega⟩
    have eq : a-114+114=a := by omega
    simpa only [eq] using x
  by_cases h130 : a<146
  · have x := range_checked_130 S core ⟨a-130,by omega⟩
    have eq : a-130+130=a := by omega
    simpa only [eq] using x
  by_cases h146 : a<162
  · have x := range_checked_146 S core ⟨a-146,by omega⟩
    have eq : a-146+146=a := by omega
    simpa only [eq] using x
  by_cases h162 : a<178
  · have x := range_checked_162 S core ⟨a-162,by omega⟩
    have eq : a-162+162=a := by omega
    simpa only [eq] using x
  by_cases h178 : a<194
  · have x := range_checked_178 S core ⟨a-178,by omega⟩
    have eq : a-178+178=a := by omega
    simpa only [eq] using x
  by_cases h194 : a<210
  · have x := range_checked_194 S core ⟨a-194,by omega⟩
    have eq : a-194+194=a := by omega
    simpa only [eq] using x
  by_cases h210 : a<226
  · have x := range_checked_210 S core ⟨a-210,by omega⟩
    have eq : a-210+210=a := by omega
    simpa only [eq] using x
  by_cases h226 : a<242
  · have x := range_checked_226 S core ⟨a-226,by omega⟩
    have eq : a-226+226=a := by omega
    simpa only [eq] using x
  have x := range_checked_242 S core ⟨a-242,by omega⟩
  have eq : a-242+242=a := by omega
  simpa only [eq] using x

private theorem range_short_generator {S : Finset ℕ} {a r : ℕ} (ha : a<256) (amin : 2≤a)
    (rp : r.Prime) (rl : rangeThreshold S≤r) (core : S∈exceptionalSupports) (absent : r∉S) :
    let m := rangeM S
    (supportPart (insert r S) a.factorial)^(m+2) ≤
      2^(2*m*padicValNat 2 a.factorial)*a.factorial := by
  let m := rangeM S
  let R := rangeThreshold S
  change R≤r at rl
  have minR : 29≤R := (range_threshold_properties S core).1
  let : Fact r.Prime := ⟨rp⟩
  have h : a/r<9 := (Nat.div_lt_iff_lt_mul rp.pos).mpr (by omega)
  have hz : padicValNat r (a/r).factorial=0 :=
    padicValNat.eq_zero_of_not_dvd (fun d => (by omega : ¬r≤a/r) (rp.dvd_factorial.mp d))
  have vr := padicValNat_factorial_mul (p:=r) (a/r)
  rw [padicValNat_mul_div_factorial,hz,zero_add] at vr
  have factor : r^padicValNat r a.factorial≤a^(a/R) := by
    by_cases ra : r≤a
    · exact (Nat.pow_le_pow_left ra _).trans (Nat.pow_le_pow_right (by omega : 0<a)
        (vr ▸ Nat.div_le_div_left rl (by omega : 0<R)))
    · rw [padicValNat.eq_zero_of_not_dvd (fun d => ra (rp.dvd_factorial.mp d)),pow_zero]
      exact Nat.one_le_pow _ _ (by omega)
  obtain ⟨_,pr⟩ := core_power_parameters S core
  have partEq : supportPart S a.factorial = ∏ p∈S,shortWeight a p := by
    exact prod_congr rfl (fun p hp => by rw [show padicValNat p a.factorial=
      a/p+a/p/p+a/p/p/p from short_valuation (pr p hp).1 (pr p hp).2.1 ha]; rfl)
  have check := range_checked S core a amin ha
  unfold rangeShortTest at check
  rw [←partEq] at check
  have cap : supportPart (insert r S) a.factorial≤supportPart S a.factorial*a^(a/R) := by
    unfold supportPart at ⊢
    rw [prod_insert absent,mul_comm (r^padicValNat r a.factorial)]
    exact Nat.mul_le_mul_left _ factor
  exact (Nat.pow_le_pow_left cap _).trans
    (check.trans (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (Erdos373SixPrime.partialTwo_le 8 a)))))

/-- On the upper-square supports whose extra prime passes the core cutoff,
all factorial indices are below 256. -/
theorem upper_square_indices_lt_256 {x y z r : ℕ} (hx : 5<x) (hz : x=z^2) (upper : y+1=x)
    (odd : ¬2∣x) (hc : x.Coprime y) {S : Finset ℕ}
    (core : S∈exceptionalSupports) (absent : r∉S) (support : x.primeFactors=insert r S)
    (rl : rangeThreshold S≤r)
    (l : List ℕ) (ha : ∀ a∈l,2≤a) (prod : x*y=(l.map Nat.factorial).prod) :
    ∀ a∈l,a<256 := by
  intro a mem
  by_contra! large
  have rp := Nat.prime_of_mem_primeFactors (support ▸ mem_insert_self r S)
  apply dyadic_contradiction (m:=rangeM S) hx hz upper odd l hc prod ha ⟨a,mem,large⟩
  intro b bm
  rw [support]
  split_ifs with big
  · exact range_tail_generator big rp rl core absent
  · rw [one_mul]
    exact range_short_generator (by omega) bm rp rl core absent

#print axioms upper_square_indices_lt_256

end Erdos373SevenPrimeBound
