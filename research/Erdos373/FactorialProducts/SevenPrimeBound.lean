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

end Erdos373SevenPrimeBound
