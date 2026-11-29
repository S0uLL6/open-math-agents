import SeedBudget.DyadicCofactor

namespace Erdos1052SeedBudget
open Finset

/-- In a free cubic layer all of the odd numbers between its seed root and
its Mersenne leaf obtained by reversing doubling must actually occur. -/
theorem free_cubic_run {n u w : ℕ} (hn : RegisteredNumber n) (hu : 3 ≤ u)
    (eqn : (2^u+1)*w=2^(u*3)+1) (dv : w ∣ 2^(padicValNat 2 n)+1)
    (free : componentCost n w=0) {i : ℕ} (hi : 1 ≤ i) (iu : i ≤ u) :
    2^i*(2^u-1)+1 ∈ seedComponent n w := by
  classical
  let x : ℕ := 2^u
  let term (j : ℕ) := 2^j*(x-1)+1
  let S := seedComponent n w
  have hx : 8 ≤ x := Nat.pow_le_pow_right (by decide : 0 < 2) hu
  have sub : x-1+1=x := by omega
  have eqw : w=term u := by
    rw [pow_mul] at eqn
    change (x+1)*w=x^3+1 at eqn
    change w=x*(x-1)+1
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < x+1)
    rw [eqn]
    nlinarith only [congrArg (fun b : ℕ => x*x*b) sub,
      congrArg (fun b : ℕ => x*b) sub]
  have lower := (pure_layer_info hn hu (by decide) eqn dv free).2.2.1
  have bal := seed_component_balance hn dv
  rw [free,pow_zero,mul_one] at bal
  have primes (r : ℕ) (hr : r ∈ S) : r.Prime :=
    (registered_support_balance hn.1 hn.2.1 hn.2.2.1).1 r (mem_filter.mp hr).1
  have takePrime {r : ℕ} (hp : r.Prime) (odd : r ≠ 2)
      (hit : r ∣ w*(∏ q ∈ S,(q+1))) : r ∈ S := by
    rw [bal] at hit
    rcases hp.dvd_mul.mp hit with h|h
    · exact (odd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h))).elim
    · obtain ⟨q,hq,qr⟩ := (hp.prime.dvd_finsetProd_iff id).mp h
      exact ((Nat.prime_dvd_prime_iff_eq hp (primes q hq)).mp qr) ▸ hq
  have takeTerm (j : ℕ) (pos : 1 ≤ j) (le : j ≤ u)
      (hit : term j ∣ w*(∏ q ∈ S,(q+1))) : term j ∈ S := by
    have power : 2^j ≤ x := Nat.pow_le_pow_right (by decide : 0 < 2) le
    have positive := Nat.one_le_two_pow (n:=j)
    have bound : term j ≤ x*x := by
      have h := Nat.mul_le_mul_right (x-1) power
      change 2^j*(x-1)+1 ≤ x*x
      nlinarith only [h, congrArg (fun b : ℕ => x*b) sub,hx]
    have size : 1 < term j := by
      change 1 < 2^j*(x-1)+1
      have := Nat.mul_pos (by omega : 0 < 2^j) (by omega : 0 < x-1)
      omega
    have eo : 2 ∣ 2^j*(x-1) := (dvd_pow_self 2 (by omega : j ≠ 0)).trans (dvd_mul_right _ _)
    have nd : ¬2 ∣ term j := by dsimp [term]; omega
    let r := (term j).minFac
    have rp : r.Prime := Nat.minFac_prime (by omega)
    have rd : r ∣ term j := Nat.minFac_dvd _
    have inS := takePrime rp (fun e => nd (e ▸ rd)) (rd.trans hit)
    have above := lower r inS
    change x < r at above
    have prime : (term j).Prime := by
      by_contra bad
      have h := Nat.minFac_sq_le_self (by omega : 0 < term j) bad
      change r^2 ≤ term j at h
      have lt := Nat.mul_self_lt_mul_self above
      nlinarith only [lt,h,bound]
    exact takePrime prime (fun e => nd (e ▸ dvd_refl _)) hit
  apply Nat.decreasingInduction' (P:=fun j => term j ∈ S) (n:=u) _ iu
  · apply takeTerm u (by omega) le_rfl
    rw [←eqw]
    exact dvd_mul_right _ _
  · intro j ju ij succ
    apply takeTerm j (by omega) ju.le
    have double : term (j+1)+1=2*term j := by dsimp [term]; rw [pow_succ]; ring
    have edge : term j ∣ term (j+1)+1 := by rw [double]; exact dvd_mul_left _ _
    exact (edge.trans (dvd_prod_of_mem (fun q : ℕ => q+1) succ)).trans (dvd_mul_left _ _)

/-- A free cubic layer cannot start at an exponent with a proper odd
quotient: a divisor of 2^h+1 divides a term in the forced run. -/
theorem cubic_layer_odd_quotient {n h d w : ℕ} (hn : RegisteredNumber n) (hp : 1 ≤ h)
    (odd : Odd d) (big : 3 ≤ d) (eqn : (2^(h*d)+1)*w=2^((h*d)*3)+1)
    (dv : w ∣ 2^(padicValNat 2 n)+1) : 0 < componentCost n w := by
  by_contra! zero
  have free := Nat.eq_zero_of_le_zero zero
  have uh : 3 ≤ h*d := by nlinarith [Nat.mul_le_mul hp big]
  let j := 2*h-1
  have jpos : 1 ≤ j := by dsimp [j]; omega
  have js : j+1=2*h := by dsimp [j]; omega
  have le : j ≤ h*d := by have := Nat.mul_le_mul_left h big; omega
  have inside := free_cubic_run hn uh eqn dv free jpos le
  have large := (pure_layer_info hn uh (by decide) eqn dv free).2.2.1 _ inside
  have prime := (registered_support_balance hn.1 hn.2.1 hn.2.2.1).1 _ (mem_filter.mp inside).1
  let r := (2^h+1).minFac
  have twoD : 2 ∣ 2^h := dvd_pow_self 2 (by omega)
  have rp : r.Prime := Nat.minFac_prime (by have := Nat.one_le_two_pow (n:=h); omega : 2^h+1 ≠ 1)
  have rd : r ∣ 2^h+1 := Nat.minFac_dvd _
  have r2 : r ≠ 2 := by intro e; rw [e] at rd; omega
  have small : r ≤ 2^(h*d) := by
    have rb := Nat.le_of_dvd (by positivity : 0 < 2^h+1) rd
    have he : h+1 ≤ h*d := by have := Nat.mul_le_mul_left h big; omega
    have pw := Nat.pow_le_pow_right (by decide : 0 < 2) he
    rw [pow_succ] at pw
    have := Nat.one_le_two_pow (n:=h)
    omega
  have neg : (2:ZMod r)^h = -1 := by
    have z := (ZMod.natCast_eq_zero_iff _ _).mpr rd
    push_cast at z
    linear_combination z
  have negu : (2:ZMod r)^(h*d)= -1 := by rw [pow_mul,neg,odd.neg_one_pow]
  have one : (2:ZMod r)^(j+1)=1 := by rw [js,mul_comm,pow_mul,neg]; norm_num
  let t := 2^j*(2^(h*d)-1)+1
  have h0 : 1 ≤ 2^(h*d) := Nat.one_le_two_pow
  have z : ((2*t : ℕ) : ZMod r)=0 := by
    dsimp only [t]
    push_cast [Nat.cast_sub h0]
    rw [negu]
    rw [pow_succ] at one
    linear_combination -2*one
  have rd2 := (ZMod.natCast_eq_zero_iff _ _).mp z
  have hit := (rp.dvd_mul.mp rd2).resolve_left (fun q => r2 ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp q))
  have same := (Nat.prime_dvd_prime_iff_eq rp prime).mp hit
  change 2^(h*d) < t at large
  change r=t at same
  omega

/-- Every proper layer with quotient three starting at u ≥ 8 has positive
ternary cost, including exponents with an arbitrary odd part. -/
theorem cubic_layer_positive {n u w : ℕ} (hn : RegisteredNumber n) (hu : 8 ≤ u)
    (eqn : (2^u+1)*w=2^(u*3)+1) (dv : w ∣ 2^(padicValNat 2 n)+1) :
    0 < componentCost n w := by
  obtain ⟨e,d,odd,form⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : u ≠ 0)
  subst u
  by_cases one : d=1
  · subst d
    simp only [mul_one] at hu eqn
    have e3 : 3 ≤ e := by by_contra! h; interval_cases e <;> norm_num at hu
    exact dyadic_layer_positive hn e3 (by decide) eqn dv
  · obtain ⟨k,hk⟩ := odd
    exact cubic_layer_odd_quotient hn Nat.one_le_two_pow ⟨k,hk⟩ (by omega) eqn dv

/-- Positivity of the cubic layer also holds at the seven small starting
exponents. At u=4 the forced run would contain the composite 121. -/
theorem every_cubic_layer_positive {n u w : ℕ} (hn : RegisteredNumber n) (hu : 0 < u)
    (eqn : (2^u+1)*w=2^(u*3)+1) (dv : w ∣ 2^(padicValNat 2 n)+1) :
    0 < componentCost n w := by
  by_cases big : 8 ≤ u
  · exact cubic_layer_positive hn big eqn dv
  by_contra! zero
  have free := Nat.eq_zero_of_le_zero zero
  have ev (hu3 : 3 ≤ u) := (pure_layer_info hn hu3 (by decide) eqn dv free).1
  obtain ⟨pr,abs,bal⟩ := registered_support_balance hn.1 hn.2.1 hn.2.2.1
  interval_cases u
  · norm_num at eqn
    have ew : w=3 := by omega
    subst w
    have v3 : Nat.factorization 3 3=1 := by simp [Nat.prime_three.factorization]
    unfold componentCost at free
    omega
  · norm_num at eqn
    have ew : w=13 := by omega
    subst w
    have root : 13 ∈ seedRoots n := Finset.mem_erase.mpr
      ⟨by decide,Nat.mem_primeFactors.mpr ⟨by decide,dv,Nat.succ_ne_zero _⟩⟩
    exact abs 13 (seed_root_position hn root).1 (by decide)
  · exact (by decide : ¬Even 3) (ev (by decide))
  · have term := free_cubic_run hn (by decide : 3 ≤ 4) eqn dv free
      (by decide : 1 ≤ 3) (by decide : 3 ≤ 4)
    exact (by decide : ¬Nat.Prime 121) (pr _ (Finset.mem_filter.mp term).1)
  · exact (by decide : ¬Even 5) (ev (by decide))
  · exact (cubic_layer_odd_quotient hn (by decide : 1 ≤ 2) (by decide : Odd 3)
      (by decide) eqn dv).not_ge zero
  · exact (by decide : ¬Even 7) (ev (by decide))

/-- At higher even exponents the odd cofactor cannot contain two copies of three. -/
theorem higher_even_no_nine {n e v : ℕ} (hn : RegisteredNumber n) (emin : 3 ≤ e)
    (ov : Odd v) (form : padicValNat 2 n=2^e*v) : ¬9 ∣ v := by
  intro nine
  let u := 2^e
  have hu : 8 ≤ u := Nat.pow_le_pow_right (by decide : 0 < 2) emin
  obtain ⟨v',h⟩ := nine
  have tail : Odd v' := ov.of_dvd_nat (h ▸ dvd_mul_left v' 9)
  have top : 2^((u*3)*3)+1 ∣ 2^(padicValNat 2 n)+1 := by
    apply seed_div tail
    rw [form,h]
    change u*(9*v')=(u*3*3)*v'
    ring
  obtain ⟨c,hc⟩ := seed_div (b:=u*3) (by decide : Odd 3) (show u*3*3=u*3*3 from rfl)
  have both := (dvd_of_eq hc.symm).trans top
  have cd := (dvd_mul_left c _).trans both
  have base : 2^(u*3)+1 ∣ 2^(padicValNat 2 n)+1 := (dvd_mul_right _ c).trans both
  obtain ⟨w,hw⟩ := seed_div (b:=u) (by decide : Odd 3) (show u*3=u*3 from rfl)
  have wdiv := (dvd_mul_left w _).trans ((dvd_of_eq hw.symm).trans base)
  have paid := dyadic_layer_positive hn emin (by decide) hw.symm wdiv
  have full := (layer_costs hn (by omega : 5 ≤ u) (by decide) hw.symm base).resolve_left paid.ne'
  have paid2 := cubic_layer_positive hn (u:=u*3) (by omega) hc.symm cd
  have add := componentCost_mul hn both
  have cap := componentCost_le hn both
  omega


set_option maxRecDepth 8192 in
/-- In every branch of the registered exponent-19 family, the exponent
of two in the unitary perfect number is never a multiple of nine. -/
theorem registered_nine_excluded {n : ℕ} (hn : RegisteredNumber n) :
    ¬9 ∣ padicValNat 2 n := by
  intro hit
  obtain ⟨pr,abs,bal⟩ := registered_support_balance hn.1 hn.2.1 hn.2.2.1
  have lower := card_two_budget pr (fun h => abs 2 h (by decide)) bal
  obtain ⟨e,v,ov,form⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : padicValNat 2 n ≠ 0)
  by_cases high : 3 ≤ e
  · apply higher_even_no_nine hn high ov form
    exact ((show Nat.Coprime 9 2 by decide).pow_right e).dvd_of_dvd_mul_left (form ▸ hit)
  obtain ⟨t,vt⟩ := ov
  interval_cases e
  · have bad := hn.2.2.2.2.2 9 (by decide)
    norm_num at form bad
    omega
  · have bad := hn.2.2.2.2.1 2 (by decide)
    norm_num at form bad
    omega
  · have bad := hn.2.2.2.1 12 (by decide)
    norm_num at form bad
    omega

end Erdos1052SeedBudget
