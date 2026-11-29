import SeedBudget.DyadicCofactor

namespace Erdos1052SeedBudget
open Finset

/-- For a square in the higher even cofactor, the second layer is free.
The first two vertices and the exponent of the first Mersenne prime
therefore give three ordinary primality requirements on 2^e p. -/
theorem mixed_square_required_primes {n e v p : ℕ} (hn : RegisteredNumber n)
    (high : 3 ≤ e) (ov : Odd v) (form : padicValNat 2 n=2^e*v)
    (pp : p.Prime) (square : p^2 ∣ v) :
    (2^e*p+1).Prime ∧ (2^(2^e*p+1)-1).Prime ∧ (2^(2^e*p+2)-3).Prime := by
  let u := 2^e
  have big : 8 ≤ u := Nat.pow_le_pow_right (by decide : 0 < 2) high
  have op : Odd p := ov.of_dvd_nat ((dvd_pow_self p (by decide : 2≠0)).trans square)
  obtain ⟨b,hb⟩ := square
  have ob : Odd b := ov.of_dvd_nat (hb ▸ dvd_mul_left b (p^2))
  have top : 2^((u*p)*p)+1 ∣ 2^(padicValNat 2 n)+1 := by
    apply seed_div ob
    rw [form,hb]
    change u*(p^2*b)=u*p*p*b
    ring
  obtain ⟨c,hc⟩ := seed_div (b:=u*p) op (show u*p*p=u*p*p from rfl)
  have both := (dvd_of_eq hc.symm).trans top
  have cd := (dvd_mul_left c _).trans both
  have base := (dvd_mul_right _ c).trans both
  obtain ⟨w,hw⟩ := seed_div (b:=u) op (show u*p=u*p from rfl)
  have wd := (dvd_mul_left w _).trans ((dvd_of_eq hw.symm).trans base)
  have paid := dyadic_layer_positive hn high pp.two_le hw.symm wd
  have full := (layer_costs hn (by omega : 5 ≤ u) pp.pos hw.symm base).resolve_left paid.ne'
  have add := componentCost_mul hn both
  have cap := componentCost_le hn both
  have free : componentCost n c=0 := by omega
  have large : 8 ≤ u*p := big.trans (Nat.le_mul_of_pos_right _ pp.pos)
  have sm := (pure_layer_info hn (by omega : 3 ≤ u*p) pp.two_le hc.symm cd free).2.1
  have rm := pure_layer_parent hn (by omega : 6 ≤ u*p) pp.two_le hc.symm cd free
  have pr := (registered_support_balance hn.1 hn.2.1 hn.2.2.1).1
  have s := pr _ (mem_filter.mp sm).1
  exact ⟨(Nat.prime_of_pow_sub_one_prime (by omega : u*p+1≠1) s).2,s,pr _ (mem_filter.mp rm).1⟩

private theorem missed_residue {u q d b : ℕ} (prime : (2^(u+2)-3).Prime)
    (qp : q.Prime) (small : q < 2^(u+2)-3) (cycle : 2^d%q=1)
    (root : 2^(b+2)%q=3) : u%d ≠ b := by
  intro h
  have decomp : u+2 = d*(u/d)+(b+2) := by
    have div := Nat.mod_add_div u d
    rw [h] at div
    omega
  have residue : 2^(u+2)%q=3 := by
    rw [decomp,pow_add,pow_mul,Nat.mul_mod,Nat.pow_mod (2^d) _ q,cycle,one_pow,root]
    have q3 : 3 < q := root ▸ Nat.mod_lt _ qp.pos
    simp [Nat.mod_eq_of_lt (by omega : 1 < q),Nat.mod_eq_of_lt q3]
  have dvd : q ∣ 2^(u+2)-3 := by
    refine ⟨2^(u+2)/q,?_⟩
    have div := Nat.mod_add_div (2^(u+2)) q
    rw [residue] at div
    omega
  exact small.ne ((Nat.prime_dvd_prime_iff_eq qp prime).mp dvd)

/-- Residue exclusions coming from the fixed divisors 23, 37, 47 and 71
of the second mandatory prime. They complement the previous mod-30 test. -/
theorem mixed_square_parent_sieve {n e v p : ℕ} (hn : RegisteredNumber n)
    (high : 3 ≤ e) (ov : Odd v) (form : padicValNat 2 n=2^e*v)
    (pp : p.Prime) (square : p^2 ∣ v) :
    (2^e*p)%11 ≠ 6 ∧ (2^e*p)%36 ≠ 24 ∧ (2^e*p)%23 ≠ 17 ∧ (2^e*p)%35 ≠ 14 := by
  let u := 2^e*p
  have prime := (mixed_square_required_primes hn high ov form pp square).2.2
  have b : 8 ≤ 2^e := Nat.pow_le_pow_right (by decide : 0 < 2) high
  have large : 8 ≤ u := b.trans (Nat.le_mul_of_pos_right _ pp.pos)
  have power := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 10 ≤ u+2)
  change 1024 ≤ 2^(u+2) at power
  change (2^(u+2)-3).Prime at prime
  change u%11 ≠ 6 ∧ u%36 ≠ 24 ∧ u%23 ≠ 17 ∧ u%35 ≠ 14
  refine ⟨missed_residue prime (by decide : Nat.Prime 23) (by omega) (by decide) (by decide),
    missed_residue prime (by decide : Nat.Prime 37) (by omega) (by decide) (by decide),
    missed_residue prime (by decide : Nat.Prime 47) (by omega) (by decide) (by decide),
    missed_residue prime (by decide : Nat.Prime 71) (by omega) (by decide) (by decide)⟩

end Erdos1052SeedBudget
