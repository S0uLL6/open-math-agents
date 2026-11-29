import FormalConjecturesForMathlib.Data.Nat.Full
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.NumberTheory.Multiplicity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

namespace Erdos364Progress

private theorem sq_dvd_of_powerful {p n : ℕ} (hp : p.Prime) (hn : n ≠ 0)
    (hpower : n.Powerful) (hd : p ∣ n) : p ^ 2 ∣ n :=
  hpower p (Nat.mem_primeFactors.mpr ⟨hp, hd, hn⟩)

-- An exponent multiple of d must absorb the prime p if p divides
-- a^d - 1 exactly once but the lifted difference is divisible by p^2.
private theorem exponent_dvd_at_prime {p d k : ℕ} {a : ℤ} (hp : p.Prime)
    (hdk : d ∣ k) (hone : (p : ℤ) ∣ a ^ d - 1)
    (hnot : ¬ (p : ℤ) ^ 2 ∣ a ^ d - 1)
    (hsq : (p : ℤ) ^ 2 ∣ a ^ k - 1) : p ∣ k := by
  obtain ⟨m, rfl⟩ := hdk
  by_contra hpk
  have hpm : ¬ (p : ℤ) ∣ (m : ℤ) := by
    intro h
    exact hpk ((Int.natCast_dvd_natCast.mp h).mul_left d)
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hpd : ¬ (p : ℤ) ∣ a ^ d := by
    intro h
    have hdvd : (p : ℤ) ∣ a ^ d - (a ^ d - 1) := dvd_sub h hone
    rw [sub_sub_cancel] at hdvd
    exact hpz.not_isUnit (isUnit_of_dvd_one hdvd)
  have hval := emultiplicity_pow_sub_pow_of_prime hpz hone hpd hpm
  simp only [one_pow] at hval
  rw [pow_mul, pow_dvd_iff_le_emultiplicity, hval] at hsq
  exact hnot (pow_dvd_iff_le_emultiplicity.mpr hsq)

private theorem exponent_from_lower_neighbor {p d k : ℕ} (hp : p.Prime)
    (hk : 0 < k) (hdk : d ∣ k) (hpower : (2 ^ k - 1).Powerful)
    (hone : (p : ℤ) ∣ 2 ^ d - 1) (hnot : ¬ (p : ℤ) ^ 2 ∣ 2 ^ d - 1) :
    p ∣ k := by
  have hpk : (p : ℤ) ∣ (2 : ℤ) ^ k - 1 :=
    hone.trans (dvd_pow_sub_one_of_dvd hdk)
  have hgt : 1 < (2 : ℕ) ^ k := Nat.one_lt_pow (ne_of_gt hk) (by decide)
  have hc : ((2 ^ k - 1 : ℕ) : ℤ) = (2 : ℤ) ^ k - 1 := by
    rw [Nat.cast_sub hgt.le]
    push_cast
    norm_num
  rw [← hc] at hpk
  have hnat := sq_dvd_of_powerful hp (Nat.sub_ne_zero_of_lt hgt) hpower
    (Int.natCast_dvd_natCast.mp hpk)
  have hsq : ((p ^ 2 : ℕ) : ℤ) ∣ ((2 ^ k - 1 : ℕ) : ℤ) :=
    Int.natCast_dvd_natCast.mpr hnat
  rw [hc, Nat.cast_pow] at hsq
  exact exponent_dvd_at_prime hp hdk hone hnot hsq

private theorem exponent_from_signed_neighbor {p d k : ℕ} (hp : p.Prime)
    (hk : 0 < k) (hdk : d ∣ k)
    (hlo : (2 ^ k - 1).Powerful) (hhi : (2 ^ k + 1).Powerful)
    (hone : (p : ℤ) ∣ (-2 : ℤ) ^ d - 1)
    (hnot : ¬ (p : ℤ) ^ 2 ∣ (-2 : ℤ) ^ d - 1) : p ∣ k := by
  have hdiv : (p : ℤ) ∣ (-2 : ℤ) ^ k - 1 :=
    hone.trans (dvd_pow_sub_one_of_dvd hdk)
  apply exponent_dvd_at_prime hp hdk hone hnot
  rcases Nat.even_or_odd k with he | ho
  · have hgt : 1 < (2 : ℕ) ^ k := Nat.one_lt_pow (ne_of_gt hk) (by decide)
    have hcast : (-2 : ℤ) ^ k - 1 = ((2 ^ k - 1 : ℕ) : ℤ) := by
      rw [show (-2 : ℤ) = -(2 : ℤ) from rfl, he.neg_pow, Nat.cast_sub hgt.le]
      push_cast
      norm_num
    rw [hcast] at hdiv ⊢
    exact_mod_cast sq_dvd_of_powerful hp (Nat.sub_ne_zero_of_lt hgt) hlo
      (Int.natCast_dvd_natCast.mp hdiv)
  · have hcast : (-2 : ℤ) ^ k - 1 = -((2 ^ k + 1 : ℕ) : ℤ) := by
      rw [show (-2 : ℤ) = -(2 : ℤ) from rfl, ho.neg_pow]
      push_cast
      ring
    rw [hcast, dvd_neg] at hdiv ⊢
    exact_mod_cast sq_dvd_of_powerful hp (Nat.succ_ne_zero _) hhi
      (Int.natCast_dvd_natCast.mp hdiv)

private theorem three_dvd_exponent {k : ℕ} (hk : 0 < k)
    (hlo : (2 ^ k - 1).Powerful) (hhi : (2 ^ k + 1).Powerful) :
    3 ∣ k := by
  rcases Nat.even_or_odd k with h | h
  · exact exponent_from_lower_neighbor Nat.prime_three hk
      (even_iff_two_dvd.mp h) hlo (by norm_num) (by norm_num)
  · exact exponent_from_signed_neighbor Nat.prime_three hk (one_dvd k)
      hlo hhi (by norm_num) (by norm_num)

private theorem prime127 : Nat.Prime 127 := by norm_num

private theorem prime337 : Nat.Prime 337 := by norm_num

-- The modular exponentiation and the Lucas certificate below are
-- extracted from the repository's accepted proofs/oeis-a180710.lean.
private def squares (m g : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | t+1, e => if e = 0 then 1 else
    let x := squares m g t (e / 2)
    (x*x * (if e%2 = 0 then 1 else g)) % m

private lemma squares_cast (m g t e : ℕ) (h : e < 2^t) :
    (squares m g t e : ZMod m) = (g : ZMod m)^e := by
  induction t generalizing e with
  | zero =>
    have he : e = 0 := by simpa using h
    simp [he, squares]
  | succ t ih =>
    rw [pow_succ] at h
    by_cases he : e = 0
    · simp [he, squares]
    have hsmall : e / 2 < 2^t := by omega
    simp only [squares, if_neg he, ZMod.natCast_mod, Nat.cast_mul, ih _ hsmall]
    by_cases even : e % 2 = 0
    · rw [if_pos even, Nat.cast_one, mul_one, ← pow_add]
      congr 1
      omega
    · rw [if_neg even, ← pow_add, ← pow_succ]
      congr 1
      omega

private lemma squares_lt {m : ℕ} (hm : 1 < m) (g t e : ℕ) : squares m g t e < m := by
  cases t with
  | zero => exact hm
  | succ t =>
    simp only [squares]
    split
    · exact hm
    · exact Nat.mod_lt _ (by omega)

private def residue (m g e : ℕ) := squares m g (Nat.log 2 e + 1) e

private lemma residue_iff {m : ℕ} (hm : 1 < m) (g e : ℕ) :
    residue m g e = 1 ↔ (g : ZMod m) ^ e = 1 := by
  have hc := squares_cast m g (Nat.log 2 e+1) e (Nat.lt_pow_succ_log_self (by decide) _)
  change (residue m g e : ZMod m) = _ at hc
  rw [← hc]
  constructor
  · intro h
    simp [h]
  · intro h
    have := congrArg ZMod.val h
    have hr : residue m g e < m := squares_lt hm ..
    rwa [ZMod.val_natCast_of_lt hr, ZMod.val_one'' (by omega)] at this

private abbrev Certified := {p : ℕ // Nat.Prime p}

private def lucasCheck (p g : ℕ) (fs : List (Certified × ℕ)) : Bool :=
  decide (1 < p) && ((fs.map (fun f => f.1.val ^ f.2)).prod == p-1) &&
  (residue p g (p-1) == 1) &&
  fs.all (fun f => !(residue p g ((p-1)/f.1.val) == 1))

private def certify (p g : ℕ) (fs : List (Certified × ℕ))
    (h : lucasCheck p g fs = true) : Certified := ⟨p, by
  simp only [lucasCheck, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    List.all_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at h
  obtain ⟨⟨⟨hpos,hprod⟩,hpow⟩,hall⟩ := h
  refine lucas_primality p (g : ZMod p) ((residue_iff hpos _ _).mp hpow) ?_
  intro q hq hd
  rw [← hprod] at hd
  obtain ⟨v,hv,dv⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  obtain ⟨⟨z,e⟩,hf,rfl⟩ := List.mem_map.mp hv
  have eq := (Nat.prime_dvd_prime_iff_eq hq z.prop).mp (hq.dvd_of_dvd_pow dv)
  subst q
  exact fun he => hall _ hf ((residue_iff hpos _ _).mpr he)⟩

private def certified2 : Certified := ⟨2, by decide +kernel⟩
private def certified3 : Certified := ⟨3, by decide +kernel⟩
private def certified7 : Certified := ⟨7, by decide +kernel⟩
private def certified19 : Certified := ⟨19, by decide +kernel⟩
private def certified23 : Certified := ⟨23, by decide +kernel⟩
private def certified43 : Certified := ⟨43, by decide +kernel⟩
private def certified73 : Certified := ⟨73, by decide +kernel⟩
private def certified127 : Certified := ⟨127, by decide +kernel⟩
private def certified337 : Certified := ⟨337, by decide +kernel⟩
private def certified1289 : Certified := ⟨1289, by norm_num⟩
private def certified5419 := certify 5419 3 [(certified2,1),(certified3,2),(certified7,1),(certified43,1)] (by decide +kernel)
private def certified92737 := certify 92737 5 [(certified2,6),(certified3,2),(certified7,1),(certified23,1)] (by decide +kernel)
private def certified174763 := certify 174763 17 [(certified2,1),(certified3,2),(certified7,1),(certified19,1),(certified73,1)] (by decide +kernel)
private def certified649657 := certify 649657 5 [(certified2,3),(certified3,2),(certified7,1),(certified1289,1)] (by decide +kernel)
private def certified699053 := certify 699053 2 [(certified2,2),(certified174763,1)] (by decide +kernel)
private def certified77158673929 := certify 77158673929 11 [(certified2,3),(certified3,3),(certified7,1),(certified73,1),(certified699053,1)] (by decide +kernel)
private def certified170141183460469231731687303715884105727 := certify 170141183460469231731687303715884105727 43 [(certified2,1),(certified3,3),(certified7,2),(certified19,1),(certified43,1),(certified73,1),(certified127,1),(certified337,1),(certified5419,1),(certified649657,1),(certified92737,1),(certified77158673929,1)] (by decide +kernel)

private def mersenne (e : ℕ) : ℕ := 2 ^ e - 1

private theorem primeMersenne127 : Nat.Prime (mersenne 127) :=
  certified170141183460469231731687303715884105727.prop

/-- If the two neighbors of a positive power of two are powerful, its
exponent is divisible by this product of seven explicit primes. -/
theorem power_of_two_exponent_dvd {k : ℕ} (hk : 0 < k)
    (hlo : (2 ^ k - 1).Powerful) (hhi : (2 ^ k + 1).Powerful) :
    3 * 7 * 43 * 127 * 337 * 5419 * mersenne 127 ∣ k := by
  have h3 := three_dvd_exponent hk hlo hhi
  have h7 := exponent_from_lower_neighbor (p := 7) (by norm_num) hk h3 hlo
    (by norm_num) (by norm_num)
  have h21 : 21 ∣ k := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) h3 h7
  have h43 := exponent_from_signed_neighbor (p := 43) certified43.prop hk h7 hlo hhi
    (by norm_num) (by norm_num)
  have h127 := exponent_from_lower_neighbor prime127 hk h7 hlo
    (by norm_num) (by norm_num)
  have h337 := exponent_from_lower_neighbor prime337 hk h21 hlo
    (by norm_num) (by norm_num)
  have h5419 := exponent_from_signed_neighbor (p := 5419) certified5419.prop hk h21 hlo hhi
    (by norm_num) (by norm_num)
  have hM := exponent_from_lower_neighbor primeMersenne127 hk h127 hlo
    (by norm_num [mersenne]) (by norm_num [mersenne])
  have h21_43 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 21 43) h21 h43
  have h21_43_127 := Nat.Coprime.mul_dvd_of_dvd_of_dvd
    (by decide : Nat.Coprime (21 * 43) 127) h21_43 h127
  have h21_43_127_337 := Nat.Coprime.mul_dvd_of_dvd_of_dvd
    (by decide : Nat.Coprime (21 * 43 * 127) 337) h21_43_127 h337
  have hSmall := Nat.Coprime.mul_dvd_of_dvd_of_dvd
    (by decide : Nat.Coprime (21 * 43 * 127 * 337) 5419) h21_43_127_337 h5419
  exact Nat.Coprime.mul_dvd_of_dvd_of_dvd
    (by decide : Nat.Coprime (21 * 43 * 127 * 337 * 5419) (mersenne 127)) hSmall hM

/-- A precise bounded case of the open triple exclusion. -/
theorem no_triple_centered_at_small_power_of_two {k : ℕ} (hk : 0 < k)
    (hbound : k < 35632801824440578711277436434238343750272549113661) :
    ¬ ((2 ^ k - 1).Powerful ∧ (2 ^ k).Powerful ∧ (2 ^ k + 1).Powerful) := by
  rintro ⟨hlo, _, hhi⟩
  have h := Nat.le_of_dvd hk (power_of_two_exponent_dvd hk hlo hhi)
  exact (not_lt_of_ge (by simpa [mersenne] using h)) hbound

theorem h3_at_small_power_of_two {n k : ℕ} (hk : 0 < k)
    (hbound : k < 35632801824440578711277436434238343750272549113661)
    (hmid : n + 1 = 2 ^ k) :
    ¬ (Nat.Powerful n ∧ Nat.Powerful (n + 1) ∧ Nat.Powerful (n + 2)) := by
  intro h
  apply no_triple_centered_at_small_power_of_two hk hbound
  have hpred : 2 ^ k - 1 = n := by omega
  have hsucc : 2 ^ k + 1 = n + 2 := by omega
  rwa [hpred, hsucc, ← hmid]

theorem h3_at_small_prime_power {n p k : ℕ} (hp : p.Prime) (hk : 0 < k)
    (hbound : k < 35632801824440578711277436434238343750272549113661)
    (hres : n % 36 = 7 ∨ n % 36 = 27 ∨ n % 36 = 35)
    (hmid : n + 1 = p ^ k) :
    ¬ (Nat.Powerful n ∧ Nat.Powerful (n + 1) ∧ Nat.Powerful (n + 2)) := by
  have ht : 2 ∣ n + 1 := by omega
  rw [hmid] at ht
  have hd : 2 ∣ p := Nat.prime_two.dvd_of_dvd_pow ht
  have hp2 : p = 2 := by
    rcases (Nat.dvd_prime hp).mp hd with hf | he
    · omega
    · exact he.symm
  subst p
  exact h3_at_small_power_of_two hk hbound hmid

end Erdos364Progress
