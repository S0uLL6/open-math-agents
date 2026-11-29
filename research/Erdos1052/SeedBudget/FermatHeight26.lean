import SeedBudget.HalfCertificate
import Mathlib.NumberTheory.LucasPrimality

namespace Erdos1052SeedBudget
namespace FermatHeight26
open Finset
set_option maxRecDepth 16384

private theorem residue {a p k : ℕ} (h : k<2^64) (large : 1<p) :
    (a:ZMod p)^k=1 ↔ HalfForest.powResidue a p 64 k=1 := by
  rw [HalfForest.powResidue_eq _ _ _ _ h, ←Nat.cast_pow]
  simpa [Nat.mod_eq_of_lt large] using ZMod.natCast_eq_natCast_iff' (a^k) 1 p

private theorem pr2 : Nat.Prime 2 := by norm_num

private theorem pr5 : Nat.Prime 5 := by norm_num

private theorem pr11 : Nat.Prime 11 := by norm_num

private theorem pr19 : Nat.Prime 19 := by norm_num

private theorem pr137 : Nat.Prime 137 := by norm_num

private theorem pr76861124116481 : Nat.Prime 76861124116481 := by
  apply lucas_primality 76861124116481 (7:ZMod 76861124116481)
  · exact (residue (a:=7) (by decide) (by decide)).mpr (by decide +kernel)
  · intro q hq d
    rw [show 76861124116481-1=(((2^29)*((5^1)*((11^1)*((19^1)*((137^1)))))) : ℕ) by decide] at d
    simp only [Nat.Prime.dvd_mul hq] at d
    rcases d with d|d|d|d|d
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr2).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 7 76861124116481 64 ((76861124116481-1)/2)≠1 by decide +kernel) ((residue (a:=7) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr5).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 7 76861124116481 64 ((76861124116481-1)/5)≠1 by decide +kernel) ((residue (a:=7) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr11).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 7 76861124116481 64 ((76861124116481-1)/11)≠1 by decide +kernel) ((residue (a:=7) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr19).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 7 76861124116481 64 ((76861124116481-1)/19)≠1 by decide +kernel) ((residue (a:=7) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr137).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 7 76861124116481 64 ((76861124116481-1)/137)≠1 by decide +kernel) ((residue (a:=7) (by decide) (by decide)).mp h)

private theorem pr7 : Nat.Prime 7 := by norm_num

private theorem pr47 : Nat.Prime 47 := by norm_num

private theorem pr101 : Nat.Prime 101 := by norm_num

private theorem pr431 : Nat.Prime 431 := by norm_num

private theorem pr6389 : Nat.Prime 6389 := by norm_num

private theorem pr27536591 : Nat.Prime 27536591 := by
  apply lucas_primality 27536591 (11:ZMod 27536591)
  · exact (residue (a:=11) (by decide) (by decide)).mpr (by decide +kernel)
  · intro q hq d
    rw [show 27536591-1=(((2^1)*((5^1)*((431^1)*((6389^1))))) : ℕ) by decide] at d
    simp only [Nat.Prime.dvd_mul hq] at d
    rcases d with d|d|d|d
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr2).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 11 27536591 64 ((27536591-1)/2)≠1 by decide +kernel) ((residue (a:=11) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr5).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 11 27536591 64 ((27536591-1)/5)≠1 by decide +kernel) ((residue (a:=11) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr431).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 11 27536591 64 ((27536591-1)/431)≠1 by decide +kernel) ((residue (a:=11) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr6389).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 11 27536591 64 ((27536591-1)/6389)≠1 by decide +kernel) ((residue (a:=11) (by decide) (by decide)).mp h)

private theorem pr12810187352747 : Nat.Prime 12810187352747 := by
  apply lucas_primality 12810187352747 (2:ZMod 12810187352747)
  · exact (residue (a:=2) (by decide) (by decide)).mpr (by decide +kernel)
  · intro q hq d
    rw [show 12810187352747-1=(((2^1)*((7^2)*((47^1)*((101^1)*((27536591^1)))))) : ℕ) by decide] at d
    simp only [Nat.Prime.dvd_mul hq] at d
    rcases d with d|d|d|d|d
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr2).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 2 12810187352747 64 ((12810187352747-1)/2)≠1 by decide +kernel) ((residue (a:=2) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr7).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 2 12810187352747 64 ((12810187352747-1)/7)≠1 by decide +kernel) ((residue (a:=2) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr47).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 2 12810187352747 64 ((12810187352747-1)/47)≠1 by decide +kernel) ((residue (a:=2) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr101).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 2 12810187352747 64 ((12810187352747-1)/101)≠1 by decide +kernel) ((residue (a:=2) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr27536591).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 2 12810187352747 64 ((12810187352747-1)/27536591)≠1 by decide +kernel) ((residue (a:=2) (by decide) (by decide)).mp h)

private theorem pr37 : Nat.Prime 37 := by norm_num

private theorem root_dvd {q e : ℕ} (one : 1 < q) (small : 2^e < 2^64)
    (rem : HalfForest.powResidue 2 q 64 (2^e) + 1 = q) : q ∣ 2^(2^e)+1 := by
  rw [HalfForest.powResidue_eq _ _ _ _ small] at rem
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod]
  rw [Nat.mod_eq_of_lt one,rem,Nat.mod_self]

/-- Height 26 forces a forbidden residual prime for every odd multiplier. -/
theorem excluded_heights {n e v : ℕ} (hn : RegisteredNumber n) (odd : Odd v)
    (form : padicValNat 2 n=2^e*v) : e ∉ ({26}:Finset ℕ) := by
  intro hit
  obtain ⟨pr,abs,bal⟩ := registered_support_balance hn.1 hn.2.1 hn.2.2.1
  have div := seed_div odd form
  have root (q : ℕ) (hp : q.Prime) (ne : q≠3) (dv : q∣2^(2^e)+1) : q∈residualSupport n :=
    (seed_root_position hn (q:=q) (mem_erase.mpr ⟨ne,Nat.mem_primeFactors.mpr ⟨hp,dv.trans div,by positivity⟩⟩)).1
  have edge := (residual_edges pr (fun h => abs 3 h (by decide)) bal).1
  simp only [mem_insert,mem_singleton] at hit
  rcases hit with rfl
  · have m0 := root 76861124116481 pr76861124116481 (by decide) (root_dvd (by decide) (by decide) (by decide +kernel))
    have m1 := edge 12810187352747 pr12810187352747 (by decide) (by decide) 76861124116481 m0 (by decide)
    have m2 := edge 37 pr37 (by decide) (by decide) 12810187352747 m1 (by decide)
    have m3 := edge 19 pr19 (by decide) (by decide) 37 m2 (by decide)
    have m4 := edge 5 pr5 (by decide) (by decide) 19 m3 (by decide)
    exact abs 5 m4 (by decide)

end FermatHeight26
end Erdos1052SeedBudget
