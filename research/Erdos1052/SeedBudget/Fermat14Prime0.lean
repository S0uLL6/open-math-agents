import SeedBudget.HalfCertificate
import Mathlib.NumberTheory.LucasPrimality

namespace Erdos1052SeedBudget
namespace Fermat14Arithmetic
open Finset
set_option maxRecDepth 16384

theorem residue {a p k : ℕ} (h : k<2^177) (large : 1<p) :
    (a:ZMod p)^k=1 ↔ HalfForest.powResidue a p 177 k=1 := by
  rw [HalfForest.powResidue_eq _ _ _ _ h, ←Nat.cast_pow]
  simpa [Nat.mod_eq_of_lt large] using ZMod.natCast_eq_natCast_iff' (a^k) 1 p

theorem pr2 : Nat.Prime 2 := by norm_num

theorem pr3 : Nat.Prime 3 := by norm_num

theorem pr7 : Nat.Prime 7 := by norm_num

theorem pr941 : Nat.Prime 941 := by norm_num

theorem pr553309 : Nat.Prime 553309 := by
  apply lucas_primality 553309 (6:ZMod 553309)
  · exact (residue (a:=6) (by decide) (by decide)).mpr (by decide +kernel)
  · intro q hq d
    rw [show 553309-1=(((2 ^ 2)*((3 ^ 1)*((7 ^ 2)*((941 ^ 1))))) : ℕ) by decide] at d
    simp only [Nat.Prime.dvd_mul hq] at d
    rcases d with d|d|d|d
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr2).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 6 553309 177 ((553309-1)/2)≠1 by decide +kernel) ((residue (a:=6) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr3).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 6 553309 177 ((553309-1)/3)≠1 by decide +kernel) ((residue (a:=6) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr7).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 6 553309 177 ((553309-1)/7)≠1 by decide +kernel) ((residue (a:=6) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr941).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 6 553309 177 ((553309-1)/941)≠1 by decide +kernel) ((residue (a:=6) (by decide) (by decide)).mp h)

theorem pr9959563 : Nat.Prime 9959563 := by
  apply lucas_primality 9959563 (2:ZMod 9959563)
  · exact (residue (a:=2) (by decide) (by decide)).mpr (by decide +kernel)
  · intro q hq d
    rw [show 9959563-1=(((2 ^ 1)*((3 ^ 2)*((553309 ^ 1)))) : ℕ) by decide] at d
    simp only [Nat.Prime.dvd_mul hq] at d
    rcases d with d|d|d
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr2).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 2 9959563 177 ((9959563-1)/2)≠1 by decide +kernel) ((residue (a:=2) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr3).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 2 9959563 177 ((9959563-1)/3)≠1 by decide +kernel) ((residue (a:=2) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr553309).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 2 9959563 177 ((9959563-1)/553309)≠1 by decide +kernel) ((residue (a:=2) (by decide) (by decide)).mp h)

theorem pr13 : Nat.Prime 13 := by norm_num

theorem pr1439 : Nat.Prime 1439 := by norm_num

end Fermat14Arithmetic
end Erdos1052SeedBudget
