import SeedBudget.Fermat14Prime0

namespace Erdos1052SeedBudget
namespace Fermat14Arithmetic
open Finset
set_option maxRecDepth 16384

theorem pr3463 : Nat.Prime 3463 := by norm_num

theorem pr2833 : Nat.Prime 2833 := by norm_num

theorem pr5 : Nat.Prime 5 := by norm_num

theorem pr47 : Nat.Prime 47 := by norm_num

theorem pr1103 : Nat.Prime 1103 := by norm_num

theorem pr518411 : Nat.Prime 518411 := by
  apply lucas_primality 518411 (2:ZMod 518411)
  · exact (residue (a:=2) (by decide) (by decide)).mpr (by decide +kernel)
  · intro q hq d
    rw [show 518411-1=(((2 ^ 1)*((5 ^ 1)*((47 ^ 1)*((1103 ^ 1))))) : ℕ) by decide] at d
    simp only [Nat.Prime.dvd_mul hq] at d
    rcases d with d|d|d|d
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr2).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 2 518411 177 ((518411-1)/2)≠1 by decide +kernel) ((residue (a:=2) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr5).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 2 518411 177 ((518411-1)/5)≠1 by decide +kernel) ((residue (a:=2) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr47).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 2 518411 177 ((518411-1)/47)≠1 by decide +kernel) ((residue (a:=2) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr1103).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 2 518411 177 ((518411-1)/1103)≠1 by decide +kernel) ((residue (a:=2) (by decide) (by decide)).mp h)

theorem pr2937316727 : Nat.Prime 2937316727 := by
  apply lucas_primality 2937316727 (5:ZMod 2937316727)
  · exact (residue (a:=5) (by decide) (by decide)).mpr (by decide +kernel)
  · intro q hq d
    rw [show 2937316727-1=(((2 ^ 1)*((2833 ^ 1)*((518411 ^ 1)))) : ℕ) by decide] at d
    simp only [Nat.Prime.dvd_mul hq] at d
    rcases d with d|d|d
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr2).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 5 2937316727 177 ((2937316727-1)/2)≠1 by decide +kernel) ((residue (a:=5) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr2833).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 5 2937316727 177 ((2937316727-1)/2833)≠1 by decide +kernel) ((residue (a:=5) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr518411).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 5 2937316727 177 ((2937316727-1)/518411)≠1 by decide +kernel) ((residue (a:=5) (by decide) (by decide)).mp h)

theorem pr761145015334071629 : Nat.Prime 761145015334071629 := by
  apply lucas_primality 761145015334071629 (2:ZMod 761145015334071629)
  · exact (residue (a:=2) (by decide) (by decide)).mpr (by decide +kernel)
  · intro q hq d
    rw [show 761145015334071629-1=(((2 ^ 2)*((13 ^ 1)*((1439 ^ 1)*((3463 ^ 1)*((2937316727 ^ 1)))))) : ℕ) by decide] at d
    simp only [Nat.Prime.dvd_mul hq] at d
    rcases d with d|d|d|d|d
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr2).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 2 761145015334071629 177 ((761145015334071629-1)/2)≠1 by decide +kernel) ((residue (a:=2) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr13).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 2 761145015334071629 177 ((761145015334071629-1)/13)≠1 by decide +kernel) ((residue (a:=2) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr1439).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 2 761145015334071629 177 ((761145015334071629-1)/1439)≠1 by decide +kernel) ((residue (a:=2) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr3463).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 2 761145015334071629 177 ((761145015334071629-1)/3463)≠1 by decide +kernel) ((residue (a:=2) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr2937316727).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 2 761145015334071629 177 ((761145015334071629-1)/2937316727)≠1 by decide +kernel) ((residue (a:=2) (by decide) (by decide)).mp h)

end Fermat14Arithmetic
end Erdos1052SeedBudget
