import SeedBudget.Fermat14Prime1

namespace Erdos1052SeedBudget
namespace Fermat14Arithmetic
open Finset
set_option maxRecDepth 16384

theorem pr107 : Nat.Prime 107 := by norm_num

theorem pr293 : Nat.Prime 293 := by norm_num

theorem pr188107 : Nat.Prime 188107 := by
  apply lucas_primality 188107 (3:ZMod 188107)
  · exact (residue (a:=3) (by decide) (by decide)).mpr (by decide +kernel)
  · intro q hq d
    rw [show 188107-1=(((2 ^ 1)*((3 ^ 1)*((107 ^ 1)*((293 ^ 1))))) : ℕ) by decide] at d
    simp only [Nat.Prime.dvd_mul hq] at d
    rcases d with d|d|d|d
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr2).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 3 188107 177 ((188107-1)/2)≠1 by decide +kernel) ((residue (a:=3) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr3).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 3 188107 177 ((188107-1)/3)≠1 by decide +kernel) ((residue (a:=3) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr107).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 3 188107 177 ((188107-1)/107)≠1 by decide +kernel) ((residue (a:=3) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr293).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 3 188107 177 ((188107-1)/293)≠1 by decide +kernel) ((residue (a:=3) (by decide) (by decide)).mp h)

theorem pr127 : Nat.Prime 127 := by norm_num

theorem pr6269 : Nat.Prime 6269 := by norm_num

theorem pr50153 : Nat.Prime 50153 := by
  apply lucas_primality 50153 (3:ZMod 50153)
  · exact (residue (a:=3) (by decide) (by decide)).mpr (by decide +kernel)
  · intro q hq d
    rw [show 50153-1=(((2 ^ 3)*((6269 ^ 1))) : ℕ) by decide] at d
    simp only [Nat.Prime.dvd_mul hq] at d
    rcases d with d|d
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr2).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 3 50153 177 ((50153-1)/2)≠1 by decide +kernel) ((residue (a:=3) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr6269).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 3 50153 177 ((50153-1)/6269)≠1 by decide +kernel) ((residue (a:=3) (by decide) (by decide)).mp h)

theorem pr179 : Nat.Prime 179 := by norm_num

theorem pr5227 : Nat.Prime 5227 := by norm_num

end Fermat14Arithmetic
end Erdos1052SeedBudget
