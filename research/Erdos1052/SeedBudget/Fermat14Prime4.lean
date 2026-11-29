import SeedBudget.Fermat14Prime3

namespace Erdos1052SeedBudget
namespace Fermat14Arithmetic
open Finset
set_option maxRecDepth 16384

theorem pr2389 : Nat.Prime 2389 := by norm_num

theorem pr4945231 : Nat.Prime 4945231 := by
  apply lucas_primality 4945231 (3:ZMod 4945231)
  · exact (residue (a:=3) (by decide) (by decide)).mpr (by decide +kernel)
  · intro q hq d
    rw [show 4945231-1=(((2 ^ 1)*((3 ^ 2)*((5 ^ 1)*((23 ^ 1)*((2389 ^ 1)))))) : ℕ) by decide] at d
    simp only [Nat.Prime.dvd_mul hq] at d
    rcases d with d|d|d|d|d
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr2).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 3 4945231 177 ((4945231-1)/2)≠1 by decide +kernel) ((residue (a:=3) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr3).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 3 4945231 177 ((4945231-1)/3)≠1 by decide +kernel) ((residue (a:=3) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr5).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 3 4945231 177 ((4945231-1)/5)≠1 by decide +kernel) ((residue (a:=3) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr23).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 3 4945231 177 ((4945231-1)/23)≠1 by decide +kernel) ((residue (a:=3) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr2389).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 3 4945231 177 ((4945231-1)/2389)≠1 by decide +kernel) ((residue (a:=3) (by decide) (by decide)).mp h)

theorem pr284489248969 : Nat.Prime 284489248969 := by
  apply lucas_primality 284489248969 (11:ZMod 284489248969)
  · exact (residue (a:=11) (by decide) (by decide)).mpr (by decide +kernel)
  · intro q hq d
    rw [show 284489248969-1=(((2 ^ 3)*((3 ^ 2)*((17 ^ 1)*((47 ^ 1)*((4945231 ^ 1)))))) : ℕ) by decide] at d
    simp only [Nat.Prime.dvd_mul hq] at d
    rcases d with d|d|d|d|d
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr2).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 11 284489248969 177 ((284489248969-1)/2)≠1 by decide +kernel) ((residue (a:=11) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr3).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 11 284489248969 177 ((284489248969-1)/3)≠1 by decide +kernel) ((residue (a:=11) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr17).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 11 284489248969 177 ((284489248969-1)/17)≠1 by decide +kernel) ((residue (a:=11) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr47).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 11 284489248969 177 ((284489248969-1)/47)≠1 by decide +kernel) ((residue (a:=11) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr4945231).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 11 284489248969 177 ((284489248969-1)/4945231)≠1 by decide +kernel) ((residue (a:=11) (by decide) (by decide)).mp h)

theorem pr37552580863909 : Nat.Prime 37552580863909 := by
  apply lucas_primality 37552580863909 (6:ZMod 37552580863909)
  · exact (residue (a:=6) (by decide) (by decide)).mpr (by decide +kernel)
  · intro q hq d
    rw [show 37552580863909-1=(((2 ^ 2)*((3 ^ 1)*((11 ^ 1)*((284489248969 ^ 1))))) : ℕ) by decide] at d
    simp only [Nat.Prime.dvd_mul hq] at d
    rcases d with d|d|d|d
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr2).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 6 37552580863909 177 ((37552580863909-1)/2)≠1 by decide +kernel) ((residue (a:=6) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr3).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 6 37552580863909 177 ((37552580863909-1)/3)≠1 by decide +kernel) ((residue (a:=6) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr11).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 6 37552580863909 177 ((37552580863909-1)/11)≠1 by decide +kernel) ((residue (a:=6) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr284489248969).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 6 37552580863909 177 ((37552580863909-1)/284489248969)≠1 by decide +kernel) ((residue (a:=6) (by decide) (by decide)).mp h)

theorem pr77508526903108177 : Nat.Prime 77508526903108177 := by
  apply lucas_primality 77508526903108177 (5:ZMod 77508526903108177)
  · exact (residue (a:=5) (by decide) (by decide)).mpr (by decide +kernel)
  · intro q hq d
    rw [show 77508526903108177-1=(((2 ^ 4)*((3 ^ 1)*((43 ^ 1)*((37552580863909 ^ 1))))) : ℕ) by decide] at d
    simp only [Nat.Prime.dvd_mul hq] at d
    rcases d with d|d|d|d
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr2).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 5 77508526903108177 177 ((77508526903108177-1)/2)≠1 by decide +kernel) ((residue (a:=5) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr3).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 5 77508526903108177 177 ((77508526903108177-1)/3)≠1 by decide +kernel) ((residue (a:=5) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr43).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 5 77508526903108177 177 ((77508526903108177-1)/43)≠1 by decide +kernel) ((residue (a:=5) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr37552580863909).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 5 77508526903108177 177 ((77508526903108177-1)/37552580863909)≠1 by decide +kernel) ((residue (a:=5) (by decide) (by decide)).mp h)

theorem pr38754263451554089 : Nat.Prime 38754263451554089 := by
  apply lucas_primality 38754263451554089 (19:ZMod 38754263451554089)
  · exact (residue (a:=19) (by decide) (by decide)).mpr (by decide +kernel)
  · intro q hq d
    rw [show 38754263451554089-1=(((2 ^ 3)*((3 ^ 1)*((43 ^ 1)*((37552580863909 ^ 1))))) : ℕ) by decide] at d
    simp only [Nat.Prime.dvd_mul hq] at d
    rcases d with d|d|d|d
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr2).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 19 38754263451554089 177 ((38754263451554089-1)/2)≠1 by decide +kernel) ((residue (a:=19) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr3).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 19 38754263451554089 177 ((38754263451554089-1)/3)≠1 by decide +kernel) ((residue (a:=19) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr43).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 19 38754263451554089 177 ((38754263451554089-1)/43)≠1 by decide +kernel) ((residue (a:=19) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr37552580863909).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 19 38754263451554089 177 ((38754263451554089-1)/37552580863909)≠1 by decide +kernel) ((residue (a:=19) (by decide) (by decide)).mp h)

end Fermat14Arithmetic
end Erdos1052SeedBudget
