import SeedBudget.Fermat14Prime2

namespace Erdos1052SeedBudget
namespace Fermat14Arithmetic
open Finset
set_option maxRecDepth 16384

theorem pr5613799 : Nat.Prime 5613799 := by
  apply lucas_primality 5613799 (15:ZMod 5613799)
  · exact (residue (a:=15) (by decide) (by decide)).mpr (by decide +kernel)
  · intro q hq d
    rw [show 5613799-1=(((2 ^ 1)*((3 ^ 1)*((179 ^ 1)*((5227 ^ 1))))) : ℕ) by decide] at d
    simp only [Nat.Prime.dvd_mul hq] at d
    rcases d with d|d|d|d
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr2).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 15 5613799 177 ((5613799-1)/2)≠1 by decide +kernel) ((residue (a:=15) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr3).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 15 5613799 177 ((5613799-1)/3)≠1 by decide +kernel) ((residue (a:=15) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr179).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 15 5613799 177 ((5613799-1)/179)≠1 by decide +kernel) ((residue (a:=15) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr5227).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 15 5613799 177 ((5613799-1)/5227)≠1 by decide +kernel) ((residue (a:=15) (by decide) (by decide)).mp h)

theorem pr643620696810643 : Nat.Prime 643620696810643 := by
  apply lucas_primality 643620696810643 (2:ZMod 643620696810643)
  · exact (residue (a:=2) (by decide) (by decide)).mpr (by decide +kernel)
  · intro q hq d
    rw [show 643620696810643-1=(((2 ^ 1)*((3 ^ 2)*((127 ^ 1)*((50153 ^ 1)*((5613799 ^ 1)))))) : ℕ) by decide] at d
    simp only [Nat.Prime.dvd_mul hq] at d
    rcases d with d|d|d|d|d
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr2).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 2 643620696810643 177 ((643620696810643-1)/2)≠1 by decide +kernel) ((residue (a:=2) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr3).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 2 643620696810643 177 ((643620696810643-1)/3)≠1 by decide +kernel) ((residue (a:=2) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr127).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 2 643620696810643 177 ((643620696810643-1)/127)≠1 by decide +kernel) ((residue (a:=2) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr50153).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 2 643620696810643 177 ((643620696810643-1)/50153)≠1 by decide +kernel) ((residue (a:=2) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr5613799).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 2 643620696810643 177 ((643620696810643-1)/5613799)≠1 by decide +kernel) ((residue (a:=2) (by decide) (by decide)).mp h)

theorem pr8717008205877092841673 : Nat.Prime 8717008205877092841673 := by
  apply lucas_primality 8717008205877092841673 (10:ZMod 8717008205877092841673)
  · exact (residue (a:=10) (by decide) (by decide)).mpr (by decide +kernel)
  · intro q hq d
    rw [show 8717008205877092841673-1=(((2 ^ 3)*((3 ^ 2)*((188107 ^ 1)*((643620696810643 ^ 1))))) : ℕ) by decide] at d
    simp only [Nat.Prime.dvd_mul hq] at d
    rcases d with d|d|d|d
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr2).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 10 8717008205877092841673 177 ((8717008205877092841673-1)/2)≠1 by decide +kernel) ((residue (a:=10) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr3).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 10 8717008205877092841673 177 ((8717008205877092841673-1)/3)≠1 by decide +kernel) ((residue (a:=10) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr188107).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 10 8717008205877092841673 177 ((8717008205877092841673-1)/188107)≠1 by decide +kernel) ((residue (a:=10) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr643620696810643).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 10 8717008205877092841673 177 ((8717008205877092841673-1)/643620696810643)≠1 by decide +kernel) ((residue (a:=10) (by decide) (by decide)).mp h)

theorem pr116928085873074369829035993834596371340386703423373313 : Nat.Prime 116928085873074369829035993834596371340386703423373313 := by
  apply lucas_primality 116928085873074369829035993834596371340386703423373313 (5:ZMod 116928085873074369829035993834596371340386703423373313)
  · exact (residue (a:=5) (by decide) (by decide)).mpr (by decide +kernel)
  · intro q hq d
    rw [show 116928085873074369829035993834596371340386703423373313-1=(((2 ^ 16)*((3 ^ 3)*((9959563 ^ 1)*((761145015334071629 ^ 1)*((8717008205877092841673 ^ 1)))))) : ℕ) by decide] at d
    simp only [Nat.Prime.dvd_mul hq] at d
    rcases d with d|d|d|d|d
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr2).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 5 116928085873074369829035993834596371340386703423373313 177 ((116928085873074369829035993834596371340386703423373313-1)/2)≠1 by decide +kernel) ((residue (a:=5) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr3).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 5 116928085873074369829035993834596371340386703423373313 177 ((116928085873074369829035993834596371340386703423373313-1)/3)≠1 by decide +kernel) ((residue (a:=5) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr9959563).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 5 116928085873074369829035993834596371340386703423373313 177 ((116928085873074369829035993834596371340386703423373313-1)/9959563)≠1 by decide +kernel) ((residue (a:=5) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr761145015334071629).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 5 116928085873074369829035993834596371340386703423373313 177 ((116928085873074369829035993834596371340386703423373313-1)/761145015334071629)≠1 by decide +kernel) ((residue (a:=5) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr8717008205877092841673).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 5 116928085873074369829035993834596371340386703423373313 177 ((116928085873074369829035993834596371340386703423373313-1)/8717008205877092841673)≠1 by decide +kernel) ((residue (a:=5) (by decide) (by decide)).mp h)

theorem pr43 : Nat.Prime 43 := by norm_num

theorem pr11 : Nat.Prime 11 := by norm_num

theorem pr17 : Nat.Prime 17 := by norm_num

theorem pr23 : Nat.Prime 23 := by norm_num

end Fermat14Arithmetic
end Erdos1052SeedBudget
