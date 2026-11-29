import SeedBudget.HalfCertificate
import Mathlib.NumberTheory.LucasPrimality

namespace Erdos1052SeedBudget
namespace FermatHeight14
open Finset
set_option maxRecDepth 16384

private theorem residue {a p k : ℕ} (h : k<2^177) (large : 1<p) :
    (a:ZMod p)^k=1 ↔ HalfForest.powResidue a p 177 k=1 := by
  rw [HalfForest.powResidue_eq _ _ _ _ h, ←Nat.cast_pow]
  simpa [Nat.mod_eq_of_lt large] using ZMod.natCast_eq_natCast_iff' (a^k) 1 p

private theorem pr2 : Nat.Prime 2 := by norm_num

private theorem pr3 : Nat.Prime 3 := by norm_num

private theorem pr7 : Nat.Prime 7 := by norm_num

private theorem pr941 : Nat.Prime 941 := by norm_num

private theorem pr553309 : Nat.Prime 553309 := by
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

private theorem pr9959563 : Nat.Prime 9959563 := by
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

private theorem pr13 : Nat.Prime 13 := by norm_num

private theorem pr1439 : Nat.Prime 1439 := by norm_num

private theorem pr3463 : Nat.Prime 3463 := by norm_num

private theorem pr2833 : Nat.Prime 2833 := by norm_num

private theorem pr5 : Nat.Prime 5 := by norm_num

private theorem pr47 : Nat.Prime 47 := by norm_num

private theorem pr1103 : Nat.Prime 1103 := by norm_num

private theorem pr518411 : Nat.Prime 518411 := by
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

private theorem pr2937316727 : Nat.Prime 2937316727 := by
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

private theorem pr761145015334071629 : Nat.Prime 761145015334071629 := by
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

private theorem pr107 : Nat.Prime 107 := by norm_num

private theorem pr293 : Nat.Prime 293 := by norm_num

private theorem pr188107 : Nat.Prime 188107 := by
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

private theorem pr127 : Nat.Prime 127 := by norm_num

private theorem pr6269 : Nat.Prime 6269 := by norm_num

private theorem pr50153 : Nat.Prime 50153 := by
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

private theorem pr179 : Nat.Prime 179 := by norm_num

private theorem pr5227 : Nat.Prime 5227 := by norm_num

private theorem pr5613799 : Nat.Prime 5613799 := by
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

private theorem pr643620696810643 : Nat.Prime 643620696810643 := by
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

private theorem pr8717008205877092841673 : Nat.Prime 8717008205877092841673 := by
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

private theorem pr116928085873074369829035993834596371340386703423373313 : Nat.Prime 116928085873074369829035993834596371340386703423373313 := by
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

private theorem pr43 : Nat.Prime 43 := by norm_num

private theorem pr11 : Nat.Prime 11 := by norm_num

private theorem pr17 : Nat.Prime 17 := by norm_num

private theorem pr23 : Nat.Prime 23 := by norm_num

private theorem pr2389 : Nat.Prime 2389 := by norm_num

private theorem pr4945231 : Nat.Prime 4945231 := by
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

private theorem pr284489248969 : Nat.Prime 284489248969 := by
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

private theorem pr37552580863909 : Nat.Prime 37552580863909 := by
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

private theorem pr77508526903108177 : Nat.Prime 77508526903108177 := by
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

private theorem pr38754263451554089 : Nat.Prime 38754263451554089 := by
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

private theorem root_dvd {q e : ℕ} (one : 1 < q) (small : 2^e < 2^177)
    (rem : HalfForest.powResidue 2 q 177 (2^e) + 1 = q) : q ∣ 2^(2^e)+1 := by
  rw [HalfForest.powResidue_eq _ _ _ _ small] at rem
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod]
  rw [Nat.mod_eq_of_lt one,rem,Nat.mod_self]

private theorem seed14 : 116928085873074369829035993834596371340386703423373313 ∣ 2^(2^14)+1 :=
  root_dvd (q:=116928085873074369829035993834596371340386703423373313) (e:=14) (by decide) (by decide) (by decide +kernel)

private theorem root_mem {n e v q : ℕ} (hn : RegisteredNumber n) (odd : Odd v)
    (form : padicValNat 2 n = 2^e*v) (pr : q.Prime) (ne : q≠3)
    (factor : q ∣ 2^(2^e)+1) : q∈residualSupport n := by
  have hit := factor.trans (seed_div odd form)
  exact (seed_root_position hn (q:=q) (mem_erase.mpr ⟨ne,
    Nat.mem_primeFactors.mpr ⟨pr,hit,by positivity⟩⟩)).1

private theorem mem0 {n v : ℕ} (hn : RegisteredNumber n) (odd : Odd v)
    (form : padicValNat 2 n=2^14*v) : 116928085873074369829035993834596371340386703423373313∈residualSupport n :=
  root_mem (n:=n) (e:=14) (v:=v) (q:=116928085873074369829035993834596371340386703423373313) hn odd form pr116928085873074369829035993834596371340386703423373313 (by decide +kernel) seed14

private theorem mem1 {n v : ℕ} (hn : RegisteredNumber n) (odd : Odd v) (form : padicValNat 2 n=2^14*v) : 77508526903108177∈residualSupport n := by
  obtain ⟨pr,abs,bal⟩ := registered_support_balance hn.1 hn.2.1 hn.2.2.1
  have edge := (residual_edges pr (fun h => abs 3 h (by decide)) bal).1
  have divides : 77508526903108177∣116928085873074369829035993834596371340386703423373313+1 := ⟨1508583513904783361952115309767216482,by decide +kernel⟩
  exact edge 77508526903108177 pr77508526903108177 (by decide) (by decide) 116928085873074369829035993834596371340386703423373313 (mem0 hn odd form) divides

private theorem mem2 {n v : ℕ} (hn : RegisteredNumber n) (odd : Odd v) (form : padicValNat 2 n=2^14*v) : 38754263451554089∈residualSupport n := by
  obtain ⟨pr,abs,bal⟩ := registered_support_balance hn.1 hn.2.1 hn.2.2.1
  have edge := (residual_edges pr (fun h => abs 3 h (by decide)) bal).1
  have divides : 38754263451554089∣77508526903108177+1 := ⟨2,by decide +kernel⟩
  exact edge 38754263451554089 pr38754263451554089 (by decide) (by decide) 77508526903108177 (mem1 hn odd form) divides

private theorem mem3 {n v : ℕ} (hn : RegisteredNumber n) (odd : Odd v) (form : padicValNat 2 n=2^14*v) : 5∈residualSupport n := by
  obtain ⟨pr,abs,bal⟩ := registered_support_balance hn.1 hn.2.1 hn.2.2.1
  have edge := (residual_edges pr (fun h => abs 3 h (by decide)) bal).1
  have divides : 5∣38754263451554089+1 := ⟨7750852690310818,by decide +kernel⟩
  exact edge 5 pr5 (by decide) (by decide) 38754263451554089 (mem2 hn odd form) divides

/-- Height 14 forces the forbidden residual prime 5 for every odd multiplier. -/
theorem excluded_heights {n e v : ℕ} (hn : RegisteredNumber n) (odd : Odd v)
    (form : padicValNat 2 n=2^e*v) : e ∉ ({14}:Finset ℕ) := by
  intro m
  have he : e = 14 := mem_singleton.mp m
  obtain ⟨_,abs,_⟩ := registered_support_balance hn.1 hn.2.1 hn.2.2.1
  exact abs 5 (mem3 hn odd (he ▸ form)) (by decide)

end FermatHeight14
end Erdos1052SeedBudget
