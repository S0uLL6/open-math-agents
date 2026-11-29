import SeedBudget.HalfCertificate
import Mathlib.NumberTheory.LucasPrimality

namespace Erdos1052SeedBudget
namespace SmallFactor
open Finset

private theorem residue {a p k : ℕ} (h : k<2^64) (large : 1<p) :
    (a:ZMod p)^k=1 ↔ HalfForest.powResidue a p 64 k=1 := by
  rw [HalfForest.powResidue_eq _ _ _ _ h, ←Nat.cast_pow]
  simpa [Nat.mod_eq_of_lt large] using ZMod.natCast_eq_natCast_iff' (a^k) 1 p

private theorem pr2 : Nat.Prime 2 := by norm_num

private theorem pr23 : Nat.Prime 23 := by norm_num

private theorem pr89 : Nat.Prime 89 := by norm_num

private theorem pr683 : Nat.Prime 683 := by norm_num

private theorem pr2796203 : Nat.Prime 2796203 := by
  apply lucas_primality 2796203 (5:ZMod 2796203)
  · exact (residue (a:=5) (by decide) (by decide)).mpr (by decide +kernel)
  · intro q hq d
    rw [show 2796203-1=( 2*23*89*683 : ℕ) by decide] at d
    simp only [or_assoc, Nat.Prime.dvd_mul hq, Nat.prime_dvd_prime_iff_eq hq pr2,Nat.prime_dvd_prime_iff_eq hq pr23,Nat.prime_dvd_prime_iff_eq hq pr89,Nat.prime_dvd_prime_iff_eq hq pr683] at d
    rcases d with rfl|rfl|rfl|rfl
    · exact fun e => (show HalfForest.powResidue 5 2796203 64 ((2796203-1)/2)≠1 by decide +kernel) ((residue (a:=5) (by decide) (by decide)).mp e)
    · exact fun e => (show HalfForest.powResidue 5 2796203 64 ((2796203-1)/23)≠1 by decide +kernel) ((residue (a:=5) (by decide) (by decide)).mp e)
    · exact fun e => (show HalfForest.powResidue 5 2796203 64 ((2796203-1)/89)≠1 by decide +kernel) ((residue (a:=5) (by decide) (by decide)).mp e)
    · exact fun e => (show HalfForest.powResidue 5 2796203 64 ((2796203-1)/683)≠1 by decide +kernel) ((residue (a:=5) (by decide) (by decide)).mp e)

private theorem pr43 : Nat.Prime 43 := by norm_num

private theorem pr11 : Nat.Prime 11 := by norm_num

private theorem pr3 : Nat.Prime 3 := by norm_num

private theorem pr7 : Nat.Prime 7 := by norm_num

private theorem pr31 : Nat.Prime 31 := by norm_num

private theorem pr151 : Nat.Prime 151 := by norm_num

private theorem pr331 : Nat.Prime 331 := by norm_num

private theorem pr715827883 : Nat.Prime 715827883 := by
  apply lucas_primality 715827883 (5:ZMod 715827883)
  · exact (residue (a:=5) (by decide) (by decide)).mpr (by decide +kernel)
  · intro q hq d
    rw [show 715827883-1=( 2*3*7*11*31*151*331 : ℕ) by decide] at d
    simp only [or_assoc, Nat.Prime.dvd_mul hq, Nat.prime_dvd_prime_iff_eq hq pr2,Nat.prime_dvd_prime_iff_eq hq pr3,Nat.prime_dvd_prime_iff_eq hq pr7,Nat.prime_dvd_prime_iff_eq hq pr11,Nat.prime_dvd_prime_iff_eq hq pr31,Nat.prime_dvd_prime_iff_eq hq pr151,Nat.prime_dvd_prime_iff_eq hq pr331] at d
    rcases d with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact fun e => (show HalfForest.powResidue 5 715827883 64 ((715827883-1)/2)≠1 by decide +kernel) ((residue (a:=5) (by decide) (by decide)).mp e)
    · exact fun e => (show HalfForest.powResidue 5 715827883 64 ((715827883-1)/3)≠1 by decide +kernel) ((residue (a:=5) (by decide) (by decide)).mp e)
    · exact fun e => (show HalfForest.powResidue 5 715827883 64 ((715827883-1)/7)≠1 by decide +kernel) ((residue (a:=5) (by decide) (by decide)).mp e)
    · exact fun e => (show HalfForest.powResidue 5 715827883 64 ((715827883-1)/11)≠1 by decide +kernel) ((residue (a:=5) (by decide) (by decide)).mp e)
    · exact fun e => (show HalfForest.powResidue 5 715827883 64 ((715827883-1)/31)≠1 by decide +kernel) ((residue (a:=5) (by decide) (by decide)).mp e)
    · exact fun e => (show HalfForest.powResidue 5 715827883 64 ((715827883-1)/151)≠1 by decide +kernel) ((residue (a:=5) (by decide) (by decide)).mp e)
    · exact fun e => (show HalfForest.powResidue 5 715827883 64 ((715827883-1)/331)≠1 by decide +kernel) ((residue (a:=5) (by decide) (by decide)).mp e)

private theorem pr59 : Nat.Prime 59 := by norm_num

private theorem pr5 : Nat.Prime 5 := by norm_num

private theorem pr127 : Nat.Prime 127 := by norm_num

private theorem pr337 : Nat.Prime 337 := by norm_num

private theorem pr5419 : Nat.Prime 5419 := by norm_num

private theorem pr2932031007403 : Nat.Prime 2932031007403 := by
  apply lucas_primality 2932031007403 (3:ZMod 2932031007403)
  · exact (residue (a:=3) (by decide) (by decide)).mpr (by decide +kernel)
  · intro q hq d
    rw [show 2932031007403-1=( 2*3*7*7*43*127*337*5419 : ℕ) by decide] at d
    simp only [or_assoc, Nat.Prime.dvd_mul hq, Nat.prime_dvd_prime_iff_eq hq pr2,Nat.prime_dvd_prime_iff_eq hq pr3,Nat.prime_dvd_prime_iff_eq hq pr7,Nat.prime_dvd_prime_iff_eq hq pr43,Nat.prime_dvd_prime_iff_eq hq pr127,Nat.prime_dvd_prime_iff_eq hq pr337,Nat.prime_dvd_prime_iff_eq hq pr5419] at d
    rcases d with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact fun e => (show HalfForest.powResidue 3 2932031007403 64 ((2932031007403-1)/2)≠1 by decide +kernel) ((residue (a:=3) (by decide) (by decide)).mp e)
    · exact fun e => (show HalfForest.powResidue 3 2932031007403 64 ((2932031007403-1)/3)≠1 by decide +kernel) ((residue (a:=3) (by decide) (by decide)).mp e)
    · exact fun e => (show HalfForest.powResidue 3 2932031007403 64 ((2932031007403-1)/7)≠1 by decide +kernel) ((residue (a:=3) (by decide) (by decide)).mp e)
    · exact fun e => (show HalfForest.powResidue 3 2932031007403 64 ((2932031007403-1)/7)≠1 by decide +kernel) ((residue (a:=3) (by decide) (by decide)).mp e)
    · exact fun e => (show HalfForest.powResidue 3 2932031007403 64 ((2932031007403-1)/43)≠1 by decide +kernel) ((residue (a:=3) (by decide) (by decide)).mp e)
    · exact fun e => (show HalfForest.powResidue 3 2932031007403 64 ((2932031007403-1)/127)≠1 by decide +kernel) ((residue (a:=3) (by decide) (by decide)).mp e)
    · exact fun e => (show HalfForest.powResidue 3 2932031007403 64 ((2932031007403-1)/337)≠1 by decide +kernel) ((residue (a:=3) (by decide) (by decide)).mp e)
    · exact fun e => (show HalfForest.powResidue 3 2932031007403 64 ((2932031007403-1)/5419)≠1 by decide +kernel) ((residue (a:=3) (by decide) (by decide)).mp e)

private theorem pr83 : Nat.Prime 83 := by norm_num

private theorem pr47 : Nat.Prime 47 := by norm_num

private theorem pr2887 : Nat.Prime 2887 := by norm_num

private theorem pr509 : Nat.Prime 509 := by norm_num

private theorem pr15271 : Nat.Prime 15271 := by
  apply lucas_primality 15271 (11:ZMod 15271)
  · exact (residue (a:=11) (by decide) (by decide)).mpr (by decide +kernel)
  · intro q hq d
    rw [show 15271-1=( 2*3*5*509 : ℕ) by decide] at d
    simp only [or_assoc, Nat.Prime.dvd_mul hq, Nat.prime_dvd_prime_iff_eq hq pr2,Nat.prime_dvd_prime_iff_eq hq pr3,Nat.prime_dvd_prime_iff_eq hq pr5,Nat.prime_dvd_prime_iff_eq hq pr509] at d
    rcases d with rfl|rfl|rfl|rfl
    · exact fun e => (show HalfForest.powResidue 11 15271 64 ((15271-1)/2)≠1 by decide +kernel) ((residue (a:=11) (by decide) (by decide)).mp e)
    · exact fun e => (show HalfForest.powResidue 11 15271 64 ((15271-1)/3)≠1 by decide +kernel) ((residue (a:=11) (by decide) (by decide)).mp e)
    · exact fun e => (show HalfForest.powResidue 11 15271 64 ((15271-1)/5)≠1 by decide +kernel) ((residue (a:=11) (by decide) (by decide)).mp e)
    · exact fun e => (show HalfForest.powResidue 11 15271 64 ((15271-1)/509)≠1 by decide +kernel) ((residue (a:=11) (by decide) (by decide)).mp e)

private theorem pr165768537521 : Nat.Prime 165768537521 := by
  apply lucas_primality 165768537521 (3:ZMod 165768537521)
  · exact (residue (a:=3) (by decide) (by decide)).mpr (by decide +kernel)
  · intro q hq d
    rw [show 165768537521-1=( 2*2*2*2*5*47*2887*15271 : ℕ) by decide] at d
    simp only [or_assoc, Nat.Prime.dvd_mul hq, Nat.prime_dvd_prime_iff_eq hq pr2,Nat.prime_dvd_prime_iff_eq hq pr5,Nat.prime_dvd_prime_iff_eq hq pr47,Nat.prime_dvd_prime_iff_eq hq pr2887,Nat.prime_dvd_prime_iff_eq hq pr15271] at d
    rcases d with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact fun e => (show HalfForest.powResidue 3 165768537521 64 ((165768537521-1)/2)≠1 by decide +kernel) ((residue (a:=3) (by decide) (by decide)).mp e)
    · exact fun e => (show HalfForest.powResidue 3 165768537521 64 ((165768537521-1)/2)≠1 by decide +kernel) ((residue (a:=3) (by decide) (by decide)).mp e)
    · exact fun e => (show HalfForest.powResidue 3 165768537521 64 ((165768537521-1)/2)≠1 by decide +kernel) ((residue (a:=3) (by decide) (by decide)).mp e)
    · exact fun e => (show HalfForest.powResidue 3 165768537521 64 ((165768537521-1)/2)≠1 by decide +kernel) ((residue (a:=3) (by decide) (by decide)).mp e)
    · exact fun e => (show HalfForest.powResidue 3 165768537521 64 ((165768537521-1)/5)≠1 by decide +kernel) ((residue (a:=3) (by decide) (by decide)).mp e)
    · exact fun e => (show HalfForest.powResidue 3 165768537521 64 ((165768537521-1)/47)≠1 by decide +kernel) ((residue (a:=3) (by decide) (by decide)).mp e)
    · exact fun e => (show HalfForest.powResidue 3 165768537521 64 ((165768537521-1)/2887)≠1 by decide +kernel) ((residue (a:=3) (by decide) (by decide)).mp e)
    · exact fun e => (show HalfForest.powResidue 3 165768537521 64 ((165768537521-1)/15271)≠1 by decide +kernel) ((residue (a:=3) (by decide) (by decide)).mp e)

private theorem pr41 : Nat.Prime 41 := by norm_num

private theorem pr53 : Nat.Prime 53 := by norm_num

private theorem pr13 : Nat.Prime 13 := by norm_num

private theorem pr131 : Nat.Prime 131 := by norm_num

private theorem pr1097 : Nat.Prime 1097 := by norm_num

private theorem pr67254877 : Nat.Prime 67254877 := by
  apply lucas_primality 67254877 (2:ZMod 67254877)
  · exact (residue (a:=2) (by decide) (by decide)).mpr (by decide +kernel)
  · intro q hq d
    rw [show 67254877-1=( 2*2*3*3*13*131*1097 : ℕ) by decide] at d
    simp only [or_assoc, Nat.Prime.dvd_mul hq, Nat.prime_dvd_prime_iff_eq hq pr2,Nat.prime_dvd_prime_iff_eq hq pr3,Nat.prime_dvd_prime_iff_eq hq pr13,Nat.prime_dvd_prime_iff_eq hq pr131,Nat.prime_dvd_prime_iff_eq hq pr1097] at d
    rcases d with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact fun e => (show HalfForest.powResidue 2 67254877 64 ((67254877-1)/2)≠1 by decide +kernel) ((residue (a:=2) (by decide) (by decide)).mp e)
    · exact fun e => (show HalfForest.powResidue 2 67254877 64 ((67254877-1)/2)≠1 by decide +kernel) ((residue (a:=2) (by decide) (by decide)).mp e)
    · exact fun e => (show HalfForest.powResidue 2 67254877 64 ((67254877-1)/3)≠1 by decide +kernel) ((residue (a:=2) (by decide) (by decide)).mp e)
    · exact fun e => (show HalfForest.powResidue 2 67254877 64 ((67254877-1)/3)≠1 by decide +kernel) ((residue (a:=2) (by decide) (by decide)).mp e)
    · exact fun e => (show HalfForest.powResidue 2 67254877 64 ((67254877-1)/13)≠1 by decide +kernel) ((residue (a:=2) (by decide) (by decide)).mp e)
    · exact fun e => (show HalfForest.powResidue 2 67254877 64 ((67254877-1)/131)≠1 by decide +kernel) ((residue (a:=2) (by decide) (by decide)).mp e)
    · exact fun e => (show HalfForest.powResidue 2 67254877 64 ((67254877-1)/1097)≠1 by decide +kernel) ((residue (a:=2) (by decide) (by decide)).mp e)

private theorem pr28059810762433 : Nat.Prime 28059810762433 := by
  apply lucas_primality 28059810762433 (5:ZMod 28059810762433)
  · exact (residue (a:=5) (by decide) (by decide)).mpr (by decide +kernel)
  · intro q hq d
    rw [show 28059810762433-1=( 2*2*2*2*2*2*3*41*53*67254877 : ℕ) by decide] at d
    simp only [or_assoc, Nat.Prime.dvd_mul hq, Nat.prime_dvd_prime_iff_eq hq pr2,Nat.prime_dvd_prime_iff_eq hq pr3,Nat.prime_dvd_prime_iff_eq hq pr41,Nat.prime_dvd_prime_iff_eq hq pr53,Nat.prime_dvd_prime_iff_eq hq pr67254877] at d
    rcases d with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact fun e => (show HalfForest.powResidue 5 28059810762433 64 ((28059810762433-1)/2)≠1 by decide +kernel) ((residue (a:=5) (by decide) (by decide)).mp e)
    · exact fun e => (show HalfForest.powResidue 5 28059810762433 64 ((28059810762433-1)/2)≠1 by decide +kernel) ((residue (a:=5) (by decide) (by decide)).mp e)
    · exact fun e => (show HalfForest.powResidue 5 28059810762433 64 ((28059810762433-1)/2)≠1 by decide +kernel) ((residue (a:=5) (by decide) (by decide)).mp e)
    · exact fun e => (show HalfForest.powResidue 5 28059810762433 64 ((28059810762433-1)/2)≠1 by decide +kernel) ((residue (a:=5) (by decide) (by decide)).mp e)
    · exact fun e => (show HalfForest.powResidue 5 28059810762433 64 ((28059810762433-1)/2)≠1 by decide +kernel) ((residue (a:=5) (by decide) (by decide)).mp e)
    · exact fun e => (show HalfForest.powResidue 5 28059810762433 64 ((28059810762433-1)/2)≠1 by decide +kernel) ((residue (a:=5) (by decide) (by decide)).mp e)
    · exact fun e => (show HalfForest.powResidue 5 28059810762433 64 ((28059810762433-1)/3)≠1 by decide +kernel) ((residue (a:=5) (by decide) (by decide)).mp e)
    · exact fun e => (show HalfForest.powResidue 5 28059810762433 64 ((28059810762433-1)/41)≠1 by decide +kernel) ((residue (a:=5) (by decide) (by decide)).mp e)
    · exact fun e => (show HalfForest.powResidue 5 28059810762433 64 ((28059810762433-1)/53)≠1 by decide +kernel) ((residue (a:=5) (by decide) (by decide)).mp e)
    · exact fun e => (show HalfForest.powResidue 5 28059810762433 64 ((28059810762433-1)/67254877)≠1 by decide +kernel) ((residue (a:=5) (by decide) (by decide)).mp e)

private theorem pr61 : Nat.Prime 61 := by norm_num

private theorem pr1321 : Nat.Prime 1321 := by norm_num

private theorem pr768614336404564651 : Nat.Prime 768614336404564651 := by
  apply lucas_primality 768614336404564651 (3:ZMod 768614336404564651)
  · exact (residue (a:=3) (by decide) (by decide)).mpr (by decide +kernel)
  · intro q hq d
    rw [show 768614336404564651-1=( 2*3*5*5*7*11*13*31*41*61*151*331*1321 : ℕ) by decide] at d
    simp only [or_assoc, Nat.Prime.dvd_mul hq, Nat.prime_dvd_prime_iff_eq hq pr2,Nat.prime_dvd_prime_iff_eq hq pr3,Nat.prime_dvd_prime_iff_eq hq pr5,Nat.prime_dvd_prime_iff_eq hq pr7,Nat.prime_dvd_prime_iff_eq hq pr11,Nat.prime_dvd_prime_iff_eq hq pr13,Nat.prime_dvd_prime_iff_eq hq pr31,Nat.prime_dvd_prime_iff_eq hq pr41,Nat.prime_dvd_prime_iff_eq hq pr61,Nat.prime_dvd_prime_iff_eq hq pr151,Nat.prime_dvd_prime_iff_eq hq pr331,Nat.prime_dvd_prime_iff_eq hq pr1321] at d
    rcases d with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact fun e => (show HalfForest.powResidue 3 768614336404564651 64 ((768614336404564651-1)/2)≠1 by decide +kernel) ((residue (a:=3) (by decide) (by decide)).mp e)
    · exact fun e => (show HalfForest.powResidue 3 768614336404564651 64 ((768614336404564651-1)/3)≠1 by decide +kernel) ((residue (a:=3) (by decide) (by decide)).mp e)
    · exact fun e => (show HalfForest.powResidue 3 768614336404564651 64 ((768614336404564651-1)/5)≠1 by decide +kernel) ((residue (a:=3) (by decide) (by decide)).mp e)
    · exact fun e => (show HalfForest.powResidue 3 768614336404564651 64 ((768614336404564651-1)/5)≠1 by decide +kernel) ((residue (a:=3) (by decide) (by decide)).mp e)
    · exact fun e => (show HalfForest.powResidue 3 768614336404564651 64 ((768614336404564651-1)/7)≠1 by decide +kernel) ((residue (a:=3) (by decide) (by decide)).mp e)
    · exact fun e => (show HalfForest.powResidue 3 768614336404564651 64 ((768614336404564651-1)/11)≠1 by decide +kernel) ((residue (a:=3) (by decide) (by decide)).mp e)
    · exact fun e => (show HalfForest.powResidue 3 768614336404564651 64 ((768614336404564651-1)/13)≠1 by decide +kernel) ((residue (a:=3) (by decide) (by decide)).mp e)
    · exact fun e => (show HalfForest.powResidue 3 768614336404564651 64 ((768614336404564651-1)/31)≠1 by decide +kernel) ((residue (a:=3) (by decide) (by decide)).mp e)
    · exact fun e => (show HalfForest.powResidue 3 768614336404564651 64 ((768614336404564651-1)/41)≠1 by decide +kernel) ((residue (a:=3) (by decide) (by decide)).mp e)
    · exact fun e => (show HalfForest.powResidue 3 768614336404564651 64 ((768614336404564651-1)/61)≠1 by decide +kernel) ((residue (a:=3) (by decide) (by decide)).mp e)
    · exact fun e => (show HalfForest.powResidue 3 768614336404564651 64 ((768614336404564651-1)/151)≠1 by decide +kernel) ((residue (a:=3) (by decide) (by decide)).mp e)
    · exact fun e => (show HalfForest.powResidue 3 768614336404564651 64 ((768614336404564651-1)/331)≠1 by decide +kernel) ((residue (a:=3) (by decide) (by decide)).mp e)
    · exact fun e => (show HalfForest.powResidue 3 768614336404564651 64 ((768614336404564651-1)/1321)≠1 by decide +kernel) ((residue (a:=3) (by decide) (by decide)).mp e)

private theorem pr2833 : Nat.Prime 2833 := by norm_num

private theorem no_small_path {n d v : ℕ} (hn : RegisteredNumber n) (odd : Odd v)
    (form : padicValNat 2 n=d*v) (hd : d∈({23,31,43,47,53,61}:Finset ℕ)) : False := by
  obtain ⟨pr,abs,bal⟩ := registered_support_balance hn.1 hn.2.1 hn.2.2.1
  have div := seed_div odd form
  have root (p : ℕ) (hp : p.Prime) (ne : p≠3) (dv : p∣2^d+1) : p∈residualSupport n :=
    (seed_root_position hn (q:=p) (mem_erase.mpr ⟨ne,Nat.mem_primeFactors.mpr ⟨hp,dv.trans div,by positivity⟩⟩)).1
  have edge := (residual_edges pr (fun h => abs 3 h (by decide)) bal).1
  simp only [mem_insert,mem_singleton] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl
  · have m0 := root 2796203 pr2796203 (by decide) (by decide +kernel)
    have m1 := edge 43 pr43 (by decide) (by decide) 2796203 m0 (by decide)
    have m2 := edge 11 pr11 (by decide) (by decide) 43 m1 (by decide)
    exact abs 11 m2 (by decide)
  · have m0 := root 715827883 pr715827883 (by decide) (by decide +kernel)
    have m1 := edge 59 pr59 (by decide) (by decide) 715827883 m0 (by decide)
    have m2 := edge 5 pr5 (by decide) (by decide) 59 m1 (by decide)
    exact abs 5 m2 (by decide)
  · have m0 := root 2932031007403 pr2932031007403 (by decide) (by decide +kernel)
    have m1 := edge 83 pr83 (by decide) (by decide) 2932031007403 m0 (by decide)
    have m2 := edge 7 pr7 (by decide) (by decide) 83 m1 (by decide)
    exact abs 7 m2 (by decide)
  · have m0 := root 165768537521 pr165768537521 (by decide) (by decide +kernel)
    have m1 := edge 7 pr7 (by decide) (by decide) 165768537521 m0 (by decide)
    exact abs 7 m1 (by decide)
  · have m0 := root 28059810762433 pr28059810762433 (by decide) (by decide +kernel)
    have m1 := edge 11 pr11 (by decide) (by decide) 28059810762433 m0 (by decide)
    exact abs 11 m1 (by decide)
  · have m0 := root 768614336404564651 pr768614336404564651 (by decide) (by decide +kernel)
    have m1 := edge 2833 pr2833 (by decide) (by decide) 768614336404564651 m0 (by decide)
    have m2 := edge 13 pr13 (by decide) (by decide) 2833 m1 (by decide)
    exact abs 13 m2 (by decide)

/-- Three is the only possible prime below 64 dividing an odd registered exponent. -/
theorem only_three {n p v : ℕ} (hn : RegisteredNumber n) (pp : p.Prime) (op : Odd p)
    (ov : Odd v) (form : padicValNat 2 n=p*v) (small : p<64) : p=3 := by
  have rem : padicValNat 2 n % (2*p)=p := by
    obtain ⟨t,ht⟩ := ov
    rw [form,ht,show p*(2*t+1)=p+t*(2*p) by ring,Nat.add_mul_mod_self_right]
    exact Nat.mod_eq_of_lt (by have := pp.pos; omega)
  have cases_ : ∀ i : Fin 64, i.val.Prime → i.val=2 ∨ i.val=3 ∨ i.val∈({23,31,43,47,53,61}:Finset ℕ) ∨
      i.val∈({29,37,59}:Finset ℕ) ∨ i.val∈({5,7,11,13,17,19,41}:Finset ℕ) := by decide +kernel
  rcases cases_ ⟨p,small⟩ pp with h|h|h|h|h
  · change p=2 at h
    exact False.elim (by subst p; exact (by decide : ¬Odd 2) op)
  · exact h
  · exact False.elim (no_small_path hn ov form h)
  · have incl : ({29,37,59}:Finset ℕ)⊆({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157}:Finset ℕ) := by decide +kernel
    exact False.elim (hn.2.2.2.1 p (incl h) rem)
  · have incl : ({5,7,11,13,17,19,41}:Finset ℕ)⊆({5, 7, 9, 11, 13, 17, 19, 41, 44, 73, 89, 107, 113, 129, 137, 159, 173, 181, 193, 211,
        213, 227, 233, 236, 237, 239, 244, 251, 263, 268, 271, 283, 284, 293, 309, 311, 316, 327,
        331, 332, 337, 367, 373, 381, 397}:Finset ℕ) := by decide +kernel
    exact False.elim (hn.2.2.2.2.2 p (incl h) rem)

end SmallFactor

/-- Every odd composite registered exponent has a unique prime parameter exceeding 61. -/
theorem odd_exponent_three_forms {n : ℕ} (hn : RegisteredNumber n) (odd : Odd (padicValNat 2 n)) :
    (padicValNat 2 n).Prime ∨ ∃ p : ℕ, p.Prime ∧ 64≤p ∧
      (padicValNat 2 n=p*p ∨ padicValNat 2 n=3*p) := by
  rcases registered_odd_prime_or_semiprime hn odd with prime|⟨p,q,pp,qp,eq⟩
  · exact Or.inl prime
  right
  obtain ⟨op,oq⟩ := Nat.odd_mul.mp (eq ▸ odd)
  have swap : padicValNat 2 n=q*p := by rw [eq,mul_comm]
  have no9 : padicValNat 2 n≠9 := by
    intro nine
    have bad := hn.2.2.2.2.2 9 (by decide)
    rw [nine] at bad
    exact bad (by decide)
  have sp := SmallFactor.only_three hn pp op oq eq
  have sq := SmallFactor.only_three hn qp oq op swap
  by_cases same : p=q
  · subst q
    exact ⟨p,pp,by by_contra! low; have h := sp low; rw [h] at eq; omega,Or.inl eq⟩
  have small := odd_distinct_semiprime_has_small_factor hn pp qp same odd eq
  rcases lt_or_ge p 64 with low|high
  · have h := sp low
    exact ⟨q,qp,by by_contra! lowq; rw [h,sq lowq] at eq; omega,Or.inr (h ▸ eq)⟩
  · have h := sq (by omega)
    exact ⟨p,pp,high,Or.inr (h ▸ swap)⟩

end Erdos1052SeedBudget
