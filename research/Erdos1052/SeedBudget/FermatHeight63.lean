import SeedBudget.HalfCertificate
import Mathlib.NumberTheory.LucasPrimality

namespace Erdos1052SeedBudget
namespace FermatHeight63
open Finset
set_option maxRecDepth 16384

private theorem residue {a p k : ℕ} (h : k<2^71) (large : 1<p) :
    (a:ZMod p)^k=1 ↔ HalfForest.powResidue a p 71 k=1 := by
  rw [HalfForest.powResidue_eq _ _ _ _ h, ←Nat.cast_pow]
  simpa [Nat.mod_eq_of_lt large] using ZMod.natCast_eq_natCast_iff' (a^k) 1 p

private theorem pr2 : Nat.Prime 2 := by norm_num

private theorem pr3 : Nat.Prime 3 := by norm_num

private theorem pr1328165573307087716353 : Nat.Prime 1328165573307087716353 := by
  apply lucas_primality 1328165573307087716353 (7:ZMod 1328165573307087716353)
  · exact (residue (a:=7) (by decide) (by decide)).mpr (by decide +kernel)
  · intro q hq d
    rw [show 1328165573307087716353-1=(((2^67)*((3^2))) : ℕ) by decide] at d
    simp only [Nat.Prime.dvd_mul hq] at d
    rcases d with d|d
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr2).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 7 1328165573307087716353 71 ((1328165573307087716353-1)/2)≠1 by decide +kernel) ((residue (a:=7) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr3).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 7 1328165573307087716353 71 ((1328165573307087716353-1)/3)≠1 by decide +kernel) ((residue (a:=7) (by decide) (by decide)).mp h)

private theorem pr7 : Nat.Prime 7 := by norm_num

private theorem pr127 : Nat.Prime 127 := by norm_num

private theorem pr337 : Nat.Prime 337 := by norm_num

private theorem pr23 : Nat.Prime 23 := by norm_num

private theorem pr92737 : Nat.Prime 92737 := by
  apply lucas_primality 92737 (5:ZMod 92737)
  · exact (residue (a:=5) (by decide) (by decide)).mpr (by decide +kernel)
  · intro q hq d
    rw [show 92737-1=(((2^6)*((3^2)*((7^1)*((23^1))))) : ℕ) by decide] at d
    simp only [Nat.Prime.dvd_mul hq] at d
    rcases d with d|d|d|d
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr2).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 5 92737 71 ((92737-1)/2)≠1 by decide +kernel) ((residue (a:=5) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr3).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 5 92737 71 ((92737-1)/3)≠1 by decide +kernel) ((residue (a:=5) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr7).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 5 92737 71 ((92737-1)/7)≠1 by decide +kernel) ((residue (a:=5) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr23).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 5 92737 71 ((92737-1)/23)≠1 by decide +kernel) ((residue (a:=5) (by decide) (by decide)).mp h)

private theorem pr1289 : Nat.Prime 1289 := by norm_num

private theorem pr649657 : Nat.Prime 649657 := by
  apply lucas_primality 649657 (5:ZMod 649657)
  · exact (residue (a:=5) (by decide) (by decide)).mpr (by decide +kernel)
  · intro q hq d
    rw [show 649657-1=(((2^3)*((3^2)*((7^1)*((1289^1))))) : ℕ) by decide] at d
    simp only [Nat.Prime.dvd_mul hq] at d
    rcases d with d|d|d|d
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr2).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 5 649657 71 ((649657-1)/2)≠1 by decide +kernel) ((residue (a:=5) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr3).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 5 649657 71 ((649657-1)/3)≠1 by decide +kernel) ((residue (a:=5) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr7).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 5 649657 71 ((649657-1)/7)≠1 by decide +kernel) ((residue (a:=5) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr1289).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 5 649657 71 ((649657-1)/1289)≠1 by decide +kernel) ((residue (a:=5) (by decide) (by decide)).mp h)

private theorem pr9097024474706080249 : Nat.Prime 9097024474706080249 := by
  apply lucas_primality 9097024474706080249 (22:ZMod 9097024474706080249)
  · exact (residue (a:=22) (by decide) (by decide)).mpr (by decide +kernel)
  · intro q hq d
    rw [show 9097024474706080249-1=(((2^3)*((3^2)*((7^2)*((127^1)*((337^1)*((92737^1)*((649657^1)))))))) : ℕ) by decide] at d
    simp only [Nat.Prime.dvd_mul hq] at d
    rcases d with d|d|d|d|d|d|d
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr2).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 22 9097024474706080249 71 ((9097024474706080249-1)/2)≠1 by decide +kernel) ((residue (a:=22) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr3).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 22 9097024474706080249 71 ((9097024474706080249-1)/3)≠1 by decide +kernel) ((residue (a:=22) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr7).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 22 9097024474706080249 71 ((9097024474706080249-1)/7)≠1 by decide +kernel) ((residue (a:=22) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr127).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 22 9097024474706080249 71 ((9097024474706080249-1)/127)≠1 by decide +kernel) ((residue (a:=22) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr337).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 22 9097024474706080249 71 ((9097024474706080249-1)/337)≠1 by decide +kernel) ((residue (a:=22) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr92737).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 22 9097024474706080249 71 ((9097024474706080249-1)/92737)≠1 by decide +kernel) ((residue (a:=22) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr649657).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 22 9097024474706080249 71 ((9097024474706080249-1)/649657)≠1 by decide +kernel) ((residue (a:=22) (by decide) (by decide)).mp h)

private theorem pr5 : Nat.Prime 5 := by norm_num

private theorem root_dvd {q e : ℕ} (one : 1 < q) (small : 2^e < 2^71)
    (rem : HalfForest.powResidue 2 q 71 (2^e) + 1 = q) : q ∣ 2^(2^e)+1 := by
  rw [HalfForest.powResidue_eq _ _ _ _ small] at rem
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod]
  rw [Nat.mod_eq_of_lt one,rem,Nat.mod_self]

/-- Height 63 forces a forbidden residual prime for every odd multiplier. -/
theorem excluded_heights {n e v : ℕ} (hn : RegisteredNumber n) (odd : Odd v)
    (form : padicValNat 2 n=2^e*v) : e ∉ ({63}:Finset ℕ) := by
  intro hit
  obtain ⟨pr,abs,bal⟩ := registered_support_balance hn.1 hn.2.1 hn.2.2.1
  have div := seed_div odd form
  have root (q : ℕ) (hp : q.Prime) (ne : q≠3) (dv : q∣2^(2^e)+1) : q∈residualSupport n :=
    (seed_root_position hn (q:=q) (mem_erase.mpr ⟨ne,Nat.mem_primeFactors.mpr ⟨hp,dv.trans div,by positivity⟩⟩)).1
  have edge := (residual_edges pr (fun h => abs 3 h (by decide)) bal).1
  simp only [mem_insert,mem_singleton] at hit
  rcases hit with rfl
  · have m0 := root 1328165573307087716353 pr1328165573307087716353 (by decide) (root_dvd (by decide) (by decide) (by decide +kernel))
    have m1 := edge 9097024474706080249 pr9097024474706080249 (by decide) (by decide) 1328165573307087716353 m0 (by decide)
    have m2 := edge 5 pr5 (by decide) (by decide) 9097024474706080249 m1 (by decide)
    exact abs 5 m2 (by decide)

end FermatHeight63
end Erdos1052SeedBudget
