import SeedBudget.HalfCertificate
import Mathlib.NumberTheory.LucasPrimality

namespace Erdos1052SeedBudget
namespace FermatHeight29
open Finset
set_option maxRecDepth 16384

private theorem residue {a p k : ℕ} (h : k<2^64) (large : 1<p) :
    (a:ZMod p)^k=1 ↔ HalfForest.powResidue a p 64 k=1 := by
  rw [HalfForest.powResidue_eq _ _ _ _ h, ←Nat.cast_pow]
  simpa [Nat.mod_eq_of_lt large] using ZMod.natCast_eq_natCast_iff' (a^k) 1 p

private theorem pr2 : Nat.Prime 2 := by norm_num

private theorem pr7 : Nat.Prime 7 := by norm_num

private theorem pr53 : Nat.Prime 53 := by norm_num

private theorem pr3019 : Nat.Prime 3019 := by norm_num

private theorem pr2405286912458753 : Nat.Prime 2405286912458753 := by
  apply lucas_primality 2405286912458753 (3:ZMod 2405286912458753)
  · exact (residue (a:=3) (by decide) (by decide)).mpr (by decide +kernel)
  · intro q hq d
    rw [show 2405286912458753-1=(((2^31)*((7^1)*((53^1)*((3019^1))))) : ℕ) by decide] at d
    simp only [Nat.Prime.dvd_mul hq] at d
    rcases d with d|d|d|d
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr2).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 3 2405286912458753 64 ((2405286912458753-1)/2)≠1 by decide +kernel) ((residue (a:=3) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr7).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 3 2405286912458753 64 ((2405286912458753-1)/7)≠1 by decide +kernel) ((residue (a:=3) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr53).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 3 2405286912458753 64 ((2405286912458753-1)/53)≠1 by decide +kernel) ((residue (a:=3) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr3019).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 3 2405286912458753 64 ((2405286912458753-1)/3019)≠1 by decide +kernel) ((residue (a:=3) (by decide) (by decide)).mp h)

private theorem pr19 : Nat.Prime 19 := by norm_num

private theorem pr23 : Nat.Prime 23 := by norm_num

private theorem pr3 : Nat.Prime 3 := by norm_num

private theorem pr67 : Nat.Prime 67 := by norm_num

private theorem pr439 : Nat.Prime 439 := by norm_num

private theorem pr5 : Nat.Prime 5 := by norm_num

private theorem pr13 : Nat.Prime 13 := by norm_num

private theorem pr17 : Nat.Prime 17 := by norm_num

private theorem pr30941 : Nat.Prime 30941 := by
  apply lucas_primality 30941 (2:ZMod 30941)
  · exact (residue (a:=2) (by decide) (by decide)).mpr (by decide +kernel)
  · intro q hq d
    rw [show 30941-1=(((2^2)*((5^1)*((7^1)*((13^1)*((17^1)))))) : ℕ) by decide] at d
    simp only [Nat.Prime.dvd_mul hq] at d
    rcases d with d|d|d|d|d
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr2).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 2 30941 64 ((30941-1)/2)≠1 by decide +kernel) ((residue (a:=2) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr5).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 2 30941 64 ((30941-1)/5)≠1 by decide +kernel) ((residue (a:=2) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr7).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 2 30941 64 ((30941-1)/7)≠1 by decide +kernel) ((residue (a:=2) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr13).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 2 30941 64 ((30941-1)/13)≠1 by decide +kernel) ((residue (a:=2) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr17).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 2 30941 64 ((30941-1)/17)≠1 by decide +kernel) ((residue (a:=2) (by decide) (by decide)).mp h)

private theorem pr38222840587 : Nat.Prime 38222840587 := by
  apply lucas_primality 38222840587 (3:ZMod 38222840587)
  · exact (residue (a:=3) (by decide) (by decide)).mpr (by decide +kernel)
  · intro q hq d
    rw [show 38222840587-1=(((2^1)*((3^1)*((7^1)*((67^1)*((439^1)*((30941^1))))))) : ℕ) by decide] at d
    simp only [Nat.Prime.dvd_mul hq] at d
    rcases d with d|d|d|d|d|d
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr2).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 3 38222840587 64 ((38222840587-1)/2)≠1 by decide +kernel) ((residue (a:=3) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr3).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 3 38222840587 64 ((38222840587-1)/3)≠1 by decide +kernel) ((residue (a:=3) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr7).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 3 38222840587 64 ((38222840587-1)/7)≠1 by decide +kernel) ((residue (a:=3) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr67).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 3 38222840587 64 ((38222840587-1)/67)≠1 by decide +kernel) ((residue (a:=3) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr439).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 3 38222840587 64 ((38222840587-1)/439)≠1 by decide +kernel) ((residue (a:=3) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr30941).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 3 38222840587 64 ((38222840587-1)/30941)≠1 by decide +kernel) ((residue (a:=3) (by decide) (by decide)).mp h)

private theorem pr133627050692153 : Nat.Prime 133627050692153 := by
  apply lucas_primality 133627050692153 (3:ZMod 133627050692153)
  · exact (residue (a:=3) (by decide) (by decide)).mpr (by decide +kernel)
  · intro q hq d
    rw [show 133627050692153-1=(((2^3)*((19^1)*((23^1)*((38222840587^1))))) : ℕ) by decide] at d
    simp only [Nat.Prime.dvd_mul hq] at d
    rcases d with d|d|d|d
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr2).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 3 133627050692153 64 ((133627050692153-1)/2)≠1 by decide +kernel) ((residue (a:=3) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr19).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 3 133627050692153 64 ((133627050692153-1)/19)≠1 by decide +kernel) ((residue (a:=3) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr23).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 3 133627050692153 64 ((133627050692153-1)/23)≠1 by decide +kernel) ((residue (a:=3) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr38222840587).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 3 133627050692153 64 ((133627050692153-1)/38222840587)≠1 by decide +kernel) ((residue (a:=3) (by decide) (by decide)).mp h)

private theorem pr199 : Nat.Prime 199 := by norm_num

private theorem root_dvd {q e : ℕ} (one : 1 < q) (small : 2^e < 2^64)
    (rem : HalfForest.powResidue 2 q 64 (2^e) + 1 = q) : q ∣ 2^(2^e)+1 := by
  rw [HalfForest.powResidue_eq _ _ _ _ small] at rem
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod]
  rw [Nat.mod_eq_of_lt one,rem,Nat.mod_self]

/-- Height 29 forces a forbidden residual prime for every odd multiplier. -/
theorem excluded_heights {n e v : ℕ} (hn : RegisteredNumber n) (odd : Odd v)
    (form : padicValNat 2 n=2^e*v) : e ∉ ({29}:Finset ℕ) := by
  intro hit
  obtain ⟨pr,abs,bal⟩ := registered_support_balance hn.1 hn.2.1 hn.2.2.1
  have div := seed_div odd form
  have root (q : ℕ) (hp : q.Prime) (ne : q≠3) (dv : q∣2^(2^e)+1) : q∈residualSupport n :=
    (seed_root_position hn (q:=q) (mem_erase.mpr ⟨ne,Nat.mem_primeFactors.mpr ⟨hp,dv.trans div,by positivity⟩⟩)).1
  have edge := (residual_edges pr (fun h => abs 3 h (by decide)) bal).1
  simp only [mem_insert,mem_singleton] at hit
  rcases hit with rfl
  · have m0 := root 2405286912458753 pr2405286912458753 (by decide) (root_dvd (by decide) (by decide) (by decide +kernel))
    have m1 := edge 133627050692153 pr133627050692153 (by decide) (by decide) 2405286912458753 m0 (by decide)
    have m2 := edge 199 pr199 (by decide) (by decide) 133627050692153 m1 (by decide)
    have m3 := edge 5 pr5 (by decide) (by decide) 199 m2 (by decide)
    exact abs 5 m3 (by decide)

end FermatHeight29
end Erdos1052SeedBudget
