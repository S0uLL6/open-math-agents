import SeedBudget.HalfCertificate
import Mathlib.NumberTheory.LucasPrimality

namespace Erdos1052SeedBudget
namespace FermatHeight30
open Finset
set_option maxRecDepth 16384

private theorem residue {a p k : ℕ} (h : k<2^64) (large : 1<p) :
    (a:ZMod p)^k=1 ↔ HalfForest.powResidue a p 64 k=1 := by
  rw [HalfForest.powResidue_eq _ _ _ _ h, ←Nat.cast_pow]
  simpa [Nat.mod_eq_of_lt large] using ZMod.natCast_eq_natCast_iff' (a^k) 1 p

private theorem pr2 : Nat.Prime 2 := by norm_num

private theorem pr103 : Nat.Prime 103 := by norm_num

private theorem pr1447 : Nat.Prime 1447 := by norm_num

private theorem pr640126220763137 : Nat.Prime 640126220763137 := by
  apply lucas_primality 640126220763137 (3:ZMod 640126220763137)
  · exact (residue (a:=3) (by decide) (by decide)).mpr (by decide +kernel)
  · intro q hq d
    rw [show 640126220763137-1=(((2^32)*((103^1)*((1447^1)))) : ℕ) by decide] at d
    simp only [Nat.Prime.dvd_mul hq] at d
    rcases d with d|d|d
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr2).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 3 640126220763137 64 ((640126220763137-1)/2)≠1 by decide +kernel) ((residue (a:=3) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr103).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 3 640126220763137 64 ((640126220763137-1)/103)≠1 by decide +kernel) ((residue (a:=3) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr1447).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 3 640126220763137 64 ((640126220763137-1)/1447)≠1 by decide +kernel) ((residue (a:=3) (by decide) (by decide)).mp h)

private theorem pr3 : Nat.Prime 3 := by norm_num

private theorem pr11 : Nat.Prime 11 := by norm_num

private theorem pr5 : Nat.Prime 5 := by norm_num

private theorem pr17 : Nat.Prime 17 := by norm_num

private theorem pr59 : Nat.Prime 59 := by norm_num

private theorem pr30091 : Nat.Prime 30091 := by
  apply lucas_primality 30091 (21:ZMod 30091)
  · exact (residue (a:=21) (by decide) (by decide)).mpr (by decide +kernel)
  · intro q hq d
    rw [show 30091-1=(((2^1)*((3^1)*((5^1)*((17^1)*((59^1)))))) : ℕ) by decide] at d
    simp only [Nat.Prime.dvd_mul hq] at d
    rcases d with d|d|d|d|d
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr2).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 21 30091 64 ((30091-1)/2)≠1 by decide +kernel) ((residue (a:=21) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr3).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 21 30091 64 ((30091-1)/3)≠1 by decide +kernel) ((residue (a:=21) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr5).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 21 30091 64 ((30091-1)/5)≠1 by decide +kernel) ((residue (a:=21) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr17).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 21 30091 64 ((30091-1)/17)≠1 by decide +kernel) ((residue (a:=21) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr59).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 21 30091 64 ((30091-1)/59)≠1 by decide +kernel) ((residue (a:=21) (by decide) (by decide)).mp h)

private theorem pr662003 : Nat.Prime 662003 := by
  apply lucas_primality 662003 (2:ZMod 662003)
  · exact (residue (a:=2) (by decide) (by decide)).mpr (by decide +kernel)
  · intro q hq d
    rw [show 662003-1=(((2^1)*((11^1)*((30091^1)))) : ℕ) by decide] at d
    simp only [Nat.Prime.dvd_mul hq] at d
    rcases d with d|d|d
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr2).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 2 662003 64 ((662003-1)/2)≠1 by decide +kernel) ((residue (a:=2) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr11).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 2 662003 64 ((662003-1)/11)≠1 by decide +kernel) ((residue (a:=2) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr30091).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 2 662003 64 ((662003-1)/30091)≠1 by decide +kernel) ((residue (a:=2) (by decide) (by decide)).mp h)

private theorem pr3972019 : Nat.Prime 3972019 := by
  apply lucas_primality 3972019 (2:ZMod 3972019)
  · exact (residue (a:=2) (by decide) (by decide)).mpr (by decide +kernel)
  · intro q hq d
    rw [show 3972019-1=(((2^1)*((3^1)*((662003^1)))) : ℕ) by decide] at d
    simp only [Nat.Prime.dvd_mul hq] at d
    rcases d with d|d|d
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr2).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 2 3972019 64 ((3972019-1)/2)≠1 by decide +kernel) ((residue (a:=2) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr3).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 2 3972019 64 ((3972019-1)/3)≠1 by decide +kernel) ((residue (a:=2) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr662003).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 2 3972019 64 ((3972019-1)/662003)≠1 by decide +kernel) ((residue (a:=2) (by decide) (by decide)).mp h)

private theorem root_dvd {q e : ℕ} (one : 1 < q) (small : 2^e < 2^64)
    (rem : HalfForest.powResidue 2 q 64 (2^e) + 1 = q) : q ∣ 2^(2^e)+1 := by
  rw [HalfForest.powResidue_eq _ _ _ _ small] at rem
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod]
  rw [Nat.mod_eq_of_lt one,rem,Nat.mod_self]

/-- Height 30 forces a forbidden residual prime for every odd multiplier. -/
theorem excluded_heights {n e v : ℕ} (hn : RegisteredNumber n) (odd : Odd v)
    (form : padicValNat 2 n=2^e*v) : e ∉ ({30}:Finset ℕ) := by
  intro hit
  obtain ⟨pr,abs,bal⟩ := registered_support_balance hn.1 hn.2.1 hn.2.2.1
  have div := seed_div odd form
  have root (q : ℕ) (hp : q.Prime) (ne : q≠3) (dv : q∣2^(2^e)+1) : q∈residualSupport n :=
    (seed_root_position hn (q:=q) (mem_erase.mpr ⟨ne,Nat.mem_primeFactors.mpr ⟨hp,dv.trans div,by positivity⟩⟩)).1
  have edge := (residual_edges pr (fun h => abs 3 h (by decide)) bal).1
  simp only [mem_insert,mem_singleton] at hit
  rcases hit with rfl
  · have m0 := root 640126220763137 pr640126220763137 (by decide) (root_dvd (by decide) (by decide) (by decide +kernel))
    have m1 := edge 3972019 pr3972019 (by decide) (by decide) 640126220763137 m0 (by decide)
    have m2 := edge 5 pr5 (by decide) (by decide) 3972019 m1 (by decide)
    exact abs 5 m2 (by decide)

end FermatHeight30
end Erdos1052SeedBudget
