import SeedBudget.HalfCertificate
import Mathlib.NumberTheory.LucasPrimality

namespace Erdos1052SeedBudget
namespace FermatHeight22
open Finset
set_option maxRecDepth 16384

private theorem residue {a p k : ℕ} (h : k<2^116) (large : 1<p) :
    (a:ZMod p)^k=1 ↔ HalfForest.powResidue a p 116 k=1 := by
  rw [HalfForest.powResidue_eq _ _ _ _ h, ←Nat.cast_pow]
  simpa [Nat.mod_eq_of_lt large] using ZMod.natCast_eq_natCast_iff' (a^k) 1 p

private theorem pr2 : Nat.Prime 2 := by norm_num

private theorem pr31 : Nat.Prime 31 := by norm_num

private theorem pr3 : Nat.Prime 3 := by norm_num

private theorem pr5 : Nat.Prime 5 := by norm_num

private theorem pr7 : Nat.Prime 7 := by norm_num

private theorem pr173 : Nat.Prime 173 := by norm_num

private theorem pr2252461 : Nat.Prime 2252461 := by
  apply lucas_primality 2252461 (2:ZMod 2252461)
  · exact (residue (a:=2) (by decide) (by decide)).mpr (by decide +kernel)
  · intro q hq d
    rw [show 2252461-1=(((2 ^ 2)*((3 ^ 1)*((5 ^ 1)*((7 ^ 1)*((31 ^ 1)*((173 ^ 1))))))) : ℕ) by decide] at d
    simp only [Nat.Prime.dvd_mul hq] at d
    rcases d with d|d|d|d|d|d
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr2).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 2 2252461 116 ((2252461-1)/2)≠1 by decide +kernel) ((residue (a:=2) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr3).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 2 2252461 116 ((2252461-1)/3)≠1 by decide +kernel) ((residue (a:=2) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr5).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 2 2252461 116 ((2252461-1)/5)≠1 by decide +kernel) ((residue (a:=2) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr7).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 2 2252461 116 ((2252461-1)/7)≠1 by decide +kernel) ((residue (a:=2) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr31).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 2 2252461 116 ((2252461-1)/31)≠1 by decide +kernel) ((residue (a:=2) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr173).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 2 2252461 116 ((2252461-1)/173)≠1 by decide +kernel) ((residue (a:=2) (by decide) (by decide)).mp h)

private theorem pr15377 : Nat.Prime 15377 := by
  apply lucas_primality 15377 (3:ZMod 15377)
  · exact (residue (a:=3) (by decide) (by decide)).mpr (by decide +kernel)
  · intro q hq d
    rw [show 15377-1=(((2 ^ 4)*((31 ^ 2))) : ℕ) by decide] at d
    simp only [Nat.Prime.dvd_mul hq] at d
    rcases d with d|d
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr2).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 3 15377 116 ((15377-1)/2)≠1 by decide +kernel) ((residue (a:=3) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr31).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 3 15377 116 ((15377-1)/31)≠1 by decide +kernel) ((residue (a:=3) (by decide) (by decide)).mp h)

private theorem pr11 : Nat.Prime 11 := by norm_num

private theorem pr17 : Nat.Prime 17 := by norm_num

private theorem pr57223 : Nat.Prime 57223 := by
  apply lucas_primality 57223 (3:ZMod 57223)
  · exact (residue (a:=3) (by decide) (by decide)).mpr (by decide +kernel)
  · intro q hq d
    rw [show 57223-1=(((2 ^ 1)*((3 ^ 2)*((11 ^ 1)*((17 ^ 2))))) : ℕ) by decide] at d
    simp only [Nat.Prime.dvd_mul hq] at d
    rcases d with d|d|d|d
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr2).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 3 57223 116 ((57223-1)/2)≠1 by decide +kernel) ((residue (a:=3) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr3).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 3 57223 116 ((57223-1)/3)≠1 by decide +kernel) ((residue (a:=3) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr11).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 3 57223 116 ((57223-1)/11)≠1 by decide +kernel) ((residue (a:=3) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr17).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 3 57223 116 ((57223-1)/17)≠1 by decide +kernel) ((residue (a:=3) (by decide) (by decide)).mp h)

private theorem pr52795084261 : Nat.Prime 52795084261 := by
  apply lucas_primality 52795084261 (11:ZMod 52795084261)
  · exact (residue (a:=11) (by decide) (by decide)).mpr (by decide +kernel)
  · intro q hq d
    rw [show 52795084261-1=(((2 ^ 2)*((3 ^ 1)*((5 ^ 1)*((15377 ^ 1)*((57223 ^ 1)))))) : ℕ) by decide] at d
    simp only [Nat.Prime.dvd_mul hq] at d
    rcases d with d|d|d|d|d
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr2).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 11 52795084261 116 ((52795084261-1)/2)≠1 by decide +kernel) ((residue (a:=11) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr3).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 11 52795084261 116 ((52795084261-1)/3)≠1 by decide +kernel) ((residue (a:=11) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr5).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 11 52795084261 116 ((52795084261-1)/5)≠1 by decide +kernel) ((residue (a:=11) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr15377).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 11 52795084261 116 ((52795084261-1)/15377)≠1 by decide +kernel) ((residue (a:=11) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr57223).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 11 52795084261 116 ((52795084261-1)/57223)≠1 by decide +kernel) ((residue (a:=11) (by decide) (by decide)).mp h)

private theorem pr59 : Nat.Prime 59 := by norm_num

private theorem pr149 : Nat.Prime 149 := by norm_num

private theorem pr991 : Nat.Prime 991 := by norm_num

private theorem pr295319 : Nat.Prime 295319 := by
  apply lucas_primality 295319 (13:ZMod 295319)
  · exact (residue (a:=13) (by decide) (by decide)).mpr (by decide +kernel)
  · intro q hq d
    rw [show 295319-1=(((2 ^ 1)*((149 ^ 1)*((991 ^ 1)))) : ℕ) by decide] at d
    simp only [Nat.Prime.dvd_mul hq] at d
    rcases d with d|d|d
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr2).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 13 295319 116 ((295319-1)/2)≠1 by decide +kernel) ((residue (a:=13) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr149).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 13 295319 116 ((295319-1)/149)≠1 by decide +kernel) ((residue (a:=13) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr991).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 13 295319 116 ((295319-1)/991)≠1 by decide +kernel) ((residue (a:=13) (by decide) (by decide)).mp h)

private theorem pr1045429261 : Nat.Prime 1045429261 := by
  apply lucas_primality 1045429261 (6:ZMod 1045429261)
  · exact (residue (a:=6) (by decide) (by decide)).mpr (by decide +kernel)
  · intro q hq d
    rw [show 1045429261-1=(((2 ^ 2)*((3 ^ 1)*((5 ^ 1)*((59 ^ 1)*((295319 ^ 1)))))) : ℕ) by decide] at d
    simp only [Nat.Prime.dvd_mul hq] at d
    rcases d with d|d|d|d|d
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr2).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 6 1045429261 116 ((1045429261-1)/2)≠1 by decide +kernel) ((residue (a:=6) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr3).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 6 1045429261 116 ((1045429261-1)/3)≠1 by decide +kernel) ((residue (a:=6) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr5).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 6 1045429261 116 ((1045429261-1)/5)≠1 by decide +kernel) ((residue (a:=6) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr59).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 6 1045429261 116 ((1045429261-1)/59)≠1 by decide +kernel) ((residue (a:=6) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr295319).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 6 1045429261 116 ((1045429261-1)/295319)≠1 by decide +kernel) ((residue (a:=6) (by decide) (by decide)).mp h)

private theorem pr64658705994591851009055774868504577 : Nat.Prime 64658705994591851009055774868504577 := by
  apply lucas_primality 64658705994591851009055774868504577 (3:ZMod 64658705994591851009055774868504577)
  · exact (residue (a:=3) (by decide) (by decide)).mpr (by decide +kernel)
  · intro q hq d
    rw [show 64658705994591851009055774868504577-1=(((2 ^ 24)*((31 ^ 1)*((2252461 ^ 1)*((52795084261 ^ 1)*((1045429261 ^ 1)))))) : ℕ) by decide] at d
    simp only [Nat.Prime.dvd_mul hq] at d
    rcases d with d|d|d|d|d
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr2).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 3 64658705994591851009055774868504577 116 ((64658705994591851009055774868504577-1)/2)≠1 by decide +kernel) ((residue (a:=3) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr31).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 3 64658705994591851009055774868504577 116 ((64658705994591851009055774868504577-1)/31)≠1 by decide +kernel) ((residue (a:=3) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr2252461).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 3 64658705994591851009055774868504577 116 ((64658705994591851009055774868504577-1)/2252461)≠1 by decide +kernel) ((residue (a:=3) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr52795084261).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 3 64658705994591851009055774868504577 116 ((64658705994591851009055774868504577-1)/52795084261)≠1 by decide +kernel) ((residue (a:=3) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr1045429261).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 3 64658705994591851009055774868504577 116 ((64658705994591851009055774868504577-1)/1045429261)≠1 by decide +kernel) ((residue (a:=3) (by decide) (by decide)).mp h)

private theorem pr227 : Nat.Prime 227 := by norm_num

private theorem pr19 : Nat.Prime 19 := by norm_num

private theorem root_dvd {q e : ℕ} (one : 1 < q) (small : 2^e < 2^116)
    (rem : HalfForest.powResidue 2 q 116 (2^e) + 1 = q) : q ∣ 2^(2^e)+1 := by
  rw [HalfForest.powResidue_eq _ _ _ _ small] at rem
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod]
  rw [Nat.mod_eq_of_lt one,rem,Nat.mod_self]

/-- Height 22 forces a forbidden residual prime for every odd multiplier. -/
theorem excluded_heights {n e v : ℕ} (hn : RegisteredNumber n) (odd : Odd v)
    (form : padicValNat 2 n=2^e*v) : e ∉ ({22}:Finset ℕ) := by
  intro hit
  obtain ⟨pr,abs,bal⟩ := registered_support_balance hn.1 hn.2.1 hn.2.2.1
  have div := seed_div odd form
  have root (q : ℕ) (hp : q.Prime) (ne : q≠3) (dv : q∣2^(2^e)+1) : q∈residualSupport n :=
    (seed_root_position hn (q:=q) (mem_erase.mpr ⟨ne,Nat.mem_primeFactors.mpr ⟨hp,dv.trans div,by positivity⟩⟩)).1
  have edge := (residual_edges pr (fun h => abs 3 h (by decide)) bal).1
  simp only [mem_insert,mem_singleton] at hit
  rcases hit with rfl
  · have m0 := root 64658705994591851009055774868504577 pr64658705994591851009055774868504577 (by decide) (root_dvd (by decide) (by decide) (by decide +kernel))
    have m1 := edge 227 pr227 (by decide) (by decide) 64658705994591851009055774868504577 m0 (by decide)
    have m2 := edge 19 pr19 (by decide) (by decide) 227 m1 (by decide)
    have m3 := edge 5 pr5 (by decide) (by decide) 19 m2 (by decide)
    exact abs 5 m3 (by decide)

end FermatHeight22
end Erdos1052SeedBudget
