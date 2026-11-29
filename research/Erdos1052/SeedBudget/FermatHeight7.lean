import SeedBudget.HalfCertificate
import Mathlib.NumberTheory.LucasPrimality

namespace Erdos1052SeedBudget
namespace FermatHeight7
open Finset
set_option maxRecDepth 16384

private theorem residue {a p k : ℕ} (h : k<2^64) (large : 1<p) :
    (a:ZMod p)^k=1 ↔ HalfForest.powResidue a p 64 k=1 := by
  rw [HalfForest.powResidue_eq _ _ _ _ h, ←Nat.cast_pow]
  simpa [Nat.mod_eq_of_lt large] using ZMod.natCast_eq_natCast_iff' (a^k) 1 p

private theorem pr2 : Nat.Prime 2 := by norm_num

private theorem pr7 : Nat.Prime 7 := by norm_num

private theorem pr449 : Nat.Prime 449 := by norm_num

private theorem pr3 : Nat.Prime 3 := by norm_num

private theorem pr181 : Nat.Prime 181 := by norm_num

private theorem pr823 : Nat.Prime 823 := by norm_num

private theorem pr52673 : Nat.Prime 52673 := by
  apply lucas_primality 52673 (3:ZMod 52673)
  · exact (residue (a:=3) (by decide) (by decide)).mpr (by decide +kernel)
  · intro q hq d
    rw [show 52673-1=(((2^6)*((823^1))) : ℕ) by decide] at d
    simp only [Nat.Prime.dvd_mul hq] at d
    rcases d with d|d
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr2).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 3 52673 64 ((52673-1)/2)≠1 by decide +kernel) ((residue (a:=3) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr823).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 3 52673 64 ((52673-1)/823)≠1 by decide +kernel) ((residue (a:=3) (by decide) (by decide)).mp h)

private theorem pr1896229 : Nat.Prime 1896229 := by
  apply lucas_primality 1896229 (2:ZMod 1896229)
  · exact (residue (a:=2) (by decide) (by decide)).mpr (by decide +kernel)
  · intro q hq d
    rw [show 1896229-1=(((2^2)*((3^2)*((52673^1)))) : ℕ) by decide] at d
    simp only [Nat.Prime.dvd_mul hq] at d
    rcases d with d|d|d
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr2).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 2 1896229 64 ((1896229-1)/2)≠1 by decide +kernel) ((residue (a:=2) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr3).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 2 1896229 64 ((1896229-1)/3)≠1 by decide +kernel) ((residue (a:=2) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr52673).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 2 1896229 64 ((1896229-1)/52673)≠1 by decide +kernel) ((residue (a:=2) (by decide) (by decide)).mp h)

private theorem pr18533742247 : Nat.Prime 18533742247 := by
  apply lucas_primality 18533742247 (6:ZMod 18533742247)
  · exact (residue (a:=6) (by decide) (by decide)).mpr (by decide +kernel)
  · intro q hq d
    rw [show 18533742247-1=(((2^1)*((3^3)*((181^1)*((1896229^1))))) : ℕ) by decide] at d
    simp only [Nat.Prime.dvd_mul hq] at d
    rcases d with d|d|d|d
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr2).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 6 18533742247 64 ((18533742247-1)/2)≠1 by decide +kernel) ((residue (a:=6) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr3).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 6 18533742247 64 ((18533742247-1)/3)≠1 by decide +kernel) ((residue (a:=6) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr181).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 6 18533742247 64 ((18533742247-1)/181)≠1 by decide +kernel) ((residue (a:=6) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr1896229).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 6 18533742247 64 ((18533742247-1)/1896229)≠1 by decide +kernel) ((residue (a:=6) (by decide) (by decide)).mp h)

private theorem pr116503103764643 : Nat.Prime 116503103764643 := by
  apply lucas_primality 116503103764643 (2:ZMod 116503103764643)
  · exact (residue (a:=2) (by decide) (by decide)).mpr (by decide +kernel)
  · intro q hq d
    rw [show 116503103764643-1=(((2^1)*((7^1)*((449^1)*((18533742247^1))))) : ℕ) by decide] at d
    simp only [Nat.Prime.dvd_mul hq] at d
    rcases d with d|d|d|d
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr2).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 2 116503103764643 64 ((116503103764643-1)/2)≠1 by decide +kernel) ((residue (a:=2) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr7).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 2 116503103764643 64 ((116503103764643-1)/7)≠1 by decide +kernel) ((residue (a:=2) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr449).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 2 116503103764643 64 ((116503103764643-1)/449)≠1 by decide +kernel) ((residue (a:=2) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr18533742247).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 2 116503103764643 64 ((116503103764643-1)/18533742247)≠1 by decide +kernel) ((residue (a:=2) (by decide) (by decide)).mp h)

private theorem pr59649589127497217 : Nat.Prime 59649589127497217 := by
  apply lucas_primality 59649589127497217 (3:ZMod 59649589127497217)
  · exact (residue (a:=3) (by decide) (by decide)).mpr (by decide +kernel)
  · intro q hq d
    rw [show 59649589127497217-1=(((2^9)*((116503103764643^1))) : ℕ) by decide] at d
    simp only [Nat.Prime.dvd_mul hq] at d
    rcases d with d|d
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr2).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 3 59649589127497217 64 ((59649589127497217-1)/2)≠1 by decide +kernel) ((residue (a:=3) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr116503103764643).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 3 59649589127497217 64 ((59649589127497217-1)/116503103764643)≠1 by decide +kernel) ((residue (a:=3) (by decide) (by decide)).mp h)

private theorem pr5 : Nat.Prime 5 := by norm_num

private theorem pr503 : Nat.Prime 503 := by norm_num

private theorem pr19 : Nat.Prime 19 := by norm_num

private theorem pr57457 : Nat.Prime 57457 := by
  apply lucas_primality 57457 (5:ZMod 57457)
  · exact (residue (a:=5) (by decide) (by decide)).mpr (by decide +kernel)
  · intro q hq d
    rw [show 57457-1=(((2^4)*((3^3)*((7^1)*((19^1))))) : ℕ) by decide] at d
    simp only [Nat.Prime.dvd_mul hq] at d
    rcases d with d|d|d|d
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr2).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 5 57457 64 ((57457-1)/2)≠1 by decide +kernel) ((residue (a:=5) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr3).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 5 57457 64 ((57457-1)/3)≠1 by decide +kernel) ((residue (a:=5) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr7).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 5 57457 64 ((57457-1)/7)≠1 by decide +kernel) ((residue (a:=5) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr19).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 5 57457 64 ((57457-1)/19)≠1 by decide +kernel) ((residue (a:=5) (by decide) (by decide)).mp h)

private theorem pr11 : Nat.Prime 11 := by norm_num

private theorem pr79 : Nat.Prime 79 := by norm_num

private theorem pr15643 : Nat.Prime 15643 := by
  apply lucas_primality 15643 (5:ZMod 15643)
  · exact (residue (a:=5) (by decide) (by decide)).mpr (by decide +kernel)
  · intro q hq d
    rw [show 15643-1=(((2^1)*((3^2)*((11^1)*((79^1))))) : ℕ) by decide] at d
    simp only [Nat.Prime.dvd_mul hq] at d
    rcases d with d|d|d|d
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr2).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 5 15643 64 ((15643-1)/2)≠1 by decide +kernel) ((residue (a:=5) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr3).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 5 15643 64 ((15643-1)/3)≠1 by decide +kernel) ((residue (a:=5) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr11).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 5 15643 64 ((15643-1)/11)≠1 by decide +kernel) ((residue (a:=5) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr79).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 5 15643 64 ((15643-1)/79)≠1 by decide +kernel) ((residue (a:=5) (by decide) (by decide)).mp h)

private theorem pr13562889751591 : Nat.Prime 13562889751591 := by
  apply lucas_primality 13562889751591 (6:ZMod 13562889751591)
  · exact (residue (a:=6) (by decide) (by decide)).mpr (by decide +kernel)
  · intro q hq d
    rw [show 13562889751591-1=(((2^1)*((3^1)*((5^1)*((503^1)*((57457^1)*((15643^1))))))) : ℕ) by decide] at d
    simp only [Nat.Prime.dvd_mul hq] at d
    rcases d with d|d|d|d|d|d
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr2).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 6 13562889751591 64 ((13562889751591-1)/2)≠1 by decide +kernel) ((residue (a:=6) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr3).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 6 13562889751591 64 ((13562889751591-1)/3)≠1 by decide +kernel) ((residue (a:=6) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr5).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 6 13562889751591 64 ((13562889751591-1)/5)≠1 by decide +kernel) ((residue (a:=6) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr503).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 6 13562889751591 64 ((13562889751591-1)/503)≠1 by decide +kernel) ((residue (a:=6) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr57457).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 6 13562889751591 64 ((13562889751591-1)/57457)≠1 by decide +kernel) ((residue (a:=6) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr15643).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 6 13562889751591 64 ((13562889751591-1)/15643)≠1 by decide +kernel) ((residue (a:=6) (by decide) (by decide)).mp h)

private theorem pr31 : Nat.Prime 31 := by norm_num

private theorem root_dvd {q e : ℕ} (one : 1 < q) (small : 2^e < 2^64)
    (rem : HalfForest.powResidue 2 q 64 (2^e) + 1 = q) : q ∣ 2^(2^e)+1 := by
  rw [HalfForest.powResidue_eq _ _ _ _ small] at rem
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod]
  rw [Nat.mod_eq_of_lt one,rem,Nat.mod_self]

/-- Height 7 forces a forbidden residual prime for every odd multiplier. -/
theorem excluded_heights {n e v : ℕ} (hn : RegisteredNumber n) (odd : Odd v)
    (form : padicValNat 2 n=2^e*v) : e ∉ ({7}:Finset ℕ) := by
  intro hit
  obtain ⟨pr,abs,bal⟩ := registered_support_balance hn.1 hn.2.1 hn.2.2.1
  have div := seed_div odd form
  have root (q : ℕ) (hp : q.Prime) (ne : q≠3) (dv : q∣2^(2^e)+1) : q∈residualSupport n :=
    (seed_root_position hn (q:=q) (mem_erase.mpr ⟨ne,Nat.mem_primeFactors.mpr ⟨hp,dv.trans div,by positivity⟩⟩)).1
  have edge := (residual_edges pr (fun h => abs 3 h (by decide)) bal).1
  simp only [mem_insert,mem_singleton] at hit
  rcases hit with rfl
  · have m0 := root 59649589127497217 pr59649589127497217 (by decide) (root_dvd (by decide) (by decide) (by decide +kernel))
    have m1 := edge 13562889751591 pr13562889751591 (by decide) (by decide) 59649589127497217 m0 (by decide)
    have m2 := edge 31 pr31 (by decide) (by decide) 13562889751591 m1 (by decide)
    exact abs 31 m2 (by decide)

end FermatHeight7
end Erdos1052SeedBudget
