import SeedBudget.HalfCertificate
import Mathlib.NumberTheory.LucasPrimality

namespace Erdos1052SeedBudget
namespace FermatHeight13
open Finset
set_option maxRecDepth 16384

private theorem residue {a p k : ℕ} (h : k<2^64) (large : 1<p) :
    (a:ZMod p)^k=1 ↔ HalfForest.powResidue a p 64 k=1 := by
  rw [HalfForest.powResidue_eq _ _ _ _ h, ←Nat.cast_pow]
  simpa [Nat.mod_eq_of_lt large] using ZMod.natCast_eq_natCast_iff' (a^k) 1 p

private theorem pr2 : Nat.Prime 2 := by norm_num

private theorem pr5 : Nat.Prime 5 := by norm_num

private theorem pr11 : Nat.Prime 11 := by norm_num

private theorem pr3 : Nat.Prime 3 := by norm_num

private theorem pr103 : Nat.Prime 103 := by norm_num

private theorem pr1217 : Nat.Prime 1217 := by norm_num

private theorem pr752107 : Nat.Prime 752107 := by
  apply lucas_primality 752107 (2:ZMod 752107)
  · exact (residue (a:=2) (by decide) (by decide)).mpr (by decide +kernel)
  · intro q hq d
    rw [show 752107-1=(((2^1)*((3^1)*((103^1)*((1217^1))))) : ℕ) by decide] at d
    simp only [Nat.Prime.dvd_mul hq] at d
    rcases d with d|d|d|d
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr2).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 2 752107 64 ((752107-1)/2)≠1 by decide +kernel) ((residue (a:=2) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr3).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 2 752107 64 ((752107-1)/3)≠1 by decide +kernel) ((residue (a:=2) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr103).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 2 752107 64 ((752107-1)/103)≠1 by decide +kernel) ((residue (a:=2) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr1217).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 2 752107 64 ((752107-1)/1217)≠1 by decide +kernel) ((residue (a:=2) (by decide) (by decide)).mp h)

private theorem pr2710954639361 : Nat.Prime 2710954639361 := by
  apply lucas_primality 2710954639361 (3:ZMod 2710954639361)
  · exact (residue (a:=3) (by decide) (by decide)).mpr (by decide +kernel)
  · intro q hq d
    rw [show 2710954639361-1=(((2^16)*((5^1)*((11^1)*((752107^1))))) : ℕ) by decide] at d
    simp only [Nat.Prime.dvd_mul hq] at d
    rcases d with d|d|d|d
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr2).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 3 2710954639361 64 ((2710954639361-1)/2)≠1 by decide +kernel) ((residue (a:=3) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr5).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 3 2710954639361 64 ((2710954639361-1)/5)≠1 by decide +kernel) ((residue (a:=3) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr11).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 3 2710954639361 64 ((2710954639361-1)/11)≠1 by decide +kernel) ((residue (a:=3) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr752107).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 3 2710954639361 64 ((2710954639361-1)/752107)≠1 by decide +kernel) ((residue (a:=3) (by decide) (by decide)).mp h)

private theorem pr59 : Nat.Prime 59 := by norm_num

private theorem root_dvd {q e : ℕ} (one : 1 < q) (small : 2^e < 2^64)
    (rem : HalfForest.powResidue 2 q 64 (2^e) + 1 = q) : q ∣ 2^(2^e)+1 := by
  rw [HalfForest.powResidue_eq _ _ _ _ small] at rem
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod]
  rw [Nat.mod_eq_of_lt one,rem,Nat.mod_self]

/-- Height 13 forces a forbidden residual prime for every odd multiplier. -/
theorem excluded_heights {n e v : ℕ} (hn : RegisteredNumber n) (odd : Odd v)
    (form : padicValNat 2 n=2^e*v) : e ∉ ({13}:Finset ℕ) := by
  intro hit
  obtain ⟨pr,abs,bal⟩ := registered_support_balance hn.1 hn.2.1 hn.2.2.1
  have div := seed_div odd form
  have root (q : ℕ) (hp : q.Prime) (ne : q≠3) (dv : q∣2^(2^e)+1) : q∈residualSupport n :=
    (seed_root_position hn (q:=q) (mem_erase.mpr ⟨ne,Nat.mem_primeFactors.mpr ⟨hp,dv.trans div,by positivity⟩⟩)).1
  have edge := (residual_edges pr (fun h => abs 3 h (by decide)) bal).1
  simp only [mem_insert,mem_singleton] at hit
  rcases hit with rfl
  · have m0 := root 2710954639361 pr2710954639361 (by decide) (root_dvd (by decide) (by decide) (by decide +kernel))
    have m1 := edge 59 pr59 (by decide) (by decide) 2710954639361 m0 (by decide)
    have m2 := edge 5 pr5 (by decide) (by decide) 59 m1 (by decide)
    exact abs 5 m2 (by decide)

end FermatHeight13
end Erdos1052SeedBudget
