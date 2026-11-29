import SeedBudget.HalfCertificate
import Mathlib.NumberTheory.LucasPrimality

namespace Erdos1052SeedBudget
namespace FermatHeight23
open Finset
set_option maxRecDepth 16384

private theorem residue {a p k : ℕ} (h : k<2^64) (large : 1<p) :
    (a:ZMod p)^k=1 ↔ HalfForest.powResidue a p 64 k=1 := by
  rw [HalfForest.powResidue_eq _ _ _ _ h, ←Nat.cast_pow]
  simpa [Nat.mod_eq_of_lt large] using ZMod.natCast_eq_natCast_iff' (a^k) 1 p

private theorem pr2 : Nat.Prime 2 := by norm_num

private theorem pr5 : Nat.Prime 5 := by norm_num

private theorem pr167772161 : Nat.Prime 167772161 := by
  apply lucas_primality 167772161 (3:ZMod 167772161)
  · exact (residue (a:=3) (by decide) (by decide)).mpr (by decide +kernel)
  · intro q hq d
    rw [show 167772161-1=(((2^25)*((5^1))) : ℕ) by decide] at d
    simp only [Nat.Prime.dvd_mul hq] at d
    rcases d with d|d
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr2).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 3 167772161 64 ((167772161-1)/2)≠1 by decide +kernel) ((residue (a:=3) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr5).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 3 167772161 64 ((167772161-1)/5)≠1 by decide +kernel) ((residue (a:=3) (by decide) (by decide)).mp h)

private theorem pr3 : Nat.Prime 3 := by norm_num

private theorem pr7 : Nat.Prime 7 := by norm_num

private theorem pr19 : Nat.Prime 19 := by norm_num

private theorem pr73 : Nat.Prime 73 := by norm_num

private theorem pr291271 : Nat.Prime 291271 := by
  apply lucas_primality 291271 (15:ZMod 291271)
  · exact (residue (a:=15) (by decide) (by decide)).mpr (by decide +kernel)
  · intro q hq d
    rw [show 291271-1=(((2^1)*((3^1)*((5^1)*((7^1)*((19^1)*((73^1))))))) : ℕ) by decide] at d
    simp only [Nat.Prime.dvd_mul hq] at d
    rcases d with d|d|d|d|d|d
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr2).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 15 291271 64 ((291271-1)/2)≠1 by decide +kernel) ((residue (a:=15) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr3).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 15 291271 64 ((291271-1)/3)≠1 by decide +kernel) ((residue (a:=15) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr5).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 15 291271 64 ((291271-1)/5)≠1 by decide +kernel) ((residue (a:=15) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr7).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 15 291271 64 ((291271-1)/7)≠1 by decide +kernel) ((residue (a:=15) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr19).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 15 291271 64 ((291271-1)/19)≠1 by decide +kernel) ((residue (a:=15) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr73).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 15 291271 64 ((291271-1)/73)≠1 by decide +kernel) ((residue (a:=15) (by decide) (by decide)).mp h)

private theorem pr3495253 : Nat.Prime 3495253 := by
  apply lucas_primality 3495253 (2:ZMod 3495253)
  · exact (residue (a:=2) (by decide) (by decide)).mpr (by decide +kernel)
  · intro q hq d
    rw [show 3495253-1=(((2^2)*((3^1)*((291271^1)))) : ℕ) by decide] at d
    simp only [Nat.Prime.dvd_mul hq] at d
    rcases d with d|d|d
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr2).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 2 3495253 64 ((3495253-1)/2)≠1 by decide +kernel) ((residue (a:=2) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr3).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 2 3495253 64 ((3495253-1)/3)≠1 by decide +kernel) ((residue (a:=2) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr291271).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 2 3495253 64 ((3495253-1)/291271)≠1 by decide +kernel) ((residue (a:=2) (by decide) (by decide)).mp h)

private theorem pr13981013 : Nat.Prime 13981013 := by
  apply lucas_primality 13981013 (2:ZMod 13981013)
  · exact (residue (a:=2) (by decide) (by decide)).mpr (by decide +kernel)
  · intro q hq d
    rw [show 13981013-1=(((2^2)*((3495253^1))) : ℕ) by decide] at d
    simp only [Nat.Prime.dvd_mul hq] at d
    rcases d with d|d
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr2).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 2 13981013 64 ((13981013-1)/2)≠1 by decide +kernel) ((residue (a:=2) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr3495253).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 2 13981013 64 ((13981013-1)/3495253)≠1 by decide +kernel) ((residue (a:=2) (by decide) (by decide)).mp h)

private theorem pr27962027 : Nat.Prime 27962027 := by
  apply lucas_primality 27962027 (2:ZMod 27962027)
  · exact (residue (a:=2) (by decide) (by decide)).mpr (by decide +kernel)
  · intro q hq d
    rw [show 27962027-1=(((2^1)*((13981013^1))) : ℕ) by decide] at d
    simp only [Nat.Prime.dvd_mul hq] at d
    rcases d with d|d
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr2).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 2 27962027 64 ((27962027-1)/2)≠1 by decide +kernel) ((residue (a:=2) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr13981013).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 2 27962027 64 ((27962027-1)/13981013)≠1 by decide +kernel) ((residue (a:=2) (by decide) (by decide)).mp h)

private theorem pr103 : Nat.Prime 103 := by norm_num

private theorem pr13 : Nat.Prime 13 := by norm_num

private theorem root_dvd {q e : ℕ} (one : 1 < q) (small : 2^e < 2^64)
    (rem : HalfForest.powResidue 2 q 64 (2^e) + 1 = q) : q ∣ 2^(2^e)+1 := by
  rw [HalfForest.powResidue_eq _ _ _ _ small] at rem
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod]
  rw [Nat.mod_eq_of_lt one,rem,Nat.mod_self]

/-- Height 23 forces a forbidden residual prime for every odd multiplier. -/
theorem excluded_heights {n e v : ℕ} (hn : RegisteredNumber n) (odd : Odd v)
    (form : padicValNat 2 n=2^e*v) : e ∉ ({23}:Finset ℕ) := by
  intro hit
  obtain ⟨pr,abs,bal⟩ := registered_support_balance hn.1 hn.2.1 hn.2.2.1
  have div := seed_div odd form
  have root (q : ℕ) (hp : q.Prime) (ne : q≠3) (dv : q∣2^(2^e)+1) : q∈residualSupport n :=
    (seed_root_position hn (q:=q) (mem_erase.mpr ⟨ne,Nat.mem_primeFactors.mpr ⟨hp,dv.trans div,by positivity⟩⟩)).1
  have edge := (residual_edges pr (fun h => abs 3 h (by decide)) bal).1
  simp only [mem_insert,mem_singleton] at hit
  rcases hit with rfl
  · have m0 := root 167772161 pr167772161 (by decide) (root_dvd (by decide) (by decide) (by decide +kernel))
    have m1 := edge 27962027 pr27962027 (by decide) (by decide) 167772161 m0 (by decide)
    have m2 := edge 103 pr103 (by decide) (by decide) 27962027 m1 (by decide)
    have m3 := edge 13 pr13 (by decide) (by decide) 103 m2 (by decide)
    exact abs 13 m3 (by decide)

end FermatHeight23
end Erdos1052SeedBudget
