import SeedBudget.HalfCertificate
import Mathlib.NumberTheory.LucasPrimality

namespace Erdos1052SeedBudget
namespace FermatHeight31
open Finset
set_option maxRecDepth 16384

private theorem residue {a p k : ℕ} (h : k<2^76) (large : 1<p) :
    (a:ZMod p)^k=1 ↔ HalfForest.powResidue a p 76 k=1 := by
  rw [HalfForest.powResidue_eq _ _ _ _ h, ←Nat.cast_pow]
  simpa [Nat.mod_eq_of_lt large] using ZMod.natCast_eq_natCast_iff' (a^k) 1 p

private theorem pr2 : Nat.Prime 2 := by norm_num

private theorem pr3 : Nat.Prime 3 := by norm_num

private theorem pr13 : Nat.Prime 13 := by norm_num

private theorem pr2719 : Nat.Prime 2719 := by norm_num

private theorem pr149 : Nat.Prime 149 := by norm_num

private theorem pr1801 : Nat.Prime 1801 := by norm_num

private theorem pr536699 : Nat.Prime 536699 := by
  apply lucas_primality 536699 (2:ZMod 536699)
  · exact (residue (a:=2) (by decide) (by decide)).mpr (by decide +kernel)
  · intro q hq d
    rw [show 536699-1=(((2^1)*((149^1)*((1801^1)))) : ℕ) by decide] at d
    simp only [Nat.Prime.dvd_mul hq] at d
    rcases d with d|d|d
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr2).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 2 536699 76 ((536699-1)/2)≠1 by decide +kernel) ((residue (a:=2) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr149).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 2 536699 76 ((536699-1)/149)≠1 by decide +kernel) ((residue (a:=2) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr1801).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 2 536699 76 ((536699-1)/1801)≠1 by decide +kernel) ((residue (a:=2) (by decide) (by decide)).mp h)

private theorem pr140091319777 : Nat.Prime 140091319777 := by
  apply lucas_primality 140091319777 (10:ZMod 140091319777)
  · exact (residue (a:=10) (by decide) (by decide)).mpr (by decide +kernel)
  · intro q hq d
    rw [show 140091319777-1=(((2^5)*((3^1)*((2719^1)*((536699^1))))) : ℕ) by decide] at d
    simp only [Nat.Prime.dvd_mul hq] at d
    rcases d with d|d|d|d
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr2).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 10 140091319777 76 ((140091319777-1)/2)≠1 by decide +kernel) ((residue (a:=10) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr3).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 10 140091319777 76 ((140091319777-1)/3)≠1 by decide +kernel) ((residue (a:=10) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr2719).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 10 140091319777 76 ((140091319777-1)/2719)≠1 by decide +kernel) ((residue (a:=10) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr536699).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 10 140091319777 76 ((140091319777-1)/536699)≠1 by decide +kernel) ((residue (a:=10) (by decide) (by decide)).mp h)

private theorem pr46931635677864055013377 : Nat.Prime 46931635677864055013377 := by
  apply lucas_primality 46931635677864055013377 (5:ZMod 46931635677864055013377)
  · exact (residue (a:=5) (by decide) (by decide)).mpr (by decide +kernel)
  · intro q hq d
    rw [show 46931635677864055013377-1=(((2^33)*((3^1)*((13^1)*((140091319777^1))))) : ℕ) by decide] at d
    simp only [Nat.Prime.dvd_mul hq] at d
    rcases d with d|d|d|d
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr2).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 5 46931635677864055013377 76 ((46931635677864055013377-1)/2)≠1 by decide +kernel) ((residue (a:=5) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr3).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 5 46931635677864055013377 76 ((46931635677864055013377-1)/3)≠1 by decide +kernel) ((residue (a:=5) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr13).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 5 46931635677864055013377 76 ((46931635677864055013377-1)/13)≠1 by decide +kernel) ((residue (a:=5) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr140091319777).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 5 46931635677864055013377 76 ((46931635677864055013377-1)/140091319777)≠1 by decide +kernel) ((residue (a:=5) (by decide) (by decide)).mp h)

private theorem pr7 : Nat.Prime 7 := by norm_num

private theorem root_dvd {q e : ℕ} (one : 1 < q) (small : 2^e < 2^76)
    (rem : HalfForest.powResidue 2 q 76 (2^e) + 1 = q) : q ∣ 2^(2^e)+1 := by
  rw [HalfForest.powResidue_eq _ _ _ _ small] at rem
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod]
  rw [Nat.mod_eq_of_lt one,rem,Nat.mod_self]

/-- Height 31 forces a forbidden residual prime for every odd multiplier. -/
theorem excluded_heights {n e v : ℕ} (hn : RegisteredNumber n) (odd : Odd v)
    (form : padicValNat 2 n=2^e*v) : e ∉ ({31}:Finset ℕ) := by
  intro hit
  obtain ⟨pr,abs,bal⟩ := registered_support_balance hn.1 hn.2.1 hn.2.2.1
  have div := seed_div odd form
  have root (q : ℕ) (hp : q.Prime) (ne : q≠3) (dv : q∣2^(2^e)+1) : q∈residualSupport n :=
    (seed_root_position hn (q:=q) (mem_erase.mpr ⟨ne,Nat.mem_primeFactors.mpr ⟨hp,dv.trans div,by positivity⟩⟩)).1
  have edge := (residual_edges pr (fun h => abs 3 h (by decide)) bal).1
  simp only [mem_insert,mem_singleton] at hit
  rcases hit with rfl
  · have m0 := root 46931635677864055013377 pr46931635677864055013377 (by decide) (root_dvd (by decide) (by decide) (by decide +kernel))
    have m1 := edge 7 pr7 (by decide) (by decide) 46931635677864055013377 m0 (by decide)
    exact abs 7 m1 (by decide)

end FermatHeight31
end Erdos1052SeedBudget
