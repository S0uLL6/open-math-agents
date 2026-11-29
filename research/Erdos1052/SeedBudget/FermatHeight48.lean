import SeedBudget.HalfCertificate
import Mathlib.NumberTheory.LucasPrimality

namespace Erdos1052SeedBudget
namespace FermatHeight48
open Finset
set_option maxRecDepth 16384

private theorem residue {a p k : ℕ} (h : k<2^91) (large : 1<p) :
    (a:ZMod p)^k=1 ↔ HalfForest.powResidue a p 91 k=1 := by
  rw [HalfForest.powResidue_eq _ _ _ _ h, ←Nat.cast_pow]
  simpa [Nat.mod_eq_of_lt large] using ZMod.natCast_eq_natCast_iff' (a^k) 1 p

private theorem pr2 : Nat.Prime 2 := by norm_num

private theorem pr3 : Nat.Prime 3 := by norm_num

private theorem pr2531 : Nat.Prime 2531 := by norm_num

private theorem pr13 : Nat.Prime 13 := by norm_num

private theorem pr167 : Nat.Prime 167 := by norm_num

private theorem pr281778433 : Nat.Prime 281778433 := by
  apply lucas_primality 281778433 (5:ZMod 281778433)
  · exact (residue (a:=5) (by decide) (by decide)).mpr (by decide +kernel)
  · intro q hq d
    rw [show 281778433-1=(((2^8)*((3^1)*((13^3)*((167^1))))) : ℕ) by decide] at d
    simp only [Nat.Prime.dvd_mul hq] at d
    rcases d with d|d|d|d
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr2).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 5 281778433 91 ((281778433-1)/2)≠1 by decide +kernel) ((residue (a:=5) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr3).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 5 281778433 91 ((281778433-1)/3)≠1 by decide +kernel) ((residue (a:=5) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr13).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 5 281778433 91 ((281778433-1)/13)≠1 by decide +kernel) ((residue (a:=5) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr167).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 5 281778433 91 ((281778433-1)/167)≠1 by decide +kernel) ((residue (a:=5) (by decide) (by decide)).mp h)

private theorem pr2408911986953445595315961857 : Nat.Prime 2408911986953445595315961857 := by
  apply lucas_primality 2408911986953445595315961857 (11:ZMod 2408911986953445595315961857)
  · exact (residue (a:=11) (by decide) (by decide)).mpr (by decide +kernel)
  · intro q hq d
    rw [show 2408911986953445595315961857-1=(((2^50)*((3^1)*((2531^1)*((281778433^1))))) : ℕ) by decide] at d
    simp only [Nat.Prime.dvd_mul hq] at d
    rcases d with d|d|d|d
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr2).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 11 2408911986953445595315961857 91 ((2408911986953445595315961857-1)/2)≠1 by decide +kernel) ((residue (a:=11) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr3).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 11 2408911986953445595315961857 91 ((2408911986953445595315961857-1)/3)≠1 by decide +kernel) ((residue (a:=11) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr2531).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 11 2408911986953445595315961857 91 ((2408911986953445595315961857-1)/2531)≠1 by decide +kernel) ((residue (a:=11) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr281778433).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 11 2408911986953445595315961857 91 ((2408911986953445595315961857-1)/281778433)≠1 by decide +kernel) ((residue (a:=11) (by decide) (by decide)).mp h)

private theorem pr1204455993476722797657980929 : Nat.Prime 1204455993476722797657980929 := by
  apply lucas_primality 1204455993476722797657980929 (7:ZMod 1204455993476722797657980929)
  · exact (residue (a:=7) (by decide) (by decide)).mpr (by decide +kernel)
  · intro q hq d
    rw [show 1204455993476722797657980929-1=(((2^49)*((3^1)*((2531^1)*((281778433^1))))) : ℕ) by decide] at d
    simp only [Nat.Prime.dvd_mul hq] at d
    rcases d with d|d|d|d
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr2).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 7 1204455993476722797657980929 91 ((1204455993476722797657980929-1)/2)≠1 by decide +kernel) ((residue (a:=7) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr3).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 7 1204455993476722797657980929 91 ((1204455993476722797657980929-1)/3)≠1 by decide +kernel) ((residue (a:=7) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr2531).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 7 1204455993476722797657980929 91 ((1204455993476722797657980929-1)/2531)≠1 by decide +kernel) ((residue (a:=7) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr281778433).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 7 1204455993476722797657980929 91 ((1204455993476722797657980929-1)/281778433)≠1 by decide +kernel) ((residue (a:=7) (by decide) (by decide)).mp h)

private theorem pr5 : Nat.Prime 5 := by norm_num

private theorem root_dvd {q e : ℕ} (one : 1 < q) (small : 2^e < 2^91)
    (rem : HalfForest.powResidue 2 q 91 (2^e) + 1 = q) : q ∣ 2^(2^e)+1 := by
  rw [HalfForest.powResidue_eq _ _ _ _ small] at rem
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod]
  rw [Nat.mod_eq_of_lt one,rem,Nat.mod_self]

/-- Height 48 forces a forbidden residual prime for every odd multiplier. -/
theorem excluded_heights {n e v : ℕ} (hn : RegisteredNumber n) (odd : Odd v)
    (form : padicValNat 2 n=2^e*v) : e ∉ ({48}:Finset ℕ) := by
  intro hit
  obtain ⟨pr,abs,bal⟩ := registered_support_balance hn.1 hn.2.1 hn.2.2.1
  have div := seed_div odd form
  have root (q : ℕ) (hp : q.Prime) (ne : q≠3) (dv : q∣2^(2^e)+1) : q∈residualSupport n :=
    (seed_root_position hn (q:=q) (mem_erase.mpr ⟨ne,Nat.mem_primeFactors.mpr ⟨hp,dv.trans div,by positivity⟩⟩)).1
  have edge := (residual_edges pr (fun h => abs 3 h (by decide)) bal).1
  simp only [mem_insert,mem_singleton] at hit
  rcases hit with rfl
  · have m0 := root 2408911986953445595315961857 pr2408911986953445595315961857 (by decide) (root_dvd (by decide) (by decide) (by decide +kernel))
    have m1 := edge 1204455993476722797657980929 pr1204455993476722797657980929 (by decide) (by decide) 2408911986953445595315961857 m0 (by decide)
    have m2 := edge 5 pr5 (by decide) (by decide) 1204455993476722797657980929 m1 (by decide)
    exact abs 5 m2 (by decide)

end FermatHeight48
end Erdos1052SeedBudget
