import SeedBudget.HalfCertificate
import Mathlib.NumberTheory.LucasPrimality

namespace Erdos1052SeedBudget
namespace FermatHeight64
open Finset
set_option maxRecDepth 16384

private theorem residue {a p k : ℕ} (h : k<2^92) (large : 1<p) :
    (a:ZMod p)^k=1 ↔ HalfForest.powResidue a p 92 k=1 := by
  rw [HalfForest.powResidue_eq _ _ _ _ h, ←Nat.cast_pow]
  simpa [Nat.mod_eq_of_lt large] using ZMod.natCast_eq_natCast_iff' (a^k) 1 p

private theorem pr2 : Nat.Prime 2 := by norm_num

private theorem pr3 : Nat.Prime 3 := by norm_num

private theorem pr179 : Nat.Prime 179 := by norm_num

private theorem pr1847 : Nat.Prime 1847 := by norm_num

private theorem pr33247 : Nat.Prime 33247 := by
  apply lucas_primality 33247 (5:ZMod 33247)
  · exact (residue (a:=5) (by decide) (by decide)).mpr (by decide +kernel)
  · intro q hq d
    rw [show 33247-1=(((2^1)*((3^2)*((1847^1)))) : ℕ) by decide] at d
    simp only [Nat.Prime.dvd_mul hq] at d
    rcases d with d|d|d
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr2).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 5 33247 92 ((33247-1)/2)≠1 by decide +kernel) ((residue (a:=5) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr3).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 5 33247 92 ((33247-1)/3)≠1 by decide +kernel) ((residue (a:=5) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr1847).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 5 33247 92 ((33247-1)/1847)≠1 by decide +kernel) ((residue (a:=5) (by decide) (by decide)).mp h)

private theorem pr2634732075339197803231444993 : Nat.Prime 2634732075339197803231444993 := by
  apply lucas_primality 2634732075339197803231444993 (11:ZMod 2634732075339197803231444993)
  · exact (residue (a:=11) (by decide) (by decide)).mpr (by decide +kernel)
  · intro q hq d
    rw [show 2634732075339197803231444993-1=(((2^67)*((3^1)*((179^1)*((33247^1))))) : ℕ) by decide] at d
    simp only [Nat.Prime.dvd_mul hq] at d
    rcases d with d|d|d|d
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr2).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 11 2634732075339197803231444993 92 ((2634732075339197803231444993-1)/2)≠1 by decide +kernel) ((residue (a:=11) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr3).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 11 2634732075339197803231444993 92 ((2634732075339197803231444993-1)/3)≠1 by decide +kernel) ((residue (a:=11) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr179).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 11 2634732075339197803231444993 92 ((2634732075339197803231444993-1)/179)≠1 by decide +kernel) ((residue (a:=11) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr33247).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 11 2634732075339197803231444993 92 ((2634732075339197803231444993-1)/33247)≠1 by decide +kernel) ((residue (a:=11) (by decide) (by decide)).mp h)

private theorem pr7 : Nat.Prime 7 := by norm_num

private theorem root_dvd {q e : ℕ} (one : 1 < q) (small : 2^e < 2^92)
    (rem : HalfForest.powResidue 2 q 92 (2^e) + 1 = q) : q ∣ 2^(2^e)+1 := by
  rw [HalfForest.powResidue_eq _ _ _ _ small] at rem
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod]
  rw [Nat.mod_eq_of_lt one,rem,Nat.mod_self]

/-- Height 64 forces a forbidden residual prime for every odd multiplier. -/
theorem excluded_heights {n e v : ℕ} (hn : RegisteredNumber n) (odd : Odd v)
    (form : padicValNat 2 n=2^e*v) : e ∉ ({64}:Finset ℕ) := by
  intro hit
  obtain ⟨pr,abs,bal⟩ := registered_support_balance hn.1 hn.2.1 hn.2.2.1
  have div := seed_div odd form
  have root (q : ℕ) (hp : q.Prime) (ne : q≠3) (dv : q∣2^(2^e)+1) : q∈residualSupport n :=
    (seed_root_position hn (q:=q) (mem_erase.mpr ⟨ne,Nat.mem_primeFactors.mpr ⟨hp,dv.trans div,by positivity⟩⟩)).1
  have edge := (residual_edges pr (fun h => abs 3 h (by decide)) bal).1
  simp only [mem_insert,mem_singleton] at hit
  rcases hit with rfl
  · have m0 := root 2634732075339197803231444993 pr2634732075339197803231444993 (by decide) (root_dvd (by decide) (by decide) (by decide +kernel))
    have m1 := edge 7 pr7 (by decide) (by decide) 2634732075339197803231444993 m0 (by decide)
    exact abs 7 m1 (by decide)

end FermatHeight64
end Erdos1052SeedBudget
