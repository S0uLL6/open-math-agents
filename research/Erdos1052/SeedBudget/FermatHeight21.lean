import SeedBudget.HalfCertificate
import Mathlib.NumberTheory.LucasPrimality

namespace Erdos1052SeedBudget
namespace FermatHeight21
open Finset
set_option maxRecDepth 16384

private theorem residue {a p k : ℕ} (h : k<2^64) (large : 1<p) :
    (a:ZMod p)^k=1 ↔ HalfForest.powResidue a p 64 k=1 := by
  rw [HalfForest.powResidue_eq _ _ _ _ h, ←Nat.cast_pow]
  simpa [Nat.mod_eq_of_lt large] using ZMod.natCast_eq_natCast_iff' (a^k) 1 p

private theorem pr2 : Nat.Prime 2 := by norm_num

private theorem pr503 : Nat.Prime 503 := by norm_num

private theorem pr1063 : Nat.Prime 1063 := by norm_num

private theorem pr4485296422913 : Nat.Prime 4485296422913 := by
  apply lucas_primality 4485296422913 (3:ZMod 4485296422913)
  · exact (residue (a:=3) (by decide) (by decide)).mpr (by decide +kernel)
  · intro q hq d
    rw [show 4485296422913-1=(((2 ^ 23)*((503 ^ 1)*((1063 ^ 1)))) : ℕ) by decide] at d
    simp only [Nat.Prime.dvd_mul hq] at d
    rcases d with d|d|d
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr2).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 3 4485296422913 64 ((4485296422913-1)/2)≠1 by decide +kernel) ((residue (a:=3) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr503).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 3 4485296422913 64 ((4485296422913-1)/503)≠1 by decide +kernel) ((residue (a:=3) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr1063).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 3 4485296422913 64 ((4485296422913-1)/1063)≠1 by decide +kernel) ((residue (a:=3) (by decide) (by decide)).mp h)

private theorem pr7 : Nat.Prime 7 := by norm_num

private theorem pr107 : Nat.Prime 107 := by norm_num

private theorem pr10487 : Nat.Prime 10487 := by
  apply lucas_primality 10487 (5:ZMod 10487)
  · exact (residue (a:=5) (by decide) (by decide)).mpr (by decide +kernel)
  · intro q hq d
    rw [show 10487-1=(((2 ^ 1)*((7 ^ 2)*((107 ^ 1)))) : ℕ) by decide] at d
    simp only [Nat.Prime.dvd_mul hq] at d
    rcases d with d|d|d
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr2).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 5 10487 64 ((10487-1)/2)≠1 by decide +kernel) ((residue (a:=5) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr7).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 5 10487 64 ((10487-1)/7)≠1 by decide +kernel) ((residue (a:=5) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr107).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 5 10487 64 ((10487-1)/107)≠1 by decide +kernel) ((residue (a:=5) (by decide) (by decide)).mp h)

private theorem pr23 : Nat.Prime 23 := by norm_num

private theorem root_dvd {q e : ℕ} (one : 1 < q) (small : 2^e < 2^64)
    (rem : HalfForest.powResidue 2 q 64 (2^e) + 1 = q) : q ∣ 2^(2^e)+1 := by
  rw [HalfForest.powResidue_eq _ _ _ _ small] at rem
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod]
  rw [Nat.mod_eq_of_lt one,rem,Nat.mod_self]

/-- Height 21 forces a forbidden residual prime for every odd multiplier. -/
theorem excluded_heights {n e v : ℕ} (hn : RegisteredNumber n) (odd : Odd v)
    (form : padicValNat 2 n=2^e*v) : e ∉ ({21}:Finset ℕ) := by
  intro hit
  obtain ⟨pr,abs,bal⟩ := registered_support_balance hn.1 hn.2.1 hn.2.2.1
  have div := seed_div odd form
  have root (q : ℕ) (hp : q.Prime) (ne : q≠3) (dv : q∣2^(2^e)+1) : q∈residualSupport n :=
    (seed_root_position hn (q:=q) (mem_erase.mpr ⟨ne,Nat.mem_primeFactors.mpr ⟨hp,dv.trans div,by positivity⟩⟩)).1
  have edge := (residual_edges pr (fun h => abs 3 h (by decide)) bal).1
  simp only [mem_insert,mem_singleton] at hit
  rcases hit with rfl
  · have m0 := root 4485296422913 pr4485296422913 (by decide) (root_dvd (by decide) (by decide) (by decide +kernel))
    have m1 := edge 10487 pr10487 (by decide) (by decide) 4485296422913 m0 (by decide)
    have m2 := edge 23 pr23 (by decide) (by decide) 10487 m1 (by decide)
    exact abs 23 m2 (by decide)

end FermatHeight21
end Erdos1052SeedBudget
