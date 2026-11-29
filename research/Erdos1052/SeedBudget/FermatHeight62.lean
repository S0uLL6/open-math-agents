import SeedBudget.HalfCertificate
import Mathlib.NumberTheory.LucasPrimality

namespace Erdos1052SeedBudget
namespace FermatHeight62
open Finset
set_option maxRecDepth 16384

private theorem residue {a p k : ℕ} (h : k<2^74) (large : 1<p) :
    (a:ZMod p)^k=1 ↔ HalfForest.powResidue a p 74 k=1 := by
  rw [HalfForest.powResidue_eq _ _ _ _ h, ←Nat.cast_pow]
  simpa [Nat.mod_eq_of_lt large] using ZMod.natCast_eq_natCast_iff' (a^k) 1 p

private theorem pr2 : Nat.Prime 2 := by norm_num

private theorem pr17 : Nat.Prime 17 := by norm_num

private theorem pr41 : Nat.Prime 41 := by norm_num

private theorem pr12857380619375557476353 : Nat.Prime 12857380619375557476353 := by
  apply lucas_primality 12857380619375557476353 (3:ZMod 12857380619375557476353)
  · exact (residue (a:=3) (by decide) (by decide)).mpr (by decide +kernel)
  · intro q hq d
    rw [show 12857380619375557476353-1=(((2 ^ 64)*((17 ^ 1)*((41 ^ 1)))) : ℕ) by decide] at d
    simp only [Nat.Prime.dvd_mul hq] at d
    rcases d with d|d|d
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr2).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 3 12857380619375557476353 74 ((12857380619375557476353-1)/2)≠1 by decide +kernel) ((residue (a:=3) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr17).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 3 12857380619375557476353 74 ((12857380619375557476353-1)/17)≠1 by decide +kernel) ((residue (a:=3) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr41).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 3 12857380619375557476353 74 ((12857380619375557476353-1)/41)≠1 by decide +kernel) ((residue (a:=3) (by decide) (by decide)).mp h)

private theorem pr11 : Nat.Prime 11 := by norm_num

private theorem root_dvd {q e : ℕ} (one : 1 < q) (small : 2^e < 2^74)
    (rem : HalfForest.powResidue 2 q 74 (2^e) + 1 = q) : q ∣ 2^(2^e)+1 := by
  rw [HalfForest.powResidue_eq _ _ _ _ small] at rem
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod]
  rw [Nat.mod_eq_of_lt one,rem,Nat.mod_self]

/-- Height 62 forces a forbidden residual prime for every odd multiplier. -/
theorem excluded_heights {n e v : ℕ} (hn : RegisteredNumber n) (odd : Odd v)
    (form : padicValNat 2 n=2^e*v) : e ∉ ({62}:Finset ℕ) := by
  intro hit
  obtain ⟨pr,abs,bal⟩ := registered_support_balance hn.1 hn.2.1 hn.2.2.1
  have div := seed_div odd form
  have root (q : ℕ) (hp : q.Prime) (ne : q≠3) (dv : q∣2^(2^e)+1) : q∈residualSupport n :=
    (seed_root_position hn (q:=q) (mem_erase.mpr ⟨ne,Nat.mem_primeFactors.mpr ⟨hp,dv.trans div,by positivity⟩⟩)).1
  have edge := (residual_edges pr (fun h => abs 3 h (by decide)) bal).1
  simp only [mem_insert,mem_singleton] at hit
  rcases hit with rfl
  · have m0 := root 12857380619375557476353 pr12857380619375557476353 (by decide) (root_dvd (by decide) (by decide) (by decide +kernel))
    have m1 := edge 11 pr11 (by decide) (by decide) 12857380619375557476353 m0 (by decide)
    exact abs 11 m1 (by decide)

end FermatHeight62
end Erdos1052SeedBudget
