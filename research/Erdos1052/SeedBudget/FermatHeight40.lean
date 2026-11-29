import SeedBudget.HalfCertificate
import Mathlib.NumberTheory.LucasPrimality

namespace Erdos1052SeedBudget
namespace FermatHeight40
open Finset
set_option maxRecDepth 16384

private theorem residue {a p k : ℕ} (h : k<2^99) (large : 1<p) :
    (a:ZMod p)^k=1 ↔ HalfForest.powResidue a p 99 k=1 := by
  rw [HalfForest.powResidue_eq _ _ _ _ h, ←Nat.cast_pow]
  simpa [Nat.mod_eq_of_lt large] using ZMod.natCast_eq_natCast_iff' (a^k) 1 p

private theorem pr2 : Nat.Prime 2 := by norm_num

private theorem pr3581 : Nat.Prime 3581 := by norm_num

private theorem pr13 : Nat.Prime 13 := by norm_num

private theorem pr151 : Nat.Prime 151 := by norm_num

private theorem pr877 : Nat.Prime 877 := by norm_num

private theorem pr1487 : Nat.Prime 1487 := by norm_num

private theorem pr2027 : Nat.Prime 2027 := by norm_num

private theorem pr20756044900397 : Nat.Prime 20756044900397 := by
  apply lucas_primality 20756044900397 (2:ZMod 20756044900397)
  · exact (residue (a:=2) (by decide) (by decide)).mpr (by decide +kernel)
  · intro q hq d
    rw [show 20756044900397-1=(((2^2)*((13^1)*((151^1)*((877^1)*((1487^1)*((2027^1))))))) : ℕ) by decide] at d
    simp only [Nat.Prime.dvd_mul hq] at d
    rcases d with d|d|d|d|d|d
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr2).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 2 20756044900397 99 ((20756044900397-1)/2)≠1 by decide +kernel) ((residue (a:=2) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr13).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 2 20756044900397 99 ((20756044900397-1)/13)≠1 by decide +kernel) ((residue (a:=2) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr151).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 2 20756044900397 99 ((20756044900397-1)/151)≠1 by decide +kernel) ((residue (a:=2) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr877).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 2 20756044900397 99 ((20756044900397-1)/877)≠1 by decide +kernel) ((residue (a:=2) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr1487).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 2 20756044900397 99 ((20756044900397-1)/1487)≠1 by decide +kernel) ((residue (a:=2) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr2027).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 2 20756044900397 99 ((20756044900397-1)/2027)≠1 by decide +kernel) ((residue (a:=2) (by decide) (by decide)).mp h)

private theorem pr326895348124320718380574179329 : Nat.Prime 326895348124320718380574179329 := by
  apply lucas_primality 326895348124320718380574179329 (3:ZMod 326895348124320718380574179329)
  · exact (residue (a:=3) (by decide) (by decide)).mpr (by decide +kernel)
  · intro q hq d
    rw [show 326895348124320718380574179329-1=(((2^42)*((3581^1)*((20756044900397^1)))) : ℕ) by decide] at d
    simp only [Nat.Prime.dvd_mul hq] at d
    rcases d with d|d|d
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr2).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 3 326895348124320718380574179329 99 ((326895348124320718380574179329-1)/2)≠1 by decide +kernel) ((residue (a:=3) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr3581).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 3 326895348124320718380574179329 99 ((326895348124320718380574179329-1)/3581)≠1 by decide +kernel) ((residue (a:=3) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr20756044900397).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 3 326895348124320718380574179329 99 ((326895348124320718380574179329-1)/20756044900397)≠1 by decide +kernel) ((residue (a:=3) (by decide) (by decide)).mp h)

private theorem pr5 : Nat.Prime 5 := by norm_num

private theorem root_dvd {q e : ℕ} (one : 1 < q) (small : 2^e < 2^99)
    (rem : HalfForest.powResidue 2 q 99 (2^e) + 1 = q) : q ∣ 2^(2^e)+1 := by
  rw [HalfForest.powResidue_eq _ _ _ _ small] at rem
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod]
  rw [Nat.mod_eq_of_lt one,rem,Nat.mod_self]

/-- Height 40 forces a forbidden residual prime for every odd multiplier. -/
theorem excluded_heights {n e v : ℕ} (hn : RegisteredNumber n) (odd : Odd v)
    (form : padicValNat 2 n=2^e*v) : e ∉ ({40}:Finset ℕ) := by
  intro hit
  obtain ⟨pr,abs,bal⟩ := registered_support_balance hn.1 hn.2.1 hn.2.2.1
  have div := seed_div odd form
  have root (q : ℕ) (hp : q.Prime) (ne : q≠3) (dv : q∣2^(2^e)+1) : q∈residualSupport n :=
    (seed_root_position hn (q:=q) (mem_erase.mpr ⟨ne,Nat.mem_primeFactors.mpr ⟨hp,dv.trans div,by positivity⟩⟩)).1
  have edge := (residual_edges pr (fun h => abs 3 h (by decide)) bal).1
  simp only [mem_insert,mem_singleton] at hit
  rcases hit with rfl
  · have m0 := root 326895348124320718380574179329 pr326895348124320718380574179329 (by decide) (root_dvd (by decide) (by decide) (by decide +kernel))
    have m1 := edge 5 pr5 (by decide) (by decide) 326895348124320718380574179329 m0 (by decide)
    exact abs 5 m1 (by decide)

end FermatHeight40
end Erdos1052SeedBudget
