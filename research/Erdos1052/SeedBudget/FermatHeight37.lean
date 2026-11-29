import SeedBudget.HalfCertificate
import Mathlib.NumberTheory.LucasPrimality

namespace Erdos1052SeedBudget
namespace FermatHeight37
open Finset
set_option maxRecDepth 16384

private theorem residue {a p k : ℕ} (h : k<2^70) (large : 1<p) :
    (a:ZMod p)^k=1 ↔ HalfForest.powResidue a p 70 k=1 := by
  rw [HalfForest.powResidue_eq _ _ _ _ h, ←Nat.cast_pow]
  simpa [Nat.mod_eq_of_lt large] using ZMod.natCast_eq_natCast_iff' (a^k) 1 p

private theorem pr2 : Nat.Prime 2 := by norm_num

private theorem pr3 : Nat.Prime 3 := by norm_num

private theorem pr5 : Nat.Prime 5 := by norm_num

private theorem pr7 : Nat.Prime 7 := by norm_num

private theorem pr67 : Nat.Prime 67 := by norm_num

private theorem pr223 : Nat.Prime 223 := by norm_num

private theorem pr271 : Nat.Prime 271 := by norm_num

private theorem pr701179711390136401921 : Nat.Prime 701179711390136401921 := by
  apply lucas_primality 701179711390136401921 (37:ZMod 701179711390136401921)
  · exact (residue (a:=37) (by decide) (by decide)).mpr (by decide +kernel)
  · intro q hq d
    rw [show 701179711390136401921-1=(((2^39)*((3^2)*((5^1)*((7^1)*((67^1)*((223^1)*((271^1)))))))) : ℕ) by decide] at d
    simp only [Nat.Prime.dvd_mul hq] at d
    rcases d with d|d|d|d|d|d|d
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr2).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 37 701179711390136401921 70 ((701179711390136401921-1)/2)≠1 by decide +kernel) ((residue (a:=37) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr3).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 37 701179711390136401921 70 ((701179711390136401921-1)/3)≠1 by decide +kernel) ((residue (a:=37) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr5).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 37 701179711390136401921 70 ((701179711390136401921-1)/5)≠1 by decide +kernel) ((residue (a:=37) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr7).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 37 701179711390136401921 70 ((701179711390136401921-1)/7)≠1 by decide +kernel) ((residue (a:=37) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr67).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 37 701179711390136401921 70 ((701179711390136401921-1)/67)≠1 by decide +kernel) ((residue (a:=37) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr223).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 37 701179711390136401921 70 ((701179711390136401921-1)/223)≠1 by decide +kernel) ((residue (a:=37) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr271).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 37 701179711390136401921 70 ((701179711390136401921-1)/271)≠1 by decide +kernel) ((residue (a:=37) (by decide) (by decide)).mp h)

private theorem pr11 : Nat.Prime 11 := by norm_num

private theorem pr43 : Nat.Prime 43 := by norm_num

private theorem pr139837 : Nat.Prime 139837 := by
  apply lucas_primality 139837 (2:ZMod 139837)
  · exact (residue (a:=2) (by decide) (by decide)).mpr (by decide +kernel)
  · intro q hq d
    rw [show 139837-1=(((2^2)*((3^1)*((43^1)*((271^1))))) : ℕ) by decide] at d
    simp only [Nat.Prime.dvd_mul hq] at d
    rcases d with d|d|d|d
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr2).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 2 139837 70 ((139837-1)/2)≠1 by decide +kernel) ((residue (a:=2) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr3).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 2 139837 70 ((139837-1)/3)≠1 by decide +kernel) ((residue (a:=2) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr43).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 2 139837 70 ((139837-1)/43)≠1 by decide +kernel) ((residue (a:=2) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr271).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 2 139837 70 ((139837-1)/271)≠1 by decide +kernel) ((residue (a:=2) (by decide) (by decide)).mp h)

private theorem pr21534899 : Nat.Prime 21534899 := by
  apply lucas_primality 21534899 (2:ZMod 21534899)
  · exact (residue (a:=2) (by decide) (by decide)).mpr (by decide +kernel)
  · intro q hq d
    rw [show 21534899-1=(((2^1)*((7^1)*((11^1)*((139837^1))))) : ℕ) by decide] at d
    simp only [Nat.Prime.dvd_mul hq] at d
    rcases d with d|d|d|d
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr2).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 2 21534899 70 ((21534899-1)/2)≠1 by decide +kernel) ((residue (a:=2) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr7).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 2 21534899 70 ((21534899-1)/7)≠1 by decide +kernel) ((residue (a:=2) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr11).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 2 21534899 70 ((21534899-1)/11)≠1 by decide +kernel) ((residue (a:=2) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr139837).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 2 21534899 70 ((21534899-1)/139837)≠1 by decide +kernel) ((residue (a:=2) (by decide) (by decide)).mp h)

private theorem pr43069799 : Nat.Prime 43069799 := by
  apply lucas_primality 43069799 (11:ZMod 43069799)
  · exact (residue (a:=11) (by decide) (by decide)).mpr (by decide +kernel)
  · intro q hq d
    rw [show 43069799-1=(((2^1)*((21534899^1))) : ℕ) by decide] at d
    simp only [Nat.Prime.dvd_mul hq] at d
    rcases d with d|d
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr2).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 11 43069799 70 ((43069799-1)/2)≠1 by decide +kernel) ((residue (a:=11) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr21534899).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 11 43069799 70 ((43069799-1)/21534899)≠1 by decide +kernel) ((residue (a:=11) (by decide) (by decide)).mp h)

private theorem root_dvd {q e : ℕ} (one : 1 < q) (small : 2^e < 2^70)
    (rem : HalfForest.powResidue 2 q 70 (2^e) + 1 = q) : q ∣ 2^(2^e)+1 := by
  rw [HalfForest.powResidue_eq _ _ _ _ small] at rem
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod]
  rw [Nat.mod_eq_of_lt one,rem,Nat.mod_self]

/-- Height 37 forces a forbidden residual prime for every odd multiplier. -/
theorem excluded_heights {n e v : ℕ} (hn : RegisteredNumber n) (odd : Odd v)
    (form : padicValNat 2 n=2^e*v) : e ∉ ({37}:Finset ℕ) := by
  intro hit
  obtain ⟨pr,abs,bal⟩ := registered_support_balance hn.1 hn.2.1 hn.2.2.1
  have div := seed_div odd form
  have root (q : ℕ) (hp : q.Prime) (ne : q≠3) (dv : q∣2^(2^e)+1) : q∈residualSupport n :=
    (seed_root_position hn (q:=q) (mem_erase.mpr ⟨ne,Nat.mem_primeFactors.mpr ⟨hp,dv.trans div,by positivity⟩⟩)).1
  have edge := (residual_edges pr (fun h => abs 3 h (by decide)) bal).1
  simp only [mem_insert,mem_singleton] at hit
  rcases hit with rfl
  · have m0 := root 701179711390136401921 pr701179711390136401921 (by decide) (root_dvd (by decide) (by decide) (by decide +kernel))
    have m1 := edge 43069799 pr43069799 (by decide) (by decide) 701179711390136401921 m0 (by decide)
    have m2 := edge 5 pr5 (by decide) (by decide) 43069799 m1 (by decide)
    exact abs 5 m2 (by decide)

end FermatHeight37
end Erdos1052SeedBudget
