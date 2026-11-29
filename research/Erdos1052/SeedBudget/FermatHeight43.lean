import SeedBudget.HalfCertificate
import Mathlib.NumberTheory.LucasPrimality

namespace Erdos1052SeedBudget
namespace FermatHeight43
open Finset
set_option maxRecDepth 16384

private theorem residue {a p k : ℕ} (h : k<2^83) (large : 1<p) :
    (a:ZMod p)^k=1 ↔ HalfForest.powResidue a p 83 k=1 := by
  rw [HalfForest.powResidue_eq _ _ _ _ h, ←Nat.cast_pow]
  simpa [Nat.mod_eq_of_lt large] using ZMod.natCast_eq_natCast_iff' (a^k) 1 p

private theorem pr2 : Nat.Prime 2 := by norm_num

private theorem pr3 : Nat.Prime 3 := by norm_num

private theorem pr5 : Nat.Prime 5 := by norm_num

private theorem pr11 : Nat.Prime 11 := by norm_num

private theorem pr109 : Nat.Prime 109 := by norm_num

private theorem pr2887 : Nat.Prime 2887 := by norm_num

private theorem pr5034929 : Nat.Prime 5034929 := by
  apply lucas_primality 5034929 (6:ZMod 5034929)
  · exact (residue (a:=6) (by decide) (by decide)).mpr (by decide +kernel)
  · intro q hq d
    rw [show 5034929-1=(((2^4)*((109^1)*((2887^1)))) : ℕ) by decide] at d
    simp only [Nat.Prime.dvd_mul hq] at d
    rcases d with d|d|d
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr2).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 6 5034929 83 ((5034929-1)/2)≠1 by decide +kernel) ((residue (a:=6) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr109).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 6 5034929 83 ((5034929-1)/109)≠1 by decide +kernel) ((residue (a:=6) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr2887).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 6 5034929 83 ((5034929-1)/2887)≠1 by decide +kernel) ((residue (a:=6) (by decide) (by decide)).mp h)

private theorem pr161117729 : Nat.Prime 161117729 := by
  apply lucas_primality 161117729 (3:ZMod 161117729)
  · exact (residue (a:=3) (by decide) (by decide)).mpr (by decide +kernel)
  · intro q hq d
    rw [show 161117729-1=(((2^5)*((5034929^1))) : ℕ) by decide] at d
    simp only [Nat.Prime.dvd_mul hq] at d
    rcases d with d|d
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr2).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 3 161117729 83 ((161117729-1)/2)≠1 by decide +kernel) ((residue (a:=3) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr5034929).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 3 161117729 83 ((161117729-1)/5034929)≠1 by decide +kernel) ((residue (a:=3) (by decide) (by decide)).mp h)

private theorem pr1288941833 : Nat.Prime 1288941833 := by
  apply lucas_primality 1288941833 (3:ZMod 1288941833)
  · exact (residue (a:=3) (by decide) (by decide)).mpr (by decide +kernel)
  · intro q hq d
    rw [show 1288941833-1=(((2^3)*((161117729^1))) : ℕ) by decide] at d
    simp only [Nat.Prime.dvd_mul hq] at d
    rcases d with d|d
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr2).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 3 1288941833 83 ((1288941833-1)/2)≠1 by decide +kernel) ((residue (a:=3) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr161117729).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 3 1288941833 83 ((1288941833-1)/161117729)≠1 by decide +kernel) ((residue (a:=3) (by decide) (by decide)).mp h)

private theorem pr7482850493766970889994241 : Nat.Prime 7482850493766970889994241 := by
  apply lucas_primality 7482850493766970889994241 (21:ZMod 7482850493766970889994241)
  · exact (residue (a:=21) (by decide) (by decide)).mpr (by decide +kernel)
  · intro q hq d
    rw [show 7482850493766970889994241-1=(((2^45)*((3^1)*((5^1)*((11^1)*((1288941833^1)))))) : ℕ) by decide] at d
    simp only [Nat.Prime.dvd_mul hq] at d
    rcases d with d|d|d|d|d
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr2).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 21 7482850493766970889994241 83 ((7482850493766970889994241-1)/2)≠1 by decide +kernel) ((residue (a:=21) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr3).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 21 7482850493766970889994241 83 ((7482850493766970889994241-1)/3)≠1 by decide +kernel) ((residue (a:=21) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr5).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 21 7482850493766970889994241 83 ((7482850493766970889994241-1)/5)≠1 by decide +kernel) ((residue (a:=21) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr11).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 21 7482850493766970889994241 83 ((7482850493766970889994241-1)/11)≠1 by decide +kernel) ((residue (a:=21) (by decide) (by decide)).mp h)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr1288941833).mp (hq.dvd_of_dvd_pow d)
      subst q
      exact fun h => (show HalfForest.powResidue 21 7482850493766970889994241 83 ((7482850493766970889994241-1)/1288941833)≠1 by decide +kernel) ((residue (a:=21) (by decide) (by decide)).mp h)

private theorem pr43 : Nat.Prime 43 := by norm_num

private theorem root_dvd {q e : ℕ} (one : 1 < q) (small : 2^e < 2^83)
    (rem : HalfForest.powResidue 2 q 83 (2^e) + 1 = q) : q ∣ 2^(2^e)+1 := by
  rw [HalfForest.powResidue_eq _ _ _ _ small] at rem
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod]
  rw [Nat.mod_eq_of_lt one,rem,Nat.mod_self]

/-- Height 43 forces a forbidden residual prime for every odd multiplier. -/
theorem excluded_heights {n e v : ℕ} (hn : RegisteredNumber n) (odd : Odd v)
    (form : padicValNat 2 n=2^e*v) : e ∉ ({43}:Finset ℕ) := by
  intro hit
  obtain ⟨pr,abs,bal⟩ := registered_support_balance hn.1 hn.2.1 hn.2.2.1
  have div := seed_div odd form
  have root (q : ℕ) (hp : q.Prime) (ne : q≠3) (dv : q∣2^(2^e)+1) : q∈residualSupport n :=
    (seed_root_position hn (q:=q) (mem_erase.mpr ⟨ne,Nat.mem_primeFactors.mpr ⟨hp,dv.trans div,by positivity⟩⟩)).1
  have edge := (residual_edges pr (fun h => abs 3 h (by decide)) bal).1
  simp only [mem_insert,mem_singleton] at hit
  rcases hit with rfl
  · have m0 := root 7482850493766970889994241 pr7482850493766970889994241 (by decide) (root_dvd (by decide) (by decide) (by decide +kernel))
    have m1 := edge 43 pr43 (by decide) (by decide) 7482850493766970889994241 m0 (by decide)
    have m2 := edge 11 pr11 (by decide) (by decide) 43 m1 (by decide)
    exact abs 11 m2 (by decide)

end FermatHeight43
end Erdos1052SeedBudget
