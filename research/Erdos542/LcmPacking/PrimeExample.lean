module
public import PrimeTotals

public section
open Finset
namespace Erdos542Packing.PrimeExample
open PrimeSieve BandScores ParityStrip

@[expose] def primeSet : Finset ℕ := (Ico 1001 100001).filter keep

theorem members_prime {a : ℕ} (ha : a∈primeSet) : a.Prime := by
  obtain ⟨m,good⟩ := mem_filter.mp ha
  have bd := mem_Ico.mp m
  by_contra composite
  have q := Nat.minFac_prime (by omega : a≠1)
  have sq := Nat.minFac_sq_le_self (by omega : 0<a) composite
  have small : a.minFac≤316 := by
    by_contra! big
    have c := Nat.mul_self_le_mul_self (show 317≤a.minFac by omega)
    rw [pow_two] at sq
    omega
  have fact := Nat.dvd_factorial q.pos small
  have d := Nat.dvd_gcd (Nat.minFac_dvd a) fact
  change a.gcd (Nat.factorial 316)=1 at good
  rw [good] at d
  have one := Nat.le_of_dvd (by decide : 0<1) d
  have two := q.two_le
  omega

/-- All members of the example are odd primes greater than sqrt(n), have quotient at least ten,
and satisfy the registered pairwise least-common-multiple condition. -/
theorem prime_admissible :
    primeSet ⊆ Icc 1 1000000 ∧
      (∀ a∈primeSet, 1000000<a*a ∧ a%2=1 ∧ 10≤1000000/a) ∧
      ∀ a∈primeSet, ∀ b∈primeSet, a≠b → 1000000<a.lcm b := by
  have bounds {a} (h : a∈primeSet) : 1001≤a ∧ a<100001 := mem_Ico.mp (mem_filter.mp h).1
  constructor
  · intro a h
    have ab := bounds h
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  constructor
  · intro a h
    have bd := bounds h
    have sq := Nat.mul_self_le_mul_self bd.1
    have par := (members_prime h).eq_two_or_odd
    exact ⟨by omega,by omega,(Nat.le_div_iff_mul_le (by omega : 0<a)).mpr (by omega)⟩
  · intro a ha b hb diff
    rw [((Nat.coprime_primes (members_prime ha) (members_prime hb)).mpr diff).lcm_eq_mul]
    have p := Nat.mul_le_mul (bounds ha).1 (bounds hb).1
    omega

theorem many_high_levels : 7≤(high 1000000 primeSet).card := by
  let P : Finset ℕ := {1009,1013,1019,1021,1031,1033,1039}
  have witnesses : ∀ p∈P, 1001≤p ∧ p<100001 ∧ keep p := by decide +kernel
  have incl : P.image (fun p => 1000000/p) ⊆ high 1000000 primeSet := by
    intro j hj
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hj
    obtain ⟨lo,up,g⟩ := witnesses p hp
    have mem : p∈primeSet := mem_filter.mpr ⟨mem_Ico.mpr ⟨lo,up⟩,g⟩
    have info := prime_admissible.2.1 p mem
    exact mem_filter.mpr ⟨mem_image_of_mem (fun p => 1000000/p)
      (mem_filter.mpr ⟨mem,info.2.1⟩),by omega⟩
  exact (show 7≤(P.image (fun p => 1000000/p)).card by decide +kernel).trans (card_le_card incl)

private theorem decode (B : Finset ℕ) : (∑ a∈B,score a) =
    100000*(∑ a∈B.filter keep,10000000/a)+(B.filter keep).card := by
  calc
    _ = ∑ a∈B.filter keep, (100000*(10000000/a)+1) := (sum_filter ..).symm
    _ = _ := by rw [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul,mul_one,Nat.cast_id]

private theorem unpack (B : Finset ℕ) (size : B.card≤99000)
    (value : (∑ a∈B, score a)=506721309424) :
    (B.filter keep).card=9424 ∧ (∑ a∈B.filter keep,10000000/a)=5067213 := by
  have h := (decode B).symm.trans value
  have card := (card_le_card (filter_subset keep B)).trans size
  omega

theorem prime_totals :
    primeSet.card=9424 ∧ (∑ a∈primeSet,10000000/a)=5067213 := by
  unfold primeSet
  apply unpack (Ico 1001 100001)
  · rw [Nat.card_Ico]
  · have interval : accumulate 1001 99000 = ∑ a∈Ico 1001 100001, score a := by
      simpa only [show 1001+99000=100001 by decide] using interval_score 1001 99000
    exact interval.symm.trans checked_score

/-- The previously necessary odd mass is compatible with full admissibility even if every
denominator lies in a high quotient class. The integer sieve also puts the true mass below 0.508. -/
theorem high_prime_mass :
    (1/2:ℚ)<∑ a∈primeSet, (1:ℚ)/a ∧ (∑ a∈primeSet,(1:ℚ)/a)<127/250 := by
  obtain ⟨count,total⟩ := prime_totals
  have t : (∑ a∈primeSet,((10000000/a:ℕ):ℚ))=5067213 := by exact_mod_cast total
  have c : (primeSet.card:ℚ)=9424 := by exact_mod_cast count
  have lower : (∑ a∈primeSet,((10000000/a:ℕ):ℚ)) ≤ (10000000:ℚ)*(∑ a∈primeSet, (1:ℚ)/a) := by
    rw [mul_sum]
    apply sum_le_sum
    intro a h
    rw [mul_one_div]
    apply (le_div_iff₀ (by exact_mod_cast (members_prime h).pos : 0<(a:ℚ))).mpr
    exact_mod_cast Nat.div_mul_le_self 10000000 a
  have upper : (10000000:ℚ)*(∑ a∈primeSet, (1:ℚ)/a) ≤
      (∑ a∈primeSet,((10000000/a:ℕ):ℚ))+primeSet.card := by
    rw [mul_sum,show (primeSet.card:ℚ)=∑ _∈primeSet,(1:ℚ) by simp,←sum_add_distrib]
    apply sum_le_sum
    intro a h
    rw [mul_one_div]
    have p := (members_prime h).pos
    apply (div_le_iff₀ (by exact_mod_cast p : 0<(a:ℚ))).mpr
    have u := (Nat.lt_mul_div_succ 10000000 p).le
    rw [Nat.mul_comm] at u
    exact_mod_cast u
  constructor <;> linarith

#print axioms prime_admissible
#print axioms many_high_levels
#print axioms prime_totals
#print axioms high_prime_mass

end Erdos542Packing.PrimeExample
