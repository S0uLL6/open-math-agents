module
public import FourthLayer
public import Mathlib.Data.Nat.Factorization.Basic

public section
open Finset
namespace Erdos542Packing.SixthLayer
open QuotientProfile JointLevels ParityStrip

theorem sixth_gain {n a : ℕ} (ap : 0<a) (q : n/a=6) :
    (1:ℚ)/a-charge n a = (if a%2=0 then (1/60:ℚ) else 13/60)/a := by
  by_cases even : a%2=0
  · let d := a/2
    have dp : 0<d := by dsimp [d]; omega
    have da : d*2=a := by dsimp [d]; omega
    have quo : n/d/2=6 := by rw [Nat.div_div_eq_div_mul, da, q]
    have band : stripMass (n/d)=11/30 := by
      rcases (by omega : n/d=12 ∨ n/d=13) with h|h <;> rw [h] <;> decide +kernel
    have dq : (d:ℚ)*2=a := by exact_mod_cast da
    have fold : (stripMass (n/d)/d)/2 = stripMass (n/d)/a := by rw [div_div,dq]
    rw [if_pos even,charge,reduced,if_pos even,fold,band,q,show top 6=37/60 by decide +kernel,
        ←add_div,←sub_div]
    norm_num
  · rw [if_neg even,odd_excess (by omega : a%2=1),q,show price 6=47/60 by decide +kernel]
    norm_num

/-- The positive quotient-six candidates within a single layer are separated. -/
theorem within_six {n a b : ℕ} (ap : 0<a) (bp : 0<b)
    (aq : n/a=6) (bq : n/b=6) (ne : a≠b) : n<a.lcm b := by
  by_contra! small
  have a6 := (Nat.le_div_iff_mul_le ap).mp (show 6≤n/a by omega)
  have b6 := (Nat.le_div_iff_mul_le bp).mp (show 6≤n/b by omega)
  have a7 := (Nat.div_lt_iff_lt_mul ap).mp (show n/a<7 by omega)
  have b7 := (Nat.div_lt_iff_lt_mul bp).mp (show n/b<7 by omega)
  obtain ⟨k,hk⟩ := Nat.dvd_lcm_left a b
  obtain ⟨l,hl⟩ := Nat.dvd_lcm_right a b
  have pos := Nat.lcm_pos ap bp
  have kl : k≤6 := (Nat.le_div_iff_mul_le ap).mpr (by rw [mul_comm]; omega) |>.trans_eq aq
  have ll : l≤6 := (Nat.le_div_iff_mul_le bp).mpr (by rw [mul_comm]; omega) |>.trans_eq bq
  have kp : 0<k := by by_contra! no; rw [show k=0 by omega,mul_zero] at hk; omega
  have lp : 0<l := by by_contra! no; rw [show l=0 by omega,mul_zero] at hl; omega
  interval_cases k <;> interval_cases l <;> omega

theorem conflict_three_six {n a r : ℕ} (ap : 0<a) (rp : 0<r)
    (aq : n/a=3) (rq : n/r=6) (odd : a%2=1) : r.lcm a≤n ↔ 5*r=3*a := by
  have a3 := (Nat.le_div_iff_mul_le ap).mp (show 3≤n/a by omega)
  have a4 := (Nat.div_lt_iff_lt_mul ap).mp (show n/a<4 by omega)
  have r6 := (Nat.le_div_iff_mul_le rp).mp (show 6≤n/r by omega)
  have r7 := (Nat.div_lt_iff_lt_mul rp).mp (show n/r<7 by omega)
  constructor
  · intro small
    obtain ⟨k,hk⟩ := Nat.dvd_lcm_left r a
    obtain ⟨l,hl⟩ := Nat.dvd_lcm_right r a
    have pos := Nat.lcm_pos rp ap
    have kl : k≤6 := (Nat.le_div_iff_mul_le rp).mpr (by rw [mul_comm]; omega) |>.trans_eq rq
    have ll : l≤3 := (Nat.le_div_iff_mul_le ap).mpr (by rw [mul_comm]; omega) |>.trans_eq aq
    have kp : 0<k := by by_contra! no; rw [show k=0 by omega,mul_zero] at hk; omega
    have lp : 0<l := by by_contra! no; rw [show l=0 by omega,mul_zero] at hl; omega
    interval_cases k <;> interval_cases l <;> omega
  · intro eq
    exact (Nat.le_of_dvd (by omega : 0<5*r)
      (Nat.lcm_dvd (dvd_mul_left r 5) (eq ▸ dvd_mul_left a 3))).trans (by omega)

theorem conflict_four_six {n a r : ℕ} (ap : 0<a) (rp : 0<r)
    (aq : n/a=4) (rq : n/r=6) : r.lcm a≤n ↔
      3*r=2*a ∨ 4*r=3*a ∨ 5*r=3*a ∨ 5*r=4*a := by
  have a4 := (Nat.le_div_iff_mul_le ap).mp (show 4≤n/a by omega)
  have a5 := (Nat.div_lt_iff_lt_mul ap).mp (show n/a<5 by omega)
  have r6 := (Nat.le_div_iff_mul_le rp).mp (show 6≤n/r by omega)
  have r7 := (Nat.div_lt_iff_lt_mul rp).mp (show n/r<7 by omega)
  constructor
  · intro small
    obtain ⟨k,hk⟩ := Nat.dvd_lcm_left r a
    obtain ⟨l,hl⟩ := Nat.dvd_lcm_right r a
    have pos := Nat.lcm_pos rp ap
    have kl : k≤6 := (Nat.le_div_iff_mul_le rp).mpr (by rw [mul_comm]; omega) |>.trans_eq rq
    have ll : l≤4 := (Nat.le_div_iff_mul_le ap).mpr (by rw [mul_comm]; omega) |>.trans_eq aq
    have kp : 0<k := by by_contra! no; rw [show k=0 by omega,mul_zero] at hk; omega
    have lp : 0<l := by by_contra! no; rw [show l=0 by omega,mul_zero] at hl; omega
    interval_cases k <;> interval_cases l <;> omega
  · rintro (eq|eq|eq|eq)
    · exact (Nat.le_of_dvd (by omega : 0<3*r)
        (Nat.lcm_dvd (dvd_mul_left r 3) (eq ▸ dvd_mul_left a 2))).trans (by omega)
    · exact (Nat.le_of_dvd (by omega : 0<4*r)
        (Nat.lcm_dvd (dvd_mul_left r 4) (eq ▸ dvd_mul_left a 3))).trans (by omega)
    · exact (Nat.le_of_dvd (by omega : 0<5*r)
        (Nat.lcm_dvd (dvd_mul_left r 5) (eq ▸ dvd_mul_left a 3))).trans (by omega)
    · exact (Nat.le_of_dvd (by omega : 0<5*r)
        (Nat.lcm_dvd (dvd_mul_left r 5) (eq ▸ dvd_mul_left a 4))).trans (by omega)

/-- Distinct prime-to-30 profiles never conflict in the first six quotient
classes. This partitions the finite optimization into independent fibers. -/
@[expose] def roughKey (a : ℕ) : ℕ →₀ ℕ := a.factorization.filter (fun p => 5<p)

theorem same_rough_of_conflict {n a b : ℕ} (ap : 0<a) (bp : 0<b)
    (ash : n<7*a) (bsh : n<7*b) (conflict : a.lcm b≤n) :
    roughKey a=roughKey b := by
  obtain ⟨k,hk⟩ := Nat.dvd_lcm_left a b
  obtain ⟨l,hl⟩ := Nat.dvd_lcm_right a b
  have pos := Nat.lcm_pos ap bp
  have kl : k≤6 := by
    by_contra! seven
    have bound := Nat.mul_le_mul_left a seven
    rw [Nat.mul_comm a 7, ←hk] at bound
    omega
  have ll : l≤6 := by
    by_contra! seven
    have bound := Nat.mul_le_mul_left b seven
    rw [Nat.mul_comm b 7, ←hl] at bound
    omega
  have kp : k≠0 := by rintro rfl; simp at hk; omega
  have lp : l≠0 := by rintro rfl; simp at hl; omega
  have fac := congrArg Nat.factorization (hk.symm.trans hl)
  rw [Nat.factorization_mul ap.ne' kp, Nat.factorization_mul bp.ne' lp] at fac
  ext p
  by_cases large : 5<p
  · have zero {z : ℕ} (z6 : z≤6) : z.factorization p=0 := by
      by_cases big : z<p
      · exact Nat.factorization_eq_zero_of_lt big
      · have pp : p=6 := by omega
        simp [pp,Nat.factorization_eq_zero_of_not_prime,show ¬ Nat.Prime 6 by decide]
    have point := DFunLike.congr_fun fac p
    simpa [roughKey,Finsupp.filter_apply,large,zero kl,zero ll] using point
  · simp [roughKey,large]

/-- A positive sixth-quotient candidate can lose against two compatible
positive neighbors. The fourth-quotient greedy rule cannot extend unchanged. -/
theorem two_neighbors_win {d : ℕ} (dp : 0<d) (odd : d%2=1) :
    (3*d).lcm (4*d)≤18*d ∧ (3*d).lcm (5*d)≤18*d ∧ 18*d<(4*d).lcm (5*d) ∧
    0<(1:ℚ)/(3*d:ℕ)-charge (18*d) (3*d) ∧
    (1:ℚ)/(3*d:ℕ)-charge (18*d) (3*d) <
      ((1:ℚ)/(4*d:ℕ)-charge (18*d) (4*d))+((1:ℚ)/(5*d:ℕ)-charge (18*d) (5*d)) := by
  have q6 : (18*d)/(3*d)=6 := by
    apply Nat.div_eq_of_lt_le <;> omega
  have q4 : (18*d)/(4*d)=4 := by
    apply Nat.div_eq_of_lt_le <;> omega
  have q3 : (18*d)/(5*d)=3 := by
    apply Nat.div_eq_of_lt_le <;> omega
  refine ⟨(conflict_four_six (by omega) (by omega) q4 q6).mpr (Or.inr (Or.inl (by omega))),
    (conflict_three_six (by omega) (by omega) q3 q6 (by omega)).mpr (by omega),?_,?_,?_⟩
  · rw [Nat.lcm_mul_right,show Nat.lcm 4 5=20 by decide]
    omega
  · rw [sixth_gain (by omega) q6,if_neg (by omega)]
    positivity
  · rw [sixth_gain (by omega) q6,if_neg (by omega),FourthLayer.fourth_gain (by omega) q4,
      if_pos (Or.inr (by omega)),ThirdLayer.odd_gain q3 (by omega)]
    push_cast
    have pos : (0:ℚ)<d := by exact_mod_cast dp
    field_simp
    norm_num

#print axioms sixth_gain
#print axioms within_six
#print axioms conflict_three_six
#print axioms conflict_four_six
#print axioms same_rough_of_conflict
#print axioms two_neighbors_win
end Erdos542Packing.SixthLayer
