module
public import EvenSwap

public section
open Finset
namespace Erdos542Packing.DoubleBlockers
open SixthOptimum VacantStrip EvenSwap

/-- The fourth-quotient replacement has a greater marginal than the even
tenth-quotient denominator. -/
theorem fourth_replacement_gain {n d : ℕ} (dp : 0<d) (odd : d%2=1)
    (lo : 21*d≤n) (hi : n<22*d) :
    n/(5*d)=4 ∧ gain n (2*d)<gain n (5*d) := by
  have q : n/(5*d)=4 := by
    apply Nat.div_eq_of_lt_le <;> omega
  refine ⟨q,(replacement_gain dp odd lo hi).2.trans ?_⟩
  have fourth : gain n (5*d)=(1/6:ℚ)/(5*d:ℕ) := by
    have h := FourthLayer.fourth_gain (n:=n) (a:=5*d) (by omega) q
    change gain n (5*d)=if (5*d)%2=1 ∨ 9*(5*d)≤2*n then (1/6:ℚ)*(1/(5*d:ℕ)) else _ at h
    rw [if_pos (Or.inl (by omega)),mul_one_div] at h
    exact h
  have third : gain n (7*d)=(1/6:ℚ)/(7*d:ℕ) := by
    have h := ThirdLayer.odd_gain (replacement_gain dp odd lo hi).1 (by omega)
    change gain n (7*d)=(1/6:ℚ)*(1/(7*d:ℕ)) at h
    rwa [mul_one_div] at h
  rw [fourth,third]
  push_cast
  have dq : (0:ℚ)<d := by exact_mod_cast dp
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
  linarith

/-- A blocker of the fourth-quotient replacement has common multiples
15d with the replacement and 30d with the even original. -/
theorem fourth_blocker_lcms {n d e : ℕ} (dp : 0<d) (ep : 0<e)
    (lo : 21*d≤n) (hi : n<22*d) (old : n<(2*d).lcm e)
    (block : (5*d).lcm e≤n) :
    (5*d).lcm e=15*d ∧ (2*d).lcm e=30*d := by
  obtain ⟨k,hk⟩ := Nat.dvd_lcm_left (5*d) e
  have pos := Nat.lcm_pos (by omega : 0<5*d) ep
  have kpos : 0<k := by by_contra! h; simp [show k=0 by omega] at hk; omega
  have ku : k≤4 := by
    by_contra! h
    have le := Nat.mul_le_mul_left (5*d) h
    rw [←hk] at le
    omega
  have three : k=3 := by
    by_contra h
    have ed : e∣20*d := by
      have ee := Nat.dvd_lcm_right (5*d) e
      interval_cases k
      · exact ee.trans (show (5*d).lcm e ∣ 20*d from ⟨4,by omega⟩)
      · exact ee.trans (show (5*d).lcm e ∣ 20*d from ⟨2,by omega⟩)
      · contradiction
      · exact ee.trans (show (5*d).lcm e ∣ 20*d from ⟨1,by omega⟩)
    have small : (2*d).lcm e≤20*d := Nat.le_of_dvd (by omega)
      (Nat.lcm_dvd (show 2*d∣20*d from ⟨10,by omega⟩) ed)
    omega
  have eql : (5*d).lcm e=15*d := by rw [hk,three]; omega
  have ed : e∣30*d := (eql ▸ Nat.dvd_lcm_right (5*d) e).trans ⟨2,by omega⟩
  obtain ⟨j,hj⟩ := Nat.lcm_dvd (show 2*d∣30*d from ⟨15,by omega⟩) ed
  have jpos : 0<j := by by_contra! h; simp [show j=0 by omega] at hj; omega
  have jo : j=1 := by
    by_contra h
    have le := Nat.mul_le_mul_left ((2*d).lcm e) (show 2≤j by omega)
    rw [←hj] at le
    omega
  exact ⟨eql,by simpa [jo] using hj.symm⟩

/-- The positive fourth-quotient blocker is odd and lies in the core.
In fact its quotient is at least nine. -/
theorem fourth_positive_blocker {n d e : ℕ} (dp : 0<d) (odd : d%2=1)
    (ep : 0<e) (lo : 21*d≤n) (hi : n<22*d) (old : n<(2*d).lcm e)
    (block : (5*d).lcm e≤n) (positive : 0<gain n e) :
    e%2=1 ∧ 9*e≤n ∧ e∣15*d ∧ (2*d).lcm e=30*d := by
  obtain ⟨eq,oldEq⟩ := fourth_blocker_lcms dp ep lo hi old block
  have ed := eq ▸ Nat.dvd_lcm_right (5*d) e
  obtain ⟨k,hk⟩ := ed
  have kpos : 0<k := by by_contra! h; simp [show k=0 by omega] at hk; omega
  have oddprod : (e*k)%2=1 := by omega
  rw [Nat.mul_mod] at oddprod
  have parity {a b : ℕ} (ha : a<2) (hb : b<2) (h : a*b%2=1) : a=1 ∧ b=1 := by
    interval_cases a <;> interval_cases b <;> omega
  obtain ⟨eo,ko⟩ := parity (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) oddprod
  refine ⟨eo,?_,⟨k,hk⟩,oldEq⟩
  by_contra! low
  have ku : k≤6 := by
    by_contra! h
    have le := Nat.mul_le_mul_left e h
    rw [←hk] at le
    omega
  have clash (m : ℕ) (hp : 0<m) (hm : m≤n) (bd : 2*d∣m) (he : e∣m) : False :=
    (not_lt_of_ge ((Nat.le_of_dvd hp (Nat.lcm_dvd bd he)).trans hm)) old
  have split : k=1 ∨ k=3 ∨ k=5 := by omega
  rcases split with rfl|rfl|rfl
  · have paid := shallow_paid ep (by omega : e≤n) (by omega : n<3*e)
    exact (not_lt_of_ge (sub_nonpos.mpr paid)) positive
  · exact clash (10*d) (by omega) (by omega) ⟨5,by omega⟩ ⟨2,by omega⟩
  · exact clash (6*d) (by omega) (by omega) ⟨3,by omega⟩ ⟨2,by omega⟩

/-- In a maximum-gain separated selection, each even denominator in the
strip with exactly one factor two also has a fourth-quotient blocker. -/
theorem fourth_blocker_of_maximizer {n d : ℕ} {D A : Finset ℕ}
    (dp : 0<d) (odd : d%2=1) (lo : 21*d≤n) (hi : n<22*d)
    (AS : A⊆D) (sep : separated n A)
    (positive : ∀ a∈A, 0<a ∧ 0<gain n a)
    (bd : 2*d∈A) (rd : 5*d∈D)
    (maximal : (∑ a∈A,gain n a)=best n D) :
    ∃ e∈A, e%2=1 ∧ 9*e≤n ∧ e∣15*d ∧ (2*d).lcm e=30*d := by
  classical
  by_contra! no
  let R := A.erase (2*d)
  have rs (e : ℕ) (em : e∈R) : n<(5*d).lcm e := by
    obtain ⟨en,ea⟩ := mem_erase.mp em
    by_contra! conflict
    obtain ⟨ep,eg⟩ := positive e ea
    have old := sep _ bd _ ea en.symm
    obtain ⟨eo,deep,ed,el⟩ := fourth_positive_blocker dp odd ep lo hi old conflict eg
    exact no e ea eo deep ed el
  have fresh : 5*d∉R := by
    intro rm
    have h := rs _ rm
    rw [Nat.lcm_self] at h
    omega
  let T := insert (5*d) R
  have TD : T⊆D := insert_subset rd ((erase_subset _ _).trans AS)
  have sepT : separated n T := by
    intro a am c cm ne
    rcases mem_insert.mp am with rfl|am <;> rcases mem_insert.mp cm with rfl|cm
    · contradiction
    · exact rs _ cm
    · rw [Nat.lcm_comm]
      exact rs _ am
    · exact sep _ (mem_erase.mp am).2 _ (mem_erase.mp cm).2 ne
  have bound := best_upper TD sepT
  rw [←maximal,show T=insert (5*d) R by rfl,sum_insert fresh] at bound
  have original := sum_erase_add (s:=A) (f:=gain n) bd
  change (∑ a∈R,gain n a)+gain n (2*d)=_ at original
  linarith [(fourth_replacement_gain dp odd lo hi).2]

/-- The two blockers live in the same 105d multiple grid. Separation
forces their least common multiple to equal its upper end. -/
theorem blockers_lcm {n d c e : ℕ} (dp : 0<d) (odd : d%2=1) (lo : 21*d≤n)
    (cd : c∣21*d) (ed : e∣15*d) (cl : (2*d).lcm c=42*d) (sep : n<c.lcm e) :
    c.lcm e=105*d := by
  have c105 : c∣105*d := cd.trans ⟨5,by omega⟩
  have e105 : e∣105*d := ed.trans ⟨7,by omega⟩
  obtain ⟨k,hk⟩ := Nat.lcm_dvd c105 e105
  have kpos : 0<k := by by_contra! h; simp [show k=0 by omega] at hk; omega
  have klt : k<5 := by
    by_contra! h
    have le := Nat.mul_le_mul_left (c.lcm e) h
    rw [←hk] at le
    omega
  have oddprod : (c.lcm e*k)%2=1 := by omega
  rw [Nat.mul_mod] at oddprod
  have ko : k%2=1 := by
    have a := Nat.mod_lt (c.lcm e) (by decide : 0<2)
    have b := Nat.mod_lt k (by decide : 0<2)
    generalize c.lcm e%2=x at a oddprod
    generalize k%2=y at b oddprod ⊢
    interval_cases x <;> interval_cases y <;> omega
  have only : k=1 ∨ k=3 := by omega
  rcases only with rfl|rfl
  · simpa using hk.symm
  · have lm : c.lcm e=35*d := by omega
    have c35 : c∣35*d := lm ▸ Nat.dvd_lcm_left c e
    have c7 : c∣7*d := by
      have both := Nat.dvd_sub (cd.trans (show 21*d∣42*d from ⟨2,by omega⟩)) c35
      simpa only [show 42*d-35*d=7*d by omega] using both
    have small := Nat.lcm_dvd (show 2*d∣14*d from ⟨7,by omega⟩)
      (c7.trans (show 7*d∣14*d from ⟨2,by omega⟩))
    rw [cl] at small
    have le := Nat.le_of_dvd (show 0<14*d by omega) small
    omega

/-- Both odd blockers must survive the deep cut. -/
theorem double_blockers_in_deep_core {n : ℕ} {A : Finset ℕ} (AD : A⊆positiveDomain n)
    (sep : separated n A) (maximal : (∑ a∈A,gain n a)=best n (positiveDomain n))
    (d : ℕ) (odd : d%2=1) (dm : 2*d∈deepCore n A) :
    ∃ c∈deepCore n A, ∃ e∈deepCore n A,
      c%2=1 ∧ 11*c≤n ∧ c∣21*d ∧ (2*d).lcm c=42*d ∧
      e%2=1 ∧ 9*e≤n ∧ e∣15*d ∧ (2*d).lcm e=30*d ∧ c.lcm e=105*d := by
  obtain ⟨dp,lo,hi,eligible⟩ := even_swap_data AD dm
  have rd := eligible (5*d) (by omega) (by omega) (fourth_replacement_gain dp odd lo hi).2
  have facts (a : ℕ) (am : a∈A) : 0<a ∧ 0<gain n a :=
    ⟨(mem_Icc.mp (mem_filter.mp (AD am)).1).1,(mem_filter.mp (AD am)).2.2⟩
  obtain ⟨e,em,eo,edeep,ed,el⟩ := fourth_blocker_of_maximizer dp odd lo hi AD sep
    facts (mem_filter.mp dm).1 rd maximal
  obtain ⟨c,cm,co,cdeep,cd,cl⟩ := third_blockers_in_deep_core AD sep maximal d odd dm
  have ce : c≠e := by
    intro h
    rw [h,el] at cl
    omega
  exact ⟨c,cm,e,mem_filter.mpr ⟨em,by omega⟩,co,cdeep,cd,cl,eo,edeep,ed,el,
    blockers_lcm dp odd lo cd ed cl (sep _ (mem_filter.mp cm).1 _ em ce)⟩

/-- Exact large-n score condition with both odd blockers imposed. -/
@[expose] def doubleBlockedCoreBound : Prop := ∀ (n : ℕ) (B : Finset ℕ), 1000000≤n →
  (∀ b∈B, 0<b ∧ 7*b≤n ∧ n<b*b ∧ 0<gain n b ∧ (b%2=1 ∨ 21*b≤2*n ∧ n/b=10)) →
  (1/1000:ℚ)<∑ b∈B.filter (fun b => b%2=1 ∧ 11*b≤n),(1:ℚ)/b →
  separated n B →
  (∀ d, d%2=1 → 2*d∈B → ∃ c∈B, ∃ e∈B,
    c%2=1 ∧ 11*c≤n ∧ c∣21*d ∧ (2*d).lcm c=42*d ∧
    e%2=1 ∧ 9*e≤n ∧ e∣15*d ∧ (2*d).lcm e=30*d ∧ c.lcm e=105*d) →
  score n B≤1

theorem large_registered_iff_double_blocked_core :
    FourthCore.largeRegistered ↔ doubleBlockedCoreBound :=
  large_registered_iff_refined_core _ (fun _ _ AD sep max => double_blockers_in_deep_core AD sep max)

#print axioms fourth_replacement_gain
#print axioms fourth_blocker_lcms
#print axioms fourth_positive_blocker
#print axioms fourth_blocker_of_maximizer
#print axioms blockers_lcm
#print axioms double_blockers_in_deep_core
#print axioms large_registered_iff_double_blocked_core

end Erdos542Packing.DoubleBlockers
