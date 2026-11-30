module

public import WeightedPairs
public import SymmetricSieve
public import Mathlib.Tactic.IntervalCases

@[expose] public section
open Finset
namespace Erdos470PrimePairs.Sieve

/-- The forbidden parameter classes for E−2j and Y+2k²j. -/
def tangentResidues (k E Y p : ℕ) : Finset ℕ := (range p).filter fun z =>
  2*z ≡ E [MOD p] ∨ p ∣ Y+2*k^2*z

private theorem solve_linear {p c : ℕ} (hp : 0<p) (co : p.Coprime c) (b : ℕ) :
    ∃ z<p, c*z ≡ b [MOD p] := by
  let x := Nat.chineseRemainder co b 0
  obtain ⟨w,hw⟩ := Nat.modEq_zero_iff_dvd.mp x.prop.2
  refine ⟨w%p,Nat.mod_lt _ hp,((Nat.mod_modEq w p).mul_left c).trans ?_⟩
  rw [← hw]; exact x.prop.1

/-- A prime dividing k obstructs the upper entry only if it also divides
Y. Otherwise it forbids exactly one offset, as does a prime dividing
the weighted target when it does not divide k. -/
theorem tangent_residue_count {k E Y p : ℕ} (hp : p.Prime) (ho : p≠2)
    (avoid : p∣k → ¬p∣Y) :
    (tangentResidues k E Y p).card = if p∣k ∨ p∣k^2*E+Y then 1 else 2 := by
  have c2 := (Nat.coprime_primes hp Nat.prime_two).mpr ho
  by_cases hk : p∣k
  · rw [if_pos (Or.inl hk)]
    obtain ⟨x,hx,hE⟩ := solve_linear hp.pos c2 E
    have ident : tangentResidues k E Y p = {x} := by
      ext z
      simp only [tangentResidues,mem_filter,mem_range,mem_singleton]
      have d₂ : p∣k^2 := hk.trans (dvd_pow_self k (by decide : 2 ≠ 0))
      have dz : p∣2*k^2*z := (d₂.trans (dvd_mul_left _ 2)).trans (dvd_mul_right _ z)
      have notUpper : ¬p∣Y+2*k^2*z := fun h => avoid hk ((Nat.dvd_add_iff_left dz).mpr h)
      simp only [notUpper,or_false]
      exact ⟨fun ⟨hz,h⟩ => (Nat.ModEq.cancel_left_of_coprime c2 (h.trans hE.symm)).eq_of_lt_of_lt hz hx,
        fun e => e.symm ▸ ⟨hx,hE⟩⟩
    simp [ident]
  have cupper : p.Coprime (2*k^2) := c2.mul_right ((hp.coprime_iff_not_dvd.mpr hk).pow_right 2)
  simp only [hk,false_or]
  obtain ⟨x,hx,hE⟩ := solve_linear hp.pos c2 E
  obtain ⟨y,hy,hY⟩ := solve_linear hp.pos cupper (p-Y%p)
  have h0 : Y+(p-Y%p) ≡ 0 [MOD p] := by
    calc
      _ ≡ Y%p+(p-Y%p) [MOD p] := (Nat.mod_modEq Y p).symm.add_right _
      _ = p := Nat.add_sub_of_le (Nat.mod_lt _ hp.pos).le
      _ ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)
  have hy0 := (hY.add_left Y).trans h0
  have hl {z : ℕ} (hz : z<p) : 2*z ≡ E [MOD p] ↔ z=x := by
    exact ⟨fun h => (Nat.ModEq.cancel_left_of_coprime c2 (h.trans hE.symm)).eq_of_lt_of_lt hz hx,
      fun h => h ▸ hE⟩
  have hr {z : ℕ} (hz : z<p) : p ∣ Y+2*k^2*z ↔ z=y := by
    rw [← Nat.modEq_zero_iff_dvd]
    exact ⟨fun h => (Nat.ModEq.cancel_left_of_coprime cupper (Nat.ModEq.add_left_cancel' Y (h.trans hy0.symm))).eq_of_lt_of_lt hz hy,
      fun h => h ▸ hy0⟩
  have hset : tangentResidues k E Y p = {x,y} := by
    ext z
    simp only [tangentResidues,mem_filter,mem_range,mem_insert,mem_singleton]
    by_cases hz : z<p
    · simp only [hz,true_and,hl hz,hr hz]
    · have hx' : z≠x := fun h => hz (h ▸ hx)
      have hy' : z≠y := fun h => hz (h ▸ hy)
      simp [hz,hx',hy']
  have heq : Y+2*k^2*x ≡ k^2*E+Y [MOD p] := by
    have he := (hE.mul_left (k^2)).add_right Y
    convert he using 1; ring
  have hxy : x=y ↔ p∣k^2*E+Y := by
    rw [← hr hx,← Nat.modEq_zero_iff_dvd,← Nat.modEq_zero_iff_dvd]
    exact ⟨fun h => heq.symm.trans h,fun h => heq.trans h⟩
  rw [hset]
  split <;> rename_i hd
  · simp [hxy.mpr hd]
  · simp [hxy.not.mpr hd]

/-- An odd prime forbids the entire block exactly when it divides both
the slope parameter and the upper anchor. -/
theorem tangent_residue_count_exact {k E Y p : ℕ} (hp : p.Prime) (ho : p≠2) :
    (tangentResidues k E Y p).card =
      if p∣k ∧ p∣Y then p else if p∣k ∨ p∣k^2*E+Y then 1 else 2 := by
  by_cases all : p∣k ∧ p∣Y
  · rw [if_pos all]
    have ident : tangentResidues k E Y p = range p := by
      apply filter_true_of_mem
      intro z _
      right
      have d₂ := all.1.trans (dvd_pow_self k (by decide : 2≠0))
      exact Nat.dvd_add all.2 ((d₂.trans (dvd_mul_left _ 2)).trans (dvd_mul_right _ z))
    simp [ident]
  · rw [if_neg all]
    exact tangent_residue_count hp ho (fun dk dY => all ⟨dk,dY⟩)

/-- The forbidden classes on slope four. -/
def fourthResidues (E Y p : ℕ) : Finset ℕ := tangentResidues 2 E Y p

theorem fourth_residue_count {E Y p : ℕ} (hp : p.Prime) (ho : p≠2) :
    (fourthResidues E Y p).card = if p∣4*E+Y then 1 else 2 := by
  have hk : ¬p∣2 := fun h => ho ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
  simpa [fourthResidues,hk] using (tangent_residue_count (k:=2) (E:=E) (Y:=Y) hp ho (fun h => (hk h).elim))

private theorem tangent_hit_iff {k E Y p j : ℕ} (hp : 0<p) (hj : 2*j ≤ E) :
    j%p ∈ tangentResidues k E Y p ↔ p∣E-2*j ∨ p∣Y+2*k^2*j := by
  have h2 := (Nat.mod_modEq j p).mul_left 2
  have h8 := ((Nat.mod_modEq j p).mul_left (2*k^2)).add_left Y
  simp only [tangentResidues,mem_filter,mem_range,Nat.mod_lt _ hp,true_and]
  apply or_congr
  · rw [← Nat.modEq_iff_dvd' hj]; exact ⟨fun h => h2.symm.trans h,fun h => h2.trans h⟩
  · rw [← Nat.modEq_zero_iff_dvd,← Nat.modEq_zero_iff_dvd]
    exact ⟨fun h => h8.symm.trans h,fun h => h8.trans h⟩

private theorem fourth_hit_iff {E Y p j : ℕ} (hp : 0<p) (hj : 2*j ≤ E) :
    j%p ∈ fourthResidues E Y p ↔ p∣E-2*j ∨ p∣Y+8*j := by
  simpa only [fourthResidues, show 2*2^2=8 by decide] using (tangent_hit_iff (k:=2) hp hj)

/-- The weighted tangent block contains a candidate surviving all designated
odd primes whenever its slope parameter is coprime to the center and its
length exceeds the explicit CRT discrepancy bound. -/
theorem tangent_sieve_witness {s F k J : ℕ} (hF : s^2=4*F+1) (hk : 2≤k)
    (hsize : 2*k*(2*k^2*(J+1)^2+J+1)≤s) (coprime : s.Coprime k)
    (P : Finset ℕ) (hp : ∀ p∈P, p.Prime ∧ p≠2)
    (long : (2*P.card+1)*3^P.card<J) :
    ∃ j≤J, let a := s/(2*k)-j
      0<a ∧ 2*a<s ∧ 2*(F%a)<a ∧
        ∀ p∈P, ¬p∣s+2*a ∧ ¬p∣s+2*(F/a) := by
  let A := s/(2*k)
  let B := k*(s-k*A)
  let E := s+2*A
  let Y := s+2*B
  let bad := tangentResidues k E Y
  have inside (p : ℕ) (z : ℕ) (hz : z∈bad p) : z<p :=
    mem_range.mp (mem_filter.mp hz).1
  have card (p : ℕ) (pm : p∈P) : (bad p).card≤2 := by
    have avoid (dk : p∣k) : ¬p∣Y := by
      have dB : p∣B := dk.trans (dvd_mul_right k _)
      intro dY
      have ds : p∣s := (Nat.dvd_add_iff_left (dB.trans (dvd_mul_left B 2))).mpr dY
      have one := Nat.dvd_gcd ds dk
      rw [coprime.gcd_eq_one] at one
      exact (hp p pm).1.not_dvd_one one
    dsimp [bad]
    rw [tangent_residue_count (hp p pm).1 (hp p pm).2 avoid]
    split <;> omega
  have dense := odd_density_lower_bound_of_card P bad hp card
  have err : errorBound P bad ≤ (3:ℚ)^P.card := by
    unfold errorBound
    calc
      _ ≤ ∏ _p∈P, (3:ℚ) := Finset.prod_le_prod (by intros; positivity) (by
        intro p pm
        have c : ((bad p).card:ℚ)≤2 := by exact_mod_cast card p pm
        linarith)
      _ = _ := by simp
  have disc := (abs_le.mp (slice_discrepancy J P bad (fun p pm => (hp p pm).1)
    (fun p _ z hz => inside p z hz) 1 0 (by decide) (fun _ _ => by simp))).1
  have nonempty : (slice J P bad 1 0).Nonempty := by
    by_contra empty
    have zero := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp empty)
    rw [zero] at disc
    simp only [Nat.cast_zero, Nat.cast_one, div_one, zero_sub] at disc
    have lower := mul_le_mul_of_nonneg_left dense (Nat.cast_nonneg (α:=ℚ) J)
    have len : (2*(P.card:ℚ)+1)*(3:ℚ)^P.card < J := by exact_mod_cast long
    have big : (3:ℚ)^P.card < J*(1/(2*(P.card:ℚ)+1)) := by
      rw [mul_one_div,lt_div_iff₀ (by positivity)]
      simpa only [mul_comm] using len
    linarith
  obtain ⟨j,jm⟩ := nonempty
  obtain ⟨bound,_,sieved⟩ := mem_filter.mp jm
  have hj := (mem_Ioc.mp bound).2
  obtain ⟨ha,hs,hb,hr,_⟩ := tangent_block hF hk hsize j hj
  change 0<A-j at ha
  change F/(A-j)=B+k^2*j at hb
  refine ⟨j,hj,ha,hs,hr,?_⟩
  intro p pm
  have jle : j≤A := by omega
  have twice := Nat.mul_le_mul_left 2 jle
  have hE : 2*j≤E := by dsimp [E]; omega
  have h := not_or.mp ((tangent_hit_iff (k:=k) (hp p pm).1.pos hE).not.mp (sieved p pm))
  change ¬p∣s+2*(A-j) ∧ ¬p∣s+2*(F/(A-j))
  rw [hb]
  have lo : s+2*(A-j)=E-2*j := by dsimp [E]; omega
  have hi : s+2*(B+k^2*j)=Y+2*k^2*j := by dsimp [Y]; ring
  simpa only [lo,hi] using h

/-- The center 2t²−1 never has a factor of three. Thus the slope-nine
window also supplies admissible candidates at every large center. -/
theorem registered_slope_nine_sieve {t J : ℕ} (ht : 8*(J+1)≤t)
    (P : Finset ℕ) (hp : ∀ p∈P, p.Prime ∧ p≠2)
    (long : (2*P.card+1)*3^P.card<J) :
    let s := 2*t^2-1
    let F := t^2*(t^2-1)
    ∃ j≤J, let a := s/6-j
      0<a ∧ 2*a<s ∧ 2*(F%a)<a ∧
        ∀ p∈insert 2 P, ¬p∣s+2*a ∧ ¬p∣s+2*(F/a) := by
  let s := 2*t^2-1
  let F := t^2*(t^2-1)
  have ts : s+1=2*t^2 := Nat.sub_add_cancel (by nlinarith)
  have tt : t^2-1+1=t^2 := Nat.sub_add_cancel (by nlinarith)
  have hF : s^2=4*F+1 := by
    dsimp [F]
    nlinarith only [ts,tt,congrArg (fun x : ℕ => x*t^2) tt,congrArg (fun x : ℕ => x^2) ts]
  have hsize : 2*3*(2*3^2*(J+1)^2+J+1)≤s := by
    have sq := Nat.pow_le_pow_left ht 2
    nlinarith only [sq,ts,Nat.zero_le (J^2),Nat.zero_le J]
  have coprime : s.Coprime 3 := by
    apply ((Nat.prime_three.coprime_iff_not_dvd).mpr ?_).symm
    intro div
    have s3 := Nat.mod_eq_zero_of_dvd div
    have zz := congrArg (fun n : ℕ => n%3) ts
    rw [Nat.add_mod s 1 3,s3,Nat.mul_mod 2 (t^2) 3,Nat.pow_mod t 2 3] at zz
    have small := Nat.mod_lt t (by decide : 0<3)
    generalize t%3=r at small zz
    interval_cases r <;> norm_num at zz
  obtain ⟨j,hj,ha,hs,hr,avoid⟩ := tangent_sieve_witness hF (by decide) hsize coprime P hp long
  refine ⟨j,hj,ha,hs,hr,?_⟩
  intro p pm
  rcases mem_insert.mp pm with rfl|mem
  · exact ⟨by omega,by omega⟩
  · exact avoid p mem

/-- At t=21 the slope-nine block gives the primes 1171 and 3557.
Every upper entry in the guaranteed slope-four block is composite. -/
theorem twenty_one_slope_nine_separates_four :
    let s : ℕ := 2*21^2-1
    (s+2*(s/6-1)).Prime ∧ (s+2*(3*(s-3*(s/6))+9)).Prime ∧ PairAt s ∧
      ∀ j : ℕ, 5*(j+1)≤21 → ¬(6*21^2-1+8*j).Prime := by
  have lower : (1171 : ℕ).Prime := by norm_num
  have upper : (3557 : ℕ).Prime := by norm_num
  refine ⟨lower,upper,?_,?_⟩
  · apply pairAt_of_tangent_block (F:=21^2*(21^2-1)) (k:=3) (J:=1)
      (by decide) (by decide) (by decide) (by decide) (by decide)
    exact ⟨1,le_rfl,lower,upper⟩
  · intro j hj
    have jmax : j≤3 := by omega
    interval_cases j <;> norm_num

/-- The positive offsets in the explicit slope-four interval surviving the sieve. -/
def fourthOffsets (t J : ℕ) (P : Finset ℕ) : Finset ℕ := (Ioc 0 J).filter fun j =>
  ∀ p ∈ P, ¬p∣3*t^2-2-2*j ∧ ¬p∣6*t^2-1+8*j

private theorem quarter_target {t : ℕ} (ht : 1<t) :
    4*(3*t^2-2)+(6*t^2-1) = 9*(2*t^2-1) := by
  have htq := Nat.pow_le_pow_left (show 2≤t by omega) 2
  omega

/-- The exact count has the local density of the target 9s, including one
forbidden class at three for every registered input. -/
theorem fourth_discrepancy {t J : ℕ} (ht : 5*(J+1) ≤ t) (P : Finset ℕ)
    (hp : ∀ p ∈ P, p.Prime ∧ p≠2) :
    let bad := fourthResidues (3*t^2-2) (6*t^2-1)
    |((fourthOffsets t J P).card : ℚ) - J*density P bad| ≤ errorBound P bad := by
  let E := 3*t^2-2
  let Y := 6*t^2-1
  have hsmall : ∀ p ∈ P, ∀ z ∈ fourthResidues E Y p, z<p :=
    fun _ _ _ hz => mem_range.mp (mem_filter.mp hz).1
  have hset : slice J P (fourthResidues E Y) 1 0 = fourthOffsets t J P := by
    ext j
    simp only [slice,fourthOffsets,mem_filter,mem_Ioc,Nat.modEq_one,true_and]
    change (_ ∧ ∀ p ∈ P, j%p ∉ fourthResidues E Y p) ↔ (_ ∧ ∀ p ∈ P, ¬p∣E-2*j ∧ ¬p∣Y+8*j)
    by_cases hJ : j≤J
    · have hh := Nat.mul_le_mul_left t (show 1≤t by omega)
      have hE : 2*j ≤ E := by dsimp [E]; nlinarith [Nat.sub_add_cancel (show 2 ≤ 3*t^2 by nlinarith)]
      constructor <;> rintro ⟨hx,hu⟩ <;> refine ⟨hx,?_⟩ <;> intro p hpm
      · exact not_or.mp ((fourth_hit_iff (hp p hpm).1.pos hE).not.mp (hu p hpm))
      · exact (fourth_hit_iff (hp p hpm).1.pos hE).not.mpr (not_or.mpr (hu p hpm))
    · simp [hJ]
  have h := slice_discrepancy J P (fourthResidues E Y) (fun p h => (hp p h).1) hsmall
    1 0 (by decide) (fun _ _ => by simp)
  simpa only [hset,Nat.cast_one,div_one] using h

/-- Slope four always has a coincident forbidden class at three. This doubles
its density bound compared with two independently forbidden residues there. -/
theorem fourth_local_estimates {t : ℕ} (ht : 1<t) (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime ∧ p≠2)
    (h3 : 3 ∈ P) :
    let bad := fourthResidues (3*t^2-2) (6*t^2-1)
    errorBound P bad ≤ 2*(3:ℚ)^(P.erase 3).card ∧
    2/(2*(P.card:ℚ)+1) ≤ density P bad := by
  let bad := fourthResidues (3*t^2-2) (6*t^2-1)
  let Q := P.erase 3
  let large (p : ℕ) := if p=3 then ({0,1}:Finset ℕ) else bad p
  have hn : ∀ p ∈ P, (bad p).card ≤ 2 := by
    intro p h; dsimp [bad]; rw [fourth_residue_count (hp p h).1 (hp p h).2]; split <;> omega
  have hn3 : (bad 3).card=1 := by
    dsimp [bad]; rw [fourth_residue_count (by decide) (by decide),quarter_target ht,if_pos]
    exact dvd_mul_of_dvd_left (by decide : 3∣9) _
  have hl3 : (large 3).card=2 := by simp [large]
  have hl : ∀ p ∈ P, (large p).card ≤ 2 := by
    intro p h
    by_cases he : p=3
    · subst p; rw [hl3]
    · simpa only [large,if_neg he] using hn p h
  have hden := odd_density_lower_bound_of_card P large hp hl
  have hx : 3∉Q := notMem_erase _ _
  have he : insert 3 Q=P := insert_erase h3
  have hQ : density Q large = density Q bad := by
    apply Finset.prod_congr rfl
    intro p h
    simp only [large,if_neg (ne_of_mem_erase h)]
  have hE : errorBound Q bad ≤ (3:ℚ)^Q.card := by
    calc
      _ ≤ ∏ _p ∈ Q, (3:ℚ) := Finset.prod_le_prod (by intros; positivity) (by
        intro p h; have hn' : ((bad p).card:ℚ)≤2 := by exact_mod_cast hn p (mem_of_mem_erase h)
        linarith)
      _ = _ := by simp
  have hfac : density P bad=2*density P large := by
    rw [← he,density,prod_insert hx,hn3]
    change (1-(1:ℕ)/(3:ℕ):ℚ)*density Q bad = 2*density (insert 3 Q) large
    conv_rhs => arg 2; rw [density,prod_insert hx,hl3]
    change _ = 2*((1-(2:ℕ)/(3:ℕ):ℚ)*density Q large)
    rw [hQ]; push_cast; ring
  change errorBound P bad ≤ 2*3^Q.card ∧ _ ≤ density P bad
  constructor
  · rw [← he,errorBound,prod_insert hx,hn3]
    change (1+(1:ℕ):ℚ)*errorBound Q bad ≤ _
    push_cast; linarith
  · rw [hfac]; linarith [show (2:ℚ)/(2*P.card+1) = 2*(1/(2*P.card+1)) by ring]

/-- Uniform quantitative supply of geometrically admissible candidates on the
interior slope four after odd-prime sieving, with three included. -/
theorem fourth_count_lower_bound {t J : ℕ} (ht : 5*(J+1) ≤ t) (P : Finset ℕ)
    (hp : ∀ p ∈ P, p.Prime ∧ p≠2) (h3 : 3 ∈ P) :
    2*(J:ℚ)/(2*P.card+1) ≤ (fourthOffsets t J P).card+2*(3:ℚ)^(P.erase 3).card := by
  obtain ⟨hE,hd⟩ := fourth_local_estimates (by omega : 1<t) P hp h3
  have hh := (abs_le.mp (fourth_discrepancy ht P hp)).1
  have hmul := mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α:=ℚ) J)
  linarith [show (2:ℚ)*J/(2*P.card+1) = J*(2/(2*P.card+1)) by ring]

/-- This explicit threshold supplies a genuine half-remainder candidate in the
interior block surviving two and all the designated odd sieving primes. -/
theorem fourth_sieve_witness {t : ℕ} (ho : Odd t) (P : Finset ℕ)
    (hp : ∀ p ∈ P, p.Prime ∧ p≠2) (h3 : 3 ∈ P)
    (ht : 5*((2*P.card+1)*3^(P.erase 3).card+2) ≤ t) :
    let s := 2*t^2-1
    let F := t^2*(t^2-1)
    ∃ a, 0<a ∧ 2*a<s ∧ 2*(F%a)<a ∧
      ∀ p ∈ insert 2 P, ¬p∣s+2*a ∧ ¬p∣s+2*(F/a) := by
  let J := (2*P.card+1)*3^(P.erase 3).card+1
  have htJ : 5*(J+1) ≤ t := ht
  have hpos : (fourthOffsets t J P).Nonempty := by
    by_contra h
    have hz := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp h)
    have hlow := fourth_count_lower_bound htJ P hp h3
    rw [hz,Nat.cast_zero,zero_add] at hlow
    have hbad := (div_le_iff₀ (by positivity)).mp hlow
    have hJ : (J:ℚ)=(2*(P.card:ℚ)+1)*3^(P.erase 3).card+1 := by dsimp [J]; push_cast; ring
    nlinarith only [hbad,hJ]
  obtain ⟨j,hj⟩ := hpos
  obtain ⟨hj,hsurvive⟩ := mem_filter.mp hj
  obtain ⟨_,hjJ⟩ := mem_Ioc.mp hj
  obtain ⟨ha,has,_,hr,hP,hQ⟩ := registered_slope_four htJ ho j hjJ
  refine ⟨_,ha,has,hr,?_⟩
  intro p hpm
  rcases mem_insert.mp hpm with h | h
  · subst p
    have htsq := Nat.pow_le_pow_left (show 2≤t by omega) 2
    have hs := Nat.sub_add_cancel (show 1 ≤ 2*t^2 by omega)
    constructor <;> omega
  · rw [hP,hQ]
    exact hsurvive p h

end Erdos470PrimePairs.Sieve

#print axioms Erdos470PrimePairs.Sieve.tangent_residue_count
#print axioms Erdos470PrimePairs.Sieve.tangent_residue_count_exact
#print axioms Erdos470PrimePairs.Sieve.tangent_sieve_witness
#print axioms Erdos470PrimePairs.Sieve.registered_slope_nine_sieve
#print axioms Erdos470PrimePairs.Sieve.twenty_one_slope_nine_separates_four
