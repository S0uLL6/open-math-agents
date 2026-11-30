module

public import SevenComplementSigns
public import Mathlib.Tactic.NormNum.Prime

public section

namespace Erdos373SevenSeparatingPrime

open Finset Erdos373SevenFractionalWeight

@[expose] def separators : Finset ℕ := {257,1013,1153,1193,1433,1637,3433,4073}

private def separates (S : Finset ℕ) (q : ℕ) : Prop :=
  q.Prime ∧ q%4=1 ∧ q≤4073 ∧ q∉S ∧
    ∀ p∈S, p.Prime ∧ 5≤p ∧ ((q%p)^(p/2))%p=(3^(p/2))%p

private def mask : ℕ → Finset ℕ
  | 257 => {5,7,11,13,19,23,41,43,53}
  | 1013 => {5,7,11,13,17,23,29,31,41}
  | 1153 => {5,7,11,13,17,19,23,31,47}
  | 1193 => {5,7,11,13,17,19,31,37,43,47,53}
  | 1433 => {5,7,11,13,17,19,29,37,53}
  | 1637 => {5,7,11,13,17,19,23,37,41,43}
  | 3433 => {5,7,11,13,19,23,29,31,41,47,53}
  | 4073 => {5,7,11,13,17,23,31,37,41,53}
  | _ => ∅

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem mask_257 : separates (mask 257) 257 := by
  unfold separates mask
  refine ⟨by norm_num,?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem mask_1013 : separates (mask 1013) 1013 := by
  unfold separates mask
  refine ⟨by norm_num,?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem mask_1153 : separates (mask 1153) 1153 := by
  unfold separates mask
  refine ⟨by norm_num,?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem mask_1193 : separates (mask 1193) 1193 := by
  unfold separates mask
  refine ⟨by norm_num,?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem mask_1433 : separates (mask 1433) 1433 := by
  unfold separates mask
  refine ⟨by norm_num,?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem mask_1637 : separates (mask 1637) 1637 := by
  unfold separates mask
  refine ⟨by norm_num,?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem mask_3433 : separates (mask 3433) 3433 := by
  unfold separates mask
  refine ⟨by norm_num,?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem mask_4073 : separates (mask 4073) 4073 := by
  unfold separates mask
  refine ⟨by norm_num,?_⟩
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem separator_cover :
    ∀ S∈residualSupports, ∃ q∈separators, S⊆mask q := by
  decide +kernel

private theorem separator_certificate :
    ∀ S∈residualSupports, ∃ q∈separators, separates S q := by
  intro S hs
  obtain ⟨q,hq,sub⟩ := separator_cover S hs
  have cert : separates (mask q) q := by
    simp only [separators,mem_insert,mem_singleton] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact mask_257
    · exact mask_1013
    · exact mask_1153
    · exact mask_1193
    · exact mask_1433
    · exact mask_1637
    · exact mask_3433
    · exact mask_4073
  exact ⟨q,hq,cert.1,cert.2.1,cert.2.2.1,
    fun h => cert.2.2.2.1 (sub h),fun p hp => cert.2.2.2.2 p (sub hp)⟩

private theorem jacobi_eq_of_cast_eq {p : ℕ} (minP : 5≤p) {a b : ℤ}
    (eq : (jacobiSym a p : ZMod p)=(jacobiSym b p : ZMod p)) :
    jacobiSym a p=jacobiSym b p := by
  by_contra! ne
  have dz := ((ZMod.intCast_eq_intCast_iff _ _ p).mp eq).dvd
  have dn := Int.natAbs_dvd_natAbs.mpr dz
  rw [Int.natAbs_natCast] at dn
  have bound := Nat.le_of_dvd (Int.natAbs_pos.mpr (sub_ne_zero.mpr ne.symm)) dn
  rcases jacobiSym.trichotomy a p with h1|h1|h1 <;>
    rcases jacobiSym.trichotomy b p with h2|h2|h2 <;> simp [h1,h2] at bound <;> omega

private theorem symbol_match {p q : ℕ} (pp : p.Prime) (p5 : 5≤p) (q4 : q%4=1)
    (matchPow : ((q%p)^(p/2))%p=(3^(p/2))%p) :
    jacobiSym (p:ℤ) q=jacobiSym 3 p := by
  let : Fact p.Prime := ⟨pp⟩
  rw [jacobiSym.quadratic_reciprocity_one_mod_four' (pp.odd_of_ne_two (by omega)) q4]
  apply jacobi_eq_of_cast_eq p5
  rw [←jacobiSym.legendreSym.to_jacobiSym,←jacobiSym.legendreSym.to_jacobiSym,legendreSym.eq_pow,legendreSym.eq_pow]
  have hp := congrArg (fun n : ℕ => (n:ZMod p)) matchPow
  rw [ZMod.natCast_mod,ZMod.natCast_mod,Nat.cast_pow,Nat.cast_pow,ZMod.natCast_mod] at hp
  simpa using hp

private theorem three_pow_five : (3:ZMod 5)^(5/2)=(-1 : ZMod 5) := by decide
private theorem three_pow_seven : (3:ZMod 7)^(7/2)=(-1 : ZMod 7) := by decide

private theorem three_at_odd_root {z : ℕ} (sign : z%12=5 ∨ z%12=7) :
    jacobiSym 3 z = -1 := by
  have odd : Odd z := Nat.odd_iff.mpr (by omega)
  rw [jacobiSym.mod_right (3:ℤ) odd]
  change jacobiSym 3 (z%12) = -1
  rcases sign with h|h
  · rw [h]
    have : Fact (5:ℕ).Prime := ⟨by decide⟩
    have hh : (jacobiSym 3 5 : ZMod 5)=(-1 : ℤ) := by
      rw [←jacobiSym.legendreSym.to_jacobiSym,legendreSym.eq_pow]
      exact three_pow_five
    have hm := (ZMod.intCast_eq_intCast_iff' (jacobiSym 3 5) (-1) 5).mp hh
    rcases jacobiSym.trichotomy 3 5 with e|e|e
    · norm_num [e] at hm
    · norm_num [e] at hm
    · exact e
  · rw [h]
    have : Fact (7:ℕ).Prime := ⟨by decide⟩
    have hh : (jacobiSym 3 7 : ZMod 7)=(-1 : ℤ) := by
      rw [←jacobiSym.legendreSym.to_jacobiSym,legendreSym.eq_pow]
      exact three_pow_seven
    have hm := (ZMod.intCast_eq_intCast_iff' (jacobiSym 3 7) (-1) 7).mp hh
    rcases jacobiSym.trichotomy 3 7 with e|e|e
    · norm_num [e] at hm
    · norm_num [e] at hm
    · exact e

private theorem symbol_on_root {q z : ℕ} (qp : q.Prime) (q4 : q%4=1)
    {x y : ℕ} (sy : y+1=x) (sz : x=z^2) (qy : q∣y) : jacobiSym (z:ℤ) q=1 := by
  let : Fact q.Prime := ⟨qp⟩
  have yh : (y:ZMod q)=0 := (ZMod.natCast_eq_zero_iff _ _).mpr qy
  have sq := congrArg (fun n : ℕ => (n:ZMod q)) (sy.trans sz)
  push_cast at sq
  rw [yh,zero_add] at sq
  have roots : (z:ZMod q)=1 ∨ (z:ZMod q)=-1 :=
    sq_eq_sq_iff_eq_or_eq_neg.mp (sq.symm.trans (by simp : (1:ZMod q)=1^2))
  rcases roots with plus|minus
  · rw [←jacobiSym.legendreSym.to_jacobiSym,legendreSym,Int.cast_natCast,plus]
    exact MulChar.map_one _
  · have md : (z:ℤ)%q=(-1:ℤ)%q :=
      (ZMod.intCast_eq_intCast_iff' (z:ℤ) (-1) q).mp (by simpa using minus)
    rw [jacobiSym.mod_left' md,jacobiSym.at_neg_one (qp.odd_of_ne_two (by omega)),
      ZMod.χ₄_nat_one_mod_four q4]

private theorem split_character {x z q : ℕ} (x0 : x≠0) (z0 : z≠0) (sx : x=z^2)
    (h : separates x.primeFactors q) : jacobiSym (z:ℤ) q=jacobiSym 3 z := by
  let P := z.primeFactorsList
  have zP : P.prod=z := Nat.prod_primeFactorsList z0
  have pos (p : ℕ) (hp : p∈P) : p≠0 := (Nat.prime_of_mem_primeFactorsList hp).ne_zero
  have term (p : ℕ) (hp : p∈P) : jacobiSym (p:ℤ) q=jacobiSym 3 p := by
    have pz := Nat.dvd_of_mem_primeFactorsList hp
    have px : p∣x := sx ▸ dvd_pow pz (by decide : 2≠0)
    have pm := Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactorsList hp,px,x0⟩
    obtain ⟨pp,p5,matchPow⟩ := h.2.2.2.2 p pm
    exact symbol_match pp p5 h.2.1 matchPow
  rw [←zP,Nat.cast_list_prod,jacobiSym.list_prod_left,jacobiSym.list_prod_right pos,List.map_map]
  exact congrArg List.prod (List.map_congr_left term)

/-- The remaining 23 square supports cannot coexist with a factorial
index at least 4073. Each has a smaller prime separating the quadratic
characters of the root modulo 12 and modulo that complement prime. -/
theorem index_lt_4073_on_residual_square {x y z a : ℕ}
    (hx : 99<x) (copSix : x.Coprime 6) (sx : x=z^2) (sy : y+1=x)
    (cop : x.Coprime y) (supp : x.primeFactors∈residualSupports)
    (l : List ℕ) (ha : ∀ b∈l,2≤b) (prod : x*y=(l.map Nat.factorial).prod)
    (am : a∈l) : a<4073 := by
  by_contra! large
  have x0 : x≠0 := by omega
  have z0 : z≠0 := by intro e; simp [e] at sx; omega
  have size : x.primeFactors.card≤7 := by
    exact (by decide +kernel : ∀ S∈residualSupports, (S:Finset ℕ).card≤7) _ supp
  have sign := Erdos373SevenSplitSigns.root_mod_twelve_of_large_index (by omega) copSix
    sx sy cop size l ha prod am (by omega)
  obtain ⟨q,_,h⟩ := separator_certificate _ supp
  have qf := Nat.dvd_factorial h.1.pos (h.2.2.1.trans large)
  have qxy : q∣x*y := prod ▸ qf.trans (List.dvd_prod (List.mem_map.mpr ⟨a,am,rfl⟩))
  have qy := (h.1.dvd_mul.mp qxy).resolve_left (fun qx =>
    h.2.2.2.1 (Nat.mem_primeFactors.mpr ⟨h.1,qx,x0⟩))
  have same := split_character x0 z0 sx h
  rw [symbol_on_root h.1 h.2.1 sy sx qy,three_at_odd_root sign] at same
  norm_num at same

/-- A neighbor coprime to six with exactly seven prime divisors imposes
an effective absolute bound on every factorial index. -/
theorem seven_prime_absolute_index {x y : ℕ} (hx : 99<x) (copSix : x.Coprime 6)
    (adjacent : x+1=y ∨ y+1=x) (cop : x.Coprime y) (seven : x.primeFactors.card=7)
    (l : List ℕ) (ha : ∀ b∈l,2≤b) (prod : x*y=(l.map Nat.factorial).prod) :
    ∀ a∈l,a<23959250058849271936000 := by
  rcases seven_index_dichotomy_23_supports hx copSix adjacent cop l ha prod seven with all|rest
  · exact all
  · obtain ⟨⟨z,sx⟩,sy,supp⟩ := rest
    intro a am
    exact (index_lt_4073_on_residual_square hx copSix sx sy cop supp l ha prod am).trans (by decide)

#print axioms index_lt_4073_on_residual_square
#print axioms seven_prime_absolute_index

end Erdos373SevenSeparatingPrime
