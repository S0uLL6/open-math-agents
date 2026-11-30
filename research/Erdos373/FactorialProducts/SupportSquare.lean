module

public import FactorialWeight

public section

namespace Erdos373SupportSquare

open Finset Erdos373PrimePowerNeighbors

@[expose] def target (positive : Bool) (q : ℕ) : ℕ := if positive then 1 else q-1

@[expose] def possible (tests : List ℕ) (positive : Bool) (t : ℕ) : Bool := tests.all fun q =>
  (List.range q).any fun z => (t*z^2)%q == target positive q

theorem square_decomposition {x : ℕ} (hx : x ≠ 0) :
    ∃ T ⊆ x.primeFactors, ∃ z : ℕ, x = (∏ p ∈ T, p)*z^2 := by
  let n := fun p => x.factorization p
  let S := x.primeFactors
  let T := S.filter (fun p => n p%2=1)
  let z := ∏ p ∈ S, p^(n p/2)
  refine ⟨T,filter_subset _ _,z,?_⟩
  have hprod := Nat.prod_primeFactors_pow_factorization hx
  change x = ∏ p ∈ S, p^n p at hprod
  calc x = ∏ p ∈ S, p^n p := hprod
       _ = ∏ p ∈ S, (if n p%2=1 then p else 1)*((p^(n p/2))^2) := by
         apply Finset.prod_congr rfl
         intro p hp
         have exp : n p = n p%2+2*(n p/2) := by omega
         nth_rw 1 [exp]
         rw [pow_add, Nat.mul_comm 2, pow_mul]
         congr 1
         by_cases hb : n p%2=1
         · simp [hb]
         · have hb0 : n p%2=0 := by omega
           simp [hb0]
       _ = (∏ p ∈ T, p)*z^2 := by
         rw [Finset.prod_mul_distrib,Finset.prod_pow]
         simp [T,z,Finset.prod_filter]

private theorem possible_of_residues {tests : List ℕ} {s t z : ℕ} {flag : Bool} (h : s=t*z^2)
    (pos : ∀ q ∈ tests, 1 < q) (hres : ∀ q ∈ tests, s%q=target flag q) :
    possible tests flag t = true := by
  apply List.all_eq_true.mpr
  intro q hq
  apply List.any_eq_true.mpr
  refine ⟨z%q,List.mem_range.mpr (Nat.mod_lt _ (by have := pos q hq; omega)),?_⟩
  apply beq_iff_eq.mpr
  have hc := (Nat.ModEq.refl (n := q) t).mul ((Nat.mod_modEq z q).pow 2)
  change (t*(z%q)^2)%q = (t*z^2)%q at hc
  exact Eq.trans hc (h ▸ hres q hq)

private theorem predecessor_residue {x y q : ℕ} (h : x+1=y) (h0 : q ∣ y) (hq : 1<q) :
    x%q=q-1 := by
  have hrem := Nat.mod_lt x (by omega : 0<q)
  have hz : (x%q+1)%q = 0 := calc
    _ = (x+1)%q := Nat.mod_add_mod _ _ _
    _ = 0 := h ▸ Nat.mod_eq_zero_of_dvd h0
  by_cases small : x%q+1<q
  · rw [Nat.mod_eq_of_lt small] at hz; omega
  · omega

private theorem square_from_decomposition {x y d z : ℕ} (decomp : x=d*z^2)
    (adjacent : x+1=y ∨ y+1=x) (tests : List ℕ)
    (htests : ∀ q ∈ tests, 1 < q ∧ q ∣ y)
    (hc : ∀ s : Bool, possible tests s d = true → s = true ∧ d=1) :
    (∃ t : ℕ, x=t^2) ∧ y+1=x := by
  have hq (q : ℕ) (hq : q∈tests) := (htests q hq).1
  have hd (q : ℕ) (hq : q∈tests) := (htests q hq).2
  rcases adjacent with h | h
  · have hr := possible_of_residues (flag := false) decomp hq fun q hqm =>
      predecessor_residue h (hd q hqm) (hq q hqm)
    have hbad := (hc false hr).1
    contradiction
  · have hr := possible_of_residues (flag := true) decomp hq fun q hqm => by
      rw [← h,Nat.add_mod,Nat.mod_eq_zero_of_dvd (hd q hqm)]
      simp [target,Nat.mod_eq_of_lt (hq q hqm)]
    have hone := (hc true hr).2
    exact ⟨⟨z,by simpa [hone] using decomp⟩,h⟩


/-- Finite quadratic-residue conditions on the complement can force a
square and fix its position among two consecutive integers. -/
theorem square_of_residue_certificate {x y : ℕ} (hx : x ≠ 0)
    (hadj : x+1=y ∨ y+1=x) (tests : List ℕ)
    (htests : ∀ q ∈ tests, 1 < q ∧ q ∣ y)
    (hcert : ∀ T ∈ x.primeFactors.powerset, ∀ s : Bool,
      possible tests s (∏ p ∈ T, p) = true → s = true ∧ (∏ p ∈ T, p) = 1) :
    (∃ z : ℕ, x=z^2) ∧ y+1=x := by
  obtain ⟨T,ht,z,hx⟩ := square_decomposition hx
  exact square_from_decomposition hx hadj tests htests (hcert T (mem_powerset.mpr ht))


private def tests (S : Finset ℕ) : List ℕ :=
  [8,3,13,17,19,23,29,31,37,41,43].filter (fun p => p ∉ S)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem exceptional_residue_certificate :
    ∀ S ∈ Erdos373FactorialWeight.exceptionalSupports,
      ∀ T ∈ S.powerset, ∀ s : Bool,
        possible (tests S) s (∏ p ∈ T, p) = true → s = true ∧ (∏ p ∈ T, p) = 1 := by decide

private theorem test_properties :
    ∀ S ∈ Erdos373FactorialWeight.exceptionalSupports,
      ∀ q ∈ tests S, 1 < q ∧ q ∣ Nat.factorial 43 ∧ ∀ p ∈ S, ¬p ∣ q := by decide

/-- For every exceptional six-prime support, a factorial index at least 43
forces its side to be a square and the upper member of the pair. -/
theorem square_after_43 {x y a : ℕ} (hadj : x+1=y ∨ y+1=x)
    (hs : x.primeFactors ∈ Erdos373FactorialWeight.exceptionalSupports)
    (l : List ℕ) (hm : x*y=(l.map Nat.factorial).prod) (ha : a∈l) (h43 : 43≤a) :
    (∃ z : ℕ, x=z^2) ∧ y+1=x := by
  have hpos : 0 < x*y := hm ▸ factorialProduct_pos l
  have hx := (Nat.pos_of_mul_pos_right hpos).ne'
  apply square_of_residue_certificate hx hadj (tests x.primeFactors) ?_
    (exceptional_residue_certificate _ hs)
  intro q hq
  obtain ⟨h1,hf,havoid⟩ := test_properties _ hs q hq
  refine ⟨h1,?_⟩
  have hcop : q.Coprime x := by
    by_contra hn
    obtain ⟨p,hp,hpq,hpx⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
    exact havoid p (Nat.mem_primeFactors.mpr ⟨hp,hpx,hx⟩) hpq
  have hdiv : q ∣ x*y := hm ▸
    (hf.trans ((Nat.factorial_dvd_factorial h43).trans
      (List.dvd_prod (List.mem_map.mpr ⟨a,ha,rfl⟩))))
  exact hcop.dvd_of_dvd_mul_left hdiv


/-- With an additional prime larger than 43, the tests for the core still
force an upper square once the additional prime drops out of the
square-free part. -/
theorem square_after_43_of_core {x y a r z : ℕ} {S T : Finset ℕ}
    (hx : x≠0) (adjacent : x+1=y ∨ y+1=x)
    (core : S ∈ Erdos373FactorialWeight.exceptionalSupports) (support : x.primeFactors ⊆ insert r S)
    (large : 43<r) (part : T⊆S) (decomp : x=(∏ p ∈ T,p)*z^2)
    (l : List ℕ) (product : x*y=(l.map Nat.factorial).prod)
    (entry : a∈l) (indexLarge : 43≤a) : (∃ t : ℕ, x=t^2) ∧ y+1=x := by
  apply square_from_decomposition decomp adjacent (tests S) ?_
    (exceptional_residue_certificate S core T (mem_powerset.mpr part))
  intro q hq
  obtain ⟨one,factor,avoid⟩ := test_properties _ core q hq
  have qsmall : q≤43 := by
    have h : q∈[8,3,13,17,19,23,29,31,37,41,43] := (List.mem_filter.mp hq).1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    omega
  have coprime : q.Coprime x := by
    by_contra bad
    obtain ⟨p,pp,pq,px⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
    have hit := support (Nat.mem_primeFactors.mpr ⟨pp,px,hx⟩)
    rcases mem_insert.mp hit with rfl|mem
    · have := Nat.le_of_dvd (show 0<q by omega) pq
      omega
    · exact avoid p mem pq
  have divides : q∣x*y := product ▸
    (factor.trans ((Nat.factorial_dvd_factorial indexLarge).trans
      (List.dvd_prod (List.mem_map.mpr ⟨a,entry,rfl⟩))))
  exact ⟨one,coprime.dvd_of_dvd_mul_left divides⟩

end Erdos373SupportSquare
