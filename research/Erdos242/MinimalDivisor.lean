module
public import AllOffsets
public import Mathlib.Data.Nat.Totient
public import Mathlib.Algebra.Order.BigOperators.Group.List
public section

namespace Erdos242Egyptian

/-- A least admissible divisor has no nontrivial divisor of residue 1.
Such a divisor could be removed without changing the required residue. -/
theorem reduced_splitting_divisor {t B : ℕ} (ht : 2<t) (hB : 0<B) (cop : t.Coprime B)
    (w : ∃ d : ℕ, d∣B^2 ∧ t∣B+d) :
    ∃ e : ℕ, e<B ∧ e∣B^2 ∧ t∣B+e ∧ ∀ f : ℕ, f∣e → f ≡ 1 [MOD t] → f=1 := by
  classical
  let e := Nat.find w
  obtain ⟨he,eh⟩ := Nat.find_spec w
  change e∣B^2 at he
  change t∣B+e at eh
  obtain ⟨v,vsmall,vd,vh⟩ := smaller_splitting_divisor ht hB cop w
  have es : e<B := (Nat.find_min' w ⟨vd,vh⟩).trans_lt vsmall
  refine ⟨e,es,he,eh,?_⟩
  rintro f ⟨k,hk⟩ fm
  have ed : 0<e := Nat.pos_of_dvd_of_pos he (Nat.pow_pos hB)
  have km : e ≡ k [MOD t] := by rw [hk]; simpa using fm.mul_right k
  have kd : k∣B^2 := (show k∣e by rw [hk]; exact dvd_mul_left _ _).trans he
  have hit := ((km.add_left B).dvd_iff (dvd_refl t)).mp eh
  have kbig : e≤k := Nat.find_min' w ⟨kd,hit⟩
  rw [hk] at ed kbig
  by_contra! hn
  have hfp : 1<f := by
    rcases f with _|f <;> simp_all
  have kpos : 0<k := Nat.pos_of_mul_pos_left ed
  have strictly := Nat.mul_lt_mul_of_pos_right hfp kpos
  omega

/-- The number of prime factors, with multiplicity, in a product having
no nontrivial divisor of residue 1 is strictly less than φ(t). -/
theorem reduced_factor_count {t e : ℕ} (ht : 0<t) (he : 0<e) (cop : t.Coprime e)
    (reduced : ∀ f : ℕ, f∣e → f ≡ 1 [MOD t] → f=1) :
    e.primeFactorsList.length<t.totient := by
  let L := e.primeFactorsList
  let P := fun i : ℕ => (L.take i).prod
  have whole : L.prod=e := Nat.prod_primeFactorsList he.ne'
  have sub (i j : ℕ) (hij : i≤j) : P i∣P j := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hij
    exact ⟨((L.drop i).take k).prod,by simp [P,List.take_add]⟩
  have pe (i : ℕ) : P i∣e := by
    refine ⟨(L.drop i).prod,?_⟩
    rw [←whole]
    exact (List.prod_take_mul_prod_drop L i).symm
  have positive (i : ℕ) : 0<P i := Nat.pos_of_dvd_of_pos (pe i) he
  have strict (i : ℕ) (hi : i<L.length) : P i<P (i+1) := by
    have pr : 1<L[i] := Nat.prime_of_mem_primeFactorsList (List.getElem_mem (l:=L) hi) |>.one_lt
    change (L.take i).prod<(L.take (i+1)).prod
    rw [List.take_add_one,List.getElem?_eq_getElem hi,List.prod_append]
    simpa using Nat.mul_lt_mul_of_pos_left pr (positive i)
  have distinct {i j : ℕ} (hij : i<j) (hj : j≤L.length) : P i%t≠P j%t := by
    intro hmod
    have inc := (strict i (by omega)).trans_le (Nat.le_of_dvd (positive j) (sub (i+1) j hij))
    obtain ⟨f,hf⟩ := sub i j hij.le
    have fac : f∣e := (show f∣P j by rw [hf]; exact dvd_mul_left _ _).trans (pe j)
    have eq : P i*f ≡ P i*1 [MOD t] := by
      rw [←hf,mul_one]
      exact (show P j ≡ P i [MOD t] from hmod.symm)
    have red := reduced f fac (Nat.ModEq.cancel_left_of_coprime (cop.coprime_dvd_right (pe i)) eq)
    rw [red,mul_one] at hf
    omega
  let unit := (Finset.range t).filter (fun r => t.Coprime r)
  have maps : Set.MapsTo (fun i => P i%t) (Finset.range (L.length+1) : Set ℕ) unit := by
    intro i _
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr (Nat.mod_lt _ ht),?_⟩
    have hr := (Nat.mod_modEq (P i) t).gcd_eq.trans (cop.coprime_dvd_right (pe i)).symm
    exact Nat.Coprime.symm hr
  have inj : (Finset.range (L.length+1) : Set ℕ).InjOn (fun i => P i%t) := by
    intro i hi j hj eq
    have hi' := Finset.mem_range.mp hi
    have hj' := Finset.mem_range.mp hj
    rcases lt_trichotomy i j with h|h|h
    · exact (distinct h (by omega) eq).elim
    · exact h
    · exact (distinct h (by omega) eq.symm).elim
  have bound := Finset.card_le_card_of_injOn _ maps inj
  rw [Finset.card_range] at bound
  exact bound

/-- With prime factors of B bounded by Y, some splitting divisor is at most
Y^(φ(t)−1), independently of the multiplicities in B. -/
theorem smooth_splitting_divisor {t B Y : ℕ} (ht : 2<t) (hB : 0<B) (cop : t.Coprime B)
    (hY : 0<Y) (smooth : ∀ q : ℕ, q.Prime → q∣B → q≤Y)
    (w : ∃ d : ℕ, d∣B^2 ∧ t∣B+d) :
    ∃ e : ℕ, e<B ∧ e∣B^2 ∧ t∣B+e ∧ e.primeFactorsList.length<t.totient ∧ e≤Y^(t.totient-1) := by
  obtain ⟨e,es,ed,hit,red⟩ := reduced_splitting_divisor ht hB cop w
  have ep := Nat.pos_of_dvd_of_pos ed (Nat.pow_pos hB)
  have ec := (cop.pow_right 2).coprime_dvd_right ed
  have count := reduced_factor_count (by omega) ep ec red
  have size := List.prod_le_pow_card e.primeFactorsList Y (fun q hq =>
    smooth q (Nat.prime_of_mem_primeFactorsList hq)
      ((Nat.prime_of_mem_primeFactorsList hq).dvd_of_dvd_pow ((Nat.dvd_of_mem_primeFactorsList hq).trans ed)))
  rw [Nat.prod_primeFactorsList ep.ne'] at size
  exact ⟨e,es,ed,hit,count,size.trans (Nat.pow_le_pow_right hY (by omega))⟩

/-- A smooth dual form yields a small first-denominator offset whenever its
divisor test succeeds, with exponent depending only on the chosen index. -/
theorem smooth_moving_offset {a r Y : ℕ} (pp : (5*a+1).Prime) (hr : 0<r) (hY : 0<Y) :
    let t := 5*r-1
    let B := t*a+r
    (∀ q : ℕ, q.Prime → q∣B → q≤Y) →
    (∃ d : ℕ, d∣B^2 ∧ t∣B+d) →
    ∃ h : ℕ, 0<h ∧ h≤a ∧ t*h≤Y^(t.totient-1)+r ∧
      ∃ y z, Represents (5*a+1) (a+h) y z := by
  intro t B hy hit
  have ht : 2<t := by dsimp [t]; omega
  have hb : 0<B := by dsimp [B]; omega
  obtain ⟨e,es,ed,eh,_,bound⟩ := smooth_splitting_divisor ht hb (dual_linear_coprime a r hr) hY hy hit
  obtain ⟨h,hp,ha,eq,rep⟩ := offset_of_dual_factor pp hr es ed eh
  exact ⟨h,hp,ha,eq ▸ Nat.add_le_add_right bound r,rep⟩

#print axioms smooth_moving_offset
#print axioms reduced_splitting_divisor
#print axioms reduced_factor_count
#print axioms smooth_splitting_divisor

end Erdos242Egyptian
