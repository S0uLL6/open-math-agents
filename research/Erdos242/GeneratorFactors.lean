module
public import MinimalDivisor
public section

namespace Erdos242Egyptian

/-- The powers of g through exponent φ(t)−1 cover the reduced residues. -/
@[expose] def FullResidueCycle (t g : ℕ) : Prop :=
  ∀ u : Fin t, t.Coprime u.val →
    ∃ j : Fin t.totient, g^j.val ≡ u.val [MOD t]

private theorem list_constant_residue {t g : ℕ} (L : List ℕ)
    (hl : ∀ q ∈ L, q ≡ g [MOD t]) : L.prod ≡ g^L.length [MOD t] := by
  induction L with
  | nil => simp [Nat.ModEq]
  | cons x L ih =>
    simp only [List.prod_cons,List.length_cons,pow_succ']
    exact (hl x (by simp)).mul (ih (fun q hq => hl q (by simp [hq])))

/-- A collection of small factors in the same generating class suffices.
Factors may repeat. The complementary factor of B can have arbitrary size. -/
theorem generator_divisor {t B g Y : ℕ} (ht : 2<t) (hY : 0<Y)
    (cop : t.Coprime B) (cycle : FullResidueCycle t g) (L : List ℕ)
    (prod : L.prod∣B) (size : t.totient≤2*L.length+1)
    (small : ∀ q ∈ L, q≤Y ∧ q ≡ g [MOD t]) :
    ∃ d : ℕ, d∣B^2 ∧ t∣B+d ∧ d≤Y^(t.totient-1) := by
  let u := t-B%t
  have br := Nat.mod_lt B (by omega : 0<t)
  have dn : ¬t∣B := by
    intro dd
    have := Nat.eq_one_of_dvd_coprimes cop (dvd_refl t) dd
    omega
  have urr : 0<B%t := by
    by_contra! z
    exact dn (Nat.dvd_of_mod_eq_zero (by omega))
  have uu : u<t := by dsimp [u]; omega
  have bu : t∣B+u := by
    refine ⟨B/t+1,?_⟩
    dsimp [u]
    have hm := Nat.mod_add_div B t
    rw [Nat.mul_succ]
    omega
  have cu : t.Coprime u := by
    by_contra h
    obtain ⟨q,qp,qt,qu⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    have qb := (Nat.dvd_add_left qu).mp (qt.trans bu)
    exact qp.ne_one (Nat.eq_one_of_dvd_coprimes cop qt qb)
  obtain ⟨j,hj⟩ := cycle ⟨u,uu⟩ cu
  let K := L++L
  have jbound : j.val≤K.length := by
    have jlt := j.isLt
    dsimp [K]; rw [List.length_append]; omega
  let T := K.take j.val
  have member {q : ℕ} (hq : q∈T) : q∈L := by
    have hm := (List.take_sublist j.val K).subset hq
    simpa [K] using hm
  have lengths : T.length=j.val := List.length_take_of_le jbound
  have dk : T.prod∣K.prod := ⟨(K.drop j.val).prod,(List.prod_take_mul_prod_drop K j.val).symm⟩
  have kb : K.prod∣B^2 := by
    dsimp [K]; rw [List.prod_append,pow_two]; exact Nat.mul_dvd_mul prod prod
  have residue := list_constant_residue (t:=t) (g:=g) T (fun q hq => (small q (member hq)).2)
  rw [lengths] at residue
  have hit := (((residue.trans hj).add_left B).dvd_iff (dvd_refl t)).mpr bu
  have bound := List.prod_le_pow_card T Y (fun q hq => (small q (member hq)).1)
  rw [lengths] at bound
  exact ⟨T.prod,dk.trans kb,hit,bound.trans (Nat.pow_le_pow_right hY (by have := j.isLt; omega))⟩

/-- If a dual form contains enough small factors in one generating class,
the indicated explicit bound holds for an actual first denominator. -/
theorem generator_moving_offset {a r g Y : ℕ} (pp : (5*a+1).Prime) (hr : 0<r) (hY : 0<Y) :
    let t := 5*r-1
    let B := t*a+r
    FullResidueCycle t g → ∀ L : List ℕ, L.prod∣B → t.totient≤2*L.length+1 →
    (∀ q ∈ L, q≤Y ∧ q ≡ g [MOD t]) →
    ∃ h : ℕ, 0<h ∧ h≤a ∧ t*h≤Y^(t.totient-1)+r ∧
      ∃ y z, Represents (5*a+1) (a+h) y z := by
  intro t B cycle L prod size small
  have ht : 2<t := by dsimp [t]; omega
  have hb : 0<B := by dsimp [B]; omega
  have cop := dual_linear_coprime a r hr
  obtain ⟨D,dd,dh,Ds⟩ := generator_divisor ht hY cop cycle L prod size small
  classical
  have w : ∃ d : ℕ, d∣B^2 ∧ t∣B+d := ⟨D,dd,dh⟩
  let e := Nat.find w
  have md : e≤D := Nat.find_min' w ⟨dd,dh⟩
  obtain ⟨v,vs,ve,vh⟩ := smaller_splitting_divisor ht hb cop w
  have es : e<B := (Nat.find_min' w ⟨ve,vh⟩).trans_lt vs
  have spec := Nat.find_spec w
  obtain ⟨h,hp,ha,eq,rep⟩ := offset_of_dual_factor pp hr es spec.1 spec.2
  exact ⟨h,hp,ha,eq ▸ Nat.add_le_add_right (md.trans Ds) r,rep⟩

private theorem generators_mod_19 : ∀ g : Fin 19,
    g.val=2 ∨ g.val=3 ∨ g.val=10 ∨ g.val=13 ∨ g.val=14 ∨ g.val=15 →
      FullResidueCycle 19 g.val := by
  unfold FullResidueCycle
  decide +kernel

/-- For the fourth dual form B=19a+4, nine factors in any one of the
six primitive classes suffice. No restriction is placed on other factors. -/
theorem nine_factors_19 {a g Y : ℕ} (pp : (5*a+1).Prime) (hY : 0<Y)
    (hg : g=2 ∨ g=3 ∨ g=10 ∨ g=13 ∨ g=14 ∨ g=15) (L : List ℕ)
    (hd : L.prod∣19*a+4) (hl : 9≤L.length) (hs : ∀ q ∈ L, q≤Y ∧ q ≡ g [MOD 19]) :
    ∃ h : ℕ, 0<h ∧ h≤a ∧ 19*h≤Y^17+4 ∧ ∃ y z, Represents (5*a+1) (a+h) y z := by
  have ht : (19:ℕ).totient=18 := by decide
  apply generator_moving_offset (r:=4) (g:=g) pp (by decide) hY
    (generators_mod_19 ⟨g,by omega⟩ hg) L hd _ hs
  change (19:ℕ).totient≤2*L.length+1
  omega

#print axioms generator_divisor
#print axioms generator_moving_offset
#print axioms nine_factors_19

end Erdos242Egyptian
