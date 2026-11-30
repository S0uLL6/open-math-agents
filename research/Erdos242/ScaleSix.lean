module
public import ScaledShiftedDivisors
public import SubgroupFactors
public section

open scoped Pointwise

namespace Erdos242Egyptian

open Finset

private def bad25 : Finset ℕ := {19,22,23,24}

set_option maxHeartbeats 1200000 in
private theorem orbit_hits :
    ∀ u b : Fin 25, u.val.Coprime 25 → b.val.Coprime 25 → u.val≠1 → b.val%5≠1 →
      ∃ j : Fin 11, (u.val^j.val*b.val)%25∈bad25 ∨ u.val^j.val%25∈bad25 := by
  decide +kernel

private theorem factor_mem_products {G : Type*} [CommGroup G] [DecidableEq G]
    {L : List G} {q : G} (mem : q∈L) : q∈partialProducts L := by
  induction L with
  | nil => simp at mem
  | cons r L ih =>
    rcases List.mem_cons.mp mem with eq|later
    · subst r
      exact mem_union_right _ (by simpa using
        (Finset.smul_mem_smul_finset (a:=q) (partial_one L)))
    · exact mem_union_left _ (ih later)

/-- A failed translated test at scale six forces 210k+1 either to have
all factors one modulo five, or to have at most fifteen factors outside
the identity modulo twenty-five, counted with multiplicity. -/
theorem scale_six_factor_alternative {k : ℕ} (pp : (1260*k+1).Prime)
    (fail : ¬∃ x y z, Represents (1260*k+1) x y z) :
    (∀ q∈(210*k+1).primeFactorsList, q%5=1) ∨
    (210*k+1).primeFactorsList.countP (fun q => decide (q%25≠1))≤15 := by
  classical
  have oneVal : (1:ZMod 25).val=1 := by decide
  let B := 210*k+1
  let L := B.primeFactorsList
  let A := L.map (factorUnit 25)
  let S := partialProducts A
  let H := MulAction.stabilizer (ZMod 25)ˣ S
  have cp : Nat.Coprime 25 B := ((show Nat.Prime 5 by decide).coprime_iff_not_dvd.mpr
    (by dsimp [B]; omega : ¬5∣B)).pow_left 2
  have cop (q : ℕ) (mq : q∈L) : q.Coprime 25 :=
    (cp.coprime_dvd_right (Nat.dvd_of_mem_primeFactorsList mq)).symm
  have miss (z : (ZMod 25)ˣ) (hz : z∈S) : (z:ZMod 25).val∉bad25 := by
    obtain ⟨d,dd,dv⟩ := product_is_divisor L cop hz
    rw [show L.prod=B from Nat.prod_primeFactorsList (by dsimp [B]; omega)] at dd
    have residue : d%25=(z:ZMod 25).val := by simpa only [ZMod.val_natCast] using congrArg ZMod.val dv
    intro hit
    rw [←residue] at hit
    have classes : d%25=19 ∨ d%25=22 ∨ d%25=23 ∨ d%25=24 := by
      simpa only [bad25, mem_insert, mem_singleton] using hit
    have build (c : ℕ) (cd : c∣6) (cong : 25∣d+c) : False :=
      residual_scaled_shifted_avoids pp fail (m:=6) (l:=210)
        (by decide) (by decide) (by decide) cd dd cong
    rcases classes with h|h|h|h
    · exact build 6 (by decide) (by omega)
    · exact build 3 (by decide) (by omega)
    · exact build 2 (by decide) (by omega)
    · exact build 1 (by decide) (by omega)
  by_cases all : ∀ q∈L, q%5=1
  · exact .inl all
  · push Not at all
    obtain ⟨q,mq,off⟩ := all
    let b := factorUnit 25 q
    have bm : b∈S := factor_mem_products (List.mem_map.mpr ⟨q,mq,rfl⟩)
    have bq : (b:ZMod 25).val=q%25 := by rw [unit_value (cop q mq),ZMod.val_natCast]
    have bo : (b:ZMod 25).val%5≠1 := by
      simpa only [bq,Nat.mod_mod_of_dvd q (by decide : 5∣25)] using off
    have stable_only_one (u : (ZMod 25)ˣ) (hu : u∈H) : u=1 := by
      by_contra nontrivial
      have n : (u:ZMod 25).val≠1 := by
        intro eq
        apply nontrivial
        apply Units.ext
        apply ZMod.val_injective 25
        simpa only [Units.val_one, oneVal] using eq
      obtain ⟨j,hj⟩ := orbit_hits ⟨_,ZMod.val_lt _⟩ ⟨_,ZMod.val_lt _⟩
        (ZMod.val_coe_unit_coprime u) (ZMod.val_coe_unit_coprime b) n bo
      have step : u^j.val • S=S := MulAction.mem_stabilizer_iff.mp (H.pow_mem hu _)
      have mem_b : u^j.val*b∈S := by
        rw [←step]
        exact Finset.smul_mem_smul_finset bm
      have mem_1 : u^j.val∈S := by
        rw [←step]
        simpa using (Finset.smul_mem_smul_finset (a:=u^j.val) (partial_one A))
      have values (v : (ZMod 25)ˣ) :
          ((u^j.val*v : (ZMod 25)ˣ):ZMod 25).val=
            ((u:ZMod 25).val^j.val*(v:ZMod 25).val)%25 := by
        rw [Units.val_mul,Units.val_pow_eq_pow_val,
          ←ZMod.natCast_zmod_val (u:ZMod 25),←ZMod.natCast_zmod_val (v:ZMod 25),
          ←Nat.cast_pow,←Nat.cast_mul,ZMod.val_natCast]
        simp only [ZMod.val_natCast, Nat.mod_eq_of_lt (ZMod.val_lt (u:ZMod 25)),
          Nat.mod_eq_of_lt (ZMod.val_lt (v:ZMod 25))]
      rcases hj with hb|h1
      · exact miss _ mem_b (by rwa [values])
      · have hv : ((u^j.val:(ZMod 25)ˣ):ZMod 25).val=(u:ZMod 25).val^j.val%25 := by
          simpa only [mul_one, Units.val_one, oneVal] using values 1
        exact miss _ mem_1 (hv.symm ▸ h1)
    have upper : S.card≤16 := calc
      _ = (S.image fun u : (ZMod 25)ˣ => (u:ZMod 25).val).card := (card_image_of_injOn (by
        intro u _ v _ eq
        exact Units.ext (ZMod.val_injective 25 eq))).symm
      _ ≤ ((range 25).filter fun t => t.Coprime 25 ∧ t∉bad25).card :=
        card_le_card fun d md => by
          obtain ⟨u,mu,rfl⟩ := mem_image.mp md
          exact mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt _),
            ZMod.val_coe_unit_coprime u,miss _ mu⟩
      _ = 16 := by decide +kernel
    have low := product_stabilizer_growth A
    change A.countP (fun g => decide (g • S ≠ S))+1≤S.card at low
    have lift : L.countP (fun q => decide (q%25≠1))≤
        A.countP (fun g => decide (g • S≠S)) := by
      dsimp [A]
      rw [List.countP_map]
      apply List.countP_mono_left
      intro r mr rr
      simp only [Function.comp_apply,decide_eq_true_eq] at *
      intro stable
      have eq := stable_only_one _ (MulAction.mem_stabilizer_iff.mpr stable)
      have val : (factorUnit 25 r : ZMod 25).val = 1 := by simp only [eq, Units.val_one, oneVal]
      rw [unit_value (cop r mr),ZMod.val_natCast] at val
      exact rr val
    exact .inr (by change L.countP (fun q => decide (q%25≠1))≤15; omega)

#print axioms scale_six_factor_alternative

end Erdos242Egyptian
