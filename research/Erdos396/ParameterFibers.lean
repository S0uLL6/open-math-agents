module

public import DigitMass
public import Mathlib.RingTheory.ZMod.UnitsCyclic

@[expose] public section

namespace Erdos396.LocalCarries

open Finset

/-- A fiber for the common polynomial endpoint on one prime-power period. -/
def parameterFiber (D R p k v : ℕ) : Finset ℕ :=
  (range (p^k)).filter (fun t => D*t^R≡v [MOD p^k])

/-- Each regular residue of D*t^R has at most R preimages. This uses the
cyclic group of units modulo an odd prime power and holds even when p|R. -/
theorem parameterFiber_card {D R p k v : ℕ} (hp : p.Prime) (odd : p≠2)
    (hr : 0<R) (hk : 0<k) (regular : ¬p∣v) :
    (parameterFiber D R p k v).card≤R := by
  classical
  let m := p^k
  let : NeZero m := ⟨pow_ne_zero _ hp.ne_zero⟩
  let : IsCyclic (ZMod m)ˣ := ZMod.isCyclic_units_of_prime_pow p hp odd k
  let S := parameterFiber D R p k v
  by_cases existsRoot : S.Nonempty
  · obtain ⟨a,ha⟩ := existsRoot
    have rootInfo (t : ℕ) (ht : t∈S) :
        t<m ∧ D*t^R≡v [MOD m] ∧ D.Coprime m ∧ t.Coprime m := by
      obtain ⟨lt,root⟩ := Finset.mem_filter.mp ht
      have coprime : ¬p∣D*t^R := fun divides =>
        regular ((root.dvd_iff (dvd_pow_self p hk.ne')).mp divides)
      have notD : ¬p∣D := fun d => coprime (d.trans (dvd_mul_right D (t^R)))
      have notT : ¬p∣t := fun d =>
        coprime ((d.trans (dvd_pow_self t hr.ne')).trans (dvd_mul_left (t^R) D))
      exact ⟨Finset.mem_range.mp lt,root,(hp.coprime_iff_not_dvd.mpr notD).symm.pow_right k,
        (hp.coprime_iff_not_dvd.mpr notT).symm.pow_right k⟩
    let U (t : ℕ) : (ZMod m)ˣ := if c : t.Coprime m then ZMod.unitOfCoprime t c else 1
    have uv (t : ℕ) (ht : t∈S) : ((U t : (ZMod m)ˣ) : ZMod m) = t := by
      have tag := (rootInfo t ht).2.2.2
      rw [show U t=ZMod.unitOfCoprime t tag from dif_pos tag]
      rfl
    let roots : Finset (ZMod m)ˣ := Finset.univ.filter (fun x => x^R=1)
    have hbase := rootInfo a ha
    have bound : S.card≤roots.card := by
      apply Finset.card_le_card_of_injOn (fun t => U t/U a)
      · intro t ht
        have h := rootInfo t ht
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _,?_⟩
        rw [div_pow,div_eq_one]
        apply Units.ext
        simp only [Units.val_pow_eq_pow_val,uv t ht,uv a ha]
        have unitD := (ZMod.isUnit_iff_coprime D m).mpr h.2.2.1
        have prod := (ZMod.natCast_eq_natCast_iff _ _ m).mpr (h.2.1.trans hbase.2.1.symm)
        push_cast at prod
        obtain ⟨d,hd⟩ := unitD
        rw [←hd] at prod
        simpa only [←mul_assoc,Units.inv_mul,one_mul] using congrArg (fun z => (↑(d⁻¹):ZMod m)*z) prod
      · intro j hj k' hk' eq
        have eql : U j=U k' := div_left_inj.mp eq
        have castEq := congrArg (fun u : (ZMod m)ˣ => (u : ZMod m)) eql
        rw [uv j hj,uv k' hk'] at castEq
        have val := congrArg ZMod.val castEq
        simpa only [ZMod.val_natCast_of_lt (rootInfo j hj).1,
          ZMod.val_natCast_of_lt (rootInfo k' hk').1] using val
    exact bound.trans (IsCyclic.card_pow_eq_one_le hr)
  · rw [show parameterFiber D R p k v=∅ from Finset.not_nonempty_iff_eq_empty.mp existsRoot]
    simp

/-- The bad site residues translated by the offset give regular targets
for the polynomial parameter. -/
def badParameterResidues (D R s p h : ℕ) : Finset ℕ :=
  ((range (p^(2*h+1))).filter (digitReject p h)).biUnion
    (fun v => parameterFiber D R p (2*h+1) (v+s))

theorem badParameterResidues_card {D R s p h : ℕ} (hp : p.Prime) (odd : p≠2)
    (hR : 0<R) (hs : 0<s) (hsp : s<p) :
    (badParameterResidues D R s p h).card≤R*(digitWeight p)^h := by
  let S := (range (p^(2*h+1))).filter (digitReject p h)
  have each (v : ℕ) (hv : v∈S) : (parameterFiber D R p (2*h+1) (v+s)).card≤R := by
    have hvbad := (Finset.mem_filter.mp hv).2
    have pd : p∣v := (dvd_pow_self p (Nat.succ_ne_zero _)).trans hvbad
    apply parameterFiber_card hp odd hR (by omega)
    exact fun dv => Nat.not_dvd_of_pos_of_lt hs hsp ((Nat.dvd_add_iff_right pd).mpr dv)
  calc
    _ ≤ ∑ v∈S, (parameterFiber D R p (2*h+1) (v+s)).card := Finset.card_biUnion_le
    _ ≤ ∑ _v∈S, R := Finset.sum_le_sum each
    _ = _ := by rw [Finset.sum_const,Nat.nsmul_eq_mul,show S.card=(digitWeight p)^h from reject_count p h hp.pos,Nat.mul_comm]

theorem mem_badParameterResidues {D R s p t h : ℕ} (hp : p.Prime)
    (positive : s<D*t^R) (bad : (D*t^R-s).centralBinom.factorization p<
      (D*t^R-s).factorization p) :
    t%p^(2*h+1)∈badParameterResidues D R s p h := by
  let m := D*t^R-s
  let z := p^(2*h+1)
  have pos : 0<z := pow_pos hp.pos _
  have msmall := Nat.mod_lt m pos
  have reject : digitReject p h m := reject_of_failure hp (by omega : 0<m) h bad
  have rem : m%z≡m [MOD z] := Nat.mod_modEq _ _
  apply Finset.mem_biUnion.mpr
  refine ⟨m%z,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr msmall,
    (digitReject_of_mod rem).mpr reject⟩,Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.mod_lt t pos),?_⟩⟩
  calc
    _ ≡ D*t^R [MOD z] := (Nat.mod_modEq t z).pow R |>.mul_left D
    _ = m+s := (Nat.sub_add_cancel positive.le).symm
    _ ≡ m%z+s [MOD z] := rem.symm.add_right s

end Erdos396.LocalCarries
