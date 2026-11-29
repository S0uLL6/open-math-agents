module
public import SubgroupFactors
public section

namespace Erdos242Egyptian

private theorem reaches_minus_one : ∀ q : Fin 34, q.val.Coprime 34 → q.val≠1 →
    ∃ j : Fin 16, q.val^j.val % 34=33 := by
  decide +kernel

/-- At most seven factors, counted with their multiplicities, of 34a+7 can
differ from 1 modulo 34 if 5/(5a+1) has no strictly ordered representation. -/
theorem seven_nonprincipal_factors {a : ℕ} (pp : (5*a+1).Prime)
    (fail : ¬∃ x y z, Represents (5*a+1) x y z) :
    (34*a+7).primeFactorsList.countP (fun q => decide (q%34≠1))≤7 := by
  classical
  let B := 34*a+7
  have miss := exception_subgroups_at_every_index pp fail 7 (by decide)
  obtain ⟨H,neg,bound⟩ := miss
  change Subgroup (ZMod 34)ˣ at H
  change (-1:(ZMod 34)ˣ)∉H at neg
  change 2*B.primeFactorsList.countP (fun q => decide (factorUnit 34 q∉H))+2≤H.index at bound
  have idx : H.index≤16 := by
    have card : Nat.card (ZMod 34)ˣ=16 := by
      rw [Nat.card_eq_fintype_card,ZMod.card_units_eq_totient]; decide
    exact Nat.le_of_dvd (by decide) (card ▸ H.index_dvd_card)
  have cp : Nat.Coprime 34 B := dual_linear_coprime a 7 (by decide)
  have outside {q : ℕ} (hq : q∈B.primeFactorsList) (hn : q%34≠1) : factorUnit 34 q∉H := by
    intro inH
    have qc := (cp.coprime_dvd_right (Nat.dvd_of_mem_primeFactorsList hq)).symm
    obtain ⟨j,hj⟩ := reaches_minus_one ⟨q%34,Nat.mod_lt _ (by decide)⟩
      ((Nat.mod_modEq q 34).gcd_eq.trans qc) hn
    have eq : (factorUnit 34 q)^j.val=(-1:(ZMod 34)ˣ) := by
      apply Units.ext
      rw [Units.val_pow_eq_pow_val]
      have val : (factorUnit 34 q : ZMod 34)=(q:ZMod 34) := unit_value qc
      rw [val,←Nat.cast_pow]
      have qm : q^j.val ≡ 33 [MOD 34] := ((Nat.mod_modEq q 34).symm.pow j.val).trans hj
      exact ((ZMod.natCast_eq_natCast_iff _ _ 34).mpr qm).trans (by decide)
    exact neg (eq ▸ H.pow_mem inH j.val)
  have count := List.countP_mono_left (l:=B.primeFactorsList) (p:=fun q => decide (q%34≠1))
    (q:=fun q => decide (factorUnit 34 q∉H)) (by
      intro q hq hn
      simp only [decide_eq_true_eq] at hn ⊢
      exact outside hq hn)
  have cap : B.primeFactorsList.countP (fun q => decide (factorUnit 34 q∉H))≤7 := by omega
  exact count.trans cap

/-- For residual a=252k, the forced factor 7 consumes one place. -/
theorem six_cofactor_exceptions {k : ℕ} (pp : (1260*k+1).Prime)
    (fail : ¬∃ x y z, Represents (1260*k+1) x y z) :
    (1224*k+1).primeFactorsList.countP (fun q => decide (q%34≠1))≤6 := by
  have eq : 1260*k+1=5*(252*k)+1 := by omega
  rw [eq] at pp fail
  have count := seven_nonprincipal_factors pp fail
  rw [show 34*(252*k)+7=7*(1224*k+1) by ring] at count
  have p7 : Nat.Prime 7 := by decide
  have perm := Nat.perm_primeFactorsList_mul (a:=7) (b:=1224*k+1) (by decide) (by omega)
  have identities := perm.countP_eq (p:=fun q => decide (q%34≠1))
  rw [List.countP_append,Nat.primeFactorsList_prime p7] at identities
  simp only [List.countP_cons,List.countP_nil] at identities
  rw [if_pos (by decide : decide (7%34≠1)=true)] at identities
  omega

#print axioms seven_nonprincipal_factors
#print axioms six_cofactor_exceptions

end Erdos242Egyptian
