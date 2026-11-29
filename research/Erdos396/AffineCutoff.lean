module

public import PowerCutoff

@[expose] public section

namespace Erdos396.LocalCarries

open Finset

/-- An invertible affine change of parameter preserves the residue count
up to the usual incomplete-period error. -/
theorem affine_residues_card {A N a d z : ℕ} (hz : 0<z) (co : z.Coprime d) (S : Finset ℕ) :
    ((Ico A (A+N)).filter (fun t => (a+d*t)%z∈S)).card≤(N/z+1)*S.card := by
  let U := (range z).filter (fun t => (a+d*t)%z∈S)
  have size : U.card≤S.card := by
    apply Finset.card_le_card_of_injOn (fun t => (a+d*t)%z)
    · intro t ht; exact (Finset.mem_filter.mp ht).2
    · intro i hi j hj eq
      have h : a+d*i ≡ a+d*j [MOD z] := eq
      have cancel := Nat.ModEq.cancel_left_of_coprime co (h.add_left_cancel' a)
      change i%z=j%z at cancel
      rw [Nat.mod_eq_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hi).1),
        Nat.mod_eq_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)] at cancel
      exact cancel
  have subset : (Ico A (A+N)).filter (fun t => (a+d*t)%z∈S) ⊆
      (Ico A (A+N)).filter (fun t => t%z∈U) := by
    intro t ht
    obtain ⟨rangeT,visit⟩ := Finset.mem_filter.mp ht
    have eq := ((Nat.mod_modEq t z).mul_left d).add_left a
    change (a+d*(t%z))%z=(a+d*t)%z at eq
    exact Finset.mem_filter.mpr ⟨rangeT,Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.mod_lt t hz),eq ▸ visit⟩⟩
  exact (Finset.card_le_card subset).trans ((interval_residues_card A N z hz U).trans (Nat.mul_le_mul_left _ size))

/-- The same positive-power cutoff can be imposed in any specified
arithmetic progression of the original parameter. Primes dividing its
modulus are controlled separately by the chosen residue class. -/
theorem affine_parameter_cutoff (D R L J A N a d : ℕ) (hr : 0<R)
    (fit : (2^(2^J))^(2*digitDepth L R+1)≤N)
    (positive : ∀ t∈Ico A (A+N), L<D*(a+d*t)^R) :
    ∃ t∈Ico A (A+N), ∀ s : ℕ, 0<s → s≤L →
      ∀ p : ℕ, p.Prime → p≠2 → L<p → p<2^(2^J) → ¬p∣d →
        (D*(a+d*t)^R-s).factorization p≤(D*(a+d*t)^R-s).centralBinom.factorization p := by
  classical
  obtain ⟨P,depth,primes,contains,margin⟩ := parameter_cutoff_budget R L J N fit
  let S := P.filter (fun p => ¬p∣d)
  let z (p : ℕ) := p^(2*depth p+1)
  let cost (p : ℕ) := (N/z p+1)*R*(digitWeight p)^(depth p)
  let failures (s p : ℕ) := (Ico A (A+N)).filter (fun t =>
    (a+d*t)%z p∈badParameterResidues D R s p (depth p))
  let excluded := (range L).biUnion (fun i => S.biUnion (fun p => failures (i+1) p))
  have sitebound (i : ℕ) (hi : i∈range L) (p : ℕ) (mem : p∈S) :
      (failures (i+1) p).card≤cost p := by
    obtain ⟨pin,inc⟩ := Finset.mem_filter.mp mem
    obtain ⟨prime,odd,big⟩ := primes p pin
    have il := Finset.mem_range.mp hi
    have co : (z p).Coprime d := (prime.coprime_iff_not_dvd.mpr inc).pow_left _
    have local' := badParameterResidues_card (D:=D) (h:=depth p) prime odd hr
      (Nat.succ_pos i) (by omega : i+1<p)
    exact (affine_residues_card (A:=A) (N:=N) (a:=a) (pow_pos prime.pos _) co _).trans
      (by dsimp only [cost]; rw [Nat.mul_assoc];exact Nat.mul_le_mul_left _ local')
  have sum : (∑ p∈S, cost p)≤∑ p∈P, cost p :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (by intros;omega)
  have total : excluded.card≤L*(∑ p∈P,cost p) := calc
    _ ≤ ∑ i∈range L, (S.biUnion (fun p => failures (i+1) p)).card := Finset.card_biUnion_le
    _ ≤ ∑ i∈range L, ∑ p∈S, cost p :=
      Finset.sum_le_sum (fun i hi => Finset.card_biUnion_le.trans (Finset.sum_le_sum (sitebound i hi)))
    _ = L*(∑ p∈S, cost p) := by simp
    _ ≤ _ := Nat.mul_le_mul_left _ sum
  change 2*(L*∑ p∈P,cost p)<N at margin
  have gap : excluded.card<(Ico A (A+N)).card := by simp;omega
  obtain ⟨t,ht,out⟩ := Finset.exists_mem_notMem_of_card_lt_card gap
  refine ⟨t,ht,?_⟩
  intro s hs hsL p hp odd big cap unit
  have mem : p∈S := Finset.mem_filter.mpr ⟨contains p hp odd big cap,unit⟩
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  by_contra! bad
  apply out
  refine Finset.mem_biUnion.mpr ⟨i,Finset.mem_range.mpr (by omega),Finset.mem_biUnion.mpr
    ⟨p,mem,Finset.mem_filter.mpr ⟨ht,?_⟩⟩⟩
  exact mem_badParameterResidues hp (hsL.trans_lt (positive t ht)) bad

end Erdos396.LocalCarries
