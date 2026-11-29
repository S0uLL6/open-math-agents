import SeedBudget.MissingLayers
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

namespace Erdos1052SeedBudget
open Polynomial Finset ArithmeticFunction
open scoped ArithmeticFunction.Omega

private noncomputable def cost (P : ℕ → Prop) (z : ℕ) : ℕ := by
  classical
  exact Ω z - (z.primeFactors.filter P).card

private theorem cost_mul (P : ℕ → Prop) {x y : ℕ} (xp : x≠0) (yp : y≠0) :
    cost P x + cost P y ≤ cost P (x*y) := by
  classical
  have lim (w : ℕ) : (w.primeFactors.filter P).card ≤ Ω w := by
    apply (card_le_card (filter_subset _ _)).trans
    rw [cardFactors_apply,←Nat.toFinset_factors]
    exact List.toFinset_card_le _
  have a := lim x
  have b := lim y
  have bound := card_union_le (x.primeFactors.filter P) (y.primeFactors.filter P)
  simp only [cost,cardFactors_mul xp yp,Nat.primeFactors_mul xp yp,filter_union]
  omega

private theorem cost_list (P : ℕ → Prop) (L : List ℕ) (nz : L.prod≠0) :
    (L.map (cost P)).sum ≤ cost P L.prod := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    change x*xs.prod≠0 at nz
    have le := cost_mul P (left_ne_zero_of_mul nz) (right_ne_zero_of_mul nz)
    simpa using (Nat.add_le_add_left (ih (right_ne_zero_of_mul nz)) (cost P x)).trans le

noncomputable def cell (X d : ℕ) := (eval (X:ℤ) (cyclotomic (2*d) ℤ)).toNat

private theorem cell_cast {X : ℕ} (gt : 1<X) (d : ℕ) :
    (cell X d : ℤ)=eval (X:ℤ) (cyclotomic (2*d) ℤ) :=
  Int.toNat_of_nonneg (cyclotomic_pos' _ (by exact_mod_cast gt : (1:ℤ)<X)).le

private theorem cell_product {X : ℕ} (gt : 1<X) {ps : List ℕ} (hp : validLayers ps) :
    ((layerIndices ps).map (cell X)).prod=X^ps.prod+1 := by
  exact_mod_cast (show ((((layerIndices ps).map (cell X)).prod : ℕ) : ℤ)=(X:ℤ)^ps.prod+1 from by
    rw [Nat.cast_list_prod,List.map_map]
    simpa [Function.comp_def,cell_cast gt] using layer_product hp (X:ℤ))

theorem cell_residue {X : ℕ} (gt : 1<X) (ev : Even X) {ps : List ℕ}
    (hp : validLayers ps) {d : ℕ} (hd : d∈layerIndices ps) :
    (cell X d : ZMod (2*X))=1+(X : ZMod (2*X)) := by
  let R := ZMod (2*X)
  have zero : (2:R)*X=0 := by simpa only [Nat.cast_mul,Nat.cast_ofNat] using (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_refl (2*X))
  have sq : (X:R)^2=0 := by
    obtain ⟨k,hk⟩ := ev
    have eq : (X:R)=2*(k:R) := by
      calc
        (X:R) = ((2*k : ℕ):R) := congrArg (fun n : ℕ => (n:R)) (by omega)
        _ = _ := by dsimp [R]; push_cast; rfl
    linear_combination (X:R)*eq + (k:R)*zero
  have h := layer_nilpotent_residue (X:R) sq (by linear_combination zero) hp hd
  have cast := cyclotomic.eval_apply (X:ℤ) (2*d) (Int.castRingHom R)
  rw [←cell_cast gt d] at cast
  simpa [R] using cast.symm.trans (by simpa [R] using h)

theorem sum_unmatched_cells {n X : ℕ} (hn : RegisteredNumber n) (gt : 1<X)
    {ps : List ℕ} (hp : validLayers ps) (dv : X^ps.prod+1 ∣ 2^(padicValNat 2 n)+1) :
    (((layerIndices ps).map (cell X)).map unmatchedMultiplicity).sum ≤ (interiorFactors n).card+13 := by
  let L := (layerIndices ps).map (cell X)
  have pr : L.prod=X^ps.prod+1 := cell_product gt hp
  have sum := cost_list MersenneEndpoint L (by rw [pr]; omega)
  change (L.map unmatchedMultiplicity).sum ≤ unmatchedMultiplicity L.prod at sum
  rw [pr] at sum
  exact sum.trans ((unmatched_mono (by positivity) dv).trans (unmatched_seed_bound hn))

private theorem positive_cost {X : ℕ} (P : ℕ → Prop)
    (one : ∀ q, q.Prime → P q → (q : ZMod (2*X))=1) {z : ℕ} (zp : z≠0)
    (ne : (z : ZMod (2*X))≠1) : 1≤cost P z := by
  classical
  induction z using induction_on_primes with
  | zero => contradiction
  | one => simp at ne
  | prime_mul q z qp ih =>
    have nz := right_ne_zero_of_mul zp
    have plus := cost_mul P qp.ne_zero nz
    by_cases good : P q
    · have bad : (z : ZMod (2*X))≠1 := by
        intro hz
        exact ne (by rw [Nat.cast_mul,one q qp good,hz,one_mul])
      have := ih nz bad
      omega
    · have paid : cost P q=1 := by simp [cost,cardFactors_apply_prime qp,qp.primeFactors,Finset.filter_singleton,good]
      omega

/-- The full squarefree divisor lattice forces exponentially many compatible
seed roots whose predecessor is not divisible by 2X. -/
theorem bounded_shift_count {n e v : ℕ} (hn : RegisteredNumber n) (ov : Odd v)
    (form : padicValNat 2 n=2^e*v) :
    let X := 2^(2^e)
    let z := 2^(padicValNat 2 n)+1
    2^v.primeFactors.card ≤ (interiorFactors n).card+13+
      ((matchedPrimes z).filter (fun q => ¬(2*X ∣ q-1))).card := by
  classical
  intro X z
  let ps := v.primeFactors.toList
  have hv : validLayers ps := valid_of_primes (Finset.nodup_toList _) (by
    intro p hp
    have h : p ∈ v.primeFactors := by simpa [ps] using hp
    obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp h
    obtain ⟨t,ht⟩ := ov.of_dvd_nat dv
    exact ⟨pr,by have := pr.two_le; omega⟩)
  have gt : 1<X := Nat.one_lt_pow (Nat.two_pow_pos e).ne' (by decide)
  have even : Even X := even_iff_two_dvd.mpr (dvd_pow_self 2 (Nat.two_pow_pos e).ne')
  let L := (layerIndices ps).map (cell X)
  have pr : L.prod=X^ps.prod+1 := cell_product gt hv
  let P := fun q : ℕ => MersenneEndpoint q ∧ 2*X ∣ q-1
  have pay (a : ℕ) (ha : a∈L) : 1≤cost P a := by
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp ha
    have eq := cell_residue gt even hv hd
    have nz : cell X d≠0 := by
      intro zero
      have mem := List.prod_eq_zero_iff.mpr (show 0∈L from zero ▸ List.mem_map.mpr ⟨d,hd,rfl⟩)
      omega
    refine positive_cost (X:=X) P ?_ nz ?_
    · intro q qp good
      have dv := (ZMod.natCast_eq_zero_iff _ _).mpr good.2
      rw [Nat.cast_sub qp.pos,Nat.cast_one] at dv
      exact sub_eq_zero.mp dv
    · rw [eq]
      intro h
      have zero : (X : ZMod (2*X))=0 := by linear_combination h
      have dv := (ZMod.natCast_eq_zero_iff _ _).mp zero
      have := Nat.le_of_dvd (by omega : 0<X) dv
      omega
  have count (l : List ℕ) (all : ∀ x∈l, 1≤cost P x) : l.length≤(l.map (cost P)).sum := by
    induction l with
    | nil => simp
    | cons x l ih =>
      have hx := all x (by simp)
      have hl := ih (fun y hy => all y (by simp [hy]))
      simp only [List.length_cons,List.map_cons,List.sum_cons]
      omega
  have len : L.length=2^v.primeFactors.card := by simp [L,layer_count,ps]
  obtain ⟨w,hw⟩ := (show ps.prod∣v by simpa [ps,prod_toList] using Nat.prod_primeFactors_dvd v)
  have ow := ov.of_dvd_nat (hw ▸ dvd_mul_left w ps.prod)
  have div : L.prod∣z := by
    rw [pr]
    change _ ∣ 2^(padicValNat 2 n)+1
    rw [form,hw,←Nat.mul_assoc,pow_mul]
    simpa only [X,pow_mul,one_pow] using Odd.nat_add_dvd_pow_add_pow (X^ps.prod) 1 ow
  obtain ⟨c,hc⟩ := div
  have zpos : z≠0 := Nat.succ_ne_zero _
  have prodpos : L.prod≠0 := by rw [pr]; omega
  have mono := cost_mul P prodpos (right_ne_zero_of_mul (hc ▸ zpos))
  rw [←hc] at mono
  have bound := (count L pay).trans (cost_list P L prodpos)
  rw [len] at bound
  have split := (matchedPrimes z).card_filter_add_card_filter_not (fun q => 2*X ∣ q-1)
  have eq : (matchedPrimes z).filter (fun q => 2*X ∣ q-1) = z.primeFactors.filter P := by
    ext q
    simp [matchedPrimes,P,and_assoc]
  rw [eq] at split
  have budget := unmatched_seed_bound hn
  change Ω z-(matchedPrimes z).card ≤ _ at budget
  have same : cost P z = Ω z-(z.primeFactors.filter P).card := by
    unfold cost
    congr 2
    ext q
    simp
  rw [same] at mono
  omega

/-- At dyadic valuation two, every compatible root seen by the cell bound
is eight times a Mersenne prime minus seven. -/
theorem four_shift_eq_three {v q s j : ℕ} (qp : q.Prime) (q2 : q≠2)
    (root : q∣2^(4*v)+1) (small : ¬32 ∣ q-1) (mark : s%24=7)
    (edge : q-1=2^j*(s-1)) : j=3 := by
  let : Fact q.Prime := ⟨qp⟩
  have h8 : 8 ∣ q-1 := dyadic_seed_order qp q2 (show 2^2 ∣ 4*v from ⟨v,rfl⟩) root
  obtain ⟨k,hk⟩ := h8
  have mod8 : q%8=1 := by have := qp.two_le; omega
  obtain ⟨y,hy⟩ := (ZMod.exists_sq_eq_two_iff q2).mpr (Or.inl mod8)
  have nz : (2:ZMod q)≠0 := fun h => q2 ((Nat.prime_dvd_prime_iff_eq qp Nat.prime_two).mp
    ((ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h)))
  have yn : y≠0 := by intro eq; rw [eq,zero_mul] at hy; exact nz hy
  have neg : (y^v)^8 = -1 := by
    have zero := (ZMod.natCast_eq_zero_iff _ _).mpr root
    push_cast at zero
    rw [hy,←pow_two] at zero
    rw [←pow_mul,show v*8=2*(4*v) by ring,pow_mul]
    linear_combination zero
  have h16 : 16 ∣ q-1 := by
    by_contra no
    have ok : Odd k := by exact ⟨k/2,by omega⟩
    have ferm := ZMod.pow_card_sub_one_eq_one (pow_ne_zero v yn)
    rw [hk,pow_mul,neg,ok.neg_pow,one_pow] at ferm
    exact nz (by linear_combination -ferm)
  have upper : j≤3 := by
    by_contra! high
    have dv := pow_dvd_pow 2 (show 4≤j by omega)
    have ds : 2∣s-1 := by omega
    exact small (edge ▸ Nat.mul_dvd_mul dv ds)
  have eq : j=3 := by interval_cases j <;> norm_num at edge <;> omega
  exact eq

theorem four_times_odd_root {v q : ℕ} (qp : q.Prime) (q2 : q≠2)
    (root : q∣2^(4*v)+1) (small : ¬32 ∣ q-1) (ep : MersenneEndpoint q) :
    ∃ s t : ℕ, s.Prime ∧ s+1=2^t ∧ q+7=8*s := by
  obtain ⟨s,m,j,mark,sp,pure,edge⟩ := ep
  have eq := four_shift_eq_three qp q2 root small mark edge
  rw [eq] at edge
  exact ⟨s,m+1,sp,pure,by norm_num at edge; have := qp.two_le; omega⟩

open Classical in
theorem eight_mersenne_count {n v : ℕ} (hn : RegisteredNumber n) (ov : Odd v)
    (form : padicValNat 2 n=4*v) :
    let z := 2^(padicValNat 2 n)+1
    2^v.primeFactors.card ≤ (interiorFactors n).card+13+
      (z.primeFactors.filter (fun q => ∃ s t : ℕ, s.Prime ∧ s+1=2^t ∧ q+7=8*s)).card := by
  classical
  intro z
  have bound := bounded_shift_count (e:=2) hn ov form
  have sub : (matchedPrimes z).filter (fun q => ¬32 ∣ q-1) ⊆
      z.primeFactors.filter (fun q => ∃ s t : ℕ, s.Prime ∧ s+1=2^t ∧ q+7=8*s) := by
    intro q h
    obtain ⟨mem,small⟩ := mem_filter.mp h
    obtain ⟨f,ep⟩ := mem_filter.mp mem
    have root := Nat.dvd_of_mem_primeFactors f
    change q ∣ 2^(padicValNat 2 n)+1 at root
    rw [form] at root
    have ns : q≠2 := by
      rintro rfl
      have d : 2 ∣ 2^(4*v) := dvd_pow_self 2 (Nat.mul_ne_zero (by decide) ov.pos.ne')
      omega
    exact mem_filter.mpr ⟨f,four_times_odd_root (Nat.prime_of_mem_primeFactors f) ns root small ep⟩
  exact bound.trans (Nat.add_le_add_left (card_le_card sub) _)

/-- Each prime in this set actually divides a registered seed with the
specified dyadic valuation of a. -/
def shiftRoots (e j : ℕ) : Set ℕ := {q | q.Prime ∧
  (∃ s t : ℕ, s.Prime ∧ s%24=7 ∧ s+1=2^t ∧ q-1=2^j*(s-1)) ∧
  ∃ n v : ℕ, RegisteredNumber n ∧ Odd v ∧ padicValNat 2 n=2^e*v ∧ q ∣ 2^(padicValNat 2 n)+1}

private theorem fixed_shift_count {e : ℕ}
    (fin : ∀ j, e≤j → j<2^e → (shiftRoots e j).Finite) :
    ∃ B : ℕ, ∀ n v, RegisteredNumber n → Odd v → padicValNat 2 n=2^e*v →
      2^v.primeFactors.card ≤ (interiorFactors n).card+13+B := by
  classical
  let F := ⋃ j ∈ (Ico e (2^e) : Finset ℕ), shiftRoots e j
  have finite : F.Finite := (Ico e (2^e)).finite_toSet.biUnion
    (fun j h => fin j (mem_Ico.mp h).1 (mem_Ico.mp h).2)
  refine ⟨finite.toFinset.card,?_⟩
  intro n v hn ov form
  let z := 2^(padicValNat 2 n)+1
  let X := 2^(2^e)
  have sub : (matchedPrimes z).filter (fun q => ¬2*X∣q-1) ⊆ finite.toFinset := by
    intro q h
    obtain ⟨mem,small⟩ := mem_filter.mp h
    obtain ⟨fact,s,m,j,seven,sp,pure,edge⟩ := mem_filter.mp mem
    have qp := Nat.prime_of_mem_primeFactors fact
    have root := Nat.dvd_of_mem_primeFactors fact
    have nz : q≠2 := by
      rintro rfl
      have a : 0<padicValNat 2 n := form ▸ Nat.mul_pos (Nat.two_pow_pos _) ov.pos
      have d : 2 ∣ 2^(padicValNat 2 n) := dvd_pow_self 2 a.ne'
      change 2 ∣ 2^(padicValNat 2 n)+1 at root
      omega
    have dv := dyadic_seed_order qp nz (show 2^e∣padicValNat 2 n from ⟨v,form⟩) root
    have exactVal : padicValNat 2 (q-1)=j+1 := by
      rw [edge,padicValNat.mul (Nat.two_pow_pos _).ne' (by omega)]
      rw [padicValNat.prime_pow]
      have val : padicValNat 2 (s-1)=1 := by
        have d2 : 2^1∣s-1 := by omega
        have d4 : ¬2^2∣s-1 := by omega
        rw [padicValNat_dvd_iff_le (by omega : s-1≠0)] at d2 d4
        omega
      rw [val]
    have lower := (padicValNat_dvd_iff_le (by have := qp.one_lt; omega : q-1≠0)).mp dv
    have upper : j<2^e := by
      by_contra! bad
      have d : 2^(2^e+1) ∣ q-1 := (padicValNat_dvd_iff_le (by have := qp.one_lt; omega)).mpr (by omega)
      exact small (by simpa only [X,pow_succ,Nat.mul_comm] using d)
    apply finite.mem_toFinset.mpr
    exact Set.mem_iUnion.mpr ⟨j,Set.mem_iUnion.mpr ⟨mem_Ico.mpr ⟨by omega,upper⟩,
      qp,⟨s,m+1,sp,seven,pure,edge⟩,n,v,hn,ov,form,root⟩⟩
  exact (bounded_shift_count hn ov form).trans (Nat.add_le_add_left (card_le_card sub) _)

/-- Failure with bounded interior count would require infinitely many
simultaneous prime pairs for one fixed positive shift in one even branch. -/
theorem failure_forces_fixed_shift {M : ℕ}
    (interior : ∀ n, RegisteredNumber n → (interiorFactors n).card ≤ M)
    (fails : ¬OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3) :
    ∃ e j : ℕ, 0<e ∧ e≤j ∧ j<2^e ∧ (shiftRoots e j).Infinite := by
  classical
  by_contra! no
  apply fails
  rw [exact_H3_iff_interior_and_distinct_even]
  let H := 2*startCut (2*M+43)
  have all (e : ℕ) : ∃ B : ℕ, ∀ n v, RegisteredNumber n → Odd v → padicValNat 2 n=2^e*v →
      0<e → 2^v.primeFactors.card ≤ (interiorFactors n).card+13+B := by
    by_cases pos : 0<e
    · obtain ⟨B,cap⟩ := fixed_shift_count (e:=e) (fun j lo hi => no e j pos lo hi)
      exact ⟨B,fun n v hn ov form _ => cap n v hn ov form⟩
    · exact ⟨0,fun _ _ _ _ _ h => False.elim (pos h)⟩
  choose B cap using all
  refine ⟨M+13+(range H).sup B,?_⟩
  intro n hn
  have mi := interior n hn
  refine ⟨by omega,?_⟩
  intro e v ep ov form
  have ed := interior_dyadic_bound hn.1 hn.2.1 hn.2.2.1 mi (show 2^e ∣ padicValNat 2 n from ⟨v,form⟩)
  have hi := le_sup (f:=B) (mem_range.mpr (show e<H from ed))
  have upper := cap e n v hn ov form ep
  have lower := Nat.lt_two_pow_self (n:=v.primeFactors.card)
  omega

end Erdos1052SeedBudget
