module
public import QuotientStabilizer
public section

open scoped Pointwise

namespace Erdos242Egyptian

/-- The value on nonunits is immaterial when this map is used on divisors
of a number coprime to t. -/
def factorUnit (t q : ℕ) : (ZMod t)ˣ :=
  if h : q.Coprime t then ZMod.unitOfCoprime q h else 1

theorem unit_value {t q : ℕ} (h : q.Coprime t) :
    (factorUnit t q : ZMod t)=(q:ZMod t) := by
  unfold factorUnit
  rw [dif_pos h]
  exact ZMod.coe_unitOfCoprime q h

private theorem units_product_value {t : ℕ} (L : List ℕ) (h : ∀ q∈L, q.Coprime t) :
    (((L.map (factorUnit t)).prod : (ZMod t)ˣ) : ZMod t)=(L.prod:ZMod t) := by
  induction L with
  | nil => simp
  | cons q L ih =>
    simp only [List.map_cons,List.prod_cons,Units.val_mul,Nat.cast_mul]
    rw [unit_value (h q (by simp)),ih (fun q hq => h q (by simp [hq]))]

private theorem product_is_divisor {t : ℕ} (L : List ℕ) (hc : ∀ q∈L, q.Coprime t)
    {z : (ZMod t)ˣ} (hz : z∈partialProducts (L.map (factorUnit t))) :
    ∃ e : ℕ, e∣L.prod ∧ (e:ZMod t)=(z:ZMod t) := by
  induction L generalizing z with
  | nil =>
    have zz : z=1 := by simpa [partialProducts] using hz
    exact ⟨1,by simp,by simp [zz]⟩
  | cons q L ih =>
    have rest : ∀ w∈L, w.Coprime t := fun w hw => hc w (by simp [hw])
    change z∈partialProducts (L.map (factorUnit t)) ∪ factorUnit t q • _ at hz
    rcases Finset.mem_union.mp hz with h|h
    · obtain ⟨e,ed,ev⟩ := ih rest h
      exact ⟨e,ed.trans (dvd_mul_left _ _),ev⟩
    · obtain ⟨w,hw,rfl⟩ := Finset.mem_smul_finset.mp h
      obtain ⟨e,ed,ev⟩ := ih rest hw
      refine ⟨q*e,Nat.mul_dvd_mul dvd_rfl ed,?_⟩
      change (↑(q*e):ZMod t)=(factorUnit t q * w : (ZMod t)ˣ)
      rw [Nat.cast_mul,Units.val_mul,unit_value (hc q (by simp)),ev]

private theorem divisor_is_product {t : ℕ} (L : List ℕ) (hp : ∀ q∈L, Nat.Prime q)
    (hc : ∀ q∈L, q.Coprime t) {e : ℕ} (ed : e∣L.prod) :
    ∃ z∈partialProducts (L.map (factorUnit t)), (e:ZMod t)=(z:ZMod t) := by
  induction L generalizing e with
  | nil =>
    have one : e=1 := Nat.dvd_one.mp ed
    exact ⟨1,by simp [partialProducts],by simp [one]⟩
  | cons q L ih =>
    obtain ⟨b,v,bd,vd,eq⟩ := exists_dvd_and_dvd_of_dvd_mul (show e∣q*L.prod from ed)
    obtain ⟨w,wm,wv⟩ := ih (fun w hw => hp w (by simp [hw])) (fun w hw => hc w (by simp [hw])) vd
    rcases (Nat.dvd_prime (hp q (by simp))).mp bd with b1|bq
    · rw [b1,one_mul] at eq
      refine ⟨w,Finset.mem_union_left _ wm,?_⟩
      simpa [eq] using wv
    · rw [bq] at eq
      refine ⟨factorUnit t q*w,Finset.mem_union_right _ (Finset.smul_mem_smul_finset wm),?_⟩
      rw [eq,Nat.cast_mul,Units.val_mul,unit_value (hc q (by simp)),wv]

/-- For any dual form, the integer divisor test is exactly membership of
minus the centre product in the doubled prime-factor product set. -/
theorem splitting_iff_products {t B : ℕ} (hB : 0<B) (cop : t.Coprime B) :
    let L := B.primeFactorsList.map (factorUnit t)
    (∃ d : ℕ, d∣B^2 ∧ t∣B+d) ↔ (-1 : (ZMod t)ˣ)*L.prod∈partialProducts (L++L) := by
  let Q := B.primeFactorsList
  let L := Q.map (factorUnit t)
  change _ ↔ (-1:(ZMod t)ˣ)*L.prod∈partialProducts (L++L)
  have prodB : Q.prod=B := Nat.prod_primeFactorsList hB.ne'
  have cQ : ∀ q∈Q, q.Coprime t := fun q hq =>
    (cop.coprime_dvd_right (Nat.dvd_of_mem_primeFactorsList hq)).symm
  have cQQ : ∀ q∈Q++Q, q.Coprime t := by
    intro q hq
    exact cQ q (by simpa using hq)
  have lp : (L.prod : ZMod t)=(B:ZMod t) := (units_product_value Q cQ).trans (by rw [prodB])
  constructor
  · rintro ⟨d,dd,hit⟩
    have primes : ∀ q∈Q++Q, Nat.Prime q := fun q hq => Nat.prime_of_mem_primeFactorsList
      (show q∈Q by simpa using hq)
    have dp : d∣(Q++Q).prod := by rwa [List.prod_append,prodB,←pow_two]
    obtain ⟨z,zm,zv⟩ := divisor_is_product (Q++Q) primes cQQ dp
    have same : z=(-1:(ZMod t)ˣ)*L.prod := by
      apply Units.ext
      rw [←zv,Units.val_mul,lp]
      have zero := (ZMod.natCast_eq_zero_iff (B+d) t).mpr hit
      push_cast at zero
      simpa using (eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact zero) : (d:ZMod t)=-(B:ZMod t))
    simpa [same,List.map_append,L] using zm
  · intro hit
    have hh : (-1 : (ZMod t)ˣ)*L.prod∈partialProducts ((Q++Q).map (factorUnit t)) :=
      by simpa [List.map_append,L] using hit
    obtain ⟨d,dd,dv⟩ := product_is_divisor (Q++Q) cQQ hh
    rw [List.prod_append,prodB,←pow_two] at dd
    have zero : (↑(B+d):ZMod t)=0 := by
      rw [Nat.cast_add,dv,Units.val_mul,lp]
      simp
    exact ⟨d,dd,(ZMod.natCast_eq_zero_iff _ _).mp zero⟩

open Classical in
/-- A dual test fails exactly when it already fails in a quotient with at
most (index−2)/2 nonidentity projected factors, including multiplicity. -/
theorem splitting_failure_compressed {t B : ℕ} (ht : 2<t) (hB : 0<B) (cop : t.Coprime B) :
    (¬∃ d : ℕ, d∣B^2 ∧ t∣B+d) ↔
      ∃ H : Subgroup (ZMod t)ˣ, (-1:(ZMod t)ˣ)∉H ∧
        let L := B.primeFactorsList.map (factorUnit t)
        let f := QuotientGroup.mk' H
        let M := (L.map f).filter (fun q => decide (q≠1))
        2*M.length+2≤H.index ∧ f ((-1:(ZMod t)ˣ)*L.prod)∉partialProducts (M++M) := by
  classical
  let : NeZero t := ⟨by omega⟩
  exact (not_congr (splitting_iff_products hB cop)).trans (compressed_failure_iff _ (-1))

open Classical in
/-- A counterexample has, at each dual index, nearly all prime factors of
the corresponding B inside one subgroup of units missing −1. -/
theorem deficient_dual_subgroup {t B : ℕ} (ht : 2<t) (hB : 0<B) (cop : t.Coprime B)
    (fail : ¬∃ e : ℕ, e∣B^2 ∧ t∣B+e) :
    ∃ H : Subgroup (ZMod t)ˣ, (-1 : (ZMod t)ˣ)∉H ∧
      2*B.primeFactorsList.countP (fun q => decide (factorUnit t q∉H))+2≤H.index := by
  classical
  let : NeZero t := ⟨by omega⟩
  let Q := B.primeFactorsList
  let L := Q.map (factorUnit t)
  have failG : (-1 : (ZMod t)ˣ)*L.prod∉partialProducts (L++L) :=
    fun hit => fail ((splitting_iff_products hB cop).mpr hit)
  obtain ⟨H,neg,bound⟩ := missing_product_quotient L (-1) failG
  refine ⟨H,neg,?_⟩
  have reads : 2*L.countP (fun g => decide (g∉H))+2≤H.index := bound
  dsimp only [L,Q] at reads
  rw [List.countP_map] at reads
  convert reads using 3
  congr 1

open Classical in
theorem exception_subgroups_at_every_index {a : ℕ} (pp : (5*a+1).Prime)
    (fail : ¬∃ x y z, Represents (5*a+1) x y z) (r : ℕ) (hr : 0<r) :
    let t := 5*r-1
    let B := t*a+r
    ∃ H : Subgroup (ZMod t)ˣ, (-1 : (ZMod t)ˣ)∉H ∧
      2*B.primeFactorsList.countP (fun q => decide (factorUnit t q∉H))+2≤H.index := by
  intro t B
  have ht : 2<t := by change 2<5*r-1; omega
  have hB : 0<B := by change 0<t*a+r; omega
  apply deficient_dual_subgroup ht hB (dual_linear_coprime a r hr)
  intro w
  obtain ⟨h,e,_,_,_,_,_,rep⟩ := moving_dual_divisor pp hr w
  exact fail ⟨a+h,rep⟩

#print axioms splitting_iff_products
#print axioms splitting_failure_compressed
#print axioms deficient_dual_subgroup
#print axioms exception_subgroups_at_every_index

end Erdos242Egyptian
