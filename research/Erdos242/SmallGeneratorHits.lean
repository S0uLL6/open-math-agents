module
public import GeneratorFactors
public section

namespace Erdos242Egyptian

private theorem filtered_product_dvd (L : List ℕ) (f : ℕ → Bool) :
    (L.filter f).prod∣L.prod := by
  induction L with
  | nil => simp
  | cons a L ih =>
    by_cases hf : f a=true
    · simpa [List.filter_cons,hf] using Nat.mul_dvd_mul (dvd_refl a) ih
    · simpa [List.filter_cons,hf] using ih.trans (dvd_mul_left L.prod a)

/-- On absence of a short first denominator, each generating residue
can divide B only a bounded number of times through primes at most Y. -/
theorem short_offset_bounds_prime_hits {a r g Y : ℕ} (pp : (5*a+1).Prime) (hr : 0<r) (hY : 0<Y) :
    let t := 5*r-1
    let B := t*a+r
    FullResidueCycle t g →
    (¬∃ h : ℕ, 0<h ∧ h≤a ∧ t*h≤Y^(t.totient-1)+r ∧
      ∃ y z, Represents (5*a+1) (a+h) y z) →
    2*(B.primeFactorsList.filter (fun q => decide (q≤Y ∧ q ≡ g [MOD t]))).length+1<t.totient := by
  intro t B cycle absent
  let f := fun q : ℕ => decide (q≤Y ∧ q ≡ g [MOD t])
  let L := B.primeFactorsList.filter f
  have hB : 0<B := by dsimp [B]; omega
  have prod := filtered_product_dvd B.primeFactorsList f
  rw [Nat.prod_primeFactorsList hB.ne'] at prod
  by_contra! notSmall
  apply absent
  apply generator_moving_offset (r:=r) pp hr hY cycle L prod notSmall
  intro q hq
  exact of_decide_eq_true (List.mem_filter.mp hq).2

/-- A prime sieving the original p cannot also divide a dual form. -/
theorem prime_dual_coprime (a r : ℕ) (hr : 0<r) :
    (5*a+1).Coprime ((5*r-1)*a+r) := by
  let t := 5*r-1
  have ht : t+1=5*r := by dsimp [t]; omega
  have eq : 5*(t*a+r)=t*(5*a+1)+1 := by nlinarith only [ht]
  by_contra H
  obtain ⟨q,pq,qp,qB⟩ := Nat.Prime.not_coprime_iff_dvd.mp H
  have dd := dvd_mul_of_dvd_right qB 5
  change q∣5*(t*a+r) at dd
  rw [eq] at dd
  exact pq.not_dvd_one ((Nat.dvd_add_right (dvd_mul_of_dvd_right qp t)).mp dd)

/-- Distinct dual forms cannot meet at a sieving prime larger than
the difference of the indices. -/
theorem distinct_dual_hits {a r s q : ℕ} (hr : 0<r) (hs : r<s) (big : s-r<q)
    (dr : q∣(5*r-1)*a+r) (ds : q∣(5*s-1)*a+s) : False := by
  let R := 5*r-1
  let S := 5*s-1
  have Rv : R+1=5*r := by dsimp [R]; omega
  have Sv : S+1=5*s := by dsimp [S]; omega
  have eq : S*(R*a+r)=R*(S*a+s)+(s-r) := by
    have diff : s-r+r=s := by omega
    nlinarith only [congrArg (fun x => x*s) Rv,congrArg (fun x => x*r) Sv,diff]
  have dd := dvd_mul_of_dvd_right dr S
  change q∣S*(R*a+r) at dd
  rw [eq] at dd
  have wd := (Nat.dvd_add_right (dvd_mul_of_dvd_right ds R)).mp dd
  exact big.not_ge (Nat.le_of_dvd (by omega) wd)

#print axioms prime_dual_coprime
#print axioms distinct_dual_hits
#print axioms short_offset_bounds_prime_hits

end Erdos242Egyptian
