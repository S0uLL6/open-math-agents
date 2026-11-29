module

public import InclusionSieve

@[expose] public section
open Finset
namespace Erdos470PrimePairs
namespace Sieve

/-- The two residues that make one of the symmetric candidates divisible by p. -/
def symmetricResidues (s p : ℕ) : Finset ℕ :=
  {(2*s) % p, (p - (2*s) % p) % p}

private theorem residue_lt {s p r : ℕ} (hp : 0 < p) (hr : r ∈ symmetricResidues s p) : r < p := by
  simp only [symmetricResidues, mem_insert, mem_singleton] at hr
  rcases hr with rfl | rfl <;> exact Nat.mod_lt _ hp

theorem symmetric_residue_count (s : ℕ) {p : ℕ} (hp : p.Prime) :
    (symmetricResidues s p).card = if p ∣ 2*s then 1 else 2 := by
  by_cases h : p ∣ 2*s
  · simp [symmetricResidues, h, Nat.mod_eq_zero_of_dvd h]
  · have hm := Nat.mod_lt (2*s) hp.pos
    have hn : (2*s) % p ≠ 0 := fun hc => h (Nat.dvd_of_mod_eq_zero hc)
    have htwo : p ≠ 2 := fun he => h (he ▸ dvd_mul_right 2 s)
    have hodd := hp.odd_of_ne_two htwo
    have hshort : p - (2*s) % p < p := by omega
    have hne : (2*s) % p ≠ p - (2*s) % p := by
      obtain ⟨k,hk⟩ := hodd
      omega
    simp [symmetricResidues, h, Nat.mod_eq_of_lt hshort, hne]

private theorem hit_iff (s p x : ℕ) (hp : 0 < p) (hx : x ≤ 2*s) :
    x % p ∈ symmetricResidues s p ↔ p ∣ 2*s-x ∨ p ∣ 2*s+x := by
  have hres : 2*s + (p-(2*s)%p) ≡ 0 [MOD p] := by
    calc
      2*s + (p-(2*s)%p) ≡ (2*s)%p + (p-(2*s)%p) [MOD p] :=
        (Nat.mod_modEq (2*s) p).symm.add_right _
      _ = p := Nat.add_sub_of_le (Nat.mod_lt _ hp).le
      _ ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr (dvd_refl p)
  have plus : x ≡ p - (2*s)%p [MOD p] ↔ p ∣ 2*s+x := by
    rw [← Nat.modEq_zero_iff_dvd]
    exact ⟨fun h => (h.add_left (2*s)).trans hres,
      fun h => Nat.ModEq.add_left_cancel' (2*s) (h.trans hres.symm)⟩
  change x%p ∈ insert _ {_} ↔ _
  simp only [mem_insert,mem_singleton]
  exact or_congr (Nat.modEq_iff_dvd' hx) plus

private theorem slice_eq_gaps (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (h2 : 2 ∈ P)
    {s D : ℕ} (hD : D^2+D < s) :
    slice D P (symmetricResidues s) 1 0 = roughZeroGaps P s D := by
  ext x
  simp only [slice,roughZeroGaps,mem_filter,mem_Icc,mem_Ioc]
  constructor
  · rintro ⟨⟨hx,hxD⟩, _, hall⟩
    have hxsq := Nat.pow_le_pow_left hxD 2
    have hgap : x^2+x < s := by omega
    have survive (p : ℕ) (hp : p ∈ P) : ¬p ∣ 2*s-x ∧ ¬p ∣ 2*s+x := by
      have h := hall p hp
      rw [hit_iff _ _ _ (hP p hp).pos (by omega)] at h
      exact not_or.mp h
    have hn := (survive 2 h2).2
    exact ⟨⟨by omega,hxD⟩, hgap, Nat.odd_iff.mpr (by omega), fun p hp _ => survive _ hp⟩
  · rintro ⟨⟨hx,hxD⟩, hgap, _, hall⟩
    refine ⟨⟨by omega,hxD⟩, Nat.modEq_one, ?_⟩
    intro p hp
    rw [hit_iff _ _ _ (hP p hp).pos (by omega)]
    exact not_or.mpr (hall p hp (hP p hp))

/-- The zero-band count is its exact local density times the window length,
up to the product of the local error budgets, independently of the primorial. -/
theorem rough_gap_discrepancy (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (h2 : 2 ∈ P)
    {s D : ℕ} (hD : D^2+D < s) :
    |((roughZeroGaps P s D).card : ℚ) - D*density P (symmetricResidues s)| ≤
      errorBound P (symmetricResidues s) := by
  have h := slice_discrepancy D P (symmetricResidues s) hP
    (fun p hp r hr => residue_lt (hP p hp).pos hr) 1 0 (by decide) (fun _ _ => by simp)
  simpa only [slice_eq_gaps P hP h2 hD, Nat.cast_one, div_one] using h

private theorem max_odd_prime_bound {P : Finset ℕ} {p : ℕ} (pp : p.Prime) (pt : p ≠ 2)
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2) (hlt : ∀ q ∈ P, q < p) : 2*P.card+3 ≤ p := by
  have hpo := Nat.odd_iff.mp (pp.odd_of_ne_two pt)
  have hp2 := pp.two_le
  have hc : P.card ≤ (range ((p-3)/2)).card := by
    apply Finset.card_le_card_of_injOn (fun q => (q-3)/2)
    · intro q hq
      obtain ⟨qp,qt⟩ := hP q hq
      have hqo := Nat.odd_iff.mp (qp.odd_of_ne_two qt)
      have hq2 := qp.two_le
      have hqp := hlt q hq
      exact mem_range.mpr (show (q-3)/2 < (p-3)/2 by omega)
    · intro q hq r hr he
      obtain ⟨qp,qt⟩ := hP q hq
      obtain ⟨rp,rt⟩ := hP r hr
      have hqo := Nat.odd_iff.mp (qp.odd_of_ne_two qt)
      have hro := Nat.odd_iff.mp (rp.odd_of_ne_two rt)
      have hq2 := qp.two_le
      have hr2 := rp.two_le
      change (q-3)/2 = (r-3)/2 at he
      omega
  rw [card_range] at hc; omega

private theorem at_most_two (s : ℕ) {p : ℕ} (hp : p.Prime) : (symmetricResidues s p).card ≤ 2 := by
  rw [symmetric_residue_count _ hp]; split <;> omega

/-- The product over k odd sieving primes is bounded below by the telescoping
product 1/3 · 3/5 · ... · (2k−1)/(2k+1). -/
theorem odd_density_lower_bound_of_card (P : Finset ℕ) (bad : ℕ → Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hν : ∀ p ∈ P, (bad p).card ≤ 2) :
    (1:ℚ)/(2*P.card+1) ≤ density P bad := by
  induction P using Finset.induction_on_max with
  | empty => simp [density]
  | insert p P hlt ih =>
    have hprev : ∀ q ∈ P, q.Prime ∧ q ≠ 2 := fun q hq => hP q (mem_insert_of_mem hq)
    have hnprev : ∀ q ∈ P, (bad q).card ≤ 2 := fun q hq => hν q (mem_insert_of_mem hq)
    obtain ⟨pp,pt⟩ := hP p (mem_insert_self ..)
    have hp : p ∉ P := fun h => (hlt p h).false
    have hbound := max_odd_prime_bound pp pt hprev hlt
    have hq : (2:ℚ)*P.card+3 ≤ p := by exact_mod_cast hbound
    have hc : ((bad p).card : ℚ) ≤ 2 := by exact_mod_cast hν p (mem_insert_self ..)
    let A : ℚ := 2*P.card+1
    have hA : 0 < A := by dsimp [A]; positivity
    have hA2 : 0 < A+2 := by positivity
    have hAp : A+2 ≤ (p:ℚ) := by dsimp [A]; linarith
    have hfrac : ((bad p).card : ℚ)/p ≤ 2/(A+2) :=
      (div_le_div_of_nonneg_right hc (by positivity)).trans (div_le_div_of_nonneg_left (by norm_num) hA2 hAp)
    have ident : A/(A+2) = 1-2/(A+2) := by field_simp; ring
    have hfactor : A/(A+2) ≤ 1-((bad p).card : ℚ)/p := by rw [ident]; linarith
    rw [card_insert_of_notMem hp, density, prod_insert hp]
    change 1/(2*((P.card+1 : ℕ):ℚ)+1) ≤ _ * density P bad
    have hmul := mul_le_mul hfactor (ih hprev hnprev) (show (0:ℚ) ≤ 1/A by positivity)
      ((show (0:ℚ) ≤ A/(A+2) by positivity).trans hfactor)
    apply le_trans _ hmul
    have ha : 2*((P.card+1 : ℕ):ℚ)+1 = A+2 := by push_cast; dsimp [A]; ring
    rw [ha]; apply le_of_eq; field_simp; rfl

/-- The odd-prime density bound specialized to symmetric offsets. -/
theorem odd_density_lower_bound (s : ℕ) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) :
    (1:ℚ)/(2*P.card+1) ≤ density P (symmetricResidues s) :=
  odd_density_lower_bound_of_card P _ hP fun p hp => at_most_two s (hP p hp).1

/-- The density and error estimates depend on the number k of odd sieving primes.
The factor for the prime two is exactly one half. -/
theorem symmetric_local_estimates (P : Finset ℕ) (s : ℕ) (hP : ∀ p ∈ P, p.Prime) (htwo : 2 ∈ P) :
    errorBound P (symmetricResidues s) ≤ 2*(3:ℚ)^(P.erase 2).card ∧
    1/(2 * (2*((P.erase 2).card:ℚ)+1)) ≤ density P (symmetricResidues s) := by
  let Q := P.erase 2
  have hx : 2 ∉ Q := notMem_erase _ _
  have he : insert 2 Q = P := insert_erase htwo
  have hr : ∀ p ∈ Q, p.Prime ∧ p ≠ 2 := fun p hp => ⟨hP p (mem_of_mem_erase hp), ne_of_mem_erase hp⟩
  have hnu : (symmetricResidues s 2).card = 1 := by
    rw [symmetric_residue_count _ Nat.prime_two, if_pos (dvd_mul_right 2 s)]
  have hE : errorBound Q (symmetricResidues s) ≤ (3:ℚ)^Q.card := by
    calc
      _ ≤ ∏ _p ∈ Q, (3:ℚ) := Finset.prod_le_prod (by intros; positivity) (by
        intro p hp; have hc : ((symmetricResidues s p).card : ℚ) ≤ 2 := by exact_mod_cast at_most_two s (hr p hp).1
        linarith)
      _ = _ := by simp
  have hρ := odd_density_lower_bound s Q hr
  change errorBound P _ ≤ 2*(3:ℚ)^Q.card ∧ 1/(2*(2*(Q.card:ℚ)+1)) ≤ density P _
  rw [← he, errorBound, prod_insert hx, density, prod_insert hx, hnu]
  change (1+(1:ℕ):ℚ)*errorBound Q _ ≤ 2*3^Q.card ∧ _ ≤ (1-(1:ℕ)/(2:ℕ):ℚ)*density Q _
  push_cast
  constructor
  · linarith
  · have halg : (1:ℚ)/(2*(2*(Q.card:ℚ)+1)) = (1/(2*(Q.card:ℚ)+1))/2 := by
      have hpos : (0:ℚ) < 2*Q.card+1 := by positivity
      field_simp
    rw [halg]; linarith

/-- Every zero-band window contains at least D/(4k+2)−2·3^k surviving pairs,
where k counts the odd sieving primes. -/
theorem prime_count_lower_bound (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (h2 : 2 ∈ P)
    {s D : ℕ} (hD : D^2+D < s) :
    (D:ℚ)/(2*(2*((P.erase 2).card:ℚ)+1)) ≤ (roughZeroGaps P s D).card + 2*(3:ℚ)^(P.erase 2).card := by
  obtain ⟨hE,hrho⟩ := symmetric_local_estimates P s hP h2
  have hdisc := (abs_le.mp (rough_gap_discrepancy P hP h2 hD)).1
  have hd := mul_le_mul_of_nonneg_left hrho (Nat.cast_nonneg (α:=ℚ) D)
  rw [← div_eq_mul_one_div] at hd
  linarith

/-- A candidate survives at every registered center beyond this exponential cutoff
in k, regardless of the sizes of the k odd primes included in the sieve. -/
theorem registered_survives_count_cutoff (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (h2 : 2 ∈ P)
    {t : ℕ} (ht : 4*(2*(P.erase 2).card+1)*3^(P.erase 2).card < t) :
    (roughZeroGaps P (2*t^2-1) t).Nonempty := by
  let k := (P.erase 2).card
  change 4*(2*k+1)*3^k < t at ht
  have hpw : 0 < 3^k := pow_pos (by decide) _
  have ht' : 2 ≤ t := by nlinarith
  have hsub : 2*t^2-1+1 = 2*t^2 := Nat.sub_add_cancel (by nlinarith)
  have hgap : t^2+t < 2*t^2-1 := by nlinarith
  have hlow := prime_count_lower_bound P hP h2 hgap
  by_contra hn
  have hc := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hn)
  rw [hc,Nat.cast_zero,zero_add] at hlow
  have hb := (div_le_iff₀ (by positivity)).mp hlow
  change (t:ℚ) ≤ 2*3^k*(2*(2*(k:ℚ)+1)) at hb
  have hg : (4:ℚ)*(2*(k:ℚ)+1)*3^k < t := by exact_mod_cast ht
  linarith [show (2:ℚ)*3^k*(2*(2*(k:ℚ)+1)) = 4*(2*(k:ℚ)+1)*3^k by ring]

private theorem product_odd_primes_lower (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 2) :
    ∏ j ∈ range Q.card, (2*j+3) ≤ ∏ q ∈ Q, q := by
  induction Q using Finset.induction_on_max with
  | empty => simp
  | insert p Q hlt ih =>
    have hprev : ∀ q ∈ Q, q.Prime ∧ q ≠ 2 := fun q hq => hQ q (mem_insert_of_mem hq)
    obtain ⟨pp,pt⟩ := hQ p (mem_insert_self ..)
    have hp : p ∉ Q := fun h => (hlt p h).false
    rw [card_insert_of_notMem hp, prod_range_succ, prod_insert hp, Nat.mul_comm p]
    exact Nat.mul_le_mul (ih hprev) (max_odd_prime_bound pp pt hprev hlt)

private theorem compare_odd_product (k : ℕ) (hk : 5 ≤ k) :
    4*(2*k+1)*3^k < 2*∏ j ∈ range k, (2*j+3) := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [prod_range_succ, pow_succ]
    have hcoeff : 12 ≤ 4*(2*k+1) := by omega
    have hless : 12*3^k < 2*∏ j ∈ range k, (2*j+3) :=
      (Nat.mul_le_mul_right _ hcoeff).trans_lt ih
    have hmul := Nat.mul_lt_mul_of_pos_right hless (show 0 < 2*k+3 by omega)
    convert hmul using 1 <;> ring

/-- Starting already with five odd primes, the certified cutoff is below the
product of the sieving primes for every such sieve. -/
theorem cutoff_below_primorial (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (h2 : 2 ∈ P)
    (hsize : 5 ≤ (P.erase 2).card) :
    4*(2*(P.erase 2).card+1)*3^(P.erase 2).card < sieveModulus P := by
  let Q := P.erase 2
  have hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 2 := fun q hq => ⟨hP q (mem_of_mem_erase hq), ne_of_mem_erase hq⟩
  have hfilter : P.filter Nat.Prime = P := Finset.filter_eq_self.mpr hP
  have hprod : sieveModulus P = 2*∏ q ∈ Q, q := by
    rw [sieveModulus,hfilter,← insert_erase h2,prod_insert (notMem_erase _ _)]
  rw [hprod]
  exact (compare_odd_product Q.card hsize).trans_le (Nat.mul_le_mul_left _ (product_odd_primes_lower Q hQ))

end Sieve
end Erdos470PrimePairs
