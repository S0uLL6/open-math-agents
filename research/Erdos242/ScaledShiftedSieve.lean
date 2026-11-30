module
public import ScaledShiftedDivisors
public import ShiftedLocalSieve
public import Mathlib.NumberTheory.Divisors
public section

namespace Erdos242Egyptian

open Finset

/-- The scales dividing 252 beyond the four used in the previous sieve. -/
@[expose] def additionalScales : Finset ℕ :=
  {6,9,12,14,18,21,28,36,42,63,84,126,252}

@[expose] def forbidsAtScale (m q : ℕ) : Prop :=
  ∃ c ∈ m.divisors, 5*(m-1)∣q+c

instance (m q : ℕ) : Decidable (forbidsAtScale m q) := by
  unfold forbidsAtScale
  infer_instance

@[expose] def additionalCoefficients (q : ℕ) : Finset ℕ :=
  (additionalScales.filter fun m => forbidsAtScale m q).image fun m => 1260/m

@[expose] def scaledCoefficients (q : ℕ) : Finset ℕ :=
  shiftedCoefficients q ∪ additionalCoefficients q

@[expose] def scaledWeight (q : ℕ) : ℕ := (scaledCoefficients q).card

private theorem scale_data : ∀ m ∈ additionalScales, 1<m ∧ ¬5∣m ∧ m*(1260/m)=1260 := by
  decide +kernel

private theorem mem_optional {c b : ℕ} {P : Prop} [Decidable P] :
    c∈(if P then {b} else ∅ : Finset ℕ) ↔ P ∧ c=b := by
  split_ifs <;> simp_all

private theorem shifted_coefficients_subset (q : ℕ) :
    shiftedCoefficients q⊆({1260,630,252,126,84,1008,1134,1176,1224,420,315,180}:Finset ℕ) := by
  intro c hc
  simp only [shiftedCoefficients,oppositeCoefficients,shiftedExtraCoefficients,mem_union,
    mem_insert,mem_optional,mem_singleton] at *
  tauto

private theorem additional_disjoint (q : ℕ) :
    Disjoint (shiftedCoefficients q) (additionalCoefficients q) := by
  apply disjoint_right.mpr
  intro c hc hs
  obtain ⟨m,hm,rfl⟩ := mem_image.mp hc
  have mm := (mem_filter.mp hm).1
  apply (show ∀ m∈additionalScales,
      1260/m∉({1260,630,252,126,84,1008,1134,1176,1224,420,315,180}:Finset ℕ) by
    decide +kernel) m mm
  exact shifted_coefficients_subset q hs

private theorem scale_inj : Set.InjOn (fun m : ℕ => 1260/m) (↑additionalScales) := by
  intro m hm n hn eq
  change 1260/m=1260/n at eq
  have data := scale_data m hm
  have info := scale_data n hn
  rw [←eq] at info
  have pos : 0<1260/m := Nat.pos_of_ne_zero fun dz => by
    have bad : 1260=0 := data.2.2.symm.trans (by rw [dz,mul_zero])
    exact (by decide : 1260≠0) bad
  exact Nat.eq_of_mul_eq_mul_right pos (data.2.2.trans info.2.2.symm)

theorem scaled_weight_add (q : ℕ) :
    scaledWeight q = shiftedWeight q+(additionalScales.filter fun m => forbidsAtScale m q).card := by
  rw [scaledWeight,scaledCoefficients,card_union_of_disjoint (additional_disjoint q),
    shifted_coefficients_card,additionalCoefficients,
    card_image_of_injOn (scale_inj.mono (by intro m h; exact (mem_filter.mp h).1))]

theorem scaled_weight_at_most (q : ℕ) : scaledWeight q≤25 := by
  rw [scaled_weight_add]
  have base := shifted_weight_at_most q
  have rest := card_filter_le (s:=additionalScales) (fun m => forbidsAtScale m q)
  have size : additionalScales.card=13 := by decide
  omega

private theorem coefficient_pos_bound {q c : ℕ} (h : c∈scaledCoefficients q) :
    0<c ∧ c≤1260 := by
  rcases mem_union.mp h with hc|hc
  · apply (show ∀ c∈({1260,630,252,126,84,1008,1134,1176,1224,420,315,180}:Finset ℕ),
      0<c ∧ c≤1260 by decide +kernel)
    exact shifted_coefficients_subset q hc
  · obtain ⟨m,hm,rfl⟩ := mem_image.mp hc
    apply (show ∀ m∈additionalScales, 0<1260/m ∧ 1260/m≤1260 by decide +kernel)
    exact (mem_filter.mp hm).1

theorem scaled_forms_avoid {k q : ℕ} (hp : (1260*k+1).Prime) (hs : Sieve (1260*k+1))
    (fail : ¬∃ x y z, Represents (1260*k+1) x y z)
    (pr : q.Prime) (hne : q≠1260*k+1) :
    ∀ c∈scaledCoefficients q, ¬q∣c*k+1 := by
  intro c hc
  rcases mem_union.mp hc with old|new
  · exact shifted_forms_avoid hp hs fail pr hne c old
  · obtain ⟨m,hm,rfl⟩ := mem_image.mp new
    obtain ⟨mm,active⟩ := mem_filter.mp hm
    obtain ⟨d,dm,hit⟩ := active
    have info := scale_data m mm
    intro qd
    exact residual_scaled_shifted_avoids hp fail info.1 info.2.1 info.2.2
      (Nat.mem_divisors.mp dm).1 qd hit

/-- The classes of p allowed by all scaled forms at a sieving prime. -/
noncomputable def scaledPrimeClasses (q : ℕ) [Fact q.Prime] : Finset ℕ :=
  (univ \ (scaledCoefficients q).image (fun c : ℕ =>
    (1 : ZMod q) - (1260 : ZMod q) * (c : ZMod q)⁻¹)).image ZMod.val

theorem scaled_prime_classes_card {q : ℕ} [Fact q.Prime] (hq : 1260<q) :
    (scaledPrimeClasses q).card=q-scaledWeight q := by
  classical
  have nz : (1260:ZMod q) ≠ 0 := fun h =>
    (by omega : ¬q≤1260) (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 1260 q).mp h))
  have inj : Set.InjOn (fun c : ℕ => (1:ZMod q)-(1260:ZMod q)*(c:ZMod q)⁻¹)
      (↑(scaledCoefficients q)) := by
    intro a ha b hb hab
    have eq : (a:ZMod q)=(b:ZMod q) :=
      inv_injective (mul_left_cancel₀ nz (sub_right_inj.mp hab))
    have m := (ZMod.natCast_eq_natCast_iff a b q).mp eq
    have ⟨_,ua⟩ := coefficient_pos_bound ha
    have ⟨_,ub⟩ := coefficient_pos_bound hb
    change a%q=b%q at m
    rwa [Nat.mod_eq_of_lt (by omega : a<q),Nat.mod_eq_of_lt (by omega : b<q)] at m
  rw [scaledPrimeClasses,card_image_of_injOn (ZMod.val_injective q).injOn,
    card_sdiff_of_subset (subset_univ _),card_image_of_injOn inj,card_univ,ZMod.card,scaledWeight]

theorem scaled_prime_classes_contain {k q : ℕ} [Fact q.Prime]
    (hp : (1260*k+1).Prime) (hs : Sieve (1260*k+1))
    (fail : ¬∃ x y z, Represents (1260*k+1) x y z)
    (hne : q≠1260*k+1) (hq : 1260<q) : (1260*k+1)%q∈scaledPrimeClasses q := by
  classical
  apply mem_image.mpr
  refine ⟨(↑(1260*k+1):ZMod q),mem_sdiff.mpr ⟨mem_univ _,?_⟩,ZMod.val_natCast _ _⟩
  intro conflict
  obtain ⟨c,hc,eq⟩ := mem_image.mp conflict
  have ⟨pos,le⟩ := coefficient_pos_bound hc
  have nzc : (c:ZMod q)≠0 := fun h =>
    (by omega : ¬q≤c) (Nat.le_of_dvd pos ((ZMod.natCast_eq_zero_iff c q).mp h))
  have nz : (1260:ZMod q) ≠ 0 := fun h =>
    (by omega : ¬q≤1260) (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff _ _).mp h))
  push_cast at eq
  have kroot : (k:ZMod q)=-((c:ZMod q)⁻¹) := by
    apply mul_left_cancel₀ nz
    linear_combination -eq
  have hz : (↑(c*k+1):ZMod q)=0 := by
    push_cast
    rw [kroot,mul_neg,mul_inv_cancel₀ nzc,neg_add_cancel]
  exact scaled_forms_avoid hp hs fail Fact.out hne c hc ((ZMod.natCast_eq_zero_iff _ _).mp hz)

noncomputable def scaledPrimeClassesFor (q : ℕ) : Finset ℕ :=
  if h : q.Prime then @scaledPrimeClasses q ⟨h⟩ else ∅

/-- A finite CRT bound for exact registered counterexamples using all
twenty-five forms coming from the two fixed-factor constructions. -/
theorem scaled_exception_count (N cutoff : ℕ) (Q : Finset ℕ)
    (hQ : ∀ q∈Q, q.Prime ∧ 1260<q ∧ q≤cutoff) :
    (shiftedExceptions N cutoff).card ≤
      (N/(∏ q ∈ Q, q)+1) * ∏ q ∈ Q, (q-scaledWeight q) := by
  classical
  have cop (q) (hq : q∈Q) : Nat.Coprime 1260 q :=
    coprime_1260_of_prime_gt (hQ q hq).1 (by have := (hQ q hq).2.1; omega)
  have ha := finite_local_count (A:=shiftedExceptions N cutoff) scaledPrimeClassesFor
    (filter_subset ..) (fun q hq => (hQ q hq).1) cop (by
      intro k hk q hq
      obtain ⟨large,hp,hs,fail⟩ := (mem_filter.mp hk).2
      obtain ⟨pr,hg,hle⟩ := hQ q hq
      let : Fact q.Prime := ⟨pr⟩
      rw [scaledPrimeClassesFor,dif_pos pr]
      exact scaled_prime_classes_contain hp hs fail (hle.trans_lt large).ne hg)
  have card (q) (hq : q∈Q) : (scaledPrimeClassesFor q).card=q-scaledWeight q := by
    obtain ⟨pr,hg,_⟩ := hQ q hq
    rw [scaledPrimeClassesFor,dif_pos pr]
    exact @scaled_prime_classes_card q ⟨pr⟩ hg
  simpa only [prod_congr rfl card] using ha

#print axioms scaled_weight_add
#print axioms scaled_weight_at_most
#print axioms scaled_forms_avoid
#print axioms scaled_prime_classes_card
#print axioms scaled_prime_classes_contain
#print axioms scaled_exception_count

end Erdos242Egyptian
