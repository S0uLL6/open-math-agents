module
public import ShiftedDualDivisors
public import OppositeLocalSieve
public section

namespace Erdos242Egyptian

open Finset

@[expose] def shiftedExtraCoefficients (q : ℕ) : Finset ℕ :=
  (if q%10≠1 then {420} else ∅) ∪
    (if q%15∉({1,2,4,8}:Finset ℕ) then {315} else ∅) ∪
    (if q%30∈({17,23,29}:Finset ℕ) then {180} else ∅)

@[expose] def shiftedCoefficients (q : ℕ) : Finset ℕ :=
  oppositeCoefficients q ∪ shiftedExtraCoefficients q

@[expose] def shiftedWeight (q : ℕ) : ℕ :=
  oppositeWeight q + (if q%10≠1 then 1 else 0) +
    (if q%15∉({1,2,4,8}:Finset ℕ) then 1 else 0) +
    (if q%30∈({17,23,29}:Finset ℕ) then 1 else 0)

private theorem mem_optional {c b : ℕ} {P : Prop} [Decidable P] :
    c∈(if P then {b} else ∅ : Finset ℕ) ↔ P ∧ c=b := by
  split_ifs <;> simp_all

private theorem extra_subset (q : ℕ) :
    shiftedExtraCoefficients q⊆({420,315,180}:Finset ℕ) := by
  intro c hc
  simp only [shiftedExtraCoefficients,mem_union,mem_optional,mem_insert,mem_singleton] at *
  tauto

private theorem old_disjoint (q : ℕ) :
    Disjoint (oppositeCoefficients q) (shiftedExtraCoefficients q) := by
  apply disjoint_right.mpr
  intro c hc
  have old := extra_subset q hc
  simp only [oppositeCoefficients,mem_insert,mem_union,mem_optional,mem_singleton] at *
  rcases old with rfl|rfl|rfl <;> norm_num

theorem shifted_coefficients_card (q : ℕ) : (shiftedCoefficients q).card=shiftedWeight q := by
  have hnew : (shiftedExtraCoefficients q).card =
      (if q%10≠1 then 1 else 0) +
      (if q%15∉({1,2,4,8}:Finset ℕ) then 1 else 0) +
      (if q%30∈({17,23,29}:Finset ℕ) then 1 else 0) := by
    unfold shiftedExtraCoefficients
    split_ifs <;> decide
  rw [shiftedCoefficients,card_union_of_disjoint (old_disjoint q),opposite_coefficients_card,hnew]
  simp only [shiftedWeight,Nat.add_assoc]

private theorem coefficient_pos_bound {q c : ℕ} (h : c∈shiftedCoefficients q) :
    0<c ∧ c≤1260 := by
  rcases mem_union.mp h with hc|hc
  · simp only [oppositeCoefficients,mem_insert,mem_union,mem_optional,or_assoc] at hc
    rcases hc with rfl|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩ <;> decide
  · have h' := extra_subset q hc
    simp only [mem_insert,mem_singleton] at h'
    rcases h' with rfl|rfl|rfl <;> decide

theorem shifted_forms_avoid {k q : ℕ} (hp : (1260*k+1).Prime) (hs : Sieve (1260*k+1))
    (fail : ¬∃ x y z, Represents (1260*k+1) x y z)
    (pr : q.Prime) (hne : q≠1260*k+1) :
    ∀ c∈shiftedCoefficients q, ¬q∣c*k+1 := by
  intro c hc
  rcases mem_union.mp hc with old|new
  · exact opposite_forms_avoid hp hs fail pr hne c old
  · obtain ⟨h10,h15,h30⟩ := residual_shifted_profiles hp fail
    simp only [shiftedExtraCoefficients,mem_union,mem_optional] at new
    rcases new with (⟨h,rfl⟩|⟨h,rfl⟩)|⟨h,rfl⟩
    · exact fun d => h (h10 _ d)
    · exact fun d => h (h15 _ d)
    · exact fun d => h30 _ d h

/-- Local residue classes of the original denominator. The root of c k+1
is carried to 1−1260/c by the affine map p=1260k+1. -/
noncomputable def shiftedPrimeClasses (q : ℕ) [Fact q.Prime] : Finset ℕ :=
  (univ \ (shiftedCoefficients q).image (fun c : ℕ =>
    (1 : ZMod q) - (1260 : ZMod q) * (c : ZMod q)⁻¹)).image ZMod.val

theorem shifted_prime_classes_card {q : ℕ} [Fact q.Prime] (hq : 1260<q) :
    (shiftedPrimeClasses q).card=q-shiftedWeight q := by
  classical
  have nz : (1260:ZMod q) ≠ 0 := fun h =>
    (by omega : ¬q≤1260) (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 1260 q).mp h))
  have inj : Set.InjOn (fun c : ℕ => (1:ZMod q)-(1260:ZMod q)*(c:ZMod q)⁻¹)
      (↑(shiftedCoefficients q)) := by
    intro a ha b hb hab
    have eq : (a:ZMod q)=(b:ZMod q) :=
      inv_injective (mul_left_cancel₀ nz (sub_right_inj.mp hab))
    have m := (ZMod.natCast_eq_natCast_iff a b q).mp eq
    have ⟨_,ua⟩ := coefficient_pos_bound ha
    have ⟨_,ub⟩ := coefficient_pos_bound hb
    change a%q=b%q at m
    rwa [Nat.mod_eq_of_lt (by omega : a<q),Nat.mod_eq_of_lt (by omega : b<q)] at m
  rw [shiftedPrimeClasses,card_image_of_injOn (ZMod.val_injective q).injOn,
    card_sdiff_of_subset (subset_univ _),card_image_of_injOn inj,card_univ,ZMod.card,
    shifted_coefficients_card]

theorem shifted_prime_classes_contain {k q : ℕ} [Fact q.Prime]
    (hp : (1260*k+1).Prime) (hs : Sieve (1260*k+1))
    (fail : ¬∃ x y z, Represents (1260*k+1) x y z)
    (hne : q≠1260*k+1) (hq : 1260<q) : (1260*k+1)%q∈shiftedPrimeClasses q := by
  classical
  apply mem_image.mpr
  refine ⟨(↑(1260*k+1):ZMod q),mem_sdiff.mpr ⟨mem_univ _,?_⟩,ZMod.val_natCast _ _⟩
  intro conflict
  obtain ⟨c,hc,eq⟩ := mem_image.mp conflict
  have ⟨pos,le⟩ := coefficient_pos_bound hc
  have nzc : (c:ZMod q)≠0 := fun h =>
    (by omega : ¬q≤c) (Nat.le_of_dvd pos ((ZMod.natCast_eq_zero_iff c q).mp h))
  have nz : (1260:ZMod q) ≠ 0 := fun h =>
    (by omega : ¬q≤1260) (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 1260 q).mp h))
  push_cast at eq
  have kroot : (k:ZMod q)=-((c:ZMod q)⁻¹) := by
    apply mul_left_cancel₀ nz
    linear_combination -eq
  have hz : (↑(c*k+1):ZMod q)=0 := by
    push_cast
    rw [kroot,mul_neg,mul_inv_cancel₀ nzc,neg_add_cancel]
  exact shifted_forms_avoid hp hs fail Fact.out hne c hc ((ZMod.natCast_eq_zero_iff _ _).mp hz)

noncomputable def shiftedPrimeClassesFor (q : ℕ) : Finset ℕ :=
  if h : q.Prime then @shiftedPrimeClasses q ⟨h⟩ else ∅

@[expose] noncomputable def shiftedExceptions (N cutoff : ℕ) : Finset ℕ := by
  classical
  exact (range N).filter fun k => cutoff<1260*k+1 ∧ (1260*k+1).Prime ∧ Sieve (1260*k+1) ∧
    ¬∃ x y z, Represents (1260*k+1) x y z

theorem shifted_exception_count (N cutoff : ℕ) (Q : Finset ℕ)
    (hQ : ∀ q∈Q, q.Prime ∧ 1260<q ∧ q≤cutoff) :
    (shiftedExceptions N cutoff).card ≤
      (N/(∏ q ∈ Q, q)+1) * ∏ q ∈ Q, (q-shiftedWeight q) := by
  classical
  have cop (q) (hq : q∈Q) : Nat.Coprime 1260 q :=
    coprime_1260_of_prime_gt (hQ q hq).1 (by have := (hQ q hq).2.1; omega)
  have ha := finite_local_count (A:=shiftedExceptions N cutoff) shiftedPrimeClassesFor
    (filter_subset ..) (fun q hq => (hQ q hq).1) cop (by
      intro k hk q hq
      obtain ⟨large,hp,hs,fail⟩ := (mem_filter.mp hk).2
      obtain ⟨pr,hg,hle⟩ := hQ q hq
      let : Fact q.Prime := ⟨pr⟩
      rw [shiftedPrimeClassesFor,dif_pos pr]
      exact shifted_prime_classes_contain hp hs fail (hle.trans_lt large).ne hg)
  have card (q) (hq : q∈Q) : (shiftedPrimeClassesFor q).card=q-shiftedWeight q := by
    obtain ⟨pr,hg,_⟩ := hQ q hq
    rw [shiftedPrimeClassesFor,dif_pos pr]
    exact @shifted_prime_classes_card q ⟨pr⟩ hg
  simpa only [prod_congr rfl card] using ha

theorem shifted_weight_at_most (q : ℕ) : shiftedWeight q≤12 := by
  have h := opposite_weight_at_most q
  unfold shiftedWeight
  split_ifs <;> omega

theorem shifted_weight_periodic (q : ℕ) : shiftedWeight (q%21420)=shiftedWeight q := by
  simp only [shiftedWeight,opposite_weight_periodic,Nat.mod_mod_of_dvd q (by decide : 10∣21420),
    Nat.mod_mod_of_dvd q (by decide : 15∣21420),Nat.mod_mod_of_dvd q (by decide : 30∣21420)]

#print axioms shifted_coefficients_card
#print axioms shifted_forms_avoid
#print axioms shifted_prime_classes_card
#print axioms shifted_prime_classes_contain
#print axioms shifted_exception_count
#print axioms shifted_weight_at_most
#print axioms shifted_weight_periodic

end Erdos242Egyptian
