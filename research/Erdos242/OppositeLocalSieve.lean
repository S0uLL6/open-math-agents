module
public import OppositeCofactors
public import JointCounts
public import Mathlib.Algebra.Field.ZMod
public section

namespace Erdos242Egyptian

open Finset

@[expose] def oppositeWeight (q : ℕ) : ℕ :=
  1 + (if q%5≠1 then 1 else 0) + (if q%4≠1 then 1 else 0) +
    (if q%9≠1 then 1 else 0) + (if q%14≠1 then 1 else 0) +
    (if q%4≠1 then 1 else 0) + (if q%9≠1 then 1 else 0) +
    (if q%14≠1 then 1 else 0) + (if q%34∈({13,21,27,29,33}:Finset ℕ) then 1 else 0)

/-- The coefficients of the affine forms imposing exclusions at q. -/
@[expose] def oppositeCoefficients (q : ℕ) : Finset ℕ :=
  insert 1260 ((if q%5≠1 then {630} else ∅) ∪ (if q%4≠1 then {252} else ∅) ∪
    (if q%9≠1 then {126} else ∅) ∪ (if q%14≠1 then {84} else ∅) ∪
    (if q%4≠1 then {1008} else ∅) ∪ (if q%9≠1 then {1134} else ∅) ∪
    (if q%14≠1 then {1176} else ∅) ∪
    (if q%34∈({13,21,27,29,33}:Finset ℕ) then {1224} else ∅))

theorem opposite_coefficients_card (q : ℕ) : (oppositeCoefficients q).card=oppositeWeight q := by
  unfold oppositeCoefficients oppositeWeight
  split_ifs <;> decide

private theorem mem_optional {c b : ℕ} {P : Prop} [Decidable P] :
    c∈(if P then {b} else ∅ : Finset ℕ) ↔ P ∧ c=b := by
  split_ifs <;> simp_all

private theorem coefficient_pos_bound {q c : ℕ} (h : c∈oppositeCoefficients q) :
    0<c ∧ c≤1260 := by
  simp only [oppositeCoefficients,mem_insert,mem_union,mem_optional,or_assoc] at h
  rcases h with rfl|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩ <;> decide

theorem opposite_forms_avoid {k q : ℕ} (hp : (1260*k+1).Prime) (hs : Sieve (1260*k+1))
    (fail : ¬∃ x y z, Represents (1260*k+1) x y z)
    (pr : q.Prime) (hne : q≠1260*k+1) :
    ∀ c∈oppositeCoefficients q, ¬q∣c*k+1 := by
  have hk : 0<k := by
    by_contra! h
    have zero : k=0 := by omega
    exact Nat.not_prime_one (by simpa [zero] using hp)
  obtain ⟨p5,p4,p9,p14⟩ := (joint_prime_factor_iff hk hp).mp
    ⟨hs,fun ⟨y,z,h⟩ => fail ⟨_,y,z,h⟩,fun ⟨y,z,h⟩ => fail ⟨_,y,z,h⟩,
      fun ⟨y,z,h⟩ => fail ⟨_,y,z,h⟩⟩
  obtain ⟨o4,o9,o14,o34⟩ := residual_opposite_profiles hp fail
  have h0 : ¬q∣1260*k+1 := fun h => hne ((Nat.prime_dvd_prime_iff_eq pr hp).mp h)
  intro c hc
  simp only [oppositeCoefficients,mem_insert,mem_union,mem_optional,or_assoc] at hc
  rcases hc with rfl|⟨h,rfl⟩|⟨h,rfl⟩|⟨h,rfl⟩|⟨h,rfl⟩|⟨h,rfl⟩|⟨h,rfl⟩|⟨h,rfl⟩|⟨h,rfl⟩
  · exact h0
  · exact fun d => h (p5 _ pr d)
  · exact fun d => h (p4 _ pr d)
  · exact fun d => h (p9 _ pr d)
  · exact fun d => h (p14 _ pr d)
  · exact fun d => h (o4 _ d)
  · exact fun d => h (o9 _ d)
  · exact fun d => h (o14 _ d)
  · exact fun d => o34 _ d (by simpa only [mem_insert] using h)

/-- Residues of k not excluded by the four new forms and the earlier five.
At primes above all the coefficients each active form removes a distinct class. -/
noncomputable def oppositeClasses (q : ℕ) [Fact q.Prime] : Finset (ZMod q) :=
  univ \ (oppositeCoefficients q).image (fun (c : ℕ) => -((c:ZMod q)⁻¹))

theorem opposite_classes_card {q : ℕ} [Fact q.Prime] (hq : 1260<q) :
    (oppositeClasses q).card=q-oppositeWeight q := by
  classical
  have inj : Set.InjOn (fun c : ℕ => -((c:ZMod q)⁻¹)) (↑(oppositeCoefficients q)) := by
    intro a ha b hb hab
    have eq : (a:ZMod q)=(b:ZMod q) := inv_injective (neg_injective hab)
    have mod := (ZMod.natCast_eq_natCast_iff a b q).mp eq
    have ⟨_,ua⟩ := coefficient_pos_bound ha
    have ⟨_,ub⟩ := coefficient_pos_bound hb
    change a%q=b%q at mod
    rwa [Nat.mod_eq_of_lt (by omega : a<q),Nat.mod_eq_of_lt (by omega : b<q)] at mod
  rw [oppositeClasses,card_sdiff_of_subset (subset_univ _),card_image_of_injOn inj,
    card_univ,ZMod.card,opposite_coefficients_card]

theorem opposite_classes_contain {k q : ℕ} [Fact q.Prime] (hp : (1260*k+1).Prime)
    (hs : Sieve (1260*k+1)) (fail : ¬∃ x y z, Represents (1260*k+1) x y z)
    (hne : q≠1260*k+1) (hq : 1260<q) : (k:ZMod q)∈oppositeClasses q := by
  classical
  apply mem_sdiff.mpr
  refine ⟨mem_univ _,?_⟩
  intro hit
  obtain ⟨c,hc,eq⟩ := mem_image.mp hit
  have ⟨pos,le⟩ := coefficient_pos_bound hc
  have nz : (c:ZMod q)≠0 := fun h =>
    (by omega : ¬q≤c) (Nat.le_of_dvd pos ((ZMod.natCast_eq_zero_iff c q).mp h))
  have hz : (↑(c*k+1):ZMod q)=0 := by
    push_cast
    rw [←eq,mul_neg,mul_inv_cancel₀ nz,neg_add_cancel]
  exact opposite_forms_avoid hp hs fail Fact.out hne c hc ((ZMod.natCast_eq_zero_iff _ _).mp hz)

/-- Transfer the classes from k to p=1260k+1 by the invertible affine map. -/
noncomputable def oppositePrimeClasses (q : ℕ) [Fact q.Prime] : Finset ℕ :=
  (oppositeClasses q).image (fun x => ((1260:ZMod q)*x+1).val)

theorem opposite_prime_classes_card {q : ℕ} [Fact q.Prime] (hq : 1260<q) :
    (oppositePrimeClasses q).card=q-oppositeWeight q := by
  classical
  have nz : (1260:ZMod q) ≠ 0 := fun h =>
    (by omega : ¬q≤1260) (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 1260 q).mp h))
  have inj : Function.Injective (fun (x : ZMod q) => ((1260:ZMod q)*x+1).val) := by
    intro x y h
    exact mul_left_cancel₀ nz (add_right_cancel (ZMod.val_injective q h))
  rw [oppositePrimeClasses,card_image_of_injOn inj.injOn,opposite_classes_card hq]

noncomputable def oppositePrimeClassesFor (q : ℕ) : Finset ℕ :=
  if h : q.Prime then @oppositePrimeClasses q ⟨h⟩ else ∅

noncomputable def oppositeExceptions (N cutoff : ℕ) : Finset ℕ := by
  classical
  exact (range N).filter fun k => cutoff<1260*k+1 ∧ (1260*k+1).Prime ∧ Sieve (1260*k+1) ∧
    ¬∃ x y z, Represents (1260*k+1) x y z

theorem opposite_exception_count (N cutoff : ℕ) (Q : Finset ℕ)
    (hQ : ∀ q∈Q, q.Prime ∧ 1260<q ∧ q≤cutoff) :
    (oppositeExceptions N cutoff).card ≤
      (N/(∏ q ∈ Q, q)+1) * ∏ q ∈ Q, (q-oppositeWeight q) := by
  classical
  have cop (q) (hq : q∈Q) : Nat.Coprime 1260 q :=
    coprime_1260_of_prime_gt (hQ q hq).1 (by have := (hQ q hq).2.1; omega)
  have ha := finite_local_count (A:=oppositeExceptions N cutoff) oppositePrimeClassesFor
    (filter_subset ..) (fun q hq => (hQ q hq).1) cop (by
      intro k hk q hq
      obtain ⟨large,hp,hs,fail⟩ := (mem_filter.mp hk).2
      obtain ⟨pr,hg,hle⟩ := hQ q hq
      let : Fact q.Prime := ⟨pr⟩
      have hc := opposite_classes_contain hp hs fail (hle.trans_lt large).ne hg
      rw [oppositePrimeClassesFor,dif_pos pr,oppositePrimeClasses]
      refine mem_image.mpr ⟨k,hc,?_⟩
      norm_cast
      exact ZMod.val_natCast q (1260*k+1))
  have card (q) (hq : q∈Q) : (oppositePrimeClassesFor q).card=q-oppositeWeight q := by
    obtain ⟨pr,hg,_⟩ := hQ q hq
    rw [oppositePrimeClassesFor,dif_pos pr]
    exact @opposite_prime_classes_card q ⟨pr⟩ hg
  simpa only [prod_congr rfl card] using ha

theorem opposite_weight_at_most (q : ℕ) : oppositeWeight q≤9 := by
  unfold oppositeWeight
  split_ifs <;> decide

theorem opposite_weight_periodic (q : ℕ) : oppositeWeight (q%21420)=oppositeWeight q := by
  simp only [oppositeWeight,Nat.mod_mod_of_dvd q (by decide : 5∣21420),
    Nat.mod_mod_of_dvd q (by decide : 4∣21420),Nat.mod_mod_of_dvd q (by decide : 9∣21420),
    Nat.mod_mod_of_dvd q (by decide : 14∣21420),Nat.mod_mod_of_dvd q (by decide : 34∣21420)]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
/-- The exact mean weight over the common conductor is 307/48. -/
theorem opposite_dimension :
    ((range 21420).filter (Nat.Coprime 21420)).card = 4608 ∧
    (∑ r ∈ (range 21420).filter (Nat.Coprime 21420), oppositeWeight r) = 29472 := by
  decide +kernel

#print axioms opposite_coefficients_card
#print axioms opposite_forms_avoid
#print axioms opposite_classes_card
#print axioms opposite_classes_contain
#print axioms opposite_prime_classes_card
#print axioms opposite_exception_count
#print axioms opposite_weight_at_most
#print axioms opposite_weight_periodic
#print axioms opposite_dimension

end Erdos242Egyptian
