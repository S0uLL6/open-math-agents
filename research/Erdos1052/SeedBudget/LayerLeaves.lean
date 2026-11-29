import SeedBudget.PureComponents

namespace Erdos1052SeedBudget
open Finset

private theorem odd_sum_lower (S : Finset ℕ) (b : ℕ)
    (lo : ∀ t ∈ S, b < t) (odd : ∀ t ∈ S, Odd t) :
    S.card*(b+S.card) ≤ ∑ t ∈ S,t := by
  induction S using Finset.induction_on_min generalizing b with
  | empty => simp
  | insert a S least ih =>
    have fresh : a ∉ S := fun h => (Nat.lt_irrefl _) (least a h)
    have ha := lo a (mem_insert_self _ _)
    obtain ⟨z,hz⟩ := odd a (mem_insert_self _ _)
    have next := ih (a+1) (by
      intro t ht
      have hlt := least t ht
      obtain ⟨y,hy⟩ := odd t (mem_insert_of_mem ht)
      omega) (fun t ht => odd t (mem_insert_of_mem ht))
    rw [card_insert_of_notMem fresh,sum_insert fresh]
    nlinarith only [next,ha,Nat.mul_le_mul_left S.card ha]

/-- All Mersenne leaves of a free layer obey the same quadratic budget,
also when several leaves feed a single branching component. -/
theorem pure_layer_leaf_budget {n u k w : ℕ} (hn : RegisteredNumber n) (hu : 3 ≤ u)
    (hk : 2 ≤ k) (eqn : (2^u+1)*w=2^(u*k)+1) (div : w ∣ 2^(padicValNat 2 n)+1)
    (free : componentCost n w=0) (L : Finset ℕ) (sub : L ⊆ seedComponent n w)
    (pure : ∀ s ∈ L, ∃ t : ℕ, s+1=2^t) :
    L.card*(u+L.card) ≤ u*(k-1) := by
  classical
  let weight (s : ℕ) := (s+1).factorization 2
  have exactWeight (s : ℕ) (hs : s ∈ L) : s+1=2^(weight s) := by
    obtain ⟨t,h⟩ := pure s hs
    simp [weight,h,Nat.prime_two.factorization_pow]
  obtain ⟨_,_,above,total⟩ := pure_layer_info hn hu hk eqn div free
  have eq := component_abundance hn div
  rw [free,pow_zero,mul_one] at eq
  have sum : (∑ s ∈ seedComponent n w,weight s)=u*(k-1) :=
    (pow_right_strictMono₀ (by decide : (1:ℚ)<2)).injective (eq.symm.trans total)
  have inj : Set.InjOn weight L := by
    intro s hs r hr same
    have a := exactWeight s hs
    have b := exactWeight r hr
    change weight s=weight r at same
    rw [same] at a
    omega
  have lower := odd_sum_lower (L.image weight) u (by
    intro t ht
    obtain ⟨s,hs,rfl⟩ := mem_image.mp ht
    have h := above s (sub hs)
    have w := exactWeight s hs
    by_contra! low
    have small := Nat.pow_le_pow_right (by decide : 0 < 2) low
    omega) (by
    intro t ht
    obtain ⟨s,hs,rfl⟩ := mem_image.mp ht
    exact leaf_odd hn (mem_filter.mp (sub hs)).1 (exactWeight s hs))
  rw [card_image_of_injOn inj,sum_image (f:=fun x : ℕ => x) inj] at lower
  exact lower.trans ((sum_le_sum_of_subset (f:=weight) sub).trans sum.le)

end Erdos1052SeedBudget
