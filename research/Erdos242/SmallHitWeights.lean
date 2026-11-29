module
public import EulerTruncation
public section

namespace Erdos242Egyptian

open Finset

/-- Summing the reciprocal weights of all sets of at most M exceptional
primes costs at most the M-th power of one plus their total weight. -/
theorem bounded_hit_weights (Q : Finset ℕ) (w : ℕ → ℝ) (hw : ∀ q, 0≤w q) (M : ℕ) :
    (∑ D ∈ Q.powerset, if D.card≤M then ∏ q∈D, w q else 0) ≤ (1+∑ q∈Q,w q)^M := by
  classical
  induction Q using Finset.induction_on generalizing M with
  | empty => simp
  | @insert q Q hq ih =>
    cases M with
    | zero => simp
    | succ m =>
      let U := 1+∑ p∈Q,w p
      have up : 0≤U := add_nonneg (by norm_num) (sum_nonneg (fun q _ => hw q))
      have grow : U≤U+w q := le_add_of_nonneg_right (hw q)
      rw [sum_powerset_insert hq]
      have split :
          (∑ D ∈ Q.powerset, if (insert q D).card≤m+1 then ∏ p∈insert q D,w p else 0) =
          w q*(∑ D ∈ Q.powerset, if D.card≤m then ∏ p∈D,w p else 0) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro D hD
        have fresh : q∉D := fun h => hq (mem_powerset.mp hD h)
        rw [card_insert_of_notMem fresh,prod_insert fresh]
        by_cases hm : D.card≤m <;> simp [hm]
      change _+_≤(1+∑ p∈insert q Q,w p)^(m+1)
      rw [split,sum_insert hq]
      have bigger := pow_le_pow_left₀ up grow m
      calc
        _ ≤ U^(m+1)+w q*U^m := add_le_add (ih (m+1)) (mul_le_mul_of_nonneg_left (ih m) (hw q))
        _ = (U+w q)*U^m := by ring
        _ ≤ (U+w q)*(U+w q)^m := mul_le_mul_of_nonneg_left bigger (up.trans grow)
        _ = (1+(w q+∑ p∈Q,w p))^(m+1) := by dsimp [U]; rw [pow_succ']; ring

/-- Moduli obtained by multiplying at most M primes of size at most Y
remain uniformly small in the conditioning step. -/
theorem bounded_hit_modulus {D : Finset ℕ} {M Y : ℕ} (n : D.card≤M)
    (hy : 0<Y) (small : ∀ q∈D, q≤Y) : (∏ q∈D,q)≤Y^M := calc
  _ ≤ ∏ _q∈D,Y := prod_le_prod' small
  _ = Y^D.card := by simp
  _ ≤ _ := Nat.pow_le_pow_right hy n

#print axioms bounded_hit_weights
#print axioms bounded_hit_modulus

end Erdos242Egyptian
