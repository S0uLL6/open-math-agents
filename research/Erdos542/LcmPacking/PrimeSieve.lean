module
public import OddMajority

public section
open Finset
namespace Erdos542Packing.PrimeSieve

/-- For the interval used below, coprimality with 316! proves primality. -/
@[expose] def keep (a : ℕ) : Prop := a.gcd (Nat.factorial 316)=1
instance (a : ℕ) : Decidable (keep a) := by unfold keep; infer_instance

@[expose] def score (a : ℕ) : ℕ :=
  if keep a then 100000*(10000000/a)+1 else 0

@[expose] def accumulate (lo : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => accumulate lo k + score (lo+k)

theorem interval_score (lo len : ℕ) :
    accumulate lo len = ∑ a∈Ico lo (lo+len), score a := by
  induction len with
  | zero => simp [accumulate]
  | succ k ih =>
    have add : Ico lo (lo+(k+1)) = insert (lo+k) (Ico lo (lo+k)) := by
      ext a
      simp only [mem_Ico,mem_insert]
      omega
    rw [accumulate,ih,add,sum_insert (by simp)]
    exact Nat.add_comm ..

theorem add_blocks (lo a b : ℕ) :
    accumulate lo (a+b) = accumulate lo a + accumulate (lo+a) b := by
  induction b with
  | zero => simp [accumulate]
  | succ k ih =>
    change accumulate lo (a+k)+score (lo+(a+k)) =
      accumulate lo a+(accumulate (lo+a) k+score ((lo+a)+k))
    rw [ih,Nat.add_assoc lo a k,Nat.add_assoc]

end Erdos542Packing.PrimeSieve
