module
public import PairBlock00000
public import PairBlock00512
public import PairBlock01024
public import PairBlock01536
public import PairBlock02048
public import PairBlock02560
public import PairBlock03072
public import PairBlock03584
public import PairBlock04096
public import PairBlock04608
public import PairBlock05120
public import PairBlock05632
public import PairBlock06144
public import PairBlock06656
public import PairBlock07168
public import PairBlock07680

public section
namespace Erdos470PrimePairs.Finite

theorem finite_centers : Covered 0 8192 :=
  (join (join (join (join block0 block512) (join block1024 block1536)) (join (join block2048 block2560) (join block3072 block3584))) (join (join (join block4096 block4608) (join block5120 block5632)) (join (join block6144 block6656) (join block7168 block7680))))

theorem finite_odd_range {t : ℕ} (lower : 1<t) (odd : Odd t) (upper : t≤16385) :
    PairAt (2*t^2-1) := by
  obtain ⟨k,hk⟩ := odd
  have bound : k-1<8192 := by omega
  have pair := finite_centers (j:=k-1) (Nat.zero_le _) bound
  have e : 2*(k-1)+3=t := by omega
  simpa only [center,e] using pair

#print axioms finite_odd_range

end Erdos470PrimePairs.Finite
