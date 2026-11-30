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
public import PairBlock08192
public import PairBlock08704
public import PairBlock09216
public import PairBlock09728
public import PairBlock10240
public import PairBlock10752
public import PairBlock11264
public import PairBlock11776
public import PairBlock12288
public import PairBlock12800
public import PairBlock13312
public import PairBlock13824
public import PairBlock14336
public import PairBlock14848
public import PairBlock15360
public import PairBlock15872
public import PairBlock16384
public import PairBlock16896
public import PairBlock17408
public import PairBlock17920
public import PairBlock18432
public import PairBlock18944
public import PairBlock19456
public import PairBlock19968

public section
namespace Erdos470PrimePairs.Finite

theorem finite_centers : Covered 0 20480 :=
  (join (join (join (join (join block0 block512) (join block1024 (join block1536 block2048))) (join (join block2560 block3072) (join block3584 (join block4096 block4608)))) (join (join (join block5120 block5632) (join block6144 (join block6656 block7168))) (join (join block7680 block8192) (join block8704 (join block9216 block9728))))) (join (join (join (join block10240 block10752) (join block11264 (join block11776 block12288))) (join (join block12800 block13312) (join block13824 (join block14336 block14848)))) (join (join (join block15360 block15872) (join block16384 (join block16896 block17408))) (join (join block17920 block18432) (join block18944 (join block19456 block19968))))))

theorem finite_odd_range {t : ℕ} (lower : 1<t) (odd : Odd t) (upper : t≤40961) :
    PairAt (2*t^2-1) := by
  obtain ⟨k,hk⟩ := odd
  have bound : k-1<20480 := by omega
  have pair := finite_centers (j:=k-1) (Nat.zero_le _) bound
  have e : 2*(k-1)+3=t := by omega
  simpa only [center,e] using pair

#print axioms finite_odd_range

end Erdos470PrimePairs.Finite
