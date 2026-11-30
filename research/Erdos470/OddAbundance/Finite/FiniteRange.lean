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
public import PairBlock20480
public import PairBlock20992
public import PairBlock21504
public import PairBlock22016
public import PairBlock22528
public import PairBlock23040
public import PairBlock23552
public import PairBlock24064

public section
namespace Erdos470PrimePairs.Finite

theorem finite_centers : Covered 0 24576 :=
  (join (join (join (join (join block0 (join block512 block1024)) (join block1536 (join block2048 block2560))) (join (join block3072 (join block3584 block4096)) (join block4608 (join block5120 block5632)))) (join (join (join block6144 (join block6656 block7168)) (join block7680 (join block8192 block8704))) (join (join block9216 (join block9728 block10240)) (join block10752 (join block11264 block11776))))) (join (join (join (join block12288 (join block12800 block13312)) (join block13824 (join block14336 block14848))) (join (join block15360 (join block15872 block16384)) (join block16896 (join block17408 block17920)))) (join (join (join block18432 (join block18944 block19456)) (join block19968 (join block20480 block20992))) (join (join block21504 (join block22016 block22528)) (join block23040 (join block23552 block24064))))))

theorem finite_odd_range {t : ℕ} (lower : 1<t) (odd : Odd t) (upper : t≤49153) :
    PairAt (2*t^2-1) := by
  obtain ⟨k,hk⟩ := odd
  have bound : k-1<24576 := by omega
  have pair := finite_centers (j:=k-1) (Nat.zero_le _) bound
  have e : 2*(k-1)+3=t := by omega
  simpa only [center,e] using pair

#print axioms finite_odd_range

end Erdos470PrimePairs.Finite
