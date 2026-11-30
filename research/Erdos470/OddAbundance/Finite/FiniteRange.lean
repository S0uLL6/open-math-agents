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
public import PairBlock24576
public import PairBlock25088
public import PairBlock25600
public import PairBlock26112
public import PairBlock26624
public import PairBlock27136
public import PairBlock27648
public import PairBlock28160

public section
namespace Erdos470PrimePairs.Finite

theorem finite_centers : Covered 0 28672 :=
  (join (join (join (join (join block0 (join block512 block1024)) (join (join block1536 block2048) (join block2560 block3072))) (join (join block3584 (join block4096 block4608)) (join (join block5120 block5632) (join block6144 block6656)))) (join (join (join block7168 (join block7680 block8192)) (join (join block8704 block9216) (join block9728 block10240))) (join (join block10752 (join block11264 block11776)) (join (join block12288 block12800) (join block13312 block13824))))) (join (join (join (join block14336 (join block14848 block15360)) (join (join block15872 block16384) (join block16896 block17408))) (join (join block17920 (join block18432 block18944)) (join (join block19456 block19968) (join block20480 block20992)))) (join (join (join block21504 (join block22016 block22528)) (join (join block23040 block23552) (join block24064 block24576))) (join (join block25088 (join block25600 block26112)) (join (join block26624 block27136) (join block27648 block28160))))))

theorem finite_odd_range {t : ℕ} (lower : 1<t) (odd : Odd t) (upper : t≤57345) :
    PairAt (2*t^2-1) := by
  obtain ⟨k,hk⟩ := odd
  have bound : k-1<28672 := by omega
  have pair := finite_centers (j:=k-1) (Nat.zero_le _) bound
  have e : 2*(k-1)+3=t := by omega
  simpa only [center,e] using pair

#print axioms finite_odd_range

end Erdos470PrimePairs.Finite
