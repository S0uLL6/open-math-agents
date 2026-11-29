module
public import Loss
public import Table0012
public import Table0015
public import Table0017
public import Table0018
public import Table0021
public import Table0023
public import Table0024
public import Table0026
public import Table0028
public import Table0030
public import Table0033
public import Table0035
public import Table0037
public import Table0039
public import Table0041
public import Table0043
public import Table0044
public import Table0045
public import Table0047
public import Table0048
public import Table0051
public import Table0055
public import Table0058
public import Table0062
public import Table0065
public import Table0069
public import Table0072
public import Table0075
public import Table0078
public import Table0082
public import Table0085
public import Table0089
public import Table0092
public import Table0096
public import Table0102
public import Table0106
public import Table0111
public import Table0115
public import Table0118
public import Table0121
public import Table0126
public import Table0132
public import Table0138
public import Table0144
public import Table0150
public import Table0156
public import Table0161
public import Table0166
public import Table0172
public import Table0179
public import Table0185
public import Table0191
public import Table0197
public import Table0203
public import Table0210
public import Table0218
public import Table0226
public import Table0234
public import Table0241
public import Table0248
public import Table0256

public section
open Finset
namespace Erdos542Packing

theorem reciprocal_12_256 : CheckedRange 12 256 :=
  (adjacent_ranges (adjacent_ranges (adjacent_ranges (adjacent_ranges (adjacent_ranges window_12_14 (adjacent_ranges window_15_16 window_17_17)) (adjacent_ranges (adjacent_ranges window_18_20 window_21_22) (adjacent_ranges window_23_23 window_24_25))) (adjacent_ranges (adjacent_ranges (adjacent_ranges window_26_27 window_28_29) (adjacent_ranges window_30_32 window_33_34)) (adjacent_ranges (adjacent_ranges window_35_36 window_37_38) (adjacent_ranges window_39_40 window_41_42)))) (adjacent_ranges (adjacent_ranges (adjacent_ranges window_43_43 (adjacent_ranges window_44_44 window_45_46)) (adjacent_ranges (adjacent_ranges window_47_47 window_48_50) (adjacent_ranges window_51_54 window_55_57))) (adjacent_ranges (adjacent_ranges (adjacent_ranges window_58_61 window_62_64) (adjacent_ranges window_65_68 window_69_71)) (adjacent_ranges (adjacent_ranges window_72_74 window_75_77) (adjacent_ranges window_78_81 window_82_84))))) (adjacent_ranges (adjacent_ranges (adjacent_ranges (adjacent_ranges window_85_88 (adjacent_ranges window_89_91 window_92_95)) (adjacent_ranges (adjacent_ranges window_96_101 window_102_105) (adjacent_ranges window_106_110 window_111_114))) (adjacent_ranges (adjacent_ranges (adjacent_ranges window_115_117 window_118_120) (adjacent_ranges window_121_125 window_126_131)) (adjacent_ranges (adjacent_ranges window_132_137 window_138_143) (adjacent_ranges window_144_149 window_150_155)))) (adjacent_ranges (adjacent_ranges (adjacent_ranges (adjacent_ranges window_156_160 window_161_165) (adjacent_ranges window_166_171 window_172_178)) (adjacent_ranges (adjacent_ranges window_179_184 window_185_190) (adjacent_ranges window_191_196 window_197_202))) (adjacent_ranges (adjacent_ranges (adjacent_ranges window_203_209 window_210_217) (adjacent_ranges window_218_225 window_226_233)) (adjacent_ranges (adjacent_ranges window_234_240 window_241_247) (adjacent_ranges window_248_255 window_256_256))))))

/-- The selected step for every admissible set throughout the certified range.
The extra condition that some member is at most n/4 is unnecessary in this range. -/
theorem loss_12_256 {n : ℕ} (lo : 12 ≤ n) (hi : n ≤ 256)
    (A : Finset ℕ) (hA : A ⊆ Icc 1 n)
    (sep : ∀ a ∈ A, ∀ c ∈ A, a ≠ c → n < a.lcm c) (large : ∀ a ∈ A, n < a*a) :
    ∑ a ∈ A, ((n % a : ℕ) : ℚ) / a ≤
      (((Icc 1 n).filter (fun m => ∀ a ∈ A, ¬ a ∣ m)).card : ℚ) :=
  loss_of_reciprocal_bound (reciprocal_12_256 lo hi) A hA sep large

#print axioms reciprocal_12_256
#print axioms loss_12_256
end Erdos542Packing
