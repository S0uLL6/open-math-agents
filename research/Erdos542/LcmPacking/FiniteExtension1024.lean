module
public import FiniteExtension
public import Table0523
public import Table0549
public import Table0580
public import Table0611
public import Table0643
public import Table0673
public import Table0706
public import Table0740
public import Table0772
public import Table0805
public import Table0841
public import Table0881
public import Table0920
public import Table0961
public import Table0984
public import Table1005

public section
open Finset
namespace Erdos542Packing

theorem reciprocal_12_1024 : CheckedRange 12 1024 :=
  (adjacent_ranges (adjacent_ranges (adjacent_ranges (adjacent_ranges reciprocal_12_522
    window_523_548) (adjacent_ranges window_549_579 window_580_610)) (adjacent_ranges
    (adjacent_ranges window_611_642 window_643_672) (adjacent_ranges window_673_705
    window_706_739))) (adjacent_ranges (adjacent_ranges (adjacent_ranges window_740_771
    window_772_804) (adjacent_ranges window_805_840 window_841_880)) (adjacent_ranges
    (adjacent_ranges window_881_919 window_920_960) (adjacent_ranges (adjacent_ranges
    window_961_983 window_984_1004) window_1005_1024))))

theorem loss_12_1024 {n : ℕ} (lo : 12 ≤ n) (hi : n ≤ 1024)
    (A : Finset ℕ) (hA : A ⊆ Icc 1 n)
    (sep : ∀ a ∈ A, ∀ c ∈ A, a ≠ c → n < a.lcm c) (large : ∀ a ∈ A, n < a*a) :
    ∑ a ∈ A, ((n % a : ℕ) : ℚ) / a ≤
      (((Icc 1 n).filter (fun m => ∀ a ∈ A, ¬ a ∣ m)).card : ℚ) :=
  loss_of_reciprocal_bound (reciprocal_12_1024 lo hi) A hA sep large

#print axioms reciprocal_12_1024
#print axioms loss_12_1024
end Erdos542Packing
