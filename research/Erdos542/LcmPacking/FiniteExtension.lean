module
public import FiniteWindow
public import Table0511
public import Table0257
public import Table0279
public import Table0300
public import Table0326
public import Table0358
public import Table0389
public import Table0424
public import Table0460
public import Table0498

public section
open Finset
namespace Erdos542Packing

theorem reciprocal_12_522 : CheckedRange 12 522 :=
  (adjacent_ranges (adjacent_ranges (adjacent_ranges reciprocal_12_256 window_257_278) (adjacent_ranges window_279_299 (adjacent_ranges window_300_325 window_326_357))) (adjacent_ranges (adjacent_ranges window_358_388 (adjacent_ranges window_389_423 window_424_459)) (adjacent_ranges window_460_497 (adjacent_ranges window_498_510 window_511_522))))

theorem loss_12_522 {n : ℕ} (lo : 12 ≤ n) (hi : n ≤ 522)
    (A : Finset ℕ) (hA : A ⊆ Icc 1 n)
    (sep : ∀ a ∈ A, ∀ c ∈ A, a ≠ c → n < a.lcm c) (large : ∀ a ∈ A, n < a*a) :
    ∑ a ∈ A, ((n % a : ℕ) : ℚ) / a ≤
      (((Icc 1 n).filter (fun m => ∀ a ∈ A, ¬ a ∣ m)).card : ℚ) :=
  loss_of_reciprocal_bound (reciprocal_12_522 lo hi) A hA sep large

#print axioms reciprocal_12_522
#print axioms loss_12_522
end Erdos542Packing
