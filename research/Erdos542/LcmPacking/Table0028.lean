module
public import Blocks

public section
open Finset
namespace Erdos542Packing
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def weight28 (a : ℕ) : ℕ :=
  (if a ≤ 14 then
  (if a ≤ 7 then
    (if a ≤ 3 then 0 else (if a ≤ 5 then 0 else (if a ≤ 6 then 0 else 23810))) else
    (if a ≤ 11 then (if a ≤ 9 then 0 else (if a ≤ 10 then 50000 else 45455)) else (if a ≤ 13 then (if a ≤ 12 then 30093 else 38462) else 35715))) else
  (if a ≤ 22 then
    (if a ≤ 18 then (if a ≤ 16 then (if a ≤ 15 then 66667 else 62500) else (if a ≤ 17 then 58824 else 74075)) else (if a ≤ 20 then (if a ≤ 19 then 52632 else 50000) else (if a ≤ 21 then 47620 else 45455))) else
    (if a ≤ 26 then (if a ≤ 24 then (if a ≤ 23 then 43479 else 62500) else (if a ≤ 25 then 40000 else 38462)) else (if a ≤ 28 then (if a ≤ 27 then 37038 else 35715) else 34483))))

private theorem cert28 : BlockCertificate 28 29 1000000 weight28 := by decide +kernel

theorem window_28_29 : CheckedRange 28 29 := checked_range_of_weights weight28 cert28

end Erdos542Packing
