module
public import Blocks

public section
open Finset
namespace Erdos542Packing
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def weight24 (a : ℕ) : ℕ :=
  (if a ≤ 12 then
  (if a ≤ 6 then
    (if a ≤ 3 then 0 else (if a ≤ 5 then (if a ≤ 4 then 0 else 33334) else 0)) else
    (if a ≤ 9 then (if a ≤ 8 then (if a ≤ 7 then 23810 else 0) else 27778) else (if a ≤ 11 then (if a ≤ 10 then 50000 else 45455) else 20834))) else
  (if a ≤ 19 then
    (if a ≤ 16 then (if a ≤ 14 then (if a ≤ 13 then 76924 else 71429) else (if a ≤ 15 then 66667 else 62500)) else (if a ≤ 18 then (if a ≤ 17 then 58824 else 83334) else 52632)) else
    (if a ≤ 22 then (if a ≤ 21 then (if a ≤ 20 then 50000 else 47620) else 45455) else (if a ≤ 24 then (if a ≤ 23 then 43479 else 62500) else 40000))))

private theorem cert24 : BlockCertificate 24 25 1000000 weight24 := by decide +kernel

theorem window_24_25 : CheckedRange 24 25 := checked_range_of_weights weight24 cert24

end Erdos542Packing
