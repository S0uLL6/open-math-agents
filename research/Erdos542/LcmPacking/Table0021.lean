module
public import Blocks

public section
open Finset
namespace Erdos542Packing
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def weight21 (a : ℕ) : ℕ :=
  (if a ≤ 11 then
  (if a ≤ 5 then
    (if a ≤ 2 then 0 else (if a ≤ 4 then 0 else 33334)) else
    (if a ≤ 8 then (if a ≤ 7 then (if a ≤ 6 then 0 else 23810) else 62500) else (if a ≤ 10 then (if a ≤ 9 then 27778 else 50000) else 90910))) else
  (if a ≤ 17 then
    (if a ≤ 14 then (if a ≤ 13 then (if a ≤ 12 then 83334 else 76924) else 71429) else (if a ≤ 16 then (if a ≤ 15 then 66667 else 62500) else 58824)) else
    (if a ≤ 20 then (if a ≤ 19 then (if a ≤ 18 then 83334 else 52632) else 50000) else (if a ≤ 21 then 47620 else 45455))))

private theorem cert21 : BlockCertificate 21 22 1000000 weight21 := by decide +kernel

theorem window_21_22 : CheckedRange 21 22 := checked_range_of_weights weight21 cert21

end Erdos542Packing
