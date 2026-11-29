module
public import Blocks

public section
open Finset
namespace Erdos542Packing
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def weight18 (a : ℕ) : ℕ :=
  (if a ≤ 10 then
  (if a ≤ 5 then
    (if a ≤ 2 then 0 else (if a ≤ 4 then 0 else 33334)) else
    (if a ≤ 8 then (if a ≤ 7 then (if a ≤ 6 then 0 else 71429) else 62500) else (if a ≤ 9 then 27778 else 100000))) else
  (if a ≤ 15 then
    (if a ≤ 13 then (if a ≤ 12 then (if a ≤ 11 then 90910 else 83334) else 76924) else (if a ≤ 14 then 71429 else 66667)) else
    (if a ≤ 18 then (if a ≤ 17 then (if a ≤ 16 then 62500 else 58824) else 83334) else (if a ≤ 19 then 52632 else 50000))))

private theorem cert18 : BlockCertificate 18 20 1000000 weight18 := by decide +kernel

theorem window_18_20 : CheckedRange 18 20 := checked_range_of_weights weight18 cert18

end Erdos542Packing
