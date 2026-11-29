module
public import Blocks

public section
open Finset
namespace Erdos542Packing
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def weight17 (a : ℕ) : ℕ :=
  (if a ≤ 8 then
  (if a ≤ 4 then
    0 else
    (if a ≤ 6 then (if a ≤ 5 then 33334 else 83334) else (if a ≤ 7 then 71429 else 62500))) else
  (if a ≤ 13 then
    (if a ≤ 11 then (if a ≤ 10 then (if a ≤ 9 then 111112 else 100000) else 90910) else (if a ≤ 12 then 83334 else 76924)) else
    (if a ≤ 15 then (if a ≤ 14 then 71429 else 66667) else (if a ≤ 16 then 62500 else 58824))))

private theorem cert17 : BlockCertificate 17 17 1000000 weight17 := by decide +kernel

theorem window_17_17 : CheckedRange 17 17 := checked_range_of_weights weight17 cert17

end Erdos542Packing
