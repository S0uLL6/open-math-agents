module
public import Blocks

public section
open Finset
namespace Erdos542Packing
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def weight12 (a : ℕ) : ℕ :=
  (if a ≤ 7 then
  (if a ≤ 3 then 0 else (if a ≤ 5 then (if a ≤ 4 then 0 else 100000) else (if a ≤ 6 then 41667 else 142858))) else
  (if a ≤ 11 then (if a ≤ 9 then (if a ≤ 8 then 125000 else 111112) else (if a ≤ 10 then 100000 else 90910)) else (if a ≤ 13 then (if a ≤ 12 then 125000 else 76924) else 71429)))

private theorem cert12 : BlockCertificate 12 14 1000000 weight12 := by decide +kernel

theorem window_12_14 : CheckedRange 12 14 := checked_range_of_weights weight12 cert12

end Erdos542Packing
