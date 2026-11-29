module
public import Blocks

public section
open Finset
namespace Erdos542Packing
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def weight15 (a : ℕ) : ℕ :=
  (if a ≤ 8 then
  (if a ≤ 4 then
    0 else
    (if a ≤ 6 then (if a ≤ 5 then 33334 else 41667) else (if a ≤ 7 then 71429 else 125000))) else
  (if a ≤ 12 then (if a ≤ 10 then (if a ≤ 9 then 111112 else 100000) else (if a ≤ 11 then 90910 else 125000)) else (if a ≤ 14 then (if a ≤ 13 then 76924 else 71429) else (if a ≤ 15 then 66667 else 62500))))

private theorem cert15 : BlockCertificate 15 16 1000000 weight15 := by decide +kernel

theorem window_15_16 : CheckedRange 15 16 := checked_range_of_weights weight15 cert15

end Erdos542Packing
