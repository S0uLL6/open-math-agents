module
public import Blocks

public section
open Finset
namespace Erdos542Packing
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def weight26 (a : ℕ) : ℕ :=
  (if a ≤ 13 then
  (if a ≤ 6 then
    0 else
    (if a ≤ 10 then (if a ≤ 8 then (if a ≤ 7 then 23810 else 0) else (if a ≤ 9 then 27778 else 50000)) else (if a ≤ 12 then (if a ≤ 11 then 45455 else 20834) else 38462))) else
  (if a ≤ 20 then
    (if a ≤ 17 then (if a ≤ 15 then (if a ≤ 14 then 71429 else 66667) else (if a ≤ 16 then 62500 else 58824)) else (if a ≤ 19 then (if a ≤ 18 then 83334 else 52632) else 50000)) else
    (if a ≤ 24 then (if a ≤ 22 then (if a ≤ 21 then 47620 else 45455) else (if a ≤ 23 then 43479 else 62500)) else (if a ≤ 26 then (if a ≤ 25 then 40000 else 38462) else 37038))))

private theorem cert26 : BlockCertificate 26 27 1000000 weight26 := by decide +kernel

theorem window_26_27 : CheckedRange 26 27 := checked_range_of_weights weight26 cert26

end Erdos542Packing
