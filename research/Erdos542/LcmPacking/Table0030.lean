module
public import Blocks

public section
open Finset
namespace Erdos542Packing
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def weight30 (a : ℕ) : ℕ :=
  (if a ≤ 16 then
  (if a ≤ 8 then
    (if a ≤ 4 then
      0 else
      (if a ≤ 6 then 0 else (if a ≤ 7 then 23810 else 0))) else
    (if a ≤ 12 then (if a ≤ 10 then 0 else (if a ≤ 11 then 45455 else 20834)) else (if a ≤ 14 then (if a ≤ 13 then 38462 else 35715) else (if a ≤ 15 then 0 else 62500)))) else
  (if a ≤ 24 then
    (if a ≤ 20 then (if a ≤ 18 then (if a ≤ 17 then 58824 else 74075) else (if a ≤ 19 then 52632 else 50000)) else (if a ≤ 22 then (if a ≤ 21 then 47620 else 45455) else (if a ≤ 23 then 43479 else 62500))) else
    (if a ≤ 28 then (if a ≤ 26 then (if a ≤ 25 then 40000 else 38462) else (if a ≤ 27 then 37038 else 35715)) else (if a ≤ 30 then (if a ≤ 29 then 34483 else 66667) else (if a ≤ 31 then 32259 else 31250)))))

private theorem cert30 : BlockCertificate 30 32 1000000 weight30 := by decide +kernel

theorem window_30_32 : CheckedRange 30 32 := checked_range_of_weights weight30 cert30

end Erdos542Packing
