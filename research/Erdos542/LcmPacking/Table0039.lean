module
public import Blocks

public section
open Finset
namespace Erdos542Packing
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def weight39 (a : ℕ) : ℕ :=
  (if a ≤ 20 then
  (if a ≤ 10 then
    0 else
    (if a ≤ 15 then
      (if a ≤ 13 then (if a ≤ 12 then (if a ≤ 11 then 15152 else 0) else 12821) else (if a ≤ 14 then 35715 else 16667)) else
      (if a ≤ 18 then (if a ≤ 17 then (if a ≤ 16 then 31250 else 29412) else 0) else (if a ≤ 19 then 26316 else 50000)))) else
  (if a ≤ 30 then
    (if a ≤ 25 then
      (if a ≤ 23 then (if a ≤ 22 then (if a ≤ 21 then 47620 else 45455) else 43479) else (if a ≤ 24 then 62500 else 40000)) else
      (if a ≤ 28 then (if a ≤ 27 then (if a ≤ 26 then 38462 else 37038) else 35715) else (if a ≤ 29 then 34483 else 50000))) else
    (if a ≤ 35 then
      (if a ≤ 33 then (if a ≤ 32 then (if a ≤ 31 then 32259 else 31250) else 30304) else (if a ≤ 34 then 29412 else 28572)) else
      (if a ≤ 38 then (if a ≤ 37 then (if a ≤ 36 then 74075 else 27028) else 26316) else (if a ≤ 39 then 25642 else 25000)))))

private theorem cert39 : BlockCertificate 39 40 1000000 weight39 := by decide +kernel

theorem window_39_40 : CheckedRange 39 40 := checked_range_of_weights weight39 cert39

end Erdos542Packing
