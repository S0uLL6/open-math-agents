module
public import Blocks

public section
open Finset
namespace Erdos542Packing
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def weight51 (a : ℕ) : ℕ :=
  (if a ≤ 27 then
  (if a ≤ 13 then
    (if a ≤ 6 then
      0 else
      (if a ≤ 10 then 0 else (if a ≤ 12 then (if a ≤ 11 then 15152 else 0) else 12821))) else
    (if a ≤ 20 then
      (if a ≤ 17 then (if a ≤ 15 then (if a ≤ 14 then 0 else 11112) else (if a ≤ 16 then 0 else 9804)) else (if a ≤ 19 then (if a ≤ 18 then 13889 else 26316) else 0)) else
      (if a ≤ 24 then (if a ≤ 22 then (if a ≤ 21 then 0 else 22728) else (if a ≤ 23 then 21740 else 10417)) else (if a ≤ 26 then (if a ≤ 25 then 20000 else 38462) else 37038)))) else
  (if a ≤ 41 then
    (if a ≤ 34 then
      (if a ≤ 31 then (if a ≤ 29 then (if a ≤ 28 then 35715 else 34483) else (if a ≤ 30 then 33334 else 32259)) else (if a ≤ 33 then (if a ≤ 32 then 31250 else 30304) else 29412)) else
      (if a ≤ 38 then (if a ≤ 36 then (if a ≤ 35 then 28572 else 41667) else (if a ≤ 37 then 27028 else 26316)) else (if a ≤ 40 then (if a ≤ 39 then 25642 else 52084) else 24391))) else
    (if a ≤ 48 then
      (if a ≤ 45 then (if a ≤ 43 then (if a ≤ 42 then 47620 else 23256) else (if a ≤ 44 then 22728 else 22223)) else (if a ≤ 47 then (if a ≤ 46 then 21740 else 21277) else 31250)) else
      (if a ≤ 51 then (if a ≤ 50 then (if a ≤ 49 then 20409 else 20000) else 19608) else (if a ≤ 53 then (if a ≤ 52 then 19231 else 18868) else 18519)))))

private theorem cert51 : BlockCertificate 51 54 1000000 weight51 := by decide +kernel

theorem window_51_54 : CheckedRange 51 54 := checked_range_of_weights weight51 cert51

end Erdos542Packing
