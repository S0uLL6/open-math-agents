module
public import Blocks

public section
open Finset
namespace Erdos542Packing
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def weight47 (a : ℕ) : ℕ :=
  (if a ≤ 23 then
  (if a ≤ 11 then
    (if a ≤ 5 then
      0 else
      (if a ≤ 8 then (if a ≤ 7 then (if a ≤ 6 then 0 else 30953) else 0) else (if a ≤ 10 then 0 else 15152))) else
    (if a ≤ 17 then
      (if a ≤ 14 then (if a ≤ 13 then (if a ≤ 12 then 0 else 12821) else 0) else (if a ≤ 16 then (if a ≤ 15 then 0 else 31250) else 29412)) else
      (if a ≤ 20 then (if a ≤ 19 then (if a ≤ 18 then 0 else 26316) else 25000) else (if a ≤ 22 then (if a ≤ 21 then 11905 else 22728) else 21740)))) else
  (if a ≤ 35 then
    (if a ≤ 29 then
      (if a ≤ 26 then (if a ≤ 25 then (if a ≤ 24 then 41667 else 40000) else 38462) else (if a ≤ 28 then (if a ≤ 27 then 37038 else 35715) else 34483)) else
      (if a ≤ 32 then (if a ≤ 31 then (if a ≤ 30 then 50000 else 32259) else 31250) else (if a ≤ 34 then (if a ≤ 33 then 30304 else 29412) else 28572))) else
    (if a ≤ 41 then
      (if a ≤ 38 then (if a ≤ 37 then (if a ≤ 36 then 55556 else 27028) else 26316) else (if a ≤ 40 then (if a ≤ 39 then 25642 else 25000) else 24391)) else
      (if a ≤ 44 then (if a ≤ 43 then (if a ≤ 42 then 35715 else 23256) else 22728) else (if a ≤ 46 then (if a ≤ 45 then 22223 else 21740) else 21277)))))

private theorem cert47 : BlockCertificate 47 47 1000000 weight47 := by decide +kernel

theorem window_47_47 : CheckedRange 47 47 := checked_range_of_weights weight47 cert47

end Erdos542Packing
