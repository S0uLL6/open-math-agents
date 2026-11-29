module
public import Blocks

public section
open Finset
namespace Erdos542Packing
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def weight55 (a : ℕ) : ℕ :=
  (if a ≤ 28 then
  (if a ≤ 14 then
    (if a ≤ 7 then
      0 else
      (if a ≤ 11 then 0 else (if a ≤ 13 then (if a ≤ 12 then 0 else 12821) else 0))) else
    (if a ≤ 21 then
      (if a ≤ 18 then (if a ≤ 16 then (if a ≤ 15 then 0 else 1158) else (if a ≤ 17 then 9804 else 0)) else (if a ≤ 20 then (if a ≤ 19 then 26316 else 0) else 11905)) else
      (if a ≤ 25 then (if a ≤ 23 then (if a ≤ 22 then 22728 else 21740) else (if a ≤ 24 then 12500 else 0)) else (if a ≤ 27 then (if a ≤ 26 then 19231 else 0) else 35715)))) else
  (if a ≤ 43 then
    (if a ≤ 36 then
      (if a ≤ 32 then (if a ≤ 30 then (if a ≤ 29 then 34483 else 33334) else (if a ≤ 31 then 32259 else 31250)) else (if a ≤ 34 then (if a ≤ 33 then 30304 else 29412) else (if a ≤ 35 then 28572 else 40741))) else
      (if a ≤ 40 then (if a ≤ 38 then (if a ≤ 37 then 27028 else 26316) else (if a ≤ 39 then 25642 else 50000)) else (if a ≤ 42 then (if a ≤ 41 then 24391 else 35715) else 23256))) else
    (if a ≤ 50 then
      (if a ≤ 47 then (if a ≤ 45 then (if a ≤ 44 then 22728 else 33334) else (if a ≤ 46 then 21740 else 21277)) else (if a ≤ 49 then (if a ≤ 48 then 30093 else 20409) else 40000)) else
      (if a ≤ 54 then (if a ≤ 52 then (if a ≤ 51 then 19608 else 19231) else (if a ≤ 53 then 18868 else 37038)) else (if a ≤ 56 then (if a ≤ 55 then 18182 else 17858) else 17544)))))

private theorem cert55 : BlockCertificate 55 57 1000000 weight55 := by decide +kernel

theorem window_55_57 : CheckedRange 55 57 := checked_range_of_weights weight55 cert55

end Erdos542Packing
