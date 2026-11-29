module
public import Blocks

public section
open Finset
namespace Erdos542Packing
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def weight58 (a : ℕ) : ℕ :=
  (if a ≤ 30 then
  (if a ≤ 15 then
    (if a ≤ 7 then
      0 else
      (if a ≤ 11 then 0 else (if a ≤ 13 then (if a ≤ 12 then 0 else 12821) else 0))) else
    (if a ≤ 23 then
      (if a ≤ 19 then (if a ≤ 17 then (if a ≤ 16 then 0 else 9804) else (if a ≤ 18 then 0 else 8772)) else (if a ≤ 21 then (if a ≤ 20 then 25000 else 0) else (if a ≤ 22 then 22728 else 21740))) else
      (if a ≤ 27 then (if a ≤ 25 then (if a ≤ 24 then 11343 else 0) else (if a ≤ 26 then 19231 else 0)) else (if a ≤ 29 then (if a ≤ 28 then 0 else 17242) else 33334)))) else
  (if a ≤ 46 then
    (if a ≤ 38 then
      (if a ≤ 34 then (if a ≤ 32 then (if a ≤ 31 then 32259 else 31250) else (if a ≤ 33 then 30304 else 29412)) else (if a ≤ 36 then (if a ≤ 35 then 28572 else 40741) else (if a ≤ 37 then 27028 else 26316))) else
      (if a ≤ 42 then (if a ≤ 40 then (if a ≤ 39 then 25642 else 25000) else (if a ≤ 41 then 24391 else 47620)) else (if a ≤ 44 then (if a ≤ 43 then 23256 else 22728) else (if a ≤ 45 then 33334 else 21740)))) else
    (if a ≤ 54 then
      (if a ≤ 50 then (if a ≤ 48 then (if a ≤ 47 then 21277 else 31250) else (if a ≤ 49 then 20409 else 40000)) else (if a ≤ 52 then (if a ≤ 51 then 19608 else 19231) else (if a ≤ 53 then 18868 else 37038))) else
      (if a ≤ 58 then (if a ≤ 56 then (if a ≤ 55 then 18182 else 35715) else (if a ≤ 57 then 17544 else 17242)) else (if a ≤ 60 then (if a ≤ 59 then 16950 else 16667) else 16394)))))

private theorem cert58 : BlockCertificate 58 61 1000000 weight58 := by decide +kernel

theorem window_58_61 : CheckedRange 58 61 := checked_range_of_weights weight58 cert58

end Erdos542Packing
