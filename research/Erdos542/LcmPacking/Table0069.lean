module
public import Blocks

public section
open Finset
namespace Erdos542Packing
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def weight69 (a : ℕ) : ℕ :=
  (if a ≤ 35 then
  (if a ≤ 17 then
    (if a ≤ 8 then
      0 else
      (if a ≤ 13 then
        0 else
        (if a ≤ 15 then (if a ≤ 14 then 3969 else 0) else (if a ≤ 16 then 0 else 9804)))) else
    (if a ≤ 26 then
      (if a ≤ 22 then
        (if a ≤ 20 then (if a ≤ 19 then (if a ≤ 18 then 0 else 8772) else 0) else (if a ≤ 21 then 0 else 19697)) else
        (if a ≤ 24 then (if a ≤ 23 then 7247 else 10417) else (if a ≤ 25 then 1244 else 19231))) else
      (if a ≤ 31 then
        (if a ≤ 29 then (if a ≤ 28 then (if a ≤ 27 then 9260 else 17858) else 17242) else (if a ≤ 30 then 0 else 16130)) else
        (if a ≤ 33 then (if a ≤ 32 then 15625 else 15152) else (if a ≤ 34 then 14706 else 28572))))) else
  (if a ≤ 53 then
    (if a ≤ 44 then
      (if a ≤ 40 then
        (if a ≤ 38 then (if a ≤ 37 then (if a ≤ 36 then 27778 else 27028) else 26316) else (if a ≤ 39 then 25642 else 25000)) else
        (if a ≤ 42 then (if a ≤ 41 then 24391 else 31747) else (if a ≤ 43 then 23256 else 22728))) else
      (if a ≤ 49 then
        (if a ≤ 47 then (if a ≤ 46 then (if a ≤ 45 then 30424 else 21740) else 21277) else (if a ≤ 48 then 31250 else 20409)) else
        (if a ≤ 51 then (if a ≤ 50 then 38757 else 19608) else (if a ≤ 52 then 19231 else 18868)))) else
    (if a ≤ 62 then
      (if a ≤ 58 then
        (if a ≤ 56 then (if a ≤ 55 then (if a ≤ 54 then 27778 else 18182) else 17858) else (if a ≤ 57 then 17544 else 17242)) else
        (if a ≤ 60 then (if a ≤ 59 then 16950 else 36244) else (if a ≤ 61 then 16394 else 16130))) else
      (if a ≤ 67 then
        (if a ≤ 65 then (if a ≤ 64 then (if a ≤ 63 then 15874 else 15625) else 15385) else (if a ≤ 66 then 15152 else 14926)) else
        (if a ≤ 69 then (if a ≤ 68 then 14706 else 14493) else (if a ≤ 70 then 14286 else 14085))))))

private theorem cert69 : BlockCertificate 69 71 1000000 weight69 := by decide +kernel

theorem window_69_71 : CheckedRange 69 71 := checked_range_of_weights weight69 cert69

end Erdos542Packing
