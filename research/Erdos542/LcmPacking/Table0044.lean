module
public import Blocks

public section
open Finset
namespace Erdos542Packing
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def weight44 (a : ℕ) : ℕ :=
  (if a ≤ 22 then
  (if a ≤ 11 then
    (if a ≤ 5 then
      0 else
      (if a ≤ 8 then 0 else (if a ≤ 10 then 0 else 15152))) else
    (if a ≤ 17 then
      (if a ≤ 14 then (if a ≤ 13 then (if a ≤ 12 then 0 else 12821) else 30953) else (if a ≤ 16 then (if a ≤ 15 then 16667 else 31250) else 29412)) else
      (if a ≤ 20 then (if a ≤ 19 then (if a ≤ 18 then 32408 else 26316) else 25000) else (if a ≤ 21 then 23810 else 22728)))) else
  (if a ≤ 33 then
    (if a ≤ 28 then
      (if a ≤ 25 then (if a ≤ 24 then (if a ≤ 23 then 43479 else 41667) else 40000) else (if a ≤ 27 then (if a ≤ 26 then 38462 else 37038) else 35715)) else
      (if a ≤ 31 then (if a ≤ 30 then (if a ≤ 29 then 34483 else 50000) else 32259) else (if a ≤ 32 then 31250 else 30304))) else
    (if a ≤ 39 then
      (if a ≤ 36 then (if a ≤ 35 then (if a ≤ 34 then 29412 else 28572) else 41667) else (if a ≤ 38 then (if a ≤ 37 then 27028 else 26316) else 25642)) else
      (if a ≤ 42 then (if a ≤ 41 then (if a ≤ 40 then 25000 else 24391) else 23810) else (if a ≤ 43 then 23256 else 22728)))))

private theorem cert44 : BlockCertificate 44 44 1000000 weight44 := by decide +kernel

theorem window_44_44 : CheckedRange 44 44 := checked_range_of_weights weight44 cert44

end Erdos542Packing
