module
public import Blocks

public section
open Finset
namespace Erdos542Packing
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def weight41 (a : ℕ) : ℕ :=
  (if a ≤ 21 then
  (if a ≤ 10 then
    0 else
    (if a ≤ 16 then
      (if a ≤ 13 then (if a ≤ 12 then (if a ≤ 11 then 15152 else 0) else 12821) else (if a ≤ 15 then (if a ≤ 14 then 35715 else 0) else 31250)) else
      (if a ≤ 19 then (if a ≤ 18 then (if a ≤ 17 then 29412 else 0) else 26316) else (if a ≤ 20 then 25000 else 47620)))) else
  (if a ≤ 32 then
    (if a ≤ 27 then
      (if a ≤ 24 then (if a ≤ 23 then (if a ≤ 22 then 45455 else 43479) else 41667) else (if a ≤ 26 then (if a ≤ 25 then 40000 else 38462) else 37038)) else
      (if a ≤ 30 then (if a ≤ 29 then (if a ≤ 28 then 35715 else 34483) else 66667) else (if a ≤ 31 then 32259 else 31250))) else
    (if a ≤ 37 then
      (if a ≤ 35 then (if a ≤ 34 then (if a ≤ 33 then 30304 else 29412) else 28572) else (if a ≤ 36 then 74075 else 27028)) else
      (if a ≤ 40 then (if a ≤ 39 then (if a ≤ 38 then 26316 else 25642) else 25000) else (if a ≤ 41 then 24391 else 23810)))))

private theorem cert41 : BlockCertificate 41 42 1000000 weight41 := by decide +kernel

theorem window_41_42 : CheckedRange 41 42 := checked_range_of_weights weight41 cert41

end Erdos542Packing
