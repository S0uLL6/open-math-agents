module
public import Blocks

public section
open Finset
namespace Erdos542Packing
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def weight43 (a : ℕ) : ℕ :=
  (if a ≤ 21 then
  (if a ≤ 10 then
    0 else
    (if a ≤ 16 then
      (if a ≤ 13 then (if a ≤ 12 then (if a ≤ 11 then 15152 else 0) else 12821) else (if a ≤ 15 then (if a ≤ 14 then 30953 else 16667) else 31250)) else
      (if a ≤ 19 then (if a ≤ 18 then (if a ≤ 17 then 29412 else 32408) else 26316) else (if a ≤ 20 then 25000 else 23810)))) else
  (if a ≤ 32 then
    (if a ≤ 27 then
      (if a ≤ 24 then (if a ≤ 23 then (if a ≤ 22 then 45455 else 43479) else 41667) else (if a ≤ 26 then (if a ≤ 25 then 40000 else 38462) else 37038)) else
      (if a ≤ 30 then (if a ≤ 29 then (if a ≤ 28 then 35715 else 34483) else 50000) else (if a ≤ 31 then 32259 else 31250))) else
    (if a ≤ 38 then
      (if a ≤ 35 then (if a ≤ 34 then (if a ≤ 33 then 30304 else 29412) else 28572) else (if a ≤ 37 then (if a ≤ 36 then 41667 else 27028) else 26316)) else
      (if a ≤ 41 then (if a ≤ 40 then (if a ≤ 39 then 25642 else 25000) else 24391) else (if a ≤ 42 then 23810 else 23256)))))

private theorem cert43 : BlockCertificate 43 43 1000000 weight43 := by decide +kernel

theorem window_43_43 : CheckedRange 43 43 := checked_range_of_weights weight43 cert43

end Erdos542Packing
