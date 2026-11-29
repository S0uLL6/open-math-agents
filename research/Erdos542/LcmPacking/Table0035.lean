module
public import Blocks

public section
open Finset
namespace Erdos542Packing
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def weight35 (a : ℕ) : ℕ :=
  (if a ≤ 18 then
  (if a ≤ 9 then
    0 else
    (if a ≤ 14 then
      (if a ≤ 12 then (if a ≤ 11 then (if a ≤ 10 then 0 else 15152) else 20834) else (if a ≤ 13 then 38462 else 35715)) else
      (if a ≤ 16 then (if a ≤ 15 then 0 else 31250) else (if a ≤ 17 then 29412 else 74075)))) else
  (if a ≤ 27 then
    (if a ≤ 23 then
      (if a ≤ 21 then (if a ≤ 20 then (if a ≤ 19 then 52632 else 50000) else 47620) else (if a ≤ 22 then 45455 else 43479)) else
      (if a ≤ 25 then (if a ≤ 24 then 62500 else 40000) else (if a ≤ 26 then 38462 else 37038))) else
    (if a ≤ 32 then
      (if a ≤ 30 then (if a ≤ 29 then (if a ≤ 28 then 35715 else 34483) else 66667) else (if a ≤ 31 then 32259 else 31250)) else
      (if a ≤ 34 then (if a ≤ 33 then 30304 else 29412) else (if a ≤ 35 then 28572 else 27778)))))

private theorem cert35 : BlockCertificate 35 36 1000000 weight35 := by decide +kernel

theorem window_35_36 : CheckedRange 35 36 := checked_range_of_weights weight35 cert35

end Erdos542Packing
