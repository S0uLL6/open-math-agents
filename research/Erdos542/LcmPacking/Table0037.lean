module
public import Blocks

public section
open Finset
namespace Erdos542Packing
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def weight37 (a : ℕ) : ℕ :=
  (if a ≤ 19 then
  (if a ≤ 9 then
    0 else
    (if a ≤ 14 then
      (if a ≤ 12 then (if a ≤ 11 then (if a ≤ 10 then 0 else 15152) else 0) else (if a ≤ 13 then 38462 else 35715)) else
      (if a ≤ 17 then (if a ≤ 16 then (if a ≤ 15 then 16667 else 31250) else 29412) else (if a ≤ 18 then 0 else 52632)))) else
  (if a ≤ 29 then
    (if a ≤ 24 then
      (if a ≤ 22 then (if a ≤ 21 then (if a ≤ 20 then 50000 else 47620) else 45455) else (if a ≤ 23 then 43479 else 62500)) else
      (if a ≤ 27 then (if a ≤ 26 then (if a ≤ 25 then 40000 else 38462) else 37038) else (if a ≤ 28 then 35715 else 34483))) else
    (if a ≤ 34 then
      (if a ≤ 32 then (if a ≤ 31 then (if a ≤ 30 then 50000 else 32259) else 31250) else (if a ≤ 33 then 30304 else 29412)) else
      (if a ≤ 36 then (if a ≤ 35 then 28572 else 74075) else (if a ≤ 37 then 27028 else 26316)))))

private theorem cert37 : BlockCertificate 37 38 1000000 weight37 := by decide +kernel

theorem window_37_38 : CheckedRange 37 38 := checked_range_of_weights weight37 cert37

end Erdos542Packing
