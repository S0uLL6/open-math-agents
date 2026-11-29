module
public import Blocks

public section
open Finset
namespace Erdos542Packing
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def weight33 (a : ℕ) : ℕ :=
  (if a ≤ 17 then
  (if a ≤ 8 then
    (if a ≤ 4 then
      0 else
      (if a ≤ 6 then 0 else (if a ≤ 7 then 23810 else 0))) else
    (if a ≤ 13 then
      (if a ≤ 11 then (if a ≤ 10 then 0 else 15152) else (if a ≤ 12 then 20834 else 38462)) else
      (if a ≤ 15 then (if a ≤ 14 then 35715 else 0) else (if a ≤ 16 then 31250 else 58824)))) else
  (if a ≤ 26 then
    (if a ≤ 22 then
      (if a ≤ 20 then (if a ≤ 19 then (if a ≤ 18 then 74075 else 52632) else 50000) else (if a ≤ 21 then 47620 else 45455)) else
      (if a ≤ 24 then (if a ≤ 23 then 43479 else 62500) else (if a ≤ 25 then 40000 else 38462))) else
    (if a ≤ 30 then (if a ≤ 28 then (if a ≤ 27 then 37038 else 35715) else (if a ≤ 29 then 34483 else 66667)) else (if a ≤ 32 then (if a ≤ 31 then 32259 else 31250) else (if a ≤ 33 then 30304 else 29412)))))

private theorem cert33 : BlockCertificate 33 34 1000000 weight33 := by decide +kernel

theorem window_33_34 : CheckedRange 33 34 := checked_range_of_weights weight33 cert33

end Erdos542Packing
