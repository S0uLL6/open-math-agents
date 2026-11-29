module
public import Blocks

public section
open Finset
namespace Erdos542Packing
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def weight48 (a : ℕ) : ℕ :=
  (if a ≤ 25 then
  (if a ≤ 12 then
    (if a ≤ 6 then
      0 else
      (if a ≤ 9 then 0 else (if a ≤ 11 then (if a ≤ 10 then 0 else 15152) else 0))) else
    (if a ≤ 19 then
      (if a ≤ 16 then (if a ≤ 14 then (if a ≤ 13 then 12821 else 0) else 0) else (if a ≤ 18 then (if a ≤ 17 then 29412 else 0) else 26316)) else
      (if a ≤ 22 then (if a ≤ 21 then (if a ≤ 20 then 0 else 42858) else 22728) else (if a ≤ 24 then (if a ≤ 23 then 21740 else 0) else 40000)))) else
  (if a ≤ 38 then
    (if a ≤ 32 then
      (if a ≤ 29 then (if a ≤ 27 then (if a ≤ 26 then 38462 else 37038) else (if a ≤ 28 then 35715 else 34483)) else (if a ≤ 31 then (if a ≤ 30 then 47917 else 32259) else 31250)) else
      (if a ≤ 35 then (if a ≤ 34 then (if a ≤ 33 then 30304 else 29412) else 28572) else (if a ≤ 37 then (if a ≤ 36 then 55556 else 27028) else 26316))) else
    (if a ≤ 44 then
      (if a ≤ 41 then (if a ≤ 40 then (if a ≤ 39 then 25642 else 52084) else 24391) else (if a ≤ 43 then (if a ≤ 42 then 35715 else 23256) else 22728)) else
      (if a ≤ 47 then (if a ≤ 46 then (if a ≤ 45 then 22223 else 21740) else 21277) else (if a ≤ 49 then (if a ≤ 48 then 41667 else 20409) else 20000)))))

private theorem cert48 : BlockCertificate 48 50 1000000 weight48 := by decide +kernel

theorem window_48_50 : CheckedRange 48 50 := checked_range_of_weights weight48 cert48

end Erdos542Packing
