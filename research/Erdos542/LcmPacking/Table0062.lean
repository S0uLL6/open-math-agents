module
public import Blocks

public section
open Finset
namespace Erdos542Packing
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def weight62 (a : ℕ) : ℕ :=
  (if a ≤ 32 then
  (if a ≤ 16 then
    (if a ≤ 8 then
      0 else
      (if a ≤ 12 then 0 else (if a ≤ 14 then (if a ≤ 13 then 12821 else 0) else 0))) else
    (if a ≤ 24 then
      (if a ≤ 20 then (if a ≤ 18 then (if a ≤ 17 then 9804 else 0) else (if a ≤ 19 then 8772 else 0)) else (if a ≤ 22 then (if a ≤ 21 then 0 else 22728) else (if a ≤ 23 then 21740 else 10417))) else
      (if a ≤ 28 then (if a ≤ 26 then (if a ≤ 25 then 0 else 19231) else (if a ≤ 27 then 9260 else 10298)) else (if a ≤ 30 then (if a ≤ 29 then 17242 else 0) else (if a ≤ 31 then 16130 else 31250))))) else
  (if a ≤ 48 then
    (if a ≤ 40 then
      (if a ≤ 36 then (if a ≤ 34 then (if a ≤ 33 then 30304 else 29412) else (if a ≤ 35 then 28572 else 27778)) else (if a ≤ 38 then (if a ≤ 37 then 27028 else 26316) else (if a ≤ 39 then 25642 else 26667))) else
      (if a ≤ 44 then (if a ≤ 42 then (if a ≤ 41 then 24391 else 47620) else (if a ≤ 43 then 23256 else 22728)) else (if a ≤ 46 then (if a ≤ 45 then 46297 else 21740) else (if a ≤ 47 then 21277 else 31250)))) else
    (if a ≤ 56 then
      (if a ≤ 52 then (if a ≤ 50 then (if a ≤ 49 then 20409 else 40000) else (if a ≤ 51 then 19608 else 19231)) else (if a ≤ 54 then (if a ≤ 53 then 18868 else 27778) else (if a ≤ 55 then 18182 else 25417))) else
      (if a ≤ 60 then (if a ≤ 58 then (if a ≤ 57 then 17544 else 17242) else (if a ≤ 59 then 16950 else 33334)) else (if a ≤ 62 then (if a ≤ 61 then 16394 else 16130) else (if a ≤ 63 then 15874 else 15625))))))

private theorem cert62 : BlockCertificate 62 64 1000000 weight62 := by decide +kernel

theorem window_62_64 : CheckedRange 62 64 := checked_range_of_weights weight62 cert62

end Erdos542Packing
