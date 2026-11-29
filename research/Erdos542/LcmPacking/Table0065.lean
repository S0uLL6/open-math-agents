module
public import Blocks

public section
open Finset
namespace Erdos542Packing
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def weight65 (a : ℕ) : ℕ :=
  (if a ≤ 34 then
  (if a ≤ 17 then
    (if a ≤ 8 then
      0 else
      (if a ≤ 13 then
        0 else
        (if a ≤ 15 then 0 else (if a ≤ 16 then 0 else 9804)))) else
    (if a ≤ 26 then
      (if a ≤ 22 then
        (if a ≤ 20 then (if a ≤ 19 then (if a ≤ 18 then 0 else 8772) else 0) else (if a ≤ 21 then 0 else 22728)) else
        (if a ≤ 24 then (if a ≤ 23 then 21740 else 10417) else (if a ≤ 25 then 0 else 19231))) else
      (if a ≤ 30 then (if a ≤ 28 then (if a ≤ 27 then 0 else 17858) else (if a ≤ 29 then 17242 else 0)) else (if a ≤ 32 then (if a ≤ 31 then 16130 else 15625) else (if a ≤ 33 then 30304 else 29412))))) else
  (if a ≤ 51 then
    (if a ≤ 43 then
      (if a ≤ 39 then
        (if a ≤ 37 then (if a ≤ 36 then (if a ≤ 35 then 28572 else 27778) else 27028) else (if a ≤ 38 then 26316 else 25642)) else
        (if a ≤ 41 then (if a ≤ 40 then 25000 else 24391) else (if a ≤ 42 then 35715 else 23256))) else
      (if a ≤ 47 then (if a ≤ 45 then (if a ≤ 44 then 22728 else 30424) else (if a ≤ 46 then 21740 else 21277)) else (if a ≤ 49 then (if a ≤ 48 then 31250 else 20409) else (if a ≤ 50 then 40000 else 19608)))) else
    (if a ≤ 60 then
      (if a ≤ 56 then
        (if a ≤ 54 then (if a ≤ 53 then (if a ≤ 52 then 19231 else 18868) else 37038) else (if a ≤ 55 then 18182 else 17858)) else
        (if a ≤ 58 then (if a ≤ 57 then 17544 else 17242) else (if a ≤ 59 then 16950 else 36244))) else
      (if a ≤ 64 then (if a ≤ 62 then (if a ≤ 61 then 16394 else 16130) else (if a ≤ 63 then 15874 else 15625)) else (if a ≤ 66 then (if a ≤ 65 then 15385 else 15152) else (if a ≤ 67 then 14926 else 14706))))))

private theorem cert65 : BlockCertificate 65 68 1000000 weight65 := by decide +kernel

theorem window_65_68 : CheckedRange 65 68 := checked_range_of_weights weight65 cert65

end Erdos542Packing
