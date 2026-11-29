module
public import Blocks

public section
open Finset
namespace Erdos542Packing
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def weight72 (a : ℕ) : ℕ :=
  (if a ≤ 37 then
  (if a ≤ 18 then
    (if a ≤ 9 then
      0 else
      (if a ≤ 14 then
        (if a ≤ 12 then (if a ≤ 11 then (if a ≤ 10 then 0 else 19697) else 0) else 0) else
        (if a ≤ 16 then (if a ≤ 15 then 2911 else 3473) else (if a ≤ 17 then 9804 else 0)))) else
    (if a ≤ 28 then
      (if a ≤ 23 then
        (if a ≤ 21 then (if a ≤ 20 then (if a ≤ 19 then 8772 else 0) else 7937) else (if a ≤ 22 then 0 else 7247)) else
        (if a ≤ 26 then (if a ≤ 25 then 0 else 19231) else (if a ≤ 27 then 9260 else 17858))) else
      (if a ≤ 33 then
        (if a ≤ 31 then (if a ≤ 30 then (if a ≤ 29 then 17242 else 0) else 16130) else (if a ≤ 32 then 15625 else 7576)) else
        (if a ≤ 35 then (if a ≤ 34 then 14706 else 14286) else (if a ≤ 36 then 13889 else 27028))))) else
  (if a ≤ 56 then
    (if a ≤ 47 then
      (if a ≤ 42 then
        (if a ≤ 40 then (if a ≤ 39 then (if a ≤ 38 then 26316 else 25642) else 25000) else (if a ≤ 41 then 24391 else 23810)) else
        (if a ≤ 45 then (if a ≤ 44 then (if a ≤ 43 then 23256 else 22728) else 30424) else (if a ≤ 46 then 21740 else 21277))) else
      (if a ≤ 52 then
        (if a ≤ 50 then (if a ≤ 49 then (if a ≤ 48 then 27778 else 20409) else 40000) else (if a ≤ 51 then 19608 else 19231)) else
        (if a ≤ 54 then (if a ≤ 53 then 18868 else 27778) else (if a ≤ 55 then 18182 else 17858)))) else
    (if a ≤ 65 then
      (if a ≤ 61 then
        (if a ≤ 59 then (if a ≤ 58 then (if a ≤ 57 then 17544 else 17242) else 16950) else (if a ≤ 60 then 33334 else 16394)) else
        (if a ≤ 63 then (if a ≤ 62 then 16130 else 15874) else (if a ≤ 64 then 15625 else 15385))) else
      (if a ≤ 70 then
        (if a ≤ 68 then (if a ≤ 67 then (if a ≤ 66 then 22728 else 14926) else 14706) else (if a ≤ 69 then 14493 else 14286)) else
        (if a ≤ 72 then (if a ≤ 71 then 14085 else 13889) else (if a ≤ 73 then 13699 else 13514))))))

private theorem cert72 : BlockCertificate 72 74 1000000 weight72 := by decide +kernel

theorem window_72_74 : CheckedRange 72 74 := checked_range_of_weights weight72 cert72

end Erdos542Packing
