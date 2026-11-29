module
public import Blocks

public section
open Finset
namespace Erdos542Packing
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def weight78 (a : ℕ) : ℕ :=
  (if a ≤ 40 then
  (if a ≤ 20 then
    (if a ≤ 10 then
      0 else
      (if a ≤ 15 then
        0 else
        (if a ≤ 18 then (if a ≤ 17 then (if a ≤ 16 then 9293 else 9804) else 0) else (if a ≤ 19 then 8772 else 0)))) else
    (if a ≤ 30 then
      (if a ≤ 25 then
        (if a ≤ 23 then (if a ≤ 22 then (if a ≤ 21 then 0 else 6710) else 7247) else 0) else
        (if a ≤ 28 then (if a ≤ 27 then (if a ≤ 26 then 16667 else 9524) else 17858) else (if a ≤ 29 then 17242 else 0))) else
      (if a ≤ 35 then
        (if a ≤ 33 then (if a ≤ 32 then (if a ≤ 31 then 16130 else 15625) else 14286) else (if a ≤ 34 then 14706 else 13572)) else
        (if a ≤ 38 then (if a ≤ 37 then (if a ≤ 36 then 8334 else 13514) else 13158) else (if a ≤ 39 then 0 else 25000))))) else
  (if a ≤ 61 then
    (if a ≤ 51 then
      (if a ≤ 46 then
        (if a ≤ 43 then (if a ≤ 42 then (if a ≤ 41 then 24391 else 23810) else 23256) else (if a ≤ 45 then (if a ≤ 44 then 22728 else 22223) else 21740)) else
        (if a ≤ 49 then (if a ≤ 48 then (if a ≤ 47 then 21277 else 21958) else 20409) else (if a ≤ 50 then 26667 else 19608))) else
      (if a ≤ 56 then
        (if a ≤ 54 then (if a ≤ 53 then (if a ≤ 52 then 19231 else 18868) else 27514) else (if a ≤ 55 then 18182 else 17858)) else
        (if a ≤ 59 then (if a ≤ 58 then (if a ≤ 57 then 17544 else 17242) else 16950) else (if a ≤ 60 then 33334 else 16394)))) else
    (if a ≤ 71 then
      (if a ≤ 66 then
        (if a ≤ 64 then (if a ≤ 63 then (if a ≤ 62 then 16130 else 23810) else 15625) else (if a ≤ 65 then 15385 else 16018)) else
        (if a ≤ 69 then (if a ≤ 68 then (if a ≤ 67 then 14926 else 14706) else 14493) else (if a ≤ 70 then 15000 else 14085))) else
      (if a ≤ 76 then
        (if a ≤ 74 then (if a ≤ 73 then (if a ≤ 72 then 19709 else 13699) else 13514) else (if a ≤ 75 then 13334 else 13158)) else
        (if a ≤ 79 then (if a ≤ 78 then (if a ≤ 77 then 12988 else 25642) else 12659) else (if a ≤ 80 then 12500 else 12346))))))

private theorem cert78 : BlockCertificate 78 81 1000000 weight78 := by decide +kernel

theorem window_78_81 : CheckedRange 78 81 := checked_range_of_weights weight78 cert78

end Erdos542Packing
