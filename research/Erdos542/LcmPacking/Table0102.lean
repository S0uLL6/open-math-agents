module
public import Blocks

public section
open Finset
namespace Erdos542Packing
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def weight102 (a : ℕ) : ℕ :=
  (if a ≤ 52 then
  (if a ≤ 26 then
    (if a ≤ 13 then
      (if a ≤ 6 then
        0 else
        (if a ≤ 10 then 0 else (if a ≤ 12 then 0 else 5678))) else
      (if a ≤ 20 then
        (if a ≤ 17 then (if a ≤ 15 then 0 else (if a ≤ 16 then 0 else 12746)) else 0) else
        (if a ≤ 23 then (if a ≤ 22 then 0 else 7247) else 0))) else
    (if a ≤ 39 then
      (if a ≤ 33 then
        (if a ≤ 30 then (if a ≤ 28 then 0 else (if a ≤ 29 then 5748 else 0)) else (if a ≤ 32 then (if a ≤ 31 then 5377 else 0) else 0)) else
        (if a ≤ 36 then (if a ≤ 35 then (if a ≤ 34 then 0 else 14286) else 7987) else (if a ≤ 38 then (if a ≤ 37 then 13514 else 13158) else 0))) else
      (if a ≤ 46 then
        (if a ≤ 43 then (if a ≤ 41 then (if a ≤ 40 then 0 else 12196) else (if a ≤ 42 then 13889 else 11628)) else (if a ≤ 45 then (if a ≤ 44 then 11364 else 13334) else 10870)) else
        (if a ≤ 49 then (if a ≤ 48 then (if a ≤ 47 then 10639 else 0) else 0) else (if a ≤ 51 then 0 else 19231))))) else
  (if a ≤ 79 then
    (if a ≤ 66 then
      (if a ≤ 59 then
        (if a ≤ 56 then (if a ≤ 54 then (if a ≤ 53 then 18868 else 24692) else (if a ≤ 55 then 18182 else 17858)) else (if a ≤ 58 then (if a ≤ 57 then 17544 else 17242) else 16950)) else
        (if a ≤ 63 then (if a ≤ 61 then (if a ≤ 60 then 22223 else 16394) else (if a ≤ 62 then 16130 else 15874)) else (if a ≤ 65 then (if a ≤ 64 then 15625 else 15385) else 26912))) else
      (if a ≤ 73 then
        (if a ≤ 70 then (if a ≤ 68 then (if a ≤ 67 then 14926 else 14706) else (if a ≤ 69 then 14493 else 14286)) else (if a ≤ 72 then (if a ≤ 71 then 14085 else 19792) else 13699)) else
        (if a ≤ 76 then (if a ≤ 75 then (if a ≤ 74 then 13514 else 20000) else 13158) else (if a ≤ 78 then (if a ≤ 77 then 12988 else 25642) else 12659)))) else
    (if a ≤ 92 then
      (if a ≤ 86 then
        (if a ≤ 83 then (if a ≤ 81 then (if a ≤ 80 then 25000 else 12346) else (if a ≤ 82 then 12196 else 12049)) else (if a ≤ 85 then (if a ≤ 84 then 17858 else 11765) else 11628)) else
        (if a ≤ 89 then (if a ≤ 88 then (if a ≤ 87 then 11495 else 11364) else 11236) else (if a ≤ 91 then (if a ≤ 90 then 11112 else 10990) else 10870))) else
      (if a ≤ 99 then
        (if a ≤ 96 then (if a ≤ 94 then (if a ≤ 93 then 10753 else 10639) else (if a ≤ 95 then 10527 else 21875)) else (if a ≤ 98 then (if a ≤ 97 then 10310 else 20409) else 10102)) else
        (if a ≤ 102 then (if a ≤ 101 then (if a ≤ 100 then 20000 else 9901) else 19608) else (if a ≤ 104 then (if a ≤ 103 then 9709 else 9616) else 9524))))))

private theorem cert102 : BlockCertificate 102 105 1000000 weight102 := by decide +kernel

theorem window_102_105 : CheckedRange 102 105 := checked_range_of_weights weight102 cert102

end Erdos542Packing
