module
public import Blocks

public section
open Finset
namespace Erdos542Packing
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def weight106 (a : ℕ) : ℕ :=
  (if a ≤ 55 then
  (if a ≤ 27 then
    (if a ≤ 13 then
      0 else
      (if a ≤ 20 then
        0 else
        (if a ≤ 24 then (if a ≤ 22 then (if a ≤ 21 then 0 else 6710) else (if a ≤ 23 then 7247 else 0)) else 0))) else
    (if a ≤ 41 then
      (if a ≤ 34 then
        (if a ≤ 31 then (if a ≤ 29 then (if a ≤ 28 then 0 else 5748) else (if a ≤ 30 then 0 else 5377)) else (if a ≤ 33 then 0 else 12746)) else
        (if a ≤ 38 then (if a ≤ 36 then (if a ≤ 35 then 4762 else 7987) else (if a ≤ 37 then 13514 else 13158)) else (if a ≤ 40 then 0 else 12196))) else
      (if a ≤ 48 then
        (if a ≤ 45 then (if a ≤ 43 then (if a ≤ 42 then 0 else 11628) else (if a ≤ 44 then 11364 else 5556)) else (if a ≤ 47 then (if a ≤ 46 then 10870 else 10639) else 6250)) else
        (if a ≤ 52 then (if a ≤ 50 then (if a ≤ 49 then 4932 else 0) else (if a ≤ 51 then 9804 else 9616)) else (if a ≤ 54 then (if a ≤ 53 then 9434 else 24692) else 18182))))) else
  (if a ≤ 83 then
    (if a ≤ 69 then
      (if a ≤ 62 then
        (if a ≤ 59 then (if a ≤ 57 then (if a ≤ 56 then 17858 else 17544) else (if a ≤ 58 then 17242 else 16950)) else (if a ≤ 61 then (if a ≤ 60 then 16667 else 16394) else 16130)) else
        (if a ≤ 66 then (if a ≤ 64 then (if a ≤ 63 then 15874 else 15625) else (if a ≤ 65 then 15385 else 20203)) else (if a ≤ 68 then (if a ≤ 67 then 14926 else 14706) else 14493))) else
      (if a ≤ 76 then
        (if a ≤ 73 then (if a ≤ 71 then (if a ≤ 70 then 14286 else 14085) else (if a ≤ 72 then 19792 else 13699)) else (if a ≤ 75 then (if a ≤ 74 then 13514 else 20000) else 13158)) else
        (if a ≤ 80 then (if a ≤ 78 then (if a ≤ 77 then 12988 else 31319) else (if a ≤ 79 then 12659 else 25000)) else (if a ≤ 82 then (if a ≤ 81 then 12346 else 12196) else 12049)))) else
    (if a ≤ 97 then
      (if a ≤ 90 then
        (if a ≤ 87 then (if a ≤ 85 then (if a ≤ 84 then 23810 else 11765) else (if a ≤ 86 then 11628 else 11495)) else (if a ≤ 89 then (if a ≤ 88 then 11364 else 11236) else 16667)) else
        (if a ≤ 94 then (if a ≤ 92 then (if a ≤ 91 then 10990 else 10870) else (if a ≤ 93 then 10753 else 10639)) else (if a ≤ 96 then (if a ≤ 95 then 10527 else 15625) else 10310))) else
      (if a ≤ 104 then
        (if a ≤ 101 then (if a ≤ 99 then (if a ≤ 98 then 15477 else 10102) else (if a ≤ 100 then 20000 else 9901)) else (if a ≤ 103 then (if a ≤ 102 then 9804 else 9709) else 9616)) else
        (if a ≤ 107 then (if a ≤ 106 then (if a ≤ 105 then 9524 else 9434) else 9346) else (if a ≤ 109 then (if a ≤ 108 then 9260 else 9175) else 9091))))))

private theorem cert106 : BlockCertificate 106 110 1000000 weight106 := by decide +kernel

theorem window_106_110 : CheckedRange 106 110 := checked_range_of_weights weight106 cert106

end Erdos542Packing
