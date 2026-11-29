module
public import Blocks

public section
open Finset
namespace Erdos542Packing
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def weight111 (a : ℕ) : ℕ :=
  (if a ≤ 57 then
  (if a ≤ 28 then
    (if a ≤ 14 then
      (if a ≤ 7 then
        0 else
        (if a ≤ 11 then (if a ≤ 9 then 0 else (if a ≤ 10 then 0 else 6710)) else 0)) else
      (if a ≤ 21 then
        0 else
        (if a ≤ 25 then (if a ≤ 23 then (if a ≤ 22 then 0 else 7247) else 0) else (if a ≤ 27 then (if a ≤ 26 then 5678 else 0) else 0)))) else
    (if a ≤ 43 then
      (if a ≤ 36 then
        (if a ≤ 32 then (if a ≤ 30 then (if a ≤ 29 then 5748 else 0) else (if a ≤ 31 then 5377 else 0)) else (if a ≤ 34 then (if a ≤ 33 then 5051 else 0) else 0)) else
        (if a ≤ 40 then (if a ≤ 38 then (if a ≤ 37 then 4505 else 13158) else (if a ≤ 39 then 12088 else 0)) else (if a ≤ 42 then (if a ≤ 41 then 12196 else 0) else 11628))) else
      (if a ≤ 50 then
        (if a ≤ 47 then (if a ≤ 45 then (if a ≤ 44 then 11364 else 5556) else (if a ≤ 46 then 10870 else 10639)) else 0) else
        (if a ≤ 54 then (if a ≤ 52 then (if a ≤ 51 then 17648 else 9616) else (if a ≤ 53 then 9434 else 0)) else (if a ≤ 56 then (if a ≤ 55 then 9091 else 17858) else 17544))))) else
  (if a ≤ 86 then
    (if a ≤ 72 then
      (if a ≤ 65 then
        (if a ≤ 61 then (if a ≤ 59 then (if a ≤ 58 then 17242 else 16950) else (if a ≤ 60 then 16667 else 16394)) else (if a ≤ 63 then (if a ≤ 62 then 16130 else 15874) else (if a ≤ 64 then 15625 else 15385))) else
        (if a ≤ 69 then (if a ≤ 67 then (if a ≤ 66 then 15152 else 14926) else (if a ≤ 68 then 14706 else 14493)) else (if a ≤ 71 then (if a ≤ 70 then 19048 else 14085) else 14198))) else
      (if a ≤ 79 then
        (if a ≤ 76 then (if a ≤ 74 then (if a ≤ 73 then 13699 else 13514) else (if a ≤ 75 then 20000 else 13158)) else (if a ≤ 78 then (if a ≤ 77 then 12988 else 13554) else 12659)) else
        (if a ≤ 83 then (if a ≤ 81 then (if a ≤ 80 then 25000 else 12346) else (if a ≤ 82 then 12196 else 12049)) else (if a ≤ 85 then (if a ≤ 84 then 23810 else 11765) else 11628)))) else
    (if a ≤ 100 then
      (if a ≤ 93 then
        (if a ≤ 90 then (if a ≤ 88 then (if a ≤ 87 then 11495 else 11364) else (if a ≤ 89 then 11236 else 16667)) else (if a ≤ 92 then (if a ≤ 91 then 10990 else 10870) else 10753)) else
        (if a ≤ 97 then (if a ≤ 95 then (if a ≤ 94 then 10639 else 10527) else (if a ≤ 96 then 27470 else 10310)) else (if a ≤ 99 then (if a ≤ 98 then 20409 else 10102) else 20000))) else
      (if a ≤ 107 then
        (if a ≤ 104 then (if a ≤ 102 then (if a ≤ 101 then 9901 else 14706) else (if a ≤ 103 then 9709 else 9616)) else (if a ≤ 106 then (if a ≤ 105 then 9524 else 9434) else 9346)) else
        (if a ≤ 111 then (if a ≤ 109 then (if a ≤ 108 then 24692 else 9175) else (if a ≤ 110 then 9091 else 9010)) else (if a ≤ 113 then (if a ≤ 112 then 8929 else 8850) else 8772))))))

private theorem cert111 : BlockCertificate 111 114 1000000 weight111 := by decide +kernel

theorem window_111_114 : CheckedRange 111 114 := checked_range_of_weights weight111 cert111

end Erdos542Packing
