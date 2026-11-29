module
public import Blocks

public section
open Finset
namespace Erdos542Packing
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def weight115 (a : ℕ) : ℕ :=
  (if a ≤ 58 then
  (if a ≤ 29 then
    (if a ≤ 14 then
      (if a ≤ 7 then
        0 else
        (if a ≤ 11 then (if a ≤ 9 then 0 else (if a ≤ 10 then 0 else 6710)) else 0)) else
      (if a ≤ 22 then
        0 else
        (if a ≤ 26 then (if a ≤ 24 then (if a ≤ 23 then 0 else 6945) else 0) else (if a ≤ 28 then 0 else 5748)))) else
    (if a ≤ 44 then
      (if a ≤ 37 then
        (if a ≤ 33 then (if a ≤ 31 then (if a ≤ 30 then 0 else 5377) else (if a ≤ 32 then 0 else 5051)) else (if a ≤ 35 then 0 else (if a ≤ 36 then 0 else 4505))) else
        (if a ≤ 41 then (if a ≤ 39 then (if a ≤ 38 then 4386 else 12088) else (if a ≤ 40 then 0 else 12196)) else (if a ≤ 43 then (if a ≤ 42 then 5953 else 11628) else 11364))) else
      (if a ≤ 51 then
        (if a ≤ 48 then (if a ≤ 46 then (if a ≤ 45 then 0 else 10870) else (if a ≤ 47 then 10639 else 5209)) else (if a ≤ 50 then (if a ≤ 49 then 0 else 10000) else 0)) else
        (if a ≤ 55 then (if a ≤ 53 then (if a ≤ 52 then 9616 else 9434) else (if a ≤ 54 then 0 else 9091)) else (if a ≤ 57 then (if a ≤ 56 then 8929 else 15790) else 17242))))) else
  (if a ≤ 88 then
    (if a ≤ 73 then
      (if a ≤ 66 then
        (if a ≤ 62 then (if a ≤ 60 then (if a ≤ 59 then 16950 else 16667) else (if a ≤ 61 then 16394 else 16130)) else (if a ≤ 64 then (if a ≤ 63 then 15874 else 15625) else (if a ≤ 65 then 15385 else 15152))) else
        (if a ≤ 70 then (if a ≤ 68 then (if a ≤ 67 then 14926 else 14706) else (if a ≤ 69 then 14493 else 19048)) else (if a ≤ 72 then (if a ≤ 71 then 14085 else 13889) else 13699))) else
      (if a ≤ 81 then
        (if a ≤ 77 then (if a ≤ 75 then (if a ≤ 74 then 13514 else 20000) else (if a ≤ 76 then 13158 else 12988)) else (if a ≤ 79 then (if a ≤ 78 then 19231 else 12659) else (if a ≤ 80 then 25000 else 12346))) else
        (if a ≤ 85 then (if a ≤ 83 then (if a ≤ 82 then 12196 else 12049) else (if a ≤ 84 then 17858 else 11765)) else (if a ≤ 87 then (if a ≤ 86 then 11628 else 11495) else 11364)))) else
    (if a ≤ 103 then
      (if a ≤ 96 then
        (if a ≤ 92 then (if a ≤ 90 then (if a ≤ 89 then 11236 else 22223) else (if a ≤ 91 then 10990 else 10870)) else (if a ≤ 94 then (if a ≤ 93 then 10753 else 10639) else (if a ≤ 95 then 10527 else 15625))) else
        (if a ≤ 100 then (if a ≤ 98 then (if a ≤ 97 then 10310 else 20409) else (if a ≤ 99 then 10102 else 10000)) else (if a ≤ 102 then (if a ≤ 101 then 9901 else 32353) else 9709))) else
      (if a ≤ 110 then
        (if a ≤ 107 then (if a ≤ 105 then (if a ≤ 104 then 9616 else 9524) else (if a ≤ 106 then 9434 else 9346)) else (if a ≤ 109 then (if a ≤ 108 then 24692 else 9175) else 9091)) else
        (if a ≤ 114 then (if a ≤ 112 then (if a ≤ 111 then 9010 else 8929) else (if a ≤ 113 then 8850 else 8772)) else (if a ≤ 116 then (if a ≤ 115 then 8696 else 8621) else 8548))))))

private theorem cert115 : BlockCertificate 115 117 1000000 weight115 := by decide +kernel

theorem window_115_117 : CheckedRange 115 117 := checked_range_of_weights weight115 cert115

end Erdos542Packing
