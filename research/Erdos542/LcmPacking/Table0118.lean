module
public import Blocks

public section
open Finset
namespace Erdos542Packing
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def weight118 (a : ℕ) : ℕ :=
  (if a ≤ 60 then
  (if a ≤ 30 then
    (if a ≤ 15 then
      (if a ≤ 7 then
        0 else
        (if a ≤ 11 then (if a ≤ 9 then 0 else (if a ≤ 10 then 0 else 6710)) else 0)) else
      (if a ≤ 23 then
        0 else
        (if a ≤ 27 then (if a ≤ 25 then (if a ≤ 24 then 6945 else 0) else 0) else (if a ≤ 29 then (if a ≤ 28 then 0 else 5748) else 0)))) else
    (if a ≤ 45 then
      (if a ≤ 38 then
        (if a ≤ 34 then (if a ≤ 32 then (if a ≤ 31 then 5377 else 0) else (if a ≤ 33 then 5051 else 0)) else (if a ≤ 36 then 0 else (if a ≤ 37 then 4505 else 4386))) else
        (if a ≤ 42 then (if a ≤ 40 then (if a ≤ 39 then 3541 else 0) else (if a ≤ 41 then 12196 else 5953)) else (if a ≤ 44 then (if a ≤ 43 then 11628 else 11364) else 0))) else
      (if a ≤ 53 then
        (if a ≤ 49 then (if a ≤ 47 then (if a ≤ 46 then 10870 else 10639) else (if a ≤ 48 then 5209 else 0)) else (if a ≤ 51 then (if a ≤ 50 then 10000 else 0) else (if a ≤ 52 then 9616 else 9434))) else
        (if a ≤ 57 then (if a ≤ 55 then (if a ≤ 54 then 0 else 9091) else (if a ≤ 56 then 8929 else 15790)) else (if a ≤ 59 then (if a ≤ 58 then 8621 else 8475) else 16667))))) else
  (if a ≤ 90 then
    (if a ≤ 75 then
      (if a ≤ 68 then
        (if a ≤ 64 then (if a ≤ 62 then (if a ≤ 61 then 16394 else 16130) else (if a ≤ 63 then 15874 else 15625)) else (if a ≤ 66 then (if a ≤ 65 then 15385 else 15152) else (if a ≤ 67 then 14926 else 14706))) else
        (if a ≤ 72 then (if a ≤ 70 then (if a ≤ 69 then 14493 else 19048) else (if a ≤ 71 then 14085 else 13889)) else (if a ≤ 74 then (if a ≤ 73 then 13699 else 13514) else 20000))) else
      (if a ≤ 83 then
        (if a ≤ 79 then (if a ≤ 77 then (if a ≤ 76 then 13158 else 12988) else (if a ≤ 78 then 19231 else 12659)) else (if a ≤ 81 then (if a ≤ 80 then 25000 else 12346) else (if a ≤ 82 then 12196 else 12049))) else
        (if a ≤ 87 then (if a ≤ 85 then (if a ≤ 84 then 17858 else 11765) else (if a ≤ 86 then 11628 else 11495)) else (if a ≤ 89 then (if a ≤ 88 then 11364 else 11236) else 22223)))) else
    (if a ≤ 105 then
      (if a ≤ 98 then
        (if a ≤ 94 then (if a ≤ 92 then (if a ≤ 91 then 10990 else 10870) else (if a ≤ 93 then 10753 else 10639)) else (if a ≤ 96 then (if a ≤ 95 then 10527 else 15625) else (if a ≤ 97 then 10310 else 20409))) else
        (if a ≤ 102 then (if a ≤ 100 then (if a ≤ 99 then 10102 else 10000) else (if a ≤ 101 then 9901 else 32353)) else (if a ≤ 104 then (if a ≤ 103 then 9709 else 9616) else 9524))) else
      (if a ≤ 113 then
        (if a ≤ 109 then (if a ≤ 107 then (if a ≤ 106 then 9434 else 9346) else (if a ≤ 108 then 24692 else 9175)) else (if a ≤ 111 then (if a ≤ 110 then 9091 else 9010) else (if a ≤ 112 then 8929 else 8850))) else
        (if a ≤ 117 then (if a ≤ 115 then (if a ≤ 114 then 8772 else 8696) else (if a ≤ 116 then 8621 else 8548)) else (if a ≤ 119 then (if a ≤ 118 then 8475 else 8404) else 8334))))))

private theorem cert118 : BlockCertificate 118 120 1000000 weight118 := by decide +kernel

theorem window_118_120 : CheckedRange 118 120 := checked_range_of_weights weight118 cert118

end Erdos542Packing
