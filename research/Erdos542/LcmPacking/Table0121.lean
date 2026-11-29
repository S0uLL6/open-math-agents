module
public import Blocks

public section
open Finset
namespace Erdos542Packing
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def weight121 (a : ℕ) : ℕ :=
  (if a ≤ 62 then
  (if a ≤ 31 then
    (if a ≤ 15 then
      (if a ≤ 7 then
        0 else
        (if a ≤ 11 then 0 else (if a ≤ 13 then (if a ≤ 12 then 0 else 3541) else 0))) else
      (if a ≤ 23 then
        (if a ≤ 19 then (if a ≤ 17 then 0 else (if a ≤ 18 then 0 else 7018)) else 0) else
        (if a ≤ 27 then (if a ≤ 25 then 0 else (if a ≤ 26 then 2137 else 5247)) else (if a ≤ 29 then (if a ≤ 28 then 0 else 5748) else (if a ≤ 30 then 0 else 5377))))) else
    (if a ≤ 47 then
      (if a ≤ 39 then
        (if a ≤ 35 then (if a ≤ 33 then (if a ≤ 32 then 0 else 5051) else 0) else (if a ≤ 37 then (if a ≤ 36 then 0 else 4505) else (if a ≤ 38 then 4386 else 0))) else
        (if a ≤ 43 then (if a ≤ 41 then (if a ≤ 40 then 0 else 12196) else (if a ≤ 42 then 5953 else 11628)) else (if a ≤ 45 then (if a ≤ 44 then 11364 else 0) else (if a ≤ 46 then 10870 else 10639)))) else
      (if a ≤ 55 then
        (if a ≤ 51 then (if a ≤ 49 then (if a ≤ 48 then 5209 else 0) else 0) else (if a ≤ 53 then (if a ≤ 52 then 9616 else 9434) else (if a ≤ 54 then 5358 else 9091))) else
        (if a ≤ 59 then (if a ≤ 57 then (if a ≤ 56 then 0 else 8772) else (if a ≤ 58 then 8621 else 8475)) else (if a ≤ 61 then (if a ≤ 60 then 4167 else 16394) else 16130))))) else
  (if a ≤ 94 then
    (if a ≤ 78 then
      (if a ≤ 70 then
        (if a ≤ 66 then (if a ≤ 64 then (if a ≤ 63 then 15874 else 15625) else (if a ≤ 65 then 15385 else 15152)) else (if a ≤ 68 then (if a ≤ 67 then 14926 else 14706) else (if a ≤ 69 then 14493 else 19048))) else
        (if a ≤ 74 then (if a ≤ 72 then (if a ≤ 71 then 14085 else 13889) else (if a ≤ 73 then 13699 else 13514)) else (if a ≤ 76 then (if a ≤ 75 then 19167 else 13158) else (if a ≤ 77 then 12988 else 17095)))) else
      (if a ≤ 86 then
        (if a ≤ 82 then (if a ≤ 80 then (if a ≤ 79 then 12659 else 12500) else (if a ≤ 81 then 12346 else 12196)) else (if a ≤ 84 then (if a ≤ 83 then 12049 else 17858) else (if a ≤ 85 then 11765 else 11628))) else
        (if a ≤ 90 then (if a ≤ 88 then (if a ≤ 87 then 11495 else 11364) else (if a ≤ 89 then 11236 else 22223)) else (if a ≤ 92 then (if a ≤ 91 then 10990 else 10870) else (if a ≤ 93 then 10753 else 10639))))) else
    (if a ≤ 110 then
      (if a ≤ 102 then
        (if a ≤ 98 then (if a ≤ 96 then (if a ≤ 95 then 10527 else 15625) else (if a ≤ 97 then 10310 else 20409)) else (if a ≤ 100 then (if a ≤ 99 then 10102 else 20834) else (if a ≤ 101 then 9901 else 23950))) else
        (if a ≤ 106 then (if a ≤ 104 then (if a ≤ 103 then 9709 else 9616) else (if a ≤ 105 then 9524 else 9434)) else (if a ≤ 108 then (if a ≤ 107 then 9346 else 14088) else (if a ≤ 109 then 9175 else 9091)))) else
      (if a ≤ 118 then
        (if a ≤ 114 then (if a ≤ 112 then (if a ≤ 111 then 9010 else 17858) else (if a ≤ 113 then 8850 else 8772)) else (if a ≤ 116 then (if a ≤ 115 then 8696 else 8621) else (if a ≤ 117 then 8548 else 8475))) else
        (if a ≤ 122 then (if a ≤ 120 then (if a ≤ 119 then 8404 else 12500) else (if a ≤ 121 then 8265 else 8197)) else (if a ≤ 124 then (if a ≤ 123 then 8131 else 8065) else 8000))))))

private theorem cert121 : BlockCertificate 121 125 1000000 weight121 := by decide +kernel

theorem window_121_125 : CheckedRange 121 125 := checked_range_of_weights weight121 cert121

end Erdos542Packing
