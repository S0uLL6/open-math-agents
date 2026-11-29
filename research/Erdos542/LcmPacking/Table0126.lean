module
public import Blocks

public section
open Finset
namespace Erdos542Packing
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def weight126 (a : ℕ) : ℕ :=
  (if a ≤ 65 then
  (if a ≤ 32 then
    (if a ≤ 16 then
      0 else
      (if a ≤ 24 then
        (if a ≤ 20 then (if a ≤ 18 then (if a ≤ 17 then 4342 else 0) else 0) else 0) else
        (if a ≤ 28 then (if a ≤ 26 then (if a ≤ 25 then 0 else 5678) else 0) else (if a ≤ 30 then (if a ≤ 29 then 5748 else 0) else (if a ≤ 31 then 5377 else 0))))) else
    (if a ≤ 49 then
      (if a ≤ 41 then
        (if a ≤ 37 then
          (if a ≤ 35 then (if a ≤ 34 then (if a ≤ 33 then 5051 else 0) else 0) else (if a ≤ 36 then 0 else 4505)) else
          (if a ≤ 39 then (if a ≤ 38 then 0 else 3541) else (if a ≤ 40 then 0 else 4066))) else
        (if a ≤ 45 then (if a ≤ 43 then (if a ≤ 42 then 0 else 11628) else (if a ≤ 44 then 11364 else 6389)) else (if a ≤ 47 then (if a ≤ 46 then 10870 else 10639) else 0))) else
      (if a ≤ 57 then
        (if a ≤ 53 then (if a ≤ 51 then (if a ≤ 50 then 0 else 4902) else (if a ≤ 52 then 9616 else 9434)) else (if a ≤ 55 then (if a ≤ 54 then 0 else 9091) else 0)) else
        (if a ≤ 61 then (if a ≤ 59 then (if a ≤ 58 then 8621 else 8475) else (if a ≤ 60 then 0 else 8197)) else (if a ≤ 63 then (if a ≤ 62 then 8065 else 7937) else (if a ≤ 64 then 15625 else 15385)))))) else
  (if a ≤ 98 then
    (if a ≤ 82 then
      (if a ≤ 74 then
        (if a ≤ 70 then
          (if a ≤ 68 then (if a ≤ 67 then (if a ≤ 66 then 15152 else 14926) else 14706) else (if a ≤ 69 then 14493 else 14286)) else
          (if a ≤ 72 then (if a ≤ 71 then 14085 else 13889) else (if a ≤ 73 then 13699 else 13514))) else
        (if a ≤ 78 then (if a ≤ 76 then (if a ≤ 75 then 13334 else 13158) else (if a ≤ 77 then 12988 else 13554)) else (if a ≤ 80 then (if a ≤ 79 then 12659 else 12500) else (if a ≤ 81 then 12346 else 12196)))) else
      (if a ≤ 90 then
        (if a ≤ 86 then (if a ≤ 84 then (if a ≤ 83 then 12049 else 17461) else (if a ≤ 85 then 11765 else 11628)) else (if a ≤ 88 then (if a ≤ 87 then 11495 else 11364) else (if a ≤ 89 then 11236 else 15834))) else
        (if a ≤ 94 then (if a ≤ 92 then (if a ≤ 91 then 10990 else 10870) else (if a ≤ 93 then 10753 else 10639)) else (if a ≤ 96 then (if a ≤ 95 then 10527 else 20834) else (if a ≤ 97 then 10310 else 20409))))) else
    (if a ≤ 115 then
      (if a ≤ 107 then
        (if a ≤ 103 then
          (if a ≤ 101 then (if a ≤ 100 then (if a ≤ 99 then 10102 else 20000) else 9901) else (if a ≤ 102 then 14706 else 9709)) else
          (if a ≤ 105 then (if a ≤ 104 then 9616 else 14286) else (if a ≤ 106 then 9434 else 9346))) else
        (if a ≤ 111 then (if a ≤ 109 then (if a ≤ 108 then 24692 else 9175) else (if a ≤ 110 then 9091 else 9010)) else (if a ≤ 113 then (if a ≤ 112 then 18254 else 8850) else (if a ≤ 114 then 28948 else 8696)))) else
      (if a ≤ 123 then
        (if a ≤ 119 then (if a ≤ 117 then (if a ≤ 116 then 8621 else 8548) else (if a ≤ 118 then 8475 else 8404)) else (if a ≤ 121 then (if a ≤ 120 then 17500 else 8265) else (if a ≤ 122 then 8197 else 8131))) else
        (if a ≤ 127 then (if a ≤ 125 then (if a ≤ 124 then 8065 else 8000) else (if a ≤ 126 then 7937 else 7875)) else (if a ≤ 129 then (if a ≤ 128 then 7813 else 7752) else (if a ≤ 130 then 7693 else 7634)))))))

private theorem cert126 : BlockCertificate 126 131 1000000 weight126 := by decide +kernel

theorem window_126_131 : CheckedRange 126 131 := checked_range_of_weights weight126 cert126

end Erdos542Packing
