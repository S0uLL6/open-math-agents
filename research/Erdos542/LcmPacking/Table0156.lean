module
public import Blocks

public section
open Finset
namespace Erdos542Packing
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def weight156 (a : ℕ) : ℕ :=
  (if a ≤ 80 then
  (if a ≤ 40 then
    (if a ≤ 20 then
      (if a ≤ 10 then
        0 else
        (if a ≤ 15 then
          0 else
          (if a ≤ 18 then (if a ≤ 17 then (if a ≤ 16 then 0 else 2708) else 0) else (if a ≤ 19 then 3885 else 0)))) else
      (if a ≤ 30 then
        (if a ≤ 25 then
          (if a ≤ 23 then 0 else (if a ≤ 24 then 0 else 7261)) else
          (if a ≤ 28 then (if a ≤ 27 then (if a ≤ 26 then 5095 else 0) else 0) else 0)) else
        (if a ≤ 35 then
          (if a ≤ 33 then (if a ≤ 32 then (if a ≤ 31 then 0 else 4514) else 0) else (if a ≤ 34 then 0 else 1248)) else
          (if a ≤ 38 then (if a ≤ 37 then (if a ≤ 36 then 0 else 4505) else 0) else (if a ≤ 39 then 4241 else 0))))) else
    (if a ≤ 60 then
      (if a ≤ 50 then
        (if a ≤ 45 then
          (if a ≤ 43 then (if a ≤ 42 then (if a ≤ 41 then 4066 else 0) else 3876) else (if a ≤ 44 then 0 else 3704)) else
          (if a ≤ 48 then (if a ≤ 47 then (if a ≤ 46 then 9421 else 3547) else 0) else (if a ≤ 49 then 3402 else 0))) else
        (if a ≤ 55 then
          (if a ≤ 53 then (if a ≤ 52 then (if a ≤ 51 then 0 else 3206) else 9434) else (if a ≤ 54 then 4630 else 9091)) else
          (if a ≤ 58 then (if a ≤ 57 then (if a ≤ 56 then 8929 else 0) else 8621) else (if a ≤ 59 then 8475 else 0)))) else
      (if a ≤ 70 then
        (if a ≤ 65 then
          (if a ≤ 63 then (if a ≤ 62 then (if a ≤ 61 then 8197 else 8065) else 0) else (if a ≤ 64 then 7813 else 7693)) else
          (if a ≤ 68 then (if a ≤ 67 then (if a ≤ 66 then 8839 else 7463) else 7353) else (if a ≤ 69 then 0 else 3453))) else
        (if a ≤ 75 then
          (if a ≤ 73 then (if a ≤ 72 then (if a ≤ 71 then 7043 else 0) else 6850) else (if a ≤ 74 then 6757 else 0)) else
          (if a ≤ 78 then (if a ≤ 77 then (if a ≤ 76 then 6579 else 0) else 6444) else (if a ≤ 79 then 12659 else 12500)))))) else
  (if a ≤ 120 then
    (if a ≤ 100 then
      (if a ≤ 90 then
        (if a ≤ 85 then
          (if a ≤ 83 then (if a ≤ 82 then (if a ≤ 81 then 12346 else 12196) else 12049) else (if a ≤ 84 then 11905 else 11765)) else
          (if a ≤ 88 then (if a ≤ 87 then (if a ≤ 86 then 11628 else 11495) else 11364) else (if a ≤ 89 then 11236 else 11112))) else
        (if a ≤ 95 then
          (if a ≤ 93 then (if a ≤ 92 then (if a ≤ 91 then 10990 else 10870) else 10753) else (if a ≤ 94 then 10639 else 10527)) else
          (if a ≤ 98 then (if a ≤ 97 then (if a ≤ 96 then 11112 else 10310) else 10205) else (if a ≤ 99 then 10102 else 10000)))) else
      (if a ≤ 110 then
        (if a ≤ 105 then
          (if a ≤ 103 then (if a ≤ 102 then (if a ≤ 101 then 9901 else 14706) else 9709) else (if a ≤ 104 then 9616 else 13039)) else
          (if a ≤ 108 then (if a ≤ 107 then (if a ≤ 106 then 9434 else 9346) else 13889) else (if a ≤ 109 then 9175 else 9091))) else
        (if a ≤ 115 then
          (if a ≤ 113 then (if a ≤ 112 then (if a ≤ 111 then 9010 else 8929) else 8850) else (if a ≤ 114 then 17544 else 8696)) else
          (if a ≤ 118 then (if a ≤ 117 then (if a ≤ 116 then 8621 else 8548) else 8475) else (if a ≤ 119 then 8404 else 16667))))) else
    (if a ≤ 140 then
      (if a ≤ 130 then
        (if a ≤ 125 then
          (if a ≤ 123 then (if a ≤ 122 then (if a ≤ 121 then 8265 else 8197) else 8131) else (if a ≤ 124 then 8065 else 8000)) else
          (if a ≤ 128 then (if a ≤ 127 then (if a ≤ 126 then 15874 else 7875) else 7813) else (if a ≤ 129 then 7752 else 7693))) else
        (if a ≤ 135 then
          (if a ≤ 133 then (if a ≤ 132 then (if a ≤ 131 then 7634 else 11364) else 7519) else (if a ≤ 134 then 7463 else 7408)) else
          (if a ≤ 138 then (if a ≤ 137 then (if a ≤ 136 then 7353 else 7300) else 14493) else (if a ≤ 139 then 7195 else 10834)))) else
      (if a ≤ 150 then
        (if a ≤ 145 then
          (if a ≤ 143 then (if a ≤ 142 then (if a ≤ 141 then 7093 else 7043) else 6994) else (if a ≤ 144 then 13889 else 6897)) else
          (if a ≤ 148 then (if a ≤ 147 then (if a ≤ 146 then 6850 else 6803) else 6757) else (if a ≤ 149 then 6712 else 14740))) else
        (if a ≤ 155 then
          (if a ≤ 153 then (if a ≤ 152 then (if a ≤ 151 then 6623 else 6579) else 6536) else (if a ≤ 154 then 12988 else 6452)) else
          (if a ≤ 158 then (if a ≤ 157 then (if a ≤ 156 then 6411 else 6370) else 6330) else (if a ≤ 159 then 6290 else 6250)))))))

private theorem cert156 : BlockCertificate 156 160 1000000 weight156 := by decide +kernel

theorem window_156_160 : CheckedRange 156 160 := checked_range_of_weights weight156 cert156

end Erdos542Packing
