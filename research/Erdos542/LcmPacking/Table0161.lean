module
public import Blocks

public section
open Finset
namespace Erdos542Packing
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def weight161 (a : ℕ) : ℕ :=
  (if a ≤ 82 then
  (if a ≤ 41 then
    (if a ≤ 20 then
      (if a ≤ 10 then
        0 else
        (if a ≤ 15 then
          0 else
          (if a ≤ 18 then (if a ≤ 17 then (if a ≤ 16 then 0 else 2708) else 0) else 0))) else
      (if a ≤ 31 then
        0 else
        (if a ≤ 36 then
          (if a ≤ 34 then (if a ≤ 33 then (if a ≤ 32 then 0 else 5051) else 1634) else 0) else
          (if a ≤ 39 then (if a ≤ 38 then (if a ≤ 37 then 4505 else 0) else 0) else (if a ≤ 40 then 0 else 4066))))) else
    (if a ≤ 62 then
      (if a ≤ 52 then
        (if a ≤ 47 then
          (if a ≤ 44 then (if a ≤ 43 then (if a ≤ 42 then 0 else 3876) else 0) else (if a ≤ 46 then (if a ≤ 45 then 0 else 3210) else 3547)) else
          (if a ≤ 50 then (if a ≤ 49 then (if a ≤ 48 then 695 else 3402) else 4818) else 0)) else
        (if a ≤ 57 then
          (if a ≤ 55 then (if a ≤ 54 then (if a ≤ 53 then 3145 else 0) else 0) else 0) else
          (if a ≤ 60 then (if a ≤ 59 then (if a ≤ 58 then 8621 else 8475) else 0) else (if a ≤ 61 then 8197 else 8065)))) else
      (if a ≤ 72 then
        (if a ≤ 67 then
          (if a ≤ 65 then (if a ≤ 64 then (if a ≤ 63 then 3969 else 7813) else 7693) else (if a ≤ 66 then 3788 else 7463)) else
          (if a ≤ 70 then (if a ≤ 69 then (if a ≤ 68 then 7353 else 6833) else 7143) else (if a ≤ 71 then 7043 else 4167))) else
        (if a ≤ 77 then
          (if a ≤ 75 then (if a ≤ 74 then (if a ≤ 73 then 6850 else 6757) else 0) else (if a ≤ 76 then 6579 else 6494)) else
          (if a ≤ 80 then (if a ≤ 79 then (if a ≤ 78 then 15779 else 6330) else 6250) else (if a ≤ 81 then 12346 else 12196)))))) else
  (if a ≤ 124 then
    (if a ≤ 103 then
      (if a ≤ 93 then
        (if a ≤ 88 then
          (if a ≤ 85 then (if a ≤ 84 then (if a ≤ 83 then 12049 else 11905) else 11765) else (if a ≤ 87 then (if a ≤ 86 then 11628 else 11495) else 11364)) else
          (if a ≤ 91 then (if a ≤ 90 then (if a ≤ 89 then 11236 else 14815) else 10990) else (if a ≤ 92 then 10870 else 10753))) else
        (if a ≤ 98 then
          (if a ≤ 96 then (if a ≤ 95 then (if a ≤ 94 then 10639 else 10527) else 10417) else (if a ≤ 97 then 10310 else 10205)) else
          (if a ≤ 101 then (if a ≤ 100 then (if a ≤ 99 then 10102 else 13691) else 9901) else (if a ≤ 102 then 13072 else 9709)))) else
      (if a ≤ 114 then
        (if a ≤ 109 then
          (if a ≤ 106 then (if a ≤ 105 then (if a ≤ 104 then 9616 else 14286) else 9434) else (if a ≤ 108 then (if a ≤ 107 then 9346 else 18519) else 9175)) else
          (if a ≤ 112 then (if a ≤ 111 then (if a ≤ 110 then 18182 else 9010) else 17858) else (if a ≤ 113 then 8850 else 21429))) else
        (if a ≤ 119 then
          (if a ≤ 117 then (if a ≤ 116 then (if a ≤ 115 then 8696 else 8621) else 8548) else (if a ≤ 118 then 8475 else 8404)) else
          (if a ≤ 122 then (if a ≤ 121 then (if a ≤ 120 then 16667 else 8265) else 8197) else (if a ≤ 123 then 8131 else 8065))))) else
    (if a ≤ 145 then
      (if a ≤ 135 then
        (if a ≤ 130 then
          (if a ≤ 127 then (if a ≤ 126 then (if a ≤ 125 then 8000 else 11905) else 7875) else (if a ≤ 129 then (if a ≤ 128 then 7813 else 7752) else 7693)) else
          (if a ≤ 133 then (if a ≤ 132 then (if a ≤ 131 then 7634 else 11364) else 7519) else (if a ≤ 134 then 7463 else 7408))) else
        (if a ≤ 140 then
          (if a ≤ 138 then (if a ≤ 137 then (if a ≤ 136 then 7353 else 7300) else 7661) else (if a ≤ 139 then 7195 else 7143)) else
          (if a ≤ 143 then (if a ≤ 142 then (if a ≤ 141 then 7093 else 7043) else 6994) else (if a ≤ 144 then 9723 else 6897)))) else
      (if a ≤ 155 then
        (if a ≤ 150 then
          (if a ≤ 148 then (if a ≤ 147 then (if a ≤ 146 then 6850 else 6803) else 6757) else (if a ≤ 149 then 6712 else 13493)) else
          (if a ≤ 153 then (if a ≤ 152 then (if a ≤ 151 then 6623 else 6579) else 6536) else (if a ≤ 154 then 6494 else 6452))) else
        (if a ≤ 160 then
          (if a ≤ 158 then (if a ≤ 157 then (if a ≤ 156 then 9616 else 6370) else 6330) else (if a ≤ 159 then 6290 else 6250)) else
          (if a ≤ 163 then (if a ≤ 162 then (if a ≤ 161 then 6212 else 6173) else 6135) else (if a ≤ 164 then 6098 else 6061)))))))

private theorem cert161 : BlockCertificate 161 165 1000000 weight161 := by decide +kernel

theorem window_161_165 : CheckedRange 161 165 := checked_range_of_weights weight161 cert161

end Erdos542Packing
