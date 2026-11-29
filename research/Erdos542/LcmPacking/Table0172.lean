module
public import Blocks

public section
open Finset
namespace Erdos542Packing
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def weight172 (a : ℕ) : ℕ :=
  (if a ≤ 89 then
  (if a ≤ 44 then
    (if a ≤ 22 then
      (if a ≤ 11 then
        0 else
        (if a ≤ 17 then
          (if a ≤ 14 then 0 else (if a ≤ 16 then 0 else 4342)) else
          0)) else
      (if a ≤ 33 then
        (if a ≤ 28 then
          (if a ≤ 25 then (if a ≤ 24 then 0 else 5334) else 0) else
          0) else
        (if a ≤ 39 then
          (if a ≤ 36 then 0 else (if a ≤ 38 then (if a ≤ 37 then 4505 else 0) else 0)) else
          (if a ≤ 42 then (if a ≤ 41 then (if a ≤ 40 then 0 else 4066) else 0) else (if a ≤ 43 then 3876 else 0))))) else
    (if a ≤ 67 then
      (if a ≤ 56 then
        (if a ≤ 50 then
          (if a ≤ 47 then (if a ≤ 46 then 0 else 3547) else 0) else
          (if a ≤ 53 then (if a ≤ 52 then (if a ≤ 51 then 3268 else 0) else 3145) else 0)) else
        (if a ≤ 62 then
          (if a ≤ 59 then (if a ≤ 58 then (if a ≤ 57 then 0 else 8621) else 8475) else (if a ≤ 61 then (if a ≤ 60 then 0 else 8197) else 8065)) else
          (if a ≤ 65 then (if a ≤ 64 then (if a ≤ 63 then 0 else 7813) else 0) else (if a ≤ 66 then 3788 else 7463)))) else
      (if a ≤ 78 then
        (if a ≤ 73 then
          (if a ≤ 70 then (if a ≤ 69 then (if a ≤ 68 then 7353 else 0) else 0) else (if a ≤ 72 then (if a ≤ 71 then 7043 else 0) else 6850)) else
          (if a ≤ 76 then (if a ≤ 75 then (if a ≤ 74 then 6757 else 6667) else 6579) else (if a ≤ 77 then 6169 else 0))) else
        (if a ≤ 84 then
          (if a ≤ 81 then (if a ≤ 80 then (if a ≤ 79 then 6330 else 6250) else 6173) else (if a ≤ 83 then (if a ≤ 82 then 6098 else 6025) else 0)) else
          (if a ≤ 87 then (if a ≤ 86 then (if a ≤ 85 then 5883 else 5814) else 11495) else (if a ≤ 88 then 11364 else 11236)))))) else
  (if a ≤ 134 then
    (if a ≤ 112 then
      (if a ≤ 101 then
        (if a ≤ 95 then
          (if a ≤ 92 then (if a ≤ 91 then (if a ≤ 90 then 11112 else 10990) else 10870) else (if a ≤ 94 then (if a ≤ 93 then 10753 else 10639) else 10527)) else
          (if a ≤ 98 then (if a ≤ 97 then (if a ≤ 96 then 10417 else 10310) else 10205) else (if a ≤ 100 then (if a ≤ 99 then 10102 else 13334) else 9901))) else
        (if a ≤ 107 then
          (if a ≤ 104 then (if a ≤ 103 then (if a ≤ 102 then 9804 else 9709) else 9616) else (if a ≤ 106 then (if a ≤ 105 then 9638 else 9434) else 9346)) else
          (if a ≤ 110 then (if a ≤ 109 then (if a ≤ 108 then 13581 else 9175) else 12122) else (if a ≤ 111 then 9010 else 9761)))) else
      (if a ≤ 123 then
        (if a ≤ 118 then
          (if a ≤ 115 then (if a ≤ 114 then (if a ≤ 113 then 8850 else 15581) else 8696) else (if a ≤ 117 then (if a ≤ 116 then 8621 else 8548) else 8475)) else
          (if a ≤ 121 then (if a ≤ 120 then (if a ≤ 119 then 8404 else 16667) else 8265) else (if a ≤ 122 then 8197 else 8131))) else
        (if a ≤ 129 then
          (if a ≤ 126 then (if a ≤ 125 then (if a ≤ 124 then 8065 else 8000) else 15874) else (if a ≤ 128 then (if a ≤ 127 then 7875 else 7813) else 7752)) else
          (if a ≤ 132 then (if a ≤ 131 then (if a ≤ 130 then 15385 else 7634) else 11364) else (if a ≤ 133 then 7519 else 7463))))) else
    (if a ≤ 156 then
      (if a ≤ 145 then
        (if a ≤ 140 then
          (if a ≤ 137 then (if a ≤ 136 then (if a ≤ 135 then 11112 else 7353) else 7300) else (if a ≤ 139 then (if a ≤ 138 then 17702 else 7195) else 18935)) else
          (if a ≤ 143 then (if a ≤ 142 then (if a ≤ 141 then 7093 else 7043) else 6994) else (if a ≤ 144 then 14198 else 6897))) else
        (if a ≤ 151 then
          (if a ≤ 148 then (if a ≤ 147 then (if a ≤ 146 then 6850 else 10205) else 6757) else (if a ≤ 150 then (if a ≤ 149 then 6712 else 6667) else 6623)) else
          (if a ≤ 154 then (if a ≤ 153 then (if a ≤ 152 then 6579 else 6536) else 6819) else (if a ≤ 155 then 6452 else 17095)))) else
      (if a ≤ 167 then
        (if a ≤ 162 then
          (if a ≤ 159 then (if a ≤ 158 then (if a ≤ 157 then 6370 else 6330) else 6290) else (if a ≤ 161 then (if a ≤ 160 then 6250 else 6212) else 6173)) else
          (if a ≤ 165 then (if a ≤ 164 then (if a ≤ 163 then 6135 else 6098) else 6061) else (if a ≤ 166 then 6025 else 5989))) else
        (if a ≤ 173 then
          (if a ≤ 170 then (if a ≤ 169 then (if a ≤ 168 then 11905 else 5918) else 5883) else (if a ≤ 172 then (if a ≤ 171 then 5848 else 5814) else 5781)) else
          (if a ≤ 176 then (if a ≤ 175 then (if a ≤ 174 then 5748 else 5715) else 5682) else (if a ≤ 177 then 5650 else 5618)))))))

private theorem cert172 : BlockCertificate 172 178 1000000 weight172 := by decide +kernel

theorem window_172_178 : CheckedRange 172 178 := checked_range_of_weights weight172 cert172

end Erdos542Packing
