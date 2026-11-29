module
public import Blocks

public section
open Finset
namespace Erdos542Packing
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def weight185 (a : ℕ) : ℕ :=
  (if a ≤ 95 then
  (if a ≤ 47 then
    (if a ≤ 23 then
      (if a ≤ 11 then
        0 else
        (if a ≤ 17 then
          (if a ≤ 14 then 0 else (if a ≤ 16 then 0 else 4342)) else
          0)) else
      (if a ≤ 35 then
        0 else
        (if a ≤ 41 then
          (if a ≤ 38 then (if a ≤ 37 then 0 else 3885) else (if a ≤ 40 then 0 else 4066)) else
          (if a ≤ 44 then (if a ≤ 43 then (if a ≤ 42 then 0 else 3876) else 0) else (if a ≤ 46 then (if a ≤ 45 then 0 else 3210) else 3547))))) else
    (if a ≤ 71 then
      (if a ≤ 59 then
        (if a ≤ 53 then
          (if a ≤ 50 then (if a ≤ 49 then 0 else 2953) else (if a ≤ 52 then (if a ≤ 51 then 3268 else 0) else 3145)) else
          (if a ≤ 56 then 0 else (if a ≤ 58 then (if a ≤ 57 then 2423 else 0) else 2825))) else
        (if a ≤ 65 then
          (if a ≤ 62 then (if a ≤ 61 then (if a ≤ 60 then 0 else 2733) else 8065) else (if a ≤ 64 then (if a ≤ 63 then 4082 else 7813) else 7693)) else
          (if a ≤ 68 then (if a ≤ 67 then (if a ≤ 66 then 0 else 7463) else 7353) else (if a ≤ 70 then (if a ≤ 69 then 6833 else 0) else 7043)))) else
      (if a ≤ 83 then
        (if a ≤ 77 then
          (if a ≤ 74 then (if a ≤ 73 then (if a ≤ 72 then 3473 else 6850) else 6757) else (if a ≤ 76 then (if a ≤ 75 then 3612 else 6579) else 0)) else
          (if a ≤ 80 then (if a ≤ 79 then (if a ≤ 78 then 7479 else 6330) else 6250) else (if a ≤ 82 then (if a ≤ 81 then 6173 else 6098) else 6025))) else
        (if a ≤ 89 then
          (if a ≤ 86 then (if a ≤ 85 then (if a ≤ 84 then 3572 else 5883) else 5814) else (if a ≤ 88 then (if a ≤ 87 then 10345 else 5682) else 5618)) else
          (if a ≤ 92 then (if a ≤ 91 then (if a ≤ 90 then 0 else 5495) else 5435) else (if a ≤ 94 then (if a ≤ 93 then 10753 else 10639) else 10527)))))) else
  (if a ≤ 143 then
    (if a ≤ 119 then
      (if a ≤ 107 then
        (if a ≤ 101 then
          (if a ≤ 98 then (if a ≤ 97 then (if a ≤ 96 then 10417 else 10310) else 10205) else (if a ≤ 100 then (if a ≤ 99 then 10102 else 10000) else 9901)) else
          (if a ≤ 104 then (if a ≤ 103 then (if a ≤ 102 then 9804 else 9709) else 9616) else (if a ≤ 106 then (if a ≤ 105 then 9524 else 9434) else 9346))) else
        (if a ≤ 113 then
          (if a ≤ 110 then (if a ≤ 109 then (if a ≤ 108 then 13581 else 9175) else 9091) else (if a ≤ 112 then (if a ≤ 111 then 9010 else 9411) else 8850)) else
          (if a ≤ 116 then (if a ≤ 115 then (if a ≤ 114 then 9274 else 8696) else 8621) else (if a ≤ 118 then (if a ≤ 117 then 8548 else 8475) else 8404)))) else
      (if a ≤ 131 then
        (if a ≤ 125 then
          (if a ≤ 122 then (if a ≤ 121 then (if a ≤ 120 then 12500 else 8265) else 8197) else (if a ≤ 124 then (if a ≤ 123 then 8131 else 8065) else 8000)) else
          (if a ≤ 128 then (if a ≤ 127 then (if a ≤ 126 then 11792 else 7875) else 7813) else (if a ≤ 130 then (if a ≤ 129 then 7752 else 7693) else 7634))) else
        (if a ≤ 137 then
          (if a ≤ 134 then (if a ≤ 133 then (if a ≤ 132 then 15152 else 7519) else 7463) else (if a ≤ 136 then (if a ≤ 135 then 11112 else 7353) else 7300)) else
          (if a ≤ 140 then (if a ≤ 139 then (if a ≤ 138 then 7661 else 7195) else 14286) else (if a ≤ 142 then (if a ≤ 141 then 7093 else 7043) else 6994))))) else
    (if a ≤ 167 then
      (if a ≤ 155 then
        (if a ≤ 149 then
          (if a ≤ 146 then (if a ≤ 145 then (if a ≤ 144 then 10417 else 6897) else 6850) else (if a ≤ 148 then (if a ≤ 147 then 10205 else 6757) else 6712)) else
          (if a ≤ 152 then (if a ≤ 151 then (if a ≤ 150 then 9723 else 6623) else 6579) else (if a ≤ 154 then (if a ≤ 153 then 6536 else 12988) else 6452))) else
        (if a ≤ 161 then
          (if a ≤ 158 then (if a ≤ 157 then (if a ≤ 156 then 9616 else 6370) else 6330) else (if a ≤ 160 then (if a ≤ 159 then 6290 else 6250) else 6212)) else
          (if a ≤ 164 then (if a ≤ 163 then (if a ≤ 162 then 6173 else 6135) else 6098) else (if a ≤ 166 then (if a ≤ 165 then 9091 else 6025) else 5989)))) else
      (if a ≤ 179 then
        (if a ≤ 173 then
          (if a ≤ 170 then (if a ≤ 169 then (if a ≤ 168 then 8447 else 5918) else 5883) else (if a ≤ 172 then (if a ≤ 171 then 5848 else 5814) else 5781)) else
          (if a ≤ 176 then (if a ≤ 175 then (if a ≤ 174 then 8621 else 5715) else 5682) else (if a ≤ 178 then (if a ≤ 177 then 5650 else 5618) else 5587))) else
        (if a ≤ 185 then
          (if a ≤ 182 then (if a ≤ 181 then (if a ≤ 180 then 11112 else 5525) else 5495) else (if a ≤ 184 then (if a ≤ 183 then 5465 else 5435) else 5406)) else
          (if a ≤ 188 then (if a ≤ 187 then (if a ≤ 186 then 5377 else 5348) else 5320) else (if a ≤ 189 then 5292 else 5264)))))))

private theorem cert185 : BlockCertificate 185 190 1000000 weight185 := by decide +kernel

theorem window_185_190 : CheckedRange 185 190 := checked_range_of_weights weight185 cert185

end Erdos542Packing
