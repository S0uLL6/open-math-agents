module
public import Blocks

public section
open Finset
namespace Erdos542Packing
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def weight218 (a : ℕ) : ℕ :=
  (if a ≤ 112 then
  (if a ≤ 56 then
    (if a ≤ 28 then
      0 else
      (if a ≤ 42 then
        (if a ≤ 35 then
          (if a ≤ 32 then 0 else (if a ≤ 34 then (if a ≤ 33 then 0 else 6348) else 0)) else
          0) else
        (if a ≤ 49 then
          (if a ≤ 46 then (if a ≤ 44 then (if a ≤ 43 then 0 else 253) else 0) else (if a ≤ 48 then (if a ≤ 47 then 3547 else 0) else 0)) else
          (if a ≤ 53 then (if a ≤ 51 then (if a ≤ 50 then 0 else 3268) else (if a ≤ 52 then 0 else 3145)) else 0)))) else
    (if a ≤ 84 then
      (if a ≤ 70 then
        (if a ≤ 63 then
          (if a ≤ 60 then (if a ≤ 58 then (if a ≤ 57 then 2924 else 0) else (if a ≤ 59 then 2825 else 0)) else (if a ≤ 62 then (if a ≤ 61 then 2733 else 0) else 0)) else
          (if a ≤ 67 then (if a ≤ 65 then (if a ≤ 64 then 0 else 2565) else (if a ≤ 66 then 0 else 2488)) else (if a ≤ 69 then (if a ≤ 68 then 0 else 2002) else 0))) else
        (if a ≤ 77 then
          (if a ≤ 74 then (if a ≤ 72 then (if a ≤ 71 then 2348 else 0) else (if a ≤ 73 then 6850 else 6757)) else (if a ≤ 76 then (if a ≤ 75 then 3334 else 6579) else 6494)) else
          (if a ≤ 81 then (if a ≤ 79 then (if a ≤ 78 then 0 else 6330) else (if a ≤ 80 then 0 else 3087)) else (if a ≤ 83 then (if a ≤ 82 then 6098 else 6025) else 0)))) else
      (if a ≤ 98 then
        (if a ≤ 91 then
          (if a ≤ 88 then (if a ≤ 86 then (if a ≤ 85 then 0 else 5814) else 0) else (if a ≤ 90 then (if a ≤ 89 then 5618 else 39) else 2656)) else
          (if a ≤ 95 then (if a ≤ 93 then (if a ≤ 92 then 5435 else 5070) else (if a ≤ 94 then 5320 else 5264)) else (if a ≤ 97 then (if a ≤ 96 then 0 else 5155) else 0))) else
        (if a ≤ 105 then
          (if a ≤ 102 then (if a ≤ 100 then (if a ≤ 99 then 2959 else 5000) else (if a ≤ 101 then 4951 else 0)) else (if a ≤ 104 then (if a ≤ 103 then 4855 else 0) else 2495)) else
          (if a ≤ 109 then (if a ≤ 107 then (if a ≤ 106 then 4717 else 4673) else (if a ≤ 108 then 4630 else 4588)) else (if a ≤ 111 then (if a ≤ 110 then 9091 else 9010) else 8929)))))) else
  (if a ≤ 169 then
    (if a ≤ 141 then
      (if a ≤ 127 then
        (if a ≤ 120 then
          (if a ≤ 116 then (if a ≤ 114 then (if a ≤ 113 then 8850 else 8772) else (if a ≤ 115 then 8696 else 8621)) else (if a ≤ 118 then (if a ≤ 117 then 8548 else 8475) else (if a ≤ 119 then 8404 else 8334))) else
          (if a ≤ 124 then (if a ≤ 122 then (if a ≤ 121 then 8265 else 8197) else (if a ≤ 123 then 8131 else 8065)) else (if a ≤ 126 then (if a ≤ 125 then 8000 else 7937) else 7875))) else
        (if a ≤ 134 then
          (if a ≤ 131 then (if a ≤ 129 then (if a ≤ 128 then 7813 else 7752) else (if a ≤ 130 then 7693 else 7634)) else (if a ≤ 133 then (if a ≤ 132 then 11112 else 7519) else 7463)) else
          (if a ≤ 138 then (if a ≤ 136 then (if a ≤ 135 then 10161 else 7353) else (if a ≤ 137 then 7300 else 10870)) else (if a ≤ 140 then (if a ≤ 139 then 7195 else 7143) else 7093)))) else
      (if a ≤ 155 then
        (if a ≤ 148 then
          (if a ≤ 145 then (if a ≤ 143 then (if a ≤ 142 then 7043 else 6994) else (if a ≤ 144 then 9896 else 6897)) else (if a ≤ 147 then (if a ≤ 146 then 6850 else 10205) else 6757)) else
          (if a ≤ 152 then (if a ≤ 150 then (if a ≤ 149 then 6712 else 10000) else (if a ≤ 151 then 6623 else 6579)) else (if a ≤ 154 then (if a ≤ 153 then 6536 else 6494) else 6452))) else
        (if a ≤ 162 then
          (if a ≤ 159 then (if a ≤ 157 then (if a ≤ 156 then 12821 else 6370) else (if a ≤ 158 then 6330 else 6290)) else (if a ≤ 161 then (if a ≤ 160 then 12500 else 6212) else 9260)) else
          (if a ≤ 166 then (if a ≤ 164 then (if a ≤ 163 then 6135 else 6098) else (if a ≤ 165 then 9091 else 6025)) else (if a ≤ 168 then (if a ≤ 167 then 5989 else 11905) else 5918))))) else
    (if a ≤ 197 then
      (if a ≤ 183 then
        (if a ≤ 176 then
          (if a ≤ 173 then (if a ≤ 171 then (if a ≤ 170 then 11765 else 5848) else (if a ≤ 172 then 5814 else 5781)) else (if a ≤ 175 then (if a ≤ 174 then 14040 else 11792) else 11364)) else
          (if a ≤ 180 then (if a ≤ 178 then (if a ≤ 177 then 5650 else 5618) else (if a ≤ 179 then 5587 else 12024)) else (if a ≤ 182 then (if a ≤ 181 then 5525 else 8334) else 5465))) else
        (if a ≤ 190 then
          (if a ≤ 187 then (if a ≤ 185 then (if a ≤ 184 then 5435 else 5406) else (if a ≤ 186 then 8065 else 5348)) else (if a ≤ 189 then (if a ≤ 188 then 5320 else 7937) else 5264)) else
          (if a ≤ 194 then (if a ≤ 192 then (if a ≤ 191 then 5236 else 10938) else (if a ≤ 193 then 5182 else 5155)) else (if a ≤ 196 then (if a ≤ 195 then 5129 else 10205) else 5077)))) else
      (if a ≤ 211 then
        (if a ≤ 204 then
          (if a ≤ 201 then (if a ≤ 199 then (if a ≤ 198 then 7143 else 5026) else (if a ≤ 200 then 5000 else 4976)) else (if a ≤ 203 then (if a ≤ 202 then 4951 else 4927) else 9804)) else
          (if a ≤ 208 then (if a ≤ 206 then (if a ≤ 205 then 4879 else 4855) else (if a ≤ 207 then 4831 else 9616)) else (if a ≤ 210 then (if a ≤ 209 then 4785 else 7143) else 4740))) else
        (if a ≤ 218 then
          (if a ≤ 215 then (if a ≤ 213 then (if a ≤ 212 then 4717 else 4695) else (if a ≤ 214 then 4673 else 4652)) else (if a ≤ 217 then (if a ≤ 216 then 4630 else 4609) else 4588)) else
          (if a ≤ 222 then (if a ≤ 220 then (if a ≤ 219 then 4567 else 4546) else (if a ≤ 221 then 4525 else 4505)) else (if a ≤ 224 then (if a ≤ 223 then 4485 else 4465) else 4445)))))))

private theorem cert218 : BlockCertificate 218 225 1000000 weight218 := by decide +kernel

theorem window_218_225 : CheckedRange 218 225 := checked_range_of_weights weight218 cert218

end Erdos542Packing
