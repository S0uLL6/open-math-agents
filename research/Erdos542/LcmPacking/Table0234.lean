module
public import Blocks

public section
open Finset
namespace Erdos542Packing
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def weight234 (a : ℕ) : ℕ :=
  (if a ≤ 120 then
  (if a ≤ 60 then
    (if a ≤ 30 then
      (if a ≤ 15 then
        0 else
        (if a ≤ 23 then
          (if a ≤ 19 then 0 else (if a ≤ 21 then 0 else (if a ≤ 22 then 0 else 3210))) else
          0)) else
      (if a ≤ 45 then
        0 else
        (if a ≤ 53 then
          (if a ≤ 49 then (if a ≤ 47 then (if a ≤ 46 then 0 else 3547) else 0) else (if a ≤ 51 then 0 else (if a ≤ 52 then 214 else 3145))) else
          (if a ≤ 57 then 0 else (if a ≤ 59 then (if a ≤ 58 then 0 else 2825) else 0))))) else
    (if a ≤ 90 then
      (if a ≤ 75 then
        (if a ≤ 68 then
          (if a ≤ 64 then (if a ≤ 62 then (if a ≤ 61 then 2733 else 0) else 0) else (if a ≤ 66 then 0 else (if a ≤ 67 then 2488 else 1823))) else
          (if a ≤ 72 then (if a ≤ 70 then (if a ≤ 69 then 2416 else 0) else (if a ≤ 71 then 2348 else 0)) else (if a ≤ 74 then (if a ≤ 73 then 2284 else 0) else 0))) else
        (if a ≤ 83 then
          (if a ≤ 79 then (if a ≤ 77 then 0 else (if a ≤ 78 then 0 else 6330)) else (if a ≤ 81 then (if a ≤ 80 then 4264 else 3175) else (if a ≤ 82 then 6098 else 6025))) else
          (if a ≤ 87 then (if a ≤ 85 then (if a ≤ 84 then 0 else 4600) else (if a ≤ 86 then 5814 else 0)) else (if a ≤ 89 then (if a ≤ 88 then 5682 else 5618) else 2778)))) else
      (if a ≤ 105 then
        (if a ≤ 98 then
          (if a ≤ 94 then (if a ≤ 92 then (if a ≤ 91 then 5495 else 5435) else (if a ≤ 93 then 5070 else 5320)) else (if a ≤ 96 then (if a ≤ 95 then 5264 else 0) else (if a ≤ 97 then 5155 else 2466))) else
          (if a ≤ 102 then (if a ≤ 100 then (if a ≤ 99 then 2129 else 0) else (if a ≤ 101 then 4951 else 7542)) else (if a ≤ 104 then (if a ≤ 103 then 4855 else 0) else 0))) else
        (if a ≤ 113 then
          (if a ≤ 109 then (if a ≤ 107 then (if a ≤ 106 then 4717 else 4673) else (if a ≤ 108 then 4718 else 4588)) else (if a ≤ 111 then (if a ≤ 110 then 5340 else 0) else (if a ≤ 112 then 4465 else 4425))) else
          (if a ≤ 117 then (if a ≤ 115 then (if a ≤ 114 then 0 else 4348) else (if a ≤ 116 then 4311 else 0)) else (if a ≤ 119 then (if a ≤ 118 then 8475 else 8404) else 8334)))))) else
  (if a ≤ 180 then
    (if a ≤ 150 then
      (if a ≤ 135 then
        (if a ≤ 128 then
          (if a ≤ 124 then (if a ≤ 122 then (if a ≤ 121 then 8265 else 8197) else (if a ≤ 123 then 8131 else 8065)) else (if a ≤ 126 then (if a ≤ 125 then 8000 else 7937) else (if a ≤ 127 then 7875 else 7813))) else
          (if a ≤ 132 then (if a ≤ 130 then (if a ≤ 129 then 7752 else 7693) else (if a ≤ 131 then 7634 else 7576)) else (if a ≤ 134 then (if a ≤ 133 then 7519 else 7463) else 7408))) else
        (if a ≤ 143 then
          (if a ≤ 139 then (if a ≤ 137 then (if a ≤ 136 then 7353 else 7300) else (if a ≤ 138 then 7247 else 7195)) else (if a ≤ 141 then (if a ≤ 140 then 7143 else 7093) else (if a ≤ 142 then 7043 else 6994))) else
          (if a ≤ 147 then (if a ≤ 145 then (if a ≤ 144 then 10098 else 6897) else (if a ≤ 146 then 6850 else 10205)) else (if a ≤ 149 then (if a ≤ 148 then 6757 else 6712) else 8889)))) else
      (if a ≤ 165 then
        (if a ≤ 158 then
          (if a ≤ 154 then (if a ≤ 152 then (if a ≤ 151 then 6623 else 6579) else (if a ≤ 153 then 6536 else 8659)) else (if a ≤ 156 then (if a ≤ 155 then 6452 else 9402) else (if a ≤ 157 then 6370 else 6330))) else
          (if a ≤ 162 then (if a ≤ 160 then (if a ≤ 159 then 6290 else 8237) else (if a ≤ 161 then 6212 else 9172)) else (if a ≤ 164 then (if a ≤ 163 then 6135 else 6098) else 8298))) else
        (if a ≤ 173 then
          (if a ≤ 169 then (if a ≤ 167 then (if a ≤ 166 then 6025 else 5989) else (if a ≤ 168 then 11905 else 5918)) else (if a ≤ 171 then (if a ≤ 170 then 7165 else 5848) else (if a ≤ 172 then 5814 else 5781))) else
          (if a ≤ 177 then (if a ≤ 175 then (if a ≤ 174 then 14040 else 7556) else (if a ≤ 176 then 5682 else 5650)) else (if a ≤ 179 then (if a ≤ 178 then 5618 else 5587) else 8334))))) else
    (if a ≤ 210 then
      (if a ≤ 195 then
        (if a ≤ 188 then
          (if a ≤ 184 then (if a ≤ 182 then (if a ≤ 181 then 5525 else 5495) else (if a ≤ 183 then 5465 else 5435)) else (if a ≤ 186 then (if a ≤ 185 then 5406 else 8065) else (if a ≤ 187 then 5348 else 5320))) else
          (if a ≤ 192 then (if a ≤ 190 then (if a ≤ 189 then 7937 else 5264) else (if a ≤ 191 then 5236 else 10737)) else (if a ≤ 194 then (if a ≤ 193 then 5182 else 5155) else 7693))) else
        (if a ≤ 203 then
          (if a ≤ 199 then (if a ≤ 197 then (if a ≤ 196 then 7739 else 5077) else (if a ≤ 198 then 7973 else 5026)) else (if a ≤ 201 then (if a ≤ 200 then 11112 else 4976) else (if a ≤ 202 then 4951 else 4927))) else
          (if a ≤ 207 then (if a ≤ 205 then (if a ≤ 204 then 5531 else 4879) else (if a ≤ 206 then 4855 else 4831)) else (if a ≤ 209 then (if a ≤ 208 then 9616 else 4785) else 13874)))) else
      (if a ≤ 225 then
        (if a ≤ 218 then
          (if a ≤ 214 then (if a ≤ 212 then (if a ≤ 211 then 4740 else 4717) else (if a ≤ 213 then 4695 else 4673)) else (if a ≤ 216 then (if a ≤ 215 then 4652 else 4630) else (if a ≤ 217 then 4609 else 4588))) else
          (if a ≤ 222 then (if a ≤ 220 then (if a ≤ 219 then 4567 else 4546) else (if a ≤ 221 then 4525 else 14865)) else (if a ≤ 224 then (if a ≤ 223 then 4485 else 4465) else 4445))) else
        (if a ≤ 233 then
          (if a ≤ 229 then (if a ≤ 227 then (if a ≤ 226 then 4425 else 4406) else (if a ≤ 228 then 17375 else 4367)) else (if a ≤ 231 then (if a ≤ 230 then 4348 else 4330) else (if a ≤ 232 then 4311 else 4292))) else
          (if a ≤ 237 then (if a ≤ 235 then (if a ≤ 234 then 8548 else 4256) else (if a ≤ 236 then 4238 else 4220)) else (if a ≤ 239 then (if a ≤ 238 then 4202 else 4185) else 4167)))))))

private theorem cert234 : BlockCertificate 234 240 1000000 weight234 := by decide +kernel

theorem window_234_240 : CheckedRange 234 240 := checked_range_of_weights weight234 cert234

end Erdos542Packing
