module
public import Blocks

public section
open Finset
namespace Erdos542Packing
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def weight248 (a : ℕ) : ℕ :=
  (if a ≤ 127 then
  (if a ≤ 63 then
    (if a ≤ 31 then
      (if a ≤ 15 then
        0 else
        (if a ≤ 23 then
          (if a ≤ 19 then 0 else (if a ≤ 21 then 0 else (if a ≤ 22 then 0 else 3210))) else
          0)) else
      (if a ≤ 47 then
        (if a ≤ 39 then
          (if a ≤ 35 then 0 else (if a ≤ 37 then (if a ≤ 36 then 0 else 5856) else (if a ≤ 38 then 1631 else 0))) else
          (if a ≤ 43 then (if a ≤ 41 then (if a ≤ 40 then 0 else 5285) else 0) else 0)) else
        (if a ≤ 55 then
          (if a ≤ 51 then 0 else (if a ≤ 53 then (if a ≤ 52 then 0 else 3145) else (if a ≤ 54 then 566 else 794))) else
          (if a ≤ 59 then (if a ≤ 57 then 0 else (if a ≤ 58 then 0 else 2825)) else (if a ≤ 61 then (if a ≤ 60 then 0 else 2733) else (if a ≤ 62 then 0 else 941)))))) else
    (if a ≤ 95 then
      (if a ≤ 79 then
        (if a ≤ 71 then
          (if a ≤ 67 then (if a ≤ 65 then 0 else (if a ≤ 66 then 0 else 2488)) else (if a ≤ 69 then (if a ≤ 68 then 0 else 2416) else (if a ≤ 70 then 268 else 2348))) else
          (if a ≤ 75 then (if a ≤ 73 then (if a ≤ 72 then 0 else 2284) else 0) else (if a ≤ 77 then (if a ≤ 76 then 0 else 2165) else (if a ≤ 78 then 0 else 2110)))) else
        (if a ≤ 87 then
          (if a ≤ 83 then (if a ≤ 81 then 0 else (if a ≤ 82 then 0 else 6025)) else (if a ≤ 85 then (if a ≤ 84 then 0 else 5883) else (if a ≤ 86 then 5814 else 0))) else
          (if a ≤ 91 then (if a ≤ 89 then (if a ≤ 88 then 5682 else 5618) else 0) else (if a ≤ 93 then (if a ≤ 92 then 5435 else 5070) else (if a ≤ 94 then 5320 else 4116))))) else
      (if a ≤ 111 then
        (if a ≤ 103 then
          (if a ≤ 99 then (if a ≤ 97 then (if a ≤ 96 then 2605 else 5155) else 0) else (if a ≤ 101 then (if a ≤ 100 then 695 else 4951) else (if a ≤ 102 then 0 else 4855))) else
          (if a ≤ 107 then (if a ≤ 105 then (if a ≤ 104 then 1697 else 2649) else (if a ≤ 106 then 4717 else 4673)) else (if a ≤ 109 then (if a ≤ 108 then 2778 else 4588) else 0))) else
        (if a ≤ 119 then
          (if a ≤ 115 then (if a ≤ 113 then (if a ≤ 112 then 0 else 4425) else (if a ≤ 114 then 0 else 4348)) else (if a ≤ 117 then (if a ≤ 116 then 4311 else 0) else (if a ≤ 118 then 4238 else 4202))) else
          (if a ≤ 123 then (if a ≤ 121 then 0 else (if a ≤ 122 then 4099 else 2033)) else (if a ≤ 125 then (if a ≤ 124 then 4033 else 8000) else (if a ≤ 126 then 7937 else 7875))))))) else
  (if a ≤ 191 then
    (if a ≤ 159 then
      (if a ≤ 143 then
        (if a ≤ 135 then
          (if a ≤ 131 then (if a ≤ 129 then (if a ≤ 128 then 7813 else 7752) else (if a ≤ 130 then 7693 else 7634)) else (if a ≤ 133 then (if a ≤ 132 then 7576 else 7519) else (if a ≤ 134 then 7463 else 7408))) else
          (if a ≤ 139 then (if a ≤ 137 then (if a ≤ 136 then 7353 else 7300) else (if a ≤ 138 then 7247 else 7195)) else (if a ≤ 141 then (if a ≤ 140 then 7143 else 7093) else (if a ≤ 142 then 7043 else 6994)))) else
        (if a ≤ 151 then
          (if a ≤ 147 then (if a ≤ 145 then (if a ≤ 144 then 6945 else 6897) else (if a ≤ 146 then 6850 else 6803)) else (if a ≤ 149 then (if a ≤ 148 then 6757 else 6712) else (if a ≤ 150 then 8889 else 6623))) else
          (if a ≤ 155 then (if a ≤ 153 then (if a ≤ 152 then 6579 else 6536) else (if a ≤ 154 then 6494 else 6452)) else (if a ≤ 157 then (if a ≤ 156 then 9402 else 6370) else (if a ≤ 158 then 6330 else 6290))))) else
      (if a ≤ 175 then
        (if a ≤ 167 then
          (if a ≤ 163 then (if a ≤ 161 then (if a ≤ 160 then 6250 else 6212) else (if a ≤ 162 then 8231 else 6135)) else (if a ≤ 165 then (if a ≤ 164 then 6098 else 8298) else (if a ≤ 166 then 6025 else 5989))) else
          (if a ≤ 171 then (if a ≤ 169 then (if a ≤ 168 then 11905 else 5918) else (if a ≤ 170 then 5883 else 5848)) else (if a ≤ 173 then (if a ≤ 172 then 5814 else 5781) else (if a ≤ 174 then 14040 else 7556)))) else
        (if a ≤ 183 then
          (if a ≤ 179 then (if a ≤ 177 then (if a ≤ 176 then 5682 else 5650) else (if a ≤ 178 then 5618 else 5587)) else (if a ≤ 181 then (if a ≤ 180 then 11112 else 5525) else (if a ≤ 182 then 10990 else 5465))) else
          (if a ≤ 187 then (if a ≤ 185 then (if a ≤ 184 then 5435 else 5406) else (if a ≤ 186 then 8065 else 5348)) else (if a ≤ 189 then (if a ≤ 188 then 5320 else 6996) else (if a ≤ 190 then 6411 else 5236)))))) else
    (if a ≤ 223 then
      (if a ≤ 207 then
        (if a ≤ 199 then
          (if a ≤ 195 then (if a ≤ 193 then (if a ≤ 192 then 7813 else 5182) else (if a ≤ 194 then 5155 else 7693)) else (if a ≤ 197 then (if a ≤ 196 then 10205 else 5077) else (if a ≤ 198 then 10102 else 5026))) else
          (if a ≤ 203 then (if a ≤ 201 then (if a ≤ 200 then 10417 else 4976) else (if a ≤ 202 then 4951 else 4927)) else (if a ≤ 205 then (if a ≤ 204 then 14895 else 4879) else (if a ≤ 206 then 4855 else 4831)))) else
        (if a ≤ 215 then
          (if a ≤ 211 then (if a ≤ 209 then (if a ≤ 208 then 8133 else 4785) else (if a ≤ 210 then 6876 else 4740)) else (if a ≤ 213 then (if a ≤ 212 then 4717 else 4695) else (if a ≤ 214 then 4673 else 4652))) else
          (if a ≤ 219 then (if a ≤ 217 then (if a ≤ 216 then 6945 else 4609) else (if a ≤ 218 then 4588 else 4567)) else (if a ≤ 221 then (if a ≤ 220 then 9091 else 4525) else (if a ≤ 222 then 9010 else 4485))))) else
      (if a ≤ 239 then
        (if a ≤ 231 then
          (if a ≤ 227 then (if a ≤ 225 then (if a ≤ 224 then 8929 else 4445) else (if a ≤ 226 then 4425 else 4406)) else (if a ≤ 229 then (if a ≤ 228 then 11696 else 4367) else (if a ≤ 230 then 4348 else 4330))) else
          (if a ≤ 235 then (if a ≤ 233 then (if a ≤ 232 then 4311 else 4292) else (if a ≤ 234 then 8548 else 4256)) else (if a ≤ 237 then (if a ≤ 236 then 4238 else 4220) else (if a ≤ 238 then 4202 else 4185)))) else
        (if a ≤ 247 then
          (if a ≤ 243 then (if a ≤ 241 then (if a ≤ 240 then 8334 else 4150) else (if a ≤ 242 then 8265 else 4116)) else (if a ≤ 245 then (if a ≤ 244 then 4099 else 4082) else (if a ≤ 246 then 6098 else 4049))) else
          (if a ≤ 251 then (if a ≤ 249 then (if a ≤ 248 then 4033 else 4017) else (if a ≤ 250 then 4000 else 3985)) else (if a ≤ 253 then (if a ≤ 252 then 3969 else 3953) else (if a ≤ 254 then 3938 else 3922))))))))

private theorem cert248 : BlockCertificate 248 255 1000000 weight248 := by decide +kernel

theorem window_248_255 : CheckedRange 248 255 := checked_range_of_weights weight248 cert248

end Erdos542Packing
