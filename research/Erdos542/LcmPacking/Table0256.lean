module
public import Blocks

public section
open Finset
namespace Erdos542Packing
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def weight256 (a : ℕ) : ℕ :=
  (if a ≤ 128 then
  (if a ≤ 64 then
    (if a ≤ 32 then
      0 else
      (if a ≤ 48 then
        (if a ≤ 40 then
          (if a ≤ 36 then 0 else (if a ≤ 38 then (if a ≤ 37 then 0 else 439) else 0)) else
          0) else
        (if a ≤ 56 then
          (if a ≤ 52 then 0 else (if a ≤ 54 then (if a ≤ 53 then 3145 else 0) else 0)) else
          (if a ≤ 60 then (if a ≤ 58 then (if a ≤ 57 then 4116 else 2546) else (if a ≤ 59 then 2825 else 0)) else (if a ≤ 62 then (if a ≤ 61 then 2733 else 2381) else 0))))) else
    (if a ≤ 96 then
      (if a ≤ 80 then
        (if a ≤ 72 then
          (if a ≤ 68 then (if a ≤ 66 then (if a ≤ 65 then 214 else 0) else (if a ≤ 67 then 2488 else 0)) else (if a ≤ 70 then (if a ≤ 69 then 2416 else 0) else (if a ≤ 71 then 2348 else 0))) else
          (if a ≤ 76 then (if a ≤ 74 then (if a ≤ 73 then 2284 else 5856) else 0) else (if a ≤ 78 then 0 else (if a ≤ 79 then 2110 else 0)))) else
        (if a ≤ 88 then
          (if a ≤ 84 then (if a ≤ 82 then 0 else (if a ≤ 83 then 2009 else 0)) else (if a ≤ 86 then (if a ≤ 85 then 0 else 5814) else (if a ≤ 87 then 5419 else 5682))) else
          (if a ≤ 92 then (if a ≤ 90 then (if a ≤ 89 then 5618 else 0) else (if a ≤ 91 then 0 else 5435)) else (if a ≤ 94 then (if a ≤ 93 then 5070 else 5320) else (if a ≤ 95 then 0 else 2605))))) else
      (if a ≤ 112 then
        (if a ≤ 104 then
          (if a ≤ 100 then (if a ≤ 98 then (if a ≤ 97 then 5155 else 0) else (if a ≤ 99 then 2526 else 0)) else (if a ≤ 102 then (if a ≤ 101 then 4951 else 7542) else (if a ≤ 103 then 4855 else 4808))) else
          (if a ≤ 108 then (if a ≤ 106 then (if a ≤ 105 then 0 else 4717) else (if a ≤ 107 then 4673 else 2216)) else (if a ≤ 110 then (if a ≤ 109 then 4588 else 5301) else (if a ≤ 111 then 4505 else 2158)))) else
        (if a ≤ 120 then
          (if a ≤ 116 then (if a ≤ 114 then (if a ≤ 113 then 4425 else 2193) else (if a ≤ 115 then 4348 else 4311)) else (if a ≤ 118 then (if a ≤ 117 then 4274 else 4238) else (if a ≤ 119 then 4202 else 0))) else
          (if a ≤ 124 then (if a ≤ 122 then (if a ≤ 121 then 0 else 4099) else (if a ≤ 123 then 0 else 4033)) else (if a ≤ 126 then (if a ≤ 125 then 4427 else 4909) else (if a ≤ 127 then 3938 else 3907))))))) else
  (if a ≤ 192 then
    (if a ≤ 160 then
      (if a ≤ 144 then
        (if a ≤ 136 then
          (if a ≤ 132 then (if a ≤ 130 then (if a ≤ 129 then 7752 else 7693) else (if a ≤ 131 then 7634 else 7576)) else (if a ≤ 134 then (if a ≤ 133 then 7519 else 7463) else (if a ≤ 135 then 7408 else 7353))) else
          (if a ≤ 140 then (if a ≤ 138 then (if a ≤ 137 then 7300 else 7247) else (if a ≤ 139 then 7195 else 7143)) else (if a ≤ 142 then (if a ≤ 141 then 7093 else 7043) else (if a ≤ 143 then 6994 else 6945)))) else
        (if a ≤ 152 then
          (if a ≤ 148 then (if a ≤ 146 then (if a ≤ 145 then 6897 else 6850) else (if a ≤ 147 then 6803 else 6757)) else (if a ≤ 150 then (if a ≤ 149 then 6712 else 8889) else (if a ≤ 151 then 6623 else 6579))) else
          (if a ≤ 156 then (if a ≤ 154 then (if a ≤ 153 then 6536 else 6497) else (if a ≤ 155 then 6452 else 9616)) else (if a ≤ 158 then (if a ≤ 157 then 6370 else 6330) else (if a ≤ 159 then 6290 else 6250))))) else
      (if a ≤ 176 then
        (if a ≤ 168 then
          (if a ≤ 164 then (if a ≤ 162 then (if a ≤ 161 then 6212 else 9260) else (if a ≤ 163 then 6135 else 6098)) else (if a ≤ 166 then (if a ≤ 165 then 6136 else 6025) else (if a ≤ 167 then 5989 else 8929))) else
          (if a ≤ 172 then (if a ≤ 170 then (if a ≤ 169 then 5918 else 7844) else (if a ≤ 171 then 5848 else 5814)) else (if a ≤ 174 then (if a ≤ 173 then 5781 else 6076) else (if a ≤ 175 then 7824 else 5682)))) else
        (if a ≤ 184 then
          (if a ≤ 180 then (if a ≤ 178 then (if a ≤ 177 then 5650 else 5618) else (if a ≤ 179 then 5587 else 11112)) else (if a ≤ 182 then (if a ≤ 181 then 5525 else 10990) else (if a ≤ 183 then 5465 else 5435))) else
          (if a ≤ 188 then (if a ≤ 186 then (if a ≤ 185 then 5406 else 5684) else (if a ≤ 187 then 5348 else 5320)) else (if a ≤ 190 then (if a ≤ 189 then 6996 else 10527) else (if a ≤ 191 then 5236 else 7813)))))) else
    (if a ≤ 224 then
      (if a ≤ 208 then
        (if a ≤ 200 then
          (if a ≤ 196 then (if a ≤ 194 then (if a ≤ 193 then 5182 else 5155) else (if a ≤ 195 then 7479 else 10205)) else (if a ≤ 198 then (if a ≤ 197 then 5077 else 7576) else (if a ≤ 199 then 5026 else 10417))) else
          (if a ≤ 204 then (if a ≤ 202 then (if a ≤ 201 then 4976 else 4951) else (if a ≤ 203 then 4927 else 7353)) else (if a ≤ 206 then (if a ≤ 205 then 4879 else 4855) else (if a ≤ 207 then 4831 else 4808)))) else
        (if a ≤ 216 then
          (if a ≤ 212 then (if a ≤ 210 then (if a ≤ 209 then 4785 else 9524) else (if a ≤ 211 then 4740 else 4717)) else (if a ≤ 214 then (if a ≤ 213 then 4695 else 4673) else (if a ≤ 215 then 4652 else 7044))) else
          (if a ≤ 220 then (if a ≤ 218 then (if a ≤ 217 then 4609 else 4588) else (if a ≤ 219 then 4567 else 6747)) else (if a ≤ 222 then (if a ≤ 221 then 4525 else 4505) else (if a ≤ 223 then 4485 else 6771))))) else
      (if a ≤ 240 then
        (if a ≤ 232 then
          (if a ≤ 228 then (if a ≤ 226 then (if a ≤ 225 then 4445 else 4425) else (if a ≤ 227 then 4406 else 6579)) else (if a ≤ 230 then (if a ≤ 229 then 4367 else 4348) else (if a ≤ 231 then 6491 else 4311))) else
          (if a ≤ 236 then (if a ≤ 234 then (if a ≤ 233 then 4292 else 4274) else (if a ≤ 235 then 4256 else 4238)) else (if a ≤ 238 then (if a ≤ 237 then 4220 else 4202) else (if a ≤ 239 then 4185 else 8334)))) else
        (if a ≤ 248 then
          (if a ≤ 244 then (if a ≤ 242 then (if a ≤ 241 then 4150 else 8265) else (if a ≤ 243 then 4116 else 4099)) else (if a ≤ 246 then (if a ≤ 245 then 4082 else 13415) else (if a ≤ 247 then 4049 else 4033))) else
          (if a ≤ 252 then (if a ≤ 250 then (if a ≤ 249 then 4017 else 4000) else (if a ≤ 251 then 3985 else 3969)) else (if a ≤ 254 then (if a ≤ 253 then 3953 else 3938) else (if a ≤ 255 then 3922 else 3907))))))))

private theorem cert256 : BlockCertificate 256 256 1000000 weight256 := by decide +kernel

theorem window_256_256 : CheckedRange 256 256 := checked_range_of_weights weight256 cert256

end Erdos542Packing
