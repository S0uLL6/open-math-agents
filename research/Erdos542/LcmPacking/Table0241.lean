module
public import Blocks

public section
open Finset
namespace Erdos542Packing
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def weight241 (a : ℕ) : ℕ :=
  (if a ≤ 123 then
  (if a ≤ 61 then
    (if a ≤ 30 then
      (if a ≤ 15 then
        0 else
        (if a ≤ 23 then
          (if a ≤ 19 then 0 else (if a ≤ 21 then 0 else (if a ≤ 22 then 0 else 3210))) else
          0)) else
      (if a ≤ 46 then
        (if a ≤ 38 then
          (if a ≤ 34 then (if a ≤ 32 then (if a ≤ 31 then 2381 else 0) else 0) else 0) else
          0) else
        (if a ≤ 54 then
          (if a ≤ 50 then 0 else (if a ≤ 52 then (if a ≤ 51 then 3268 else 214) else (if a ≤ 53 then 3145 else 0))) else
          (if a ≤ 58 then (if a ≤ 56 then (if a ≤ 55 then 2129 else 0) else (if a ≤ 57 then 0 else 2546)) else (if a ≤ 60 then (if a ≤ 59 then 2825 else 0) else 2733))))) else
    (if a ≤ 92 then
      (if a ≤ 77 then
        (if a ≤ 69 then
          (if a ≤ 65 then 0 else (if a ≤ 67 then (if a ≤ 66 then 0 else 2488) else (if a ≤ 68 then 1823 else 2416))) else
          (if a ≤ 73 then (if a ≤ 71 then (if a ≤ 70 then 4350 else 2348) else (if a ≤ 72 then 0 else 2284)) else (if a ≤ 75 then (if a ≤ 74 then 2253 else 0) else 0))) else
        (if a ≤ 85 then
          (if a ≤ 81 then (if a ≤ 79 then (if a ≤ 78 then 0 else 2110) else 0) else (if a ≤ 83 then (if a ≤ 82 then 6098 else 6025) else (if a ≤ 84 then 2877 else 0))) else
          (if a ≤ 89 then (if a ≤ 87 then (if a ≤ 86 then 5814 else 5419) else (if a ≤ 88 then 0 else 5618)) else (if a ≤ 91 then 0 else 5435)))) else
      (if a ≤ 108 then
        (if a ≤ 100 then
          (if a ≤ 96 then (if a ≤ 94 then (if a ≤ 93 then 2689 else 5320) else (if a ≤ 95 then 8165 else 0)) else (if a ≤ 98 then (if a ≤ 97 then 5155 else 0) else 0)) else
          (if a ≤ 104 then (if a ≤ 102 then (if a ≤ 101 then 4951 else 0) else (if a ≤ 103 then 4855 else 0)) else (if a ≤ 106 then (if a ≤ 105 then 4524 else 4717) else (if a ≤ 107 then 4673 else 2778)))) else
        (if a ≤ 116 then
          (if a ≤ 112 then (if a ≤ 110 then (if a ≤ 109 then 4588 else 0) else (if a ≤ 111 then 8109 else 0)) else (if a ≤ 114 then (if a ≤ 113 then 4425 else 0) else (if a ≤ 115 then 4348 else 4311))) else
          (if a ≤ 120 then (if a ≤ 118 then (if a ≤ 117 then 4274 else 4238) else 0) else (if a ≤ 122 then (if a ≤ 121 then 8265 else 8197) else 8131)))))) else
  (if a ≤ 185 then
    (if a ≤ 154 then
      (if a ≤ 139 then
        (if a ≤ 131 then
          (if a ≤ 127 then (if a ≤ 125 then (if a ≤ 124 then 8065 else 8000) else (if a ≤ 126 then 7937 else 7875)) else (if a ≤ 129 then (if a ≤ 128 then 7813 else 7752) else (if a ≤ 130 then 7693 else 7634))) else
          (if a ≤ 135 then (if a ≤ 133 then (if a ≤ 132 then 7576 else 7519) else (if a ≤ 134 then 7463 else 7408)) else (if a ≤ 137 then (if a ≤ 136 then 7353 else 7300) else (if a ≤ 138 then 7247 else 7195)))) else
        (if a ≤ 147 then
          (if a ≤ 143 then (if a ≤ 141 then (if a ≤ 140 then 7143 else 7093) else (if a ≤ 142 then 7043 else 6994)) else (if a ≤ 145 then (if a ≤ 144 then 7320 else 6897) else (if a ≤ 146 then 6850 else 6803))) else
          (if a ≤ 151 then (if a ≤ 149 then (if a ≤ 148 then 6757 else 6712) else (if a ≤ 150 then 8889 else 6623)) else (if a ≤ 153 then (if a ≤ 152 then 6579 else 6536) else 6494)))) else
      (if a ≤ 170 then
        (if a ≤ 162 then
          (if a ≤ 158 then (if a ≤ 156 then (if a ≤ 155 then 6452 else 9402) else (if a ≤ 157 then 6370 else 6330)) else (if a ≤ 160 then (if a ≤ 159 then 6290 else 6250) else (if a ≤ 161 then 6212 else 12346))) else
          (if a ≤ 166 then (if a ≤ 164 then (if a ≤ 163 then 6135 else 6098) else (if a ≤ 165 then 6133 else 6025)) else (if a ≤ 168 then (if a ≤ 167 then 5989 else 9028) else (if a ≤ 169 then 5918 else 11765)))) else
        (if a ≤ 178 then
          (if a ≤ 174 then (if a ≤ 172 then (if a ≤ 171 then 5848 else 5814) else (if a ≤ 173 then 5781 else 6076)) else (if a ≤ 176 then (if a ≤ 175 then 7556 else 11364) else (if a ≤ 177 then 5650 else 5618))) else
          (if a ≤ 182 then (if a ≤ 180 then (if a ≤ 179 then 5587 else 11112) else (if a ≤ 181 then 5525 else 10990)) else (if a ≤ 184 then (if a ≤ 183 then 5465 else 5435) else 5406))))) else
    (if a ≤ 216 then
      (if a ≤ 201 then
        (if a ≤ 193 then
          (if a ≤ 189 then (if a ≤ 187 then (if a ≤ 186 then 8065 else 5348) else (if a ≤ 188 then 5320 else 7937)) else (if a ≤ 191 then (if a ≤ 190 then 8041 else 5236) else (if a ≤ 192 then 10417 else 5182))) else
          (if a ≤ 197 then (if a ≤ 195 then (if a ≤ 194 then 5155 else 7693) else (if a ≤ 196 then 13606 else 5077)) else (if a ≤ 199 then (if a ≤ 198 then 10102 else 5026) else (if a ≤ 200 then 11112 else 4976)))) else
        (if a ≤ 209 then
          (if a ≤ 205 then (if a ≤ 203 then (if a ≤ 202 then 4951 else 4927) else (if a ≤ 204 then 9804 else 4879)) else (if a ≤ 207 then (if a ≤ 206 then 4855 else 4831) else (if a ≤ 208 then 9616 else 4785))) else
          (if a ≤ 213 then (if a ≤ 211 then (if a ≤ 210 then 5000 else 4740) else (if a ≤ 212 then 4717 else 4695)) else (if a ≤ 215 then (if a ≤ 214 then 4673 else 4652) else 6570)))) else
      (if a ≤ 232 then
        (if a ≤ 224 then
          (if a ≤ 220 then (if a ≤ 218 then (if a ≤ 217 then 4609 else 4588) else (if a ≤ 219 then 4567 else 9921)) else (if a ≤ 222 then (if a ≤ 221 then 4525 else 4505) else (if a ≤ 223 then 4485 else 8929))) else
          (if a ≤ 228 then (if a ≤ 226 then (if a ≤ 225 then 4445 else 4425) else (if a ≤ 227 then 4406 else 11696)) else (if a ≤ 230 then (if a ≤ 229 then 4367 else 4348) else (if a ≤ 231 then 6494 else 4311)))) else
        (if a ≤ 240 then
          (if a ≤ 236 then (if a ≤ 234 then (if a ≤ 233 then 4292 else 4274) else (if a ≤ 235 then 4256 else 4238)) else (if a ≤ 238 then (if a ≤ 237 then 4220 else 8404) else (if a ≤ 239 then 4185 else 8334))) else
          (if a ≤ 244 then (if a ≤ 242 then (if a ≤ 241 then 4150 else 4133) else (if a ≤ 243 then 4116 else 4099)) else (if a ≤ 246 then (if a ≤ 245 then 4082 else 4066) else 4049)))))))

private theorem cert241 : BlockCertificate 241 247 1000000 weight241 := by decide +kernel

theorem window_241_247 : CheckedRange 241 247 := checked_range_of_weights weight241 cert241

end Erdos542Packing
