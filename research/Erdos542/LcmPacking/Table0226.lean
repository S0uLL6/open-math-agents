module
public import Blocks

public section
open Finset
namespace Erdos542Packing
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def weight226 (a : ℕ) : ℕ :=
  (if a ≤ 116 then
  (if a ≤ 58 then
    (if a ≤ 29 then
      0 else
      (if a ≤ 44 then
        0 else
        (if a ≤ 51 then
          (if a ≤ 48 then (if a ≤ 46 then (if a ≤ 45 then 0 else 3210) else (if a ≤ 47 then 3547 else 0)) else (if a ≤ 50 then (if a ≤ 49 then 0 else 1112) else 4600)) else
          (if a ≤ 55 then (if a ≤ 53 then (if a ≤ 52 then 0 else 3145) else 0) else (if a ≤ 57 then (if a ≤ 56 then 0 else 2924) else 0))))) else
    (if a ≤ 87 then
      (if a ≤ 73 then
        (if a ≤ 66 then
          (if a ≤ 62 then (if a ≤ 60 then (if a ≤ 59 then 2825 else 0) else (if a ≤ 61 then 2733 else 2381)) else (if a ≤ 64 then 0 else (if a ≤ 65 then 0 else 3536))) else
          (if a ≤ 70 then (if a ≤ 68 then (if a ≤ 67 then 2488 else 0) else (if a ≤ 69 then 2002 else 0)) else (if a ≤ 72 then (if a ≤ 71 then 2348 else 0) else 2284))) else
        (if a ≤ 80 then
          (if a ≤ 77 then (if a ≤ 75 then 0 else (if a ≤ 76 then 6579 else 0)) else (if a ≤ 79 then (if a ≤ 78 then 3206 else 6330) else 0)) else
          (if a ≤ 84 then (if a ≤ 82 then (if a ≤ 81 then 653 else 6098) else (if a ≤ 83 then 6025 else 2977)) else (if a ≤ 86 then (if a ≤ 85 then 0 else 5814) else 0)))) else
      (if a ≤ 102 then
        (if a ≤ 95 then
          (if a ≤ 91 then (if a ≤ 89 then (if a ≤ 88 then 3746 else 5618) else (if a ≤ 90 then 0 else 5220)) else (if a ≤ 93 then (if a ≤ 92 then 5435 else 0) else (if a ≤ 94 then 5320 else 5264))) else
          (if a ≤ 99 then (if a ≤ 97 then (if a ≤ 96 then 2605 else 5155) else (if a ≤ 98 then 0 else 5051)) else (if a ≤ 101 then (if a ≤ 100 then 5000 else 4951) else 0))) else
        (if a ≤ 109 then
          (if a ≤ 106 then (if a ≤ 104 then (if a ≤ 103 then 4855 else 4808) else (if a ≤ 105 then 0 else 4717)) else (if a ≤ 108 then (if a ≤ 107 then 4673 else 0) else 4588)) else
          (if a ≤ 113 then (if a ≤ 111 then 0 else (if a ≤ 112 then 0 else 4425)) else (if a ≤ 115 then (if a ≤ 114 then 8772 else 8696) else 8621)))))) else
  (if a ≤ 175 then
    (if a ≤ 146 then
      (if a ≤ 131 then
        (if a ≤ 124 then
          (if a ≤ 120 then (if a ≤ 118 then (if a ≤ 117 then 8548 else 8475) else (if a ≤ 119 then 8404 else 8334)) else (if a ≤ 122 then (if a ≤ 121 then 8265 else 8197) else (if a ≤ 123 then 8131 else 8065))) else
          (if a ≤ 128 then (if a ≤ 126 then (if a ≤ 125 then 8000 else 7937) else (if a ≤ 127 then 7875 else 7813)) else (if a ≤ 130 then (if a ≤ 129 then 7752 else 10257) else 7634))) else
        (if a ≤ 139 then
          (if a ≤ 135 then (if a ≤ 133 then (if a ≤ 132 then 7576 else 7519) else (if a ≤ 134 then 7463 else 7408)) else (if a ≤ 137 then (if a ≤ 136 then 7353 else 7300) else (if a ≤ 138 then 7661 else 7195))) else
          (if a ≤ 143 then (if a ≤ 141 then (if a ≤ 140 then 7143 else 7093) else (if a ≤ 142 then 7043 else 6994)) else (if a ≤ 145 then (if a ≤ 144 then 10417 else 6897) else 6850)))) else
      (if a ≤ 161 then
        (if a ≤ 154 then
          (if a ≤ 150 then (if a ≤ 148 then (if a ≤ 147 then 10205 else 6757) else (if a ≤ 149 then 6712 else 8889)) else (if a ≤ 152 then (if a ≤ 151 then 6623 else 6579) else (if a ≤ 153 then 6536 else 12988))) else
          (if a ≤ 158 then (if a ≤ 156 then (if a ≤ 155 then 6452 else 9616) else (if a ≤ 157 then 6370 else 6330)) else (if a ≤ 160 then (if a ≤ 159 then 6290 else 12500) else 6212))) else
        (if a ≤ 168 then
          (if a ≤ 165 then (if a ≤ 163 then (if a ≤ 162 then 11694 else 6135) else (if a ≤ 164 then 6098 else 9091)) else (if a ≤ 167 then (if a ≤ 166 then 6025 else 5989) else 8929)) else
          (if a ≤ 172 then (if a ≤ 170 then (if a ≤ 169 then 5918 else 11765) else (if a ≤ 171 then 5848 else 5814)) else (if a ≤ 174 then (if a ≤ 173 then 5781 else 14040) else 7556))))) else
    (if a ≤ 204 then
      (if a ≤ 190 then
        (if a ≤ 183 then
          (if a ≤ 179 then (if a ≤ 177 then (if a ≤ 176 then 7618 else 5650) else (if a ≤ 178 then 5618 else 5587)) else (if a ≤ 181 then (if a ≤ 180 then 11112 else 5525) else (if a ≤ 182 then 5770 else 5465))) else
          (if a ≤ 187 then (if a ≤ 185 then (if a ≤ 184 then 5435 else 5406) else (if a ≤ 186 then 10753 else 5348)) else (if a ≤ 189 then (if a ≤ 188 then 5320 else 7937) else 5264))) else
        (if a ≤ 197 then
          (if a ≤ 194 then (if a ≤ 192 then (if a ≤ 191 then 5236 else 7813) else (if a ≤ 193 then 5182 else 5155)) else (if a ≤ 196 then (if a ≤ 195 then 5129 else 10205) else 5077)) else
          (if a ≤ 201 then (if a ≤ 199 then (if a ≤ 198 then 5051 else 5026) else (if a ≤ 200 then 5000 else 4976)) else (if a ≤ 203 then (if a ≤ 202 then 4951 else 4927) else 10295)))) else
      (if a ≤ 219 then
        (if a ≤ 212 then
          (if a ≤ 208 then (if a ≤ 206 then (if a ≤ 205 then 4879 else 4855) else (if a ≤ 207 then 4831 else 4808)) else (if a ≤ 210 then (if a ≤ 209 then 4785 else 13874) else (if a ≤ 211 then 4740 else 4717))) else
          (if a ≤ 216 then (if a ≤ 214 then (if a ≤ 213 then 4695 else 4673) else (if a ≤ 215 then 4652 else 9348)) else (if a ≤ 218 then (if a ≤ 217 then 4609 else 4588) else 4567))) else
        (if a ≤ 226 then
          (if a ≤ 223 then (if a ≤ 221 then (if a ≤ 220 then 9091 else 4525) else (if a ≤ 222 then 14865 else 4485)) else (if a ≤ 225 then (if a ≤ 224 then 8929 else 4445) else 4425)) else
          (if a ≤ 230 then (if a ≤ 228 then (if a ≤ 227 then 4406 else 4386) else (if a ≤ 229 then 4367 else 4348)) else (if a ≤ 232 then (if a ≤ 231 then 4330 else 4311) else 4292)))))))

private theorem cert226 : BlockCertificate 226 233 1000000 weight226 := by decide +kernel

theorem window_226_233 : CheckedRange 226 233 := checked_range_of_weights weight226 cert226

end Erdos542Packing
