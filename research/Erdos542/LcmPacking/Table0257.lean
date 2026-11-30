module
public import Blocks

public section
namespace Erdos542Packing
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def weight257 (a : ℕ) : ℕ :=
  (if a ≤ 131 then
  (if a ≤ 65 then
    (if a ≤ 32 then
      0 else
      (if a ≤ 49 then
        (if a ≤ 41 then
          (if a ≤ 37 then
            0 else
            (if a ≤ 39 then (if a ≤ 38 then 439 else 0) else 0)) else
          0) else
        (if a ≤ 57 then
          (if a ≤ 53 then (if a ≤ 51 then 0 else (if a ≤ 52 then 0 else 3145)) else (if a ≤ 55 then 0 else (if a ≤ 56 then 0 else 4116))) else
          (if a ≤ 61 then (if a ≤ 59 then (if a ≤ 58 then 2546 else 2825) else (if a ≤ 60 then 0 else 2733)) else (if a ≤ 63 then (if a ≤ 62 then 2381 else 0) else (if a ≤ 64 then 0 else 214)))))) else
    (if a ≤ 98 then
      (if a ≤ 82 then
        (if a ≤ 74 then
          (if a ≤ 70 then
            (if a ≤ 68 then (if a ≤ 67 then (if a ≤ 66 then 0 else 2488) else 0) else (if a ≤ 69 then 2416 else 0)) else
            (if a ≤ 72 then (if a ≤ 71 then 2348 else 0) else (if a ≤ 73 then 2284 else 5856))) else
          (if a ≤ 78 then 0 else (if a ≤ 80 then (if a ≤ 79 then 2110 else 0) else 0))) else
        (if a ≤ 90 then
          (if a ≤ 86 then (if a ≤ 84 then (if a ≤ 83 then 2009 else 0) else (if a ≤ 85 then 0 else 5814)) else (if a ≤ 88 then (if a ≤ 87 then 5419 else 5682) else (if a ≤ 89 then 5618 else 0))) else
          (if a ≤ 94 then (if a ≤ 92 then (if a ≤ 91 then 0 else 5435) else (if a ≤ 93 then 5070 else 5320)) else (if a ≤ 96 then (if a ≤ 95 then 0 else 2605) else (if a ≤ 97 then 5155 else 0))))) else
      (if a ≤ 115 then
        (if a ≤ 107 then
          (if a ≤ 103 then
            (if a ≤ 101 then (if a ≤ 100 then (if a ≤ 99 then 2526 else 0) else 4951) else (if a ≤ 102 then 7542 else 4855)) else
            (if a ≤ 105 then (if a ≤ 104 then 4808 else 0) else (if a ≤ 106 then 4717 else 4673))) else
          (if a ≤ 111 then (if a ≤ 109 then (if a ≤ 108 then 2216 else 4588) else (if a ≤ 110 then 5301 else 4505)) else (if a ≤ 113 then (if a ≤ 112 then 2158 else 4425) else (if a ≤ 114 then 2193 else 4348)))) else
        (if a ≤ 123 then
          (if a ≤ 119 then (if a ≤ 117 then (if a ≤ 116 then 4311 else 4274) else (if a ≤ 118 then 4238 else 4202)) else (if a ≤ 121 then 0 else (if a ≤ 122 then 4099 else 0))) else
          (if a ≤ 127 then (if a ≤ 125 then (if a ≤ 124 then 4033 else 4427) else (if a ≤ 126 then 4909 else 3938)) else (if a ≤ 129 then (if a ≤ 128 then 3907 else 7752) else (if a ≤ 130 then 7693 else 7634))))))) else
  (if a ≤ 197 then
    (if a ≤ 164 then
      (if a ≤ 148 then
        (if a ≤ 140 then
          (if a ≤ 136 then
            (if a ≤ 134 then (if a ≤ 133 then (if a ≤ 132 then 7576 else 7519) else 7463) else (if a ≤ 135 then 7408 else 7353)) else
            (if a ≤ 138 then (if a ≤ 137 then 7300 else 7247) else (if a ≤ 139 then 7195 else 7143))) else
          (if a ≤ 144 then (if a ≤ 142 then (if a ≤ 141 then 7093 else 7043) else (if a ≤ 143 then 6994 else 6945)) else (if a ≤ 146 then (if a ≤ 145 then 6897 else 6850) else (if a ≤ 147 then 6803 else 6757)))) else
        (if a ≤ 156 then
          (if a ≤ 152 then (if a ≤ 150 then (if a ≤ 149 then 6712 else 8889) else (if a ≤ 151 then 6623 else 6579)) else (if a ≤ 154 then (if a ≤ 153 then 6536 else 6497) else (if a ≤ 155 then 6452 else 9616))) else
          (if a ≤ 160 then (if a ≤ 158 then (if a ≤ 157 then 6370 else 6330) else (if a ≤ 159 then 6290 else 6250)) else (if a ≤ 162 then (if a ≤ 161 then 6212 else 9260) else (if a ≤ 163 then 6135 else 6098))))) else
      (if a ≤ 181 then
        (if a ≤ 173 then
          (if a ≤ 169 then
            (if a ≤ 167 then (if a ≤ 166 then (if a ≤ 165 then 6136 else 6025) else 5989) else (if a ≤ 168 then 8929 else 5918)) else
            (if a ≤ 171 then (if a ≤ 170 then 7844 else 5848) else (if a ≤ 172 then 5814 else 5781))) else
          (if a ≤ 177 then (if a ≤ 175 then (if a ≤ 174 then 6076 else 7824) else (if a ≤ 176 then 5682 else 5650)) else (if a ≤ 179 then (if a ≤ 178 then 5618 else 5587) else (if a ≤ 180 then 11112 else 5525)))) else
        (if a ≤ 189 then
          (if a ≤ 185 then (if a ≤ 183 then (if a ≤ 182 then 10990 else 5465) else (if a ≤ 184 then 5435 else 5406)) else (if a ≤ 187 then (if a ≤ 186 then 5684 else 5348) else (if a ≤ 188 then 5320 else 6996))) else
          (if a ≤ 193 then (if a ≤ 191 then (if a ≤ 190 then 10527 else 5236) else (if a ≤ 192 then 7813 else 5182)) else (if a ≤ 195 then (if a ≤ 194 then 5155 else 7479) else (if a ≤ 196 then 10205 else 5077)))))) else
    (if a ≤ 230 then
      (if a ≤ 214 then
        (if a ≤ 206 then
          (if a ≤ 202 then
            (if a ≤ 200 then (if a ≤ 199 then (if a ≤ 198 then 7576 else 5026) else 10417) else (if a ≤ 201 then 4976 else 4951)) else
            (if a ≤ 204 then (if a ≤ 203 then 4927 else 7353) else (if a ≤ 205 then 4879 else 4855))) else
          (if a ≤ 210 then (if a ≤ 208 then (if a ≤ 207 then 4831 else 4808) else (if a ≤ 209 then 4785 else 9524)) else (if a ≤ 212 then (if a ≤ 211 then 4740 else 4717) else (if a ≤ 213 then 4695 else 4673)))) else
        (if a ≤ 222 then
          (if a ≤ 218 then (if a ≤ 216 then (if a ≤ 215 then 4652 else 7044) else (if a ≤ 217 then 4609 else 4588)) else (if a ≤ 220 then (if a ≤ 219 then 4567 else 6747) else (if a ≤ 221 then 4525 else 4505))) else
          (if a ≤ 226 then (if a ≤ 224 then (if a ≤ 223 then 4485 else 6771) else (if a ≤ 225 then 4445 else 4425)) else (if a ≤ 228 then (if a ≤ 227 then 4406 else 6579) else (if a ≤ 229 then 4367 else 4348))))) else
      (if a ≤ 247 then
        (if a ≤ 239 then
          (if a ≤ 235 then
            (if a ≤ 233 then (if a ≤ 232 then (if a ≤ 231 then 6491 else 4311) else 4292) else (if a ≤ 234 then 4274 else 4256)) else
            (if a ≤ 237 then (if a ≤ 236 then 4238 else 4220) else (if a ≤ 238 then 4202 else 4185))) else
          (if a ≤ 243 then (if a ≤ 241 then (if a ≤ 240 then 8334 else 4150) else (if a ≤ 242 then 8265 else 4116)) else (if a ≤ 245 then (if a ≤ 244 then 4099 else 4082) else (if a ≤ 246 then 13415 else 4049)))) else
        (if a ≤ 255 then
          (if a ≤ 251 then (if a ≤ 249 then (if a ≤ 248 then 4033 else 4017) else (if a ≤ 250 then 4000 else 3985)) else (if a ≤ 253 then (if a ≤ 252 then 3969 else 3953) else (if a ≤ 254 then 3938 else 3922))) else
          (if a ≤ 259 then (if a ≤ 257 then (if a ≤ 256 then 3907 else 3892) else (if a ≤ 258 then 3876 else 3862)) else (if a ≤ 261 then (if a ≤ 260 then 3847 else 3832) else (if a ≤ 262 then 3817 else 3803))))))))
private theorem cert257 : BlockCertificate 257 263 1000000 weight257 := by decide +kernel
private theorem range257 : CheckedRange 257 263 := checked_range_of_weights weight257 cert257

private def weight264 (a : ℕ) : ℕ :=
  (if a ≤ 135 then
  (if a ≤ 67 then
    (if a ≤ 33 then
      (if a ≤ 16 then
        0 else
        (if a ≤ 25 then
          (if a ≤ 21 then
            (if a ≤ 19 then (if a ≤ 18 then 0 else 1631) else 0) else
            0) else
          (if a ≤ 29 then 0 else (if a ≤ 31 then (if a ≤ 30 then 0 else 2381) else 0)))) else
      (if a ≤ 50 then
        (if a ≤ 42 then
          (if a ≤ 38 then
            0 else
            (if a ≤ 40 then 0 else (if a ≤ 41 then 5285 else 0))) else
          (if a ≤ 46 then 0 else (if a ≤ 48 then 0 else (if a ≤ 49 then 0 else 427)))) else
        (if a ≤ 59 then
          (if a ≤ 55 then
            (if a ≤ 53 then (if a ≤ 52 then (if a ≤ 51 then 4881 else 0) else 3145) else 0) else
            (if a ≤ 57 then 0 else (if a ≤ 58 then 2546 else 2825))) else
          (if a ≤ 63 then (if a ≤ 61 then (if a ≤ 60 then 0 else 2733) else 0) else (if a ≤ 65 then 0 else (if a ≤ 66 then 0 else 2488)))))) else
    (if a ≤ 101 then
      (if a ≤ 84 then
        (if a ≤ 76 then
          (if a ≤ 72 then
            (if a ≤ 70 then (if a ≤ 69 then (if a ≤ 68 then 0 else 2416) else 0) else (if a ≤ 71 then 2348 else 0)) else
            (if a ≤ 74 then (if a ≤ 73 then 2284 else 0) else (if a ≤ 75 then 2143 else 0))) else
          (if a ≤ 80 then (if a ≤ 78 then (if a ≤ 77 then 0 else 2992) else (if a ≤ 79 then 2110 else 0)) else (if a ≤ 82 then 0 else (if a ≤ 83 then 2009 else 0)))) else
        (if a ≤ 93 then
          (if a ≤ 89 then
            (if a ≤ 87 then (if a ≤ 86 then 0 else 1588) else (if a ≤ 88 then 0 else 5618)) else
            (if a ≤ 91 then (if a ≤ 90 then 2778 else 5495) else (if a ≤ 92 then 5435 else 2689))) else
          (if a ≤ 97 then (if a ≤ 95 then (if a ≤ 94 then 5320 else 0) else (if a ≤ 96 then 2605 else 5155)) else (if a ≤ 99 then (if a ≤ 98 then 5103 else 2526) else (if a ≤ 100 then 0 else 4951))))) else
      (if a ≤ 118 then
        (if a ≤ 110 then
          (if a ≤ 106 then
            (if a ≤ 104 then (if a ≤ 103 then (if a ≤ 102 then 2662 else 4855) else 4808) else (if a ≤ 105 then 2381 else 4717)) else
            (if a ≤ 108 then (if a ≤ 107 then 4673 else 0) else (if a ≤ 109 then 4588 else 394))) else
          (if a ≤ 114 then (if a ≤ 112 then (if a ≤ 111 then 4248 else 0) else (if a ≤ 113 then 4425 else 5117)) else (if a ≤ 116 then (if a ≤ 115 then 4348 else 4311) else (if a ≤ 117 then 0 else 4238)))) else
        (if a ≤ 127 then
          (if a ≤ 123 then
            (if a ≤ 121 then (if a ≤ 120 then (if a ≤ 119 then 4202 else 0) else 0) else (if a ≤ 122 then 4099 else 2033)) else
            (if a ≤ 125 then (if a ≤ 124 then 4033 else 0) else (if a ≤ 126 then 3265 else 3938))) else
          (if a ≤ 131 then (if a ≤ 129 then (if a ≤ 128 then 3907 else 6977) else (if a ≤ 130 then 3847 else 3817)) else (if a ≤ 133 then (if a ≤ 132 then 1894 else 7519) else (if a ≤ 134 then 7463 else 7408))))))) else
  (if a ≤ 203 then
    (if a ≤ 169 then
      (if a ≤ 152 then
        (if a ≤ 144 then
          (if a ≤ 140 then
            (if a ≤ 138 then (if a ≤ 137 then (if a ≤ 136 then 7353 else 7300) else 7247) else (if a ≤ 139 then 7195 else 7143)) else
            (if a ≤ 142 then (if a ≤ 141 then 7093 else 7043) else (if a ≤ 143 then 6994 else 6945))) else
          (if a ≤ 148 then (if a ≤ 146 then (if a ≤ 145 then 6897 else 6850) else (if a ≤ 147 then 6803 else 6757)) else (if a ≤ 150 then (if a ≤ 149 then 6712 else 6747) else (if a ≤ 151 then 6623 else 6579)))) else
        (if a ≤ 161 then
          (if a ≤ 157 then
            (if a ≤ 155 then (if a ≤ 154 then (if a ≤ 153 then 6536 else 6494) else 6452) else (if a ≤ 156 then 6411 else 6370)) else
            (if a ≤ 159 then (if a ≤ 158 then 6330 else 6290) else (if a ≤ 160 then 6250 else 6212))) else
          (if a ≤ 165 then (if a ≤ 163 then (if a ≤ 162 then 8231 else 6135) else (if a ≤ 164 then 6098 else 8319)) else (if a ≤ 167 then (if a ≤ 166 then 6025 else 5989) else (if a ≤ 168 then 8926 else 5918))))) else
      (if a ≤ 186 then
        (if a ≤ 178 then
          (if a ≤ 174 then
            (if a ≤ 172 then (if a ≤ 171 then (if a ≤ 170 then 7844 else 5848) else 5814) else (if a ≤ 173 then 5781 else 6076)) else
            (if a ≤ 176 then (if a ≤ 175 then 7824 else 5682) else (if a ≤ 177 then 5650 else 5618))) else
          (if a ≤ 182 then (if a ≤ 180 then (if a ≤ 179 then 5587 else 8334) else (if a ≤ 181 then 5525 else 5495)) else (if a ≤ 184 then (if a ≤ 183 then 5465 else 5435) else (if a ≤ 185 then 5406 else 8065)))) else
        (if a ≤ 195 then
          (if a ≤ 191 then
            (if a ≤ 189 then (if a ≤ 188 then (if a ≤ 187 then 5348 else 5320) else 6996) else (if a ≤ 190 then 10527 else 5236)) else
            (if a ≤ 193 then (if a ≤ 192 then 7813 else 5182) else (if a ≤ 194 then 5155 else 7693))) else
          (if a ≤ 199 then (if a ≤ 197 then (if a ≤ 196 then 5103 else 5077) else (if a ≤ 198 then 7576 else 5026)) else (if a ≤ 201 then (if a ≤ 200 then 10417 else 4976) else (if a ≤ 202 then 4951 else 4927)))))) else
    (if a ≤ 237 then
      (if a ≤ 220 then
        (if a ≤ 212 then
          (if a ≤ 208 then
            (if a ≤ 206 then (if a ≤ 205 then (if a ≤ 204 then 7353 else 4879) else 4855) else (if a ≤ 207 then 4831 else 4808)) else
            (if a ≤ 210 then (if a ≤ 209 then 4785 else 7143) else (if a ≤ 211 then 4740 else 4717))) else
          (if a ≤ 216 then (if a ≤ 214 then (if a ≤ 213 then 4695 else 4673) else (if a ≤ 215 then 4652 else 10289)) else (if a ≤ 218 then (if a ≤ 217 then 4609 else 4588) else (if a ≤ 219 then 4567 else 9470)))) else
        (if a ≤ 229 then
          (if a ≤ 225 then
            (if a ≤ 223 then (if a ≤ 222 then (if a ≤ 221 then 4525 else 6757) else 4485) else (if a ≤ 224 then 8932 else 4445)) else
            (if a ≤ 227 then (if a ≤ 226 then 4425 else 4406) else (if a ≤ 228 then 6579 else 4367))) else
          (if a ≤ 233 then (if a ≤ 231 then (if a ≤ 230 then 4348 else 6494) else (if a ≤ 232 then 4311 else 4292)) else (if a ≤ 235 then (if a ≤ 234 then 8548 else 4256) else (if a ≤ 236 then 4238 else 4220))))) else
      (if a ≤ 254 then
        (if a ≤ 246 then
          (if a ≤ 242 then
            (if a ≤ 240 then (if a ≤ 239 then (if a ≤ 238 then 4202 else 4185) else 8334) else (if a ≤ 241 then 4150 else 8265)) else
            (if a ≤ 244 then (if a ≤ 243 then 4116 else 4099) else (if a ≤ 245 then 4082 else 6098))) else
          (if a ≤ 250 then (if a ≤ 248 then (if a ≤ 247 then 4049 else 4033) else (if a ≤ 249 then 4017 else 8000)) else (if a ≤ 252 then (if a ≤ 251 then 3985 else 5613) else (if a ≤ 253 then 3953 else 3938)))) else
        (if a ≤ 263 then
          (if a ≤ 259 then
            (if a ≤ 257 then (if a ≤ 256 then (if a ≤ 255 then 3922 else 3907) else 3892) else (if a ≤ 258 then 5814 else 3862)) else
            (if a ≤ 261 then (if a ≤ 260 then 3847 else 3832) else (if a ≤ 262 then 3817 else 3803))) else
          (if a ≤ 267 then (if a ≤ 265 then (if a ≤ 264 then 5682 else 3774) else (if a ≤ 266 then 3760 else 3746)) else (if a ≤ 269 then (if a ≤ 268 then 3732 else 3718) else (if a ≤ 270 then 3704 else 3691))))))))
private theorem cert264 : BlockCertificate 264 271 1000000 weight264 := by decide +kernel
private theorem range264 : CheckedRange 264 271 := checked_range_of_weights weight264 cert264

private def weight272 (a : ℕ) : ℕ :=
  (if a ≤ 139 then
  (if a ≤ 69 then
    (if a ≤ 34 then
      (if a ≤ 17 then
        0 else
        (if a ≤ 26 then
          0 else
          (if a ≤ 30 then 0 else (if a ≤ 32 then 0 else (if a ≤ 33 then 0 else 2640))))) else
      (if a ≤ 52 then
        0 else
        (if a ≤ 61 then
          (if a ≤ 57 then
            0 else
            (if a ≤ 59 then (if a ≤ 58 then 2546 else 2825) else (if a ≤ 60 then 0 else 2733))) else
          (if a ≤ 65 then (if a ≤ 63 then (if a ≤ 62 then 2381 else 0) else 0) else (if a ≤ 67 then (if a ≤ 66 then 0 else 2488) else (if a ≤ 68 then 2451 else 2416)))))) else
    (if a ≤ 104 then
      (if a ≤ 87 then
        (if a ≤ 78 then
          (if a ≤ 74 then
            (if a ≤ 72 then (if a ≤ 71 then (if a ≤ 70 then 0 else 2348) else 0) else (if a ≤ 73 then 2284 else 1995)) else
            (if a ≤ 76 then (if a ≤ 75 then 0 else 1631) else 0)) else
          (if a ≤ 83 then
            (if a ≤ 81 then (if a ≤ 80 then (if a ≤ 79 then 2110 else 0) else 2146) else (if a ≤ 82 then 0 else 2009)) else
            (if a ≤ 85 then 0 else (if a ≤ 86 then 5039 else 1588)))) else
        (if a ≤ 96 then
          (if a ≤ 92 then
            (if a ≤ 90 then (if a ≤ 89 then (if a ≤ 88 then 0 else 1873) else 0) else (if a ≤ 91 then 5495 else 5435)) else
            (if a ≤ 94 then (if a ≤ 93 then 5070 else 5320) else (if a ≤ 95 then 5264 else 2605))) else
          (if a ≤ 100 then (if a ≤ 98 then (if a ≤ 97 then 5155 else 3657) else (if a ≤ 99 then 2526 else 0)) else (if a ≤ 102 then (if a ≤ 101 then 4951 else 4902) else (if a ≤ 103 then 4855 else 4808))))) else
      (if a ≤ 122 then
        (if a ≤ 113 then
          (if a ≤ 109 then
            (if a ≤ 107 then (if a ≤ 106 then (if a ≤ 105 then 0 else 4717) else 4673) else (if a ≤ 108 then 2315 else 4588)) else
            (if a ≤ 111 then (if a ≤ 110 then 2580 else 0) else (if a ≤ 112 then 2158 else 4425))) else
          (if a ≤ 118 then
            (if a ≤ 116 then (if a ≤ 115 then (if a ≤ 114 then 6748 else 4348) else 4311) else (if a ≤ 117 then 0 else 4238)) else
            (if a ≤ 120 then (if a ≤ 119 then 4202 else 0) else (if a ≤ 121 then 0 else 4099)))) else
        (if a ≤ 131 then
          (if a ≤ 127 then
            (if a ≤ 125 then (if a ≤ 124 then (if a ≤ 123 then 0 else 4033) else 0) else (if a ≤ 126 then 3770 else 3938)) else
            (if a ≤ 129 then (if a ≤ 128 then 3907 else 3876) else (if a ≤ 130 then 0 else 3817))) else
          (if a ≤ 135 then (if a ≤ 133 then 0 else (if a ≤ 134 then 3732 else 3704)) else (if a ≤ 137 then (if a ≤ 136 then 3677 else 7300) else (if a ≤ 138 then 7247 else 7195))))))) else
  (if a ≤ 209 then
    (if a ≤ 174 then
      (if a ≤ 157 then
        (if a ≤ 148 then
          (if a ≤ 144 then
            (if a ≤ 142 then (if a ≤ 141 then (if a ≤ 140 then 7143 else 7093) else 7043) else (if a ≤ 143 then 6994 else 6945)) else
            (if a ≤ 146 then (if a ≤ 145 then 6897 else 6850) else (if a ≤ 147 then 6803 else 6757))) else
          (if a ≤ 153 then
            (if a ≤ 151 then (if a ≤ 150 then (if a ≤ 149 then 6712 else 6667) else 6623) else (if a ≤ 152 then 6579 else 6536)) else
            (if a ≤ 155 then (if a ≤ 154 then 6494 else 6452) else (if a ≤ 156 then 6411 else 6370)))) else
        (if a ≤ 166 then
          (if a ≤ 162 then
            (if a ≤ 160 then (if a ≤ 159 then (if a ≤ 158 then 6330 else 6290) else 6250) else (if a ≤ 161 then 6212 else 6173)) else
            (if a ≤ 164 then (if a ≤ 163 then 6135 else 6098) else (if a ≤ 165 then 6133 else 6025))) else
          (if a ≤ 170 then (if a ≤ 168 then (if a ≤ 167 then 5989 else 8929) else (if a ≤ 169 then 5918 else 5883)) else (if a ≤ 172 then (if a ≤ 171 then 5848 else 5814) else (if a ≤ 173 then 5781 else 6076))))) else
      (if a ≤ 192 then
        (if a ≤ 183 then
          (if a ≤ 179 then
            (if a ≤ 177 then (if a ≤ 176 then (if a ≤ 175 then 7824 else 5682) else 5650) else (if a ≤ 178 then 5618 else 5587)) else
            (if a ≤ 181 then (if a ≤ 180 then 7408 else 5525) else (if a ≤ 182 then 5495 else 5465))) else
          (if a ≤ 188 then
            (if a ≤ 186 then (if a ≤ 185 then (if a ≤ 184 then 5435 else 5406) else 5684) else (if a ≤ 187 then 5348 else 5320)) else
            (if a ≤ 190 then (if a ≤ 189 then 7937 else 5264) else (if a ≤ 191 then 5236 else 7813)))) else
        (if a ≤ 201 then
          (if a ≤ 197 then
            (if a ≤ 195 then (if a ≤ 194 then (if a ≤ 193 then 5182 else 5155) else 7693) else (if a ≤ 196 then 6548 else 5077)) else
            (if a ≤ 199 then (if a ≤ 198 then 7576 else 5026) else (if a ≤ 200 then 10000 else 4976))) else
          (if a ≤ 205 then (if a ≤ 203 then (if a ≤ 202 then 4951 else 4927) else (if a ≤ 204 then 4902 else 4879)) else (if a ≤ 207 then (if a ≤ 206 then 4855 else 4831) else (if a ≤ 208 then 4808 else 4785)))))) else
    (if a ≤ 244 then
      (if a ≤ 227 then
        (if a ≤ 218 then
          (if a ≤ 214 then
            (if a ≤ 212 then (if a ≤ 211 then (if a ≤ 210 then 9524 else 4740) else 4717) else (if a ≤ 213 then 4695 else 4673)) else
            (if a ≤ 216 then (if a ≤ 215 then 4652 else 6945) else (if a ≤ 217 then 4609 else 4588))) else
          (if a ≤ 223 then
            (if a ≤ 221 then (if a ≤ 220 then (if a ≤ 219 then 4567 else 9470) else 4525) else (if a ≤ 222 then 9010 else 4485)) else
            (if a ≤ 225 then (if a ≤ 224 then 6771 else 7408) else (if a ≤ 226 then 4425 else 4406)))) else
        (if a ≤ 236 then
          (if a ≤ 232 then
            (if a ≤ 230 then (if a ≤ 229 then (if a ≤ 228 then 4949 else 4367) else 4348) else (if a ≤ 231 then 6494 else 4311)) else
            (if a ≤ 234 then (if a ≤ 233 then 4292 else 11539) else (if a ≤ 235 then 4256 else 4238))) else
          (if a ≤ 240 then (if a ≤ 238 then (if a ≤ 237 then 4220 else 4202) else (if a ≤ 239 then 4185 else 9260)) else (if a ≤ 242 then (if a ≤ 241 then 4150 else 8265) else (if a ≤ 243 then 4116 else 4099))))) else
      (if a ≤ 261 then
        (if a ≤ 253 then
          (if a ≤ 249 then
            (if a ≤ 247 then (if a ≤ 246 then (if a ≤ 245 then 4082 else 13415) else 4049) else (if a ≤ 248 then 4033 else 4017)) else
            (if a ≤ 251 then (if a ≤ 250 then 8103 else 3985) else (if a ≤ 252 then 4167 else 3953))) else
          (if a ≤ 257 then (if a ≤ 255 then (if a ≤ 254 then 3938 else 5883) else (if a ≤ 256 then 3907 else 3892)) else (if a ≤ 259 then (if a ≤ 258 then 3876 else 3862) else (if a ≤ 260 then 7693 else 3832)))) else
        (if a ≤ 270 then
          (if a ≤ 266 then
            (if a ≤ 264 then (if a ≤ 263 then (if a ≤ 262 then 3817 else 3803) else 7576) else (if a ≤ 265 then 3774 else 7519)) else
            (if a ≤ 268 then (if a ≤ 267 then 3746 else 3732) else (if a ≤ 269 then 3718 else 3704))) else
          (if a ≤ 274 then (if a ≤ 272 then (if a ≤ 271 then 3691 else 3677) else (if a ≤ 273 then 3664 else 3650)) else (if a ≤ 276 then (if a ≤ 275 then 3637 else 3624) else (if a ≤ 277 then 3611 else 3598))))))))
private theorem cert272 : BlockCertificate 272 278 1000000 weight272 := by decide +kernel
private theorem range272 : CheckedRange 272 278 := checked_range_of_weights weight272 cert272

theorem window_257_278 : CheckedRange 257 278 :=
  (adjacent_ranges range257 (adjacent_ranges range264 range272))

end Erdos542Packing
