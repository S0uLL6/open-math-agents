module
public import Blocks

public section
namespace Erdos542Packing
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def weight300 (a : ℕ) : ℕ :=
  (if a ≤ 154 then
  (if a ≤ 77 then
    (if a ≤ 38 then
      (if a ≤ 19 then
        0 else
        (if a ≤ 29 then
          (if a ≤ 24 then
            0 else
            (if a ≤ 27 then 0 else (if a ≤ 28 then 0 else 2546))) else
          0)) else
      (if a ≤ 58 then
        (if a ≤ 48 then
          (if a ≤ 43 then
            (if a ≤ 41 then (if a ≤ 40 then 0 else 1801) else (if a ≤ 42 then 0 else 5039)) else
            0) else
          (if a ≤ 53 then
            (if a ≤ 51 then (if a ≤ 50 then (if a ≤ 49 then 0 else 334) else 0) else 0) else
            0)) else
        (if a ≤ 68 then
          (if a ≤ 63 then
            (if a ≤ 61 then (if a ≤ 60 then 0 else 2733) else 0) else
            (if a ≤ 66 then 0 else (if a ≤ 67 then 2488 else 0))) else
          (if a ≤ 73 then
            (if a ≤ 71 then (if a ≤ 70 then 0 else 2348) else (if a ≤ 72 then 0 else 2284)) else
            (if a ≤ 75 then (if a ≤ 74 then 1995 else 0) else 0))))) else
    (if a ≤ 116 then
      (if a ≤ 97 then
        (if a ≤ 87 then
          (if a ≤ 82 then
            (if a ≤ 80 then (if a ≤ 79 then (if a ≤ 78 then 0 else 2110) else 0) else (if a ≤ 81 then 2058 else 0)) else
            (if a ≤ 85 then (if a ≤ 84 then (if a ≤ 83 then 2009 else 0) else 0) else (if a ≤ 86 then 0 else 1916))) else
          (if a ≤ 92 then
            (if a ≤ 90 then (if a ≤ 89 then (if a ≤ 88 then 0 else 1873) else 0) else 0) else
            (if a ≤ 95 then (if a ≤ 94 then 0 else 1755) else (if a ≤ 96 then 0 else 1719)))) else
        (if a ≤ 107 then
          (if a ≤ 102 then
            (if a ≤ 100 then (if a ≤ 99 then (if a ≤ 98 then 1049 else 0) else 0) else (if a ≤ 101 then 4951 else 2451)) else
            (if a ≤ 105 then (if a ≤ 104 then (if a ≤ 103 then 4855 else 4808) else 0) else (if a ≤ 106 then 4717 else 4673))) else
          (if a ≤ 112 then
            (if a ≤ 110 then (if a ≤ 109 then (if a ≤ 108 then 0 else 4588) else 0) else (if a ≤ 111 then 4248 else 4465)) else
            (if a ≤ 114 then (if a ≤ 113 then 4425 else 6748) else (if a ≤ 115 then 3400 else 4311))))) else
      (if a ≤ 135 then
        (if a ≤ 126 then
          (if a ≤ 121 then
            (if a ≤ 119 then (if a ≤ 118 then (if a ≤ 117 then 0 else 4238) else 0) else 0) else
            (if a ≤ 124 then (if a ≤ 123 then (if a ≤ 122 then 4099 else 2033) else 4033) else 0)) else
          (if a ≤ 131 then
            (if a ≤ 129 then (if a ≤ 128 then (if a ≤ 127 then 3938 else 3907) else 0) else (if a ≤ 130 then 6350 else 3817)) else
            (if a ≤ 133 then (if a ≤ 132 then 2273 else 0) else (if a ≤ 134 then 3732 else 1852)))) else
        (if a ≤ 145 then
          (if a ≤ 140 then
            (if a ≤ 138 then (if a ≤ 137 then (if a ≤ 136 then 3677 else 3650) else 5574) else (if a ≤ 139 then 3598 else 0)) else
            (if a ≤ 143 then (if a ≤ 142 then (if a ≤ 141 then 6383 else 3522) else 0) else (if a ≤ 144 then 0 else 3449))) else
          (if a ≤ 150 then
            (if a ≤ 148 then (if a ≤ 147 then (if a ≤ 146 then 3425 else 4014) else 3379) else (if a ≤ 149 then 3356 else 0)) else
            (if a ≤ 152 then (if a ≤ 151 then 6623 else 6579) else (if a ≤ 153 then 6536 else 6494))))))) else
  (if a ≤ 231 then
    (if a ≤ 193 then
      (if a ≤ 174 then
        (if a ≤ 164 then
          (if a ≤ 159 then
            (if a ≤ 157 then (if a ≤ 156 then (if a ≤ 155 then 6452 else 6411) else 6370) else (if a ≤ 158 then 6330 else 6290)) else
            (if a ≤ 162 then (if a ≤ 161 then (if a ≤ 160 then 6250 else 6212) else 6173) else (if a ≤ 163 then 6135 else 6098))) else
          (if a ≤ 169 then
            (if a ≤ 167 then (if a ≤ 166 then (if a ≤ 165 then 6061 else 6025) else 5989) else (if a ≤ 168 then 5953 else 5918)) else
            (if a ≤ 172 then (if a ≤ 171 then (if a ≤ 170 then 5883 else 5848) else 5814) else (if a ≤ 173 then 5781 else 5748)))) else
        (if a ≤ 184 then
          (if a ≤ 179 then
            (if a ≤ 177 then (if a ≤ 176 then (if a ≤ 175 then 5715 else 5682) else 5650) else (if a ≤ 178 then 5618 else 5587)) else
            (if a ≤ 182 then (if a ≤ 181 then (if a ≤ 180 then 5556 else 5525) else 5495) else (if a ≤ 183 then 5465 else 5435))) else
          (if a ≤ 189 then
            (if a ≤ 187 then (if a ≤ 186 then (if a ≤ 185 then 5406 else 9550) else 5348) else (if a ≤ 188 then 5320 else 7937)) else
            (if a ≤ 191 then (if a ≤ 190 then 5264 else 5236) else (if a ≤ 192 then 7813 else 5182))))) else
      (if a ≤ 212 then
        (if a ≤ 203 then
          (if a ≤ 198 then
            (if a ≤ 196 then (if a ≤ 195 then (if a ≤ 194 then 5155 else 5190) else 5754) else (if a ≤ 197 then 5077 else 7197)) else
            (if a ≤ 201 then (if a ≤ 200 then (if a ≤ 199 then 5026 else 5000) else 4976) else (if a ≤ 202 then 4951 else 4927))) else
          (if a ≤ 208 then
            (if a ≤ 206 then (if a ≤ 205 then (if a ≤ 204 then 7353 else 4879) else 4855) else (if a ≤ 207 then 4831 else 4808)) else
            (if a ≤ 210 then (if a ≤ 209 then 4785 else 9524) else (if a ≤ 211 then 4740 else 4717)))) else
        (if a ≤ 222 then
          (if a ≤ 217 then
            (if a ≤ 215 then (if a ≤ 214 then (if a ≤ 213 then 4695 else 4673) else 4652) else (if a ≤ 216 then 9260 else 4609)) else
            (if a ≤ 220 then (if a ≤ 219 then (if a ≤ 218 then 4588 else 4567) else 9091) else (if a ≤ 221 then 4525 else 4762))) else
          (if a ≤ 227 then
            (if a ≤ 225 then (if a ≤ 224 then (if a ≤ 223 then 4485 else 4465) else 10650) else (if a ≤ 226 then 4425 else 4406)) else
            (if a ≤ 229 then (if a ≤ 228 then 6579 else 4367) else (if a ≤ 230 then 5296 else 6494)))))) else
    (if a ≤ 270 then
      (if a ≤ 251 then
        (if a ≤ 241 then
          (if a ≤ 236 then
            (if a ≤ 234 then (if a ≤ 233 then (if a ≤ 232 then 4311 else 4292) else 8548) else (if a ≤ 235 then 4256 else 4238)) else
            (if a ≤ 239 then (if a ≤ 238 then (if a ≤ 237 then 4220 else 8404) else 4185) else (if a ≤ 240 then 8334 else 4150))) else
          (if a ≤ 246 then
            (if a ≤ 244 then (if a ≤ 243 then (if a ≤ 242 then 8265 else 4116) else 4099) else (if a ≤ 245 then 6191 else 6098)) else
            (if a ≤ 249 then (if a ≤ 248 then (if a ≤ 247 then 4049 else 4033) else 4017) else (if a ≤ 250 then 8000 else 3985)))) else
        (if a ≤ 261 then
          (if a ≤ 256 then
            (if a ≤ 254 then (if a ≤ 253 then (if a ≤ 252 then 7937 else 3953) else 3938) else (if a ≤ 255 then 5883 else 3907)) else
            (if a ≤ 259 then (if a ≤ 258 then (if a ≤ 257 then 3892 else 7752) else 3862) else (if a ≤ 260 then 3847 else 3832))) else
          (if a ≤ 266 then
            (if a ≤ 264 then (if a ≤ 263 then (if a ≤ 262 then 3817 else 3803) else 5682) else (if a ≤ 265 then 3774 else 7519)) else
            (if a ≤ 268 then (if a ≤ 267 then 3746 else 3732) else (if a ≤ 269 then 3718 else 5556))))) else
      (if a ≤ 289 then
        (if a ≤ 280 then
          (if a ≤ 275 then
            (if a ≤ 273 then (if a ≤ 272 then (if a ≤ 271 then 3691 else 3677) else 5495) else (if a ≤ 274 then 3650 else 3637)) else
            (if a ≤ 278 then (if a ≤ 277 then (if a ≤ 276 then 5435 else 3611) else 3598) else (if a ≤ 279 then 3585 else 7143))) else
          (if a ≤ 285 then
            (if a ≤ 283 then (if a ≤ 282 then (if a ≤ 281 then 3559 else 5320) else 3534) else (if a ≤ 284 then 3522 else 3509)) else
            (if a ≤ 287 then (if a ≤ 286 then 6994 else 3485) else (if a ≤ 288 then 6945 else 3461)))) else
        (if a ≤ 299 then
          (if a ≤ 294 then
            (if a ≤ 292 then (if a ≤ 291 then (if a ≤ 290 then 3449 else 3437) else 3425) else (if a ≤ 293 then 3413 else 3402)) else
            (if a ≤ 297 then (if a ≤ 296 then (if a ≤ 295 then 3390 else 3379) else 3368) else (if a ≤ 298 then 3356 else 3345))) else
          (if a ≤ 304 then
            (if a ≤ 302 then (if a ≤ 301 then (if a ≤ 300 then 6667 else 3323) else 3312) else (if a ≤ 303 then 3301 else 3290)) else
            (if a ≤ 306 then (if a ≤ 305 then 3279 else 3268) else (if a ≤ 307 then 3258 else 3247))))))))
private theorem cert300 : BlockCertificate 300 308 1000000 weight300 := by decide +kernel
private theorem range300 : CheckedRange 300 308 := checked_range_of_weights weight300 cert300

private def weight309 (a : ℕ) : ℕ :=
  (if a ≤ 158 then
  (if a ≤ 79 then
    (if a ≤ 39 then
      (if a ≤ 19 then
        0 else
        (if a ≤ 29 then
          (if a ≤ 24 then
            0 else
            (if a ≤ 27 then 0 else (if a ≤ 28 then 0 else 2546))) else
          (if a ≤ 34 then
            (if a ≤ 32 then (if a ≤ 31 then (if a ≤ 30 then 0 else 1485) else 0) else 0) else
            0))) else
      (if a ≤ 59 then
        (if a ≤ 49 then
          (if a ≤ 44 then
            (if a ≤ 42 then 0 else (if a ≤ 43 then 1717 else 0)) else
            0) else
          0) else
        (if a ≤ 69 then
          (if a ≤ 64 then
            (if a ≤ 62 then 0 else (if a ≤ 63 then 2646 else 0)) else
            (if a ≤ 67 then (if a ≤ 66 then 0 else 2488) else 0)) else
          (if a ≤ 74 then
            (if a ≤ 72 then (if a ≤ 71 then (if a ≤ 70 then 0 else 2348) else 0) else (if a ≤ 73 then 2284 else 0)) else
            (if a ≤ 77 then (if a ≤ 76 then (if a ≤ 75 then 0 else 1943) else 0) else (if a ≤ 78 then 0 else 2110)))))) else
    (if a ≤ 119 then
      (if a ≤ 99 then
        (if a ≤ 89 then
          (if a ≤ 84 then
            (if a ≤ 82 then (if a ≤ 81 then (if a ≤ 80 then 0 else 2058) else 1801) else (if a ≤ 83 then 2009 else 0)) else
            (if a ≤ 87 then (if a ≤ 86 then 0 else 1916) else (if a ≤ 88 then 0 else 1873))) else
          (if a ≤ 94 then
            (if a ≤ 92 then 0 else (if a ≤ 93 then 0 else 4610)) else
            (if a ≤ 97 then (if a ≤ 96 then 0 else 1719) else 0))) else
        (if a ≤ 109 then
          (if a ≤ 104 then
            (if a ≤ 102 then (if a ≤ 101 then (if a ≤ 100 then 1724 else 1651) else 0) else (if a ≤ 103 then 1619 else 4808)) else
            (if a ≤ 107 then (if a ≤ 106 then (if a ≤ 105 then 2381 else 4717) else 4673) else (if a ≤ 108 then 0 else 4588))) else
          (if a ≤ 114 then
            (if a ≤ 112 then (if a ≤ 111 then (if a ≤ 110 then 3609 else 0) else 0) else (if a ≤ 113 then 4425 else 0)) else
            (if a ≤ 117 then (if a ≤ 116 then (if a ≤ 115 then 3400 else 4311) else 2137) else (if a ≤ 118 then 4238 else 0))))) else
      (if a ≤ 139 then
        (if a ≤ 129 then
          (if a ≤ 124 then
            (if a ≤ 122 then (if a ≤ 121 then (if a ≤ 120 then 0 else 3494) else 4099) else (if a ≤ 123 then 0 else 4033)) else
            (if a ≤ 127 then (if a ≤ 126 then (if a ≤ 125 then 1391 else 0) else 3938) else (if a ≤ 128 then 3907 else 1938))) else
          (if a ≤ 134 then
            (if a ≤ 132 then (if a ≤ 131 then (if a ≤ 130 then 4518 else 3817) else 0) else (if a ≤ 133 then 3760 else 3732)) else
            (if a ≤ 137 then (if a ≤ 136 then (if a ≤ 135 then 0 else 3677) else 3650) else (if a ≤ 138 then 4228 else 3598)))) else
        (if a ≤ 149 then
          (if a ≤ 144 then
            (if a ≤ 142 then (if a ≤ 141 then 0 else 3522) else (if a ≤ 143 then 3497 else 3473)) else
            (if a ≤ 147 then (if a ≤ 146 then (if a ≤ 145 then 3449 else 3425) else 3482) else (if a ≤ 148 then 3379 else 3356))) else
          (if a ≤ 154 then
            (if a ≤ 152 then (if a ≤ 151 then (if a ≤ 150 then 0 else 3312) else 3290) else (if a ≤ 153 then 0 else 4017)) else
            (if a ≤ 156 then (if a ≤ 155 then 6452 else 6411) else (if a ≤ 157 then 6370 else 6330))))))) else
  (if a ≤ 238 then
    (if a ≤ 198 then
      (if a ≤ 178 then
        (if a ≤ 168 then
          (if a ≤ 163 then
            (if a ≤ 161 then (if a ≤ 160 then (if a ≤ 159 then 6290 else 6250) else 6212) else (if a ≤ 162 then 6173 else 6135)) else
            (if a ≤ 166 then (if a ≤ 165 then (if a ≤ 164 then 6098 else 6061) else 6025) else (if a ≤ 167 then 5989 else 5953))) else
          (if a ≤ 173 then
            (if a ≤ 171 then (if a ≤ 170 then (if a ≤ 169 then 5918 else 6046) else 5848) else (if a ≤ 172 then 5814 else 5781)) else
            (if a ≤ 176 then (if a ≤ 175 then (if a ≤ 174 then 5748 else 5715) else 5682) else (if a ≤ 177 then 5650 else 5618)))) else
        (if a ≤ 188 then
          (if a ≤ 183 then
            (if a ≤ 181 then (if a ≤ 180 then (if a ≤ 179 then 5587 else 5556) else 5525) else (if a ≤ 182 then 7327 else 5465)) else
            (if a ≤ 186 then (if a ≤ 185 then (if a ≤ 184 then 5435 else 5406) else 8065) else (if a ≤ 187 then 5348 else 5320))) else
          (if a ≤ 193 then
            (if a ≤ 191 then (if a ≤ 190 then (if a ≤ 189 then 5292 else 5264) else 5236) else (if a ≤ 192 then 7813 else 5182)) else
            (if a ≤ 196 then (if a ≤ 195 then (if a ≤ 194 then 5155 else 7021) else 7335) else (if a ≤ 197 then 5077 else 6735))))) else
      (if a ≤ 218 then
        (if a ≤ 208 then
          (if a ≤ 203 then
            (if a ≤ 201 then (if a ≤ 200 then (if a ≤ 199 then 5026 else 5000) else 4976) else (if a ≤ 202 then 4951 else 4927)) else
            (if a ≤ 206 then (if a ≤ 205 then (if a ≤ 204 then 7353 else 4879) else 4855) else (if a ≤ 207 then 4831 else 4808))) else
          (if a ≤ 213 then
            (if a ≤ 211 then (if a ≤ 210 then (if a ≤ 209 then 4785 else 7143) else 4740) else (if a ≤ 212 then 4717 else 4695)) else
            (if a ≤ 216 then (if a ≤ 215 then (if a ≤ 214 then 4673 else 4652) else 9260) else (if a ≤ 217 then 4609 else 4588)))) else
        (if a ≤ 228 then
          (if a ≤ 223 then
            (if a ≤ 221 then (if a ≤ 220 then (if a ≤ 219 then 4567 else 5483) else 4525) else (if a ≤ 222 then 11004 else 4485)) else
            (if a ≤ 226 then (if a ≤ 225 then (if a ≤ 224 then 8929 else 9260) else 4425) else (if a ≤ 227 then 4406 else 8772))) else
          (if a ≤ 233 then
            (if a ≤ 231 then (if a ≤ 230 then (if a ≤ 229 then 4367 else 6643) else 5724) else (if a ≤ 232 then 4311 else 4292)) else
            (if a ≤ 236 then (if a ≤ 235 then (if a ≤ 234 then 6411 else 4256) else 4238) else (if a ≤ 237 then 4220 else 8404)))))) else
    (if a ≤ 278 then
      (if a ≤ 258 then
        (if a ≤ 248 then
          (if a ≤ 243 then
            (if a ≤ 241 then (if a ≤ 240 then (if a ≤ 239 then 4185 else 8334) else 4150) else (if a ≤ 242 then 4771 else 4116)) else
            (if a ≤ 246 then (if a ≤ 245 then (if a ≤ 244 then 4099 else 6191) else 8131) else (if a ≤ 247 then 4049 else 4033))) else
          (if a ≤ 253 then
            (if a ≤ 251 then (if a ≤ 250 then (if a ≤ 249 then 4017 else 6610) else 3985) else (if a ≤ 252 then 7937 else 3953)) else
            (if a ≤ 256 then (if a ≤ 255 then (if a ≤ 254 then 3938 else 5719) else 3907) else (if a ≤ 257 then 3892 else 5814)))) else
        (if a ≤ 268 then
          (if a ≤ 263 then
            (if a ≤ 261 then (if a ≤ 260 then (if a ≤ 259 then 3862 else 3847) else 3832) else (if a ≤ 262 then 3817 else 3803)) else
            (if a ≤ 266 then (if a ≤ 265 then (if a ≤ 264 then 8418 else 3774) else 3760) else (if a ≤ 267 then 3746 else 3732))) else
          (if a ≤ 273 then
            (if a ≤ 271 then (if a ≤ 270 then (if a ≤ 269 then 3718 else 7408) else 3691) else (if a ≤ 272 then 3677 else 3664)) else
            (if a ≤ 276 then (if a ≤ 275 then (if a ≤ 274 then 3650 else 3637) else 5435) else (if a ≤ 277 then 3611 else 3598))))) else
      (if a ≤ 298 then
        (if a ≤ 288 then
          (if a ≤ 283 then
            (if a ≤ 281 then (if a ≤ 280 then (if a ≤ 279 then 3585 else 7143) else 3559) else (if a ≤ 282 then 7093 else 3534)) else
            (if a ≤ 286 then (if a ≤ 285 then (if a ≤ 284 then 3522 else 7876) else 3497) else (if a ≤ 287 then 3485 else 3473))) else
          (if a ≤ 293 then
            (if a ≤ 291 then (if a ≤ 290 then (if a ≤ 289 then 3461 else 3449) else 3437) else (if a ≤ 292 then 3425 else 3413)) else
            (if a ≤ 296 then (if a ≤ 295 then (if a ≤ 294 then 3402 else 3390) else 3379) else (if a ≤ 297 then 3368 else 3356)))) else
        (if a ≤ 308 then
          (if a ≤ 303 then
            (if a ≤ 301 then (if a ≤ 300 then (if a ≤ 299 then 3345 else 6667) else 3323) else (if a ≤ 302 then 3312 else 3301)) else
            (if a ≤ 306 then (if a ≤ 305 then (if a ≤ 304 then 3290 else 3279) else 6536) else (if a ≤ 307 then 3258 else 3247))) else
          (if a ≤ 313 then
            (if a ≤ 311 then (if a ≤ 310 then (if a ≤ 309 then 3237 else 3226) else 3216) else (if a ≤ 312 then 3206 else 3195)) else
            (if a ≤ 315 then (if a ≤ 314 then 3185 else 3175) else (if a ≤ 316 then 3165 else 3155))))))))
private theorem cert309 : BlockCertificate 309 317 1000000 weight309 := by decide +kernel
private theorem range309 : CheckedRange 309 317 := checked_range_of_weights weight309 cert309

private def weight318 (a : ℕ) : ℕ :=
  (if a ≤ 162 then
  (if a ≤ 81 then
    (if a ≤ 40 then
      (if a ≤ 20 then
        0 else
        (if a ≤ 30 then
          (if a ≤ 25 then
            0 else
            (if a ≤ 28 then 0 else (if a ≤ 29 then 2546 else 0))) else
          (if a ≤ 35 then
            (if a ≤ 33 then (if a ≤ 32 then (if a ≤ 31 then 2381 else 0) else 0) else 0) else
            0))) else
      (if a ≤ 61 then
        (if a ≤ 51 then
          (if a ≤ 46 then
            (if a ≤ 43 then (if a ≤ 42 then (if a ≤ 41 then 1801 else 0) else 0) else 0) else
            0) else
          0) else
        (if a ≤ 71 then
          (if a ≤ 66 then
            (if a ≤ 64 then 0 else (if a ≤ 65 then 0 else 842)) else
            (if a ≤ 69 then (if a ≤ 68 then (if a ≤ 67 then 2488 else 164) else 0) else (if a ≤ 70 then 0 else 2348))) else
          (if a ≤ 76 then
            (if a ≤ 74 then (if a ≤ 73 then (if a ≤ 72 then 0 else 2284) else 0) else (if a ≤ 75 then 1738 else 2193)) else
            (if a ≤ 79 then (if a ≤ 78 then (if a ≤ 77 then 770 else 0) else 2110) else (if a ≤ 80 then 0 else 2058)))))) else
    (if a ≤ 122 then
      (if a ≤ 102 then
        (if a ≤ 92 then
          (if a ≤ 87 then
            (if a ≤ 84 then (if a ≤ 83 then (if a ≤ 82 then 0 else 2009) else 0) else (if a ≤ 86 then 0 else 1916)) else
            (if a ≤ 90 then (if a ≤ 89 then (if a ≤ 88 then 0 else 1873) else 0) else 0)) else
          (if a ≤ 97 then
            (if a ≤ 95 then (if a ≤ 94 then (if a ≤ 93 then 1793 else 4610) else 1755) else (if a ≤ 96 then 0 else 1719)) else
            (if a ≤ 100 then 0 else (if a ≤ 101 then 1651 else 0)))) else
        (if a ≤ 112 then
          (if a ≤ 107 then
            (if a ≤ 105 then (if a ≤ 104 then (if a ≤ 103 then 1619 else 0) else 0) else (if a ≤ 106 then 4089 else 4673)) else
            (if a ≤ 110 then (if a ≤ 109 then (if a ≤ 108 then 0 else 4588) else 0) else 0)) else
          (if a ≤ 117 then
            (if a ≤ 115 then (if a ≤ 114 then (if a ≤ 113 then 4425 else 4386) else 3400) else (if a ≤ 116 then 4311 else 490)) else
            (if a ≤ 120 then (if a ≤ 119 then (if a ≤ 118 then 4238 else 0) else 0) else (if a ≤ 121 then 2725 else 4099))))) else
      (if a ≤ 142 then
        (if a ≤ 132 then
          (if a ≤ 127 then
            (if a ≤ 125 then (if a ≤ 124 then (if a ≤ 123 then 0 else 4033) else 0) else (if a ≤ 126 then 1918 else 3938)) else
            (if a ≤ 130 then (if a ≤ 129 then (if a ≤ 128 then 3907 else 3655) else 0) else (if a ≤ 131 then 3817 else 0))) else
          (if a ≤ 137 then
            (if a ≤ 135 then (if a ≤ 134 then (if a ≤ 133 then 6121 else 3732) else 0) else (if a ≤ 136 then 3677 else 3650)) else
            (if a ≤ 140 then (if a ≤ 139 then (if a ≤ 138 then 0 else 3598) else 3572) else (if a ≤ 141 then 3547 else 3522)))) else
        (if a ≤ 152 then
          (if a ≤ 147 then
            (if a ≤ 145 then (if a ≤ 144 then (if a ≤ 143 then 3497 else 0) else 3449) else (if a ≤ 146 then 3425 else 3502)) else
            (if a ≤ 150 then (if a ≤ 149 then (if a ≤ 148 then 3379 else 3356) else 3334) else (if a ≤ 151 then 3312 else 3290))) else
          (if a ≤ 157 then
            (if a ≤ 155 then (if a ≤ 154 then (if a ≤ 153 then 0 else 3247) else 3226) else (if a ≤ 156 then 1603 else 3185)) else
            (if a ≤ 160 then (if a ≤ 159 then (if a ≤ 158 then 3165 else 3145) else 6250) else (if a ≤ 161 then 6212 else 6173))))))) else
  (if a ≤ 244 then
    (if a ≤ 203 then
      (if a ≤ 183 then
        (if a ≤ 173 then
          (if a ≤ 168 then
            (if a ≤ 165 then (if a ≤ 164 then (if a ≤ 163 then 6135 else 6098) else 6061) else (if a ≤ 167 then (if a ≤ 166 then 6025 else 5989) else 5953)) else
            (if a ≤ 171 then (if a ≤ 170 then (if a ≤ 169 then 5918 else 5883) else 5848) else (if a ≤ 172 then 5814 else 5781))) else
          (if a ≤ 178 then
            (if a ≤ 176 then (if a ≤ 175 then (if a ≤ 174 then 5748 else 7030) else 5682) else (if a ≤ 177 then 5650 else 5618)) else
            (if a ≤ 181 then (if a ≤ 180 then (if a ≤ 179 then 5587 else 5556) else 5525) else (if a ≤ 182 then 5495 else 5465)))) else
        (if a ≤ 193 then
          (if a ≤ 188 then
            (if a ≤ 186 then (if a ≤ 185 then (if a ≤ 184 then 5435 else 5406) else 5377) else (if a ≤ 187 then 5348 else 5320)) else
            (if a ≤ 191 then (if a ≤ 190 then (if a ≤ 189 then 5292 else 5264) else 5236) else (if a ≤ 192 then 7813 else 5182))) else
          (if a ≤ 198 then
            (if a ≤ 196 then (if a ≤ 195 then (if a ≤ 194 then 5155 else 5190) else 9424) else (if a ≤ 197 then 5077 else 6735)) else
            (if a ≤ 201 then (if a ≤ 200 then (if a ≤ 199 then 5026 else 6846) else 4976) else (if a ≤ 202 then 4951 else 4927))))) else
      (if a ≤ 224 then
        (if a ≤ 214 then
          (if a ≤ 209 then
            (if a ≤ 206 then (if a ≤ 205 then (if a ≤ 204 then 7190 else 4879) else 4855) else (if a ≤ 208 then (if a ≤ 207 then 4831 else 4808) else 4785)) else
            (if a ≤ 212 then (if a ≤ 211 then (if a ≤ 210 then 7143 else 4740) else 4717) else (if a ≤ 213 then 4695 else 4673))) else
          (if a ≤ 219 then
            (if a ≤ 217 then (if a ≤ 216 then (if a ≤ 215 then 4652 else 9260) else 4609) else (if a ≤ 218 then 4588 else 4567)) else
            (if a ≤ 222 then (if a ≤ 221 then (if a ≤ 220 then 9091 else 4525) else 11004) else (if a ≤ 223 then 4485 else 8929)))) else
        (if a ≤ 234 then
          (if a ≤ 229 then
            (if a ≤ 227 then (if a ≤ 226 then (if a ≤ 225 then 6085 else 4425) else 4406) else (if a ≤ 228 then 4386 else 4367)) else
            (if a ≤ 232 then (if a ≤ 231 then (if a ≤ 230 then 5296 else 5724) else 4311) else (if a ≤ 233 then 4292 else 8058))) else
          (if a ≤ 239 then
            (if a ≤ 237 then (if a ≤ 236 then (if a ≤ 235 then 4256 else 4238) else 4220) else (if a ≤ 238 then 8404 else 4185)) else
            (if a ≤ 242 then (if a ≤ 241 then (if a ≤ 240 then 8334 else 4150) else 5541) else (if a ≤ 243 then 4116 else 4099)))))) else
    (if a ≤ 285 then
      (if a ≤ 265 then
        (if a ≤ 255 then
          (if a ≤ 250 then
            (if a ≤ 247 then (if a ≤ 246 then (if a ≤ 245 then 4082 else 8131) else 4049) else (if a ≤ 249 then (if a ≤ 248 then 4033 else 4017) else 8000)) else
            (if a ≤ 253 then (if a ≤ 252 then (if a ≤ 251 then 3985 else 6019) else 3953) else (if a ≤ 254 then 3938 else 5883))) else
          (if a ≤ 260 then
            (if a ≤ 258 then (if a ≤ 257 then (if a ≤ 256 then 3907 else 3892) else 5814) else (if a ≤ 259 then 3862 else 10196)) else
            (if a ≤ 263 then (if a ≤ 262 then (if a ≤ 261 then 3832 else 3817) else 3803) else (if a ≤ 264 then 7576 else 3774)))) else
        (if a ≤ 275 then
          (if a ≤ 270 then
            (if a ≤ 268 then (if a ≤ 267 then (if a ≤ 266 then 3760 else 3746) else 3732) else (if a ≤ 269 then 3718 else 7408)) else
            (if a ≤ 273 then (if a ≤ 272 then (if a ≤ 271 then 3691 else 3677) else 5495) else (if a ≤ 274 then 3650 else 3637))) else
          (if a ≤ 280 then
            (if a ≤ 278 then (if a ≤ 277 then (if a ≤ 276 then 11009 else 3611) else 3598) else (if a ≤ 279 then 3585 else 3572)) else
            (if a ≤ 283 then (if a ≤ 282 then (if a ≤ 281 then 3559 else 3547) else 3534) else (if a ≤ 284 then 3522 else 3509))))) else
      (if a ≤ 305 then
        (if a ≤ 295 then
          (if a ≤ 290 then
            (if a ≤ 288 then (if a ≤ 287 then (if a ≤ 286 then 3497 else 3485) else 6945) else (if a ≤ 289 then 3461 else 3449)) else
            (if a ≤ 293 then (if a ≤ 292 then (if a ≤ 291 then 3437 else 3425) else 3413) else (if a ≤ 294 then 3402 else 3390))) else
          (if a ≤ 300 then
            (if a ≤ 298 then (if a ≤ 297 then (if a ≤ 296 then 3379 else 3368) else 3356) else (if a ≤ 299 then 3345 else 3334)) else
            (if a ≤ 303 then (if a ≤ 302 then (if a ≤ 301 then 3323 else 3312) else 3301) else (if a ≤ 304 then 3290 else 3279)))) else
        (if a ≤ 315 then
          (if a ≤ 310 then
            (if a ≤ 308 then (if a ≤ 307 then (if a ≤ 306 then 6536 else 3258) else 3247) else (if a ≤ 309 then 3237 else 3226)) else
            (if a ≤ 313 then (if a ≤ 312 then (if a ≤ 311 then 3216 else 4808) else 3195) else (if a ≤ 314 then 3185 else 3175))) else
          (if a ≤ 320 then
            (if a ≤ 318 then (if a ≤ 317 then (if a ≤ 316 then 3165 else 3155) else 3145) else (if a ≤ 319 then 3135 else 3125)) else
            (if a ≤ 323 then (if a ≤ 322 then (if a ≤ 321 then 3116 else 3106) else 3096) else (if a ≤ 324 then 3087 else 3077))))))))
private theorem cert318 : BlockCertificate 318 325 1000000 weight318 := by decide +kernel
private theorem range318 : CheckedRange 318 325 := checked_range_of_weights weight318 cert318

theorem window_300_325 : CheckedRange 300 325 :=
  (adjacent_ranges range300 (adjacent_ranges range309 range318))

end Erdos542Packing
