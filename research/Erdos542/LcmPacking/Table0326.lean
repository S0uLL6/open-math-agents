module
public import Blocks

public section
namespace Erdos542Packing
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def weight326 (a : ℕ) : ℕ :=
  (if a ≤ 167 then
  (if a ≤ 83 then
    (if a ≤ 41 then
      (if a ≤ 20 then
        0 else
        (if a ≤ 31 then
          (if a ≤ 26 then
            0 else
            (if a ≤ 29 then 0 else (if a ≤ 30 then 0 else 2381))) else
          0)) else
      (if a ≤ 62 then
        0 else
        (if a ≤ 73 then
          (if a ≤ 68 then
            (if a ≤ 65 then 0 else (if a ≤ 67 then (if a ≤ 66 then 0 else 2488) else 0)) else
            (if a ≤ 71 then (if a ≤ 70 then (if a ≤ 69 then 0 else 711) else 2348) else (if a ≤ 72 then 0 else 2284))) else
          (if a ≤ 78 then
            (if a ≤ 76 then (if a ≤ 75 then (if a ≤ 74 then 1995 else 0) else 0) else 0) else
            (if a ≤ 81 then (if a ≤ 80 then (if a ≤ 79 then 2110 else 0) else 0) else (if a ≤ 82 then 0 else 2009)))))) else
    (if a ≤ 125 then
      (if a ≤ 104 then
        (if a ≤ 94 then
          (if a ≤ 89 then
            (if a ≤ 86 then 0 else (if a ≤ 88 then (if a ≤ 87 then 1916 else 0) else 1873)) else
            (if a ≤ 92 then (if a ≤ 91 then 0 else 1347) else (if a ≤ 93 then 1793 else 0))) else
          (if a ≤ 99 then
            (if a ≤ 97 then (if a ≤ 96 then 0 else 1719) else (if a ≤ 98 then 3107 else 0)) else
            (if a ≤ 102 then (if a ≤ 101 then (if a ≤ 100 then 0 else 1651) else 0) else (if a ≤ 103 then 1619 else 0)))) else
        (if a ≤ 115 then
          (if a ≤ 110 then
            (if a ≤ 107 then (if a ≤ 106 then 0 else 1558) else (if a ≤ 109 then (if a ≤ 108 then 0 else 4588) else 2868)) else
            (if a ≤ 113 then (if a ≤ 112 then (if a ≤ 111 then 4248 else 0) else 4425) else (if a ≤ 114 then 0 else 4348))) else
          (if a ≤ 120 then
            (if a ≤ 118 then (if a ≤ 117 then (if a ≤ 116 then 4311 else 0) else 4238) else (if a ≤ 119 then 4202 else 0)) else
            (if a ≤ 123 then (if a ≤ 122 then (if a ≤ 121 then 4133 else 4099) else 3833) else (if a ≤ 124 then 4033 else 3128))))) else
      (if a ≤ 146 then
        (if a ≤ 136 then
          (if a ≤ 131 then
            (if a ≤ 128 then (if a ≤ 127 then (if a ≤ 126 then 0 else 3938) else 3907) else (if a ≤ 130 then (if a ≤ 129 then 3655 else 0) else 3817)) else
            (if a ≤ 134 then (if a ≤ 133 then (if a ≤ 132 then 1894 else 5030) else 3732) else (if a ≤ 135 then 0 else 3677))) else
          (if a ≤ 141 then
            (if a ≤ 139 then (if a ≤ 138 then (if a ≤ 137 then 3650 else 5574) else 3598) else (if a ≤ 140 then 3313 else 0)) else
            (if a ≤ 144 then (if a ≤ 143 then (if a ≤ 142 then 3522 else 1804) else 0) else (if a ≤ 145 then 3449 else 3425)))) else
        (if a ≤ 157 then
          (if a ≤ 152 then
            (if a ≤ 149 then (if a ≤ 148 then (if a ≤ 147 then 0 else 3379) else 3356) else (if a ≤ 151 then (if a ≤ 150 then 5128 else 3312) else 3290)) else
            (if a ≤ 155 then (if a ≤ 154 then (if a ≤ 153 then 2078 else 3247) else 3226) else (if a ≤ 156 then 1664 else 3185))) else
          (if a ≤ 162 then
            (if a ≤ 160 then (if a ≤ 159 then (if a ≤ 158 then 3165 else 5661) else 3125) else (if a ≤ 161 then 3106 else 0)) else
            (if a ≤ 165 then (if a ≤ 164 then (if a ≤ 163 then 3068 else 6098) else 6061) else (if a ≤ 166 then 6025 else 5989))))))) else
  (if a ≤ 251 then
    (if a ≤ 209 then
      (if a ≤ 188 then
        (if a ≤ 178 then
          (if a ≤ 173 then
            (if a ≤ 170 then (if a ≤ 169 then (if a ≤ 168 then 5953 else 5918) else 6046) else (if a ≤ 172 then (if a ≤ 171 then 5848 else 5814) else 5781)) else
            (if a ≤ 176 then (if a ≤ 175 then (if a ≤ 174 then 5748 else 5715) else 5682) else (if a ≤ 177 then 5650 else 5618))) else
          (if a ≤ 183 then
            (if a ≤ 181 then (if a ≤ 180 then (if a ≤ 179 then 5587 else 5556) else 5525) else (if a ≤ 182 then 5495 else 5465)) else
            (if a ≤ 186 then (if a ≤ 185 then (if a ≤ 184 then 5435 else 5406) else 5377) else (if a ≤ 187 then 5348 else 5320)))) else
        (if a ≤ 199 then
          (if a ≤ 194 then
            (if a ≤ 191 then (if a ≤ 190 then (if a ≤ 189 then 5333 else 7018) else 5236) else (if a ≤ 193 then (if a ≤ 192 then 5209 else 5182) else 5155)) else
            (if a ≤ 197 then (if a ≤ 196 then (if a ≤ 195 then 5129 else 5103) else 5077) else (if a ≤ 198 then 7576 else 5026))) else
          (if a ≤ 204 then
            (if a ≤ 202 then (if a ≤ 201 then (if a ≤ 200 then 6240 else 4976) else 4951) else (if a ≤ 203 then 4927 else 7353)) else
            (if a ≤ 207 then (if a ≤ 206 then (if a ≤ 205 then 4879 else 4855) else 4831) else (if a ≤ 208 then 4808 else 4785))))) else
      (if a ≤ 230 then
        (if a ≤ 220 then
          (if a ≤ 215 then
            (if a ≤ 212 then (if a ≤ 211 then (if a ≤ 210 then 6433 else 4740) else 4717) else (if a ≤ 214 then (if a ≤ 213 then 4695 else 4673) else 4652)) else
            (if a ≤ 218 then (if a ≤ 217 then (if a ≤ 216 then 6945 else 4609) else 4588) else (if a ≤ 219 then 4567 else 6223))) else
          (if a ≤ 225 then
            (if a ≤ 223 then (if a ≤ 222 then (if a ≤ 221 then 4525 else 4762) else 4485) else (if a ≤ 224 then 8929 else 4445)) else
            (if a ≤ 228 then (if a ≤ 227 then (if a ≤ 226 then 4425 else 4406) else 8772) else (if a ≤ 229 then 4367 else 4348)))) else
        (if a ≤ 241 then
          (if a ≤ 236 then
            (if a ≤ 233 then (if a ≤ 232 then (if a ≤ 231 then 6494 else 4311) else 4292) else (if a ≤ 235 then (if a ≤ 234 then 8548 else 4256) else 4238)) else
            (if a ≤ 239 then (if a ≤ 238 then (if a ≤ 237 then 4220 else 4202) else 4185) else (if a ≤ 240 then 8681 else 4150))) else
          (if a ≤ 246 then
            (if a ≤ 244 then (if a ≤ 243 then (if a ≤ 242 then 4133 else 4116) else 4099) else (if a ≤ 245 then 5397 else 6098)) else
            (if a ≤ 249 then (if a ≤ 248 then (if a ≤ 247 then 4049 else 4033) else 4017) else (if a ≤ 250 then 4873 else 3985)))))) else
    (if a ≤ 293 then
      (if a ≤ 272 then
        (if a ≤ 262 then
          (if a ≤ 257 then
            (if a ≤ 254 then (if a ≤ 253 then (if a ≤ 252 then 7937 else 3953) else 3938) else (if a ≤ 256 then (if a ≤ 255 then 5719 else 3907) else 3892)) else
            (if a ≤ 260 then (if a ≤ 259 then (if a ≤ 258 then 5814 else 3862) else 7952) else (if a ≤ 261 then 3832 else 3817))) else
          (if a ≤ 267 then
            (if a ≤ 265 then (if a ≤ 264 then (if a ≤ 263 then 3803 else 5682) else 3774) else (if a ≤ 266 then 3948 else 3746)) else
            (if a ≤ 270 then (if a ≤ 269 then (if a ≤ 268 then 3732 else 3718) else 9048) else (if a ≤ 271 then 3691 else 3677)))) else
        (if a ≤ 283 then
          (if a ≤ 278 then
            (if a ≤ 275 then (if a ≤ 274 then (if a ≤ 273 then 5495 else 3650) else 3637) else (if a ≤ 277 then (if a ≤ 276 then 4088 else 3611) else 3598)) else
            (if a ≤ 281 then (if a ≤ 280 then (if a ≤ 279 then 3585 else 3831) else 3559) else (if a ≤ 282 then 11703 else 3534))) else
          (if a ≤ 288 then
            (if a ≤ 286 then (if a ≤ 285 then (if a ≤ 284 then 3522 else 3509) else 5190) else (if a ≤ 287 then 3485 else 6945)) else
            (if a ≤ 291 then (if a ≤ 290 then (if a ≤ 289 then 3461 else 3449) else 3437) else (if a ≤ 292 then 3425 else 3413))))) else
      (if a ≤ 314 then
        (if a ≤ 304 then
          (if a ≤ 299 then
            (if a ≤ 296 then (if a ≤ 295 then (if a ≤ 294 then 6803 else 3390) else 3379) else (if a ≤ 298 then (if a ≤ 297 then 3368 else 3356) else 3345)) else
            (if a ≤ 302 then (if a ≤ 301 then (if a ≤ 300 then 3761 else 3323) else 3312) else (if a ≤ 303 then 3301 else 3290))) else
          (if a ≤ 309 then
            (if a ≤ 307 then (if a ≤ 306 then (if a ≤ 305 then 3279 else 4459) else 3258) else (if a ≤ 308 then 3247 else 3237)) else
            (if a ≤ 312 then (if a ≤ 311 then (if a ≤ 310 then 3226 else 3216) else 4808) else (if a ≤ 313 then 3195 else 3185)))) else
        (if a ≤ 325 then
          (if a ≤ 320 then
            (if a ≤ 317 then (if a ≤ 316 then (if a ≤ 315 then 3175 else 3165) else 3155) else (if a ≤ 319 then (if a ≤ 318 then 4717 else 3135) else 3125)) else
            (if a ≤ 323 then (if a ≤ 322 then (if a ≤ 321 then 3116 else 3106) else 3096) else (if a ≤ 324 then 8231 else 3077))) else
          (if a ≤ 330 then
            (if a ≤ 328 then (if a ≤ 327 then (if a ≤ 326 then 3068 else 3059) else 3049) else (if a ≤ 329 then 3040 else 3031)) else
            (if a ≤ 333 then (if a ≤ 332 then (if a ≤ 331 then 3022 else 3013) else 3004) else (if a ≤ 334 then 2995 else 2986))))))))
private theorem cert326 : BlockCertificate 326 335 1000000 weight326 := by decide +kernel
private theorem range326 : CheckedRange 326 335 := checked_range_of_weights weight326 cert326

private def weight336 (a : ℕ) : ℕ :=
  (if a ≤ 173 then
  (if a ≤ 86 then
    (if a ≤ 43 then
      (if a ≤ 21 then
        0 else
        (if a ≤ 32 then
          (if a ≤ 27 then
            0 else
            (if a ≤ 30 then 0 else (if a ≤ 31 then 2381 else 0))) else
          0)) else
      (if a ≤ 65 then
        0 else
        (if a ≤ 76 then
          (if a ≤ 71 then
            (if a ≤ 68 then (if a ≤ 67 then 0 else 164) else (if a ≤ 70 then 0 else 2348)) else
            (if a ≤ 74 then (if a ≤ 73 then (if a ≤ 72 then 0 else 2284) else 0) else (if a ≤ 75 then 0 else 1459))) else
          (if a ≤ 81 then
            (if a ≤ 79 then (if a ≤ 78 then 0 else 2110) else 0) else
            (if a ≤ 84 then (if a ≤ 83 then (if a ≤ 82 then 0 else 2009) else 0) else (if a ≤ 85 then 0 else 1717)))))) else
    (if a ≤ 130 then
      (if a ≤ 108 then
        (if a ≤ 97 then
          (if a ≤ 92 then
            (if a ≤ 89 then (if a ≤ 88 then (if a ≤ 87 then 1916 else 0) else 1873) else 0) else
            (if a ≤ 95 then (if a ≤ 94 then (if a ≤ 93 then 1793 else 0) else 0) else (if a ≤ 96 then 0 else 1719))) else
          (if a ≤ 103 then
            (if a ≤ 100 then (if a ≤ 99 then (if a ≤ 98 then 1535 else 0) else 0) else (if a ≤ 102 then (if a ≤ 101 then 1651 else 0) else 1619)) else
            (if a ≤ 106 then (if a ≤ 105 then (if a ≤ 104 then 260 else 0) else 0) else (if a ≤ 107 then 1558 else 0)))) else
        (if a ≤ 119 then
          (if a ≤ 114 then
            (if a ≤ 111 then (if a ≤ 110 then (if a ≤ 109 then 1530 else 0) else 0) else (if a ≤ 113 then (if a ≤ 112 then 0 else 4425) else 0)) else
            (if a ≤ 117 then (if a ≤ 116 then (if a ≤ 115 then 4348 else 4311) else 1804) else (if a ≤ 118 then 4238 else 4202))) else
          (if a ≤ 125 then
            (if a ≤ 122 then (if a ≤ 121 then (if a ≤ 120 then 2084 else 4133) else 4099) else (if a ≤ 124 then (if a ≤ 123 then 0 else 4033) else 249)) else
            (if a ≤ 128 then (if a ≤ 127 then (if a ≤ 126 then 0 else 3938) else 3907) else 0)))) else
      (if a ≤ 152 then
        (if a ≤ 141 then
          (if a ≤ 136 then
            (if a ≤ 133 then (if a ≤ 132 then (if a ≤ 131 then 3817 else 0) else 3276) else (if a ≤ 135 then (if a ≤ 134 then 3732 else 1852) else 3677)) else
            (if a ≤ 139 then (if a ≤ 138 then (if a ≤ 137 then 3650 else 5574) else 3598) else 0)) else
          (if a ≤ 147 then
            (if a ≤ 144 then (if a ≤ 143 then (if a ≤ 142 then 3522 else 0) else 0) else (if a ≤ 146 then (if a ≤ 145 then 3449 else 3425) else 3402)) else
            (if a ≤ 150 then (if a ≤ 149 then (if a ≤ 148 then 3379 else 3356) else 2249) else (if a ≤ 151 then 3312 else 3290)))) else
        (if a ≤ 163 then
          (if a ≤ 158 then
            (if a ≤ 155 then (if a ≤ 154 then (if a ≤ 153 then 0 else 3681) else 3226) else (if a ≤ 157 then (if a ≤ 156 then 1924 else 3185) else 3165)) else
            (if a ≤ 161 then (if a ≤ 160 then (if a ≤ 159 then 5661 else 3125) else 3106) else (if a ≤ 162 then 5145 else 3068))) else
          (if a ≤ 168 then
            (if a ≤ 166 then (if a ≤ 165 then (if a ≤ 164 then 3049 else 0) else 3013) else (if a ≤ 167 then 2995 else 1551)) else
            (if a ≤ 171 then (if a ≤ 170 then (if a ≤ 169 then 5918 else 5883) else 5848) else (if a ≤ 172 then 5814 else 5781))))))) else
  (if a ≤ 260 then
    (if a ≤ 217 then
      (if a ≤ 195 then
        (if a ≤ 184 then
          (if a ≤ 179 then
            (if a ≤ 176 then (if a ≤ 175 then (if a ≤ 174 then 5748 else 5715) else 5682) else (if a ≤ 178 then (if a ≤ 177 then 5650 else 5618) else 5587)) else
            (if a ≤ 182 then (if a ≤ 181 then (if a ≤ 180 then 5556 else 5525) else 5495) else (if a ≤ 183 then 5465 else 5435))) else
          (if a ≤ 190 then
            (if a ≤ 187 then (if a ≤ 186 then (if a ≤ 185 then 5406 else 5377) else 5348) else (if a ≤ 189 then (if a ≤ 188 then 5320 else 5292) else 5264)) else
            (if a ≤ 193 then (if a ≤ 192 then (if a ≤ 191 then 5236 else 5209) else 5182) else (if a ≤ 194 then 5155 else 5129)))) else
        (if a ≤ 206 then
          (if a ≤ 201 then
            (if a ≤ 198 then (if a ≤ 197 then (if a ≤ 196 then 6674 else 5077) else 5051) else (if a ≤ 200 then (if a ≤ 199 then 5026 else 5000) else 4976)) else
            (if a ≤ 204 then (if a ≤ 203 then (if a ≤ 202 then 4951 else 4927) else 7190) else (if a ≤ 205 then 4879 else 4855))) else
          (if a ≤ 212 then
            (if a ≤ 209 then (if a ≤ 208 then (if a ≤ 207 then 4831 else 4808) else 4785) else (if a ≤ 211 then (if a ≤ 210 then 6908 else 4740) else 4717)) else
            (if a ≤ 215 then (if a ≤ 214 then (if a ≤ 213 then 4695 else 4673) else 4652) else (if a ≤ 216 then 6437 else 4609))))) else
      (if a ≤ 239 then
        (if a ≤ 228 then
          (if a ≤ 223 then
            (if a ≤ 220 then (if a ≤ 219 then (if a ≤ 218 then 4588 else 4567) else 7246) else (if a ≤ 222 then (if a ≤ 221 then 4525 else 8001) else 4485)) else
            (if a ≤ 226 then (if a ≤ 225 then (if a ≤ 224 then 4527 else 6085) else 4425) else (if a ≤ 227 then 4406 else 8772))) else
          (if a ≤ 234 then
            (if a ≤ 231 then (if a ≤ 230 then (if a ≤ 229 then 4367 else 4348) else 6060) else (if a ≤ 233 then (if a ≤ 232 then 4311 else 4292) else 6744)) else
            (if a ≤ 237 then (if a ≤ 236 then (if a ≤ 235 then 4256 else 4238) else 4220) else (if a ≤ 238 then 4202 else 4185)))) else
        (if a ≤ 250 then
          (if a ≤ 245 then
            (if a ≤ 242 then (if a ≤ 241 then (if a ≤ 240 then 6250 else 4150) else 4133) else (if a ≤ 244 then (if a ≤ 243 then 4116 else 4099) else 5397)) else
            (if a ≤ 248 then (if a ≤ 247 then (if a ≤ 246 then 9931 else 4049) else 4033) else (if a ≤ 249 then 4017 else 7752))) else
          (if a ≤ 255 then
            (if a ≤ 253 then (if a ≤ 252 then (if a ≤ 251 then 3985 else 7937) else 3953) else (if a ≤ 254 then 3938 else 5883)) else
            (if a ≤ 258 then (if a ≤ 257 then (if a ≤ 256 then 3907 else 3892) else 7752) else (if a ≤ 259 then 3862 else 7693)))))) else
    (if a ≤ 304 then
      (if a ≤ 282 then
        (if a ≤ 271 then
          (if a ≤ 266 then
            (if a ≤ 263 then (if a ≤ 262 then (if a ≤ 261 then 3832 else 3817) else 3803) else (if a ≤ 265 then (if a ≤ 264 then 7576 else 3774) else 4244)) else
            (if a ≤ 269 then (if a ≤ 268 then (if a ≤ 267 then 3746 else 3732) else 3718) else (if a ≤ 270 then 5556 else 3691))) else
          (if a ≤ 277 then
            (if a ≤ 274 then (if a ≤ 273 then (if a ≤ 272 then 3677 else 5495) else 3650) else (if a ≤ 276 then (if a ≤ 275 then 4876 else 5435) else 3611)) else
            (if a ≤ 280 then (if a ≤ 279 then (if a ≤ 278 then 3598 else 3585) else 7379) else (if a ≤ 281 then 3559 else 8663)))) else
        (if a ≤ 293 then
          (if a ≤ 288 then
            (if a ≤ 285 then (if a ≤ 284 then (if a ≤ 283 then 3534 else 3522) else 5264) else (if a ≤ 287 then (if a ≤ 286 then 6994 else 3485) else 7453)) else
            (if a ≤ 291 then (if a ≤ 290 then (if a ≤ 289 then 3461 else 3449) else 3437) else (if a ≤ 292 then 3425 else 3413))) else
          (if a ≤ 299 then
            (if a ≤ 296 then (if a ≤ 295 then (if a ≤ 294 then 3402 else 3390) else 3379) else (if a ≤ 298 then (if a ≤ 297 then 5557 else 3356) else 3345)) else
            (if a ≤ 302 then (if a ≤ 301 then (if a ≤ 300 then 5000 else 3323) else 3312) else (if a ≤ 303 then 3301 else 3290))))) else
      (if a ≤ 326 then
        (if a ≤ 315 then
          (if a ≤ 310 then
            (if a ≤ 307 then (if a ≤ 306 then (if a ≤ 305 then 3279 else 6536) else 3258) else (if a ≤ 309 then (if a ≤ 308 then 3247 else 3237) else 3226)) else
            (if a ≤ 313 then (if a ≤ 312 then (if a ≤ 311 then 3216 else 4549) else 3195) else (if a ≤ 314 then 3185 else 3175))) else
          (if a ≤ 321 then
            (if a ≤ 318 then (if a ≤ 317 then (if a ≤ 316 then 3165 else 3155) else 4717) else (if a ≤ 320 then (if a ≤ 319 then 3135 else 3125) else 3116)) else
            (if a ≤ 324 then (if a ≤ 323 then (if a ≤ 322 then 3106 else 3096) else 3087) else (if a ≤ 325 then 3077 else 3068)))) else
        (if a ≤ 337 then
          (if a ≤ 332 then
            (if a ≤ 329 then (if a ≤ 328 then (if a ≤ 327 then 3059 else 3049) else 3040) else (if a ≤ 331 then (if a ≤ 330 then 6061 else 3022) else 3013)) else
            (if a ≤ 335 then (if a ≤ 334 then (if a ≤ 333 then 3004 else 2995) else 2986) else (if a ≤ 336 then 4402 else 2968))) else
          (if a ≤ 342 then
            (if a ≤ 340 then (if a ≤ 339 then (if a ≤ 338 then 2959 else 2950) else 2942) else (if a ≤ 341 then 2933 else 2924)) else
            (if a ≤ 345 then (if a ≤ 344 then (if a ≤ 343 then 2916 else 2907) else 2899) else (if a ≤ 346 then 2891 else 2882))))))))
private theorem cert336 : BlockCertificate 336 347 1000000 weight336 := by decide +kernel
private theorem range336 : CheckedRange 336 347 := checked_range_of_weights weight336 cert336

private def weight348 (a : ℕ) : ℕ :=
  (if a ≤ 178 then
  (if a ≤ 89 then
    (if a ≤ 44 then
      (if a ≤ 22 then
        0 else
        (if a ≤ 33 then
          (if a ≤ 28 then
            0 else
            (if a ≤ 31 then (if a ≤ 30 then (if a ≤ 29 then 1901 else 0) else 0) else 0)) else
          (if a ≤ 39 then
            (if a ≤ 36 then 0 else (if a ≤ 38 then (if a ≤ 37 then 1245 else 0) else 0)) else
            (if a ≤ 42 then 0 else (if a ≤ 43 then 1717 else 0))))) else
      (if a ≤ 67 then
        (if a ≤ 56 then
          (if a ≤ 50 then
            (if a ≤ 47 then (if a ≤ 46 then (if a ≤ 45 then 0 else 3763) else 0) else 0) else
            (if a ≤ 53 then (if a ≤ 52 then (if a ≤ 51 then 2288 else 0) else 4089) else 0)) else
          (if a ≤ 62 then
            (if a ≤ 59 then (if a ≤ 58 then (if a ≤ 57 then 3652 else 0) else 0) else 0) else
            0)) else
        (if a ≤ 78 then
          (if a ≤ 73 then
            (if a ≤ 70 then 0 else (if a ≤ 72 then (if a ≤ 71 then 2348 else 0) else 2284)) else
            (if a ≤ 76 then (if a ≤ 75 then (if a ≤ 74 then 751 else 0) else 2044) else (if a ≤ 77 then 185 else 0))) else
          (if a ≤ 84 then
            (if a ≤ 81 then (if a ≤ 80 then (if a ≤ 79 then 2110 else 0) else 0) else (if a ≤ 83 then (if a ≤ 82 then 0 else 2009) else 0)) else
            (if a ≤ 87 then 0 else (if a ≤ 88 then 0 else 1873)))))) else
    (if a ≤ 134 then
      (if a ≤ 112 then
        (if a ≤ 101 then
          (if a ≤ 95 then
            (if a ≤ 92 then (if a ≤ 91 then (if a ≤ 90 then 0 else 260) else 0) else (if a ≤ 94 then (if a ≤ 93 then 1793 else 0) else 1755)) else
            (if a ≤ 98 then (if a ≤ 97 then (if a ≤ 96 then 0 else 1719) else 192) else (if a ≤ 100 then 0 else 1651))) else
          (if a ≤ 107 then
            (if a ≤ 104 then (if a ≤ 103 then (if a ≤ 102 then 0 else 1619) else 0) else (if a ≤ 106 then 0 else 1558)) else
            (if a ≤ 110 then (if a ≤ 109 then (if a ≤ 108 then 0 else 1530) else 0) else 0))) else
        (if a ≤ 123 then
          (if a ≤ 118 then
            (if a ≤ 115 then (if a ≤ 114 then (if a ≤ 113 then 1475 else 0) else 0) else (if a ≤ 117 then (if a ≤ 116 then 0 else 2458) else 4238)) else
            (if a ≤ 121 then (if a ≤ 120 then (if a ≤ 119 then 3665 else 0) else 4133) else (if a ≤ 122 then 4099 else 0))) else
          (if a ≤ 129 then
            (if a ≤ 126 then (if a ≤ 125 then (if a ≤ 124 then 4033 else 0) else 1985) else (if a ≤ 128 then (if a ≤ 127 then 3938 else 3907) else 1938)) else
            (if a ≤ 132 then (if a ≤ 131 then (if a ≤ 130 then 0 else 3817) else 0) else (if a ≤ 133 then 3760 else 3732))))) else
      (if a ≤ 156 then
        (if a ≤ 145 then
          (if a ≤ 140 then
            (if a ≤ 137 then (if a ≤ 136 then (if a ≤ 135 then 1852 else 3677) else 3650) else (if a ≤ 139 then (if a ≤ 138 then 0 else 3598) else 0)) else
            (if a ≤ 143 then (if a ≤ 142 then (if a ≤ 141 then 3344 else 3522) else 3497) else (if a ≤ 144 then 0 else 3449))) else
          (if a ≤ 151 then
            (if a ≤ 148 then (if a ≤ 147 then (if a ≤ 146 then 3425 else 0) else 3379) else (if a ≤ 150 then (if a ≤ 149 then 3356 else 0) else 3312)) else
            (if a ≤ 154 then (if a ≤ 153 then (if a ≤ 152 then 3290 else 0) else 0) else (if a ≤ 155 then 3226 else 0)))) else
        (if a ≤ 167 then
          (if a ≤ 162 then
            (if a ≤ 159 then (if a ≤ 158 then (if a ≤ 157 then 3185 else 3165) else 0) else (if a ≤ 161 then (if a ≤ 160 then 3125 else 3106) else 0)) else
            (if a ≤ 165 then (if a ≤ 164 then (if a ≤ 163 then 3068 else 3049) else 283) else (if a ≤ 166 then 3013 else 2995))) else
          (if a ≤ 173 then
            (if a ≤ 170 then 0 else (if a ≤ 172 then (if a ≤ 171 then 0 else 2907) else 2891)) else
            (if a ≤ 176 then (if a ≤ 175 then (if a ≤ 174 then 5173 else 5715) else 5682) else (if a ≤ 177 then 5650 else 5618))))))) else
  (if a ≤ 268 then
    (if a ≤ 223 then
      (if a ≤ 201 then
        (if a ≤ 190 then
          (if a ≤ 184 then
            (if a ≤ 181 then (if a ≤ 180 then (if a ≤ 179 then 5587 else 5556) else 5525) else (if a ≤ 183 then (if a ≤ 182 then 5495 else 5465) else 5435)) else
            (if a ≤ 187 then (if a ≤ 186 then (if a ≤ 185 then 5406 else 5377) else 5348) else (if a ≤ 189 then (if a ≤ 188 then 5320 else 5860) else 5264))) else
          (if a ≤ 196 then
            (if a ≤ 193 then (if a ≤ 192 then (if a ≤ 191 then 5236 else 5209) else 5182) else (if a ≤ 195 then (if a ≤ 194 then 5155 else 5129) else 5103)) else
            (if a ≤ 199 then (if a ≤ 198 then (if a ≤ 197 then 5077 else 5051) else 5026) else (if a ≤ 200 then 5000 else 4976)))) else
        (if a ≤ 212 then
          (if a ≤ 207 then
            (if a ≤ 204 then (if a ≤ 203 then (if a ≤ 202 then 4951 else 4927) else 4902) else (if a ≤ 206 then (if a ≤ 205 then 4879 else 4855) else 4831)) else
            (if a ≤ 210 then (if a ≤ 209 then (if a ≤ 208 then 4808 else 4785) else 6350) else (if a ≤ 211 then 4740 else 4717))) else
          (if a ≤ 218 then
            (if a ≤ 215 then (if a ≤ 214 then (if a ≤ 213 then 4695 else 4673) else 4652) else (if a ≤ 217 then (if a ≤ 216 then 6375 else 4609) else 4588)) else
            (if a ≤ 221 then (if a ≤ 220 then (if a ≤ 219 then 4567 else 4546) else 4525) else (if a ≤ 222 then 6007 else 4485))))) else
      (if a ≤ 246 then
        (if a ≤ 235 then
          (if a ≤ 229 then
            (if a ≤ 226 then (if a ≤ 225 then (if a ≤ 224 then 4465 else 6085) else 4425) else (if a ≤ 228 then (if a ≤ 227 then 4406 else 4536) else 4367)) else
            (if a ≤ 232 then (if a ≤ 231 then (if a ≤ 230 then 4348 else 6310) else 4311) else (if a ≤ 234 then (if a ≤ 233 then 4292 else 6090) else 4256))) else
          (if a ≤ 241 then
            (if a ≤ 238 then (if a ≤ 237 then (if a ≤ 236 then 4238 else 4220) else 4739) else (if a ≤ 240 then (if a ≤ 239 then 4185 else 8334) else 4150)) else
            (if a ≤ 244 then (if a ≤ 243 then (if a ≤ 242 then 4133 else 4116) else 4099) else (if a ≤ 245 then 5397 else 9931)))) else
        (if a ≤ 257 then
          (if a ≤ 252 then
            (if a ≤ 249 then (if a ≤ 248 then (if a ≤ 247 then 4049 else 4033) else 4017) else (if a ≤ 251 then (if a ≤ 250 then 8000 else 3985) else 5953)) else
            (if a ≤ 255 then (if a ≤ 254 then (if a ≤ 253 then 3953 else 3938) else 5883) else (if a ≤ 256 then 3907 else 3892))) else
          (if a ≤ 263 then
            (if a ≤ 260 then (if a ≤ 259 then (if a ≤ 258 then 5814 else 3862) else 7693) else (if a ≤ 262 then (if a ≤ 261 then 3832 else 3817) else 3803)) else
            (if a ≤ 266 then (if a ≤ 265 then (if a ≤ 264 then 7576 else 3774) else 3760) else (if a ≤ 267 then 3746 else 3732)))))) else
    (if a ≤ 313 then
      (if a ≤ 291 then
        (if a ≤ 280 then
          (if a ≤ 274 then
            (if a ≤ 271 then (if a ≤ 270 then (if a ≤ 269 then 3718 else 5556) else 3691) else (if a ≤ 273 then (if a ≤ 272 then 3677 else 5236) else 3650)) else
            (if a ≤ 277 then (if a ≤ 276 then (if a ≤ 275 then 4876 else 7247) else 3611) else (if a ≤ 279 then (if a ≤ 278 then 3598 else 3585) else 7937))) else
          (if a ≤ 286 then
            (if a ≤ 283 then (if a ≤ 282 then (if a ≤ 281 then 3559 else 5320) else 3534) else (if a ≤ 285 then (if a ≤ 284 then 3522 else 3509) else 3497)) else
            (if a ≤ 289 then (if a ≤ 288 then (if a ≤ 287 then 3485 else 7515) else 3461) else (if a ≤ 290 then 3449 else 3437)))) else
        (if a ≤ 302 then
          (if a ≤ 297 then
            (if a ≤ 294 then (if a ≤ 293 then (if a ≤ 292 then 3425 else 3413) else 6803) else (if a ≤ 296 then (if a ≤ 295 then 3390 else 3379) else 5051)) else
            (if a ≤ 300 then (if a ≤ 299 then (if a ≤ 298 then 3356 else 3345) else 7249) else (if a ≤ 301 then 3323 else 3312))) else
          (if a ≤ 308 then
            (if a ≤ 305 then (if a ≤ 304 then (if a ≤ 303 then 3301 else 3290) else 3279) else (if a ≤ 307 then (if a ≤ 306 then 6536 else 3258) else 6494)) else
            (if a ≤ 311 then (if a ≤ 310 then (if a ≤ 309 then 3237 else 3226) else 3216) else (if a ≤ 312 then 6731 else 3195))))) else
      (if a ≤ 335 then
        (if a ≤ 324 then
          (if a ≤ 319 then
            (if a ≤ 316 then (if a ≤ 315 then (if a ≤ 314 then 3185 else 3175) else 3165) else (if a ≤ 318 then (if a ≤ 317 then 3155 else 6290) else 3135)) else
            (if a ≤ 322 then (if a ≤ 321 then (if a ≤ 320 then 3125 else 3116) else 3106) else (if a ≤ 323 then 3096 else 8231))) else
          (if a ≤ 330 then
            (if a ≤ 327 then (if a ≤ 326 then (if a ≤ 325 then 3077 else 3068) else 3059) else (if a ≤ 329 then (if a ≤ 328 then 3049 else 3040) else 8479)) else
            (if a ≤ 333 then (if a ≤ 332 then (if a ≤ 331 then 3022 else 3013) else 3004) else (if a ≤ 334 then 2995 else 2986)))) else
        (if a ≤ 346 then
          (if a ≤ 341 then
            (if a ≤ 338 then (if a ≤ 337 then (if a ≤ 336 then 5953 else 2968) else 5918) else (if a ≤ 340 then (if a ≤ 339 then 2950 else 5883) else 2933)) else
            (if a ≤ 344 then (if a ≤ 343 then (if a ≤ 342 then 5848 else 2916) else 2907) else (if a ≤ 345 then 4348 else 2891))) else
          (if a ≤ 352 then
            (if a ≤ 349 then (if a ≤ 348 then (if a ≤ 347 then 2882 else 4311) else 2866) else (if a ≤ 351 then (if a ≤ 350 then 2858 else 2850) else 2841)) else
            (if a ≤ 355 then (if a ≤ 354 then (if a ≤ 353 then 2833 else 2825) else 2817) else (if a ≤ 356 then 2809 else 2802))))))))
private theorem cert348 : BlockCertificate 348 357 1000000 weight348 := by decide +kernel
private theorem range348 : CheckedRange 348 357 := checked_range_of_weights weight348 cert348

theorem window_326_357 : CheckedRange 326 357 :=
  (adjacent_ranges range326 (adjacent_ranges range336 range348))

end Erdos542Packing
