module
public import Blocks

public section
namespace Erdos542Packing
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def weight389 (a : ℕ) : ℕ :=
  (if a ≤ 199 then
  (if a ≤ 99 then
    (if a ≤ 49 then
      (if a ≤ 24 then
        0 else
        (if a ≤ 37 then
          (if a ≤ 31 then
            0 else
            (if a ≤ 34 then 0 else (if a ≤ 36 then 0 else 1995))) else
          (if a ≤ 43 then
            0 else
            (if a ≤ 46 then 0 else (if a ≤ 48 then (if a ≤ 47 then 1571 else 0) else 0))))) else
      (if a ≤ 74 then
        (if a ≤ 62 then
          (if a ≤ 56 then
            0 else
            (if a ≤ 59 then (if a ≤ 58 then (if a ≤ 57 then 585 else 288) else 0) else 0)) else
          (if a ≤ 68 then
            0 else
            (if a ≤ 71 then (if a ≤ 70 then (if a ≤ 69 then 1951 else 0) else 0) else 0))) else
        (if a ≤ 87 then
          (if a ≤ 81 then
            (if a ≤ 78 then (if a ≤ 76 then 0 else (if a ≤ 77 then 0 else 713)) else (if a ≤ 80 then (if a ≤ 79 then 2110 else 0) else 0)) else
            (if a ≤ 84 then (if a ≤ 83 then (if a ≤ 82 then 1801 else 2009) else 0) else (if a ≤ 86 then (if a ≤ 85 then 514 else 0) else 2697))) else
          (if a ≤ 93 then
            (if a ≤ 90 then (if a ≤ 89 then (if a ≤ 88 then 0 else 1873) else 0) else (if a ≤ 92 then (if a ≤ 91 then 200 else 1812) else 0)) else
            (if a ≤ 96 then 0 else (if a ≤ 98 then (if a ≤ 97 then 1719 else 0) else 537)))))) else
    (if a ≤ 149 then
      (if a ≤ 124 then
        (if a ≤ 112 then
          (if a ≤ 106 then
            (if a ≤ 103 then (if a ≤ 101 then (if a ≤ 100 then 1789 else 1651) else (if a ≤ 102 then 0 else 1619)) else 0) else
            (if a ≤ 109 then (if a ≤ 108 then (if a ≤ 107 then 1558 else 0) else 1530) else (if a ≤ 111 then (if a ≤ 110 then 0 else 1502) else 0))) else
          (if a ≤ 118 then
            (if a ≤ 115 then (if a ≤ 114 then (if a ≤ 113 then 1475 else 1462) else 0) else 0) else
            (if a ≤ 121 then 0 else (if a ≤ 123 then (if a ≤ 122 then 3552 else 1123) else 0)))) else
        (if a ≤ 137 then
          (if a ≤ 131 then
            (if a ≤ 128 then (if a ≤ 126 then (if a ≤ 125 then 1334 else 0) else (if a ≤ 127 then 1313 else 0)) else (if a ≤ 130 then (if a ≤ 129 then 0 else 3847) else 3817)) else
            (if a ≤ 134 then (if a ≤ 133 then (if a ≤ 132 then 1894 else 0) else 3732) else (if a ≤ 136 then (if a ≤ 135 then 0 else 3677) else 3650))) else
          (if a ≤ 143 then
            (if a ≤ 140 then (if a ≤ 139 then (if a ≤ 138 then 3624 else 3598) else 0) else (if a ≤ 142 then (if a ≤ 141 then 1774 else 3522) else 0)) else
            (if a ≤ 146 then (if a ≤ 145 then 0 else 3425) else (if a ≤ 148 then (if a ≤ 147 then 3207 else 3379) else 3356))))) else
      (if a ≤ 174 then
        (if a ≤ 162 then
          (if a ≤ 156 then
            (if a ≤ 153 then (if a ≤ 151 then (if a ≤ 150 then 0 else 3312) else (if a ≤ 152 then 3290 else 1634)) else (if a ≤ 155 then (if a ≤ 154 then 1570 else 3226) else 0)) else
            (if a ≤ 159 then (if a ≤ 158 then (if a ≤ 157 then 3185 else 3165) else 0) else (if a ≤ 161 then (if a ≤ 160 then 1823 else 0) else 0))) else
          (if a ≤ 168 then
            (if a ≤ 165 then (if a ≤ 164 then (if a ≤ 163 then 3068 else 3049) else 0) else (if a ≤ 167 then (if a ≤ 166 then 3013 else 2995) else 1737)) else
            (if a ≤ 171 then (if a ≤ 170 then (if a ≤ 169 then 2959 else 0) else 2924) else (if a ≤ 173 then (if a ≤ 172 then 2907 else 2891) else 1437)))) else
        (if a ≤ 187 then
          (if a ≤ 181 then
            (if a ≤ 178 then (if a ≤ 176 then (if a ≤ 175 then 2858 else 2841) else (if a ≤ 177 then 0 else 2809)) else (if a ≤ 180 then (if a ≤ 179 then 2794 else 0) else 2763)) else
            (if a ≤ 184 then (if a ≤ 183 then (if a ≤ 182 then 0 else 2733) else 2718) else (if a ≤ 186 then (if a ≤ 185 then 2703 else 0) else 0))) else
          (if a ≤ 193 then
            (if a ≤ 190 then (if a ≤ 189 then (if a ≤ 188 then 2660 else 2646) else 0) else (if a ≤ 192 then (if a ≤ 191 then 2618 else 0) else 2591)) else
            (if a ≤ 196 then (if a ≤ 195 then (if a ≤ 194 then 2578 else 5129) else 5103) else (if a ≤ 198 then (if a ≤ 197 then 5077 else 5051) else 5026))))))) else
  (if a ≤ 299 then
    (if a ≤ 249 then
      (if a ≤ 224 then
        (if a ≤ 212 then
          (if a ≤ 206 then
            (if a ≤ 203 then (if a ≤ 201 then (if a ≤ 200 then 5000 else 4976) else (if a ≤ 202 then 4951 else 4927)) else (if a ≤ 205 then (if a ≤ 204 then 4902 else 4879) else 4855)) else
            (if a ≤ 209 then (if a ≤ 208 then (if a ≤ 207 then 4831 else 4808) else 4785) else (if a ≤ 211 then (if a ≤ 210 then 4762 else 4740) else 4717))) else
          (if a ≤ 218 then
            (if a ≤ 215 then (if a ≤ 214 then (if a ≤ 213 then 4695 else 4673) else 4652) else (if a ≤ 217 then (if a ≤ 216 then 4630 else 4609) else 4588)) else
            (if a ≤ 221 then (if a ≤ 220 then (if a ≤ 219 then 4567 else 4546) else 4525) else (if a ≤ 223 then (if a ≤ 222 then 4505 else 4485) else 4465)))) else
        (if a ≤ 237 then
          (if a ≤ 231 then
            (if a ≤ 228 then (if a ≤ 226 then (if a ≤ 225 then 4498 else 4425) else (if a ≤ 227 then 4406 else 4386)) else (if a ≤ 230 then (if a ≤ 229 then 4367 else 4348) else 4330)) else
            (if a ≤ 234 then (if a ≤ 233 then (if a ≤ 232 then 4311 else 4292) else 5699) else (if a ≤ 236 then (if a ≤ 235 then 4256 else 4238) else 4220))) else
          (if a ≤ 243 then
            (if a ≤ 240 then (if a ≤ 239 then (if a ≤ 238 then 5603 else 4185) else 4167) else (if a ≤ 242 then (if a ≤ 241 then 4150 else 4133) else 4116)) else
            (if a ≤ 246 then (if a ≤ 245 then (if a ≤ 244 then 4099 else 4082) else 4298) else (if a ≤ 248 then (if a ≤ 247 then 4049 else 4033) else 4017))))) else
      (if a ≤ 274 then
        (if a ≤ 262 then
          (if a ≤ 256 then
            (if a ≤ 253 then (if a ≤ 251 then (if a ≤ 250 then 4000 else 3985) else (if a ≤ 252 then 5821 else 3953)) else (if a ≤ 255 then (if a ≤ 254 then 3938 else 5369) else 3907)) else
            (if a ≤ 259 then (if a ≤ 258 then (if a ≤ 257 then 3892 else 6885) else 3862) else (if a ≤ 261 then (if a ≤ 260 then 3847 else 3832) else 3817))) else
          (if a ≤ 268 then
            (if a ≤ 265 then (if a ≤ 264 then (if a ≤ 263 then 3803 else 5682) else 3774) else (if a ≤ 267 then (if a ≤ 266 then 7519 else 3746) else 3732)) else
            (if a ≤ 271 then (if a ≤ 270 then (if a ≤ 269 then 3718 else 7408) else 3691) else (if a ≤ 273 then (if a ≤ 272 then 3677 else 5295) else 3650)))) else
        (if a ≤ 287 then
          (if a ≤ 281 then
            (if a ≤ 278 then (if a ≤ 276 then (if a ≤ 275 then 4979 else 3624) else (if a ≤ 277 then 3611 else 3598)) else (if a ≤ 280 then (if a ≤ 279 then 3585 else 7143) else 3559)) else
            (if a ≤ 284 then (if a ≤ 283 then (if a ≤ 282 then 5320 else 3534) else 3522) else (if a ≤ 286 then (if a ≤ 285 then 5264 else 6994) else 3485))) else
          (if a ≤ 293 then
            (if a ≤ 290 then (if a ≤ 289 then (if a ≤ 288 then 6945 else 3461) else 6897) else (if a ≤ 292 then (if a ≤ 291 then 3437 else 3425) else 3413)) else
            (if a ≤ 296 then (if a ≤ 295 then (if a ≤ 294 then 5103 else 3390) else 3379) else (if a ≤ 298 then (if a ≤ 297 then 4515 else 3356) else 3345)))))) else
    (if a ≤ 349 then
      (if a ≤ 324 then
        (if a ≤ 312 then
          (if a ≤ 306 then
            (if a ≤ 303 then (if a ≤ 301 then (if a ≤ 300 then 6945 else 3323) else (if a ≤ 302 then 3312 else 3301)) else (if a ≤ 305 then (if a ≤ 304 then 3290 else 3279) else 4902)) else
            (if a ≤ 309 then (if a ≤ 308 then (if a ≤ 307 then 3258 else 4925) else 3237) else (if a ≤ 311 then (if a ≤ 310 then 3226 else 3216) else 6411))) else
          (if a ≤ 318 then
            (if a ≤ 315 then (if a ≤ 314 then (if a ≤ 313 then 3195 else 3185) else 4762) else (if a ≤ 317 then (if a ≤ 316 then 3165 else 3155) else 7682)) else
            (if a ≤ 321 then (if a ≤ 320 then (if a ≤ 319 then 3135 else 6511) else 3116) else (if a ≤ 323 then (if a ≤ 322 then 6212 else 3096) else 8231)))) else
        (if a ≤ 337 then
          (if a ≤ 331 then
            (if a ≤ 328 then (if a ≤ 326 then (if a ≤ 325 then 3077 else 3068) else (if a ≤ 327 then 3059 else 3049)) else (if a ≤ 330 then (if a ≤ 329 then 3040 else 6061) else 3022)) else
            (if a ≤ 334 then (if a ≤ 333 then (if a ≤ 332 then 3013 else 3004) else 2995) else (if a ≤ 336 then (if a ≤ 335 then 2986 else 4514) else 2968))) else
          (if a ≤ 343 then
            (if a ≤ 340 then (if a ≤ 339 then (if a ≤ 338 then 2959 else 2950) else 5883) else (if a ≤ 342 then (if a ≤ 341 then 2933 else 2924) else 2916)) else
            (if a ≤ 346 then (if a ≤ 345 then (if a ≤ 344 then 2907 else 4348) else 2891) else (if a ≤ 348 then (if a ≤ 347 then 2882 else 4311) else 2866))))) else
      (if a ≤ 374 then
        (if a ≤ 362 then
          (if a ≤ 356 then
            (if a ≤ 353 then (if a ≤ 351 then (if a ≤ 350 then 2858 else 2850) else (if a ≤ 352 then 2841 else 2833)) else (if a ≤ 355 then (if a ≤ 354 then 9323 else 2817) else 2809)) else
            (if a ≤ 359 then (if a ≤ 358 then (if a ≤ 357 then 2802 else 2794) else 2786) else (if a ≤ 361 then (if a ≤ 360 then 5556 else 2771) else 2763))) else
          (if a ≤ 368 then
            (if a ≤ 365 then (if a ≤ 364 then (if a ≤ 363 then 4133 else 5495) else 2740) else (if a ≤ 367 then (if a ≤ 366 then 2733 else 2725) else 2718)) else
            (if a ≤ 371 then (if a ≤ 370 then (if a ≤ 369 then 2711 else 2703) else 2696) else (if a ≤ 373 then (if a ≤ 372 then 10650 else 2681) else 5348)))) else
        (if a ≤ 386 then
          (if a ≤ 380 then
            (if a ≤ 377 then (if a ≤ 376 then (if a ≤ 375 then 2667 else 2660) else 2653) else (if a ≤ 379 then (if a ≤ 378 then 2646 else 2639) else 5264)) else
            (if a ≤ 383 then (if a ≤ 382 then (if a ≤ 381 then 2625 else 2618) else 2611) else (if a ≤ 385 then (if a ≤ 384 then 5209 else 2598) else 2591))) else
          (if a ≤ 392 then
            (if a ≤ 389 then (if a ≤ 388 then (if a ≤ 387 then 2584 else 2578) else 2571) else (if a ≤ 391 then (if a ≤ 390 then 2565 else 2558) else 2552)) else
            (if a ≤ 395 then (if a ≤ 394 then (if a ≤ 393 then 2545 else 2539) else 2532) else (if a ≤ 397 then (if a ≤ 396 then 2526 else 2519) else 2513))))))))
private theorem cert389 : BlockCertificate 389 398 1000000 weight389 := by decide +kernel
private theorem range389 : CheckedRange 389 398 := checked_range_of_weights weight389 cert389

private def weight399 (a : ℕ) : ℕ :=
  (if a ≤ 205 then
  (if a ≤ 102 then
    (if a ≤ 51 then
      (if a ≤ 25 then
        0 else
        (if a ≤ 38 then
          (if a ≤ 32 then
            0 else
            (if a ≤ 35 then 0 else (if a ≤ 37 then (if a ≤ 36 then 0 else 1995) else 0))) else
          (if a ≤ 45 then
            0 else
            (if a ≤ 48 then (if a ≤ 47 then (if a ≤ 46 then 1205 else 1571) else 0) else 0)))) else
      (if a ≤ 77 then
        0 else
        (if a ≤ 90 then
          (if a ≤ 84 then
            (if a ≤ 81 then 0 else (if a ≤ 83 then (if a ≤ 82 then 0 else 2009) else 0)) else
            (if a ≤ 87 then (if a ≤ 86 then (if a ≤ 85 then 1915 else 1717) else 2697) else (if a ≤ 89 then (if a ≤ 88 then 0 else 1873) else 0))) else
          (if a ≤ 96 then
            (if a ≤ 93 then 0 else (if a ≤ 95 then (if a ≤ 94 then 0 else 1233) else 0)) else
            (if a ≤ 99 then (if a ≤ 98 then (if a ≤ 97 then 1719 else 0) else 0) else (if a ≤ 101 then (if a ≤ 100 then 0 else 1651) else 0)))))) else
    (if a ≤ 154 then
      (if a ≤ 128 then
        (if a ≤ 115 then
          (if a ≤ 109 then
            (if a ≤ 106 then (if a ≤ 104 then (if a ≤ 103 then 1619 else 0) else (if a ≤ 105 then 0 else 1393)) else (if a ≤ 108 then (if a ≤ 107 then 1558 else 0) else 1530)) else
            (if a ≤ 112 then (if a ≤ 111 then (if a ≤ 110 then 0 else 1502) else 0) else (if a ≤ 114 then (if a ≤ 113 then 1475 else 0) else 0))) else
          (if a ≤ 122 then
            (if a ≤ 119 then (if a ≤ 117 then (if a ≤ 116 then 0 else 1425) else (if a ≤ 118 then 1413 else 0)) else (if a ≤ 121 then 0 else 3552)) else
            (if a ≤ 125 then 0 else (if a ≤ 127 then (if a ≤ 126 then 0 else 1313) else 0)))) else
        (if a ≤ 141 then
          (if a ≤ 135 then
            (if a ≤ 132 then (if a ≤ 130 then 0 else (if a ≤ 131 then 1273 else 0)) else (if a ≤ 134 then (if a ≤ 133 then 0 else 3732) else 1852)) else
            (if a ≤ 138 then (if a ≤ 137 then (if a ≤ 136 then 3677 else 3650) else 0) else (if a ≤ 140 then (if a ≤ 139 then 3598 else 3572) else 0))) else
          (if a ≤ 148 then
            (if a ≤ 145 then (if a ≤ 143 then (if a ≤ 142 then 3522 else 0) else (if a ≤ 144 then 1737 else 0)) else (if a ≤ 147 then (if a ≤ 146 then 3425 else 0) else 3379)) else
            (if a ≤ 151 then (if a ≤ 150 then (if a ≤ 149 then 3356 else 1275) else 3312) else (if a ≤ 153 then (if a ≤ 152 then 3290 else 0) else 3247))))) else
      (if a ≤ 180 then
        (if a ≤ 167 then
          (if a ≤ 161 then
            (if a ≤ 158 then (if a ≤ 156 then (if a ≤ 155 then 3226 else 1603) else (if a ≤ 157 then 3185 else 3165)) else (if a ≤ 160 then (if a ≤ 159 then 2965 else 0) else 3106)) else
            (if a ≤ 164 then (if a ≤ 163 then (if a ≤ 162 then 0 else 3068) else 3049) else (if a ≤ 166 then (if a ≤ 165 then 2722 else 3013) else 2995))) else
          (if a ≤ 174 then
            (if a ≤ 171 then (if a ≤ 169 then (if a ≤ 168 then 0 else 2959) else (if a ≤ 170 then 2497 else 0)) else (if a ≤ 173 then (if a ≤ 172 then 2907 else 2891) else 0)) else
            (if a ≤ 177 then (if a ≤ 176 then (if a ≤ 175 then 2715 else 0) else 5085) else (if a ≤ 179 then (if a ≤ 178 then 2809 else 2794) else 0)))) else
        (if a ≤ 193 then
          (if a ≤ 187 then
            (if a ≤ 184 then (if a ≤ 182 then (if a ≤ 181 then 2763 else 0) else (if a ≤ 183 then 2733 else 2718)) else (if a ≤ 186 then (if a ≤ 185 then 2703 else 0) else 0)) else
            (if a ≤ 190 then (if a ≤ 189 then (if a ≤ 188 then 2660 else 0) else 3112) else (if a ≤ 192 then (if a ≤ 191 then 2618 else 0) else 2591))) else
          (if a ≤ 199 then
            (if a ≤ 196 then (if a ≤ 195 then (if a ≤ 194 then 2578 else 1344) else 0) else (if a ≤ 198 then (if a ≤ 197 then 2539 else 0) else 2513)) else
            (if a ≤ 202 then (if a ≤ 201 then (if a ≤ 200 then 5000 else 4976) else 4951) else (if a ≤ 204 then (if a ≤ 203 then 4927 else 4902) else 4879))))))) else
  (if a ≤ 308 then
    (if a ≤ 257 then
      (if a ≤ 231 then
        (if a ≤ 218 then
          (if a ≤ 212 then
            (if a ≤ 209 then (if a ≤ 207 then (if a ≤ 206 then 4855 else 4831) else (if a ≤ 208 then 4808 else 4785)) else (if a ≤ 211 then (if a ≤ 210 then 4762 else 4740) else 4717)) else
            (if a ≤ 215 then (if a ≤ 214 then (if a ≤ 213 then 4695 else 4673) else 4652) else (if a ≤ 217 then (if a ≤ 216 then 4630 else 4609) else 4588))) else
          (if a ≤ 225 then
            (if a ≤ 222 then (if a ≤ 220 then (if a ≤ 219 then 4567 else 4546) else (if a ≤ 221 then 4525 else 4505)) else (if a ≤ 224 then (if a ≤ 223 then 4485 else 4465) else 4498)) else
            (if a ≤ 228 then (if a ≤ 227 then (if a ≤ 226 then 4425 else 4406) else 4386) else (if a ≤ 230 then (if a ≤ 229 then 4367 else 5798) else 4330)))) else
        (if a ≤ 244 then
          (if a ≤ 238 then
            (if a ≤ 235 then (if a ≤ 233 then (if a ≤ 232 then 4311 else 4292) else (if a ≤ 234 then 4274 else 4256)) else (if a ≤ 237 then (if a ≤ 236 then 4238 else 4220) else 4202)) else
            (if a ≤ 241 then (if a ≤ 240 then (if a ≤ 239 then 4185 else 5720) else 4150) else (if a ≤ 243 then (if a ≤ 242 then 5340 else 4116) else 4099))) else
          (if a ≤ 251 then
            (if a ≤ 248 then (if a ≤ 246 then (if a ≤ 245 then 4082 else 7221) else (if a ≤ 247 then 4049 else 4033)) else (if a ≤ 250 then (if a ≤ 249 then 4017 else 5334) else 3985)) else
            (if a ≤ 254 then (if a ≤ 253 then (if a ≤ 252 then 5821 else 3953) else 3938) else (if a ≤ 256 then (if a ≤ 255 then 3969 else 3907) else 3892))))) else
      (if a ≤ 283 then
        (if a ≤ 270 then
          (if a ≤ 264 then
            (if a ≤ 261 then (if a ≤ 259 then (if a ≤ 258 then 5168 else 3862) else (if a ≤ 260 then 3847 else 3832)) else (if a ≤ 263 then (if a ≤ 262 then 3817 else 3803) else 5682)) else
            (if a ≤ 267 then (if a ≤ 266 then (if a ≤ 265 then 3774 else 3760) else 3746) else (if a ≤ 269 then (if a ≤ 268 then 3732 else 3718) else 5556))) else
          (if a ≤ 277 then
            (if a ≤ 274 then (if a ≤ 272 then (if a ≤ 271 then 3691 else 3677) else (if a ≤ 273 then 5495 else 3650)) else (if a ≤ 276 then (if a ≤ 275 then 3773 else 7247) else 3611)) else
            (if a ≤ 280 then (if a ≤ 279 then (if a ≤ 278 then 3598 else 3585) else 3572) else (if a ≤ 282 then (if a ≤ 281 then 3559 else 7093) else 3534)))) else
        (if a ≤ 296 then
          (if a ≤ 290 then
            (if a ≤ 287 then (if a ≤ 285 then (if a ≤ 284 then 3522 else 3551) else (if a ≤ 286 then 6994 else 3485)) else (if a ≤ 289 then (if a ≤ 288 then 5209 else 3461) else 6897)) else
            (if a ≤ 293 then (if a ≤ 292 then (if a ≤ 291 then 3437 else 3425) else 3413) else (if a ≤ 295 then (if a ≤ 294 then 8310 else 3390) else 3379))) else
          (if a ≤ 302 then
            (if a ≤ 299 then (if a ≤ 298 then (if a ≤ 297 then 5051 else 3356) else 3345) else (if a ≤ 301 then (if a ≤ 300 then 5393 else 3323) else 3312)) else
            (if a ≤ 305 then (if a ≤ 304 then (if a ≤ 303 then 3301 else 3290) else 3279) else (if a ≤ 307 then (if a ≤ 306 then 6536 else 3258) else 3247)))))) else
    (if a ≤ 359 then
      (if a ≤ 334 then
        (if a ≤ 321 then
          (if a ≤ 315 then
            (if a ≤ 312 then (if a ≤ 310 then (if a ≤ 309 then 3237 else 3226) else (if a ≤ 311 then 3216 else 4808)) else (if a ≤ 314 then (if a ≤ 313 then 3195 else 3185) else 4762)) else
            (if a ≤ 318 then (if a ≤ 317 then (if a ≤ 316 then 3165 else 3155) else 3325) else (if a ≤ 320 then (if a ≤ 319 then 3135 else 6781) else 3116))) else
          (if a ≤ 328 then
            (if a ≤ 325 then (if a ≤ 323 then (if a ≤ 322 then 3106 else 3096) else (if a ≤ 324 then 8231 else 6350)) else (if a ≤ 327 then (if a ≤ 326 then 3068 else 3059) else 3049)) else
            (if a ≤ 331 then (if a ≤ 330 then (if a ≤ 329 then 3040 else 4546) else 3022) else (if a ≤ 333 then (if a ≤ 332 then 3013 else 3004) else 2995)))) else
        (if a ≤ 347 then
          (if a ≤ 341 then
            (if a ≤ 338 then (if a ≤ 336 then (if a ≤ 335 then 2986 else 6085) else (if a ≤ 337 then 2968 else 2959)) else (if a ≤ 340 then (if a ≤ 339 then 2950 else 3387) else 2933)) else
            (if a ≤ 344 then (if a ≤ 343 then (if a ≤ 342 then 5848 else 2916) else 2907) else (if a ≤ 346 then (if a ≤ 345 then 2899 else 2891) else 2882))) else
          (if a ≤ 353 then
            (if a ≤ 350 then (if a ≤ 349 then (if a ≤ 348 then 6035 else 2866) else 3000) else (if a ≤ 352 then (if a ≤ 351 then 2850 else 5682) else 2833)) else
            (if a ≤ 356 then (if a ≤ 355 then (if a ≤ 354 then 2825 else 2817) else 2809) else (if a ≤ 358 then (if a ≤ 357 then 4202 else 2794) else 2786))))) else
      (if a ≤ 385 then
        (if a ≤ 372 then
          (if a ≤ 366 then
            (if a ≤ 363 then (if a ≤ 361 then (if a ≤ 360 then 5556 else 2771) else (if a ≤ 362 then 2763 else 2925)) else (if a ≤ 365 then (if a ≤ 364 then 5495 else 2740) else 2733)) else
            (if a ≤ 369 then (if a ≤ 368 then (if a ≤ 367 then 2725 else 2718) else 2711) else (if a ≤ 371 then (if a ≤ 370 then 2703 else 2696) else 10650))) else
          (if a ≤ 379 then
            (if a ≤ 376 then (if a ≤ 374 then (if a ≤ 373 then 2681 else 5348) else (if a ≤ 375 then 2667 else 2660)) else (if a ≤ 378 then (if a ≤ 377 then 2653 else 5292) else 2639)) else
            (if a ≤ 382 then (if a ≤ 381 then (if a ≤ 380 then 2632 else 2625) else 2618) else (if a ≤ 384 then (if a ≤ 383 then 2611 else 5209) else 2598)))) else
        (if a ≤ 398 then
          (if a ≤ 392 then
            (if a ≤ 389 then (if a ≤ 387 then (if a ≤ 386 then 2591 else 2584) else (if a ≤ 388 then 2578 else 2571)) else (if a ≤ 391 then (if a ≤ 390 then 3847 else 2558) else 5103)) else
            (if a ≤ 395 then (if a ≤ 394 then (if a ≤ 393 then 2545 else 2539) else 2532) else (if a ≤ 397 then (if a ≤ 396 then 5051 else 2519) else 2513))) else
          (if a ≤ 404 then
            (if a ≤ 401 then (if a ≤ 400 then (if a ≤ 399 then 3760 else 2500) else 2494) else (if a ≤ 403 then (if a ≤ 402 then 2488 else 2482) else 2476)) else
            (if a ≤ 407 then (if a ≤ 406 then (if a ≤ 405 then 2470 else 2464) else 2458) else (if a ≤ 409 then (if a ≤ 408 then 2451 else 2445) else 2440))))))))
private theorem cert399 : BlockCertificate 399 410 1000000 weight399 := by decide +kernel
private theorem range399 : CheckedRange 399 410 := checked_range_of_weights weight399 cert399

private def weight411 (a : ℕ) : ℕ :=
  (if a ≤ 211 then
  (if a ≤ 105 then
    (if a ≤ 52 then
      (if a ≤ 26 then
        0 else
        (if a ≤ 39 then
          0 else
          (if a ≤ 46 then
            (if a ≤ 43 then (if a ≤ 41 then (if a ≤ 40 then 0 else 1801) else (if a ≤ 42 then 0 else 1071)) else 0) else
            (if a ≤ 49 then (if a ≤ 48 then 0 else 1507) else 0)))) else
      (if a ≤ 79 then
        (if a ≤ 66 then
          (if a ≤ 59 then
            (if a ≤ 56 then (if a ≤ 54 then (if a ≤ 53 then 1393 else 0) else 0) else 0) else
            (if a ≤ 63 then 0 else (if a ≤ 65 then (if a ≤ 64 then 261 else 0) else 0))) else
          0) else
        (if a ≤ 92 then
          (if a ≤ 86 then
            (if a ≤ 83 then (if a ≤ 81 then 0 else (if a ≤ 82 then 0 else 2009)) else 0) else
            (if a ≤ 89 then (if a ≤ 88 then 0 else 1873) else 0)) else
          (if a ≤ 99 then
            (if a ≤ 96 then (if a ≤ 94 then (if a ≤ 93 then 0 else 1571) else 0) else (if a ≤ 98 then (if a ≤ 97 then 1719 else 0) else 0)) else
            (if a ≤ 102 then (if a ≤ 101 then (if a ≤ 100 then 0 else 1651) else 0) else (if a ≤ 104 then (if a ≤ 103 then 1619 else 0) else 0)))))) else
    (if a ≤ 158 then
      (if a ≤ 132 then
        (if a ≤ 119 then
          (if a ≤ 112 then
            (if a ≤ 109 then (if a ≤ 107 then (if a ≤ 106 then 0 else 1558) else (if a ≤ 108 then 0 else 1530)) else (if a ≤ 111 then (if a ≤ 110 then 0 else 1502) else 0)) else
            (if a ≤ 116 then (if a ≤ 114 then (if a ≤ 113 then 1475 else 0) else (if a ≤ 115 then 0 else 1069)) else (if a ≤ 118 then (if a ≤ 117 then 0 else 1413) else 0))) else
          (if a ≤ 126 then
            (if a ≤ 123 then (if a ≤ 121 then (if a ≤ 120 then 0 else 2) else (if a ≤ 122 then 3552 else 1356)) else (if a ≤ 125 then (if a ≤ 124 then 0 else 1334) else 0)) else
            (if a ≤ 129 then (if a ≤ 128 then (if a ≤ 127 then 1313 else 0) else 0) else (if a ≤ 131 then (if a ≤ 130 then 992 else 1273) else 0)))) else
        (if a ≤ 145 then
          (if a ≤ 139 then
            (if a ≤ 136 then 0 else (if a ≤ 138 then (if a ≤ 137 then 1217 else 1812) else 3598)) else
            (if a ≤ 142 then (if a ≤ 141 then (if a ≤ 140 then 1727 else 3344) else 3522) else 0)) else
          (if a ≤ 152 then
            (if a ≤ 149 then (if a ≤ 147 then (if a ≤ 146 then 3425 else 0) else (if a ≤ 148 then 3379 else 3356)) else (if a ≤ 151 then (if a ≤ 150 then 208 else 3312) else 3290)) else
            (if a ≤ 155 then (if a ≤ 154 then (if a ≤ 153 then 375 else 2363) else 2523) else (if a ≤ 157 then (if a ≤ 156 then 1603 else 3185) else 3165))))) else
      (if a ≤ 185 then
        (if a ≤ 172 then
          (if a ≤ 165 then
            (if a ≤ 162 then 0 else (if a ≤ 164 then (if a ≤ 163 then 3068 else 3049) else 1677)) else
            (if a ≤ 169 then (if a ≤ 167 then (if a ≤ 166 then 3013 else 2995) else 0) else (if a ≤ 171 then 0 else 2907))) else
          (if a ≤ 179 then
            (if a ≤ 176 then (if a ≤ 174 then (if a ≤ 173 then 2891 else 4421) else 0) else (if a ≤ 178 then (if a ≤ 177 then 5085 else 2809) else 2794)) else
            (if a ≤ 182 then (if a ≤ 181 then (if a ≤ 180 then 1874 else 2763) else 1328) else (if a ≤ 184 then (if a ≤ 183 then 0 else 2718) else 2703)))) else
        (if a ≤ 198 then
          (if a ≤ 192 then
            (if a ≤ 189 then (if a ≤ 187 then (if a ≤ 186 then 4136 else 2674) else (if a ≤ 188 then 2660 else 2646)) else (if a ≤ 191 then (if a ≤ 190 then 2632 else 2618) else 1303)) else
            (if a ≤ 195 then (if a ≤ 194 then (if a ≤ 193 then 2591 else 2578) else 2335) else (if a ≤ 197 then (if a ≤ 196 then 0 else 2539) else 2561))) else
          (if a ≤ 205 then
            (if a ≤ 202 then (if a ≤ 200 then (if a ≤ 199 then 2513 else 0) else (if a ≤ 201 then 4478 else 2476)) else (if a ≤ 204 then (if a ≤ 203 then 0 else 1226) else 2440)) else
            (if a ≤ 208 then (if a ≤ 207 then (if a ≤ 206 then 4855 else 4831) else 4808) else (if a ≤ 210 then (if a ≤ 209 then 4785 else 4895) else 4740))))))) else
  (if a ≤ 317 then
    (if a ≤ 264 then
      (if a ≤ 238 then
        (if a ≤ 225 then
          (if a ≤ 218 then
            (if a ≤ 215 then (if a ≤ 213 then (if a ≤ 212 then 4717 else 4695) else (if a ≤ 214 then 4673 else 4652)) else (if a ≤ 217 then (if a ≤ 216 then 4630 else 4609) else 4588)) else
            (if a ≤ 222 then (if a ≤ 220 then (if a ≤ 219 then 4567 else 4708) else (if a ≤ 221 then 4525 else 4505)) else (if a ≤ 224 then (if a ≤ 223 then 4485 else 4465) else 4445))) else
          (if a ≤ 232 then
            (if a ≤ 229 then (if a ≤ 227 then (if a ≤ 226 then 4425 else 4406) else (if a ≤ 228 then 4386 else 4367)) else (if a ≤ 231 then (if a ≤ 230 then 4348 else 4330) else 4311)) else
            (if a ≤ 235 then (if a ≤ 234 then (if a ≤ 233 then 4292 else 4274) else 4256) else (if a ≤ 237 then (if a ≤ 236 then 4238 else 4220) else 4202)))) else
        (if a ≤ 251 then
          (if a ≤ 245 then
            (if a ≤ 242 then (if a ≤ 240 then (if a ≤ 239 then 4185 else 4167) else (if a ≤ 241 then 4150 else 4133)) else (if a ≤ 244 then (if a ≤ 243 then 4116 else 4099) else 4082)) else
            (if a ≤ 248 then (if a ≤ 247 then (if a ≤ 246 then 4066 else 4049) else 4033) else (if a ≤ 250 then (if a ≤ 249 then 4017 else 4000) else 3985))) else
          (if a ≤ 258 then
            (if a ≤ 255 then (if a ≤ 253 then (if a ≤ 252 then 5953 else 3953) else (if a ≤ 254 then 3938 else 3969)) else (if a ≤ 257 then (if a ≤ 256 then 3907 else 3892) else 5814)) else
            (if a ≤ 261 then (if a ≤ 260 then (if a ≤ 259 then 3862 else 3847) else 3832) else (if a ≤ 263 then (if a ≤ 262 then 3817 else 3803) else 5682))))) else
      (if a ≤ 291 then
        (if a ≤ 278 then
          (if a ≤ 271 then
            (if a ≤ 268 then (if a ≤ 266 then (if a ≤ 265 then 3774 else 5013) else (if a ≤ 267 then 3746 else 3732)) else (if a ≤ 270 then (if a ≤ 269 then 3718 else 5071) else 3691)) else
            (if a ≤ 275 then (if a ≤ 273 then (if a ≤ 272 then 3677 else 5495) else (if a ≤ 274 then 3650 else 4817)) else (if a ≤ 277 then (if a ≤ 276 then 5435 else 3611) else 3598))) else
          (if a ≤ 285 then
            (if a ≤ 282 then (if a ≤ 280 then (if a ≤ 279 then 3585 else 5417) else (if a ≤ 281 then 3559 else 3749)) else (if a ≤ 284 then (if a ≤ 283 then 3534 else 3522) else 5264)) else
            (if a ≤ 288 then (if a ≤ 287 then (if a ≤ 286 then 6994 else 3485) else 6945) else (if a ≤ 290 then (if a ≤ 289 then 3461 else 6897) else 3437)))) else
        (if a ≤ 304 then
          (if a ≤ 298 then
            (if a ≤ 295 then (if a ≤ 293 then (if a ≤ 292 then 3425 else 3413) else (if a ≤ 294 then 6803 else 3390)) else (if a ≤ 297 then (if a ≤ 296 then 3379 else 5016) else 3356)) else
            (if a ≤ 301 then (if a ≤ 300 then (if a ≤ 299 then 3345 else 6460) else 3323) else (if a ≤ 303 then (if a ≤ 302 then 3312 else 3301) else 3290))) else
          (if a ≤ 311 then
            (if a ≤ 308 then (if a ≤ 306 then (if a ≤ 305 then 3279 else 6162) else (if a ≤ 307 then 3258 else 4132)) else (if a ≤ 310 then (if a ≤ 309 then 3237 else 3930) else 3216)) else
            (if a ≤ 314 then (if a ≤ 313 then (if a ≤ 312 then 4808 else 3195) else 3185) else (if a ≤ 316 then (if a ≤ 315 then 4630 else 3165) else 3155)))))) else
    (if a ≤ 370 then
      (if a ≤ 344 then
        (if a ≤ 331 then
          (if a ≤ 324 then
            (if a ≤ 321 then (if a ≤ 319 then (if a ≤ 318 then 6290 else 3135) else (if a ≤ 320 then 6250 else 3116)) else (if a ≤ 323 then (if a ≤ 322 then 6212 else 3096) else 6173)) else
            (if a ≤ 328 then (if a ≤ 326 then (if a ≤ 325 then 5358 else 3068) else (if a ≤ 327 then 3059 else 3049)) else (if a ≤ 330 then (if a ≤ 329 then 3040 else 4384) else 3022))) else
          (if a ≤ 338 then
            (if a ≤ 335 then (if a ≤ 333 then (if a ≤ 332 then 3013 else 3004) else (if a ≤ 334 then 2995 else 2986)) else (if a ≤ 337 then (if a ≤ 336 then 5953 else 2968) else 5918)) else
            (if a ≤ 341 then (if a ≤ 340 then (if a ≤ 339 then 2950 else 7797) else 2933) else (if a ≤ 343 then (if a ≤ 342 then 5848 else 2916) else 2907)))) else
        (if a ≤ 357 then
          (if a ≤ 351 then
            (if a ≤ 348 then (if a ≤ 346 then (if a ≤ 345 then 5553 else 2891) else (if a ≤ 347 then 2882 else 3243)) else (if a ≤ 350 then (if a ≤ 349 then 2866 else 5715) else 4274)) else
            (if a ≤ 354 then (if a ≤ 353 then (if a ≤ 352 then 5682 else 2833) else 2825) else (if a ≤ 356 then (if a ≤ 355 then 2817 else 2809) else 4202))) else
          (if a ≤ 364 then
            (if a ≤ 361 then (if a ≤ 359 then (if a ≤ 358 then 2794 else 2786) else (if a ≤ 360 then 4167 else 2771)) else (if a ≤ 363 then (if a ≤ 362 then 2763 else 4131) else 4167)) else
            (if a ≤ 367 then (if a ≤ 366 then (if a ≤ 365 then 2740 else 5465) else 2725) else (if a ≤ 369 then (if a ≤ 368 then 2718 else 2711) else 2703))))) else
      (if a ≤ 397 then
        (if a ≤ 384 then
          (if a ≤ 377 then
            (if a ≤ 374 then (if a ≤ 372 then (if a ≤ 371 then 2696 else 4033) else (if a ≤ 373 then 2681 else 2674)) else (if a ≤ 376 then (if a ≤ 375 then 2667 else 2660) else 2653)) else
            (if a ≤ 381 then (if a ≤ 379 then (if a ≤ 378 then 2646 else 2639) else (if a ≤ 380 then 2632 else 2625)) else (if a ≤ 383 then (if a ≤ 382 then 2618 else 2611) else 3907))) else
          (if a ≤ 391 then
            (if a ≤ 388 then (if a ≤ 386 then (if a ≤ 385 then 2598 else 2591) else (if a ≤ 387 then 2584 else 2578)) else (if a ≤ 390 then (if a ≤ 389 then 2571 else 2855) else 2558)) else
            (if a ≤ 394 then (if a ≤ 393 then (if a ≤ 392 then 5103 else 2545) else 2539) else (if a ≤ 396 then (if a ≤ 395 then 2532 else 2526) else 2519)))) else
        (if a ≤ 410 then
          (if a ≤ 404 then
            (if a ≤ 401 then (if a ≤ 399 then (if a ≤ 398 then 2513 else 2507) else (if a ≤ 400 then 5000 else 2494)) else (if a ≤ 403 then (if a ≤ 402 then 3732 else 2482) else 2476)) else
            (if a ≤ 407 then (if a ≤ 406 then (if a ≤ 405 then 2470 else 4927) else 2458) else (if a ≤ 409 then (if a ≤ 408 then 3677 else 2445) else 2440))) else
          (if a ≤ 417 then
            (if a ≤ 414 then (if a ≤ 412 then (if a ≤ 411 then 2434 else 2428) else (if a ≤ 413 then 2422 else 2416)) else (if a ≤ 416 then (if a ≤ 415 then 2410 else 2404) else 2399)) else
            (if a ≤ 420 then (if a ≤ 419 then (if a ≤ 418 then 2393 else 2387) else 2381) else (if a ≤ 422 then (if a ≤ 421 then 2376 else 2370) else 2365))))))))
private theorem cert411 : BlockCertificate 411 423 1000000 weight411 := by decide +kernel
private theorem range411 : CheckedRange 411 423 := checked_range_of_weights weight411 cert411

theorem window_389_423 : CheckedRange 389 423 :=
  (adjacent_ranges range389 (adjacent_ranges range399 range411))

end Erdos542Packing
