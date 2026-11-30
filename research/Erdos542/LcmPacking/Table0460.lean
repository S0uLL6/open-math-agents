module
public import Blocks

public section
namespace Erdos542Packing
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def weight460 (a : ℕ) : ℕ :=
  (if a ≤ 236 then
  (if a ≤ 118 then
    (if a ≤ 59 then
      (if a ≤ 29 then
        0 else
        (if a ≤ 44 then
          (if a ≤ 37 then
            0 else
            (if a ≤ 41 then 0 else (if a ≤ 43 then (if a ≤ 42 then 0 else 1717) else 0))) else
          0)) else
      (if a ≤ 89 then
        (if a ≤ 74 then
          (if a ≤ 67 then
            0 else
            (if a ≤ 71 then 0 else (if a ≤ 73 then (if a ≤ 72 then 0 else 2969) else 2917))) else
          0) else
        (if a ≤ 104 then
          (if a ≤ 97 then
            (if a ≤ 93 then 0 else (if a ≤ 95 then (if a ≤ 94 then 1571 else 0) else (if a ≤ 96 then 0 else 1719))) else
            (if a ≤ 101 then (if a ≤ 99 then (if a ≤ 98 then 866 else 1431) else (if a ≤ 100 then 0 else 1651)) else (if a ≤ 103 then (if a ≤ 102 then 0 else 1619) else 0))) else
          (if a ≤ 111 then
            (if a ≤ 108 then (if a ≤ 106 then 0 else (if a ≤ 107 then 1558 else 0)) else (if a ≤ 110 then (if a ≤ 109 then 1530 else 0) else 0)) else
            (if a ≤ 115 then (if a ≤ 113 then (if a ≤ 112 then 0 else 1475) else 0) else (if a ≤ 117 then (if a ≤ 116 then 1437 else 0) else 1252)))))) else
    (if a ≤ 177 then
      (if a ≤ 148 then
        (if a ≤ 133 then
          (if a ≤ 126 then
            (if a ≤ 122 then (if a ≤ 120 then 0 else (if a ≤ 121 then 1378 else 1210)) else (if a ≤ 124 then (if a ≤ 123 then 1356 else 0) else 0)) else
            (if a ≤ 130 then (if a ≤ 128 then (if a ≤ 127 then 1313 else 0) else (if a ≤ 129 then 1292 else 0)) else (if a ≤ 132 then (if a ≤ 131 then 1273 else 0) else 0))) else
          (if a ≤ 141 then
            (if a ≤ 137 then (if a ≤ 135 then (if a ≤ 134 then 3234 else 0) else (if a ≤ 136 then 0 else 1217)) else (if a ≤ 139 then (if a ≤ 138 then 1964 else 1200) else (if a ≤ 140 then 0 else 980))) else
            (if a ≤ 145 then (if a ≤ 143 then 0 else (if a ≤ 144 then 0 else 2697)) else (if a ≤ 147 then (if a ≤ 146 then 0 else 299) else 0)))) else
        (if a ≤ 163 then
          (if a ≤ 156 then
            (if a ≤ 152 then (if a ≤ 150 then (if a ≤ 149 then 1119 else 0) else (if a ≤ 151 then 1104 else 0)) else (if a ≤ 154 then (if a ≤ 153 then 0 else 1570) else 0)) else
            (if a ≤ 160 then (if a ≤ 158 then (if a ≤ 157 then 3185 else 3165) else (if a ≤ 159 then 0 else 3125)) else (if a ≤ 162 then (if a ≤ 161 then 3106 else 1544) else 3068))) else
          (if a ≤ 170 then
            (if a ≤ 167 then (if a ≤ 165 then (if a ≤ 164 then 3049 else 0) else (if a ≤ 166 then 3013 else 2995)) else 0) else
            (if a ≤ 174 then (if a ≤ 172 then (if a ≤ 171 then 1462 else 2907) else (if a ≤ 173 then 2891 else 2874)) else (if a ≤ 176 then (if a ≤ 175 then 0 else 2841) else 2664))))) else
      (if a ≤ 207 then
        (if a ≤ 192 then
          (if a ≤ 185 then
            (if a ≤ 181 then (if a ≤ 179 then (if a ≤ 178 then 2809 else 2794) else (if a ≤ 180 then 0 else 2763)) else (if a ≤ 183 then (if a ≤ 182 then 1328 else 0) else (if a ≤ 184 then 2718 else 0))) else
            (if a ≤ 189 then (if a ≤ 187 then 0 else (if a ≤ 188 then 2660 else 401)) else (if a ≤ 191 then (if a ≤ 190 then 1494 else 2618) else 0))) else
          (if a ≤ 200 then
            (if a ≤ 196 then (if a ≤ 194 then (if a ≤ 193 then 2591 else 2578) else (if a ≤ 195 then 1283 else 0)) else (if a ≤ 198 then (if a ≤ 197 then 2539 else 1516) else (if a ≤ 199 then 2513 else 2500))) else
            (if a ≤ 204 then (if a ≤ 202 then (if a ≤ 201 then 0 else 2476) else (if a ≤ 203 then 2464 else 0)) else (if a ≤ 206 then (if a ≤ 205 then 2440 else 2428) else 2992)))) else
        (if a ≤ 222 then
          (if a ≤ 215 then
            (if a ≤ 211 then (if a ≤ 209 then (if a ≤ 208 then 0 else 1266) else (if a ≤ 210 then 1191 else 2370)) else (if a ≤ 213 then (if a ≤ 212 then 2359 else 0) else (if a ≤ 214 then 2337 else 2326))) else
            (if a ≤ 219 then (if a ≤ 217 then 0 else (if a ≤ 218 then 2294 else 0)) else (if a ≤ 221 then (if a ≤ 220 then 2273 else 2263) else 2628))) else
          (if a ≤ 229 then
            (if a ≤ 226 then (if a ≤ 224 then (if a ≤ 223 then 2243 else 1079) else (if a ≤ 225 then 0 else 2213)) else (if a ≤ 228 then (if a ≤ 227 then 2203 else 0) else 2184)) else
            (if a ≤ 233 then (if a ≤ 231 then (if a ≤ 230 then 3023 else 4330) else (if a ≤ 232 then 4311 else 4292)) else (if a ≤ 235 then (if a ≤ 234 then 4274 else 4256) else 4238))))))) else
  (if a ≤ 354 then
    (if a ≤ 295 then
      (if a ≤ 266 then
        (if a ≤ 251 then
          (if a ≤ 244 then
            (if a ≤ 240 then (if a ≤ 238 then (if a ≤ 237 then 4220 else 4700) else (if a ≤ 239 then 4185 else 4167)) else (if a ≤ 242 then (if a ≤ 241 then 4150 else 4133) else (if a ≤ 243 then 4116 else 4099))) else
            (if a ≤ 248 then (if a ≤ 246 then (if a ≤ 245 then 4723 else 4066) else (if a ≤ 247 then 4049 else 4033)) else (if a ≤ 250 then (if a ≤ 249 then 4017 else 4000) else 3985))) else
          (if a ≤ 259 then
            (if a ≤ 255 then (if a ≤ 253 then (if a ≤ 252 then 3969 else 3953) else (if a ≤ 254 then 3938 else 3922)) else (if a ≤ 257 then (if a ≤ 256 then 3907 else 3892) else (if a ≤ 258 then 3876 else 3862))) else
            (if a ≤ 263 then (if a ≤ 261 then (if a ≤ 260 then 3847 else 3832) else (if a ≤ 262 then 3817 else 3803)) else (if a ≤ 265 then (if a ≤ 264 then 3788 else 3774) else 3760)))) else
        (if a ≤ 281 then
          (if a ≤ 274 then
            (if a ≤ 270 then (if a ≤ 268 then (if a ≤ 267 then 3746 else 3732) else (if a ≤ 269 then 3718 else 3704)) else (if a ≤ 272 then (if a ≤ 271 then 3691 else 3677) else (if a ≤ 273 then 3664 else 3650))) else
            (if a ≤ 278 then (if a ≤ 276 then (if a ≤ 275 then 4979 else 3624) else (if a ≤ 277 then 3611 else 3598)) else (if a ≤ 280 then (if a ≤ 279 then 3585 else 3572) else 3559))) else
          (if a ≤ 288 then
            (if a ≤ 285 then (if a ≤ 283 then (if a ≤ 282 then 3749 else 3534) else (if a ≤ 284 then 3522 else 3551)) else (if a ≤ 287 then (if a ≤ 286 then 3497 else 3485) else 5209)) else
            (if a ≤ 292 then (if a ≤ 290 then (if a ≤ 289 then 3461 else 3449) else (if a ≤ 291 then 3437 else 3425)) else (if a ≤ 294 then (if a ≤ 293 then 3413 else 4237) else 3390))))) else
      (if a ≤ 325 then
        (if a ≤ 310 then
          (if a ≤ 303 then
            (if a ≤ 299 then (if a ≤ 297 then (if a ≤ 296 then 3379 else 3368) else (if a ≤ 298 then 3356 else 3345)) else (if a ≤ 301 then (if a ≤ 300 then 5000 else 3323) else (if a ≤ 302 then 3312 else 3301))) else
            (if a ≤ 307 then (if a ≤ 305 then (if a ≤ 304 then 3290 else 3279) else (if a ≤ 306 then 4358 else 3258)) else (if a ≤ 309 then (if a ≤ 308 then 4925 else 3237) else 6452))) else
          (if a ≤ 318 then
            (if a ≤ 314 then (if a ≤ 312 then (if a ≤ 311 then 3216 else 6411) else (if a ≤ 313 then 3195 else 3185)) else (if a ≤ 316 then (if a ≤ 315 then 4762 else 3165) else (if a ≤ 317 then 3155 else 7682))) else
            (if a ≤ 322 then (if a ≤ 320 then (if a ≤ 319 then 3135 else 3125) else (if a ≤ 321 then 3116 else 3106)) else (if a ≤ 324 then (if a ≤ 323 then 3096 else 4630) else 4213)))) else
        (if a ≤ 340 then
          (if a ≤ 333 then
            (if a ≤ 329 then (if a ≤ 327 then (if a ≤ 326 then 3068 else 3059) else (if a ≤ 328 then 3049 else 3040)) else (if a ≤ 331 then (if a ≤ 330 then 6061 else 3022) else (if a ≤ 332 then 3013 else 3004))) else
            (if a ≤ 337 then (if a ≤ 335 then (if a ≤ 334 then 2995 else 2986) else (if a ≤ 336 then 5953 else 2968)) else (if a ≤ 339 then (if a ≤ 338 then 5918 else 2950) else 5883))) else
          (if a ≤ 347 then
            (if a ≤ 344 then (if a ≤ 342 then (if a ≤ 341 then 2933 else 4386) else (if a ≤ 343 then 2916 else 2907)) else (if a ≤ 346 then (if a ≤ 345 then 3500 else 2891) else 2882)) else
            (if a ≤ 351 then (if a ≤ 349 then (if a ≤ 348 then 2874 else 2866) else (if a ≤ 350 then 5959 else 4274)) else (if a ≤ 353 then (if a ≤ 352 then 2841 else 2833) else 2987)))))) else
    (if a ≤ 413 then
      (if a ≤ 384 then
        (if a ≤ 369 then
          (if a ≤ 362 then
            (if a ≤ 358 then (if a ≤ 356 then (if a ≤ 355 then 2817 else 2809) else (if a ≤ 357 then 3704 else 2794)) else (if a ≤ 360 then (if a ≤ 359 then 2786 else 5556) else (if a ≤ 361 then 2771 else 2763))) else
            (if a ≤ 366 then (if a ≤ 364 then (if a ≤ 363 then 2755 else 4167) else (if a ≤ 365 then 2740 else 5465)) else (if a ≤ 368 then (if a ≤ 367 then 2725 else 2718) else 2711))) else
          (if a ≤ 377 then
            (if a ≤ 373 then (if a ≤ 371 then (if a ≤ 370 then 5406 else 2696) else (if a ≤ 372 then 7169 else 2681)) else (if a ≤ 375 then (if a ≤ 374 then 5348 else 4000) else (if a ≤ 376 then 2660 else 2653))) else
            (if a ≤ 381 then (if a ≤ 379 then (if a ≤ 378 then 4891 else 2639) else (if a ≤ 380 then 5483 else 2625)) else (if a ≤ 383 then (if a ≤ 382 then 2618 else 2611) else 5209)))) else
        (if a ≤ 399 then
          (if a ≤ 392 then
            (if a ≤ 388 then (if a ≤ 386 then (if a ≤ 385 then 2598 else 2591) else (if a ≤ 387 then 2584 else 2578)) else (if a ≤ 390 then (if a ≤ 389 then 2571 else 3847) else (if a ≤ 391 then 2558 else 5103))) else
            (if a ≤ 396 then (if a ≤ 394 then (if a ≤ 393 then 2545 else 2539) else (if a ≤ 395 then 2532 else 3788)) else (if a ≤ 398 then (if a ≤ 397 then 2519 else 2513) else 3760))) else
          (if a ≤ 406 then
            (if a ≤ 403 then (if a ≤ 401 then (if a ≤ 400 then 2500 else 2494) else (if a ≤ 402 then 4976 else 2482)) else (if a ≤ 405 then (if a ≤ 404 then 2476 else 3704) else 2464)) else
            (if a ≤ 410 then (if a ≤ 408 then (if a ≤ 407 then 2458 else 5447) else (if a ≤ 409 then 2445 else 2440)) else (if a ≤ 412 then (if a ≤ 411 then 2434 else 2428) else 2422))))) else
      (if a ≤ 443 then
        (if a ≤ 428 then
          (if a ≤ 421 then
            (if a ≤ 417 then (if a ≤ 415 then (if a ≤ 414 then 2416 else 2410) else (if a ≤ 416 then 4808 else 2399)) else (if a ≤ 419 then (if a ≤ 418 then 3520 else 2387) else (if a ≤ 420 then 3572 else 2376))) else
            (if a ≤ 425 then (if a ≤ 423 then (if a ≤ 422 then 2370 else 2365) else (if a ≤ 424 then 2359 else 2353)) else (if a ≤ 427 then (if a ≤ 426 then 7747 else 2342) else 2337))) else
          (if a ≤ 436 then
            (if a ≤ 432 then (if a ≤ 430 then (if a ≤ 429 then 3497 else 2326) else (if a ≤ 431 then 2321 else 4630)) else (if a ≤ 434 then (if a ≤ 433 then 2310 else 5608) else (if a ≤ 435 then 2299 else 2294))) else
            (if a ≤ 440 then (if a ≤ 438 then (if a ≤ 437 then 2289 else 4567) else (if a ≤ 439 then 2278 else 2273)) else (if a ≤ 442 then (if a ≤ 441 then 2268 else 2263) else 2258)))) else
        (if a ≤ 458 then
          (if a ≤ 451 then
            (if a ≤ 447 then (if a ≤ 445 then (if a ≤ 444 then 3379 else 2248) else (if a ≤ 446 then 2243 else 2238)) else (if a ≤ 449 then (if a ≤ 448 then 3386 else 2228) else (if a ≤ 450 then 4498 else 2218))) else
            (if a ≤ 455 then (if a ≤ 453 then (if a ≤ 452 then 2213 else 2208) else (if a ≤ 454 then 2203 else 2198)) else (if a ≤ 457 then (if a ≤ 456 then 4386 else 2189) else 2184))) else
          (if a ≤ 465 then
            (if a ≤ 462 then (if a ≤ 460 then (if a ≤ 459 then 2179 else 2174) else (if a ≤ 461 then 2170 else 2165)) else (if a ≤ 464 then (if a ≤ 463 then 2160 else 2156) else 2151)) else
            (if a ≤ 469 then (if a ≤ 467 then (if a ≤ 466 then 2146 else 2142) else (if a ≤ 468 then 2137 else 2133)) else (if a ≤ 471 then (if a ≤ 470 then 2128 else 2124) else 2119))))))))
private theorem cert460 : BlockCertificate 460 472 1000000 weight460 := by decide +kernel
private theorem range460 : CheckedRange 460 472 := checked_range_of_weights weight460 cert460

private def weight473 (a : ℕ) : ℕ :=
  (if a ≤ 241 then
  (if a ≤ 120 then
    (if a ≤ 60 then
      (if a ≤ 30 then
        0 else
        (if a ≤ 45 then
          0 else
          (if a ≤ 53 then
            (if a ≤ 49 then (if a ≤ 47 then (if a ≤ 46 then 849 else 1571) else 0) else (if a ≤ 51 then 0 else (if a ≤ 52 then 0 else 1393))) else
            (if a ≤ 57 then 0 else (if a ≤ 59 then (if a ≤ 58 then 1548 else 0) else 0))))) else
      (if a ≤ 90 then
        (if a ≤ 75 then
          (if a ≤ 68 then
            0 else
            (if a ≤ 72 then 0 else (if a ≤ 74 then (if a ≤ 73 then 0 else 2917) else 0))) else
          0) else
        (if a ≤ 105 then
          (if a ≤ 98 then
            (if a ≤ 94 then 0 else (if a ≤ 96 then (if a ≤ 95 then 336 else 0) else (if a ≤ 97 then 1719 else 1507))) else
            (if a ≤ 102 then (if a ≤ 100 then 0 else (if a ≤ 101 then 1651 else 0)) else (if a ≤ 104 then (if a ≤ 103 then 1619 else 0) else 0))) else
          (if a ≤ 113 then
            (if a ≤ 109 then (if a ≤ 107 then (if a ≤ 106 then 0 else 1558) else (if a ≤ 108 then 0 else 1530)) else (if a ≤ 111 then 0 else (if a ≤ 112 then 0 else 1475))) else
            (if a ≤ 117 then (if a ≤ 115 then 0 else (if a ≤ 116 then 1437 else 40)) else (if a ≤ 119 then (if a ≤ 118 then 1252 else 0) else 0)))))) else
    (if a ≤ 181 then
      (if a ≤ 151 then
        (if a ≤ 136 then
          (if a ≤ 128 then
            (if a ≤ 124 then (if a ≤ 122 then 0 else (if a ≤ 123 then 1356 else 0)) else (if a ≤ 126 then 0 else (if a ≤ 127 then 1313 else 0))) else
            (if a ≤ 132 then (if a ≤ 130 then (if a ≤ 129 then 1292 else 0) else (if a ≤ 131 then 1273 else 0)) else (if a ≤ 134 then 0 else (if a ≤ 135 then 1235 else 0)))) else
          (if a ≤ 144 then
            (if a ≤ 140 then (if a ≤ 138 then (if a ≤ 137 then 1217 else 0) else (if a ≤ 139 then 1200 else 0)) else (if a ≤ 142 then (if a ≤ 141 then 1183 else 1174) else 0)) else
            (if a ≤ 148 then (if a ≤ 146 then 0 else (if a ≤ 147 then 940 else 0)) else (if a ≤ 150 then (if a ≤ 149 then 1119 else 0) else 1104)))) else
        (if a ≤ 166 then
          (if a ≤ 159 then
            (if a ≤ 155 then 0 else (if a ≤ 157 then (if a ≤ 156 then 0 else 1062) else (if a ≤ 158 then 3165 else 0))) else
            (if a ≤ 163 then (if a ≤ 161 then (if a ≤ 160 then 2551 else 0) else (if a ≤ 162 then 1544 else 3068)) else (if a ≤ 165 then (if a ≤ 164 then 3049 else 0) else 3013))) else
          (if a ≤ 174 then
            (if a ≤ 170 then (if a ≤ 168 then (if a ≤ 167 then 2995 else 0) else (if a ≤ 169 then 2959 else 300)) else (if a ≤ 172 then (if a ≤ 171 then 0 else 2907) else (if a ≤ 173 then 2891 else 2874))) else
            (if a ≤ 178 then (if a ≤ 176 then (if a ≤ 175 then 0 else 1873) else (if a ≤ 177 then 2664 else 2809)) else (if a ≤ 180 then (if a ≤ 179 then 2794 else 926) else 2763))))) else
      (if a ≤ 211 then
        (if a ≤ 196 then
          (if a ≤ 189 then
            (if a ≤ 185 then (if a ≤ 183 then (if a ≤ 182 then 1263 else 0) else (if a ≤ 184 then 2718 else 0)) else (if a ≤ 187 then (if a ≤ 186 then 0 else 2261) else (if a ≤ 188 then 2660 else 0))) else
            (if a ≤ 193 then (if a ≤ 191 then (if a ≤ 190 then 1159 else 2618) else (if a ≤ 192 then 1881 else 2591)) else (if a ≤ 195 then (if a ≤ 194 then 2578 else 0) else 1233))) else
          (if a ≤ 204 then
            (if a ≤ 200 then (if a ≤ 198 then (if a ≤ 197 then 2539 else 0) else (if a ≤ 199 then 2513 else 2500)) else (if a ≤ 202 then (if a ≤ 201 then 0 else 2476) else 0)) else
            (if a ≤ 208 then (if a ≤ 206 then (if a ≤ 205 then 2440 else 2428) else (if a ≤ 207 then 0 else 2404)) else (if a ≤ 210 then (if a ≤ 209 then 2393 else 0) else 2370)))) else
        (if a ≤ 226 then
          (if a ≤ 219 then
            (if a ≤ 215 then (if a ≤ 213 then (if a ≤ 212 then 2359 else 4226) else (if a ≤ 214 then 2337 else 2326)) else (if a ≤ 217 then (if a ≤ 216 then 2315 else 4981) else (if a ≤ 218 then 2294 else 4110))) else
            (if a ≤ 223 then (if a ≤ 221 then (if a ≤ 220 then 0 else 2263) else (if a ≤ 222 then 2628 else 2243)) else (if a ≤ 225 then (if a ≤ 224 then 2233 else 0) else 2213))) else
          (if a ≤ 234 then
            (if a ≤ 230 then (if a ≤ 228 then (if a ≤ 227 then 2203 else 1097) else (if a ≤ 229 then 2184 else 2174)) else (if a ≤ 232 then (if a ≤ 231 then 2244 else 2156) else (if a ≤ 233 then 2146 else 0))) else
            (if a ≤ 238 then (if a ≤ 236 then (if a ≤ 235 then 2128 else 2119) else (if a ≤ 237 then 4220 else 4700)) else (if a ≤ 240 then (if a ≤ 239 then 4185 else 4167) else 4150))))))) else
  (if a ≤ 362 then
    (if a ≤ 302 then
      (if a ≤ 272 then
        (if a ≤ 257 then
          (if a ≤ 249 then
            (if a ≤ 245 then (if a ≤ 243 then (if a ≤ 242 then 4133 else 4116) else (if a ≤ 244 then 4099 else 4082)) else (if a ≤ 247 then (if a ≤ 246 then 4066 else 4049) else (if a ≤ 248 then 4033 else 4017))) else
            (if a ≤ 253 then (if a ≤ 251 then (if a ≤ 250 then 4000 else 3985) else (if a ≤ 252 then 3969 else 3953)) else (if a ≤ 255 then (if a ≤ 254 then 3938 else 3922) else (if a ≤ 256 then 3907 else 3892)))) else
          (if a ≤ 265 then
            (if a ≤ 261 then (if a ≤ 259 then (if a ≤ 258 then 3876 else 3862) else (if a ≤ 260 then 3847 else 3832)) else (if a ≤ 263 then (if a ≤ 262 then 3817 else 3803) else (if a ≤ 264 then 3788 else 3774))) else
            (if a ≤ 269 then (if a ≤ 267 then (if a ≤ 266 then 3760 else 3746) else (if a ≤ 268 then 3732 else 3718)) else (if a ≤ 271 then (if a ≤ 270 then 3704 else 3691) else 3677)))) else
        (if a ≤ 287 then
          (if a ≤ 280 then
            (if a ≤ 276 then (if a ≤ 274 then (if a ≤ 273 then 3664 else 3650) else (if a ≤ 275 then 3637 else 3624)) else (if a ≤ 278 then (if a ≤ 277 then 3611 else 3598) else (if a ≤ 279 then 3585 else 3572))) else
            (if a ≤ 284 then (if a ≤ 282 then (if a ≤ 281 then 3559 else 3547) else (if a ≤ 283 then 3534 else 3522)) else (if a ≤ 286 then (if a ≤ 285 then 3551 else 3498) else 3485))) else
          (if a ≤ 295 then
            (if a ≤ 291 then (if a ≤ 289 then (if a ≤ 288 then 4630 else 3461) else (if a ≤ 290 then 3449 else 3437)) else (if a ≤ 293 then (if a ≤ 292 then 3425 else 3413) else (if a ≤ 294 then 3596 else 3390))) else
            (if a ≤ 299 then (if a ≤ 297 then (if a ≤ 296 then 3379 else 4636) else (if a ≤ 298 then 3356 else 3345)) else (if a ≤ 301 then (if a ≤ 300 then 5000 else 3323) else 3312))))) else
      (if a ≤ 332 then
        (if a ≤ 317 then
          (if a ≤ 310 then
            (if a ≤ 306 then (if a ≤ 304 then (if a ≤ 303 then 3301 else 3290) else (if a ≤ 305 then 3279 else 4358)) else (if a ≤ 308 then (if a ≤ 307 then 3258 else 3247) else (if a ≤ 309 then 3237 else 4417))) else
            (if a ≤ 314 then (if a ≤ 312 then (if a ≤ 311 then 3216 else 4808) else (if a ≤ 313 then 3195 else 3185)) else (if a ≤ 316 then (if a ≤ 315 then 4347 else 3165) else 3155))) else
          (if a ≤ 325 then
            (if a ≤ 321 then (if a ≤ 319 then (if a ≤ 318 then 6290 else 3135) else (if a ≤ 320 then 3700 else 3116)) else (if a ≤ 323 then (if a ≤ 322 then 6212 else 3096) else (if a ≤ 324 then 4630 else 4213))) else
            (if a ≤ 329 then (if a ≤ 327 then (if a ≤ 326 then 3068 else 3059) else (if a ≤ 328 then 3049 else 3040)) else (if a ≤ 331 then (if a ≤ 330 then 6061 else 3022) else 3013)))) else
        (if a ≤ 347 then
          (if a ≤ 340 then
            (if a ≤ 336 then (if a ≤ 334 then (if a ≤ 333 then 3004 else 2995) else (if a ≤ 335 then 2986 else 5953)) else (if a ≤ 338 then (if a ≤ 337 then 2968 else 2959) else (if a ≤ 339 then 2950 else 5583))) else
            (if a ≤ 344 then (if a ≤ 342 then (if a ≤ 341 then 2933 else 5848) else (if a ≤ 343 then 2916 else 2907)) else (if a ≤ 346 then (if a ≤ 345 then 6039 else 2891) else 2882))) else
          (if a ≤ 355 then
            (if a ≤ 351 then (if a ≤ 349 then (if a ≤ 348 then 2874 else 2866) else (if a ≤ 350 then 5715 else 2850)) else (if a ≤ 353 then (if a ≤ 352 then 3809 else 2833) else (if a ≤ 354 then 2987 else 2817))) else
            (if a ≤ 359 then (if a ≤ 357 then (if a ≤ 356 then 2809 else 3704) else (if a ≤ 358 then 2794 else 2786)) else (if a ≤ 361 then (if a ≤ 360 then 4630 else 2771) else 2763)))))) else
    (if a ≤ 423 then
      (if a ≤ 393 then
        (if a ≤ 378 then
          (if a ≤ 370 then
            (if a ≤ 366 then (if a ≤ 364 then (if a ≤ 363 then 4133 else 4232) else (if a ≤ 365 then 2740 else 6675)) else (if a ≤ 368 then (if a ≤ 367 then 2725 else 2718) else (if a ≤ 369 then 2711 else 5406))) else
            (if a ≤ 374 then (if a ≤ 372 then (if a ≤ 371 then 2696 else 5377) else (if a ≤ 373 then 2681 else 3087)) else (if a ≤ 376 then (if a ≤ 375 then 5171 else 2660) else (if a ≤ 377 then 2653 else 5292)))) else
          (if a ≤ 386 then
            (if a ≤ 382 then (if a ≤ 380 then (if a ≤ 379 then 2639 else 5483) else (if a ≤ 381 then 2625 else 2618)) else (if a ≤ 384 then (if a ≤ 383 then 2611 else 3907) else (if a ≤ 385 then 3940 else 2591))) else
            (if a ≤ 390 then (if a ≤ 388 then (if a ≤ 387 then 2584 else 2578) else (if a ≤ 389 then 2571 else 5129)) else (if a ≤ 392 then (if a ≤ 391 then 2558 else 3870) else 2545)))) else
        (if a ≤ 408 then
          (if a ≤ 401 then
            (if a ≤ 397 then (if a ≤ 395 then (if a ≤ 394 then 2539 else 2532) else (if a ≤ 396 then 5466 else 2519)) else (if a ≤ 399 then (if a ≤ 398 then 2513 else 3760) else (if a ≤ 400 then 2500 else 2494))) else
            (if a ≤ 405 then (if a ≤ 403 then (if a ≤ 402 then 6077 else 2482) else (if a ≤ 404 then 2476 else 2470)) else (if a ≤ 407 then (if a ≤ 406 then 4927 else 2458) else 5447))) else
          (if a ≤ 416 then
            (if a ≤ 412 then (if a ≤ 410 then (if a ≤ 409 then 2445 else 2440) else (if a ≤ 411 then 2434 else 2428)) else (if a ≤ 414 then (if a ≤ 413 then 2422 else 4831) else (if a ≤ 415 then 2410 else 2404))) else
            (if a ≤ 420 then (if a ≤ 418 then (if a ≤ 417 then 2399 else 2393) else (if a ≤ 419 then 2387 else 5178)) else (if a ≤ 422 then (if a ≤ 421 then 2376 else 2370) else 2365))))) else
      (if a ≤ 453 then
        (if a ≤ 438 then
          (if a ≤ 431 then
            (if a ≤ 427 then (if a ≤ 425 then (if a ≤ 424 then 2359 else 2353) else (if a ≤ 426 then 2348 else 2342)) else (if a ≤ 429 then (if a ≤ 428 then 2337 else 3496) else (if a ≤ 430 then 2326 else 2321))) else
            (if a ≤ 435 then (if a ≤ 433 then (if a ≤ 432 then 2315 else 2310) else (if a ≤ 434 then 2305 else 3449)) else (if a ≤ 437 then (if a ≤ 436 then 2294 else 2289) else 3425))) else
          (if a ≤ 446 then
            (if a ≤ 442 then (if a ≤ 440 then (if a ≤ 439 then 2278 else 4546) else (if a ≤ 441 then 2268 else 2263)) else (if a ≤ 444 then (if a ≤ 443 then 2258 else 3379) else (if a ≤ 445 then 2248 else 2243))) else
            (if a ≤ 450 then (if a ≤ 448 then (if a ≤ 447 then 2238 else 2233) else (if a ≤ 449 then 2228 else 4914)) else (if a ≤ 452 then (if a ≤ 451 then 2218 else 2213) else 2208)))) else
        (if a ≤ 468 then
          (if a ≤ 461 then
            (if a ≤ 457 then (if a ≤ 455 then (if a ≤ 454 then 2203 else 2198) else (if a ≤ 456 then 3290 else 2189)) else (if a ≤ 459 then (if a ≤ 458 then 2184 else 2179) else (if a ≤ 460 then 2174 else 2170))) else
            (if a ≤ 465 then (if a ≤ 463 then (if a ≤ 462 then 3558 else 2160) else (if a ≤ 464 then 2156 else 2151)) else (if a ≤ 467 then (if a ≤ 466 then 2146 else 2142) else 5659))) else
          (if a ≤ 476 then
            (if a ≤ 472 then (if a ≤ 470 then (if a ≤ 469 then 2133 else 2128) else (if a ≤ 471 then 2124 else 2119)) else (if a ≤ 474 then (if a ≤ 473 then 2115 else 2110) else (if a ≤ 475 then 2106 else 2101))) else
            (if a ≤ 480 then (if a ≤ 478 then (if a ≤ 477 then 2097 else 2093) else (if a ≤ 479 then 2088 else 2084)) else (if a ≤ 482 then (if a ≤ 481 then 2080 else 2075) else 2071))))))))
private theorem cert473 : BlockCertificate 473 483 1000000 weight473 := by decide +kernel
private theorem range473 : CheckedRange 473 483 := checked_range_of_weights weight473 cert473

private def weight484 (a : ℕ) : ℕ :=
  (if a ≤ 248 then
  (if a ≤ 124 then
    (if a ≤ 62 then
      (if a ≤ 31 then
        0 else
        (if a ≤ 47 then
          (if a ≤ 39 then
            0 else
            (if a ≤ 43 then 0 else (if a ≤ 45 then 0 else (if a ≤ 46 then 0 else 1571)))) else
          (if a ≤ 55 then
            0 else
            (if a ≤ 59 then (if a ≤ 57 then 0 else (if a ≤ 58 then 0 else 1252)) else (if a ≤ 61 then (if a ≤ 60 then 0 else 1210) else 0))))) else
      (if a ≤ 93 then
        (if a ≤ 78 then
          (if a ≤ 70 then
            (if a ≤ 66 then (if a ≤ 64 then 0 else (if a ≤ 65 then 70 else 0)) else 0) else
            (if a ≤ 74 then (if a ≤ 72 then (if a ≤ 71 then 1878 else 0) else (if a ≤ 73 then 2969 else 0)) else (if a ≤ 76 then (if a ≤ 75 then 0 else 178) else 0))) else
          (if a ≤ 86 then
            0 else
            (if a ≤ 90 then 0 else (if a ≤ 92 then 0 else 2677)))) else
        (if a ≤ 109 then
          (if a ≤ 101 then
            (if a ≤ 97 then (if a ≤ 95 then 0 else (if a ≤ 96 then 0 else 1719)) else (if a ≤ 99 then 0 else (if a ≤ 100 then 0 else 1651))) else
            (if a ≤ 105 then (if a ≤ 103 then (if a ≤ 102 then 0 else 1619) else 0) else (if a ≤ 107 then (if a ≤ 106 then 0 else 1558) else (if a ≤ 108 then 0 else 1530)))) else
          (if a ≤ 117 then
            (if a ≤ 113 then (if a ≤ 111 then (if a ≤ 110 then 0 else 2114) else (if a ≤ 112 then 0 else 1475)) else 0) else
            (if a ≤ 121 then 0 else (if a ≤ 123 then (if a ≤ 122 then 0 else 1356) else 116)))))) else
    (if a ≤ 186 then
      (if a ≤ 155 then
        (if a ≤ 140 then
          (if a ≤ 132 then
            (if a ≤ 128 then (if a ≤ 126 then 0 else (if a ≤ 127 then 1313 else 0)) else (if a ≤ 130 then (if a ≤ 129 then 1292 else 0) else (if a ≤ 131 then 1273 else 0))) else
            (if a ≤ 136 then (if a ≤ 134 then (if a ≤ 133 then 0 else 1102) else 0) else (if a ≤ 138 then (if a ≤ 137 then 1217 else 2540) else (if a ≤ 139 then 1200 else 0)))) else
          (if a ≤ 148 then
            (if a ≤ 144 then (if a ≤ 142 then (if a ≤ 141 then 1183 else 1174) else (if a ≤ 143 then 0 else 38)) else 0) else
            (if a ≤ 152 then (if a ≤ 150 then (if a ≤ 149 then 1119 else 0) else (if a ≤ 151 then 1104 else 0)) else 0))) else
        (if a ≤ 171 then
          (if a ≤ 163 then
            (if a ≤ 159 then (if a ≤ 157 then (if a ≤ 156 then 0 else 1062) else 0) else (if a ≤ 161 then (if a ≤ 160 then 0 else 1036) else (if a ≤ 162 then 0 else 3068))) else
            (if a ≤ 167 then (if a ≤ 165 then (if a ≤ 164 then 3049 else 0) else (if a ≤ 166 then 3013 else 2995)) else (if a ≤ 169 then (if a ≤ 168 then 1489 else 2959) else 0))) else
          (if a ≤ 179 then
            (if a ≤ 175 then (if a ≤ 173 then (if a ≤ 172 then 2907 else 2891) else 0) else (if a ≤ 177 then (if a ≤ 176 then 2841 else 0) else (if a ≤ 178 then 2809 else 2794))) else
            (if a ≤ 183 then (if a ≤ 181 then (if a ≤ 180 then 0 else 2763) else (if a ≤ 182 then 1863 else 0)) else (if a ≤ 185 then (if a ≤ 184 then 2718 else 0) else 0))))) else
      (if a ≤ 217 then
        (if a ≤ 202 then
          (if a ≤ 194 then
            (if a ≤ 190 then (if a ≤ 188 then (if a ≤ 187 then 0 else 2660) else 0) else (if a ≤ 192 then (if a ≤ 191 then 2618 else 1303) else (if a ≤ 193 then 2591 else 2578))) else
            (if a ≤ 198 then (if a ≤ 196 then 0 else (if a ≤ 197 then 2539 else 0)) else (if a ≤ 200 then (if a ≤ 199 then 2513 else 0) else (if a ≤ 201 then 2346 else 2476)))) else
          (if a ≤ 210 then
            (if a ≤ 206 then (if a ≤ 204 then (if a ≤ 203 then 0 else 1771) else (if a ≤ 205 then 2440 else 2428)) else 0) else
            (if a ≤ 214 then (if a ≤ 212 then (if a ≤ 211 then 2370 else 2359) else (if a ≤ 213 then 2348 else 2337)) else (if a ≤ 216 then (if a ≤ 215 then 2326 else 1146) else 2305)))) else
        (if a ≤ 233 then
          (if a ≤ 225 then
            (if a ≤ 221 then (if a ≤ 219 then (if a ≤ 218 then 2294 else 1142) else (if a ≤ 220 then 1367 else 2263)) else (if a ≤ 223 then (if a ≤ 222 then 0 else 2243) else (if a ≤ 224 then 1079 else 2320))) else
            (if a ≤ 229 then (if a ≤ 227 then (if a ≤ 226 then 2213 else 2203) else (if a ≤ 228 then 0 else 2184)) else (if a ≤ 231 then (if a ≤ 230 then 2174 else 2555) else (if a ≤ 232 then 2156 else 2146)))) else
          (if a ≤ 241 then
            (if a ≤ 237 then (if a ≤ 235 then (if a ≤ 234 then 2535 else 2128) else (if a ≤ 236 then 2119 else 0)) else (if a ≤ 239 then (if a ≤ 238 then 2101 else 2093) else (if a ≤ 240 then 0 else 2075))) else
            (if a ≤ 245 then (if a ≤ 243 then (if a ≤ 242 then 0 else 4116) else (if a ≤ 244 then 4099 else 5022)) else (if a ≤ 247 then (if a ≤ 246 then 4066 else 4049) else 4033))))))) else
  (if a ≤ 373 then
    (if a ≤ 311 then
      (if a ≤ 280 then
        (if a ≤ 264 then
          (if a ≤ 256 then
            (if a ≤ 252 then (if a ≤ 250 then (if a ≤ 249 then 4017 else 4000) else (if a ≤ 251 then 3985 else 3969)) else (if a ≤ 254 then (if a ≤ 253 then 3953 else 3938) else (if a ≤ 255 then 3922 else 3907))) else
            (if a ≤ 260 then (if a ≤ 258 then (if a ≤ 257 then 3892 else 3876) else (if a ≤ 259 then 3862 else 3847)) else (if a ≤ 262 then (if a ≤ 261 then 3832 else 3817) else (if a ≤ 263 then 3803 else 3788)))) else
          (if a ≤ 272 then
            (if a ≤ 268 then (if a ≤ 266 then (if a ≤ 265 then 3774 else 3760) else (if a ≤ 267 then 3746 else 3732)) else (if a ≤ 270 then (if a ≤ 269 then 3718 else 4939) else (if a ≤ 271 then 3691 else 3677))) else
            (if a ≤ 276 then (if a ≤ 274 then (if a ≤ 273 then 3664 else 3650) else (if a ≤ 275 then 3637 else 3624)) else (if a ≤ 278 then (if a ≤ 277 then 3611 else 3598) else (if a ≤ 279 then 3585 else 3572))))) else
        (if a ≤ 296 then
          (if a ≤ 288 then
            (if a ≤ 284 then (if a ≤ 282 then (if a ≤ 281 then 3559 else 3547) else (if a ≤ 283 then 3534 else 3522)) else (if a ≤ 286 then (if a ≤ 285 then 3509 else 3992) else (if a ≤ 287 then 3485 else 3473))) else
            (if a ≤ 292 then (if a ≤ 290 then (if a ≤ 289 then 3461 else 4598) else (if a ≤ 291 then 3437 else 3425)) else (if a ≤ 294 then (if a ≤ 293 then 3413 else 5103) else (if a ≤ 295 then 3390 else 3379)))) else
          (if a ≤ 304 then
            (if a ≤ 300 then (if a ≤ 298 then (if a ≤ 297 then 3368 else 3356) else (if a ≤ 299 then 3345 else 4792)) else (if a ≤ 302 then (if a ≤ 301 then 3323 else 3312) else (if a ≤ 303 then 3301 else 3290))) else
            (if a ≤ 308 then (if a ≤ 306 then (if a ≤ 305 then 3279 else 4358) else (if a ≤ 307 then 3258 else 3247)) else (if a ≤ 310 then (if a ≤ 309 then 3237 else 4302) else 3216))))) else
      (if a ≤ 342 then
        (if a ≤ 327 then
          (if a ≤ 319 then
            (if a ≤ 315 then (if a ≤ 313 then (if a ≤ 312 then 4808 else 3195) else (if a ≤ 314 then 3185 else 4524)) else (if a ≤ 317 then (if a ≤ 316 then 3165 else 3155) else (if a ≤ 318 then 5586 else 3135))) else
            (if a ≤ 323 then (if a ≤ 321 then (if a ≤ 320 then 3125 else 3116) else (if a ≤ 322 then 3106 else 3096)) else (if a ≤ 325 then (if a ≤ 324 then 6173 else 3650) else (if a ≤ 326 then 3068 else 3059)))) else
          (if a ≤ 335 then
            (if a ≤ 331 then (if a ≤ 329 then (if a ≤ 328 then 3049 else 3040) else (if a ≤ 330 then 6061 else 3022)) else (if a ≤ 333 then (if a ≤ 332 then 3013 else 3004) else (if a ≤ 334 then 2995 else 2986))) else
            (if a ≤ 339 then (if a ≤ 337 then (if a ≤ 336 then 4465 else 2968) else (if a ≤ 338 then 2959 else 2950)) else (if a ≤ 341 then (if a ≤ 340 then 5883 else 2933) else 5848)))) else
        (if a ≤ 358 then
          (if a ≤ 350 then
            (if a ≤ 346 then (if a ≤ 344 then (if a ≤ 343 then 2916 else 2907) else (if a ≤ 345 then 4348 else 2891)) else (if a ≤ 348 then (if a ≤ 347 then 2882 else 8732) else (if a ≤ 349 then 2866 else 5715))) else
            (if a ≤ 354 then (if a ≤ 352 then (if a ≤ 351 then 3876 else 2841) else (if a ≤ 353 then 2833 else 5650)) else (if a ≤ 356 then (if a ≤ 355 then 2817 else 2809) else (if a ≤ 357 then 4202 else 2794)))) else
          (if a ≤ 366 then
            (if a ≤ 362 then (if a ≤ 360 then (if a ≤ 359 then 2786 else 5750) else (if a ≤ 361 then 2771 else 2763)) else (if a ≤ 364 then (if a ≤ 363 then 2755 else 3633) else (if a ≤ 365 then 2740 else 5465))) else
            (if a ≤ 370 then (if a ≤ 368 then (if a ≤ 367 then 2725 else 2718) else (if a ≤ 369 then 2711 else 5631)) else (if a ≤ 372 then (if a ≤ 371 then 2696 else 5377) else 2681)))))) else
    (if a ≤ 435 then
      (if a ≤ 404 then
        (if a ≤ 389 then
          (if a ≤ 381 then
            (if a ≤ 377 then (if a ≤ 375 then (if a ≤ 374 then 5348 else 4000) else (if a ≤ 376 then 2660 else 2653)) else (if a ≤ 379 then (if a ≤ 378 then 5292 else 2639) else (if a ≤ 380 then 5264 else 2625))) else
            (if a ≤ 385 then (if a ≤ 383 then (if a ≤ 382 then 2618 else 2611) else (if a ≤ 384 then 3907 else 3940)) else (if a ≤ 387 then (if a ≤ 386 then 2591 else 2584) else (if a ≤ 388 then 2578 else 2571)))) else
          (if a ≤ 397 then
            (if a ≤ 393 then (if a ≤ 391 then (if a ≤ 390 then 5622 else 2558) else (if a ≤ 392 then 5103 else 2545)) else (if a ≤ 395 then (if a ≤ 394 then 2539 else 2532) else (if a ≤ 396 then 6735 else 2519))) else
            (if a ≤ 401 then (if a ≤ 399 then (if a ≤ 398 then 2513 else 3760) else (if a ≤ 400 then 5209 else 2494)) else (if a ≤ 403 then (if a ≤ 402 then 2630 else 2482) else 2476)))) else
        (if a ≤ 420 then
          (if a ≤ 412 then
            (if a ≤ 408 then (if a ≤ 406 then (if a ≤ 405 then 2470 else 4927) else (if a ≤ 407 then 2458 else 3677)) else (if a ≤ 410 then (if a ≤ 409 then 2445 else 2440) else (if a ≤ 411 then 2434 else 2428))) else
            (if a ≤ 416 then (if a ≤ 414 then (if a ≤ 413 then 2422 else 4831) else (if a ≤ 415 then 2410 else 4808)) else (if a ≤ 418 then (if a ≤ 417 then 2399 else 4785) else (if a ≤ 419 then 2387 else 5000)))) else
          (if a ≤ 428 then
            (if a ≤ 424 then (if a ≤ 422 then (if a ≤ 421 then 2376 else 2370) else (if a ≤ 423 then 2365 else 2359)) else (if a ≤ 426 then (if a ≤ 425 then 2353 else 2348) else (if a ≤ 427 then 2342 else 2337))) else
            (if a ≤ 432 then (if a ≤ 430 then (if a ≤ 429 then 3002 else 2326) else (if a ≤ 431 then 2321 else 3485)) else (if a ≤ 434 then (if a ≤ 433 then 2310 else 2305) else 2299))))) else
      (if a ≤ 466 then
        (if a ≤ 451 then
          (if a ≤ 443 then
            (if a ≤ 439 then (if a ≤ 437 then (if a ≤ 436 then 2294 else 2289) else (if a ≤ 438 then 3425 else 2278)) else (if a ≤ 441 then (if a ≤ 440 then 3180 else 2268) else (if a ≤ 442 then 2263 else 2258))) else
            (if a ≤ 447 then (if a ≤ 445 then (if a ≤ 444 then 4505 else 2248) else (if a ≤ 446 then 2243 else 2238)) else (if a ≤ 449 then (if a ≤ 448 then 3386 else 2228) else (if a ≤ 450 then 2223 else 2218)))) else
          (if a ≤ 459 then
            (if a ≤ 455 then (if a ≤ 453 then (if a ≤ 452 then 2213 else 2208) else (if a ≤ 454 then 2203 else 2198)) else (if a ≤ 457 then (if a ≤ 456 then 4428 else 2189) else (if a ≤ 458 then 2184 else 2179))) else
            (if a ≤ 463 then (if a ≤ 461 then (if a ≤ 460 then 2174 else 2170) else (if a ≤ 462 then 3247 else 2160)) else (if a ≤ 465 then (if a ≤ 464 then 2156 else 2151) else 2146)))) else
        (if a ≤ 482 then
          (if a ≤ 474 then
            (if a ≤ 470 then (if a ≤ 468 then (if a ≤ 467 then 2142 else 2137) else (if a ≤ 469 then 2133 else 2128)) else (if a ≤ 472 then (if a ≤ 471 then 2124 else 2119) else (if a ≤ 473 then 2115 else 6963))) else
            (if a ≤ 478 then (if a ≤ 476 then (if a ≤ 475 then 2106 else 2101) else (if a ≤ 477 then 2097 else 2093)) else (if a ≤ 480 then (if a ≤ 479 then 2088 else 4167) else (if a ≤ 481 then 2080 else 2075)))) else
          (if a ≤ 490 then
            (if a ≤ 486 then (if a ≤ 484 then (if a ≤ 483 then 2071 else 5510) else (if a ≤ 485 then 2062 else 2058)) else (if a ≤ 488 then (if a ≤ 487 then 2054 else 2050) else (if a ≤ 489 then 2045 else 2041))) else
            (if a ≤ 494 then (if a ≤ 492 then (if a ≤ 491 then 2037 else 2033) else (if a ≤ 493 then 2029 else 2025)) else (if a ≤ 496 then (if a ≤ 495 then 2021 else 2017) else 2013))))))))
private theorem cert484 : BlockCertificate 484 497 1000000 weight484 := by decide +kernel
private theorem range484 : CheckedRange 484 497 := checked_range_of_weights weight484 cert484

theorem window_460_497 : CheckedRange 460 497 :=
  (adjacent_ranges range460 (adjacent_ranges range473 range484))

end Erdos542Packing
