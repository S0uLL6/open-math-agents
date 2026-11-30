module
public import Blocks

public section
namespace Erdos542Packing
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def weight523 (a : ℕ) : ℕ :=
  (if a ≤ 266 then
  (if a ≤ 133 then
    (if a ≤ 66 then
      (if a ≤ 33 then
        (if a ≤ 16 then
          0 else
          (if a ≤ 25 then
            (if a ≤ 21 then
              0 else
              (if a ≤ 23 then (if a ≤ 22 then 0 else 2540) else 0)) else
            0)) else
        (if a ≤ 50 then
          0 else
          (if a ≤ 58 then
            0 else
            (if a ≤ 62 then (if a ≤ 60 then (if a ≤ 59 then 1252 else 0) else (if a ≤ 61 then 0 else 2792)) else (if a ≤ 64 then 0 else (if a ≤ 65 then 514 else 0)))))) else
      (if a ≤ 100 then
        (if a ≤ 83 then
          (if a ≤ 75 then
            (if a ≤ 71 then
              0 else
              (if a ≤ 73 then (if a ≤ 72 then 0 else 1012) else 0)) else
            (if a ≤ 79 then (if a ≤ 77 then 0 else (if a ≤ 78 then 0 else 2743)) else 0)) else
          (if a ≤ 92 then
            0 else
            (if a ≤ 96 then 0 else (if a ≤ 98 then (if a ≤ 97 then 0 else 1421) else 0)))) else
        (if a ≤ 117 then
          (if a ≤ 109 then
            (if a ≤ 105 then
              0 else
              (if a ≤ 107 then (if a ≤ 106 then 0 else 1558) else (if a ≤ 108 then 0 else 1530))) else
            (if a ≤ 113 then (if a ≤ 111 then (if a ≤ 110 then 0 else 1502) else (if a ≤ 112 then 0 else 1475)) else (if a ≤ 115 then 0 else (if a ≤ 116 then 1437 else 1211)))) else
          (if a ≤ 125 then
            (if a ≤ 121 then 0 else (if a ≤ 123 then (if a ≤ 122 then 1210 else 0) else 0)) else
            (if a ≤ 129 then (if a ≤ 127 then (if a ≤ 126 then 0 else 1313) else (if a ≤ 128 then 0 else 1292)) else (if a ≤ 131 then (if a ≤ 130 then 0 else 1273) else 0)))))) else
    (if a ≤ 200 then
      (if a ≤ 167 then
        (if a ≤ 150 then
          (if a ≤ 142 then
            (if a ≤ 138 then
              (if a ≤ 136 then 0 else (if a ≤ 137 then 1217 else 0)) else
              (if a ≤ 140 then (if a ≤ 139 then 1200 else 0) else (if a ≤ 141 then 1183 else 0))) else
            (if a ≤ 146 then (if a ≤ 144 then 0 else (if a ≤ 145 then 1052 else 0)) else (if a ≤ 148 then 0 else (if a ≤ 149 then 1119 else 1556)))) else
          (if a ≤ 159 then
            (if a ≤ 155 then
              (if a ≤ 153 then (if a ≤ 152 then (if a ≤ 151 then 1104 else 0) else 0) else 0) else
              (if a ≤ 157 then (if a ≤ 156 then 0 else 1062) else 0)) else
            (if a ≤ 163 then (if a ≤ 161 then 0 else (if a ≤ 162 then 0 else 1023)) else (if a ≤ 165 then 0 else (if a ≤ 166 then 2611 else 999))))) else
        (if a ≤ 184 then
          (if a ≤ 176 then
            (if a ≤ 172 then
              (if a ≤ 170 then (if a ≤ 169 then (if a ≤ 168 then 0 else 987) else 0) else (if a ≤ 171 then 0 else 2510)) else
              (if a ≤ 174 then (if a ≤ 173 then 964 else 2393) else (if a ≤ 175 then 2858 else 2841))) else
            (if a ≤ 180 then (if a ≤ 178 then (if a ≤ 177 then 0 else 2809) else (if a ≤ 179 then 2794 else 0)) else (if a ≤ 182 then (if a ≤ 181 then 2763 else 0) else (if a ≤ 183 then 0 else 2718)))) else
          (if a ≤ 192 then
            (if a ≤ 188 then (if a ≤ 186 then (if a ≤ 185 then 3540 else 1345) else (if a ≤ 187 then 0 else 2660)) else (if a ≤ 190 then (if a ≤ 189 then 1323 else 0) else (if a ≤ 191 then 2618 else 0))) else
            (if a ≤ 196 then (if a ≤ 194 then (if a ≤ 193 then 2591 else 2578) else 0) else (if a ≤ 198 then (if a ≤ 197 then 2539 else 1263) else (if a ≤ 199 then 2513 else 0)))))) else
      (if a ≤ 233 then
        (if a ≤ 217 then
          (if a ≤ 209 then
            (if a ≤ 205 then
              (if a ≤ 203 then (if a ≤ 202 then (if a ≤ 201 then 0 else 2476) else 0) else (if a ≤ 204 then 0 else 2440)) else
              (if a ≤ 207 then (if a ≤ 206 then 2428 else 1208) else (if a ≤ 208 then 0 else 2393))) else
            (if a ≤ 213 then (if a ≤ 211 then (if a ≤ 210 then 2778 else 2370) else (if a ≤ 212 then 2359 else 0)) else (if a ≤ 215 then (if a ≤ 214 then 2337 else 0) else (if a ≤ 216 then 1261 else 2305)))) else
          (if a ≤ 225 then
            (if a ≤ 221 then (if a ≤ 219 then (if a ≤ 218 then 2294 else 1142) else (if a ≤ 220 then 2778 else 2263)) else (if a ≤ 223 then (if a ≤ 222 then 0 else 2243) else 0)) else
            (if a ≤ 229 then (if a ≤ 227 then (if a ≤ 226 then 2213 else 2203) else (if a ≤ 228 then 1584 else 2184)) else (if a ≤ 231 then (if a ≤ 230 then 2174 else 3060) else (if a ≤ 232 then 2156 else 2146))))) else
        (if a ≤ 250 then
          (if a ≤ 242 then
            (if a ≤ 238 then
              (if a ≤ 236 then (if a ≤ 235 then (if a ≤ 234 then 1283 else 2128) else 2119) else (if a ≤ 237 then 1055 else 2101)) else
              (if a ≤ 240 then (if a ≤ 239 then 2093 else 791) else (if a ≤ 241 then 2075 else 3444))) else
            (if a ≤ 246 then (if a ≤ 244 then (if a ≤ 243 then 2058 else 2050) else (if a ≤ 245 then 2089 else 0)) else (if a ≤ 248 then (if a ≤ 247 then 1210 else 2017) else (if a ≤ 249 then 0 else 2000)))) else
          (if a ≤ 258 then
            (if a ≤ 254 then (if a ≤ 252 then (if a ≤ 251 then 1993 else 1985) else (if a ≤ 253 then 1977 else 1969)) else (if a ≤ 256 then (if a ≤ 255 then 2008 else 1954) else (if a ≤ 257 then 1946 else 1938))) else
            (if a ≤ 262 then (if a ≤ 260 then (if a ≤ 259 then 934 else 0) else (if a ≤ 261 then 0 else 3817)) else (if a ≤ 264 then (if a ≤ 263 then 3803 else 3788) else (if a ≤ 265 then 3774 else 3760)))))))) else
  (if a ≤ 400 then
    (if a ≤ 333 then
      (if a ≤ 300 then
        (if a ≤ 283 then
          (if a ≤ 275 then
            (if a ≤ 271 then
              (if a ≤ 269 then (if a ≤ 268 then (if a ≤ 267 then 3746 else 3732) else 3718) else (if a ≤ 270 then 3704 else 3691)) else
              (if a ≤ 273 then (if a ≤ 272 then 3677 else 3664) else (if a ≤ 274 then 3650 else 3637))) else
            (if a ≤ 279 then (if a ≤ 277 then (if a ≤ 276 then 3624 else 3611) else (if a ≤ 278 then 3598 else 3585)) else (if a ≤ 281 then (if a ≤ 280 then 3572 else 3559) else (if a ≤ 282 then 3547 else 3534)))) else
          (if a ≤ 292 then
            (if a ≤ 288 then
              (if a ≤ 286 then (if a ≤ 285 then (if a ≤ 284 then 3522 else 3509) else 3497) else (if a ≤ 287 then 3485 else 3473)) else
              (if a ≤ 290 then (if a ≤ 289 then 3461 else 3449) else (if a ≤ 291 then 3437 else 3425))) else
            (if a ≤ 296 then (if a ≤ 294 then (if a ≤ 293 then 3413 else 3402) else (if a ≤ 295 then 3390 else 3379)) else (if a ≤ 298 then (if a ≤ 297 then 3368 else 3356) else (if a ≤ 299 then 3345 else 3334))))) else
        (if a ≤ 317 then
          (if a ≤ 309 then
            (if a ≤ 305 then
              (if a ≤ 303 then (if a ≤ 302 then (if a ≤ 301 then 3323 else 3312) else 3301) else (if a ≤ 304 then 3290 else 3279)) else
              (if a ≤ 307 then (if a ≤ 306 then 3268 else 3258) else (if a ≤ 308 then 3767 else 3237))) else
            (if a ≤ 313 then (if a ≤ 311 then (if a ≤ 310 then 3226 else 3216) else (if a ≤ 312 then 3206 else 3195)) else (if a ≤ 315 then (if a ≤ 314 then 3185 else 3175) else (if a ≤ 316 then 3165 else 3155)))) else
          (if a ≤ 325 then
            (if a ≤ 321 then (if a ≤ 319 then (if a ≤ 318 then 5586 else 3135) else (if a ≤ 320 then 3125 else 3116)) else (if a ≤ 323 then (if a ≤ 322 then 4141 else 3096) else (if a ≤ 324 then 4527 else 3700))) else
            (if a ≤ 329 then (if a ≤ 327 then (if a ≤ 326 then 3068 else 3059) else (if a ≤ 328 then 3049 else 3040)) else (if a ≤ 331 then (if a ≤ 330 then 4041 else 3022) else (if a ≤ 332 then 3013 else 3004)))))) else
      (if a ≤ 367 then
        (if a ≤ 350 then
          (if a ≤ 342 then
            (if a ≤ 338 then
              (if a ≤ 336 then (if a ≤ 335 then (if a ≤ 334 then 2995 else 2986) else 4465) else (if a ≤ 337 then 2968 else 2959)) else
              (if a ≤ 340 then (if a ≤ 339 then 2950 else 5444) else (if a ≤ 341 then 2933 else 3899))) else
            (if a ≤ 346 then (if a ≤ 344 then (if a ≤ 343 then 2916 else 2907) else (if a ≤ 345 then 4348 else 2891)) else (if a ≤ 348 then (if a ≤ 347 then 2882 else 2874) else (if a ≤ 349 then 2866 else 2858)))) else
          (if a ≤ 359 then
            (if a ≤ 355 then
              (if a ≤ 353 then (if a ≤ 352 then (if a ≤ 351 then 2850 else 2841) else 2833) else (if a ≤ 354 then 5650 else 2817)) else
              (if a ≤ 357 then (if a ≤ 356 then 2809 else 4202) else (if a ≤ 358 then 2794 else 2786))) else
            (if a ≤ 363 then (if a ≤ 361 then (if a ≤ 360 then 5556 else 2771) else (if a ≤ 362 then 2763 else 2755)) else (if a ≤ 365 then (if a ≤ 364 then 5495 else 2740) else (if a ≤ 366 then 5465 else 2725))))) else
        (if a ≤ 384 then
          (if a ≤ 376 then
            (if a ≤ 372 then
              (if a ≤ 370 then (if a ≤ 369 then (if a ≤ 368 then 2718 else 2711) else 2703) else (if a ≤ 371 then 2696 else 4033)) else
              (if a ≤ 374 then (if a ≤ 373 then 2681 else 5348) else (if a ≤ 375 then 4000 else 2660))) else
            (if a ≤ 380 then (if a ≤ 378 then (if a ≤ 377 then 2653 else 3969) else (if a ≤ 379 then 2639 else 5264)) else (if a ≤ 382 then (if a ≤ 381 then 2625 else 2618) else (if a ≤ 383 then 2611 else 5209)))) else
          (if a ≤ 392 then
            (if a ≤ 388 then (if a ≤ 386 then (if a ≤ 385 then 3435 else 2591) else (if a ≤ 387 then 2584 else 2578)) else (if a ≤ 390 then (if a ≤ 389 then 2571 else 5129) else (if a ≤ 391 then 2558 else 5103))) else
            (if a ≤ 396 then (if a ≤ 394 then (if a ≤ 393 then 2545 else 2539) else (if a ≤ 395 then 2532 else 3788)) else (if a ≤ 398 then (if a ≤ 397 then 2519 else 2513) else (if a ≤ 399 then 3760 else 5159))))))) else
    (if a ≤ 467 then
      (if a ≤ 434 then
        (if a ≤ 417 then
          (if a ≤ 409 then
            (if a ≤ 405 then
              (if a ≤ 403 then (if a ≤ 402 then (if a ≤ 401 then 2494 else 6077) else 2482) else (if a ≤ 404 then 2476 else 3704)) else
              (if a ≤ 407 then (if a ≤ 406 then 4927 else 2458) else (if a ≤ 408 then 4902 else 2445))) else
            (if a ≤ 413 then (if a ≤ 411 then (if a ≤ 410 then 2440 else 2434) else (if a ≤ 412 then 2428 else 2422)) else (if a ≤ 415 then (if a ≤ 414 then 3624 else 2410) else (if a ≤ 416 then 4808 else 2399)))) else
          (if a ≤ 426 then
            (if a ≤ 422 then
              (if a ≤ 420 then (if a ≤ 419 then (if a ≤ 418 then 2393 else 2387) else 3572) else (if a ≤ 421 then 2376 else 2370)) else
              (if a ≤ 424 then (if a ≤ 423 then 2365 else 2359) else (if a ≤ 425 then 2353 else 5735))) else
            (if a ≤ 430 then (if a ≤ 428 then (if a ≤ 427 then 2342 else 2337) else (if a ≤ 429 then 3497 else 4652)) else (if a ≤ 432 then (if a ≤ 431 then 2321 else 3473) else (if a ≤ 433 then 2310 else 2305))))) else
        (if a ≤ 451 then
          (if a ≤ 443 then
            (if a ≤ 439 then
              (if a ≤ 437 then (if a ≤ 436 then (if a ≤ 435 then 2397 else 2294) else 2289) else (if a ≤ 438 then 3425 else 2278)) else
              (if a ≤ 441 then (if a ≤ 440 then 2273 else 3440) else (if a ≤ 442 then 2263 else 2258))) else
            (if a ≤ 447 then (if a ≤ 445 then (if a ≤ 444 then 4505 else 2248) else (if a ≤ 446 then 2243 else 2238)) else (if a ≤ 449 then (if a ≤ 448 then 4465 else 2228) else (if a ≤ 450 then 4445 else 2218)))) else
          (if a ≤ 459 then
            (if a ≤ 455 then (if a ≤ 453 then (if a ≤ 452 then 2213 else 2208) else (if a ≤ 454 then 2203 else 2198)) else (if a ≤ 457 then (if a ≤ 456 then 3290 else 2189) else (if a ≤ 458 then 2184 else 3268))) else
            (if a ≤ 463 then (if a ≤ 461 then (if a ≤ 460 then 2174 else 2170) else (if a ≤ 462 then 2727 else 2160)) else (if a ≤ 465 then (if a ≤ 464 then 2156 else 3226) else (if a ≤ 466 then 2146 else 2142)))))) else
      (if a ≤ 500 then
        (if a ≤ 484 then
          (if a ≤ 476 then
            (if a ≤ 472 then
              (if a ≤ 470 then (if a ≤ 469 then (if a ≤ 468 then 3206 else 2133) else 2128) else (if a ≤ 471 then 2124 else 2119)) else
              (if a ≤ 474 then (if a ≤ 473 then 2115 else 3165) else (if a ≤ 475 then 2106 else 2101))) else
            (if a ≤ 480 then (if a ≤ 478 then (if a ≤ 477 then 2097 else 2093) else (if a ≤ 479 then 2088 else 3426)) else (if a ≤ 482 then (if a ≤ 481 then 2080 else 2075) else (if a ≤ 483 then 2071 else 2067)))) else
          (if a ≤ 492 then
            (if a ≤ 488 then (if a ≤ 486 then (if a ≤ 485 then 2062 else 2058) else (if a ≤ 487 then 2054 else 2050)) else (if a ≤ 490 then (if a ≤ 489 then 2045 else 2041) else (if a ≤ 491 then 2037 else 8052))) else
            (if a ≤ 496 then (if a ≤ 494 then (if a ≤ 493 then 2029 else 2840) else (if a ≤ 495 then 2021 else 2017)) else (if a ≤ 498 then (if a ≤ 497 then 2013 else 4017) else (if a ≤ 499 then 2005 else 2000))))) else
        (if a ≤ 517 then
          (if a ≤ 509 then
            (if a ≤ 505 then
              (if a ≤ 503 then (if a ≤ 502 then (if a ≤ 501 then 1997 else 1993) else 1989) else (if a ≤ 504 then 1985 else 1981)) else
              (if a ≤ 507 then (if a ≤ 506 then 1977 else 1973) else (if a ≤ 508 then 1969 else 1965))) else
            (if a ≤ 513 then (if a ≤ 511 then (if a ≤ 510 then 1961 else 1957) else (if a ≤ 512 then 1954 else 1950)) else (if a ≤ 515 then (if a ≤ 514 then 1946 else 1942) else (if a ≤ 516 then 1938 else 1935)))) else
          (if a ≤ 525 then
            (if a ≤ 521 then (if a ≤ 519 then (if a ≤ 518 then 2928 else 1927) else (if a ≤ 520 then 3847 else 1920)) else (if a ≤ 523 then (if a ≤ 522 then 3832 else 1913) else (if a ≤ 524 then 1909 else 1905))) else
            (if a ≤ 529 then (if a ≤ 527 then (if a ≤ 526 then 1902 else 1898) else (if a ≤ 528 then 1894 else 1891)) else (if a ≤ 531 then (if a ≤ 530 then 1887 else 1884) else (if a ≤ 532 then 1880 else 1877)))))))))
private theorem cert523 : BlockCertificate 523 533 1000000 weight523 := by decide +kernel
private theorem range523 : CheckedRange 523 533 := checked_range_of_weights weight523 cert523

private def weight534 (a : ℕ) : ℕ :=
  (if a ≤ 274 then
  (if a ≤ 137 then
    (if a ≤ 68 then
      (if a ≤ 34 then
        0 else
        (if a ≤ 51 then
          0 else
          (if a ≤ 60 then
            (if a ≤ 56 then
              (if a ≤ 54 then (if a ≤ 53 then (if a ≤ 52 then 0 else 1393) else 0) else 0) else
              0) else
            (if a ≤ 64 then (if a ≤ 62 then (if a ≤ 61 then 1210 else 894) else 0) else (if a ≤ 66 then 0 else (if a ≤ 67 then 1102 else 0)))))) else
      (if a ≤ 103 then
        (if a ≤ 86 then
          (if a ≤ 77 then
            0 else
            (if a ≤ 82 then
              0 else
              (if a ≤ 84 then 0 else (if a ≤ 85 then 48 else 0)))) else
          0) else
        (if a ≤ 120 then
          (if a ≤ 112 then
            (if a ≤ 108 then
              (if a ≤ 106 then 0 else (if a ≤ 107 then 1558 else 0)) else
              (if a ≤ 110 then (if a ≤ 109 then 1530 else 0) else 0)) else
            (if a ≤ 116 then (if a ≤ 114 then (if a ≤ 113 then 1475 else 488) else (if a ≤ 115 then 380 else 1437)) else 0)) else
          (if a ≤ 129 then
            (if a ≤ 125 then
              0 else
              (if a ≤ 127 then (if a ≤ 126 then 0 else 1313) else 0)) else
            (if a ≤ 133 then (if a ≤ 131 then (if a ≤ 130 then 0 else 1273) else 0) else (if a ≤ 135 then 0 else (if a ≤ 136 then 0 else 1217))))))) else
    (if a ≤ 206 then
      (if a ≤ 172 then
        (if a ≤ 155 then
          (if a ≤ 146 then
            (if a ≤ 142 then
              (if a ≤ 140 then (if a ≤ 139 then (if a ≤ 138 then 0 else 1200) else 0) else (if a ≤ 141 then 1183 else 1040)) else
              (if a ≤ 144 then (if a ≤ 143 then 669 else 0) else (if a ≤ 145 then 0 else 1012))) else
            (if a ≤ 151 then
              (if a ≤ 149 then (if a ≤ 148 then (if a ≤ 147 then 0 else 838) else 1119) else (if a ≤ 150 then 0 else 1104)) else
              (if a ≤ 153 then (if a ≤ 152 then 0 else 1090) else (if a ≤ 154 then 0 else 1076)))) else
          (if a ≤ 164 then
            (if a ≤ 160 then
              (if a ≤ 158 then (if a ≤ 157 then (if a ≤ 156 then 0 else 1062) else 0) else (if a ≤ 159 then 1049 else 0)) else
              (if a ≤ 162 then (if a ≤ 161 then 1036 else 0) else (if a ≤ 163 then 1023 else 0))) else
            (if a ≤ 168 then (if a ≤ 166 then 0 else (if a ≤ 167 then 999 else 0)) else 0))) else
        (if a ≤ 189 then
          (if a ≤ 181 then
            (if a ≤ 177 then
              (if a ≤ 175 then (if a ≤ 174 then (if a ≤ 173 then 964 else 2393) else 0) else 0) else
              (if a ≤ 179 then (if a ≤ 178 then 0 else 2794) else (if a ≤ 180 then 1389 else 2763))) else
            (if a ≤ 185 then (if a ≤ 183 then (if a ≤ 182 then 2748 else 0) else (if a ≤ 184 then 2718 else 0)) else (if a ≤ 187 then (if a ≤ 186 then 0 else 2674) else (if a ≤ 188 then 2660 else 1323)))) else
          (if a ≤ 198 then
            (if a ≤ 194 then
              (if a ≤ 192 then (if a ≤ 191 then (if a ≤ 190 then 2632 else 2618) else 1303) else (if a ≤ 193 then 2591 else 2578)) else
              (if a ≤ 196 then (if a ≤ 195 then 0 else 1730) else (if a ≤ 197 then 2539 else 0))) else
            (if a ≤ 202 then (if a ≤ 200 then (if a ≤ 199 then 2513 else 0) else (if a ≤ 201 then 0 else 2476)) else (if a ≤ 204 then (if a ≤ 203 then 2464 else 1226) else (if a ≤ 205 then 0 else 2428)))))) else
      (if a ≤ 240 then
        (if a ≤ 223 then
          (if a ≤ 215 then
            (if a ≤ 211 then
              (if a ≤ 209 then 0 else (if a ≤ 210 then 990 else 2370)) else
              (if a ≤ 213 then (if a ≤ 212 then 2359 else 0) else (if a ≤ 214 then 2337 else 0))) else
            (if a ≤ 219 then (if a ≤ 217 then (if a ≤ 216 then 1261 else 0) else (if a ≤ 218 then 2294 else 2153)) else (if a ≤ 221 then (if a ≤ 220 then 0 else 2263) else (if a ≤ 222 then 3465 else 2243)))) else
          (if a ≤ 232 then
            (if a ≤ 228 then
              (if a ≤ 226 then (if a ≤ 225 then (if a ≤ 224 then 0 else 1112) else 2213) else (if a ≤ 227 then 2203 else 1097)) else
              (if a ≤ 230 then (if a ≤ 229 then 2184 else 2174) else (if a ≤ 231 then 0 else 2156))) else
            (if a ≤ 236 then (if a ≤ 234 then (if a ≤ 233 then 2146 else 614) else (if a ≤ 235 then 2128 else 2119)) else (if a ≤ 238 then (if a ≤ 237 then 3798 else 2318) else (if a ≤ 239 then 2093 else 1042))))) else
        (if a ≤ 257 then
          (if a ≤ 249 then
            (if a ≤ 245 then
              (if a ≤ 243 then (if a ≤ 242 then (if a ≤ 241 then 2075 else 0) else 0) else (if a ≤ 244 then 2050 else 3408)) else
              (if a ≤ 247 then (if a ≤ 246 then 3127 else 2025) else (if a ≤ 248 then 2017 else 0))) else
            (if a ≤ 253 then (if a ≤ 251 then (if a ≤ 250 then 0 else 1993) else (if a ≤ 252 then 1985 else 1977)) else (if a ≤ 255 then (if a ≤ 254 then 1969 else 0) else (if a ≤ 256 then 1954 else 1946)))) else
          (if a ≤ 266 then
            (if a ≤ 262 then
              (if a ≤ 260 then (if a ≤ 259 then (if a ≤ 258 then 2261 else 1931) else 0) else (if a ≤ 261 then 1916 else 1909)) else
              (if a ≤ 264 then (if a ≤ 263 then 1902 else 947) else (if a ≤ 265 then 1887 else 1355))) else
            (if a ≤ 270 then (if a ≤ 268 then (if a ≤ 267 then 0 else 3732) else (if a ≤ 269 then 3718 else 3704)) else (if a ≤ 272 then (if a ≤ 271 then 3691 else 3677) else (if a ≤ 273 then 3664 else 3650)))))))) else
  (if a ≤ 411 then
    (if a ≤ 343 then
      (if a ≤ 309 then
        (if a ≤ 292 then
          (if a ≤ 283 then
            (if a ≤ 279 then
              (if a ≤ 277 then (if a ≤ 276 then (if a ≤ 275 then 3637 else 3624) else 3611) else (if a ≤ 278 then 3598 else 3585)) else
              (if a ≤ 281 then (if a ≤ 280 then 3572 else 3559) else (if a ≤ 282 then 3547 else 3534))) else
            (if a ≤ 288 then
              (if a ≤ 286 then (if a ≤ 285 then (if a ≤ 284 then 3522 else 3509) else 3497) else (if a ≤ 287 then 3485 else 3473)) else
              (if a ≤ 290 then (if a ≤ 289 then 3461 else 3449) else (if a ≤ 291 then 3437 else 3425)))) else
          (if a ≤ 301 then
            (if a ≤ 297 then
              (if a ≤ 295 then (if a ≤ 294 then (if a ≤ 293 then 3413 else 3402) else 3390) else (if a ≤ 296 then 3379 else 3368)) else
              (if a ≤ 299 then (if a ≤ 298 then 3356 else 3345) else (if a ≤ 300 then 3334 else 3323))) else
            (if a ≤ 305 then (if a ≤ 303 then (if a ≤ 302 then 3312 else 3301) else (if a ≤ 304 then 3290 else 3279)) else (if a ≤ 307 then (if a ≤ 306 then 3268 else 3258) else (if a ≤ 308 then 3247 else 3237))))) else
        (if a ≤ 326 then
          (if a ≤ 318 then
            (if a ≤ 314 then
              (if a ≤ 312 then (if a ≤ 311 then (if a ≤ 310 then 3226 else 3216) else 3206) else (if a ≤ 313 then 3195 else 3185)) else
              (if a ≤ 316 then (if a ≤ 315 then 3175 else 3165) else (if a ≤ 317 then 3155 else 3145))) else
            (if a ≤ 322 then (if a ≤ 320 then (if a ≤ 319 then 3135 else 3125) else (if a ≤ 321 then 3116 else 3106)) else (if a ≤ 324 then (if a ≤ 323 then 3096 else 4527) else (if a ≤ 325 then 4053 else 3068)))) else
          (if a ≤ 335 then
            (if a ≤ 331 then
              (if a ≤ 329 then (if a ≤ 328 then (if a ≤ 327 then 3059 else 3049) else 3040) else (if a ≤ 330 then 4357 else 3022)) else
              (if a ≤ 333 then (if a ≤ 332 then 3013 else 3004) else (if a ≤ 334 then 2995 else 2986))) else
            (if a ≤ 339 then (if a ≤ 337 then (if a ≤ 336 then 4164 else 2968) else (if a ≤ 338 then 2959 else 2950)) else (if a ≤ 341 then (if a ≤ 340 then 4027 else 2933) else (if a ≤ 342 then 3899 else 2916)))))) else
      (if a ≤ 377 then
        (if a ≤ 360 then
          (if a ≤ 352 then
            (if a ≤ 348 then
              (if a ≤ 346 then (if a ≤ 345 then (if a ≤ 344 then 2907 else 3969) else 2891) else (if a ≤ 347 then 2882 else 2874)) else
              (if a ≤ 350 then (if a ≤ 349 then 2866 else 3810) else (if a ≤ 351 then 3470 else 2841))) else
            (if a ≤ 356 then (if a ≤ 354 then (if a ≤ 353 then 2833 else 5018) else (if a ≤ 355 then 2817 else 2809)) else (if a ≤ 358 then (if a ≤ 357 then 3986 else 2794) else (if a ≤ 359 then 2786 else 4167)))) else
          (if a ≤ 369 then
            (if a ≤ 365 then
              (if a ≤ 363 then (if a ≤ 362 then (if a ≤ 361 then 2771 else 2763) else 2755) else (if a ≤ 364 then 2748 else 2740)) else
              (if a ≤ 367 then (if a ≤ 366 then 5465 else 2725) else (if a ≤ 368 then 2718 else 2711))) else
            (if a ≤ 373 then (if a ≤ 371 then (if a ≤ 370 then 5406 else 2696) else (if a ≤ 372 then 5377 else 2681)) else (if a ≤ 375 then (if a ≤ 374 then 2674 else 3685) else (if a ≤ 376 then 2660 else 2653))))) else
        (if a ≤ 394 then
          (if a ≤ 386 then
            (if a ≤ 382 then
              (if a ≤ 380 then (if a ≤ 379 then (if a ≤ 378 then 3969 else 2639) else 2632) else (if a ≤ 381 then 2625 else 2618)) else
              (if a ≤ 384 then (if a ≤ 383 then 2611 else 3907) else (if a ≤ 385 then 3602 else 2591))) else
            (if a ≤ 390 then (if a ≤ 388 then (if a ≤ 387 then 2584 else 2578) else (if a ≤ 389 then 2571 else 5129)) else (if a ≤ 392 then (if a ≤ 391 then 2558 else 3374) else (if a ≤ 393 then 2545 else 2539)))) else
          (if a ≤ 403 then
            (if a ≤ 399 then
              (if a ≤ 397 then (if a ≤ 396 then (if a ≤ 395 then 2532 else 5051) else 2519) else (if a ≤ 398 then 2513 else 3314)) else
              (if a ≤ 401 then (if a ≤ 400 then 5209 else 2494) else (if a ≤ 402 then 4976 else 2482))) else
            (if a ≤ 407 then (if a ≤ 405 then (if a ≤ 404 then 2476 else 3704) else (if a ≤ 406 then 2464 else 2458)) else (if a ≤ 409 then (if a ≤ 408 then 3677 else 2445) else (if a ≤ 410 then 4879 else 2434))))))) else
    (if a ≤ 480 then
      (if a ≤ 446 then
        (if a ≤ 429 then
          (if a ≤ 420 then
            (if a ≤ 416 then
              (if a ≤ 414 then (if a ≤ 413 then (if a ≤ 412 then 2428 else 2422) else 4831) else (if a ≤ 415 then 2410 else 4808)) else
              (if a ≤ 418 then (if a ≤ 417 then 2399 else 4785) else (if a ≤ 419 then 2387 else 3773))) else
            (if a ≤ 425 then
              (if a ≤ 423 then (if a ≤ 422 then (if a ≤ 421 then 2376 else 2370) else 2365) else (if a ≤ 424 then 2359 else 3506)) else
              (if a ≤ 427 then (if a ≤ 426 then 4695 else 2342) else (if a ≤ 428 then 2337 else 2828)))) else
          (if a ≤ 438 then
            (if a ≤ 434 then
              (if a ≤ 432 then (if a ≤ 431 then (if a ≤ 430 then 7161 else 2321) else 3473) else (if a ≤ 433 then 2310 else 4609)) else
              (if a ≤ 436 then (if a ≤ 435 then 3449 else 2294) else (if a ≤ 437 then 2289 else 2414))) else
            (if a ≤ 442 then (if a ≤ 440 then (if a ≤ 439 then 2278 else 4735) else (if a ≤ 441 then 3440 else 2263)) else (if a ≤ 444 then (if a ≤ 443 then 2258 else 2542) else (if a ≤ 445 then 2248 else 2243))))) else
        (if a ≤ 463 then
          (if a ≤ 455 then
            (if a ≤ 451 then
              (if a ≤ 449 then (if a ≤ 448 then (if a ≤ 447 then 2238 else 4765) else 2228) else (if a ≤ 450 then 3334 else 2218)) else
              (if a ≤ 453 then (if a ≤ 452 then 2213 else 2208) else (if a ≤ 454 then 2203 else 2198))) else
            (if a ≤ 459 then (if a ≤ 457 then (if a ≤ 456 then 3290 else 2189) else (if a ≤ 458 then 2184 else 2179)) else (if a ≤ 461 then (if a ≤ 460 then 2174 else 2170) else (if a ≤ 462 then 6140 else 2160)))) else
          (if a ≤ 472 then
            (if a ≤ 468 then
              (if a ≤ 466 then (if a ≤ 465 then (if a ≤ 464 then 2156 else 2151) else 2146) else (if a ≤ 467 then 2142 else 4465)) else
              (if a ≤ 470 then (if a ≤ 469 then 2133 else 2128) else (if a ≤ 471 then 2124 else 2119))) else
            (if a ≤ 476 then (if a ≤ 474 then (if a ≤ 473 then 2115 else 3165) else (if a ≤ 475 then 2106 else 2101)) else (if a ≤ 478 then (if a ≤ 477 then 2097 else 2093) else (if a ≤ 479 then 2088 else 3125)))))) else
      (if a ≤ 514 then
        (if a ≤ 497 then
          (if a ≤ 489 then
            (if a ≤ 485 then
              (if a ≤ 483 then (if a ≤ 482 then (if a ≤ 481 then 2080 else 2075) else 2071) else (if a ≤ 484 then 5510 else 2062)) else
              (if a ≤ 487 then (if a ≤ 486 then 4116 else 2054) else (if a ≤ 488 then 2050 else 2045))) else
            (if a ≤ 493 then (if a ≤ 491 then (if a ≤ 490 then 2143 else 2037) else (if a ≤ 492 then 3049 else 2029)) else (if a ≤ 495 then (if a ≤ 494 then 2025 else 2021) else (if a ≤ 496 then 2017 else 2013)))) else
          (if a ≤ 506 then
            (if a ≤ 502 then
              (if a ≤ 500 then (if a ≤ 499 then (if a ≤ 498 then 6627 else 2005) else 4316) else (if a ≤ 501 then 1997 else 1993)) else
              (if a ≤ 504 then (if a ≤ 503 then 1989 else 1985) else (if a ≤ 505 then 1981 else 1977))) else
            (if a ≤ 510 then (if a ≤ 508 then (if a ≤ 507 then 2959 else 1969) else (if a ≤ 509 then 1965 else 4185)) else (if a ≤ 512 then (if a ≤ 511 then 1957 else 1954) else (if a ≤ 513 then 1950 else 1946))))) else
        (if a ≤ 531 then
          (if a ≤ 523 then
            (if a ≤ 519 then
              (if a ≤ 517 then (if a ≤ 516 then (if a ≤ 515 then 1942 else 2907) else 1935) else (if a ≤ 518 then 1931 else 1927)) else
              (if a ≤ 521 then (if a ≤ 520 then 4007 else 1920) else (if a ≤ 522 then 1916 else 1913))) else
            (if a ≤ 527 then (if a ≤ 525 then (if a ≤ 524 then 1909 else 1905) else (if a ≤ 526 then 1902 else 1898)) else (if a ≤ 529 then (if a ≤ 528 then 2841 else 1891) else (if a ≤ 530 then 1887 else 1884)))) else
          (if a ≤ 540 then
            (if a ≤ 536 then
              (if a ≤ 534 then (if a ≤ 533 then (if a ≤ 532 then 2851 else 1877) else 6180) else (if a ≤ 535 then 1870 else 1866)) else
              (if a ≤ 538 then (if a ≤ 537 then 1863 else 1859) else (if a ≤ 539 then 1856 else 1852))) else
            (if a ≤ 544 then (if a ≤ 542 then (if a ≤ 541 then 1849 else 1846) else (if a ≤ 543 then 1842 else 1839)) else (if a ≤ 546 then (if a ≤ 545 then 1835 else 1832) else (if a ≤ 547 then 1829 else 1825)))))))))
private theorem cert534 : BlockCertificate 534 548 1000000 weight534 := by decide +kernel
private theorem range534 : CheckedRange 534 548 := checked_range_of_weights weight534 cert534

theorem window_523_548 : CheckedRange 523 548 :=
  (adjacent_ranges range523 range534)

end Erdos542Packing
