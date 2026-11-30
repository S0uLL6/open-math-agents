module
public import Blocks

public section
namespace Erdos542Packing
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def weight549 (a : ℕ) : ℕ :=
  (if a ≤ 281 then
  (if a ≤ 140 then
    (if a ≤ 70 then
      (if a ≤ 35 then
        0 else
        (if a ≤ 53 then
          (if a ≤ 44 then
            0 else
            (if a ≤ 49 then
              0 else
              (if a ≤ 51 then 0 else (if a ≤ 52 then 0 else 1393)))) else
          0)) else
      (if a ≤ 105 then
        (if a ≤ 88 then
          (if a ≤ 79 then
            (if a ≤ 75 then
              (if a ≤ 73 then 0 else (if a ≤ 74 then 838 else 0)) else
              0) else
            (if a ≤ 84 then
              0 else
              (if a ≤ 86 then (if a ≤ 85 then 0 else 2510) else 0))) else
          0) else
        (if a ≤ 123 then
          (if a ≤ 114 then
            (if a ≤ 110 then
              0 else
              (if a ≤ 112 then (if a ≤ 111 then 1502 else 0) else (if a ≤ 113 then 1475 else 0))) else
            (if a ≤ 119 then
              (if a ≤ 117 then (if a ≤ 116 then 0 else 351) else (if a ≤ 118 then 1252 else 0)) else
              0)) else
          (if a ≤ 132 then
            (if a ≤ 128 then
              (if a ≤ 126 then 0 else (if a ≤ 127 then 1313 else 0)) else
              (if a ≤ 130 then 0 else (if a ≤ 131 then 1273 else 0))) else
            (if a ≤ 136 then 0 else (if a ≤ 138 then (if a ≤ 137 then 1217 else 0) else (if a ≤ 139 then 1200 else 0))))))) else
    (if a ≤ 211 then
      (if a ≤ 176 then
        (if a ≤ 158 then
          (if a ≤ 149 then
            (if a ≤ 145 then
              (if a ≤ 143 then (if a ≤ 142 then (if a ≤ 141 then 1183 else 0) else 162) else 0) else
              (if a ≤ 147 then (if a ≤ 146 then 1012 else 0) else (if a ≤ 148 then 0 else 1119))) else
            (if a ≤ 154 then
              (if a ≤ 152 then (if a ≤ 151 then (if a ≤ 150 then 0 else 1104) else 0) else 0) else
              (if a ≤ 156 then (if a ≤ 155 then 1076 else 0) else (if a ≤ 157 then 1062 else 0)))) else
          (if a ≤ 167 then
            (if a ≤ 163 then
              (if a ≤ 161 then (if a ≤ 160 then (if a ≤ 159 then 1049 else 0) else 0) else (if a ≤ 162 then 0 else 1023)) else
              (if a ≤ 165 then 0 else (if a ≤ 166 then 0 else 999))) else
            (if a ≤ 172 then
              (if a ≤ 170 then (if a ≤ 169 then (if a ≤ 168 then 0 else 987) else 166) else 0) else
              (if a ≤ 174 then (if a ≤ 173 then 964 else 0) else 0)))) else
        (if a ≤ 194 then
          (if a ≤ 185 then
            (if a ≤ 181 then
              (if a ≤ 179 then (if a ≤ 178 then 0 else 932) else (if a ≤ 180 then 0 else 921)) else
              (if a ≤ 183 then (if a ≤ 182 then 0 else 755) else (if a ≤ 184 then 2718 else 2703))) else
            (if a ≤ 190 then
              (if a ≤ 188 then (if a ≤ 187 then (if a ≤ 186 then 1345 else 0) else 2660) else (if a ≤ 189 then 0 else 2632)) else
              (if a ≤ 192 then (if a ≤ 191 then 2618 else 1303) else (if a ≤ 193 then 2591 else 2578)))) else
          (if a ≤ 203 then
            (if a ≤ 199 then
              (if a ≤ 197 then (if a ≤ 196 then 0 else 2539) else (if a ≤ 198 then 1263 else 2513)) else
              (if a ≤ 201 then 0 else (if a ≤ 202 then 2476 else 2464))) else
            (if a ≤ 207 then (if a ≤ 205 then (if a ≤ 204 then 1226 else 0) else (if a ≤ 206 then 2428 else 0)) else (if a ≤ 209 then (if a ≤ 208 then 2404 else 2393) else (if a ≤ 210 then 0 else 2370)))))) else
      (if a ≤ 246 then
        (if a ≤ 229 then
          (if a ≤ 220 then
            (if a ≤ 216 then
              (if a ≤ 214 then (if a ≤ 213 then (if a ≤ 212 then 2359 else 2214) else 2337) else 0) else
              (if a ≤ 218 then (if a ≤ 217 then 0 else 2294) else (if a ≤ 219 then 2153 else 0))) else
            (if a ≤ 225 then
              (if a ≤ 223 then (if a ≤ 222 then (if a ≤ 221 then 2263 else 0) else 2243) else (if a ≤ 224 then 2369 else 937)) else
              (if a ≤ 227 then (if a ≤ 226 then 2213 else 2203) else (if a ≤ 228 then 1584 else 2184)))) else
          (if a ≤ 238 then
            (if a ≤ 234 then
              (if a ≤ 232 then (if a ≤ 231 then (if a ≤ 230 then 2174 else 1204) else 2156) else (if a ≤ 233 then 2146 else 0)) else
              (if a ≤ 236 then (if a ≤ 235 then 2128 else 2119) else (if a ≤ 237 then 3798 else 0))) else
            (if a ≤ 242 then (if a ≤ 240 then (if a ≤ 239 then 2093 else 0) else (if a ≤ 241 then 2075 else 0)) else (if a ≤ 244 then (if a ≤ 243 then 0 else 2050) else (if a ≤ 245 then 1939 else 3127))))) else
        (if a ≤ 264 then
          (if a ≤ 255 then
            (if a ≤ 251 then
              (if a ≤ 249 then (if a ≤ 248 then (if a ≤ 247 then 1655 else 2017) else 0) else (if a ≤ 250 then 2350 else 1993)) else
              (if a ≤ 253 then (if a ≤ 252 then 0 else 1977) else (if a ≤ 254 then 1969 else 0))) else
            (if a ≤ 260 then
              (if a ≤ 258 then (if a ≤ 257 then (if a ≤ 256 then 1954 else 1946) else 2261) else (if a ≤ 259 then 1771 else 0)) else
              (if a ≤ 262 then (if a ≤ 261 then 1916 else 1909) else (if a ≤ 263 then 1902 else 947)))) else
          (if a ≤ 273 then
            (if a ≤ 269 then
              (if a ≤ 267 then (if a ≤ 266 then (if a ≤ 265 then 1887 else 0) else 0) else (if a ≤ 268 then 1866 else 1859)) else
              (if a ≤ 271 then (if a ≤ 270 then 0 else 1846) else 0)) else
            (if a ≤ 277 then (if a ≤ 275 then (if a ≤ 274 then 1825 else 3637) else (if a ≤ 276 then 3624 else 3611)) else (if a ≤ 279 then (if a ≤ 278 then 3598 else 3585) else (if a ≤ 280 then 3572 else 3559)))))))) else
  (if a ≤ 422 then
    (if a ≤ 352 then
      (if a ≤ 317 then
        (if a ≤ 299 then
          (if a ≤ 290 then
            (if a ≤ 286 then
              (if a ≤ 284 then (if a ≤ 283 then (if a ≤ 282 then 3547 else 3534) else 3522) else (if a ≤ 285 then 3509 else 3497)) else
              (if a ≤ 288 then (if a ≤ 287 then 3485 else 3473) else (if a ≤ 289 then 3461 else 3449))) else
            (if a ≤ 295 then
              (if a ≤ 293 then (if a ≤ 292 then (if a ≤ 291 then 3437 else 3425) else 3413) else (if a ≤ 294 then 3402 else 3390)) else
              (if a ≤ 297 then (if a ≤ 296 then 3379 else 3368) else (if a ≤ 298 then 3356 else 3345)))) else
          (if a ≤ 308 then
            (if a ≤ 304 then
              (if a ≤ 302 then (if a ≤ 301 then (if a ≤ 300 then 3334 else 3323) else 3312) else (if a ≤ 303 then 3301 else 3290)) else
              (if a ≤ 306 then (if a ≤ 305 then 3279 else 4358) else (if a ≤ 307 then 3258 else 3369))) else
            (if a ≤ 313 then
              (if a ≤ 311 then (if a ≤ 310 then (if a ≤ 309 then 3237 else 3226) else 3216) else (if a ≤ 312 then 3206 else 3195)) else
              (if a ≤ 315 then (if a ≤ 314 then 3185 else 3213) else (if a ≤ 316 then 3165 else 3155))))) else
        (if a ≤ 335 then
          (if a ≤ 326 then
            (if a ≤ 322 then
              (if a ≤ 320 then (if a ≤ 319 then (if a ≤ 318 then 3145 else 3135) else 3125) else (if a ≤ 321 then 3116 else 3106)) else
              (if a ≤ 324 then (if a ≤ 323 then 3096 else 3087) else (if a ≤ 325 then 3077 else 3068))) else
            (if a ≤ 331 then
              (if a ≤ 329 then (if a ≤ 328 then (if a ≤ 327 then 3059 else 3049) else 3040) else (if a ≤ 330 then 4357 else 3022)) else
              (if a ≤ 333 then (if a ≤ 332 then 3013 else 3004) else (if a ≤ 334 then 2995 else 2986)))) else
          (if a ≤ 344 then
            (if a ≤ 340 then
              (if a ≤ 338 then (if a ≤ 337 then (if a ≤ 336 then 3175 else 2968) else 2959) else (if a ≤ 339 then 2950 else 2942)) else
              (if a ≤ 342 then (if a ≤ 341 then 2933 else 3899) else (if a ≤ 343 then 2916 else 2907))) else
            (if a ≤ 348 then (if a ≤ 346 then (if a ≤ 345 then 4348 else 2891) else (if a ≤ 347 then 2882 else 6703)) else (if a ≤ 350 then (if a ≤ 349 then 2866 else 3810) else (if a ≤ 351 then 3573 else 2841)))))) else
      (if a ≤ 387 then
        (if a ≤ 370 then
          (if a ≤ 361 then
            (if a ≤ 357 then
              (if a ≤ 355 then (if a ≤ 354 then (if a ≤ 353 then 2833 else 3767) else 2817) else (if a ≤ 356 then 2809 else 4202)) else
              (if a ≤ 359 then (if a ≤ 358 then 2794 else 2786) else (if a ≤ 360 then 3959 else 2771))) else
            (if a ≤ 366 then
              (if a ≤ 364 then (if a ≤ 363 then (if a ≤ 362 then 2763 else 4058) else 2748) else (if a ≤ 365 then 2740 else 4099)) else
              (if a ≤ 368 then (if a ≤ 367 then 2725 else 2718) else (if a ≤ 369 then 2711 else 2703)))) else
          (if a ≤ 379 then
            (if a ≤ 375 then
              (if a ≤ 373 then (if a ≤ 372 then (if a ≤ 371 then 2696 else 4033) else 2681) else (if a ≤ 374 then 5348 else 3651)) else
              (if a ≤ 377 then (if a ≤ 376 then 2660 else 2653) else (if a ≤ 378 then 5292 else 2639))) else
            (if a ≤ 383 then (if a ≤ 381 then (if a ≤ 380 then 2632 else 2625) else (if a ≤ 382 then 2618 else 2611)) else (if a ≤ 385 then (if a ≤ 384 then 3907 else 3435) else (if a ≤ 386 then 2591 else 2584))))) else
        (if a ≤ 405 then
          (if a ≤ 396 then
            (if a ≤ 392 then
              (if a ≤ 390 then (if a ≤ 389 then (if a ≤ 388 then 2578 else 2571) else 5129) else (if a ≤ 391 then 2558 else 5103)) else
              (if a ≤ 394 then (if a ≤ 393 then 2545 else 2539) else (if a ≤ 395 then 2532 else 3788))) else
            (if a ≤ 401 then
              (if a ≤ 399 then (if a ≤ 398 then (if a ≤ 397 then 2519 else 2513) else 3314) else (if a ≤ 400 then 5000 else 2494)) else
              (if a ≤ 403 then (if a ≤ 402 then 6077 else 2482) else (if a ≤ 404 then 2476 else 4884)))) else
          (if a ≤ 414 then
            (if a ≤ 410 then
              (if a ≤ 408 then (if a ≤ 407 then (if a ≤ 406 then 2464 else 2458) else 3677) else (if a ≤ 409 then 2445 else 4879)) else
              (if a ≤ 412 then (if a ≤ 411 then 2434 else 2428) else (if a ≤ 413 then 2422 else 4831))) else
            (if a ≤ 418 then (if a ≤ 416 then (if a ≤ 415 then 2410 else 2404) else (if a ≤ 417 then 2399 else 2393)) else (if a ≤ 420 then (if a ≤ 419 then 2387 else 4762) else (if a ≤ 421 then 2376 else 2370))))))) else
    (if a ≤ 493 then
      (if a ≤ 458 then
        (if a ≤ 440 then
          (if a ≤ 431 then
            (if a ≤ 427 then
              (if a ≤ 425 then (if a ≤ 424 then (if a ≤ 423 then 2365 else 2359) else 4690) else (if a ≤ 426 then 3522 else 2342)) else
              (if a ≤ 429 then (if a ≤ 428 then 2337 else 3336) else (if a ≤ 430 then 4652 else 2321))) else
            (if a ≤ 436 then
              (if a ≤ 434 then (if a ≤ 433 then (if a ≤ 432 then 4630 else 2310) else 5503) else (if a ≤ 435 then 3449 else 2294)) else
              (if a ≤ 438 then (if a ≤ 437 then 2289 else 2414) else (if a ≤ 439 then 2278 else 4735)))) else
          (if a ≤ 449 then
            (if a ≤ 445 then
              (if a ≤ 443 then (if a ≤ 442 then (if a ≤ 441 then 3402 else 2263) else 2258) else (if a ≤ 444 then 4505 else 2248)) else
              (if a ≤ 447 then (if a ≤ 446 then 2243 else 2238) else (if a ≤ 448 then 3386 else 2228))) else
            (if a ≤ 454 then
              (if a ≤ 452 then (if a ≤ 451 then (if a ≤ 450 then 3508 else 2218) else 2213) else (if a ≤ 453 then 2208 else 2203)) else
              (if a ≤ 456 then (if a ≤ 455 then 3796 else 3290) else (if a ≤ 457 then 2189 else 2184))))) else
        (if a ≤ 476 then
          (if a ≤ 467 then
            (if a ≤ 463 then
              (if a ≤ 461 then (if a ≤ 460 then (if a ≤ 459 then 2179 else 2174) else 2170) else (if a ≤ 462 then 3126 else 2160)) else
              (if a ≤ 465 then (if a ≤ 464 then 2156 else 2151) else (if a ≤ 466 then 2146 else 2142))) else
            (if a ≤ 472 then
              (if a ≤ 470 then (if a ≤ 469 then (if a ≤ 468 then 4625 else 2133) else 2128) else (if a ≤ 471 then 2124 else 2119)) else
              (if a ≤ 474 then (if a ≤ 473 then 2115 else 3165) else (if a ≤ 475 then 2106 else 4202)))) else
          (if a ≤ 485 then
            (if a ≤ 481 then
              (if a ≤ 479 then (if a ≤ 478 then (if a ≤ 477 then 2097 else 2093) else 2088) else (if a ≤ 480 then 4375 else 2080)) else
              (if a ≤ 483 then (if a ≤ 482 then 2075 else 3106) else (if a ≤ 484 then 4208 else 2062))) else
            (if a ≤ 489 then (if a ≤ 487 then (if a ≤ 486 then 4377 else 2054) else (if a ≤ 488 then 2050 else 2045)) else (if a ≤ 491 then (if a ≤ 490 then 2143 else 2037) else (if a ≤ 492 then 3049 else 2029)))))) else
      (if a ≤ 528 then
        (if a ≤ 511 then
          (if a ≤ 502 then
            (if a ≤ 498 then
              (if a ≤ 496 then (if a ≤ 495 then (if a ≤ 494 then 2394 else 2021) else 2017) else (if a ≤ 497 then 2013 else 6627)) else
              (if a ≤ 500 then (if a ≤ 499 then 2005 else 2000) else (if a ≤ 501 then 1997 else 1993))) else
            (if a ≤ 507 then
              (if a ≤ 505 then (if a ≤ 504 then (if a ≤ 503 then 1989 else 3969) else 1981) else (if a ≤ 506 then 1977 else 1973)) else
              (if a ≤ 509 then (if a ≤ 508 then 1969 else 1965) else (if a ≤ 510 then 3969 else 1957)))) else
          (if a ≤ 520 then
            (if a ≤ 516 then
              (if a ≤ 514 then (if a ≤ 513 then (if a ≤ 512 then 1954 else 1950) else 1946) else (if a ≤ 515 then 1942 else 2907)) else
              (if a ≤ 518 then (if a ≤ 517 then 1935 else 2091) else (if a ≤ 519 then 1927 else 3847))) else
            (if a ≤ 524 then (if a ≤ 522 then (if a ≤ 521 then 1920 else 1916) else (if a ≤ 523 then 1913 else 1909)) else (if a ≤ 526 then (if a ≤ 525 then 1905 else 1902) else (if a ≤ 527 then 1898 else 2841))))) else
        (if a ≤ 546 then
          (if a ≤ 537 then
            (if a ≤ 533 then
              (if a ≤ 531 then (if a ≤ 530 then (if a ≤ 529 then 1891 else 1887) else 1884) else (if a ≤ 532 then 4205 else 1877)) else
              (if a ≤ 535 then (if a ≤ 534 then 6180 else 1870) else (if a ≤ 536 then 1866 else 1863))) else
            (if a ≤ 542 then
              (if a ≤ 540 then (if a ≤ 539 then (if a ≤ 538 then 1859 else 1856) else 3704) else (if a ≤ 541 then 1849 else 1846)) else
              (if a ≤ 544 then (if a ≤ 543 then 1842 else 3677) else (if a ≤ 545 then 1835 else 4447)))) else
          (if a ≤ 555 then
            (if a ≤ 551 then
              (if a ≤ 549 then (if a ≤ 548 then (if a ≤ 547 then 1829 else 1825) else 1822) else (if a ≤ 550 then 1819 else 1815)) else
              (if a ≤ 553 then (if a ≤ 552 then 1812 else 1809) else (if a ≤ 554 then 1806 else 1802))) else
            (if a ≤ 559 then (if a ≤ 557 then (if a ≤ 556 then 1799 else 1796) else (if a ≤ 558 then 1793 else 1789)) else (if a ≤ 561 then (if a ≤ 560 then 1786 else 1783) else (if a ≤ 562 then 1780 else 1777)))))))))
private theorem cert549 : BlockCertificate 549 563 1000000 weight549 := by decide +kernel
private theorem range549 : CheckedRange 549 563 := checked_range_of_weights weight549 cert549

private def weight564 (a : ℕ) : ℕ :=
  (if a ≤ 289 then
  (if a ≤ 144 then
    (if a ≤ 72 then
      (if a ≤ 36 then
        0 else
        (if a ≤ 54 then
          (if a ≤ 45 then
            (if a ≤ 41 then
              0 else
              (if a ≤ 43 then (if a ≤ 42 then 0 else 721) else 0)) else
            (if a ≤ 50 then
              0 else
              (if a ≤ 52 then 0 else (if a ≤ 53 then 1393 else 0)))) else
          (if a ≤ 63 then
            0 else
            (if a ≤ 68 then
              (if a ≤ 66 then 0 else (if a ≤ 67 then 1102 else 0)) else
              0)))) else
      (if a ≤ 108 then
        (if a ≤ 90 then
          (if a ≤ 81 then
            (if a ≤ 77 then
              (if a ≤ 75 then (if a ≤ 74 then (if a ≤ 73 then 0 else 2339) else 0) else 0) else
              0) else
            0) else
          (if a ≤ 99 then
            (if a ≤ 95 then
              (if a ≤ 93 then (if a ≤ 92 then 0 else 986) else 0) else
              0) else
            0)) else
        (if a ≤ 126 then
          (if a ≤ 117 then
            (if a ≤ 113 then
              (if a ≤ 111 then 0 else (if a ≤ 112 then 0 else 1475)) else
              (if a ≤ 115 then (if a ≤ 114 then 488 else 199) else (if a ≤ 116 then 674 else 0))) else
            (if a ≤ 122 then
              (if a ≤ 120 then (if a ≤ 119 then (if a ≤ 118 then 1252 else 1401) else 0) else 0) else
              0)) else
          (if a ≤ 135 then
            (if a ≤ 131 then
              (if a ≤ 129 then (if a ≤ 128 then (if a ≤ 127 then 1313 else 0) else 1099) else (if a ≤ 130 then 0 else 1273)) else
              0) else
            (if a ≤ 140 then
              (if a ≤ 138 then (if a ≤ 137 then (if a ≤ 136 then 0 else 1217) else 0) else (if a ≤ 139 then 1200 else 0)) else
              0))))) else
    (if a ≤ 217 then
      (if a ≤ 181 then
        (if a ≤ 163 then
          (if a ≤ 154 then
            (if a ≤ 149 then
              (if a ≤ 147 then 0 else (if a ≤ 148 then 0 else 1119)) else
              (if a ≤ 152 then (if a ≤ 151 then (if a ≤ 150 then 0 else 1104) else 0) else 0)) else
            (if a ≤ 159 then
              (if a ≤ 157 then (if a ≤ 156 then (if a ≤ 155 then 2328 else 0) else 1062) else (if a ≤ 158 then 935 else 1049)) else
              (if a ≤ 161 then 0 else (if a ≤ 162 then 238 else 1023)))) else
          (if a ≤ 172 then
            (if a ≤ 168 then
              (if a ≤ 166 then 0 else (if a ≤ 167 then 999 else 0)) else
              0) else
            (if a ≤ 177 then
              (if a ≤ 175 then (if a ≤ 174 then (if a ≤ 173 then 964 else 578) else 0) else (if a ≤ 176 then 0 else 781)) else
              (if a ≤ 179 then (if a ≤ 178 then 0 else 932) else (if a ≤ 180 then 0 else 921))))) else
        (if a ≤ 199 then
          (if a ≤ 190 then
            (if a ≤ 186 then
              (if a ≤ 184 then (if a ≤ 183 then (if a ≤ 182 then 0 else 755) else 0) else 0) else
              (if a ≤ 188 then (if a ≤ 187 then 892 else 2296) else (if a ≤ 189 then 1522 else 2632))) else
            (if a ≤ 195 then
              (if a ≤ 193 then (if a ≤ 192 then (if a ≤ 191 then 2618 else 0) else 2591) else (if a ≤ 194 then 2578 else 1283)) else
              (if a ≤ 197 then (if a ≤ 196 then 1233 else 2539) else (if a ≤ 198 then 1066 else 2513)))) else
          (if a ≤ 208 then
            (if a ≤ 204 then
              (if a ≤ 202 then (if a ≤ 201 then (if a ≤ 200 then 2500 else 0) else 2476) else 0) else
              (if a ≤ 206 then (if a ≤ 205 then 0 else 2428) else 0)) else
            (if a ≤ 213 then
              (if a ≤ 211 then (if a ≤ 210 then (if a ≤ 209 then 2393 else 0) else 2370) else (if a ≤ 212 then 2359 else 0)) else
              (if a ≤ 215 then (if a ≤ 214 then 2337 else 0) else (if a ≤ 216 then 1158 else 0)))))) else
      (if a ≤ 253 then
        (if a ≤ 235 then
          (if a ≤ 226 then
            (if a ≤ 222 then
              (if a ≤ 220 then (if a ≤ 219 then (if a ≤ 218 then 2294 else 0) else 0) else (if a ≤ 221 then 1471 else 0)) else
              (if a ≤ 224 then (if a ≤ 223 then 2243 else 0) else (if a ≤ 225 then 0 else 2213))) else
            (if a ≤ 231 then
              (if a ≤ 229 then (if a ≤ 228 then (if a ≤ 227 then 2203 else 1097) else 2184) else (if a ≤ 230 then 0 else 1047)) else
              (if a ≤ 233 then (if a ≤ 232 then 2156 else 2146) else (if a ≤ 234 then 0 else 2128)))) else
          (if a ≤ 244 then
            (if a ≤ 240 then
              (if a ≤ 238 then (if a ≤ 237 then (if a ≤ 236 then 2119 else 1990) else 1423) else (if a ≤ 239 then 2093 else 2246)) else
              (if a ≤ 242 then (if a ≤ 241 then 2075 else 0) else (if a ≤ 243 then 0 else 2050))) else
            (if a ≤ 249 then
              (if a ≤ 247 then 0 else (if a ≤ 248 then 2017 else 0)) else
              (if a ≤ 251 then (if a ≤ 250 then 3302 else 1993) else (if a ≤ 252 then 1191 else 0))))) else
        (if a ≤ 271 then
          (if a ≤ 262 then
            (if a ≤ 258 then
              (if a ≤ 256 then (if a ≤ 255 then (if a ≤ 254 then 1969 else 0) else 1954) else (if a ≤ 257 then 1946 else 0)) else
              (if a ≤ 260 then (if a ≤ 259 then 0 else 1924) else (if a ≤ 261 then 1916 else 1909))) else
            (if a ≤ 267 then
              (if a ≤ 265 then (if a ≤ 264 then (if a ≤ 263 then 1902 else 0) else 1887) else 0) else
              (if a ≤ 269 then (if a ≤ 268 then 1866 else 1859) else (if a ≤ 270 then 0 else 1846)))) else
          (if a ≤ 280 then
            (if a ≤ 276 then
              (if a ≤ 274 then (if a ≤ 273 then (if a ≤ 272 then 0 else 916) else 1825) else (if a ≤ 275 then 0 else 906)) else
              (if a ≤ 278 then (if a ≤ 277 then 1806 else 1799) else (if a ≤ 279 then 1793 else 1786))) else
            (if a ≤ 285 then
              (if a ≤ 283 then (if a ≤ 282 then (if a ≤ 281 then 1780 else 0) else 3534) else (if a ≤ 284 then 3522 else 3509)) else
              (if a ≤ 287 then (if a ≤ 286 then 3497 else 3485) else (if a ≤ 288 then 3473 else 3461)))))))) else
  (if a ≤ 434 then
    (if a ≤ 362 then
      (if a ≤ 326 then
        (if a ≤ 308 then
          (if a ≤ 299 then
            (if a ≤ 294 then
              (if a ≤ 292 then (if a ≤ 291 then (if a ≤ 290 then 3449 else 3437) else 3425) else (if a ≤ 293 then 3413 else 3402)) else
              (if a ≤ 297 then (if a ≤ 296 then (if a ≤ 295 then 3390 else 3379) else 3368) else (if a ≤ 298 then 3356 else 3345))) else
            (if a ≤ 304 then
              (if a ≤ 302 then (if a ≤ 301 then (if a ≤ 300 then 3334 else 3323) else 3312) else (if a ≤ 303 then 3301 else 3290)) else
              (if a ≤ 306 then (if a ≤ 305 then 3279 else 3635) else (if a ≤ 307 then 3258 else 3247)))) else
          (if a ≤ 317 then
            (if a ≤ 313 then
              (if a ≤ 311 then (if a ≤ 310 then (if a ≤ 309 then 3237 else 3226) else 3216) else (if a ≤ 312 then 3206 else 3195)) else
              (if a ≤ 315 then (if a ≤ 314 then 3185 else 3175) else (if a ≤ 316 then 3165 else 3155))) else
            (if a ≤ 322 then
              (if a ≤ 320 then (if a ≤ 319 then (if a ≤ 318 then 3145 else 3135) else 3125) else (if a ≤ 321 then 3116 else 4141)) else
              (if a ≤ 324 then (if a ≤ 323 then 3096 else 3087) else (if a ≤ 325 then 3077 else 3068))))) else
        (if a ≤ 344 then
          (if a ≤ 335 then
            (if a ≤ 331 then
              (if a ≤ 329 then (if a ≤ 328 then (if a ≤ 327 then 3059 else 3049) else 3040) else (if a ≤ 330 then 3031 else 3022)) else
              (if a ≤ 333 then (if a ≤ 332 then 3013 else 3004) else (if a ≤ 334 then 2995 else 2986))) else
            (if a ≤ 340 then
              (if a ≤ 338 then (if a ≤ 337 then (if a ≤ 336 then 2977 else 2968) else 2959) else (if a ≤ 339 then 2950 else 3348)) else
              (if a ≤ 342 then (if a ≤ 341 then 2933 else 3899) else (if a ≤ 343 then 2916 else 2907)))) else
          (if a ≤ 353 then
            (if a ≤ 349 then
              (if a ≤ 347 then (if a ≤ 346 then (if a ≤ 345 then 3969 else 2891) else 2882) else (if a ≤ 348 then 3638 else 2866)) else
              (if a ≤ 351 then (if a ≤ 350 then 2858 else 2850) else (if a ≤ 352 then 2841 else 2833))) else
            (if a ≤ 358 then
              (if a ≤ 356 then (if a ≤ 355 then (if a ≤ 354 then 2987 else 2817) else 2809) else (if a ≤ 357 then 2802 else 2794)) else
              (if a ≤ 360 then (if a ≤ 359 then 2786 else 2963) else (if a ≤ 361 then 2771 else 2763)))))) else
      (if a ≤ 398 then
        (if a ≤ 380 then
          (if a ≤ 371 then
            (if a ≤ 367 then
              (if a ≤ 365 then (if a ≤ 364 then (if a ≤ 363 then 4133 else 2748) else 2740) else (if a ≤ 366 then 4099 else 2725)) else
              (if a ≤ 369 then (if a ≤ 368 then 2718 else 2711) else (if a ≤ 370 then 3604 else 2696))) else
            (if a ≤ 376 then
              (if a ≤ 374 then (if a ≤ 373 then (if a ≤ 372 then 4033 else 2681) else 2674) else (if a ≤ 375 then 2699 else 2660)) else
              (if a ≤ 378 then (if a ≤ 377 then 2653 else 3770) else (if a ≤ 379 then 2639 else 2632)))) else
          (if a ≤ 389 then
            (if a ≤ 385 then
              (if a ≤ 383 then (if a ≤ 382 then (if a ≤ 381 then 2625 else 2618) else 2611) else (if a ≤ 384 then 5209 else 3556)) else
              (if a ≤ 387 then (if a ≤ 386 then 2591 else 2584) else (if a ≤ 388 then 2578 else 2571))) else
            (if a ≤ 394 then
              (if a ≤ 392 then (if a ≤ 391 then (if a ≤ 390 then 3847 else 2558) else 3870) else (if a ≤ 393 then 2545 else 2539)) else
              (if a ≤ 396 then (if a ≤ 395 then 2532 else 3985) else (if a ≤ 397 then 2519 else 2513))))) else
        (if a ≤ 416 then
          (if a ≤ 407 then
            (if a ≤ 403 then
              (if a ≤ 401 then (if a ≤ 400 then (if a ≤ 399 then 3314 else 2500) else 2494) else (if a ≤ 402 then 4976 else 2482)) else
              (if a ≤ 405 then (if a ≤ 404 then 2476 else 4907) else (if a ≤ 406 then 4927 else 2458))) else
            (if a ≤ 412 then
              (if a ≤ 410 then (if a ≤ 409 then (if a ≤ 408 then 4902 else 2445) else 4879) else (if a ≤ 411 then 2434 else 2428)) else
              (if a ≤ 414 then (if a ≤ 413 then 2422 else 4831) else (if a ≤ 415 then 2410 else 4808)))) else
          (if a ≤ 425 then
            (if a ≤ 421 then
              (if a ≤ 419 then (if a ≤ 418 then (if a ≤ 417 then 2399 else 2393) else 2387) else (if a ≤ 420 then 4762 else 2376)) else
              (if a ≤ 423 then (if a ≤ 422 then 2370 else 2365) else (if a ≤ 424 then 2359 else 4496))) else
            (if a ≤ 430 then
              (if a ≤ 428 then (if a ≤ 427 then (if a ≤ 426 then 5735 else 2342) else 2337) else (if a ≤ 429 then 3497 else 4652)) else
              (if a ≤ 432 then (if a ≤ 431 then 2321 else 3473) else (if a ≤ 433 then 2310 else 4609))))))) else
    (if a ≤ 507 then
      (if a ≤ 471 then
        (if a ≤ 453 then
          (if a ≤ 444 then
            (if a ≤ 439 then
              (if a ≤ 437 then (if a ≤ 436 then (if a ≤ 435 then 3449 else 2294) else 2289) else (if a ≤ 438 then 5578 else 2278)) else
              (if a ≤ 442 then (if a ≤ 441 then (if a ≤ 440 then 4735 else 3402) else 3055) else (if a ≤ 443 then 2258 else 4505))) else
            (if a ≤ 449 then
              (if a ≤ 447 then (if a ≤ 446 then (if a ≤ 445 then 2248 else 2243) else 2238) else (if a ≤ 448 then 4465 else 2228)) else
              (if a ≤ 451 then (if a ≤ 450 then 4445 else 2218) else (if a ≤ 452 then 2213 else 2208)))) else
          (if a ≤ 462 then
            (if a ≤ 458 then
              (if a ≤ 456 then (if a ≤ 455 then (if a ≤ 454 then 2203 else 4579) else 3290) else (if a ≤ 457 then 2189 else 2184)) else
              (if a ≤ 460 then (if a ≤ 459 then 2902 else 4529) else (if a ≤ 461 then 2170 else 3283))) else
            (if a ≤ 467 then
              (if a ≤ 465 then (if a ≤ 464 then (if a ≤ 463 then 2160 else 2156) else 2151) else (if a ≤ 466 then 2146 else 2142)) else
              (if a ≤ 469 then (if a ≤ 468 then 5699 else 2133) else (if a ≤ 470 then 2128 else 2124))))) else
        (if a ≤ 489 then
          (if a ≤ 480 then
            (if a ≤ 476 then
              (if a ≤ 474 then (if a ≤ 473 then (if a ≤ 472 then 2119 else 2115) else 2231) else (if a ≤ 475 then 2106 else 2780)) else
              (if a ≤ 478 then (if a ≤ 477 then 2097 else 2093) else (if a ≤ 479 then 2088 else 3125))) else
            (if a ≤ 485 then
              (if a ≤ 483 then (if a ≤ 482 then (if a ≤ 481 then 2080 else 2075) else 2071) else (if a ≤ 484 then 4133 else 2062)) else
              (if a ≤ 487 then (if a ≤ 486 then 4116 else 2054) else (if a ≤ 488 then 2050 else 2045)))) else
          (if a ≤ 498 then
            (if a ≤ 494 then
              (if a ≤ 492 then (if a ≤ 491 then (if a ≤ 490 then 4082 else 2037) else 6176) else (if a ≤ 493 then 2029 else 4049)) else
              (if a ≤ 496 then (if a ≤ 495 then 3031 else 2017) else (if a ≤ 497 then 2013 else 6627))) else
            (if a ≤ 503 then
              (if a ≤ 501 then (if a ≤ 500 then (if a ≤ 499 then 2005 else 2000) else 1997) else (if a ≤ 502 then 1993 else 1989)) else
              (if a ≤ 505 then (if a ≤ 504 then 2977 else 1981) else (if a ≤ 506 then 3953 else 2959)))))) else
      (if a ≤ 543 then
        (if a ≤ 525 then
          (if a ≤ 516 then
            (if a ≤ 512 then
              (if a ≤ 510 then (if a ≤ 509 then (if a ≤ 508 then 1969 else 1965) else 3922) else (if a ≤ 511 then 1957 else 1954)) else
              (if a ≤ 514 then (if a ≤ 513 then 1950 else 1946) else (if a ≤ 515 then 1942 else 4070))) else
            (if a ≤ 521 then
              (if a ≤ 519 then (if a ≤ 518 then (if a ≤ 517 then 1935 else 3862) else 1927) else (if a ≤ 520 then 1924 else 1920)) else
              (if a ≤ 523 then (if a ≤ 522 then 1916 else 1913) else (if a ≤ 524 then 1909 else 2858)))) else
          (if a ≤ 534 then
            (if a ≤ 530 then
              (if a ≤ 528 then (if a ≤ 527 then (if a ≤ 526 then 1902 else 1898) else 3788) else (if a ≤ 529 then 1891 else 1887)) else
              (if a ≤ 532 then (if a ≤ 531 then 1884 else 4205) else (if a ≤ 533 then 1877 else 6180))) else
            (if a ≤ 539 then
              (if a ≤ 537 then (if a ≤ 536 then (if a ≤ 535 then 1870 else 1866) else 1863) else (if a ≤ 538 then 1859 else 1856)) else
              (if a ≤ 541 then (if a ≤ 540 then 3704 else 1849) else (if a ≤ 542 then 1846 else 1842))))) else
        (if a ≤ 561 then
          (if a ≤ 552 then
            (if a ≤ 548 then
              (if a ≤ 546 then (if a ≤ 545 then (if a ≤ 544 then 3677 else 1835) else 2748) else (if a ≤ 547 then 1829 else 1825)) else
              (if a ≤ 550 then (if a ≤ 549 then 1822 else 3831) else (if a ≤ 551 then 1815 else 2718))) else
            (if a ≤ 557 then
              (if a ≤ 555 then (if a ≤ 554 then (if a ≤ 553 then 1809 else 1806) else 1802) else (if a ≤ 556 then 1799 else 1796)) else
              (if a ≤ 559 then (if a ≤ 558 then 1793 else 1789) else (if a ≤ 560 then 1786 else 1783)))) else
          (if a ≤ 570 then
            (if a ≤ 566 then
              (if a ≤ 564 then (if a ≤ 563 then (if a ≤ 562 then 1780 else 1777) else 4729) else (if a ≤ 565 then 1770 else 1767)) else
              (if a ≤ 568 then (if a ≤ 567 then 1764 else 1761) else (if a ≤ 569 then 1758 else 1755))) else
            (if a ≤ 575 then
              (if a ≤ 573 then (if a ≤ 572 then (if a ≤ 571 then 1752 else 1749) else 1746) else (if a ≤ 574 then 1743 else 1740)) else
              (if a ≤ 577 then (if a ≤ 576 then 1737 else 1734) else (if a ≤ 578 then 1731 else 1728)))))))))
private theorem cert564 : BlockCertificate 564 579 1000000 weight564 := by decide +kernel
private theorem range564 : CheckedRange 564 579 := checked_range_of_weights weight564 cert564

theorem window_549_579 : CheckedRange 549 579 :=
  (adjacent_ranges range549 range564)

end Erdos542Packing
