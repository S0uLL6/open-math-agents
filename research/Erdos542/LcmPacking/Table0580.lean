module
public import Blocks

public section
namespace Erdos542Packing
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def weight580 (a : ℕ) : ℕ :=
  (if a ≤ 297 then
  (if a ≤ 148 then
    (if a ≤ 74 then
      (if a ≤ 37 then
        0 else
        (if a ≤ 56 then
          (if a ≤ 47 then
            0 else
            (if a ≤ 52 then
              0 else
              (if a ≤ 54 then (if a ≤ 53 then 1393 else 0) else 0))) else
          (if a ≤ 65 then
            (if a ≤ 61 then
              (if a ≤ 59 then 0 else (if a ≤ 60 then 0 else 755)) else
              0) else
            (if a ≤ 70 then
              (if a ≤ 68 then (if a ≤ 67 then (if a ≤ 66 then 0 else 1102) else 0) else 0) else
              (if a ≤ 72 then (if a ≤ 71 then 1040 else 0) else 0))))) else
      (if a ≤ 111 then
        (if a ≤ 93 then
          (if a ≤ 84 then
            0 else
            (if a ≤ 89 then
              (if a ≤ 87 then 0 else (if a ≤ 88 then 0 else 2435)) else
              0)) else
          (if a ≤ 102 then
            (if a ≤ 98 then
              (if a ≤ 96 then (if a ≤ 95 then (if a ≤ 94 then 0 else 2239) else 0) else 0) else
              0) else
            0)) else
        (if a ≤ 130 then
          (if a ≤ 121 then
            (if a ≤ 116 then
              0 else
              (if a ≤ 119 then (if a ≤ 118 then (if a ≤ 117 then 1425 else 1252) else 0) else 0)) else
            (if a ≤ 126 then
              0 else
              (if a ≤ 128 then (if a ≤ 127 then 1313 else 87) else (if a ≤ 129 then 1292 else 0)))) else
          (if a ≤ 139 then
            (if a ≤ 135 then
              (if a ≤ 133 then (if a ≤ 132 then (if a ≤ 131 then 1273 else 0) else 0) else 0) else
              (if a ≤ 137 then (if a ≤ 136 then 0 else 1217) else (if a ≤ 138 then 0 else 1200))) else
            (if a ≤ 144 then
              (if a ≤ 142 then (if a ≤ 141 then (if a ≤ 140 then 0 else 1183) else 0) else (if a ≤ 143 then 372 else 0)) else
              (if a ≤ 146 then 0 else (if a ≤ 147 then 0 else 2339))))))) else
    (if a ≤ 223 then
      (if a ≤ 186 then
        (if a ≤ 167 then
          (if a ≤ 158 then
            (if a ≤ 153 then
              (if a ≤ 151 then (if a ≤ 150 then (if a ≤ 149 then 1119 else 0) else 1104) else 0) else
              (if a ≤ 156 then (if a ≤ 155 then (if a ≤ 154 then 0 else 90) else 0) else (if a ≤ 157 then 1062 else 0))) else
            (if a ≤ 163 then
              (if a ≤ 161 then (if a ≤ 160 then (if a ≤ 159 then 1049 else 0) else 0) else (if a ≤ 162 then 0 else 1023)) else
              (if a ≤ 165 then 0 else (if a ≤ 166 then 1005 else 999)))) else
          (if a ≤ 177 then
            (if a ≤ 172 then
              (if a ≤ 170 then (if a ≤ 169 then (if a ≤ 168 then 0 else 987) else 0) else 0) else
              (if a ≤ 175 then (if a ≤ 174 then (if a ≤ 173 then 964 else 1786) else 953) else (if a ≤ 176 then 0 else 781))) else
            (if a ≤ 182 then
              (if a ≤ 180 then (if a ≤ 179 then (if a ≤ 178 then 0 else 932) else 0) else (if a ≤ 181 then 921 else 0)) else
              (if a ≤ 184 then 0 else (if a ≤ 185 then 901 else 0))))) else
        (if a ≤ 205 then
          (if a ≤ 196 then
            (if a ≤ 191 then
              (if a ≤ 189 then 0 else (if a ≤ 190 then 0 else 873)) else
              (if a ≤ 194 then (if a ≤ 193 then (if a ≤ 192 then 0 else 864) else 2578) else (if a ≤ 195 then 1283 else 0))) else
            (if a ≤ 201 then
              (if a ≤ 199 then (if a ≤ 198 then (if a ≤ 197 then 2539 else 1263) else 2513) else 0) else
              (if a ≤ 203 then (if a ≤ 202 then 2476 else 2692) else (if a ≤ 204 then 1226 else 0)))) else
          (if a ≤ 214 then
            (if a ≤ 210 then
              (if a ≤ 208 then (if a ≤ 207 then (if a ≤ 206 then 2428 else 1167) else 0) else 0) else
              (if a ≤ 212 then (if a ≤ 211 then 2370 else 2359) else (if a ≤ 213 then 1174 else 2337))) else
            (if a ≤ 219 then
              (if a ≤ 217 then 0 else (if a ≤ 218 then 2294 else 0)) else
              (if a ≤ 221 then 0 else (if a ≤ 222 then 0 else 2243)))))) else
      (if a ≤ 260 then
        (if a ≤ 242 then
          (if a ≤ 233 then
            (if a ≤ 228 then
              (if a ≤ 226 then (if a ≤ 225 then (if a ≤ 224 then 2233 else 0) else 2213) else (if a ≤ 227 then 2203 else 1097)) else
              (if a ≤ 231 then (if a ≤ 230 then (if a ≤ 229 then 2184 else 0) else 1083) else (if a ≤ 232 then 2156 else 2146))) else
            (if a ≤ 238 then
              (if a ≤ 236 then (if a ≤ 235 then 0 else 2119) else 0) else
              (if a ≤ 240 then (if a ≤ 239 then 2093 else 1042) else (if a ≤ 241 then 2075 else 0)))) else
          (if a ≤ 251 then
            (if a ≤ 247 then
              (if a ≤ 245 then (if a ≤ 244 then (if a ≤ 243 then 1029 else 2050) else 0) else (if a ≤ 246 then 2372 else 0)) else
              (if a ≤ 249 then (if a ≤ 248 then 2017 else 3615) else (if a ≤ 250 then 0 else 1993))) else
            (if a ≤ 256 then
              (if a ≤ 254 then (if a ≤ 253 then (if a ≤ 252 then 1191 else 0) else 1969) else (if a ≤ 255 then 0 else 1954)) else
              (if a ≤ 258 then (if a ≤ 257 then 1946 else 0) else (if a ≤ 259 then 1931 else 1924))))) else
        (if a ≤ 279 then
          (if a ≤ 270 then
            (if a ≤ 265 then
              (if a ≤ 263 then (if a ≤ 262 then (if a ≤ 261 then 1916 else 1909) else 1902) else (if a ≤ 264 then 0 else 1887)) else
              (if a ≤ 268 then (if a ≤ 267 then (if a ≤ 266 then 909 else 0) else 1866) else (if a ≤ 269 then 1859 else 0))) else
            (if a ≤ 275 then
              (if a ≤ 273 then (if a ≤ 272 then (if a ≤ 271 then 1846 else 0) else 916) else (if a ≤ 274 then 1825 else 1819)) else
              (if a ≤ 277 then (if a ≤ 276 then 0 else 1806) else (if a ≤ 278 then 1799 else 0)))) else
          (if a ≤ 288 then
            (if a ≤ 284 then
              (if a ≤ 282 then (if a ≤ 281 then (if a ≤ 280 then 0 else 1780) else 887) else (if a ≤ 283 then 1767 else 1761)) else
              (if a ≤ 286 then (if a ≤ 285 then 0 else 1749) else (if a ≤ 287 then 1743 else 0))) else
            (if a ≤ 293 then
              (if a ≤ 291 then (if a ≤ 290 then (if a ≤ 289 then 1731 else 2169) else 3437) else (if a ≤ 292 then 3425 else 3413)) else
              (if a ≤ 295 then (if a ≤ 294 then 3402 else 3390) else (if a ≤ 296 then 3379 else 3368)))))))) else
  (if a ≤ 446 then
    (if a ≤ 372 then
      (if a ≤ 335 then
        (if a ≤ 316 then
          (if a ≤ 307 then
            (if a ≤ 302 then
              (if a ≤ 300 then (if a ≤ 299 then (if a ≤ 298 then 3356 else 3345) else 3334) else (if a ≤ 301 then 3323 else 3312)) else
              (if a ≤ 305 then (if a ≤ 304 then (if a ≤ 303 then 3301 else 3290) else 3279) else (if a ≤ 306 then 3268 else 3258))) else
            (if a ≤ 312 then
              (if a ≤ 310 then (if a ≤ 309 then (if a ≤ 308 then 3247 else 3237) else 3226) else (if a ≤ 311 then 3216 else 3206)) else
              (if a ≤ 314 then (if a ≤ 313 then 3195 else 3185) else (if a ≤ 315 then 3175 else 3165)))) else
          (if a ≤ 326 then
            (if a ≤ 321 then
              (if a ≤ 319 then (if a ≤ 318 then (if a ≤ 317 then 3155 else 3145) else 3135) else (if a ≤ 320 then 3125 else 3116)) else
              (if a ≤ 324 then (if a ≤ 323 then (if a ≤ 322 then 3253 else 3096) else 3087) else (if a ≤ 325 then 3077 else 3068))) else
            (if a ≤ 331 then
              (if a ≤ 329 then (if a ≤ 328 then (if a ≤ 327 then 3059 else 3049) else 3040) else (if a ≤ 330 then 3226 else 3022)) else
              (if a ≤ 333 then (if a ≤ 332 then 3013 else 3004) else (if a ≤ 334 then 2995 else 2986))))) else
        (if a ≤ 354 then
          (if a ≤ 345 then
            (if a ≤ 340 then
              (if a ≤ 338 then (if a ≤ 337 then (if a ≤ 336 then 2977 else 2968) else 2959) else (if a ≤ 339 then 2950 else 2942)) else
              (if a ≤ 343 then (if a ≤ 342 then (if a ≤ 341 then 2933 else 3068) else 2916) else (if a ≤ 344 then 2907 else 2899))) else
            (if a ≤ 350 then
              (if a ≤ 348 then (if a ≤ 347 then (if a ≤ 346 then 2891 else 2882) else 2874) else (if a ≤ 349 then 2866 else 2858)) else
              (if a ≤ 352 then (if a ≤ 351 then 2850 else 2841) else (if a ≤ 353 then 2833 else 2987)))) else
          (if a ≤ 363 then
            (if a ≤ 359 then
              (if a ≤ 357 then (if a ≤ 356 then (if a ≤ 355 then 2817 else 2809) else 2802) else (if a ≤ 358 then 2794 else 2786)) else
              (if a ≤ 361 then (if a ≤ 360 then 4167 else 2771) else (if a ≤ 362 then 2763 else 4133))) else
            (if a ≤ 368 then
              (if a ≤ 366 then (if a ≤ 365 then (if a ≤ 364 then 2748 else 2740) else 4099) else (if a ≤ 367 then 2725 else 2718)) else
              (if a ≤ 370 then (if a ≤ 369 then 2711 else 2703) else (if a ≤ 371 then 2696 else 4033)))))) else
      (if a ≤ 409 then
        (if a ≤ 391 then
          (if a ≤ 382 then
            (if a ≤ 377 then
              (if a ≤ 375 then (if a ≤ 374 then (if a ≤ 373 then 2681 else 2674) else 3651) else (if a ≤ 376 then 2660 else 2653)) else
              (if a ≤ 380 then (if a ≤ 379 then (if a ≤ 378 then 3770 else 2639) else 2632) else (if a ≤ 381 then 2625 else 2618))) else
            (if a ≤ 387 then
              (if a ≤ 385 then (if a ≤ 384 then (if a ≤ 383 then 2611 else 3820) else 3556) else (if a ≤ 386 then 2591 else 2584)) else
              (if a ≤ 389 then (if a ≤ 388 then 2578 else 2571) else (if a ≤ 390 then 3847 else 2558)))) else
          (if a ≤ 400 then
            (if a ≤ 396 then
              (if a ≤ 394 then (if a ≤ 393 then (if a ≤ 392 then 5103 else 2545) else 2539) else (if a ≤ 395 then 2532 else 3788)) else
              (if a ≤ 398 then (if a ≤ 397 then 2519 else 2513) else (if a ≤ 399 then 3760 else 5000))) else
            (if a ≤ 405 then
              (if a ≤ 403 then (if a ≤ 402 then (if a ≤ 401 then 2494 else 4976) else 2482) else (if a ≤ 404 then 2476 else 3381)) else
              (if a ≤ 407 then (if a ≤ 406 then 2464 else 2458) else (if a ≤ 408 then 3677 else 2445))))) else
        (if a ≤ 428 then
          (if a ≤ 419 then
            (if a ≤ 414 then
              (if a ≤ 412 then (if a ≤ 411 then (if a ≤ 410 then 5634 else 2434) else 2428) else (if a ≤ 413 then 2422 else 3665)) else
              (if a ≤ 417 then (if a ≤ 416 then (if a ≤ 415 then 2410 else 4808) else 2399) else (if a ≤ 418 then 4785 else 2387))) else
            (if a ≤ 424 then
              (if a ≤ 422 then (if a ≤ 421 then (if a ≤ 420 then 4762 else 2376) else 2370) else (if a ≤ 423 then 2365 else 2359)) else
              (if a ≤ 426 then (if a ≤ 425 then 2951 else 3522) else (if a ≤ 427 then 2342 else 2337)))) else
          (if a ≤ 437 then
            (if a ≤ 433 then
              (if a ≤ 431 then (if a ≤ 430 then (if a ≤ 429 then 3126 else 5372) else 2321) else (if a ≤ 432 then 4630 else 2310)) else
              (if a ≤ 435 then (if a ≤ 434 then 6847 else 3004) else (if a ≤ 436 then 2294 else 2289))) else
            (if a ≤ 442 then
              (if a ≤ 440 then (if a ≤ 439 then (if a ≤ 438 then 5578 else 2278) else 4735) else (if a ≤ 441 then 3402 else 4525)) else
              (if a ≤ 444 then (if a ≤ 443 then 2258 else 4505) else (if a ≤ 445 then 2248 else 2243))))))) else
    (if a ≤ 520 then
      (if a ≤ 483 then
        (if a ≤ 465 then
          (if a ≤ 456 then
            (if a ≤ 451 then
              (if a ≤ 449 then (if a ≤ 448 then (if a ≤ 447 then 2238 else 2233) else 2228) else (if a ≤ 450 then 4445 else 2218)) else
              (if a ≤ 454 then (if a ≤ 453 then (if a ≤ 452 then 2213 else 2208) else 2203) else (if a ≤ 455 then 4579 else 3290))) else
            (if a ≤ 461 then
              (if a ≤ 459 then (if a ≤ 458 then (if a ≤ 457 then 2189 else 2184) else 3268) else (if a ≤ 460 then 4348 else 2170)) else
              (if a ≤ 463 then (if a ≤ 462 then 3247 else 2160) else (if a ≤ 464 then 2156 else 3137)))) else
          (if a ≤ 474 then
            (if a ≤ 470 then
              (if a ≤ 468 then (if a ≤ 467 then (if a ≤ 466 then 2146 else 2142) else 4274) else (if a ≤ 469 then 2133 else 6552)) else
              (if a ≤ 472 then (if a ≤ 471 then 2124 else 2119) else (if a ≤ 473 then 2115 else 5154))) else
            (if a ≤ 479 then
              (if a ≤ 477 then (if a ≤ 476 then (if a ≤ 475 then 2106 else 5603) else 2097) else (if a ≤ 478 then 2093 else 2088)) else
              (if a ≤ 481 then (if a ≤ 480 then 3125 else 2080) else (if a ≤ 482 then 2075 else 2959))))) else
        (if a ≤ 502 then
          (if a ≤ 493 then
            (if a ≤ 488 then
              (if a ≤ 486 then (if a ≤ 485 then (if a ≤ 484 then 4133 else 2062) else 3087) else (if a ≤ 487 then 2054 else 2050)) else
              (if a ≤ 491 then (if a ≤ 490 then (if a ≤ 489 then 2045 else 4082) else 2037) else (if a ≤ 492 then 3049 else 2029))) else
            (if a ≤ 498 then
              (if a ≤ 496 then (if a ≤ 495 then (if a ≤ 494 then 4049 else 3030) else 2017) else (if a ≤ 497 then 2013 else 2009)) else
              (if a ≤ 500 then (if a ≤ 499 then 2005 else 4350) else (if a ≤ 501 then 1997 else 1993)))) else
          (if a ≤ 511 then
            (if a ≤ 507 then
              (if a ≤ 505 then (if a ≤ 504 then (if a ≤ 503 then 1989 else 2977) else 1981) else (if a ≤ 506 then 3953 else 1973)) else
              (if a ≤ 509 then (if a ≤ 508 then 1969 else 1965) else (if a ≤ 510 then 5874 else 1957))) else
            (if a ≤ 516 then
              (if a ≤ 514 then (if a ≤ 513 then (if a ≤ 512 then 1954 else 2781) else 1946) else (if a ≤ 515 then 1942 else 3876)) else
              (if a ≤ 518 then (if a ≤ 517 then 1935 else 1931) else (if a ≤ 519 then 1927 else 1924)))))) else
      (if a ≤ 557 then
        (if a ≤ 539 then
          (if a ≤ 530 then
            (if a ≤ 525 then
              (if a ≤ 523 then (if a ≤ 522 then (if a ≤ 521 then 1920 else 1916) else 1913) else (if a ≤ 524 then 1909 else 1905)) else
              (if a ≤ 528 then (if a ≤ 527 then (if a ≤ 526 then 1902 else 1898) else 3788) else (if a ≤ 529 then 1891 else 1887))) else
            (if a ≤ 535 then
              (if a ≤ 533 then (if a ≤ 532 then (if a ≤ 531 then 1884 else 2851) else 1877) else (if a ≤ 534 then 3746 else 1870)) else
              (if a ≤ 537 then (if a ≤ 536 then 1866 else 1863) else (if a ≤ 538 then 1859 else 1856)))) else
          (if a ≤ 548 then
            (if a ≤ 544 then
              (if a ≤ 542 then (if a ≤ 541 then (if a ≤ 540 then 4028 else 1849) else 1846) else (if a ≤ 543 then 1842 else 3677)) else
              (if a ≤ 546 then (if a ≤ 545 then 1835 else 2748) else (if a ≤ 547 then 1829 else 1825))) else
            (if a ≤ 553 then
              (if a ≤ 551 then (if a ≤ 550 then (if a ≤ 549 then 1822 else 1819) else 1815) else (if a ≤ 552 then 3805 else 1809)) else
              (if a ≤ 555 then (if a ≤ 554 then 1806 else 1802) else (if a ≤ 556 then 1799 else 1796))))) else
        (if a ≤ 576 then
          (if a ≤ 567 then
            (if a ≤ 562 then
              (if a ≤ 560 then (if a ≤ 559 then (if a ≤ 558 then 3585 else 1789) else 3572) else (if a ≤ 561 then 2674 else 1780)) else
              (if a ≤ 565 then (if a ≤ 564 then (if a ≤ 563 then 1777 else 2660) else 1770) else (if a ≤ 566 then 1767 else 1764))) else
            (if a ≤ 572 then
              (if a ≤ 570 then (if a ≤ 569 then (if a ≤ 568 then 1761 else 1758) else 3551) else (if a ≤ 571 then 1752 else 1749)) else
              (if a ≤ 574 then (if a ≤ 573 then 1746 else 1743) else (if a ≤ 575 then 1740 else 3473)))) else
          (if a ≤ 585 then
            (if a ≤ 581 then
              (if a ≤ 579 then (if a ≤ 578 then (if a ≤ 577 then 1734 else 1731) else 1728) else (if a ≤ 580 then 1725 else 1722)) else
              (if a ≤ 583 then (if a ≤ 582 then 1719 else 1716) else (if a ≤ 584 then 1713 else 1710))) else
            (if a ≤ 590 then
              (if a ≤ 588 then (if a ≤ 587 then (if a ≤ 586 then 1707 else 1704) else 1701) else (if a ≤ 589 then 1698 else 1695)) else
              (if a ≤ 592 then (if a ≤ 591 then 1693 else 1690) else (if a ≤ 593 then 1687 else 1684)))))))))
private theorem cert580 : BlockCertificate 580 594 1000000 weight580 := by decide +kernel
private theorem range580 : CheckedRange 580 594 := checked_range_of_weights weight580 cert580

private def weight595 (a : ℕ) : ℕ :=
  (if a ≤ 305 then
  (if a ≤ 152 then
    (if a ≤ 76 then
      (if a ≤ 38 then
        0 else
        (if a ≤ 57 then
          0 else
          (if a ≤ 67 then
            (if a ≤ 62 then
              (if a ≤ 60 then (if a ≤ 59 then (if a ≤ 58 then 0 else 1252) else 0) else 0) else
              0) else
            0))) else
      (if a ≤ 114 then
        (if a ≤ 95 then
          (if a ≤ 86 then
            (if a ≤ 81 then
              (if a ≤ 79 then (if a ≤ 78 then 0 else 935) else 0) else
              0) else
            (if a ≤ 91 then
              0 else
              (if a ≤ 93 then (if a ≤ 92 then 0 else 541) else 0))) else
          (if a ≤ 105 then
            (if a ≤ 100 then
              (if a ≤ 98 then (if a ≤ 97 then (if a ≤ 96 then 0 else 2234) else 0) else 0) else
              0) else
            0)) else
        (if a ≤ 133 then
          (if a ≤ 124 then
            (if a ≤ 119 then
              0 else
              (if a ≤ 122 then (if a ≤ 121 then (if a ≤ 120 then 1389 else 0) else 1210) else 0)) else
            (if a ≤ 129 then
              (if a ≤ 127 then (if a ≤ 126 then 0 else 1313) else (if a ≤ 128 then 1129 else 0)) else
              (if a ≤ 131 then (if a ≤ 130 then 0 else 1273) else 0))) else
          (if a ≤ 143 then
            (if a ≤ 138 then
              (if a ≤ 136 then 0 else (if a ≤ 137 then 1217 else 0)) else
              (if a ≤ 141 then (if a ≤ 140 then (if a ≤ 139 then 1200 else 0) else 0) else (if a ≤ 142 then 1040 else 825))) else
            (if a ≤ 148 then
              (if a ≤ 146 then (if a ≤ 145 then 0 else 1012) else (if a ≤ 147 then 0 else 1127)) else
              (if a ≤ 150 then (if a ≤ 149 then 1119 else 0) else (if a ≤ 151 then 1104 else 0))))))) else
    (if a ≤ 229 then
      (if a ≤ 191 then
        (if a ≤ 172 then
          (if a ≤ 162 then
            (if a ≤ 157 then
              (if a ≤ 155 then (if a ≤ 154 then (if a ≤ 153 then 16 else 0) else 0) else (if a ≤ 156 then 0 else 1062)) else
              (if a ≤ 160 then (if a ≤ 159 then (if a ≤ 158 then 0 else 1049) else 0) else (if a ≤ 161 then 147 else 0))) else
            (if a ≤ 167 then
              (if a ≤ 165 then (if a ≤ 164 then (if a ≤ 163 then 1023 else 0) else 0) else (if a ≤ 166 then 0 else 999)) else
              (if a ≤ 170 then (if a ≤ 169 then (if a ≤ 168 then 0 else 987) else 0) else (if a ≤ 171 then 0 else 721)))) else
          (if a ≤ 182 then
            (if a ≤ 177 then
              (if a ≤ 175 then (if a ≤ 174 then (if a ≤ 173 then 964 else 0) else 0) else (if a ≤ 176 then 0 else 942)) else
              (if a ≤ 180 then (if a ≤ 179 then (if a ≤ 178 then 0 else 932) else 0) else (if a ≤ 181 then 921 else 0))) else
            (if a ≤ 187 then
              0 else
              (if a ≤ 189 then (if a ≤ 188 then 887 else 0) else (if a ≤ 190 then 0 else 873))))) else
        (if a ≤ 210 then
          (if a ≤ 201 then
            (if a ≤ 196 then
              (if a ≤ 194 then (if a ≤ 193 then (if a ≤ 192 then 0 else 864) else 0) else (if a ≤ 195 then 0 else 1382)) else
              (if a ≤ 199 then (if a ≤ 198 then (if a ≤ 197 then 847 else 0) else 2513) else (if a ≤ 200 then 2500 else 2346))) else
            (if a ≤ 206 then
              (if a ≤ 204 then (if a ≤ 203 then (if a ≤ 202 then 2476 else 2464) else 1226) else (if a ≤ 205 then 0 else 2428)) else
              (if a ≤ 208 then 0 else (if a ≤ 209 then 2393 else 0)))) else
          (if a ≤ 220 then
            (if a ≤ 215 then
              (if a ≤ 213 then (if a ≤ 212 then (if a ≤ 211 then 2370 else 2359) else 2214) else (if a ≤ 214 then 2337 else 0)) else
              (if a ≤ 218 then (if a ≤ 217 then 0 else 2294) else (if a ≤ 219 then 0 else 502))) else
            (if a ≤ 225 then
              (if a ≤ 223 then (if a ≤ 222 then (if a ≤ 221 then 2263 else 2253) else 2243) else (if a ≤ 224 then 2233 else 0)) else
              (if a ≤ 227 then (if a ≤ 226 then 2213 else 2203) else (if a ≤ 228 then 1097 else 2184)))))) else
      (if a ≤ 267 then
        (if a ≤ 248 then
          (if a ≤ 239 then
            (if a ≤ 234 then
              (if a ≤ 232 then (if a ≤ 231 then 0 else 2156) else (if a ≤ 233 then 2146 else 0)) else
              (if a ≤ 237 then (if a ≤ 236 then (if a ≤ 235 then 2128 else 2119) else 0) else (if a ≤ 238 then 0 else 2093))) else
            (if a ≤ 244 then
              (if a ≤ 242 then (if a ≤ 241 then (if a ≤ 240 then 0 else 2075) else 0) else (if a ≤ 243 then 0 else 2050)) else
              (if a ≤ 246 then (if a ≤ 245 then 1212 else 2372) else (if a ≤ 247 then 0 else 2017)))) else
          (if a ≤ 258 then
            (if a ≤ 253 then
              (if a ≤ 251 then (if a ≤ 250 then (if a ≤ 249 then 1894 else 0) else 1993) else (if a ≤ 252 then 0 else 1020)) else
              (if a ≤ 256 then (if a ≤ 255 then (if a ≤ 254 then 1969 else 0) else 1954) else (if a ≤ 257 then 1946 else 2982))) else
            (if a ≤ 263 then
              (if a ≤ 261 then 0 else (if a ≤ 262 then 1909 else 1902)) else
              (if a ≤ 265 then (if a ≤ 264 then 1638 else 1887) else 0)))) else
        (if a ≤ 286 then
          (if a ≤ 277 then
            (if a ≤ 272 then
              (if a ≤ 270 then (if a ≤ 269 then (if a ≤ 268 then 1866 else 1859) else 1250) else (if a ≤ 271 then 1846 else 1839)) else
              (if a ≤ 275 then (if a ≤ 274 then (if a ≤ 273 then 2589 else 1825) else 0) else (if a ≤ 276 then 1087 else 1806))) else
            (if a ≤ 282 then
              (if a ≤ 280 then (if a ≤ 279 then (if a ≤ 278 then 1799 else 0) else 864) else (if a ≤ 281 then 1780 else 4365)) else
              (if a ≤ 284 then (if a ≤ 283 then 1767 else 1761) else (if a ≤ 285 then 1797 else 0)))) else
          (if a ≤ 296 then
            (if a ≤ 291 then
              (if a ≤ 289 then 0 else (if a ≤ 290 then 1725 else 860)) else
              (if a ≤ 294 then (if a ≤ 293 then (if a ≤ 292 then 1713 else 1707) else 0) else (if a ≤ 295 then 1695 else 1690))) else
            (if a ≤ 301 then
              (if a ≤ 299 then (if a ≤ 298 then (if a ≤ 297 then 0 else 3356) else 3345) else (if a ≤ 300 then 3334 else 3323)) else
              (if a ≤ 303 then (if a ≤ 302 then 3312 else 3301) else (if a ≤ 304 then 3290 else 3279)))))))) else
  (if a ≤ 458 then
    (if a ≤ 382 then
      (if a ≤ 344 then
        (if a ≤ 325 then
          (if a ≤ 315 then
            (if a ≤ 310 then
              (if a ≤ 308 then (if a ≤ 307 then (if a ≤ 306 then 3268 else 3258) else 3247) else (if a ≤ 309 then 3237 else 3856)) else
              (if a ≤ 313 then (if a ≤ 312 then (if a ≤ 311 then 3216 else 3206) else 3195) else (if a ≤ 314 then 3185 else 3175))) else
            (if a ≤ 320 then
              (if a ≤ 318 then (if a ≤ 317 then (if a ≤ 316 then 3165 else 3155) else 3145) else (if a ≤ 319 then 3135 else 3125)) else
              (if a ≤ 323 then (if a ≤ 322 then (if a ≤ 321 then 3116 else 3106) else 3096) else (if a ≤ 324 then 3087 else 3077)))) else
          (if a ≤ 335 then
            (if a ≤ 330 then
              (if a ≤ 328 then (if a ≤ 327 then (if a ≤ 326 then 3068 else 3059) else 3049) else (if a ≤ 329 then 3040 else 3031)) else
              (if a ≤ 333 then (if a ≤ 332 then (if a ≤ 331 then 3022 else 3013) else 3004) else (if a ≤ 334 then 2995 else 2986))) else
            (if a ≤ 340 then
              (if a ≤ 338 then (if a ≤ 337 then (if a ≤ 336 then 2977 else 2968) else 2959) else (if a ≤ 339 then 2950 else 2942)) else
              (if a ≤ 342 then (if a ≤ 341 then 2933 else 2924) else (if a ≤ 343 then 2916 else 2907))))) else
        (if a ≤ 363 then
          (if a ≤ 354 then
            (if a ≤ 349 then
              (if a ≤ 347 then (if a ≤ 346 then (if a ≤ 345 then 2899 else 2891) else 2882) else (if a ≤ 348 then 2874 else 2866)) else
              (if a ≤ 352 then (if a ≤ 351 then (if a ≤ 350 then 3083 else 2850) else 2841) else (if a ≤ 353 then 2833 else 2825))) else
            (if a ≤ 359 then
              (if a ≤ 357 then (if a ≤ 356 then (if a ≤ 355 then 2817 else 2809) else 2802) else (if a ≤ 358 then 2794 else 2786)) else
              (if a ≤ 361 then (if a ≤ 360 then 2778 else 2771) else (if a ≤ 362 then 2763 else 4133)))) else
          (if a ≤ 373 then
            (if a ≤ 368 then
              (if a ≤ 366 then (if a ≤ 365 then (if a ≤ 364 then 2748 else 2740) else 3643) else (if a ≤ 367 then 2725 else 2718)) else
              (if a ≤ 371 then (if a ≤ 370 then (if a ≤ 369 then 2711 else 4817) else 2696) else (if a ≤ 372 then 4033 else 2681))) else
            (if a ≤ 378 then
              (if a ≤ 376 then (if a ≤ 375 then (if a ≤ 374 then 3566 else 4000) else 2660) else (if a ≤ 377 then 2653 else 3643)) else
              (if a ≤ 380 then (if a ≤ 379 then 2639 else 4871) else (if a ≤ 381 then 2625 else 2618)))))) else
      (if a ≤ 420 then
        (if a ≤ 401 then
          (if a ≤ 392 then
            (if a ≤ 387 then
              (if a ≤ 385 then (if a ≤ 384 then (if a ≤ 383 then 2611 else 2778) else 2736) else (if a ≤ 386 then 2591 else 2584)) else
              (if a ≤ 390 then (if a ≤ 389 then (if a ≤ 388 then 2578 else 2571) else 3847) else (if a ≤ 391 then 2558 else 2552))) else
            (if a ≤ 397 then
              (if a ≤ 395 then (if a ≤ 394 then (if a ≤ 393 then 2545 else 2539) else 2532) else (if a ≤ 396 then 3098 else 2519)) else
              (if a ≤ 399 then (if a ≤ 398 then 2513 else 3760) else (if a ≤ 400 then 2500 else 2494)))) else
          (if a ≤ 411 then
            (if a ≤ 406 then
              (if a ≤ 404 then (if a ≤ 403 then (if a ≤ 402 then 3732 else 2482) else 2476) else (if a ≤ 405 then 3381 else 2464)) else
              (if a ≤ 409 then (if a ≤ 408 then (if a ≤ 407 then 2458 else 3677) else 2445) else (if a ≤ 410 then 4879 else 2434))) else
            (if a ≤ 416 then
              (if a ≤ 414 then (if a ≤ 413 then (if a ≤ 412 then 2428 else 2422) else 4831) else (if a ≤ 415 then 2410 else 4808)) else
              (if a ≤ 418 then (if a ≤ 417 then 2399 else 2393) else (if a ≤ 419 then 2387 else 4762))))) else
        (if a ≤ 439 then
          (if a ≤ 430 then
            (if a ≤ 425 then
              (if a ≤ 423 then (if a ≤ 422 then (if a ≤ 421 then 2376 else 2370) else 2365) else (if a ≤ 424 then 2359 else 2353)) else
              (if a ≤ 428 then (if a ≤ 427 then (if a ≤ 426 then 2482 else 2342) else 2337) else (if a ≤ 429 then 2450 else 4652))) else
            (if a ≤ 435 then
              (if a ≤ 433 then (if a ≤ 432 then (if a ≤ 431 then 2321 else 4630) else 2310) else (if a ≤ 434 then 4609 else 5148)) else
              (if a ≤ 437 then (if a ≤ 436 then 2294 else 2289) else (if a ≤ 438 then 4567 else 2278)))) else
          (if a ≤ 449 then
            (if a ≤ 444 then
              (if a ≤ 442 then (if a ≤ 441 then (if a ≤ 440 then 4045 else 3402) else 2263) else (if a ≤ 443 then 2258 else 2253)) else
              (if a ≤ 447 then (if a ≤ 446 then (if a ≤ 445 then 2248 else 2243) else 2238) else (if a ≤ 448 then 2233 else 2228))) else
            (if a ≤ 454 then
              (if a ≤ 452 then (if a ≤ 451 then (if a ≤ 450 then 4445 else 2218) else 2213) else (if a ≤ 453 then 2208 else 2203)) else
              (if a ≤ 456 then (if a ≤ 455 then 2906 else 3290) else (if a ≤ 457 then 2189 else 2184))))))) else
    (if a ≤ 534 then
      (if a ≤ 496 then
        (if a ≤ 477 then
          (if a ≤ 468 then
            (if a ≤ 463 then
              (if a ≤ 461 then (if a ≤ 460 then (if a ≤ 459 then 3253 else 4348) else 2170) else (if a ≤ 462 then 4330 else 2160)) else
              (if a ≤ 466 then (if a ≤ 465 then (if a ≤ 464 then 2156 else 2597) else 2146) else (if a ≤ 467 then 2142 else 4274))) else
            (if a ≤ 473 then
              (if a ≤ 471 then (if a ≤ 470 then (if a ≤ 469 then 2133 else 2128) else 2124) else (if a ≤ 472 then 2119 else 2115)) else
              (if a ≤ 475 then (if a ≤ 474 then 4220 else 2106) else (if a ≤ 476 then 4202 else 2097)))) else
          (if a ≤ 487 then
            (if a ≤ 482 then
              (if a ≤ 480 then (if a ≤ 479 then (if a ≤ 478 then 2093 else 2088) else 4167) else (if a ≤ 481 then 2080 else 2075)) else
              (if a ≤ 485 then (if a ≤ 484 then (if a ≤ 483 then 2959 else 4133) else 2062) else (if a ≤ 486 then 4116 else 2054))) else
            (if a ≤ 492 then
              (if a ≤ 490 then (if a ≤ 489 then (if a ≤ 488 then 2050 else 2045) else 2870) else (if a ≤ 491 then 2037 else 3049)) else
              (if a ≤ 494 then (if a ≤ 493 then 2029 else 4049) else (if a ≤ 495 then 3637 else 2017))))) else
        (if a ≤ 515 then
          (if a ≤ 506 then
            (if a ≤ 501 then
              (if a ≤ 499 then (if a ≤ 498 then (if a ≤ 497 then 2013 else 3013) else 2005) else (if a ≤ 500 then 4000 else 1997)) else
              (if a ≤ 504 then (if a ≤ 503 then (if a ≤ 502 then 1993 else 1989) else 4295) else (if a ≤ 505 then 1981 else 2934))) else
            (if a ≤ 511 then
              (if a ≤ 509 then (if a ≤ 508 then (if a ≤ 507 then 1973 else 1969) else 1965) else (if a ≤ 510 then 4790 else 1957)) else
              (if a ≤ 513 then (if a ≤ 512 then 1954 else 2924) else (if a ≤ 514 then 1946 else 1942)))) else
          (if a ≤ 525 then
            (if a ≤ 520 then
              (if a ≤ 518 then (if a ≤ 517 then (if a ≤ 516 then 2187 else 1935) else 3862) else (if a ≤ 519 then 1927 else 3847)) else
              (if a ≤ 523 then (if a ≤ 522 then (if a ≤ 521 then 1920 else 4147) else 1913) else (if a ≤ 524 then 1909 else 2632))) else
            (if a ≤ 530 then
              (if a ≤ 528 then (if a ≤ 527 then (if a ≤ 526 then 1902 else 1898) else 2841) else (if a ≤ 529 then 1891 else 1887)) else
              (if a ≤ 532 then (if a ≤ 531 then 1884 else 3760) else (if a ≤ 533 then 1877 else 6180)))))) else
      (if a ≤ 572 then
        (if a ≤ 553 then
          (if a ≤ 544 then
            (if a ≤ 539 then
              (if a ≤ 537 then (if a ≤ 536 then (if a ≤ 535 then 1870 else 1866) else 1863) else (if a ≤ 538 then 1859 else 2676)) else
              (if a ≤ 542 then (if a ≤ 541 then (if a ≤ 540 then 2778 else 1849) else 1846) else (if a ≤ 543 then 1842 else 1839))) else
            (if a ≤ 549 then
              (if a ≤ 547 then (if a ≤ 546 then (if a ≤ 545 then 1835 else 2748) else 1829) else (if a ≤ 548 then 1825 else 1822)) else
              (if a ≤ 551 then (if a ≤ 550 then 4234 else 1815) else (if a ≤ 552 then 2718 else 1809)))) else
          (if a ≤ 563 then
            (if a ≤ 558 then
              (if a ≤ 556 then (if a ≤ 555 then (if a ≤ 554 then 1806 else 1802) else 1799) else (if a ≤ 557 then 1796 else 3585)) else
              (if a ≤ 561 then (if a ≤ 560 then (if a ≤ 559 then 1789 else 2709) else 1783) else (if a ≤ 562 then 1780 else 1777))) else
            (if a ≤ 568 then
              (if a ≤ 566 then (if a ≤ 565 then (if a ≤ 564 then 1774 else 1770) else 1767) else (if a ≤ 567 then 1764 else 1761)) else
              (if a ≤ 570 then (if a ≤ 569 then 1758 else 1755) else (if a ≤ 571 then 1752 else 3719))))) else
        (if a ≤ 591 then
          (if a ≤ 582 then
            (if a ≤ 577 then
              (if a ≤ 575 then (if a ≤ 574 then (if a ≤ 573 then 1746 else 4240) else 1740) else (if a ≤ 576 then 3473 else 1734)) else
              (if a ≤ 580 then (if a ≤ 579 then (if a ≤ 578 then 3461 else 1728) else 1725) else (if a ≤ 581 then 1722 else 2578))) else
            (if a ≤ 587 then
              (if a ≤ 585 then (if a ≤ 584 then (if a ≤ 583 then 1716 else 1713) else 1710) else (if a ≤ 586 then 1707 else 1704)) else
              (if a ≤ 589 then (if a ≤ 588 then 3402 else 1698) else (if a ≤ 590 then 1695 else 1693)))) else
          (if a ≤ 601 then
            (if a ≤ 596 then
              (if a ≤ 594 then (if a ≤ 593 then (if a ≤ 592 then 1690 else 1687) else 3368) else (if a ≤ 595 then 1681 else 1678)) else
              (if a ≤ 599 then (if a ≤ 598 then (if a ≤ 597 then 1676 else 1673) else 1670) else (if a ≤ 600 then 1667 else 1664))) else
            (if a ≤ 606 then
              (if a ≤ 604 then (if a ≤ 603 then (if a ≤ 602 then 1662 else 1659) else 1656) else (if a ≤ 605 then 1653 else 1651)) else
              (if a ≤ 608 then (if a ≤ 607 then 1648 else 1645) else (if a ≤ 609 then 1643 else 1640)))))))))
private theorem cert595 : BlockCertificate 595 610 1000000 weight595 := by decide +kernel
private theorem range595 : CheckedRange 595 610 := checked_range_of_weights weight595 cert595

theorem window_580_610 : CheckedRange 580 610 :=
  (adjacent_ranges range580 range595)

end Erdos542Packing
