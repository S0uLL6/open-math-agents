module
public import Blocks

public section
namespace Erdos542Packing
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def weight643 (a : ℕ) : ℕ :=
  (if a ≤ 329 then
  (if a ≤ 164 then
    (if a ≤ 82 then
      (if a ≤ 41 then
        0 else
        (if a ≤ 62 then
          (if a ≤ 52 then
            0 else
            (if a ≤ 57 then
              (if a ≤ 55 then (if a ≤ 54 then (if a ≤ 53 then 2036 else 0) else 0) else 0) else
              (if a ≤ 60 then (if a ≤ 59 then (if a ≤ 58 then 0 else 1252) else 0) else (if a ≤ 61 then 1210 else 0)))) else
          (if a ≤ 72 then
            (if a ≤ 67 then
              (if a ≤ 65 then 0 else (if a ≤ 66 then 0 else 688)) else
              (if a ≤ 70 then 0 else (if a ≤ 71 then 649 else 0))) else
            (if a ≤ 77 then
              (if a ≤ 75 then (if a ≤ 74 then (if a ≤ 73 then 1012 else 0) else 0) else 0) else
              0)))) else
      (if a ≤ 123 then
        (if a ≤ 103 then
          (if a ≤ 93 then
            0 else
            (if a ≤ 98 then
              (if a ≤ 96 then 0 else (if a ≤ 97 then 2234 else 0)) else
              0)) else
          (if a ≤ 113 then
            (if a ≤ 108 then
              (if a ≤ 106 then 0 else (if a ≤ 107 then 2025 else 0)) else
              0) else
            0)) else
        (if a ≤ 144 then
          (if a ≤ 134 then
            (if a ≤ 129 then
              0 else
              (if a ≤ 132 then (if a ≤ 131 then (if a ≤ 130 then 0 else 1273) else 0) else (if a ≤ 133 then 1254 else 0))) else
            (if a ≤ 139 then
              (if a ≤ 137 then (if a ≤ 136 then (if a ≤ 135 then 1206 else 0) else 1217) else (if a ≤ 138 then 0 else 1200)) else
              (if a ≤ 142 then (if a ≤ 141 then (if a ≤ 140 then 0 else 1183) else 0) else 0))) else
          (if a ≤ 154 then
            (if a ≤ 149 then
              (if a ≤ 147 then 0 else (if a ≤ 148 then 749 else 1119)) else
              (if a ≤ 152 then (if a ≤ 151 then (if a ≤ 150 then 0 else 1104) else 0) else 0)) else
            (if a ≤ 159 then
              (if a ≤ 157 then (if a ≤ 156 then 0 else 1062) else (if a ≤ 158 then 935 else 891)) else
              (if a ≤ 162 then 0 else (if a ≤ 163 then 1023 else 0))))))) else
    (if a ≤ 247 then
      (if a ≤ 206 then
        (if a ≤ 185 then
          (if a ≤ 175 then
            (if a ≤ 170 then
              (if a ≤ 167 then (if a ≤ 166 then (if a ≤ 165 then 85 else 0) else 999) else 0) else
              (if a ≤ 173 then (if a ≤ 172 then 0 else 964) else (if a ≤ 174 then 958 else 0))) else
            (if a ≤ 180 then
              (if a ≤ 178 then (if a ≤ 177 then (if a ≤ 176 then 0 else 942) else 830) else (if a ≤ 179 then 932 else 0)) else
              (if a ≤ 183 then (if a ≤ 182 then (if a ≤ 181 then 921 else 0) else 911) else 0))) else
          (if a ≤ 196 then
            (if a ≤ 191 then
              (if a ≤ 188 then (if a ≤ 187 then 0 else 660) else (if a ≤ 190 then 0 else 873)) else
              (if a ≤ 194 then (if a ≤ 193 then (if a ≤ 192 then 0 else 864) else 0) else 0)) else
            (if a ≤ 201 then
              (if a ≤ 199 then (if a ≤ 198 then (if a ≤ 197 then 847 else 0) else 838) else 0) else
              (if a ≤ 204 then (if a ≤ 203 then (if a ≤ 202 then 0 else 1878) else 0) else 0)))) else
        (if a ≤ 227 then
          (if a ≤ 217 then
            (if a ≤ 212 then
              (if a ≤ 209 then 0 else (if a ≤ 211 then (if a ≤ 210 then 0 else 790) else 0)) else
              0) else
            (if a ≤ 222 then
              (if a ≤ 220 then (if a ≤ 219 then (if a ≤ 218 then 2294 else 0) else 2273) else (if a ≤ 221 then 0 else 1876)) else
              (if a ≤ 225 then (if a ≤ 224 then (if a ≤ 223 then 2243 else 0) else 938) else (if a ≤ 226 then 2213 else 2203)))) else
          (if a ≤ 237 then
            (if a ≤ 232 then
              (if a ≤ 230 then (if a ≤ 229 then (if a ≤ 228 then 0 else 2184) else 222) else (if a ≤ 231 then 0 else 2156)) else
              (if a ≤ 235 then (if a ≤ 234 then (if a ≤ 233 then 2146 else 1069) else 482) else (if a ≤ 236 then 2119 else 1990))) else
            (if a ≤ 242 then
              (if a ≤ 240 then (if a ≤ 239 then (if a ≤ 238 then 2101 else 2093) else 0) else (if a ≤ 241 then 2075 else 2067)) else
              (if a ≤ 245 then (if a ≤ 244 then (if a ≤ 243 then 0 else 2050) else 0) else (if a ≤ 246 then 1017 else 2025)))))) else
      (if a ≤ 288 then
        (if a ≤ 268 then
          (if a ≤ 258 then
            (if a ≤ 253 then
              (if a ≤ 250 then (if a ≤ 249 then (if a ≤ 248 then 2017 else 0) else 0) else (if a ≤ 252 then (if a ≤ 251 then 1993 else 993) else 0)) else
              (if a ≤ 256 then (if a ≤ 255 then (if a ≤ 254 then 1969 else 981) else 1954) else (if a ≤ 257 then 1946 else 0))) else
            (if a ≤ 263 then
              (if a ≤ 261 then (if a ≤ 260 then (if a ≤ 259 then 1931 else 0) else 1916) else (if a ≤ 262 then 1909 else 1902)) else
              (if a ≤ 266 then (if a ≤ 265 then 0 else 943) else (if a ≤ 267 then 0 else 1866)))) else
          (if a ≤ 278 then
            (if a ≤ 273 then
              (if a ≤ 271 then (if a ≤ 270 then (if a ≤ 269 then 1859 else 0) else 1846) else (if a ≤ 272 then 1230 else 339)) else
              (if a ≤ 276 then (if a ≤ 275 then (if a ≤ 274 then 1825 else 0) else 1309) else (if a ≤ 277 then 1806 else 1799))) else
            (if a ≤ 283 then
              (if a ≤ 281 then (if a ≤ 280 then (if a ≤ 279 then 897 else 1256) else 1780) else (if a ≤ 282 then 1546 else 1767)) else
              (if a ≤ 286 then (if a ≤ 285 then (if a ≤ 284 then 1761 else 0) else 137) else (if a ≤ 287 then 1743 else 902))))) else
        (if a ≤ 309 then
          (if a ≤ 299 then
            (if a ≤ 294 then
              (if a ≤ 291 then (if a ≤ 290 then (if a ≤ 289 then 0 else 2874) else 0) else (if a ≤ 293 then (if a ≤ 292 then 1713 else 1707) else 0)) else
              (if a ≤ 297 then (if a ≤ 296 then (if a ≤ 295 then 1695 else 1690) else 0) else (if a ≤ 298 then 1678 else 1673))) else
            (if a ≤ 304 then
              (if a ≤ 302 then (if a ≤ 301 then 0 else 1656) else (if a ≤ 303 then 0 else 1645)) else
              (if a ≤ 307 then (if a ≤ 306 then (if a ≤ 305 then 1640 else 2047) else 1629) else (if a ≤ 308 then 1084 else 0)))) else
          (if a ≤ 319 then
            (if a ≤ 314 then
              (if a ≤ 312 then (if a ≤ 311 then (if a ≤ 310 then 1613 else 1608) else 802) else (if a ≤ 313 then 1598 else 1593)) else
              (if a ≤ 317 then (if a ≤ 316 then (if a ≤ 315 then 1626 else 1583) else 1578) else (if a ≤ 318 then 944 else 1568))) else
            (if a ≤ 324 then
              (if a ≤ 322 then (if a ≤ 321 then (if a ≤ 320 then 1563 else 0) else 3474) else (if a ≤ 323 then 3096 else 3087)) else
              (if a ≤ 327 then (if a ≤ 326 then (if a ≤ 325 then 3077 else 3068) else 3059) else (if a ≤ 328 then 3049 else 3040)))))))) else
  (if a ≤ 494 then
    (if a ≤ 412 then
      (if a ≤ 371 then
        (if a ≤ 350 then
          (if a ≤ 340 then
            (if a ≤ 335 then
              (if a ≤ 332 then (if a ≤ 331 then (if a ≤ 330 then 3031 else 3022) else 3013) else (if a ≤ 334 then (if a ≤ 333 then 3004 else 2995) else 2986)) else
              (if a ≤ 338 then (if a ≤ 337 then (if a ≤ 336 then 2977 else 2968) else 2959) else (if a ≤ 339 then 2950 else 2942))) else
            (if a ≤ 345 then
              (if a ≤ 343 then (if a ≤ 342 then (if a ≤ 341 then 2933 else 3346) else 2916) else (if a ≤ 344 then 2907 else 2899)) else
              (if a ≤ 348 then (if a ≤ 347 then (if a ≤ 346 then 2891 else 2882) else 2874) else (if a ≤ 349 then 2866 else 2858)))) else
          (if a ≤ 361 then
            (if a ≤ 356 then
              (if a ≤ 353 then (if a ≤ 352 then (if a ≤ 351 then 2850 else 2841) else 2833) else (if a ≤ 355 then (if a ≤ 354 then 2825 else 2817) else 2809)) else
              (if a ≤ 359 then (if a ≤ 358 then (if a ≤ 357 then 2802 else 2794) else 2786) else (if a ≤ 360 then 2778 else 2771))) else
            (if a ≤ 366 then
              (if a ≤ 364 then (if a ≤ 363 then (if a ≤ 362 then 2763 else 2755) else 2748) else (if a ≤ 365 then 2740 else 2733)) else
              (if a ≤ 369 then (if a ≤ 368 then (if a ≤ 367 then 2725 else 2718) else 2711) else (if a ≤ 370 then 3604 else 2696))))) else
        (if a ≤ 392 then
          (if a ≤ 382 then
            (if a ≤ 377 then
              (if a ≤ 374 then (if a ≤ 373 then (if a ≤ 372 then 2689 else 2681) else 2674) else (if a ≤ 376 then (if a ≤ 375 then 2667 else 2660) else 2653)) else
              (if a ≤ 380 then (if a ≤ 379 then (if a ≤ 378 then 2646 else 2639) else 2666) else (if a ≤ 381 then 2625 else 2618))) else
            (if a ≤ 387 then
              (if a ≤ 385 then (if a ≤ 384 then (if a ≤ 383 then 2611 else 2605) else 2796) else (if a ≤ 386 then 2591 else 2584)) else
              (if a ≤ 390 then (if a ≤ 389 then (if a ≤ 388 then 2578 else 2571) else 3419) else (if a ≤ 391 then 2558 else 2552)))) else
          (if a ≤ 402 then
            (if a ≤ 397 then
              (if a ≤ 395 then (if a ≤ 394 then (if a ≤ 393 then 2545 else 2539) else 2532) else (if a ≤ 396 then 3788 else 2519)) else
              (if a ≤ 400 then (if a ≤ 399 then (if a ≤ 398 then 2513 else 2507) else 2635) else (if a ≤ 401 then 2494 else 3732))) else
            (if a ≤ 407 then
              (if a ≤ 405 then (if a ≤ 404 then (if a ≤ 403 then 2482 else 2476) else 2499) else (if a ≤ 406 then 2464 else 2458)) else
              (if a ≤ 410 then (if a ≤ 409 then (if a ≤ 408 then 3676 else 2445) else 5363) else (if a ≤ 411 then 2434 else 2428)))))) else
      (if a ≤ 453 then
        (if a ≤ 433 then
          (if a ≤ 423 then
            (if a ≤ 418 then
              (if a ≤ 415 then (if a ≤ 414 then (if a ≤ 413 then 2422 else 3221) else 2410) else (if a ≤ 417 then (if a ≤ 416 then 2404 else 2399) else 2393)) else
              (if a ≤ 421 then (if a ≤ 420 then (if a ≤ 419 then 2387 else 3455) else 2376) else (if a ≤ 422 then 2370 else 2365))) else
            (if a ≤ 428 then
              (if a ≤ 426 then (if a ≤ 425 then (if a ≤ 424 then 2359 else 2353) else 3522) else (if a ≤ 427 then 2342 else 2337)) else
              (if a ≤ 431 then (if a ≤ 430 then (if a ≤ 429 then 3461 else 5372) else 2321) else (if a ≤ 432 then 4630 else 2310)))) else
          (if a ≤ 443 then
            (if a ≤ 438 then
              (if a ≤ 436 then (if a ≤ 435 then (if a ≤ 434 then 4609 else 2299) else 2294) else (if a ≤ 437 then 2289 else 4567)) else
              (if a ≤ 441 then (if a ≤ 440 then (if a ≤ 439 then 2278 else 2273) else 3402) else (if a ≤ 442 then 4525 else 2258))) else
            (if a ≤ 448 then
              (if a ≤ 446 then (if a ≤ 445 then (if a ≤ 444 then 2630 else 2248) else 2243) else (if a ≤ 447 then 2238 else 4465)) else
              (if a ≤ 451 then (if a ≤ 450 then (if a ≤ 449 then 2228 else 3507) else 2218) else (if a ≤ 452 then 2213 else 2208))))) else
        (if a ≤ 474 then
          (if a ≤ 464 then
            (if a ≤ 459 then
              (if a ≤ 456 then (if a ≤ 455 then (if a ≤ 454 then 2203 else 2906) else 4386) else (if a ≤ 458 then (if a ≤ 457 then 2189 else 2184) else 2179)) else
              (if a ≤ 462 then (if a ≤ 461 then (if a ≤ 460 then 4127 else 2170) else 4330) else (if a ≤ 463 then 2160 else 2156))) else
            (if a ≤ 469 then
              (if a ≤ 467 then (if a ≤ 466 then (if a ≤ 465 then 5111 else 2146) else 2142) else (if a ≤ 468 then 3206 else 2133)) else
              (if a ≤ 472 then (if a ≤ 471 then (if a ≤ 470 then 3774 else 2124) else 2119) else (if a ≤ 473 then 2115 else 2231)))) else
          (if a ≤ 484 then
            (if a ≤ 479 then
              (if a ≤ 477 then (if a ≤ 476 then (if a ≤ 475 then 2106 else 2101) else 2097) else (if a ≤ 478 then 2093 else 2088)) else
              (if a ≤ 482 then (if a ≤ 481 then (if a ≤ 480 then 4308 else 2080) else 2075) else (if a ≤ 483 then 2738 else 2067))) else
            (if a ≤ 489 then
              (if a ≤ 487 then (if a ≤ 486 then (if a ≤ 485 then 2062 else 4116) else 2054) else (if a ≤ 488 then 2050 else 2045)) else
              (if a ≤ 492 then (if a ≤ 491 then (if a ≤ 490 then 4252 else 2037) else 3049) else (if a ≤ 493 then 2029 else 2025))))))) else
    (if a ≤ 576 then
      (if a ≤ 535 then
        (if a ≤ 515 then
          (if a ≤ 505 then
            (if a ≤ 500 then
              (if a ≤ 497 then (if a ≤ 496 then (if a ≤ 495 then 2947 else 2017) else 2013) else (if a ≤ 499 then (if a ≤ 498 then 4906 else 2005) else 4000)) else
              (if a ≤ 503 then (if a ≤ 502 then (if a ≤ 501 then 1997 else 1993) else 1989) else (if a ≤ 504 then 2977 else 1981))) else
            (if a ≤ 510 then
              (if a ≤ 508 then (if a ≤ 507 then (if a ≤ 506 then 3953 else 2959) else 1969) else (if a ≤ 509 then 1965 else 2942)) else
              (if a ≤ 513 then (if a ≤ 512 then (if a ≤ 511 then 1957 else 1954) else 2503) else (if a ≤ 514 then 1946 else 1942)))) else
          (if a ≤ 525 then
            (if a ≤ 520 then
              (if a ≤ 518 then (if a ≤ 517 then (if a ≤ 516 then 5168 else 1935) else 1931) else (if a ≤ 519 then 1927 else 4274)) else
              (if a ≤ 523 then (if a ≤ 522 then (if a ≤ 521 then 1920 else 1916) else 1913) else (if a ≤ 524 then 1909 else 2858))) else
            (if a ≤ 530 then
              (if a ≤ 528 then (if a ≤ 527 then (if a ≤ 526 then 1902 else 1898) else 3788) else (if a ≤ 529 then 1891 else 3774)) else
              (if a ≤ 533 then (if a ≤ 532 then (if a ≤ 531 then 1884 else 2817) else 1877) else (if a ≤ 534 then 3746 else 1870))))) else
        (if a ≤ 556 then
          (if a ≤ 546 then
            (if a ≤ 541 then
              (if a ≤ 538 then (if a ≤ 537 then (if a ≤ 536 then 1866 else 1863) else 1859) else (if a ≤ 540 then (if a ≤ 539 then 2318 else 3704) else 1849)) else
              (if a ≤ 544 then (if a ≤ 543 then (if a ≤ 542 then 1846 else 1842) else 2449) else (if a ≤ 545 then 1835 else 3428))) else
            (if a ≤ 551 then
              (if a ≤ 549 then (if a ≤ 548 then (if a ≤ 547 then 1829 else 1825) else 1822) else (if a ≤ 550 then 3637 else 1815)) else
              (if a ≤ 554 then (if a ≤ 553 then (if a ≤ 552 then 2718 else 1809) else 1806) else (if a ≤ 555 then 1802 else 1799)))) else
          (if a ≤ 566 then
            (if a ≤ 561 then
              (if a ≤ 559 then (if a ≤ 558 then (if a ≤ 557 then 1796 else 2689) else 1789) else (if a ≤ 560 then 2433 else 2674)) else
              (if a ≤ 564 then (if a ≤ 563 then (if a ≤ 562 then 1780 else 1777) else 2001) else (if a ≤ 565 then 1770 else 1767))) else
            (if a ≤ 571 then
              (if a ≤ 569 then (if a ≤ 568 then (if a ≤ 567 then 2646 else 1761) else 1758) else (if a ≤ 570 then 5756 else 1752)) else
              (if a ≤ 574 then (if a ≤ 573 then (if a ≤ 572 then 3396 else 1746) else 1743) else (if a ≤ 575 then 1740 else 2605)))))) else
      (if a ≤ 617 then
        (if a ≤ 597 then
          (if a ≤ 587 then
            (if a ≤ 582 then
              (if a ≤ 579 then (if a ≤ 578 then (if a ≤ 577 then 1734 else 3461) else 1728) else (if a ≤ 581 then (if a ≤ 580 then 1725 else 1722) else 3437)) else
              (if a ≤ 585 then (if a ≤ 584 then (if a ≤ 583 then 1716 else 1713) else 1710) else (if a ≤ 586 then 1707 else 1704))) else
            (if a ≤ 592 then
              (if a ≤ 590 then (if a ≤ 589 then (if a ≤ 588 then 3402 else 1698) else 1695) else (if a ≤ 591 then 1693 else 1690)) else
              (if a ≤ 595 then (if a ≤ 594 then (if a ≤ 593 then 1687 else 3368) else 2550) else (if a ≤ 596 then 1678 else 1676)))) else
          (if a ≤ 607 then
            (if a ≤ 602 then
              (if a ≤ 600 then (if a ≤ 599 then (if a ≤ 598 then 1673 else 1670) else 3366) else (if a ≤ 601 then 1664 else 3323)) else
              (if a ≤ 605 then (if a ≤ 604 then (if a ≤ 603 then 1659 else 1656) else 1653) else (if a ≤ 606 then 5446 else 1648))) else
            (if a ≤ 612 then
              (if a ≤ 610 then (if a ≤ 609 then (if a ≤ 608 then 1645 else 1643) else 1640) else (if a ≤ 611 then 1637 else 2311)) else
              (if a ≤ 615 then (if a ≤ 614 then (if a ≤ 613 then 1632 else 1629) else 1627) else (if a ≤ 616 then 2463 else 1621))))) else
        (if a ≤ 638 then
          (if a ≤ 628 then
            (if a ≤ 623 then
              (if a ≤ 620 then (if a ≤ 619 then (if a ≤ 618 then 5340 else 1616) else 1613) else (if a ≤ 622 then (if a ≤ 621 then 1611 else 1608) else 1606)) else
              (if a ≤ 626 then (if a ≤ 625 then (if a ≤ 624 then 2404 else 1600) else 1598) else (if a ≤ 627 then 2393 else 1593))) else
            (if a ≤ 633 then
              (if a ≤ 631 then (if a ≤ 630 then (if a ≤ 629 then 1590 else 1588) else 1585) else (if a ≤ 632 then 1583 else 1580)) else
              (if a ≤ 636 then (if a ≤ 635 then (if a ≤ 634 then 1578 else 1575) else 2359) else (if a ≤ 637 then 1570 else 1568)))) else
          (if a ≤ 648 then
            (if a ≤ 643 then
              (if a ≤ 641 then (if a ≤ 640 then (if a ≤ 639 then 1565 else 1563) else 1561) else (if a ≤ 642 then 3116 else 1556)) else
              (if a ≤ 646 then (if a ≤ 645 then (if a ≤ 644 then 1553 else 1551) else 1548) else (if a ≤ 647 then 1546 else 1544))) else
            (if a ≤ 653 then
              (if a ≤ 651 then (if a ≤ 650 then (if a ≤ 649 then 1541 else 1539) else 1537) else (if a ≤ 652 then 1534 else 1532)) else
              (if a ≤ 656 then (if a ≤ 655 then (if a ≤ 654 then 1530 else 1527) else 1525) else (if a ≤ 657 then 1523 else 1520)))))))))
private theorem cert643 : BlockCertificate 643 658 1000000 weight643 := by decide +kernel
private theorem range643 : CheckedRange 643 658 := checked_range_of_weights weight643 cert643

private def weight659 (a : ℕ) : ℕ :=
  (if a ≤ 336 then
  (if a ≤ 168 then
    (if a ≤ 84 then
      (if a ≤ 42 then
        (if a ≤ 21 then
          0 else
          (if a ≤ 32 then
            0 else
            (if a ≤ 37 then
              0 else
              (if a ≤ 40 then 0 else (if a ≤ 41 then 2111 else 0))))) else
        (if a ≤ 63 then
          (if a ≤ 53 then
            0 else
            (if a ≤ 58 then
              0 else
              (if a ≤ 61 then (if a ≤ 60 then 0 else 1210) else 0))) else
          0)) else
      (if a ≤ 126 then
        (if a ≤ 105 then
          (if a ≤ 95 then
            (if a ≤ 90 then
              (if a ≤ 87 then 0 else (if a ≤ 89 then (if a ≤ 88 then 0 else 830) else 0)) else
              0) else
            (if a ≤ 100 then
              (if a ≤ 98 then 0 else (if a ≤ 99 then 0 else 135)) else
              (if a ≤ 103 then (if a ≤ 102 then (if a ≤ 101 then 2146 else 0) else 0) else 0))) else
          (if a ≤ 116 then
            (if a ≤ 111 then
              (if a ≤ 108 then (if a ≤ 107 then (if a ≤ 106 then 0 else 2025) else 0) else (if a ≤ 110 then (if a ≤ 109 then 1988 else 0) else 749)) else
              0) else
            0)) else
        (if a ≤ 147 then
          (if a ≤ 137 then
            (if a ≤ 132 then
              (if a ≤ 129 then 0 else (if a ≤ 131 then 0 else 85)) else
              (if a ≤ 135 then (if a ≤ 134 then 0 else 1206) else (if a ≤ 136 then 0 else 1217))) else
            (if a ≤ 142 then
              (if a ≤ 140 then (if a ≤ 139 then (if a ≤ 138 then 0 else 1200) else 0) else (if a ≤ 141 then 1183 else 1040)) else
              (if a ≤ 145 then (if a ≤ 144 then (if a ≤ 143 then 0 else 180) else 1150) else 0))) else
          (if a ≤ 158 then
            (if a ≤ 153 then
              (if a ≤ 150 then (if a ≤ 149 then (if a ≤ 148 then 0 else 1119) else 0) else (if a ≤ 152 then (if a ≤ 151 then 1104 else 0) else 0)) else
              (if a ≤ 156 then (if a ≤ 155 then (if a ≤ 154 then 0 else 282) else 0) else (if a ≤ 157 then 1062 else 935))) else
            (if a ≤ 163 then
              (if a ≤ 161 then 0 else (if a ≤ 162 then 0 else 1023)) else
              (if a ≤ 166 then (if a ≤ 165 then 0 else 890) else (if a ≤ 167 then 999 else 0))))))) else
    (if a ≤ 252 then
      (if a ≤ 210 then
        (if a ≤ 189 then
          (if a ≤ 179 then
            (if a ≤ 174 then
              (if a ≤ 171 then 0 else (if a ≤ 173 then (if a ≤ 172 then 969 else 964) else 0)) else
              (if a ≤ 177 then (if a ≤ 176 then 0 else 942) else (if a ≤ 178 then 0 else 932))) else
            (if a ≤ 184 then
              (if a ≤ 182 then (if a ≤ 181 then (if a ≤ 180 then 0 else 921) else 0) else (if a ≤ 183 then 911 else 0)) else
              0)) else
          (if a ≤ 200 then
            (if a ≤ 195 then
              (if a ≤ 192 then (if a ≤ 191 then (if a ≤ 190 then 0 else 873) else 0) else (if a ≤ 194 then (if a ≤ 193 then 864 else 0) else 0)) else
              (if a ≤ 198 then (if a ≤ 197 then (if a ≤ 196 then 0 else 847) else 0) else (if a ≤ 199 then 838 else 0))) else
            0)) else
        (if a ≤ 231 then
          (if a ≤ 221 then
            (if a ≤ 216 then
              (if a ≤ 213 then (if a ≤ 212 then (if a ≤ 211 then 790 else 996) else 649) else (if a ≤ 215 then (if a ≤ 214 then 0 else 776) else 0)) else
              (if a ≤ 219 then (if a ≤ 218 then (if a ≤ 217 then 1462 else 0) else 0) else (if a ≤ 220 then 1434 else 0))) else
            (if a ≤ 226 then
              (if a ≤ 224 then (if a ≤ 223 then (if a ≤ 222 then 0 else 2243) else 0) else (if a ≤ 225 then 659 else 2213)) else
              (if a ≤ 229 then (if a ≤ 228 then (if a ≤ 227 then 2203 else 0) else 2184) else (if a ≤ 230 then 2174 else 0)))) else
          (if a ≤ 242 then
            (if a ≤ 237 then
              (if a ≤ 234 then (if a ≤ 233 then (if a ≤ 232 then 2156 else 2146) else 902) else (if a ≤ 236 then (if a ≤ 235 then 0 else 2119) else 1990)) else
              (if a ≤ 240 then (if a ≤ 239 then (if a ≤ 238 then 2101 else 2093) else 0) else (if a ≤ 241 then 2075 else 2067))) else
            (if a ≤ 247 then
              (if a ≤ 245 then (if a ≤ 244 then (if a ≤ 243 then 0 else 2050) else 0) else (if a ≤ 246 then 1017 else 0)) else
              (if a ≤ 250 then (if a ≤ 249 then (if a ≤ 248 then 2017 else 0) else 0) else (if a ≤ 251 then 1993 else 993)))))) else
      (if a ≤ 294 then
        (if a ≤ 273 then
          (if a ≤ 263 then
            (if a ≤ 258 then
              (if a ≤ 255 then (if a ≤ 254 then (if a ≤ 253 then 0 else 1969) else 0) else (if a ≤ 257 then (if a ≤ 256 then 1954 else 1946) else 1938)) else
              (if a ≤ 261 then (if a ≤ 260 then 0 else 958) else (if a ≤ 262 then 1909 else 1902))) else
            (if a ≤ 268 then
              (if a ≤ 266 then (if a ≤ 265 then (if a ≤ 264 then 0 else 2927) else 3133) else (if a ≤ 267 then 937 else 1866)) else
              (if a ≤ 271 then (if a ≤ 270 then (if a ≤ 269 then 1859 else 0) else 1846) else (if a ≤ 272 then 0 else 916)))) else
          (if a ≤ 284 then
            (if a ≤ 279 then
              (if a ≤ 276 then (if a ≤ 275 then (if a ≤ 274 then 1825 else 1819) else 0) else (if a ≤ 278 then (if a ≤ 277 then 1806 else 1799) else 897)) else
              (if a ≤ 282 then (if a ≤ 281 then (if a ≤ 280 then 0 else 1780) else 0) else (if a ≤ 283 then 1767 else 1761))) else
            (if a ≤ 289 then
              (if a ≤ 287 then (if a ≤ 286 then 0 else 843) else (if a ≤ 288 then 1042 else 0)) else
              (if a ≤ 292 then (if a ≤ 291 then (if a ≤ 290 then 1725 else 3093) else 1713) else (if a ≤ 293 then 1707 else 851))))) else
        (if a ≤ 315 then
          (if a ≤ 305 then
            (if a ≤ 300 then
              (if a ≤ 297 then (if a ≤ 296 then (if a ≤ 295 then 1695 else 1690) else 0) else (if a ≤ 299 then (if a ≤ 298 then 1678 else 0) else 866)) else
              (if a ≤ 303 then (if a ≤ 302 then (if a ≤ 301 then 0 else 1656) else 0) else (if a ≤ 304 then 0 else 1640))) else
            (if a ≤ 310 then
              (if a ≤ 308 then (if a ≤ 307 then (if a ≤ 306 then 958 else 1629) else 1624) else (if a ≤ 309 then 0 else 1613)) else
              (if a ≤ 313 then (if a ≤ 312 then (if a ≤ 311 then 1608 else 802) else 1598) else (if a ≤ 314 then 1593 else 0)))) else
          (if a ≤ 326 then
            (if a ≤ 321 then
              (if a ≤ 318 then (if a ≤ 317 then (if a ≤ 316 then 1583 else 1578) else 0) else (if a ≤ 320 then (if a ≤ 319 then 0 else 1563) else 0)) else
              (if a ≤ 324 then (if a ≤ 323 then 0 else 1544) else (if a ≤ 325 then 1539 else 1534))) else
            (if a ≤ 331 then
              (if a ≤ 329 then (if a ≤ 328 then (if a ≤ 327 then 765 else 1525) else 2179) else (if a ≤ 330 then 3031 else 3022)) else
              (if a ≤ 334 then (if a ≤ 333 then (if a ≤ 332 then 3013 else 3004) else 2995) else (if a ≤ 335 then 2986 else 2977)))))))) else
  (if a ≤ 504 then
    (if a ≤ 420 then
      (if a ≤ 378 then
        (if a ≤ 357 then
          (if a ≤ 347 then
            (if a ≤ 342 then
              (if a ≤ 339 then (if a ≤ 338 then (if a ≤ 337 then 2968 else 2959) else 2950) else (if a ≤ 341 then (if a ≤ 340 then 2942 else 2933) else 2924)) else
              (if a ≤ 345 then (if a ≤ 344 then (if a ≤ 343 then 2916 else 2907) else 2899) else (if a ≤ 346 then 2891 else 2882))) else
            (if a ≤ 352 then
              (if a ≤ 350 then (if a ≤ 349 then (if a ≤ 348 then 2874 else 2866) else 2858) else (if a ≤ 351 then 2850 else 2841)) else
              (if a ≤ 355 then (if a ≤ 354 then (if a ≤ 353 then 2833 else 2825) else 2817) else (if a ≤ 356 then 2809 else 2802)))) else
          (if a ≤ 368 then
            (if a ≤ 363 then
              (if a ≤ 360 then (if a ≤ 359 then (if a ≤ 358 then 2794 else 2786) else 2778) else (if a ≤ 362 then (if a ≤ 361 then 2771 else 2763) else 2755)) else
              (if a ≤ 366 then (if a ≤ 365 then (if a ≤ 364 then 2748 else 2740) else 2733) else (if a ≤ 367 then 2725 else 2718))) else
            (if a ≤ 373 then
              (if a ≤ 371 then (if a ≤ 370 then (if a ≤ 369 then 2711 else 3604) else 2696) else (if a ≤ 372 then 2689 else 2681)) else
              (if a ≤ 376 then (if a ≤ 375 then (if a ≤ 374 then 2674 else 2667) else 2660) else (if a ≤ 377 then 2653 else 2646))))) else
        (if a ≤ 399 then
          (if a ≤ 389 then
            (if a ≤ 384 then
              (if a ≤ 381 then (if a ≤ 380 then (if a ≤ 379 then 2639 else 3603) else 2625) else (if a ≤ 383 then (if a ≤ 382 then 2618 else 2611) else 2605)) else
              (if a ≤ 387 then (if a ≤ 386 then (if a ≤ 385 then 3132 else 2591) else 2584) else (if a ≤ 388 then 2578 else 2571))) else
            (if a ≤ 394 then
              (if a ≤ 392 then (if a ≤ 391 then (if a ≤ 390 then 2595 else 2558) else 2552) else (if a ≤ 393 then 2545 else 2539)) else
              (if a ≤ 397 then (if a ≤ 396 then (if a ≤ 395 then 2532 else 3704) else 2519) else (if a ≤ 398 then 2513 else 2507)))) else
          (if a ≤ 410 then
            (if a ≤ 405 then
              (if a ≤ 402 then (if a ≤ 401 then (if a ≤ 400 then 2500 else 2494) else 4419) else (if a ≤ 404 then (if a ≤ 403 then 2482 else 2476) else 2499)) else
              (if a ≤ 408 then (if a ≤ 407 then (if a ≤ 406 then 2464 else 2458) else 3177) else (if a ≤ 409 then 2445 else 2440))) else
            (if a ≤ 415 then
              (if a ≤ 413 then (if a ≤ 412 then (if a ≤ 411 then 2434 else 2428) else 2422) else (if a ≤ 414 then 3221 else 2410)) else
              (if a ≤ 418 then (if a ≤ 417 then (if a ≤ 416 then 2404 else 2399) else 2393) else (if a ≤ 419 then 2387 else 3572)))))) else
      (if a ≤ 462 then
        (if a ≤ 441 then
          (if a ≤ 431 then
            (if a ≤ 426 then
              (if a ≤ 423 then (if a ≤ 422 then (if a ≤ 421 then 2376 else 2370) else 2365) else (if a ≤ 425 then (if a ≤ 424 then 2359 else 2353) else 2482)) else
              (if a ≤ 429 then (if a ≤ 428 then (if a ≤ 427 then 2342 else 2337) else 3497) else (if a ≤ 430 then 2326 else 2321))) else
            (if a ≤ 436 then
              (if a ≤ 434 then (if a ≤ 433 then (if a ≤ 432 then 3119 else 2310) else 3495) else (if a ≤ 435 then 2299 else 2294)) else
              (if a ≤ 439 then (if a ≤ 438 then (if a ≤ 437 then 2289 else 4056) else 2278) else (if a ≤ 440 then 3112 else 3440)))) else
          (if a ≤ 452 then
            (if a ≤ 447 then
              (if a ≤ 444 then (if a ≤ 443 then (if a ≤ 442 then 4525 else 2258) else 4505) else (if a ≤ 446 then (if a ≤ 445 then 2248 else 2243) else 2238)) else
              (if a ≤ 450 then (if a ≤ 449 then (if a ≤ 448 then 4465 else 2228) else 3787) else (if a ≤ 451 then 2218 else 2213))) else
            (if a ≤ 457 then
              (if a ≤ 455 then (if a ≤ 454 then (if a ≤ 453 then 2208 else 2203) else 3106) else (if a ≤ 456 then 4386 else 2189)) else
              (if a ≤ 460 then (if a ≤ 459 then (if a ≤ 458 then 2184 else 3268) else 2174) else (if a ≤ 461 then 2170 else 4330))))) else
        (if a ≤ 483 then
          (if a ≤ 473 then
            (if a ≤ 468 then
              (if a ≤ 465 then (if a ≤ 464 then (if a ≤ 463 then 2160 else 2156) else 2945) else (if a ≤ 467 then (if a ≤ 466 then 2146 else 2142) else 3372)) else
              (if a ≤ 471 then (if a ≤ 470 then (if a ≤ 469 then 2133 else 4256) else 2124) else (if a ≤ 472 then 2119 else 2115))) else
            (if a ≤ 478 then
              (if a ≤ 476 then (if a ≤ 475 then (if a ≤ 474 then 2231 else 2106) else 2101) else (if a ≤ 477 then 2097 else 2093)) else
              (if a ≤ 481 then (if a ≤ 480 then (if a ≤ 479 then 2088 else 4167) else 2080) else (if a ≤ 482 then 2075 else 2738)))) else
          (if a ≤ 494 then
            (if a ≤ 489 then
              (if a ≤ 486 then (if a ≤ 485 then (if a ≤ 484 then 2067 else 2062) else 4116) else (if a ≤ 488 then (if a ≤ 487 then 2054 else 2050) else 2045)) else
              (if a ≤ 492 then (if a ≤ 491 then (if a ≤ 490 then 4252 else 2037) else 3049) else (if a ≤ 493 then 2029 else 4049))) else
            (if a ≤ 499 then
              (if a ≤ 497 then (if a ≤ 496 then (if a ≤ 495 then 3031 else 2017) else 2013) else (if a ≤ 498 then 4017 else 2005)) else
              (if a ≤ 502 then (if a ≤ 501 then (if a ≤ 500 then 4000 else 1997) else 1993) else (if a ≤ 503 then 1989 else 2977))))))) else
    (if a ≤ 588 then
      (if a ≤ 546 then
        (if a ≤ 525 then
          (if a ≤ 515 then
            (if a ≤ 510 then
              (if a ≤ 507 then (if a ≤ 506 then (if a ≤ 505 then 1981 else 3953) else 2959) else (if a ≤ 509 then (if a ≤ 508 then 1969 else 1965) else 4421)) else
              (if a ≤ 513 then (if a ≤ 512 then (if a ≤ 511 then 1957 else 1954) else 2924) else (if a ≤ 514 then 1946 else 1942))) else
            (if a ≤ 520 then
              (if a ≤ 518 then (if a ≤ 517 then (if a ≤ 516 then 1938 else 1935) else 3862) else (if a ≤ 519 then 1927 else 4007)) else
              (if a ≤ 523 then (if a ≤ 522 then (if a ≤ 521 then 1920 else 2874) else 1913) else (if a ≤ 524 then 1909 else 2858)))) else
          (if a ≤ 536 then
            (if a ≤ 531 then
              (if a ≤ 528 then (if a ≤ 527 then (if a ≤ 526 then 1902 else 1898) else 3788) else (if a ≤ 530 then (if a ≤ 529 then 1891 else 1887) else 1884)) else
              (if a ≤ 534 then (if a ≤ 533 then (if a ≤ 532 then 1880 else 1877) else 2809) else (if a ≤ 535 then 1870 else 1866))) else
            (if a ≤ 541 then
              (if a ≤ 539 then (if a ≤ 538 then (if a ≤ 537 then 1863 else 1859) else 2280) else (if a ≤ 540 then 3704 else 1849)) else
              (if a ≤ 544 then (if a ≤ 543 then (if a ≤ 542 then 1846 else 1842) else 4177) else (if a ≤ 545 then 1835 else 2748))))) else
        (if a ≤ 567 then
          (if a ≤ 557 then
            (if a ≤ 552 then
              (if a ≤ 549 then (if a ≤ 548 then (if a ≤ 547 then 1829 else 1825) else 1822) else (if a ≤ 551 then (if a ≤ 550 then 1819 else 1815) else 4026)) else
              (if a ≤ 555 then (if a ≤ 554 then (if a ≤ 553 then 1809 else 1806) else 1802) else (if a ≤ 556 then 1799 else 1796))) else
            (if a ≤ 562 then
              (if a ≤ 560 then (if a ≤ 559 then (if a ≤ 558 then 2689 else 1789) else 3572) else (if a ≤ 561 then 2674 else 1780)) else
              (if a ≤ 565 then (if a ≤ 564 then (if a ≤ 563 then 1777 else 3547) else 1770) else (if a ≤ 566 then 1767 else 2646)))) else
          (if a ≤ 578 then
            (if a ≤ 573 then
              (if a ≤ 570 then (if a ≤ 569 then (if a ≤ 568 then 1761 else 1758) else 4819) else (if a ≤ 572 then (if a ≤ 571 then 1752 else 3497) else 1746)) else
              (if a ≤ 576 then (if a ≤ 575 then (if a ≤ 574 then 2643 else 1740) else 2605) else (if a ≤ 577 then 1734 else 3461))) else
            (if a ≤ 583 then
              (if a ≤ 581 then (if a ≤ 580 then (if a ≤ 579 then 1728 else 1725) else 1722) else (if a ≤ 582 then 2578 else 1716)) else
              (if a ≤ 586 then (if a ≤ 585 then (if a ≤ 584 then 1713 else 2601) else 1707) else (if a ≤ 587 then 1704 else 2552)))))) else
      (if a ≤ 630 then
        (if a ≤ 609 then
          (if a ≤ 599 then
            (if a ≤ 594 then
              (if a ≤ 591 then (if a ≤ 590 then (if a ≤ 589 then 1698 else 1695) else 1693) else (if a ≤ 593 then (if a ≤ 592 then 1690 else 1687) else 3368)) else
              (if a ≤ 597 then (if a ≤ 596 then (if a ≤ 595 then 2051 else 1678) else 1676) else (if a ≤ 598 then 3345 else 1670))) else
            (if a ≤ 604 then
              (if a ≤ 602 then (if a ≤ 601 then (if a ≤ 600 then 2500 else 1664) else 4366) else (if a ≤ 603 then 1659 else 1656)) else
              (if a ≤ 607 then (if a ≤ 606 then (if a ≤ 605 then 1653 else 3301) else 1648) else (if a ≤ 608 then 3290 else 4478)))) else
          (if a ≤ 620 then
            (if a ≤ 615 then
              (if a ≤ 612 then (if a ≤ 611 then (if a ≤ 610 then 1640 else 1637) else 2311) else (if a ≤ 614 then (if a ≤ 613 then 1632 else 1629) else 2440)) else
              (if a ≤ 618 then (if a ≤ 617 then (if a ≤ 616 then 1624 else 1621) else 5340) else (if a ≤ 619 then 1616 else 1613))) else
            (if a ≤ 625 then
              (if a ≤ 623 then (if a ≤ 622 then (if a ≤ 621 then 1611 else 1608) else 1606) else (if a ≤ 624 then 2404 else 1600)) else
              (if a ≤ 628 then (if a ≤ 627 then (if a ≤ 626 then 1598 else 2393) else 1593) else (if a ≤ 629 then 1590 else 3175))))) else
        (if a ≤ 651 then
          (if a ≤ 641 then
            (if a ≤ 636 then
              (if a ≤ 633 then (if a ≤ 632 then (if a ≤ 631 then 1585 else 1583) else 1580) else (if a ≤ 635 then (if a ≤ 634 then 1578 else 1575) else 4193)) else
              (if a ≤ 639 then (if a ≤ 638 then (if a ≤ 637 then 1570 else 3135) else 1565) else (if a ≤ 640 then 1563 else 1561))) else
            (if a ≤ 646 then
              (if a ≤ 644 then (if a ≤ 643 then (if a ≤ 642 then 3116 else 1556) else 3474) else (if a ≤ 645 then 1551 else 3096)) else
              (if a ≤ 649 then (if a ≤ 648 then (if a ≤ 647 then 1546 else 1544) else 1541) else (if a ≤ 650 then 1539 else 1537)))) else
          (if a ≤ 662 then
            (if a ≤ 657 then
              (if a ≤ 654 then (if a ≤ 653 then (if a ≤ 652 then 1534 else 1532) else 2294) else (if a ≤ 656 then (if a ≤ 655 then 1527 else 1525) else 1523)) else
              (if a ≤ 660 then (if a ≤ 659 then (if a ≤ 658 then 1520 else 1518) else 1516) else (if a ≤ 661 then 1513 else 1511))) else
            (if a ≤ 667 then
              (if a ≤ 665 then (if a ≤ 664 then (if a ≤ 663 then 1509 else 1507) else 1504) else (if a ≤ 666 then 1502 else 1500)) else
              (if a ≤ 670 then (if a ≤ 669 then (if a ≤ 668 then 1498 else 1495) else 1493) else (if a ≤ 671 then 1491 else 1489)))))))))
private theorem cert659 : BlockCertificate 659 672 1000000 weight659 := by decide +kernel
private theorem range659 : CheckedRange 659 672 := checked_range_of_weights weight659 cert659

theorem window_643_672 : CheckedRange 643 672 :=
  (adjacent_ranges range643 range659)

end Erdos542Packing
