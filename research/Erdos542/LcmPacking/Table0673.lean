module
public import Blocks

public section
namespace Erdos542Packing
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def weight673 (a : ℕ) : ℕ :=
  (if a ≤ 344 then
  (if a ≤ 172 then
    (if a ≤ 86 then
      (if a ≤ 43 then
        0 else
        (if a ≤ 65 then
          (if a ≤ 54 then
            (if a ≤ 49 then
              (if a ≤ 46 then 0 else (if a ≤ 48 then (if a ≤ 47 then 660 else 0) else 0)) else
              (if a ≤ 52 then 0 else (if a ≤ 53 then 2036 else 0))) else
            0) else
          (if a ≤ 76 then
            (if a ≤ 71 then
              (if a ≤ 68 then (if a ≤ 67 then (if a ≤ 66 then 0 else 1102) else 0) else 0) else
              0) else
            0))) else
      (if a ≤ 129 then
        (if a ≤ 108 then
          (if a ≤ 97 then
            0 else
            (if a ≤ 103 then
              (if a ≤ 100 then (if a ≤ 99 then (if a ≤ 98 then 171 else 0) else 135) else 0) else
              (if a ≤ 106 then 0 else (if a ≤ 107 then 2025 else 0)))) else
          0) else
        (if a ≤ 151 then
          (if a ≤ 140 then
            (if a ≤ 135 then
              (if a ≤ 132 then (if a ≤ 131 then (if a ≤ 130 then 165 else 0) else 0) else 0) else
              (if a ≤ 138 then (if a ≤ 137 then (if a ≤ 136 then 1226 else 1217) else 0) else (if a ≤ 139 then 1200 else 0))) else
            (if a ≤ 146 then
              0 else
              (if a ≤ 149 then (if a ≤ 148 then (if a ≤ 147 then 0 else 376) else 1119) else (if a ≤ 150 then 0 else 1104)))) else
          (if a ≤ 162 then
            (if a ≤ 157 then
              (if a ≤ 154 then 0 else (if a ≤ 156 then (if a ≤ 155 then 2166 else 0) else 1062)) else
              (if a ≤ 160 then (if a ≤ 159 then (if a ≤ 158 then 935 else 0) else 0) else (if a ≤ 161 then 369 else 0))) else
            (if a ≤ 167 then
              (if a ≤ 165 then (if a ≤ 164 then (if a ≤ 163 then 1023 else 1017) else 0) else (if a ≤ 166 then 890 else 999)) else
              (if a ≤ 170 then (if a ≤ 169 then (if a ≤ 168 then 0 else 987) else 0) else (if a ≤ 171 then 0 else 859))))))) else
    (if a ≤ 258 then
      (if a ≤ 215 then
        (if a ≤ 194 then
          (if a ≤ 183 then
            (if a ≤ 178 then
              (if a ≤ 175 then (if a ≤ 174 then (if a ≤ 173 then 964 else 0) else 0) else (if a ≤ 177 then (if a ≤ 176 then 0 else 942) else 830)) else
              (if a ≤ 181 then (if a ≤ 180 then (if a ≤ 179 then 932 else 0) else 921) else (if a ≤ 182 then 0 else 911))) else
            (if a ≤ 189 then
              (if a ≤ 186 then (if a ≤ 185 then (if a ≤ 184 then 0 else 1575) else 295) else 0) else
              (if a ≤ 192 then (if a ≤ 191 then (if a ≤ 190 then 777 else 873) else 0) else (if a ≤ 193 then 864 else 0)))) else
          (if a ≤ 205 then
            (if a ≤ 200 then
              (if a ≤ 197 then (if a ≤ 196 then 0 else 847) else (if a ≤ 199 then (if a ≤ 198 then 0 else 838) else 0)) else
              (if a ≤ 203 then (if a ≤ 202 then (if a ≤ 201 then 830 else 2146) else 0) else 0)) else
            (if a ≤ 210 then
              (if a ≤ 208 then 0 else (if a ≤ 209 then 798 else 0)) else
              (if a ≤ 213 then (if a ≤ 212 then (if a ≤ 211 then 790 else 0) else 0) else (if a ≤ 214 then 0 else 1930))))) else
        (if a ≤ 237 then
          (if a ≤ 226 then
            (if a ≤ 221 then
              (if a ≤ 218 then (if a ≤ 217 then (if a ≤ 216 then 0 else 769) else 1988) else (if a ≤ 220 then 0 else 44)) else
              (if a ≤ 224 then (if a ≤ 223 then (if a ≤ 222 then 0 else 748) else 0) else (if a ≤ 225 then 1143 else 2213))) else
            (if a ≤ 232 then
              (if a ≤ 229 then (if a ≤ 228 then (if a ≤ 227 then 2203 else 1097) else 2184) else (if a ≤ 231 then (if a ≤ 230 then 1775 else 0) else 2156)) else
              (if a ≤ 235 then (if a ≤ 234 then (if a ≤ 233 then 2146 else 0) else 0) else (if a ≤ 236 then 2119 else 1990)))) else
          (if a ≤ 248 then
            (if a ≤ 243 then
              (if a ≤ 240 then (if a ≤ 239 then (if a ≤ 238 then 0 else 2093) else 1042) else (if a ≤ 242 then (if a ≤ 241 then 2075 else 2067) else 1029)) else
              (if a ≤ 246 then (if a ≤ 245 then (if a ≤ 244 then 2050 else 0) else 3127) else (if a ≤ 247 then 0 else 2017))) else
            (if a ≤ 253 then
              (if a ≤ 251 then (if a ≤ 250 then (if a ≤ 249 then 1894 else 0) else 1993) else (if a ≤ 252 then 838 else 1977)) else
              (if a ≤ 256 then (if a ≤ 255 then (if a ≤ 254 then 1969 else 0) else 1954) else (if a ≤ 257 then 1946 else 1828)))))) else
      (if a ≤ 301 then
        (if a ≤ 280 then
          (if a ≤ 269 then
            (if a ≤ 264 then
              (if a ≤ 261 then (if a ≤ 260 then (if a ≤ 259 then 1309 else 0) else 958) else (if a ≤ 263 then (if a ≤ 262 then 1909 else 1902) else 947)) else
              (if a ≤ 267 then (if a ≤ 266 then 0 else 1766) else (if a ≤ 268 then 1866 else 1859))) else
            (if a ≤ 275 then
              (if a ≤ 272 then (if a ≤ 271 then (if a ≤ 270 then 0 else 1846) else 0) else (if a ≤ 274 then (if a ≤ 273 then 0 else 1825) else 0)) else
              (if a ≤ 278 then (if a ≤ 277 then (if a ≤ 276 then 1309 else 1806) else 1799) else 0))) else
          (if a ≤ 291 then
            (if a ≤ 286 then
              (if a ≤ 283 then (if a ≤ 282 then (if a ≤ 281 then 1780 else 2069) else 1767) else (if a ≤ 285 then (if a ≤ 284 then 1761 else 1655) else 0)) else
              (if a ≤ 289 then (if a ≤ 288 then 0 else 1731) else (if a ≤ 290 then 1725 else 0))) else
            (if a ≤ 296 then
              (if a ≤ 294 then (if a ≤ 293 then (if a ≤ 292 then 1713 else 1707) else 851) else (if a ≤ 295 then 1695 else 1690)) else
              (if a ≤ 299 then (if a ≤ 298 then (if a ≤ 297 then 627 else 1678) else 0) else (if a ≤ 300 then 0 else 1662))))) else
        (if a ≤ 323 then
          (if a ≤ 312 then
            (if a ≤ 307 then
              (if a ≤ 304 then (if a ≤ 303 then (if a ≤ 302 then 1656 else 0) else 1645) else (if a ≤ 306 then (if a ≤ 305 then 1640 else 955) else 1629)) else
              (if a ≤ 310 then (if a ≤ 309 then 0 else 1613) else (if a ≤ 311 then 1608 else 0))) else
            (if a ≤ 318 then
              (if a ≤ 315 then (if a ≤ 314 then (if a ≤ 313 then 1598 else 1593) else 1588) else (if a ≤ 317 then (if a ≤ 316 then 1583 else 1578) else 1835)) else
              (if a ≤ 321 then (if a ≤ 320 then (if a ≤ 319 then 1568 else 1563) else 0) else (if a ≤ 322 then 1553 else 0)))) else
          (if a ≤ 334 then
            (if a ≤ 329 then
              (if a ≤ 326 then (if a ≤ 325 then (if a ≤ 324 then 0 else 1539) else 1534) else (if a ≤ 328 then (if a ≤ 327 then 1530 else 1525) else 1520)) else
              (if a ≤ 332 then (if a ≤ 331 then (if a ≤ 330 then 1007 else 1511) else 1507) else (if a ≤ 333 then 2703 else 1498))) else
            (if a ≤ 339 then
              (if a ≤ 337 then (if a ≤ 336 then (if a ≤ 335 then 1493 else 0) else 2968) else (if a ≤ 338 then 2959 else 2950)) else
              (if a ≤ 342 then (if a ≤ 341 then (if a ≤ 340 then 2942 else 2933) else 2924) else (if a ≤ 343 then 2916 else 2907)))))))) else
  (if a ≤ 516 then
    (if a ≤ 430 then
      (if a ≤ 387 then
        (if a ≤ 366 then
          (if a ≤ 355 then
            (if a ≤ 350 then
              (if a ≤ 347 then (if a ≤ 346 then (if a ≤ 345 then 2899 else 2891) else 2882) else (if a ≤ 349 then (if a ≤ 348 then 2874 else 2866) else 2858)) else
              (if a ≤ 353 then (if a ≤ 352 then (if a ≤ 351 then 2850 else 2841) else 2833) else (if a ≤ 354 then 2825 else 2817))) else
            (if a ≤ 361 then
              (if a ≤ 358 then (if a ≤ 357 then (if a ≤ 356 then 2809 else 2802) else 2794) else (if a ≤ 360 then (if a ≤ 359 then 2786 else 2778) else 2771)) else
              (if a ≤ 364 then (if a ≤ 363 then (if a ≤ 362 then 2763 else 2755) else 2748) else (if a ≤ 365 then 2740 else 2733)))) else
          (if a ≤ 377 then
            (if a ≤ 372 then
              (if a ≤ 369 then (if a ≤ 368 then (if a ≤ 367 then 2725 else 2718) else 2711) else (if a ≤ 371 then (if a ≤ 370 then 2703 else 2696) else 2689)) else
              (if a ≤ 375 then (if a ≤ 374 then (if a ≤ 373 then 2681 else 2674) else 2667) else (if a ≤ 376 then 2660 else 2653))) else
            (if a ≤ 382 then
              (if a ≤ 380 then (if a ≤ 379 then (if a ≤ 378 then 2646 else 2639) else 2632) else (if a ≤ 381 then 2625 else 2618)) else
              (if a ≤ 385 then (if a ≤ 384 then (if a ≤ 383 then 2611 else 2605) else 3132) else (if a ≤ 386 then 2591 else 2584))))) else
        (if a ≤ 409 then
          (if a ≤ 398 then
            (if a ≤ 393 then
              (if a ≤ 390 then (if a ≤ 389 then (if a ≤ 388 then 2578 else 2571) else 2565) else (if a ≤ 392 then (if a ≤ 391 then 2558 else 2552) else 2545)) else
              (if a ≤ 396 then (if a ≤ 395 then (if a ≤ 394 then 2539 else 2532) else 2526) else (if a ≤ 397 then 2519 else 2513))) else
            (if a ≤ 404 then
              (if a ≤ 401 then (if a ≤ 400 then (if a ≤ 399 then 2507 else 2500) else 2494) else (if a ≤ 403 then (if a ≤ 402 then 2488 else 2482) else 2476)) else
              (if a ≤ 407 then (if a ≤ 406 then (if a ≤ 405 then 3704 else 2464) else 2458) else (if a ≤ 408 then 2451 else 2445)))) else
          (if a ≤ 420 then
            (if a ≤ 415 then
              (if a ≤ 412 then (if a ≤ 411 then (if a ≤ 410 then 3253 else 2434) else 2428) else (if a ≤ 414 then (if a ≤ 413 then 2422 else 3221) else 2410)) else
              (if a ≤ 418 then (if a ≤ 417 then (if a ≤ 416 then 2404 else 2399) else 2393) else (if a ≤ 419 then 2387 else 3493))) else
            (if a ≤ 425 then
              (if a ≤ 423 then (if a ≤ 422 then (if a ≤ 421 then 2376 else 2370) else 2365) else (if a ≤ 424 then 2359 else 2353)) else
              (if a ≤ 428 then (if a ≤ 427 then (if a ≤ 426 then 4170 else 2342) else 2337) else (if a ≤ 429 then 2332 else 2326)))))) else
      (if a ≤ 473 then
        (if a ≤ 452 then
          (if a ≤ 441 then
            (if a ≤ 436 then
              (if a ≤ 433 then (if a ≤ 432 then (if a ≤ 431 then 2321 else 3257) else 2310) else (if a ≤ 435 then (if a ≤ 434 then 2305 else 3964) else 2294)) else
              (if a ≤ 439 then (if a ≤ 438 then (if a ≤ 437 then 2289 else 4056) else 2278) else (if a ≤ 440 then 2522 else 3440))) else
            (if a ≤ 447 then
              (if a ≤ 444 then (if a ≤ 443 then (if a ≤ 442 then 2263 else 2258) else 3004) else (if a ≤ 446 then (if a ≤ 445 then 2248 else 2243) else 2238)) else
              (if a ≤ 450 then (if a ≤ 449 then (if a ≤ 448 then 2302 else 2228) else 3302) else (if a ≤ 451 then 2218 else 2213)))) else
          (if a ≤ 463 then
            (if a ≤ 458 then
              (if a ≤ 455 then (if a ≤ 454 then (if a ≤ 453 then 2208 else 2203) else 3009) else (if a ≤ 457 then (if a ≤ 456 then 3290 else 2189) else 2184)) else
              (if a ≤ 461 then (if a ≤ 460 then (if a ≤ 459 then 3131 else 2574) else 2170) else (if a ≤ 462 then 4330 else 2160))) else
            (if a ≤ 468 then
              (if a ≤ 466 then (if a ≤ 465 then (if a ≤ 464 then 2156 else 2650) else 2146) else (if a ≤ 467 then 2142 else 4274)) else
              (if a ≤ 471 then (if a ≤ 470 then (if a ≤ 469 then 2133 else 4256) else 2124) else (if a ≤ 472 then 2119 else 2115))))) else
        (if a ≤ 495 then
          (if a ≤ 484 then
            (if a ≤ 479 then
              (if a ≤ 476 then (if a ≤ 475 then (if a ≤ 474 then 2231 else 2106) else 4202) else (if a ≤ 478 then (if a ≤ 477 then 2097 else 2093) else 2088)) else
              (if a ≤ 482 then (if a ≤ 481 then (if a ≤ 480 then 3125 else 2080) else 2075) else (if a ≤ 483 then 2738 else 2067))) else
            (if a ≤ 490 then
              (if a ≤ 487 then (if a ≤ 486 then (if a ≤ 485 then 2062 else 3087) else 2054) else (if a ≤ 489 then (if a ≤ 488 then 2050 else 2045) else 4082)) else
              (if a ≤ 493 then (if a ≤ 492 then (if a ≤ 491 then 2037 else 2033) else 2029) else (if a ≤ 494 then 4049 else 4209)))) else
          (if a ≤ 506 then
            (if a ≤ 501 then
              (if a ≤ 498 then (if a ≤ 497 then (if a ≤ 496 then 2017 else 2013) else 2123) else (if a ≤ 500 then (if a ≤ 499 then 2005 else 4000) else 1997)) else
              (if a ≤ 504 then (if a ≤ 503 then (if a ≤ 502 then 1993 else 1989) else 3131) else (if a ≤ 505 then 1981 else 1977))) else
            (if a ≤ 511 then
              (if a ≤ 509 then (if a ≤ 508 then (if a ≤ 507 then 1973 else 1969) else 1965) else (if a ≤ 510 then 3948 else 1957)) else
              (if a ≤ 514 then (if a ≤ 513 then (if a ≤ 512 then 1954 else 2924) else 1946) else (if a ≤ 515 then 1942 else 2049))))))) else
    (if a ≤ 602 then
      (if a ≤ 559 then
        (if a ≤ 538 then
          (if a ≤ 527 then
            (if a ≤ 522 then
              (if a ≤ 519 then (if a ≤ 518 then (if a ≤ 517 then 1935 else 2553) else 1927) else (if a ≤ 521 then (if a ≤ 520 then 4007 else 1920) else 2874)) else
              (if a ≤ 525 then (if a ≤ 524 then (if a ≤ 523 then 1913 else 1909) else 2858) else (if a ≤ 526 then 1902 else 1898))) else
            (if a ≤ 533 then
              (if a ≤ 530 then (if a ≤ 529 then (if a ≤ 528 then 2841 else 1891) else 3774) else (if a ≤ 532 then (if a ≤ 531 then 1884 else 3760) else 1877)) else
              (if a ≤ 536 then (if a ≤ 535 then (if a ≤ 534 then 1980 else 1870) else 1866) else (if a ≤ 537 then 1863 else 1859)))) else
          (if a ≤ 549 then
            (if a ≤ 544 then
              (if a ≤ 541 then (if a ≤ 540 then (if a ≤ 539 then 2280 else 3704) else 1849) else (if a ≤ 543 then (if a ≤ 542 then 1846 else 1842) else 3677)) else
              (if a ≤ 547 then (if a ≤ 546 then (if a ≤ 545 then 1835 else 3664) else 1829) else (if a ≤ 548 then 1825 else 1822))) else
            (if a ≤ 554 then
              (if a ≤ 552 then (if a ≤ 551 then (if a ≤ 550 then 3637 else 1815) else 2718) else (if a ≤ 553 then 1809 else 1806)) else
              (if a ≤ 557 then (if a ≤ 556 then (if a ≤ 555 then 1802 else 1799) else 1796) else (if a ≤ 558 then 3585 else 1789))))) else
        (if a ≤ 581 then
          (if a ≤ 570 then
            (if a ≤ 565 then
              (if a ≤ 562 then (if a ≤ 561 then (if a ≤ 560 then 3651 else 2674) else 1780) else (if a ≤ 564 then (if a ≤ 563 then 1777 else 2660) else 1770)) else
              (if a ≤ 568 then (if a ≤ 567 then (if a ≤ 566 then 1767 else 2646) else 1761) else (if a ≤ 569 then 1758 else 1855))) else
            (if a ≤ 576 then
              (if a ≤ 573 then (if a ≤ 572 then (if a ≤ 571 then 1752 else 4663) else 1746) else (if a ≤ 575 then (if a ≤ 574 then 3485 else 1740) else 3688)) else
              (if a ≤ 579 then (if a ≤ 578 then (if a ≤ 577 then 1734 else 1731) else 1728) else (if a ≤ 580 then 1725 else 1722)))) else
          (if a ≤ 592 then
            (if a ≤ 587 then
              (if a ≤ 584 then (if a ≤ 583 then (if a ≤ 582 then 5671 else 1716) else 1713) else (if a ≤ 586 then (if a ≤ 585 then 2565 else 1707) else 1704)) else
              (if a ≤ 590 then (if a ≤ 589 then (if a ≤ 588 then 2552 else 1698) else 1695) else (if a ≤ 591 then 1693 else 1690))) else
            (if a ≤ 597 then
              (if a ≤ 595 then (if a ≤ 594 then (if a ≤ 593 then 1687 else 2741) else 2524) else (if a ≤ 596 then 1678 else 1676)) else
              (if a ≤ 600 then (if a ≤ 599 then (if a ≤ 598 then 3345 else 1670) else 3366) else (if a ≤ 601 then 1664 else 1662)))))) else
      (if a ≤ 645 then
        (if a ≤ 624 then
          (if a ≤ 613 then
            (if a ≤ 608 then
              (if a ≤ 605 then (if a ≤ 604 then (if a ≤ 603 then 1659 else 1656) else 1653) else (if a ≤ 607 then (if a ≤ 606 then 3301 else 1648) else 1645)) else
              (if a ≤ 611 then (if a ≤ 610 then (if a ≤ 609 then 2464 else 1640) else 1637) else (if a ≤ 612 then 2451 else 1632))) else
            (if a ≤ 619 then
              (if a ≤ 616 then (if a ≤ 615 then (if a ≤ 614 then 1629 else 1627) else 3247) else (if a ≤ 618 then (if a ≤ 617 then 1621 else 5340) else 1616)) else
              (if a ≤ 622 then (if a ≤ 621 then (if a ≤ 620 then 1613 else 1611) else 1608) else (if a ≤ 623 then 1606 else 3206)))) else
          (if a ≤ 635 then
            (if a ≤ 630 then
              (if a ≤ 627 then (if a ≤ 626 then (if a ≤ 625 then 1600 else 1598) else 1595) else (if a ≤ 629 then (if a ≤ 628 then 1593 else 1590) else 1588)) else
              (if a ≤ 633 then (if a ≤ 632 then (if a ≤ 631 then 1585 else 1583) else 1580) else (if a ≤ 634 then 1578 else 1575))) else
            (if a ≤ 640 then
              (if a ≤ 638 then (if a ≤ 637 then (if a ≤ 636 then 2359 else 1570) else 1568) else (if a ≤ 639 then 1565 else 1563)) else
              (if a ≤ 643 then (if a ≤ 642 then (if a ≤ 641 then 1561 else 3116) else 1556) else (if a ≤ 644 then 1553 else 1551))))) else
        (if a ≤ 667 then
          (if a ≤ 656 then
            (if a ≤ 651 then
              (if a ≤ 648 then (if a ≤ 647 then (if a ≤ 646 then 3096 else 1546) else 3087) else (if a ≤ 650 then (if a ≤ 649 then 1541 else 1539) else 1537)) else
              (if a ≤ 654 then (if a ≤ 653 then (if a ≤ 652 then 1534 else 1532) else 1530) else (if a ≤ 655 then 1527 else 1525))) else
            (if a ≤ 662 then
              (if a ≤ 659 then (if a ≤ 658 then (if a ≤ 657 then 1523 else 1520) else 1518) else (if a ≤ 661 then (if a ≤ 660 then 2024 else 1513) else 1511)) else
              (if a ≤ 665 then (if a ≤ 664 then (if a ≤ 663 then 2219 else 1507) else 1504) else (if a ≤ 666 then 1502 else 1500)))) else
          (if a ≤ 678 then
            (if a ≤ 673 then
              (if a ≤ 670 then (if a ≤ 669 then (if a ≤ 668 then 1498 else 1495) else 1493) else (if a ≤ 672 then (if a ≤ 671 then 1491 else 2977) else 1486)) else
              (if a ≤ 676 then (if a ≤ 675 then (if a ≤ 674 then 1484 else 1482) else 1480) else (if a ≤ 677 then 1478 else 1475))) else
            (if a ≤ 683 then
              (if a ≤ 681 then (if a ≤ 680 then (if a ≤ 679 then 1473 else 1471) else 1469) else (if a ≤ 682 then 1467 else 1465)) else
              (if a ≤ 686 then (if a ≤ 685 then (if a ≤ 684 then 1462 else 1460) else 1458) else (if a ≤ 687 then 1456 else 1454)))))))))
private theorem cert673 : BlockCertificate 673 688 1000000 weight673 := by decide +kernel
private theorem range673 : CheckedRange 673 688 := checked_range_of_weights weight673 cert673

private def weight689 (a : ℕ) : ℕ :=
  (if a ≤ 352 then
  (if a ≤ 176 then
    (if a ≤ 88 then
      (if a ≤ 44 then
        (if a ≤ 22 then
          0 else
          (if a ≤ 33 then
            (if a ≤ 28 then
              0 else
              (if a ≤ 31 then (if a ≤ 30 then (if a ≤ 29 then 515 else 0) else 0) else 0)) else
            0)) else
        (if a ≤ 66 then
          (if a ≤ 55 then
            0 else
            (if a ≤ 61 then
              0 else
              (if a ≤ 64 then (if a ≤ 63 then (if a ≤ 62 then 1859 else 0) else 0) else 0))) else
          (if a ≤ 77 then
            (if a ≤ 72 then
              (if a ≤ 69 then (if a ≤ 68 then (if a ≤ 67 then 1102 else 0) else 0) else (if a ≤ 71 then (if a ≤ 70 then 0 else 649) else 0)) else
              (if a ≤ 75 then (if a ≤ 74 then (if a ≤ 73 then 631 else 0) else 0) else 0)) else
            0))) else
      (if a ≤ 132 then
        (if a ≤ 110 then
          (if a ≤ 99 then
            0 else
            (if a ≤ 105 then
              (if a ≤ 102 then (if a ≤ 101 then (if a ≤ 100 then 0 else 2146) else 0) else (if a ≤ 104 then (if a ≤ 103 then 2104 else 0) else 0)) else
              (if a ≤ 108 then (if a ≤ 107 then (if a ≤ 106 then 0 else 2025) else 0) else 0))) else
          (if a ≤ 121 then
            0 else
            (if a ≤ 127 then
              0 else
              (if a ≤ 130 then (if a ≤ 129 then 0 else 165) else 0)))) else
        (if a ≤ 154 then
          (if a ≤ 143 then
            (if a ≤ 138 then
              0 else
              (if a ≤ 141 then (if a ≤ 140 then (if a ≤ 139 then 1200 else 0) else 1183) else 0)) else
            (if a ≤ 149 then
              (if a ≤ 146 then (if a ≤ 145 then (if a ≤ 144 then 0 else 302) else 381) else (if a ≤ 148 then (if a ≤ 147 then 0 else 376) else 1119)) else
              (if a ≤ 152 then (if a ≤ 151 then (if a ≤ 150 then 204 else 1104) else 778) else 0))) else
          (if a ≤ 165 then
            (if a ≤ 160 then
              (if a ≤ 157 then (if a ≤ 156 then 0 else 1062) else 0) else
              (if a ≤ 163 then (if a ≤ 162 then 0 else 1023) else 0)) else
            (if a ≤ 171 then
              (if a ≤ 168 then (if a ≤ 167 then (if a ≤ 166 then 0 else 999) else 0) else 0) else
              (if a ≤ 174 then (if a ≤ 173 then (if a ≤ 172 then 2013 else 964) else 0) else 0)))))) else
    (if a ≤ 264 then
      (if a ≤ 220 then
        (if a ≤ 198 then
          (if a ≤ 187 then
            (if a ≤ 182 then
              (if a ≤ 179 then (if a ≤ 178 then (if a ≤ 177 then 942 else 0) else 932) else (if a ≤ 181 then (if a ≤ 180 then 0 else 921) else 0)) else
              (if a ≤ 185 then (if a ≤ 184 then (if a ≤ 183 then 911 else 0) else 279) else 0)) else
            (if a ≤ 193 then
              (if a ≤ 190 then 0 else (if a ≤ 192 then (if a ≤ 191 then 873 else 0) else 864)) else
              (if a ≤ 196 then (if a ≤ 195 then (if a ≤ 194 then 761 else 0) else 0) else (if a ≤ 197 then 847 else 0)))) else
          (if a ≤ 209 then
            (if a ≤ 204 then
              (if a ≤ 201 then (if a ≤ 200 then (if a ≤ 199 then 838 else 0) else 830) else (if a ≤ 203 then (if a ≤ 202 then 0 else 822) else 0)) else
              0) else
            (if a ≤ 215 then
              (if a ≤ 212 then (if a ≤ 211 then (if a ≤ 210 then 0 else 790) else 0) else (if a ≤ 214 then 0 else 776)) else
              0))) else
        (if a ≤ 242 then
          (if a ≤ 231 then
            (if a ≤ 226 then
              (if a ≤ 223 then (if a ≤ 222 then (if a ≤ 221 then 755 else 0) else 748) else (if a ≤ 225 then 0 else 738)) else
              (if a ≤ 229 then (if a ≤ 228 then (if a ≤ 227 then 735 else 0) else 728) else 0)) else
            (if a ≤ 237 then
              (if a ≤ 234 then (if a ≤ 233 then (if a ≤ 232 then 2156 else 2146) else 0) else (if a ≤ 236 then (if a ≤ 235 then 0 else 2119) else 0)) else
              (if a ≤ 240 then (if a ≤ 239 then (if a ≤ 238 then 0 else 2093) else 1042) else (if a ≤ 241 then 2075 else 0)))) else
          (if a ≤ 253 then
            (if a ≤ 248 then
              (if a ≤ 245 then (if a ≤ 244 then (if a ≤ 243 then 815 else 2050) else 0) else (if a ≤ 247 then (if a ≤ 246 then 1017 else 2025) else 2017)) else
              (if a ≤ 251 then (if a ≤ 250 then 0 else 1993) else (if a ≤ 252 then 993 else 1977))) else
            (if a ≤ 259 then
              (if a ≤ 256 then (if a ≤ 255 then (if a ≤ 254 then 1969 else 1119) else 1954) else (if a ≤ 258 then (if a ≤ 257 then 1946 else 0) else 1931)) else
              (if a ≤ 262 then (if a ≤ 261 then (if a ≤ 260 then 0 else 958) else 1909) else (if a ≤ 263 then 1902 else 0)))))) else
      (if a ≤ 308 then
        (if a ≤ 286 then
          (if a ≤ 275 then
            (if a ≤ 270 then
              (if a ≤ 267 then (if a ≤ 266 then 0 else 1766) else (if a ≤ 269 then (if a ≤ 268 then 1866 else 1859) else 0)) else
              (if a ≤ 273 then (if a ≤ 272 then (if a ≤ 271 then 1846 else 1839) else 0) else (if a ≤ 274 then 1825 else 0))) else
            (if a ≤ 281 then
              (if a ≤ 278 then (if a ≤ 277 then (if a ≤ 276 then 0 else 1806) else 1799) else (if a ≤ 280 then (if a ≤ 279 then 897 else 0) else 1780)) else
              (if a ≤ 284 then (if a ≤ 283 then (if a ≤ 282 then 0 else 1767) else 1761) else 0))) else
          (if a ≤ 297 then
            (if a ≤ 292 then
              (if a ≤ 289 then (if a ≤ 288 then (if a ≤ 287 then 1743 else 0) else 0) else (if a ≤ 291 then (if a ≤ 290 then 1725 else 1621) else 1713)) else
              (if a ≤ 295 then (if a ≤ 294 then (if a ≤ 293 then 1707 else 0) else 1695) else (if a ≤ 296 then 1690 else 842))) else
            (if a ≤ 303 then
              (if a ≤ 300 then (if a ≤ 299 then (if a ≤ 298 then 1678 else 0) else 1000) else (if a ≤ 302 then (if a ≤ 301 then 0 else 1656) else 0)) else
              (if a ≤ 306 then (if a ≤ 305 then (if a ≤ 304 then 0 else 1640) else 0) else (if a ≤ 307 then 1629 else 143))))) else
        (if a ≤ 330 then
          (if a ≤ 319 then
            (if a ≤ 314 then
              (if a ≤ 311 then (if a ≤ 310 then (if a ≤ 309 then 0 else 2689) else 1608) else (if a ≤ 313 then (if a ≤ 312 then 0 else 1598) else 1593)) else
              (if a ≤ 317 then (if a ≤ 316 then (if a ≤ 315 then 0 else 1583) else 1578) else 0)) else
            (if a ≤ 325 then
              (if a ≤ 322 then (if a ≤ 321 then (if a ≤ 320 then 1563 else 779) else 0) else 0) else
              (if a ≤ 328 then (if a ≤ 327 then (if a ≤ 326 then 1534 else 2753) else 1525) else 0))) else
          (if a ≤ 341 then
            (if a ≤ 336 then
              (if a ≤ 333 then (if a ≤ 332 then (if a ≤ 331 then 1511 else 1507) else 3377) else (if a ≤ 335 then (if a ≤ 334 then 1498 else 1493) else 0)) else
              (if a ≤ 339 then (if a ≤ 338 then (if a ≤ 337 then 1484 else 0) else 2655) else (if a ≤ 340 then 1471 else 1467))) else
            (if a ≤ 347 then
              (if a ≤ 344 then (if a ≤ 343 then (if a ≤ 342 then 1050 else 1458) else 1454) else (if a ≤ 346 then (if a ≤ 345 then 2899 else 2891) else 2882)) else
              (if a ≤ 350 then (if a ≤ 349 then (if a ≤ 348 then 2874 else 2866) else 2858) else (if a ≤ 351 then 2850 else 2841)))))))) else
  (if a ≤ 529 then
    (if a ≤ 441 then
      (if a ≤ 397 then
        (if a ≤ 375 then
          (if a ≤ 364 then
            (if a ≤ 358 then
              (if a ≤ 355 then (if a ≤ 354 then (if a ≤ 353 then 2833 else 2825) else 2817) else (if a ≤ 357 then (if a ≤ 356 then 2809 else 2802) else 2794)) else
              (if a ≤ 361 then (if a ≤ 360 then (if a ≤ 359 then 2786 else 2778) else 2771) else (if a ≤ 363 then (if a ≤ 362 then 2763 else 2755) else 2748))) else
            (if a ≤ 370 then
              (if a ≤ 367 then (if a ≤ 366 then (if a ≤ 365 then 2740 else 2733) else 2725) else (if a ≤ 369 then (if a ≤ 368 then 2718 else 2711) else 3325)) else
              (if a ≤ 373 then (if a ≤ 372 then (if a ≤ 371 then 2696 else 2689) else 2681) else (if a ≤ 374 then 3566 else 2667)))) else
          (if a ≤ 386 then
            (if a ≤ 381 then
              (if a ≤ 378 then (if a ≤ 377 then (if a ≤ 376 then 2660 else 2653) else 2646) else (if a ≤ 380 then (if a ≤ 379 then 2639 else 2632) else 2625)) else
              (if a ≤ 384 then (if a ≤ 383 then (if a ≤ 382 then 2618 else 2611) else 2605) else (if a ≤ 385 then 3230 else 2591))) else
            (if a ≤ 392 then
              (if a ≤ 389 then (if a ≤ 388 then (if a ≤ 387 then 2584 else 2578) else 2571) else (if a ≤ 391 then (if a ≤ 390 then 2565 else 2558) else 2849)) else
              (if a ≤ 395 then (if a ≤ 394 then (if a ≤ 393 then 2545 else 2539) else 2532) else (if a ≤ 396 then 2526 else 2519))))) else
        (if a ≤ 419 then
          (if a ≤ 408 then
            (if a ≤ 403 then
              (if a ≤ 400 then (if a ≤ 399 then (if a ≤ 398 then 2513 else 2507) else 2500) else (if a ≤ 402 then (if a ≤ 401 then 2494 else 2488) else 2482)) else
              (if a ≤ 406 then (if a ≤ 405 then (if a ≤ 404 then 2476 else 2470) else 2464) else (if a ≤ 407 then 2458 else 2451))) else
            (if a ≤ 414 then
              (if a ≤ 411 then (if a ≤ 410 then (if a ≤ 409 then 2445 else 5363) else 2434) else (if a ≤ 413 then (if a ≤ 412 then 2428 else 2422) else 3221)) else
              (if a ≤ 417 then (if a ≤ 416 then (if a ≤ 415 then 2410 else 2404) else 2399) else (if a ≤ 418 then 2393 else 2387)))) else
          (if a ≤ 430 then
            (if a ≤ 425 then
              (if a ≤ 422 then (if a ≤ 421 then (if a ≤ 420 then 3493 else 2376) else 2370) else (if a ≤ 424 then (if a ≤ 423 then 2365 else 2359) else 2353)) else
              (if a ≤ 428 then (if a ≤ 427 then (if a ≤ 426 then 3522 else 2342) else 2337) else (if a ≤ 429 then 3497 else 2326))) else
            (if a ≤ 436 then
              (if a ≤ 433 then (if a ≤ 432 then (if a ≤ 431 then 2321 else 3257) else 2310) else (if a ≤ 435 then (if a ≤ 434 then 2305 else 3148) else 2294)) else
              (if a ≤ 439 then (if a ≤ 438 then (if a ≤ 437 then 2289 else 3045) else 2278) else (if a ≤ 440 then 2273 else 3410)))))) else
      (if a ≤ 485 then
        (if a ≤ 463 then
          (if a ≤ 452 then
            (if a ≤ 447 then
              (if a ≤ 444 then (if a ≤ 443 then (if a ≤ 442 then 2263 else 2258) else 3004) else (if a ≤ 446 then (if a ≤ 445 then 2248 else 2243) else 2238)) else
              (if a ≤ 450 then (if a ≤ 449 then (if a ≤ 448 then 2302 else 2228) else 2963) else (if a ≤ 451 then 2218 else 2213))) else
            (if a ≤ 458 then
              (if a ≤ 455 then (if a ≤ 454 then (if a ≤ 453 then 2208 else 2203) else 3009) else (if a ≤ 457 then (if a ≤ 456 then 2512 else 2189) else 2184)) else
              (if a ≤ 461 then (if a ≤ 460 then (if a ≤ 459 then 2854 else 4348) else 2170) else (if a ≤ 462 then 4330 else 2160)))) else
          (if a ≤ 474 then
            (if a ≤ 469 then
              (if a ≤ 466 then (if a ≤ 465 then (if a ≤ 464 then 2156 else 2151) else 2146) else (if a ≤ 468 then (if a ≤ 467 then 2142 else 4274) else 2133)) else
              (if a ≤ 472 then (if a ≤ 471 then (if a ≤ 470 then 4915 else 2124) else 2119) else (if a ≤ 473 then 2115 else 5154))) else
            (if a ≤ 480 then
              (if a ≤ 477 then (if a ≤ 476 then (if a ≤ 475 then 2106 else 4202) else 2097) else (if a ≤ 479 then (if a ≤ 478 then 2093 else 2088) else 3125)) else
              (if a ≤ 483 then (if a ≤ 482 then (if a ≤ 481 then 2080 else 2075) else 2738) else (if a ≤ 484 then 4133 else 2062))))) else
        (if a ≤ 507 then
          (if a ≤ 496 then
            (if a ≤ 491 then
              (if a ≤ 488 then (if a ≤ 487 then (if a ≤ 486 then 3302 else 2054) else 2050) else (if a ≤ 490 then (if a ≤ 489 then 2045 else 4082) else 2037)) else
              (if a ≤ 494 then (if a ≤ 493 then (if a ≤ 492 then 3049 else 2029) else 2025) else (if a ≤ 495 then 4209 else 2017))) else
            (if a ≤ 502 then
              (if a ≤ 499 then (if a ≤ 498 then (if a ≤ 497 then 2013 else 4906) else 2005) else (if a ≤ 501 then (if a ≤ 500 then 4000 else 1997) else 1993)) else
              (if a ≤ 505 then (if a ≤ 504 then (if a ≤ 503 then 1989 else 2977) else 1981) else (if a ≤ 506 then 1977 else 2959)))) else
          (if a ≤ 518 then
            (if a ≤ 513 then
              (if a ≤ 510 then (if a ≤ 509 then (if a ≤ 508 then 1969 else 1965) else 3671) else (if a ≤ 512 then (if a ≤ 511 then 1957 else 1954) else 2924)) else
              (if a ≤ 516 then (if a ≤ 515 then (if a ≤ 514 then 1946 else 1942) else 3876) else (if a ≤ 517 then 1935 else 1931))) else
            (if a ≤ 524 then
              (if a ≤ 521 then (if a ≤ 520 then (if a ≤ 519 then 1927 else 4007) else 1920) else (if a ≤ 523 then (if a ≤ 522 then 2874 else 1913) else 1909)) else
              (if a ≤ 527 then (if a ≤ 526 then (if a ≤ 525 then 2858 else 1902) else 1898) else (if a ≤ 528 then 3788 else 1891))))))) else
    (if a ≤ 617 then
      (if a ≤ 573 then
        (if a ≤ 551 then
          (if a ≤ 540 then
            (if a ≤ 535 then
              (if a ≤ 532 then (if a ≤ 531 then (if a ≤ 530 then 3774 else 1884) else 3760) else (if a ≤ 534 then (if a ≤ 533 then 1877 else 2809) else 1870)) else
              (if a ≤ 538 then (if a ≤ 537 then (if a ≤ 536 then 1866 else 1863) else 1859) else (if a ≤ 539 then 2182 else 3704))) else
            (if a ≤ 546 then
              (if a ≤ 543 then (if a ≤ 542 then (if a ≤ 541 then 1849 else 1846) else 1842) else (if a ≤ 545 then (if a ≤ 544 then 1839 else 1835) else 3664)) else
              (if a ≤ 549 then (if a ≤ 548 then (if a ≤ 547 then 1829 else 1825) else 1822) else (if a ≤ 550 then 3637 else 1815)))) else
          (if a ≤ 562 then
            (if a ≤ 557 then
              (if a ≤ 554 then (if a ≤ 553 then (if a ≤ 552 then 4026 else 1809) else 1806) else (if a ≤ 556 then (if a ≤ 555 then 1802 else 1799) else 1796)) else
              (if a ≤ 560 then (if a ≤ 559 then (if a ≤ 558 then 2689 else 1789) else 3651) else (if a ≤ 561 then 1783 else 1780))) else
            (if a ≤ 568 then
              (if a ≤ 565 then (if a ≤ 564 then (if a ≤ 563 then 1777 else 3547) else 1770) else (if a ≤ 567 then (if a ≤ 566 then 1767 else 2675) else 1761)) else
              (if a ≤ 571 then (if a ≤ 570 then (if a ≤ 569 then 1758 else 4286) else 1752) else (if a ≤ 572 then 3497 else 1746))))) else
        (if a ≤ 595 then
          (if a ≤ 584 then
            (if a ≤ 579 then
              (if a ≤ 576 then (if a ≤ 575 then (if a ≤ 574 then 1743 else 1740) else 3688) else (if a ≤ 578 then (if a ≤ 577 then 1734 else 3461) else 1728)) else
              (if a ≤ 582 then (if a ≤ 581 then (if a ≤ 580 then 1725 else 1722) else 1817) else (if a ≤ 583 then 1716 else 1713))) else
            (if a ≤ 590 then
              (if a ≤ 587 then (if a ≤ 586 then (if a ≤ 585 then 2565 else 1707) else 1704) else (if a ≤ 589 then (if a ≤ 588 then 3402 else 1698) else 1695)) else
              (if a ≤ 593 then (if a ≤ 592 then (if a ≤ 591 then 1693 else 1690) else 1687) else (if a ≤ 594 then 2526 else 1681)))) else
          (if a ≤ 606 then
            (if a ≤ 601 then
              (if a ≤ 598 then (if a ≤ 597 then (if a ≤ 596 then 1678 else 1676) else 3345) else (if a ≤ 600 then (if a ≤ 599 then 1670 else 2500) else 1664)) else
              (if a ≤ 604 then (if a ≤ 603 then (if a ≤ 602 then 3323 else 1659) else 1656) else (if a ≤ 605 then 1653 else 3301))) else
            (if a ≤ 612 then
              (if a ≤ 609 then (if a ≤ 608 then (if a ≤ 607 then 1648 else 3290) else 1643) else (if a ≤ 611 then (if a ≤ 610 then 1640 else 1637) else 3683)) else
              (if a ≤ 615 then (if a ≤ 614 then (if a ≤ 613 then 1632 else 1629) else 1627) else (if a ≤ 616 then 3105 else 1621)))))) else
      (if a ≤ 661 then
        (if a ≤ 639 then
          (if a ≤ 628 then
            (if a ≤ 623 then
              (if a ≤ 620 then (if a ≤ 619 then (if a ≤ 618 then 3237 else 1616) else 1613) else (if a ≤ 622 then (if a ≤ 621 then 1611 else 1608) else 1606)) else
              (if a ≤ 626 then (if a ≤ 625 then (if a ≤ 624 then 3206 else 1600) else 1598) else (if a ≤ 627 then 2393 else 1593))) else
            (if a ≤ 634 then
              (if a ≤ 631 then (if a ≤ 630 then (if a ≤ 629 then 1590 else 3175) else 1585) else (if a ≤ 633 then (if a ≤ 632 then 1583 else 1580) else 1578)) else
              (if a ≤ 637 then (if a ≤ 636 then (if a ≤ 635 then 1575 else 4778) else 1570) else (if a ≤ 638 then 3135 else 1565)))) else
          (if a ≤ 650 then
            (if a ≤ 645 then
              (if a ≤ 642 then (if a ≤ 641 then (if a ≤ 640 then 1563 else 1561) else 2337) else (if a ≤ 644 then (if a ≤ 643 then 1556 else 3474) else 1551)) else
              (if a ≤ 648 then (if a ≤ 647 then (if a ≤ 646 then 3096 else 1546) else 3087) else (if a ≤ 649 then 1541 else 3077))) else
            (if a ≤ 656 then
              (if a ≤ 653 then (if a ≤ 652 then (if a ≤ 651 then 2330 else 1534) else 1532) else (if a ≤ 655 then (if a ≤ 654 then 2294 else 1527) else 1525)) else
              (if a ≤ 659 then (if a ≤ 658 then (if a ≤ 657 then 1523 else 3040) else 1518) else (if a ≤ 660 then 3182 else 1513))))) else
        (if a ≤ 683 then
          (if a ≤ 672 then
            (if a ≤ 667 then
              (if a ≤ 664 then (if a ≤ 663 then (if a ≤ 662 then 1511 else 1509) else 1507) else (if a ≤ 666 then (if a ≤ 665 then 1504 else 1502) else 1500)) else
              (if a ≤ 670 then (if a ≤ 669 then (if a ≤ 668 then 1498 else 1495) else 1493) else (if a ≤ 671 then 1491 else 2977))) else
            (if a ≤ 678 then
              (if a ≤ 675 then (if a ≤ 674 then (if a ≤ 673 then 1486 else 1484) else 1482) else (if a ≤ 677 then (if a ≤ 676 then 2959 else 1478) else 1475)) else
              (if a ≤ 681 then (if a ≤ 680 then (if a ≤ 679 then 1473 else 1471) else 1469) else (if a ≤ 682 then 1467 else 1465)))) else
          (if a ≤ 694 then
            (if a ≤ 689 then
              (if a ≤ 686 then (if a ≤ 685 then (if a ≤ 684 then 1875 else 1460) else 1458) else (if a ≤ 688 then (if a ≤ 687 then 1456 else 1454) else 1452)) else
              (if a ≤ 692 then (if a ≤ 691 then (if a ≤ 690 then 1450 else 1448) else 1446) else (if a ≤ 693 then 1444 else 1441))) else
            (if a ≤ 700 then
              (if a ≤ 697 then (if a ≤ 696 then (if a ≤ 695 then 1439 else 1437) else 1435) else (if a ≤ 699 then (if a ≤ 698 then 1433 else 1431) else 1429)) else
              (if a ≤ 703 then (if a ≤ 702 then (if a ≤ 701 then 1427 else 1425) else 1423) else (if a ≤ 704 then 1421 else 1419)))))))))
private theorem cert689 : BlockCertificate 689 705 1000000 weight689 := by decide +kernel
private theorem range689 : CheckedRange 689 705 := checked_range_of_weights weight689 cert689

theorem window_673_705 : CheckedRange 673 705 :=
  (adjacent_ranges range673 range689)

end Erdos542Packing
