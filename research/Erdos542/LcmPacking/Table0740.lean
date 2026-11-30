module
public import Blocks

public section
namespace Erdos542Packing
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def weight740 (a : ℕ) : ℕ :=
  (if a ≤ 378 then
  (if a ≤ 189 then
    (if a ≤ 94 then
      (if a ≤ 47 then
        (if a ≤ 23 then
          0 else
          (if a ≤ 35 then
            0 else
            (if a ≤ 41 then
              (if a ≤ 38 then 0 else (if a ≤ 40 then 0 else 1693)) else
              0))) else
        (if a ≤ 71 then
          (if a ≤ 59 then
            (if a ≤ 53 then
              0 else
              (if a ≤ 56 then 0 else (if a ≤ 58 then (if a ≤ 57 then 0 else 573) else 0))) else
            (if a ≤ 65 then
              0 else
              (if a ≤ 68 then 0 else (if a ≤ 70 then 0 else 1040)))) else
          (if a ≤ 83 then
            (if a ≤ 77 then
              (if a ≤ 74 then (if a ≤ 73 then (if a ≤ 72 then 0 else 1012) else 0) else 0) else
              0) else
            0))) else
      (if a ≤ 142 then
        (if a ≤ 118 then
          (if a ≤ 106 then
            (if a ≤ 100 then
              (if a ≤ 97 then (if a ≤ 96 then 0 else 761) else 0) else
              (if a ≤ 103 then (if a ≤ 102 then 0 else 717) else (if a ≤ 105 then 0 else 585))) else
            (if a ≤ 112 then
              (if a ≤ 109 then (if a ≤ 108 then (if a ≤ 107 then 2025 else 0) else 1988) else (if a ≤ 111 then (if a ≤ 110 then 0 else 1579) else 0)) else
              (if a ≤ 115 then (if a ≤ 114 then 0 else 49) else (if a ≤ 117 then (if a ≤ 116 then 0 else 39) else 0)))) else
          (if a ≤ 130 then
            0 else
            (if a ≤ 136 then
              0 else
              (if a ≤ 139 then 0 else (if a ≤ 141 then (if a ≤ 140 then 0 else 1842) else 0))))) else
        (if a ≤ 166 then
          (if a ≤ 154 then
            (if a ≤ 148 then
              0 else
              (if a ≤ 151 then (if a ≤ 150 then (if a ≤ 149 then 1119 else 48) else 1104) else (if a ≤ 153 then (if a ≤ 152 then 0 else 821) else 0))) else
            (if a ≤ 160 then
              (if a ≤ 157 then (if a ≤ 156 then 0 else 1062) else (if a ≤ 159 then (if a ≤ 158 then 935 else 1049) else 0)) else
              (if a ≤ 163 then (if a ≤ 162 then 0 else 1023) else 0))) else
          (if a ≤ 178 then
            (if a ≤ 172 then
              (if a ≤ 169 then (if a ≤ 168 then (if a ≤ 167 then 999 else 0) else 0) else (if a ≤ 171 then (if a ≤ 170 then 0 else 975) else 0)) else
              (if a ≤ 175 then (if a ≤ 174 then (if a ≤ 173 then 964 else 0) else 0) else (if a ≤ 177 then 0 else 830))) else
            (if a ≤ 184 then
              (if a ≤ 181 then (if a ≤ 180 then (if a ≤ 179 then 932 else 0) else 921) else (if a ≤ 183 then (if a ≤ 182 then 0 else 911) else 0)) else
              (if a ≤ 187 then 0 else (if a ≤ 188 then 0 else 314))))))) else
    (if a ≤ 284 then
      (if a ≤ 237 then
        (if a ≤ 213 then
          (if a ≤ 201 then
            (if a ≤ 195 then
              (if a ≤ 192 then (if a ≤ 191 then (if a ≤ 190 then 0 else 873) else 0) else (if a ≤ 194 then (if a ≤ 193 then 864 else 0) else 0)) else
              (if a ≤ 198 then (if a ≤ 197 then (if a ≤ 196 then 0 else 847) else 0) else (if a ≤ 200 then (if a ≤ 199 then 838 else 0) else 830))) else
            (if a ≤ 207 then
              (if a ≤ 204 then (if a ≤ 203 then (if a ≤ 202 then 731 else 822) else 0) else (if a ≤ 206 then (if a ≤ 205 then 68 else 0) else 0)) else
              (if a ≤ 210 then 0 else (if a ≤ 212 then (if a ≤ 211 then 790 else 0) else 783)))) else
          (if a ≤ 225 then
            (if a ≤ 219 then
              (if a ≤ 216 then 0 else (if a ≤ 218 then 0 else 762)) else
              (if a ≤ 222 then 0 else (if a ≤ 224 then (if a ≤ 223 then 748 else 149) else 0))) else
            (if a ≤ 231 then
              (if a ≤ 228 then (if a ≤ 227 then (if a ≤ 226 then 1918 else 735) else 0) else (if a ≤ 230 then (if a ≤ 229 then 728 else 1801) else 0)) else
              (if a ≤ 234 then (if a ≤ 233 then (if a ≤ 232 then 1020 else 716) else 0) else (if a ≤ 236 then (if a ≤ 235 then 710 else 0) else 583))))) else
        (if a ≤ 261 then
          (if a ≤ 249 then
            (if a ≤ 243 then
              (if a ≤ 240 then (if a ≤ 239 then (if a ≤ 238 then 0 else 698) else 0) else (if a ≤ 242 then (if a ≤ 241 then 692 else 1228) else 0)) else
              (if a ≤ 246 then (if a ≤ 245 then (if a ≤ 244 then 1769 else 0) else 0) else (if a ≤ 248 then (if a ≤ 247 then 2025 else 2017) else 0))) else
            (if a ≤ 255 then
              (if a ≤ 252 then (if a ≤ 251 then (if a ≤ 250 then 0 else 1993) else 0) else (if a ≤ 254 then (if a ≤ 253 then 1977 else 1969) else 981)) else
              (if a ≤ 258 then (if a ≤ 257 then (if a ≤ 256 then 1954 else 1946) else 0) else (if a ≤ 260 then (if a ≤ 259 then 0 else 1324) else 0)))) else
          (if a ≤ 273 then
            (if a ≤ 267 then
              (if a ≤ 264 then (if a ≤ 263 then (if a ≤ 262 then 1909 else 1902) else 0) else (if a ≤ 266 then (if a ≤ 265 then 428 else 1880) else 1766)) else
              (if a ≤ 270 then (if a ≤ 269 then (if a ≤ 268 then 1866 else 1859) else 189) else (if a ≤ 272 then (if a ≤ 271 then 1846 else 0) else 916))) else
            (if a ≤ 279 then
              (if a ≤ 276 then (if a ≤ 275 then (if a ≤ 274 then 1825 else 114) else 0) else (if a ≤ 278 then (if a ≤ 277 then 1806 else 1799) else 0)) else
              (if a ≤ 282 then (if a ≤ 281 then (if a ≤ 280 then 0 else 1780) else 887) else (if a ≤ 283 then 1767 else 1761)))))) else
      (if a ≤ 331 then
        (if a ≤ 308 then
          (if a ≤ 296 then
            (if a ≤ 290 then
              (if a ≤ 287 then (if a ≤ 286 then (if a ≤ 285 then 0 else 1084) else 0) else (if a ≤ 289 then 0 else 1725)) else
              (if a ≤ 293 then (if a ≤ 292 then (if a ≤ 291 then 860 else 1713) else 1707) else (if a ≤ 295 then 0 else 1690))) else
            (if a ≤ 302 then
              (if a ≤ 299 then (if a ≤ 298 then (if a ≤ 297 then 0 else 1678) else 1673) else (if a ≤ 301 then 0 else 1656)) else
              (if a ≤ 305 then (if a ≤ 304 then (if a ≤ 303 then 1556 else 0) else 0) else (if a ≤ 307 then (if a ≤ 306 then 0 else 1629) else 1065)))) else
          (if a ≤ 320 then
            (if a ≤ 314 then
              (if a ≤ 311 then (if a ≤ 310 then (if a ≤ 309 then 810 else 1613) else 1608) else (if a ≤ 313 then (if a ≤ 312 then 912 else 1598) else 1593)) else
              (if a ≤ 317 then (if a ≤ 316 then (if a ≤ 315 then 0 else 1583) else 1578) else (if a ≤ 319 then 0 else 2431))) else
            (if a ≤ 326 then
              (if a ≤ 323 then 0 else (if a ≤ 325 then (if a ≤ 324 then 0 else 1539) else 1534)) else
              (if a ≤ 329 then (if a ≤ 328 then (if a ≤ 327 then 0 else 1525) else 0) else (if a ≤ 330 then 0 else 1511))))) else
        (if a ≤ 355 then
          (if a ≤ 343 then
            (if a ≤ 337 then
              (if a ≤ 334 then (if a ≤ 333 then (if a ≤ 332 then 1507 else 0) else 1498) else (if a ≤ 336 then (if a ≤ 335 then 1493 else 893) else 1484)) else
              (if a ≤ 340 then (if a ≤ 339 then (if a ≤ 338 then 0 else 1475) else 1170) else (if a ≤ 342 then (if a ≤ 341 then 1467 else 0) else 1323))) else
            (if a ≤ 349 then
              (if a ≤ 346 then (if a ≤ 345 then (if a ≤ 344 then 1454 else 1484) else 1446) else (if a ≤ 348 then (if a ≤ 347 then 1441 else 0) else 1433)) else
              (if a ≤ 352 then 0 else (if a ≤ 354 then (if a ≤ 353 then 1417 else 0) else 1409)))) else
          (if a ≤ 367 then
            (if a ≤ 361 then
              (if a ≤ 358 then (if a ≤ 357 then (if a ≤ 356 then 1405 else 0) else 1397) else (if a ≤ 360 then (if a ≤ 359 then 1393 else 869) else 1386)) else
              (if a ≤ 364 then (if a ≤ 363 then (if a ≤ 362 then 1382 else 0) else 1374) else (if a ≤ 366 then (if a ≤ 365 then 1370 else 1367) else 1363))) else
            (if a ≤ 373 then
              (if a ≤ 370 then (if a ≤ 369 then 0 else 1352) else (if a ≤ 372 then (if a ≤ 371 then 2696 else 2689) else 2681)) else
              (if a ≤ 376 then (if a ≤ 375 then (if a ≤ 374 then 2674 else 2667) else 2660) else (if a ≤ 377 then 2653 else 2646)))))))) else
  (if a ≤ 567 then
    (if a ≤ 473 then
      (if a ≤ 426 then
        (if a ≤ 402 then
          (if a ≤ 390 then
            (if a ≤ 384 then
              (if a ≤ 381 then (if a ≤ 380 then (if a ≤ 379 then 2639 else 2632) else 2625) else (if a ≤ 383 then (if a ≤ 382 then 2618 else 2611) else 2605)) else
              (if a ≤ 387 then (if a ≤ 386 then (if a ≤ 385 then 2598 else 2591) else 2584) else (if a ≤ 389 then (if a ≤ 388 then 2578 else 2571) else 2565))) else
            (if a ≤ 396 then
              (if a ≤ 393 then (if a ≤ 392 then (if a ≤ 391 then 2558 else 2552) else 2545) else (if a ≤ 395 then (if a ≤ 394 then 2539 else 2532) else 2526)) else
              (if a ≤ 399 then (if a ≤ 398 then (if a ≤ 397 then 2519 else 2513) else 2507) else (if a ≤ 401 then (if a ≤ 400 then 2500 else 2494) else 2488)))) else
          (if a ≤ 414 then
            (if a ≤ 408 then
              (if a ≤ 405 then (if a ≤ 404 then (if a ≤ 403 then 2482 else 2476) else 2470) else (if a ≤ 407 then (if a ≤ 406 then 2464 else 2458) else 2451)) else
              (if a ≤ 411 then (if a ≤ 410 then (if a ≤ 409 then 2445 else 2440) else 2434) else (if a ≤ 413 then (if a ≤ 412 then 2428 else 2422) else 3221))) else
            (if a ≤ 420 then
              (if a ≤ 417 then (if a ≤ 416 then (if a ≤ 415 then 2410 else 2404) else 2399) else (if a ≤ 419 then (if a ≤ 418 then 2393 else 2387) else 2381)) else
              (if a ≤ 423 then (if a ≤ 422 then (if a ≤ 421 then 2376 else 2370) else 2365) else (if a ≤ 425 then (if a ≤ 424 then 2359 else 2353) else 2348))))) else
        (if a ≤ 450 then
          (if a ≤ 438 then
            (if a ≤ 432 then
              (if a ≤ 429 then (if a ≤ 428 then (if a ≤ 427 then 2342 else 2337) else 2332) else (if a ≤ 431 then (if a ≤ 430 then 2326 else 2321) else 2315)) else
              (if a ≤ 435 then (if a ≤ 434 then (if a ≤ 433 then 2310 else 2305) else 2299) else (if a ≤ 437 then (if a ≤ 436 then 2294 else 2289) else 2284))) else
            (if a ≤ 444 then
              (if a ≤ 441 then (if a ≤ 440 then (if a ≤ 439 then 2278 else 2273) else 2268) else (if a ≤ 443 then (if a ≤ 442 then 2263 else 2258) else 2253)) else
              (if a ≤ 447 then (if a ≤ 446 then (if a ≤ 445 then 2248 else 2243) else 2238) else (if a ≤ 449 then (if a ≤ 448 then 2233 else 2228) else 3286)))) else
          (if a ≤ 462 then
            (if a ≤ 456 then
              (if a ≤ 453 then (if a ≤ 452 then (if a ≤ 451 then 2218 else 2213) else 2208) else (if a ≤ 455 then (if a ≤ 454 then 2203 else 2198) else 3290)) else
              (if a ≤ 459 then (if a ≤ 458 then (if a ≤ 457 then 2189 else 2184) else 2179) else (if a ≤ 461 then (if a ≤ 460 then 2174 else 2170) else 2968))) else
            (if a ≤ 468 then
              (if a ≤ 465 then (if a ≤ 464 then (if a ≤ 463 then 2160 else 2156) else 3226) else (if a ≤ 467 then (if a ≤ 466 then 2146 else 2142) else 3096)) else
              (if a ≤ 471 then (if a ≤ 470 then (if a ≤ 469 then 2133 else 2128) else 2124) else (if a ≤ 472 then 2119 else 2115)))))) else
      (if a ≤ 520 then
        (if a ≤ 497 then
          (if a ≤ 485 then
            (if a ≤ 479 then
              (if a ≤ 476 then (if a ≤ 475 then (if a ≤ 474 then 2231 else 2106) else 2101) else (if a ≤ 478 then (if a ≤ 477 then 2097 else 2093) else 2088)) else
              (if a ≤ 482 then (if a ≤ 481 then (if a ≤ 480 then 2257 else 2080) else 2075) else (if a ≤ 484 then (if a ≤ 483 then 3106 else 2067) else 2062))) else
            (if a ≤ 491 then
              (if a ≤ 488 then (if a ≤ 487 then (if a ≤ 486 then 2744 else 2054) else 2050) else (if a ≤ 490 then (if a ≤ 489 then 2045 else 2302) else 2037)) else
              (if a ≤ 494 then (if a ≤ 493 then (if a ≤ 492 then 3049 else 2029) else 2025) else (if a ≤ 496 then (if a ≤ 495 then 2766 else 2017) else 2013)))) else
          (if a ≤ 509 then
            (if a ≤ 503 then
              (if a ≤ 500 then (if a ≤ 499 then (if a ≤ 498 then 4906 else 2005) else 4000) else (if a ≤ 502 then (if a ≤ 501 then 1997 else 1993) else 1989)) else
              (if a ≤ 506 then (if a ≤ 505 then (if a ≤ 504 then 3969 else 1981) else 1977) else (if a ≤ 508 then (if a ≤ 507 then 2959 else 1969) else 1965))) else
            (if a ≤ 515 then
              (if a ≤ 512 then (if a ≤ 511 then (if a ≤ 510 then 2942 else 1957) else 1954) else (if a ≤ 514 then (if a ≤ 513 then 1950 else 1946) else 1942)) else
              (if a ≤ 518 then (if a ≤ 517 then (if a ≤ 516 then 3876 else 1935) else 3862) else (if a ≤ 519 then 1927 else 2524))))) else
        (if a ≤ 544 then
          (if a ≤ 532 then
            (if a ≤ 526 then
              (if a ≤ 523 then (if a ≤ 522 then (if a ≤ 521 then 1920 else 3832) else 1913) else (if a ≤ 525 then (if a ≤ 524 then 1909 else 2858) else 1902)) else
              (if a ≤ 529 then (if a ≤ 528 then (if a ≤ 527 then 1898 else 3788) else 1891) else (if a ≤ 531 then (if a ≤ 530 then 3347 else 1884) else 1880))) else
            (if a ≤ 538 then
              (if a ≤ 535 then (if a ≤ 534 then (if a ≤ 533 then 1877 else 1980) else 1870) else (if a ≤ 537 then (if a ≤ 536 then 1866 else 1863) else 1859)) else
              (if a ≤ 541 then (if a ≤ 540 then (if a ≤ 539 then 2454 else 3516) else 1849) else (if a ≤ 543 then (if a ≤ 542 then 1846 else 1842) else 3677)))) else
          (if a ≤ 556 then
            (if a ≤ 550 then
              (if a ≤ 547 then (if a ≤ 546 then (if a ≤ 545 then 1835 else 2748) else 1829) else (if a ≤ 549 then (if a ≤ 548 then 1825 else 1822) else 3524)) else
              (if a ≤ 553 then (if a ≤ 552 then (if a ≤ 551 then 1815 else 3624) else 1809) else (if a ≤ 555 then (if a ≤ 554 then 1806 else 2703) else 1799))) else
            (if a ≤ 562 then
              (if a ≤ 559 then (if a ≤ 558 then (if a ≤ 557 then 1796 else 3585) else 1789) else (if a ≤ 561 then (if a ≤ 560 then 3572 else 2674) else 1780)) else
              (if a ≤ 565 then (if a ≤ 564 then (if a ≤ 563 then 1777 else 2660) else 1770) else (if a ≤ 566 then 1767 else 2332))))))) else
    (if a ≤ 662 then
      (if a ≤ 615 then
        (if a ≤ 591 then
          (if a ≤ 579 then
            (if a ≤ 573 then
              (if a ≤ 570 then (if a ≤ 569 then (if a ≤ 568 then 1761 else 1758) else 4286) else (if a ≤ 572 then (if a ≤ 571 then 1752 else 2414) else 1746)) else
              (if a ≤ 576 then (if a ≤ 575 then (if a ≤ 574 then 3485 else 1740) else 3473) else (if a ≤ 578 then (if a ≤ 577 then 1734 else 3461) else 1728))) else
            (if a ≤ 585 then
              (if a ≤ 582 then (if a ≤ 581 then (if a ≤ 580 then 1725 else 1722) else 2578) else (if a ≤ 584 then (if a ≤ 583 then 1716 else 1713) else 2565)) else
              (if a ≤ 588 then (if a ≤ 587 then (if a ≤ 586 then 1707 else 1704) else 3759) else (if a ≤ 590 then (if a ≤ 589 then 1698 else 3390) else 1693)))) else
          (if a ≤ 603 then
            (if a ≤ 597 then
              (if a ≤ 594 then (if a ≤ 593 then (if a ≤ 592 then 1690 else 1687) else 3368) else (if a ≤ 596 then (if a ≤ 595 then 3502 else 1678) else 1676)) else
              (if a ≤ 600 then (if a ≤ 599 then (if a ≤ 598 then 1673 else 1670) else 3334) else (if a ≤ 602 then (if a ≤ 601 then 1664 else 3967) else 1659))) else
            (if a ≤ 609 then
              (if a ≤ 606 then (if a ≤ 605 then (if a ≤ 604 then 1656 else 2217) else 1745) else (if a ≤ 608 then (if a ≤ 607 then 1648 else 3290) else 1643)) else
              (if a ≤ 612 then (if a ≤ 611 then (if a ≤ 610 then 3279 else 1637) else 3537) else (if a ≤ 614 then (if a ≤ 613 then 1632 else 1629) else 2372))))) else
        (if a ≤ 639 then
          (if a ≤ 627 then
            (if a ≤ 621 then
              (if a ≤ 618 then (if a ≤ 617 then (if a ≤ 616 then 2463 else 1621) else 2428) else (if a ≤ 620 then (if a ≤ 619 then 1616 else 1613) else 1611)) else
              (if a ≤ 624 then (if a ≤ 623 then (if a ≤ 622 then 1608 else 1606) else 2404) else (if a ≤ 626 then (if a ≤ 625 then 1600 else 1598) else 2393))) else
            (if a ≤ 633 then
              (if a ≤ 630 then (if a ≤ 629 then (if a ≤ 628 then 1593 else 1590) else 3175) else (if a ≤ 632 then (if a ≤ 631 then 1585 else 1583) else 1580)) else
              (if a ≤ 636 then (if a ≤ 635 then (if a ≤ 634 then 1578 else 1575) else 3145) else (if a ≤ 638 then (if a ≤ 637 then 2381 else 3135) else 1565)))) else
          (if a ≤ 651 then
            (if a ≤ 645 then
              (if a ≤ 642 then (if a ≤ 641 then (if a ≤ 640 then 1563 else 1561) else 3116) else (if a ≤ 644 then (if a ≤ 643 then 1556 else 3106) else 2326)) else
              (if a ≤ 648 then (if a ≤ 647 then (if a ≤ 646 then 3096 else 1546) else 3430) else (if a ≤ 650 then (if a ≤ 649 then 1541 else 1539) else 2786))) else
            (if a ≤ 657 then
              (if a ≤ 654 then (if a ≤ 653 then (if a ≤ 652 then 1534 else 1532) else 3059) else (if a ≤ 656 then (if a ≤ 655 then 1527 else 1525) else 1523)) else
              (if a ≤ 660 then (if a ≤ 659 then (if a ≤ 658 then 3040 else 1518) else 3295) else (if a ≤ 661 then 1513 else 1511)))))) else
      (if a ≤ 709 then
        (if a ≤ 686 then
          (if a ≤ 674 then
            (if a ≤ 668 then
              (if a ≤ 665 then (if a ≤ 664 then (if a ≤ 663 then 2263 else 1507) else 1504) else (if a ≤ 667 then (if a ≤ 666 then 3004 else 1500) else 1498)) else
              (if a ≤ 671 then (if a ≤ 670 then (if a ≤ 669 then 1495 else 1493) else 1491) else (if a ≤ 673 then (if a ≤ 672 then 2084 else 1486) else 1484))) else
            (if a ≤ 680 then
              (if a ≤ 677 then (if a ≤ 676 then (if a ≤ 675 then 1482 else 2959) else 1478) else (if a ≤ 679 then (if a ≤ 678 then 1475 else 1473) else 1772)) else
              (if a ≤ 683 then (if a ≤ 682 then (if a ≤ 681 then 1469 else 1467) else 1465) else (if a ≤ 685 then (if a ≤ 684 then 2924 else 1460) else 1594)))) else
          (if a ≤ 698 then
            (if a ≤ 692 then
              (if a ≤ 689 then (if a ≤ 688 then (if a ≤ 687 then 1456 else 1454) else 1452) else (if a ≤ 691 then (if a ≤ 690 then 1450 else 1448) else 1446)) else
              (if a ≤ 695 then (if a ≤ 694 then (if a ≤ 693 then 1444 else 1441) else 1439) else (if a ≤ 697 then (if a ≤ 696 then 3722 else 1435) else 1433))) else
            (if a ≤ 704 then
              (if a ≤ 701 then (if a ≤ 700 then (if a ≤ 699 then 1431 else 2858) else 1427) else (if a ≤ 703 then (if a ≤ 702 then 2850 else 1423) else 2841)) else
              (if a ≤ 707 then (if a ≤ 706 then (if a ≤ 705 then 1419 else 1417) else 1415) else (if a ≤ 708 then 5596 else 1411))))) else
        (if a ≤ 733 then
          (if a ≤ 721 then
            (if a ≤ 715 then
              (if a ≤ 712 then (if a ≤ 711 then (if a ≤ 710 then 1409 else 1407) else 1405) else (if a ≤ 714 then (if a ≤ 713 then 1403 else 2802) else 1399)) else
              (if a ≤ 718 then (if a ≤ 717 then (if a ≤ 716 then 1397 else 1395) else 1393) else (if a ≤ 720 then (if a ≤ 719 then 1391 else 1910) else 1387))) else
            (if a ≤ 727 then
              (if a ≤ 724 then (if a ≤ 723 then (if a ≤ 722 then 1386 else 1384) else 1382) else (if a ≤ 726 then (if a ≤ 725 then 1380 else 2755) else 1376)) else
              (if a ≤ 730 then (if a ≤ 729 then (if a ≤ 728 then 1374 else 1372) else 1370) else (if a ≤ 732 then (if a ≤ 731 then 1368 else 1367) else 1365)))) else
          (if a ≤ 745 then
            (if a ≤ 739 then
              (if a ≤ 736 then (if a ≤ 735 then (if a ≤ 734 then 1363 else 1781) else 2718) else (if a ≤ 738 then (if a ≤ 737 then 1357 else 2711) else 1354)) else
              (if a ≤ 742 then (if a ≤ 741 then (if a ≤ 740 then 1352 else 1350) else 1348) else (if a ≤ 744 then (if a ≤ 743 then 1346 else 1345) else 1343))) else
            (if a ≤ 751 then
              (if a ≤ 748 then (if a ≤ 747 then (if a ≤ 746 then 1341 else 1339) else 1337) else (if a ≤ 750 then (if a ≤ 749 then 1336 else 1334) else 1332)) else
              (if a ≤ 754 then (if a ≤ 753 then (if a ≤ 752 then 1330 else 1329) else 1327) else (if a ≤ 755 then 1325 else 1323)))))))))
private theorem cert740 : BlockCertificate 740 756 1000000 weight740 := by decide +kernel
private theorem range740 : CheckedRange 740 756 := checked_range_of_weights weight740 cert740

private def weight757 (a : ℕ) : ℕ :=
  (if a ≤ 385 then
  (if a ≤ 192 then
    (if a ≤ 96 then
      (if a ≤ 48 then
        0 else
        (if a ≤ 72 then
          (if a ≤ 60 then
            0 else
            (if a ≤ 66 then
              (if a ≤ 63 then (if a ≤ 62 then (if a ≤ 61 then 1769 else 0) else 0) else 0) else
              (if a ≤ 69 then 0 else (if a ≤ 71 then (if a ≤ 70 then 0 else 1040) else 0)))) else
          (if a ≤ 84 then
            (if a ≤ 78 then
              (if a ≤ 75 then (if a ≤ 74 then (if a ≤ 73 then 1012 else 0) else 0) else 0) else
              0) else
            (if a ≤ 90 then
              0 else
              (if a ≤ 93 then 0 else (if a ≤ 95 then (if a ≤ 94 then 0 else 777) else 0)))))) else
      (if a ≤ 144 then
        (if a ≤ 120 then
          (if a ≤ 108 then
            (if a ≤ 102 then
              (if a ≤ 99 then 0 else (if a ≤ 101 then (if a ≤ 100 then 0 else 731) else 0)) else
              (if a ≤ 105 then 0 else (if a ≤ 107 then (if a ≤ 106 then 0 else 690) else 0))) else
            (if a ≤ 114 then
              (if a ≤ 111 then (if a ≤ 110 then (if a ≤ 109 then 1988 else 0) else 1579) else 0) else
              (if a ≤ 117 then (if a ≤ 116 then (if a ≤ 115 then 1048 else 0) else 0) else (if a ≤ 119 then (if a ≤ 118 then 1123 else 0) else 0)))) else
          0) else
        (if a ≤ 168 then
          (if a ≤ 156 then
            (if a ≤ 150 then
              0 else
              (if a ≤ 153 then 0 else (if a ≤ 155 then (if a ≤ 154 then 0 else 941) else 0))) else
            (if a ≤ 162 then
              (if a ≤ 159 then (if a ≤ 158 then (if a ≤ 157 then 1062 else 935) else 0) else (if a ≤ 161 then (if a ≤ 160 then 903 else 0) else 343)) else
              (if a ≤ 165 then (if a ≤ 164 then (if a ≤ 163 then 1023 else 0) else 0) else (if a ≤ 167 then (if a ≤ 166 then 890 else 999) else 0)))) else
          (if a ≤ 180 then
            (if a ≤ 174 then
              (if a ≤ 171 then (if a ≤ 170 then (if a ≤ 169 then 987 else 0) else 0) else (if a ≤ 173 then (if a ≤ 172 then 0 else 964) else 0)) else
              (if a ≤ 177 then (if a ≤ 176 then 0 else 942) else (if a ≤ 179 then (if a ≤ 178 then 830 else 932) else 0))) else
            (if a ≤ 186 then
              (if a ≤ 183 then (if a ≤ 182 then (if a ≤ 181 then 921 else 0) else 0) else (if a ≤ 185 then 0 else 2498)) else
              (if a ≤ 189 then 0 else (if a ≤ 191 then (if a ≤ 190 then 0 else 873) else 0))))))) else
    (if a ≤ 289 then
      (if a ≤ 241 then
        (if a ≤ 217 then
          (if a ≤ 205 then
            (if a ≤ 199 then
              (if a ≤ 196 then (if a ≤ 194 then (if a ≤ 193 then 864 else 0) else 0) else (if a ≤ 198 then (if a ≤ 197 then 847 else 0) else 838)) else
              (if a ≤ 202 then (if a ≤ 201 then (if a ≤ 200 then 0 else 830) else 0) else (if a ≤ 204 then 0 else 814))) else
            (if a ≤ 211 then
              (if a ≤ 208 then (if a ≤ 207 then (if a ≤ 206 then 0 else 806) else 0) else (if a ≤ 210 then 0 else 790)) else
              (if a ≤ 214 then (if a ≤ 213 then (if a ≤ 212 then 0 else 783) else 0) else (if a ≤ 216 then (if a ≤ 215 then 1420 else 0) else 0)))) else
          (if a ≤ 229 then
            (if a ≤ 223 then
              (if a ≤ 220 then (if a ≤ 219 then (if a ≤ 218 then 0 else 762) else 0) else (if a ≤ 222 then (if a ≤ 221 then 755 else 0) else 748)) else
              (if a ≤ 226 then (if a ≤ 225 then 0 else 1918) else (if a ≤ 228 then (if a ≤ 227 then 735 else 0) else 728))) else
            (if a ≤ 235 then
              (if a ≤ 232 then (if a ≤ 231 then 0 else 719) else (if a ≤ 234 then (if a ≤ 233 then 716 else 0) else 0)) else
              (if a ≤ 238 then (if a ≤ 237 then (if a ≤ 236 then 707 else 583) else 0) else (if a ≤ 240 then (if a ≤ 239 then 698 else 0) else 692))))) else
        (if a ≤ 265 then
          (if a ≤ 253 then
            (if a ≤ 247 then
              0 else
              (if a ≤ 250 then 0 else (if a ≤ 252 then (if a ≤ 251 then 665 else 0) else 1977))) else
            (if a ≤ 259 then
              (if a ≤ 256 then (if a ≤ 255 then (if a ≤ 254 then 1969 else 0) else 1954) else (if a ≤ 258 then (if a ≤ 257 then 1946 else 969) else 1931)) else
              (if a ≤ 262 then (if a ≤ 261 then (if a ≤ 260 then 1023 else 0) else 1909) else (if a ≤ 264 then (if a ≤ 263 then 1902 else 0) else 1887)))) else
          (if a ≤ 277 then
            (if a ≤ 271 then
              (if a ≤ 268 then (if a ≤ 267 then (if a ≤ 266 then 1857 else 1766) else 1866) else (if a ≤ 270 then (if a ≤ 269 then 1859 else 0) else 1846)) else
              (if a ≤ 274 then (if a ≤ 273 then (if a ≤ 272 then 1839 else 916) else 1825) else (if a ≤ 276 then 0 else 1806))) else
            (if a ≤ 283 then
              (if a ≤ 280 then (if a ≤ 279 then (if a ≤ 278 then 1799 else 1788) else 0) else (if a ≤ 282 then (if a ≤ 281 then 1780 else 0) else 1767)) else
              (if a ≤ 286 then (if a ≤ 285 then (if a ≤ 284 then 1761 else 878) else 0) else (if a ≤ 288 then (if a ≤ 287 then 1743 else 0) else 1731)))))) else
      (if a ≤ 337 then
        (if a ≤ 313 then
          (if a ≤ 301 then
            (if a ≤ 295 then
              (if a ≤ 292 then (if a ≤ 291 then (if a ≤ 290 then 1424 else 0) else 1713) else (if a ≤ 294 then (if a ≤ 293 then 1707 else 0) else 0)) else
              (if a ≤ 298 then (if a ≤ 297 then (if a ≤ 296 then 1690 else 842) else 1678) else (if a ≤ 300 then 0 else 803))) else
            (if a ≤ 307 then
              (if a ≤ 304 then (if a ≤ 303 then (if a ≤ 302 then 1656 else 826) else 2693) else (if a ≤ 306 then (if a ≤ 305 then 0 else 1907) else 1629)) else
              (if a ≤ 310 then (if a ≤ 309 then (if a ≤ 308 then 785 else 0) else 0) else (if a ≤ 312 then (if a ≤ 311 then 1608 else 0) else 1598)))) else
          (if a ≤ 325 then
            (if a ≤ 319 then
              (if a ≤ 316 then (if a ≤ 315 then (if a ≤ 314 then 1593 else 630) else 1583) else (if a ≤ 318 then (if a ≤ 317 then 1578 else 1835) else 0)) else
              (if a ≤ 322 then (if a ≤ 321 then (if a ≤ 320 then 1563 else 0) else 1553) else (if a ≤ 324 then (if a ≤ 323 then 1548 else 590) else 0))) else
            (if a ≤ 331 then
              (if a ≤ 328 then (if a ≤ 327 then (if a ≤ 326 then 1534 else 0) else 1525) else (if a ≤ 330 then (if a ≤ 329 then 2576 else 0) else 1511)) else
              (if a ≤ 334 then (if a ≤ 333 then (if a ≤ 332 then 1507 else 0) else 1498) else (if a ≤ 336 then (if a ≤ 335 then 1493 else 893) else 1484))))) else
        (if a ≤ 361 then
          (if a ≤ 349 then
            (if a ≤ 343 then
              (if a ≤ 340 then (if a ≤ 339 then 0 else 1471) else (if a ≤ 342 then (if a ≤ 341 then 1467 else 0) else 1385)) else
              (if a ≤ 346 then (if a ≤ 345 then (if a ≤ 344 then 1454 else 0) else 1446) else (if a ≤ 348 then (if a ≤ 347 then 1441 else 2286) else 1433))) else
            (if a ≤ 355 then
              (if a ≤ 352 then (if a ≤ 351 then (if a ≤ 350 then 1429 else 1425) else 1421) else (if a ≤ 354 then (if a ≤ 353 then 1417 else 1413) else 1409)) else
              (if a ≤ 358 then (if a ≤ 357 then (if a ≤ 356 then 1405 else 0) else 1397) else (if a ≤ 360 then (if a ≤ 359 then 1393 else 0) else 1386)))) else
          (if a ≤ 373 then
            (if a ≤ 367 then
              (if a ≤ 364 then (if a ≤ 363 then (if a ≤ 362 then 1382 else 0) else 1374) else (if a ≤ 366 then (if a ≤ 365 then 1370 else 0) else 1363)) else
              (if a ≤ 370 then (if a ≤ 369 then (if a ≤ 368 then 0 else 1356) else 1879) else (if a ≤ 372 then 0 else 1341))) else
            (if a ≤ 379 then
              (if a ≤ 376 then (if a ≤ 375 then (if a ≤ 374 then 1337 else 1366) else 1330) else (if a ≤ 378 then (if a ≤ 377 then 1327 else 0) else 2639)) else
              (if a ≤ 382 then (if a ≤ 381 then (if a ≤ 380 then 2632 else 2625) else 2618) else (if a ≤ 384 then (if a ≤ 383 then 2611 else 2605) else 2598)))))))) else
  (if a ≤ 578 then
    (if a ≤ 482 then
      (if a ≤ 434 then
        (if a ≤ 410 then
          (if a ≤ 398 then
            (if a ≤ 392 then
              (if a ≤ 389 then (if a ≤ 387 then (if a ≤ 386 then 2591 else 2584) else (if a ≤ 388 then 2578 else 2571)) else (if a ≤ 391 then (if a ≤ 390 then 2565 else 2558) else 2552)) else
              (if a ≤ 395 then (if a ≤ 394 then (if a ≤ 393 then 2545 else 2539) else 2532) else (if a ≤ 397 then (if a ≤ 396 then 2526 else 2519) else 2513))) else
            (if a ≤ 404 then
              (if a ≤ 401 then (if a ≤ 400 then (if a ≤ 399 then 2507 else 2500) else 2494) else (if a ≤ 403 then (if a ≤ 402 then 2488 else 2482) else 2476)) else
              (if a ≤ 407 then (if a ≤ 406 then (if a ≤ 405 then 2470 else 4158) else 2458) else (if a ≤ 409 then (if a ≤ 408 then 2451 else 2445) else 2440)))) else
          (if a ≤ 422 then
            (if a ≤ 416 then
              (if a ≤ 413 then (if a ≤ 412 then (if a ≤ 411 then 2434 else 2428) else 2422) else (if a ≤ 415 then (if a ≤ 414 then 2416 else 2410) else 2404)) else
              (if a ≤ 419 then (if a ≤ 418 then (if a ≤ 417 then 2399 else 2393) else 2387) else (if a ≤ 421 then (if a ≤ 420 then 2381 else 2376) else 2370))) else
            (if a ≤ 428 then
              (if a ≤ 425 then (if a ≤ 424 then (if a ≤ 423 then 2365 else 2359) else 2353) else (if a ≤ 427 then (if a ≤ 426 then 2348 else 2342) else 2337)) else
              (if a ≤ 431 then (if a ≤ 430 then (if a ≤ 429 then 2332 else 2326) else 2321) else (if a ≤ 433 then (if a ≤ 432 then 2315 else 2310) else 2305))))) else
        (if a ≤ 458 then
          (if a ≤ 446 then
            (if a ≤ 440 then
              (if a ≤ 437 then (if a ≤ 436 then (if a ≤ 435 then 2299 else 2294) else 2289) else (if a ≤ 439 then (if a ≤ 438 then 2284 else 2278) else 2273)) else
              (if a ≤ 443 then (if a ≤ 442 then (if a ≤ 441 then 2777 else 2263) else 2258) else (if a ≤ 445 then (if a ≤ 444 then 2253 else 2248) else 2243))) else
            (if a ≤ 452 then
              (if a ≤ 449 then (if a ≤ 448 then (if a ≤ 447 then 2238 else 2233) else 2228) else (if a ≤ 451 then (if a ≤ 450 then 2963 else 2218) else 2213)) else
              (if a ≤ 455 then (if a ≤ 454 then (if a ≤ 453 then 2208 else 2203) else 2198) else (if a ≤ 457 then (if a ≤ 456 then 2242 else 2189) else 2184)))) else
          (if a ≤ 470 then
            (if a ≤ 464 then
              (if a ≤ 461 then (if a ≤ 460 then (if a ≤ 459 then 2179 else 2977) else 2170) else (if a ≤ 463 then (if a ≤ 462 then 3247 else 2160) else 2156)) else
              (if a ≤ 467 then (if a ≤ 466 then (if a ≤ 465 then 2151 else 2146) else 2142) else (if a ≤ 469 then (if a ≤ 468 then 3206 else 2133) else 2128))) else
            (if a ≤ 476 then
              (if a ≤ 473 then (if a ≤ 472 then (if a ≤ 471 then 2124 else 2119) else 2115) else (if a ≤ 475 then (if a ≤ 474 then 2231 else 2106) else 2101)) else
              (if a ≤ 479 then (if a ≤ 478 then (if a ≤ 477 then 2097 else 2093) else 2088) else (if a ≤ 481 then (if a ≤ 480 then 2223 else 2080) else 2075)))))) else
      (if a ≤ 530 then
        (if a ≤ 506 then
          (if a ≤ 494 then
            (if a ≤ 488 then
              (if a ≤ 485 then (if a ≤ 484 then (if a ≤ 483 then 3106 else 2067) else 2062) else (if a ≤ 487 then (if a ≤ 486 then 2744 else 2054) else 2050)) else
              (if a ≤ 491 then (if a ≤ 490 then (if a ≤ 489 then 2045 else 2722) else 2037) else (if a ≤ 493 then (if a ≤ 492 then 4741 else 2029) else 2025))) else
            (if a ≤ 500 then
              (if a ≤ 497 then (if a ≤ 496 then (if a ≤ 495 then 2879 else 2017) else 2013) else (if a ≤ 499 then (if a ≤ 498 then 2678 else 2005) else 3702)) else
              (if a ≤ 503 then (if a ≤ 502 then (if a ≤ 501 then 1997 else 1993) else 1989) else (if a ≤ 505 then (if a ≤ 504 then 2828 else 1981) else 1977)))) else
          (if a ≤ 518 then
            (if a ≤ 512 then
              (if a ≤ 509 then (if a ≤ 508 then (if a ≤ 507 then 1973 else 1969) else 1965) else (if a ≤ 511 then (if a ≤ 510 then 3922 else 1957) else 1954)) else
              (if a ≤ 515 then (if a ≤ 514 then (if a ≤ 513 then 1950 else 1946) else 1942) else (if a ≤ 517 then (if a ≤ 516 then 2907 else 1935) else 1931))) else
            (if a ≤ 524 then
              (if a ≤ 521 then (if a ≤ 520 then (if a ≤ 519 then 1927 else 2825) else 1920) else (if a ≤ 523 then (if a ≤ 522 then 3832 else 1913) else 1909)) else
              (if a ≤ 527 then (if a ≤ 526 then (if a ≤ 525 then 2858 else 1902) else 1898) else (if a ≤ 529 then (if a ≤ 528 then 3788 else 1891) else 1887))))) else
        (if a ≤ 554 then
          (if a ≤ 542 then
            (if a ≤ 536 then
              (if a ≤ 533 then (if a ≤ 532 then (if a ≤ 531 then 1884 else 1904) else 1877) else (if a ≤ 535 then (if a ≤ 534 then 1980 else 1870) else 1866)) else
              (if a ≤ 539 then (if a ≤ 538 then (if a ≤ 537 then 1863 else 1859) else 2302) else (if a ≤ 541 then (if a ≤ 540 then 3704 else 1849) else 1846))) else
            (if a ≤ 548 then
              (if a ≤ 545 then (if a ≤ 544 then (if a ≤ 543 then 1842 else 1839) else 1835) else (if a ≤ 547 then (if a ≤ 546 then 2748 else 1829) else 1825)) else
              (if a ≤ 551 then (if a ≤ 550 then (if a ≤ 549 then 1822 else 3637) else 1815) else (if a ≤ 553 then (if a ≤ 552 then 3624 else 1809) else 1806)))) else
          (if a ≤ 566 then
            (if a ≤ 560 then
              (if a ≤ 557 then (if a ≤ 556 then (if a ≤ 555 then 2176 else 1799) else 1796) else (if a ≤ 559 then (if a ≤ 558 then 1797 else 1789) else 3572)) else
              (if a ≤ 563 then (if a ≤ 562 then (if a ≤ 561 then 2674 else 1780) else 1777) else (if a ≤ 565 then (if a ≤ 564 then 4332 else 1770) else 1767))) else
            (if a ≤ 572 then
              (if a ≤ 569 then (if a ≤ 568 then (if a ≤ 567 then 2646 else 1761) else 1758) else (if a ≤ 571 then (if a ≤ 570 then 2632 else 1752) else 3497)) else
              (if a ≤ 575 then (if a ≤ 574 then (if a ≤ 573 then 1746 else 1743) else 1740) else (if a ≤ 577 then (if a ≤ 576 then 3473 else 1734) else 1731))))))) else
    (if a ≤ 675 then
      (if a ≤ 627 then
        (if a ≤ 603 then
          (if a ≤ 591 then
            (if a ≤ 585 then
              (if a ≤ 582 then (if a ≤ 580 then (if a ≤ 579 then 1728 else 2026) else (if a ≤ 581 then 1722 else 4198)) else (if a ≤ 584 then (if a ≤ 583 then 1716 else 1713) else 2565)) else
              (if a ≤ 588 then (if a ≤ 587 then (if a ≤ 586 then 1707 else 1704) else 3402) else (if a ≤ 590 then (if a ≤ 589 then 1698 else 3390) else 1693))) else
            (if a ≤ 597 then
              (if a ≤ 594 then (if a ≤ 593 then (if a ≤ 592 then 1690 else 1687) else 2526) else (if a ≤ 596 then (if a ≤ 595 then 3140 else 1678) else 1676)) else
              (if a ≤ 600 then (if a ≤ 599 then (if a ≤ 598 then 3345 else 1670) else 3334) else (if a ≤ 602 then (if a ≤ 601 then 1664 else 2520) else 1659)))) else
          (if a ≤ 615 then
            (if a ≤ 609 then
              (if a ≤ 606 then (if a ≤ 605 then (if a ≤ 604 then 1656 else 3444) else 2476) else (if a ≤ 608 then (if a ≤ 607 then 1648 else 1645) else 1643)) else
              (if a ≤ 612 then (if a ≤ 611 then (if a ≤ 610 then 3279 else 1637) else 2451) else (if a ≤ 614 then (if a ≤ 613 then 1632 else 1629) else 1627))) else
            (if a ≤ 621 then
              (if a ≤ 618 then (if a ≤ 617 then (if a ≤ 616 then 2463 else 1621) else 3953) else (if a ≤ 620 then (if a ≤ 619 then 1616 else 3361) else 1611)) else
              (if a ≤ 624 then (if a ≤ 623 then (if a ≤ 622 then 1608 else 1606) else 3206) else (if a ≤ 626 then (if a ≤ 625 then 1600 else 1598) else 2393))))) else
        (if a ≤ 651 then
          (if a ≤ 639 then
            (if a ≤ 633 then
              (if a ≤ 630 then (if a ≤ 629 then (if a ≤ 628 then 1593 else 1590) else 2756) else (if a ≤ 632 then (if a ≤ 631 then 1585 else 1583) else 1580)) else
              (if a ≤ 636 then (if a ≤ 635 then (if a ≤ 634 then 1578 else 1575) else 2359) else (if a ≤ 638 then (if a ≤ 637 then 2381 else 3135) else 1565))) else
            (if a ≤ 645 then
              (if a ≤ 642 then (if a ≤ 641 then (if a ≤ 640 then 1563 else 1561) else 3116) else (if a ≤ 644 then (if a ≤ 643 then 1556 else 1553) else 1551)) else
              (if a ≤ 648 then (if a ≤ 647 then (if a ≤ 646 then 1548 else 1546) else 2497) else (if a ≤ 650 then (if a ≤ 649 then 1541 else 3077) else 2305)))) else
          (if a ≤ 663 then
            (if a ≤ 657 then
              (if a ≤ 654 then (if a ≤ 653 then (if a ≤ 652 then 1534 else 1532) else 3059) else (if a ≤ 656 then (if a ≤ 655 then 1527 else 1525) else 1523)) else
              (if a ≤ 660 then (if a ≤ 659 then (if a ≤ 658 then 1520 else 1518) else 3182) else (if a ≤ 662 then (if a ≤ 661 then 1513 else 1511) else 1509))) else
            (if a ≤ 669 then
              (if a ≤ 666 then (if a ≤ 665 then (if a ≤ 664 then 1507 else 1504) else 3004) else (if a ≤ 668 then (if a ≤ 667 then 1500 else 1498) else 1495)) else
              (if a ≤ 672 then (if a ≤ 671 then (if a ≤ 670 then 1493 else 1491) else 2233) else (if a ≤ 674 then (if a ≤ 673 then 1486 else 1484) else 1482)))))) else
      (if a ≤ 723 then
        (if a ≤ 699 then
          (if a ≤ 687 then
            (if a ≤ 681 then
              (if a ≤ 678 then (if a ≤ 677 then (if a ≤ 676 then 2959 else 1478) else 2950) else (if a ≤ 680 then (if a ≤ 679 then 1473 else 1471) else 1469)) else
              (if a ≤ 684 then (if a ≤ 683 then (if a ≤ 682 then 1467 else 1465) else 3899) else (if a ≤ 686 then (if a ≤ 685 then 1460 else 1531) else 1456))) else
            (if a ≤ 693 then
              (if a ≤ 690 then (if a ≤ 689 then (if a ≤ 688 then 1454 else 1452) else 2934) else (if a ≤ 692 then (if a ≤ 691 then 1448 else 1446) else 1595)) else
              (if a ≤ 696 then (if a ≤ 695 then (if a ≤ 694 then 1441 else 1439) else 1437) else (if a ≤ 698 then (if a ≤ 697 then 1435 else 1433) else 1431)))) else
          (if a ≤ 711 then
            (if a ≤ 705 then
              (if a ≤ 702 then (if a ≤ 701 then (if a ≤ 700 then 1429 else 1427) else 1425) else (if a ≤ 704 then (if a ≤ 703 then 1423 else 1421) else 2128)) else
              (if a ≤ 708 then (if a ≤ 707 then (if a ≤ 706 then 1417 else 1415) else 1413) else (if a ≤ 710 then (if a ≤ 709 then 1411 else 1409) else 1407))) else
            (if a ≤ 717 then
              (if a ≤ 714 then (if a ≤ 713 then (if a ≤ 712 then 1405 else 1403) else 3163) else (if a ≤ 716 then (if a ≤ 715 then 1399 else 1397) else 1395)) else
              (if a ≤ 720 then (if a ≤ 719 then (if a ≤ 718 then 1393 else 1391) else 2778) else (if a ≤ 722 then (if a ≤ 721 then 1387 else 1386) else 1384))))) else
        (if a ≤ 747 then
          (if a ≤ 735 then
            (if a ≤ 729 then
              (if a ≤ 726 then (if a ≤ 725 then (if a ≤ 724 then 1382 else 1380) else 2755) else (if a ≤ 728 then (if a ≤ 727 then 1376 else 1374) else 1372)) else
              (if a ≤ 732 then (if a ≤ 731 then (if a ≤ 730 then 1370 else 1368) else 3643) else (if a ≤ 734 then (if a ≤ 733 then 1365 else 1363) else 1361))) else
            (if a ≤ 741 then
              (if a ≤ 738 then (if a ≤ 737 then (if a ≤ 736 then 2718 else 1357) else 1356) else (if a ≤ 740 then (if a ≤ 739 then 1354 else 1352) else 2025)) else
              (if a ≤ 744 then (if a ≤ 743 then (if a ≤ 742 then 3280 else 1346) else 2689) else (if a ≤ 746 then (if a ≤ 745 then 1343 else 1341) else 1339)))) else
          (if a ≤ 759 then
            (if a ≤ 753 then
              (if a ≤ 750 then (if a ≤ 749 then (if a ≤ 748 then 1337 else 1336) else 1334) else (if a ≤ 752 then (if a ≤ 751 then 1332 else 1330) else 1329)) else
              (if a ≤ 756 then (if a ≤ 755 then (if a ≤ 754 then 1327 else 1325) else 2646) else (if a ≤ 758 then (if a ≤ 757 then 1322 else 1320) else 1318))) else
            (if a ≤ 765 then
              (if a ≤ 762 then (if a ≤ 761 then (if a ≤ 760 then 1316 else 1315) else 1313) else (if a ≤ 764 then (if a ≤ 763 then 1311 else 1309) else 1308)) else
              (if a ≤ 768 then (if a ≤ 767 then (if a ≤ 766 then 1306 else 1304) else 1303) else (if a ≤ 770 then (if a ≤ 769 then 1301 else 1299) else 1298)))))))))
private theorem cert757 : BlockCertificate 757 771 1000000 weight757 := by decide +kernel
private theorem range757 : CheckedRange 757 771 := checked_range_of_weights weight757 cert757

theorem window_740_771 : CheckedRange 740 771 :=
  (adjacent_ranges range740 range757)

end Erdos542Packing
