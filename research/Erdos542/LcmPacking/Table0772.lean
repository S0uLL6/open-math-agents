module
public import Blocks

public section
namespace Erdos542Packing
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def weight772 (a : ℕ) : ℕ :=
  (if a ≤ 394 then
  (if a ≤ 197 then
    (if a ≤ 98 then
      (if a ≤ 49 then
        0 else
        (if a ≤ 74 then
          (if a ≤ 62 then
            (if a ≤ 56 then
              (if a ≤ 53 then (if a ≤ 51 then 0 else (if a ≤ 52 then 0 else 585)) else 0) else
              0) else
            (if a ≤ 68 then
              0 else
              (if a ≤ 71 then (if a ≤ 70 then 0 else 1040) else (if a ≤ 73 then (if a ≤ 72 then 0 else 1012) else 0)))) else
          0)) else
      (if a ≤ 148 then
        (if a ≤ 123 then
          (if a ≤ 111 then
            (if a ≤ 105 then
              0 else
              (if a ≤ 108 then 0 else (if a ≤ 110 then (if a ≤ 109 then 678 else 0) else 0))) else
            (if a ≤ 117 then
              (if a ≤ 114 then (if a ≤ 113 then (if a ≤ 112 then 0 else 1180) else 0) else (if a ≤ 116 then (if a ≤ 115 then 0 else 192) else 0)) else
              (if a ≤ 120 then 0 else (if a ≤ 122 then (if a ≤ 121 then 0 else 1769) else 1693)))) else
          0) else
        (if a ≤ 173 then
          (if a ≤ 161 then
            (if a ≤ 155 then
              (if a ≤ 152 then 0 else (if a ≤ 154 then 0 else 1076)) else
              (if a ≤ 158 then (if a ≤ 157 then (if a ≤ 156 then 72 else 1062) else 0) else 0)) else
            (if a ≤ 167 then
              (if a ≤ 164 then (if a ≤ 163 then (if a ≤ 162 then 0 else 1023) else 0) else (if a ≤ 166 then 0 else 999)) else
              (if a ≤ 170 then (if a ≤ 169 then (if a ≤ 168 then 0 else 987) else 0) else (if a ≤ 172 then 0 else 964)))) else
          (if a ≤ 185 then
            (if a ≤ 179 then
              (if a ≤ 176 then 0 else (if a ≤ 178 then (if a ≤ 177 then 0 else 830) else 932)) else
              (if a ≤ 182 then (if a ≤ 181 then (if a ≤ 180 then 0 else 921) else 0) else (if a ≤ 184 then (if a ≤ 183 then 911 else 0) else 0))) else
            (if a ≤ 191 then
              (if a ≤ 188 then (if a ≤ 187 then 0 else 887) else (if a ≤ 190 then 0 else 873)) else
              (if a ≤ 194 then (if a ≤ 193 then (if a ≤ 192 then 0 else 864) else 0) else (if a ≤ 196 then 0 else 847))))))) else
    (if a ≤ 296 then
      (if a ≤ 247 then
        (if a ≤ 222 then
          (if a ≤ 210 then
            (if a ≤ 204 then
              (if a ≤ 201 then (if a ≤ 199 then (if a ≤ 198 then 0 else 838) else (if a ≤ 200 then 0 else 830)) else (if a ≤ 203 then (if a ≤ 202 then 731 else 0) else 0)) else
              (if a ≤ 207 then (if a ≤ 206 then (if a ≤ 205 then 814 else 717) else 0) else (if a ≤ 209 then (if a ≤ 208 then 0 else 798) else 0))) else
            (if a ≤ 216 then
              (if a ≤ 213 then (if a ≤ 212 then (if a ≤ 211 then 790 else 0) else 783) else (if a ≤ 215 then (if a ≤ 214 then 690 else 776) else 0)) else
              (if a ≤ 219 then (if a ≤ 218 then (if a ≤ 217 then 1801 else 0) else 762) else 0))) else
          (if a ≤ 235 then
            (if a ≤ 229 then
              (if a ≤ 226 then (if a ≤ 224 then (if a ≤ 223 then 748 else 0) else (if a ≤ 225 then 741 else 738)) else (if a ≤ 228 then (if a ≤ 227 then 735 else 0) else 728)) else
              (if a ≤ 232 then (if a ≤ 231 then 0 else 719) else (if a ≤ 234 then (if a ≤ 233 then 716 else 0) else 0))) else
            (if a ≤ 241 then
              (if a ≤ 238 then 0 else (if a ≤ 240 then (if a ≤ 239 then 698 else 0) else 692)) else
              (if a ≤ 244 then (if a ≤ 243 then (if a ≤ 242 then 1228 else 0) else 0) else (if a ≤ 246 then (if a ≤ 245 then 681 else 0) else 0))))) else
        (if a ≤ 272 then
          (if a ≤ 260 then
            (if a ≤ 254 then
              (if a ≤ 251 then (if a ≤ 249 then (if a ≤ 248 then 673 else 0) else (if a ≤ 250 then 1453 else 665)) else 0) else
              (if a ≤ 257 then (if a ≤ 256 then 0 else 649) else 0)) else
            (if a ≤ 266 then
              (if a ≤ 263 then (if a ≤ 262 then (if a ≤ 261 then 1916 else 1909) else 1902) else (if a ≤ 265 then (if a ≤ 264 then 947 else 0) else 1880)) else
              (if a ≤ 269 then (if a ≤ 268 then (if a ≤ 267 then 1766 else 1866) else 1859) else (if a ≤ 271 then (if a ≤ 270 then 0 else 1846) else 1839)))) else
          (if a ≤ 284 then
            (if a ≤ 278 then
              (if a ≤ 275 then (if a ≤ 274 then (if a ≤ 273 then 916 else 1825) else 1148) else (if a ≤ 277 then (if a ≤ 276 then 0 else 1806) else 1799)) else
              (if a ≤ 281 then (if a ≤ 280 then 0 else 1780) else (if a ≤ 283 then (if a ≤ 282 then 1774 else 1767) else 1761))) else
            (if a ≤ 290 then
              (if a ≤ 287 then (if a ≤ 286 then (if a ≤ 285 then 829 else 0) else 1181) else (if a ≤ 289 then 0 else 2297)) else
              (if a ≤ 293 then (if a ≤ 292 then (if a ≤ 291 then 0 else 1713) else 1707) else (if a ≤ 295 then (if a ≤ 294 then 851 else 0) else 1690)))))) else
      (if a ≤ 345 then
        (if a ≤ 321 then
          (if a ≤ 309 then
            (if a ≤ 303 then
              (if a ≤ 300 then (if a ≤ 298 then (if a ≤ 297 then 842 else 1678) else (if a ≤ 299 then 1632 else 556)) else (if a ≤ 302 then (if a ≤ 301 then 0 else 1656) else 1556)) else
              (if a ≤ 306 then (if a ≤ 305 then (if a ≤ 304 then 584 else 1633) else 0) else (if a ≤ 308 then (if a ≤ 307 then 1629 else 785) else 1526))) else
            (if a ≤ 315 then
              (if a ≤ 312 then (if a ≤ 311 then (if a ≤ 310 then 1332 else 1608) else 0) else (if a ≤ 314 then (if a ≤ 313 then 1598 else 1593) else 0)) else
              (if a ≤ 318 then (if a ≤ 317 then (if a ≤ 316 then 1583 else 1578) else 0) else (if a ≤ 320 then (if a ≤ 319 then 0 else 218) else 0)))) else
          (if a ≤ 333 then
            (if a ≤ 327 then
              (if a ≤ 324 then (if a ≤ 323 then (if a ≤ 322 then 0 else 1548) else 933) else (if a ≤ 326 then (if a ≤ 325 then 1539 else 1534) else 0)) else
              (if a ≤ 330 then (if a ≤ 329 then (if a ≤ 328 then 1525 else 2475) else 758) else (if a ≤ 332 then (if a ≤ 331 then 1511 else 1507) else 2330))) else
            (if a ≤ 339 then
              (if a ≤ 336 then (if a ≤ 335 then (if a ≤ 334 then 1498 else 1493) else 893) else (if a ≤ 338 then (if a ≤ 337 then 1484 else 0) else 1475)) else
              (if a ≤ 342 then 0 else (if a ≤ 344 then (if a ≤ 343 then 0 else 1454) else 2609))))) else
        (if a ≤ 370 then
          (if a ≤ 358 then
            (if a ≤ 352 then
              (if a ≤ 349 then (if a ≤ 347 then (if a ≤ 346 then 1446 else 1441) else (if a ≤ 348 then 2395 else 1433)) else (if a ≤ 351 then (if a ≤ 350 then 940 else 1425) else 950)) else
              (if a ≤ 355 then (if a ≤ 354 then (if a ≤ 353 then 1417 else 0) else 1409) else (if a ≤ 357 then (if a ≤ 356 then 1405 else 1630) else 1397))) else
            (if a ≤ 364 then
              (if a ≤ 361 then (if a ≤ 360 then (if a ≤ 359 then 1393 else 1389) else 0) else (if a ≤ 363 then (if a ≤ 362 then 1382 else 1378) else 0)) else
              (if a ≤ 367 then (if a ≤ 366 then (if a ≤ 365 then 1370 else 0) else 1363) else (if a ≤ 369 then (if a ≤ 368 then 0 else 1356) else 1352)))) else
          (if a ≤ 382 then
            (if a ≤ 376 then
              (if a ≤ 373 then (if a ≤ 372 then (if a ≤ 371 then 0 else 2138) else 1341) else (if a ≤ 375 then (if a ≤ 374 then 2215 else 0) else 1330)) else
              (if a ≤ 379 then (if a ≤ 378 then (if a ≤ 377 then 0 else 1637) else 1320) else (if a ≤ 381 then 0 else 1309))) else
            (if a ≤ 388 then
              (if a ≤ 385 then (if a ≤ 384 then (if a ≤ 383 then 1306 else 0) else 1299) else (if a ≤ 387 then (if a ≤ 386 then 1296 else 2584) else 2578)) else
              (if a ≤ 391 then (if a ≤ 390 then (if a ≤ 389 then 2571 else 2565) else 2558) else (if a ≤ 393 then (if a ≤ 392 then 2552 else 2545) else 2539)))))))) else
  (if a ≤ 591 then
    (if a ≤ 493 then
      (if a ≤ 444 then
        (if a ≤ 419 then
          (if a ≤ 407 then
            (if a ≤ 401 then
              (if a ≤ 398 then (if a ≤ 396 then (if a ≤ 395 then 2532 else 2526) else (if a ≤ 397 then 2519 else 2513)) else (if a ≤ 400 then (if a ≤ 399 then 2507 else 2500) else 2494)) else
              (if a ≤ 404 then (if a ≤ 403 then (if a ≤ 402 then 2488 else 2482) else 2476) else (if a ≤ 406 then (if a ≤ 405 then 2470 else 3285) else 2458))) else
            (if a ≤ 413 then
              (if a ≤ 410 then (if a ≤ 409 then (if a ≤ 408 then 2451 else 2445) else 2440) else (if a ≤ 412 then (if a ≤ 411 then 2434 else 2428) else 2422)) else
              (if a ≤ 416 then (if a ≤ 415 then (if a ≤ 414 then 3221 else 2410) else 2404) else (if a ≤ 418 then (if a ≤ 417 then 2399 else 2393) else 2387)))) else
          (if a ≤ 432 then
            (if a ≤ 426 then
              (if a ≤ 423 then (if a ≤ 421 then (if a ≤ 420 then 2381 else 2376) else (if a ≤ 422 then 2370 else 2365)) else (if a ≤ 425 then (if a ≤ 424 then 2359 else 2353) else 2348)) else
              (if a ≤ 429 then (if a ≤ 428 then (if a ≤ 427 then 2342 else 2337) else 2332) else (if a ≤ 431 then (if a ≤ 430 then 2326 else 2321) else 2315))) else
            (if a ≤ 438 then
              (if a ≤ 435 then (if a ≤ 434 then (if a ≤ 433 then 2310 else 2305) else 2299) else (if a ≤ 437 then (if a ≤ 436 then 2294 else 2289) else 2284)) else
              (if a ≤ 441 then (if a ≤ 440 then (if a ≤ 439 then 2278 else 2273) else 2340) else (if a ≤ 443 then (if a ≤ 442 then 2263 else 2258) else 2253))))) else
        (if a ≤ 469 then
          (if a ≤ 457 then
            (if a ≤ 451 then
              (if a ≤ 448 then (if a ≤ 446 then (if a ≤ 445 then 2248 else 2243) else (if a ≤ 447 then 2238 else 2233)) else (if a ≤ 450 then (if a ≤ 449 then 2228 else 2223) else 2218)) else
              (if a ≤ 454 then (if a ≤ 453 then (if a ≤ 452 then 2213 else 2208) else 2203) else (if a ≤ 456 then (if a ≤ 455 then 2198 else 2193) else 2189))) else
            (if a ≤ 463 then
              (if a ≤ 460 then (if a ≤ 459 then (if a ≤ 458 then 2184 else 2179) else 2174) else (if a ≤ 462 then (if a ≤ 461 then 2170 else 2165) else 2160)) else
              (if a ≤ 466 then (if a ≤ 465 then (if a ≤ 464 then 2156 else 2151) else 2146) else (if a ≤ 468 then (if a ≤ 467 then 2142 else 3134) else 2133)))) else
          (if a ≤ 481 then
            (if a ≤ 475 then
              (if a ≤ 472 then (if a ≤ 471 then (if a ≤ 470 then 2837 else 2124) else 2119) else (if a ≤ 474 then (if a ≤ 473 then 2115 else 3748) else 2106)) else
              (if a ≤ 478 then (if a ≤ 477 then (if a ≤ 476 then 2101 else 2097) else 2093) else (if a ≤ 480 then (if a ≤ 479 then 2088 else 2778) else 2080))) else
            (if a ≤ 487 then
              (if a ≤ 484 then (if a ≤ 483 then (if a ≤ 482 then 2075 else 2071) else 2067) else (if a ≤ 486 then (if a ≤ 485 then 2062 else 2744) else 2054)) else
              (if a ≤ 490 then (if a ≤ 489 then (if a ≤ 488 then 2050 else 2045) else 2041) else (if a ≤ 492 then (if a ≤ 491 then 2037 else 3049) else 2029)))))) else
      (if a ≤ 542 then
        (if a ≤ 518 then
          (if a ≤ 506 then
            (if a ≤ 500 then
              (if a ≤ 497 then (if a ≤ 495 then (if a ≤ 494 then 2025 else 3031) else (if a ≤ 496 then 2017 else 2013)) else (if a ≤ 499 then (if a ≤ 498 then 3567 else 2005) else 2000)) else
              (if a ≤ 503 then (if a ≤ 502 then (if a ≤ 501 then 1997 else 1993) else 1989) else (if a ≤ 505 then (if a ≤ 504 then 2828 else 1981) else 1977))) else
            (if a ≤ 512 then
              (if a ≤ 509 then (if a ≤ 508 then (if a ≤ 507 then 1973 else 1969) else 1965) else (if a ≤ 511 then (if a ≤ 510 then 2615 else 1957) else 1954)) else
              (if a ≤ 515 then (if a ≤ 514 then (if a ≤ 513 then 1950 else 1946) else 1942) else (if a ≤ 517 then (if a ≤ 516 then 3876 else 1935) else 3862)))) else
          (if a ≤ 530 then
            (if a ≤ 524 then
              (if a ≤ 521 then (if a ≤ 520 then (if a ≤ 519 then 1927 else 3847) else 1920) else (if a ≤ 523 then (if a ≤ 522 then 1916 else 1913) else 1909)) else
              (if a ≤ 527 then (if a ≤ 526 then (if a ≤ 525 then 2608 else 1902) else 1898) else (if a ≤ 529 then (if a ≤ 528 then 2841 else 1891) else 3774))) else
            (if a ≤ 536 then
              (if a ≤ 533 then (if a ≤ 532 then (if a ≤ 531 then 1884 else 1880) else 1877) else (if a ≤ 535 then (if a ≤ 534 then 1980 else 1870) else 1866)) else
              (if a ≤ 539 then (if a ≤ 538 then (if a ≤ 537 then 1863 else 1859) else 2739) else (if a ≤ 541 then (if a ≤ 540 then 3704 else 1849) else 1846))))) else
        (if a ≤ 567 then
          (if a ≤ 555 then
            (if a ≤ 549 then
              (if a ≤ 546 then (if a ≤ 544 then (if a ≤ 543 then 1842 else 1839) else (if a ≤ 545 then 1835 else 2748)) else (if a ≤ 548 then (if a ≤ 547 then 1829 else 1825) else 1822)) else
              (if a ≤ 552 then (if a ≤ 551 then (if a ≤ 550 then 2490 else 1815) else 3624) else (if a ≤ 554 then (if a ≤ 553 then 1809 else 1806) else 2703))) else
            (if a ≤ 561 then
              (if a ≤ 558 then (if a ≤ 557 then (if a ≤ 556 then 1799 else 1796) else 3585) else (if a ≤ 560 then (if a ≤ 559 then 1789 else 3572) else 1797)) else
              (if a ≤ 564 then (if a ≤ 563 then (if a ≤ 562 then 1780 else 1777) else 1774) else (if a ≤ 566 then (if a ≤ 565 then 1770 else 1767) else 2332)))) else
          (if a ≤ 579 then
            (if a ≤ 573 then
              (if a ≤ 570 then (if a ≤ 569 then (if a ≤ 568 then 1761 else 1758) else 2681) else (if a ≤ 572 then (if a ≤ 571 then 1752 else 3497) else 1746)) else
              (if a ≤ 576 then (if a ≤ 575 then (if a ≤ 574 then 2304 else 1740) else 3473) else (if a ≤ 578 then (if a ≤ 577 then 1734 else 3461) else 1728))) else
            (if a ≤ 585 then
              (if a ≤ 582 then (if a ≤ 581 then (if a ≤ 580 then 1725 else 1722) else 4198) else (if a ≤ 584 then (if a ≤ 583 then 1716 else 1713) else 2565)) else
              (if a ≤ 588 then (if a ≤ 587 then (if a ≤ 586 then 1707 else 1704) else 2552) else (if a ≤ 590 then (if a ≤ 589 then 1698 else 3915) else 1693))))))) else
    (if a ≤ 690 then
      (if a ≤ 641 then
        (if a ≤ 616 then
          (if a ≤ 604 then
            (if a ≤ 598 then
              (if a ≤ 595 then (if a ≤ 593 then (if a ≤ 592 then 1690 else 1687) else (if a ≤ 594 then 2526 else 2573)) else (if a ≤ 597 then (if a ≤ 596 then 1678 else 1676) else 1714)) else
              (if a ≤ 601 then (if a ≤ 600 then (if a ≤ 599 then 1670 else 2778) else 1664) else (if a ≤ 603 then (if a ≤ 602 then 3967 else 1659) else 1656))) else
            (if a ≤ 610 then
              (if a ≤ 607 then (if a ≤ 606 then (if a ≤ 605 then 2217 else 1745) else 1648) else (if a ≤ 609 then (if a ≤ 608 then 2706 else 1643) else 1647)) else
              (if a ≤ 613 then (if a ≤ 612 then (if a ≤ 611 then 1637 else 3268) else 1632) else (if a ≤ 615 then (if a ≤ 614 then 1629 else 1627) else 2463)))) else
          (if a ≤ 629 then
            (if a ≤ 623 then
              (if a ≤ 620 then (if a ≤ 618 then (if a ≤ 617 then 1621 else 1711) else (if a ≤ 619 then 1616 else 1895)) else (if a ≤ 622 then (if a ≤ 621 then 1611 else 1608) else 1606)) else
              (if a ≤ 626 then (if a ≤ 625 then (if a ≤ 624 then 3206 else 1600) else 1598) else (if a ≤ 628 then (if a ≤ 627 then 1595 else 1593) else 1590))) else
            (if a ≤ 635 then
              (if a ≤ 632 then (if a ≤ 631 then (if a ≤ 630 then 3175 else 1585) else 1583) else (if a ≤ 634 then (if a ≤ 633 then 1580 else 1578) else 1575)) else
              (if a ≤ 638 then (if a ≤ 637 then (if a ≤ 636 then 4193 else 2381) else 3135) else (if a ≤ 640 then (if a ≤ 639 then 1565 else 3256) else 1561))))) else
        (if a ≤ 666 then
          (if a ≤ 654 then
            (if a ≤ 648 then
              (if a ≤ 645 then (if a ≤ 643 then (if a ≤ 642 then 3116 else 1556) else (if a ≤ 644 then 4141 else 1551)) else (if a ≤ 647 then (if a ≤ 646 then 1548 else 1546) else 2497)) else
              (if a ≤ 651 then (if a ≤ 650 then (if a ≤ 649 then 1541 else 1539) else 1537) else (if a ≤ 653 then (if a ≤ 652 then 1534 else 1532) else 3059))) else
            (if a ≤ 660 then
              (if a ≤ 657 then (if a ≤ 656 then (if a ≤ 655 then 1527 else 1525) else 1523) else (if a ≤ 659 then (if a ≤ 658 then 1520 else 1518) else 2273)) else
              (if a ≤ 663 then (if a ≤ 662 then (if a ≤ 661 then 1513 else 1511) else 2263) else (if a ≤ 665 then (if a ≤ 664 then 1507 else 2281) else 2253)))) else
          (if a ≤ 678 then
            (if a ≤ 672 then
              (if a ≤ 669 then (if a ≤ 668 then (if a ≤ 667 then 1500 else 1498) else 1495) else (if a ≤ 671 then (if a ≤ 670 then 1493 else 1491) else 2233)) else
              (if a ≤ 675 then (if a ≤ 674 then (if a ≤ 673 then 1486 else 1484) else 1482) else (if a ≤ 677 then (if a ≤ 676 then 2959 else 1478) else 1475))) else
            (if a ≤ 684 then
              (if a ≤ 681 then (if a ≤ 680 then (if a ≤ 679 then 1473 else 3268) else 1469) else (if a ≤ 683 then (if a ≤ 682 then 2933 else 1465) else 3899)) else
              (if a ≤ 687 then (if a ≤ 686 then (if a ≤ 685 then 1460 else 2916) else 1456) else (if a ≤ 689 then (if a ≤ 688 then 1454 else 1452) else 2174)))))) else
      (if a ≤ 739 then
        (if a ≤ 715 then
          (if a ≤ 703 then
            (if a ≤ 697 then
              (if a ≤ 694 then (if a ≤ 692 then (if a ≤ 691 then 1448 else 1446) else (if a ≤ 693 then 2241 else 1441)) else (if a ≤ 696 then (if a ≤ 695 then 1439 else 1437) else 1435)) else
              (if a ≤ 700 then (if a ≤ 699 then (if a ≤ 698 then 1433 else 1431) else 2167) else (if a ≤ 702 then (if a ≤ 701 then 1427 else 1425) else 1423))) else
            (if a ≤ 709 then
              (if a ≤ 706 then (if a ≤ 705 then (if a ≤ 704 then 1892 else 1419) else 1417) else (if a ≤ 708 then (if a ≤ 707 then 1415 else 3767) else 1411)) else
              (if a ≤ 712 then (if a ≤ 711 then (if a ≤ 710 then 1409 else 1407) else 1405) else (if a ≤ 714 then (if a ≤ 713 then 1403 else 2101) else 1399)))) else
          (if a ≤ 727 then
            (if a ≤ 721 then
              (if a ≤ 718 then (if a ≤ 717 then (if a ≤ 716 then 1397 else 1395) else 1393) else (if a ≤ 720 then (if a ≤ 719 then 1391 else 1389) else 1387)) else
              (if a ≤ 724 then (if a ≤ 723 then (if a ≤ 722 then 2771 else 1384) else 1382) else (if a ≤ 726 then (if a ≤ 725 then 1380 else 1378) else 1376))) else
            (if a ≤ 733 then
              (if a ≤ 730 then (if a ≤ 729 then (if a ≤ 728 then 2748 else 1372) else 1370) else (if a ≤ 732 then (if a ≤ 731 then 1368 else 2733) else 1365)) else
              (if a ≤ 736 then (if a ≤ 735 then (if a ≤ 734 then 1363 else 1361) else 2718) else (if a ≤ 738 then (if a ≤ 737 then 1357 else 1356) else 1354))))) else
        (if a ≤ 764 then
          (if a ≤ 752 then
            (if a ≤ 746 then
              (if a ≤ 743 then (if a ≤ 741 then (if a ≤ 740 then 1352 else 2025) else (if a ≤ 742 then 2696 else 1346)) else (if a ≤ 745 then (if a ≤ 744 then 1345 else 1343) else 1341)) else
              (if a ≤ 749 then (if a ≤ 748 then (if a ≤ 747 then 1339 else 1337) else 1336) else (if a ≤ 751 then (if a ≤ 750 then 2948 else 1332) else 1330))) else
            (if a ≤ 758 then
              (if a ≤ 755 then (if a ≤ 754 then (if a ≤ 753 then 1329 else 2653) else 1325) else (if a ≤ 757 then (if a ≤ 756 then 1323 else 1322) else 1320)) else
              (if a ≤ 761 then (if a ≤ 760 then (if a ≤ 759 then 1977 else 2632) else 1315) else (if a ≤ 763 then (if a ≤ 762 then 4331 else 1311) else 1309)))) else
          (if a ≤ 776 then
            (if a ≤ 770 then
              (if a ≤ 767 then (if a ≤ 766 then (if a ≤ 765 then 1308 else 1306) else 1304) else (if a ≤ 769 then (if a ≤ 768 then 2605 else 1301) else 1299)) else
              (if a ≤ 773 then (if a ≤ 772 then (if a ≤ 771 then 1298 else 1296) else 1294) else (if a ≤ 775 then (if a ≤ 774 then 1292 else 1291) else 1289))) else
            (if a ≤ 782 then
              (if a ≤ 779 then (if a ≤ 778 then (if a ≤ 777 then 1288 else 1286) else 1284) else (if a ≤ 781 then (if a ≤ 780 then 1283 else 1281) else 1279)) else
              (if a ≤ 785 then (if a ≤ 784 then (if a ≤ 783 then 1278 else 1276) else 1274) else (if a ≤ 787 then (if a ≤ 786 then 1273 else 1271) else 1270)))))))))
private theorem cert772 : BlockCertificate 772 788 1000000 weight772 := by decide +kernel
private theorem range772 : CheckedRange 772 788 := checked_range_of_weights weight772 cert772

private def weight789 (a : ℕ) : ℕ :=
  (if a ≤ 402 then
  (if a ≤ 201 then
    (if a ≤ 100 then
      (if a ≤ 50 then
        (if a ≤ 25 then
          0 else
          (if a ≤ 38 then
            (if a ≤ 32 then
              (if a ≤ 29 then (if a ≤ 27 then 0 else (if a ≤ 28 then 0 else 2121)) else 0) else
              0) else
            0)) else
        (if a ≤ 75 then
          (if a ≤ 63 then
            0 else
            (if a ≤ 69 then
              0 else
              (if a ≤ 72 then 0 else (if a ≤ 74 then (if a ≤ 73 then 1012 else 0) else 0)))) else
          (if a ≤ 88 then
            0 else
            (if a ≤ 94 then
              (if a ≤ 91 then (if a ≤ 90 then (if a ≤ 89 then 830 else 0) else 0) else 0) else
              0)))) else
      (if a ≤ 151 then
        (if a ≤ 126 then
          (if a ≤ 113 then
            0 else
            (if a ≤ 120 then
              (if a ≤ 117 then (if a ≤ 115 then (if a ≤ 114 then 0 else 1160) else 0) else (if a ≤ 119 then (if a ≤ 118 then 526 else 0) else 0)) else
              (if a ≤ 123 then (if a ≤ 122 then (if a ≤ 121 then 0 else 1769) else 0) else (if a ≤ 125 then (if a ≤ 124 then 0 else 83) else 0)))) else
          0) else
        (if a ≤ 176 then
          (if a ≤ 164 then
            (if a ≤ 158 then
              (if a ≤ 155 then 0 else (if a ≤ 157 then 0 else 935)) else
              (if a ≤ 161 then (if a ≤ 160 then (if a ≤ 159 then 1049 else 0) else 0) else (if a ≤ 163 then (if a ≤ 162 then 0 else 1023) else 0))) else
            (if a ≤ 170 then
              (if a ≤ 167 then (if a ≤ 166 then (if a ≤ 165 then 0 else 890) else 999) else 0) else
              (if a ≤ 173 then (if a ≤ 172 then 0 else 964) else 0))) else
          (if a ≤ 189 then
            (if a ≤ 183 then
              (if a ≤ 180 then (if a ≤ 178 then 0 else (if a ≤ 179 then 932 else 0)) else (if a ≤ 182 then (if a ≤ 181 then 921 else 0) else 904)) else
              (if a ≤ 186 then (if a ≤ 185 then 0 else 897) else 0)) else
            (if a ≤ 195 then
              (if a ≤ 192 then (if a ≤ 191 then (if a ≤ 190 then 0 else 873) else 0) else (if a ≤ 194 then (if a ≤ 193 then 864 else 0) else 0)) else
              (if a ≤ 198 then (if a ≤ 197 then (if a ≤ 196 then 0 else 847) else 0) else (if a ≤ 200 then (if a ≤ 199 then 838 else 0) else 830))))))) else
    (if a ≤ 302 then
      (if a ≤ 252 then
        (if a ≤ 227 then
          (if a ≤ 214 then
            (if a ≤ 208 then
              (if a ≤ 205 then (if a ≤ 203 then 0 else (if a ≤ 204 then 0 else 477)) else (if a ≤ 207 then (if a ≤ 206 then 717 else 0) else 0)) else
              (if a ≤ 211 then (if a ≤ 210 then 0 else 790) else (if a ≤ 213 then (if a ≤ 212 then 0 else 783) else 0))) else
            (if a ≤ 221 then
              (if a ≤ 218 then 0 else (if a ≤ 220 then (if a ≤ 219 then 762 else 0) else 0)) else
              (if a ≤ 224 then (if a ≤ 223 then (if a ≤ 222 then 0 else 748) else 0) else (if a ≤ 226 then (if a ≤ 225 then 0 else 1918) else 735)))) else
          (if a ≤ 240 then
            (if a ≤ 234 then
              (if a ≤ 231 then (if a ≤ 229 then (if a ≤ 228 then 0 else 728) else 0) else (if a ≤ 233 then (if a ≤ 232 then 0 else 716) else 0)) else
              (if a ≤ 237 then (if a ≤ 236 then (if a ≤ 235 then 1766 else 0) else 0) else (if a ≤ 239 then (if a ≤ 238 then 1228 else 698) else 0))) else
            (if a ≤ 246 then
              (if a ≤ 243 then (if a ≤ 242 then (if a ≤ 241 then 692 else 0) else 0) else (if a ≤ 245 then (if a ≤ 244 then 0 else 509) else 0)) else
              (if a ≤ 249 then 0 else (if a ≤ 251 then (if a ≤ 250 then 667 else 665) else 0))))) else
        (if a ≤ 277 then
          (if a ≤ 265 then
            (if a ≤ 259 then
              (if a ≤ 256 then (if a ≤ 254 then (if a ≤ 253 then 659 else 0) else 0) else (if a ≤ 258 then (if a ≤ 257 then 649 else 0) else 0)) else
              (if a ≤ 262 then (if a ≤ 261 then (if a ≤ 260 then 129 else 0) else 0) else (if a ≤ 264 then (if a ≤ 263 then 634 else 947) else 2472))) else
            (if a ≤ 271 then
              (if a ≤ 268 then (if a ≤ 267 then 0 else 1866) else (if a ≤ 270 then (if a ≤ 269 then 1859 else 926) else 1846)) else
              (if a ≤ 274 then (if a ≤ 273 then (if a ≤ 272 then 1839 else 916) else 1825) else (if a ≤ 276 then (if a ≤ 275 then 0 else 906) else 1806)))) else
          (if a ≤ 290 then
            (if a ≤ 284 then
              (if a ≤ 281 then (if a ≤ 279 then (if a ≤ 278 then 1799 else 1793) else (if a ≤ 280 then 0 else 1780)) else (if a ≤ 283 then (if a ≤ 282 then 0 else 1767) else 1761)) else
              (if a ≤ 287 then (if a ≤ 286 then (if a ≤ 285 then 829 else 1749) else 1743) else (if a ≤ 289 then (if a ≤ 288 then 0 else 1731) else 0))) else
            (if a ≤ 296 then
              (if a ≤ 293 then (if a ≤ 292 then (if a ≤ 291 then 1621 else 1713) else 1707) else (if a ≤ 295 then (if a ≤ 294 then 0 else 1326) else 1690)) else
              (if a ≤ 299 then (if a ≤ 298 then (if a ≤ 297 then 842 else 1678) else 0) else (if a ≤ 301 then (if a ≤ 300 then 85 else 1662) else 1656)))))) else
      (if a ≤ 352 then
        (if a ≤ 327 then
          (if a ≤ 315 then
            (if a ≤ 309 then
              (if a ≤ 306 then (if a ≤ 304 then 0 else (if a ≤ 305 then 1640 else 817)) else (if a ≤ 308 then (if a ≤ 307 then 1629 else 0) else 1526)) else
              (if a ≤ 312 then (if a ≤ 311 then (if a ≤ 310 then 0 else 1608) else 0) else (if a ≤ 314 then (if a ≤ 313 then 1598 else 1593) else 0))) else
            (if a ≤ 321 then
              (if a ≤ 318 then (if a ≤ 317 then (if a ≤ 316 then 1583 else 1578) else 0) else (if a ≤ 320 then (if a ≤ 319 then 0 else 688) else 0)) else
              (if a ≤ 324 then (if a ≤ 323 then (if a ≤ 322 then 2511 else 1548) else 1082) else (if a ≤ 326 then (if a ≤ 325 then 0 else 1534) else 0)))) else
          (if a ≤ 340 then
            (if a ≤ 334 then
              (if a ≤ 331 then (if a ≤ 329 then (if a ≤ 328 then 1525 else 1520) else (if a ≤ 330 then 0 else 1511)) else (if a ≤ 333 then (if a ≤ 332 then 1507 else 0) else 1498)) else
              (if a ≤ 337 then (if a ≤ 336 then (if a ≤ 335 then 1493 else 745) else 1484) else (if a ≤ 339 then (if a ≤ 338 then 0 else 1475) else 1798))) else
            (if a ≤ 346 then
              (if a ≤ 343 then (if a ≤ 342 then (if a ≤ 341 then 0 else 1706) else 0) else (if a ≤ 345 then (if a ≤ 344 then 1454 else 1450) else 1446)) else
              (if a ≤ 349 then (if a ≤ 348 then (if a ≤ 347 then 1441 else 1038) else 1433) else (if a ≤ 351 then (if a ≤ 350 then 0 else 682) else 1421))))) else
        (if a ≤ 377 then
          (if a ≤ 365 then
            (if a ≤ 359 then
              (if a ≤ 356 then (if a ≤ 354 then (if a ≤ 353 then 1417 else 0) else (if a ≤ 355 then 1409 else 1405)) else (if a ≤ 358 then (if a ≤ 357 then 1382 else 1397) else 1393)) else
              (if a ≤ 362 then (if a ≤ 361 then (if a ≤ 360 then 0 else 1386) else 1382) else (if a ≤ 364 then (if a ≤ 363 then 1378 else 0) else 1370))) else
            (if a ≤ 371 then
              (if a ≤ 368 then (if a ≤ 367 then (if a ≤ 366 then 0 else 1363) else 584) else (if a ≤ 370 then (if a ≤ 369 then 0 else 1352) else 0)) else
              (if a ≤ 374 then (if a ≤ 373 then (if a ≤ 372 then 673 else 1341) else 1337) else (if a ≤ 376 then (if a ≤ 375 then 2318 else 1330) else 0)))) else
          (if a ≤ 390 then
            (if a ≤ 384 then
              (if a ≤ 381 then (if a ≤ 379 then (if a ≤ 378 then 1323 else 1320) else 0) else (if a ≤ 383 then (if a ≤ 382 then 1309 else 1306) else 0)) else
              (if a ≤ 387 then (if a ≤ 386 then (if a ≤ 385 then 1299 else 1296) else 1292) else (if a ≤ 389 then (if a ≤ 388 then 1289 else 1286) else 585))) else
            (if a ≤ 396 then
              (if a ≤ 393 then (if a ≤ 392 then (if a ≤ 391 then 0 else 1276) else 2291) else (if a ≤ 395 then (if a ≤ 394 then 1270 else 2532) else 2526)) else
              (if a ≤ 399 then (if a ≤ 398 then (if a ≤ 397 then 2519 else 2513) else 2507) else (if a ≤ 401 then (if a ≤ 400 then 2500 else 2494) else 2488)))))))) else
  (if a ≤ 603 then
    (if a ≤ 503 then
      (if a ≤ 453 then
        (if a ≤ 428 then
          (if a ≤ 415 then
            (if a ≤ 409 then
              (if a ≤ 406 then (if a ≤ 404 then (if a ≤ 403 then 2482 else 2476) else (if a ≤ 405 then 2470 else 2464)) else (if a ≤ 408 then (if a ≤ 407 then 2458 else 2451) else 2445)) else
              (if a ≤ 412 then (if a ≤ 411 then (if a ≤ 410 then 2440 else 2434) else 2428) else (if a ≤ 414 then (if a ≤ 413 then 2422 else 3221) else 2410))) else
            (if a ≤ 422 then
              (if a ≤ 419 then (if a ≤ 417 then (if a ≤ 416 then 2404 else 2399) else (if a ≤ 418 then 2393 else 2387)) else (if a ≤ 421 then (if a ≤ 420 then 2381 else 2376) else 2370)) else
              (if a ≤ 425 then (if a ≤ 424 then (if a ≤ 423 then 2365 else 2359) else 2353) else (if a ≤ 427 then (if a ≤ 426 then 2348 else 2342) else 2337)))) else
          (if a ≤ 441 then
            (if a ≤ 435 then
              (if a ≤ 432 then (if a ≤ 430 then (if a ≤ 429 then 2332 else 2326) else (if a ≤ 431 then 2321 else 2315)) else (if a ≤ 434 then (if a ≤ 433 then 2310 else 2305) else 2299)) else
              (if a ≤ 438 then (if a ≤ 437 then (if a ≤ 436 then 2294 else 2289) else 2284) else (if a ≤ 440 then (if a ≤ 439 then 2278 else 2273) else 2268))) else
            (if a ≤ 447 then
              (if a ≤ 444 then (if a ≤ 443 then (if a ≤ 442 then 2263 else 2258) else 2253) else (if a ≤ 446 then (if a ≤ 445 then 2248 else 2243) else 2238)) else
              (if a ≤ 450 then (if a ≤ 449 then (if a ≤ 448 then 2233 else 2228) else 2963) else (if a ≤ 452 then (if a ≤ 451 then 2218 else 2213) else 2208))))) else
        (if a ≤ 478 then
          (if a ≤ 466 then
            (if a ≤ 460 then
              (if a ≤ 457 then (if a ≤ 455 then (if a ≤ 454 then 2203 else 2733) else (if a ≤ 456 then 2193 else 2189)) else (if a ≤ 459 then (if a ≤ 458 then 2184 else 2179) else 2899)) else
              (if a ≤ 463 then (if a ≤ 462 then (if a ≤ 461 then 2170 else 2166) else 2160) else (if a ≤ 465 then (if a ≤ 464 then 2156 else 2151) else 2146))) else
            (if a ≤ 472 then
              (if a ≤ 469 then (if a ≤ 468 then (if a ≤ 467 then 2142 else 2137) else 2133) else (if a ≤ 471 then (if a ≤ 470 then 2128 else 2124) else 2119)) else
              (if a ≤ 475 then (if a ≤ 474 then (if a ≤ 473 then 2115 else 2813) else 2106) else (if a ≤ 477 then (if a ≤ 476 then 2101 else 2097) else 2093)))) else
          (if a ≤ 491 then
            (if a ≤ 485 then
              (if a ≤ 482 then (if a ≤ 480 then (if a ≤ 479 then 2088 else 2308) else (if a ≤ 481 then 2080 else 2075)) else (if a ≤ 484 then (if a ≤ 483 then 2071 else 3294) else 2062)) else
              (if a ≤ 488 then (if a ≤ 487 then (if a ≤ 486 then 2744 else 2054) else 2050) else (if a ≤ 490 then (if a ≤ 489 then 2045 else 2041) else 2037))) else
            (if a ≤ 497 then
              (if a ≤ 494 then (if a ≤ 493 then (if a ≤ 492 then 3458 else 2029) else 2025) else (if a ≤ 496 then (if a ≤ 495 then 2046 else 2017) else 2013)) else
              (if a ≤ 500 then (if a ≤ 499 then (if a ≤ 498 then 2678 else 2005) else 2000) else (if a ≤ 502 then (if a ≤ 501 then 1997 else 1993) else 1989)))))) else
      (if a ≤ 553 then
        (if a ≤ 528 then
          (if a ≤ 516 then
            (if a ≤ 510 then
              (if a ≤ 507 then (if a ≤ 505 then (if a ≤ 504 then 2977 else 1981) else (if a ≤ 506 then 1977 else 2959)) else (if a ≤ 509 then (if a ≤ 508 then 1969 else 1965) else 2615)) else
              (if a ≤ 513 then (if a ≤ 512 then (if a ≤ 511 then 1957 else 1954) else 1950) else (if a ≤ 515 then (if a ≤ 514 then 1946 else 1942) else 3443))) else
            (if a ≤ 522 then
              (if a ≤ 519 then (if a ≤ 518 then (if a ≤ 517 then 1935 else 4153) else 1927) else (if a ≤ 521 then (if a ≤ 520 then 1924 else 1920) else 2555)) else
              (if a ≤ 525 then (if a ≤ 524 then (if a ≤ 523 then 1913 else 1909) else 1905) else (if a ≤ 527 then (if a ≤ 526 then 1902 else 1898) else 2841)))) else
          (if a ≤ 541 then
            (if a ≤ 535 then
              (if a ≤ 532 then (if a ≤ 530 then (if a ≤ 529 then 1891 else 1887) else (if a ≤ 531 then 1884 else 3760)) else (if a ≤ 534 then (if a ≤ 533 then 1877 else 3746) else 1870)) else
              (if a ≤ 538 then (if a ≤ 537 then (if a ≤ 536 then 1866 else 1863) else 1859) else (if a ≤ 540 then (if a ≤ 539 then 2814 else 2778) else 1849))) else
            (if a ≤ 547 then
              (if a ≤ 544 then (if a ≤ 543 then (if a ≤ 542 then 1846 else 1842) else 1839) else (if a ≤ 546 then (if a ≤ 545 then 1835 else 2748) else 1829)) else
              (if a ≤ 550 then (if a ≤ 549 then (if a ≤ 548 then 1825 else 1822) else 3637) else (if a ≤ 552 then (if a ≤ 551 then 1815 else 2718) else 1809))))) else
        (if a ≤ 578 then
          (if a ≤ 566 then
            (if a ≤ 560 then
              (if a ≤ 557 then (if a ≤ 555 then (if a ≤ 554 then 1806 else 2703) else (if a ≤ 556 then 1799 else 1796)) else (if a ≤ 559 then (if a ≤ 558 then 1793 else 1789) else 3572)) else
              (if a ≤ 563 then (if a ≤ 562 then (if a ≤ 561 then 2674 else 1780) else 1777) else (if a ≤ 565 then (if a ≤ 564 then 4332 else 1770) else 1767))) else
            (if a ≤ 572 then
              (if a ≤ 569 then (if a ≤ 568 then (if a ≤ 567 then 2646 else 1761) else 1758) else (if a ≤ 571 then (if a ≤ 570 then 2681 else 1752) else 1749)) else
              (if a ≤ 575 then (if a ≤ 574 then (if a ≤ 573 then 1746 else 1743) else 1740) else (if a ≤ 577 then (if a ≤ 576 then 3473 else 1734) else 1731)))) else
          (if a ≤ 591 then
            (if a ≤ 585 then
              (if a ≤ 582 then (if a ≤ 580 then (if a ≤ 579 then 1728 else 3449) else (if a ≤ 581 then 1722 else 2578)) else (if a ≤ 584 then (if a ≤ 583 then 1716 else 1713) else 3562)) else
              (if a ≤ 588 then (if a ≤ 587 then (if a ≤ 586 then 1707 else 1704) else 3402) else (if a ≤ 590 then (if a ≤ 589 then 1698 else 2065) else 1693))) else
            (if a ≤ 597 then
              (if a ≤ 594 then (if a ≤ 593 then (if a ≤ 592 then 1690 else 1687) else 2526) else (if a ≤ 596 then (if a ≤ 595 then 2223 else 1678) else 1676)) else
              (if a ≤ 600 then (if a ≤ 599 then (if a ≤ 598 then 3345 else 1670) else 3249) else (if a ≤ 602 then (if a ≤ 601 then 1664 else 1662) else 1659))))))) else
    (if a ≤ 704 then
      (if a ≤ 654 then
        (if a ≤ 629 then
          (if a ≤ 616 then
            (if a ≤ 610 then
              (if a ≤ 607 then (if a ≤ 605 then (if a ≤ 604 then 1656 else 2217) else (if a ≤ 606 then 4032 else 1648)) else (if a ≤ 609 then (if a ≤ 608 then 3290 else 2464) else 1640)) else
              (if a ≤ 613 then (if a ≤ 612 then (if a ≤ 611 then 1637 else 2451) else 1632) else (if a ≤ 615 then (if a ≤ 614 then 1629 else 1963) else 3247))) else
            (if a ≤ 623 then
              (if a ≤ 620 then (if a ≤ 618 then (if a ≤ 617 then 1621 else 1711) else (if a ≤ 619 then 1616 else 3361)) else (if a ≤ 622 then (if a ≤ 621 then 1611 else 1608) else 1606)) else
              (if a ≤ 626 then (if a ≤ 625 then (if a ≤ 624 then 3206 else 1600) else 1598) else (if a ≤ 628 then (if a ≤ 627 then 2393 else 1593) else 1590)))) else
          (if a ≤ 642 then
            (if a ≤ 636 then
              (if a ≤ 633 then (if a ≤ 631 then (if a ≤ 630 then 3175 else 1585) else (if a ≤ 632 then 1583 else 1580)) else (if a ≤ 635 then (if a ≤ 634 then 1578 else 1575) else 3145)) else
              (if a ≤ 639 then (if a ≤ 638 then (if a ≤ 637 then 1847 else 3135) else 1565) else (if a ≤ 641 then (if a ≤ 640 then 3256 else 1561) else 3806))) else
            (if a ≤ 648 then
              (if a ≤ 645 then (if a ≤ 644 then (if a ≤ 643 then 1556 else 1631) else 3404) else (if a ≤ 647 then (if a ≤ 646 then 1548 else 1546) else 2348)) else
              (if a ≤ 651 then (if a ≤ 650 then (if a ≤ 649 then 1541 else 3077) else 2305) else (if a ≤ 653 then (if a ≤ 652 then 1534 else 1532) else 3736))))) else
        (if a ≤ 679 then
          (if a ≤ 667 then
            (if a ≤ 661 then
              (if a ≤ 658 then (if a ≤ 656 then (if a ≤ 655 then 1527 else 1525) else (if a ≤ 657 then 1523 else 1520)) else (if a ≤ 660 then (if a ≤ 659 then 1518 else 4016) else 1513)) else
              (if a ≤ 664 then (if a ≤ 663 then (if a ≤ 662 then 1511 else 2263) else 1507) else (if a ≤ 666 then (if a ≤ 665 then 1566 else 3004) else 1500))) else
            (if a ≤ 673 then
              (if a ≤ 670 then (if a ≤ 669 then (if a ≤ 668 then 1498 else 1495) else 1493) else (if a ≤ 672 then (if a ≤ 671 then 1491 else 2233) else 1486)) else
              (if a ≤ 676 then (if a ≤ 675 then (if a ≤ 674 then 1484 else 1482) else 2959) else (if a ≤ 678 then (if a ≤ 677 then 1478 else 1475) else 1473)))) else
          (if a ≤ 692 then
            (if a ≤ 686 then
              (if a ≤ 683 then (if a ≤ 681 then (if a ≤ 680 then 1471 else 1469) else (if a ≤ 682 then 4185 else 1465)) else (if a ≤ 685 then (if a ≤ 684 then 2193 else 1460) else 2916)) else
              (if a ≤ 689 then (if a ≤ 688 then (if a ≤ 687 then 1456 else 1454) else 1452) else (if a ≤ 691 then (if a ≤ 690 then 1450 else 1448) else 1446))) else
            (if a ≤ 698 then
              (if a ≤ 695 then (if a ≤ 694 then (if a ≤ 693 then 2164 else 1441) else 1439) else (if a ≤ 697 then (if a ≤ 696 then 2156 else 1435) else 1433)) else
              (if a ≤ 701 then (if a ≤ 700 then (if a ≤ 699 then 1431 else 3810) else 1427) else (if a ≤ 703 then (if a ≤ 702 then 2168 else 1423) else 1421)))))) else
      (if a ≤ 754 then
        (if a ≤ 729 then
          (if a ≤ 717 then
            (if a ≤ 711 then
              (if a ≤ 708 then (if a ≤ 706 then (if a ≤ 705 then 1419 else 1417) else (if a ≤ 707 then 1415 else 3767)) else (if a ≤ 710 then (if a ≤ 709 then 1411 else 1409) else 1407)) else
              (if a ≤ 714 then (if a ≤ 713 then (if a ≤ 712 then 1405 else 1403) else 1471) else (if a ≤ 716 then (if a ≤ 715 then 1399 else 1397) else 1395))) else
            (if a ≤ 723 then
              (if a ≤ 720 then (if a ≤ 719 then (if a ≤ 718 then 1393 else 1391) else 2778) else (if a ≤ 722 then (if a ≤ 721 then 1387 else 1386) else 1384)) else
              (if a ≤ 726 then (if a ≤ 725 then (if a ≤ 724 then 1382 else 1380) else 1378) else (if a ≤ 728 then (if a ≤ 727 then 1376 else 2748) else 1372)))) else
          (if a ≤ 742 then
            (if a ≤ 736 then
              (if a ≤ 733 then (if a ≤ 731 then (if a ≤ 730 then 1370 else 1368) else (if a ≤ 732 then 2740 else 1365)) else (if a ≤ 735 then (if a ≤ 734 then 1363 else 2064) else 2134)) else
              (if a ≤ 739 then (if a ≤ 738 then (if a ≤ 737 then 1357 else 2711) else 1354) else (if a ≤ 741 then (if a ≤ 740 then 1352 else 2025) else 2696))) else
            (if a ≤ 748 then
              (if a ≤ 745 then (if a ≤ 744 then (if a ≤ 743 then 1346 else 2017) else 1343) else (if a ≤ 747 then (if a ≤ 746 then 1341 else 1339) else 1337)) else
              (if a ≤ 751 then (if a ≤ 750 then (if a ≤ 749 then 1336 else 1334) else 1332) else (if a ≤ 753 then (if a ≤ 752 then 1330 else 1329) else 2653))))) else
        (if a ≤ 779 then
          (if a ≤ 767 then
            (if a ≤ 761 then
              (if a ≤ 758 then (if a ≤ 756 then (if a ≤ 755 then 1325 else 1323) else (if a ≤ 757 then 1322 else 1320)) else (if a ≤ 760 then (if a ≤ 759 then 1318 else 3347) else 1315)) else
              (if a ≤ 764 then (if a ≤ 763 then (if a ≤ 762 then 4331 else 1311) else 1309) else (if a ≤ 766 then (if a ≤ 765 then 1308 else 1306) else 1304))) else
            (if a ≤ 773 then
              (if a ≤ 770 then (if a ≤ 769 then (if a ≤ 768 then 2605 else 1301) else 1299) else (if a ≤ 772 then (if a ≤ 771 then 1298 else 1296) else 1294)) else
              (if a ≤ 776 then (if a ≤ 775 then (if a ≤ 774 then 1292 else 1291) else 1289) else (if a ≤ 778 then (if a ≤ 777 then 1288 else 1286) else 1284)))) else
          (if a ≤ 792 then
            (if a ≤ 786 then
              (if a ≤ 783 then (if a ≤ 781 then (if a ≤ 780 then 1980 else 1281) else (if a ≤ 782 then 2558 else 1278)) else (if a ≤ 785 then (if a ≤ 784 then 1276 else 1274) else 1909)) else
              (if a ≤ 789 then (if a ≤ 788 then (if a ≤ 787 then 1271 else 1270) else 1268) else (if a ≤ 791 then (if a ≤ 790 then 1266 else 1265) else 1263))) else
            (if a ≤ 798 then
              (if a ≤ 795 then (if a ≤ 794 then (if a ≤ 793 then 1262 else 1260) else 1258) else (if a ≤ 797 then (if a ≤ 796 then 1257 else 1255) else 1254)) else
              (if a ≤ 801 then (if a ≤ 800 then (if a ≤ 799 then 1252 else 1250) else 1249) else (if a ≤ 803 then (if a ≤ 802 then 1247 else 1246) else 1244)))))))))
private theorem cert789 : BlockCertificate 789 804 1000000 weight789 := by decide +kernel
private theorem range789 : CheckedRange 789 804 := checked_range_of_weights weight789 cert789

theorem window_772_804 : CheckedRange 772 804 :=
  (adjacent_ranges range772 range789)

end Erdos542Packing
