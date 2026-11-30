module
public import Blocks

public section
namespace Erdos542Packing
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def weight706 (a : ℕ) : ℕ :=
  (if a ≤ 360 then
  (if a ≤ 180 then
    (if a ≤ 90 then
      (if a ≤ 45 then
        0 else
        (if a ≤ 68 then
          (if a ≤ 57 then
            0 else
            (if a ≤ 63 then
              0 else
              (if a ≤ 66 then 0 else (if a ≤ 67 then 1102 else 0)))) else
          0)) else
      (if a ≤ 135 then
        (if a ≤ 113 then
          (if a ≤ 102 then
            (if a ≤ 96 then
              0 else
              (if a ≤ 99 then (if a ≤ 98 then (if a ≤ 97 then 761 else 0) else 0) else 0)) else
            (if a ≤ 108 then
              (if a ≤ 105 then 0 else (if a ≤ 107 then (if a ≤ 106 then 0 else 2025) else 0)) else
              0)) else
          0) else
        (if a ≤ 158 then
          (if a ≤ 147 then
            (if a ≤ 141 then
              0 else
              (if a ≤ 144 then 0 else (if a ≤ 146 then 0 else 1134))) else
            (if a ≤ 153 then
              (if a ≤ 150 then (if a ≤ 149 then (if a ≤ 148 then 0 else 1119) else 0) else (if a ≤ 152 then (if a ≤ 151 then 1104 else 0) else 0)) else
              (if a ≤ 156 then (if a ≤ 155 then (if a ≤ 154 then 361 else 0) else 0) else (if a ≤ 157 then 1062 else 935)))) else
          (if a ≤ 169 then
            (if a ≤ 164 then
              (if a ≤ 161 then (if a ≤ 160 then 0 else 1036) else (if a ≤ 163 then (if a ≤ 162 then 0 else 1023) else 0)) else
              (if a ≤ 167 then (if a ≤ 166 then 0 else 999) else 0)) else
            (if a ≤ 175 then
              (if a ≤ 172 then (if a ≤ 171 then 0 else 969) else (if a ≤ 174 then (if a ≤ 173 then 964 else 0) else 0)) else
              (if a ≤ 178 then (if a ≤ 177 then (if a ≤ 176 then 0 else 942) else 0) else (if a ≤ 179 then 932 else 0))))))) else
    (if a ≤ 270 then
      (if a ≤ 225 then
        (if a ≤ 203 then
          (if a ≤ 192 then
            (if a ≤ 186 then
              (if a ≤ 183 then (if a ≤ 182 then (if a ≤ 181 then 921 else 0) else 911) else 0) else
              (if a ≤ 189 then 0 else (if a ≤ 191 then (if a ≤ 190 then 0 else 873) else 0))) else
            (if a ≤ 198 then
              (if a ≤ 195 then (if a ≤ 194 then (if a ≤ 193 then 864 else 0) else 0) else (if a ≤ 197 then (if a ≤ 196 then 0 else 847) else 0)) else
              (if a ≤ 201 then (if a ≤ 200 then (if a ≤ 199 then 838 else 0) else 830) else 0))) else
          (if a ≤ 214 then
            (if a ≤ 209 then
              (if a ≤ 206 then (if a ≤ 205 then (if a ≤ 204 then 0 else 589) else 810) else (if a ≤ 208 then (if a ≤ 207 then 346 else 0) else 0)) else
              (if a ≤ 212 then (if a ≤ 211 then (if a ≤ 210 then 1112 else 790) else 585) else 0)) else
            (if a ≤ 220 then
              (if a ≤ 217 then (if a ≤ 216 then 0 else 769) else (if a ≤ 219 then (if a ≤ 218 then 765 else 0) else 505)) else
              (if a ≤ 223 then (if a ≤ 222 then (if a ≤ 221 then 0 else 453) else 748) else 0)))) else
        (if a ≤ 248 then
          (if a ≤ 237 then
            (if a ≤ 231 then
              (if a ≤ 228 then (if a ≤ 227 then (if a ≤ 226 then 0 else 735) else 0) else (if a ≤ 230 then (if a ≤ 229 then 728 else 815) else 0)) else
              (if a ≤ 234 then (if a ≤ 233 then (if a ≤ 232 then 0 else 716) else 0) else (if a ≤ 236 then (if a ≤ 235 then 710 else 2119) else 1990))) else
            (if a ≤ 243 then
              (if a ≤ 240 then (if a ≤ 239 then (if a ≤ 238 then 2101 else 2093) else 1042) else (if a ≤ 242 then (if a ≤ 241 then 2075 else 2067) else 1059)) else
              (if a ≤ 246 then (if a ≤ 245 then (if a ≤ 244 then 2050 else 0) else 1693) else (if a ≤ 247 then 2025 else 2017)))) else
          (if a ≤ 259 then
            (if a ≤ 254 then
              (if a ≤ 251 then (if a ≤ 250 then (if a ≤ 249 then 0 else 2000) else 1993) else (if a ≤ 253 then (if a ≤ 252 then 838 else 1858) else 1969)) else
              (if a ≤ 257 then (if a ≤ 256 then (if a ≤ 255 then 1795 else 1954) else 1946) else (if a ≤ 258 then 1938 else 0))) else
            (if a ≤ 265 then
              (if a ≤ 262 then (if a ≤ 261 then (if a ≤ 260 then 868 else 0) else 1909) else (if a ≤ 264 then (if a ≤ 263 then 1902 else 947) else 0)) else
              (if a ≤ 268 then (if a ≤ 267 then (if a ≤ 266 then 1275 else 0) else 1866) else (if a ≤ 269 then 1859 else 0)))))) else
      (if a ≤ 315 then
        (if a ≤ 293 then
          (if a ≤ 282 then
            (if a ≤ 276 then
              (if a ≤ 273 then (if a ≤ 272 then (if a ≤ 271 then 1846 else 1839) else 0) else (if a ≤ 275 then (if a ≤ 274 then 1825 else 0) else 906)) else
              (if a ≤ 279 then (if a ≤ 278 then (if a ≤ 277 then 1806 else 1799) else 0) else (if a ≤ 281 then (if a ≤ 280 then 0 else 1780) else 0))) else
            (if a ≤ 288 then
              (if a ≤ 285 then (if a ≤ 284 then (if a ≤ 283 then 1767 else 1761) else 1655) else (if a ≤ 287 then (if a ≤ 286 then 0 else 1743) else 869)) else
              (if a ≤ 291 then (if a ≤ 290 then (if a ≤ 289 then 1731 else 2874) else 860) else (if a ≤ 292 then 1713 else 1707)))) else
          (if a ≤ 304 then
            (if a ≤ 299 then
              (if a ≤ 296 then (if a ≤ 295 then (if a ≤ 294 then 851 else 1695) else 1690) else (if a ≤ 298 then (if a ≤ 297 then 0 else 1678) else 0)) else
              (if a ≤ 302 then (if a ≤ 301 then (if a ≤ 300 then 1204 else 1662) else 1656) else (if a ≤ 303 then 0 else 713))) else
            (if a ≤ 310 then
              (if a ≤ 307 then (if a ≤ 306 then (if a ≤ 305 then 1640 else 821) else 1629) else (if a ≤ 309 then (if a ≤ 308 then 0 else 2913) else 1613)) else
              (if a ≤ 313 then (if a ≤ 312 then (if a ≤ 311 then 1608 else 0) else 1598) else (if a ≤ 314 then 1593 else 1508))))) else
        (if a ≤ 338 then
          (if a ≤ 327 then
            (if a ≤ 321 then
              (if a ≤ 318 then (if a ≤ 317 then (if a ≤ 316 then 1583 else 1578) else 2419) else (if a ≤ 320 then (if a ≤ 319 then 0 else 1563) else 779)) else
              (if a ≤ 324 then 0 else (if a ≤ 326 then (if a ≤ 325 then 1539 else 1534) else 2753))) else
            (if a ≤ 333 then
              (if a ≤ 330 then (if a ≤ 329 then (if a ≤ 328 then 1525 else 0) else 2387) else (if a ≤ 332 then (if a ≤ 331 then 1511 else 1507) else 1502)) else
              (if a ≤ 336 then (if a ≤ 335 then (if a ≤ 334 then 1498 else 1493) else 0) else (if a ≤ 337 then 1484 else 2398)))) else
          (if a ≤ 349 then
            (if a ≤ 344 then
              (if a ≤ 341 then (if a ≤ 340 then (if a ≤ 339 then 0 else 1471) else 0) else (if a ≤ 343 then (if a ≤ 342 then 1462 else 1458) else 1454)) else
              (if a ≤ 347 then (if a ≤ 346 then (if a ≤ 345 then 2519 else 1446) else 1441) else (if a ≤ 348 then 0 else 1433))) else
            (if a ≤ 355 then
              (if a ≤ 352 then (if a ≤ 351 then (if a ≤ 350 then 0 else 753) else 0) else (if a ≤ 354 then (if a ≤ 353 then 1417 else 2825) else 2817)) else
              (if a ≤ 358 then (if a ≤ 357 then (if a ≤ 356 then 2809 else 2802) else 2794) else (if a ≤ 359 then 2786 else 2778)))))))) else
  (if a ≤ 541 then
    (if a ≤ 451 then
      (if a ≤ 406 then
        (if a ≤ 383 then
          (if a ≤ 372 then
            (if a ≤ 366 then
              (if a ≤ 363 then (if a ≤ 362 then (if a ≤ 361 then 2771 else 2763) else 2755) else (if a ≤ 365 then (if a ≤ 364 then 2748 else 2740) else 2733)) else
              (if a ≤ 369 then (if a ≤ 368 then (if a ≤ 367 then 2725 else 2718) else 2711) else (if a ≤ 371 then (if a ≤ 370 then 3231 else 2696) else 2689))) else
            (if a ≤ 378 then
              (if a ≤ 375 then (if a ≤ 374 then (if a ≤ 373 then 2681 else 2674) else 2667) else (if a ≤ 377 then (if a ≤ 376 then 2660 else 2653) else 2646)) else
              (if a ≤ 381 then (if a ≤ 380 then (if a ≤ 379 then 2639 else 2632) else 2625) else (if a ≤ 382 then 2618 else 2611)))) else
          (if a ≤ 395 then
            (if a ≤ 389 then
              (if a ≤ 386 then (if a ≤ 385 then (if a ≤ 384 then 2605 else 3196) else 2591) else (if a ≤ 388 then (if a ≤ 387 then 2584 else 2578) else 2571)) else
              (if a ≤ 392 then (if a ≤ 391 then (if a ≤ 390 then 2565 else 2558) else 2552) else (if a ≤ 394 then (if a ≤ 393 then 2545 else 2539) else 2532))) else
            (if a ≤ 401 then
              (if a ≤ 398 then (if a ≤ 397 then (if a ≤ 396 then 2526 else 2519) else 2513) else (if a ≤ 400 then (if a ≤ 399 then 2507 else 2500) else 2494)) else
              (if a ≤ 404 then (if a ≤ 403 then (if a ≤ 402 then 2488 else 2482) else 2476) else (if a ≤ 405 then 2470 else 2464))))) else
        (if a ≤ 429 then
          (if a ≤ 418 then
            (if a ≤ 412 then
              (if a ≤ 409 then (if a ≤ 408 then (if a ≤ 407 then 2458 else 2451) else 2445) else (if a ≤ 411 then (if a ≤ 410 then 2664 else 2434) else 2428)) else
              (if a ≤ 415 then (if a ≤ 414 then (if a ≤ 413 then 2422 else 2416) else 2410) else (if a ≤ 417 then (if a ≤ 416 then 2404 else 2399) else 3171))) else
            (if a ≤ 424 then
              (if a ≤ 421 then (if a ≤ 420 then (if a ≤ 419 then 2387 else 2381) else 2376) else (if a ≤ 423 then (if a ≤ 422 then 2370 else 2365) else 2359)) else
              (if a ≤ 427 then (if a ≤ 426 then (if a ≤ 425 then 2353 else 4170) else 2342) else (if a ≤ 428 then 2337 else 2332)))) else
          (if a ≤ 440 then
            (if a ≤ 435 then
              (if a ≤ 432 then (if a ≤ 431 then (if a ≤ 430 then 4145 else 2321) else 3473) else (if a ≤ 434 then (if a ≤ 433 then 2310 else 2305) else 2299)) else
              (if a ≤ 438 then (if a ≤ 437 then (if a ≤ 436 then 2294 else 2289) else 4056) else (if a ≤ 439 then 2278 else 2273))) else
            (if a ≤ 446 then
              (if a ≤ 443 then (if a ≤ 442 then (if a ≤ 441 then 2268 else 2263) else 2258) else (if a ≤ 445 then (if a ≤ 444 then 3379 else 2248) else 2243)) else
              (if a ≤ 449 then (if a ≤ 448 then (if a ≤ 447 then 2238 else 2353) else 2228) else (if a ≤ 450 then 2963 else 2218)))))) else
      (if a ≤ 496 then
        (if a ≤ 474 then
          (if a ≤ 463 then
            (if a ≤ 457 then
              (if a ≤ 454 then (if a ≤ 453 then (if a ≤ 452 then 2213 else 2208) else 2203) else (if a ≤ 456 then (if a ≤ 455 then 2377 else 3290) else 2189)) else
              (if a ≤ 460 then (if a ≤ 459 then (if a ≤ 458 then 2184 else 2179) else 2174) else (if a ≤ 462 then (if a ≤ 461 then 2170 else 2887) else 2160))) else
            (if a ≤ 469 then
              (if a ≤ 466 then (if a ≤ 465 then (if a ≤ 464 then 2156 else 3226) else 2146) else (if a ≤ 468 then (if a ≤ 467 then 2142 else 2178) else 2133)) else
              (if a ≤ 472 then (if a ≤ 471 then (if a ≤ 470 then 2128 else 2124) else 2119) else (if a ≤ 473 then 2115 else 2231)))) else
          (if a ≤ 485 then
            (if a ≤ 480 then
              (if a ≤ 477 then (if a ≤ 476 then (if a ≤ 475 then 2106 else 2101) else 2097) else (if a ≤ 479 then (if a ≤ 478 then 2093 else 2088) else 3125)) else
              (if a ≤ 483 then (if a ≤ 482 then (if a ≤ 481 then 2080 else 2075) else 2071) else (if a ≤ 484 then 2067 else 2062))) else
            (if a ≤ 491 then
              (if a ≤ 488 then (if a ≤ 487 then (if a ≤ 486 then 3058 else 2054) else 2050) else (if a ≤ 490 then (if a ≤ 489 then 2045 else 4082) else 2037)) else
              (if a ≤ 494 then (if a ≤ 493 then (if a ≤ 492 then 3049 else 2029) else 2025) else (if a ≤ 495 then 2766 else 2017))))) else
        (if a ≤ 519 then
          (if a ≤ 508 then
            (if a ≤ 502 then
              (if a ≤ 499 then (if a ≤ 498 then (if a ≤ 497 then 2013 else 4906) else 2005) else (if a ≤ 501 then (if a ≤ 500 then 2000 else 1997) else 1993)) else
              (if a ≤ 505 then (if a ≤ 504 then (if a ≤ 503 then 1989 else 3131) else 1981) else (if a ≤ 507 then (if a ≤ 506 then 2096 else 2041) else 1969))) else
            (if a ≤ 514 then
              (if a ≤ 511 then (if a ≤ 510 then (if a ≤ 509 then 1965 else 2996) else 1957) else (if a ≤ 513 then (if a ≤ 512 then 1954 else 2924) else 1946)) else
              (if a ≤ 517 then (if a ≤ 516 then (if a ≤ 515 then 1942 else 1938) else 1935) else (if a ≤ 518 then 3862 else 1927)))) else
          (if a ≤ 530 then
            (if a ≤ 525 then
              (if a ≤ 522 then (if a ≤ 521 then (if a ≤ 520 then 2979 else 1920) else 3832) else (if a ≤ 524 then (if a ≤ 523 then 1913 else 1909) else 2858)) else
              (if a ≤ 528 then (if a ≤ 527 then (if a ≤ 526 then 1902 else 1898) else 2841) else (if a ≤ 529 then 1891 else 3774))) else
            (if a ≤ 536 then
              (if a ≤ 533 then (if a ≤ 532 then (if a ≤ 531 then 1884 else 2486) else 1877) else (if a ≤ 535 then (if a ≤ 534 then 4575 else 1870) else 1866)) else
              (if a ≤ 539 then (if a ≤ 538 then (if a ≤ 537 then 1863 else 1859) else 1856) else (if a ≤ 540 then 3704 else 1849))))))) else
    (if a ≤ 631 then
      (if a ≤ 586 then
        (if a ≤ 564 then
          (if a ≤ 553 then
            (if a ≤ 547 then
              (if a ≤ 544 then (if a ≤ 543 then (if a ≤ 542 then 1846 else 1842) else 1839) else (if a ≤ 546 then (if a ≤ 545 then 1835 else 3664) else 1829)) else
              (if a ≤ 550 then (if a ≤ 549 then (if a ≤ 548 then 1825 else 1822) else 3637) else (if a ≤ 552 then (if a ≤ 551 then 1815 else 2718) else 1809))) else
            (if a ≤ 559 then
              (if a ≤ 556 then (if a ≤ 555 then (if a ≤ 554 then 1806 else 2176) else 1799) else (if a ≤ 558 then (if a ≤ 557 then 1796 else 3585) else 1789)) else
              (if a ≤ 562 then (if a ≤ 561 then (if a ≤ 560 then 3572 else 2674) else 1780) else (if a ≤ 563 then 1777 else 3547)))) else
          (if a ≤ 575 then
            (if a ≤ 570 then
              (if a ≤ 567 then (if a ≤ 566 then (if a ≤ 565 then 1770 else 1767) else 2646) else (if a ≤ 569 then (if a ≤ 568 then 1761 else 1758) else 2632)) else
              (if a ≤ 573 then (if a ≤ 572 then (if a ≤ 571 then 1752 else 4663) else 1746) else (if a ≤ 574 then 1743 else 1740))) else
            (if a ≤ 581 then
              (if a ≤ 578 then (if a ≤ 577 then (if a ≤ 576 then 2605 else 1734) else 1731) else (if a ≤ 580 then (if a ≤ 579 then 1728 else 1725) else 1722)) else
              (if a ≤ 584 then (if a ≤ 583 then (if a ≤ 582 then 2578 else 1716) else 1713) else (if a ≤ 585 then 3521 else 1707))))) else
        (if a ≤ 609 then
          (if a ≤ 598 then
            (if a ≤ 592 then
              (if a ≤ 589 then (if a ≤ 588 then (if a ≤ 587 then 1704 else 2552) else 1698) else (if a ≤ 591 then (if a ≤ 590 then 1695 else 1693) else 1690)) else
              (if a ≤ 595 then (if a ≤ 594 then (if a ≤ 593 then 1687 else 3368) else 1681) else (if a ≤ 597 then (if a ≤ 596 then 1678 else 1676) else 3345))) else
            (if a ≤ 604 then
              (if a ≤ 601 then (if a ≤ 600 then (if a ≤ 599 then 1670 else 2500) else 1664) else (if a ≤ 603 then (if a ≤ 602 then 1662 else 1659) else 1656)) else
              (if a ≤ 607 then (if a ≤ 606 then (if a ≤ 605 then 1653 else 5446) else 1648) else (if a ≤ 608 then 2578 else 2464)))) else
          (if a ≤ 620 then
            (if a ≤ 615 then
              (if a ≤ 612 then (if a ≤ 611 then (if a ≤ 610 then 1640 else 1637) else 3537) else (if a ≤ 614 then (if a ≤ 613 then 1632 else 1629) else 1627)) else
              (if a ≤ 618 then (if a ≤ 617 then (if a ≤ 616 then 3247 else 1621) else 1619) else (if a ≤ 619 then 1616 else 1613))) else
            (if a ≤ 626 then
              (if a ≤ 623 then (if a ≤ 622 then (if a ≤ 621 then 2070 else 1608) else 1606) else (if a ≤ 625 then (if a ≤ 624 then 4233 else 1600) else 1598)) else
              (if a ≤ 629 then (if a ≤ 628 then (if a ≤ 627 then 1615 else 1593) else 1590) else (if a ≤ 630 then 1667 else 1585)))))) else
      (if a ≤ 676 then
        (if a ≤ 654 then
          (if a ≤ 643 then
            (if a ≤ 637 then
              (if a ≤ 634 then (if a ≤ 633 then (if a ≤ 632 then 1583 else 1580) else 1578) else (if a ≤ 636 then (if a ≤ 635 then 1575 else 1775) else 2203)) else
              (if a ≤ 640 then (if a ≤ 639 then (if a ≤ 638 then 3135 else 1565) else 1563) else (if a ≤ 642 then (if a ≤ 641 then 1561 else 2337) else 1556))) else
            (if a ≤ 649 then
              (if a ≤ 646 then (if a ≤ 645 then (if a ≤ 644 then 3106 else 1551) else 3096) else (if a ≤ 648 then (if a ≤ 647 then 1546 else 3116) else 1541)) else
              (if a ≤ 652 then (if a ≤ 651 then (if a ≤ 650 then 1539 else 1537) else 1534) else (if a ≤ 653 then 1532 else 1530)))) else
          (if a ≤ 665 then
            (if a ≤ 660 then
              (if a ≤ 657 then (if a ≤ 656 then (if a ≤ 655 then 1527 else 1525) else 1523) else (if a ≤ 659 then (if a ≤ 658 then 4881 else 1518) else 1768)) else
              (if a ≤ 663 then (if a ≤ 662 then (if a ≤ 661 then 1513 else 1511) else 2263) else (if a ≤ 664 then 1507 else 1504))) else
            (if a ≤ 671 then
              (if a ≤ 668 then (if a ≤ 667 then (if a ≤ 666 then 1502 else 1500) else 1498) else (if a ≤ 670 then (if a ≤ 669 then 1495 else 1493) else 1491)) else
              (if a ≤ 674 then (if a ≤ 673 then (if a ≤ 672 then 3005 else 1486) else 1484) else (if a ≤ 675 then 1482 else 1480))))) else
        (if a ≤ 699 then
          (if a ≤ 688 then
            (if a ≤ 682 then
              (if a ≤ 679 then (if a ≤ 678 then (if a ≤ 677 then 1478 else 4868) else 1473) else (if a ≤ 681 then (if a ≤ 680 then 1471 else 1469) else 4817)) else
              (if a ≤ 685 then (if a ≤ 684 then (if a ≤ 683 then 1465 else 1462) else 1460) else (if a ≤ 687 then (if a ≤ 686 then 1458 else 1456) else 1454))) else
            (if a ≤ 694 then
              (if a ≤ 691 then (if a ≤ 690 then (if a ≤ 689 then 1452 else 1450) else 1448) else (if a ≤ 693 then (if a ≤ 692 then 1446 else 1444) else 1441)) else
              (if a ≤ 697 then (if a ≤ 696 then (if a ≤ 695 then 1439 else 5544) else 1435) else (if a ≤ 698 then 1433 else 1431)))) else
          (if a ≤ 710 then
            (if a ≤ 705 then
              (if a ≤ 702 then (if a ≤ 701 then (if a ≤ 700 then 2858 else 1427) else 2097) else (if a ≤ 704 then (if a ≤ 703 then 1423 else 2841) else 1419)) else
              (if a ≤ 708 then (if a ≤ 707 then (if a ≤ 706 then 1417 else 1415) else 1413) else (if a ≤ 709 then 1411 else 1409))) else
            (if a ≤ 716 then
              (if a ≤ 713 then (if a ≤ 712 then (if a ≤ 711 then 1407 else 1405) else 1403) else (if a ≤ 715 then (if a ≤ 714 then 1401 else 1399) else 1397)) else
              (if a ≤ 719 then (if a ≤ 718 then (if a ≤ 717 then 1395 else 1393) else 1391) else (if a ≤ 720 then 1389 else 1387)))))))))
private theorem cert706 : BlockCertificate 706 721 1000000 weight706 := by decide +kernel
private theorem range706 : CheckedRange 706 721 := checked_range_of_weights weight706 cert706

private def weight722 (a : ℕ) : ℕ :=
  (if a ≤ 369 then
  (if a ≤ 184 then
    (if a ≤ 92 then
      (if a ≤ 46 then
        (if a ≤ 23 then
          0 else
          (if a ≤ 35 then
            (if a ≤ 29 then
              0 else
              (if a ≤ 32 then (if a ≤ 31 then (if a ≤ 30 then 0 else 482) else 0) else 0)) else
            (if a ≤ 41 then
              (if a ≤ 38 then 0 else (if a ≤ 40 then 0 else 676)) else
              0))) else
        (if a ≤ 69 then
          (if a ≤ 58 then
            0 else
            (if a ≤ 64 then
              (if a ≤ 61 then (if a ≤ 60 then (if a ≤ 59 then 1829 else 0) else 0) else 0) else
              (if a ≤ 67 then (if a ≤ 66 then 0 else 1102) else 0))) else
          (if a ≤ 81 then
            (if a ≤ 75 then
              (if a ≤ 72 then (if a ≤ 71 then (if a ≤ 70 then 0 else 1040) else 0) else (if a ≤ 74 then (if a ≤ 73 then 631 else 0) else 0)) else
              0) else
            0))) else
      (if a ≤ 138 then
        (if a ≤ 115 then
          (if a ≤ 104 then
            (if a ≤ 98 then
              (if a ≤ 95 then (if a ≤ 94 then (if a ≤ 93 then 0 else 786) else 0) else 0) else
              0) else
            (if a ≤ 110 then
              (if a ≤ 107 then (if a ≤ 106 then 0 else 2025) else 0) else
              (if a ≤ 113 then (if a ≤ 112 then 0 else 1918) else 0))) else
          0) else
        (if a ≤ 161 then
          (if a ≤ 150 then
            (if a ≤ 144 then
              0 else
              (if a ≤ 147 then (if a ≤ 146 then (if a ≤ 145 then 1952 else 0) else 1134) else (if a ≤ 149 then (if a ≤ 148 then 0 else 1119) else 232))) else
            (if a ≤ 156 then
              (if a ≤ 153 then (if a ≤ 152 then (if a ≤ 151 then 1104 else 0) else 0) else 0) else
              (if a ≤ 159 then (if a ≤ 158 then (if a ≤ 157 then 1062 else 935) else 0) else (if a ≤ 160 then 1042 else 0)))) else
          (if a ≤ 173 then
            (if a ≤ 167 then
              (if a ≤ 164 then (if a ≤ 163 then (if a ≤ 162 then 0 else 1023) else 0) else (if a ≤ 166 then (if a ≤ 165 then 0 else 890) else 999)) else
              (if a ≤ 170 then 0 else (if a ≤ 172 then (if a ≤ 171 then 492 else 0) else 964))) else
            (if a ≤ 179 then
              (if a ≤ 176 then 0 else (if a ≤ 178 then 0 else 932)) else
              (if a ≤ 182 then (if a ≤ 181 then (if a ≤ 180 then 0 else 921) else 179) else (if a ≤ 183 then 911 else 0))))))) else
    (if a ≤ 277 then
      (if a ≤ 231 then
        (if a ≤ 208 then
          (if a ≤ 196 then
            (if a ≤ 190 then
              0 else
              (if a ≤ 193 then (if a ≤ 192 then (if a ≤ 191 then 873 else 0) else 864) else (if a ≤ 195 then (if a ≤ 194 then 761 else 0) else 0))) else
            (if a ≤ 202 then
              (if a ≤ 199 then (if a ≤ 198 then (if a ≤ 197 then 847 else 0) else 838) else (if a ≤ 201 then (if a ≤ 200 then 0 else 830) else 731)) else
              (if a ≤ 205 then (if a ≤ 204 then (if a ≤ 203 then 822 else 0) else 814) else 0))) else
          (if a ≤ 220 then
            (if a ≤ 214 then
              (if a ≤ 211 then (if a ≤ 210 then 0 else 790) else (if a ≤ 213 then (if a ≤ 212 then 0 else 783) else 0)) else
              (if a ≤ 217 then 0 else (if a ≤ 219 then (if a ≤ 218 then 1988 else 0) else 0))) else
            (if a ≤ 226 then
              (if a ≤ 223 then (if a ≤ 222 then (if a ≤ 221 then 51 else 0) else 748) else 0) else
              (if a ≤ 229 then (if a ≤ 228 then (if a ≤ 227 then 735 else 0) else 728) else (if a ≤ 230 then 0 else 35))))) else
        (if a ≤ 254 then
          (if a ≤ 243 then
            (if a ≤ 237 then
              (if a ≤ 234 then (if a ≤ 233 then (if a ≤ 232 then 0 else 716) else 0) else (if a ≤ 236 then (if a ≤ 235 then 1766 else 0) else 583)) else
              (if a ≤ 240 then (if a ≤ 239 then (if a ≤ 238 then 0 else 698) else 0) else (if a ≤ 242 then (if a ≤ 241 then 2075 else 0) else 0))) else
            (if a ≤ 249 then
              (if a ≤ 246 then (if a ≤ 245 then (if a ≤ 244 then 2050 else 2041) else 0) else (if a ≤ 248 then (if a ≤ 247 then 2025 else 2017) else 1894)) else
              (if a ≤ 252 then (if a ≤ 251 then (if a ≤ 250 then 0 else 1993) else 0) else (if a ≤ 253 then 1977 else 1969)))) else
          (if a ≤ 266 then
            (if a ≤ 260 then
              (if a ≤ 257 then (if a ≤ 256 then (if a ≤ 255 then 981 else 1954) else 1946) else (if a ≤ 259 then (if a ≤ 258 then 2982 else 0) else 0)) else
              (if a ≤ 263 then (if a ≤ 262 then (if a ≤ 261 then 1916 else 1909) else 1902) else (if a ≤ 265 then (if a ≤ 264 then 947 else 1476) else 0))) else
            (if a ≤ 272 then
              (if a ≤ 269 then (if a ≤ 268 then (if a ≤ 267 then 0 else 1866) else 1859) else (if a ≤ 271 then (if a ≤ 270 then 0 else 1846) else 786)) else
              (if a ≤ 275 then (if a ≤ 274 then (if a ≤ 273 then 0 else 1825) else 0) else (if a ≤ 276 then 906 else 1806)))))) else
      (if a ≤ 323 then
        (if a ≤ 300 then
          (if a ≤ 289 then
            (if a ≤ 283 then
              (if a ≤ 280 then (if a ≤ 279 then (if a ≤ 278 then 1799 else 897) else 0) else (if a ≤ 282 then (if a ≤ 281 then 1780 else 0) else 1767)) else
              (if a ≤ 286 then (if a ≤ 285 then (if a ≤ 284 then 1761 else 1035) else 1749) else (if a ≤ 288 then (if a ≤ 287 then 843 else 869) else 0))) else
            (if a ≤ 295 then
              (if a ≤ 292 then (if a ≤ 291 then (if a ≤ 290 then 1725 else 1621) else 1713) else (if a ≤ 294 then (if a ≤ 293 then 1707 else 851) else 801)) else
              (if a ≤ 298 then (if a ≤ 297 then (if a ≤ 296 then 1690 else 842) else 1678) else 0))) else
          (if a ≤ 312 then
            (if a ≤ 306 then
              (if a ≤ 303 then (if a ≤ 302 then (if a ≤ 301 then 1662 else 1656) else 1556) else (if a ≤ 305 then (if a ≤ 304 then 2338 else 1640) else 0)) else
              (if a ≤ 309 then (if a ≤ 308 then (if a ≤ 307 then 1629 else 0) else 0) else (if a ≤ 311 then (if a ≤ 310 then 2663 else 1608) else 962))) else
            (if a ≤ 318 then
              (if a ≤ 315 then (if a ≤ 314 then (if a ≤ 313 then 1598 else 1593) else 0) else (if a ≤ 317 then (if a ≤ 316 then 1583 else 1578) else 2419)) else
              (if a ≤ 321 then (if a ≤ 320 then (if a ≤ 319 then 0 else 1563) else 779) else (if a ≤ 322 then 2587 else 0))))) else
        (if a ≤ 346 then
          (if a ≤ 335 then
            (if a ≤ 329 then
              (if a ≤ 326 then (if a ≤ 325 then (if a ≤ 324 then 0 else 1539) else 1534) else (if a ≤ 328 then (if a ≤ 327 then 1530 else 1525) else 1520)) else
              (if a ≤ 332 then (if a ≤ 331 then (if a ≤ 330 then 0 else 1511) else 1507) else (if a ≤ 334 then (if a ≤ 333 then 0 else 1498) else 1493))) else
            (if a ≤ 341 then
              (if a ≤ 338 then (if a ≤ 337 then (if a ≤ 336 then 0 else 1484) else 884) else 0) else
              (if a ≤ 344 then (if a ≤ 343 then 0 else 1454) else (if a ≤ 345 then 2533 else 1446)))) else
          (if a ≤ 358 then
            (if a ≤ 352 then
              (if a ≤ 349 then (if a ≤ 348 then (if a ≤ 347 then 1441 else 0) else 1433) else (if a ≤ 351 then (if a ≤ 350 then 1429 else 1514) else 1421)) else
              (if a ≤ 355 then (if a ≤ 354 then (if a ≤ 353 then 1417 else 1648) else 1409) else (if a ≤ 357 then (if a ≤ 356 then 1405 else 0) else 1397))) else
            (if a ≤ 364 then
              (if a ≤ 361 then (if a ≤ 360 then (if a ≤ 359 then 1393 else 0) else 1386) else (if a ≤ 363 then (if a ≤ 362 then 2763 else 2755) else 2748)) else
              (if a ≤ 367 then (if a ≤ 366 then (if a ≤ 365 then 2740 else 2733) else 2725) else (if a ≤ 368 then 2718 else 2711)))))))) else
  (if a ≤ 554 then
    (if a ≤ 462 then
      (if a ≤ 416 then
        (if a ≤ 393 then
          (if a ≤ 381 then
            (if a ≤ 375 then
              (if a ≤ 372 then (if a ≤ 371 then (if a ≤ 370 then 3231 else 2696) else 2689) else (if a ≤ 374 then (if a ≤ 373 then 2681 else 2674) else 2667)) else
              (if a ≤ 378 then (if a ≤ 377 then (if a ≤ 376 then 2660 else 2653) else 2646) else (if a ≤ 380 then (if a ≤ 379 then 2639 else 2632) else 2625))) else
            (if a ≤ 387 then
              (if a ≤ 384 then (if a ≤ 383 then (if a ≤ 382 then 2618 else 2611) else 2605) else (if a ≤ 386 then (if a ≤ 385 then 3161 else 2591) else 2584)) else
              (if a ≤ 390 then (if a ≤ 389 then (if a ≤ 388 then 2578 else 2571) else 2565) else (if a ≤ 392 then (if a ≤ 391 then 2558 else 2552) else 2545)))) else
          (if a ≤ 405 then
            (if a ≤ 399 then
              (if a ≤ 396 then (if a ≤ 395 then (if a ≤ 394 then 2539 else 2532) else 2526) else (if a ≤ 398 then (if a ≤ 397 then 2519 else 2513) else 2507)) else
              (if a ≤ 402 then (if a ≤ 401 then (if a ≤ 400 then 2500 else 2494) else 2488) else (if a ≤ 404 then (if a ≤ 403 then 2482 else 2476) else 2470))) else
            (if a ≤ 411 then
              (if a ≤ 408 then (if a ≤ 407 then (if a ≤ 406 then 2464 else 2458) else 2451) else (if a ≤ 410 then (if a ≤ 409 then 2445 else 2440) else 2434)) else
              (if a ≤ 414 then (if a ≤ 413 then (if a ≤ 412 then 2428 else 2422) else 2416) else (if a ≤ 415 then 2410 else 2404))))) else
        (if a ≤ 439 then
          (if a ≤ 428 then
            (if a ≤ 422 then
              (if a ≤ 419 then (if a ≤ 418 then (if a ≤ 417 then 2399 else 2478) else 2387) else (if a ≤ 421 then (if a ≤ 420 then 2381 else 2376) else 2370)) else
              (if a ≤ 425 then (if a ≤ 424 then (if a ≤ 423 then 2365 else 2359) else 2353) else (if a ≤ 427 then (if a ≤ 426 then 2348 else 2342) else 2337))) else
            (if a ≤ 434 then
              (if a ≤ 431 then (if a ≤ 430 then (if a ≤ 429 then 2332 else 2326) else 2321) else (if a ≤ 433 then (if a ≤ 432 then 2315 else 2310) else 2305)) else
              (if a ≤ 437 then (if a ≤ 436 then (if a ≤ 435 then 2299 else 2294) else 2289) else (if a ≤ 438 then 3425 else 2278)))) else
          (if a ≤ 451 then
            (if a ≤ 445 then
              (if a ≤ 442 then (if a ≤ 441 then (if a ≤ 440 then 2273 else 2268) else 2263) else (if a ≤ 444 then (if a ≤ 443 then 2258 else 3379) else 2248)) else
              (if a ≤ 448 then (if a ≤ 447 then (if a ≤ 446 then 2243 else 2238) else 2233) else (if a ≤ 450 then (if a ≤ 449 then 2228 else 2963) else 2218))) else
            (if a ≤ 457 then
              (if a ≤ 454 then (if a ≤ 453 then (if a ≤ 452 then 2213 else 2208) else 2203) else (if a ≤ 456 then (if a ≤ 455 then 2198 else 2598) else 2189)) else
              (if a ≤ 460 then (if a ≤ 459 then (if a ≤ 458 then 2184 else 3268) else 2975) else (if a ≤ 461 then 2170 else 3019)))))) else
      (if a ≤ 508 then
        (if a ≤ 485 then
          (if a ≤ 474 then
            (if a ≤ 468 then
              (if a ≤ 465 then (if a ≤ 464 then (if a ≤ 463 then 2160 else 2156) else 2177) else (if a ≤ 467 then (if a ≤ 466 then 2146 else 2142) else 3045)) else
              (if a ≤ 471 then (if a ≤ 470 then (if a ≤ 469 then 2133 else 2128) else 2124) else (if a ≤ 473 then (if a ≤ 472 then 2119 else 2115) else 2231))) else
            (if a ≤ 480 then
              (if a ≤ 477 then (if a ≤ 476 then (if a ≤ 475 then 2106 else 2370) else 2097) else (if a ≤ 479 then (if a ≤ 478 then 2093 else 2088) else 2084)) else
              (if a ≤ 483 then (if a ≤ 482 then (if a ≤ 481 then 2080 else 2075) else 2071) else (if a ≤ 484 then 4133 else 2062)))) else
          (if a ≤ 497 then
            (if a ≤ 491 then
              (if a ≤ 488 then (if a ≤ 487 then (if a ≤ 486 then 4116 else 2054) else 2050) else (if a ≤ 490 then (if a ≤ 489 then 2045 else 2041) else 2037)) else
              (if a ≤ 494 then (if a ≤ 493 then (if a ≤ 492 then 4066 else 2029) else 2025) else (if a ≤ 496 then (if a ≤ 495 then 2766 else 2017) else 2013))) else
            (if a ≤ 503 then
              (if a ≤ 500 then (if a ≤ 499 then (if a ≤ 498 then 2123 else 2005) else 4000) else (if a ≤ 502 then (if a ≤ 501 then 1997 else 1993) else 1989)) else
              (if a ≤ 506 then (if a ≤ 505 then (if a ≤ 504 then 3969 else 1981) else 1977) else (if a ≤ 507 then 2959 else 1969))))) else
        (if a ≤ 531 then
          (if a ≤ 520 then
            (if a ≤ 514 then
              (if a ≤ 511 then (if a ≤ 510 then (if a ≤ 509 then 1965 else 2942) else 1957) else (if a ≤ 513 then (if a ≤ 512 then 1954 else 2433) else 1946)) else
              (if a ≤ 517 then (if a ≤ 516 then (if a ≤ 515 then 1942 else 2907) else 1935) else (if a ≤ 519 then (if a ≤ 518 then 3862 else 1927) else 3847))) else
            (if a ≤ 526 then
              (if a ≤ 523 then (if a ≤ 522 then (if a ≤ 521 then 1920 else 1916) else 1913) else (if a ≤ 525 then (if a ≤ 524 then 1909 else 2858) else 1902)) else
              (if a ≤ 529 then (if a ≤ 528 then (if a ≤ 527 then 1898 else 2841) else 1891) else (if a ≤ 530 then 2299 else 1884)))) else
          (if a ≤ 543 then
            (if a ≤ 537 then
              (if a ≤ 534 then (if a ≤ 533 then (if a ≤ 532 then 3760 else 1877) else 4575) else (if a ≤ 536 then (if a ≤ 535 then 1870 else 1866) else 1863)) else
              (if a ≤ 540 then (if a ≤ 539 then (if a ≤ 538 then 1859 else 1856) else 3829) else (if a ≤ 542 then (if a ≤ 541 then 1849 else 1846) else 1842))) else
            (if a ≤ 549 then
              (if a ≤ 546 then (if a ≤ 545 then (if a ≤ 544 then 2892 else 1835) else 3664) else (if a ≤ 548 then (if a ≤ 547 then 1829 else 1825) else 1822)) else
              (if a ≤ 552 then (if a ≤ 551 then (if a ≤ 550 then 3637 else 1815) else 2718) else (if a ≤ 553 then 1809 else 1806))))))) else
    (if a ≤ 647 then
      (if a ≤ 601 then
        (if a ≤ 578 then
          (if a ≤ 566 then
            (if a ≤ 560 then
              (if a ≤ 557 then (if a ≤ 556 then (if a ≤ 555 then 2176 else 1799) else 1796) else (if a ≤ 559 then (if a ≤ 558 then 2689 else 1789) else 3692)) else
              (if a ≤ 563 then (if a ≤ 562 then (if a ≤ 561 then 2674 else 1780) else 1777) else (if a ≤ 565 then (if a ≤ 564 then 3547 else 1770) else 1767))) else
            (if a ≤ 572 then
              (if a ≤ 569 then (if a ≤ 568 then (if a ≤ 567 then 2646 else 1761) else 1758) else (if a ≤ 571 then (if a ≤ 570 then 3251 else 1752) else 1749)) else
              (if a ≤ 575 then (if a ≤ 574 then (if a ≤ 573 then 1746 else 2643) else 1740) else (if a ≤ 577 then (if a ≤ 576 then 2605 else 1734) else 3461)))) else
          (if a ≤ 590 then
            (if a ≤ 584 then
              (if a ≤ 581 then (if a ≤ 580 then (if a ≤ 579 then 1728 else 1725) else 1722) else (if a ≤ 583 then (if a ≤ 582 then 1817 else 1716) else 1713)) else
              (if a ≤ 587 then (if a ≤ 586 then (if a ≤ 585 then 2565 else 1707) else 1704) else (if a ≤ 589 then (if a ≤ 588 then 2552 else 1698) else 2590))) else
            (if a ≤ 596 then
              (if a ≤ 593 then (if a ≤ 592 then (if a ≤ 591 then 1693 else 1690) else 1687) else (if a ≤ 595 then (if a ≤ 594 then 2526 else 2550) else 1678)) else
              (if a ≤ 599 then (if a ≤ 598 then (if a ≤ 597 then 1676 else 3345) else 1670) else (if a ≤ 600 then 3473 else 1664))))) else
        (if a ≤ 624 then
          (if a ≤ 613 then
            (if a ≤ 607 then
              (if a ≤ 604 then (if a ≤ 603 then (if a ≤ 602 then 1662 else 1659) else 1656) else (if a ≤ 606 then (if a ≤ 605 then 1653 else 1745) else 1648)) else
              (if a ≤ 610 then (if a ≤ 609 then (if a ≤ 608 then 1645 else 1643) else 1640) else (if a ≤ 612 then (if a ≤ 611 then 1637 else 3268) else 1632))) else
            (if a ≤ 619 then
              (if a ≤ 616 then (if a ≤ 615 then (if a ≤ 614 then 1629 else 1627) else 3476) else (if a ≤ 618 then (if a ≤ 617 then 1621 else 3953) else 1616)) else
              (if a ≤ 622 then (if a ≤ 621 then (if a ≤ 620 then 1613 else 2416) else 1608) else (if a ≤ 623 then 1606 else 2404)))) else
          (if a ≤ 636 then
            (if a ≤ 630 then
              (if a ≤ 627 then (if a ≤ 626 then (if a ≤ 625 then 1600 else 1598) else 2307) else (if a ≤ 629 then (if a ≤ 628 then 1593 else 1590) else 4286)) else
              (if a ≤ 633 then (if a ≤ 632 then (if a ≤ 631 then 1585 else 1583) else 1580) else (if a ≤ 635 then (if a ≤ 634 then 1578 else 1575) else 2359))) else
            (if a ≤ 642 then
              (if a ≤ 639 then (if a ≤ 638 then (if a ≤ 637 then 2203 else 3135) else 1565) else (if a ≤ 641 then (if a ≤ 640 then 1563 else 1561) else 2337)) else
              (if a ≤ 645 then (if a ≤ 644 then (if a ≤ 643 then 1556 else 1555) else 2326) else (if a ≤ 646 then 3096 else 1546)))))) else
      (if a ≤ 693 then
        (if a ≤ 670 then
          (if a ≤ 659 then
            (if a ≤ 653 then
              (if a ≤ 650 then (if a ≤ 649 then (if a ≤ 648 then 3116 else 1541) else 1539) else (if a ≤ 652 then (if a ≤ 651 then 2305 else 1534) else 1532)) else
              (if a ≤ 656 then (if a ≤ 655 then (if a ≤ 654 then 1530 else 1527) else 1525) else (if a ≤ 658 then (if a ≤ 657 then 1523 else 1520) else 1518))) else
            (if a ≤ 665 then
              (if a ≤ 662 then (if a ≤ 661 then (if a ≤ 660 then 3295 else 1513) else 1511) else (if a ≤ 664 then (if a ≤ 663 then 2212 else 1507) else 1504)) else
              (if a ≤ 668 then (if a ≤ 667 then (if a ≤ 666 then 3456 else 1500) else 1498) else (if a ≤ 669 then 1495 else 1493)))) else
          (if a ≤ 682 then
            (if a ≤ 676 then
              (if a ≤ 673 then (if a ≤ 672 then (if a ≤ 671 then 1491 else 3005) else 1486) else (if a ≤ 675 then (if a ≤ 674 then 1484 else 1482) else 2076)) else
              (if a ≤ 679 then (if a ≤ 678 then (if a ≤ 677 then 1478 else 2950) else 1473) else (if a ≤ 681 then (if a ≤ 680 then 2942 else 1469) else 2933))) else
            (if a ≤ 688 then
              (if a ≤ 685 then (if a ≤ 684 then (if a ≤ 683 then 1465 else 2924) else 1460) else (if a ≤ 687 then (if a ≤ 686 then 2916 else 1456) else 1454)) else
              (if a ≤ 691 then (if a ≤ 690 then (if a ≤ 689 then 1452 else 1450) else 1448) else (if a ≤ 692 then 1446 else 1444))))) else
        (if a ≤ 716 then
          (if a ≤ 705 then
            (if a ≤ 699 then
              (if a ≤ 696 then (if a ≤ 695 then (if a ≤ 694 then 1441 else 1439) else 4742) else (if a ≤ 698 then (if a ≤ 697 then 1435 else 1433) else 1431)) else
              (if a ≤ 702 then (if a ≤ 701 then (if a ≤ 700 then 1429 else 1427) else 1425) else (if a ≤ 704 then (if a ≤ 703 then 1423 else 1421) else 1419))) else
            (if a ≤ 711 then
              (if a ≤ 708 then (if a ≤ 707 then (if a ≤ 706 then 1417 else 1415) else 2119) else (if a ≤ 710 then (if a ≤ 709 then 1411 else 1409) else 1407)) else
              (if a ≤ 714 then (if a ≤ 713 then (if a ≤ 712 then 1405 else 1403) else 3486) else (if a ≤ 715 then 1399 else 1397)))) else
          (if a ≤ 728 then
            (if a ≤ 722 then
              (if a ≤ 719 then (if a ≤ 718 then (if a ≤ 717 then 1395 else 1393) else 1391) else (if a ≤ 721 then (if a ≤ 720 then 2778 else 1387) else 1386)) else
              (if a ≤ 725 then (if a ≤ 724 then (if a ≤ 723 then 1384 else 1382) else 1380) else (if a ≤ 727 then (if a ≤ 726 then 1378 else 1376) else 1374))) else
            (if a ≤ 734 then
              (if a ≤ 731 then (if a ≤ 730 then (if a ≤ 729 then 1372 else 1370) else 1368) else (if a ≤ 733 then (if a ≤ 732 then 1367 else 1365) else 1363)) else
              (if a ≤ 737 then (if a ≤ 736 then (if a ≤ 735 then 1361 else 1359) else 1357) else (if a ≤ 738 then 1356 else 1354)))))))))
private theorem cert722 : BlockCertificate 722 739 1000000 weight722 := by decide +kernel
private theorem range722 : CheckedRange 722 739 := checked_range_of_weights weight722 cert722

theorem window_706_739 : CheckedRange 706 739 :=
  (adjacent_ranges range706 range722)

end Erdos542Packing
