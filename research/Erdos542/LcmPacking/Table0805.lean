module
public import Blocks

public section
namespace Erdos542Packing
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def weight805 (a : ℕ) : ℕ :=
  (if a ≤ 411 then
  (if a ≤ 205 then
    (if a ≤ 102 then
      (if a ≤ 51 then
        (if a ≤ 25 then
          0 else
          (if a ≤ 38 then
            (if a ≤ 32 then
              (if a ≤ 29 then 0 else (if a ≤ 31 then (if a ≤ 30 then 0 else 517) else 0)) else
              0) else
            0)) else
        (if a ≤ 77 then
          (if a ≤ 64 then
            (if a ≤ 58 then
              0 else
              (if a ≤ 61 then 0 else (if a ≤ 63 then (if a ≤ 62 then 301 else 0) else 0))) else
            0) else
          (if a ≤ 90 then
            (if a ≤ 84 then
              (if a ≤ 81 then (if a ≤ 79 then (if a ≤ 78 then 0 else 935) else 0) else (if a ≤ 83 then (if a ≤ 82 then 0 else 555) else 0)) else
              0) else
            0))) else
      (if a ≤ 154 then
        (if a ≤ 128 then
          (if a ≤ 115 then
            0 else
            (if a ≤ 122 then
              (if a ≤ 119 then (if a ≤ 117 then 0 else (if a ≤ 118 then 526 else 0)) else 0) else
              0)) else
          0) else
        (if a ≤ 180 then
          (if a ≤ 167 then
            (if a ≤ 161 then
              0 else
              (if a ≤ 164 then (if a ≤ 163 then (if a ≤ 162 then 0 else 1023) else 477) else (if a ≤ 166 then 0 else 999))) else
            (if a ≤ 174 then
              (if a ≤ 171 then (if a ≤ 169 then (if a ≤ 168 then 1 else 0) else (if a ≤ 170 then 0 else 975)) else (if a ≤ 173 then (if a ≤ 172 then 0 else 964) else 0)) else
              (if a ≤ 177 then (if a ≤ 176 then (if a ≤ 175 then 832 else 0) else 0) else (if a ≤ 179 then (if a ≤ 178 then 0 else 932) else 0)))) else
          (if a ≤ 193 then
            (if a ≤ 187 then
              (if a ≤ 184 then (if a ≤ 182 then (if a ≤ 181 then 921 else 0) else 0) else 0) else
              (if a ≤ 190 then 0 else (if a ≤ 192 then (if a ≤ 191 then 873 else 0) else 864))) else
            (if a ≤ 199 then
              (if a ≤ 196 then 0 else (if a ≤ 198 then (if a ≤ 197 then 847 else 0) else 838)) else
              (if a ≤ 202 then (if a ≤ 201 then 0 else 731) else 0)))))) else
    (if a ≤ 308 then
      (if a ≤ 257 then
        (if a ≤ 231 then
          (if a ≤ 218 then
            (if a ≤ 212 then
              (if a ≤ 209 then (if a ≤ 207 then (if a ≤ 206 then 717 else 0) else 0) else (if a ≤ 211 then (if a ≤ 210 then 0 else 790) else 0)) else
              (if a ≤ 215 then (if a ≤ 214 then (if a ≤ 213 then 783 else 690) else 776) else (if a ≤ 217 then 0 else 678))) else
            (if a ≤ 225 then
              (if a ≤ 222 then (if a ≤ 220 then (if a ≤ 219 then 762 else 0) else 0) else (if a ≤ 224 then (if a ≤ 223 then 748 else 0) else 0)) else
              (if a ≤ 228 then (if a ≤ 227 then (if a ≤ 226 then 0 else 735) else 0) else (if a ≤ 230 then (if a ≤ 229 then 728 else 0) else 0)))) else
          (if a ≤ 244 then
            (if a ≤ 238 then
              (if a ≤ 235 then (if a ≤ 233 then (if a ≤ 232 then 719 else 716) else (if a ≤ 234 then 0 else 1299)) else (if a ≤ 237 then (if a ≤ 236 then 0 else 704) else 0)) else
              (if a ≤ 241 then (if a ≤ 240 then (if a ≤ 239 then 698 else 0) else 692) else (if a ≤ 243 then 0 else 508))) else
            (if a ≤ 251 then
              (if a ≤ 248 then (if a ≤ 246 then (if a ≤ 245 then 0 else 409) else (if a ≤ 247 then 675 else 673)) else (if a ≤ 250 then 0 else 665)) else
              (if a ≤ 254 then 0 else (if a ≤ 256 then 0 else 649))))) else
        (if a ≤ 283 then
          (if a ≤ 270 then
            (if a ≤ 264 then
              (if a ≤ 261 then (if a ≤ 259 then (if a ≤ 258 then 0 else 644) else 0) else (if a ≤ 263 then (if a ≤ 262 then 1654 else 634) else 0)) else
              (if a ≤ 267 then 0 else (if a ≤ 269 then (if a ≤ 268 then 622 else 1859) else 1065))) else
            (if a ≤ 277 then
              (if a ≤ 274 then (if a ≤ 272 then (if a ≤ 271 then 1846 else 1839) else (if a ≤ 273 then 0 else 1825)) else (if a ≤ 276 then (if a ≤ 275 then 1819 else 906) else 1806)) else
              (if a ≤ 280 then (if a ≤ 279 then (if a ≤ 278 then 1799 else 1690) else 0) else (if a ≤ 282 then (if a ≤ 281 then 1780 else 0) else 1767)))) else
          (if a ≤ 296 then
            (if a ≤ 290 then
              (if a ≤ 287 then (if a ≤ 285 then (if a ≤ 284 then 1761 else 0) else (if a ≤ 286 then 1749 else 0)) else (if a ≤ 289 then (if a ≤ 288 then 0 else 1731) else 0)) else
              (if a ≤ 293 then (if a ≤ 292 then (if a ≤ 291 then 0 else 1713) else 1707) else (if a ≤ 295 then (if a ≤ 294 then 851 else 1326) else 1690))) else
            (if a ≤ 302 then
              (if a ≤ 299 then (if a ≤ 298 then (if a ≤ 297 then 842 else 1678) else 1673) else (if a ≤ 301 then 0 else 1656)) else
              (if a ≤ 305 then (if a ≤ 304 then (if a ≤ 303 then 0 else 1128) else 0) else (if a ≤ 307 then (if a ≤ 306 then 817 else 1629) else 0)))))) else
      (if a ≤ 360 then
        (if a ≤ 334 then
          (if a ≤ 321 then
            (if a ≤ 315 then
              (if a ≤ 312 then (if a ≤ 310 then (if a ≤ 309 then 1526 else 1332) else (if a ≤ 311 then 1608 else 0)) else (if a ≤ 314 then (if a ≤ 313 then 1598 else 1593) else 0)) else
              (if a ≤ 318 then (if a ≤ 317 then (if a ≤ 316 then 1583 else 1578) else 0) else (if a ≤ 320 then 0 else 1469))) else
            (if a ≤ 328 then
              (if a ≤ 325 then (if a ≤ 323 then (if a ≤ 322 then 0 else 1548) else (if a ≤ 324 then 772 else 0)) else (if a ≤ 327 then (if a ≤ 326 then 1534 else 1442) else 1525)) else
              (if a ≤ 331 then (if a ≤ 330 then (if a ≤ 329 then 0 else 1518) else 1511) else (if a ≤ 333 then (if a ≤ 332 then 1507 else 2233) else 1498)))) else
          (if a ≤ 347 then
            (if a ≤ 341 then
              (if a ≤ 338 then (if a ≤ 336 then (if a ≤ 335 then 0 else 720) else (if a ≤ 337 then 1484 else 0)) else (if a ≤ 340 then (if a ≤ 339 then 0 else 1471) else 1467)) else
              (if a ≤ 344 then (if a ≤ 343 then 0 else 1454) else (if a ≤ 346 then (if a ≤ 345 then 1367 else 1446) else 1441))) else
            (if a ≤ 354 then
              (if a ≤ 351 then (if a ≤ 349 then (if a ≤ 348 then 1757 else 1433) else (if a ≤ 350 then 1550 else 0)) else (if a ≤ 353 then (if a ≤ 352 then 0 else 1417) else 1648)) else
              (if a ≤ 357 then (if a ≤ 356 then (if a ≤ 355 then 1409 else 1405) else 0) else (if a ≤ 359 then (if a ≤ 358 then 1397 else 1393) else 834))))) else
        (if a ≤ 386 then
          (if a ≤ 373 then
            (if a ≤ 367 then
              (if a ≤ 364 then (if a ≤ 362 then (if a ≤ 361 then 1386 else 1382) else (if a ≤ 363 then 1378 else 793)) else (if a ≤ 366 then (if a ≤ 365 then 1370 else 2102) else 1363)) else
              (if a ≤ 370 then (if a ≤ 369 then (if a ≤ 368 then 1359 else 0) else 2349) else (if a ≤ 372 then (if a ≤ 371 then 0 else 2138) else 1341))) else
            (if a ≤ 380 then
              (if a ≤ 377 then (if a ≤ 375 then (if a ≤ 374 then 0 else 2329) else (if a ≤ 376 then 1330 else 1327)) else (if a ≤ 379 then (if a ≤ 378 then 1637 else 1320) else 0)) else
              (if a ≤ 383 then (if a ≤ 382 then (if a ≤ 381 then 0 else 1309) else 1306) else (if a ≤ 385 then (if a ≤ 384 then 0 else 1299) else 1296)))) else
          (if a ≤ 399 then
            (if a ≤ 393 then
              (if a ≤ 390 then (if a ≤ 388 then (if a ≤ 387 then 0 else 1289) else (if a ≤ 389 then 1286 else 0)) else (if a ≤ 392 then (if a ≤ 391 then 1279 else 1276) else 1273)) else
              (if a ≤ 396 then (if a ≤ 395 then (if a ≤ 394 then 1270 else 1266) else 1263) else (if a ≤ 398 then (if a ≤ 397 then 1260 else 1257) else 0))) else
            (if a ≤ 405 then
              (if a ≤ 402 then (if a ≤ 401 then (if a ≤ 400 then 0 else 1247) else 2073) else (if a ≤ 404 then (if a ≤ 403 then 2482 else 2476) else 2470)) else
              (if a ≤ 408 then (if a ≤ 407 then (if a ≤ 406 then 2464 else 2458) else 2451) else (if a ≤ 410 then (if a ≤ 409 then 2445 else 2440) else 2434)))))))) else
  (if a ≤ 617 then
    (if a ≤ 514 then
      (if a ≤ 463 then
        (if a ≤ 437 then
          (if a ≤ 424 then
            (if a ≤ 418 then
              (if a ≤ 415 then (if a ≤ 413 then (if a ≤ 412 then 2428 else 2422) else (if a ≤ 414 then 3221 else 2410)) else (if a ≤ 417 then (if a ≤ 416 then 2404 else 2399) else 2393)) else
              (if a ≤ 421 then (if a ≤ 420 then (if a ≤ 419 then 2387 else 2381) else 2376) else (if a ≤ 423 then (if a ≤ 422 then 2370 else 2365) else 2359))) else
            (if a ≤ 431 then
              (if a ≤ 428 then (if a ≤ 426 then (if a ≤ 425 then 2353 else 2348) else (if a ≤ 427 then 2342 else 2337)) else (if a ≤ 430 then (if a ≤ 429 then 2332 else 2326) else 2321)) else
              (if a ≤ 434 then (if a ≤ 433 then (if a ≤ 432 then 2315 else 2310) else 3073) else (if a ≤ 436 then (if a ≤ 435 then 2299 else 2294) else 2289)))) else
          (if a ≤ 450 then
            (if a ≤ 444 then
              (if a ≤ 441 then (if a ≤ 439 then (if a ≤ 438 then 2284 else 2278) else (if a ≤ 440 then 2273 else 2268)) else (if a ≤ 443 then (if a ≤ 442 then 2263 else 2258) else 2253)) else
              (if a ≤ 447 then (if a ≤ 446 then (if a ≤ 445 then 2248 else 2243) else 2238) else (if a ≤ 449 then (if a ≤ 448 then 2233 else 2228) else 2223))) else
            (if a ≤ 457 then
              (if a ≤ 454 then (if a ≤ 452 then (if a ≤ 451 then 2218 else 2213) else (if a ≤ 453 then 2208 else 2203)) else (if a ≤ 456 then (if a ≤ 455 then 2733 else 2193) else 2189)) else
              (if a ≤ 460 then (if a ≤ 459 then (if a ≤ 458 then 2184 else 2179) else 2816) else (if a ≤ 462 then (if a ≤ 461 then 2170 else 2165) else 2160))))) else
        (if a ≤ 489 then
          (if a ≤ 476 then
            (if a ≤ 470 then
              (if a ≤ 467 then (if a ≤ 465 then (if a ≤ 464 then 2156 else 2151) else (if a ≤ 466 then 2146 else 2142)) else (if a ≤ 469 then (if a ≤ 468 then 2137 else 2133) else 2128)) else
              (if a ≤ 473 then (if a ≤ 472 then (if a ≤ 471 then 2124 else 2119) else 2115) else (if a ≤ 475 then (if a ≤ 474 then 2110 else 2106) else 2101))) else
            (if a ≤ 483 then
              (if a ≤ 480 then (if a ≤ 478 then (if a ≤ 477 then 2097 else 2093) else (if a ≤ 479 then 2088 else 2084)) else (if a ≤ 482 then (if a ≤ 481 then 2080 else 2075) else 2071)) else
              (if a ≤ 486 then (if a ≤ 485 then (if a ≤ 484 then 3294 else 2062) else 3087) else (if a ≤ 488 then (if a ≤ 487 then 2054 else 2050) else 2045)))) else
          (if a ≤ 502 then
            (if a ≤ 496 then
              (if a ≤ 493 then (if a ≤ 491 then (if a ≤ 490 then 2550 else 2037) else (if a ≤ 492 then 2573 else 2029)) else (if a ≤ 495 then (if a ≤ 494 then 2025 else 2045) else 2017)) else
              (if a ≤ 499 then (if a ≤ 498 then (if a ≤ 497 then 2013 else 3013) else 2005) else (if a ≤ 501 then (if a ≤ 500 then 2739 else 1997) else 1993))) else
            (if a ≤ 508 then
              (if a ≤ 505 then (if a ≤ 504 then (if a ≤ 503 then 1989 else 2976) else 1981) else (if a ≤ 507 then (if a ≤ 506 then 2636 else 2959) else 1969)) else
              (if a ≤ 511 then (if a ≤ 510 then (if a ≤ 509 then 1965 else 2942) else 1957) else (if a ≤ 513 then (if a ≤ 512 then 1954 else 1950) else 1946)))))) else
      (if a ≤ 566 then
        (if a ≤ 540 then
          (if a ≤ 527 then
            (if a ≤ 521 then
              (if a ≤ 518 then (if a ≤ 516 then (if a ≤ 515 then 1942 else 3618) else (if a ≤ 517 then 1935 else 1931)) else (if a ≤ 520 then (if a ≤ 519 then 1927 else 2052) else 1920)) else
              (if a ≤ 524 then (if a ≤ 523 then (if a ≤ 522 then 2555 else 1913) else 1909) else (if a ≤ 526 then (if a ≤ 525 then 1905 else 1902) else 1898))) else
            (if a ≤ 534 then
              (if a ≤ 531 then (if a ≤ 529 then (if a ≤ 528 then 2552 else 1891) else (if a ≤ 530 then 4149 else 1884)) else (if a ≤ 533 then (if a ≤ 532 then 2120 else 1877) else 3327)) else
              (if a ≤ 537 then (if a ≤ 536 then (if a ≤ 535 then 1870 else 1866) else 1863) else (if a ≤ 539 then (if a ≤ 538 then 1859 else 2814) else 2639)))) else
          (if a ≤ 553 then
            (if a ≤ 547 then
              (if a ≤ 544 then (if a ≤ 542 then (if a ≤ 541 then 1849 else 1846) else (if a ≤ 543 then 1842 else 1839)) else (if a ≤ 546 then (if a ≤ 545 then 1835 else 3664) else 1829)) else
              (if a ≤ 550 then (if a ≤ 549 then (if a ≤ 548 then 1825 else 1822) else 1819) else (if a ≤ 552 then (if a ≤ 551 then 1815 else 2718) else 1809))) else
            (if a ≤ 560 then
              (if a ≤ 557 then (if a ≤ 555 then (if a ≤ 554 then 1806 else 1802) else (if a ≤ 556 then 1799 else 1796)) else (if a ≤ 559 then (if a ≤ 558 then 1895 else 1789) else 3572)) else
              (if a ≤ 563 then (if a ≤ 562 then (if a ≤ 561 then 2674 else 1780) else 1777) else (if a ≤ 565 then (if a ≤ 564 then 3547 else 1770) else 1767))))) else
        (if a ≤ 592 then
          (if a ≤ 579 then
            (if a ≤ 573 then
              (if a ≤ 570 then (if a ≤ 568 then (if a ≤ 567 then 2332 else 1761) else (if a ≤ 569 then 1758 else 3509)) else (if a ≤ 572 then (if a ≤ 571 then 1752 else 1749) else 1746)) else
              (if a ≤ 576 then (if a ≤ 575 then (if a ≤ 574 then 3485 else 1740) else 3473) else (if a ≤ 578 then (if a ≤ 577 then 1734 else 1731) else 1728))) else
            (if a ≤ 586 then
              (if a ≤ 583 then (if a ≤ 581 then (if a ≤ 580 then 3449 else 1722) else (if a ≤ 582 then 4198 else 1716)) else (if a ≤ 585 then (if a ≤ 584 then 1713 else 3562) else 1707)) else
              (if a ≤ 589 then (if a ≤ 588 then (if a ≤ 587 then 1704 else 2552) else 1698) else (if a ≤ 591 then (if a ≤ 590 then 2065 else 1693) else 1690)))) else
          (if a ≤ 605 then
            (if a ≤ 599 then
              (if a ≤ 596 then (if a ≤ 594 then (if a ≤ 593 then 1687 else 2526) else (if a ≤ 595 then 2223 else 1678)) else (if a ≤ 598 then (if a ≤ 597 then 1676 else 1673) else 1670)) else
              (if a ≤ 602 then (if a ≤ 601 then (if a ≤ 600 then 3334 else 1664) else 4226) else (if a ≤ 604 then (if a ≤ 603 then 1659 else 1656) else 2217))) else
            (if a ≤ 611 then
              (if a ≤ 608 then (if a ≤ 607 then (if a ≤ 606 then 3301 else 1648) else 2162) else (if a ≤ 610 then (if a ≤ 609 then 3866 else 3279) else 1637)) else
              (if a ≤ 614 then (if a ≤ 613 then (if a ≤ 612 then 2451 else 1632) else 1629) else (if a ≤ 616 then (if a ≤ 615 then 2440 else 3247) else 1621))))))) else
    (if a ≤ 720 then
      (if a ≤ 669 then
        (if a ≤ 643 then
          (if a ≤ 630 then
            (if a ≤ 624 then
              (if a ≤ 621 then (if a ≤ 619 then (if a ≤ 618 then 1711 else 1616) else (if a ≤ 620 then 1895 else 1611)) else (if a ≤ 623 then (if a ≤ 622 then 1608 else 1606) else 3206)) else
              (if a ≤ 627 then (if a ≤ 626 then (if a ≤ 625 then 1600 else 1598) else 2393) else (if a ≤ 629 then (if a ≤ 628 then 1593 else 1590) else 3175))) else
            (if a ≤ 637 then
              (if a ≤ 634 then (if a ≤ 632 then (if a ≤ 631 then 1585 else 1583) else (if a ≤ 633 then 1580 else 1578)) else (if a ≤ 636 then (if a ≤ 635 then 1575 else 3145) else 1847)) else
              (if a ≤ 640 then (if a ≤ 639 then (if a ≤ 638 then 3135 else 1565) else 3256) else (if a ≤ 642 then (if a ≤ 641 then 1561 else 1647) else 1556)))) else
          (if a ≤ 656 then
            (if a ≤ 650 then
              (if a ≤ 647 then (if a ≤ 645 then (if a ≤ 644 then 3106 else 1551) else (if a ≤ 646 then 1548 else 1546)) else (if a ≤ 649 then (if a ≤ 648 then 2315 else 1541) else 3077)) else
              (if a ≤ 653 then (if a ≤ 652 then (if a ≤ 651 then 1537 else 1534) else 1532) else (if a ≤ 655 then (if a ≤ 654 then 1617 else 1527) else 1525))) else
            (if a ≤ 663 then
              (if a ≤ 660 then (if a ≤ 658 then (if a ≤ 657 then 1523 else 3040) else (if a ≤ 659 then 1518 else 2499)) else (if a ≤ 662 then (if a ≤ 661 then 1513 else 1511) else 2263)) else
              (if a ≤ 666 then (if a ≤ 665 then (if a ≤ 664 then 1507 else 2281) else 2253) else (if a ≤ 668 then (if a ≤ 667 then 1500 else 1498) else 1495))))) else
        (if a ≤ 695 then
          (if a ≤ 682 then
            (if a ≤ 676 then
              (if a ≤ 673 then (if a ≤ 671 then (if a ≤ 670 then 3974 else 1491) else (if a ≤ 672 then 2257 else 1486)) else (if a ≤ 675 then (if a ≤ 674 then 1484 else 2223) else 2959)) else
              (if a ≤ 679 then (if a ≤ 678 then (if a ≤ 677 then 1478 else 3604) else 1473) else (if a ≤ 681 then (if a ≤ 680 then 1471 else 1469) else 1467))) else
            (if a ≤ 689 then
              (if a ≤ 686 then (if a ≤ 684 then (if a ≤ 683 then 1465 else 2924) else (if a ≤ 685 then 1460 else 2916)) else (if a ≤ 688 then (if a ≤ 687 then 1456 else 1454) else 1452)) else
              (if a ≤ 692 then (if a ≤ 691 then (if a ≤ 690 then 1533 else 1448) else 1446) else (if a ≤ 694 then (if a ≤ 693 then 2165 else 1441) else 1439)))) else
          (if a ≤ 708 then
            (if a ≤ 702 then
              (if a ≤ 699 then (if a ≤ 697 then (if a ≤ 696 then 1437 else 1435) else (if a ≤ 698 then 1433 else 1431)) else (if a ≤ 701 then (if a ≤ 700 then 1429 else 1427) else 2850)) else
              (if a ≤ 705 then (if a ≤ 704 then (if a ≤ 703 then 1423 else 3131) else 1419) else (if a ≤ 707 then (if a ≤ 706 then 1417 else 1415) else 2119))) else
            (if a ≤ 714 then
              (if a ≤ 711 then (if a ≤ 710 then (if a ≤ 709 then 1411 else 1409) else 1407) else (if a ≤ 713 then (if a ≤ 712 then 1405 else 1403) else 4081)) else
              (if a ≤ 717 then (if a ≤ 716 then (if a ≤ 715 then 1399 else 1397) else 1395) else (if a ≤ 719 then (if a ≤ 718 then 1393 else 1391) else 2084)))))) else
      (if a ≤ 772 then
        (if a ≤ 746 then
          (if a ≤ 733 then
            (if a ≤ 727 then
              (if a ≤ 724 then (if a ≤ 722 then (if a ≤ 721 then 1387 else 1386) else (if a ≤ 723 then 1384 else 1382)) else (if a ≤ 726 then (if a ≤ 725 then 1380 else 1378) else 1376)) else
              (if a ≤ 730 then (if a ≤ 729 then (if a ≤ 728 then 1956 else 1372) else 1370) else (if a ≤ 732 then (if a ≤ 731 then 1368 else 1542) else 1365))) else
            (if a ≤ 740 then
              (if a ≤ 737 then (if a ≤ 735 then (if a ≤ 734 then 1363 else 2064) else (if a ≤ 736 then 1359 else 1357)) else (if a ≤ 739 then (if a ≤ 738 then 2711 else 1354) else 1352)) else
              (if a ≤ 743 then (if a ≤ 742 then (if a ≤ 741 then 1350 else 2696) else 1346) else (if a ≤ 745 then (if a ≤ 744 then 1345 else 1343) else 1341)))) else
          (if a ≤ 759 then
            (if a ≤ 753 then
              (if a ≤ 750 then (if a ≤ 748 then (if a ≤ 747 then 1339 else 2674) else (if a ≤ 749 then 1336 else 1334)) else (if a ≤ 752 then (if a ≤ 751 then 1332 else 1330) else 1329)) else
              (if a ≤ 756 then (if a ≤ 755 then (if a ≤ 754 then 1327 else 1325) else 1323) else (if a ≤ 758 then (if a ≤ 757 then 1322 else 1320) else 1318))) else
            (if a ≤ 766 then
              (if a ≤ 763 then (if a ≤ 761 then (if a ≤ 760 then 2632 else 1315) else (if a ≤ 762 then 4331 else 1311)) else (if a ≤ 765 then (if a ≤ 764 then 1309 else 1308) else 1306)) else
              (if a ≤ 769 then (if a ≤ 768 then (if a ≤ 767 then 1304 else 2605) else 1301) else (if a ≤ 771 then (if a ≤ 770 then 1299 else 1298) else 1296))))) else
        (if a ≤ 798 then
          (if a ≤ 785 then
            (if a ≤ 779 then
              (if a ≤ 776 then (if a ≤ 774 then (if a ≤ 773 then 1294 else 2584) else (if a ≤ 775 then 1291 else 1289)) else (if a ≤ 778 then (if a ≤ 777 then 1288 else 1286) else 1284)) else
              (if a ≤ 782 then (if a ≤ 781 then (if a ≤ 780 then 2565 else 1281) else 1279) else (if a ≤ 784 then (if a ≤ 783 then 1278 else 1276) else 1274))) else
            (if a ≤ 792 then
              (if a ≤ 789 then (if a ≤ 787 then (if a ≤ 786 then 1273 else 1271) else (if a ≤ 788 then 1270 else 1268)) else (if a ≤ 791 then (if a ≤ 790 then 1266 else 1265) else 1263)) else
              (if a ≤ 795 then (if a ≤ 794 then (if a ≤ 793 then 1262 else 1260) else 1258) else (if a ≤ 797 then (if a ≤ 796 then 1257 else 1255) else 3119)))) else
          (if a ≤ 811 then
            (if a ≤ 805 then
              (if a ≤ 802 then (if a ≤ 800 then (if a ≤ 799 then 1252 else 2500) else (if a ≤ 801 then 1249 else 1247)) else (if a ≤ 804 then (if a ≤ 803 then 1246 else 1244) else 1243)) else
              (if a ≤ 808 then (if a ≤ 807 then (if a ≤ 806 then 1241 else 1240) else 1238) else (if a ≤ 810 then (if a ≤ 809 then 1237 else 1235) else 1234))) else
            (if a ≤ 817 then
              (if a ≤ 814 then (if a ≤ 813 then (if a ≤ 812 then 1232 else 1231) else 1229) else (if a ≤ 816 then (if a ≤ 815 then 1227 else 1226) else 1224)) else
              (if a ≤ 820 then (if a ≤ 819 then (if a ≤ 818 then 1223 else 1222) else 1220) else (if a ≤ 822 then (if a ≤ 821 then 1219 else 1217) else 1216)))))))))
private theorem cert805 : BlockCertificate 805 823 1000000 weight805 := by decide +kernel
private theorem range805 : CheckedRange 805 823 := checked_range_of_weights weight805 cert805

private def weight824 (a : ℕ) : ℕ :=
  (if a ≤ 420 then
  (if a ≤ 210 then
    (if a ≤ 105 then
      (if a ≤ 52 then
        0 else
        (if a ≤ 79 then
          (if a ≤ 66 then
            0 else
            (if a ≤ 73 then
              0 else
              (if a ≤ 76 then 0 else (if a ≤ 78 then 0 else 935)))) else
          (if a ≤ 92 then
            (if a ≤ 86 then
              (if a ≤ 83 then (if a ≤ 81 then 0 else (if a ≤ 82 then 0 else 555)) else 0) else
              (if a ≤ 89 then (if a ≤ 88 then 0 else 518) else 0)) else
            (if a ≤ 99 then
              0 else
              (if a ≤ 102 then 0 else (if a ≤ 104 then (if a ≤ 103 then 717 else 0) else 0)))))) else
      (if a ≤ 158 then
        (if a ≤ 132 then
          (if a ≤ 119 then
            (if a ≤ 112 then
              0 else
              (if a ≤ 116 then (if a ≤ 114 then 0 else (if a ≤ 115 then 642 else 0)) else 0)) else
            (if a ≤ 126 then
              0 else
              (if a ≤ 129 then (if a ≤ 128 then (if a ≤ 127 then 1707 else 0) else 0) else 0))) else
          0) else
        (if a ≤ 184 then
          (if a ≤ 171 then
            (if a ≤ 165 then
              0 else
              (if a ≤ 168 then (if a ≤ 167 then (if a ≤ 166 then 0 else 999) else 0) else 0)) else
            (if a ≤ 178 then
              (if a ≤ 175 then (if a ≤ 173 then (if a ≤ 172 then 455 else 964) else 0) else (if a ≤ 177 then 0 else 313)) else
              (if a ≤ 181 then (if a ≤ 180 then (if a ≤ 179 then 932 else 0) else 921) else (if a ≤ 183 then (if a ≤ 182 then 306 else 911) else 0)))) else
          (if a ≤ 197 then
            (if a ≤ 191 then
              (if a ≤ 188 then 0 else (if a ≤ 190 then 0 else 873)) else
              (if a ≤ 194 then (if a ≤ 193 then (if a ≤ 192 then 0 else 864) else 0) else (if a ≤ 196 then 0 else 847))) else
            (if a ≤ 204 then
              (if a ≤ 201 then (if a ≤ 199 then (if a ≤ 198 then 0 else 838) else 0) else (if a ≤ 203 then (if a ≤ 202 then 731 else 0) else 0)) else
              0))))) else
    (if a ≤ 315 then
      (if a ≤ 263 then
        (if a ≤ 237 then
          (if a ≤ 224 then
            (if a ≤ 217 then
              (if a ≤ 214 then (if a ≤ 212 then (if a ≤ 211 then 790 else 787) else (if a ≤ 213 then 783 else 0)) else 0) else
              (if a ≤ 221 then (if a ≤ 219 then (if a ≤ 218 then 678 else 762) else (if a ≤ 220 then 0 else 226)) else (if a ≤ 223 then (if a ≤ 222 then 0 else 748) else 0))) else
            (if a ≤ 231 then
              (if a ≤ 228 then (if a ≤ 226 then 0 else (if a ≤ 227 then 735 else 0)) else (if a ≤ 230 then (if a ≤ 229 then 728 else 0) else 0)) else
              (if a ≤ 234 then (if a ≤ 233 then (if a ≤ 232 then 0 else 716) else 0) else (if a ≤ 236 then (if a ≤ 235 then 710 else 0) else 704)))) else
          (if a ≤ 250 then
            (if a ≤ 244 then
              (if a ≤ 241 then (if a ≤ 239 then (if a ≤ 238 then 0 else 698) else (if a ≤ 240 then 0 else 692)) else (if a ≤ 243 then (if a ≤ 242 then 0 else 686) else 0)) else
              (if a ≤ 247 then (if a ≤ 246 then (if a ≤ 245 then 0 else 1425) else 0) else 0)) else
            (if a ≤ 257 then
              (if a ≤ 254 then (if a ≤ 252 then (if a ≤ 251 then 665 else 0) else (if a ≤ 253 then 659 else 0)) else (if a ≤ 256 then (if a ≤ 255 then 0 else 131) else 649)) else
              (if a ≤ 260 then (if a ≤ 259 then (if a ≤ 258 then 390 else 0) else 0) else (if a ≤ 262 then (if a ≤ 261 then 639 else 637) else 634))))) else
        (if a ≤ 289 then
          (if a ≤ 276 then
            (if a ≤ 270 then
              (if a ≤ 267 then (if a ≤ 265 then (if a ≤ 264 then 0 else 629) else 0) else (if a ≤ 269 then (if a ≤ 268 then 622 else 620) else 0)) else
              (if a ≤ 273 then (if a ≤ 272 then (if a ≤ 271 then 616 else 0) else 0) else (if a ≤ 275 then 0 else 906))) else
            (if a ≤ 283 then
              (if a ≤ 280 then (if a ≤ 278 then (if a ≤ 277 then 1806 else 1799) else (if a ≤ 279 then 0 else 1697)) else (if a ≤ 282 then (if a ≤ 281 then 1780 else 887) else 1767)) else
              (if a ≤ 286 then (if a ≤ 285 then (if a ≤ 284 then 1761 else 878) else 0) else (if a ≤ 288 then (if a ≤ 287 then 1743 else 796) else 1731)))) else
          (if a ≤ 302 then
            (if a ≤ 296 then
              (if a ≤ 293 then (if a ≤ 291 then (if a ≤ 290 then 1725 else 1621) else (if a ≤ 292 then 1713 else 1707)) else (if a ≤ 295 then (if a ≤ 294 then 0 else 1326) else 1690)) else
              (if a ≤ 299 then (if a ≤ 298 then (if a ≤ 297 then 0 else 1678) else 0) else (if a ≤ 301 then (if a ≤ 300 then 0 else 1516) else 1656))) else
            (if a ≤ 309 then
              (if a ≤ 306 then (if a ≤ 304 then (if a ≤ 303 then 1556 else 1645) else 0) else (if a ≤ 308 then (if a ≤ 307 then 1629 else 1101) else 0)) else
              (if a ≤ 312 then (if a ≤ 311 then (if a ≤ 310 then 0 else 1608) else 0) else (if a ≤ 314 then (if a ≤ 313 then 1598 else 1593) else 577)))))) else
      (if a ≤ 368 then
        (if a ≤ 342 then
          (if a ≤ 329 then
            (if a ≤ 322 then
              (if a ≤ 319 then (if a ≤ 317 then (if a ≤ 316 then 1583 else 1578) else (if a ≤ 318 then 2419 else 0)) else 0) else
              (if a ≤ 326 then (if a ≤ 324 then (if a ≤ 323 then 1548 else 0) else (if a ≤ 325 then 0 else 1534)) else (if a ≤ 328 then (if a ≤ 327 then 1442 else 1525) else 0))) else
            (if a ≤ 336 then
              (if a ≤ 333 then (if a ≤ 331 then (if a ≤ 330 then 1744 else 1511) else (if a ≤ 332 then 1507 else 0)) else (if a ≤ 335 then (if a ≤ 334 then 1498 else 2316) else 0)) else
              (if a ≤ 339 then (if a ≤ 338 then (if a ≤ 337 then 1484 else 0) else 0) else (if a ≤ 341 then (if a ≤ 340 then 205 else 1467) else 0)))) else
          (if a ≤ 355 then
            (if a ≤ 349 then
              (if a ≤ 346 then (if a ≤ 344 then (if a ≤ 343 then 1007 else 1454) else (if a ≤ 345 then 725 else 1446)) else (if a ≤ 348 then (if a ≤ 347 then 1441 else 0) else 1433)) else
              (if a ≤ 352 then (if a ≤ 351 then (if a ≤ 350 then 1621 else 0) else 0) else (if a ≤ 354 then (if a ≤ 353 then 1417 else 2173) else 1409))) else
            (if a ≤ 362 then
              (if a ≤ 359 then (if a ≤ 357 then (if a ≤ 356 then 1405 else 0) else (if a ≤ 358 then 1397 else 1393)) else (if a ≤ 361 then (if a ≤ 360 then 0 else 1386) else 1382)) else
              (if a ≤ 365 then (if a ≤ 364 then (if a ≤ 363 then 0 else 793) else 1370) else (if a ≤ 367 then (if a ≤ 366 then 0 else 1363) else 0))))) else
        (if a ≤ 394 then
          (if a ≤ 381 then
            (if a ≤ 375 then
              (if a ≤ 372 then (if a ≤ 370 then (if a ≤ 369 then 0 else 2253) else 0) else (if a ≤ 374 then (if a ≤ 373 then 1341 else 1897) else 0)) else
              (if a ≤ 378 then (if a ≤ 377 then (if a ≤ 376 then 1330 else 1327) else 1371) else (if a ≤ 380 then (if a ≤ 379 then 1320 else 1316) else 0))) else
            (if a ≤ 388 then
              (if a ≤ 385 then (if a ≤ 383 then (if a ≤ 382 then 1309 else 1306) else (if a ≤ 384 then 782 else 1299)) else (if a ≤ 387 then (if a ≤ 386 then 1296 else 1292) else 1289)) else
              (if a ≤ 391 then (if a ≤ 390 then (if a ≤ 389 then 1286 else 770) else 1279) else (if a ≤ 393 then (if a ≤ 392 then 1037 else 2291) else 1270)))) else
          (if a ≤ 407 then
            (if a ≤ 401 then
              (if a ≤ 398 then (if a ≤ 396 then (if a ≤ 395 then 1266 else 1263) else (if a ≤ 397 then 1260 else 1257)) else (if a ≤ 400 then 0 else 1247)) else
              (if a ≤ 404 then (if a ≤ 403 then (if a ≤ 402 then 2073 else 1241) else 1238) else (if a ≤ 406 then 0 else 2786))) else
            (if a ≤ 414 then
              (if a ≤ 411 then (if a ≤ 409 then (if a ≤ 408 then 613 else 1223) else (if a ≤ 410 then 1696 else 0)) else (if a ≤ 413 then (if a ≤ 412 then 1214 else 2422) else 3221)) else
              (if a ≤ 417 then (if a ≤ 416 then (if a ≤ 415 then 2410 else 2404) else 2399) else (if a ≤ 419 then (if a ≤ 418 then 2393 else 2387) else 2381)))))))) else
  (if a ≤ 630 then
    (if a ≤ 525 then
      (if a ≤ 473 then
        (if a ≤ 447 then
          (if a ≤ 434 then
            (if a ≤ 427 then
              (if a ≤ 424 then (if a ≤ 422 then (if a ≤ 421 then 2376 else 2370) else (if a ≤ 423 then 2365 else 2359)) else (if a ≤ 426 then (if a ≤ 425 then 2353 else 2348) else 2342)) else
              (if a ≤ 431 then (if a ≤ 429 then (if a ≤ 428 then 2337 else 2332) else (if a ≤ 430 then 2326 else 2321)) else (if a ≤ 433 then (if a ≤ 432 then 2315 else 2310) else 2305))) else
            (if a ≤ 441 then
              (if a ≤ 438 then (if a ≤ 436 then (if a ≤ 435 then 2299 else 2294) else (if a ≤ 437 then 2289 else 2284)) else (if a ≤ 440 then (if a ≤ 439 then 2278 else 2273) else 2268)) else
              (if a ≤ 444 then (if a ≤ 443 then (if a ≤ 442 then 2263 else 2258) else 2253) else (if a ≤ 446 then (if a ≤ 445 then 2248 else 2243) else 2238)))) else
          (if a ≤ 460 then
            (if a ≤ 454 then
              (if a ≤ 451 then (if a ≤ 449 then (if a ≤ 448 then 2233 else 2228) else (if a ≤ 450 then 2223 else 2218)) else (if a ≤ 453 then (if a ≤ 452 then 2213 else 2208) else 2203)) else
              (if a ≤ 457 then (if a ≤ 456 then (if a ≤ 455 then 2198 else 2193) else 2189) else (if a ≤ 459 then (if a ≤ 458 then 2184 else 2179) else 2174))) else
            (if a ≤ 467 then
              (if a ≤ 464 then (if a ≤ 462 then (if a ≤ 461 then 2170 else 2165) else (if a ≤ 463 then 2160 else 2156)) else (if a ≤ 466 then (if a ≤ 465 then 2151 else 2146) else 2142)) else
              (if a ≤ 470 then (if a ≤ 469 then (if a ≤ 468 then 2137 else 2133) else 2128) else (if a ≤ 472 then (if a ≤ 471 then 2124 else 2119) else 2115))))) else
        (if a ≤ 499 then
          (if a ≤ 486 then
            (if a ≤ 480 then
              (if a ≤ 477 then (if a ≤ 475 then (if a ≤ 474 then 2110 else 2106) else (if a ≤ 476 then 2213 else 2097)) else (if a ≤ 479 then (if a ≤ 478 then 2093 else 2088) else 2084)) else
              (if a ≤ 483 then (if a ≤ 482 then (if a ≤ 481 then 2080 else 2075) else 2071) else (if a ≤ 485 then (if a ≤ 484 then 2067 else 2062) else 2058))) else
            (if a ≤ 493 then
              (if a ≤ 490 then (if a ≤ 488 then (if a ≤ 487 then 2054 else 2050) else (if a ≤ 489 then 2045 else 2041)) else (if a ≤ 492 then (if a ≤ 491 then 2037 else 2033) else 2029)) else
              (if a ≤ 496 then (if a ≤ 495 then (if a ≤ 494 then 2700 else 2045) else 2017) else (if a ≤ 498 then (if a ≤ 497 then 2013 else 3013) else 2005)))) else
          (if a ≤ 512 then
            (if a ≤ 506 then
              (if a ≤ 503 then (if a ≤ 501 then (if a ≤ 500 then 2000 else 1997) else (if a ≤ 502 then 1993 else 1989)) else (if a ≤ 505 then (if a ≤ 504 then 2646 else 1981) else 1977)) else
              (if a ≤ 509 then (if a ≤ 508 then (if a ≤ 507 then 1973 else 1969) else 1965) else (if a ≤ 511 then (if a ≤ 510 then 2615 else 1957) else 1954))) else
            (if a ≤ 519 then
              (if a ≤ 516 then (if a ≤ 514 then (if a ≤ 513 then 1950 else 1946) else (if a ≤ 515 then 1942 else 2453)) else (if a ≤ 518 then (if a ≤ 517 then 1935 else 1931) else 1927)) else
              (if a ≤ 522 then (if a ≤ 521 then (if a ≤ 520 then 2052 else 1920) else 1916) else (if a ≤ 524 then (if a ≤ 523 then 1913 else 1909) else 1928)))))) else
      (if a ≤ 578 then
        (if a ≤ 552 then
          (if a ≤ 539 then
            (if a ≤ 532 then
              (if a ≤ 529 then (if a ≤ 527 then (if a ≤ 526 then 1902 else 1898) else (if a ≤ 528 then 2778 else 1891)) else (if a ≤ 531 then (if a ≤ 530 then 1887 else 1884) else 1880)) else
              (if a ≤ 536 then (if a ≤ 534 then (if a ≤ 533 then 1877 else 2497) else (if a ≤ 535 then 1870 else 1866)) else (if a ≤ 538 then (if a ≤ 537 then 1863 else 1859) else 2814))) else
            (if a ≤ 546 then
              (if a ≤ 543 then (if a ≤ 541 then (if a ≤ 540 then 2639 else 1849) else (if a ≤ 542 then 1846 else 1842)) else (if a ≤ 545 then (if a ≤ 544 then 1839 else 1835) else 2443)) else
              (if a ≤ 549 then (if a ≤ 548 then (if a ≤ 547 then 1829 else 1825) else 1822) else (if a ≤ 551 then (if a ≤ 550 then 3637 else 1815) else 2718)))) else
          (if a ≤ 565 then
            (if a ≤ 559 then
              (if a ≤ 556 then (if a ≤ 554 then (if a ≤ 553 then 1809 else 1806) else (if a ≤ 555 then 1802 else 1799)) else (if a ≤ 558 then (if a ≤ 557 then 1796 else 5733) else 1789)) else
              (if a ≤ 562 then (if a ≤ 561 then (if a ≤ 560 then 1875 else 1783) else 1780) else (if a ≤ 564 then (if a ≤ 563 then 1777 else 2660) else 1770))) else
            (if a ≤ 572 then
              (if a ≤ 569 then (if a ≤ 567 then (if a ≤ 566 then 1767 else 2598) else (if a ≤ 568 then 1761 else 1758)) else (if a ≤ 571 then (if a ≤ 570 then 2632 else 1752) else 3497)) else
              (if a ≤ 575 then (if a ≤ 574 then (if a ≤ 573 then 1746 else 1743) else 1740) else (if a ≤ 577 then (if a ≤ 576 then 2677 else 1734) else 1731))))) else
        (if a ≤ 604 then
          (if a ≤ 591 then
            (if a ≤ 585 then
              (if a ≤ 582 then (if a ≤ 580 then (if a ≤ 579 then 1728 else 1725) else (if a ≤ 581 then 1722 else 2578)) else (if a ≤ 584 then (if a ≤ 583 then 1716 else 1713) else 3533)) else
              (if a ≤ 588 then (if a ≤ 587 then (if a ≤ 586 then 1707 else 1704) else 3703) else (if a ≤ 590 then (if a ≤ 589 then 1698 else 2065) else 1693))) else
            (if a ≤ 598 then
              (if a ≤ 595 then (if a ≤ 593 then (if a ≤ 592 then 1690 else 1687) else (if a ≤ 594 then 3368 else 2223)) else (if a ≤ 597 then (if a ≤ 596 then 1678 else 1676) else 3345)) else
              (if a ≤ 601 then (if a ≤ 600 then (if a ≤ 599 then 1670 else 3334) else 1664) else (if a ≤ 603 then (if a ≤ 602 then 1807 else 1659) else 1656)))) else
          (if a ≤ 617 then
            (if a ≤ 611 then
              (if a ≤ 608 then (if a ≤ 606 then (if a ≤ 605 then 1653 else 1745) else (if a ≤ 607 then 1648 else 1645)) else (if a ≤ 610 then (if a ≤ 609 then 1643 else 3787) else 1637)) else
              (if a ≤ 614 then (if a ≤ 613 then (if a ≤ 612 then 3268 else 1632) else 1629) else (if a ≤ 616 then (if a ≤ 615 then 1963 else 2147) else 1621))) else
            (if a ≤ 624 then
              (if a ≤ 621 then (if a ≤ 619 then (if a ≤ 618 then 3237 else 1616) else (if a ≤ 620 then 3361 else 1611)) else (if a ≤ 623 then (if a ≤ 622 then 1608 else 1606) else 3206)) else
              (if a ≤ 627 then (if a ≤ 626 then (if a ≤ 625 then 1600 else 1598) else 2393) else (if a ≤ 629 then (if a ≤ 628 then 1593 else 1590) else 2598))))))) else
    (if a ≤ 735 then
      (if a ≤ 683 then
        (if a ≤ 657 then
          (if a ≤ 644 then
            (if a ≤ 637 then
              (if a ≤ 634 then (if a ≤ 632 then (if a ≤ 631 then 1585 else 1583) else (if a ≤ 633 then 1580 else 1578)) else (if a ≤ 636 then (if a ≤ 635 then 1575 else 1573) else 2076)) else
              (if a ≤ 641 then (if a ≤ 639 then (if a ≤ 638 then 4618 else 1565) else (if a ≤ 640 then 3125 else 1561)) else (if a ≤ 643 then (if a ≤ 642 then 3806 else 1556) else 3106))) else
            (if a ≤ 651 then
              (if a ≤ 648 then (if a ≤ 646 then (if a ≤ 645 then 2326 else 1548) else (if a ≤ 647 then 1546 else 3087)) else (if a ≤ 650 then (if a ≤ 649 then 1541 else 3077) else 2305)) else
              (if a ≤ 654 then (if a ≤ 653 then (if a ≤ 652 then 1534 else 1532) else 1617) else (if a ≤ 656 then (if a ≤ 655 then 1527 else 1525) else 1523)))) else
          (if a ≤ 670 then
            (if a ≤ 664 then
              (if a ≤ 661 then (if a ≤ 659 then (if a ≤ 658 then 3630 else 1518) else (if a ≤ 660 then 2273 else 1513)) else (if a ≤ 663 then (if a ≤ 662 then 1511 else 2038) else 1507)) else
              (if a ≤ 667 then (if a ≤ 666 then (if a ≤ 665 then 3133 else 3025) else 1500) else (if a ≤ 669 then (if a ≤ 668 then 1498 else 1495) else 1659))) else
            (if a ≤ 677 then
              (if a ≤ 674 then (if a ≤ 672 then (if a ≤ 671 then 1491 else 3307) else (if a ≤ 673 then 1486 else 1484)) else (if a ≤ 676 then (if a ≤ 675 then 2223 else 3945) else 1478)) else
              (if a ≤ 680 then (if a ≤ 679 then (if a ≤ 678 then 3604 else 1473) else 3064) else (if a ≤ 682 then (if a ≤ 681 then 1469 else 1467) else 1465))))) else
        (if a ≤ 709 then
          (if a ≤ 696 then
            (if a ≤ 690 then
              (if a ≤ 687 then (if a ≤ 685 then (if a ≤ 684 then 3899 else 1460) else (if a ≤ 686 then 1910 else 1456)) else (if a ≤ 689 then (if a ≤ 688 then 1454 else 1452) else 2174)) else
              (if a ≤ 693 then (if a ≤ 692 then (if a ≤ 691 then 1448 else 1446) else 2165) else (if a ≤ 695 then (if a ≤ 694 then 1441 else 1439) else 3832))) else
            (if a ≤ 703 then
              (if a ≤ 700 then (if a ≤ 698 then (if a ≤ 697 then 1435 else 1433) else (if a ≤ 699 then 1431 else 2167)) else (if a ≤ 702 then (if a ≤ 701 then 1427 else 2850) else 1423)) else
              (if a ≤ 706 then (if a ≤ 705 then (if a ≤ 704 then 2905 else 1419) else 1417) else (if a ≤ 708 then (if a ≤ 707 then 1415 else 2119) else 1411)))) else
          (if a ≤ 722 then
            (if a ≤ 716 then
              (if a ≤ 713 then (if a ≤ 711 then (if a ≤ 710 then 1409 else 1407) else (if a ≤ 712 then 1405 else 1403)) else (if a ≤ 715 then (if a ≤ 714 then 3969 else 1962) else 1397)) else
              (if a ≤ 719 then (if a ≤ 718 then (if a ≤ 717 then 1395 else 1393) else 1391) else (if a ≤ 721 then (if a ≤ 720 then 2917 else 1387) else 1386))) else
            (if a ≤ 729 then
              (if a ≤ 726 then (if a ≤ 724 then (if a ≤ 723 then 1384 else 1382) else (if a ≤ 725 then 1380 else 4546)) else (if a ≤ 728 then (if a ≤ 727 then 1376 else 1956) else 1372)) else
              (if a ≤ 732 then (if a ≤ 731 then (if a ≤ 730 then 1370 else 1368) else 2733) else (if a ≤ 734 then (if a ≤ 733 then 1365 else 1363) else 2041)))))) else
      (if a ≤ 788 then
        (if a ≤ 762 then
          (if a ≤ 749 then
            (if a ≤ 742 then
              (if a ≤ 739 then (if a ≤ 737 then (if a ≤ 736 then 2718 else 1357) else (if a ≤ 738 then 2711 else 1354)) else (if a ≤ 741 then (if a ≤ 740 then 1352 else 1350) else 2696)) else
              (if a ≤ 746 then (if a ≤ 744 then (if a ≤ 743 then 1346 else 2689) else (if a ≤ 745 then 1343 else 1341)) else (if a ≤ 748 then (if a ≤ 747 then 1339 else 1669) else 1336))) else
            (if a ≤ 756 then
              (if a ≤ 753 then (if a ≤ 751 then (if a ≤ 750 then 4400 else 1332) else (if a ≤ 752 then 1330 else 1329)) else (if a ≤ 755 then (if a ≤ 754 then 1327 else 1325) else 1323)) else
              (if a ≤ 759 then (if a ≤ 758 then (if a ≤ 757 then 1322 else 1320) else 1318) else (if a ≤ 761 then (if a ≤ 760 then 1316 else 1315) else 2625)))) else
          (if a ≤ 775 then
            (if a ≤ 769 then
              (if a ≤ 766 then (if a ≤ 764 then (if a ≤ 763 then 1311 else 1309) else (if a ≤ 765 then 1308 else 1306)) else (if a ≤ 768 then (if a ≤ 767 then 1304 else 1823) else 1301)) else
              (if a ≤ 772 then (if a ≤ 771 then (if a ≤ 770 then 1299 else 1298) else 1296) else (if a ≤ 774 then (if a ≤ 773 then 1294 else 1292) else 1291))) else
            (if a ≤ 782 then
              (if a ≤ 779 then (if a ≤ 777 then (if a ≤ 776 then 1289 else 1931) else (if a ≤ 778 then 1286 else 1284)) else (if a ≤ 781 then (if a ≤ 780 then 1795 else 1281) else 1279)) else
              (if a ≤ 785 then (if a ≤ 784 then (if a ≤ 783 then 1278 else 1515) else 1274) else (if a ≤ 787 then (if a ≤ 786 then 1273 else 1271) else 1270))))) else
        (if a ≤ 814 then
          (if a ≤ 801 then
            (if a ≤ 795 then
              (if a ≤ 792 then (if a ≤ 790 then (if a ≤ 789 then 1268 else 1266) else (if a ≤ 791 then 1265 else 1263)) else (if a ≤ 794 then (if a ≤ 793 then 1262 else 1260) else 1258)) else
              (if a ≤ 798 then (if a ≤ 797 then (if a ≤ 796 then 1257 else 1255) else 2507) else (if a ≤ 800 then (if a ≤ 799 then 1252 else 2500) else 1249))) else
            (if a ≤ 808 then
              (if a ≤ 805 then (if a ≤ 803 then (if a ≤ 802 then 1247 else 1246) else (if a ≤ 804 then 1244 else 1243)) else (if a ≤ 807 then (if a ≤ 806 then 1241 else 1240) else 1238)) else
              (if a ≤ 811 then (if a ≤ 810 then (if a ≤ 809 then 1237 else 2547) else 1234) else (if a ≤ 813 then (if a ≤ 812 then 3285 else 1231) else 1229)))) else
          (if a ≤ 827 then
            (if a ≤ 821 then
              (if a ≤ 818 then (if a ≤ 816 then (if a ≤ 815 then 1227 else 1839) else (if a ≤ 817 then 1224 else 1223)) else (if a ≤ 820 then (if a ≤ 819 then 1222 else 1220) else 1219)) else
              (if a ≤ 824 then (if a ≤ 823 then (if a ≤ 822 then 4015 else 1216) else 1214) else (if a ≤ 826 then (if a ≤ 825 then 1213 else 1211) else 1210))) else
            (if a ≤ 834 then
              (if a ≤ 831 then (if a ≤ 829 then (if a ≤ 828 then 1208 else 1207) else (if a ≤ 830 then 1205 else 1204)) else (if a ≤ 833 then (if a ≤ 832 then 1202 else 1201) else 1200)) else
              (if a ≤ 837 then (if a ≤ 836 then (if a ≤ 835 then 1198 else 1197) else 1195) else (if a ≤ 839 then (if a ≤ 838 then 1194 else 1192) else 1191)))))))))
private theorem cert824 : BlockCertificate 824 840 1000000 weight824 := by decide +kernel
private theorem range824 : CheckedRange 824 840 := checked_range_of_weights weight824 cert824

theorem window_805_840 : CheckedRange 805 840 :=
  (adjacent_ranges range805 range824)

end Erdos542Packing
