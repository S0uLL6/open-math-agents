module
public import Blocks

public section
namespace Erdos542Packing
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def weight881 (a : ℕ) : ℕ :=
  (if a ≤ 450 then
  (if a ≤ 225 then
    (if a ≤ 112 then
      (if a ≤ 56 then
        (if a ≤ 28 then
          0 else
          (if a ≤ 42 then
            (if a ≤ 35 then
              0 else
              (if a ≤ 39 then 0 else (if a ≤ 41 then (if a ≤ 40 then 0 else 1425) else 0))) else
            0)) else
        (if a ≤ 84 then
          (if a ≤ 70 then
            0 else
            (if a ≤ 77 then
              (if a ≤ 74 then (if a ≤ 72 then (if a ≤ 71 then 1520 else 0) else 0) else 0) else
              (if a ≤ 81 then 0 else (if a ≤ 83 then (if a ≤ 82 then 0 else 890) else 0)))) else
          (if a ≤ 98 then
            0 else
            (if a ≤ 105 then
              0 else
              (if a ≤ 109 then (if a ≤ 107 then 0 else (if a ≤ 108 then 0 else 678)) else 0))))) else
      (if a ≤ 169 then
        (if a ≤ 141 then
          (if a ≤ 127 then
            (if a ≤ 120 then
              0 else
              (if a ≤ 124 then (if a ≤ 122 then (if a ≤ 121 then 0 else 508) else 0) else 0)) else
            (if a ≤ 134 then
              (if a ≤ 131 then 0 else (if a ≤ 133 then (if a ≤ 132 then 0 else 1145) else 0)) else
              0)) else
          (if a ≤ 155 then
            (if a ≤ 148 then
              (if a ≤ 145 then 0 else (if a ≤ 147 then (if a ≤ 146 then 1479 else 0) else 0)) else
              0) else
            0)) else
        (if a ≤ 197 then
          (if a ≤ 183 then
            (if a ≤ 176 then
              0 else
              (if a ≤ 180 then (if a ≤ 178 then (if a ≤ 177 then 1467 else 830) else (if a ≤ 179 then 932 else 0)) else (if a ≤ 182 then (if a ≤ 181 then 921 else 0) else 911))) else
            (if a ≤ 190 then
              (if a ≤ 187 then (if a ≤ 185 then (if a ≤ 184 then 0 else 901) else 0) else (if a ≤ 189 then (if a ≤ 188 then 887 else 0) else 0)) else
              (if a ≤ 194 then (if a ≤ 192 then (if a ≤ 191 then 873 else 0) else (if a ≤ 193 then 864 else 0)) else (if a ≤ 196 then 0 else 847)))) else
          (if a ≤ 211 then
            (if a ≤ 204 then
              (if a ≤ 201 then (if a ≤ 199 then (if a ≤ 198 then 0 else 838) else (if a ≤ 200 then 0 else 830)) else (if a ≤ 203 then (if a ≤ 202 then 731 else 0) else 0)) else
              (if a ≤ 208 then 0 else (if a ≤ 210 then 0 else 790))) else
            (if a ≤ 218 then
              (if a ≤ 215 then (if a ≤ 213 then 0 else (if a ≤ 214 then 690 else 0)) else 0) else
              (if a ≤ 222 then (if a ≤ 220 then 0 else (if a ≤ 221 then 755 else 0)) else (if a ≤ 224 then (if a ≤ 223 then 748 else 0) else 0))))))) else
    (if a ≤ 338 then
      (if a ≤ 282 then
        (if a ≤ 254 then
          (if a ≤ 240 then
            (if a ≤ 233 then
              (if a ≤ 229 then (if a ≤ 227 then (if a ≤ 226 then 654 else 735) else (if a ≤ 228 then 0 else 728)) else (if a ≤ 231 then 0 else (if a ≤ 232 then 0 else 716))) else
              (if a ≤ 237 then (if a ≤ 235 then (if a ≤ 234 then 0 else 649) else (if a ≤ 236 then 0 else 704)) else (if a ≤ 239 then (if a ≤ 238 then 0 else 698) else 0))) else
            (if a ≤ 247 then
              (if a ≤ 244 then (if a ≤ 242 then (if a ≤ 241 then 692 else 0) else (if a ≤ 243 then 686 else 0)) else (if a ≤ 246 then 0 else 137)) else
              (if a ≤ 251 then (if a ≤ 249 then (if a ≤ 248 then 0 else 670) else (if a ≤ 250 then 0 else 665)) else (if a ≤ 253 then (if a ≤ 252 then 0 else 163) else 1707)))) else
          (if a ≤ 268 then
            (if a ≤ 261 then
              (if a ≤ 258 then (if a ≤ 256 then (if a ≤ 255 then 654 else 0) else (if a ≤ 257 then 649 else 1359)) else 0) else
              (if a ≤ 265 then (if a ≤ 263 then (if a ≤ 262 then 1654 else 634) else 0) else (if a ≤ 267 then (if a ≤ 266 then 0 else 518) else 0))) else
            (if a ≤ 275 then
              (if a ≤ 272 then (if a ≤ 270 then (if a ≤ 269 then 620 else 0) else (if a ≤ 271 then 616 else 0)) else 0) else
              (if a ≤ 279 then (if a ≤ 277 then (if a ≤ 276 then 0 else 602) else (if a ≤ 278 then 1559 else 0)) else (if a ≤ 281 then (if a ≤ 280 then 0 else 594) else 592))))) else
        (if a ≤ 310 then
          (if a ≤ 296 then
            (if a ≤ 289 then
              (if a ≤ 286 then (if a ≤ 284 then (if a ≤ 283 then 589 else 0) else 0) else 0) else
              (if a ≤ 293 then (if a ≤ 291 then (if a ≤ 290 then 575 else 0) else (if a ≤ 292 then 0 else 569)) else (if a ≤ 295 then (if a ≤ 294 then 851 else 1695) else 1690))) else
            (if a ≤ 303 then
              (if a ≤ 300 then (if a ≤ 298 then (if a ≤ 297 then 866 else 1678) else (if a ≤ 299 then 1673 else 0)) else (if a ≤ 302 then (if a ≤ 301 then 0 else 1656) else 0)) else
              (if a ≤ 307 then (if a ≤ 305 then (if a ≤ 304 then 1645 else 1640) else (if a ≤ 306 then 817 else 1629)) else (if a ≤ 309 then (if a ≤ 308 then 0 else 1526) else 0)))) else
          (if a ≤ 324 then
            (if a ≤ 317 then
              (if a ≤ 314 then (if a ≤ 312 then (if a ≤ 311 then 1608 else 0) else (if a ≤ 313 then 1598 else 1593)) else (if a ≤ 316 then (if a ≤ 315 then 0 else 1583) else 1578)) else
              (if a ≤ 321 then (if a ≤ 319 then 0 else (if a ≤ 320 then 714 else 1469)) else 0)) else
            (if a ≤ 331 then
              (if a ≤ 328 then (if a ≤ 326 then (if a ≤ 325 then 96 else 1534) else (if a ≤ 327 then 765 else 1525)) else (if a ≤ 330 then 0 else 1511)) else
              (if a ≤ 335 then (if a ≤ 333 then (if a ≤ 332 then 1507 else 0) else (if a ≤ 334 then 1498 else 0)) else (if a ≤ 337 then (if a ≤ 336 then 745 else 1484) else 681)))))) else
      (if a ≤ 394 then
        (if a ≤ 366 then
          (if a ≤ 352 then
            (if a ≤ 345 then
              (if a ≤ 342 then (if a ≤ 340 then (if a ≤ 339 then 1391 else 0) else (if a ≤ 341 then 0 else 731)) else (if a ≤ 344 then (if a ≤ 343 then 993 else 1454) else 0)) else
              (if a ≤ 349 then (if a ≤ 347 then (if a ≤ 346 then 1446 else 1441) else (if a ≤ 348 then 719 else 1433)) else (if a ≤ 351 then (if a ≤ 350 then 0 else 713) else 1421))) else
            (if a ≤ 359 then
              (if a ≤ 356 then (if a ≤ 354 then (if a ≤ 353 then 1417 else 0) else (if a ≤ 355 then 0 else 1405)) else (if a ≤ 358 then (if a ≤ 357 then 0 else 1397) else 1393)) else
              (if a ≤ 363 then (if a ≤ 361 then (if a ≤ 360 then 0 else 1386) else (if a ≤ 362 then 1382 else 0)) else (if a ≤ 365 then (if a ≤ 364 then 0 else 1370) else 684)))) else
          (if a ≤ 380 then
            (if a ≤ 373 then
              (if a ≤ 370 then (if a ≤ 368 then (if a ≤ 367 then 1363 else 0) else (if a ≤ 369 then 0 else 1352)) else (if a ≤ 372 then (if a ≤ 371 then 652 else 673) else 1341)) else
              (if a ≤ 377 then (if a ≤ 375 then (if a ≤ 374 then 0 else 1258) else (if a ≤ 376 then 1330 else 1327)) else (if a ≤ 379 then (if a ≤ 378 then 108 else 1320) else 1426))) else
            (if a ≤ 387 then
              (if a ≤ 384 then (if a ≤ 382 then (if a ≤ 381 then 1313 else 1309) else (if a ≤ 383 then 1306 else 1495)) else (if a ≤ 386 then (if a ≤ 385 then 0 else 1296) else 1292)) else
              (if a ≤ 391 then (if a ≤ 389 then (if a ≤ 388 then 1289 else 1286) else (if a ≤ 390 then 0 else 1279)) else (if a ≤ 393 then (if a ≤ 392 then 0 else 1273) else 1270))))) else
        (if a ≤ 422 then
          (if a ≤ 408 then
            (if a ≤ 401 then
              (if a ≤ 398 then (if a ≤ 396 then (if a ≤ 395 then 1266 else 0) else (if a ≤ 397 then 1260 else 1257)) else (if a ≤ 400 then (if a ≤ 399 then 627 else 1241) else 1247)) else
              (if a ≤ 405 then (if a ≤ 403 then 0 else (if a ≤ 404 then 1238 else 1264)) else (if a ≤ 407 then (if a ≤ 406 then 0 else 1229) else 0))) else
            (if a ≤ 415 then
              (if a ≤ 412 then (if a ≤ 410 then (if a ≤ 409 then 1223 else 2014) else (if a ≤ 411 then 0 else 1214)) else (if a ≤ 414 then (if a ≤ 413 then 586 else 2013) else 1205)) else
              (if a ≤ 419 then (if a ≤ 417 then (if a ≤ 416 then 0 else 1200) else (if a ≤ 418 then 0 else 1194)) else (if a ≤ 421 then (if a ≤ 420 then 715 else 1188) else 1185)))) else
          (if a ≤ 436 then
            (if a ≤ 429 then
              (if a ≤ 426 then (if a ≤ 424 then (if a ≤ 423 then 2068 else 1180) else (if a ≤ 425 then 1177 else 0)) else (if a ≤ 428 then (if a ≤ 427 then 0 else 1169) else 0)) else
              (if a ≤ 433 then (if a ≤ 431 then (if a ≤ 430 then 1617 else 1161) else (if a ≤ 432 then 604 else 1155)) else (if a ≤ 435 then (if a ≤ 434 then 0 else 2069) else 1147))) else
            (if a ≤ 443 then
              (if a ≤ 440 then (if a ≤ 438 then 0 else (if a ≤ 439 then 1139 else 1137)) else (if a ≤ 442 then (if a ≤ 441 then 2268 else 2263) else 2258)) else
              (if a ≤ 447 then (if a ≤ 445 then (if a ≤ 444 then 2253 else 2248) else (if a ≤ 446 then 2243 else 2238)) else (if a ≤ 449 then (if a ≤ 448 then 2233 else 2228) else 2223)))))))) else
  (if a ≤ 675 then
    (if a ≤ 563 then
      (if a ≤ 507 then
        (if a ≤ 479 then
          (if a ≤ 465 then
            (if a ≤ 458 then
              (if a ≤ 454 then (if a ≤ 452 then (if a ≤ 451 then 2218 else 2213) else (if a ≤ 453 then 2208 else 2203)) else (if a ≤ 456 then (if a ≤ 455 then 2198 else 2193) else (if a ≤ 457 then 2189 else 2184))) else
              (if a ≤ 462 then (if a ≤ 460 then (if a ≤ 459 then 2179 else 2174) else (if a ≤ 461 then 2170 else 2165)) else (if a ≤ 464 then (if a ≤ 463 then 2160 else 2156) else 2151))) else
            (if a ≤ 472 then
              (if a ≤ 469 then (if a ≤ 467 then (if a ≤ 466 then 2146 else 2142) else (if a ≤ 468 then 2137 else 2133)) else (if a ≤ 471 then (if a ≤ 470 then 2128 else 2124) else 2119)) else
              (if a ≤ 476 then (if a ≤ 474 then (if a ≤ 473 then 2115 else 2110) else (if a ≤ 475 then 2106 else 2101)) else (if a ≤ 478 then (if a ≤ 477 then 2097 else 2093) else 2088)))) else
          (if a ≤ 493 then
            (if a ≤ 486 then
              (if a ≤ 483 then (if a ≤ 481 then (if a ≤ 480 then 2084 else 2080) else (if a ≤ 482 then 2075 else 2071)) else (if a ≤ 485 then (if a ≤ 484 then 2067 else 2062) else 2058)) else
              (if a ≤ 490 then (if a ≤ 488 then (if a ≤ 487 then 2054 else 2050) else (if a ≤ 489 then 2045 else 2330)) else (if a ≤ 492 then (if a ≤ 491 then 2037 else 2033) else 2029))) else
            (if a ≤ 500 then
              (if a ≤ 497 then (if a ≤ 495 then (if a ≤ 494 then 2025 else 2021) else (if a ≤ 496 then 2017 else 2013)) else (if a ≤ 499 then (if a ≤ 498 then 2009 else 2005) else 2591)) else
              (if a ≤ 504 then (if a ≤ 502 then (if a ≤ 501 then 1997 else 1993) else (if a ≤ 503 then 1989 else 1985)) else (if a ≤ 506 then (if a ≤ 505 then 1981 else 1977) else 1973))))) else
        (if a ≤ 535 then
          (if a ≤ 521 then
            (if a ≤ 514 then
              (if a ≤ 511 then (if a ≤ 509 then (if a ≤ 508 then 1969 else 1965) else (if a ≤ 510 then 1961 else 1957)) else (if a ≤ 513 then (if a ≤ 512 then 1954 else 1950) else 1946)) else
              (if a ≤ 518 then (if a ≤ 516 then (if a ≤ 515 then 1942 else 1938) else (if a ≤ 517 then 1935 else 1931)) else (if a ≤ 520 then (if a ≤ 519 then 1927 else 1924) else 1920))) else
            (if a ≤ 528 then
              (if a ≤ 525 then (if a ≤ 523 then (if a ≤ 522 then 2555 else 1913) else (if a ≤ 524 then 1909 else 1905)) else (if a ≤ 527 then (if a ≤ 526 then 1902 else 1898) else 1894)) else
              (if a ≤ 532 then (if a ≤ 530 then (if a ≤ 529 then 1891 else 1887) else (if a ≤ 531 then 1884 else 1880)) else (if a ≤ 534 then (if a ≤ 533 then 1877 else 1980) else 1870)))) else
          (if a ≤ 549 then
            (if a ≤ 542 then
              (if a ≤ 539 then (if a ≤ 537 then (if a ≤ 536 then 1866 else 1863) else (if a ≤ 538 then 1859 else 1856)) else (if a ≤ 541 then (if a ≤ 540 then 2687 else 1849) else 1846)) else
              (if a ≤ 546 then (if a ≤ 544 then (if a ≤ 543 then 1842 else 1839) else (if a ≤ 545 then 1835 else 2748)) else (if a ≤ 548 then (if a ≤ 547 then 1829 else 1825) else 1822))) else
            (if a ≤ 556 then
              (if a ≤ 553 then (if a ≤ 551 then (if a ≤ 550 then 1819 else 1815) else (if a ≤ 552 then 2718 else 1809)) else (if a ≤ 555 then (if a ≤ 554 then 1806 else 1802) else 1799)) else
              (if a ≤ 560 then (if a ≤ 558 then (if a ≤ 557 then 1796 else 4673) else (if a ≤ 559 then 1789 else 1786)) else (if a ≤ 562 then (if a ≤ 561 then 2547 else 1780) else 1777)))))) else
      (if a ≤ 619 then
        (if a ≤ 591 then
          (if a ≤ 577 then
            (if a ≤ 570 then
              (if a ≤ 567 then (if a ≤ 565 then (if a ≤ 564 then 1774 else 1770) else (if a ≤ 566 then 1767 else 2646)) else (if a ≤ 569 then (if a ≤ 568 then 1761 else 1758) else 2522)) else
              (if a ≤ 574 then (if a ≤ 572 then (if a ≤ 571 then 1752 else 1749) else (if a ≤ 573 then 1746 else 1743)) else (if a ≤ 576 then (if a ≤ 575 then 1740 else 1761) else 1734))) else
            (if a ≤ 584 then
              (if a ≤ 581 then (if a ≤ 579 then (if a ≤ 578 then 2307 else 1728) else (if a ≤ 580 then 1725 else 1722)) else (if a ≤ 583 then (if a ≤ 582 then 3052 else 1716) else 1713)) else
              (if a ≤ 588 then (if a ≤ 586 then (if a ≤ 585 then 2341 else 1707) else (if a ≤ 587 then 1704 else 2552)) else (if a ≤ 590 then (if a ≤ 589 then 1698 else 1695) else 1693)))) else
          (if a ≤ 605 then
            (if a ≤ 598 then
              (if a ≤ 595 then (if a ≤ 593 then (if a ≤ 592 then 1690 else 1687) else (if a ≤ 594 then 2502 else 2427)) else (if a ≤ 597 then (if a ≤ 596 then 1678 else 1676) else 1673)) else
              (if a ≤ 602 then (if a ≤ 600 then (if a ≤ 599 then 1670 else 3334) else (if a ≤ 601 then 1664 else 3323)) else (if a ≤ 604 then (if a ≤ 603 then 1659 else 1656) else 2263))) else
            (if a ≤ 612 then
              (if a ≤ 609 then (if a ≤ 607 then (if a ≤ 606 then 3301 else 1648) else (if a ≤ 608 then 1645 else 1643)) else (if a ≤ 611 then (if a ≤ 610 then 1640 else 1637) else 2451)) else
              (if a ≤ 616 then (if a ≤ 614 then (if a ≤ 613 then 1632 else 1629) else (if a ≤ 615 then 1646 else 3247)) else (if a ≤ 618 then (if a ≤ 617 then 1621 else 2428) else 1616))))) else
        (if a ≤ 647 then
          (if a ≤ 633 then
            (if a ≤ 626 then
              (if a ≤ 623 then (if a ≤ 621 then (if a ≤ 620 then 3226 else 1611) else (if a ≤ 622 then 1608 else 1606)) else (if a ≤ 625 then (if a ≤ 624 then 3206 else 1600) else 1598)) else
              (if a ≤ 630 then (if a ≤ 628 then (if a ≤ 627 then 2393 else 1593) else (if a ≤ 629 then 1590 else 3307)) else (if a ≤ 632 then (if a ≤ 631 then 1585 else 1583) else 1580))) else
            (if a ≤ 640 then
              (if a ≤ 637 then (if a ≤ 635 then (if a ≤ 634 then 1578 else 1575) else (if a ≤ 636 then 3145 else 2076)) else (if a ≤ 639 then (if a ≤ 638 then 3135 else 1565) else 2412)) else
              (if a ≤ 644 then (if a ≤ 642 then (if a ≤ 641 then 1561 else 1647) else (if a ≤ 643 then 1556 else 3106)) else (if a ≤ 646 then (if a ≤ 645 then 1872 else 3096) else 1546)))) else
          (if a ≤ 661 then
            (if a ≤ 654 then
              (if a ≤ 651 then (if a ≤ 649 then (if a ≤ 648 then 3087 else 1541) else (if a ≤ 650 then 2982 else 1537)) else (if a ≤ 653 then (if a ≤ 652 then 1534 else 1532) else 2294)) else
              (if a ≤ 658 then (if a ≤ 656 then (if a ≤ 655 then 1527 else 1525) else (if a ≤ 657 then 1523 else 3040)) else (if a ≤ 660 then (if a ≤ 659 then 1518 else 3133) else 1513))) else
            (if a ≤ 668 then
              (if a ≤ 665 then (if a ≤ 663 then (if a ≤ 662 then 1511 else 1509) else (if a ≤ 664 then 1507 else 1989)) else (if a ≤ 667 then (if a ≤ 666 then 3004 else 1500) else 1498)) else
              (if a ≤ 672 then (if a ≤ 670 then (if a ≤ 669 then 1495 else 3448) else (if a ≤ 671 then 1491 else 2233)) else (if a ≤ 674 then (if a ≤ 673 then 1486 else 1484) else 2223))))))) else
    (if a ≤ 788 then
      (if a ≤ 732 then
        (if a ≤ 704 then
          (if a ≤ 690 then
            (if a ≤ 683 then
              (if a ≤ 679 then (if a ≤ 677 then (if a ≤ 676 then 2279 else 1478) else (if a ≤ 678 then 1560 else 1473)) else (if a ≤ 681 then (if a ≤ 680 then 3064 else 1469) else (if a ≤ 682 then 2933 else 1465))) else
              (if a ≤ 687 then (if a ≤ 685 then (if a ≤ 684 then 2193 else 1460) else (if a ≤ 686 then 1923 else 1456)) else (if a ≤ 689 then (if a ≤ 688 then 1454 else 1452) else 3060))) else
            (if a ≤ 697 then
              (if a ≤ 694 then (if a ≤ 692 then (if a ≤ 691 then 1448 else 1446) else (if a ≤ 693 then 2165 else 1441)) else (if a ≤ 696 then (if a ≤ 695 then 1439 else 2156) else 1435)) else
              (if a ≤ 701 then (if a ≤ 699 then (if a ≤ 698 then 1433 else 1431) else (if a ≤ 700 then 2858 else 1427)) else (if a ≤ 703 then (if a ≤ 702 then 2137 else 1423) else 1421)))) else
          (if a ≤ 718 then
            (if a ≤ 711 then
              (if a ≤ 708 then (if a ≤ 706 then (if a ≤ 705 then 1479 else 1417) else (if a ≤ 707 then 1415 else 2825)) else (if a ≤ 710 then (if a ≤ 709 then 1411 else 2817) else 1407)) else
              (if a ≤ 715 then (if a ≤ 713 then (if a ≤ 712 then 1405 else 1403) else (if a ≤ 714 then 2802 else 2260)) else (if a ≤ 717 then (if a ≤ 716 then 1397 else 1395) else 1393))) else
            (if a ≤ 725 then
              (if a ≤ 722 then (if a ≤ 720 then (if a ≤ 719 then 1391 else 2869) else (if a ≤ 721 then 1387 else 1386)) else (if a ≤ 724 then (if a ≤ 723 then 1384 else 1382) else 1380)) else
              (if a ≤ 729 then (if a ≤ 727 then (if a ≤ 726 then 2755 else 1376) else (if a ≤ 728 then 2748 else 1372)) else (if a ≤ 731 then (if a ≤ 730 then 1370 else 1368) else 2050))))) else
        (if a ≤ 760 then
          (if a ≤ 746 then
            (if a ≤ 739 then
              (if a ≤ 736 then (if a ≤ 734 then (if a ≤ 733 then 1365 else 1363) else (if a ≤ 735 then 1813 else 2718)) else (if a ≤ 738 then (if a ≤ 737 then 1357 else 2711) else 1354)) else
              (if a ≤ 743 then (if a ≤ 741 then (if a ≤ 740 then 1352 else 1888) else (if a ≤ 742 then 2045 else 1346)) else (if a ≤ 745 then (if a ≤ 744 then 2017 else 1343) else 1341))) else
            (if a ≤ 753 then
              (if a ≤ 750 then (if a ≤ 748 then (if a ≤ 747 then 1339 else 2802) else (if a ≤ 749 then 1336 else 1410)) else (if a ≤ 752 then (if a ≤ 751 then 1332 else 1330) else 1329)) else
              (if a ≤ 757 then (if a ≤ 755 then (if a ≤ 754 then 1327 else 1325) else (if a ≤ 756 then 2539 else 1322)) else (if a ≤ 759 then (if a ≤ 758 then 1320 else 1815) else 1316)))) else
          (if a ≤ 774 then
            (if a ≤ 767 then
              (if a ≤ 764 then (if a ≤ 762 then (if a ≤ 761 then 1315 else 1313) else (if a ≤ 763 then 1311 else 1309)) else (if a ≤ 766 then (if a ≤ 765 then 1308 else 1306) else 1304)) else
              (if a ≤ 771 then (if a ≤ 769 then (if a ≤ 768 then 1954 else 1301) else (if a ≤ 770 then 2598 else 1298)) else (if a ≤ 773 then (if a ≤ 772 then 1296 else 1294) else 1292))) else
            (if a ≤ 781 then
              (if a ≤ 778 then (if a ≤ 776 then (if a ≤ 775 then 1291 else 1289) else (if a ≤ 777 then 2335 else 1286)) else (if a ≤ 780 then (if a ≤ 779 then 1284 else 2788) else 1281)) else
              (if a ≤ 785 then (if a ≤ 783 then (if a ≤ 782 then 1279 else 1278) else (if a ≤ 784 then 2552 else 1274)) else (if a ≤ 787 then (if a ≤ 786 then 1273 else 1271) else 1270)))))) else
      (if a ≤ 844 then
        (if a ≤ 816 then
          (if a ≤ 802 then
            (if a ≤ 795 then
              (if a ≤ 792 then (if a ≤ 790 then (if a ≤ 789 then 1268 else 1266) else (if a ≤ 791 then 1265 else 2550)) else (if a ≤ 794 then (if a ≤ 793 then 1262 else 1260) else 3520)) else
              (if a ≤ 799 then (if a ≤ 797 then (if a ≤ 796 then 1257 else 1255) else (if a ≤ 798 then 1880 else 1252)) else (if a ≤ 801 then (if a ≤ 800 then 1260 else 1249) else 1247))) else
            (if a ≤ 809 then
              (if a ≤ 806 then (if a ≤ 804 then (if a ≤ 803 then 1246 else 2488) else (if a ≤ 805 then 1723 else 2482)) else (if a ≤ 808 then (if a ≤ 807 then 1240 else 1238) else 1237)) else
              (if a ≤ 813 then (if a ≤ 811 then (if a ≤ 810 then 1235 else 1234) else (if a ≤ 812 then 3285 else 1231)) else (if a ≤ 815 then (if a ≤ 814 then 1229 else 1227) else 2451)))) else
          (if a ≤ 830 then
            (if a ≤ 823 then
              (if a ≤ 820 then (if a ≤ 818 then (if a ≤ 817 then 1224 else 1223) else (if a ≤ 819 then 1222 else 1220)) else (if a ≤ 822 then (if a ≤ 821 then 1219 else 4015) else 1216)) else
              (if a ≤ 827 then (if a ≤ 825 then (if a ≤ 824 then 1214 else 1819) else (if a ≤ 826 then 1837 else 1210)) else (if a ≤ 829 then (if a ≤ 828 then 1208 else 1207) else 1205))) else
            (if a ≤ 837 then
              (if a ≤ 834 then (if a ≤ 832 then (if a ≤ 831 then 1204 else 2404) else (if a ≤ 833 then 1201 else 1200)) else (if a ≤ 836 then (if a ≤ 835 then 1198 else 2393) else 1195)) else
              (if a ≤ 841 then (if a ≤ 839 then (if a ≤ 838 then 1194 else 1192) else (if a ≤ 840 then 1786 else 1190)) else (if a ≤ 843 then (if a ≤ 842 then 1188 else 1187) else 1185))))) else
        (if a ≤ 872 then
          (if a ≤ 858 then
            (if a ≤ 851 then
              (if a ≤ 848 then (if a ≤ 846 then (if a ≤ 845 then 1184 else 1183) else (if a ≤ 847 then 1181 else 1180)) else (if a ≤ 850 then (if a ≤ 849 then 1178 else 1177) else 1176)) else
              (if a ≤ 855 then (if a ≤ 853 then (if a ≤ 852 then 3130 else 1173) else (if a ≤ 854 then 2342 else 1170)) else (if a ≤ 857 then (if a ≤ 856 then 1169 else 1167) else 2986))) else
            (if a ≤ 865 then
              (if a ≤ 862 then (if a ≤ 860 then (if a ≤ 859 then 1165 else 1163) else (if a ≤ 861 then 1743 else 1161)) else (if a ≤ 864 then (if a ≤ 863 then 1159 else 1712) else 1157)) else
              (if a ≤ 869 then (if a ≤ 867 then (if a ≤ 866 then 1155 else 1154) else (if a ≤ 868 then 3073 else 1151)) else (if a ≤ 871 then (if a ≤ 870 then 1150 else 1149) else 1147)))) else
          (if a ≤ 886 then
            (if a ≤ 879 then
              (if a ≤ 876 then (if a ≤ 874 then (if a ≤ 873 then 1146 else 2289) else (if a ≤ 875 then 1143 else 3045)) else (if a ≤ 878 then (if a ≤ 877 then 1141 else 1139) else 1138)) else
              (if a ≤ 883 then (if a ≤ 881 then (if a ≤ 880 then 1137 else 1136) else (if a ≤ 882 then 1134 else 1133)) else (if a ≤ 885 then (if a ≤ 884 then 1132 else 1130) else 1129))) else
            (if a ≤ 893 then
              (if a ≤ 890 then (if a ≤ 888 then (if a ≤ 887 then 1128 else 1127) else (if a ≤ 889 then 1125 else 1124)) else (if a ≤ 892 then (if a ≤ 891 then 1123 else 1122) else 1120)) else
              (if a ≤ 897 then (if a ≤ 895 then (if a ≤ 894 then 1119 else 1118) else (if a ≤ 896 then 1117 else 1115)) else (if a ≤ 899 then (if a ≤ 898 then 1114 else 1113) else 1112)))))))))
private theorem cert881 : BlockCertificate 881 900 1000000 weight881 := by decide +kernel
private theorem range881 : CheckedRange 881 900 := checked_range_of_weights weight881 cert881

private def weight901 (a : ℕ) : ℕ :=
  (if a ≤ 459 then
  (if a ≤ 229 then
    (if a ≤ 114 then
      (if a ≤ 57 then
        0 else
        (if a ≤ 86 then
          (if a ≤ 72 then
            0 else
            (if a ≤ 79 then
              0 else
              (if a ≤ 83 then (if a ≤ 81 then 0 else (if a ≤ 82 then 1425 else 890)) else 0))) else
          (if a ≤ 100 then
            (if a ≤ 93 then
              (if a ≤ 90 then (if a ≤ 88 then 0 else (if a ≤ 89 then 830 else 0)) else 0) else
              (if a ≤ 97 then (if a ≤ 95 then 0 else (if a ≤ 96 then 0 else 475)) else 0)) else
            (if a ≤ 107 then
              (if a ≤ 104 then (if a ≤ 102 then 0 else (if a ≤ 103 then 717 else 0)) else 0) else
              0)))) else
      (if a ≤ 172 then
        (if a ≤ 143 then
          (if a ≤ 129 then
            0 else
            (if a ≤ 136 then
              (if a ≤ 133 then (if a ≤ 131 then (if a ≤ 130 then 0 else 1654) else (if a ≤ 132 then 0 else 717)) else 0) else
              (if a ≤ 140 then 0 else (if a ≤ 142 then 0 else 145)))) else
          (if a ≤ 158 then
            (if a ≤ 151 then
              (if a ≤ 147 then 0 else (if a ≤ 149 then (if a ≤ 148 then 113 else 0) else 0)) else
              0) else
            0)) else
        (if a ≤ 201 then
          (if a ≤ 187 then
            (if a ≤ 180 then
              0 else
              (if a ≤ 184 then (if a ≤ 182 then (if a ≤ 181 then 921 else 0) else 0) else (if a ≤ 186 then 0 else 892))) else
            (if a ≤ 194 then
              (if a ≤ 191 then (if a ≤ 189 then 0 else (if a ≤ 190 then 0 else 873)) else (if a ≤ 193 then (if a ≤ 192 then 0 else 864) else 0)) else
              (if a ≤ 198 then (if a ≤ 196 then 0 else (if a ≤ 197 then 847 else 0)) else (if a ≤ 200 then (if a ≤ 199 then 838 else 233) else 0)))) else
          (if a ≤ 215 then
            (if a ≤ 208 then
              (if a ≤ 205 then (if a ≤ 203 then (if a ≤ 202 then 0 else 822) else (if a ≤ 204 then 0 else 213)) else 0) else
              (if a ≤ 212 then (if a ≤ 210 then 0 else (if a ≤ 211 then 790 else 0)) else (if a ≤ 214 then (if a ≤ 213 then 777 else 0) else 0))) else
            (if a ≤ 222 then
              (if a ≤ 219 then (if a ≤ 217 then 0 else (if a ≤ 218 then 678 else 0)) else 0) else
              (if a ≤ 226 then (if a ≤ 224 then (if a ≤ 223 then 748 else 0) else 0) else (if a ≤ 228 then (if a ≤ 227 then 735 else 0) else 728))))))) else
    (if a ≤ 344 then
      (if a ≤ 287 then
        (if a ≤ 258 then
          (if a ≤ 244 then
            (if a ≤ 237 then
              (if a ≤ 233 then (if a ≤ 231 then 0 else (if a ≤ 232 then 0 else 716)) else (if a ≤ 235 then 0 else (if a ≤ 236 then 707 else 704))) else
              (if a ≤ 241 then (if a ≤ 239 then (if a ≤ 238 then 0 else 698) else (if a ≤ 240 then 0 else 692)) else (if a ≤ 243 then (if a ≤ 242 then 0 else 686) else 0))) else
            (if a ≤ 251 then
              (if a ≤ 248 then (if a ≤ 246 then 0 else (if a ≤ 247 then 0 else 673)) else (if a ≤ 250 then (if a ≤ 249 then 670 else 0) else 665)) else
              (if a ≤ 255 then (if a ≤ 253 then 0 else (if a ≤ 254 then 582 else 654)) else (if a ≤ 257 then (if a ≤ 256 then 0 else 649) else 0)))) else
          (if a ≤ 273 then
            (if a ≤ 266 then
              (if a ≤ 262 then 0 else (if a ≤ 264 then (if a ≤ 263 then 634 else 0) else 0)) else
              (if a ≤ 270 then (if a ≤ 268 then (if a ≤ 267 then 625 else 0) else (if a ≤ 269 then 620 else 618)) else (if a ≤ 272 then (if a ≤ 271 then 616 else 0) else 0))) else
            (if a ≤ 280 then
              (if a ≤ 277 then (if a ≤ 275 then (if a ≤ 274 then 1582 else 564) else (if a ≤ 276 then 0 else 602)) else (if a ≤ 279 then (if a ≤ 278 then 1559 else 0) else 120)) else
              (if a ≤ 284 then (if a ≤ 282 then (if a ≤ 281 then 594 else 357) else (if a ≤ 283 then 589 else 0)) else (if a ≤ 286 then 0 else 581))))) else
        (if a ≤ 316 then
          (if a ≤ 302 then
            (if a ≤ 295 then
              (if a ≤ 291 then 0 else (if a ≤ 293 then (if a ≤ 292 then 571 else 569) else (if a ≤ 294 then 122 else 0))) else
              (if a ≤ 299 then (if a ≤ 297 then 0 else (if a ≤ 298 then 560 else 558)) else (if a ≤ 301 then 0 else 1656))) else
            (if a ≤ 309 then
              (if a ≤ 306 then (if a ≤ 304 then 0 else (if a ≤ 305 then 2148 else 817)) else (if a ≤ 308 then (if a ≤ 307 then 1629 else 0) else 810)) else
              (if a ≤ 313 then (if a ≤ 311 then (if a ≤ 310 then 0 else 1608) else (if a ≤ 312 then 802 else 1598)) else (if a ≤ 315 then (if a ≤ 314 then 1593 else 0) else 1583)))) else
          (if a ≤ 330 then
            (if a ≤ 323 then
              (if a ≤ 320 then (if a ≤ 318 then (if a ≤ 317 then 1578 else 0) else (if a ≤ 319 then 1568 else 0)) else (if a ≤ 322 then (if a ≤ 321 then 0 else 1553) else 1548)) else
              (if a ≤ 327 then (if a ≤ 325 then 0 else (if a ≤ 326 then 1534 else 0)) else (if a ≤ 329 then (if a ≤ 328 then 1525 else 0) else 155))) else
            (if a ≤ 337 then
              (if a ≤ 334 then (if a ≤ 332 then (if a ≤ 331 then 1511 else 1507) else (if a ≤ 333 then 0 else 1498)) else (if a ≤ 336 then (if a ≤ 335 then 1168 else 745) else 1484)) else
              (if a ≤ 341 then (if a ≤ 339 then 0 else (if a ≤ 340 then 0 else 1666)) else (if a ≤ 343 then (if a ≤ 342 then 731 else 1458) else 1454)))))) else
      (if a ≤ 402 then
        (if a ≤ 373 then
          (if a ≤ 359 then
            (if a ≤ 352 then
              (if a ≤ 348 then (if a ≤ 346 then (if a ≤ 345 then 1367 else 1446) else (if a ≤ 347 then 1441 else 719)) else (if a ≤ 350 then (if a ≤ 349 then 1433 else 0) else 0)) else
              (if a ≤ 356 then (if a ≤ 354 then (if a ≤ 353 then 1417 else 1413) else (if a ≤ 355 then 1409 else 1405)) else (if a ≤ 358 then (if a ≤ 357 then 677 else 1397) else 1393))) else
            (if a ≤ 366 then
              (if a ≤ 363 then (if a ≤ 361 then (if a ≤ 360 then 664 else 0) else (if a ≤ 362 then 1382 else 0)) else (if a ≤ 365 then 0 else 1594)) else
              (if a ≤ 370 then (if a ≤ 368 then (if a ≤ 367 then 1363 else 1583) else 0) else (if a ≤ 372 then (if a ≤ 371 then 1348 else 1345) else 1341)))) else
          (if a ≤ 388 then
            (if a ≤ 381 then
              (if a ≤ 377 then (if a ≤ 375 then 0 else (if a ≤ 376 then 1330 else 473)) else (if a ≤ 379 then (if a ≤ 378 then 0 else 1320) else (if a ≤ 380 then 0 else 1238))) else
              (if a ≤ 385 then (if a ≤ 383 then (if a ≤ 382 then 1309 else 1306) else (if a ≤ 384 then 652 else 670)) else (if a ≤ 387 then (if a ≤ 386 then 1296 else 0) else 1289))) else
            (if a ≤ 395 then
              (if a ≤ 392 then (if a ≤ 390 then (if a ≤ 389 then 1286 else 865) else 0) else (if a ≤ 394 then (if a ≤ 393 then 637 else 1270) else 1266)) else
              (if a ≤ 399 then (if a ≤ 397 then (if a ≤ 396 then 0 else 1260) else (if a ≤ 398 then 1257 else 1055)) else (if a ≤ 401 then (if a ≤ 400 then 1250 else 1247) else 1914))))) else
        (if a ≤ 431 then
          (if a ≤ 417 then
            (if a ≤ 410 then
              (if a ≤ 406 then (if a ≤ 404 then (if a ≤ 403 then 1241 else 1238) else (if a ≤ 405 then 1235 else 0)) else (if a ≤ 408 then (if a ≤ 407 then 1229 else 613) else (if a ≤ 409 then 1223 else 1220))) else
              (if a ≤ 414 then (if a ≤ 412 then (if a ≤ 411 then 0 else 1214) else (if a ≤ 413 then 1972 else 2013)) else (if a ≤ 416 then (if a ≤ 415 then 1205 else 0) else 0))) else
            (if a ≤ 424 then
              (if a ≤ 421 then (if a ≤ 419 then (if a ≤ 418 then 0 else 1194) else (if a ≤ 420 then 715 else 1188)) else (if a ≤ 423 then (if a ≤ 422 then 1185 else 0) else 1180)) else
              (if a ≤ 428 then (if a ≤ 426 then 0 else (if a ≤ 427 then 1171 else 1169)) else (if a ≤ 430 then (if a ≤ 429 then 0 else 1617) else 1161)))) else
          (if a ≤ 445 then
            (if a ≤ 438 then
              (if a ≤ 435 then (if a ≤ 433 then (if a ≤ 432 then 0 else 1155) else (if a ≤ 434 then 1153 else 2069)) else (if a ≤ 437 then (if a ≤ 436 then 1147 else 0) else 2810)) else
              (if a ≤ 442 then (if a ≤ 440 then (if a ≤ 439 then 1139 else 0) else 0) else (if a ≤ 444 then (if a ≤ 443 then 1129 else 564) else 1124))) else
            (if a ≤ 452 then
              (if a ≤ 449 then (if a ≤ 447 then (if a ≤ 446 then 1122 else 2014) else (if a ≤ 448 then 1117 else 1114)) else (if a ≤ 451 then (if a ≤ 450 then 0 else 2218) else 2213)) else
              (if a ≤ 456 then (if a ≤ 454 then (if a ≤ 453 then 2208 else 2203) else (if a ≤ 455 then 2198 else 2193)) else (if a ≤ 458 then (if a ≤ 457 then 2189 else 2184) else 2179)))))))) else
  (if a ≤ 689 then
    (if a ≤ 574 then
      (if a ≤ 517 then
        (if a ≤ 488 then
          (if a ≤ 474 then
            (if a ≤ 467 then
              (if a ≤ 463 then (if a ≤ 461 then (if a ≤ 460 then 2816 else 2170) else (if a ≤ 462 then 2165 else 2160)) else (if a ≤ 465 then (if a ≤ 464 then 2156 else 2151) else (if a ≤ 466 then 2146 else 2142))) else
              (if a ≤ 471 then (if a ≤ 469 then (if a ≤ 468 then 2137 else 2133) else (if a ≤ 470 then 2128 else 2124)) else (if a ≤ 473 then (if a ≤ 472 then 2119 else 2115) else 2110))) else
            (if a ≤ 481 then
              (if a ≤ 478 then (if a ≤ 476 then (if a ≤ 475 then 2106 else 2101) else (if a ≤ 477 then 2097 else 2093)) else (if a ≤ 480 then (if a ≤ 479 then 2088 else 2084) else 2080)) else
              (if a ≤ 485 then (if a ≤ 483 then (if a ≤ 482 then 2075 else 2071) else (if a ≤ 484 then 2067 else 2062)) else (if a ≤ 487 then (if a ≤ 486 then 2058 else 2054) else 2050)))) else
          (if a ≤ 503 then
            (if a ≤ 496 then
              (if a ≤ 492 then (if a ≤ 490 then (if a ≤ 489 then 2045 else 2041) else (if a ≤ 491 then 2037 else 2033)) else (if a ≤ 494 then (if a ≤ 493 then 2029 else 2700) else (if a ≤ 495 then 2021 else 2017))) else
              (if a ≤ 500 then (if a ≤ 498 then (if a ≤ 497 then 2013 else 2009) else (if a ≤ 499 then 2005 else 2000)) else (if a ≤ 502 then (if a ≤ 501 then 1997 else 1993) else 1989))) else
            (if a ≤ 510 then
              (if a ≤ 507 then (if a ≤ 505 then (if a ≤ 504 then 1985 else 1981) else (if a ≤ 506 then 1977 else 1973)) else (if a ≤ 509 then (if a ≤ 508 then 1969 else 1965) else 1961)) else
              (if a ≤ 514 then (if a ≤ 512 then (if a ≤ 511 then 1957 else 1954) else (if a ≤ 513 then 1950 else 1946)) else (if a ≤ 516 then (if a ≤ 515 then 1942 else 1938) else 1935))))) else
        (if a ≤ 546 then
          (if a ≤ 532 then
            (if a ≤ 525 then
              (if a ≤ 521 then (if a ≤ 519 then (if a ≤ 518 then 2575 else 1927) else (if a ≤ 520 then 1924 else 1920)) else (if a ≤ 523 then (if a ≤ 522 then 2555 else 1913) else (if a ≤ 524 then 1909 else 1905))) else
              (if a ≤ 529 then (if a ≤ 527 then (if a ≤ 526 then 1902 else 1898) else (if a ≤ 528 then 1894 else 1891)) else (if a ≤ 531 then (if a ≤ 530 then 2061 else 1884) else 1880))) else
            (if a ≤ 539 then
              (if a ≤ 536 then (if a ≤ 534 then (if a ≤ 533 then 1877 else 1873) else (if a ≤ 535 then 1870 else 1866)) else (if a ≤ 538 then (if a ≤ 537 then 1863 else 1859) else 1856)) else
              (if a ≤ 543 then (if a ≤ 541 then (if a ≤ 540 then 1852 else 1849) else (if a ≤ 542 then 1846 else 1842)) else (if a ≤ 545 then (if a ≤ 544 then 1839 else 1835) else 2443)))) else
          (if a ≤ 560 then
            (if a ≤ 553 then
              (if a ≤ 550 then (if a ≤ 548 then (if a ≤ 547 then 1829 else 1825) else (if a ≤ 549 then 1822 else 1861)) else (if a ≤ 552 then (if a ≤ 551 then 1815 else 2494) else 1809)) else
              (if a ≤ 557 then (if a ≤ 555 then (if a ≤ 554 then 1806 else 4683) else (if a ≤ 556 then 1799 else 1796)) else (if a ≤ 559 then (if a ≤ 558 then 2689 else 1789) else 1786))) else
            (if a ≤ 567 then
              (if a ≤ 564 then (if a ≤ 562 then (if a ≤ 561 then 1783 else 1780) else (if a ≤ 563 then 1777 else 2660)) else (if a ≤ 566 then (if a ≤ 565 then 1770 else 1767) else 2429)) else
              (if a ≤ 571 then (if a ≤ 569 then (if a ≤ 568 then 1761 else 1758) else (if a ≤ 570 then 2632 else 1752)) else (if a ≤ 573 then (if a ≤ 572 then 1749 else 1746) else 1743)))))) else
      (if a ≤ 632 then
        (if a ≤ 603 then
          (if a ≤ 589 then
            (if a ≤ 582 then
              (if a ≤ 578 then (if a ≤ 576 then (if a ≤ 575 then 1740 else 2605) else (if a ≤ 577 then 1734 else 2307)) else (if a ≤ 580 then (if a ≤ 579 then 1728 else 1725) else (if a ≤ 581 then 1722 else 2578))) else
              (if a ≤ 586 then (if a ≤ 584 then (if a ≤ 583 then 1716 else 1713) else (if a ≤ 585 then 2341 else 1707)) else (if a ≤ 588 then (if a ≤ 587 then 1704 else 1701) else 1698))) else
            (if a ≤ 596 then
              (if a ≤ 593 then (if a ≤ 591 then (if a ≤ 590 then 2260 else 1693) else (if a ≤ 592 then 1690 else 1687)) else (if a ≤ 595 then (if a ≤ 594 then 2245 else 2427) else 1678)) else
              (if a ≤ 600 then (if a ≤ 598 then (if a ≤ 597 then 1676 else 1673) else (if a ≤ 599 then 1670 else 2268)) else (if a ≤ 602 then (if a ≤ 601 then 1664 else 3323) else 1659)))) else
          (if a ≤ 618 then
            (if a ≤ 611 then
              (if a ≤ 607 then (if a ≤ 605 then (if a ≤ 604 then 1656 else 2263) else (if a ≤ 606 then 4032 else 1648)) else (if a ≤ 609 then (if a ≤ 608 then 3290 else 1643) else (if a ≤ 610 then 1640 else 1637))) else
              (if a ≤ 615 then (if a ≤ 613 then (if a ≤ 612 then 2451 else 1632) else (if a ≤ 614 then 1629 else 2227)) else (if a ≤ 617 then (if a ≤ 616 then 3247 else 1621) else 2428))) else
            (if a ≤ 625 then
              (if a ≤ 622 then (if a ≤ 620 then (if a ≤ 619 then 1616 else 3226) else (if a ≤ 621 then 1611 else 1608)) else (if a ≤ 624 then (if a ≤ 623 then 1606 else 2404) else 1600)) else
              (if a ≤ 629 then (if a ≤ 627 then (if a ≤ 626 then 1598 else 2393) else (if a ≤ 628 then 1593 else 1590)) else (if a ≤ 631 then (if a ≤ 630 then 3175 else 1585) else 1583))))) else
        (if a ≤ 661 then
          (if a ≤ 647 then
            (if a ≤ 640 then
              (if a ≤ 636 then (if a ≤ 634 then (if a ≤ 633 then 1580 else 1578) else (if a ≤ 635 then 1575 else 3668)) else (if a ≤ 638 then (if a ≤ 637 then 2076 else 1568) else (if a ≤ 639 then 1565 else 3125))) else
              (if a ≤ 644 then (if a ≤ 642 then (if a ≤ 641 then 1561 else 3806) else (if a ≤ 643 then 1556 else 1553)) else (if a ≤ 646 then (if a ≤ 645 then 1872 else 1548) else 1546))) else
            (if a ≤ 654 then
              (if a ≤ 651 then (if a ≤ 649 then (if a ≤ 648 then 3087 else 1541) else (if a ≤ 650 then 3077 else 2305)) else (if a ≤ 653 then (if a ≤ 652 then 1534 else 1532) else 3059)) else
              (if a ≤ 658 then (if a ≤ 656 then (if a ≤ 655 then 1527 else 1525) else (if a ≤ 657 then 1523 else 3040)) else (if a ≤ 660 then (if a ≤ 659 then 1518 else 2876) else 1513)))) else
          (if a ≤ 675 then
            (if a ≤ 668 then
              (if a ≤ 665 then (if a ≤ 663 then (if a ≤ 662 then 1511 else 2263) else (if a ≤ 664 then 1507 else 1989)) else (if a ≤ 667 then (if a ≤ 666 then 3004 else 1500) else 1498)) else
              (if a ≤ 672 then (if a ≤ 670 then (if a ≤ 669 then 1495 else 1818) else (if a ≤ 671 then 1491 else 2233)) else (if a ≤ 674 then (if a ≤ 673 then 1486 else 1484) else 2470))) else
            (if a ≤ 682 then
              (if a ≤ 679 then (if a ≤ 677 then (if a ≤ 676 then 2959 else 1478) else (if a ≤ 678 then 3604 else 1473)) else (if a ≤ 681 then (if a ≤ 680 then 3064 else 1469) else 1467)) else
              (if a ≤ 686 then (if a ≤ 684 then (if a ≤ 683 then 1465 else 2193) else (if a ≤ 685 then 1460 else 1458)) else (if a ≤ 688 then (if a ≤ 687 then 1456 else 1454) else 1452))))))) else
    (if a ≤ 804 then
      (if a ≤ 747 then
        (if a ≤ 718 then
          (if a ≤ 704 then
            (if a ≤ 697 then
              (if a ≤ 693 then (if a ≤ 691 then (if a ≤ 690 then 1533 else 1448) else (if a ≤ 692 then 1446 else 2165)) else (if a ≤ 695 then (if a ≤ 694 then 1441 else 1439) else (if a ≤ 696 then 2156 else 1435))) else
              (if a ≤ 701 then (if a ≤ 699 then (if a ≤ 698 then 1433 else 1431) else (if a ≤ 700 then 2858 else 1427)) else (if a ≤ 703 then (if a ≤ 702 then 2850 else 1423) else 2841))) else
            (if a ≤ 711 then
              (if a ≤ 708 then (if a ≤ 706 then (if a ≤ 705 then 2128 else 1417) else (if a ≤ 707 then 1415 else 1413)) else (if a ≤ 710 then (if a ≤ 709 then 1411 else 1409) else 1407)) else
              (if a ≤ 715 then (if a ≤ 713 then (if a ≤ 712 then 1405 else 1403) else (if a ≤ 714 then 2125 else 2362)) else (if a ≤ 717 then (if a ≤ 716 then 1397 else 1395) else 1393)))) else
          (if a ≤ 733 then
            (if a ≤ 726 then
              (if a ≤ 722 then (if a ≤ 720 then (if a ≤ 719 then 1391 else 2115) else (if a ≤ 721 then 1387 else 2771)) else (if a ≤ 724 then (if a ≤ 723 then 1384 else 1382) else (if a ≤ 725 then 1380 else 2755))) else
              (if a ≤ 730 then (if a ≤ 728 then (if a ≤ 727 then 1376 else 3053) else (if a ≤ 729 then 1372 else 2740)) else (if a ≤ 732 then (if a ≤ 731 then 1368 else 2050) else 1365))) else
            (if a ≤ 740 then
              (if a ≤ 737 then (if a ≤ 735 then (if a ≤ 734 then 1363 else 2714) else (if a ≤ 736 then 1359 else 1357)) else (if a ≤ 739 then (if a ≤ 738 then 2711 else 1354) else 2703)) else
              (if a ≤ 744 then (if a ≤ 742 then (if a ≤ 741 then 1350 else 1348) else (if a ≤ 743 then 1346 else 1345)) else (if a ≤ 746 then (if a ≤ 745 then 1343 else 1341) else 1339))))) else
        (if a ≤ 776 then
          (if a ≤ 762 then
            (if a ≤ 755 then
              (if a ≤ 751 then (if a ≤ 749 then (if a ≤ 748 then 2674 else 1336) else (if a ≤ 750 then 3258 else 1332)) else (if a ≤ 753 then (if a ≤ 752 then 1330 else 1329) else (if a ≤ 754 then 2180 else 1325))) else
              (if a ≤ 759 then (if a ≤ 757 then (if a ≤ 756 then 2863 else 1322) else (if a ≤ 758 then 1320 else 1977)) else (if a ≤ 761 then (if a ≤ 760 then 2632 else 1315) else 1388))) else
            (if a ≤ 769 then
              (if a ≤ 766 then (if a ≤ 764 then (if a ≤ 763 then 1311 else 1309) else (if a ≤ 765 then 1308 else 1306)) else (if a ≤ 768 then (if a ≤ 767 then 1304 else 1954) else 1301)) else
              (if a ≤ 773 then (if a ≤ 771 then (if a ≤ 770 then 1928 else 1298) else (if a ≤ 772 then 1296 else 1294)) else (if a ≤ 775 then (if a ≤ 774 then 3943 else 1291) else 1289)))) else
          (if a ≤ 790 then
            (if a ≤ 783 then
              (if a ≤ 780 then (if a ≤ 778 then (if a ≤ 777 then 1288 else 1286) else (if a ≤ 779 then 1284 else 1924)) else (if a ≤ 782 then (if a ≤ 781 then 1281 else 2558) else 1278)) else
              (if a ≤ 787 then (if a ≤ 785 then (if a ≤ 784 then 3518 else 1274) else (if a ≤ 786 then 1909 else 1271)) else (if a ≤ 789 then (if a ≤ 788 then 1270 else 1268) else 1266))) else
            (if a ≤ 797 then
              (if a ≤ 794 then (if a ≤ 792 then (if a ≤ 791 then 1265 else 2806) else (if a ≤ 793 then 1262 else 1260)) else (if a ≤ 796 then (if a ≤ 795 then 1714 else 1257) else 1255)) else
              (if a ≤ 801 then (if a ≤ 799 then (if a ≤ 798 then 1880 else 1252) else (if a ≤ 800 then 1250 else 1249)) else (if a ≤ 803 then (if a ≤ 802 then 1247 else 1246) else 1866)))))) else
      (if a ≤ 862 then
        (if a ≤ 833 then
          (if a ≤ 819 then
            (if a ≤ 812 then
              (if a ≤ 808 then (if a ≤ 806 then (if a ≤ 805 then 1243 else 1241) else (if a ≤ 807 then 1240 else 1238)) else (if a ≤ 810 then (if a ≤ 809 then 1237 else 1235) else (if a ≤ 811 then 1234 else 2464))) else
              (if a ≤ 816 then (if a ≤ 814 then (if a ≤ 813 then 1231 else 1229) else (if a ≤ 815 then 1227 else 1839)) else (if a ≤ 818 then (if a ≤ 817 then 1224 else 1223) else 1222))) else
            (if a ≤ 826 then
              (if a ≤ 823 then (if a ≤ 821 then (if a ≤ 820 then 1220 else 1219) else (if a ≤ 822 then 2434 else 1216)) else (if a ≤ 825 then (if a ≤ 824 then 1214 else 1213) else 1211)) else
              (if a ≤ 830 then (if a ≤ 828 then (if a ≤ 827 then 1210 else 1208) else (if a ≤ 829 then 1207 else 1205)) else (if a ≤ 832 then (if a ≤ 831 then 1204 else 2404) else 1201)))) else
          (if a ≤ 848 then
            (if a ≤ 841 then
              (if a ≤ 837 then (if a ≤ 835 then (if a ≤ 834 then 2399 else 1198) else (if a ≤ 836 then 2393 else 1195)) else (if a ≤ 839 then (if a ≤ 838 then 1194 else 1192) else (if a ≤ 840 then 1667 else 1190))) else
              (if a ≤ 845 then (if a ≤ 843 then (if a ≤ 842 then 1188 else 1187) else (if a ≤ 844 then 1185 else 1184)) else (if a ≤ 847 then (if a ≤ 846 then 2365 else 1181) else 1180))) else
            (if a ≤ 855 then
              (if a ≤ 852 then (if a ≤ 850 then (if a ≤ 849 then 1178 else 2353) else (if a ≤ 851 then 1176 else 3874)) else (if a ≤ 854 then (if a ≤ 853 then 1173 else 1171) else 1170)) else
              (if a ≤ 859 then (if a ≤ 857 then (if a ≤ 856 then 1169 else 1167) else (if a ≤ 858 then 2739 else 1165)) else (if a ≤ 861 then (if a ≤ 860 then 1163 else 1162) else 1161))))) else
        (if a ≤ 891 then
          (if a ≤ 877 then
            (if a ≤ 870 then
              (if a ≤ 866 then (if a ≤ 864 then (if a ≤ 863 then 1159 else 2315) else (if a ≤ 865 then 1157 else 1155)) else (if a ≤ 868 then (if a ≤ 867 then 1154 else 1153) else (if a ≤ 869 then 1151 else 1725))) else
              (if a ≤ 874 then (if a ≤ 872 then (if a ≤ 871 then 1149 else 1147) else (if a ≤ 873 then 1146 else 2289)) else (if a ≤ 876 then (if a ≤ 875 then 1143 else 1142) else 1141))) else
            (if a ≤ 884 then
              (if a ≤ 881 then (if a ≤ 879 then (if a ≤ 878 then 1139 else 1138) else (if a ≤ 880 then 2273 else 1136)) else (if a ≤ 883 then (if a ≤ 882 then 2268 else 1133) else 2263)) else
              (if a ≤ 888 then (if a ≤ 886 then (if a ≤ 885 then 1130 else 1129) else (if a ≤ 887 then 1128 else 1690)) else (if a ≤ 890 then (if a ≤ 889 then 1125 else 1124) else 1123)))) else
          (if a ≤ 905 then
            (if a ≤ 898 then
              (if a ≤ 895 then (if a ≤ 893 then (if a ≤ 892 then 1122 else 1120) else (if a ≤ 894 then 1119 else 1118)) else (if a ≤ 897 then (if a ≤ 896 then 1117 else 1115) else 1114)) else
              (if a ≤ 902 then (if a ≤ 900 then (if a ≤ 899 then 1113 else 2223) else (if a ≤ 901 then 1110 else 1109)) else (if a ≤ 904 then (if a ≤ 903 then 1108 else 1107) else 1105))) else
            (if a ≤ 912 then
              (if a ≤ 909 then (if a ≤ 907 then (if a ≤ 906 then 1104 else 1103) else (if a ≤ 908 then 1102 else 1101)) else (if a ≤ 911 then (if a ≤ 910 then 1099 else 1098) else 1097)) else
              (if a ≤ 916 then (if a ≤ 914 then (if a ≤ 913 then 1096 else 1095) else (if a ≤ 915 then 1093 else 1092)) else (if a ≤ 918 then (if a ≤ 917 then 1091 else 1090) else 1089)))))))))
private theorem cert901 : BlockCertificate 901 919 1000000 weight901 := by decide +kernel
private theorem range901 : CheckedRange 901 919 := checked_range_of_weights weight901 cert901

theorem window_881_919 : CheckedRange 881 919 :=
  (adjacent_ranges range881 range901)

end Erdos542Packing
