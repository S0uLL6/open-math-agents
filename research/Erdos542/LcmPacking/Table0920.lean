module
public import Blocks

public section
namespace Erdos542Packing
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def weight920 (a : ℕ) : ℕ :=
  (if a ≤ 469 then
  (if a ≤ 234 then
    (if a ≤ 117 then
      (if a ≤ 58 then
        0 else
        (if a ≤ 88 then
          (if a ≤ 73 then
            (if a ≤ 66 then
              (if a ≤ 62 then (if a ≤ 60 then 0 else (if a ≤ 61 then 1419 else 0)) else 0) else
              (if a ≤ 70 then 0 else (if a ≤ 72 then (if a ≤ 71 then 777 else 0) else 0))) else
            (if a ≤ 81 then
              (if a ≤ 77 then (if a ≤ 75 then (if a ≤ 74 then 595 else 0) else 0) else 0) else
              0)) else
          (if a ≤ 103 then
            (if a ≤ 96 then
              (if a ≤ 92 then (if a ≤ 90 then (if a ≤ 89 then 830 else 0) else 0) else 0) else
              (if a ≤ 100 then 0 else (if a ≤ 102 then 0 else 717))) else
            0))) else
      (if a ≤ 176 then
        (if a ≤ 147 then
          (if a ≤ 132 then
            (if a ≤ 125 then
              (if a ≤ 121 then 0 else (if a ≤ 123 then (if a ≤ 122 then 0 else 1425) else 0)) else
              0) else
            0) else
          (if a ≤ 162 then
            (if a ≤ 155 then
              0 else
              (if a ≤ 159 then (if a ≤ 157 then 0 else (if a ≤ 158 then 0 else 523)) else 0)) else
            0)) else
        (if a ≤ 205 then
          (if a ≤ 191 then
            (if a ≤ 184 then
              0 else
              (if a ≤ 188 then 0 else (if a ≤ 190 then 0 else 873))) else
            (if a ≤ 198 then
              (if a ≤ 195 then (if a ≤ 193 then (if a ≤ 192 then 753 else 864) else (if a ≤ 194 then 761 else 0)) else (if a ≤ 197 then (if a ≤ 196 then 0 else 847) else 155)) else
              (if a ≤ 202 then (if a ≤ 200 then (if a ≤ 199 then 838 else 299) else (if a ≤ 201 then 830 else 731)) else (if a ≤ 204 then (if a ≤ 203 then 822 else 0) else 0)))) else
          (if a ≤ 220 then
            (if a ≤ 213 then
              (if a ≤ 209 then (if a ≤ 207 then (if a ≤ 206 then 0 else 685) else 0) else (if a ≤ 211 then (if a ≤ 210 then 0 else 790) else 0)) else
              (if a ≤ 217 then (if a ≤ 215 then (if a ≤ 214 then 690 else 0) else (if a ≤ 216 then 0 else 769)) else 0)) else
            (if a ≤ 227 then
              (if a ≤ 224 then (if a ≤ 222 then (if a ≤ 221 then 755 else 0) else (if a ≤ 223 then 748 else 0)) else (if a ≤ 226 then 0 else 735)) else
              (if a ≤ 231 then (if a ≤ 229 then (if a ≤ 228 then 0 else 728) else (if a ≤ 230 then 0 else 257)) else (if a ≤ 233 then (if a ≤ 232 then 0 else 716) else 0))))))) else
    (if a ≤ 352 then
      (if a ≤ 293 then
        (if a ≤ 264 then
          (if a ≤ 249 then
            (if a ≤ 242 then
              (if a ≤ 238 then (if a ≤ 236 then 0 else (if a ≤ 237 then 704 else 0)) else (if a ≤ 240 then (if a ≤ 239 then 698 else 0) else (if a ≤ 241 then 692 else 0))) else
              (if a ≤ 246 then 0 else (if a ≤ 248 then 0 else 670))) else
            (if a ≤ 257 then
              (if a ≤ 253 then (if a ≤ 251 then (if a ≤ 250 then 0 else 665) else 0) else (if a ≤ 255 then 0 else (if a ≤ 256 then 0 else 649))) else
              (if a ≤ 261 then (if a ≤ 259 then (if a ≤ 258 then 0 else 644) else (if a ≤ 260 then 0 else 639)) else (if a ≤ 263 then (if a ≤ 262 then 564 else 634) else 0)))) else
          (if a ≤ 279 then
            (if a ≤ 272 then
              (if a ≤ 268 then (if a ≤ 266 then 0 else (if a ≤ 267 then 625 else 463)) else (if a ≤ 270 then (if a ≤ 269 then 620 else 0) else (if a ≤ 271 then 616 else 0))) else
              (if a ≤ 276 then (if a ≤ 274 then (if a ≤ 273 then 611 else 609) else 0) else (if a ≤ 278 then (if a ≤ 277 then 602 else 1559) else 0))) else
            (if a ≤ 286 then
              (if a ≤ 283 then (if a ≤ 281 then (if a ≤ 280 then 0 else 594) else (if a ≤ 282 then 0 else 589)) else (if a ≤ 285 then (if a ≤ 284 then 587 else 0) else 0)) else
              (if a ≤ 290 then 0 else (if a ≤ 292 then (if a ≤ 291 then 475 else 571) else 569))))) else
        (if a ≤ 323 then
          (if a ≤ 308 then
            (if a ≤ 301 then
              (if a ≤ 297 then 0 else (if a ≤ 299 then (if a ≤ 298 then 1455 else 0) else 0)) else
              (if a ≤ 305 then (if a ≤ 303 then 0 else (if a ≤ 304 then 0 else 547)) else (if a ≤ 307 then (if a ≤ 306 then 0 else 1629) else 0))) else
            (if a ≤ 316 then
              (if a ≤ 312 then (if a ≤ 310 then (if a ≤ 309 then 810 else 1613) else (if a ≤ 311 then 1608 else 802)) else (if a ≤ 314 then (if a ≤ 313 then 1598 else 1593) else (if a ≤ 315 then 0 else 1583))) else
              (if a ≤ 320 then (if a ≤ 318 then (if a ≤ 317 then 1578 else 0) else (if a ≤ 319 then 0 else 986)) else (if a ≤ 322 then (if a ≤ 321 then 1469 else 0) else 0)))) else
          (if a ≤ 338 then
            (if a ≤ 331 then
              (if a ≤ 327 then (if a ≤ 325 then (if a ≤ 324 then 21 else 0) else (if a ≤ 326 then 1534 else 0)) else (if a ≤ 329 then (if a ≤ 328 then 1525 else 1520) else (if a ≤ 330 then 0 else 1511))) else
              (if a ≤ 335 then (if a ≤ 333 then (if a ≤ 332 then 1507 else 0) else (if a ≤ 334 then 1498 else 338)) else (if a ≤ 337 then (if a ≤ 336 then 0 else 1484) else 0))) else
            (if a ≤ 345 then
              (if a ≤ 342 then (if a ≤ 340 then (if a ≤ 339 then 0 else 391) else (if a ≤ 341 then 1467 else 0)) else (if a ≤ 344 then (if a ≤ 343 then 1458 else 1454) else 0)) else
              (if a ≤ 349 then (if a ≤ 347 then (if a ≤ 346 then 1446 else 1441) else (if a ≤ 348 then 719 else 1433)) else 0))))) else
      (if a ≤ 411 then
        (if a ≤ 382 then
          (if a ≤ 367 then
            (if a ≤ 360 then
              (if a ≤ 356 then (if a ≤ 354 then (if a ≤ 353 then 1417 else 2173) else (if a ≤ 355 then 1409 else 1405)) else (if a ≤ 358 then (if a ≤ 357 then 0 else 1397) else (if a ≤ 359 then 1393 else 0))) else
              (if a ≤ 364 then (if a ≤ 362 then (if a ≤ 361 then 1386 else 1382) else (if a ≤ 363 then 689 else 0)) else (if a ≤ 366 then 0 else 1363))) else
            (if a ≤ 375 then
              (if a ≤ 371 then (if a ≤ 369 then (if a ≤ 368 then 1359 else 678) else 0) else (if a ≤ 373 then (if a ≤ 372 then 1471 else 1341) else 0)) else
              (if a ≤ 379 then (if a ≤ 377 then (if a ≤ 376 then 1330 else 1327) else (if a ≤ 378 then 1409 else 1320)) else (if a ≤ 381 then (if a ≤ 380 then 0 else 1238) else 1309)))) else
          (if a ≤ 397 then
            (if a ≤ 390 then
              (if a ≤ 386 then (if a ≤ 384 then (if a ≤ 383 then 1306 else 652) else (if a ≤ 385 then 920 else 1296)) else (if a ≤ 388 then (if a ≤ 387 then 646 else 1289) else (if a ≤ 389 then 1286 else 865))) else
              (if a ≤ 394 then (if a ≤ 392 then (if a ≤ 391 then 1279 else 842) else (if a ≤ 393 then 1200 else 1270)) else (if a ≤ 396 then (if a ≤ 395 then 1266 else 758) else 1260))) else
            (if a ≤ 404 then
              (if a ≤ 401 then (if a ≤ 399 then (if a ≤ 398 then 1257 else 0) else (if a ≤ 400 then 1230 else 1247)) else (if a ≤ 403 then (if a ≤ 402 then 1085 else 1241) else 1238)) else
              (if a ≤ 408 then (if a ≤ 406 then (if a ≤ 405 then 0 else 1170) else (if a ≤ 407 then 2614 else 0)) else (if a ≤ 410 then (if a ≤ 409 then 1223 else 1220) else 2190))))) else
        (if a ≤ 440 then
          (if a ≤ 426 then
            (if a ≤ 419 then
              (if a ≤ 415 then (if a ≤ 413 then (if a ≤ 412 then 1214 else 1211) else (if a ≤ 414 then 725 else 1205)) else (if a ≤ 417 then 0 else (if a ≤ 418 then 1607 else 1194))) else
              (if a ≤ 423 then (if a ≤ 421 then (if a ≤ 420 then 0 else 1188) else (if a ≤ 422 then 1185 else 0)) else (if a ≤ 425 then (if a ≤ 424 then 1180 else 0) else 2113))) else
            (if a ≤ 433 then
              (if a ≤ 430 then (if a ≤ 428 then (if a ≤ 427 then 566 else 1169) else (if a ≤ 429 then 1135 else 1938)) else (if a ≤ 432 then (if a ≤ 431 then 1161 else 0) else 1155)) else
              (if a ≤ 437 then (if a ≤ 435 then (if a ≤ 434 then 0 else 2069) else (if a ≤ 436 then 1147 else 0)) else (if a ≤ 439 then (if a ≤ 438 then 2810 else 1139) else 0)))) else
          (if a ≤ 455 then
            (if a ≤ 448 then
              (if a ≤ 444 then (if a ≤ 442 then 0 else (if a ≤ 443 then 1129 else 676)) else (if a ≤ 446 then (if a ≤ 445 then 1124 else 1122) else (if a ≤ 447 then 1119 else 1117))) else
              (if a ≤ 452 then (if a ≤ 450 then (if a ≤ 449 then 1114 else 1090) else (if a ≤ 451 then 1109 else 1107)) else (if a ≤ 454 then (if a ≤ 453 then 0 else 1102) else 0))) else
            (if a ≤ 462 then
              (if a ≤ 459 then (if a ≤ 457 then (if a ≤ 456 then 0 else 1095) else (if a ≤ 458 then 1092 else 0)) else (if a ≤ 461 then (if a ≤ 460 then 1087 else 2170) else 2165)) else
              (if a ≤ 466 then (if a ≤ 464 then (if a ≤ 463 then 2160 else 2156) else (if a ≤ 465 then 2523 else 2146)) else (if a ≤ 468 then (if a ≤ 467 then 2142 else 2137) else 2133)))))))) else
  (if a ≤ 704 then
    (if a ≤ 587 then
      (if a ≤ 528 then
        (if a ≤ 499 then
          (if a ≤ 484 then
            (if a ≤ 477 then
              (if a ≤ 473 then (if a ≤ 471 then (if a ≤ 470 then 2128 else 2124) else (if a ≤ 472 then 2119 else 2115)) else (if a ≤ 475 then (if a ≤ 474 then 2110 else 2106) else (if a ≤ 476 then 2101 else 2097))) else
              (if a ≤ 481 then (if a ≤ 479 then (if a ≤ 478 then 2093 else 2088) else (if a ≤ 480 then 2084 else 2080)) else (if a ≤ 483 then (if a ≤ 482 then 2075 else 2071) else 2067))) else
            (if a ≤ 492 then
              (if a ≤ 488 then (if a ≤ 486 then (if a ≤ 485 then 2062 else 2744) else (if a ≤ 487 then 2054 else 2050)) else (if a ≤ 490 then (if a ≤ 489 then 2045 else 2386) else (if a ≤ 491 then 2037 else 2033))) else
              (if a ≤ 496 then (if a ≤ 494 then (if a ≤ 493 then 2029 else 2317) else (if a ≤ 495 then 2021 else 2017)) else (if a ≤ 498 then (if a ≤ 497 then 2013 else 2009) else 2005)))) else
          (if a ≤ 514 then
            (if a ≤ 507 then
              (if a ≤ 503 then (if a ≤ 501 then (if a ≤ 500 then 2000 else 1997) else (if a ≤ 502 then 1993 else 1989)) else (if a ≤ 505 then (if a ≤ 504 then 1985 else 1981) else (if a ≤ 506 then 1977 else 1973))) else
              (if a ≤ 511 then (if a ≤ 509 then (if a ≤ 508 then 1969 else 1965) else (if a ≤ 510 then 1961 else 1957)) else (if a ≤ 513 then (if a ≤ 512 then 1954 else 1950) else 1946))) else
            (if a ≤ 521 then
              (if a ≤ 518 then (if a ≤ 516 then (if a ≤ 515 then 1942 else 1938) else (if a ≤ 517 then 1935 else 1931)) else (if a ≤ 520 then (if a ≤ 519 then 1927 else 1924) else 1920)) else
              (if a ≤ 525 then (if a ≤ 523 then (if a ≤ 522 then 1916 else 1913) else (if a ≤ 524 then 1909 else 1905)) else (if a ≤ 527 then (if a ≤ 526 then 1902 else 1898) else 1894))))) else
        (if a ≤ 558 then
          (if a ≤ 543 then
            (if a ≤ 536 then
              (if a ≤ 532 then (if a ≤ 530 then (if a ≤ 529 then 1891 else 1887) else (if a ≤ 531 then 1884 else 2072)) else (if a ≤ 534 then (if a ≤ 533 then 1877 else 1873) else (if a ≤ 535 then 1870 else 1866))) else
              (if a ≤ 540 then (if a ≤ 538 then (if a ≤ 537 then 1863 else 1859) else (if a ≤ 539 then 1856 else 1852)) else (if a ≤ 542 then (if a ≤ 541 then 1849 else 1846) else 1842))) else
            (if a ≤ 551 then
              (if a ≤ 547 then (if a ≤ 545 then (if a ≤ 544 then 1839 else 1835) else (if a ≤ 546 then 1832 else 1829)) else (if a ≤ 549 then (if a ≤ 548 then 1825 else 1822) else (if a ≤ 550 then 2111 else 1815))) else
              (if a ≤ 555 then (if a ≤ 553 then (if a ≤ 552 then 1812 else 1809) else (if a ≤ 554 then 1806 else 2703)) else (if a ≤ 557 then (if a ≤ 556 then 1799 else 1796) else 2390)))) else
          (if a ≤ 573 then
            (if a ≤ 566 then
              (if a ≤ 562 then (if a ≤ 560 then (if a ≤ 559 then 1789 else 1905) else (if a ≤ 561 then 2674 else 1780)) else (if a ≤ 564 then (if a ≤ 563 then 1777 else 2660) else (if a ≤ 565 then 1770 else 1767))) else
              (if a ≤ 570 then (if a ≤ 568 then (if a ≤ 567 then 1764 else 1761) else (if a ≤ 569 then 1758 else 2522)) else (if a ≤ 572 then (if a ≤ 571 then 1752 else 2301) else 1746))) else
            (if a ≤ 580 then
              (if a ≤ 577 then (if a ≤ 575 then (if a ≤ 574 then 2323 else 1740) else (if a ≤ 576 then 1852 else 1734)) else (if a ≤ 579 then (if a ≤ 578 then 2297 else 1728) else 2299)) else
              (if a ≤ 584 then (if a ≤ 582 then (if a ≤ 581 then 1722 else 1817) else (if a ≤ 583 then 1716 else 1713)) else (if a ≤ 586 then (if a ≤ 585 then 2341 else 1707) else 1704)))))) else
      (if a ≤ 646 then
        (if a ≤ 617 then
          (if a ≤ 602 then
            (if a ≤ 595 then
              (if a ≤ 591 then (if a ≤ 589 then (if a ≤ 588 then 2445 else 1698) else (if a ≤ 590 then 1695 else 1693)) else (if a ≤ 593 then (if a ≤ 592 then 1690 else 1687) else (if a ≤ 594 then 2245 else 2091))) else
              (if a ≤ 599 then (if a ≤ 597 then (if a ≤ 596 then 1678 else 1676) else (if a ≤ 598 then 2230 else 1670)) else (if a ≤ 601 then (if a ≤ 600 then 2202 else 1664) else 1745))) else
            (if a ≤ 610 then
              (if a ≤ 606 then (if a ≤ 604 then (if a ≤ 603 then 1659 else 1656) else (if a ≤ 605 then 2263 else 2201)) else (if a ≤ 608 then (if a ≤ 607 then 1648 else 1645) else (if a ≤ 609 then 1643 else 1640))) else
              (if a ≤ 614 then (if a ≤ 612 then (if a ≤ 611 then 1637 else 1938) else (if a ≤ 613 then 1632 else 1629)) else (if a ≤ 616 then (if a ≤ 615 then 2440 else 3247) else 1621)))) else
          (if a ≤ 632 then
            (if a ≤ 625 then
              (if a ≤ 621 then (if a ≤ 619 then (if a ≤ 618 then 2428 else 1616) else (if a ≤ 620 then 1613 else 1611)) else (if a ≤ 623 then (if a ≤ 622 then 1608 else 1606) else (if a ≤ 624 then 2404 else 1600))) else
              (if a ≤ 629 then (if a ≤ 627 then (if a ≤ 626 then 1598 else 1595) else (if a ≤ 628 then 1593 else 1590)) else (if a ≤ 631 then (if a ≤ 630 then 3175 else 1585) else 1583))) else
            (if a ≤ 639 then
              (if a ≤ 636 then (if a ≤ 634 then (if a ≤ 633 then 1580 else 1578) else (if a ≤ 635 then 1575 else 3145)) else (if a ≤ 638 then (if a ≤ 637 then 2381 else 3135) else 1565)) else
              (if a ≤ 643 then (if a ≤ 641 then (if a ≤ 640 then 2140 else 1561) else (if a ≤ 642 then 1647 else 1556)) else (if a ≤ 645 then (if a ≤ 644 then 3106 else 1551) else 3096))))) else
        (if a ≤ 675 then
          (if a ≤ 661 then
            (if a ≤ 654 then
              (if a ≤ 650 then (if a ≤ 648 then (if a ≤ 647 then 1546 else 3067) else (if a ≤ 649 then 1541 else 3077)) else (if a ≤ 652 then (if a ≤ 651 then 1537 else 1534) else (if a ≤ 653 then 1532 else 3736))) else
              (if a ≤ 658 then (if a ≤ 656 then (if a ≤ 655 then 1527 else 1525) else (if a ≤ 657 then 1523 else 1520)) else (if a ≤ 660 then (if a ≤ 659 then 1518 else 3031) else 1513))) else
            (if a ≤ 668 then
              (if a ≤ 665 then (if a ≤ 663 then (if a ≤ 662 then 1511 else 1509) else (if a ≤ 664 then 1507 else 1989)) else (if a ≤ 667 then (if a ≤ 666 then 3004 else 1500) else 1498)) else
              (if a ≤ 672 then (if a ≤ 670 then (if a ≤ 669 then 1495 else 2648) else (if a ≤ 671 then 1491 else 2977)) else (if a ≤ 674 then (if a ≤ 673 then 1486 else 1484) else 2223)))) else
          (if a ≤ 690 then
            (if a ≤ 683 then
              (if a ≤ 679 then (if a ≤ 677 then (if a ≤ 676 then 2959 else 1478) else (if a ≤ 678 then 3604 else 1473)) else (if a ≤ 681 then (if a ≤ 680 then 2551 else 1469) else (if a ≤ 682 then 1467 else 1465))) else
              (if a ≤ 687 then (if a ≤ 685 then (if a ≤ 684 then 2924 else 1460) else (if a ≤ 686 then 1458 else 1456)) else (if a ≤ 689 then (if a ≤ 688 then 1454 else 1452) else 2899))) else
            (if a ≤ 697 then
              (if a ≤ 694 then (if a ≤ 692 then (if a ≤ 691 then 1448 else 1446) else (if a ≤ 693 then 1908 else 1441)) else (if a ≤ 696 then (if a ≤ 695 then 1439 else 2156) else 1435)) else
              (if a ≤ 701 then (if a ≤ 699 then (if a ≤ 698 then 1433 else 1431) else (if a ≤ 700 then 2858 else 1427)) else (if a ≤ 703 then (if a ≤ 702 then 2850 else 1423) else 2841))))))) else
    (if a ≤ 822 then
      (if a ≤ 763 then
        (if a ≤ 734 then
          (if a ≤ 719 then
            (if a ≤ 712 then
              (if a ≤ 708 then (if a ≤ 706 then (if a ≤ 705 then 2484 else 1417) else (if a ≤ 707 then 1415 else 2119)) else (if a ≤ 710 then (if a ≤ 709 then 1411 else 1409) else (if a ≤ 711 then 1407 else 1405))) else
              (if a ≤ 716 then (if a ≤ 714 then (if a ≤ 713 then 1403 else 2802) else (if a ≤ 715 then 2362 else 1397)) else (if a ≤ 718 then (if a ≤ 717 then 1395 else 1393) else 1391))) else
            (if a ≤ 727 then
              (if a ≤ 723 then (if a ≤ 721 then (if a ≤ 720 then 2778 else 1387) else (if a ≤ 722 then 1386 else 1384)) else (if a ≤ 725 then (if a ≤ 724 then 1382 else 1380) else (if a ≤ 726 then 2067 else 1376))) else
              (if a ≤ 731 then (if a ≤ 729 then (if a ≤ 728 then 2748 else 1372) else (if a ≤ 730 then 2740 else 1368)) else (if a ≤ 733 then (if a ≤ 732 then 2733 else 1365) else 1363)))) else
          (if a ≤ 749 then
            (if a ≤ 742 then
              (if a ≤ 738 then (if a ≤ 736 then (if a ≤ 735 then 2064 else 1359) else (if a ≤ 737 then 1357 else 2033)) else (if a ≤ 740 then (if a ≤ 739 then 1354 else 2703) else (if a ≤ 741 then 1733 else 2696))) else
              (if a ≤ 746 then (if a ≤ 744 then (if a ≤ 743 then 1346 else 2017) else (if a ≤ 745 then 1343 else 1341)) else (if a ≤ 748 then (if a ≤ 747 then 1339 else 2674) else 1336))) else
            (if a ≤ 756 then
              (if a ≤ 753 then (if a ≤ 751 then (if a ≤ 750 then 3258 else 1332) else (if a ≤ 752 then 1330 else 1329)) else (if a ≤ 755 then (if a ≤ 754 then 1327 else 1325) else 2119)) else
              (if a ≤ 760 then (if a ≤ 758 then (if a ≤ 757 then 1322 else 1320) else (if a ≤ 759 then 1977 else 2742)) else (if a ≤ 762 then (if a ≤ 761 then 1315 else 1969) else 1311))))) else
        (if a ≤ 793 then
          (if a ≤ 778 then
            (if a ≤ 771 then
              (if a ≤ 767 then (if a ≤ 765 then (if a ≤ 764 then 1309 else 2420) else (if a ≤ 766 then 1306 else 1304)) else (if a ≤ 769 then (if a ≤ 768 then 1954 else 1301) else (if a ≤ 770 then 1678 else 1298))) else
              (if a ≤ 775 then (if a ≤ 773 then (if a ≤ 772 then 1296 else 1294) else (if a ≤ 774 then 1938 else 1291)) else (if a ≤ 777 then (if a ≤ 776 then 1289 else 1288) else 1286))) else
            (if a ≤ 786 then
              (if a ≤ 782 then (if a ≤ 780 then (if a ≤ 779 then 1284 else 1924) else (if a ≤ 781 then 1281 else 1279)) else (if a ≤ 784 then (if a ≤ 783 then 1278 else 1816) else (if a ≤ 785 then 1274 else 1345))) else
              (if a ≤ 790 then (if a ≤ 788 then (if a ≤ 787 then 1271 else 1270) else (if a ≤ 789 then 1268 else 1266)) else (if a ≤ 792 then (if a ≤ 791 then 1265 else 1894) else 1262)))) else
          (if a ≤ 808 then
            (if a ≤ 801 then
              (if a ≤ 797 then (if a ≤ 795 then (if a ≤ 794 then 1260 else 1887) else (if a ≤ 796 then 1257 else 1255)) else (if a ≤ 799 then (if a ≤ 798 then 3459 else 1252) else (if a ≤ 800 then 1271 else 1249))) else
              (if a ≤ 805 then (if a ≤ 803 then (if a ≤ 802 then 1247 else 1246) else (if a ≤ 804 then 1404 else 1885)) else (if a ≤ 807 then (if a ≤ 806 then 1241 else 1240) else 1238))) else
            (if a ≤ 815 then
              (if a ≤ 812 then (if a ≤ 810 then (if a ≤ 809 then 1237 else 3334) else (if a ≤ 811 then 1234 else 1294)) else (if a ≤ 814 then (if a ≤ 813 then 1231 else 1229) else 1227)) else
              (if a ≤ 819 then (if a ≤ 817 then (if a ≤ 816 then 2965 else 1224) else (if a ≤ 818 then 1223 else 1222)) else (if a ≤ 821 then (if a ≤ 820 then 1220 else 1219) else 1217)))))) else
      (if a ≤ 881 then
        (if a ≤ 852 then
          (if a ≤ 837 then
            (if a ≤ 830 then
              (if a ≤ 826 then (if a ≤ 824 then (if a ≤ 823 then 1216 else 1214) else (if a ≤ 825 then 1526 else 1211)) else (if a ≤ 828 then (if a ≤ 827 then 1210 else 1812) else (if a ≤ 829 then 1207 else 1205))) else
              (if a ≤ 834 then (if a ≤ 832 then (if a ≤ 831 then 1204 else 2404) else (if a ≤ 833 then 1412 else 2399)) else (if a ≤ 836 then (if a ≤ 835 then 1198 else 1584) else 1195))) else
            (if a ≤ 845 then
              (if a ≤ 841 then (if a ≤ 839 then (if a ≤ 838 then 1194 else 1192) else (if a ≤ 840 then 2381 else 1190)) else (if a ≤ 843 then (if a ≤ 842 then 1188 else 1187) else (if a ≤ 844 then 1185 else 1184))) else
              (if a ≤ 849 then (if a ≤ 847 then (if a ≤ 846 then 2365 else 1181) else (if a ≤ 848 then 1180 else 1178)) else (if a ≤ 851 then (if a ≤ 850 then 2353 else 1176) else 1174)))) else
          (if a ≤ 867 then
            (if a ≤ 860 then
              (if a ≤ 856 then (if a ≤ 854 then (if a ≤ 853 then 1173 else 1776) else (if a ≤ 855 then 1170 else 1169)) else (if a ≤ 858 then (if a ≤ 857 then 1167 else 1197) else (if a ≤ 859 then 1165 else 1163))) else
              (if a ≤ 864 then (if a ≤ 862 then (if a ≤ 861 then 1162 else 1161) else (if a ≤ 863 then 1159 else 2315)) else (if a ≤ 866 then (if a ≤ 865 then 1157 else 1155) else 1164))) else
            (if a ≤ 874 then
              (if a ≤ 871 then (if a ≤ 869 then (if a ≤ 868 then 2305 else 1151) else (if a ≤ 870 then 1150 else 1149)) else (if a ≤ 873 then (if a ≤ 872 then 1147 else 1146) else 2289)) else
              (if a ≤ 878 then (if a ≤ 876 then (if a ≤ 875 then 1143 else 1142) else (if a ≤ 877 then 1141 else 1139)) else (if a ≤ 880 then (if a ≤ 879 then 1138 else 2273) else 1136))))) else
        (if a ≤ 910 then
          (if a ≤ 896 then
            (if a ≤ 889 then
              (if a ≤ 885 then (if a ≤ 883 then (if a ≤ 882 then 2295 else 1133) else (if a ≤ 884 then 2263 else 1695)) else (if a ≤ 887 then (if a ≤ 886 then 1129 else 1128) else (if a ≤ 888 then 1690 else 1125))) else
              (if a ≤ 893 then (if a ≤ 891 then (if a ≤ 890 then 1124 else 1123) else (if a ≤ 892 then 1122 else 1120)) else (if a ≤ 895 then (if a ≤ 894 then 1119 else 1118) else 1117))) else
            (if a ≤ 903 then
              (if a ≤ 900 then (if a ≤ 898 then (if a ≤ 897 then 1115 else 1114) else (if a ≤ 899 then 1113 else 1133)) else (if a ≤ 902 then (if a ≤ 901 then 1110 else 1109) else 2937)) else
              (if a ≤ 907 then (if a ≤ 905 then (if a ≤ 904 then 1107 else 1105) else (if a ≤ 906 then 3643 else 1103)) else (if a ≤ 909 then (if a ≤ 908 then 1102 else 1101) else 2198)))) else
          (if a ≤ 925 then
            (if a ≤ 918 then
              (if a ≤ 914 then (if a ≤ 912 then (if a ≤ 911 then 1098 else 2193) else (if a ≤ 913 then 1096 else 1095)) else (if a ≤ 916 then (if a ≤ 915 then 1093 else 1092) else (if a ≤ 917 then 1091 else 2179))) else
              (if a ≤ 922 then (if a ≤ 920 then (if a ≤ 919 then 1089 else 1087) else (if a ≤ 921 then 1086 else 1085)) else (if a ≤ 924 then (if a ≤ 923 then 1084 else 1083) else 1082))) else
            (if a ≤ 932 then
              (if a ≤ 929 then (if a ≤ 927 then (if a ≤ 926 then 1080 else 1079) else (if a ≤ 928 then 1078 else 1077)) else (if a ≤ 931 then (if a ≤ 930 then 1076 else 1075) else 1073)) else
              (if a ≤ 936 then (if a ≤ 934 then (if a ≤ 933 then 1072 else 1071) else (if a ≤ 935 then 1070 else 1069)) else (if a ≤ 938 then (if a ≤ 937 then 1068 else 1067) else 1065)))))))))
private theorem cert920 : BlockCertificate 920 939 1000000 weight920 := by decide +kernel
private theorem range920 : CheckedRange 920 939 := checked_range_of_weights weight920 cert920

private def weight940 (a : ℕ) : ℕ :=
  (if a ≤ 480 then
  (if a ≤ 240 then
    (if a ≤ 120 then
      (if a ≤ 60 then
        0 else
        (if a ≤ 90 then
          (if a ≤ 75 then
            (if a ≤ 68 then
              (if a ≤ 64 then (if a ≤ 62 then (if a ≤ 61 then 0 else 1386) else 0) else 0) else
              0) else
            (if a ≤ 83 then
              0 else
              (if a ≤ 87 then 0 else (if a ≤ 89 then (if a ≤ 88 then 0 else 830) else 0)))) else
          (if a ≤ 105 then
            0 else
            (if a ≤ 113 then
              (if a ≤ 109 then (if a ≤ 107 then (if a ≤ 106 then 0 else 690) else (if a ≤ 108 then 0 else 678)) else (if a ≤ 111 then 0 else (if a ≤ 112 then 0 else 654))) else
              (if a ≤ 117 then 0 else (if a ≤ 119 then (if a ≤ 118 then 1467 else 0) else 0)))))) else
      (if a ≤ 180 then
        (if a ≤ 150 then
          (if a ≤ 135 then
            (if a ≤ 128 then
              0 else
              (if a ≤ 132 then (if a ≤ 130 then 0 else (if a ≤ 131 then 564 else 0)) else 0)) else
            (if a ≤ 143 then
              (if a ≤ 139 then (if a ≤ 137 then (if a ≤ 136 then 0 else 1582) else (if a ≤ 138 then 0 else 1559)) else (if a ≤ 141 then (if a ≤ 140 then 0 else 1243) else 0)) else
              0)) else
          (if a ≤ 165 then
            (if a ≤ 158 then
              (if a ≤ 154 then (if a ≤ 152 then (if a ≤ 151 then 1435 else 0) else (if a ≤ 153 then 49 else 0)) else 0) else
              0) else
            0)) else
        (if a ≤ 210 then
          (if a ≤ 195 then
            (if a ≤ 188 then
              0 else
              (if a ≤ 192 then (if a ≤ 190 then (if a ≤ 189 then 882 else 0) else (if a ≤ 191 then 873 else 0)) else (if a ≤ 194 then (if a ≤ 193 then 864 else 761) else 0))) else
            (if a ≤ 203 then
              (if a ≤ 199 then (if a ≤ 197 then (if a ≤ 196 then 0 else 847) else (if a ≤ 198 then 0 else 838)) else (if a ≤ 201 then (if a ≤ 200 then 592 else 0) else (if a ≤ 202 then 731 else 0))) else
              (if a ≤ 207 then (if a ≤ 205 then 0 else (if a ≤ 206 then 717 else 0)) else 0))) else
          (if a ≤ 225 then
            (if a ≤ 218 then
              (if a ≤ 214 then (if a ≤ 212 then (if a ≤ 211 then 790 else 523) else 0) else (if a ≤ 216 then 0 else (if a ≤ 217 then 769 else 0))) else
              (if a ≤ 222 then 0 else (if a ≤ 224 then (if a ≤ 223 then 748 else 0) else 0))) else
            (if a ≤ 233 then
              (if a ≤ 229 then (if a ≤ 227 then (if a ≤ 226 then 0 else 735) else (if a ≤ 228 then 0 else 728)) else (if a ≤ 231 then (if a ≤ 230 then 0 else 257) else (if a ≤ 232 then 0 else 716))) else
              (if a ≤ 237 then (if a ≤ 235 then 0 else (if a ≤ 236 then 0 else 704)) else (if a ≤ 239 then (if a ≤ 238 then 0 else 698) else 0))))))) else
    (if a ≤ 360 then
      (if a ≤ 300 then
        (if a ≤ 270 then
          (if a ≤ 255 then
            (if a ≤ 248 then
              (if a ≤ 244 then (if a ≤ 242 then (if a ≤ 241 then 692 else 0) else (if a ≤ 243 then 686 else 0)) else 0) else
              (if a ≤ 252 then (if a ≤ 250 then (if a ≤ 249 then 670 else 0) else (if a ≤ 251 then 665 else 0)) else (if a ≤ 254 then (if a ≤ 253 then 659 else 0) else 0))) else
            (if a ≤ 263 then
              (if a ≤ 259 then (if a ≤ 257 then (if a ≤ 256 then 0 else 649) else 0) else (if a ≤ 261 then (if a ≤ 260 then 0 else 639) else (if a ≤ 262 then 0 else 634))) else
              (if a ≤ 267 then (if a ≤ 265 then 0 else (if a ≤ 266 then 0 else 625)) else (if a ≤ 269 then (if a ≤ 268 then 0 else 620) else 0)))) else
          (if a ≤ 285 then
            (if a ≤ 278 then
              (if a ≤ 274 then (if a ≤ 272 then (if a ≤ 271 then 616 else 0) else 0) else (if a ≤ 276 then 0 else (if a ≤ 277 then 602 else 0))) else
              (if a ≤ 282 then (if a ≤ 280 then (if a ≤ 279 then 598 else 0) else (if a ≤ 281 then 594 else 0)) else (if a ≤ 284 then (if a ≤ 283 then 589 else 437) else 0))) else
            (if a ≤ 293 then
              (if a ≤ 289 then (if a ≤ 287 then (if a ≤ 286 then 810 else 0) else (if a ≤ 288 then 0 else 39)) else (if a ≤ 291 then (if a ≤ 290 then 575 else 475) else (if a ≤ 292 then 0 else 569))) else
              (if a ≤ 297 then (if a ≤ 295 then (if a ≤ 294 then 0 else 565) else (if a ≤ 296 then 564 else 0)) else 0)))) else
        (if a ≤ 330 then
          (if a ≤ 315 then
            (if a ≤ 308 then
              (if a ≤ 304 then (if a ≤ 302 then 0 else (if a ≤ 303 then 456 else 0)) else (if a ≤ 306 then (if a ≤ 305 then 547 else 0) else (if a ≤ 307 then 543 else 0))) else
              (if a ≤ 312 then (if a ≤ 310 then (if a ≤ 309 then 447 else 0) else (if a ≤ 311 then 536 else 0)) else (if a ≤ 314 then (if a ≤ 313 then 533 else 1593) else 768))) else
            (if a ≤ 323 then
              (if a ≤ 319 then (if a ≤ 317 then (if a ≤ 316 then 1583 else 1578) else (if a ≤ 318 then 1309 else 76)) else (if a ≤ 321 then (if a ≤ 320 then 0 else 779) else (if a ≤ 322 then 1553 else 1548))) else
              (if a ≤ 327 then (if a ≤ 325 then (if a ≤ 324 then 772 else 0) else (if a ≤ 326 then 1534 else 765)) else (if a ≤ 329 then (if a ≤ 328 then 1525 else 1326) else 0)))) else
          (if a ≤ 345 then
            (if a ≤ 338 then
              (if a ≤ 334 then (if a ≤ 332 then (if a ≤ 331 then 1511 else 1507) else (if a ≤ 333 then 1502 else 1498)) else (if a ≤ 336 then (if a ≤ 335 then 1493 else 745) else (if a ≤ 337 then 1484 else 0))) else
              (if a ≤ 342 then (if a ≤ 340 then (if a ≤ 339 then 738 else 0) else (if a ≤ 341 then 1467 else 0)) else (if a ≤ 344 then (if a ≤ 343 then 1045 else 1454) else 0))) else
            (if a ≤ 353 then
              (if a ≤ 349 then (if a ≤ 347 then (if a ≤ 346 then 1446 else 1441) else (if a ≤ 348 then 719 else 1433)) else (if a ≤ 351 then (if a ≤ 350 then 0 else 713) else (if a ≤ 352 then 1421 else 1417))) else
              (if a ≤ 357 then (if a ≤ 355 then (if a ≤ 354 then 0 else 1102) else (if a ≤ 356 then 1405 else 0)) else (if a ≤ 359 then (if a ≤ 358 then 1397 else 1393) else 0)))))) else
      (if a ≤ 420 then
        (if a ≤ 390 then
          (if a ≤ 375 then
            (if a ≤ 368 then
              (if a ≤ 364 then (if a ≤ 362 then (if a ≤ 361 then 0 else 1382) else (if a ≤ 363 then 689 else 1076)) else (if a ≤ 366 then (if a ≤ 365 then 1370 else 2102) else (if a ≤ 367 then 1363 else 1359))) else
              (if a ≤ 372 then (if a ≤ 370 then 0 else (if a ≤ 371 then 1348 else 0)) else (if a ≤ 374 then (if a ≤ 373 then 1341 else 1337) else 0))) else
            (if a ≤ 383 then
              (if a ≤ 379 then (if a ≤ 377 then (if a ≤ 376 then 1330 else 1327) else (if a ≤ 378 then 0 else 1320)) else (if a ≤ 381 then (if a ≤ 380 then 0 else 1238) else (if a ≤ 382 then 1309 else 1306))) else
              (if a ≤ 387 then (if a ≤ 385 then (if a ≤ 384 then 1404 else 0) else (if a ≤ 386 then 1296 else 0)) else (if a ≤ 389 then (if a ≤ 388 then 1289 else 1286) else 1476)))) else
          (if a ≤ 405 then
            (if a ≤ 398 then
              (if a ≤ 394 then (if a ≤ 392 then (if a ≤ 391 then 1279 else 0) else (if a ≤ 393 then 0 else 1270)) else (if a ≤ 396 then (if a ≤ 395 then 1266 else 0) else (if a ≤ 397 then 1260 else 1257))) else
              (if a ≤ 402 then (if a ≤ 400 then 0 else (if a ≤ 401 then 1247 else 0)) else (if a ≤ 404 then (if a ≤ 403 then 0 else 1238) else 1482))) else
            (if a ≤ 413 then
              (if a ≤ 409 then (if a ≤ 407 then (if a ≤ 406 then 596 else 0) else (if a ≤ 408 then 736 else 1223)) else (if a ≤ 411 then (if a ≤ 410 then 1220 else 609) else (if a ≤ 412 then 1214 else 1211))) else
              (if a ≤ 417 then (if a ≤ 415 then (if a ≤ 414 then 0 else 1205) else 0) else (if a ≤ 419 then (if a ≤ 418 then 627 else 1194) else 0))))) else
        (if a ≤ 450 then
          (if a ≤ 435 then
            (if a ≤ 428 then
              (if a ≤ 424 then (if a ≤ 422 then (if a ≤ 421 then 1188 else 1185) else (if a ≤ 423 then 0 else 1180)) else (if a ≤ 426 then (if a ≤ 425 then 1177 else 1806) else (if a ≤ 427 then 1171 else 1169))) else
              (if a ≤ 432 then (if a ≤ 430 then (if a ≤ 429 then 1626 else 1163) else (if a ≤ 431 then 1161 else 695)) else (if a ≤ 434 then (if a ≤ 433 then 1155 else 0) else 2069))) else
            (if a ≤ 443 then
              (if a ≤ 439 then (if a ≤ 437 then (if a ≤ 436 then 1147 else 1145) else (if a ≤ 438 then 0 else 1139)) else (if a ≤ 441 then (if a ≤ 440 then 1137 else 1134) else (if a ≤ 442 then 0 else 1129))) else
              (if a ≤ 447 then (if a ≤ 445 then (if a ≤ 444 then 2476 else 1124) else (if a ≤ 446 then 1122 else 2014)) else (if a ≤ 449 then (if a ≤ 448 then 1117 else 1114) else 0)))) else
          (if a ≤ 465 then
            (if a ≤ 458 then
              (if a ≤ 454 then (if a ≤ 452 then (if a ≤ 451 then 1109 else 1107) else (if a ≤ 453 then 552 else 1102)) else (if a ≤ 456 then 0 else (if a ≤ 457 then 1095 else 1092))) else
              (if a ≤ 462 then (if a ≤ 460 then (if a ≤ 459 then 0 else 1087) else (if a ≤ 461 then 1085 else 1075)) else (if a ≤ 464 then (if a ≤ 463 then 1080 else 1078) else 1869))) else
            (if a ≤ 473 then
              (if a ≤ 469 then (if a ≤ 467 then (if a ≤ 466 then 1073 else 1071) else (if a ≤ 468 then 0 else 1067)) else (if a ≤ 471 then (if a ≤ 470 then 1064 else 2124) else (if a ≤ 472 then 2119 else 2115))) else
              (if a ≤ 477 then (if a ≤ 475 then (if a ≤ 474 then 2110 else 2106) else (if a ≤ 476 then 2101 else 2097)) else (if a ≤ 479 then (if a ≤ 478 then 2093 else 2088) else 2084)))))))) else
  (if a ≤ 720 then
    (if a ≤ 600 then
      (if a ≤ 540 then
        (if a ≤ 510 then
          (if a ≤ 495 then
            (if a ≤ 488 then
              (if a ≤ 484 then (if a ≤ 482 then (if a ≤ 481 then 2080 else 2075) else (if a ≤ 483 then 2071 else 2067)) else (if a ≤ 486 then (if a ≤ 485 then 2062 else 2058) else (if a ≤ 487 then 2054 else 2050))) else
              (if a ≤ 492 then (if a ≤ 490 then (if a ≤ 489 then 2045 else 2098) else (if a ≤ 491 then 2037 else 2033)) else (if a ≤ 494 then (if a ≤ 493 then 2029 else 2051) else 2021))) else
            (if a ≤ 503 then
              (if a ≤ 499 then (if a ≤ 497 then (if a ≤ 496 then 2017 else 2013) else (if a ≤ 498 then 2009 else 2005)) else (if a ≤ 501 then (if a ≤ 500 then 2000 else 1997) else (if a ≤ 502 then 1993 else 1989))) else
              (if a ≤ 507 then (if a ≤ 505 then (if a ≤ 504 then 1985 else 1981) else (if a ≤ 506 then 1977 else 1973)) else (if a ≤ 509 then (if a ≤ 508 then 1969 else 1965) else 1961)))) else
          (if a ≤ 525 then
            (if a ≤ 518 then
              (if a ≤ 514 then (if a ≤ 512 then (if a ≤ 511 then 1957 else 1954) else (if a ≤ 513 then 1950 else 1946)) else (if a ≤ 516 then (if a ≤ 515 then 1942 else 1938) else (if a ≤ 517 then 1935 else 2575))) else
              (if a ≤ 522 then (if a ≤ 520 then (if a ≤ 519 then 1927 else 1924) else (if a ≤ 521 then 1920 else 1916)) else (if a ≤ 524 then (if a ≤ 523 then 1913 else 1909) else 1905))) else
            (if a ≤ 533 then
              (if a ≤ 529 then (if a ≤ 527 then (if a ≤ 526 then 1902 else 1898) else (if a ≤ 528 then 1894 else 1891)) else (if a ≤ 531 then (if a ≤ 530 then 2061 else 1884) else (if a ≤ 532 then 1880 else 1877))) else
              (if a ≤ 537 then (if a ≤ 535 then (if a ≤ 534 then 1873 else 1870) else (if a ≤ 536 then 1866 else 1863)) else (if a ≤ 539 then (if a ≤ 538 then 1859 else 1856) else 2470))))) else
        (if a ≤ 570 then
          (if a ≤ 555 then
            (if a ≤ 548 then
              (if a ≤ 544 then (if a ≤ 542 then (if a ≤ 541 then 1849 else 1846) else (if a ≤ 543 then 1842 else 1839)) else (if a ≤ 546 then (if a ≤ 545 then 1835 else 1832) else (if a ≤ 547 then 1829 else 1825))) else
              (if a ≤ 552 then (if a ≤ 550 then (if a ≤ 549 then 1822 else 1819) else (if a ≤ 551 then 1815 else 1812)) else (if a ≤ 554 then (if a ≤ 553 then 1809 else 1806) else 1802))) else
            (if a ≤ 563 then
              (if a ≤ 559 then (if a ≤ 557 then (if a ≤ 556 then 1799 else 1796) else (if a ≤ 558 then 1793 else 1789)) else (if a ≤ 561 then (if a ≤ 560 then 1786 else 1783) else (if a ≤ 562 then 1780 else 1777))) else
              (if a ≤ 567 then (if a ≤ 565 then (if a ≤ 564 then 1774 else 1770) else (if a ≤ 566 then 1767 else 1764)) else (if a ≤ 569 then (if a ≤ 568 then 1761 else 1758) else 2412)))) else
          (if a ≤ 585 then
            (if a ≤ 578 then
              (if a ≤ 574 then (if a ≤ 572 then (if a ≤ 571 then 1752 else 1749) else (if a ≤ 573 then 1746 else 2323)) else (if a ≤ 576 then (if a ≤ 575 then 1740 else 1852) else (if a ≤ 577 then 1734 else 1731))) else
              (if a ≤ 582 then (if a ≤ 580 then (if a ≤ 579 then 1728 else 1725) else (if a ≤ 581 then 1722 else 1817)) else (if a ≤ 584 then (if a ≤ 583 then 1716 else 1713) else 1730))) else
            (if a ≤ 593 then
              (if a ≤ 589 then (if a ≤ 587 then (if a ≤ 586 then 1707 else 1704) else (if a ≤ 588 then 2552 else 1698)) else (if a ≤ 591 then (if a ≤ 590 then 1695 else 1693) else (if a ≤ 592 then 1690 else 1687))) else
              (if a ≤ 597 then (if a ≤ 595 then (if a ≤ 594 then 2526 else 2030) else (if a ≤ 596 then 1678 else 1676)) else (if a ≤ 599 then (if a ≤ 598 then 2230 else 1670) else 1909)))))) else
      (if a ≤ 660 then
        (if a ≤ 630 then
          (if a ≤ 615 then
            (if a ≤ 608 then
              (if a ≤ 604 then (if a ≤ 602 then (if a ≤ 601 then 1664 else 2215) else (if a ≤ 603 then 1659 else 1656)) else (if a ≤ 606 then (if a ≤ 605 then 1653 else 1745) else (if a ≤ 607 then 1648 else 1645))) else
              (if a ≤ 612 then (if a ≤ 610 then (if a ≤ 609 then 2464 else 1640) else (if a ≤ 611 then 1637 else 2329)) else (if a ≤ 614 then (if a ≤ 613 then 1632 else 1629) else 2440))) else
            (if a ≤ 623 then
              (if a ≤ 619 then (if a ≤ 617 then (if a ≤ 616 then 2157 else 1621) else (if a ≤ 618 then 1711 else 1616)) else (if a ≤ 621 then (if a ≤ 620 then 2218 else 1611) else (if a ≤ 622 then 1608 else 1606))) else
              (if a ≤ 627 then (if a ≤ 625 then (if a ≤ 624 then 2351 else 1600) else (if a ≤ 626 then 1598 else 2393)) else (if a ≤ 629 then (if a ≤ 628 then 1593 else 1590) else 2408)))) else
          (if a ≤ 645 then
            (if a ≤ 638 then
              (if a ≤ 634 then (if a ≤ 632 then (if a ≤ 631 then 1585 else 1583) else (if a ≤ 633 then 1580 else 1578)) else (if a ≤ 636 then (if a ≤ 635 then 1575 else 1836) else (if a ≤ 637 then 1570 else 3060))) else
              (if a ≤ 642 then (if a ≤ 640 then (if a ≤ 639 then 1565 else 3125) else (if a ≤ 641 then 1561 else 2337)) else (if a ≤ 644 then (if a ≤ 643 then 1556 else 1553) else 2326))) else
            (if a ≤ 653 then
              (if a ≤ 649 then (if a ≤ 647 then (if a ≤ 646 then 1548 else 1546) else (if a ≤ 648 then 2315 else 1541)) else (if a ≤ 651 then (if a ≤ 650 then 3077 else 1537) else (if a ≤ 652 then 1534 else 1532))) else
              (if a ≤ 657 then (if a ≤ 655 then (if a ≤ 654 then 2294 else 1527) else (if a ≤ 656 then 1525 else 1523)) else (if a ≤ 659 then (if a ≤ 658 then 1714 else 1518) else 3031))))) else
        (if a ≤ 690 then
          (if a ≤ 675 then
            (if a ≤ 668 then
              (if a ≤ 664 then (if a ≤ 662 then (if a ≤ 661 then 1513 else 1511) else (if a ≤ 663 then 2263 else 1507)) else (if a ≤ 666 then (if a ≤ 665 then 1989 else 1502) else (if a ≤ 667 then 1500 else 1498))) else
              (if a ≤ 672 then (if a ≤ 670 then (if a ≤ 669 then 1495 else 1493) else (if a ≤ 671 then 1491 else 2233)) else (if a ≤ 674 then (if a ≤ 673 then 1486 else 1484) else 2223))) else
            (if a ≤ 683 then
              (if a ≤ 679 then (if a ≤ 677 then (if a ≤ 676 then 2959 else 1478) else (if a ≤ 678 then 2213 else 1473)) else (if a ≤ 681 then (if a ≤ 680 then 2942 else 1469) else (if a ≤ 682 then 1467 else 1465))) else
              (if a ≤ 687 then (if a ≤ 685 then (if a ≤ 684 then 2924 else 1460) else (if a ≤ 686 then 1871 else 1456)) else (if a ≤ 689 then (if a ≤ 688 then 1454 else 1452) else 3541)))) else
          (if a ≤ 705 then
            (if a ≤ 698 then
              (if a ≤ 694 then (if a ≤ 692 then (if a ≤ 691 then 1448 else 1446) else (if a ≤ 693 then 1908 else 1441)) else (if a ≤ 696 then (if a ≤ 695 then 1439 else 2156) else (if a ≤ 697 then 1435 else 1433))) else
              (if a ≤ 702 then (if a ≤ 700 then (if a ≤ 699 then 1431 else 2858) else (if a ≤ 701 then 1427 else 2137)) else (if a ≤ 704 then (if a ≤ 703 then 1423 else 1421) else 2128))) else
            (if a ≤ 713 then
              (if a ≤ 709 then (if a ≤ 707 then (if a ≤ 706 then 1417 else 1415) else (if a ≤ 708 then 2825 else 1411)) else (if a ≤ 711 then (if a ≤ 710 then 1716 else 1407) else (if a ≤ 712 then 1405 else 1403))) else
              (if a ≤ 717 then (if a ≤ 715 then (if a ≤ 714 then 2802 else 1645) else (if a ≤ 716 then 1397 else 1395)) else (if a ≤ 719 then (if a ≤ 718 then 1393 else 1391) else 2778))))))) else
    (if a ≤ 840 then
      (if a ≤ 780 then
        (if a ≤ 750 then
          (if a ≤ 735 then
            (if a ≤ 728 then
              (if a ≤ 724 then (if a ≤ 722 then (if a ≤ 721 then 1387 else 2771) else (if a ≤ 723 then 1384 else 1382)) else (if a ≤ 726 then (if a ≤ 725 then 1380 else 2067) else (if a ≤ 727 then 1376 else 1672))) else
              (if a ≤ 732 then (if a ≤ 730 then (if a ≤ 729 then 1372 else 1370) else (if a ≤ 731 then 1368 else 2050)) else (if a ≤ 734 then (if a ≤ 733 then 1365 else 1363) else 1985))) else
            (if a ≤ 743 then
              (if a ≤ 739 then (if a ≤ 737 then (if a ≤ 736 then 1359 else 1357) else (if a ≤ 738 then 4135 else 1354)) else (if a ≤ 741 then (if a ≤ 740 then 2703 else 1999) else (if a ≤ 742 then 1348 else 1346))) else
              (if a ≤ 747 then (if a ≤ 745 then (if a ≤ 744 then 2689 else 1343) else (if a ≤ 746 then 1341 else 1339)) else (if a ≤ 749 then (if a ≤ 748 then 1337 else 1336) else 3258)))) else
          (if a ≤ 765 then
            (if a ≤ 758 then
              (if a ≤ 754 then (if a ≤ 752 then (if a ≤ 751 then 1332 else 1330) else (if a ≤ 753 then 1329 else 1327)) else (if a ≤ 756 then (if a ≤ 755 then 1325 else 2646) else (if a ≤ 757 then 1322 else 1320))) else
              (if a ≤ 762 then (if a ≤ 760 then (if a ≤ 759 then 1318 else 2852) else (if a ≤ 761 then 1315 else 1969)) else (if a ≤ 764 then (if a ≤ 763 then 1311 else 1309) else 1961))) else
            (if a ≤ 773 then
              (if a ≤ 769 then (if a ≤ 767 then (if a ≤ 766 then 1306 else 1304) else (if a ≤ 768 then 1954 else 1301)) else (if a ≤ 771 then (if a ≤ 770 then 2856 else 1298) else (if a ≤ 772 then 1296 else 1294))) else
              (if a ≤ 777 then (if a ≤ 775 then (if a ≤ 774 then 3943 else 1291) else (if a ≤ 776 then 1289 else 1288)) else (if a ≤ 779 then (if a ≤ 778 then 1286 else 1284) else 1924))))) else
        (if a ≤ 810 then
          (if a ≤ 795 then
            (if a ≤ 788 then
              (if a ≤ 784 then (if a ≤ 782 then (if a ≤ 781 then 1281 else 1279) else (if a ≤ 783 then 1278 else 2552)) else (if a ≤ 786 then (if a ≤ 785 then 1274 else 2545) else (if a ≤ 787 then 1271 else 1270))) else
              (if a ≤ 792 then (if a ≤ 790 then (if a ≤ 789 then 1268 else 1266) else (if a ≤ 791 then 1265 else 2526)) else (if a ≤ 794 then (if a ≤ 793 then 1262 else 1260) else 1714))) else
            (if a ≤ 803 then
              (if a ≤ 799 then (if a ≤ 797 then (if a ≤ 796 then 1257 else 1255) else (if a ≤ 798 then 2507 else 1252)) else (if a ≤ 801 then (if a ≤ 800 then 2500 else 1249) else (if a ≤ 802 then 1247 else 1246))) else
              (if a ≤ 807 then (if a ≤ 805 then (if a ≤ 804 then 3780 else 1243) else (if a ≤ 806 then 2482 else 1240)) else (if a ≤ 809 then (if a ≤ 808 then 1238 else 1237) else 1235)))) else
          (if a ≤ 825 then
            (if a ≤ 818 then
              (if a ≤ 814 then (if a ≤ 812 then (if a ≤ 811 then 1234 else 1868) else (if a ≤ 813 then 1231 else 2458)) else (if a ≤ 816 then (if a ≤ 815 then 1227 else 1839) else (if a ≤ 817 then 1224 else 1223))) else
              (if a ≤ 822 then (if a ≤ 820 then (if a ≤ 819 then 1832 else 1220) else (if a ≤ 821 then 1219 else 1825)) else (if a ≤ 824 then (if a ≤ 823 then 1216 else 1214) else 1819))) else
            (if a ≤ 833 then
              (if a ≤ 829 then (if a ≤ 827 then (if a ≤ 826 then 1211 else 1210) else (if a ≤ 828 then 3221 else 1207)) else (if a ≤ 831 then (if a ≤ 830 then 1205 else 1204) else (if a ≤ 832 then 2458 else 1472))) else
              (if a ≤ 837 then (if a ≤ 835 then (if a ≤ 834 then 2399 else 1198) else (if a ≤ 836 then 1767 else 1195)) else (if a ≤ 839 then (if a ≤ 838 then 1194 else 1192) else 2500)))))) else
      (if a ≤ 900 then
        (if a ≤ 870 then
          (if a ≤ 855 then
            (if a ≤ 848 then
              (if a ≤ 844 then (if a ≤ 842 then (if a ≤ 841 then 1190 else 1188) else (if a ≤ 843 then 1187 else 1185)) else (if a ≤ 846 then (if a ≤ 845 then 1184 else 2365) else (if a ≤ 847 then 1791 else 1180))) else
              (if a ≤ 852 then (if a ≤ 850 then (if a ≤ 849 then 1178 else 1177) else (if a ≤ 851 then 1176 else 1325)) else (if a ≤ 854 then (if a ≤ 853 then 1173 else 1171) else 1170))) else
            (if a ≤ 863 then
              (if a ≤ 859 then (if a ≤ 857 then (if a ≤ 856 then 1169 else 1167) else (if a ≤ 858 then 1166 else 1165)) else (if a ≤ 861 then (if a ≤ 860 then 1163 else 1162) else (if a ≤ 862 then 1161 else 1159))) else
              (if a ≤ 867 then (if a ≤ 865 then (if a ≤ 864 then 1621 else 1157) else (if a ≤ 866 then 1155 else 1692)) else (if a ≤ 869 then (if a ≤ 868 then 2305 else 1151) else 1150)))) else
          (if a ≤ 885 then
            (if a ≤ 878 then
              (if a ≤ 874 then (if a ≤ 872 then (if a ≤ 871 then 1149 else 1147) else (if a ≤ 873 then 1146 else 1145)) else (if a ≤ 876 then (if a ≤ 875 then 1143 else 4523) else (if a ≤ 877 then 1141 else 1139))) else
              (if a ≤ 882 then (if a ≤ 880 then (if a ≤ 879 then 1138 else 1137) else (if a ≤ 881 then 1136 else 1134)) else (if a ≤ 884 then (if a ≤ 883 then 1133 else 2263) else 1130))) else
            (if a ≤ 893 then
              (if a ≤ 889 then (if a ≤ 887 then (if a ≤ 886 then 1129 else 1128) else (if a ≤ 888 then 1127 else 1125)) else (if a ≤ 891 then (if a ≤ 890 then 1124 else 1123) else (if a ≤ 892 then 1122 else 1120))) else
              (if a ≤ 897 then (if a ≤ 895 then (if a ≤ 894 then 1678 else 1118) else (if a ≤ 896 then 1117 else 1115)) else (if a ≤ 899 then (if a ≤ 898 then 1114 else 1113) else 2223))))) else
        (if a ≤ 930 then
          (if a ≤ 915 then
            (if a ≤ 908 then
              (if a ≤ 904 then (if a ≤ 902 then (if a ≤ 901 then 1110 else 1109) else (if a ≤ 903 then 1108 else 1107)) else (if a ≤ 906 then (if a ≤ 905 then 1105 else 1656) else (if a ≤ 907 then 1103 else 1102))) else
              (if a ≤ 912 then (if a ≤ 910 then (if a ≤ 909 then 1101 else 3009) else (if a ≤ 911 then 1098 else 2193)) else (if a ≤ 914 then (if a ≤ 913 then 1096 else 1095) else 1093))) else
            (if a ≤ 923 then
              (if a ≤ 919 then (if a ≤ 917 then (if a ≤ 916 then 1092 else 1091) else (if a ≤ 918 then 2199 else 1089)) else (if a ≤ 921 then (if a ≤ 920 then 1087 else 1086) else (if a ≤ 922 then 1085 else 1084))) else
              (if a ≤ 927 then (if a ≤ 925 then (if a ≤ 924 then 1091 else 1082) else (if a ≤ 926 then 1080 else 1079)) else (if a ≤ 929 then (if a ≤ 928 then 1078 else 1077) else 1076)))) else
          (if a ≤ 945 then
            (if a ≤ 938 then
              (if a ≤ 934 then (if a ≤ 932 then (if a ≤ 931 then 1145 else 1073) else (if a ≤ 933 then 1072 else 1071)) else (if a ≤ 936 then (if a ≤ 935 then 1070 else 2137) else (if a ≤ 937 then 1068 else 1067))) else
              (if a ≤ 942 then (if a ≤ 940 then (if a ≤ 939 then 1065 else 1064) else (if a ≤ 941 then 1063 else 1062)) else (if a ≤ 944 then (if a ≤ 943 then 1061 else 1060) else 1059))) else
            (if a ≤ 953 then
              (if a ≤ 949 then (if a ≤ 947 then (if a ≤ 946 then 1058 else 1056) else (if a ≤ 948 then 1055 else 1054)) else (if a ≤ 951 then (if a ≤ 950 then 1053 else 1052) else (if a ≤ 952 then 1051 else 1050))) else
              (if a ≤ 957 then (if a ≤ 955 then (if a ≤ 954 then 1049 else 1048) else (if a ≤ 956 then 1047 else 1045)) else (if a ≤ 959 then (if a ≤ 958 then 1044 else 1043) else 1042)))))))))
private theorem cert940 : BlockCertificate 940 960 1000000 weight940 := by decide +kernel
private theorem range940 : CheckedRange 940 960 := checked_range_of_weights weight940 cert940

theorem window_920_960 : CheckedRange 920 960 :=
  (adjacent_ranges range920 range940)

end Erdos542Packing
