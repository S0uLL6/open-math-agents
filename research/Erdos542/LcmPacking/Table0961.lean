module
public import Blocks

public section
namespace Erdos542Packing
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def weight961 (a : ℕ) : ℕ :=
  (if a ≤ 491 then
  (if a ≤ 245 then
    (if a ≤ 122 then
      (if a ≤ 61 then
        0 else
        (if a ≤ 92 then
          (if a ≤ 77 then
            (if a ≤ 69 then
              0 else
              (if a ≤ 73 then (if a ≤ 71 then (if a ≤ 70 then 0 else 437) else 0) else 0)) else
            (if a ≤ 85 then
              0 else
              (if a ≤ 89 then (if a ≤ 87 then 0 else (if a ≤ 88 then 0 else 830)) else 0))) else
          0)) else
      (if a ≤ 184 then
        (if a ≤ 153 then
          (if a ≤ 138 then
            0 else
            (if a ≤ 146 then
              (if a ≤ 142 then (if a ≤ 140 then (if a ≤ 139 then 1559 else 0) else 0) else (if a ≤ 144 then 0 else (if a ≤ 145 then 0 else 425))) else
              (if a ≤ 150 then (if a ≤ 148 then 0 else (if a ≤ 149 then 1455 else 0)) else 0))) else
          (if a ≤ 169 then
            (if a ≤ 161 then
              (if a ≤ 157 then (if a ≤ 155 then 0 else (if a ≤ 156 then 0 else 1381)) else 0) else
              0) else
            0)) else
        (if a ≤ 215 then
          (if a ≤ 200 then
            (if a ≤ 192 then
              0 else
              (if a ≤ 196 then (if a ≤ 194 then (if a ≤ 193 then 864 else 761) else 0) else (if a ≤ 198 then (if a ≤ 197 then 847 else 0) else (if a ≤ 199 then 838 else 0)))) else
            (if a ≤ 208 then
              (if a ≤ 204 then (if a ≤ 202 then (if a ≤ 201 then 0 else 731) else (if a ≤ 203 then 822 else 55)) else (if a ≤ 206 then (if a ≤ 205 then 0 else 717) else 0)) else
              (if a ≤ 212 then (if a ≤ 210 then 0 else (if a ≤ 211 then 790 else 0)) else (if a ≤ 214 then 0 else 776)))) else
          (if a ≤ 230 then
            (if a ≤ 223 then
              (if a ≤ 219 then (if a ≤ 217 then 0 else (if a ≤ 218 then 678 else 762)) else (if a ≤ 221 then 0 else (if a ≤ 222 then 0 else 748))) else
              (if a ≤ 227 then (if a ≤ 225 then 0 else (if a ≤ 226 then 654 else 735)) else (if a ≤ 229 then (if a ≤ 228 then 0 else 728) else 0))) else
            (if a ≤ 238 then
              (if a ≤ 234 then (if a ≤ 232 then 0 else (if a ≤ 233 then 716 else 0)) else (if a ≤ 236 then (if a ≤ 235 then 416 else 1467) else (if a ≤ 237 then 704 else 0))) else
              (if a ≤ 242 then (if a ≤ 240 then (if a ≤ 239 then 698 else 0) else (if a ≤ 241 then 692 else 0)) else 0)))))) else
    (if a ≤ 368 then
      (if a ≤ 307 then
        (if a ≤ 276 then
          (if a ≤ 261 then
            (if a ≤ 253 then
              (if a ≤ 249 then (if a ≤ 247 then 0 else (if a ≤ 248 then 0 else 670)) else (if a ≤ 251 then (if a ≤ 250 then 0 else 665) else (if a ≤ 252 then 0 else 659))) else
              (if a ≤ 257 then (if a ≤ 255 then (if a ≤ 254 then 582 else 0) else (if a ≤ 256 then 0 else 649)) else (if a ≤ 259 then (if a ≤ 258 then 646 else 644) else (if a ≤ 260 then 0 else 639)))) else
            (if a ≤ 269 then
              (if a ≤ 265 then (if a ≤ 263 then (if a ≤ 262 then 564 else 634) else 0) else (if a ≤ 267 then (if a ≤ 266 then 0 else 625) else (if a ≤ 268 then 0 else 620))) else
              (if a ≤ 273 then (if a ≤ 271 then (if a ≤ 270 then 0 else 616) else 0) else (if a ≤ 275 then (if a ≤ 274 then 539 else 0) else 0)))) else
          (if a ≤ 292 then
            (if a ≤ 284 then
              (if a ≤ 280 then (if a ≤ 278 then (if a ≤ 277 then 602 else 0) else 0) else (if a ≤ 282 then (if a ≤ 281 then 594 else 0) else (if a ≤ 283 then 589 else 0))) else
              (if a ≤ 288 then 0 else (if a ≤ 290 then 0 else (if a ≤ 291 then 475 else 0)))) else
            (if a ≤ 300 then
              (if a ≤ 296 then (if a ≤ 294 then (if a ≤ 293 then 569 else 0) else 0) else 0) else
              (if a ≤ 304 then 0 else (if a ≤ 306 then (if a ≤ 305 then 547 else 0) else 543))))) else
        (if a ≤ 338 then
          (if a ≤ 323 then
            (if a ≤ 315 then
              (if a ≤ 311 then (if a ≤ 309 then (if a ≤ 308 then 0 else 447) else (if a ≤ 310 then 0 else 536)) else (if a ≤ 313 then (if a ≤ 312 then 0 else 533) else 0)) else
              (if a ≤ 319 then (if a ≤ 317 then (if a ≤ 316 then 0 else 526) else (if a ≤ 318 then 0 else 523)) else (if a ≤ 321 then 0 else (if a ≤ 322 then 0 else 1548)))) else
            (if a ≤ 331 then
              (if a ≤ 327 then (if a ≤ 325 then (if a ≤ 324 then 0 else 1539) else (if a ≤ 326 then 1534 else 0)) else (if a ≤ 329 then (if a ≤ 328 then 1525 else 1520) else (if a ≤ 330 then 0 else 1511))) else
              (if a ≤ 335 then (if a ≤ 333 then (if a ≤ 332 then 1507 else 0) else (if a ≤ 334 then 1498 else 0)) else (if a ≤ 337 then (if a ≤ 336 then 0 else 1484) else 0)))) else
          (if a ≤ 353 then
            (if a ≤ 346 then
              (if a ≤ 342 then (if a ≤ 340 then (if a ≤ 339 then 0 else 1471) else (if a ≤ 341 then 1467 else 684)) else (if a ≤ 344 then (if a ≤ 343 then 0 else 1454) else (if a ≤ 345 then 1134 else 1446))) else
              (if a ≤ 350 then (if a ≤ 348 then (if a ≤ 347 then 1441 else 0) else (if a ≤ 349 then 1433 else 146)) else (if a ≤ 352 then (if a ≤ 351 then 0 else 1421) else 1417))) else
            (if a ≤ 361 then
              (if a ≤ 357 then (if a ≤ 355 then 0 else (if a ≤ 356 then 1405 else 0)) else (if a ≤ 359 then (if a ≤ 358 then 1397 else 1393) else 0)) else
              (if a ≤ 365 then (if a ≤ 363 then (if a ≤ 362 then 1382 else 0) else (if a ≤ 364 then 1374 else 0)) else (if a ≤ 367 then (if a ≤ 366 then 2102 else 1363) else 1359)))))) else
      (if a ≤ 430 then
        (if a ≤ 399 then
          (if a ≤ 384 then
            (if a ≤ 376 then
              (if a ≤ 372 then (if a ≤ 370 then 0 else (if a ≤ 371 then 1348 else 0)) else (if a ≤ 374 then (if a ≤ 373 then 1341 else 0) else (if a ≤ 375 then 0 else 1330))) else
              (if a ≤ 380 then (if a ≤ 378 then (if a ≤ 377 then 1327 else 0) else (if a ≤ 379 then 1320 else 0)) else (if a ≤ 382 then (if a ≤ 381 then 1238 else 1309) else (if a ≤ 383 then 1306 else 0)))) else
            (if a ≤ 392 then
              (if a ≤ 388 then (if a ≤ 386 then (if a ≤ 385 then 413 else 1296) else (if a ≤ 387 then 1292 else 1289)) else (if a ≤ 390 then (if a ≤ 389 then 1286 else 0) else 0)) else
              (if a ≤ 396 then (if a ≤ 394 then (if a ≤ 393 then 1200 else 1270) else 0) else (if a ≤ 398 then (if a ≤ 397 then 1260 else 1257) else 606)))) else
          (if a ≤ 415 then
            (if a ≤ 407 then
              (if a ≤ 403 then (if a ≤ 401 then (if a ≤ 400 then 0 else 1247) else 0) else (if a ≤ 405 then (if a ≤ 404 then 1238 else 390) else (if a ≤ 406 then 0 else 1229))) else
              (if a ≤ 411 then (if a ≤ 409 then (if a ≤ 408 then 613 else 1223) else (if a ≤ 410 then 1220 else 1148)) else (if a ≤ 413 then (if a ≤ 412 then 1214 else 1211) else (if a ≤ 414 then 1410 else 1205)))) else
            (if a ≤ 423 then
              (if a ≤ 419 then (if a ≤ 417 then (if a ≤ 416 then 0 else 600) else (if a ≤ 418 then 0 else 1194)) else (if a ≤ 421 then (if a ≤ 420 then 0 else 1188) else (if a ≤ 422 then 1185 else 0))) else
              (if a ≤ 427 then (if a ≤ 425 then (if a ≤ 424 then 1180 else 0) else 0) else (if a ≤ 429 then (if a ≤ 428 then 1169 else 0) else 1163))))) else
        (if a ≤ 461 then
          (if a ≤ 446 then
            (if a ≤ 438 then
              (if a ≤ 434 then (if a ≤ 432 then (if a ≤ 431 then 1161 else 0) else (if a ≤ 433 then 1155 else 0)) else (if a ≤ 436 then (if a ≤ 435 then 0 else 1147) else (if a ≤ 437 then 1145 else 571))) else
              (if a ≤ 442 then (if a ≤ 440 then (if a ≤ 439 then 1139 else 1137) else (if a ≤ 441 then 0 else 1132)) else (if a ≤ 444 then (if a ≤ 443 then 1129 else 2476) else (if a ≤ 445 then 1124 else 1122)))) else
            (if a ≤ 454 then
              (if a ≤ 450 then (if a ≤ 448 then (if a ≤ 447 then 560 else 0) else (if a ≤ 449 then 1114 else 798)) else (if a ≤ 452 then (if a ≤ 451 then 1109 else 1107) else (if a ≤ 453 then 0 else 1102))) else
              (if a ≤ 458 then (if a ≤ 456 then (if a ≤ 455 then 0 else 549) else (if a ≤ 457 then 1095 else 1092)) else (if a ≤ 460 then (if a ≤ 459 then 1090 else 0) else 1085)))) else
          (if a ≤ 476 then
            (if a ≤ 469 then
              (if a ≤ 465 then (if a ≤ 463 then (if a ≤ 462 then 558 else 1080) else (if a ≤ 464 then 1078 else 0)) else (if a ≤ 467 then (if a ≤ 466 then 1073 else 1071) else (if a ≤ 468 then 535 else 1529))) else
              (if a ≤ 473 then (if a ≤ 471 then (if a ≤ 470 then 1064 else 531) else (if a ≤ 472 then 1060 else 0)) else 0)) else
            (if a ≤ 484 then
              (if a ≤ 480 then (if a ≤ 478 then (if a ≤ 477 then 0 else 1047) else (if a ≤ 479 then 1044 else 0)) else (if a ≤ 482 then (if a ≤ 481 then 2080 else 2075) else (if a ≤ 483 then 2071 else 2067))) else
              (if a ≤ 488 then (if a ≤ 486 then (if a ≤ 485 then 2062 else 2744) else (if a ≤ 487 then 2054 else 2050)) else (if a ≤ 490 then (if a ≤ 489 then 2045 else 2041) else 2037)))))))) else
  (if a ≤ 737 then
    (if a ≤ 614 then
      (if a ≤ 553 then
        (if a ≤ 522 then
          (if a ≤ 507 then
            (if a ≤ 499 then
              (if a ≤ 495 then (if a ≤ 493 then (if a ≤ 492 then 2033 else 2029) else (if a ≤ 494 then 2025 else 2021)) else (if a ≤ 497 then (if a ≤ 496 then 2017 else 2013) else (if a ≤ 498 then 2009 else 2005))) else
              (if a ≤ 503 then (if a ≤ 501 then (if a ≤ 500 then 2000 else 1997) else (if a ≤ 502 then 1993 else 1989)) else (if a ≤ 505 then (if a ≤ 504 then 1985 else 1981) else (if a ≤ 506 then 1977 else 1973)))) else
            (if a ≤ 515 then
              (if a ≤ 511 then (if a ≤ 509 then (if a ≤ 508 then 1969 else 1965) else (if a ≤ 510 then 1961 else 1957)) else (if a ≤ 513 then (if a ≤ 512 then 1954 else 1950) else (if a ≤ 514 then 1946 else 1942))) else
              (if a ≤ 519 then (if a ≤ 517 then (if a ≤ 516 then 1938 else 1935) else (if a ≤ 518 then 1931 else 1927)) else (if a ≤ 521 then (if a ≤ 520 then 1924 else 1920) else 1916)))) else
          (if a ≤ 538 then
            (if a ≤ 530 then
              (if a ≤ 526 then (if a ≤ 524 then (if a ≤ 523 then 1913 else 1909) else (if a ≤ 525 then 1905 else 1902)) else (if a ≤ 528 then (if a ≤ 527 then 1898 else 1894) else (if a ≤ 529 then 1891 else 2516))) else
              (if a ≤ 534 then (if a ≤ 532 then (if a ≤ 531 then 1884 else 1880) else (if a ≤ 533 then 1877 else 1873)) else (if a ≤ 536 then (if a ≤ 535 then 1870 else 1866) else (if a ≤ 537 then 1863 else 1859)))) else
            (if a ≤ 546 then
              (if a ≤ 542 then (if a ≤ 540 then (if a ≤ 539 then 2143 else 1852) else (if a ≤ 541 then 1849 else 1846)) else (if a ≤ 544 then (if a ≤ 543 then 1842 else 1839) else (if a ≤ 545 then 1835 else 1832))) else
              (if a ≤ 550 then (if a ≤ 548 then (if a ≤ 547 then 1829 else 1825) else (if a ≤ 549 then 1822 else 1819)) else (if a ≤ 552 then (if a ≤ 551 then 1815 else 1812) else 1809))))) else
        (if a ≤ 584 then
          (if a ≤ 569 then
            (if a ≤ 561 then
              (if a ≤ 557 then (if a ≤ 555 then (if a ≤ 554 then 1806 else 1802) else (if a ≤ 556 then 1799 else 1796)) else (if a ≤ 559 then (if a ≤ 558 then 2390 else 1789) else (if a ≤ 560 then 1786 else 1783))) else
              (if a ≤ 565 then (if a ≤ 563 then (if a ≤ 562 then 1780 else 1777) else (if a ≤ 564 then 1774 else 1770)) else (if a ≤ 567 then (if a ≤ 566 then 1767 else 1764) else (if a ≤ 568 then 1761 else 1758)))) else
            (if a ≤ 577 then
              (if a ≤ 573 then (if a ≤ 571 then (if a ≤ 570 then 1755 else 1752) else (if a ≤ 572 then 1749 else 1746)) else (if a ≤ 575 then (if a ≤ 574 then 2323 else 1740) else (if a ≤ 576 then 1789 else 1734))) else
              (if a ≤ 581 then (if a ≤ 579 then (if a ≤ 578 then 1731 else 1728) else (if a ≤ 580 then 1725 else 1722)) else (if a ≤ 583 then (if a ≤ 582 then 1817 else 1716) else 1713)))) else
          (if a ≤ 599 then
            (if a ≤ 592 then
              (if a ≤ 588 then (if a ≤ 586 then (if a ≤ 585 then 1710 else 1707) else (if a ≤ 587 then 1704 else 2552)) else (if a ≤ 590 then (if a ≤ 589 then 1698 else 2260) else (if a ≤ 591 then 1693 else 1690))) else
              (if a ≤ 596 then (if a ≤ 594 then (if a ≤ 593 then 1687 else 2245) else (if a ≤ 595 then 1681 else 1678)) else (if a ≤ 598 then (if a ≤ 597 then 1676 else 2230) else 1670))) else
            (if a ≤ 607 then
              (if a ≤ 603 then (if a ≤ 601 then (if a ≤ 600 then 1909 else 1664) else (if a ≤ 602 then 2215 else 1659)) else (if a ≤ 605 then (if a ≤ 604 then 1656 else 1653) else (if a ≤ 606 then 2201 else 1648))) else
              (if a ≤ 611 then (if a ≤ 609 then (if a ≤ 608 then 1645 else 1643) else (if a ≤ 610 then 1640 else 1637)) else (if a ≤ 613 then (if a ≤ 612 then 2397 else 1632) else 1629)))))) else
      (if a ≤ 676 then
        (if a ≤ 645 then
          (if a ≤ 630 then
            (if a ≤ 622 then
              (if a ≤ 618 then (if a ≤ 616 then (if a ≤ 615 then 2440 else 1624) else (if a ≤ 617 then 1621 else 1711)) else (if a ≤ 620 then (if a ≤ 619 then 1616 else 2986) else (if a ≤ 621 then 1611 else 1608))) else
              (if a ≤ 626 then (if a ≤ 624 then (if a ≤ 623 then 1606 else 1603) else (if a ≤ 625 then 1600 else 1598)) else (if a ≤ 628 then (if a ≤ 627 then 2326 else 1593) else (if a ≤ 629 then 1590 else 2117)))) else
            (if a ≤ 638 then
              (if a ≤ 634 then (if a ≤ 632 then (if a ≤ 631 then 1585 else 1583) else (if a ≤ 633 then 1580 else 1578)) else (if a ≤ 636 then (if a ≤ 635 then 1575 else 3668) else (if a ≤ 637 then 1625 else 1568))) else
              (if a ≤ 642 then (if a ≤ 640 then (if a ≤ 639 then 1565 else 1563) else (if a ≤ 641 then 1561 else 3806)) else (if a ≤ 644 then (if a ≤ 643 then 1556 else 3106) else 1551)))) else
          (if a ≤ 661 then
            (if a ≤ 653 then
              (if a ≤ 649 then (if a ≤ 647 then (if a ≤ 646 then 1548 else 1546) else (if a ≤ 648 then 3087 else 1541)) else (if a ≤ 651 then (if a ≤ 650 then 1539 else 2305) else (if a ≤ 652 then 1534 else 1532))) else
              (if a ≤ 657 then (if a ≤ 655 then (if a ≤ 654 then 3059 else 1527) else (if a ≤ 656 then 1525 else 1523)) else (if a ≤ 659 then (if a ≤ 658 then 1520 else 1518) else (if a ≤ 660 then 3031 else 1513)))) else
            (if a ≤ 669 then
              (if a ≤ 665 then (if a ≤ 663 then (if a ≤ 662 then 1511 else 2263) else (if a ≤ 664 then 1507 else 2059)) else (if a ≤ 667 then (if a ≤ 666 then 3004 else 1500) else (if a ≤ 668 then 1498 else 1495))) else
              (if a ≤ 673 then (if a ≤ 671 then (if a ≤ 670 then 2986 else 1491) else (if a ≤ 672 then 2977 else 1486)) else (if a ≤ 675 then (if a ≤ 674 then 1484 else 2223) else 2959))))) else
        (if a ≤ 707 then
          (if a ≤ 692 then
            (if a ≤ 684 then
              (if a ≤ 680 then (if a ≤ 678 then (if a ≤ 677 then 1478 else 2950) else (if a ≤ 679 then 1473 else 1471)) else (if a ≤ 682 then (if a ≤ 681 then 1469 else 1467) else (if a ≤ 683 then 1465 else 2241))) else
              (if a ≤ 688 then (if a ≤ 686 then (if a ≤ 685 then 1460 else 2916) else (if a ≤ 687 then 1456 else 1454)) else (if a ≤ 690 then (if a ≤ 689 then 1452 else 2215) else (if a ≤ 691 then 1448 else 1446)))) else
            (if a ≤ 700 then
              (if a ≤ 696 then (if a ≤ 694 then (if a ≤ 693 then 2148 else 1441) else (if a ≤ 695 then 1439 else 2874)) else (if a ≤ 698 then (if a ≤ 697 then 1435 else 1433) else (if a ≤ 699 then 1431 else 2712))) else
              (if a ≤ 704 then (if a ≤ 702 then (if a ≤ 701 then 1427 else 2850) else (if a ≤ 703 then 1423 else 1421)) else (if a ≤ 706 then (if a ≤ 705 then 1713 else 1417) else 1415)))) else
          (if a ≤ 722 then
            (if a ≤ 715 then
              (if a ≤ 711 then (if a ≤ 709 then (if a ≤ 708 then 2825 else 1411) else (if a ≤ 710 then 2817 else 1407)) else (if a ≤ 713 then (if a ≤ 712 then 1405 else 1403) else (if a ≤ 714 then 2831 else 1399))) else
              (if a ≤ 719 then (if a ≤ 717 then (if a ≤ 716 then 1397 else 1395) else (if a ≤ 718 then 1393 else 1391)) else (if a ≤ 721 then (if a ≤ 720 then 2841 else 1387) else 2771))) else
            (if a ≤ 730 then
              (if a ≤ 726 then (if a ≤ 724 then (if a ≤ 723 then 1384 else 1382) else (if a ≤ 725 then 1380 else 2755)) else (if a ≤ 728 then (if a ≤ 727 then 1376 else 1374) else (if a ≤ 729 then 1372 else 2740))) else
              (if a ≤ 734 then (if a ≤ 732 then (if a ≤ 731 then 1368 else 2050) else (if a ≤ 733 then 1365 else 1363)) else (if a ≤ 736 then (if a ≤ 735 then 2041 else 1359) else 1357))))))) else
    (if a ≤ 860 then
      (if a ≤ 799 then
        (if a ≤ 768 then
          (if a ≤ 753 then
            (if a ≤ 745 then
              (if a ≤ 741 then (if a ≤ 739 then (if a ≤ 738 then 3075 else 1354) else (if a ≤ 740 then 2703 else 2025)) else (if a ≤ 743 then (if a ≤ 742 then 1348 else 1346) else (if a ≤ 744 then 2689 else 1343))) else
              (if a ≤ 749 then (if a ≤ 747 then (if a ≤ 746 then 1341 else 1339) else (if a ≤ 748 then 2674 else 1336)) else (if a ≤ 751 then (if a ≤ 750 then 3258 else 1332) else (if a ≤ 752 then 1330 else 1329)))) else
            (if a ≤ 761 then
              (if a ≤ 757 then (if a ≤ 755 then (if a ≤ 754 then 1327 else 1325) else (if a ≤ 756 then 2646 else 1322)) else (if a ≤ 759 then (if a ≤ 758 then 1320 else 1318) else (if a ≤ 760 then 2742 else 1315))) else
              (if a ≤ 765 then (if a ≤ 763 then (if a ≤ 762 then 1388 else 1311) else (if a ≤ 764 then 1309 else 1961)) else (if a ≤ 767 then (if a ≤ 766 then 1306 else 1304) else 2605)))) else
          (if a ≤ 784 then
            (if a ≤ 776 then
              (if a ≤ 772 then (if a ≤ 770 then (if a ≤ 769 then 1301 else 2689) else (if a ≤ 771 then 1298 else 1296)) else (if a ≤ 774 then (if a ≤ 773 then 1294 else 1292) else (if a ≤ 775 then 1291 else 1289))) else
              (if a ≤ 780 then (if a ≤ 778 then (if a ≤ 777 then 1288 else 1286) else (if a ≤ 779 then 1284 else 3419)) else (if a ≤ 782 then (if a ≤ 781 then 1281 else 2558) else (if a ≤ 783 then 1278 else 2552)))) else
            (if a ≤ 792 then
              (if a ≤ 788 then (if a ≤ 786 then (if a ≤ 785 then 1274 else 1345) else (if a ≤ 787 then 1271 else 1270)) else (if a ≤ 790 then (if a ≤ 789 then 1268 else 3898) else (if a ≤ 791 then 1265 else 2806))) else
              (if a ≤ 796 then (if a ≤ 794 then (if a ≤ 793 then 1262 else 1260) else (if a ≤ 795 then 1258 else 1257)) else (if a ≤ 798 then (if a ≤ 797 then 1255 else 1901) else 1252))))) else
        (if a ≤ 830 then
          (if a ≤ 815 then
            (if a ≤ 807 then
              (if a ≤ 803 then (if a ≤ 801 then (if a ≤ 800 then 3092 else 1249) else (if a ≤ 802 then 1247 else 1246)) else (if a ≤ 805 then (if a ≤ 804 then 3317 else 1243) else (if a ≤ 806 then 2482 else 1240))) else
              (if a ≤ 811 then (if a ≤ 809 then (if a ≤ 808 then 1238 else 1237) else (if a ≤ 810 then 2080 else 1234)) else (if a ≤ 813 then (if a ≤ 812 then 2464 else 1231) else (if a ≤ 814 then 1229 else 1227)))) else
            (if a ≤ 823 then
              (if a ≤ 819 then (if a ≤ 817 then (if a ≤ 816 then 1839 else 1224) else (if a ≤ 818 then 1223 else 1890)) else (if a ≤ 821 then (if a ≤ 820 then 1220 else 1219) else (if a ≤ 822 then 1287 else 1216))) else
              (if a ≤ 827 then (if a ≤ 825 then (if a ≤ 824 then 1214 else 1819) else (if a ≤ 826 then 1211 else 1210)) else (if a ≤ 829 then (if a ≤ 828 then 1812 else 1207) else 1205)))) else
          (if a ≤ 845 then
            (if a ≤ 838 then
              (if a ≤ 834 then (if a ≤ 832 then (if a ≤ 831 then 1204 else 3206) else (if a ≤ 833 then 1201 else 1799)) else (if a ≤ 836 then (if a ≤ 835 then 1198 else 2459) else (if a ≤ 837 then 1195 else 1194))) else
              (if a ≤ 842 then (if a ≤ 840 then (if a ≤ 839 then 1192 else 2646) else (if a ≤ 841 then 1190 else 1188)) else (if a ≤ 844 then (if a ≤ 843 then 1187 else 1185) else 1184))) else
            (if a ≤ 853 then
              (if a ≤ 849 then (if a ≤ 847 then (if a ≤ 846 then 3607 else 1791) else (if a ≤ 848 then 1180 else 1178)) else (if a ≤ 851 then (if a ≤ 850 then 2353 else 1176) else (if a ≤ 852 then 3130 else 1173))) else
              (if a ≤ 857 then (if a ≤ 855 then (if a ≤ 854 then 2342 else 1867) else (if a ≤ 856 then 1169 else 1167)) else (if a ≤ 859 then (if a ≤ 858 then 3847 else 1165) else 1163)))))) else
      (if a ≤ 922 then
        (if a ≤ 891 then
          (if a ≤ 876 then
            (if a ≤ 868 then
              (if a ≤ 864 then (if a ≤ 862 then (if a ≤ 861 then 1162 else 1161) else (if a ≤ 863 then 1159 else 2315)) else (if a ≤ 866 then (if a ≤ 865 then 1157 else 1155) else (if a ≤ 867 then 1731 else 2305))) else
              (if a ≤ 872 then (if a ≤ 870 then (if a ≤ 869 then 1151 else 3794) else (if a ≤ 871 then 1149 else 1147)) else (if a ≤ 874 then (if a ≤ 873 then 1146 else 1145) else (if a ≤ 875 then 1143 else 1713)))) else
            (if a ≤ 884 then
              (if a ≤ 880 then (if a ≤ 878 then (if a ≤ 877 then 1141 else 1139) else (if a ≤ 879 then 1138 else 1137)) else (if a ≤ 882 then (if a ≤ 881 then 1136 else 2268) else (if a ≤ 883 then 1133 else 1132))) else
              (if a ≤ 888 then (if a ≤ 886 then (if a ≤ 885 then 1130 else 1129) else (if a ≤ 887 then 1128 else 1690)) else (if a ≤ 890 then (if a ≤ 889 then 1125 else 1124) else 1123)))) else
          (if a ≤ 907 then
            (if a ≤ 899 then
              (if a ≤ 895 then (if a ≤ 893 then (if a ≤ 892 then 1122 else 1120) else (if a ≤ 894 then 1678 else 1118)) else (if a ≤ 897 then (if a ≤ 896 then 2233 else 1115) else (if a ≤ 898 then 1114 else 1113))) else
              (if a ≤ 903 then (if a ≤ 901 then (if a ≤ 900 then 1425 else 1110) else (if a ≤ 902 then 1109 else 1108)) else (if a ≤ 905 then (if a ≤ 904 then 1107 else 1105) else (if a ≤ 906 then 3643 else 1103)))) else
            (if a ≤ 915 then
              (if a ≤ 911 then (if a ≤ 909 then (if a ≤ 908 then 1102 else 1101) else (if a ≤ 910 then 2897 else 1098)) else (if a ≤ 913 then (if a ≤ 912 then 1645 else 1096) else (if a ≤ 914 then 1095 else 1093))) else
              (if a ≤ 919 then (if a ≤ 917 then (if a ≤ 916 then 1092 else 1091) else (if a ≤ 918 then 1090 else 1089)) else (if a ≤ 921 then (if a ≤ 920 then 2367 else 1086) else 1085))))) else
        (if a ≤ 953 then
          (if a ≤ 938 then
            (if a ≤ 930 then
              (if a ≤ 926 then (if a ≤ 924 then (if a ≤ 923 then 1084 else 1624) else (if a ≤ 925 then 1082 else 1080)) else (if a ≤ 928 then (if a ≤ 927 then 1079 else 1078) else (if a ≤ 929 then 1077 else 2177))) else
              (if a ≤ 934 then (if a ≤ 932 then (if a ≤ 931 then 1075 else 1073) else (if a ≤ 933 then 1072 else 1071)) else (if a ≤ 936 then (if a ≤ 935 then 1070 else 1603) else (if a ≤ 937 then 1068 else 1067)))) else
            (if a ≤ 946 then
              (if a ≤ 942 then (if a ≤ 940 then (if a ≤ 939 then 1065 else 1064) else (if a ≤ 941 then 1063 else 1593)) else (if a ≤ 944 then (if a ≤ 943 then 1061 else 1060) else (if a ≤ 945 then 1059 else 2827))) else
              (if a ≤ 950 then (if a ≤ 948 then (if a ≤ 947 then 1056 else 2110) else (if a ≤ 949 then 1054 else 2106)) else (if a ≤ 952 then (if a ≤ 951 then 1052 else 2692) else 1050)))) else
          (if a ≤ 968 then
            (if a ≤ 961 then
              (if a ≤ 957 then (if a ≤ 955 then (if a ≤ 954 then 2097 else 1048) else (if a ≤ 956 then 1047 else 1045)) else (if a ≤ 959 then (if a ≤ 958 then 1044 else 1043) else (if a ≤ 960 then 2084 else 1041))) else
              (if a ≤ 965 then (if a ≤ 963 then (if a ≤ 962 then 1040 else 1039) else (if a ≤ 964 then 1038 else 1037)) else (if a ≤ 967 then (if a ≤ 966 then 1036 else 1035) else 1034))) else
            (if a ≤ 976 then
              (if a ≤ 972 then (if a ≤ 970 then (if a ≤ 969 then 1032 else 1031) else (if a ≤ 971 then 1030 else 1029)) else (if a ≤ 974 then (if a ≤ 973 then 1028 else 1027) else (if a ≤ 975 then 1026 else 1025))) else
              (if a ≤ 980 then (if a ≤ 978 then (if a ≤ 977 then 1024 else 1023) else (if a ≤ 979 then 1022 else 1021)) else (if a ≤ 982 then (if a ≤ 981 then 1020 else 1019) else 1018)))))))))
private theorem cert961 : BlockCertificate 961 983 1000000 weight961 := by decide +kernel
private theorem range961 : CheckedRange 961 983 := checked_range_of_weights weight961 cert961

theorem window_961_983 : CheckedRange 961 983 := range961

end Erdos542Packing
