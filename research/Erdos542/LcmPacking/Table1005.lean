module
public import Blocks

public section
namespace Erdos542Packing
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def weight1005 (a : ℕ) : ℕ :=
  (if a ≤ 512 then
  (if a ≤ 256 then
    (if a ≤ 128 then
      (if a ≤ 64 then
        0 else
        (if a ≤ 96 then
          (if a ≤ 80 then
            0 else
            (if a ≤ 88 then
              (if a ≤ 84 then (if a ≤ 82 then 0 else (if a ≤ 83 then 1301 else 0)) else 0) else
              0)) else
          (if a ≤ 112 then
            (if a ≤ 104 then
              (if a ≤ 100 then (if a ≤ 98 then (if a ≤ 97 then 761 else 0) else 0) else (if a ≤ 102 then (if a ≤ 101 then 456 else 0) else 0)) else
              0) else
            (if a ≤ 120 then
              0 else
              (if a ≤ 124 then (if a ≤ 122 then 0 else (if a ≤ 123 then 1212 else 0)) else (if a ≤ 126 then 0 else (if a ≤ 127 then 582 else 0))))))) else
      (if a ≤ 192 then
        (if a ≤ 160 then
          (if a ≤ 144 then
            (if a ≤ 136 then
              (if a ≤ 132 then 0 else (if a ≤ 134 then (if a ≤ 133 then 0 else 54) else 0)) else
              0) else
            (if a ≤ 152 then
              0 else
              (if a ≤ 156 then 0 else (if a ≤ 158 then (if a ≤ 157 then 0 else 1366) else (if a ≤ 159 then 1309 else 0))))) else
          0) else
        (if a ≤ 224 then
          (if a ≤ 208 then
            (if a ≤ 200 then
              0 else
              (if a ≤ 204 then (if a ≤ 202 then 0 else (if a ≤ 203 then 0 else 55)) else (if a ≤ 206 then (if a ≤ 205 then 814 else 0) else 0))) else
            (if a ≤ 216 then
              (if a ≤ 212 then (if a ≤ 210 then 0 else (if a ≤ 211 then 790 else 263)) else (if a ≤ 214 then 0 else (if a ≤ 215 then 776 else 0))) else
              (if a ≤ 220 then (if a ≤ 218 then (if a ≤ 217 then 0 else 678) else 0) else (if a ≤ 222 then (if a ≤ 221 then 0 else 1800) else (if a ≤ 223 then 748 else 0))))) else
          (if a ≤ 240 then
            (if a ≤ 232 then
              (if a ≤ 228 then (if a ≤ 226 then (if a ≤ 225 then 0 else 654) else (if a ≤ 227 then 735 else 0)) else (if a ≤ 230 then (if a ≤ 229 then 728 else 0) else 0)) else
              (if a ≤ 236 then (if a ≤ 234 then (if a ≤ 233 then 716 else 0) else (if a ≤ 235 then 186 else 0)) else (if a ≤ 238 then 0 else (if a ≤ 239 then 698 else 0)))) else
            (if a ≤ 248 then
              (if a ≤ 244 then (if a ≤ 242 then (if a ≤ 241 then 692 else 0) else 0) else (if a ≤ 246 then (if a ≤ 245 then 0 else 576) else 0)) else
              (if a ≤ 252 then (if a ≤ 250 then 0 else (if a ≤ 251 then 665 else 0)) else 0)))))) else
    (if a ≤ 384 then
      (if a ≤ 320 then
        (if a ≤ 288 then
          (if a ≤ 272 then
            (if a ≤ 264 then
              (if a ≤ 260 then (if a ≤ 258 then (if a ≤ 257 then 649 else 0) else 0) else (if a ≤ 262 then (if a ≤ 261 then 639 else 564) else (if a ≤ 263 then 634 else 0))) else
              (if a ≤ 268 then (if a ≤ 266 then 0 else (if a ≤ 267 then 625 else 0)) else (if a ≤ 270 then (if a ≤ 269 then 620 else 0) else (if a ≤ 271 then 616 else 0)))) else
            (if a ≤ 280 then
              (if a ≤ 276 then 0 else (if a ≤ 278 then (if a ≤ 277 then 602 else 532) else 0)) else
              (if a ≤ 284 then (if a ≤ 282 then (if a ≤ 281 then 594 else 0) else (if a ≤ 283 then 589 else 0)) else (if a ≤ 286 then (if a ≤ 285 then 462 else 0) else 0)))) else
          (if a ≤ 304 then
            (if a ≤ 296 then
              (if a ≤ 292 then (if a ≤ 290 then 0 else (if a ≤ 291 then 573 else 425)) else (if a ≤ 294 then (if a ≤ 293 then 569 else 567) else (if a ≤ 295 then 0 else 113))) else
              (if a ≤ 300 then (if a ≤ 298 then (if a ≤ 297 then 0 else 560) else 0) else 0)) else
            (if a ≤ 312 then
              (if a ≤ 308 then (if a ≤ 306 then 0 else (if a ≤ 307 then 543 else 0)) else (if a ≤ 310 then 0 else (if a ≤ 311 then 536 else 0))) else
              (if a ≤ 316 then (if a ≤ 314 then (if a ≤ 313 then 533 else 1381) else 0) else (if a ≤ 318 then (if a ≤ 317 then 526 else 0) else (if a ≤ 319 then 0 else 105)))))) else
        (if a ≤ 352 then
          (if a ≤ 336 then
            (if a ≤ 328 then
              (if a ≤ 324 then (if a ≤ 322 then (if a ≤ 321 then 431 else 483) else 0) else (if a ≤ 326 then 0 else (if a ≤ 327 then 423 else 0))) else
              (if a ≤ 332 then (if a ≤ 330 then 0 else (if a ≤ 331 then 504 else 0)) else (if a ≤ 334 then (if a ≤ 333 then 501 else 0) else 0))) else
            (if a ≤ 344 then
              (if a ≤ 340 then (if a ≤ 338 then (if a ≤ 337 then 1484 else 0) else (if a ≤ 339 then 1391 else 0)) else (if a ≤ 342 then (if a ≤ 341 then 1467 else 731) else (if a ≤ 343 then 705 else 1454))) else
              (if a ≤ 348 then (if a ≤ 346 then (if a ≤ 345 then 0 else 1446) else (if a ≤ 347 then 1441 else 719)) else (if a ≤ 350 then (if a ≤ 349 then 1433 else 1429) else (if a ≤ 351 then 0 else 1421))))) else
          (if a ≤ 368 then
            (if a ≤ 360 then
              (if a ≤ 356 then (if a ≤ 354 then (if a ≤ 353 then 1417 else 707) else (if a ≤ 355 then 0 else 1405)) else (if a ≤ 358 then (if a ≤ 357 then 0 else 1397) else (if a ≤ 359 then 1393 else 0))) else
              (if a ≤ 364 then (if a ≤ 362 then (if a ≤ 361 then 1386 else 1382) else (if a ≤ 363 then 0 else 1374)) else (if a ≤ 366 then (if a ≤ 365 then 1072 else 0) else (if a ≤ 367 then 1363 else 1359)))) else
            (if a ≤ 376 then
              (if a ≤ 372 then (if a ≤ 370 then (if a ≤ 369 then 1356 else 0) else (if a ≤ 371 then 1348 else 0)) else (if a ≤ 374 then (if a ≤ 373 then 1341 else 0) else (if a ≤ 375 then 83 else 1330))) else
              (if a ≤ 380 then (if a ≤ 378 then 0 else (if a ≤ 379 then 1320 else 0)) else (if a ≤ 382 then (if a ≤ 381 then 657 else 1309) else (if a ≤ 383 then 1306 else 652))))))) else
      (if a ≤ 448 then
        (if a ≤ 416 then
          (if a ≤ 400 then
            (if a ≤ 392 then
              (if a ≤ 388 then (if a ≤ 386 then (if a ≤ 385 then 0 else 1296) else (if a ≤ 387 then 0 else 1289)) else (if a ≤ 390 then (if a ≤ 389 then 1286 else 696) else 0)) else
              (if a ≤ 396 then (if a ≤ 394 then (if a ≤ 393 then 0 else 1270) else (if a ≤ 395 then 1266 else 632)) else (if a ≤ 398 then (if a ≤ 397 then 1260 else 1257) else 0))) else
            (if a ≤ 408 then
              (if a ≤ 404 then (if a ≤ 402 then (if a ≤ 401 then 1247 else 0) else (if a ≤ 403 then 0 else 1238)) else (if a ≤ 406 then (if a ≤ 405 then 0 else 2053) else (if a ≤ 407 then 1229 else 0))) else
              (if a ≤ 412 then (if a ≤ 410 then (if a ≤ 409 then 1223 else 0) else (if a ≤ 411 then 1148 else 1214)) else (if a ≤ 414 then (if a ≤ 413 then 0 else 607) else 0)))) else
          (if a ≤ 432 then
            (if a ≤ 424 then
              (if a ≤ 420 then (if a ≤ 418 then (if a ≤ 417 then 1131 else 0) else (if a ≤ 419 then 1194 else 0)) else (if a ≤ 422 then (if a ≤ 421 then 1188 else 1185) else (if a ≤ 423 then 592 else 1180))) else
              (if a ≤ 428 then (if a ≤ 426 then (if a ≤ 425 then 1177 else 1370) else (if a ≤ 427 then 566 else 1169)) else (if a ≤ 430 then (if a ≤ 429 then 583 else 1163) else (if a ≤ 431 then 1161 else 0)))) else
            (if a ≤ 440 then
              (if a ≤ 436 then (if a ≤ 434 then (if a ≤ 433 then 1155 else 0) else (if a ≤ 435 then 2008 else 1147)) else (if a ≤ 438 then (if a ≤ 437 then 1145 else 1757) else (if a ≤ 439 then 1139 else 654))) else
              (if a ≤ 444 then (if a ≤ 442 then (if a ≤ 441 then 1134 else 1842) else (if a ≤ 443 then 1129 else 0)) else (if a ≤ 446 then (if a ≤ 445 then 1124 else 1122) else (if a ≤ 447 then 2014 else 0)))))) else
        (if a ≤ 480 then
          (if a ≤ 464 then
            (if a ≤ 456 then
              (if a ≤ 452 then (if a ≤ 450 then (if a ≤ 449 then 1114 else 602) else (if a ≤ 451 then 0 else 1107)) else (if a ≤ 454 then (if a ≤ 453 then 0 else 1102) else (if a ≤ 455 then 1099 else 0))) else
              (if a ≤ 460 then (if a ≤ 458 then (if a ≤ 457 then 1095 else 1092) else (if a ≤ 459 then 1090 else 1087)) else (if a ≤ 462 then (if a ≤ 461 then 1085 else 650) else (if a ≤ 463 then 1080 else 0)))) else
            (if a ≤ 472 then
              (if a ≤ 468 then (if a ≤ 466 then (if a ≤ 465 then 0 else 1073) else (if a ≤ 467 then 1071 else 0)) else (if a ≤ 470 then (if a ≤ 469 then 2305 else 1064) else (if a ≤ 471 then 1062 else 1060))) else
              (if a ≤ 476 then (if a ≤ 474 then (if a ≤ 473 then 1058 else 0) else (if a ≤ 475 then 0 else 1051)) else (if a ≤ 478 then (if a ≤ 477 then 1049 else 1047) else (if a ≤ 479 then 1044 else 0))))) else
          (if a ≤ 496 then
            (if a ≤ 488 then
              (if a ≤ 484 then (if a ≤ 482 then (if a ≤ 481 then 1040 else 1038) else (if a ≤ 483 then 1001 else 1034)) else (if a ≤ 486 then (if a ≤ 485 then 1031 else 1715) else (if a ≤ 487 then 1027 else 1025))) else
              (if a ≤ 492 then (if a ≤ 490 then (if a ≤ 489 then 1841 else 494) else (if a ≤ 491 then 1019 else 610)) else (if a ≤ 494 then (if a ≤ 493 then 1015 else 1013) else (if a ≤ 495 then 0 else 1009)))) else
            (if a ≤ 504 then
              (if a ≤ 500 then (if a ≤ 498 then (if a ≤ 497 then 1007 else 0) else (if a ≤ 499 then 1003 else 1591)) else (if a ≤ 502 then (if a ≤ 501 then 0 else 997) else (if a ≤ 503 then 1989 else 1985))) else
              (if a ≤ 508 then (if a ≤ 506 then (if a ≤ 505 then 1981 else 1977) else (if a ≤ 507 then 1973 else 1969)) else (if a ≤ 510 then (if a ≤ 509 then 1965 else 1961) else (if a ≤ 511 then 1957 else 1954))))))))) else
  (if a ≤ 768 then
    (if a ≤ 640 then
      (if a ≤ 576 then
        (if a ≤ 544 then
          (if a ≤ 528 then
            (if a ≤ 520 then
              (if a ≤ 516 then (if a ≤ 514 then (if a ≤ 513 then 1950 else 1946) else (if a ≤ 515 then 1942 else 1938)) else (if a ≤ 518 then (if a ≤ 517 then 1935 else 1931) else (if a ≤ 519 then 1927 else 1924))) else
              (if a ≤ 524 then (if a ≤ 522 then (if a ≤ 521 then 1920 else 1916) else (if a ≤ 523 then 1913 else 1909)) else (if a ≤ 526 then (if a ≤ 525 then 1905 else 1902) else (if a ≤ 527 then 1898 else 1894)))) else
            (if a ≤ 536 then
              (if a ≤ 532 then (if a ≤ 530 then (if a ≤ 529 then 1891 else 2516) else (if a ≤ 531 then 1884 else 1880)) else (if a ≤ 534 then (if a ≤ 533 then 1877 else 1873) else (if a ≤ 535 then 1870 else 1866))) else
              (if a ≤ 540 then (if a ≤ 538 then (if a ≤ 537 then 1863 else 1859) else (if a ≤ 539 then 1856 else 1852)) else (if a ≤ 542 then (if a ≤ 541 then 1849 else 1846) else (if a ≤ 543 then 1842 else 1839))))) else
          (if a ≤ 560 then
            (if a ≤ 552 then
              (if a ≤ 548 then (if a ≤ 546 then (if a ≤ 545 then 1835 else 1832) else (if a ≤ 547 then 1829 else 1825)) else (if a ≤ 550 then (if a ≤ 549 then 1822 else 1819) else (if a ≤ 551 then 1815 else 1812))) else
              (if a ≤ 556 then (if a ≤ 554 then (if a ≤ 553 then 1809 else 1806) else (if a ≤ 555 then 1802 else 1799)) else (if a ≤ 558 then (if a ≤ 557 then 1796 else 2390) else (if a ≤ 559 then 1789 else 1786)))) else
            (if a ≤ 568 then
              (if a ≤ 564 then (if a ≤ 562 then (if a ≤ 561 then 1783 else 1780) else (if a ≤ 563 then 1777 else 1774)) else (if a ≤ 566 then (if a ≤ 565 then 1770 else 1767) else (if a ≤ 567 then 1764 else 1761))) else
              (if a ≤ 572 then (if a ≤ 570 then (if a ≤ 569 then 1758 else 1755) else (if a ≤ 571 then 1752 else 1749)) else (if a ≤ 574 then (if a ≤ 573 then 1746 else 2323) else (if a ≤ 575 then 1740 else 1737)))))) else
        (if a ≤ 608 then
          (if a ≤ 592 then
            (if a ≤ 584 then
              (if a ≤ 580 then (if a ≤ 578 then (if a ≤ 577 then 1734 else 2307) else (if a ≤ 579 then 1728 else 2361)) else (if a ≤ 582 then (if a ≤ 581 then 1722 else 1719) else (if a ≤ 583 then 1716 else 1713))) else
              (if a ≤ 588 then (if a ≤ 586 then (if a ≤ 585 then 1950 else 1707) else (if a ≤ 587 then 1704 else 1701)) else (if a ≤ 590 then (if a ≤ 589 then 1698 else 1695) else (if a ≤ 591 then 1693 else 1690)))) else
            (if a ≤ 600 then
              (if a ≤ 596 then (if a ≤ 594 then (if a ≤ 593 then 1687 else 1684) else (if a ≤ 595 then 1681 else 1678)) else (if a ≤ 598 then (if a ≤ 597 then 1676 else 2230) else (if a ≤ 599 then 1670 else 1667))) else
              (if a ≤ 604 then (if a ≤ 602 then (if a ≤ 601 then 1664 else 1662) else (if a ≤ 603 then 1659 else 1656)) else (if a ≤ 606 then (if a ≤ 605 then 1861 else 2476) else (if a ≤ 607 then 1648 else 1645))))) else
          (if a ≤ 624 then
            (if a ≤ 616 then
              (if a ≤ 612 then (if a ≤ 610 then (if a ≤ 609 then 1643 else 1640) else (if a ≤ 611 then 1637 else 2397)) else (if a ≤ 614 then (if a ≤ 613 then 1632 else 1629) else (if a ≤ 615 then 1627 else 1624))) else
              (if a ≤ 620 then (if a ≤ 618 then (if a ≤ 617 then 1621 else 2875) else (if a ≤ 619 then 1616 else 2218)) else (if a ≤ 622 then (if a ≤ 621 then 1611 else 1608) else (if a ≤ 623 then 1606 else 2404)))) else
            (if a ≤ 632 then
              (if a ≤ 628 then (if a ≤ 626 then (if a ≤ 625 then 1600 else 1598) else (if a ≤ 627 then 1601 else 1593)) else (if a ≤ 630 then (if a ≤ 629 then 1590 else 2381) else (if a ≤ 631 then 1585 else 1583))) else
              (if a ≤ 636 then (if a ≤ 634 then (if a ≤ 633 then 1580 else 1578) else (if a ≤ 635 then 1575 else 2097)) else (if a ≤ 638 then (if a ≤ 637 then 1570 else 1568) else (if a ≤ 639 then 1565 else 1563))))))) else
      (if a ≤ 704 then
        (if a ≤ 672 then
          (if a ≤ 656 then
            (if a ≤ 648 then
              (if a ≤ 644 then (if a ≤ 642 then (if a ≤ 641 then 1561 else 2337) else (if a ≤ 643 then 1556 else 1553)) else (if a ≤ 646 then (if a ≤ 645 then 1551 else 2002) else (if a ≤ 647 then 1546 else 2200))) else
              (if a ≤ 652 then (if a ≤ 650 then (if a ≤ 649 then 1541 else 2052) else (if a ≤ 651 then 1537 else 1534)) else (if a ≤ 654 then (if a ≤ 653 then 1532 else 1617) else (if a ≤ 655 then 1527 else 1525)))) else
            (if a ≤ 664 then
              (if a ≤ 660 then (if a ≤ 658 then (if a ≤ 657 then 1523 else 3270) else (if a ≤ 659 then 1518 else 2206)) else (if a ≤ 662 then (if a ≤ 661 then 1513 else 1511) else (if a ≤ 663 then 1552 else 1507))) else
              (if a ≤ 668 then (if a ≤ 666 then (if a ≤ 665 then 2172 else 1502) else (if a ≤ 667 then 1500 else 1498)) else (if a ≤ 670 then (if a ≤ 669 then 1495 else 1991) else (if a ≤ 671 then 1491 else 2977))))) else
          (if a ≤ 688 then
            (if a ≤ 680 then
              (if a ≤ 676 then (if a ≤ 674 then (if a ≤ 673 then 1486 else 1484) else (if a ≤ 675 then 2029 else 2959)) else (if a ≤ 678 then (if a ≤ 677 then 1478 else 1560) else (if a ≤ 679 then 1473 else 2942))) else
              (if a ≤ 684 then (if a ≤ 682 then (if a ≤ 681 then 1469 else 1467) else (if a ≤ 683 then 1465 else 2193)) else (if a ≤ 686 then (if a ≤ 685 then 1460 else 2211) else (if a ≤ 687 then 1456 else 1454)))) else
            (if a ≤ 696 then
              (if a ≤ 692 then (if a ≤ 690 then (if a ≤ 689 then 1452 else 2899) else (if a ≤ 691 then 1448 else 1446)) else (if a ≤ 694 then (if a ≤ 693 then 2057 else 1441) else (if a ≤ 695 then 1439 else 2156))) else
              (if a ≤ 700 then (if a ≤ 698 then (if a ≤ 697 then 1435 else 1433) else (if a ≤ 699 then 1431 else 1429)) else (if a ≤ 702 then (if a ≤ 701 then 1427 else 2850) else (if a ≤ 703 then 1423 else 1421)))))) else
        (if a ≤ 736 then
          (if a ≤ 720 then
            (if a ≤ 712 then
              (if a ≤ 708 then (if a ≤ 706 then (if a ≤ 705 then 1942 else 1417) else (if a ≤ 707 then 1415 else 2119)) else (if a ≤ 710 then (if a ≤ 709 then 1411 else 3254) else (if a ≤ 711 then 1407 else 1405))) else
              (if a ≤ 716 then (if a ≤ 714 then (if a ≤ 713 then 1403 else 3023) else (if a ≤ 715 then 2436 else 1397)) else (if a ≤ 718 then (if a ≤ 717 then 1395 else 1393) else (if a ≤ 719 then 1391 else 2778)))) else
            (if a ≤ 728 then
              (if a ≤ 724 then (if a ≤ 722 then (if a ≤ 721 then 1387 else 1386) else (if a ≤ 723 then 1384 else 1382)) else (if a ≤ 726 then (if a ≤ 725 then 1380 else 2755) else (if a ≤ 727 then 1376 else 1374))) else
              (if a ≤ 732 then (if a ≤ 730 then (if a ≤ 729 then 1372 else 1669) else (if a ≤ 731 then 1368 else 2733)) else (if a ≤ 734 then (if a ≤ 733 then 1365 else 1363) else (if a ≤ 735 then 2268 else 1359))))) else
          (if a ≤ 752 then
            (if a ≤ 744 then
              (if a ≤ 740 then (if a ≤ 738 then (if a ≤ 737 then 1357 else 1356) else (if a ≤ 739 then 1354 else 2703)) else (if a ≤ 742 then (if a ≤ 741 then 2025 else 1348) else (if a ≤ 743 then 1346 else 2689))) else
              (if a ≤ 748 then (if a ≤ 746 then (if a ≤ 745 then 1343 else 1341) else (if a ≤ 747 then 1339 else 2674)) else (if a ≤ 750 then (if a ≤ 749 then 1336 else 2584) else (if a ≤ 751 then 1332 else 1330)))) else
            (if a ≤ 760 then
              (if a ≤ 756 then (if a ≤ 754 then (if a ≤ 753 then 1329 else 2653) else (if a ≤ 755 then 1325 else 2646)) else (if a ≤ 758 then (if a ≤ 757 then 1322 else 1320) else (if a ≤ 759 then 1977 else 2742))) else
              (if a ≤ 764 then (if a ≤ 762 then (if a ≤ 761 then 1315 else 1969) else (if a ≤ 763 then 1311 else 1309)) else (if a ≤ 766 then (if a ≤ 765 then 1961 else 1306) else (if a ≤ 767 then 1304 else 1954)))))))) else
    (if a ≤ 896 then
      (if a ≤ 832 then
        (if a ≤ 800 then
          (if a ≤ 784 then
            (if a ≤ 776 then
              (if a ≤ 772 then (if a ≤ 770 then (if a ≤ 769 then 1301 else 2598) else (if a ≤ 771 then 1298 else 1296)) else (if a ≤ 774 then (if a ≤ 773 then 1294 else 2932) else (if a ≤ 775 then 1291 else 1289))) else
              (if a ≤ 780 then (if a ≤ 778 then (if a ≤ 777 then 1931 else 1286) else (if a ≤ 779 then 1284 else 1924)) else (if a ≤ 782 then (if a ≤ 781 then 1281 else 2558) else (if a ≤ 783 then 1278 else 2552)))) else
            (if a ≤ 792 then
              (if a ≤ 788 then (if a ≤ 786 then (if a ≤ 785 then 1274 else 2545) else (if a ≤ 787 then 1271 else 1270)) else (if a ≤ 790 then (if a ≤ 789 then 1268 else 1266) else (if a ≤ 791 then 1265 else 1894))) else
              (if a ≤ 796 then (if a ≤ 794 then (if a ≤ 793 then 1262 else 1260) else (if a ≤ 795 then 1258 else 1257)) else (if a ≤ 798 then (if a ≤ 797 then 1255 else 2507) else (if a ≤ 799 then 1252 else 2500))))) else
          (if a ≤ 816 then
            (if a ≤ 808 then
              (if a ≤ 804 then (if a ≤ 802 then (if a ≤ 801 then 1249 else 1247) else (if a ≤ 803 then 1246 else 2488)) else (if a ≤ 806 then (if a ≤ 805 then 2106 else 2482) else (if a ≤ 807 then 1240 else 1238))) else
              (if a ≤ 812 then (if a ≤ 810 then (if a ≤ 809 then 1237 else 2470) else (if a ≤ 811 then 1234 else 1232)) else (if a ≤ 814 then (if a ≤ 813 then 1231 else 1229) else (if a ≤ 815 then 1227 else 2451)))) else
            (if a ≤ 824 then
              (if a ≤ 820 then (if a ≤ 818 then (if a ≤ 817 then 1224 else 1223) else (if a ≤ 819 then 1832 else 2440)) else (if a ≤ 822 then (if a ≤ 821 then 1219 else 1825) else (if a ≤ 823 then 1216 else 1214))) else
              (if a ≤ 828 then (if a ≤ 826 then (if a ≤ 825 then 1819 else 2422) else (if a ≤ 827 then 1210 else 2614)) else (if a ≤ 830 then (if a ≤ 829 then 1207 else 2410) else (if a ≤ 831 then 1204 else 2404)))))) else
        (if a ≤ 864 then
          (if a ≤ 848 then
            (if a ≤ 840 then
              (if a ≤ 836 then (if a ≤ 834 then (if a ≤ 833 then 1599 else 1268) else (if a ≤ 835 then 1198 else 3185)) else (if a ≤ 838 then (if a ≤ 837 then 1195 else 1194) else (if a ≤ 839 then 1192 else 2381))) else
              (if a ≤ 844 then (if a ≤ 842 then (if a ≤ 841 then 1190 else 1188) else (if a ≤ 843 then 1187 else 1185)) else (if a ≤ 846 then (if a ≤ 845 then 1184 else 1774) else (if a ≤ 847 then 1583 else 1180)))) else
            (if a ≤ 856 then
              (if a ≤ 852 then (if a ≤ 850 then (if a ≤ 849 then 1178 else 1177) else (if a ≤ 851 then 1176 else 1761)) else (if a ≤ 854 then (if a ≤ 853 then 1173 else 1776) else (if a ≤ 855 then 1293 else 1169))) else
              (if a ≤ 860 then (if a ≤ 858 then (if a ≤ 857 then 1167 else 1749) else (if a ≤ 859 then 1165 else 1163)) else (if a ≤ 862 then (if a ≤ 861 then 1162 else 1161) else (if a ≤ 863 then 1159 else 2431))))) else
          (if a ≤ 880 then
            (if a ≤ 872 then
              (if a ≤ 868 then (if a ≤ 866 then (if a ≤ 865 then 1157 else 1155) else (if a ≤ 867 then 1154 else 3073)) else (if a ≤ 870 then (if a ≤ 869 then 1151 else 1150) else (if a ≤ 871 then 1149 else 1147))) else
              (if a ≤ 876 then (if a ≤ 874 then (if a ≤ 873 then 1146 else 1145) else (if a ≤ 875 then 1143 else 1288)) else (if a ≤ 878 then (if a ≤ 877 then 1141 else 1139) else (if a ≤ 879 then 1138 else 1687)))) else
            (if a ≤ 888 then
              (if a ≤ 884 then (if a ≤ 882 then (if a ≤ 881 then 1136 else 1134) else (if a ≤ 883 then 1133 else 1132)) else (if a ≤ 886 then (if a ≤ 885 then 2165 else 1129) else (if a ≤ 887 then 1128 else 2253))) else
              (if a ≤ 892 then (if a ≤ 890 then (if a ≤ 889 then 1125 else 1124) else (if a ≤ 891 then 1799 else 1122)) else (if a ≤ 894 then (if a ≤ 893 then 1120 else 1119) else (if a ≤ 895 then 1118 else 2233))))))) else
      (if a ≤ 960 then
        (if a ≤ 928 then
          (if a ≤ 912 then
            (if a ≤ 904 then
              (if a ≤ 900 then (if a ≤ 898 then (if a ≤ 897 then 1115 else 1114) else (if a ≤ 899 then 1113 else 1815)) else (if a ≤ 902 then (if a ≤ 901 then 1110 else 2218) else (if a ≤ 903 then 1662 else 1107))) else
              (if a ≤ 908 then (if a ≤ 906 then (if a ≤ 905 then 1105 else 3643) else (if a ≤ 907 then 1103 else 1102)) else (if a ≤ 910 then (if a ≤ 909 then 1101 else 1099) else (if a ≤ 911 then 1098 else 2193)))) else
            (if a ≤ 920 then
              (if a ≤ 916 then (if a ≤ 914 then (if a ≤ 913 then 1096 else 1095) else (if a ≤ 915 then 3058 else 1092)) else (if a ≤ 918 then (if a ≤ 917 then 1091 else 1090) else (if a ≤ 919 then 1089 else 1087))) else
              (if a ≤ 924 then (if a ≤ 922 then (if a ≤ 921 then 1086 else 1085) else (if a ≤ 923 then 1084 else 1624)) else (if a ≤ 926 then (if a ≤ 925 then 1082 else 1080) else (if a ≤ 927 then 1079 else 2156))))) else
          (if a ≤ 944 then
            (if a ≤ 936 then
              (if a ≤ 932 then (if a ≤ 930 then (if a ≤ 929 then 1077 else 2945) else (if a ≤ 931 then 1075 else 1073)) else (if a ≤ 934 then (if a ≤ 933 then 1072 else 1071) else (if a ≤ 935 then 1070 else 2137))) else
              (if a ≤ 940 then (if a ≤ 938 then (if a ≤ 937 then 1068 else 1067) else (if a ≤ 939 then 1065 else 1064)) else (if a ≤ 942 then (if a ≤ 941 then 1063 else 1062) else (if a ≤ 943 then 1061 else 1060)))) else
            (if a ≤ 952 then
              (if a ≤ 948 then (if a ≤ 946 then (if a ≤ 945 then 1059 else 1058) else (if a ≤ 947 then 1056 else 2813)) else (if a ≤ 950 then (if a ≤ 949 then 1054 else 2106) else (if a ≤ 951 then 1052 else 1051))) else
              (if a ≤ 956 then (if a ≤ 954 then (if a ≤ 953 then 1050 else 1049) else (if a ≤ 955 then 1048 else 1047)) else (if a ≤ 958 then (if a ≤ 957 then 1568 else 1044) else (if a ≤ 959 then 1043 else 2084)))))) else
        (if a ≤ 992 then
          (if a ≤ 976 then
            (if a ≤ 968 then
              (if a ≤ 964 then (if a ≤ 962 then (if a ≤ 961 then 1041 else 1040) else (if a ≤ 963 then 1039 else 1038)) else (if a ≤ 966 then (if a ≤ 965 then 1037 else 1071) else (if a ≤ 967 then 1035 else 1034))) else
              (if a ≤ 972 then (if a ≤ 970 then (if a ≤ 969 then 1095 else 1031) else (if a ≤ 971 then 1030 else 1029)) else (if a ≤ 974 then (if a ≤ 973 then 1028 else 1027) else (if a ≤ 975 then 1026 else 1025)))) else
            (if a ≤ 984 then
              (if a ≤ 980 then (if a ≤ 978 then (if a ≤ 977 then 1024 else 1534) else (if a ≤ 979 then 1022 else 1548)) else (if a ≤ 982 then (if a ≤ 981 then 1020 else 1019) else (if a ≤ 983 then 1018 else 1525))) else
              (if a ≤ 988 then (if a ≤ 986 then (if a ≤ 985 then 1016 else 1015) else (if a ≤ 987 then 1014 else 1013)) else (if a ≤ 990 then (if a ≤ 989 then 1012 else 2038) else (if a ≤ 991 then 1010 else 1009))))) else
          (if a ≤ 1008 then
            (if a ≤ 1000 then
              (if a ≤ 996 then (if a ≤ 994 then (if a ≤ 993 then 1008 else 1007) else (if a ≤ 995 then 1006 else 2678)) else (if a ≤ 998 then (if a ≤ 997 then 1004 else 1003) else (if a ≤ 999 then 1002 else 1000))) else
              (if a ≤ 1004 then (if a ≤ 1002 then (if a ≤ 1001 then 1000 else 3294) else (if a ≤ 1003 then 998 else 997)) else (if a ≤ 1006 then (if a ≤ 1005 then 996 else 995) else (if a ≤ 1007 then 994 else 993)))) else
            (if a ≤ 1016 then
              (if a ≤ 1012 then (if a ≤ 1010 then (if a ≤ 1009 then 992 else 991) else (if a ≤ 1011 then 990 else 989)) else (if a ≤ 1014 then (if a ≤ 1013 then 988 else 987) else (if a ≤ 1015 then 986 else 985))) else
              (if a ≤ 1020 then (if a ≤ 1018 then (if a ≤ 1017 then 984 else 983) else (if a ≤ 1019 then 982 else 981)) else (if a ≤ 1022 then (if a ≤ 1021 then 980 else 979) else (if a ≤ 1023 then 978 else 977))))))))))
private theorem cert1005 : BlockCertificate 1005 1024 1000000 weight1005 := by decide +kernel
private theorem range1005 : CheckedRange 1005 1024 := checked_range_of_weights weight1005 cert1005

theorem window_1005_1024 : CheckedRange 1005 1024 :=
  range1005

end Erdos542Packing
