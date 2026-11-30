module
public import Blocks

public section
namespace Erdos542Packing
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def weight984 (a : ℕ) : ℕ :=
  (if a ≤ 502 then
  (if a ≤ 251 then
    (if a ≤ 125 then
      (if a ≤ 62 then
        0 else
        (if a ≤ 94 then
          0 else
          (if a ≤ 110 then
            (if a ≤ 102 then
              (if a ≤ 98 then (if a ≤ 96 then 0 else (if a ≤ 97 then 761 else 0)) else 0) else
              (if a ≤ 106 then 0 else (if a ≤ 108 then 0 else (if a ≤ 109 then 423 else 0)))) else
            (if a ≤ 118 then
              (if a ≤ 114 then (if a ≤ 112 then 0 else (if a ≤ 113 then 654 else 0)) else 0) else
              (if a ≤ 122 then (if a ≤ 120 then (if a ≤ 119 then 222 else 0) else 0) else (if a ≤ 124 then (if a ≤ 123 then 578 else 0) else 0)))))) else
      (if a ≤ 188 then
        (if a ≤ 157 then
          (if a ≤ 141 then
            (if a ≤ 133 then
              (if a ≤ 129 then (if a ≤ 127 then (if a ≤ 126 then 0 else 582) else 0) else 0) else
              (if a ≤ 137 then (if a ≤ 135 then 0 else (if a ≤ 136 then 0 else 539)) else (if a ≤ 139 then (if a ≤ 138 then 0 else 532) else 0))) else
            (if a ≤ 149 then
              (if a ≤ 145 then (if a ≤ 143 then (if a ≤ 142 then 437 else 0) else 0) else (if a ≤ 147 then (if a ≤ 146 then 0 else 539) else 0)) else
              (if a ≤ 153 then 0 else (if a ≤ 155 then (if a ≤ 154 then 0 else 835) else 0)))) else
          0) else
        (if a ≤ 220 then
          (if a ≤ 204 then
            (if a ≤ 196 then
              0 else
              (if a ≤ 200 then (if a ≤ 198 then (if a ≤ 197 then 847 else 523) else (if a ≤ 199 then 838 else 0)) else (if a ≤ 202 then (if a ≤ 201 then 830 else 0) else (if a ≤ 203 then 822 else 0)))) else
            (if a ≤ 212 then
              (if a ≤ 208 then (if a ≤ 206 then 0 else (if a ≤ 207 then 806 else 0)) else (if a ≤ 210 then 0 else (if a ≤ 211 then 790 else 0))) else
              (if a ≤ 216 then 0 else (if a ≤ 218 then (if a ≤ 217 then 0 else 255) else 0)))) else
          (if a ≤ 236 then
            (if a ≤ 228 then
              (if a ≤ 224 then (if a ≤ 222 then 0 else (if a ≤ 223 then 748 else 0)) else (if a ≤ 226 then 0 else (if a ≤ 227 then 735 else 0))) else
              (if a ≤ 232 then (if a ≤ 230 then (if a ≤ 229 then 728 else 0) else 0) else (if a ≤ 234 then (if a ≤ 233 then 716 else 0) else 0))) else
            (if a ≤ 244 then
              (if a ≤ 240 then (if a ≤ 238 then (if a ≤ 237 then 698 else 0) else (if a ≤ 239 then 698 else 0)) else (if a ≤ 242 then (if a ≤ 241 then 692 else 0) else 0)) else
              (if a ≤ 248 then (if a ≤ 246 then (if a ≤ 245 then 0 else 1312) else 0) else (if a ≤ 250 then (if a ≤ 249 then 670 else 0) else 665))))))) else
    (if a ≤ 377 then
      (if a ≤ 314 then
        (if a ≤ 283 then
          (if a ≤ 267 then
            (if a ≤ 259 then
              (if a ≤ 255 then 0 else (if a ≤ 257 then (if a ≤ 256 then 0 else 649) else (if a ≤ 258 then 1359 else 0))) else
              (if a ≤ 263 then (if a ≤ 261 then (if a ≤ 260 then 0 else 639) else (if a ≤ 262 then 0 else 634)) else (if a ≤ 265 then 0 else (if a ≤ 266 then 0 else 625)))) else
            (if a ≤ 275 then
              (if a ≤ 271 then (if a ≤ 269 then (if a ≤ 268 then 463 else 620) else (if a ≤ 270 then 0 else 616)) else (if a ≤ 273 then (if a ≤ 272 then 0 else 544) else (if a ≤ 274 then 0 else 53))) else
              (if a ≤ 279 then (if a ≤ 277 then (if a ≤ 276 then 0 else 602) else (if a ≤ 278 then 0 else 598)) else (if a ≤ 281 then (if a ≤ 280 then 0 else 594) else (if a ≤ 282 then 1243 else 589))))) else
          (if a ≤ 299 then
            (if a ≤ 291 then
              (if a ≤ 287 then (if a ≤ 285 then (if a ≤ 284 then 0 else 698) else 0) else (if a ≤ 289 then 0 else (if a ≤ 290 then 0 else 573))) else
              (if a ≤ 295 then (if a ≤ 293 then (if a ≤ 292 then 0 else 569) else 0) else (if a ≤ 297 then 0 else (if a ≤ 298 then 0 else 109)))) else
            (if a ≤ 307 then
              (if a ≤ 303 then 0 else (if a ≤ 305 then 0 else (if a ≤ 306 then 0 else 543))) else
              (if a ≤ 311 then (if a ≤ 309 then (if a ≤ 308 then 792 else 0) else (if a ≤ 310 then 0 else 536)) else (if a ≤ 313 then (if a ≤ 312 then 0 else 533) else 1381))))) else
        (if a ≤ 346 then
          (if a ≤ 330 then
            (if a ≤ 322 then
              (if a ≤ 318 then (if a ≤ 316 then (if a ≤ 315 then 0 else 1366) else (if a ≤ 317 then 526 else 1309)) else (if a ≤ 320 then (if a ≤ 319 then 523 else 0) else 0)) else
              (if a ≤ 326 then (if a ≤ 324 then (if a ≤ 323 then 216 else 0) else (if a ≤ 325 then 513 else 0)) else (if a ≤ 328 then 0 else (if a ≤ 329 then 1520 else 0)))) else
            (if a ≤ 338 then
              (if a ≤ 334 then (if a ≤ 332 then (if a ≤ 331 then 1511 else 1507) else (if a ≤ 333 then 0 else 1498)) else (if a ≤ 336 then (if a ≤ 335 then 0 else 745) else (if a ≤ 337 then 1484 else 1480))) else
              (if a ≤ 342 then (if a ≤ 340 then 0 else (if a ≤ 341 then 0 else 731)) else (if a ≤ 344 then (if a ≤ 343 then 1458 else 1454) else (if a ≤ 345 then 0 else 1446))))) else
          (if a ≤ 362 then
            (if a ≤ 354 then
              (if a ≤ 350 then (if a ≤ 348 then (if a ≤ 347 then 1441 else 719) else (if a ≤ 349 then 1433 else 0)) else (if a ≤ 352 then (if a ≤ 351 then 0 else 1421) else (if a ≤ 353 then 1417 else 0))) else
              (if a ≤ 358 then (if a ≤ 356 then (if a ≤ 355 then 1102 else 1405) else (if a ≤ 357 then 0 else 1397)) else (if a ≤ 360 then (if a ≤ 359 then 1393 else 0) else (if a ≤ 361 then 1386 else 1382)))) else
            (if a ≤ 370 then
              (if a ≤ 366 then (if a ≤ 364 then 0 else (if a ≤ 365 then 1072 else 0)) else (if a ≤ 368 then (if a ≤ 367 then 1363 else 711) else (if a ≤ 369 then 1356 else 0))) else
              (if a ≤ 374 then (if a ≤ 372 then 0 else (if a ≤ 373 then 1341 else 0)) else (if a ≤ 376 then (if a ≤ 375 then 931 else 1330) else 1327)))))) else
      (if a ≤ 440 then
        (if a ≤ 409 then
          (if a ≤ 393 then
            (if a ≤ 385 then
              (if a ≤ 381 then (if a ≤ 379 then (if a ≤ 378 then 0 else 1320) else (if a ≤ 380 then 0 else 657)) else (if a ≤ 383 then (if a ≤ 382 then 1309 else 1306) else (if a ≤ 384 then 652 else 1182))) else
              (if a ≤ 389 then (if a ≤ 387 then (if a ≤ 386 then 1296 else 0) else (if a ≤ 388 then 1289 else 1286)) else (if a ≤ 391 then (if a ≤ 390 then 642 else 1279) else (if a ≤ 392 then 0 else 1200)))) else
            (if a ≤ 401 then
              (if a ≤ 397 then (if a ≤ 395 then (if a ≤ 394 then 1270 else 1266) else (if a ≤ 396 then 632 else 1260)) else (if a ≤ 399 then (if a ≤ 398 then 1257 else 606) else (if a ≤ 400 then 551 else 1247))) else
              (if a ≤ 405 then (if a ≤ 403 then (if a ≤ 402 then 1085 else 0) else (if a ≤ 404 then 1238 else 1052)) else (if a ≤ 407 then (if a ≤ 406 then 596 else 1229) else (if a ≤ 408 then 613 else 1223))))) else
          (if a ≤ 425 then
            (if a ≤ 417 then
              (if a ≤ 413 then (if a ≤ 411 then (if a ≤ 410 then 0 else 609) else (if a ≤ 412 then 1214 else 1211)) else (if a ≤ 415 then (if a ≤ 414 then 192 else 1205) else (if a ≤ 416 then 0 else 600))) else
              (if a ≤ 421 then (if a ≤ 419 then (if a ≤ 418 then 0 else 1194) else (if a ≤ 420 then 0 else 1188)) else (if a ≤ 423 then (if a ≤ 422 then 1185 else 0) else (if a ≤ 424 then 1180 else 1177)))) else
            (if a ≤ 433 then
              (if a ≤ 429 then (if a ≤ 427 then (if a ≤ 426 then 1370 else 0) else (if a ≤ 428 then 1169 else 1014)) else (if a ≤ 431 then (if a ≤ 430 then 1938 else 1161) else (if a ≤ 432 then 0 else 1155))) else
              (if a ≤ 437 then (if a ≤ 435 then (if a ≤ 434 then 1095 else 0) else (if a ≤ 436 then 1147 else 0)) else (if a ≤ 439 then (if a ≤ 438 then 0 else 1139) else 1137))))) else
        (if a ≤ 471 then
          (if a ≤ 456 then
            (if a ≤ 448 then
              (if a ≤ 444 then (if a ≤ 442 then (if a ≤ 441 then 69 else 0) else (if a ≤ 443 then 1129 else 0)) else (if a ≤ 446 then (if a ≤ 445 then 1124 else 1122) else (if a ≤ 447 then 0 else 540))) else
              (if a ≤ 452 then (if a ≤ 450 then (if a ≤ 449 then 1114 else 1363) else (if a ≤ 451 then 1109 else 1107)) else (if a ≤ 454 then (if a ≤ 453 then 0 else 1102) else (if a ≤ 455 then 778 else 0)))) else
            (if a ≤ 464 then
              (if a ≤ 460 then (if a ≤ 458 then (if a ≤ 457 then 1095 else 1092) else (if a ≤ 459 then 1090 else 1087)) else (if a ≤ 462 then (if a ≤ 461 then 1085 else 0) else (if a ≤ 463 then 1080 else 1078))) else
              (if a ≤ 468 then (if a ≤ 466 then (if a ≤ 465 then 1101 else 1073) else (if a ≤ 467 then 1071 else 0)) else (if a ≤ 470 then (if a ≤ 469 then 1067 else 1480) else 0)))) else
          (if a ≤ 487 then
            (if a ≤ 479 then
              (if a ≤ 475 then (if a ≤ 473 then (if a ≤ 472 then 1060 else 1058) else (if a ≤ 474 then 1061 else 0)) else (if a ≤ 477 then (if a ≤ 476 then 1051 else 1049) else (if a ≤ 478 then 1047 else 1044))) else
              (if a ≤ 483 then (if a ≤ 481 then 0 else (if a ≤ 482 then 1038 else 908)) else (if a ≤ 485 then (if a ≤ 484 then 0 else 1031) else (if a ≤ 486 then 1715 else 1027)))) else
            (if a ≤ 495 then
              (if a ≤ 491 then (if a ≤ 489 then (if a ≤ 488 then 1025 else 0) else (if a ≤ 490 then 1021 else 1019)) else (if a ≤ 493 then (if a ≤ 492 then 0 else 2029) else (if a ≤ 494 then 2700 else 2021))) else
              (if a ≤ 499 then (if a ≤ 497 then (if a ≤ 496 then 2017 else 2013) else (if a ≤ 498 then 2009 else 2005)) else (if a ≤ 501 then (if a ≤ 500 then 2357 else 1997) else 1993)))))))) else
  (if a ≤ 753 then
    (if a ≤ 628 then
      (if a ≤ 565 then
        (if a ≤ 534 then
          (if a ≤ 518 then
            (if a ≤ 510 then
              (if a ≤ 506 then (if a ≤ 504 then (if a ≤ 503 then 1989 else 1985) else (if a ≤ 505 then 1981 else 2636)) else (if a ≤ 508 then (if a ≤ 507 then 1973 else 1969) else (if a ≤ 509 then 1965 else 2016))) else
              (if a ≤ 514 then (if a ≤ 512 then (if a ≤ 511 then 1957 else 1954) else (if a ≤ 513 then 1950 else 1946)) else (if a ≤ 516 then (if a ≤ 515 then 1942 else 1938) else (if a ≤ 517 then 1935 else 2575)))) else
            (if a ≤ 526 then
              (if a ≤ 522 then (if a ≤ 520 then (if a ≤ 519 then 1927 else 1924) else (if a ≤ 521 then 1920 else 1916)) else (if a ≤ 524 then (if a ≤ 523 then 1913 else 1909) else (if a ≤ 525 then 1905 else 1902))) else
              (if a ≤ 530 then (if a ≤ 528 then (if a ≤ 527 then 1898 else 1894) else (if a ≤ 529 then 1891 else 1887)) else (if a ≤ 532 then (if a ≤ 531 then 1884 else 1880) else (if a ≤ 533 then 1877 else 1873))))) else
          (if a ≤ 550 then
            (if a ≤ 542 then
              (if a ≤ 538 then (if a ≤ 536 then (if a ≤ 535 then 1870 else 1866) else (if a ≤ 537 then 1863 else 1859)) else (if a ≤ 540 then (if a ≤ 539 then 1856 else 1852) else (if a ≤ 541 then 1849 else 1846))) else
              (if a ≤ 546 then (if a ≤ 544 then (if a ≤ 543 then 1842 else 1839) else (if a ≤ 545 then 1835 else 1832)) else (if a ≤ 548 then (if a ≤ 547 then 1829 else 1825) else (if a ≤ 549 then 1822 else 2372)))) else
            (if a ≤ 558 then
              (if a ≤ 554 then (if a ≤ 552 then (if a ≤ 551 then 1815 else 1812) else (if a ≤ 553 then 1809 else 1806)) else (if a ≤ 556 then (if a ≤ 555 then 3602 else 1799) else (if a ≤ 557 then 1796 else 1793))) else
              (if a ≤ 562 then (if a ≤ 560 then (if a ≤ 559 then 1789 else 1786) else (if a ≤ 561 then 1783 else 1780)) else (if a ≤ 564 then (if a ≤ 563 then 1777 else 1774) else 1770))))) else
        (if a ≤ 597 then
          (if a ≤ 581 then
            (if a ≤ 573 then
              (if a ≤ 569 then (if a ≤ 567 then (if a ≤ 566 then 1767 else 1764) else (if a ≤ 568 then 1761 else 1758)) else (if a ≤ 571 then (if a ≤ 570 then 1755 else 1752) else (if a ≤ 572 then 2179 else 1746))) else
              (if a ≤ 577 then (if a ≤ 575 then (if a ≤ 574 then 2323 else 1740) else (if a ≤ 576 then 1737 else 1734)) else (if a ≤ 579 then (if a ≤ 578 then 1731 else 1728) else (if a ≤ 580 then 1725 else 1722)))) else
            (if a ≤ 589 then
              (if a ≤ 585 then (if a ≤ 583 then (if a ≤ 582 then 1719 else 1716) else (if a ≤ 584 then 1713 else 1710)) else (if a ≤ 587 then (if a ≤ 586 then 1707 else 1704) else (if a ≤ 588 then 1701 else 1698))) else
              (if a ≤ 593 then (if a ≤ 591 then (if a ≤ 590 then 2260 else 1693) else (if a ≤ 592 then 1690 else 1687)) else (if a ≤ 595 then (if a ≤ 594 then 2003 else 1681) else (if a ≤ 596 then 1678 else 1676))))) else
          (if a ≤ 613 then
            (if a ≤ 605 then
              (if a ≤ 601 then (if a ≤ 599 then (if a ≤ 598 then 1673 else 1670) else (if a ≤ 600 then 1846 else 1664)) else (if a ≤ 603 then (if a ≤ 602 then 1662 else 1659) else (if a ≤ 604 then 1656 else 1653))) else
              (if a ≤ 609 then (if a ≤ 607 then (if a ≤ 606 then 2932 else 1648) else (if a ≤ 608 then 1645 else 1643)) else (if a ≤ 611 then (if a ≤ 610 then 1640 else 1637) else (if a ≤ 612 then 2451 else 1632)))) else
            (if a ≤ 621 then
              (if a ≤ 617 then (if a ≤ 615 then (if a ≤ 614 then 1629 else 2338) else (if a ≤ 616 then 1624 else 1621)) else (if a ≤ 619 then (if a ≤ 618 then 2875 else 1616) else (if a ≤ 620 then 2151 else 1611))) else
              (if a ≤ 625 then (if a ≤ 623 then (if a ≤ 622 then 1608 else 1606) else (if a ≤ 624 then 2404 else 1600)) else (if a ≤ 627 then (if a ≤ 626 then 1598 else 2172) else 1593)))))) else
      (if a ≤ 691 then
        (if a ≤ 660 then
          (if a ≤ 644 then
            (if a ≤ 636 then
              (if a ≤ 632 then (if a ≤ 630 then (if a ≤ 629 then 1590 else 2381) else (if a ≤ 631 then 1585 else 1583)) else (if a ≤ 634 then (if a ≤ 633 then 1580 else 1578) else (if a ≤ 635 then 1575 else 2359))) else
              (if a ≤ 640 then (if a ≤ 638 then (if a ≤ 637 then 1570 else 1568) else (if a ≤ 639 then 1565 else 1563)) else (if a ≤ 642 then (if a ≤ 641 then 1561 else 2767) else (if a ≤ 643 then 1556 else 1943)))) else
            (if a ≤ 652 then
              (if a ≤ 648 then (if a ≤ 646 then (if a ≤ 645 then 1551 else 1849) else (if a ≤ 647 then 1546 else 2200)) else (if a ≤ 650 then (if a ≤ 649 then 1541 else 1539) else (if a ≤ 651 then 2305 else 1534))) else
              (if a ≤ 656 then (if a ≤ 654 then (if a ≤ 653 then 1532 else 2039) else (if a ≤ 655 then 1527 else 1525)) else (if a ≤ 658 then (if a ≤ 657 then 1523 else 1520) else (if a ≤ 659 then 1518 else 3031))))) else
          (if a ≤ 676 then
            (if a ≤ 668 then
              (if a ≤ 664 then (if a ≤ 662 then (if a ≤ 661 then 1513 else 1511) else (if a ≤ 663 then 1509 else 1507)) else (if a ≤ 666 then (if a ≤ 665 then 2059 else 3004) else (if a ≤ 667 then 1500 else 1498))) else
              (if a ≤ 672 then (if a ≤ 670 then (if a ≤ 669 then 1495 else 2986) else (if a ≤ 671 then 1491 else 2233)) else (if a ≤ 674 then (if a ≤ 673 then 1486 else 1484) else (if a ≤ 675 then 1594 else 1480)))) else
            (if a ≤ 684 then
              (if a ≤ 680 then (if a ≤ 678 then (if a ≤ 677 then 1478 else 2950) else (if a ≤ 679 then 1473 else 2942)) else (if a ≤ 682 then (if a ≤ 681 then 1469 else 2933) else (if a ≤ 683 then 1465 else 2193))) else
              (if a ≤ 688 then (if a ≤ 686 then (if a ≤ 685 then 1460 else 1458) else (if a ≤ 687 then 1456 else 1454)) else (if a ≤ 690 then (if a ≤ 689 then 1452 else 2899) else 1448))))) else
        (if a ≤ 722 then
          (if a ≤ 707 then
            (if a ≤ 699 then
              (if a ≤ 695 then (if a ≤ 693 then (if a ≤ 692 then 1446 else 1667) else (if a ≤ 694 then 1441 else 1439)) else (if a ≤ 697 then (if a ≤ 696 then 2156 else 1435) else (if a ≤ 698 then 1433 else 1431))) else
              (if a ≤ 703 then (if a ≤ 701 then (if a ≤ 700 then 2858 else 1427) else (if a ≤ 702 then 2850 else 1423)) else (if a ≤ 705 then (if a ≤ 704 then 1421 else 1713) else (if a ≤ 706 then 1417 else 1415)))) else
            (if a ≤ 715 then
              (if a ≤ 711 then (if a ≤ 709 then (if a ≤ 708 then 4292 else 1411) else (if a ≤ 710 then 1716 else 1407)) else (if a ≤ 713 then (if a ≤ 712 then 1405 else 1403) else (if a ≤ 714 then 2802 else 2484))) else
              (if a ≤ 719 then (if a ≤ 717 then (if a ≤ 716 then 1397 else 1395) else (if a ≤ 718 then 1393 else 1391)) else (if a ≤ 721 then (if a ≤ 720 then 2778 else 1387) else 1386)))) else
          (if a ≤ 738 then
            (if a ≤ 730 then
              (if a ≤ 726 then (if a ≤ 724 then (if a ≤ 723 then 1384 else 1382) else (if a ≤ 725 then 1380 else 2755)) else (if a ≤ 728 then (if a ≤ 727 then 1376 else 2748) else (if a ≤ 729 then 1372 else 1669))) else
              (if a ≤ 734 then (if a ≤ 732 then (if a ≤ 731 then 1368 else 2733) else (if a ≤ 733 then 1365 else 1363)) else (if a ≤ 736 then (if a ≤ 735 then 2041 else 2007) else (if a ≤ 737 then 1357 else 1356)))) else
            (if a ≤ 746 then
              (if a ≤ 742 then (if a ≤ 740 then (if a ≤ 739 then 1354 else 2703) else (if a ≤ 741 then 1350 else 2696)) else (if a ≤ 744 then (if a ≤ 743 then 1346 else 2689) else (if a ≤ 745 then 1343 else 1341))) else
              (if a ≤ 750 then (if a ≤ 748 then (if a ≤ 747 then 1339 else 2674) else (if a ≤ 749 then 1336 else 1971)) else (if a ≤ 752 then (if a ≤ 751 then 1332 else 1330) else 1329))))))) else
    (if a ≤ 879 then
      (if a ≤ 816 then
        (if a ≤ 785 then
          (if a ≤ 769 then
            (if a ≤ 761 then
              (if a ≤ 757 then (if a ≤ 755 then (if a ≤ 754 then 1327 else 1325) else (if a ≤ 756 then 2646 else 1322)) else (if a ≤ 759 then (if a ≤ 758 then 1320 else 1318) else (if a ≤ 760 then 2742 else 1315))) else
              (if a ≤ 765 then (if a ≤ 763 then (if a ≤ 762 then 1969 else 1311) else (if a ≤ 764 then 1309 else 1907)) else (if a ≤ 767 then (if a ≤ 766 then 1306 else 1304) else (if a ≤ 768 then 1954 else 1301)))) else
            (if a ≤ 777 then
              (if a ≤ 773 then (if a ≤ 771 then (if a ≤ 770 then 1416 else 1298) else (if a ≤ 772 then 1296 else 1294)) else (if a ≤ 775 then (if a ≤ 774 then 2584 else 1291) else (if a ≤ 776 then 1289 else 1288))) else
              (if a ≤ 781 then (if a ≤ 779 then (if a ≤ 778 then 1286 else 1284) else (if a ≤ 780 then 1924 else 1281)) else (if a ≤ 783 then (if a ≤ 782 then 1279 else 1278) else (if a ≤ 784 then 2552 else 1274))))) else
          (if a ≤ 801 then
            (if a ≤ 793 then
              (if a ≤ 789 then (if a ≤ 787 then (if a ≤ 786 then 1909 else 1271) else (if a ≤ 788 then 1270 else 1268)) else (if a ≤ 791 then (if a ≤ 790 then 1266 else 1265) else (if a ≤ 792 then 1894 else 1262))) else
              (if a ≤ 797 then (if a ≤ 795 then (if a ≤ 794 then 1260 else 1887) else (if a ≤ 796 then 1257 else 1255)) else (if a ≤ 799 then (if a ≤ 798 then 1901 else 1252) else (if a ≤ 800 then 2605 else 1249)))) else
            (if a ≤ 809 then
              (if a ≤ 805 then (if a ≤ 803 then (if a ≤ 802 then 1247 else 1246) else (if a ≤ 804 then 1404 else 2198)) else (if a ≤ 807 then (if a ≤ 806 then 2482 else 1240) else (if a ≤ 808 then 1238 else 1237))) else
              (if a ≤ 813 then (if a ≤ 811 then (if a ≤ 810 then 1852 else 1234) else (if a ≤ 812 then 1868 else 1231)) else (if a ≤ 815 then (if a ≤ 814 then 1229 else 1227) else 1839))))) else
        (if a ≤ 848 then
          (if a ≤ 832 then
            (if a ≤ 824 then
              (if a ≤ 820 then (if a ≤ 818 then (if a ≤ 817 then 1224 else 1223) else (if a ≤ 819 then 1852 else 2541)) else (if a ≤ 822 then (if a ≤ 821 then 1219 else 1825) else (if a ≤ 823 then 1216 else 1214))) else
              (if a ≤ 828 then (if a ≤ 826 then (if a ≤ 825 then 1213 else 1211) else (if a ≤ 827 then 1210 else 2224)) else (if a ≤ 830 then (if a ≤ 829 then 1207 else 1205) else (if a ≤ 831 then 1204 else 2404)))) else
            (if a ≤ 840 then
              (if a ≤ 836 then (if a ≤ 834 then (if a ≤ 833 then 1599 else 1799) else (if a ≤ 835 then 1198 else 2613)) else (if a ≤ 838 then (if a ≤ 837 then 1195 else 1194) else (if a ≤ 839 then 1192 else 2381))) else
              (if a ≤ 844 then (if a ≤ 842 then (if a ≤ 841 then 1190 else 1188) else (if a ≤ 843 then 1187 else 1185)) else (if a ≤ 846 then (if a ≤ 845 then 1184 else 2365) else (if a ≤ 847 then 1791 else 1180))))) else
          (if a ≤ 864 then
            (if a ≤ 856 then
              (if a ≤ 852 then (if a ≤ 850 then (if a ≤ 849 then 1178 else 1177) else (if a ≤ 851 then 1176 else 1761)) else (if a ≤ 854 then (if a ≤ 853 then 1173 else 2342) else (if a ≤ 855 then 1170 else 1169))) else
              (if a ≤ 860 then (if a ≤ 858 then (if a ≤ 857 then 1167 else 1318) else (if a ≤ 859 then 1165 else 1163)) else (if a ≤ 862 then (if a ≤ 861 then 1162 else 1161) else (if a ≤ 863 then 1159 else 2431)))) else
            (if a ≤ 872 then
              (if a ≤ 868 then (if a ≤ 866 then (if a ≤ 865 then 1157 else 1155) else (if a ≤ 867 then 1731 else 1210)) else (if a ≤ 870 then (if a ≤ 869 then 1151 else 3794) else (if a ≤ 871 then 1149 else 1147))) else
              (if a ≤ 876 then (if a ≤ 874 then (if a ≤ 873 then 1146 else 2289) else (if a ≤ 875 then 1143 else 3469)) else (if a ≤ 878 then (if a ≤ 877 then 1141 else 1139) else 1138)))))) else
      (if a ≤ 942 then
        (if a ≤ 911 then
          (if a ≤ 895 then
            (if a ≤ 887 then
              (if a ≤ 883 then (if a ≤ 881 then (if a ≤ 880 then 1137 else 1136) else (if a ≤ 882 then 2454 else 1133)) else (if a ≤ 885 then (if a ≤ 884 then 3017 else 1130) else (if a ≤ 886 then 1129 else 1128))) else
              (if a ≤ 891 then (if a ≤ 889 then (if a ≤ 888 then 2365 else 1125) else (if a ≤ 890 then 1124 else 1365)) else (if a ≤ 893 then (if a ≤ 892 then 1122 else 1120) else (if a ≤ 894 then 3692 else 1118)))) else
            (if a ≤ 903 then
              (if a ≤ 899 then (if a ≤ 897 then (if a ≤ 896 then 1693 else 1564) else (if a ≤ 898 then 1114 else 1113)) else (if a ≤ 901 then (if a ≤ 900 then 1488 else 1110) else (if a ≤ 902 then 1109 else 1662))) else
              (if a ≤ 907 then (if a ≤ 905 then (if a ≤ 904 then 1107 else 1105) else (if a ≤ 906 then 3643 else 1103)) else (if a ≤ 909 then (if a ≤ 908 then 1102 else 1101) else (if a ≤ 910 then 1667 else 1098))))) else
          (if a ≤ 927 then
            (if a ≤ 919 then
              (if a ≤ 915 then (if a ≤ 913 then (if a ≤ 912 then 2193 else 1096) else (if a ≤ 914 then 1095 else 3058)) else (if a ≤ 917 then (if a ≤ 916 then 1092 else 1091) else (if a ≤ 918 then 1090 else 1089))) else
              (if a ≤ 923 then (if a ≤ 921 then (if a ≤ 920 then 1087 else 1086) else (if a ≤ 922 then 1085 else 1084)) else (if a ≤ 925 then (if a ≤ 924 then 2663 else 1082) else (if a ≤ 926 then 1080 else 1079)))) else
            (if a ≤ 935 then
              (if a ≤ 931 then (if a ≤ 929 then (if a ≤ 928 then 1078 else 1077) else (if a ≤ 930 then 1076 else 1075)) else (if a ≤ 933 then (if a ≤ 932 then 1073 else 1072) else (if a ≤ 934 then 1071 else 1070))) else
              (if a ≤ 939 then (if a ≤ 937 then (if a ≤ 936 then 2137 else 1068) else (if a ≤ 938 then 1067 else 1065)) else (if a ≤ 941 then (if a ≤ 940 then 1064 else 1063) else 2124))))) else
        (if a ≤ 973 then
          (if a ≤ 958 then
            (if a ≤ 950 then
              (if a ≤ 946 then (if a ≤ 944 then (if a ≤ 943 then 1061 else 1060) else (if a ≤ 945 then 1059 else 1058)) else (if a ≤ 948 then (if a ≤ 947 then 1056 else 1055) else (if a ≤ 949 then 1054 else 2106))) else
              (if a ≤ 954 then (if a ≤ 952 then (if a ≤ 951 then 1052 else 1051) else (if a ≤ 953 then 1050 else 1049)) else (if a ≤ 956 then (if a ≤ 955 then 1048 else 1047) else (if a ≤ 957 then 1045 else 1044)))) else
            (if a ≤ 966 then
              (if a ≤ 962 then (if a ≤ 960 then (if a ≤ 959 then 1043 else 2084) else (if a ≤ 961 then 1041 else 2080)) else (if a ≤ 964 then (if a ≤ 963 then 1039 else 1038) else (if a ≤ 965 then 1037 else 1163))) else
              (if a ≤ 970 then (if a ≤ 968 then (if a ≤ 967 then 1035 else 2067) else (if a ≤ 969 then 1032 else 1031)) else (if a ≤ 972 then (if a ≤ 971 then 1030 else 1029) else 1028)))) else
          (if a ≤ 989 then
            (if a ≤ 981 then
              (if a ≤ 977 then (if a ≤ 975 then (if a ≤ 974 then 1027 else 1026) else (if a ≤ 976 then 1025 else 1024)) else (if a ≤ 979 then (if a ≤ 978 then 3375 else 1022) else (if a ≤ 980 then 1021 else 1020))) else
              (if a ≤ 985 then (if a ≤ 983 then (if a ≤ 982 then 1019 else 1018) else (if a ≤ 984 then 2033 else 1016)) else (if a ≤ 987 then (if a ≤ 986 then 1015 else 1014) else (if a ≤ 988 then 1013 else 1012)))) else
            (if a ≤ 997 then
              (if a ≤ 993 then (if a ≤ 991 then (if a ≤ 990 then 1011 else 1010) else (if a ≤ 992 then 1009 else 1008)) else (if a ≤ 995 then (if a ≤ 994 then 1007 else 1006) else (if a ≤ 996 then 1005 else 1004))) else
              (if a ≤ 1001 then (if a ≤ 999 then (if a ≤ 998 then 1003 else 1002) else 1000) else (if a ≤ 1003 then (if a ≤ 1002 then 999 else 998) else 997)))))))))
private theorem cert984 : BlockCertificate 984 1004 1000000 weight984 := by decide +kernel
private theorem range984 : CheckedRange 984 1004 := checked_range_of_weights weight984 cert984

theorem window_984_1004 : CheckedRange 984 1004 := range984

end Erdos542Packing
