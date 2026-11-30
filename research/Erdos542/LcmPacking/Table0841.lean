module
public import Blocks

public section
namespace Erdos542Packing
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def weight841 (a : ℕ) : ℕ :=
  (if a ≤ 430 then
  (if a ≤ 215 then
    (if a ≤ 107 then
      (if a ≤ 53 then
        0 else
        (if a ≤ 80 then
          (if a ≤ 67 then
            0 else
            (if a ≤ 74 then
              0 else
              (if a ≤ 77 then 0 else (if a ≤ 79 then (if a ≤ 78 then 0 else 935) else 0)))) else
          (if a ≤ 94 then
            (if a ≤ 87 then
              (if a ≤ 84 then (if a ≤ 82 then 0 else (if a ≤ 83 then 890 else 0)) else 0) else
              0) else
            (if a ≤ 101 then
              0 else
              (if a ≤ 104 then (if a ≤ 103 then (if a ≤ 102 then 0 else 717) else 0) else 0))))) else
      (if a ≤ 161 then
        (if a ≤ 134 then
          (if a ≤ 121 then
            (if a ≤ 114 then
              (if a ≤ 111 then (if a ≤ 109 then (if a ≤ 108 then 0 else 678) else 0) else 0) else
              0) else
            (if a ≤ 128 then
              (if a ≤ 125 then (if a ≤ 123 then (if a ≤ 122 then 0 else 1203) else (if a ≤ 124 then 135 else 0)) else 0) else
              (if a ≤ 131 then (if a ≤ 130 then 0 else 1654) else 0))) else
          (if a ≤ 148 then
            (if a ≤ 141 then
              (if a ≤ 138 then 0 else (if a ≤ 140 then (if a ≤ 139 then 960 else 0) else 0)) else
              0) else
            0)) else
        (if a ≤ 188 then
          (if a ≤ 175 then
            (if a ≤ 168 then
              0 else
              (if a ≤ 172 then (if a ≤ 170 then 0 else (if a ≤ 171 then 975 else 0)) else (if a ≤ 174 then (if a ≤ 173 then 964 else 0) else 0))) else
            (if a ≤ 182 then
              (if a ≤ 179 then (if a ≤ 177 then 0 else (if a ≤ 178 then 0 else 932)) else (if a ≤ 181 then (if a ≤ 180 then 0 else 921) else 0)) else
              (if a ≤ 185 then 0 else (if a ≤ 187 then (if a ≤ 186 then 2149 else 0) else 0)))) else
          (if a ≤ 202 then
            (if a ≤ 195 then
              (if a ≤ 192 then (if a ≤ 190 then 0 else (if a ≤ 191 then 873 else 0)) else (if a ≤ 194 then (if a ≤ 193 then 864 else 0) else 501)) else
              (if a ≤ 199 then (if a ≤ 197 then (if a ≤ 196 then 0 else 847) else (if a ≤ 198 then 0 else 838)) else 0)) else
            (if a ≤ 209 then
              (if a ≤ 206 then 0 else (if a ≤ 208 then 0 else 798)) else
              (if a ≤ 212 then (if a ≤ 211 then (if a ≤ 210 then 0 else 790) else 787) else (if a ≤ 214 then (if a ≤ 213 then 783 else 690) else 0))))))) else
    (if a ≤ 323 then
      (if a ≤ 269 then
        (if a ≤ 242 then
          (if a ≤ 229 then
            (if a ≤ 222 then
              (if a ≤ 219 then (if a ≤ 217 then 0 else (if a ≤ 218 then 0 else 762)) else (if a ≤ 221 then (if a ≤ 220 then 0 else 232) else 0)) else
              (if a ≤ 226 then (if a ≤ 224 then (if a ≤ 223 then 748 else 0) else (if a ≤ 225 then 0 else 654)) else (if a ≤ 228 then (if a ≤ 227 then 735 else 0) else 728))) else
            (if a ≤ 236 then
              (if a ≤ 233 then (if a ≤ 231 then (if a ≤ 230 then 0 else 370) else (if a ≤ 232 then 0 else 716)) else (if a ≤ 235 then (if a ≤ 234 then 0 else 710) else 0)) else
              (if a ≤ 239 then (if a ≤ 238 then (if a ≤ 237 then 704 else 0) else 698) else (if a ≤ 241 then (if a ≤ 240 then 0 else 692) else 0)))) else
          (if a ≤ 256 then
            (if a ≤ 249 then
              (if a ≤ 246 then 0 else (if a ≤ 248 then (if a ≤ 247 then 132 else 0) else 670)) else
              (if a ≤ 253 then (if a ≤ 251 then (if a ≤ 250 then 0 else 665) else 0) else (if a ≤ 255 then (if a ≤ 254 then 1707 else 0) else 126))) else
            (if a ≤ 263 then
              (if a ≤ 260 then (if a ≤ 258 then (if a ≤ 257 then 649 else 390) else (if a ≤ 259 then 644 else 129)) else (if a ≤ 262 then 0 else 634)) else
              (if a ≤ 266 then (if a ≤ 265 then (if a ≤ 264 then 0 else 629) else 0) else (if a ≤ 268 then (if a ≤ 267 then 0 else 1611) else 620))))) else
        (if a ≤ 296 then
          (if a ≤ 283 then
            (if a ≤ 276 then
              (if a ≤ 273 then (if a ≤ 271 then (if a ≤ 270 then 0 else 616) else 0) else (if a ≤ 275 then (if a ≤ 274 then 1582 else 607) else 0)) else
              (if a ≤ 280 then (if a ≤ 278 then (if a ≤ 277 then 602 else 600) else (if a ≤ 279 then 598 else 0)) else (if a ≤ 282 then (if a ≤ 281 then 1780 else 0) else 1767))) else
            (if a ≤ 290 then
              (if a ≤ 287 then (if a ≤ 285 then (if a ≤ 284 then 1761 else 0) else (if a ≤ 286 then 0 else 1743)) else (if a ≤ 289 then 0 else 1725)) else
              (if a ≤ 293 then (if a ≤ 292 then (if a ≤ 291 then 0 else 1713) else 1707) else (if a ≤ 295 then (if a ≤ 294 then 851 else 0) else 1690)))) else
          (if a ≤ 310 then
            (if a ≤ 303 then
              (if a ≤ 300 then (if a ≤ 298 then (if a ≤ 297 then 0 else 1678) else (if a ≤ 299 then 1673 else 0)) else (if a ≤ 302 then (if a ≤ 301 then 1662 else 1656) else 0)) else
              (if a ≤ 307 then (if a ≤ 305 then 0 else (if a ≤ 306 then 0 else 1629)) else (if a ≤ 309 then (if a ≤ 308 then 1624 else 0) else 0))) else
            (if a ≤ 317 then
              (if a ≤ 314 then (if a ≤ 312 then (if a ≤ 311 then 1608 else 0) else (if a ≤ 313 then 1598 else 1593)) else (if a ≤ 316 then (if a ≤ 315 then 0 else 1583) else 1578)) else
              (if a ≤ 320 then (if a ≤ 319 then (if a ≤ 318 then 2419 else 1568) else 0) else (if a ≤ 322 then (if a ≤ 321 then 1469 else 1553) else 1548)))))) else
      (if a ≤ 377 then
        (if a ≤ 350 then
          (if a ≤ 337 then
            (if a ≤ 330 then
              (if a ≤ 327 then (if a ≤ 325 then 0 else (if a ≤ 326 then 1534 else 765)) else (if a ≤ 329 then (if a ≤ 328 then 1525 else 1325) else 0)) else
              (if a ≤ 334 then (if a ≤ 332 then (if a ≤ 331 then 1511 else 1507) else (if a ≤ 333 then 751 else 1498)) else (if a ≤ 336 then (if a ≤ 335 then 1493 else 720) else 1484))) else
            (if a ≤ 344 then
              (if a ≤ 341 then (if a ≤ 339 then (if a ≤ 338 then 2466 else 1391) else 0) else (if a ≤ 343 then (if a ≤ 342 then 731 else 0) else 1454)) else
              (if a ≤ 347 then (if a ≤ 346 then (if a ≤ 345 then 1367 else 1446) else 1441) else (if a ≤ 349 then (if a ≤ 348 then 0 else 1433) else 0)))) else
          (if a ≤ 364 then
            (if a ≤ 357 then
              (if a ≤ 354 then (if a ≤ 352 then (if a ≤ 351 then 0 else 1421) else (if a ≤ 353 then 1417 else 2173)) else (if a ≤ 356 then (if a ≤ 355 then 1409 else 1405) else 0)) else
              (if a ≤ 361 then (if a ≤ 359 then (if a ≤ 358 then 1397 else 1393) else 0) else (if a ≤ 363 then (if a ≤ 362 then 1382 else 0) else 0))) else
            (if a ≤ 371 then
              (if a ≤ 368 then (if a ≤ 366 then (if a ≤ 365 then 1370 else 2102) else (if a ≤ 367 then 1363 else 0)) else (if a ≤ 370 then (if a ≤ 369 then 0 else 1352) else 0)) else
              (if a ≤ 374 then (if a ≤ 373 then (if a ≤ 372 then 0 else 1341) else 690) else (if a ≤ 376 then (if a ≤ 375 then 2400 else 1330) else 0))))) else
        (if a ≤ 404 then
          (if a ≤ 391 then
            (if a ≤ 384 then
              (if a ≤ 381 then (if a ≤ 379 then (if a ≤ 378 then 0 else 1320) else (if a ≤ 380 then 0 else 1313)) else (if a ≤ 383 then (if a ≤ 382 then 1309 else 1306) else 777)) else
              (if a ≤ 388 then (if a ≤ 386 then (if a ≤ 385 then 0 else 1296) else (if a ≤ 387 then 0 else 1289)) else (if a ≤ 390 then (if a ≤ 389 then 1286 else 0) else 576))) else
            (if a ≤ 398 then
              (if a ≤ 395 then (if a ≤ 393 then (if a ≤ 392 then 0 else 637) else (if a ≤ 394 then 1270 else 1266)) else (if a ≤ 397 then (if a ≤ 396 then 0 else 1260) else 1257)) else
              (if a ≤ 401 then (if a ≤ 400 then 0 else 1247) else (if a ≤ 403 then (if a ≤ 402 then 2073 else 0) else 1238)))) else
          (if a ≤ 417 then
            (if a ≤ 411 then
              (if a ≤ 408 then (if a ≤ 406 then (if a ≤ 405 then 0 else 1207) else 0) else (if a ≤ 410 then (if a ≤ 409 then 1223 else 1220) else 1217)) else
              (if a ≤ 414 then (if a ≤ 413 then (if a ≤ 412 then 1214 else 1211) else 1513) else (if a ≤ 416 then (if a ≤ 415 then 1205 else 0) else 1200))) else
            (if a ≤ 424 then
              (if a ≤ 421 then (if a ≤ 419 then (if a ≤ 418 then 0 else 1194) else (if a ≤ 420 then 0 else 2376)) else (if a ≤ 423 then (if a ≤ 422 then 2370 else 2365) else 2359)) else
              (if a ≤ 427 then (if a ≤ 426 then (if a ≤ 425 then 2353 else 2348) else 2342) else (if a ≤ 429 then (if a ≤ 428 then 2337 else 2332) else 2780)))))))) else
  (if a ≤ 645 then
    (if a ≤ 538 then
      (if a ≤ 484 then
        (if a ≤ 457 then
          (if a ≤ 444 then
            (if a ≤ 437 then
              (if a ≤ 434 then (if a ≤ 432 then (if a ≤ 431 then 2321 else 2315) else (if a ≤ 433 then 2310 else 3073)) else (if a ≤ 436 then (if a ≤ 435 then 2299 else 2294) else 2289)) else
              (if a ≤ 441 then (if a ≤ 439 then (if a ≤ 438 then 2284 else 2278) else (if a ≤ 440 then 2273 else 2268)) else (if a ≤ 443 then (if a ≤ 442 then 2263 else 2258) else 2253))) else
            (if a ≤ 451 then
              (if a ≤ 448 then (if a ≤ 446 then (if a ≤ 445 then 2248 else 2243) else (if a ≤ 447 then 2238 else 2233)) else (if a ≤ 450 then (if a ≤ 449 then 2228 else 2223) else 2218)) else
              (if a ≤ 454 then (if a ≤ 453 then (if a ≤ 452 then 2213 else 2208) else 2203) else (if a ≤ 456 then (if a ≤ 455 then 2704 else 2193) else 2189)))) else
          (if a ≤ 471 then
            (if a ≤ 464 then
              (if a ≤ 461 then (if a ≤ 459 then (if a ≤ 458 then 2184 else 2179) else (if a ≤ 460 then 2174 else 2170)) else (if a ≤ 463 then (if a ≤ 462 then 2165 else 2160) else 2156)) else
              (if a ≤ 468 then (if a ≤ 466 then (if a ≤ 465 then 2151 else 2146) else (if a ≤ 467 then 2142 else 2137)) else (if a ≤ 470 then (if a ≤ 469 then 2133 else 2128) else 2124))) else
            (if a ≤ 478 then
              (if a ≤ 475 then (if a ≤ 473 then (if a ≤ 472 then 2119 else 2115) else (if a ≤ 474 then 2110 else 2106)) else (if a ≤ 477 then (if a ≤ 476 then 2101 else 2097) else 2093)) else
              (if a ≤ 481 then (if a ≤ 480 then (if a ≤ 479 then 2088 else 2084) else 2080) else (if a ≤ 483 then (if a ≤ 482 then 2075 else 2071) else 2067))))) else
        (if a ≤ 511 then
          (if a ≤ 498 then
            (if a ≤ 491 then
              (if a ≤ 488 then (if a ≤ 486 then (if a ≤ 485 then 2062 else 2744) else (if a ≤ 487 then 2054 else 2050)) else (if a ≤ 490 then (if a ≤ 489 then 2045 else 2041) else 2037)) else
              (if a ≤ 495 then (if a ≤ 493 then (if a ≤ 492 then 2033 else 2029) else (if a ≤ 494 then 2025 else 2021)) else (if a ≤ 497 then (if a ≤ 496 then 2017 else 2013) else 2009))) else
            (if a ≤ 505 then
              (if a ≤ 502 then (if a ≤ 500 then (if a ≤ 499 then 2005 else 2667) else (if a ≤ 501 then 1997 else 1993)) else (if a ≤ 504 then (if a ≤ 503 then 1989 else 1985) else 1981)) else
              (if a ≤ 508 then (if a ≤ 507 then (if a ≤ 506 then 1977 else 1973) else 1969) else (if a ≤ 510 then (if a ≤ 509 then 1965 else 2819) else 1957)))) else
          (if a ≤ 525 then
            (if a ≤ 518 then
              (if a ≤ 515 then (if a ≤ 513 then (if a ≤ 512 then 1954 else 1950) else (if a ≤ 514 then 1946 else 1942)) else (if a ≤ 517 then (if a ≤ 516 then 2907 else 1935) else 1931)) else
              (if a ≤ 522 then (if a ≤ 520 then (if a ≤ 519 then 1927 else 1924) else (if a ≤ 521 then 1920 else 2555)) else (if a ≤ 524 then (if a ≤ 523 then 1913 else 1909) else 1928))) else
            (if a ≤ 532 then
              (if a ≤ 529 then (if a ≤ 527 then (if a ≤ 526 then 1902 else 1898) else (if a ≤ 528 then 2841 else 1891)) else (if a ≤ 531 then (if a ≤ 530 then 1887 else 1884) else 2344)) else
              (if a ≤ 535 then (if a ≤ 534 then (if a ≤ 533 then 1877 else 3327) else 1870) else (if a ≤ 537 then (if a ≤ 536 then 1866 else 1863) else 1859)))))) else
      (if a ≤ 592 then
        (if a ≤ 565 then
          (if a ≤ 552 then
            (if a ≤ 545 then
              (if a ≤ 542 then (if a ≤ 540 then (if a ≤ 539 then 2421 else 2555) else (if a ≤ 541 then 1849 else 1846)) else (if a ≤ 544 then (if a ≤ 543 then 1842 else 1839) else 1835)) else
              (if a ≤ 549 then (if a ≤ 547 then (if a ≤ 546 then 2748 else 1829) else (if a ≤ 548 then 1825 else 1822)) else (if a ≤ 551 then (if a ≤ 550 then 1819 else 1815) else 2075))) else
            (if a ≤ 559 then
              (if a ≤ 556 then (if a ≤ 554 then (if a ≤ 553 then 1809 else 1806) else (if a ≤ 555 then 4282 else 1799)) else (if a ≤ 558 then (if a ≤ 557 then 1796 else 1793) else 1789)) else
              (if a ≤ 562 then (if a ≤ 561 then (if a ≤ 560 then 1786 else 2674) else 1780) else (if a ≤ 564 then (if a ≤ 563 then 1777 else 4136) else 1770)))) else
          (if a ≤ 579 then
            (if a ≤ 572 then
              (if a ≤ 569 then (if a ≤ 567 then (if a ≤ 566 then 1767 else 2514) else (if a ≤ 568 then 1761 else 1758)) else (if a ≤ 571 then (if a ≤ 570 then 3509 else 1752) else 3497)) else
              (if a ≤ 576 then (if a ≤ 574 then (if a ≤ 573 then 1746 else 1743) else (if a ≤ 575 then 1740 else 3473)) else (if a ≤ 578 then (if a ≤ 577 then 1734 else 3461) else 1728))) else
            (if a ≤ 586 then
              (if a ≤ 583 then (if a ≤ 581 then (if a ≤ 580 then 1725 else 1722) else (if a ≤ 582 then 4198 else 1716)) else (if a ≤ 585 then (if a ≤ 584 then 1713 else 3090) else 1707)) else
              (if a ≤ 589 then (if a ≤ 588 then (if a ≤ 587 then 1704 else 2552) else 1698) else (if a ≤ 591 then (if a ≤ 590 then 3390 else 1693) else 1690))))) else
        (if a ≤ 619 then
          (if a ≤ 606 then
            (if a ≤ 599 then
              (if a ≤ 596 then (if a ≤ 594 then (if a ≤ 593 then 1687 else 3368) else (if a ≤ 595 then 2223 else 1678)) else (if a ≤ 598 then (if a ≤ 597 then 1676 else 1673) else 1670)) else
              (if a ≤ 603 then (if a ≤ 601 then (if a ≤ 600 then 3334 else 1664) else (if a ≤ 602 then 1662 else 1659)) else (if a ≤ 605 then (if a ≤ 604 then 1656 else 3227) else 4032))) else
            (if a ≤ 613 then
              (if a ≤ 610 then (if a ≤ 608 then (if a ≤ 607 then 1648 else 3290) else (if a ≤ 609 then 2172 else 3279)) else (if a ≤ 612 then (if a ≤ 611 then 1637 else 3268) else 1632)) else
              (if a ≤ 616 then (if a ≤ 615 then (if a ≤ 614 then 1629 else 2440) else 1624) else (if a ≤ 618 then (if a ≤ 617 then 1621 else 3237) else 1616)))) else
          (if a ≤ 632 then
            (if a ≤ 626 then
              (if a ≤ 623 then (if a ≤ 621 then (if a ≤ 620 then 3226 else 1611) else (if a ≤ 622 then 1608 else 1606)) else (if a ≤ 625 then (if a ≤ 624 then 3206 else 1600) else 1598)) else
              (if a ≤ 629 then (if a ≤ 628 then (if a ≤ 627 then 1595 else 1593) else 1590) else (if a ≤ 631 then (if a ≤ 630 then 3175 else 1585) else 1583))) else
            (if a ≤ 639 then
              (if a ≤ 636 then (if a ≤ 634 then (if a ≤ 633 then 1580 else 1578) else (if a ≤ 635 then 1575 else 1573)) else (if a ≤ 638 then (if a ≤ 637 then 1570 else 1568) else 1565)) else
              (if a ≤ 642 then (if a ≤ 641 then (if a ≤ 640 then 3130 else 1561) else 1647) else (if a ≤ 644 then (if a ≤ 643 then 1556 else 1553) else 1872))))))) else
    (if a ≤ 753 then
      (if a ≤ 699 then
        (if a ≤ 672 then
          (if a ≤ 659 then
            (if a ≤ 652 then
              (if a ≤ 649 then (if a ≤ 647 then (if a ≤ 646 then 1548 else 1546) else (if a ≤ 648 then 3087 else 1541)) else (if a ≤ 651 then (if a ≤ 650 then 3077 else 1537) else 1534)) else
              (if a ≤ 656 then (if a ≤ 654 then (if a ≤ 653 then 1532 else 2294) else (if a ≤ 655 then 1527 else 1525)) else (if a ≤ 658 then (if a ≤ 657 then 1523 else 1716) else 1518))) else
            (if a ≤ 666 then
              (if a ≤ 663 then (if a ≤ 661 then (if a ≤ 660 then 3031 else 1513) else (if a ≤ 662 then 1511 else 2031)) else (if a ≤ 665 then (if a ≤ 664 then 1507 else 2669) else 2253)) else
              (if a ≤ 669 then (if a ≤ 668 then (if a ≤ 667 then 1500 else 1498) else 1495) else (if a ≤ 671 then (if a ≤ 670 then 1493 else 1491) else 2257)))) else
          (if a ≤ 686 then
            (if a ≤ 679 then
              (if a ≤ 676 then (if a ≤ 674 then (if a ≤ 673 then 1486 else 1484) else (if a ≤ 675 then 2223 else 1480)) else (if a ≤ 678 then (if a ≤ 677 then 1478 else 1560) else 1473)) else
              (if a ≤ 683 then (if a ≤ 681 then (if a ≤ 680 then 3064 else 1469) else (if a ≤ 682 then 2933 else 1465)) else (if a ≤ 685 then (if a ≤ 684 then 2193 else 1460) else 2916))) else
            (if a ≤ 693 then
              (if a ≤ 690 then (if a ≤ 688 then (if a ≤ 687 then 1456 else 1454) else (if a ≤ 689 then 1452 else 2174)) else (if a ≤ 692 then (if a ≤ 691 then 1448 else 1446) else 2189)) else
              (if a ≤ 696 then (if a ≤ 695 then (if a ≤ 694 then 1441 else 1439) else 3193) else (if a ≤ 698 then (if a ≤ 697 then 1435 else 1433) else 1431))))) else
        (if a ≤ 726 then
          (if a ≤ 713 then
            (if a ≤ 706 then
              (if a ≤ 703 then (if a ≤ 701 then (if a ≤ 700 then 3787 else 1427) else (if a ≤ 702 then 2850 else 1423)) else (if a ≤ 705 then (if a ≤ 704 then 1421 else 1419) else 1417)) else
              (if a ≤ 710 then (if a ≤ 708 then (if a ≤ 707 then 1415 else 2119) else (if a ≤ 709 then 1411 else 1409)) else (if a ≤ 712 then (if a ≤ 711 then 1407 else 1405) else 1403))) else
            (if a ≤ 720 then
              (if a ≤ 717 then (if a ≤ 715 then (if a ≤ 714 then 2880 else 1399) else (if a ≤ 716 then 1397 else 1395)) else (if a ≤ 719 then (if a ≤ 718 then 1393 else 1391) else 3002)) else
              (if a ≤ 723 then (if a ≤ 722 then (if a ≤ 721 then 1387 else 2771) else 1384) else (if a ≤ 725 then (if a ≤ 724 then 1382 else 1380) else 2973)))) else
          (if a ≤ 740 then
            (if a ≤ 733 then
              (if a ≤ 730 then (if a ≤ 728 then (if a ≤ 727 then 1376 else 2748) else (if a ≤ 729 then 1372 else 1370)) else (if a ≤ 732 then (if a ≤ 731 then 1368 else 2050) else 1365)) else
              (if a ≤ 737 then (if a ≤ 735 then (if a ≤ 734 then 1363 else 2041) else (if a ≤ 736 then 3360 else 1357)) else (if a ≤ 739 then (if a ≤ 738 then 2933 else 1354) else 1352))) else
            (if a ≤ 747 then
              (if a ≤ 744 then (if a ≤ 742 then (if a ≤ 741 then 1893 else 2696) else (if a ≤ 743 then 1346 else 2689)) else (if a ≤ 746 then (if a ≤ 745 then 1343 else 1341) else 1339)) else
              (if a ≤ 750 then (if a ≤ 749 then (if a ≤ 748 then 1985 else 1336) else 1334) else (if a ≤ 752 then (if a ≤ 751 then 1332 else 1330) else 1329)))))) else
      (if a ≤ 807 then
        (if a ≤ 780 then
          (if a ≤ 767 then
            (if a ≤ 760 then
              (if a ≤ 757 then (if a ≤ 755 then (if a ≤ 754 then 2653 else 1325) else (if a ≤ 756 then 2778 else 1322)) else (if a ≤ 759 then (if a ≤ 758 then 1320 else 1977) else 2632)) else
              (if a ≤ 764 then (if a ≤ 762 then (if a ≤ 761 then 1315 else 1313) else (if a ≤ 763 then 1311 else 1309)) else (if a ≤ 766 then (if a ≤ 765 then 1308 else 1306) else 1304))) else
            (if a ≤ 774 then
              (if a ≤ 771 then (if a ≤ 769 then (if a ≤ 768 then 1828 else 1301) else (if a ≤ 770 then 2598 else 1298)) else (if a ≤ 773 then (if a ≤ 772 then 1296 else 1294) else 2584)) else
              (if a ≤ 777 then (if a ≤ 776 then (if a ≤ 775 then 1291 else 1289) else 1288) else (if a ≤ 779 then (if a ≤ 778 then 1286 else 1284) else 2565)))) else
          (if a ≤ 794 then
            (if a ≤ 787 then
              (if a ≤ 784 then (if a ≤ 782 then (if a ≤ 781 then 1281 else 1982) else (if a ≤ 783 then 1278 else 2552)) else (if a ≤ 786 then (if a ≤ 785 then 1274 else 1909) else 1271)) else
              (if a ≤ 791 then (if a ≤ 789 then (if a ≤ 788 then 1270 else 1268) else (if a ≤ 790 then 1266 else 1265)) else (if a ≤ 793 then (if a ≤ 792 then 2526 else 1262) else 1260))) else
            (if a ≤ 801 then
              (if a ≤ 798 then (if a ≤ 796 then (if a ≤ 795 then 1258 else 1257) else (if a ≤ 797 then 1255 else 2507)) else (if a ≤ 800 then (if a ≤ 799 then 1252 else 2500) else 1249)) else
              (if a ≤ 804 then (if a ≤ 803 then (if a ≤ 802 then 1247 else 1246) else 1244) else (if a ≤ 806 then (if a ≤ 805 then 1243 else 2482) else 1240))))) else
        (if a ≤ 834 then
          (if a ≤ 821 then
            (if a ≤ 814 then
              (if a ≤ 811 then (if a ≤ 809 then (if a ≤ 808 then 1238 else 1237) else (if a ≤ 810 then 2631 else 1234)) else (if a ≤ 813 then (if a ≤ 812 then 1549 else 1231) else 2458)) else
              (if a ≤ 818 then (if a ≤ 816 then (if a ≤ 815 then 1227 else 2451) else (if a ≤ 817 then 1224 else 1223)) else (if a ≤ 820 then (if a ≤ 819 then 1222 else 1220) else 1219))) else
            (if a ≤ 828 then
              (if a ≤ 825 then (if a ≤ 823 then (if a ≤ 822 then 1217 else 1216) else (if a ≤ 824 then 1214 else 1213)) else (if a ≤ 827 then (if a ≤ 826 then 1211 else 1210) else 1709)) else
              (if a ≤ 831 then (if a ≤ 830 then (if a ≤ 829 then 1207 else 1205) else 1204) else (if a ≤ 833 then (if a ≤ 832 then 2404 else 1201) else 1200)))) else
          (if a ≤ 847 then
            (if a ≤ 841 then
              (if a ≤ 838 then (if a ≤ 836 then (if a ≤ 835 then 1198 else 2393) else (if a ≤ 837 then 1195 else 1194)) else (if a ≤ 840 then (if a ≤ 839 then 1192 else 2381) else 1190)) else
              (if a ≤ 844 then (if a ≤ 843 then (if a ≤ 842 then 1188 else 1187) else 1185) else (if a ≤ 846 then (if a ≤ 845 then 1184 else 1183) else 1181))) else
            (if a ≤ 854 then
              (if a ≤ 851 then (if a ≤ 849 then (if a ≤ 848 then 1180 else 1178) else (if a ≤ 850 then 1177 else 1176)) else (if a ≤ 853 then (if a ≤ 852 then 1174 else 1173) else 1171)) else
              (if a ≤ 857 then (if a ≤ 856 then (if a ≤ 855 then 1170 else 1169) else 1167) else (if a ≤ 859 then (if a ≤ 858 then 1166 else 1165) else 1163)))))))))
private theorem cert841 : BlockCertificate 841 860 1000000 weight841 := by decide +kernel
private theorem range841 : CheckedRange 841 860 := checked_range_of_weights weight841 cert841

private def weight861 (a : ℕ) : ℕ :=
  (if a ≤ 440 then
  (if a ≤ 220 then
    (if a ≤ 110 then
      (if a ≤ 55 then
        0 else
        (if a ≤ 83 then
          (if a ≤ 69 then
            0 else
            (if a ≤ 76 then
              0 else
              (if a ≤ 80 then (if a ≤ 78 then 0 else (if a ≤ 79 then 935 else 0)) else (if a ≤ 82 then 0 else 890)))) else
          (if a ≤ 97 then
            (if a ≤ 90 then
              0 else
              (if a ≤ 94 then (if a ≤ 92 then 0 else (if a ≤ 93 then 0 else 531)) else (if a ≤ 96 then 0 else 761))) else
            0))) else
      (if a ≤ 165 then
        (if a ≤ 138 then
          (if a ≤ 124 then
            (if a ≤ 117 then
              (if a ≤ 114 then (if a ≤ 112 then (if a ≤ 111 then 404 else 0) else (if a ≤ 113 then 654 else 0)) else 0) else
              (if a ≤ 121 then (if a ≤ 119 then 0 else (if a ≤ 120 then 0 else 576)) else 0)) else
            0) else
          (if a ≤ 152 then
            (if a ≤ 145 then
              (if a ≤ 142 then (if a ≤ 140 then (if a ≤ 139 then 960 else 0) else 0) else 0) else
              0) else
            0)) else
        (if a ≤ 193 then
          (if a ≤ 179 then
            (if a ≤ 172 then
              0 else
              (if a ≤ 176 then (if a ≤ 174 then (if a ≤ 173 then 964 else 0) else 0) else (if a ≤ 178 then (if a ≤ 177 then 942 else 0) else 932))) else
            (if a ≤ 186 then
              (if a ≤ 183 then (if a ≤ 181 then (if a ≤ 180 then 0 else 921) else 0) else (if a ≤ 185 then (if a ≤ 184 then 302 else 901) else 2149)) else
              (if a ≤ 190 then (if a ≤ 188 then (if a ≤ 187 then 0 else 296) else (if a ≤ 189 then 0 else 247)) else (if a ≤ 192 then (if a ≤ 191 then 873 else 0) else 864)))) else
          (if a ≤ 207 then
            (if a ≤ 200 then
              (if a ≤ 197 then (if a ≤ 195 then 0 else (if a ≤ 196 then 0 else 847)) else (if a ≤ 199 then (if a ≤ 198 then 0 else 838) else 0)) else
              (if a ≤ 204 then (if a ≤ 202 then (if a ≤ 201 then 0 else 731) else (if a ≤ 203 then 292 else 0)) else (if a ≤ 206 then 0 else 806))) else
            (if a ≤ 214 then
              (if a ≤ 211 then (if a ≤ 209 then 0 else (if a ≤ 210 then 0 else 790)) else 0) else
              (if a ≤ 217 then 0 else (if a ≤ 219 then (if a ≤ 218 then 678 else 762) else 0))))))) else
    (if a ≤ 330 then
      (if a ≤ 275 then
        (if a ≤ 248 then
          (if a ≤ 234 then
            (if a ≤ 227 then
              (if a ≤ 224 then (if a ≤ 222 then 0 else (if a ≤ 223 then 748 else 0)) else (if a ≤ 226 then 0 else 735)) else
              (if a ≤ 231 then (if a ≤ 229 then (if a ≤ 228 then 0 else 728) else 0) else (if a ≤ 233 then (if a ≤ 232 then 0 else 716) else 0))) else
            (if a ≤ 241 then
              (if a ≤ 238 then (if a ≤ 236 then (if a ≤ 235 then 0 else 526) else (if a ≤ 237 then 704 else 0)) else (if a ≤ 240 then (if a ≤ 239 then 698 else 0) else 692)) else
              (if a ≤ 245 then (if a ≤ 243 then (if a ≤ 242 then 0 else 686) else 0) else 0))) else
          (if a ≤ 262 then
            (if a ≤ 255 then
              (if a ≤ 252 then (if a ≤ 250 then (if a ≤ 249 then 670 else 0) else (if a ≤ 251 then 665 else 0)) else 0) else
              (if a ≤ 259 then (if a ≤ 257 then (if a ≤ 256 then 0 else 649) else (if a ≤ 258 then 0 else 383)) else 0)) else
            (if a ≤ 269 then
              (if a ≤ 266 then (if a ≤ 264 then (if a ≤ 263 then 634 else 0) else (if a ≤ 265 then 629 else 0)) else (if a ≤ 268 then (if a ≤ 267 then 518 else 0) else 620)) else
              (if a ≤ 272 then (if a ≤ 271 then (if a ≤ 270 then 0 else 616) else 0) else 0)))) else
        (if a ≤ 303 then
          (if a ≤ 289 then
            (if a ≤ 282 then
              (if a ≤ 279 then (if a ≤ 277 then (if a ≤ 276 then 0 else 602) else (if a ≤ 278 then 600 else 598)) else (if a ≤ 281 then (if a ≤ 280 then 0 else 594) else 0)) else
              (if a ≤ 286 then (if a ≤ 284 then (if a ≤ 283 then 589 else 0) else 0) else (if a ≤ 288 then (if a ≤ 287 then 0 else 994) else 0))) else
            (if a ≤ 296 then
              (if a ≤ 293 then (if a ≤ 291 then (if a ≤ 290 then 1725 else 860) else (if a ≤ 292 then 1713 else 1707)) else (if a ≤ 295 then 0 else 1690)) else
              (if a ≤ 300 then (if a ≤ 298 then (if a ≤ 297 then 0 else 1678) else (if a ≤ 299 then 0 else 834)) else (if a ≤ 302 then (if a ≤ 301 then 1257 else 1656) else 1556)))) else
          (if a ≤ 317 then
            (if a ≤ 310 then
              (if a ≤ 307 then (if a ≤ 305 then (if a ≤ 304 then 1645 else 1640) else (if a ≤ 306 then 813 else 1629)) else (if a ≤ 309 then (if a ≤ 308 then 1624 else 0) else 0)) else
              (if a ≤ 314 then (if a ≤ 312 then (if a ≤ 311 then 1608 else 0) else (if a ≤ 313 then 1598 else 1593)) else (if a ≤ 316 then (if a ≤ 315 then 0 else 1583) else 1578))) else
            (if a ≤ 324 then
              (if a ≤ 321 then (if a ≤ 319 then (if a ≤ 318 then 2419 else 1568) else (if a ≤ 320 then 0 else 1469)) else (if a ≤ 323 then 0 else 772)) else
              (if a ≤ 327 then (if a ≤ 326 then (if a ≤ 325 then 0 else 1534) else 0) else (if a ≤ 329 then (if a ≤ 328 then 1525 else 0) else 0)))))) else
      (if a ≤ 385 then
        (if a ≤ 358 then
          (if a ≤ 344 then
            (if a ≤ 337 then
              (if a ≤ 334 then (if a ≤ 332 then (if a ≤ 331 then 1511 else 1507) else (if a ≤ 333 then 0 else 1498)) else (if a ≤ 336 then (if a ≤ 335 then 0 else 745) else 1484)) else
              (if a ≤ 341 then (if a ≤ 339 then (if a ≤ 338 then 917 else 0) else (if a ≤ 340 then 0 else 1467)) else (if a ≤ 343 then (if a ≤ 342 then 731 else 705) else 1454))) else
            (if a ≤ 351 then
              (if a ≤ 348 then (if a ≤ 346 then (if a ≤ 345 then 0 else 1446) else (if a ≤ 347 then 1441 else 719)) else (if a ≤ 350 then (if a ≤ 349 then 1433 else 823) else 713)) else
              (if a ≤ 355 then (if a ≤ 353 then (if a ≤ 352 then 0 else 1417) else (if a ≤ 354 then 1232 else 1409)) else (if a ≤ 357 then (if a ≤ 356 then 1405 else 0) else 1397)))) else
          (if a ≤ 372 then
            (if a ≤ 365 then
              (if a ≤ 362 then (if a ≤ 360 then (if a ≤ 359 then 1393 else 0) else (if a ≤ 361 then 1386 else 1382)) else (if a ≤ 364 then 0 else 1370)) else
              (if a ≤ 369 then (if a ≤ 367 then (if a ≤ 366 then 0 else 1363) else 0) else (if a ≤ 371 then (if a ≤ 370 then 1352 else 0) else 0))) else
            (if a ≤ 379 then
              (if a ≤ 376 then (if a ≤ 374 then (if a ≤ 373 then 1341 else 0) else (if a ≤ 375 then 2400 else 1330)) else (if a ≤ 378 then (if a ≤ 377 then 793 else 794) else 1320)) else
              (if a ≤ 382 then (if a ≤ 381 then 0 else 1309) else (if a ≤ 384 then (if a ≤ 383 then 1306 else 0) else 0))))) else
        (if a ≤ 413 then
          (if a ≤ 399 then
            (if a ≤ 392 then
              (if a ≤ 389 then (if a ≤ 387 then (if a ≤ 386 then 1296 else 2005) else (if a ≤ 388 then 1289 else 1286)) else 0) else
              (if a ≤ 396 then (if a ≤ 394 then (if a ≤ 393 then 2291 else 1270) else (if a ≤ 395 then 1266 else 0)) else (if a ≤ 398 then (if a ≤ 397 then 1260 else 1257) else 0))) else
            (if a ≤ 406 then
              (if a ≤ 403 then (if a ≤ 401 then (if a ≤ 400 then 0 else 1247) else 0) else (if a ≤ 405 then (if a ≤ 404 then 1238 else 1397) else 596)) else
              (if a ≤ 410 then (if a ≤ 408 then 0 else (if a ≤ 409 then 1223 else 2033)) else (if a ≤ 412 then (if a ≤ 411 then 0 else 1214) else 0)))) else
          (if a ≤ 427 then
            (if a ≤ 420 then
              (if a ≤ 417 then (if a ≤ 415 then (if a ≤ 414 then 1208 else 1205) else (if a ≤ 416 then 0 else 1200)) else (if a ≤ 419 then (if a ≤ 418 then 0 else 1194) else 0)) else
              (if a ≤ 424 then (if a ≤ 422 then (if a ≤ 421 then 1188 else 1185) else (if a ≤ 423 then 2128 else 1180)) else (if a ≤ 426 then (if a ≤ 425 then 1177 else 0) else 1679))) else
            (if a ≤ 434 then
              (if a ≤ 431 then (if a ≤ 429 then (if a ≤ 428 then 1169 else 583) else (if a ≤ 430 then 1617 else 2321)) else (if a ≤ 433 then (if a ≤ 432 then 2315 else 2310) else 2305)) else
              (if a ≤ 437 then (if a ≤ 436 then (if a ≤ 435 then 2299 else 2294) else 2289) else (if a ≤ 439 then (if a ≤ 438 then 2284 else 2278) else 2273)))))))) else
  (if a ≤ 660 then
    (if a ≤ 550 then
      (if a ≤ 495 then
        (if a ≤ 468 then
          (if a ≤ 454 then
            (if a ≤ 447 then
              (if a ≤ 444 then (if a ≤ 442 then (if a ≤ 441 then 2268 else 2263) else (if a ≤ 443 then 2258 else 2253)) else (if a ≤ 446 then (if a ≤ 445 then 2248 else 2243) else 2238)) else
              (if a ≤ 451 then (if a ≤ 449 then (if a ≤ 448 then 2233 else 2228) else (if a ≤ 450 then 2223 else 2218)) else (if a ≤ 453 then (if a ≤ 452 then 2213 else 2208) else 2203))) else
            (if a ≤ 461 then
              (if a ≤ 458 then (if a ≤ 456 then (if a ≤ 455 then 2198 else 2193) else (if a ≤ 457 then 2189 else 2184)) else (if a ≤ 460 then (if a ≤ 459 then 2179 else 2174) else 2170)) else
              (if a ≤ 465 then (if a ≤ 463 then (if a ≤ 462 then 2165 else 2160) else (if a ≤ 464 then 2156 else 2151)) else (if a ≤ 467 then (if a ≤ 466 then 2146 else 2142) else 2137)))) else
          (if a ≤ 482 then
            (if a ≤ 475 then
              (if a ≤ 472 then (if a ≤ 470 then (if a ≤ 469 then 2133 else 2837) else (if a ≤ 471 then 2124 else 2119)) else (if a ≤ 474 then (if a ≤ 473 then 2115 else 2110) else 2106)) else
              (if a ≤ 479 then (if a ≤ 477 then (if a ≤ 476 then 2101 else 2097) else (if a ≤ 478 then 2093 else 2088)) else (if a ≤ 481 then (if a ≤ 480 then 2084 else 2080) else 2075))) else
            (if a ≤ 489 then
              (if a ≤ 486 then (if a ≤ 484 then (if a ≤ 483 then 2071 else 2067) else (if a ≤ 485 then 2062 else 2058)) else (if a ≤ 488 then (if a ≤ 487 then 2054 else 2050) else 2045)) else
              (if a ≤ 492 then (if a ≤ 491 then (if a ≤ 490 then 2041 else 2037) else 2033) else (if a ≤ 494 then (if a ≤ 493 then 2029 else 2025) else 2045))))) else
        (if a ≤ 523 then
          (if a ≤ 509 then
            (if a ≤ 502 then
              (if a ≤ 499 then (if a ≤ 497 then (if a ≤ 496 then 2017 else 2013) else (if a ≤ 498 then 2009 else 2005)) else (if a ≤ 501 then (if a ≤ 500 then 2667 else 1997) else 1993)) else
              (if a ≤ 506 then (if a ≤ 504 then (if a ≤ 503 then 1989 else 1985) else (if a ≤ 505 then 1981 else 2317)) else (if a ≤ 508 then (if a ≤ 507 then 1973 else 1969) else 1965))) else
            (if a ≤ 516 then
              (if a ≤ 513 then (if a ≤ 511 then (if a ≤ 510 then 2789 else 1957) else (if a ≤ 512 then 1954 else 1950)) else (if a ≤ 515 then (if a ≤ 514 then 1946 else 1942) else 1938)) else
              (if a ≤ 520 then (if a ≤ 518 then (if a ≤ 517 then 1935 else 1931) else (if a ≤ 519 then 1927 else 1924)) else (if a ≤ 522 then (if a ≤ 521 then 1920 else 2874) else 1913)))) else
          (if a ≤ 537 then
            (if a ≤ 530 then
              (if a ≤ 527 then (if a ≤ 525 then (if a ≤ 524 then 1909 else 1917) else (if a ≤ 526 then 1902 else 1898)) else (if a ≤ 529 then (if a ≤ 528 then 2021 else 1891) else 1887)) else
              (if a ≤ 534 then (if a ≤ 532 then (if a ≤ 531 then 1884 else 1880) else (if a ≤ 533 then 1877 else 2809)) else (if a ≤ 536 then (if a ≤ 535 then 1870 else 1866) else 1863))) else
            (if a ≤ 544 then
              (if a ≤ 541 then (if a ≤ 539 then (if a ≤ 538 then 1859 else 1856) else (if a ≤ 540 then 2555 else 1849)) else (if a ≤ 543 then (if a ≤ 542 then 1846 else 1842) else 1839)) else
              (if a ≤ 547 then (if a ≤ 546 then (if a ≤ 545 then 1835 else 2511) else 1829) else (if a ≤ 549 then (if a ≤ 548 then 1825 else 1822) else 1819)))))) else
      (if a ≤ 605 then
        (if a ≤ 578 then
          (if a ≤ 564 then
            (if a ≤ 557 then
              (if a ≤ 554 then (if a ≤ 552 then (if a ≤ 551 then 1815 else 2416) else (if a ≤ 553 then 1809 else 1806)) else (if a ≤ 556 then (if a ≤ 555 then 1802 else 1799) else 1796)) else
              (if a ≤ 561 then (if a ≤ 559 then (if a ≤ 558 then 1793 else 1789) else (if a ≤ 560 then 1786 else 2552)) else (if a ≤ 563 then (if a ≤ 562 then 1780 else 1777) else 2365))) else
            (if a ≤ 571 then
              (if a ≤ 568 then (if a ≤ 566 then (if a ≤ 565 then 1770 else 1767) else (if a ≤ 567 then 2514 else 1761)) else (if a ≤ 570 then (if a ≤ 569 then 1758 else 2386) else 1752)) else
              (if a ≤ 575 then (if a ≤ 573 then (if a ≤ 572 then 1749 else 1746) else (if a ≤ 574 then 1743 else 1740)) else (if a ≤ 577 then (if a ≤ 576 then 2479 else 1734) else 3461)))) else
          (if a ≤ 592 then
            (if a ≤ 585 then
              (if a ≤ 582 then (if a ≤ 580 then (if a ≤ 579 then 1728 else 1725) else (if a ≤ 581 then 1722 else 2578)) else (if a ≤ 584 then (if a ≤ 583 then 1716 else 1713) else 2341)) else
              (if a ≤ 589 then (if a ≤ 587 then (if a ≤ 586 then 1707 else 1704) else (if a ≤ 588 then 3402 else 1698)) else (if a ≤ 591 then (if a ≤ 590 then 3390 else 1693) else 1690))) else
            (if a ≤ 599 then
              (if a ≤ 596 then (if a ≤ 594 then (if a ≤ 593 then 1687 else 3368) else (if a ≤ 595 then 2253 else 1678)) else (if a ≤ 598 then (if a ≤ 597 then 1676 else 3345) else 1670)) else
              (if a ≤ 602 then (if a ≤ 601 then (if a ≤ 600 then 2500 else 1664) else 2066) else (if a ≤ 604 then (if a ≤ 603 then 1659 else 1656) else 1688))))) else
        (if a ≤ 633 then
          (if a ≤ 619 then
            (if a ≤ 612 then
              (if a ≤ 609 then (if a ≤ 607 then (if a ≤ 606 then 1745 else 1648) else (if a ≤ 608 then 1645 else 2172)) else (if a ≤ 611 then (if a ≤ 610 then 1640 else 1637) else 2456)) else
              (if a ≤ 616 then (if a ≤ 614 then (if a ≤ 613 then 1632 else 1629) else (if a ≤ 615 then 1627 else 1624)) else (if a ≤ 618 then (if a ≤ 617 then 1621 else 3953) else 1616))) else
            (if a ≤ 626 then
              (if a ≤ 623 then (if a ≤ 621 then (if a ≤ 620 then 3361 else 1611) else (if a ≤ 622 then 1608 else 1606)) else (if a ≤ 625 then (if a ≤ 624 then 3206 else 1600) else 1598)) else
              (if a ≤ 630 then (if a ≤ 628 then (if a ≤ 627 then 2393 else 1593) else (if a ≤ 629 then 1590 else 3175)) else (if a ≤ 632 then (if a ≤ 631 then 1585 else 1583) else 1580)))) else
          (if a ≤ 647 then
            (if a ≤ 640 then
              (if a ≤ 637 then (if a ≤ 635 then (if a ≤ 634 then 1578 else 1575) else (if a ≤ 636 then 2359 else 2076)) else (if a ≤ 639 then (if a ≤ 638 then 1568 else 1565) else 3130)) else
              (if a ≤ 644 then (if a ≤ 642 then (if a ≤ 641 then 1561 else 2337) else (if a ≤ 643 then 1556 else 3106)) else (if a ≤ 646 then (if a ≤ 645 then 1872 else 3096) else 1546))) else
            (if a ≤ 654 then
              (if a ≤ 651 then (if a ≤ 649 then (if a ≤ 648 then 2315 else 1541) else (if a ≤ 650 then 3077 else 2305)) else (if a ≤ 653 then (if a ≤ 652 then 1534 else 1532) else 3059)) else
              (if a ≤ 657 then (if a ≤ 656 then (if a ≤ 655 then 1527 else 1525) else 1523) else (if a ≤ 659 then (if a ≤ 658 then 3040 else 1518) else 3031))))))) else
    (if a ≤ 770 then
      (if a ≤ 715 then
        (if a ≤ 688 then
          (if a ≤ 674 then
            (if a ≤ 667 then
              (if a ≤ 664 then (if a ≤ 662 then (if a ≤ 661 then 1513 else 1511) else (if a ≤ 663 then 2263 else 1507)) else (if a ≤ 666 then (if a ≤ 665 then 3133 else 3004) else 1500)) else
              (if a ≤ 671 then (if a ≤ 669 then (if a ≤ 668 then 1498 else 1495) else (if a ≤ 670 then 2986 else 1491)) else (if a ≤ 673 then (if a ≤ 672 then 2233 else 1486) else 1484))) else
            (if a ≤ 681 then
              (if a ≤ 678 then (if a ≤ 676 then (if a ≤ 675 then 2223 else 2043) else (if a ≤ 677 then 1478 else 2950)) else (if a ≤ 680 then (if a ≤ 679 then 1473 else 3064) else 1469)) else
              (if a ≤ 685 then (if a ≤ 683 then (if a ≤ 682 then 1467 else 1465) else (if a ≤ 684 then 2193 else 1460)) else (if a ≤ 687 then (if a ≤ 686 then 2211 else 1456) else 1454)))) else
          (if a ≤ 702 then
            (if a ≤ 695 then
              (if a ≤ 692 then (if a ≤ 690 then (if a ≤ 689 then 1452 else 3541) else (if a ≤ 691 then 1448 else 1446)) else (if a ≤ 694 then (if a ≤ 693 then 2165 else 1441) else 1439)) else
              (if a ≤ 699 then (if a ≤ 697 then (if a ≤ 696 then 2156 else 1435) else (if a ≤ 698 then 1433 else 1431)) else (if a ≤ 701 then (if a ≤ 700 then 2977 else 1427) else 2137))) else
            (if a ≤ 709 then
              (if a ≤ 706 then (if a ≤ 704 then (if a ≤ 703 then 1423 else 3662) else (if a ≤ 705 then 1419 else 1417)) else (if a ≤ 708 then (if a ≤ 707 then 1415 else 1594) else 1411)) else
              (if a ≤ 712 then (if a ≤ 711 then (if a ≤ 710 then 1409 else 1407) else 1405) else (if a ≤ 714 then (if a ≤ 713 then 1403 else 2802) else 2914))))) else
        (if a ≤ 743 then
          (if a ≤ 729 then
            (if a ≤ 722 then
              (if a ≤ 719 then (if a ≤ 717 then (if a ≤ 716 then 1397 else 1395) else (if a ≤ 718 then 1393 else 1391)) else (if a ≤ 721 then (if a ≤ 720 then 3002 else 1387) else 1386)) else
              (if a ≤ 726 then (if a ≤ 724 then (if a ≤ 723 then 1384 else 1382) else (if a ≤ 725 then 1380 else 2755)) else (if a ≤ 728 then (if a ≤ 727 then 1376 else 2984) else 1372))) else
            (if a ≤ 736 then
              (if a ≤ 733 then (if a ≤ 731 then (if a ≤ 730 then 1370 else 1368) else (if a ≤ 732 then 3643 else 1365)) else (if a ≤ 735 then (if a ≤ 734 then 1363 else 2053) else 2718)) else
              (if a ≤ 740 then (if a ≤ 738 then (if a ≤ 737 then 1357 else 4135) else (if a ≤ 739 then 1354 else 1352)) else (if a ≤ 742 then (if a ≤ 741 then 2025 else 2696) else 1346)))) else
          (if a ≤ 757 then
            (if a ≤ 750 then
              (if a ≤ 747 then (if a ≤ 745 then (if a ≤ 744 then 2689 else 1343) else (if a ≤ 746 then 1341 else 1339)) else (if a ≤ 749 then (if a ≤ 748 then 2797 else 1336) else 1334)) else
              (if a ≤ 754 then (if a ≤ 752 then (if a ≤ 751 then 1332 else 1330) else (if a ≤ 753 then 1329 else 1861)) else (if a ≤ 756 then (if a ≤ 755 then 1325 else 1985) else 1322))) else
            (if a ≤ 764 then
              (if a ≤ 761 then (if a ≤ 759 then (if a ≤ 758 then 1320 else 1636) else (if a ≤ 760 then 2632 else 1315)) else (if a ≤ 763 then (if a ≤ 762 then 4331 else 1311) else 1309)) else
              (if a ≤ 767 then (if a ≤ 766 then (if a ≤ 765 then 1308 else 1306) else 1304) else (if a ≤ 769 then (if a ≤ 768 then 2730 else 1301) else 2598)))))) else
      (if a ≤ 825 then
        (if a ≤ 798 then
          (if a ≤ 784 then
            (if a ≤ 777 then
              (if a ≤ 774 then (if a ≤ 772 then (if a ≤ 771 then 1298 else 1296) else (if a ≤ 773 then 1294 else 1938)) else (if a ≤ 776 then (if a ≤ 775 then 1291 else 1289) else 1549)) else
              (if a ≤ 781 then (if a ≤ 779 then (if a ≤ 778 then 1286 else 1284) else (if a ≤ 780 then 2788 else 1281)) else (if a ≤ 783 then (if a ≤ 782 then 2558 else 1278) else 2552))) else
            (if a ≤ 791 then
              (if a ≤ 788 then (if a ≤ 786 then (if a ≤ 785 then 1274 else 1909) else (if a ≤ 787 then 1271 else 1270)) else (if a ≤ 790 then (if a ≤ 789 then 1268 else 1266) else 1265)) else
              (if a ≤ 795 then (if a ≤ 793 then (if a ≤ 792 then 2526 else 1262) else (if a ≤ 794 then 1260 else 1258)) else (if a ≤ 797 then (if a ≤ 796 then 1257 else 1255) else 2507)))) else
          (if a ≤ 812 then
            (if a ≤ 805 then
              (if a ≤ 802 then (if a ≤ 800 then (if a ≤ 799 then 1252 else 2500) else (if a ≤ 801 then 1249 else 1247)) else (if a ≤ 804 then (if a ≤ 803 then 1246 else 4928) else 1243)) else
              (if a ≤ 809 then (if a ≤ 807 then (if a ≤ 806 then 2482 else 1240) else (if a ≤ 808 then 1238 else 1237)) else (if a ≤ 811 then (if a ≤ 810 then 1235 else 1234) else 1868))) else
            (if a ≤ 819 then
              (if a ≤ 816 then (if a ≤ 814 then (if a ≤ 813 then 1231 else 2458) else (if a ≤ 815 then 1227 else 2451)) else (if a ≤ 818 then (if a ≤ 817 then 1224 else 1223) else 1222)) else
              (if a ≤ 822 then (if a ≤ 821 then (if a ≤ 820 then 1220 else 1219) else 4015) else (if a ≤ 824 then (if a ≤ 823 then 1216 else 1214) else 1819))))) else
        (if a ≤ 853 then
          (if a ≤ 839 then
            (if a ≤ 832 then
              (if a ≤ 829 then (if a ≤ 827 then (if a ≤ 826 then 2422 else 1210) else (if a ≤ 828 then 1208 else 1207)) else (if a ≤ 831 then (if a ≤ 830 then 1205 else 1204) else 2404)) else
              (if a ≤ 836 then (if a ≤ 834 then (if a ≤ 833 then 1249 else 1200) else (if a ≤ 835 then 1198 else 2393)) else (if a ≤ 838 then (if a ≤ 837 then 1195 else 1194) else 1192))) else
            (if a ≤ 846 then
              (if a ≤ 843 then (if a ≤ 841 then (if a ≤ 840 then 2381 else 1190) else (if a ≤ 842 then 1188 else 1187)) else (if a ≤ 845 then (if a ≤ 844 then 1185 else 1184) else 1183)) else
              (if a ≤ 850 then (if a ≤ 848 then (if a ≤ 847 then 1181 else 1180) else (if a ≤ 849 then 1178 else 1177)) else (if a ≤ 852 then (if a ≤ 851 then 1176 else 4650) else 1173)))) else
          (if a ≤ 867 then
            (if a ≤ 860 then
              (if a ≤ 857 then (if a ≤ 855 then (if a ≤ 854 then 1171 else 1170) else (if a ≤ 856 then 1169 else 1167)) else (if a ≤ 859 then (if a ≤ 858 then 1749 else 1165) else 1163)) else
              (if a ≤ 864 then (if a ≤ 862 then (if a ≤ 861 then 1743 else 1161) else (if a ≤ 863 then 1159 else 1158)) else (if a ≤ 866 then (if a ≤ 865 then 1157 else 1155) else 1154))) else
            (if a ≤ 874 then
              (if a ≤ 871 then (if a ≤ 869 then (if a ≤ 868 then 1153 else 1151) else (if a ≤ 870 then 1150 else 1149)) else (if a ≤ 873 then (if a ≤ 872 then 1147 else 1146) else 1145)) else
              (if a ≤ 877 then (if a ≤ 876 then (if a ≤ 875 then 1143 else 1142) else 1141) else (if a ≤ 879 then (if a ≤ 878 then 1139 else 1138) else 1137)))))))))
private theorem cert861 : BlockCertificate 861 880 1000000 weight861 := by decide +kernel
private theorem range861 : CheckedRange 861 880 := checked_range_of_weights weight861 cert861

theorem window_841_880 : CheckedRange 841 880 :=
  (adjacent_ranges range841 range861)

end Erdos542Packing
