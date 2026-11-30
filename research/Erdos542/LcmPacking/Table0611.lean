module
public import Blocks

public section
namespace Erdos542Packing
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def weight611 (a : ℕ) : ℕ :=
  (if a ≤ 313 then
  (if a ≤ 156 then
    (if a ≤ 78 then
      (if a ≤ 39 then
        0 else
        (if a ≤ 59 then
          (if a ≤ 49 then
            0 else
            (if a ≤ 54 then
              0 else
              (if a ≤ 57 then 0 else (if a ≤ 58 then 0 else 1252)))) else
          (if a ≤ 69 then
            (if a ≤ 64 then
              (if a ≤ 62 then (if a ≤ 61 then (if a ≤ 60 then 0 else 1210) else 0) else 0) else
              0) else
            (if a ≤ 74 then
              (if a ≤ 72 then 0 else (if a ≤ 73 then 0 else 2339)) else
              0)))) else
      (if a ≤ 117 then
        (if a ≤ 98 then
          (if a ≤ 88 then
            0 else
            (if a ≤ 93 then
              (if a ≤ 91 then (if a ≤ 90 then (if a ≤ 89 then 2435 else 0) else 0) else 0) else
              0)) else
          0) else
        (if a ≤ 137 then
          (if a ≤ 127 then
            (if a ≤ 122 then
              0 else
              (if a ≤ 125 then 0 else (if a ≤ 126 then 0 else 1313))) else
            (if a ≤ 132 then
              (if a ≤ 130 then (if a ≤ 129 then 0 else 428) else (if a ≤ 131 then 1273 else 0)) else
              (if a ≤ 135 then 0 else (if a ≤ 136 then 0 else 1217)))) else
          (if a ≤ 147 then
            (if a ≤ 142 then
              (if a ≤ 140 then (if a ≤ 139 then (if a ≤ 138 then 0 else 1200) else 0) else (if a ≤ 141 then 1183 else 1040)) else
              0) else
            (if a ≤ 152 then
              (if a ≤ 150 then (if a ≤ 149 then (if a ≤ 148 then 0 else 1119) else 0) else (if a ≤ 151 then 1104 else 0)) else
              (if a ≤ 154 then 0 else (if a ≤ 155 then 630 else 0))))))) else
    (if a ≤ 235 then
      (if a ≤ 196 then
        (if a ≤ 176 then
          (if a ≤ 166 then
            (if a ≤ 161 then
              (if a ≤ 159 then (if a ≤ 158 then (if a ≤ 157 then 1062 else 935) else 1049) else 0) else
              (if a ≤ 164 then (if a ≤ 163 then (if a ≤ 162 then 0 else 1023) else 756) else 0)) else
            (if a ≤ 171 then
              (if a ≤ 169 then (if a ≤ 168 then (if a ≤ 167 then 999 else 0) else 0) else 0) else
              (if a ≤ 174 then (if a ≤ 173 then (if a ≤ 172 then 0 else 964) else 2015) else 0))) else
          (if a ≤ 186 then
            (if a ≤ 181 then
              (if a ≤ 179 then (if a ≤ 178 then (if a ≤ 177 then 942 else 0) else 932) else (if a ≤ 180 then 0 else 921)) else
              (if a ≤ 184 then (if a ≤ 183 then (if a ≤ 182 then 0 else 911) else 0) else (if a ≤ 185 then 901 else 0))) else
            (if a ≤ 191 then
              (if a ≤ 189 then (if a ≤ 188 then (if a ≤ 187 then 60 else 0) else 0) else (if a ≤ 190 then 0 else 873)) else
              (if a ≤ 194 then (if a ≤ 193 then (if a ≤ 192 then 0 else 864) else 2234) else 0)))) else
        (if a ≤ 216 then
          (if a ≤ 206 then
            (if a ≤ 201 then
              (if a ≤ 199 then (if a ≤ 198 then (if a ≤ 197 then 847 else 0) else 838) else (if a ≤ 200 then 0 else 688)) else
              (if a ≤ 204 then (if a ≤ 203 then (if a ≤ 202 then 2146 else 822) else 1226) else (if a ≤ 205 then 0 else 2428))) else
            (if a ≤ 211 then
              (if a ≤ 209 then (if a ≤ 208 then (if a ≤ 207 then 0 else 2404) else 1501) else (if a ≤ 210 then 1191 else 2370)) else
              (if a ≤ 214 then (if a ≤ 213 then (if a ≤ 212 then 2359 else 0) else 2337) else (if a ≤ 215 then 0 else 1158)))) else
          (if a ≤ 226 then
            (if a ≤ 221 then
              (if a ≤ 219 then (if a ≤ 218 then (if a ≤ 217 then 0 else 2294) else 0) else 0) else
              (if a ≤ 224 then (if a ≤ 223 then (if a ≤ 222 then 1127 else 2243) else 2233) else (if a ≤ 225 then 139 else 2213))) else
            (if a ≤ 231 then
              (if a ≤ 229 then (if a ≤ 228 then (if a ≤ 227 then 2203 else 1097) else 2184) else (if a ≤ 230 then 0 else 1083)) else
              (if a ≤ 233 then (if a ≤ 232 then 2156 else 2146) else (if a ≤ 234 then 1069 else 0)))))) else
      (if a ≤ 274 then
        (if a ≤ 255 then
          (if a ≤ 245 then
            (if a ≤ 240 then
              (if a ≤ 238 then (if a ≤ 237 then (if a ≤ 236 then 2119 else 1990) else 1016) else (if a ≤ 239 then 2093 else 0)) else
              (if a ≤ 243 then (if a ≤ 242 then (if a ≤ 241 then 2075 else 0) else 1029) else (if a ≤ 244 then 2050 else 987))) else
            (if a ≤ 250 then
              (if a ≤ 248 then (if a ≤ 247 then (if a ≤ 246 then 3127 else 2025) else 2017) else (if a ≤ 249 then 0 else 1135)) else
              (if a ≤ 253 then (if a ≤ 252 then (if a ≤ 251 then 1993 else 918) else 0) else (if a ≤ 254 then 1969 else 0)))) else
          (if a ≤ 265 then
            (if a ≤ 260 then
              (if a ≤ 258 then (if a ≤ 257 then (if a ≤ 256 then 1954 else 1946) else 0) else (if a ≤ 259 then 1931 else 1924)) else
              (if a ≤ 263 then (if a ≤ 262 then (if a ≤ 261 then 1916 else 1909) else 1902) else (if a ≤ 264 then 0 else 1887))) else
            (if a ≤ 270 then
              (if a ≤ 268 then (if a ≤ 267 then 0 else 1866) else (if a ≤ 269 then 1859 else 0)) else
              (if a ≤ 272 then (if a ≤ 271 then 1846 else 0) else (if a ≤ 273 then 983 else 1825))))) else
        (if a ≤ 294 then
          (if a ≤ 284 then
            (if a ≤ 279 then
              (if a ≤ 277 then (if a ≤ 276 then (if a ≤ 275 then 1819 else 0) else 1806) else (if a ≤ 278 then 1799 else 0)) else
              (if a ≤ 282 then (if a ≤ 281 then (if a ≤ 280 then 0 else 1780) else 887) else (if a ≤ 283 then 1767 else 1761))) else
            (if a ≤ 289 then
              (if a ≤ 287 then 0 else (if a ≤ 288 then 1017 else 0)) else
              (if a ≤ 292 then (if a ≤ 291 then (if a ≤ 290 then 2874 else 1719) else 1713) else (if a ≤ 293 then 1707 else 0)))) else
          (if a ≤ 304 then
            (if a ≤ 299 then
              (if a ≤ 297 then (if a ≤ 296 then (if a ≤ 295 then 1695 else 1690) else 0) else (if a ≤ 298 then 1678 else 0)) else
              (if a ≤ 302 then (if a ≤ 301 then 0 else 1656) else (if a ≤ 303 then 1651 else 0))) else
            (if a ≤ 309 then
              (if a ≤ 307 then (if a ≤ 306 then (if a ≤ 305 then 1640 else 3268) else 3258) else (if a ≤ 308 then 3247 else 3237)) else
              (if a ≤ 311 then (if a ≤ 310 then 3226 else 3216) else (if a ≤ 312 then 3206 else 3195)))))))) else
  (if a ≤ 470 then
    (if a ≤ 392 then
      (if a ≤ 353 then
        (if a ≤ 333 then
          (if a ≤ 323 then
            (if a ≤ 318 then
              (if a ≤ 316 then (if a ≤ 315 then (if a ≤ 314 then 3185 else 3175) else 3165) else (if a ≤ 317 then 3155 else 3145)) else
              (if a ≤ 321 then (if a ≤ 320 then (if a ≤ 319 then 3135 else 3125) else 3116) else (if a ≤ 322 then 3106 else 3096))) else
            (if a ≤ 328 then
              (if a ≤ 326 then (if a ≤ 325 then (if a ≤ 324 then 3087 else 3077) else 3068) else (if a ≤ 327 then 3059 else 3049)) else
              (if a ≤ 331 then (if a ≤ 330 then (if a ≤ 329 then 3040 else 3031) else 3022) else (if a ≤ 332 then 3013 else 3004)))) else
          (if a ≤ 343 then
            (if a ≤ 338 then
              (if a ≤ 336 then (if a ≤ 335 then (if a ≤ 334 then 2995 else 2986) else 2977) else (if a ≤ 337 then 2968 else 2959)) else
              (if a ≤ 341 then (if a ≤ 340 then (if a ≤ 339 then 2950 else 2942) else 2933) else (if a ≤ 342 then 3371 else 2916))) else
            (if a ≤ 348 then
              (if a ≤ 346 then (if a ≤ 345 then (if a ≤ 344 then 2907 else 2899) else 2891) else (if a ≤ 347 then 2882 else 2874)) else
              (if a ≤ 351 then (if a ≤ 350 then (if a ≤ 349 then 2866 else 2858) else 2850) else (if a ≤ 352 then 2841 else 2833))))) else
        (if a ≤ 373 then
          (if a ≤ 363 then
            (if a ≤ 358 then
              (if a ≤ 356 then (if a ≤ 355 then (if a ≤ 354 then 2825 else 2817) else 2809) else (if a ≤ 357 then 2802 else 2794)) else
              (if a ≤ 361 then (if a ≤ 360 then (if a ≤ 359 then 2786 else 2778) else 2771) else (if a ≤ 362 then 2763 else 2755))) else
            (if a ≤ 368 then
              (if a ≤ 366 then (if a ≤ 365 then (if a ≤ 364 then 2748 else 2740) else 2733) else (if a ≤ 367 then 2725 else 2718)) else
              (if a ≤ 371 then (if a ≤ 370 then (if a ≤ 369 then 2711 else 2703) else 2696) else (if a ≤ 372 then 4573 else 2681)))) else
          (if a ≤ 383 then
            (if a ≤ 378 then
              (if a ≤ 376 then (if a ≤ 375 then (if a ≤ 374 then 2674 else 2699) else 2660) else (if a ≤ 377 then 2653 else 3969)) else
              (if a ≤ 381 then (if a ≤ 380 then (if a ≤ 379 then 2639 else 2632) else 2625) else (if a ≤ 382 then 2618 else 2611))) else
            (if a ≤ 388 then
              (if a ≤ 386 then (if a ≤ 385 then (if a ≤ 384 then 3907 else 2598) else 2591) else (if a ≤ 387 then 2584 else 2578)) else
              (if a ≤ 390 then (if a ≤ 389 then 2571 else 3419) else (if a ≤ 391 then 2558 else 3795)))))) else
      (if a ≤ 431 then
        (if a ≤ 412 then
          (if a ≤ 402 then
            (if a ≤ 397 then
              (if a ≤ 395 then (if a ≤ 394 then (if a ≤ 393 then 2545 else 2539) else 2532) else (if a ≤ 396 then 3599 else 2519)) else
              (if a ≤ 400 then (if a ≤ 399 then (if a ≤ 398 then 2513 else 3750) else 2500) else (if a ≤ 401 then 2494 else 3732))) else
            (if a ≤ 407 then
              (if a ≤ 405 then (if a ≤ 404 then (if a ≤ 403 then 2482 else 2476) else 3381) else (if a ≤ 406 then 2464 else 2458)) else
              (if a ≤ 410 then (if a ≤ 409 then (if a ≤ 408 then 3677 else 2445) else 4879) else (if a ≤ 411 then 2434 else 2428)))) else
          (if a ≤ 422 then
            (if a ≤ 417 then
              (if a ≤ 415 then (if a ≤ 414 then (if a ≤ 413 then 2422 else 4831) else 2410) else (if a ≤ 416 then 2404 else 2399)) else
              (if a ≤ 420 then (if a ≤ 419 then (if a ≤ 418 then 3284 else 2387) else 3572) else (if a ≤ 421 then 2376 else 2370))) else
            (if a ≤ 427 then
              (if a ≤ 425 then (if a ≤ 424 then (if a ≤ 423 then 2365 else 2359) else 3222) else (if a ≤ 426 then 4695 else 2342)) else
              (if a ≤ 429 then (if a ≤ 428 then 2337 else 3497) else (if a ≤ 430 then 4652 else 2321))))) else
        (if a ≤ 451 then
          (if a ≤ 441 then
            (if a ≤ 436 then
              (if a ≤ 434 then (if a ≤ 433 then (if a ≤ 432 then 3473 else 2310) else 4609) else (if a ≤ 435 then 2299 else 2294)) else
              (if a ≤ 439 then (if a ≤ 438 then (if a ≤ 437 then 2289 else 5578) else 2278) else (if a ≤ 440 then 4546 else 2999))) else
            (if a ≤ 446 then
              (if a ≤ 444 then (if a ≤ 443 then (if a ≤ 442 then 4525 else 2258) else 3379) else (if a ≤ 445 then 2248 else 2243)) else
              (if a ≤ 449 then (if a ≤ 448 then (if a ≤ 447 then 2238 else 2233) else 2228) else (if a ≤ 450 then 4307 else 2218)))) else
          (if a ≤ 461 then
            (if a ≤ 456 then
              (if a ≤ 454 then (if a ≤ 453 then (if a ≤ 452 then 2213 else 2208) else 2203) else (if a ≤ 455 then 4512 else 3290)) else
              (if a ≤ 459 then (if a ≤ 458 then (if a ≤ 457 then 2189 else 2184) else 3268) else (if a ≤ 460 then 4348 else 2170))) else
            (if a ≤ 466 then
              (if a ≤ 464 then (if a ≤ 463 then (if a ≤ 462 then 3247 else 2160) else 2156) else (if a ≤ 465 then 2597 else 2146)) else
              (if a ≤ 468 then (if a ≤ 467 then 2142 else 3206) else (if a ≤ 469 then 2133 else 4915))))))) else
    (if a ≤ 548 then
      (if a ≤ 509 then
        (if a ≤ 490 then
          (if a ≤ 480 then
            (if a ≤ 475 then
              (if a ≤ 473 then (if a ≤ 472 then (if a ≤ 471 then 2124 else 2119) else 2115) else (if a ≤ 474 then 2231 else 4335)) else
              (if a ≤ 478 then (if a ≤ 477 then (if a ≤ 476 then 3187 else 2097) else 2093) else (if a ≤ 479 then 2088 else 4167))) else
            (if a ≤ 485 then
              (if a ≤ 483 then (if a ≤ 482 then (if a ≤ 481 then 2080 else 2075) else 3106) else (if a ≤ 484 then 4133 else 2062)) else
              (if a ≤ 488 then (if a ≤ 487 then (if a ≤ 486 then 3087 else 2054) else 2050) else (if a ≤ 489 then 2045 else 3096)))) else
          (if a ≤ 500 then
            (if a ≤ 495 then
              (if a ≤ 493 then (if a ≤ 492 then (if a ≤ 491 then 2037 else 2294) else 2029) else (if a ≤ 494 then 2025 else 3031)) else
              (if a ≤ 498 then (if a ≤ 497 then (if a ≤ 496 then 2017 else 2013) else 4906) else (if a ≤ 499 then 2005 else 4167))) else
            (if a ≤ 505 then
              (if a ≤ 503 then (if a ≤ 502 then (if a ≤ 501 then 1997 else 1993) else 1989) else (if a ≤ 504 then 3051 else 1981)) else
              (if a ≤ 507 then (if a ≤ 506 then 3953 else 2959) else (if a ≤ 508 then 1969 else 1965))))) else
        (if a ≤ 529 then
          (if a ≤ 519 then
            (if a ≤ 514 then
              (if a ≤ 512 then (if a ≤ 511 then (if a ≤ 510 then 3922 else 1957) else 1954) else (if a ≤ 513 then 2478 else 1946)) else
              (if a ≤ 517 then (if a ≤ 516 then (if a ≤ 515 then 1942 else 5168) else 1935) else (if a ≤ 518 then 1931 else 1927))) else
            (if a ≤ 524 then
              (if a ≤ 522 then (if a ≤ 521 then (if a ≤ 520 then 1924 else 1920) else 1916) else (if a ≤ 523 then 1913 else 1909)) else
              (if a ≤ 527 then (if a ≤ 526 then (if a ≤ 525 then 2858 else 1902) else 1898) else (if a ≤ 528 then 3978 else 1891)))) else
          (if a ≤ 539 then
            (if a ≤ 534 then
              (if a ≤ 532 then (if a ≤ 531 then (if a ≤ 530 then 1887 else 1884) else 3770) else (if a ≤ 533 then 1877 else 3746)) else
              (if a ≤ 537 then (if a ≤ 536 then (if a ≤ 535 then 1870 else 1866) else 1863) else (if a ≤ 538 then 1859 else 2814))) else
            (if a ≤ 544 then
              (if a ≤ 542 then (if a ≤ 541 then (if a ≤ 540 then 4028 else 1849) else 1846) else (if a ≤ 543 then 1842 else 3677)) else
              (if a ≤ 546 then (if a ≤ 545 then 1835 else 2748) else (if a ≤ 547 then 1829 else 1825)))))) else
      (if a ≤ 587 then
        (if a ≤ 568 then
          (if a ≤ 558 then
            (if a ≤ 553 then
              (if a ≤ 551 then (if a ≤ 550 then (if a ≤ 549 then 1822 else 1819) else 1815) else (if a ≤ 552 then 3805 else 1809)) else
              (if a ≤ 556 then (if a ≤ 555 then (if a ≤ 554 then 1806 else 1802) else 1799) else (if a ≤ 557 then 1796 else 3585))) else
            (if a ≤ 563 then
              (if a ≤ 561 then (if a ≤ 560 then (if a ≤ 559 then 1789 else 3572) else 2615) else (if a ≤ 562 then 1780 else 1777)) else
              (if a ≤ 566 then (if a ≤ 565 then (if a ≤ 564 then 2660 else 1770) else 1767) else (if a ≤ 567 then 1764 else 1761)))) else
          (if a ≤ 578 then
            (if a ≤ 573 then
              (if a ≤ 571 then (if a ≤ 570 then (if a ≤ 569 then 1758 else 3561) else 1752) else (if a ≤ 572 then 3497 else 1746)) else
              (if a ≤ 576 then (if a ≤ 575 then (if a ≤ 574 then 3485 else 1740) else 2456) else (if a ≤ 577 then 1734 else 3461))) else
            (if a ≤ 583 then
              (if a ≤ 581 then (if a ≤ 580 then (if a ≤ 579 then 1728 else 1725) else 1722) else (if a ≤ 582 then 1719 else 1716)) else
              (if a ≤ 585 then (if a ≤ 584 then 1713 else 1710) else (if a ≤ 586 then 1707 else 1704))))) else
        (if a ≤ 607 then
          (if a ≤ 597 then
            (if a ≤ 592 then
              (if a ≤ 590 then (if a ≤ 589 then (if a ≤ 588 then 3805 else 1698) else 1695) else (if a ≤ 591 then 1693 else 1690)) else
              (if a ≤ 595 then (if a ≤ 594 then (if a ≤ 593 then 1687 else 3473) else 1681) else (if a ≤ 596 then 1678 else 1676))) else
            (if a ≤ 602 then
              (if a ≤ 600 then (if a ≤ 599 then (if a ≤ 598 then 3345 else 1670) else 3334) else (if a ≤ 601 then 1664 else 4043)) else
              (if a ≤ 605 then (if a ≤ 604 then (if a ≤ 603 then 1659 else 1656) else 1653) else (if a ≤ 606 then 1651 else 1648)))) else
          (if a ≤ 617 then
            (if a ≤ 612 then
              (if a ≤ 610 then (if a ≤ 609 then (if a ≤ 608 then 3290 else 1643) else 1640) else (if a ≤ 611 then 1637 else 1634)) else
              (if a ≤ 615 then (if a ≤ 614 then (if a ≤ 613 then 1632 else 1629) else 1627) else (if a ≤ 616 then 1624 else 1621))) else
            (if a ≤ 622 then
              (if a ≤ 620 then (if a ≤ 619 then (if a ≤ 618 then 1619 else 1616) else 1613) else (if a ≤ 621 then 1611 else 1608)) else
              (if a ≤ 624 then (if a ≤ 623 then 1606 else 1603) else (if a ≤ 625 then 1600 else 1598)))))))))
private theorem cert611 : BlockCertificate 611 626 1000000 weight611 := by decide +kernel
private theorem range611 : CheckedRange 611 626 := checked_range_of_weights weight611 cert611

private def weight627 (a : ℕ) : ℕ :=
  (if a ≤ 321 then
  (if a ≤ 160 then
    (if a ≤ 80 then
      (if a ≤ 40 then
        0 else
        (if a ≤ 60 then
          (if a ≤ 50 then
            0 else
            (if a ≤ 55 then
              0 else
              (if a ≤ 58 then 0 else (if a ≤ 59 then 1252 else 0)))) else
          (if a ≤ 70 then
            (if a ≤ 65 then
              (if a ≤ 63 then (if a ≤ 62 then (if a ≤ 61 then 1210 else 0) else 0) else 0) else
              0) else
            0))) else
      (if a ≤ 120 then
        (if a ≤ 100 then
          (if a ≤ 90 then
            (if a ≤ 85 then
              0 else
              (if a ≤ 88 then (if a ≤ 87 then (if a ≤ 86 then 0 else 534) else 0) else 0)) else
            (if a ≤ 95 then
              (if a ≤ 93 then (if a ≤ 92 then 0 else 1590) else 0) else
              0)) else
          (if a ≤ 110 then
            (if a ≤ 105 then
              (if a ≤ 103 then (if a ≤ 102 then (if a ≤ 101 then 2146 else 0) else 0) else 0) else
              0) else
            0)) else
        (if a ≤ 140 then
          (if a ≤ 130 then
            (if a ≤ 125 then
              0 else
              (if a ≤ 128 then (if a ≤ 127 then (if a ≤ 126 then 0 else 1313) else 0) else 0)) else
            (if a ≤ 135 then
              (if a ≤ 133 then (if a ≤ 132 then (if a ≤ 131 then 1273 else 0) else 0) else 0) else
              (if a ≤ 138 then (if a ≤ 137 then (if a ≤ 136 then 0 else 1217) else 0) else (if a ≤ 139 then 1200 else 0)))) else
          (if a ≤ 150 then
            (if a ≤ 145 then
              (if a ≤ 143 then (if a ≤ 142 then (if a ≤ 141 then 1183 else 0) else 0) else (if a ≤ 144 then 0 else 2316)) else
              (if a ≤ 148 then 0 else (if a ≤ 149 then 1119 else 0))) else
            (if a ≤ 155 then
              (if a ≤ 153 then (if a ≤ 152 then (if a ≤ 151 then 1104 else 0) else 0) else 0) else
              (if a ≤ 158 then (if a ≤ 157 then (if a ≤ 156 then 0 else 1062) else 935) else (if a ≤ 159 then 1049 else 0))))))) else
    (if a ≤ 241 then
      (if a ≤ 201 then
        (if a ≤ 181 then
          (if a ≤ 171 then
            (if a ≤ 166 then
              (if a ≤ 163 then (if a ≤ 162 then (if a ≤ 161 then 369 else 0) else 1023) else (if a ≤ 165 then (if a ≤ 164 then 1017 else 85) else 890)) else
              (if a ≤ 169 then (if a ≤ 168 then (if a ≤ 167 then 999 else 0) else 0) else 0)) else
            (if a ≤ 176 then
              (if a ≤ 174 then (if a ≤ 173 then (if a ≤ 172 then 721 else 964) else 0) else (if a ≤ 175 then 135 else 0)) else
              (if a ≤ 179 then (if a ≤ 178 then (if a ≤ 177 then 942 else 0) else 932) else (if a ≤ 180 then 0 else 921)))) else
          (if a ≤ 191 then
            (if a ≤ 186 then
              (if a ≤ 184 then (if a ≤ 183 then (if a ≤ 182 then 0 else 911) else 0) else 0) else
              (if a ≤ 189 then 0 else (if a ≤ 190 then 0 else 873))) else
            (if a ≤ 196 then
              (if a ≤ 194 then (if a ≤ 193 then (if a ≤ 192 then 0 else 864) else 2234) else (if a ≤ 195 then 0 else 851)) else
              (if a ≤ 199 then (if a ≤ 198 then (if a ≤ 197 then 847 else 0) else 838) else (if a ≤ 200 then 0 else 688))))) else
        (if a ≤ 221 then
          (if a ≤ 211 then
            (if a ≤ 206 then
              (if a ≤ 204 then (if a ≤ 203 then (if a ≤ 202 then 0 else 822) else 0) else (if a ≤ 205 then 0 else 810)) else
              (if a ≤ 209 then (if a ≤ 208 then 0 else 798) else (if a ≤ 210 then 1191 else 2370))) else
            (if a ≤ 216 then
              (if a ≤ 214 then (if a ≤ 213 then (if a ≤ 212 then 2359 else 0) else 2337) else (if a ≤ 215 then 0 else 1158)) else
              (if a ≤ 219 then (if a ≤ 218 then (if a ≤ 217 then 2305 else 2294) else 2153) else (if a ≤ 220 then 0 else 2263)))) else
          (if a ≤ 231 then
            (if a ≤ 226 then
              (if a ≤ 224 then (if a ≤ 223 then (if a ≤ 222 then 0 else 2243) else 0) else (if a ≤ 225 then 0 else 2213)) else
              (if a ≤ 229 then (if a ≤ 228 then (if a ≤ 227 then 2203 else 0) else 2184) else (if a ≤ 230 then 222 else 1083))) else
            (if a ≤ 236 then
              (if a ≤ 234 then (if a ≤ 233 then (if a ≤ 232 then 2156 else 2146) else 0) else (if a ≤ 235 then 0 else 2119)) else
              (if a ≤ 239 then (if a ≤ 238 then 0 else 2093) else (if a ≤ 240 then 1042 else 2075)))))) else
      (if a ≤ 281 then
        (if a ≤ 261 then
          (if a ≤ 251 then
            (if a ≤ 246 then
              (if a ≤ 244 then (if a ≤ 243 then (if a ≤ 242 then 0 else 1029) else 2050) else (if a ≤ 245 then 0 else 3127)) else
              (if a ≤ 249 then (if a ≤ 248 then (if a ≤ 247 then 1702 else 2017) else 0) else (if a ≤ 250 then 0 else 1993))) else
            (if a ≤ 256 then
              (if a ≤ 254 then (if a ≤ 253 then 0 else 1969) else (if a ≤ 255 then 0 else 1954)) else
              (if a ≤ 259 then (if a ≤ 258 then (if a ≤ 257 then 1946 else 2982) else 1931) else (if a ≤ 260 then 268 else 0)))) else
          (if a ≤ 271 then
            (if a ≤ 266 then
              (if a ≤ 264 then (if a ≤ 263 then (if a ≤ 262 then 1909 else 1902) else 0) else (if a ≤ 265 then 1887 else 2162)) else
              (if a ≤ 269 then (if a ≤ 268 then (if a ≤ 267 then 0 else 1866) else 1859) else (if a ≤ 270 then 0 else 1846))) else
            (if a ≤ 276 then
              (if a ≤ 274 then (if a ≤ 273 then 0 else 1825) else (if a ≤ 275 then 0 else 1309)) else
              (if a ≤ 279 then (if a ≤ 278 then (if a ≤ 277 then 1806 else 1799) else 0) else (if a ≤ 280 then 0 else 1780))))) else
        (if a ≤ 301 then
          (if a ≤ 291 then
            (if a ≤ 286 then
              (if a ≤ 284 then (if a ≤ 283 then (if a ≤ 282 then 0 else 1767) else 1761) else (if a ≤ 285 then 0 else 1169)) else
              (if a ≤ 289 then (if a ≤ 288 then (if a ≤ 287 then 0 else 1737) else 0) else (if a ≤ 290 then 1725 else 0))) else
            (if a ≤ 296 then
              (if a ≤ 294 then (if a ≤ 293 then (if a ≤ 292 then 1713 else 1707) else 2497) else (if a ≤ 295 then 1695 else 1690)) else
              (if a ≤ 299 then (if a ≤ 298 then (if a ≤ 297 then 0 else 1678) else 0) else (if a ≤ 300 then 1000 else 1662)))) else
          (if a ≤ 311 then
            (if a ≤ 306 then
              (if a ≤ 304 then (if a ≤ 303 then (if a ≤ 302 then 1656 else 0) else 1645) else (if a ≤ 305 then 1640 else 2612)) else
              (if a ≤ 309 then (if a ≤ 308 then (if a ≤ 307 then 1629 else 1624) else 2913) else (if a ≤ 310 then 1613 else 1608))) else
            (if a ≤ 316 then
              (if a ≤ 314 then (if a ≤ 313 then (if a ≤ 312 then 0 else 1598) else 3185) else (if a ≤ 315 then 3175 else 3165)) else
              (if a ≤ 319 then (if a ≤ 318 then (if a ≤ 317 then 3155 else 3145) else 3135) else (if a ≤ 320 then 3125 else 3116)))))))) else
  (if a ≤ 482 then
    (if a ≤ 402 then
      (if a ≤ 362 then
        (if a ≤ 342 then
          (if a ≤ 332 then
            (if a ≤ 327 then
              (if a ≤ 324 then (if a ≤ 323 then (if a ≤ 322 then 3106 else 3096) else 3087) else (if a ≤ 326 then (if a ≤ 325 then 3077 else 3068) else 3059)) else
              (if a ≤ 330 then (if a ≤ 329 then (if a ≤ 328 then 3049 else 3040) else 3031) else (if a ≤ 331 then 3022 else 3013))) else
            (if a ≤ 337 then
              (if a ≤ 335 then (if a ≤ 334 then (if a ≤ 333 then 3004 else 2995) else 2986) else (if a ≤ 336 then 2977 else 2968)) else
              (if a ≤ 340 then (if a ≤ 339 then (if a ≤ 338 then 2959 else 2950) else 2942) else (if a ≤ 341 then 2933 else 3899)))) else
          (if a ≤ 352 then
            (if a ≤ 347 then
              (if a ≤ 345 then (if a ≤ 344 then (if a ≤ 343 then 2916 else 2907) else 2899) else (if a ≤ 346 then 2891 else 2882)) else
              (if a ≤ 350 then (if a ≤ 349 then (if a ≤ 348 then 2874 else 2866) else 2858) else (if a ≤ 351 then 2850 else 2841))) else
            (if a ≤ 357 then
              (if a ≤ 355 then (if a ≤ 354 then (if a ≤ 353 then 2833 else 2825) else 2817) else (if a ≤ 356 then 2809 else 2802)) else
              (if a ≤ 360 then (if a ≤ 359 then (if a ≤ 358 then 2794 else 2786) else 2778) else (if a ≤ 361 then 2771 else 2763))))) else
        (if a ≤ 382 then
          (if a ≤ 372 then
            (if a ≤ 367 then
              (if a ≤ 365 then (if a ≤ 364 then (if a ≤ 363 then 2755 else 2748) else 2740) else (if a ≤ 366 then 2733 else 2725)) else
              (if a ≤ 370 then (if a ≤ 369 then (if a ≤ 368 then 2718 else 2711) else 5943) else (if a ≤ 371 then 2696 else 2689))) else
            (if a ≤ 377 then
              (if a ≤ 375 then (if a ≤ 374 then (if a ≤ 373 then 2681 else 3544) else 2667) else (if a ≤ 376 then 2660 else 2653)) else
              (if a ≤ 380 then (if a ≤ 379 then (if a ≤ 378 then 3969 else 2639) else 2632) else (if a ≤ 381 then 2625 else 2618)))) else
          (if a ≤ 392 then
            (if a ≤ 387 then
              (if a ≤ 385 then (if a ≤ 384 then (if a ≤ 383 then 2611 else 3907) else 2598) else (if a ≤ 386 then 2591 else 2584)) else
              (if a ≤ 390 then (if a ≤ 389 then (if a ≤ 388 then 2578 else 2571) else 3419) else (if a ≤ 391 then 2558 else 2552))) else
            (if a ≤ 397 then
              (if a ≤ 395 then (if a ≤ 394 then (if a ≤ 393 then 2545 else 2539) else 2532) else (if a ≤ 396 then 3788 else 2519)) else
              (if a ≤ 400 then (if a ≤ 399 then (if a ≤ 398 then 2513 else 2507) else 2500) else (if a ≤ 401 then 2494 else 3732)))))) else
      (if a ≤ 442 then
        (if a ≤ 422 then
          (if a ≤ 412 then
            (if a ≤ 407 then
              (if a ≤ 405 then (if a ≤ 404 then (if a ≤ 403 then 2482 else 2476) else 3381) else (if a ≤ 406 then 2464 else 2458)) else
              (if a ≤ 410 then (if a ≤ 409 then (if a ≤ 408 then 3677 else 2445) else 3253) else (if a ≤ 411 then 2434 else 2428))) else
            (if a ≤ 417 then
              (if a ≤ 415 then (if a ≤ 414 then (if a ≤ 413 then 2422 else 3221) else 2410) else (if a ≤ 416 then 2404 else 2399)) else
              (if a ≤ 420 then (if a ≤ 419 then (if a ≤ 418 then 2393 else 2387) else 3572) else (if a ≤ 421 then 2376 else 2370)))) else
          (if a ≤ 432 then
            (if a ≤ 427 then
              (if a ≤ 425 then (if a ≤ 424 then (if a ≤ 423 then 2365 else 2359) else 2353) else (if a ≤ 426 then 5735 else 2342)) else
              (if a ≤ 430 then (if a ≤ 429 then (if a ≤ 428 then 2337 else 3497) else 4652) else (if a ≤ 431 then 2321 else 3473))) else
            (if a ≤ 437 then
              (if a ≤ 435 then (if a ≤ 434 then (if a ≤ 433 then 2310 else 2305) else 2299) else (if a ≤ 436 then 2294 else 2289)) else
              (if a ≤ 440 then (if a ≤ 439 then (if a ≤ 438 then 3425 else 2278) else 4546) else (if a ≤ 441 then 2999 else 2263))))) else
        (if a ≤ 462 then
          (if a ≤ 452 then
            (if a ≤ 447 then
              (if a ≤ 445 then (if a ≤ 444 then (if a ≤ 443 then 2258 else 4505) else 2248) else (if a ≤ 446 then 2243 else 2238)) else
              (if a ≤ 450 then (if a ≤ 449 then (if a ≤ 448 then 4465 else 2228) else 4445) else (if a ≤ 451 then 2218 else 2213))) else
            (if a ≤ 457 then
              (if a ≤ 455 then (if a ≤ 454 then (if a ≤ 453 then 2208 else 2203) else 4512) else (if a ≤ 456 then 4386 else 2189)) else
              (if a ≤ 460 then (if a ≤ 459 then (if a ≤ 458 then 2184 else 2291) else 4127) else (if a ≤ 461 then 2170 else 3247)))) else
          (if a ≤ 472 then
            (if a ≤ 467 then
              (if a ≤ 465 then (if a ≤ 464 then (if a ≤ 463 then 2160 else 2156) else 3226) else (if a ≤ 466 then 2146 else 2142)) else
              (if a ≤ 470 then (if a ≤ 469 then (if a ≤ 468 then 4274 else 2133) else 4915) else (if a ≤ 471 then 2124 else 2119))) else
            (if a ≤ 477 then
              (if a ≤ 475 then (if a ≤ 474 then (if a ≤ 473 then 2115 else 4220) else 2106) else (if a ≤ 476 then 4202 else 2097)) else
              (if a ≤ 480 then (if a ≤ 479 then (if a ≤ 478 then 2093 else 2088) else 3125) else (if a ≤ 481 then 2080 else 2075))))))) else
    (if a ≤ 562 then
      (if a ≤ 522 then
        (if a ≤ 502 then
          (if a ≤ 492 then
            (if a ≤ 487 then
              (if a ≤ 485 then (if a ≤ 484 then (if a ≤ 483 then 2738 else 4133) else 2062) else (if a ≤ 486 then 3087 else 2054)) else
              (if a ≤ 490 then (if a ≤ 489 then (if a ≤ 488 then 2050 else 2045) else 4082) else (if a ≤ 491 then 2037 else 2033))) else
            (if a ≤ 497 then
              (if a ≤ 495 then (if a ≤ 494 then (if a ≤ 493 then 2029 else 2348) else 2947) else (if a ≤ 496 then 2017 else 2013)) else
              (if a ≤ 500 then (if a ≤ 499 then (if a ≤ 498 then 4017 else 2005) else 4000) else (if a ≤ 501 then 1997 else 1993)))) else
          (if a ≤ 512 then
            (if a ≤ 507 then
              (if a ≤ 505 then (if a ≤ 504 then (if a ≤ 503 then 1989 else 3969) else 1981) else (if a ≤ 506 then 3953 else 2959)) else
              (if a ≤ 510 then (if a ≤ 509 then (if a ≤ 508 then 1969 else 1965) else 4790) else (if a ≤ 511 then 1957 else 1954))) else
            (if a ≤ 517 then
              (if a ≤ 515 then (if a ≤ 514 then (if a ≤ 513 then 1950 else 1946) else 1942) else (if a ≤ 516 then 2187 else 1935)) else
              (if a ≤ 520 then (if a ≤ 519 then (if a ≤ 518 then 1931 else 1927) else 4007) else (if a ≤ 521 then 1920 else 4147))))) else
        (if a ≤ 542 then
          (if a ≤ 532 then
            (if a ≤ 527 then
              (if a ≤ 525 then (if a ≤ 524 then (if a ≤ 523 then 1913 else 1909) else 2723) else (if a ≤ 526 then 1902 else 1898)) else
              (if a ≤ 530 then (if a ≤ 529 then (if a ≤ 528 then 3788 else 1891) else 1887) else (if a ≤ 531 then 1884 else 2851))) else
            (if a ≤ 537 then
              (if a ≤ 535 then (if a ≤ 534 then (if a ≤ 533 then 1877 else 4575) else 1870) else (if a ≤ 536 then 1866 else 1863)) else
              (if a ≤ 540 then (if a ≤ 539 then (if a ≤ 538 then 1859 else 2814) else 4028) else (if a ≤ 541 then 1849 else 1846)))) else
          (if a ≤ 552 then
            (if a ≤ 547 then
              (if a ≤ 545 then (if a ≤ 544 then (if a ≤ 543 then 1842 else 3677) else 1835) else (if a ≤ 546 then 3731 else 1829)) else
              (if a ≤ 550 then (if a ≤ 549 then (if a ≤ 548 then 1825 else 1822) else 3637) else (if a ≤ 551 then 1815 else 2718))) else
            (if a ≤ 557 then
              (if a ≤ 555 then (if a ≤ 554 then (if a ≤ 553 then 1809 else 1806) else 1802) else (if a ≤ 556 then 1799 else 1796)) else
              (if a ≤ 560 then (if a ≤ 559 then (if a ≤ 558 then 3879 else 1789) else 3572) else (if a ≤ 561 then 1805 else 1780)))))) else
      (if a ≤ 602 then
        (if a ≤ 582 then
          (if a ≤ 572 then
            (if a ≤ 567 then
              (if a ≤ 565 then (if a ≤ 564 then (if a ≤ 563 then 1777 else 3547) else 1770) else (if a ≤ 566 then 1767 else 1764)) else
              (if a ≤ 570 then (if a ≤ 569 then (if a ≤ 568 then 1761 else 1758) else 5790) else (if a ≤ 571 then 1752 else 2328))) else
            (if a ≤ 577 then
              (if a ≤ 575 then (if a ≤ 574 then (if a ≤ 573 then 1746 else 3485) else 1740) else (if a ≤ 576 then 1737 else 1734)) else
              (if a ≤ 580 then (if a ≤ 579 then (if a ≤ 578 then 3461 else 1728) else 1725) else (if a ≤ 581 then 1722 else 3437)))) else
          (if a ≤ 592 then
            (if a ≤ 587 then
              (if a ≤ 585 then (if a ≤ 584 then (if a ≤ 583 then 1716 else 1713) else 1710) else (if a ≤ 586 then 1707 else 1704)) else
              (if a ≤ 590 then (if a ≤ 589 then (if a ≤ 588 then 1701 else 1698) else 1695) else (if a ≤ 591 then 1693 else 1690))) else
            (if a ≤ 597 then
              (if a ≤ 595 then (if a ≤ 594 then (if a ≤ 593 then 1687 else 3368) else 1681) else (if a ≤ 596 then 1678 else 1676)) else
              (if a ≤ 600 then (if a ≤ 599 then (if a ≤ 598 then 3345 else 1670) else 2500) else (if a ≤ 601 then 1664 else 1662))))) else
        (if a ≤ 622 then
          (if a ≤ 612 then
            (if a ≤ 607 then
              (if a ≤ 605 then (if a ≤ 604 then (if a ≤ 603 then 1659 else 1656) else 1653) else (if a ≤ 606 then 3301 else 1648)) else
              (if a ≤ 610 then (if a ≤ 609 then (if a ≤ 608 then 1645 else 1643) else 1640) else (if a ≤ 611 then 1637 else 1634))) else
            (if a ≤ 617 then
              (if a ≤ 615 then (if a ≤ 614 then (if a ≤ 613 then 1632 else 1629) else 1627) else (if a ≤ 616 then 1624 else 1621)) else
              (if a ≤ 620 then (if a ≤ 619 then (if a ≤ 618 then 1619 else 1616) else 1613) else (if a ≤ 621 then 1611 else 1608)))) else
          (if a ≤ 632 then
            (if a ≤ 627 then
              (if a ≤ 625 then (if a ≤ 624 then (if a ≤ 623 then 1606 else 3206) else 1600) else (if a ≤ 626 then 1598 else 1595)) else
              (if a ≤ 630 then (if a ≤ 629 then (if a ≤ 628 then 1593 else 1590) else 1588) else (if a ≤ 631 then 1585 else 1583))) else
            (if a ≤ 637 then
              (if a ≤ 635 then (if a ≤ 634 then (if a ≤ 633 then 1580 else 1578) else 1575) else (if a ≤ 636 then 1573 else 1570)) else
              (if a ≤ 640 then (if a ≤ 639 then (if a ≤ 638 then 1568 else 1565) else 1563) else (if a ≤ 641 then 1561 else 1558)))))))))
private theorem cert627 : BlockCertificate 627 642 1000000 weight627 := by decide +kernel
private theorem range627 : CheckedRange 627 642 := checked_range_of_weights weight627 cert627

theorem window_611_642 : CheckedRange 611 642 :=
  (adjacent_ranges range611 range627)

end Erdos542Packing
