module
public import Blocks

public section
namespace Erdos542Packing
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def weight511 (a : ℕ) : ℕ :=
  (if a ≤ 261 then
  (if a ≤ 130 then
    (if a ≤ 65 then
      (if a ≤ 32 then
        (if a ≤ 16 then
          0 else
          (if a ≤ 24 then
            (if a ≤ 20 then 0 else (if a ≤ 22 then 0 else (if a ≤ 23 then 2506 else 0))) else
            0)) else
        (if a ≤ 49 then
          (if a ≤ 41 then
            0 else
            (if a ≤ 45 then 0 else (if a ≤ 47 then (if a ≤ 46 then 0 else 1571) else 0))) else
          0)) else
      (if a ≤ 98 then
        (if a ≤ 82 then
          (if a ≤ 74 then
            (if a ≤ 70 then
              0 else
              (if a ≤ 72 then 0 else (if a ≤ 73 then 1012 else 838))) else
            (if a ≤ 78 then 0 else (if a ≤ 80 then (if a ≤ 79 then 2743 else 0) else (if a ≤ 81 then 0 else 2632)))) else
          (if a ≤ 90 then
            (if a ≤ 86 then (if a ≤ 84 then (if a ≤ 83 then 2611 else 0) else (if a ≤ 85 then 845 else 0)) else 0) else
            0)) else
        (if a ≤ 114 then
          (if a ≤ 106 then
            (if a ≤ 102 then 0 else (if a ≤ 104 then (if a ≤ 103 then 1619 else 0) else (if a ≤ 105 then 416 else 1393))) else
            (if a ≤ 110 then (if a ≤ 108 then (if a ≤ 107 then 1558 else 0) else (if a ≤ 109 then 1530 else 0)) else (if a ≤ 112 then 0 else (if a ≤ 113 then 1475 else 0)))) else
          (if a ≤ 122 then
            (if a ≤ 118 then (if a ≤ 116 then (if a ≤ 115 then 1450 else 0) else (if a ≤ 117 then 0 else 1252)) else 0) else
            (if a ≤ 126 then 0 else (if a ≤ 128 then (if a ≤ 127 then 1313 else 0) else (if a ≤ 129 then 1292 else 0))))))) else
    (if a ≤ 196 then
      (if a ≤ 163 then
        (if a ≤ 147 then
          (if a ≤ 139 then
            (if a ≤ 135 then
              (if a ≤ 133 then (if a ≤ 132 then (if a ≤ 131 then 1273 else 0) else 0) else (if a ≤ 134 then 0 else 159)) else
              (if a ≤ 137 then (if a ≤ 136 then 0 else 1217) else (if a ≤ 138 then 0 else 1200))) else
            (if a ≤ 143 then (if a ≤ 141 then (if a ≤ 140 then 0 else 1183) else (if a ≤ 142 then 1040 else 1166)) else (if a ≤ 145 then 0 else (if a ≤ 146 then 0 else 1134)))) else
          (if a ≤ 155 then
            (if a ≤ 151 then (if a ≤ 149 then (if a ≤ 148 then 0 else 1119) else (if a ≤ 150 then 0 else 1104)) else 0) else
            (if a ≤ 159 then (if a ≤ 157 then (if a ≤ 156 then 0 else 1062) else (if a ≤ 158 then 0 else 869)) else (if a ≤ 161 then 0 else (if a ≤ 162 then 0 else 1023))))) else
        (if a ≤ 180 then
          (if a ≤ 172 then
            (if a ≤ 168 then
              (if a ≤ 166 then 0 else (if a ≤ 167 then 999 else 0)) else
              (if a ≤ 170 then 0 else (if a ≤ 171 then 1682 else 2907))) else
            (if a ≤ 176 then (if a ≤ 174 then (if a ≤ 173 then 2891 else 0) else 0) else (if a ≤ 178 then (if a ≤ 177 then 0 else 2809) else (if a ≤ 179 then 2794 else 1173)))) else
          (if a ≤ 188 then
            (if a ≤ 184 then (if a ≤ 182 then (if a ≤ 181 then 2763 else 0) else (if a ≤ 183 then 0 else 2718)) else (if a ≤ 186 then (if a ≤ 185 then 2114 else 4136) else (if a ≤ 187 then 2674 else 2660))) else
            (if a ≤ 192 then (if a ≤ 190 then 0 else (if a ≤ 191 then 2618 else 1303)) else (if a ≤ 194 then (if a ≤ 193 then 2591 else 2578) else (if a ≤ 195 then 1389 else 0)))))) else
      (if a ≤ 229 then
        (if a ≤ 213 then
          (if a ≤ 205 then
            (if a ≤ 201 then
              (if a ≤ 199 then (if a ≤ 198 then (if a ≤ 197 then 2539 else 0) else 2513) else 0) else
              (if a ≤ 203 then (if a ≤ 202 then 2476 else 3296) else (if a ≤ 204 then 1226 else 2440))) else
            (if a ≤ 209 then (if a ≤ 207 then (if a ≤ 206 then 2428 else 0) else 0) else (if a ≤ 211 then (if a ≤ 210 then 1151 else 2370) else (if a ≤ 212 then 2359 else 2214)))) else
          (if a ≤ 221 then
            (if a ≤ 217 then (if a ≤ 215 then (if a ≤ 214 then 2337 else 2326) else (if a ≤ 216 then 969 else 0)) else (if a ≤ 219 then (if a ≤ 218 then 2294 else 1142) else 0)) else
            (if a ≤ 225 then (if a ≤ 223 then (if a ≤ 222 then 0 else 2243) else (if a ≤ 224 then 0 else 2667)) else (if a ≤ 227 then (if a ≤ 226 then 2213 else 2203) else (if a ≤ 228 then 1316 else 2184))))) else
        (if a ≤ 245 then
          (if a ≤ 237 then
            (if a ≤ 233 then (if a ≤ 231 then (if a ≤ 230 then 2174 else 2905) else (if a ≤ 232 then 2156 else 2146)) else (if a ≤ 235 then (if a ≤ 234 then 0 else 2128) else (if a ≤ 236 then 2119 else 1055))) else
            (if a ≤ 241 then (if a ≤ 239 then (if a ≤ 238 then 2101 else 2093) else (if a ≤ 240 then 0 else 2075)) else (if a ≤ 243 then (if a ≤ 242 then 2067 else 2114) else (if a ≤ 244 then 2050 else 0)))) else
          (if a ≤ 253 then
            (if a ≤ 249 then (if a ≤ 247 then 0 else (if a ≤ 248 then 2017 else 0)) else (if a ≤ 251 then (if a ≤ 250 then 0 else 1993) else 0)) else
            (if a ≤ 257 then (if a ≤ 255 then (if a ≤ 254 then 1969 else 0) else (if a ≤ 256 then 3907 else 3892)) else (if a ≤ 259 then (if a ≤ 258 then 3876 else 3862) else (if a ≤ 260 then 4982 else 3832)))))))) else
  (if a ≤ 392 then
    (if a ≤ 327 then
      (if a ≤ 294 then
        (if a ≤ 278 then
          (if a ≤ 270 then
            (if a ≤ 266 then
              (if a ≤ 264 then (if a ≤ 263 then (if a ≤ 262 then 3817 else 3803) else 3788) else (if a ≤ 265 then 3774 else 3760)) else
              (if a ≤ 268 then (if a ≤ 267 then 3746 else 3732) else (if a ≤ 269 then 3718 else 3704))) else
            (if a ≤ 274 then (if a ≤ 272 then (if a ≤ 271 then 3691 else 3677) else (if a ≤ 273 then 3664 else 3650)) else (if a ≤ 276 then (if a ≤ 275 then 3637 else 3624) else (if a ≤ 277 then 3611 else 3598)))) else
          (if a ≤ 286 then
            (if a ≤ 282 then (if a ≤ 280 then (if a ≤ 279 then 3585 else 3572) else (if a ≤ 281 then 3559 else 3547)) else (if a ≤ 284 then (if a ≤ 283 then 3534 else 3522) else (if a ≤ 285 then 3509 else 3497))) else
            (if a ≤ 290 then (if a ≤ 288 then (if a ≤ 287 then 3485 else 3473) else (if a ≤ 289 then 3461 else 4721)) else (if a ≤ 292 then (if a ≤ 291 then 3437 else 3425) else (if a ≤ 293 then 3413 else 3402))))) else
        (if a ≤ 311 then
          (if a ≤ 303 then
            (if a ≤ 299 then
              (if a ≤ 297 then (if a ≤ 296 then (if a ≤ 295 then 3390 else 3379) else 3368) else (if a ≤ 298 then 3356 else 3345)) else
              (if a ≤ 301 then (if a ≤ 300 then 3334 else 3323) else (if a ≤ 302 then 3312 else 3301))) else
            (if a ≤ 307 then (if a ≤ 305 then (if a ≤ 304 then 3290 else 3279) else (if a ≤ 306 then 3268 else 3258)) else (if a ≤ 309 then (if a ≤ 308 then 4436 else 3237) else (if a ≤ 310 then 3226 else 3216)))) else
          (if a ≤ 319 then
            (if a ≤ 315 then (if a ≤ 313 then (if a ≤ 312 then 4808 else 3195) else (if a ≤ 314 then 3185 else 4347)) else (if a ≤ 317 then (if a ≤ 316 then 3165 else 3155) else (if a ≤ 318 then 3325 else 3135))) else
            (if a ≤ 323 then (if a ≤ 321 then (if a ≤ 320 then 3125 else 3116) else (if a ≤ 322 then 3106 else 3096)) else (if a ≤ 325 then (if a ≤ 324 then 4630 else 3077) else (if a ≤ 326 then 3068 else 3059)))))) else
      (if a ≤ 360 then
        (if a ≤ 344 then
          (if a ≤ 336 then
            (if a ≤ 332 then
              (if a ≤ 330 then (if a ≤ 329 then (if a ≤ 328 then 3049 else 3040) else 4546) else (if a ≤ 331 then 3022 else 3013)) else
              (if a ≤ 334 then (if a ≤ 333 then 3004 else 2995) else (if a ≤ 335 then 2986 else 4326))) else
            (if a ≤ 340 then (if a ≤ 338 then (if a ≤ 337 then 2968 else 2959) else (if a ≤ 339 then 2950 else 4027)) else (if a ≤ 342 then (if a ≤ 341 then 2933 else 4167) else (if a ≤ 343 then 2916 else 2907)))) else
          (if a ≤ 352 then
            (if a ≤ 348 then (if a ≤ 346 then (if a ≤ 345 then 2899 else 2891) else (if a ≤ 347 then 2882 else 5748)) else (if a ≤ 350 then (if a ≤ 349 then 2866 else 5715) else (if a ≤ 351 then 4274 else 5682))) else
            (if a ≤ 356 then (if a ≤ 354 then (if a ≤ 353 then 2833 else 5650) else (if a ≤ 355 then 2817 else 2809)) else (if a ≤ 358 then (if a ≤ 357 then 4202 else 2794) else (if a ≤ 359 then 2786 else 4384))))) else
        (if a ≤ 376 then
          (if a ≤ 368 then
            (if a ≤ 364 then (if a ≤ 362 then (if a ≤ 361 then 2771 else 2763) else (if a ≤ 363 then 4133 else 5495)) else (if a ≤ 366 then (if a ≤ 365 then 2740 else 6675) else (if a ≤ 367 then 2725 else 2718))) else
            (if a ≤ 372 then (if a ≤ 370 then (if a ≤ 369 then 2711 else 3292) else (if a ≤ 371 then 2696 else 4033)) else (if a ≤ 374 then (if a ≤ 373 then 2681 else 2674) else (if a ≤ 375 then 4000 else 2660)))) else
          (if a ≤ 384 then
            (if a ≤ 380 then (if a ≤ 378 then (if a ≤ 377 then 2653 else 5292) else (if a ≤ 379 then 2639 else 5264)) else (if a ≤ 382 then (if a ≤ 381 then 2625 else 2618) else (if a ≤ 383 then 2611 else 3907))) else
            (if a ≤ 388 then (if a ≤ 386 then (if a ≤ 385 then 3483 else 2591) else (if a ≤ 387 then 2584 else 2578)) else (if a ≤ 390 then (if a ≤ 389 then 2571 else 3740) else (if a ≤ 391 then 2558 else 6609))))))) else
    (if a ≤ 457 then
      (if a ≤ 425 then
        (if a ≤ 409 then
          (if a ≤ 401 then
            (if a ≤ 397 then
              (if a ≤ 395 then (if a ≤ 394 then (if a ≤ 393 then 2545 else 2539) else 2532) else (if a ≤ 396 then 5051 else 2519)) else
              (if a ≤ 399 then (if a ≤ 398 then 2513 else 3760) else (if a ≤ 400 then 5209 else 2494))) else
            (if a ≤ 405 then (if a ≤ 403 then (if a ≤ 402 then 6077 else 2482) else (if a ≤ 404 then 2476 else 3546)) else (if a ≤ 407 then (if a ≤ 406 then 2464 else 2458) else (if a ≤ 408 then 3677 else 2445)))) else
          (if a ≤ 417 then
            (if a ≤ 413 then (if a ≤ 411 then (if a ≤ 410 then 2440 else 2434) else (if a ≤ 412 then 2428 else 2422)) else (if a ≤ 415 then (if a ≤ 414 then 4866 else 2410) else (if a ≤ 416 then 4808 else 2399))) else
            (if a ≤ 421 then (if a ≤ 419 then (if a ≤ 418 then 4785 else 2387) else (if a ≤ 420 then 3612 else 2376)) else (if a ≤ 423 then (if a ≤ 422 then 2370 else 2365) else (if a ≤ 424 then 2359 else 2926))))) else
        (if a ≤ 441 then
          (if a ≤ 433 then
            (if a ≤ 429 then (if a ≤ 427 then (if a ≤ 426 then 2482 else 2342) else (if a ≤ 428 then 2337 else 2332)) else (if a ≤ 431 then (if a ≤ 430 then 2326 else 2321) else (if a ≤ 432 then 3661 else 2310))) else
            (if a ≤ 437 then (if a ≤ 435 then (if a ≤ 434 then 4609 else 2299) else (if a ≤ 436 then 2294 else 2289)) else (if a ≤ 439 then (if a ≤ 438 then 3425 else 2278) else (if a ≤ 440 then 4546 else 2268)))) else
          (if a ≤ 449 then
            (if a ≤ 445 then (if a ≤ 443 then (if a ≤ 442 then 4525 else 2258) else (if a ≤ 444 then 6007 else 2248)) else (if a ≤ 447 then (if a ≤ 446 then 2243 else 2238) else (if a ≤ 448 then 4604 else 2228))) else
            (if a ≤ 453 then (if a ≤ 451 then (if a ≤ 450 then 3334 else 2218) else (if a ≤ 452 then 2213 else 2208)) else (if a ≤ 455 then (if a ≤ 454 then 2203 else 2198) else (if a ≤ 456 then 3290 else 2189)))))) else
      (if a ≤ 490 then
        (if a ≤ 474 then
          (if a ≤ 466 then
            (if a ≤ 462 then
              (if a ≤ 460 then (if a ≤ 459 then (if a ≤ 458 then 2184 else 3268) else 2174) else (if a ≤ 461 then 2170 else 2165)) else
              (if a ≤ 464 then (if a ≤ 463 then 2160 else 2156) else (if a ≤ 465 then 3226 else 2146))) else
            (if a ≤ 470 then (if a ≤ 468 then (if a ≤ 467 then 2142 else 4274) else (if a ≤ 469 then 2133 else 2128)) else (if a ≤ 472 then (if a ≤ 471 then 2124 else 2119) else (if a ≤ 473 then 2115 else 3165)))) else
          (if a ≤ 482 then
            (if a ≤ 478 then (if a ≤ 476 then (if a ≤ 475 then 2106 else 2101) else (if a ≤ 477 then 2097 else 2093)) else (if a ≤ 480 then (if a ≤ 479 then 2088 else 4167) else (if a ≤ 481 then 2080 else 2075))) else
            (if a ≤ 486 then (if a ≤ 484 then (if a ≤ 483 then 3106 else 2067) else (if a ≤ 485 then 2062 else 2058)) else (if a ≤ 488 then (if a ≤ 487 then 2054 else 2050) else (if a ≤ 489 then 2045 else 4082))))) else
        (if a ≤ 506 then
          (if a ≤ 498 then
            (if a ≤ 494 then (if a ≤ 492 then (if a ≤ 491 then 2037 else 5421) else (if a ≤ 493 then 2029 else 4049)) else (if a ≤ 496 then (if a ≤ 495 then 2021 else 2017) else (if a ≤ 497 then 2013 else 4017))) else
            (if a ≤ 502 then (if a ≤ 500 then (if a ≤ 499 then 2005 else 4000) else (if a ≤ 501 then 1997 else 1993)) else (if a ≤ 504 then (if a ≤ 503 then 1989 else 3969) else (if a ≤ 505 then 1981 else 3953)))) else
          (if a ≤ 514 then
            (if a ≤ 510 then (if a ≤ 508 then (if a ≤ 507 then 2959 else 1969) else (if a ≤ 509 then 1965 else 3969)) else (if a ≤ 512 then (if a ≤ 511 then 1957 else 1954) else (if a ≤ 513 then 1950 else 1946))) else
            (if a ≤ 518 then (if a ≤ 516 then (if a ≤ 515 then 1942 else 1938) else (if a ≤ 517 then 1935 else 1931)) else (if a ≤ 520 then (if a ≤ 519 then 1927 else 1924) else (if a ≤ 521 then 1920 else 1916)))))))))

private theorem cert511 : BlockCertificate 511 522 1000000 weight511 := by decide +kernel

theorem window_511_522 : CheckedRange 511 522 := checked_range_of_weights weight511 cert511

#print axioms window_511_522
end Erdos542Packing
