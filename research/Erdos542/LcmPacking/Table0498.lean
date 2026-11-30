module
public import Blocks

public section
namespace Erdos542Packing
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def weight498 (a : ℕ) : ℕ :=
  (if a ≤ 255 then
  (if a ≤ 127 then
    (if a ≤ 63 then
      (if a ≤ 31 then
        0 else
        (if a ≤ 47 then
          (if a ≤ 39 then
            0 else
            (if a ≤ 43 then 0 else (if a ≤ 45 then 0 else (if a ≤ 46 then 0 else 1571)))) else
          0)) else
      (if a ≤ 95 then
        (if a ≤ 79 then
          (if a ≤ 71 then
            0 else
            (if a ≤ 75 then (if a ≤ 73 then (if a ≤ 72 then 0 else 2969) else (if a ≤ 74 then 0 else 98)) else 0)) else
          (if a ≤ 87 then
            (if a ≤ 83 then (if a ≤ 81 then (if a ≤ 80 then 0 else 1145) else 0) else 0) else
            0)) else
        (if a ≤ 111 then
          (if a ≤ 103 then
            (if a ≤ 99 then (if a ≤ 97 then 0 else (if a ≤ 98 then 1507 else 0)) else (if a ≤ 101 then (if a ≤ 100 then 0 else 1651) else (if a ≤ 102 then 545 else 1619))) else
            (if a ≤ 107 then (if a ≤ 105 then 0 else (if a ≤ 106 then 1393 else 1558)) else (if a ≤ 109 then (if a ≤ 108 then 0 else 1530) else 0))) else
          (if a ≤ 119 then
            (if a ≤ 115 then (if a ≤ 113 then (if a ≤ 112 then 0 else 1475) else (if a ≤ 114 then 0 else 1450)) else (if a ≤ 117 then (if a ≤ 116 then 956 else 0) else 0)) else
            (if a ≤ 123 then (if a ≤ 121 then 0 else (if a ≤ 122 then 1210 else 0)) else (if a ≤ 125 then (if a ≤ 124 then 2792 else 0) else (if a ≤ 126 then 0 else 1313))))))) else
    (if a ≤ 191 then
      (if a ≤ 159 then
        (if a ≤ 143 then
          (if a ≤ 135 then
            (if a ≤ 131 then (if a ≤ 129 then (if a ≤ 128 then 0 else 1292) else (if a ≤ 130 then 0 else 1273)) else (if a ≤ 133 then (if a ≤ 132 then 0 else 178) else (if a ≤ 134 then 1102 else 0))) else
            (if a ≤ 139 then (if a ≤ 137 then (if a ≤ 136 then 0 else 1217) else (if a ≤ 138 then 2540 else 1200)) else (if a ≤ 141 then (if a ≤ 140 then 0 else 1183) else (if a ≤ 142 then 0 else 458)))) else
          (if a ≤ 151 then
            (if a ≤ 147 then 0 else (if a ≤ 149 then (if a ≤ 148 then 838 else 1119) else (if a ≤ 150 then 0 else 1104))) else
            (if a ≤ 155 then 0 else (if a ≤ 157 then (if a ≤ 156 then 0 else 1062) else (if a ≤ 158 then 2743 else 869))))) else
        (if a ≤ 175 then
          (if a ≤ 167 then
            (if a ≤ 163 then (if a ≤ 161 then (if a ≤ 160 then 0 else 1036) else (if a ≤ 162 then 0 else 1023)) else (if a ≤ 165 then 0 else (if a ≤ 166 then 0 else 2995))) else
            (if a ≤ 171 then (if a ≤ 169 then (if a ≤ 168 then 1489 else 0) else (if a ≤ 170 then 2942 else 1682)) else (if a ≤ 173 then (if a ≤ 172 then 2907 else 2891) else (if a ≤ 174 then 2393 else 0)))) else
          (if a ≤ 183 then
            (if a ≤ 179 then (if a ≤ 177 then 0 else (if a ≤ 178 then 2809 else 2794)) else (if a ≤ 181 then (if a ≤ 180 then 0 else 2763) else (if a ≤ 182 then 2748 else 2577))) else
            (if a ≤ 187 then (if a ≤ 185 then (if a ≤ 184 then 2718 else 0) else (if a ≤ 186 then 2689 else 0)) else (if a ≤ 189 then (if a ≤ 188 then 2660 else 1323) else (if a ≤ 190 then 0 else 2618)))))) else
      (if a ≤ 223 then
        (if a ≤ 207 then
          (if a ≤ 199 then
            (if a ≤ 195 then (if a ≤ 193 then (if a ≤ 192 then 0 else 2591) else (if a ≤ 194 then 2578 else 1846)) else (if a ≤ 197 then (if a ≤ 196 then 0 else 2539) else (if a ≤ 198 then 0 else 2513))) else
            (if a ≤ 203 then (if a ≤ 201 then (if a ≤ 200 then 0 else 2346) else (if a ≤ 202 then 2476 else 2464)) else (if a ≤ 205 then (if a ≤ 204 then 0 else 3784) else (if a ≤ 206 then 2428 else 0)))) else
          (if a ≤ 215 then
            (if a ≤ 211 then (if a ≤ 209 then (if a ≤ 208 then 2404 else 0) else (if a ≤ 210 then 0 else 2370)) else (if a ≤ 213 then (if a ≤ 212 then 2359 else 0) else (if a ≤ 214 then 2337 else 2326))) else
            (if a ≤ 219 then (if a ≤ 217 then (if a ≤ 216 then 0 else 2305) else (if a ≤ 218 then 2294 else 0)) else (if a ≤ 221 then (if a ≤ 220 then 1678 else 0) else (if a ≤ 222 then 3465 else 2243))))) else
        (if a ≤ 239 then
          (if a ≤ 231 then
            (if a ≤ 227 then (if a ≤ 225 then 0 else (if a ≤ 226 then 2213 else 2203)) else (if a ≤ 229 then (if a ≤ 228 then 0 else 2184) else (if a ≤ 230 then 2174 else 0))) else
            (if a ≤ 235 then (if a ≤ 233 then (if a ≤ 232 then 2156 else 2146) else (if a ≤ 234 then 0 else 2128)) else (if a ≤ 237 then (if a ≤ 236 then 2119 else 2110) else (if a ≤ 238 then 1016 else 2093)))) else
          (if a ≤ 247 then
            (if a ≤ 243 then (if a ≤ 241 then (if a ≤ 240 then 1042 else 2075) else (if a ≤ 242 then 3444 else 0)) else (if a ≤ 245 then (if a ≤ 244 then 2050 else 0) else 0)) else
            (if a ≤ 251 then (if a ≤ 249 then (if a ≤ 248 then 2017 else 0) else (if a ≤ 250 then 4000 else 3985)) else (if a ≤ 253 then (if a ≤ 252 then 3969 else 3953) else (if a ≤ 254 then 3938 else 3922)))))))) else
  (if a ≤ 383 then
    (if a ≤ 319 then
      (if a ≤ 287 then
        (if a ≤ 271 then
          (if a ≤ 263 then
            (if a ≤ 259 then (if a ≤ 257 then (if a ≤ 256 then 3907 else 3892) else (if a ≤ 258 then 3876 else 3862)) else (if a ≤ 261 then (if a ≤ 260 then 3953 else 3832) else (if a ≤ 262 then 3817 else 3803))) else
            (if a ≤ 267 then (if a ≤ 265 then (if a ≤ 264 then 3788 else 3774) else (if a ≤ 266 then 3760 else 3746)) else (if a ≤ 269 then (if a ≤ 268 then 3732 else 3718) else (if a ≤ 270 then 4721 else 3691)))) else
          (if a ≤ 279 then
            (if a ≤ 275 then (if a ≤ 273 then (if a ≤ 272 then 3677 else 3664) else (if a ≤ 274 then 3650 else 3637)) else (if a ≤ 277 then (if a ≤ 276 then 3624 else 3611) else (if a ≤ 278 then 3598 else 3585))) else
            (if a ≤ 283 then (if a ≤ 281 then (if a ≤ 280 then 3572 else 3559) else (if a ≤ 282 then 3547 else 3534)) else (if a ≤ 285 then (if a ≤ 284 then 3522 else 3509) else (if a ≤ 286 then 3497 else 3485))))) else
        (if a ≤ 303 then
          (if a ≤ 295 then
            (if a ≤ 291 then (if a ≤ 289 then (if a ≤ 288 then 3473 else 3461) else (if a ≤ 290 then 4598 else 3437)) else (if a ≤ 293 then (if a ≤ 292 then 3425 else 3413) else (if a ≤ 294 then 3402 else 3390))) else
            (if a ≤ 299 then (if a ≤ 297 then (if a ≤ 296 then 3379 else 3368) else (if a ≤ 298 then 3356 else 3345)) else (if a ≤ 301 then (if a ≤ 300 then 4792 else 3323) else (if a ≤ 302 then 3312 else 3301)))) else
          (if a ≤ 311 then
            (if a ≤ 307 then (if a ≤ 305 then (if a ≤ 304 then 3290 else 3279) else (if a ≤ 306 then 4358 else 3258)) else (if a ≤ 309 then (if a ≤ 308 then 3247 else 3237) else (if a ≤ 310 then 3226 else 3216))) else
            (if a ≤ 315 then (if a ≤ 313 then (if a ≤ 312 then 4808 else 3195) else (if a ≤ 314 then 3185 else 4762)) else (if a ≤ 317 then (if a ≤ 316 then 3165 else 3155) else (if a ≤ 318 then 3325 else 3135)))))) else
      (if a ≤ 351 then
        (if a ≤ 335 then
          (if a ≤ 327 then
            (if a ≤ 323 then (if a ≤ 321 then (if a ≤ 320 then 3125 else 3116) else (if a ≤ 322 then 3106 else 3096)) else (if a ≤ 325 then (if a ≤ 324 then 4399 else 3650) else (if a ≤ 326 then 3068 else 3059))) else
            (if a ≤ 331 then (if a ≤ 329 then (if a ≤ 328 then 3049 else 3040) else (if a ≤ 330 then 4041 else 3022)) else (if a ≤ 333 then (if a ≤ 332 then 3013 else 3004) else (if a ≤ 334 then 2995 else 2986)))) else
          (if a ≤ 343 then
            (if a ≤ 339 then (if a ≤ 337 then (if a ≤ 336 then 4465 else 2968) else (if a ≤ 338 then 5918 else 2950)) else (if a ≤ 341 then (if a ≤ 340 then 2942 else 2933) else (if a ≤ 342 then 4167 else 2916))) else
            (if a ≤ 347 then (if a ≤ 345 then (if a ≤ 344 then 2907 else 2899) else (if a ≤ 346 then 2891 else 2882)) else (if a ≤ 349 then (if a ≤ 348 then 3355 else 2866) else (if a ≤ 350 then 5715 else 4274))))) else
        (if a ≤ 367 then
          (if a ≤ 359 then
            (if a ≤ 355 then (if a ≤ 353 then (if a ≤ 352 then 5682 else 2833) else (if a ≤ 354 then 6901 else 2817)) else (if a ≤ 357 then (if a ≤ 356 then 2809 else 4202) else (if a ≤ 358 then 2794 else 2786))) else
            (if a ≤ 363 then (if a ≤ 361 then (if a ≤ 360 then 5556 else 2771) else (if a ≤ 362 then 2763 else 2755)) else (if a ≤ 365 then (if a ≤ 364 then 2748 else 2740) else (if a ≤ 366 then 2889 else 2725)))) else
          (if a ≤ 375 then
            (if a ≤ 371 then (if a ≤ 369 then (if a ≤ 368 then 2718 else 2711) else (if a ≤ 370 then 5406 else 2696)) else (if a ≤ 373 then (if a ≤ 372 then 2689 else 2681) else (if a ≤ 374 then 5348 else 4000))) else
            (if a ≤ 379 then (if a ≤ 377 then (if a ≤ 376 then 2660 else 2653) else (if a ≤ 378 then 3969 else 2639)) else (if a ≤ 381 then (if a ≤ 380 then 5264 else 2625) else (if a ≤ 382 then 2618 else 2611))))))) else
    (if a ≤ 447 then
      (if a ≤ 415 then
        (if a ≤ 399 then
          (if a ≤ 391 then
            (if a ≤ 387 then (if a ≤ 385 then (if a ≤ 384 then 5209 else 3483) else (if a ≤ 386 then 2591 else 2584)) else (if a ≤ 389 then (if a ≤ 388 then 2578 else 2571) else (if a ≤ 390 then 3740 else 2558))) else
            (if a ≤ 395 then (if a ≤ 393 then (if a ≤ 392 then 5103 else 2545) else (if a ≤ 394 then 2539 else 2532)) else (if a ≤ 397 then (if a ≤ 396 then 5051 else 2519) else (if a ≤ 398 then 2513 else 3582)))) else
          (if a ≤ 407 then
            (if a ≤ 403 then (if a ≤ 401 then (if a ≤ 400 then 5209 else 2494) else (if a ≤ 402 then 2630 else 2482)) else (if a ≤ 405 then (if a ≤ 404 then 2476 else 2688) else (if a ≤ 406 then 2464 else 2458))) else
            (if a ≤ 411 then (if a ≤ 409 then (if a ≤ 408 then 4902 else 2445) else (if a ≤ 410 then 3727 else 2434)) else (if a ≤ 413 then (if a ≤ 412 then 2428 else 2422) else (if a ≤ 414 then 4831 else 2410))))) else
        (if a ≤ 431 then
          (if a ≤ 423 then
            (if a ≤ 419 then (if a ≤ 417 then (if a ≤ 416 then 2404 else 2399) else (if a ≤ 418 then 4785 else 2387)) else (if a ≤ 421 then (if a ≤ 420 then 4762 else 2376) else (if a ≤ 422 then 2370 else 2365))) else
            (if a ≤ 427 then (if a ≤ 425 then (if a ≤ 424 then 2359 else 2353) else (if a ≤ 426 then 5735 else 2342)) else (if a ≤ 429 then (if a ≤ 428 then 2337 else 3039) else (if a ≤ 430 then 2326 else 2321)))) else
          (if a ≤ 439 then
            (if a ≤ 435 then (if a ≤ 433 then (if a ≤ 432 then 4862 else 2310) else (if a ≤ 434 then 2305 else 2299)) else (if a ≤ 437 then (if a ≤ 436 then 2294 else 2289) else (if a ≤ 438 then 4567 else 2278))) else
            (if a ≤ 443 then (if a ≤ 441 then (if a ≤ 440 then 3374 else 3402) else (if a ≤ 442 then 4525 else 2258)) else (if a ≤ 445 then (if a ≤ 444 then 2542 else 2248) else (if a ≤ 446 then 2243 else 2238)))))) else
      (if a ≤ 479 then
        (if a ≤ 463 then
          (if a ≤ 455 then
            (if a ≤ 451 then (if a ≤ 449 then (if a ≤ 448 then 4465 else 2228) else (if a ≤ 450 then 4445 else 2218)) else (if a ≤ 453 then (if a ≤ 452 then 2213 else 2208) else (if a ≤ 454 then 2203 else 2198))) else
            (if a ≤ 459 then (if a ≤ 457 then (if a ≤ 456 then 4606 else 2189) else (if a ≤ 458 then 2184 else 2179)) else (if a ≤ 461 then (if a ≤ 460 then 2174 else 2170) else (if a ≤ 462 then 6258 else 2160)))) else
          (if a ≤ 471 then
            (if a ≤ 467 then (if a ≤ 465 then (if a ≤ 464 then 2156 else 3226) else (if a ≤ 466 then 2146 else 2142)) else (if a ≤ 469 then (if a ≤ 468 then 4274 else 2133) else (if a ≤ 470 then 2128 else 2124))) else
            (if a ≤ 475 then (if a ≤ 473 then (if a ≤ 472 then 2119 else 2115) else (if a ≤ 474 then 2110 else 2106)) else (if a ≤ 477 then (if a ≤ 476 then 3187 else 2097) else (if a ≤ 478 then 2093 else 2088))))) else
        (if a ≤ 495 then
          (if a ≤ 487 then
            (if a ≤ 483 then (if a ≤ 481 then (if a ≤ 480 then 3125 else 2080) else (if a ≤ 482 then 2075 else 2071)) else (if a ≤ 485 then (if a ≤ 484 then 2067 else 2062) else (if a ≤ 486 then 4116 else 2054))) else
            (if a ≤ 491 then (if a ≤ 489 then (if a ≤ 488 then 2050 else 2045) else (if a ≤ 490 then 4082 else 2037)) else (if a ≤ 493 then (if a ≤ 492 then 5421 else 2029) else (if a ≤ 494 then 4049 else 2021)))) else
          (if a ≤ 503 then
            (if a ≤ 499 then (if a ≤ 497 then (if a ≤ 496 then 2017 else 2013) else (if a ≤ 498 then 6627 else 2005)) else (if a ≤ 501 then (if a ≤ 500 then 2000 else 1997) else (if a ≤ 502 then 1993 else 1989))) else
            (if a ≤ 507 then (if a ≤ 505 then (if a ≤ 504 then 1985 else 1981) else (if a ≤ 506 then 1977 else 1973)) else (if a ≤ 509 then (if a ≤ 508 then 1969 else 1965) else 1961))))))))
private theorem cert498 : BlockCertificate 498 510 1000000 weight498 := by decide +kernel
private theorem range498 : CheckedRange 498 510 := checked_range_of_weights weight498 cert498

theorem window_498_510 : CheckedRange 498 510 :=
  range498

end Erdos542Packing
