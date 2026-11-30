module
public import PairLucas

public section
namespace Erdos470PrimePairs.Finite

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

private theorem p2 : Nat.Prime 2 := by norm_num
private theorem p5 : Nat.Prime 5 := by norm_num
private theorem p7 : Nat.Prime 7 := by norm_num
private theorem p3 : Nat.Prime 3 := by norm_num
private theorem p47 : Nat.Prime 47 := by norm_num
private theorem p1693 : Nat.Prime 1693 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p53 : Nat.Prime 53 := by norm_num
private theorem p107 : Nat.Prime 107 :=
  certified_prime (a:=2) (f:=[(2, 1), (53, 1)]) (.cons p2 (.cons p53 .nil)) (by decide +kernel)
private theorem p2141 : Nat.Prime 2141 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (107, 1)]) (.cons p2 (.cons p5 (.cons p107 .nil))) (by decide +kernel)
private theorem p4283 : Nat.Prime 4283 :=
  certified_prime (a:=2) (f:=[(2, 1), (2141, 1)]) (.cons p2 (.cons p2141 .nil)) (by decide +kernel)
private theorem p14502239 : Nat.Prime 14502239 :=
  certified_prime (a:=11) (f:=[(2, 1), (1693, 1), (4283, 1)]) (.cons p2 (.cons p1693 (.cons p4283 .nil))) (by decide +kernel)
private theorem p8121253841 : Nat.Prime 8121253841 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 4), (5, 1), (7, 1), (14502239, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p14502239 .nil)))) (by decide +kernel)
private theorem p17 : Nat.Prime 17 := by norm_num
private theorem p103 : Nat.Prime 103 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p619 : Nat.Prime 619 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p103 .nil))) (by decide +kernel)
private theorem p641 : Nat.Prime 641 :=
  certified_prime (a:=3) (f:=[(2, 7), (5, 1)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p1283 : Nat.Prime 1283 :=
  certified_prime (a:=2) (f:=[(2, 1), (641, 1)]) (.cons p2 (.cons p641 .nil)) (by decide +kernel)
private theorem p71 : Nat.Prime 71 := by norm_num
private theorem p5113 : Nat.Prime 5113 :=
  certified_prime (a:=19) (f:=[(2, 3), (3, 2), (71, 1)]) (.cons p2 (.cons p3 (.cons p71 .nil))) (by decide +kernel)
private theorem p8121254003 : Nat.Prime 8121254003 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (619, 1), (1283, 1), (5113, 1)]) (.cons p2 (.cons p619 (.cons p1283 (.cons p5113 .nil)))) (by decide +kernel)
private theorem row22528 : Covered 22528 22529 :=
  one (certified_pair (j:=22528) (d:=81) p8121253841 p8121254003 (by decide +kernel))
private theorem p11 : Nat.Prime 11 := by norm_num
private theorem p241 : Nat.Prime 241 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p9011 : Nat.Prime 9011 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (17, 1), (53, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p53 .nil)))) (by decide +kernel)
private theorem p8121974741 : Nat.Prime 8121974741 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (17, 1), (241, 1), (9011, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p17 (.cons p241 (.cons p9011 .nil)))))) (by decide +kernel)
private theorem p23 : Nat.Prime 23 := by norm_num
private theorem p139 : Nat.Prime 139 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p7507 : Nat.Prime 7507 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (139, 1)]) (.cons p2 (.cons p3 (.cons p139 .nil))) (by decide +kernel)
private theorem p5179831 : Nat.Prime 5179831 :=
  certified_prime (a:=23) (f:=[(2, 1), (3, 1), (5, 1), (23, 1), (7507, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p7507 .nil))))) (by decide +kernel)
private theorem p580141073 : Nat.Prime 580141073 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (5179831, 1)]) (.cons p2 (.cons p7 (.cons p5179831 .nil))) (by decide +kernel)
private theorem p8121975023 : Nat.Prime 8121975023 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (580141073, 1)]) (.cons p2 (.cons p7 (.cons p580141073 .nil))) (by decide +kernel)
private theorem row22529 : Covered 22529 22530 :=
  one (certified_pair (j:=22529) (d:=141) p8121974741 p8121975023 (by decide +kernel))
private theorem p37 : Nat.Prime 37 := by norm_num
private theorem p149 : Nat.Prime 149 :=
  certified_prime (a:=2) (f:=[(2, 2), (37, 1)]) (.cons p2 (.cons p37 .nil)) (by decide +kernel)
private theorem p13 : Nat.Prime 13 := by norm_num
private theorem p1171 : Nat.Prime 1171 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p43 : Nat.Prime 43 := by norm_num
private theorem p431 : Nat.Prime 431 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p43 .nil))) (by decide +kernel)
private theorem p7759 : Nat.Prime 7759 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (431, 1)]) (.cons p2 (.cons p3 (.cons p431 .nil))) (by decide +kernel)
private theorem p8122695367 : Nat.Prime 8122695367 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (149, 1), (1171, 1), (7759, 1)]) (.cons p2 (.cons p3 (.cons p149 (.cons p1171 (.cons p7759 .nil))))) (by decide +kernel)
private theorem p59 : Nat.Prime 59 := by norm_num
private theorem p569 : Nat.Prime 569 :=
  certified_prime (a:=3) (f:=[(2, 3), (71, 1)]) (.cons p2 (.cons p71 .nil)) (by decide +kernel)
private theorem p6829 : Nat.Prime 6829 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (569, 1)]) (.cons p2 (.cons p3 (.cons p569 .nil))) (by decide +kernel)
private theorem p764849 : Nat.Prime 764849 :=
  certified_prime (a:=6) (f:=[(2, 4), (7, 1), (6829, 1)]) (.cons p2 (.cons p7 (.cons p6829 .nil))) (by decide +kernel)
private theorem p8122696381 : Nat.Prime 8122696381 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (59, 1), (764849, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p59 (.cons p764849 .nil))))) (by decide +kernel)
private theorem row22530 : Covered 22530 22531 :=
  one (certified_pair (j:=22530) (d:=507) p8122695367 p8122696381 (by decide +kernel))
private theorem p97 : Nat.Prime 97 := by norm_num
private theorem p131 : Nat.Prime 131 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p263 : Nat.Prime 263 :=
  certified_prime (a:=5) (f:=[(2, 1), (131, 1)]) (.cons p2 (.cons p131 .nil)) (by decide +kernel)
private theorem p67 : Nat.Prime 67 := by norm_num
private theorem p7237 : Nat.Prime 7237 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (67, 1)]) (.cons p2 (.cons p3 (.cons p67 .nil))) (by decide +kernel)
private theorem p8123416709 : Nat.Prime 8123416709 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 1), (97, 1), (263, 1), (7237, 1)]) (.cons p2 (.cons p11 (.cons p97 (.cons p263 (.cons p7237 .nil))))) (by decide +kernel)
private theorem p41 : Nat.Prime 41 := by norm_num
private theorem p83 : Nat.Prime 83 := by norm_num
private theorem p997 : Nat.Prime 997 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p83 .nil))) (by decide +kernel)
private theorem p23929 : Nat.Prime 23929 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (997, 1)]) (.cons p2 (.cons p3 (.cons p997 .nil))) (by decide +kernel)
private theorem p49533031 : Nat.Prime 49533031 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (23, 1), (23929, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p23929 .nil))))) (by decide +kernel)
private theorem p4061708543 : Nat.Prime 4061708543 :=
  certified_prime (a:=5) (f:=[(2, 1), (41, 1), (49533031, 1)]) (.cons p2 (.cons p41 (.cons p49533031 .nil))) (by decide +kernel)
private theorem p8123417087 : Nat.Prime 8123417087 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (4061708543, 1)]) (.cons p2 (.cons p4061708543 .nil)) (by decide +kernel)
private theorem row22531 : Covered 22531 22532 :=
  one (certified_pair (j:=22531) (d:=189) p8123416709 p8123417087 (by decide +kernel))
private theorem p1021 : Nat.Prime 1021 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p1093 : Nat.Prime 1093 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p1015517231 : Nat.Prime 1015517231 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (7, 1), (13, 1), (1021, 1), (1093, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p1021 (.cons p1093 .nil)))))) (by decide +kernel)
private theorem p8124137849 : Nat.Prime 8124137849 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (1015517231, 1)]) (.cons p2 (.cons p1015517231 .nil)) (by decide +kernel)
private theorem p257 : Nat.Prime 257 :=
  certified_prime (a:=3) (f:=[(2, 8)]) (.cons p2 .nil) (by decide +kernel)
private theorem p29 : Nat.Prime 29 := by norm_num
private theorem p349 : Nat.Prime 349 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p77479 : Nat.Prime 77479 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (37, 1), (349, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p349 .nil)))) (by decide +kernel)
private theorem p238945237 : Nat.Prime 238945237 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (257, 1), (77479, 1)]) (.cons p2 (.cons p3 (.cons p257 (.cons p77479 .nil)))) (by decide +kernel)
private theorem p8124138059 : Nat.Prime 8124138059 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (17, 1), (238945237, 1)]) (.cons p2 (.cons p17 (.cons p238945237 .nil))) (by decide +kernel)
private theorem row22532 : Covered 22532 22533 :=
  one (certified_pair (j:=22532) (d:=105) p8124137849 p8124138059 (by decide +kernel))
private theorem p3761 : Nat.Prime 3761 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (47, 1)]) (.cons p2 (.cons p5 (.cons p47 .nil))) (by decide +kernel)
private theorem p7523 : Nat.Prime 7523 :=
  certified_prime (a:=2) (f:=[(2, 1), (3761, 1)]) (.cons p2 (.cons p3761 .nil)) (by decide +kernel)
private theorem p541657 : Nat.Prime 541657 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 2), (7523, 1)]) (.cons p2 (.cons p3 (.cons p7523 .nil))) (by decide +kernel)
private theorem p2166629 : Nat.Prime 2166629 :=
  certified_prime (a:=2) (f:=[(2, 2), (541657, 1)]) (.cons p2 (.cons p541657 .nil)) (by decide +kernel)
private theorem p8124858751 : Nat.Prime 8124858751 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (5, 4), (2166629, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2166629 .nil)))) (by decide +kernel)
private theorem p313 : Nat.Prime 313 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p1879 : Nat.Prime 1879 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (313, 1)]) (.cons p2 (.cons p3 (.cons p313 .nil))) (by decide +kernel)
private theorem p7517 : Nat.Prime 7517 :=
  certified_prime (a:=2) (f:=[(2, 2), (1879, 1)]) (.cons p2 (.cons p1879 .nil)) (by decide +kernel)
private theorem p2089727 : Nat.Prime 2089727 :=
  certified_prime (a:=5) (f:=[(2, 1), (139, 1), (7517, 1)]) (.cons p2 (.cons p139 (.cons p7517 .nil))) (by decide +kernel)
private theorem p12538363 : Nat.Prime 12538363 :=
  certified_prime (a:=14) (f:=[(2, 1), (3, 1), (2089727, 1)]) (.cons p2 (.cons p3 (.cons p2089727 .nil))) (by decide +kernel)
private theorem p75230179 : Nat.Prime 75230179 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (12538363, 1)]) (.cons p2 (.cons p3 (.cons p12538363 .nil))) (by decide +kernel)
private theorem p8124859333 : Nat.Prime 8124859333 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 2), (3, 3), (75230179, 1)]) (.cons p2 (.cons p3 (.cons p75230179 .nil))) (by decide +kernel)
private theorem row22533 : Covered 22533 22534 :=
  one (certified_pair (j:=22533) (d:=291) p8124858751 p8124859333 (by decide +kernel))
private theorem p19 : Nat.Prime 19 := by norm_num
private theorem p127 : Nat.Prime 127 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p509 : Nat.Prime 509 :=
  certified_prime (a:=2) (f:=[(2, 2), (127, 1)]) (.cons p2 (.cons p127 .nil)) (by decide +kernel)
private theorem p1019 : Nat.Prime 1019 :=
  certified_prime (a:=2) (f:=[(2, 1), (509, 1)]) (.cons p2 (.cons p509 .nil)) (by decide +kernel)
private theorem p2031394843 : Nat.Prime 2031394843 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 3), (19, 1), (29, 1), (67, 1), (1019, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p29 (.cons p67 (.cons p1019 .nil)))))) (by decide +kernel)
private theorem p8125579373 : Nat.Prime 8125579373 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (2031394843, 1)]) (.cons p2 (.cons p2031394843 .nil)) (by decide +kernel)
private theorem p601 : Nat.Prime 601 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p9559507 : Nat.Prime 9559507 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (241, 1), (601, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p241 (.cons p601 .nil))))) (by decide +kernel)
private theorem p8125580951 : Nat.Prime 8125580951 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (5, 2), (17, 1), (9559507, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p9559507 .nil)))) (by decide +kernel)
private theorem row22534 : Covered 22534 22535 :=
  one (certified_pair (j:=22534) (d:=789) p8125579373 p8125580951 (by decide +kernel))
private theorem p233 : Nat.Prime 233 :=
  certified_prime (a:=3) (f:=[(2, 3), (29, 1)]) (.cons p2 (.cons p29 .nil)) (by decide +kernel)
private theorem p239 : Nat.Prime 239 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p7 (.cons p17 .nil))) (by decide +kernel)
private theorem p1025789 : Nat.Prime 1025789 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (37, 1), (239, 1)]) (.cons p2 (.cons p29 (.cons p37 (.cons p239 .nil)))) (by decide +kernel)
private theorem p8126300459 : Nat.Prime 8126300459 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (17, 1), (233, 1), (1025789, 1)]) (.cons p2 (.cons p17 (.cons p233 (.cons p1025789 .nil)))) (by decide +kernel)
private theorem p379 : Nat.Prime 379 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p6823 : Nat.Prime 6823 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (379, 1)]) (.cons p2 (.cons p3 (.cons p379 .nil))) (by decide +kernel)
private theorem p8126302169 : Nat.Prime 8126302169 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (53, 3), (6823, 1)]) (.cons p2 (.cons p53 (.cons p6823 .nil))) (by decide +kernel)
private theorem row22535 : Covered 22535 22536 :=
  one (certified_pair (j:=22535) (d:=855) p8126300459 p8126302169 (by decide +kernel))
private theorem p449 : Nat.Prime 449 :=
  certified_prime (a:=3) (f:=[(2, 6), (7, 1)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p557 : Nat.Prime 557 :=
  certified_prime (a:=2) (f:=[(2, 2), (139, 1)]) (.cons p2 (.cons p139 .nil)) (by decide +kernel)
private theorem p677 : Nat.Prime 677 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 2)]) (.cons p2 (.cons p13 .nil)) (by decide +kernel)
private theorem p8127022129 : Nat.Prime 8127022129 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 4), (3, 1), (449, 1), (557, 1), (677, 1)]) (.cons p2 (.cons p3 (.cons p449 (.cons p557 (.cons p677 .nil))))) (by decide +kernel)
private theorem p73 : Nat.Prime 73 := by norm_num
private theorem p3797 : Nat.Prime 3797 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (73, 1)]) (.cons p2 (.cons p13 (.cons p73 .nil))) (by decide +kernel)
private theorem p1354503811 : Nat.Prime 1354503811 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (23, 1), (47, 1), (3797, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p23 (.cons p47 (.cons p3797 .nil))))))) (by decide +kernel)
private theorem p8127022867 : Nat.Prime 8127022867 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (1354503811, 1)]) (.cons p2 (.cons p3 (.cons p1354503811 .nil))) (by decide +kernel)
private theorem row22536 : Covered 22536 22537 :=
  one (certified_pair (j:=22536) (d:=369) p8127022129 p8127022867 (by decide +kernel))
private theorem p101 : Nat.Prime 101 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p809 : Nat.Prime 809 :=
  certified_prime (a:=3) (f:=[(2, 3), (101, 1)]) (.cons p2 (.cons p101 .nil)) (by decide +kernel)
private theorem p165037 : Nat.Prime 165037 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (17, 1), (809, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p809 .nil)))) (by decide +kernel)
private theorem p5941333 : Nat.Prime 5941333 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (165037, 1)]) (.cons p2 (.cons p3 (.cons p165037 .nil))) (by decide +kernel)
private theorem p2031935887 : Nat.Prime 2031935887 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (19, 1), (5941333, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p5941333 .nil)))) (by decide +kernel)
private theorem p8127743549 : Nat.Prime 8127743549 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (2031935887, 1)]) (.cons p2 (.cons p2031935887 .nil)) (by decide +kernel)
private theorem p5569 : Nat.Prime 5569 :=
  certified_prime (a:=13) (f:=[(2, 6), (3, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p8127743879 : Nat.Prime 8127743879 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 1), (97, 1), (5569, 1), (7523, 1)]) (.cons p2 (.cons p97 (.cons p5569 (.cons p7523 .nil)))) (by decide +kernel)
private theorem row22537 : Covered 22537 22538 :=
  one (certified_pair (j:=22537) (d:=165) p8127743549 p8127743879 (by decide +kernel))
private theorem p1619 : Nat.Prime 1619 :=
  certified_prime (a:=2) (f:=[(2, 1), (809, 1)]) (.cons p2 (.cons p809 .nil)) (by decide +kernel)
private theorem p8128464731 : Nat.Prime 8128464731 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (23, 1), (83, 1), (263, 1), (1619, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p83 (.cons p263 (.cons p1619 .nil)))))) (by decide +kernel)
private theorem p701 : Nat.Prime 701 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (7, 1)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p22433 : Nat.Prime 22433 :=
  certified_prime (a:=3) (f:=[(2, 5), (701, 1)]) (.cons p2 (.cons p701 .nil)) (by decide +kernel)
private theorem p44867 : Nat.Prime 44867 :=
  certified_prime (a:=2) (f:=[(2, 1), (22433, 1)]) (.cons p2 (.cons p22433 .nil)) (by decide +kernel)
private theorem p15165047 : Nat.Prime 15165047 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 2), (44867, 1)]) (.cons p2 (.cons p13 (.cons p44867 .nil))) (by decide +kernel)
private theorem p8128465193 : Nat.Prime 8128465193 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (67, 1), (15165047, 1)]) (.cons p2 (.cons p67 (.cons p15165047 .nil))) (by decide +kernel)
private theorem row22538 : Covered 22538 22539 :=
  one (certified_pair (j:=22538) (d:=231) p8128464731 p8128465193 (by decide +kernel))
private theorem p38273 : Nat.Prime 38273 :=
  certified_prime (a:=3) (f:=[(2, 7), (13, 1), (23, 1)]) (.cons p2 (.cons p13 (.cons p23 .nil))) (by decide +kernel)
private theorem p22581071 : Nat.Prime 22581071 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (59, 1), (38273, 1)]) (.cons p2 (.cons p5 (.cons p59 (.cons p38273 .nil)))) (by decide +kernel)
private theorem p270972853 : Nat.Prime 270972853 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (22581071, 1)]) (.cons p2 (.cons p3 (.cons p22581071 .nil))) (by decide +kernel)
private theorem p8129185591 : Nat.Prime 8129185591 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (270972853, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p270972853 .nil)))) (by decide +kernel)
private theorem p113 : Nat.Prime 113 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p227 : Nat.Prime 227 :=
  certified_prime (a:=2) (f:=[(2, 1), (113, 1)]) (.cons p2 (.cons p113 .nil)) (by decide +kernel)
private theorem p307 : Nat.Prime 307 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p12281 : Nat.Prime 12281 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (307, 1)]) (.cons p2 (.cons p5 (.cons p307 .nil))) (by decide +kernel)
private theorem p8129186893 : Nat.Prime 8129186893 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 6), (227, 1), (12281, 1)]) (.cons p2 (.cons p3 (.cons p227 (.cons p12281 .nil)))) (by decide +kernel)
private theorem row22539 : Covered 22539 22540 :=
  one (certified_pair (j:=22539) (d:=651) p8129185591 p8129186893 (by decide +kernel))
private theorem p971 : Nat.Prime 971 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (97, 1)]) (.cons p2 (.cons p5 (.cons p97 .nil))) (by decide +kernel)
private theorem p31 : Nat.Prime 31 := by norm_num
private theorem p17299 : Nat.Prime 17299 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (31, 2)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p4064953619 : Nat.Prime 4064953619 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 2), (971, 1), (17299, 1)]) (.cons p2 (.cons p11 (.cons p971 (.cons p17299 .nil)))) (by decide +kernel)
private theorem p8129907239 : Nat.Prime 8129907239 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (4064953619, 1)]) (.cons p2 (.cons p4064953619 .nil)) (by decide +kernel)
private theorem p1223 : Nat.Prime 1223 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (47, 1)]) (.cons p2 (.cons p13 (.cons p47 .nil))) (by decide +kernel)
private theorem p163883 : Nat.Prime 163883 :=
  certified_prime (a:=2) (f:=[(2, 1), (67, 1), (1223, 1)]) (.cons p2 (.cons p67 (.cons p1223 .nil))) (by decide +kernel)
private theorem p2032476967 : Nat.Prime 2032476967 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (13, 1), (53, 1), (163883, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p53 (.cons p163883 .nil))))) (by decide +kernel)
private theorem p8129907869 : Nat.Prime 8129907869 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (2032476967, 1)]) (.cons p2 (.cons p2032476967 .nil)) (by decide +kernel)
private theorem row22540 : Covered 22540 22541 :=
  one (certified_pair (j:=22540) (d:=315) p8129907239 p8129907869 (by decide +kernel))
private theorem p827 : Nat.Prime 827 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (59, 1)]) (.cons p2 (.cons p7 (.cons p59 .nil))) (by decide +kernel)
private theorem p21503 : Nat.Prime 21503 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (827, 1)]) (.cons p2 (.cons p13 (.cons p827 .nil))) (by decide +kernel)
private theorem p211 : Nat.Prime 211 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p94529 : Nat.Prime 94529 :=
  certified_prime (a:=3) (f:=[(2, 6), (7, 1), (211, 1)]) (.cons p2 (.cons p7 (.cons p211 .nil))) (by decide +kernel)
private theorem p8130628349 : Nat.Prime 8130628349 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (21503, 1), (94529, 1)]) (.cons p2 (.cons p21503 (.cons p94529 .nil))) (by decide +kernel)
private theorem p251 : Nat.Prime 251 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 3)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p409 : Nat.Prime 409 :=
  certified_prime (a:=21) (f:=[(2, 3), (3, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p224951 : Nat.Prime 224951 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 2), (11, 1), (409, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p409 .nil)))) (by decide +kernel)
private theorem p16196473 : Nat.Prime 16196473 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (224951, 1)]) (.cons p2 (.cons p3 (.cons p224951 .nil))) (by decide +kernel)
private theorem p8130629447 : Nat.Prime 8130629447 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (251, 1), (16196473, 1)]) (.cons p2 (.cons p251 (.cons p16196473 .nil))) (by decide +kernel)
private theorem row22541 : Covered 22541 22542 :=
  one (certified_pair (j:=22541) (d:=549) p8130628349 p8130629447 (by decide +kernel))
private theorem p137 : Nat.Prime 137 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1)]) (.cons p2 (.cons p17 .nil)) (by decide +kernel)
private theorem p1117 : Nat.Prime 1117 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p9892153 : Nat.Prime 9892153 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 3), (41, 1), (1117, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p1117 .nil)))) (by decide +kernel)
private theorem p8131349767 : Nat.Prime 8131349767 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (137, 1), (9892153, 1)]) (.cons p2 (.cons p3 (.cons p137 (.cons p9892153 .nil)))) (by decide +kernel)
private theorem p821 : Nat.Prime 821 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (41, 1)]) (.cons p2 (.cons p5 (.cons p41 .nil))) (by decide +kernel)
private theorem p16421 : Nat.Prime 16421 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (821, 1)]) (.cons p2 (.cons p5 (.cons p821 .nil))) (by decide +kernel)
private theorem p8131350781 : Nat.Prime 8131350781 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 3), (5, 1), (7, 1), (131, 1), (16421, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p131 (.cons p16421 .nil)))))) (by decide +kernel)
private theorem row22542 : Covered 22542 22543 :=
  one (certified_pair (j:=22542) (d:=507) p8131349767 p8131350781 (by decide +kernel))
private theorem p193 : Nat.Prime 193 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p773 : Nat.Prime 773 :=
  certified_prime (a:=2) (f:=[(2, 2), (193, 1)]) (.cons p2 (.cons p193 .nil)) (by decide +kernel)
private theorem p293 : Nat.Prime 293 :=
  certified_prime (a:=2) (f:=[(2, 2), (73, 1)]) (.cons p2 (.cons p73 .nil)) (by decide +kernel)
private theorem p38677 : Nat.Prime 38677 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (11, 1), (293, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p293 .nil)))) (by decide +kernel)
private theorem p8132071313 : Nat.Prime 8132071313 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (17, 1), (773, 1), (38677, 1)]) (.cons p2 (.cons p17 (.cons p773 (.cons p38677 .nil)))) (by decide +kernel)
private theorem p7071367 : Nat.Prime 7071367 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (37, 1), (53, 1), (601, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p53 (.cons p601 .nil))))) (by decide +kernel)
private theorem p8132072051 : Nat.Prime 8132072051 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (5, 2), (23, 1), (7071367, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p7071367 .nil)))) (by decide +kernel)
private theorem row22543 : Covered 22543 22544 :=
  one (certified_pair (j:=22543) (d:=369) p8132071313 p8132072051 (by decide +kernel))
private theorem p153739 : Nat.Prime 153739 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 4), (13, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p73 .nil)))) (by decide +kernel)
private theorem p8132793101 : Nat.Prime 8132793101 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (5, 2), (23, 2), (153739, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p153739 .nil)))) (by decide +kernel)
private theorem p1193 : Nat.Prime 1193 :=
  certified_prime (a:=3) (f:=[(2, 3), (149, 1)]) (.cons p2 (.cons p149 .nil)) (by decide +kernel)
private theorem p56809 : Nat.Prime 56809 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 3), (263, 1)]) (.cons p2 (.cons p3 (.cons p263 .nil))) (by decide +kernel)
private theorem p568091 : Nat.Prime 568091 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (56809, 1)]) (.cons p2 (.cons p5 (.cons p56809 .nil))) (by decide +kernel)
private theorem p3408547 : Nat.Prime 3408547 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (568091, 1)]) (.cons p2 (.cons p3 (.cons p568091 .nil))) (by decide +kernel)
private theorem p8132793143 : Nat.Prime 8132793143 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (1193, 1), (3408547, 1)]) (.cons p2 (.cons p1193 (.cons p3408547 .nil))) (by decide +kernel)
private theorem row22544 : Covered 22544 22545 :=
  one (certified_pair (j:=22544) (d:=21) p8132793101 p8132793143 (by decide +kernel))
private theorem p52137913 : Nat.Prime 52137913 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (17, 2), (7517, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p7517 .nil)))) (by decide +kernel)
private theorem p8133514429 : Nat.Prime 8133514429 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (52137913, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p52137913 .nil)))) (by decide +kernel)
private theorem p547 : Nat.Prime 547 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p19211 : Nat.Prime 19211 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (17, 1), (113, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p113 .nil)))) (by decide +kernel)
private theorem p8133514759 : Nat.Prime 8133514759 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 1), (3, 2), (43, 1), (547, 1), (19211, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p547 (.cons p19211 .nil))))) (by decide +kernel)
private theorem row22545 : Covered 22545 22546 :=
  one (certified_pair (j:=22545) (d:=165) p8133514429 p8133514759 (by decide +kernel))
private theorem p593 : Nat.Prime 593 :=
  certified_prime (a:=3) (f:=[(2, 4), (37, 1)]) (.cons p2 (.cons p37 .nil)) (by decide +kernel)
private theorem p1187 : Nat.Prime 1187 :=
  certified_prime (a:=2) (f:=[(2, 1), (593, 1)]) (.cons p2 (.cons p593 .nil)) (by decide +kernel)
private theorem p18403249 : Nat.Prime 18403249 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 1), (17, 1), (19, 1), (1187, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p19 (.cons p1187 .nil))))) (by decide +kernel)
private theorem p8134236059 : Nat.Prime 8134236059 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (13, 1), (17, 1), (18403249, 1)]) (.cons p2 (.cons p13 (.cons p17 (.cons p18403249 .nil)))) (by decide +kernel)
private theorem p79 : Nat.Prime 79 := by norm_num
private theorem p1289 : Nat.Prime 1289 :=
  certified_prime (a:=6) (f:=[(2, 3), (7, 1), (23, 1)]) (.cons p2 (.cons p7 (.cons p23 .nil))) (by decide +kernel)
private theorem p10313 : Nat.Prime 10313 :=
  certified_prime (a:=3) (f:=[(2, 3), (1289, 1)]) (.cons p2 (.cons p1289 .nil)) (by decide +kernel)
private theorem p4888363 : Nat.Prime 4888363 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (79, 1), (10313, 1)]) (.cons p2 (.cons p3 (.cons p79 (.cons p10313 .nil)))) (by decide +kernel)
private theorem p78213809 : Nat.Prime 78213809 :=
  certified_prime (a:=3) (f:=[(2, 4), (4888363, 1)]) (.cons p2 (.cons p4888363 .nil)) (by decide +kernel)
private theorem p8134236137 : Nat.Prime 8134236137 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (13, 1), (78213809, 1)]) (.cons p2 (.cons p13 (.cons p78213809 .nil))) (by decide +kernel)
private theorem row22546 : Covered 22546 22547 :=
  one (certified_pair (j:=22546) (d:=39) p8134236059 p8134236137 (by decide +kernel))
private theorem p3221 : Nat.Prime 3221 :=
  certified_prime (a:=10) (f:=[(2, 2), (5, 1), (7, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p23 .nil)))) (by decide +kernel)
private theorem p8134957601 : Nat.Prime 8134957601 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 5), (5, 2), (7, 1), (11, 1), (41, 1), (3221, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p41 (.cons p3221 .nil)))))) (by decide +kernel)
private theorem p743 : Nat.Prime 743 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (53, 1)]) (.cons p2 (.cons p7 (.cons p53 .nil))) (by decide +kernel)
private theorem p1487 : Nat.Prime 1487 :=
  certified_prime (a:=5) (f:=[(2, 1), (743, 1)]) (.cons p2 (.cons p743 .nil)) (by decide +kernel)
private theorem p5783 : Nat.Prime 5783 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 2), (59, 1)]) (.cons p2 (.cons p7 (.cons p59 .nil))) (by decide +kernel)
private theorem p8134957667 : Nat.Prime 8134957667 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (11, 1), (43, 1), (1487, 1), (5783, 1)]) (.cons p2 (.cons p11 (.cons p43 (.cons p1487 (.cons p5783 .nil))))) (by decide +kernel)
private theorem row22547 : Covered 22547 22548 :=
  one (certified_pair (j:=22547) (d:=33) p8134957601 p8134957667 (by decide +kernel))
private theorem p2857 : Nat.Prime 2857 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p1031 : Nat.Prime 1031 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (103, 1)]) (.cons p2 (.cons p5 (.cons p103 .nil))) (by decide +kernel)
private theorem p2063 : Nat.Prime 2063 :=
  certified_prime (a:=5) (f:=[(2, 1), (1031, 1)]) (.cons p2 (.cons p1031 .nil)) (by decide +kernel)
private theorem p4127 : Nat.Prime 4127 :=
  certified_prime (a:=5) (f:=[(2, 1), (2063, 1)]) (.cons p2 (.cons p2063 .nil)) (by decide +kernel)
private theorem p8135678911 : Nat.Prime 8135678911 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (23, 1), (2857, 1), (4127, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p2857 (.cons p4127 .nil)))))) (by decide +kernel)
private theorem p491 : Nat.Prime 491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 2)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p1871 : Nat.Prime 1871 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (11, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p17 .nil)))) (by decide +kernel)
private theorem p460267 : Nat.Prime 460267 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (41, 1), (1871, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p1871 .nil)))) (by decide +kernel)
private theorem p8135679493 : Nat.Prime 8135679493 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 2), (491, 1), (460267, 1)]) (.cons p2 (.cons p3 (.cons p491 (.cons p460267 .nil)))) (by decide +kernel)
private theorem row22548 : Covered 22548 22549 :=
  one (certified_pair (j:=22548) (d:=291) p8135678911 p8135679493 (by decide +kernel))
private theorem p11657 : Nat.Prime 11657 :=
  certified_prime (a:=3) (f:=[(2, 3), (31, 1), (47, 1)]) (.cons p2 (.cons p31 (.cons p47 .nil))) (by decide +kernel)
private theorem p7646993 : Nat.Prime 7646993 :=
  certified_prime (a:=3) (f:=[(2, 4), (41, 1), (11657, 1)]) (.cons p2 (.cons p41 (.cons p11657 .nil))) (by decide +kernel)
private theorem p8136400553 : Nat.Prime 8136400553 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (7, 1), (19, 1), (7646993, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p7646993 .nil)))) (by decide +kernel)
private theorem p10333 : Nat.Prime 10333 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (7, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p41 .nil)))) (by decide +kernel)
private theorem p41333 : Nat.Prime 41333 :=
  certified_prime (a:=2) (f:=[(2, 2), (10333, 1)]) (.cons p2 (.cons p10333 .nil)) (by decide +kernel)
private theorem p8136401051 : Nat.Prime 8136401051 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (5, 2), (31, 1), (127, 1), (41333, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p127 (.cons p41333 .nil))))) (by decide +kernel)
private theorem row22549 : Covered 22549 22550 :=
  one (certified_pair (j:=22549) (d:=249) p8136400553 p8136401051 (by decide +kernel))
private theorem p151 : Nat.Prime 151 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p907 : Nat.Prime 907 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p151 .nil))) (by decide +kernel)
private theorem p5443 : Nat.Prime 5443 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (907, 1)]) (.cons p2 (.cons p3 (.cons p907 .nil))) (by decide +kernel)
private theorem p173 : Nat.Prime 173 :=
  certified_prime (a:=2) (f:=[(2, 2), (43, 1)]) (.cons p2 (.cons p43 .nil)) (by decide +kernel)
private theorem p6229 : Nat.Prime 6229 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (173, 1)]) (.cons p2 (.cons p3 (.cons p173 .nil))) (by decide +kernel)
private theorem p149497 : Nat.Prime 149497 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (6229, 1)]) (.cons p2 (.cons p3 (.cons p6229 .nil))) (by decide +kernel)
private theorem p8137121711 : Nat.Prime 8137121711 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (5, 1), (5443, 1), (149497, 1)]) (.cons p2 (.cons p5 (.cons p5443 (.cons p149497 .nil)))) (by decide +kernel)
private theorem p7211 : Nat.Prime 7211 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (103, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p103 .nil)))) (by decide +kernel)
private theorem p163 : Nat.Prime 163 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 4)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p653 : Nat.Prime 653 :=
  certified_prime (a:=2) (f:=[(2, 2), (163, 1)]) (.cons p2 (.cons p163 .nil)) (by decide +kernel)
private theorem p23509 : Nat.Prime 23509 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (653, 1)]) (.cons p2 (.cons p3 (.cons p653 .nil))) (by decide +kernel)
private theorem p2034280789 : Nat.Prime 2034280789 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7211, 1), (23509, 1)]) (.cons p2 (.cons p3 (.cons p7211 (.cons p23509 .nil)))) (by decide +kernel)
private theorem p8137123157 : Nat.Prime 8137123157 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (2034280789, 1)]) (.cons p2 (.cons p2034280789 .nil)) (by decide +kernel)
private theorem row22550 : Covered 22550 22551 :=
  one (certified_pair (j:=22550) (d:=723) p8137121711 p8137123157 (by decide +kernel))
private theorem p1153 : Nat.Prime 1153 :=
  certified_prime (a:=5) (f:=[(2, 7), (3, 2)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p15277 : Nat.Prime 15277 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (19, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p67 .nil)))) (by decide +kernel)
private theorem p8137844023 : Nat.Prime 8137844023 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (1153, 1), (15277, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p1153 (.cons p15277 .nil)))))) (by decide +kernel)
private theorem p77761 : Nat.Prime 77761 :=
  certified_prime (a:=11) (f:=[(2, 6), (3, 5), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p8137844173 : Nat.Prime 8137844173 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 4), (17, 1), (19, 1), (77761, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p19 (.cons p77761 .nil))))) (by decide +kernel)
private theorem row22551 : Covered 22551 22552 :=
  one (certified_pair (j:=22551) (d:=75) p8137844023 p8137844173 (by decide +kernel))
private theorem p571 : Nat.Prime 571 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p813856579 : Nat.Prime 813856579 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (31, 1), (79, 1), (97, 1), (571, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p79 (.cons p97 (.cons p571 .nil)))))) (by decide +kernel)
private theorem p8138565791 : Nat.Prime 8138565791 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (5, 1), (813856579, 1)]) (.cons p2 (.cons p5 (.cons p813856579 .nil))) (by decide +kernel)
private theorem p1049 : Nat.Prime 1049 :=
  certified_prime (a:=3) (f:=[(2, 3), (131, 1)]) (.cons p2 (.cons p131 .nil)) (by decide +kernel)
private theorem p8138565797 : Nat.Prime 8138565797 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (43, 2), (1049, 2)]) (.cons p2 (.cons p43 (.cons p1049 .nil))) (by decide +kernel)
private theorem row22552 : Covered 22552 22553 :=
  one (certified_pair (j:=22552) (d:=3) p8138565791 p8138565797 (by decide +kernel))
private theorem p141307 : Nat.Prime 141307 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (2141, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p2141 .nil)))) (by decide +kernel)
private theorem p2260913 : Nat.Prime 2260913 :=
  certified_prime (a:=3) (f:=[(2, 4), (141307, 1)]) (.cons p2 (.cons p141307 .nil)) (by decide +kernel)
private theorem p813928681 : Nat.Prime 813928681 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (5, 1), (2260913, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2260913 .nil)))) (by decide +kernel)
private theorem p8139286811 : Nat.Prime 8139286811 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (813928681, 1)]) (.cons p2 (.cons p5 (.cons p813928681 .nil))) (by decide +kernel)
private theorem p644747 : Nat.Prime 644747 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 3), (47, 1)]) (.cons p2 (.cons p19 (.cons p47 .nil))) (by decide +kernel)
private theorem p3868483 : Nat.Prime 3868483 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (644747, 1)]) (.cons p2 (.cons p3 (.cons p644747 .nil))) (by decide +kernel)
private theorem p8139288233 : Nat.Prime 8139288233 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (263, 1), (3868483, 1)]) (.cons p2 (.cons p263 (.cons p3868483 .nil))) (by decide +kernel)
private theorem row22553 : Covered 22553 22554 :=
  one (certified_pair (j:=22553) (d:=711) p8139286811 p8139288233 (by decide +kernel))
private theorem p1009 : Nat.Prime 1009 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p12109 : Nat.Prime 12109 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (1009, 1)]) (.cons p2 (.cons p3 (.cons p1009 .nil))) (by decide +kernel)
private theorem p8140008853 : Nat.Prime 8140008853 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 2), (3, 2), (71, 1), (263, 1), (12109, 1)]) (.cons p2 (.cons p3 (.cons p71 (.cons p263 (.cons p12109 .nil))))) (by decide +kernel)
private theorem p191 : Nat.Prime 191 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 1), (19, 1)]) (.cons p2 (.cons p5 (.cons p19 .nil))) (by decide +kernel)
private theorem p3499 : Nat.Prime 3499 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p53 .nil)))) (by decide +kernel)
private theorem p1336619 : Nat.Prime 1336619 :=
  certified_prime (a:=2) (f:=[(2, 1), (191, 1), (3499, 1)]) (.cons p2 (.cons p191 (.cons p3499 .nil))) (by decide +kernel)
private theorem p8140009711 : Nat.Prime 8140009711 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (29, 1), (1336619, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p29 (.cons p1336619 .nil)))))) (by decide +kernel)
private theorem row22554 : Covered 22554 22555 :=
  one (certified_pair (j:=22554) (d:=429) p8140008853 p8140009711 (by decide +kernel))
private theorem p277 : Nat.Prime 277 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p3929 : Nat.Prime 3929 :=
  certified_prime (a:=3) (f:=[(2, 3), (491, 1)]) (.cons p2 (.cons p491 .nil)) (by decide +kernel)
private theorem p119716631 : Nat.Prime 119716631 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (11, 1), (277, 1), (3929, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p277 (.cons p3929 .nil))))) (by decide +kernel)
private theorem p8140730909 : Nat.Prime 8140730909 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (17, 1), (119716631, 1)]) (.cons p2 (.cons p17 (.cons p119716631 .nil))) (by decide +kernel)
private theorem p2939 : Nat.Prime 2939 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (113, 1)]) (.cons p2 (.cons p13 (.cons p113 .nil))) (by decide +kernel)
private theorem p5879 : Nat.Prime 5879 :=
  certified_prime (a:=11) (f:=[(2, 1), (2939, 1)]) (.cons p2 (.cons p2939 .nil)) (by decide +kernel)
private theorem p928883 : Nat.Prime 928883 :=
  certified_prime (a:=2) (f:=[(2, 1), (79, 1), (5879, 1)]) (.cons p2 (.cons p79 (.cons p5879 .nil))) (by decide +kernel)
private theorem p13004363 : Nat.Prime 13004363 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (928883, 1)]) (.cons p2 (.cons p7 (.cons p928883 .nil))) (by decide +kernel)
private theorem p8140731239 : Nat.Prime 8140731239 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (313, 1), (13004363, 1)]) (.cons p2 (.cons p313 (.cons p13004363 .nil))) (by decide +kernel)
private theorem row22555 : Covered 22555 22556 :=
  one (certified_pair (j:=22555) (d:=165) p8140730909 p8140731239 (by decide +kernel))
private theorem p383 : Nat.Prime 383 :=
  certified_prime (a:=5) (f:=[(2, 1), (191, 1)]) (.cons p2 (.cons p191 .nil)) (by decide +kernel)
private theorem p4597 : Nat.Prime 4597 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (383, 1)]) (.cons p2 (.cons p3 (.cons p383 .nil))) (by decide +kernel)
private theorem p2699 : Nat.Prime 2699 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (71, 1)]) (.cons p2 (.cons p19 (.cons p71 .nil))) (by decide +kernel)
private theorem p5399 : Nat.Prime 5399 :=
  certified_prime (a:=7) (f:=[(2, 1), (2699, 1)]) (.cons p2 (.cons p2699 .nil)) (by decide +kernel)
private theorem p10799 : Nat.Prime 10799 :=
  certified_prime (a:=19) (f:=[(2, 1), (5399, 1)]) (.cons p2 (.cons p5399 .nil)) (by decide +kernel)
private theorem p8141452493 : Nat.Prime 8141452493 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (41, 1), (4597, 1), (10799, 1)]) (.cons p2 (.cons p41 (.cons p4597 (.cons p10799 .nil)))) (by decide +kernel)
private theorem p2381 : Nat.Prime 2381 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p1583 : Nat.Prime 1583 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (113, 1)]) (.cons p2 (.cons p7 (.cons p113 .nil))) (by decide +kernel)
private theorem p56989 : Nat.Prime 56989 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (1583, 1)]) (.cons p2 (.cons p3 (.cons p1583 .nil))) (by decide +kernel)
private theorem p1709671 : Nat.Prime 1709671 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (56989, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p56989 .nil)))) (by decide +kernel)
private theorem p8141453303 : Nat.Prime 8141453303 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (2381, 1), (1709671, 1)]) (.cons p2 (.cons p2381 (.cons p1709671 .nil))) (by decide +kernel)
private theorem row22556 : Covered 22556 22557 :=
  one (certified_pair (j:=22556) (d:=405) p8141452493 p8141453303 (by decide +kernel))
private theorem p1423 : Nat.Prime 1423 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (79, 1)]) (.cons p2 (.cons p3 (.cons p79 .nil))) (by decide +kernel)
private theorem p5693 : Nat.Prime 5693 :=
  certified_prime (a:=2) (f:=[(2, 2), (1423, 1)]) (.cons p2 (.cons p1423 .nil)) (by decide +kernel)
private theorem p56542877 : Nat.Prime 56542877 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (191, 1), (5693, 1)]) (.cons p2 (.cons p13 (.cons p191 (.cons p5693 .nil)))) (by decide +kernel)
private theorem p8142174289 : Nat.Prime 8142174289 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 4), (3, 2), (56542877, 1)]) (.cons p2 (.cons p3 (.cons p56542877 .nil))) (by decide +kernel)
private theorem p61 : Nat.Prime 61 := by norm_num
private theorem p367 : Nat.Prime 367 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p61 .nil))) (by decide +kernel)
private theorem p3671 : Nat.Prime 3671 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (367, 1)]) (.cons p2 (.cons p5 (.cons p367 .nil))) (by decide +kernel)
private theorem p184831 : Nat.Prime 184831 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (61, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p61 (.cons p101 .nil))))) (by decide +kernel)
private theorem p1357029203 : Nat.Prime 1357029203 :=
  certified_prime (a:=2) (f:=[(2, 1), (3671, 1), (184831, 1)]) (.cons p2 (.cons p3671 (.cons p184831 .nil))) (by decide +kernel)
private theorem p8142175219 : Nat.Prime 8142175219 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (1357029203, 1)]) (.cons p2 (.cons p3 (.cons p1357029203 .nil))) (by decide +kernel)
private theorem row22557 : Covered 22557 22558 :=
  one (certified_pair (j:=22557) (d:=465) p8142174289 p8142175219 (by decide +kernel))
private theorem p389 : Nat.Prime 389 :=
  certified_prime (a:=2) (f:=[(2, 2), (97, 1)]) (.cons p2 (.cons p97 .nil)) (by decide +kernel)
private theorem p140394769 : Nat.Prime 140394769 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 1), (73, 1), (103, 1), (389, 1)]) (.cons p2 (.cons p3 (.cons p73 (.cons p103 (.cons p389 .nil))))) (by decide +kernel)
private theorem p8142896603 : Nat.Prime 8142896603 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (29, 1), (140394769, 1)]) (.cons p2 (.cons p29 (.cons p140394769 .nil))) (by decide +kernel)
private theorem p281 : Nat.Prime 281 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (7, 1)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p13669 : Nat.Prime 13669 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (17, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p67 .nil)))) (by decide +kernel)
private theorem p8142896681 : Nat.Prime 8142896681 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (53, 1), (281, 1), (13669, 1)]) (.cons p2 (.cons p5 (.cons p53 (.cons p281 (.cons p13669 .nil))))) (by decide +kernel)
private theorem row22558 : Covered 22558 22559 :=
  one (certified_pair (j:=22558) (d:=39) p8142896603 p8142896681 (by decide +kernel))
private theorem p397 : Nat.Prime 397 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p6353 : Nat.Prime 6353 :=
  certified_prime (a:=3) (f:=[(2, 4), (397, 1)]) (.cons p2 (.cons p397 .nil)) (by decide +kernel)
private theorem p8143618463 : Nat.Prime 8143618463 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (19, 1), (61, 1), (79, 1), (6353, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p61 (.cons p79 (.cons p6353 .nil)))))) (by decide +kernel)
private theorem p167 : Nat.Prime 167 :=
  certified_prime (a:=5) (f:=[(2, 1), (83, 1)]) (.cons p2 (.cons p83 .nil)) (by decide +kernel)
private theorem p278891 : Nat.Prime 278891 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (167, 2)]) (.cons p2 (.cons p5 (.cons p167 .nil))) (by decide +kernel)
private theorem p5577821 : Nat.Prime 5577821 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (278891, 1)]) (.cons p2 (.cons p5 (.cons p278891 .nil))) (by decide +kernel)
private theorem p8143618661 : Nat.Prime 8143618661 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (73, 1), (5577821, 1)]) (.cons p2 (.cons p5 (.cons p73 (.cons p5577821 .nil)))) (by decide +kernel)
private theorem row22559 : Covered 22559 22560 :=
  one (certified_pair (j:=22559) (d:=99) p8143618463 p8143618661 (by decide +kernel))
private theorem p6494689 : Nat.Prime 6494689 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 3), (7517, 1)]) (.cons p2 (.cons p3 (.cons p7517 .nil))) (by decide +kernel)
private theorem p8144340007 : Nat.Prime 8144340007 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (19, 1), (6494689, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p19 (.cons p6494689 .nil))))) (by decide +kernel)
private theorem p1789 : Nat.Prime 1789 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (149, 1)]) (.cons p2 (.cons p3 (.cons p149 .nil))) (by decide +kernel)
private theorem p17891 : Nat.Prime 17891 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (1789, 1)]) (.cons p2 (.cons p5 (.cons p1789 .nil))) (by decide +kernel)
private theorem p8144341021 : Nat.Prime 8144341021 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 4), (5, 1), (281, 1), (17891, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p281 (.cons p17891 .nil))))) (by decide +kernel)
private theorem row22560 : Covered 22560 22561 :=
  one (certified_pair (j:=22560) (d:=507) p8144340007 p8144341021 (by decide +kernel))
private theorem p643 : Nat.Prime 643 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p107 .nil))) (by decide +kernel)
private theorem p20431 : Nat.Prime 20431 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (227, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p227 .nil)))) (by decide +kernel)
private theorem p204311 : Nat.Prime 204311 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (20431, 1)]) (.cons p2 (.cons p5 (.cons p20431 .nil))) (by decide +kernel)
private theorem p8145062327 : Nat.Prime 8145062327 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (31, 1), (643, 1), (204311, 1)]) (.cons p2 (.cons p31 (.cons p643 (.cons p204311 .nil)))) (by decide +kernel)
private theorem p317 : Nat.Prime 317 :=
  certified_prime (a:=2) (f:=[(2, 2), (79, 1)]) (.cons p2 (.cons p79 .nil)) (by decide +kernel)
private theorem p18353 : Nat.Prime 18353 :=
  certified_prime (a:=3) (f:=[(2, 4), (31, 1), (37, 1)]) (.cons p2 (.cons p31 (.cons p37 .nil))) (by decide +kernel)
private theorem p6423551 : Nat.Prime 6423551 :=
  certified_prime (a:=21) (f:=[(2, 1), (5, 2), (7, 1), (18353, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p18353 .nil)))) (by decide +kernel)
private theorem p8145062669 : Nat.Prime 8145062669 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (317, 1), (6423551, 1)]) (.cons p2 (.cons p317 (.cons p6423551 .nil))) (by decide +kernel)
private theorem row22561 : Covered 22561 22562 :=
  one (certified_pair (j:=22561) (d:=171) p8145062327 p8145062669 (by decide +kernel))
private theorem p232153 : Nat.Prime 232153 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (17, 1), (569, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p569 .nil)))) (by decide +kernel)
private theorem p239581897 : Nat.Prime 239581897 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (43, 1), (232153, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p232153 .nil)))) (by decide +kernel)
private theorem p8145784499 : Nat.Prime 8145784499 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (17, 1), (239581897, 1)]) (.cons p2 (.cons p17 (.cons p239581897 .nil))) (by decide +kernel)
private theorem p72730219 : Nat.Prime 72730219 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (293, 1), (3761, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p293 (.cons p3761 .nil))))) (by decide +kernel)
private theorem p8145784529 : Nat.Prime 8145784529 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (7, 1), (72730219, 1)]) (.cons p2 (.cons p7 (.cons p72730219 .nil))) (by decide +kernel)
private theorem row22562 : Covered 22562 22563 :=
  one (certified_pair (j:=22562) (d:=15) p8145784499 p8145784529 (by decide +kernel))
private theorem p1109 : Nat.Prime 1109 :=
  certified_prime (a:=2) (f:=[(2, 2), (277, 1)]) (.cons p2 (.cons p277 .nil)) (by decide +kernel)
private theorem p587771 : Nat.Prime 587771 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (53, 1), (1109, 1)]) (.cons p2 (.cons p5 (.cons p53 (.cons p1109 .nil)))) (by decide +kernel)
private theorem p8146506061 : Nat.Prime 8146506061 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 2), (5, 1), (7, 1), (11, 1), (587771, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p587771 .nil)))))) (by decide +kernel)
private theorem p2069 : Nat.Prime 2069 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (47, 1)]) (.cons p2 (.cons p11 (.cons p47 .nil))) (by decide +kernel)
private theorem p16553 : Nat.Prime 16553 :=
  certified_prime (a:=3) (f:=[(2, 3), (2069, 1)]) (.cons p2 (.cons p2069 .nil)) (by decide +kernel)
private theorem p33107 : Nat.Prime 33107 :=
  certified_prime (a:=2) (f:=[(2, 1), (16553, 1)]) (.cons p2 (.cons p16553 .nil)) (by decide +kernel)
private theorem p683 : Nat.Prime 683 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (31, 1)]) (.cons p2 (.cons p11 (.cons p31 .nil))) (by decide +kernel)
private theorem p1367 : Nat.Prime 1367 :=
  certified_prime (a:=5) (f:=[(2, 1), (683, 1)]) (.cons p2 (.cons p683 .nil)) (by decide +kernel)
private theorem p41011 : Nat.Prime 41011 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (1367, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1367 .nil)))) (by decide +kernel)
private theorem p8146507063 : Nat.Prime 8146507063 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (33107, 1), (41011, 1)]) (.cons p2 (.cons p3 (.cons p33107 (.cons p41011 .nil)))) (by decide +kernel)
private theorem row22563 : Covered 22563 22564 :=
  one (certified_pair (j:=22563) (d:=501) p8146506061 p8146507063 (by decide +kernel))
private theorem p3877 : Nat.Prime 3877 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (17, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p19 .nil)))) (by decide +kernel)
private theorem p5051 : Nat.Prime 5051 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (101, 1)]) (.cons p2 (.cons p5 (.cons p101 .nil))) (by decide +kernel)
private theorem p10103 : Nat.Prime 10103 :=
  certified_prime (a:=5) (f:=[(2, 1), (5051, 1)]) (.cons p2 (.cons p5051 .nil)) (by decide +kernel)
private theorem p1050713 : Nat.Prime 1050713 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (10103, 1)]) (.cons p2 (.cons p13 (.cons p10103 .nil))) (by decide +kernel)
private theorem p8147228603 : Nat.Prime 8147228603 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3877, 1), (1050713, 1)]) (.cons p2 (.cons p3877 (.cons p1050713 .nil))) (by decide +kernel)
private theorem p739 : Nat.Prime 739 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (41, 1)]) (.cons p2 (.cons p3 (.cons p41 .nil))) (by decide +kernel)
private theorem p438967 : Nat.Prime 438967 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (11, 1), (739, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p739 .nil)))) (by decide +kernel)
private theorem p7023473 : Nat.Prime 7023473 :=
  certified_prime (a:=3) (f:=[(2, 4), (438967, 1)]) (.cons p2 (.cons p438967 .nil)) (by decide +kernel)
private theorem p8147228681 : Nat.Prime 8147228681 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 3), (5, 1), (29, 1), (7023473, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p7023473 .nil)))) (by decide +kernel)
private theorem row22564 : Covered 22564 22565 :=
  one (certified_pair (j:=22564) (d:=39) p8147228603 p8147228681 (by decide +kernel))
private theorem p14221 : Nat.Prime 14221 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p79 .nil)))) (by decide +kernel)
private theorem p373 : Nat.Prime 373 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p23873 : Nat.Prime 23873 :=
  certified_prime (a:=3) (f:=[(2, 6), (373, 1)]) (.cons p2 (.cons p373 .nil)) (by decide +kernel)
private theorem p2036987599 : Nat.Prime 2036987599 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (14221, 1), (23873, 1)]) (.cons p2 (.cons p3 (.cons p14221 (.cons p23873 .nil)))) (by decide +kernel)
private theorem p8147950397 : Nat.Prime 8147950397 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (2036987599, 1)]) (.cons p2 (.cons p2036987599 .nil)) (by decide +kernel)
private theorem p1409 : Nat.Prime 1409 :=
  certified_prime (a:=3) (f:=[(2, 7), (11, 1)]) (.cons p2 (.cons p11 .nil)) (by decide +kernel)
private theorem p967 : Nat.Prime 967 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 .nil)))) (by decide +kernel)
private theorem p44483 : Nat.Prime 44483 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (967, 1)]) (.cons p2 (.cons p23 (.cons p967 .nil))) (by decide +kernel)
private theorem p8147951111 : Nat.Prime 8147951111 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (5, 1), (13, 1), (1409, 1), (44483, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p1409 (.cons p44483 .nil))))) (by decide +kernel)
private theorem row22565 : Covered 22565 22566 :=
  one (certified_pair (j:=22565) (d:=357) p8147950397 p8147951111 (by decide +kernel))
private theorem p983 : Nat.Prime 983 :=
  certified_prime (a:=5) (f:=[(2, 1), (491, 1)]) (.cons p2 (.cons p491 .nil)) (by decide +kernel)
private theorem p64879 : Nat.Prime 64879 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (11, 1), (983, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p983 .nil)))) (by decide +kernel)
private theorem p8148672643 : Nat.Prime 8148672643 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (11, 2), (173, 1), (64879, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p173 (.cons p64879 .nil))))) (by decide +kernel)
private theorem p7073501 : Nat.Prime 7073501 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 3), (7, 1), (43, 1), (47, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p43 (.cons p47 .nil))))) (by decide +kernel)
private theorem p8148673153 : Nat.Prime 8148673153 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 7), (3, 2), (7073501, 1)]) (.cons p2 (.cons p3 (.cons p7073501 .nil))) (by decide +kernel)
private theorem row22566 : Covered 22566 22567 :=
  one (certified_pair (j:=22566) (d:=255) p8148672643 p8148673153 (by decide +kernel))
private theorem p89 : Nat.Prime 89 := by norm_num
private theorem p3917 : Nat.Prime 3917 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (89, 1)]) (.cons p2 (.cons p11 (.cons p89 .nil))) (by decide +kernel)
private theorem p336863 : Nat.Prime 336863 :=
  certified_prime (a:=5) (f:=[(2, 1), (43, 1), (3917, 1)]) (.cons p2 (.cons p43 (.cons p3917 .nil))) (by decide +kernel)
private theorem p2021179 : Nat.Prime 2021179 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (336863, 1)]) (.cons p2 (.cons p3 (.cons p336863 .nil))) (by decide +kernel)
private theorem p36381223 : Nat.Prime 36381223 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (2021179, 1)]) (.cons p2 (.cons p3 (.cons p2021179 .nil))) (by decide +kernel)
private theorem p145524893 : Nat.Prime 145524893 :=
  certified_prime (a:=2) (f:=[(2, 2), (36381223, 1)]) (.cons p2 (.cons p36381223 .nil)) (by decide +kernel)
private theorem p8149394009 : Nat.Prime 8149394009 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (7, 1), (145524893, 1)]) (.cons p2 (.cons p7 (.cons p145524893 .nil))) (by decide +kernel)
private theorem p1284583 : Nat.Prime 1284583 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (13, 1), (43, 1), (383, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p43 (.cons p383 .nil))))) (by decide +kernel)
private theorem p5138333 : Nat.Prime 5138333 :=
  certified_prime (a:=2) (f:=[(2, 2), (1284583, 1)]) (.cons p2 (.cons p1284583 .nil)) (by decide +kernel)
private theorem p8149396139 : Nat.Prime 8149396139 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (13, 1), (61, 1), (5138333, 1)]) (.cons p2 (.cons p13 (.cons p61 (.cons p5138333 .nil)))) (by decide +kernel)
private theorem row22567 : Covered 22567 22568 :=
  one (certified_pair (j:=22567) (d:=1065) p8149394009 p8149396139 (by decide +kernel))
private theorem p2741 : Nat.Prime 2741 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (137, 1)]) (.cons p2 (.cons p5 (.cons p137 .nil))) (by decide +kernel)
private theorem p27031 : Nat.Prime 27031 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (17, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p53 .nil))))) (by decide +kernel)
private theorem p8150116811 : Nat.Prime 8150116811 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (2741, 1), (27031, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p2741 (.cons p27031 .nil))))) (by decide +kernel)
private theorem p35671 : Nat.Prime 35671 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (29, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p41 .nil))))) (by decide +kernel)
private theorem p1070131 : Nat.Prime 1070131 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (35671, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p35671 .nil)))) (by decide +kernel)
private theorem p145537817 : Nat.Prime 145537817 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (1070131, 1)]) (.cons p2 (.cons p17 (.cons p1070131 .nil))) (by decide +kernel)
private theorem p8150117753 : Nat.Prime 8150117753 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (7, 1), (145537817, 1)]) (.cons p2 (.cons p7 (.cons p145537817 .nil))) (by decide +kernel)
private theorem row22568 : Covered 22568 22569 :=
  one (certified_pair (j:=22568) (d:=471) p8150116811 p8150117753 (by decide +kernel))
private theorem p339618313 : Nat.Prime 339618313 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (11, 1), (19, 1), (7523, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p19 (.cons p7523 .nil))))) (by decide +kernel)
private theorem p8150839513 : Nat.Prime 8150839513 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 1), (339618313, 1)]) (.cons p2 (.cons p3 (.cons p339618313 .nil))) (by decide +kernel)
private theorem p877 : Nat.Prime 877 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p73 .nil))) (by decide +kernel)
private theorem p1549 : Nat.Prime 1549 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (43, 1)]) (.cons p2 (.cons p3 (.cons p43 .nil))) (by decide +kernel)
private theorem p5433893 : Nat.Prime 5433893 :=
  certified_prime (a:=2) (f:=[(2, 2), (877, 1), (1549, 1)]) (.cons p2 (.cons p877 (.cons p1549 .nil))) (by decide +kernel)
private theorem p271694651 : Nat.Prime 271694651 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 2), (5433893, 1)]) (.cons p2 (.cons p5 (.cons p5433893 .nil))) (by decide +kernel)
private theorem p8150839531 : Nat.Prime 8150839531 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (271694651, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p271694651 .nil)))) (by decide +kernel)
private theorem row22569 : Covered 22569 22570 :=
  one (certified_pair (j:=22569) (d:=9) p8150839513 p8150839531 (by decide +kernel))
private theorem p1531 : Nat.Prime 1531 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p199 : Nat.Prime 199 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p3583 : Nat.Prime 3583 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (199, 1)]) (.cons p2 (.cons p3 (.cons p199 .nil))) (by decide +kernel)
private theorem p8151561479 : Nat.Prime 8151561479 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 1), (743, 1), (1531, 1), (3583, 1)]) (.cons p2 (.cons p743 (.cons p1531 (.cons p3583 .nil)))) (by decide +kernel)
private theorem p1601 : Nat.Prime 1601 :=
  certified_prime (a:=3) (f:=[(2, 6), (5, 2)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p49704647 : Nat.Prime 49704647 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 2), (43, 1), (1601, 1)]) (.cons p2 (.cons p19 (.cons p43 (.cons p1601 .nil)))) (by decide +kernel)
private theorem p8151562109 : Nat.Prime 8151562109 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (41, 1), (49704647, 1)]) (.cons p2 (.cons p41 (.cons p49704647 .nil))) (by decide +kernel)
private theorem row22570 : Covered 22570 22571 :=
  one (certified_pair (j:=22570) (d:=315) p8151561479 p8151562109 (by decide +kernel))
private theorem p10193 : Nat.Prime 10193 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 2), (13, 1)]) (.cons p2 (.cons p7 (.cons p13 .nil))) (by decide +kernel)
private theorem p3934499 : Nat.Prime 3934499 :=
  certified_prime (a:=2) (f:=[(2, 1), (193, 1), (10193, 1)]) (.cons p2 (.cons p193 (.cons p10193 .nil))) (by decide +kernel)
private theorem p7868999 : Nat.Prime 7868999 :=
  certified_prime (a:=13) (f:=[(2, 1), (3934499, 1)]) (.cons p2 (.cons p3934499 .nil)) (by decide +kernel)
private theorem p15737999 : Nat.Prime 15737999 :=
  certified_prime (a:=7) (f:=[(2, 1), (7868999, 1)]) (.cons p2 (.cons p7868999 .nil)) (by decide +kernel)
private theorem p8152283483 : Nat.Prime 8152283483 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (37, 1), (15737999, 1)]) (.cons p2 (.cons p7 (.cons p37 (.cons p15737999 .nil)))) (by decide +kernel)
private theorem p1187687 : Nat.Prime 1187687 :=
  certified_prime (a:=5) (f:=[(2, 1), (79, 1), (7517, 1)]) (.cons p2 (.cons p79 (.cons p7517 .nil))) (by decide +kernel)
private theorem p7126123 : Nat.Prime 7126123 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1187687, 1)]) (.cons p2 (.cons p3 (.cons p1187687 .nil))) (by decide +kernel)
private theorem p8152284713 : Nat.Prime 8152284713 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (11, 1), (13, 1), (7126123, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p7126123 .nil)))) (by decide +kernel)
private theorem row22571 : Covered 22571 22572 :=
  one (certified_pair (j:=22571) (d:=615) p8152283483 p8152284713 (by decide +kernel))
private theorem p2087303 : Nat.Prime 2087303 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 2), (19, 2), (59, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p59 .nil)))) (by decide +kernel)
private theorem p8153005519 : Nat.Prime 8153005519 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (31, 1), (2087303, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 (.cons p2087303 .nil))))) (by decide +kernel)
private theorem p283 : Nat.Prime 283 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p1699 : Nat.Prime 1699 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (283, 1)]) (.cons p2 (.cons p3 (.cons p283 .nil))) (by decide +kernel)
private theorem p1321823 : Nat.Prime 1321823 :=
  certified_prime (a:=5) (f:=[(2, 1), (389, 1), (1699, 1)]) (.cons p2 (.cons p389 (.cons p1699 .nil))) (by decide +kernel)
private theorem p2643647 : Nat.Prime 2643647 :=
  certified_prime (a:=5) (f:=[(2, 1), (1321823, 1)]) (.cons p2 (.cons p1321823 .nil)) (by decide +kernel)
private theorem p8153007349 : Nat.Prime 8153007349 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (257, 1), (2643647, 1)]) (.cons p2 (.cons p3 (.cons p257 (.cons p2643647 .nil)))) (by decide +kernel)
private theorem row22572 : Covered 22572 22573 :=
  one (certified_pair (j:=22572) (d:=915) p8153005519 p8153007349 (by decide +kernel))
private theorem p5791 : Nat.Prime 5791 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (193, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p193 .nil)))) (by decide +kernel)
private theorem p12740201 : Nat.Prime 12740201 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (11, 1), (5791, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p5791 .nil)))) (by decide +kernel)
private theorem p101921609 : Nat.Prime 101921609 :=
  certified_prime (a:=3) (f:=[(2, 3), (12740201, 1)]) (.cons p2 (.cons p12740201 .nil)) (by decide +kernel)
private theorem p8153728721 : Nat.Prime 8153728721 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (5, 1), (101921609, 1)]) (.cons p2 (.cons p5 (.cons p101921609 .nil))) (by decide +kernel)
private theorem p179 : Nat.Prime 179 :=
  certified_prime (a:=2) (f:=[(2, 1), (89, 1)]) (.cons p2 (.cons p89 .nil)) (by decide +kernel)
private theorem p331 : Nat.Prime 331 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p8153728883 : Nat.Prime 8153728883 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (13, 1), (67, 1), (79, 1), (179, 1), (331, 1)]) (.cons p2 (.cons p13 (.cons p67 (.cons p79 (.cons p179 (.cons p331 .nil)))))) (by decide +kernel)
private theorem row22573 : Covered 22573 22574 :=
  one (certified_pair (j:=22573) (d:=81) p8153728721 p8153728883 (by decide +kernel))
private theorem p2924839 : Nat.Prime 2924839 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (139, 1), (167, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p139 (.cons p167 .nil))))) (by decide +kernel)
private theorem p8154451133 : Nat.Prime 8154451133 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (17, 1), (41, 1), (2924839, 1)]) (.cons p2 (.cons p17 (.cons p41 (.cons p2924839 .nil)))) (by decide +kernel)
private theorem p2039 : Nat.Prime 2039 :=
  certified_prime (a:=7) (f:=[(2, 1), (1019, 1)]) (.cons p2 (.cons p1019 .nil)) (by decide +kernel)
private theorem p4079 : Nat.Prime 4079 :=
  certified_prime (a:=11) (f:=[(2, 1), (2039, 1)]) (.cons p2 (.cons p2039 .nil)) (by decide +kernel)
private theorem p109 : Nat.Prime 109 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 3)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p28559 : Nat.Prime 28559 :=
  certified_prime (a:=11) (f:=[(2, 1), (109, 1), (131, 1)]) (.cons p2 (.cons p109 (.cons p131 .nil))) (by decide +kernel)
private theorem p8154451271 : Nat.Prime 8154451271 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (4079, 1), (28559, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p4079 (.cons p28559 .nil))))) (by decide +kernel)
private theorem row22574 : Covered 22574 22575 :=
  one (certified_pair (j:=22574) (d:=69) p8154451133 p8154451271 (by decide +kernel))
private theorem p30493 : Nat.Prime 30493 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (7, 1), (11, 2)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p3476203 : Nat.Prime 3476203 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (19, 1), (30493, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p30493 .nil)))) (by decide +kernel)
private theorem p8155172239 : Nat.Prime 8155172239 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (23, 1), (3476203, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p23 (.cons p3476203 .nil))))) (by decide +kernel)
private theorem p8155175029 : Nat.Prime 8155175029 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (11, 1), (13, 1), (29, 1), (41, 1), (571, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p13 (.cons p29 (.cons p41 (.cons p571 .nil)))))))) (by decide +kernel)
private theorem row22575 : Covered 22575 22576 :=
  one (certified_pair (j:=22575) (d:=1395) p8155172239 p8155175029 (by decide +kernel))
private theorem p181 : Nat.Prime 181 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p1087 : Nat.Prime 1087 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p181 .nil))) (by decide +kernel)
private theorem p17209 : Nat.Prime 17209 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 2), (239, 1)]) (.cons p2 (.cons p3 (.cons p239 .nil))) (by decide +kernel)
private theorem p8155895789 : Nat.Prime 8155895789 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (109, 1), (1087, 1), (17209, 1)]) (.cons p2 (.cons p109 (.cons p1087 (.cons p17209 .nil)))) (by decide +kernel)
private theorem p941 : Nat.Prime 941 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (47, 1)]) (.cons p2 (.cons p5 (.cons p47 .nil))) (by decide +kernel)
private theorem p7529 : Nat.Prime 7529 :=
  certified_prime (a:=3) (f:=[(2, 3), (941, 1)]) (.cons p2 (.cons p941 .nil)) (by decide +kernel)
private theorem p4698097 : Nat.Prime 4698097 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (13, 1), (7529, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p7529 .nil)))) (by decide +kernel)
private theorem p582564029 : Nat.Prime 582564029 :=
  certified_prime (a:=2) (f:=[(2, 2), (31, 1), (4698097, 1)]) (.cons p2 (.cons p31 (.cons p4698097 .nil))) (by decide +kernel)
private theorem p8155896407 : Nat.Prime 8155896407 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (582564029, 1)]) (.cons p2 (.cons p7 (.cons p582564029 .nil))) (by decide +kernel)
private theorem row22576 : Covered 22576 22577 :=
  one (certified_pair (j:=22576) (d:=309) p8155895789 p8155896407 (by decide +kernel))
private theorem p2657 : Nat.Prime 2657 :=
  certified_prime (a:=3) (f:=[(2, 5), (83, 1)]) (.cons p2 (.cons p83 .nil)) (by decide +kernel)
private theorem p9029 : Nat.Prime 9029 :=
  certified_prime (a:=2) (f:=[(2, 2), (37, 1), (61, 1)]) (.cons p2 (.cons p37 (.cons p61 .nil))) (by decide +kernel)
private theorem p8156618021 : Nat.Prime 8156618021 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (17, 1), (2657, 1), (9029, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p2657 (.cons p9029 .nil))))) (by decide +kernel)
private theorem p613 : Nat.Prime 613 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p39233 : Nat.Prime 39233 :=
  certified_prime (a:=3) (f:=[(2, 6), (613, 1)]) (.cons p2 (.cons p613 .nil)) (by decide +kernel)
private theorem p103951 : Nat.Prime 103951 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (5, 2), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 .nil))))) (by decide +kernel)
private theorem p8156619167 : Nat.Prime 8156619167 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (39233, 1), (103951, 1)]) (.cons p2 (.cons p39233 (.cons p103951 .nil))) (by decide +kernel)
private theorem row22577 : Covered 22577 22578 :=
  one (certified_pair (j:=22577) (d:=573) p8156618021 p8156619167 (by decide +kernel))
private theorem p1301 : Nat.Prime 1301 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p960139 : Nat.Prime 960139 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (41, 1), (1301, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p1301 .nil)))) (by decide +kernel)
private theorem p679778413 : Nat.Prime 679778413 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (59, 1), (960139, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p960139 .nil)))) (by decide +kernel)
private theorem p8157340957 : Nat.Prime 8157340957 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 2), (3, 1), (679778413, 1)]) (.cons p2 (.cons p3 (.cons p679778413 .nil))) (by decide +kernel)
private theorem p7873 : Nat.Prime 7873 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p41 .nil))) (by decide +kernel)
private theorem p453185627 : Nat.Prime 453185627 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (1693, 1), (7873, 1)]) (.cons p2 (.cons p17 (.cons p1693 (.cons p7873 .nil)))) (by decide +kernel)
private theorem p8157341287 : Nat.Prime 8157341287 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (453185627, 1)]) (.cons p2 (.cons p3 (.cons p453185627 .nil))) (by decide +kernel)
private theorem row22578 : Covered 22578 22579 :=
  one (certified_pair (j:=22578) (d:=165) p8157340957 p8157341287 (by decide +kernel))
private theorem p443 : Nat.Prime 443 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (17, 1)]) (.cons p2 (.cons p13 (.cons p17 .nil))) (by decide +kernel)
private theorem p887 : Nat.Prime 887 :=
  certified_prime (a:=5) (f:=[(2, 1), (443, 1)]) (.cons p2 (.cons p443 .nil)) (by decide +kernel)
private theorem p56081 : Nat.Prime 56081 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (701, 1)]) (.cons p2 (.cons p5 (.cons p701 .nil))) (by decide +kernel)
private theorem p112163 : Nat.Prime 112163 :=
  certified_prime (a:=2) (f:=[(2, 1), (56081, 1)]) (.cons p2 (.cons p56081 .nil)) (by decide +kernel)
private theorem p8158063643 : Nat.Prime 8158063643 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (41, 1), (887, 1), (112163, 1)]) (.cons p2 (.cons p41 (.cons p887 (.cons p112163 .nil)))) (by decide +kernel)
private theorem p3313 : Nat.Prime 3313 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 2), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p61561 : Nat.Prime 61561 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 4), (5, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p8158063721 : Nat.Prime 8158063721 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (3313, 1), (61561, 1)]) (.cons p2 (.cons p5 (.cons p3313 (.cons p61561 .nil)))) (by decide +kernel)
private theorem row22579 : Covered 22579 22580 :=
  one (certified_pair (j:=22579) (d:=39) p8158063643 p8158063721 (by decide +kernel))
private theorem p521 : Nat.Prime 521 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p761 : Nat.Prime 761 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (19, 1)]) (.cons p2 (.cons p5 (.cons p19 .nil))) (by decide +kernel)
private theorem p10289 : Nat.Prime 10289 :=
  certified_prime (a:=3) (f:=[(2, 4), (643, 1)]) (.cons p2 (.cons p643 .nil)) (by decide +kernel)
private theorem p8158786019 : Nat.Prime 8158786019 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (521, 1), (761, 1), (10289, 1)]) (.cons p2 (.cons p521 (.cons p761 (.cons p10289 .nil)))) (by decide +kernel)
private theorem p2417 : Nat.Prime 2417 :=
  certified_prime (a:=3) (f:=[(2, 4), (151, 1)]) (.cons p2 (.cons p151 .nil)) (by decide +kernel)
private theorem p2851 : Nat.Prime 2851 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 2), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p8158786529 : Nat.Prime 8158786529 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (37, 1), (2417, 1), (2851, 1)]) (.cons p2 (.cons p37 (.cons p2417 (.cons p2851 .nil)))) (by decide +kernel)
private theorem row22580 : Covered 22580 22581 :=
  one (certified_pair (j:=22580) (d:=255) p8158786019 p8158786529 (by decide +kernel))
private theorem p209347 : Nat.Prime 209347 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 1), (37, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p37 (.cons p41 .nil))))) (by decide +kernel)
private theorem p8159508673 : Nat.Prime 8159508673 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 6), (3, 1), (7, 1), (29, 1), (209347, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 (.cons p209347 .nil))))) (by decide +kernel)
private theorem p1123 : Nat.Prime 1123 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 .nil)))) (by decide +kernel)
private theorem p1033 : Nat.Prime 1033 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p43 .nil))) (by decide +kernel)
private theorem p4133 : Nat.Prime 4133 :=
  certified_prime (a:=2) (f:=[(2, 2), (1033, 1)]) (.cons p2 (.cons p1033 .nil)) (by decide +kernel)
private theorem p8159509123 : Nat.Prime 8159509123 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (293, 1), (1123, 1), (4133, 1)]) (.cons p2 (.cons p3 (.cons p293 (.cons p1123 (.cons p4133 .nil))))) (by decide +kernel)
private theorem row22581 : Covered 22581 22582 :=
  one (certified_pair (j:=22581) (d:=225) p8159508673 p8159509123 (by decide +kernel))
private theorem p659 : Nat.Prime 659 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (47, 1)]) (.cons p2 (.cons p7 (.cons p47 .nil))) (by decide +kernel)
private theorem p1319 : Nat.Prime 1319 :=
  certified_prime (a:=13) (f:=[(2, 1), (659, 1)]) (.cons p2 (.cons p659 .nil)) (by decide +kernel)
private theorem p4549 : Nat.Prime 4549 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (379, 1)]) (.cons p2 (.cons p3 (.cons p379 .nil))) (by decide +kernel)
private theorem p154667 : Nat.Prime 154667 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (4549, 1)]) (.cons p2 (.cons p17 (.cons p4549 .nil))) (by decide +kernel)
private theorem p8160230921 : Nat.Prime 8160230921 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (1319, 1), (154667, 1)]) (.cons p2 (.cons p5 (.cons p1319 (.cons p154667 .nil)))) (by decide +kernel)
private theorem p20000569 : Nat.Prime 20000569 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (7, 1), (17, 1), (47, 1), (149, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p47 (.cons p149 .nil)))))) (by decide +kernel)
private theorem p240006829 : Nat.Prime 240006829 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (20000569, 1)]) (.cons p2 (.cons p3 (.cons p20000569 .nil))) (by decide +kernel)
private theorem p8160232187 : Nat.Prime 8160232187 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (17, 1), (240006829, 1)]) (.cons p2 (.cons p17 (.cons p240006829 .nil))) (by decide +kernel)
private theorem row22582 : Covered 22582 22583 :=
  one (certified_pair (j:=22582) (d:=633) p8160230921 p8160232187 (by decide +kernel))
private theorem p26845243 : Nat.Prime 26845243 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (29, 1), (41, 1), (53, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p41 (.cons p53 (.cons p71 .nil)))))) (by decide +kernel)
private theorem p8160953873 : Nat.Prime 8160953873 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (19, 1), (26845243, 1)]) (.cons p2 (.cons p19 (.cons p26845243 .nil))) (by decide +kernel)
private theorem p13963 : Nat.Prime 13963 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (179, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p179 .nil)))) (by decide +kernel)
private theorem p8160954611 : Nat.Prime 8160954611 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (211, 1), (277, 1), (13963, 1)]) (.cons p2 (.cons p5 (.cons p211 (.cons p277 (.cons p13963 .nil))))) (by decide +kernel)
private theorem row22583 : Covered 22583 22584 :=
  one (certified_pair (j:=22583) (d:=369) p8160953873 p8160954611 (by decide +kernel))
private theorem p4003 : Nat.Prime 4003 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p29 .nil)))) (by decide +kernel)
private theorem p8161676671 : Nat.Prime 8161676671 :=
  certified_prime_with_fuel (fuel:=33) (a:=14) (f:=[(2, 1), (3, 1), (5, 1), (7, 2), (19, 1), (73, 1), (4003, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p19 (.cons p73 (.cons p4003 .nil))))))) (by decide +kernel)
private theorem p1499 : Nat.Prime 1499 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (107, 1)]) (.cons p2 (.cons p7 (.cons p107 .nil))) (by decide +kernel)
private theorem p151243 : Nat.Prime 151243 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (13, 1), (277, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p277 .nil))))) (by decide +kernel)
private theorem p8161677253 : Nat.Prime 8161677253 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 2), (3, 2), (1499, 1), (151243, 1)]) (.cons p2 (.cons p3 (.cons p1499 (.cons p151243 .nil)))) (by decide +kernel)
private theorem row22584 : Covered 22584 22585 :=
  one (certified_pair (j:=22584) (d:=291) p8161676671 p8161677253 (by decide +kernel))
private theorem p1613 : Nat.Prime 1613 :=
  certified_prime (a:=3) (f:=[(2, 2), (13, 1), (31, 1)]) (.cons p2 (.cons p13 (.cons p31 .nil))) (by decide +kernel)
private theorem p35182757 : Nat.Prime 35182757 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (19, 1), (41, 1), (1613, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p41 (.cons p1613 .nil))))) (by decide +kernel)
private theorem p4081199813 : Nat.Prime 4081199813 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (35182757, 1)]) (.cons p2 (.cons p29 (.cons p35182757 .nil))) (by decide +kernel)
private theorem p8162399627 : Nat.Prime 8162399627 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (4081199813, 1)]) (.cons p2 (.cons p4081199813 .nil)) (by decide +kernel)
private theorem p223 : Nat.Prime 223 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p37 .nil))) (by decide +kernel)
private theorem p2677 : Nat.Prime 2677 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (223, 1)]) (.cons p2 (.cons p3 (.cons p223 .nil))) (by decide +kernel)
private theorem p10709 : Nat.Prime 10709 :=
  certified_prime (a:=2) (f:=[(2, 2), (2677, 1)]) (.cons p2 (.cons p2677 .nil)) (by decide +kernel)
private theorem p8162399801 : Nat.Prime 8162399801 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 2), (37, 1), (103, 1), (10709, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p103 (.cons p10709 .nil))))) (by decide +kernel)
private theorem row22585 : Covered 22585 22586 :=
  one (certified_pair (j:=22585) (d:=87) p8162399627 p8162399801 (by decide +kernel))
private theorem p686669 : Nat.Prime 686669 :=
  certified_prime (a:=2) (f:=[(2, 2), (41, 1), (53, 1), (79, 1)]) (.cons p2 (.cons p41 (.cons p53 (.cons p79 .nil)))) (by decide +kernel)
private theorem p8163121073 : Nat.Prime 8163121073 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (743, 1), (686669, 1)]) (.cons p2 (.cons p743 (.cons p686669 .nil))) (by decide +kernel)
private theorem p1061 : Nat.Prime 1061 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (53, 1)]) (.cons p2 (.cons p5 (.cons p53 .nil))) (by decide +kernel)
private theorem p14627 : Nat.Prime 14627 :=
  certified_prime (a:=2) (f:=[(2, 1), (71, 1), (103, 1)]) (.cons p2 (.cons p71 (.cons p103 .nil))) (by decide +kernel)
private theorem p8163123923 : Nat.Prime 8163123923 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (263, 1), (1061, 1), (14627, 1)]) (.cons p2 (.cons p263 (.cons p1061 (.cons p14627 .nil)))) (by decide +kernel)
private theorem row22586 : Covered 22586 22587 :=
  one (certified_pair (j:=22586) (d:=1425) p8163121073 p8163123923 (by decide +kernel))
private theorem p1063 : Nat.Prime 1063 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (59, 1)]) (.cons p2 (.cons p3 (.cons p59 .nil))) (by decide +kernel)
private theorem p6379 : Nat.Prime 6379 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1063, 1)]) (.cons p2 (.cons p3 (.cons p1063 .nil))) (by decide +kernel)
private theorem p226773451 : Nat.Prime 226773451 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 2), (5, 2), (79, 1), (6379, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p79 (.cons p6379 .nil))))) (by decide +kernel)
private theorem p8163844237 : Nat.Prime 8163844237 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 2), (226773451, 1)]) (.cons p2 (.cons p3 (.cons p226773451 .nil))) (by decide +kernel)
private theorem p15913 : Nat.Prime 15913 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (13, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 .nil)))) (by decide +kernel)
private theorem p8163846391 : Nat.Prime 8163846391 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (7, 2), (349, 1), (15913, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p349 (.cons p15913 .nil)))))) (by decide +kernel)
private theorem row22587 : Covered 22587 22588 :=
  one (certified_pair (j:=22587) (d:=1077) p8163844237 p8163846391 (by decide +kernel))
private theorem p1249 : Nat.Prime 1249 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p6781 : Nat.Prime 6781 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p113 .nil)))) (by decide +kernel)
private theorem p8164568117 : Nat.Prime 8164568117 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (241, 1), (1249, 1), (6781, 1)]) (.cons p2 (.cons p241 (.cons p1249 (.cons p6781 .nil)))) (by decide +kernel)
private theorem p2081 : Nat.Prime 2081 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p66593 : Nat.Prime 66593 :=
  certified_prime (a:=3) (f:=[(2, 5), (2081, 1)]) (.cons p2 (.cons p2081 .nil)) (by decide +kernel)
private theorem p240134359 : Nat.Prime 240134359 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (601, 1), (66593, 1)]) (.cons p2 (.cons p3 (.cons p601 (.cons p66593 .nil)))) (by decide +kernel)
private theorem p8164568207 : Nat.Prime 8164568207 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (17, 1), (240134359, 1)]) (.cons p2 (.cons p17 (.cons p240134359 .nil))) (by decide +kernel)
private theorem row22588 : Covered 22588 22589 :=
  one (certified_pair (j:=22588) (d:=45) p8164568117 p8164568207 (by decide +kernel))
private theorem p7451 : Nat.Prime 7451 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (149, 1)]) (.cons p2 (.cons p5 (.cons p149 .nil))) (by decide +kernel)
private theorem p983533 : Nat.Prime 983533 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (7451, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p7451 .nil)))) (by decide +kernel)
private theorem p8165290967 : Nat.Prime 8165290967 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (593, 1), (983533, 1)]) (.cons p2 (.cons p7 (.cons p593 (.cons p983533 .nil)))) (by decide +kernel)
private theorem p5009 : Nat.Prime 5009 :=
  certified_prime (a:=3) (f:=[(2, 4), (313, 1)]) (.cons p2 (.cons p313 .nil)) (by decide +kernel)
private theorem p8165291117 : Nat.Prime 8165291117 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (19, 1), (89, 1), (241, 1), (5009, 1)]) (.cons p2 (.cons p19 (.cons p89 (.cons p241 (.cons p5009 .nil))))) (by decide +kernel)
private theorem row22589 : Covered 22589 22590 :=
  one (certified_pair (j:=22589) (d:=75) p8165290967 p8165291117 (by decide +kernel))
private theorem p1051 : Nat.Prime 1051 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p86183 : Nat.Prime 86183 :=
  certified_prime (a:=5) (f:=[(2, 1), (41, 1), (1051, 1)]) (.cons p2 (.cons p41 (.cons p1051 .nil))) (by decide +kernel)
private theorem p3619687 : Nat.Prime 3619687 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (86183, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p86183 .nil)))) (by decide +kernel)
private theorem p340250579 : Nat.Prime 340250579 :=
  certified_prime (a:=2) (f:=[(2, 1), (47, 1), (3619687, 1)]) (.cons p2 (.cons p47 (.cons p3619687 .nil))) (by decide +kernel)
private theorem p8166013897 : Nat.Prime 8166013897 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 1), (340250579, 1)]) (.cons p2 (.cons p3 (.cons p340250579 .nil))) (by decide +kernel)
private theorem p8166014011 : Nat.Prime 8166014011 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (7, 1), (11, 1), (29, 1), (179, 1), (227, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p29 (.cons p179 (.cons p227 .nil)))))))) (by decide +kernel)
private theorem row22590 : Covered 22590 22591 :=
  one (certified_pair (j:=22590) (d:=57) p8166013897 p8166014011 (by decide +kernel))
private theorem p7699 : Nat.Prime 7699 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1283, 1)]) (.cons p2 (.cons p3 (.cons p1283 .nil))) (by decide +kernel)
private theorem p1185647 : Nat.Prime 1185647 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (11, 1), (7699, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p7699 .nil)))) (by decide +kernel)
private theorem p99594349 : Nat.Prime 99594349 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (1185647, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1185647 .nil)))) (by decide +kernel)
private theorem p8166736619 : Nat.Prime 8166736619 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (41, 1), (99594349, 1)]) (.cons p2 (.cons p41 (.cons p99594349 .nil))) (by decide +kernel)
private theorem p1075703 : Nat.Prime 1075703 :=
  certified_prime (a:=5) (f:=[(2, 1), (593, 1), (907, 1)]) (.cons p2 (.cons p593 (.cons p907 .nil))) (by decide +kernel)
private theorem p8166737177 : Nat.Prime 8166737177 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (13, 1), (73, 1), (1075703, 1)]) (.cons p2 (.cons p13 (.cons p73 (.cons p1075703 .nil)))) (by decide +kernel)
private theorem row22591 : Covered 22591 22592 :=
  one (certified_pair (j:=22591) (d:=279) p8166736619 p8166737177 (by decide +kernel))
private theorem p23203 : Nat.Prime 23203 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (1289, 1)]) (.cons p2 (.cons p3 (.cons p1289 .nil))) (by decide +kernel)
private theorem p2320301 : Nat.Prime 2320301 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (23203, 1)]) (.cons p2 (.cons p5 (.cons p23203 .nil))) (by decide +kernel)
private theorem p46406021 : Nat.Prime 46406021 :=
  certified_prime (a:=10) (f:=[(2, 2), (5, 1), (2320301, 1)]) (.cons p2 (.cons p5 (.cons p2320301 .nil))) (by decide +kernel)
private theorem p8167459697 : Nat.Prime 8167459697 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (11, 1), (46406021, 1)]) (.cons p2 (.cons p11 (.cons p46406021 .nil))) (by decide +kernel)
private theorem p163349201 : Nat.Prime 163349201 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 2), (7, 1), (227, 1), (257, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p227 (.cons p257 .nil))))) (by decide +kernel)
private theorem p8167460051 : Nat.Prime 8167460051 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 2), (163349201, 1)]) (.cons p2 (.cons p5 (.cons p163349201 .nil))) (by decide +kernel)
private theorem row22592 : Covered 22592 22593 :=
  one (certified_pair (j:=22592) (d:=177) p8167459697 p8167460051 (by decide +kernel))
private theorem p5861 : Nat.Prime 5861 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (293, 1)]) (.cons p2 (.cons p5 (.cons p293 .nil))) (by decide +kernel)
private theorem p8168182651 : Nat.Prime 8168182651 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (5, 2), (19, 1), (163, 1), (5861, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p163 (.cons p5861 .nil)))))) (by decide +kernel)
private theorem p541 : Nat.Prime 541 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p13090037 : Nat.Prime 13090037 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 1), (263, 1), (541, 1)]) (.cons p2 (.cons p23 (.cons p263 (.cons p541 .nil)))) (by decide +kernel)
private theorem p340340963 : Nat.Prime 340340963 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (13090037, 1)]) (.cons p2 (.cons p13 (.cons p13090037 .nil))) (by decide +kernel)
private theorem p8168183113 : Nat.Prime 8168183113 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 1), (340340963, 1)]) (.cons p2 (.cons p3 (.cons p340340963 .nil))) (by decide +kernel)
private theorem row22593 : Covered 22593 22594 :=
  one (certified_pair (j:=22593) (d:=231) p8168182651 p8168183113 (by decide +kernel))
private theorem p32561 : Nat.Prime 32561 :=
  certified_prime (a:=6) (f:=[(2, 4), (5, 1), (11, 1), (37, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p37 .nil)))) (by decide +kernel)
private theorem p4167809 : Nat.Prime 4167809 :=
  certified_prime (a:=3) (f:=[(2, 7), (32561, 1)]) (.cons p2 (.cons p32561 .nil)) (by decide +kernel)
private theorem p4084452821 : Nat.Prime 4084452821 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 2), (4167809, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p4167809 .nil)))) (by decide +kernel)
private theorem p8168905643 : Nat.Prime 8168905643 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (4084452821, 1)]) (.cons p2 (.cons p4084452821 .nil)) (by decide +kernel)
private theorem p8168906201 : Nat.Prime 8168906201 :=
  certified_prime_with_fuel (fuel:=33) (a:=12) (f:=[(2, 3), (5, 2), (7, 1), (13, 1), (367, 1), (1223, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p367 (.cons p1223 .nil)))))) (by decide +kernel)
private theorem row22594 : Covered 22594 22595 :=
  one (certified_pair (j:=22594) (d:=279) p8168905643 p8168906201 (by decide +kernel))
private theorem p228713 : Nat.Prime 228713 :=
  certified_prime (a:=6) (f:=[(2, 3), (11, 1), (23, 1), (113, 1)]) (.cons p2 (.cons p11 (.cons p23 (.cons p113 .nil)))) (by decide +kernel)
private theorem p8169628361 : Nat.Prime 8169628361 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 3), (5, 1), (19, 1), (47, 1), (228713, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p47 (.cons p228713 .nil))))) (by decide +kernel)
private theorem p2333 : Nat.Prime 2333 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (53, 1)]) (.cons p2 (.cons p11 (.cons p53 .nil))) (by decide +kernel)
private theorem p69991 : Nat.Prime 69991 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (2333, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2333 .nil)))) (by decide +kernel)
private theorem p57532603 : Nat.Prime 57532603 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (137, 1), (69991, 1)]) (.cons p2 (.cons p3 (.cons p137 (.cons p69991 .nil)))) (by decide +kernel)
private theorem p8169629627 : Nat.Prime 8169629627 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (71, 1), (57532603, 1)]) (.cons p2 (.cons p71 (.cons p57532603 .nil))) (by decide +kernel)
private theorem row22595 : Covered 22595 22596 :=
  one (certified_pair (j:=22595) (d:=633) p8169628361 p8169629627 (by decide +kernel))
private theorem p18912851 : Nat.Prime 18912851 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (11, 1), (137, 1), (251, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p137 (.cons p251 .nil))))) (by decide +kernel)
private theorem p226954213 : Nat.Prime 226954213 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (18912851, 1)]) (.cons p2 (.cons p3 (.cons p18912851 .nil))) (by decide +kernel)
private theorem p8170351669 : Nat.Prime 8170351669 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 2), (226954213, 1)]) (.cons p2 (.cons p3 (.cons p226954213 .nil))) (by decide +kernel)
private theorem p467 : Nat.Prime 467 :=
  certified_prime (a:=2) (f:=[(2, 1), (233, 1)]) (.cons p2 (.cons p233 .nil)) (by decide +kernel)
private theorem p353053 : Nat.Prime 353053 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (7, 1), (467, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p467 .nil)))) (by decide +kernel)
private theorem p8170352527 : Nat.Prime 8170352527 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (19, 1), (29, 1), (353053, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p29 (.cons p353053 .nil)))))) (by decide +kernel)
private theorem row22596 : Covered 22596 22597 :=
  one (certified_pair (j:=22596) (d:=429) p8170351669 p8170352527 (by decide +kernel))
private theorem p2371 : Nat.Prime 2371 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p79 .nil)))) (by decide +kernel)
private theorem p6088729 : Nat.Prime 6088729 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (107, 1), (2371, 1)]) (.cons p2 (.cons p3 (.cons p107 (.cons p2371 .nil)))) (by decide +kernel)
private theorem p8171074319 : Nat.Prime 8171074319 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (11, 1), (61, 1), (6088729, 1)]) (.cons p2 (.cons p11 (.cons p61 (.cons p6088729 .nil)))) (by decide +kernel)
private theorem p1657 : Nat.Prime 1657 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p712511 : Nat.Prime 712511 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (43, 1), (1657, 1)]) (.cons p2 (.cons p5 (.cons p43 (.cons p1657 .nil)))) (by decide +kernel)
private theorem p8171076149 : Nat.Prime 8171076149 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (47, 1), (61, 1), (712511, 1)]) (.cons p2 (.cons p47 (.cons p61 (.cons p712511 .nil)))) (by decide +kernel)
private theorem row22597 : Covered 22597 22598 :=
  one (certified_pair (j:=22597) (d:=915) p8171074319 p8171076149 (by decide +kernel))
private theorem p1361 : Nat.Prime 1361 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p17 .nil))) (by decide +kernel)
private theorem p11119 : Nat.Prime 11119 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p109 .nil)))) (by decide +kernel)
private theorem p817179787 : Nat.Prime 817179787 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (1361, 1), (11119, 1)]) (.cons p2 (.cons p3 (.cons p1361 (.cons p11119 .nil)))) (by decide +kernel)
private theorem p8171797871 : Nat.Prime 8171797871 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 1), (5, 1), (817179787, 1)]) (.cons p2 (.cons p5 (.cons p817179787 .nil))) (by decide +kernel)
private theorem p1037557 : Nat.Prime 1037557 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 3), (13, 1), (739, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p739 .nil)))) (by decide +kernel)
private theorem p8171798933 : Nat.Prime 8171798933 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 1), (179, 1), (1037557, 1)]) (.cons p2 (.cons p11 (.cons p179 (.cons p1037557 .nil)))) (by decide +kernel)
private theorem row22598 : Covered 22598 22599 :=
  one (certified_pair (j:=22598) (d:=531) p8171797871 p8171798933 (by decide +kernel))
private theorem p2347 : Nat.Prime 2347 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p23 .nil)))) (by decide +kernel)
private theorem p248783 : Nat.Prime 248783 :=
  certified_prime (a:=5) (f:=[(2, 1), (53, 1), (2347, 1)]) (.cons p2 (.cons p53 (.cons p2347 .nil))) (by decide +kernel)
private theorem p8172521551 : Nat.Prime 8172521551 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 2), (5, 2), (73, 1), (248783, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p73 (.cons p248783 .nil))))) (by decide +kernel)
private theorem p8172521653 : Nat.Prime 8172521653 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 1), (199, 1), (1033, 1), (3313, 1)]) (.cons p2 (.cons p3 (.cons p199 (.cons p1033 (.cons p3313 .nil))))) (by decide +kernel)
private theorem row22599 : Covered 22599 22600 :=
  one (certified_pair (j:=22599) (d:=51) p8172521551 p8172521653 (by decide +kernel))
private theorem p33409 : Nat.Prime 33409 :=
  certified_prime (a:=7) (f:=[(2, 7), (3, 2), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p122321 : Nat.Prime 122321 :=
  certified_prime (a:=6) (f:=[(2, 4), (5, 1), (11, 1), (139, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p139 .nil)))) (by decide +kernel)
private theorem p8173244579 : Nat.Prime 8173244579 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (33409, 1), (122321, 1)]) (.cons p2 (.cons p33409 (.cons p122321 .nil))) (by decide +kernel)
private theorem p5821 : Nat.Prime 5821 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p97 .nil)))) (by decide +kernel)
private theorem p3597379 : Nat.Prime 3597379 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (103, 1), (5821, 1)]) (.cons p2 (.cons p3 (.cons p103 (.cons p5821 .nil)))) (by decide +kernel)
private theorem p8173245089 : Nat.Prime 8173245089 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (71, 1), (3597379, 1)]) (.cons p2 (.cons p71 (.cons p3597379 .nil))) (by decide +kernel)
private theorem row22600 : Covered 22600 22601 :=
  one (certified_pair (j:=22600) (d:=255) p8173244579 p8173245089 (by decide +kernel))
private theorem p3137 : Nat.Prime 3137 :=
  certified_prime (a:=3) (f:=[(2, 6), (7, 2)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p8173967969 : Nat.Prime 8173967969 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (107, 1), (761, 1), (3137, 1)]) (.cons p2 (.cons p107 (.cons p761 (.cons p3137 .nil)))) (by decide +kernel)
private theorem p317263 : Nat.Prime 317263 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 2), (19, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p19 (.cons p23 .nil))))) (by decide +kernel)
private theorem p1903579 : Nat.Prime 1903579 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (317263, 1)]) (.cons p2 (.cons p3 (.cons p317263 .nil))) (by decide +kernel)
private theorem p8173968227 : Nat.Prime 8173968227 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (19, 1), (113, 1), (1903579, 1)]) (.cons p2 (.cons p19 (.cons p113 (.cons p1903579 .nil)))) (by decide +kernel)
private theorem row22601 : Covered 22601 22602 :=
  one (certified_pair (j:=22601) (d:=129) p8173967969 p8173968227 (by decide +kernel))
private theorem p22349 : Nat.Prime 22349 :=
  certified_prime (a:=2) (f:=[(2, 2), (37, 1), (151, 1)]) (.cons p2 (.cons p37 (.cons p151 .nil))) (by decide +kernel)
private theorem p44699 : Nat.Prime 44699 :=
  certified_prime (a:=2) (f:=[(2, 1), (22349, 1)]) (.cons p2 (.cons p22349 .nil)) (by decide +kernel)
private theorem p89399 : Nat.Prime 89399 :=
  certified_prime (a:=7) (f:=[(2, 1), (44699, 1)]) (.cons p2 (.cons p44699 .nil)) (by decide +kernel)
private theorem p178799 : Nat.Prime 178799 :=
  certified_prime (a:=11) (f:=[(2, 1), (89399, 1)]) (.cons p2 (.cons p89399 .nil)) (by decide +kernel)
private theorem p454149461 : Nat.Prime 454149461 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (127, 1), (178799, 1)]) (.cons p2 (.cons p5 (.cons p127 (.cons p178799 .nil)))) (by decide +kernel)
private theorem p8174690299 : Nat.Prime 8174690299 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 2), (454149461, 1)]) (.cons p2 (.cons p3 (.cons p454149461 .nil))) (by decide +kernel)
private theorem p667867 : Nat.Prime 667867 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (79, 1), (1409, 1)]) (.cons p2 (.cons p3 (.cons p79 (.cons p1409 .nil)))) (by decide +kernel)
private theorem p20036011 : Nat.Prime 20036011 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (667867, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p667867 .nil)))) (by decide +kernel)
private theorem p8174692489 : Nat.Prime 8174692489 :=
  certified_prime_with_fuel (fuel:=33) (a:=14) (f:=[(2, 3), (3, 1), (17, 1), (20036011, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p20036011 .nil)))) (by decide +kernel)
private theorem row22602 : Covered 22602 22603 :=
  one (certified_pair (j:=22602) (d:=1095) p8174690299 p8174692489 (by decide +kernel))
private theorem p142553 : Nat.Prime 142553 :=
  certified_prime (a:=3) (f:=[(2, 3), (103, 1), (173, 1)]) (.cons p2 (.cons p103 (.cons p173 .nil))) (by decide +kernel)
private theorem p8175414551 : Nat.Prime 8175414551 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 1), (5, 2), (31, 1), (37, 1), (142553, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p37 (.cons p142553 .nil))))) (by decide +kernel)
private theorem p479 : Nat.Prime 479 :=
  certified_prime (a:=13) (f:=[(2, 1), (239, 1)]) (.cons p2 (.cons p239 .nil)) (by decide +kernel)
private theorem p1013 : Nat.Prime 1013 :=
  certified_prime (a:=3) (f:=[(2, 2), (11, 1), (23, 1)]) (.cons p2 (.cons p11 (.cons p23 .nil))) (by decide +kernel)
private theorem p26339 : Nat.Prime 26339 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (1013, 1)]) (.cons p2 (.cons p13 (.cons p1013 .nil))) (by decide +kernel)
private theorem p2043853723 : Nat.Prime 2043853723 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 4), (479, 1), (26339, 1)]) (.cons p2 (.cons p3 (.cons p479 (.cons p26339 .nil)))) (by decide +kernel)
private theorem p8175414893 : Nat.Prime 8175414893 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (2043853723, 1)]) (.cons p2 (.cons p2043853723 .nil)) (by decide +kernel)
private theorem row22603 : Covered 22603 22604 :=
  one (certified_pair (j:=22603) (d:=171) p8175414551 p8175414893 (by decide +kernel))
private theorem p977 : Nat.Prime 977 :=
  certified_prime (a:=3) (f:=[(2, 4), (61, 1)]) (.cons p2 (.cons p61 .nil)) (by decide +kernel)
private theorem p487 : Nat.Prime 487 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 5)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p1046077 : Nat.Prime 1046077 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (179, 1), (487, 1)]) (.cons p2 (.cons p3 (.cons p179 (.cons p487 .nil)))) (by decide +kernel)
private theorem p8176137833 : Nat.Prime 8176137833 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (977, 1), (1046077, 1)]) (.cons p2 (.cons p977 (.cons p1046077 .nil))) (by decide +kernel)
private theorem p631 : Nat.Prime 631 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p1451 : Nat.Prime 1451 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (29, 1)]) (.cons p2 (.cons p5 (.cons p29 .nil))) (by decide +kernel)
private theorem p8176138331 : Nat.Prime 8176138331 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (19, 1), (47, 1), (631, 1), (1451, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p47 (.cons p631 (.cons p1451 .nil)))))) (by decide +kernel)
private theorem row22604 : Covered 22604 22605 :=
  one (certified_pair (j:=22604) (d:=249) p8176137833 p8176138331 (by decide +kernel))
private theorem p2293 : Nat.Prime 2293 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (191, 1)]) (.cons p2 (.cons p3 (.cons p191 .nil))) (by decide +kernel)
private theorem p16981 : Nat.Prime 16981 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (283, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p283 .nil)))) (by decide +kernel)
private theorem p8176860931 : Nat.Prime 8176860931 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (2293, 1), (16981, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p2293 (.cons p16981 .nil)))))) (by decide +kernel)
private theorem p157 : Nat.Prime 157 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p14195941 : Nat.Prime 14195941 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (11, 1), (137, 1), (157, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p137 (.cons p157 .nil)))))) (by decide +kernel)
private theorem p8176862017 : Nat.Prime 8176862017 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 6), (3, 2), (14195941, 1)]) (.cons p2 (.cons p3 (.cons p14195941 .nil))) (by decide +kernel)
private theorem row22605 : Covered 22605 22606 :=
  one (certified_pair (j:=22605) (d:=543) p8176860931 p8176862017 (by decide +kernel))
private theorem p563 : Nat.Prime 563 :=
  certified_prime (a:=2) (f:=[(2, 1), (281, 1)]) (.cons p2 (.cons p281 .nil)) (by decide +kernel)
private theorem p10046173 : Nat.Prime 10046173 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (563, 1), (1487, 1)]) (.cons p2 (.cons p3 (.cons p563 (.cons p1487 .nil)))) (by decide +kernel)
private theorem p8177584823 : Nat.Prime 8177584823 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (11, 1), (37, 1), (10046173, 1)]) (.cons p2 (.cons p11 (.cons p37 (.cons p10046173 .nil)))) (by decide +kernel)
private theorem p229 : Nat.Prime 229 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p19 .nil))) (by decide +kernel)
private theorem p9161 : Nat.Prime 9161 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (229, 1)]) (.cons p2 (.cons p5 (.cons p229 .nil))) (by decide +kernel)
private theorem p8177584973 : Nat.Prime 8177584973 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (41, 1), (5443, 1), (9161, 1)]) (.cons p2 (.cons p41 (.cons p5443 (.cons p9161 .nil)))) (by decide +kernel)
private theorem row22606 : Covered 22606 22607 :=
  one (certified_pair (j:=22606) (d:=75) p8177584823 p8177584973 (by decide +kernel))
private theorem p3049 : Nat.Prime 3049 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (127, 1)]) (.cons p2 (.cons p3 (.cons p127 .nil))) (by decide +kernel)
private theorem p10993 : Nat.Prime 10993 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (229, 1)]) (.cons p2 (.cons p3 (.cons p229 .nil))) (by decide +kernel)
private theorem p8178308309 : Nat.Prime 8178308309 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (61, 1), (3049, 1), (10993, 1)]) (.cons p2 (.cons p61 (.cons p3049 (.cons p10993 .nil)))) (by decide +kernel)
private theorem p991 : Nat.Prime 991 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p45587 : Nat.Prime 45587 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (991, 1)]) (.cons p2 (.cons p23 (.cons p991 .nil))) (by decide +kernel)
private theorem p13676101 : Nat.Prime 13676101 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 2), (45587, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p45587 .nil)))) (by decide +kernel)
private theorem p8178308399 : Nat.Prime 8178308399 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (13, 1), (23, 1), (13676101, 1)]) (.cons p2 (.cons p13 (.cons p23 (.cons p13676101 .nil)))) (by decide +kernel)
private theorem row22607 : Covered 22607 22608 :=
  one (certified_pair (j:=22607) (d:=45) p8178308309 p8178308399 (by decide +kernel))
private theorem p1621 : Nat.Prime 1621 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 4), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p8009 : Nat.Prime 8009 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p8179031071 : Nat.Prime 8179031071 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (7, 1), (1621, 1), (8009, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p1621 (.cons p8009 .nil)))))) (by decide +kernel)
private theorem p681586051 : Nat.Prime 681586051 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (19, 2), (41, 1), (307, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p41 (.cons p307 .nil)))))) (by decide +kernel)
private theorem p8179032613 : Nat.Prime 8179032613 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (681586051, 1)]) (.cons p2 (.cons p3 (.cons p681586051 .nil))) (by decide +kernel)
private theorem row22608 : Covered 22608 22609 :=
  one (certified_pair (j:=22608) (d:=771) p8179031071 p8179032613 (by decide +kernel))
private theorem p14321 : Nat.Prime 14321 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (179, 1)]) (.cons p2 (.cons p5 (.cons p179 .nil))) (by decide +kernel)
private theorem p20399 : Nat.Prime 20399 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (31, 1), (47, 1)]) (.cons p2 (.cons p7 (.cons p31 (.cons p47 .nil)))) (by decide +kernel)
private theorem p8179754213 : Nat.Prime 8179754213 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (14321, 1), (20399, 1)]) (.cons p2 (.cons p7 (.cons p14321 (.cons p20399 .nil)))) (by decide +kernel)
private theorem p5851 : Nat.Prime 5851 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p139801 : Nat.Prime 139801 :=
  certified_prime (a:=19) (f:=[(2, 3), (3, 1), (5, 2), (233, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p233 .nil)))) (by decide +kernel)
private theorem p8179756511 : Nat.Prime 8179756511 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (5, 1), (5851, 1), (139801, 1)]) (.cons p2 (.cons p5 (.cons p5851 (.cons p139801 .nil)))) (by decide +kernel)
private theorem row22609 : Covered 22609 22610 :=
  one (certified_pair (j:=22609) (d:=1149) p8179754213 p8179756511 (by decide +kernel))
private theorem p3511 : Nat.Prime 3511 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 3), (5, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p63199 : Nat.Prime 63199 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (3511, 1)]) (.cons p2 (.cons p3 (.cons p3511 .nil))) (by decide +kernel)
private theorem p102255983 : Nat.Prime 102255983 :=
  certified_prime (a:=5) (f:=[(2, 1), (809, 1), (63199, 1)]) (.cons p2 (.cons p809 (.cons p63199 .nil))) (by decide +kernel)
private theorem p8180478641 : Nat.Prime 8180478641 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (5, 1), (102255983, 1)]) (.cons p2 (.cons p5 (.cons p102255983 .nil))) (by decide +kernel)
private theorem p353 : Nat.Prime 353 :=
  certified_prime (a:=3) (f:=[(2, 5), (11, 1)]) (.cons p2 (.cons p11 .nil)) (by decide +kernel)
private theorem p8180479187 : Nat.Prime 8180479187 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (11, 2), (17, 1), (43, 1), (131, 1), (353, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p43 (.cons p131 (.cons p353 .nil)))))) (by decide +kernel)
private theorem row22610 : Covered 22610 22611 :=
  one (certified_pair (j:=22610) (d:=273) p8180478641 p8180479187 (by decide +kernel))
private theorem p2789 : Nat.Prime 2789 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (41, 1)]) (.cons p2 (.cons p17 (.cons p41 .nil))) (by decide +kernel)
private theorem p7639 : Nat.Prime 7639 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (19, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p67 .nil)))) (by decide +kernel)
private theorem p488897 : Nat.Prime 488897 :=
  certified_prime (a:=3) (f:=[(2, 6), (7639, 1)]) (.cons p2 (.cons p7639 .nil)) (by decide +kernel)
private theorem p8181202399 : Nat.Prime 8181202399 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (2789, 1), (488897, 1)]) (.cons p2 (.cons p3 (.cons p2789 (.cons p488897 .nil)))) (by decide +kernel)
private theorem p359 : Nat.Prime 359 :=
  certified_prime (a:=7) (f:=[(2, 1), (179, 1)]) (.cons p2 (.cons p179 .nil)) (by decide +kernel)
private theorem p24348817 : Nat.Prime 24348817 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 3), (157, 1), (359, 1)]) (.cons p2 (.cons p3 (.cons p157 (.cons p359 .nil)))) (by decide +kernel)
private theorem p97395269 : Nat.Prime 97395269 :=
  certified_prime (a:=2) (f:=[(2, 2), (24348817, 1)]) (.cons p2 (.cons p24348817 .nil)) (by decide +kernel)
private theorem p8181202597 : Nat.Prime 8181202597 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (97395269, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p97395269 .nil)))) (by decide +kernel)
private theorem row22611 : Covered 22611 22612 :=
  one (certified_pair (j:=22611) (d:=99) p8181202399 p8181202597 (by decide +kernel))
private theorem p311 : Nat.Prime 311 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (31, 1)]) (.cons p2 (.cons p5 (.cons p31 .nil))) (by decide +kernel)
private theorem p439133 : Nat.Prime 439133 :=
  certified_prime (a:=2) (f:=[(2, 2), (311, 1), (353, 1)]) (.cons p2 (.cons p311 (.cons p353 .nil))) (by decide +kernel)
private theorem p8181926057 : Nat.Prime 8181926057 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (17, 1), (137, 1), (439133, 1)]) (.cons p2 (.cons p17 (.cons p137 (.cons p439133 .nil)))) (by decide +kernel)
private theorem p122741 : Nat.Prime 122741 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (17, 1), (19, 2)]) (.cons p2 (.cons p5 (.cons p17 (.cons p19 .nil)))) (by decide +kernel)
private theorem p736447 : Nat.Prime 736447 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (122741, 1)]) (.cons p2 (.cons p3 (.cons p122741 .nil))) (by decide +kernel)
private theorem p8181926171 : Nat.Prime 8181926171 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (101, 1), (736447, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p101 (.cons p736447 .nil))))) (by decide +kernel)
private theorem row22612 : Covered 22612 22613 :=
  one (certified_pair (j:=22612) (d:=57) p8181926057 p8181926171 (by decide +kernel))
private theorem p27644087 : Nat.Prime 27644087 :=
  certified_prime (a:=5) (f:=[(2, 1), (41, 1), (443, 1), (761, 1)]) (.cons p2 (.cons p41 (.cons p443 (.cons p761 .nil)))) (by decide +kernel)
private theorem p8182649753 : Nat.Prime 8182649753 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (37, 1), (27644087, 1)]) (.cons p2 (.cons p37 (.cons p27644087 .nil))) (by decide +kernel)
private theorem p23333 : Nat.Prime 23333 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (307, 1)]) (.cons p2 (.cons p19 (.cons p307 .nil))) (by decide +kernel)
private theorem p797 : Nat.Prime 797 :=
  certified_prime (a:=2) (f:=[(2, 2), (199, 1)]) (.cons p2 (.cons p199 .nil)) (by decide +kernel)
private theorem p35069 : Nat.Prime 35069 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (797, 1)]) (.cons p2 (.cons p11 (.cons p797 .nil))) (by decide +kernel)
private theorem p8182649771 : Nat.Prime 8182649771 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (23333, 1), (35069, 1)]) (.cons p2 (.cons p5 (.cons p23333 (.cons p35069 .nil)))) (by decide +kernel)
private theorem row22613 : Covered 22613 22614 :=
  one (certified_pair (j:=22613) (d:=9) p8182649753 p8182649771 (by decide +kernel))
private theorem p419 : Nat.Prime 419 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (19, 1)]) (.cons p2 (.cons p11 (.cons p19 .nil))) (by decide +kernel)
private theorem p7577197 : Nat.Prime 7577197 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (11, 1), (137, 1), (419, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p137 (.cons p419 .nil))))) (by decide +kernel)
private theorem p8183372761 : Nat.Prime 8183372761 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 3), (3, 3), (5, 1), (7577197, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7577197 .nil)))) (by decide +kernel)
private theorem p19681 : Nat.Prime 19681 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 1), (5, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 .nil)))) (by decide +kernel)
private theorem p590431 : Nat.Prime 590431 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (19681, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19681 .nil)))) (by decide +kernel)
private theorem p17712931 : Nat.Prime 17712931 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (590431, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p590431 .nil)))) (by decide +kernel)
private theorem p8183374123 : Nat.Prime 8183374123 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (17712931, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p17712931 .nil))))) (by decide +kernel)
private theorem row22614 : Covered 22614 22615 :=
  one (certified_pair (j:=22614) (d:=681) p8183372761 p8183374123 (by decide +kernel))
private theorem p7879 : Nat.Prime 7879 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p101 .nil)))) (by decide +kernel)
private theorem p378193 : Nat.Prime 378193 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (7879, 1)]) (.cons p2 (.cons p3 (.cons p7879 .nil))) (by decide +kernel)
private theorem p8184096521 : Nat.Prime 8184096521 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (541, 1), (378193, 1)]) (.cons p2 (.cons p5 (.cons p541 (.cons p378193 .nil)))) (by decide +kernel)
private theorem p911 : Nat.Prime 911 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p32797 : Nat.Prime 32797 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (911, 1)]) (.cons p2 (.cons p3 (.cons p911 .nil))) (by decide +kernel)
private theorem p124769 : Nat.Prime 124769 :=
  certified_prime (a:=3) (f:=[(2, 5), (7, 1), (557, 1)]) (.cons p2 (.cons p7 (.cons p557 .nil))) (by decide +kernel)
private theorem p8184097787 : Nat.Prime 8184097787 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (32797, 1), (124769, 1)]) (.cons p2 (.cons p32797 (.cons p124769 .nil))) (by decide +kernel)
private theorem row22615 : Covered 22615 22616 :=
  one (certified_pair (j:=22615) (d:=633) p8184096521 p8184097787 (by decide +kernel))
private theorem p7537 : Nat.Prime 7537 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (157, 1)]) (.cons p2 (.cons p3 (.cons p157 .nil))) (by decide +kernel)
private theorem p18269689 : Nat.Prime 18269689 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 1), (101, 1), (7537, 1)]) (.cons p2 (.cons p3 (.cons p101 (.cons p7537 .nil)))) (by decide +kernel)
private theorem p8184820673 : Nat.Prime 8184820673 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 6), (7, 1), (18269689, 1)]) (.cons p2 (.cons p7 (.cons p18269689 .nil))) (by decide +kernel)
private theorem p4027 : Nat.Prime 4027 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p61 .nil)))) (by decide +kernel)
private theorem p59779 : Nat.Prime 59779 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 6), (41, 1)]) (.cons p2 (.cons p3 (.cons p41 .nil))) (by decide +kernel)
private theorem p8184821123 : Nat.Prime 8184821123 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (17, 1), (4027, 1), (59779, 1)]) (.cons p2 (.cons p17 (.cons p4027 (.cons p59779 .nil)))) (by decide +kernel)
private theorem row22616 : Covered 22616 22617 :=
  one (certified_pair (j:=22616) (d:=225) p8184820673 p8184821123 (by decide +kernel))
private theorem p12433 : Nat.Prime 12433 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 1), (7, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p37 .nil)))) (by decide +kernel)
private theorem p149197 : Nat.Prime 149197 :=
  certified_prime (a:=17) (f:=[(2, 2), (3, 1), (12433, 1)]) (.cons p2 (.cons p3 (.cons p12433 .nil))) (by decide +kernel)
private theorem p75792077 : Nat.Prime 75792077 :=
  certified_prime (a:=2) (f:=[(2, 2), (127, 1), (149197, 1)]) (.cons p2 (.cons p127 (.cons p149197 .nil))) (by decide +kernel)
private theorem p8185544317 : Nat.Prime 8185544317 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 2), (3, 3), (75792077, 1)]) (.cons p2 (.cons p3 (.cons p75792077 .nil))) (by decide +kernel)
private theorem p197 : Nat.Prime 197 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p106541 : Nat.Prime 106541 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (7, 1), (761, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p761 .nil)))) (by decide +kernel)
private theorem p8185545031 : Nat.Prime 8185545031 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (197, 1), (106541, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p197 (.cons p106541 .nil)))))) (by decide +kernel)
private theorem row22617 : Covered 22617 22618 :=
  one (certified_pair (j:=22617) (d:=357) p8185544317 p8185545031 (by decide +kernel))
private theorem p3697 : Nat.Prime 3697 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p6100051 : Nat.Prime 6100051 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (11, 1), (3697, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p3697 .nil))))) (by decide +kernel)
private theorem p8186268443 : Nat.Prime 8186268443 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (11, 1), (61, 1), (6100051, 1)]) (.cons p2 (.cons p11 (.cons p61 (.cons p6100051 .nil)))) (by decide +kernel)
private theorem p22619 : Nat.Prime 22619 :=
  certified_prime (a:=2) (f:=[(2, 1), (43, 1), (263, 1)]) (.cons p2 (.cons p43 (.cons p263 .nil))) (by decide +kernel)
private theorem p204656713 : Nat.Prime 204656713 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (13, 1), (29, 1), (22619, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p29 (.cons p22619 .nil))))) (by decide +kernel)
private theorem p8186268521 : Nat.Prime 8186268521 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (204656713, 1)]) (.cons p2 (.cons p5 (.cons p204656713 .nil))) (by decide +kernel)
private theorem row22618 : Covered 22618 22619 :=
  one (certified_pair (j:=22618) (d:=39) p8186268443 p8186268521 (by decide +kernel))
private theorem p1103 : Nat.Prime 1103 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (29, 1)]) (.cons p2 (.cons p19 (.cons p29 .nil))) (by decide +kernel)
private theorem p2207 : Nat.Prime 2207 :=
  certified_prime (a:=5) (f:=[(2, 1), (1103, 1)]) (.cons p2 (.cons p1103 .nil)) (by decide +kernel)
private theorem p39727 : Nat.Prime 39727 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (2207, 1)]) (.cons p2 (.cons p3 (.cons p2207 .nil))) (by decide +kernel)
private theorem p158909 : Nat.Prime 158909 :=
  certified_prime (a:=2) (f:=[(2, 2), (39727, 1)]) (.cons p2 (.cons p39727 .nil)) (by decide +kernel)
private theorem p58478513 : Nat.Prime 58478513 :=
  certified_prime (a:=3) (f:=[(2, 4), (23, 1), (158909, 1)]) (.cons p2 (.cons p23 (.cons p158909 .nil))) (by decide +kernel)
private theorem p8186991821 : Nat.Prime 8186991821 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (58478513, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p58478513 .nil)))) (by decide +kernel)
private theorem p3373 : Nat.Prime 3373 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (281, 1)]) (.cons p2 (.cons p3 (.cons p281 .nil))) (by decide +kernel)
private theorem p1213607 : Nat.Prime 1213607 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (109, 1), (293, 1)]) (.cons p2 (.cons p19 (.cons p109 (.cons p293 .nil)))) (by decide +kernel)
private theorem p8186992823 : Nat.Prime 8186992823 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3373, 1), (1213607, 1)]) (.cons p2 (.cons p3373 (.cons p1213607 .nil))) (by decide +kernel)
private theorem row22619 : Covered 22619 22620 :=
  one (certified_pair (j:=22619) (d:=501) p8186991821 p8186992823 (by decide +kernel))
private theorem p1723 : Nat.Prime 1723 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p41 .nil)))) (by decide +kernel)
private theorem p413521 : Nat.Prime 413521 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 1), (1723, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1723 .nil)))) (by decide +kernel)
private theorem p27292387 : Nat.Prime 27292387 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (413521, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p413521 .nil)))) (by decide +kernel)
private theorem p8187716101 : Nat.Prime 8187716101 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (5, 2), (27292387, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p27292387 .nil)))) (by decide +kernel)
private theorem p3847 : Nat.Prime 3847 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (641, 1)]) (.cons p2 (.cons p3 (.cons p641 .nil))) (by decide +kernel)
private theorem p8187716287 : Nat.Prime 8187716287 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 2), (317, 1), (373, 1), (3847, 1)]) (.cons p2 (.cons p3 (.cons p317 (.cons p373 (.cons p3847 .nil))))) (by decide +kernel)
private theorem row22620 : Covered 22620 22621 :=
  one (certified_pair (j:=22620) (d:=93) p8187716101 p8187716287 (by decide +kernel))
private theorem p607 : Nat.Prime 607 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p101 .nil))) (by decide +kernel)
private theorem p140521 : Nat.Prime 140521 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (1171, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1171 .nil)))) (by decide +kernel)
private theorem p2047109929 : Nat.Prime 2047109929 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (607, 1), (140521, 1)]) (.cons p2 (.cons p3 (.cons p607 (.cons p140521 .nil)))) (by decide +kernel)
private theorem p8188439717 : Nat.Prime 8188439717 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (2047109929, 1)]) (.cons p2 (.cons p2047109929 .nil)) (by decide +kernel)
private theorem p49663 : Nat.Prime 49663 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (31, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p89 .nil)))) (by decide +kernel)
private theorem p1787869 : Nat.Prime 1787869 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (49663, 1)]) (.cons p2 (.cons p3 (.cons p49663 .nil))) (by decide +kernel)
private theorem p17878691 : Nat.Prime 17878691 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (1787869, 1)]) (.cons p2 (.cons p5 (.cons p1787869 .nil))) (by decide +kernel)
private theorem p8188440479 : Nat.Prime 8188440479 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (229, 1), (17878691, 1)]) (.cons p2 (.cons p229 (.cons p17878691 .nil))) (by decide +kernel)
private theorem row22621 : Covered 22621 22622 :=
  one (certified_pair (j:=22621) (d:=381) p8188439717 p8188440479 (by decide +kernel))
private theorem p9133 : Nat.Prime 9133 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (761, 1)]) (.cons p2 (.cons p3 (.cons p761 .nil))) (by decide +kernel)
private theorem p54799 : Nat.Prime 54799 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (9133, 1)]) (.cons p2 (.cons p3 (.cons p9133 .nil))) (by decide +kernel)
private theorem p8189162561 : Nat.Prime 8189162561 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 6), (5, 1), (467, 1), (54799, 1)]) (.cons p2 (.cons p5 (.cons p467 (.cons p54799 .nil)))) (by decide +kernel)
private theorem p5017871 : Nat.Prime 5017871 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 1), (11, 3), (13, 1), (29, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p13 (.cons p29 .nil))))) (by decide +kernel)
private theorem p240857809 : Nat.Prime 240857809 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5017871, 1)]) (.cons p2 (.cons p3 (.cons p5017871 .nil))) (by decide +kernel)
private theorem p8189165507 : Nat.Prime 8189165507 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (17, 1), (240857809, 1)]) (.cons p2 (.cons p17 (.cons p240857809 .nil))) (by decide +kernel)
private theorem row22622 : Covered 22622 22623 :=
  one (certified_pair (j:=22622) (d:=1473) p8189162561 p8189165507 (by decide +kernel))
private theorem p673 : Nat.Prime 673 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p8189887753 : Nat.Prime 8189887753 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 3), (53, 1), (673, 1), (1063, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p673 (.cons p1063 .nil))))) (by decide +kernel)
private theorem p8189888251 : Nat.Prime 8189888251 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 1), (3, 1), (5, 3), (19, 1), (73, 1), (7873, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p73 (.cons p7873 .nil)))))) (by decide +kernel)
private theorem row22623 : Covered 22623 22624 :=
  one (certified_pair (j:=22623) (d:=249) p8189887753 p8189888251 (by decide +kernel))
private theorem p461 : Nat.Prime 461 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p23 .nil))) (by decide +kernel)
private theorem p1442009 : Nat.Prime 1442009 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (23, 1), (461, 1)]) (.cons p2 (.cons p17 (.cons p23 (.cons p461 .nil)))) (by decide +kernel)
private theorem p11536073 : Nat.Prime 11536073 :=
  certified_prime (a:=3) (f:=[(2, 3), (1442009, 1)]) (.cons p2 (.cons p1442009 .nil)) (by decide +kernel)
private theorem p8190611831 : Nat.Prime 8190611831 :=
  certified_prime_with_fuel (fuel:=33) (a:=19) (f:=[(2, 1), (5, 1), (71, 1), (11536073, 1)]) (.cons p2 (.cons p5 (.cons p71 (.cons p11536073 .nil)))) (by decide +kernel)
private theorem p8893 : Nat.Prime 8893 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (13, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 .nil)))) (by decide +kernel)
private theorem p35573 : Nat.Prime 35573 :=
  certified_prime (a:=2) (f:=[(2, 2), (8893, 1)]) (.cons p2 (.cons p8893 .nil)) (by decide +kernel)
private theorem p120450179 : Nat.Prime 120450179 :=
  certified_prime (a:=2) (f:=[(2, 1), (1693, 1), (35573, 1)]) (.cons p2 (.cons p1693 (.cons p35573 .nil))) (by decide +kernel)
private theorem p8190612173 : Nat.Prime 8190612173 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (17, 1), (120450179, 1)]) (.cons p2 (.cons p17 (.cons p120450179 .nil))) (by decide +kernel)
private theorem row22624 : Covered 22624 22625 :=
  one (certified_pair (j:=22624) (d:=171) p8190611831 p8190612173 (by decide +kernel))
private theorem p146273857 : Nat.Prime 146273857 :=
  certified_prime (a:=13) (f:=[(2, 6), (3, 1), (19, 1), (101, 1), (397, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p101 (.cons p397 .nil))))) (by decide +kernel)
private theorem p585095429 : Nat.Prime 585095429 :=
  certified_prime (a:=2) (f:=[(2, 2), (146273857, 1)]) (.cons p2 (.cons p146273857 .nil)) (by decide +kernel)
private theorem p8191336007 : Nat.Prime 8191336007 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (585095429, 1)]) (.cons p2 (.cons p7 (.cons p585095429 .nil))) (by decide +kernel)
private theorem p1321 : Nat.Prime 1321 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p310043 : Nat.Prime 310043 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (41, 1), (199, 1)]) (.cons p2 (.cons p19 (.cons p41 (.cons p199 .nil)))) (by decide +kernel)
private theorem p8191336061 : Nat.Prime 8191336061 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (1321, 1), (310043, 1)]) (.cons p2 (.cons p5 (.cons p1321 (.cons p310043 .nil)))) (by decide +kernel)
private theorem row22625 : Covered 22625 22626 :=
  one (certified_pair (j:=22625) (d:=27) p8191336007 p8191336061 (by decide +kernel))
private theorem p111493 : Nat.Prime 111493 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (19, 1), (163, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p163 .nil)))) (by decide +kernel)
private theorem p105026407 : Nat.Prime 105026407 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (157, 1), (111493, 1)]) (.cons p2 (.cons p3 (.cons p157 (.cons p111493 .nil)))) (by decide +kernel)
private theorem p8192059747 : Nat.Prime 8192059747 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (105026407, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p105026407 .nil)))) (by decide +kernel)
private theorem p7459 : Nat.Prime 7459 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p113 .nil)))) (by decide +kernel)
private theorem p29837 : Nat.Prime 29837 :=
  certified_prime (a:=2) (f:=[(2, 2), (7459, 1)]) (.cons p2 (.cons p7459 .nil)) (by decide +kernel)
private theorem p596741 : Nat.Prime 596741 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (29837, 1)]) (.cons p2 (.cons p5 (.cons p29837 .nil))) (by decide +kernel)
private theorem p8192060449 : Nat.Prime 8192060449 :=
  certified_prime_with_fuel (fuel:=33) (a:=14) (f:=[(2, 5), (3, 1), (11, 1), (13, 1), (596741, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p596741 .nil))))) (by decide +kernel)
private theorem row22626 : Covered 22626 22627 :=
  one (certified_pair (j:=22626) (d:=351) p8192059747 p8192060449 (by decide +kernel))
private theorem p1481 : Nat.Prime 1481 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (37, 1)]) (.cons p2 (.cons p5 (.cons p37 .nil))) (by decide +kernel)
private theorem p2963 : Nat.Prime 2963 :=
  certified_prime (a:=2) (f:=[(2, 1), (1481, 1)]) (.cons p2 (.cons p1481 .nil)) (by decide +kernel)
private theorem p138251 : Nat.Prime 138251 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 3), (7, 1), (79, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p79 .nil)))) (by decide +kernel)
private theorem p276503 : Nat.Prime 276503 :=
  certified_prime (a:=5) (f:=[(2, 1), (138251, 1)]) (.cons p2 (.cons p138251 .nil)) (by decide +kernel)
private theorem p8192783891 : Nat.Prime 8192783891 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (2963, 1), (276503, 1)]) (.cons p2 (.cons p5 (.cons p2963 (.cons p276503 .nil)))) (by decide +kernel)
private theorem p1303 : Nat.Prime 1303 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (7, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 .nil)))) (by decide +kernel)
private theorem p8192784497 : Nat.Prime 8192784497 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (13, 1), (19, 1), (37, 1), (43, 1), (1303, 1)]) (.cons p2 (.cons p13 (.cons p19 (.cons p37 (.cons p43 (.cons p1303 .nil)))))) (by decide +kernel)
private theorem row22627 : Covered 22627 22628 :=
  one (certified_pair (j:=22627) (d:=303) p8192783891 p8192784497 (by decide +kernel))
private theorem p177011 : Nat.Prime 177011 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (31, 1), (571, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p571 .nil)))) (by decide +kernel)
private theorem p354023 : Nat.Prime 354023 :=
  certified_prime (a:=5) (f:=[(2, 1), (177011, 1)]) (.cons p2 (.cons p177011 .nil)) (by decide +kernel)
private theorem p8193508313 : Nat.Prime 8193508313 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (11, 1), (263, 1), (354023, 1)]) (.cons p2 (.cons p11 (.cons p263 (.cons p354023 .nil)))) (by decide +kernel)
private theorem p8193508331 : Nat.Prime 8193508331 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (5, 1), (7, 1), (29, 1), (1063, 1), (3797, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p29 (.cons p1063 (.cons p3797 .nil)))))) (by decide +kernel)
private theorem row22628 : Covered 22628 22629 :=
  one (certified_pair (j:=22628) (d:=9) p8193508313 p8193508331 (by decide +kernel))
private theorem p3448751 : Nat.Prime 3448751 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 4), (31, 1), (89, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p89 .nil)))) (by decide +kernel)
private theorem p227617567 : Nat.Prime 227617567 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (3448751, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p3448751 .nil)))) (by decide +kernel)
private theorem p8194232413 : Nat.Prime 8194232413 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 2), (227617567, 1)]) (.cons p2 (.cons p3 (.cons p227617567 .nil))) (by decide +kernel)
private theorem p1381 : Nat.Prime 1381 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 .nil)))) (by decide +kernel)
private theorem p5651 : Nat.Prime 5651 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (113, 1)]) (.cons p2 (.cons p5 (.cons p113 .nil))) (by decide +kernel)
private theorem p8194232551 : Nat.Prime 8194232551 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 1), (5, 2), (7, 1), (1381, 1), (5651, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p1381 (.cons p5651 .nil)))))) (by decide +kernel)
private theorem row22629 : Covered 22629 22630 :=
  one (certified_pair (j:=22629) (d:=69) p8194232413 p8194232551 (by decide +kernel))
private theorem p834857 : Nat.Prime 834857 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (53, 1), (179, 1)]) (.cons p2 (.cons p11 (.cons p53 (.cons p179 .nil)))) (by decide +kernel)
private theorem p2048739079 : Nat.Prime 2048739079 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (409, 1), (834857, 1)]) (.cons p2 (.cons p3 (.cons p409 (.cons p834857 .nil)))) (by decide +kernel)
private theorem p8194956317 : Nat.Prime 8194956317 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (2048739079, 1)]) (.cons p2 (.cons p2048739079 .nil)) (by decide +kernel)
private theorem p8194957031 : Nat.Prime 8194957031 :=
  certified_prime_with_fuel (fuel:=33) (a:=35) (f:=[(2, 1), (5, 1), (13, 2), (71, 1), (163, 1), (419, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p71 (.cons p163 (.cons p419 .nil)))))) (by decide +kernel)
private theorem row22630 : Covered 22630 22631 :=
  one (certified_pair (j:=22630) (d:=357) p8194956317 p8194957031 (by decide +kernel))
private theorem p8195680553 : Nat.Prime 8195680553 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (17, 1), (19, 1), (31, 1), (101, 1), (1013, 1)]) (.cons p2 (.cons p17 (.cons p19 (.cons p31 (.cons p101 (.cons p1013 .nil)))))) (by decide +kernel)
private theorem p347 : Nat.Prime 347 :=
  certified_prime (a:=2) (f:=[(2, 1), (173, 1)]) (.cons p2 (.cons p173 .nil)) (by decide +kernel)
private theorem p696083 : Nat.Prime 696083 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (59, 1), (347, 1)]) (.cons p2 (.cons p17 (.cons p59 (.cons p347 .nil)))) (by decide +kernel)
private theorem p8195681243 : Nat.Prime 8195681243 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (29, 2), (696083, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p696083 .nil)))) (by decide +kernel)
private theorem row22631 : Covered 22631 22632 :=
  one (certified_pair (j:=22631) (d:=345) p8195680553 p8195681243 (by decide +kernel))
private theorem p1877 : Nat.Prime 1877 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (67, 1)]) (.cons p2 (.cons p7 (.cons p67 .nil))) (by decide +kernel)
private theorem p8196404767 : Nat.Prime 8196404767 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 1), (11, 1), (109, 1), (607, 1), (1877, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p109 (.cons p607 (.cons p1877 .nil)))))) (by decide +kernel)
private theorem p457 : Nat.Prime 457 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p19 .nil))) (by decide +kernel)
private theorem p429581 : Nat.Prime 429581 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (47, 1), (457, 1)]) (.cons p2 (.cons p5 (.cons p47 (.cons p457 .nil)))) (by decide +kernel)
private theorem p136606759 : Nat.Prime 136606759 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (53, 1), (429581, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p429581 .nil)))) (by decide +kernel)
private theorem p8196405541 : Nat.Prime 8196405541 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (136606759, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p136606759 .nil)))) (by decide +kernel)
private theorem row22632 : Covered 22632 22633 :=
  one (certified_pair (j:=22632) (d:=387) p8196404767 p8196405541 (by decide +kernel))
private theorem p8197129403 : Nat.Prime 8197129403 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (11, 1), (107, 1), (127, 1), (3917, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p107 (.cons p127 (.cons p3917 .nil)))))) (by decide +kernel)
private theorem p7901 : Nat.Prime 7901 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (79, 1)]) (.cons p2 (.cons p5 (.cons p79 .nil))) (by decide +kernel)
private theorem p8197129481 : Nat.Prime 8197129481 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (37, 1), (701, 1), (7901, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p701 (.cons p7901 .nil))))) (by decide +kernel)
private theorem row22633 : Covered 22633 22634 :=
  one (certified_pair (j:=22633) (d:=39) p8197129403 p8197129481 (by decide +kernel))
private theorem p128091461 : Nat.Prime 128091461 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (7, 1), (53, 1), (61, 1), (283, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p53 (.cons p61 (.cons p283 .nil)))))) (by decide +kernel)
private theorem p1024731689 : Nat.Prime 1024731689 :=
  certified_prime (a:=3) (f:=[(2, 3), (128091461, 1)]) (.cons p2 (.cons p128091461 .nil)) (by decide +kernel)
private theorem p8197853513 : Nat.Prime 8197853513 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (1024731689, 1)]) (.cons p2 (.cons p1024731689 .nil)) (by decide +kernel)
private theorem p167611 : Nat.Prime 167611 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (37, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 (.cons p151 .nil))))) (by decide +kernel)
private theorem p8197854011 : Nat.Prime 8197854011 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (67, 1), (73, 1), (167611, 1)]) (.cons p2 (.cons p5 (.cons p67 (.cons p73 (.cons p167611 .nil))))) (by decide +kernel)
private theorem row22634 : Covered 22634 22635 :=
  one (certified_pair (j:=22634) (d:=249) p8197853513 p8197854011 (by decide +kernel))
private theorem p757 : Nat.Prime 757 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p33427 : Nat.Prime 33427 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (619, 1)]) (.cons p2 (.cons p3 (.cons p619 .nil))) (by decide +kernel)
private theorem p1805059 : Nat.Prime 1805059 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (33427, 1)]) (.cons p2 (.cons p3 (.cons p33427 .nil))) (by decide +kernel)
private theorem p8198577979 : Nat.Prime 8198577979 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (757, 1), (1805059, 1)]) (.cons p2 (.cons p3 (.cons p757 (.cons p1805059 .nil)))) (by decide +kernel)
private theorem p59441 : Nat.Prime 59441 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (743, 1)]) (.cons p2 (.cons p5 (.cons p743 .nil))) (by decide +kernel)
private theorem p8198578249 : Nat.Prime 8198578249 :=
  certified_prime_with_fuel (fuel:=33) (a:=31) (f:=[(2, 3), (3, 1), (7, 1), (821, 1), (59441, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p821 (.cons p59441 .nil))))) (by decide +kernel)
private theorem row22635 : Covered 22635 22636 :=
  one (certified_pair (j:=22635) (d:=135) p8198577979 p8198578249 (by decide +kernel))
private theorem p2213 : Nat.Prime 2213 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (79, 1)]) (.cons p2 (.cons p7 (.cons p79 .nil))) (by decide +kernel)
private theorem p11093 : Nat.Prime 11093 :=
  certified_prime (a:=2) (f:=[(2, 2), (47, 1), (59, 1)]) (.cons p2 (.cons p47 (.cons p59 .nil))) (by decide +kernel)
private theorem p8199302207 : Nat.Prime 8199302207 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (167, 1), (2213, 1), (11093, 1)]) (.cons p2 (.cons p167 (.cons p2213 (.cons p11093 .nil)))) (by decide +kernel)
private theorem p4889 : Nat.Prime 4889 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (47, 1)]) (.cons p2 (.cons p13 (.cons p47 .nil))) (by decide +kernel)
private theorem p22067 : Nat.Prime 22067 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (17, 1), (59, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p59 .nil)))) (by decide +kernel)
private theorem p8199302789 : Nat.Prime 8199302789 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (19, 1), (4889, 1), (22067, 1)]) (.cons p2 (.cons p19 (.cons p4889 (.cons p22067 .nil)))) (by decide +kernel)
private theorem row22636 : Covered 22636 22637 :=
  one (certified_pair (j:=22636) (d:=291) p8199302207 p8199302789 (by decide +kernel))
private theorem p15889 : Nat.Prime 15889 :=
  certified_prime (a:=21) (f:=[(2, 4), (3, 1), (331, 1)]) (.cons p2 (.cons p3 (.cons p331 .nil))) (by decide +kernel)
private theorem p8200026899 : Nat.Prime 8200026899 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (191, 1), (193, 1), (15889, 1)]) (.cons p2 (.cons p7 (.cons p191 (.cons p193 (.cons p15889 .nil))))) (by decide +kernel)
private theorem p29131 : Nat.Prime 29131 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (971, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p971 .nil)))) (by decide +kernel)
private theorem p8200026929 : Nat.Prime 8200026929 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (73, 1), (241, 1), (29131, 1)]) (.cons p2 (.cons p73 (.cons p241 (.cons p29131 .nil)))) (by decide +kernel)
private theorem row22637 : Covered 22637 22638 :=
  one (certified_pair (j:=22637) (d:=15) p8200026899 p8200026929 (by decide +kernel))
private theorem p587 : Nat.Prime 587 :=
  certified_prime (a:=2) (f:=[(2, 1), (293, 1)]) (.cons p2 (.cons p293 .nil)) (by decide +kernel)
private theorem p85703 : Nat.Prime 85703 :=
  certified_prime (a:=5) (f:=[(2, 1), (73, 1), (587, 1)]) (.cons p2 (.cons p73 (.cons p587 .nil))) (by decide +kernel)
private theorem p3085309 : Nat.Prime 3085309 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (85703, 1)]) (.cons p2 (.cons p3 (.cons p85703 .nil))) (by decide +kernel)
private theorem p8200751323 : Nat.Prime 8200751323 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (443, 1), (3085309, 1)]) (.cons p2 (.cons p3 (.cons p443 (.cons p3085309 .nil)))) (by decide +kernel)
private theorem p30577 : Nat.Prime 30577 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (7, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p8200751401 : Nat.Prime 8200751401 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 3), (3, 2), (5, 2), (149, 1), (30577, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p149 (.cons p30577 .nil))))) (by decide +kernel)
private theorem row22638 : Covered 22638 22639 :=
  one (certified_pair (j:=22638) (d:=39) p8200751323 p8200751401 (by decide +kernel))
private theorem p38593 : Nat.Prime 38593 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 2), (67, 1)]) (.cons p2 (.cons p3 (.cons p67 .nil))) (by decide +kernel)
private theorem p8201475617 : Nat.Prime 8201475617 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (29, 1), (229, 1), (38593, 1)]) (.cons p2 (.cons p29 (.cons p229 (.cons p38593 .nil)))) (by decide +kernel)
private theorem p469031 : Nat.Prime 469031 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 1), (17, 1), (31, 1), (89, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p31 (.cons p89 .nil))))) (by decide +kernel)
private theorem p8201476067 : Nat.Prime 8201476067 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (1249, 1), (469031, 1)]) (.cons p2 (.cons p7 (.cons p1249 (.cons p469031 .nil)))) (by decide +kernel)
private theorem row22639 : Covered 22639 22640 :=
  one (certified_pair (j:=22639) (d:=225) p8201475617 p8201476067 (by decide +kernel))
private theorem p6745229 : Nat.Prime 6745229 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (19, 1), (31, 1), (409, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p31 (.cons p409 .nil))))) (by decide +kernel)
private theorem p53961833 : Nat.Prime 53961833 :=
  certified_prime (a:=3) (f:=[(2, 3), (6745229, 1)]) (.cons p2 (.cons p6745229 .nil)) (by decide +kernel)
private theorem p8202198617 : Nat.Prime 8202198617 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (19, 1), (53961833, 1)]) (.cons p2 (.cons p19 (.cons p53961833 .nil))) (by decide +kernel)
private theorem p433 : Nat.Prime 433 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 3)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p8202202091 : Nat.Prime 8202202091 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (5, 1), (53, 1), (103, 1), (347, 1), (433, 1)]) (.cons p2 (.cons p5 (.cons p53 (.cons p103 (.cons p347 (.cons p433 .nil)))))) (by decide +kernel)
private theorem row22640 : Covered 22640 22641 :=
  one (certified_pair (j:=22640) (d:=1737) p8202198617 p8202202091 (by decide +kernel))
private theorem p41231 : Nat.Prime 41231 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (19, 1), (31, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p19 (.cons p31 .nil))))) (by decide +kernel)
private theorem p82463 : Nat.Prime 82463 :=
  certified_prime (a:=5) (f:=[(2, 1), (41231, 1)]) (.cons p2 (.cons p41231 .nil)) (by decide +kernel)
private theorem p8202924463 : Nat.Prime 8202924463 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 1), (59, 1), (281, 1), (82463, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p281 (.cons p82463 .nil))))) (by decide +kernel)
private theorem p1567 : Nat.Prime 1567 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p577 : Nat.Prime 577 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 2)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p20773 : Nat.Prime 20773 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (577, 1)]) (.cons p2 (.cons p3 (.cons p577 .nil))) (by decide +kernel)
private theorem p8202925333 : Nat.Prime 8202925333 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 2), (3, 2), (7, 1), (1567, 1), (20773, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1567 (.cons p20773 .nil))))) (by decide +kernel)
private theorem row22641 : Covered 22641 22642 :=
  one (certified_pair (j:=22641) (d:=435) p8202924463 p8202925333 (by decide +kernel))
private theorem p2683 : Nat.Prime 2683 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (149, 1)]) (.cons p2 (.cons p3 (.cons p149 .nil))) (by decide +kernel)
private theorem p76441 : Nat.Prime 76441 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (5, 1), (7, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 .nil))))) (by decide +kernel)
private theorem p8203648121 : Nat.Prime 8203648121 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (2683, 1), (76441, 1)]) (.cons p2 (.cons p5 (.cons p2683 (.cons p76441 .nil)))) (by decide +kernel)
private theorem p17291 : Nat.Prime 17291 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (7, 1), (13, 1), (19, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p19 .nil))))) (by decide +kernel)
private theorem p34583 : Nat.Prime 34583 :=
  certified_prime (a:=5) (f:=[(2, 1), (17291, 1)]) (.cons p2 (.cons p17291 .nil)) (by decide +kernel)
private theorem p829993 : Nat.Prime 829993 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (34583, 1)]) (.cons p2 (.cons p3 (.cons p34583 .nil))) (by decide +kernel)
private theorem p585975059 : Nat.Prime 585975059 :=
  certified_prime (a:=2) (f:=[(2, 1), (353, 1), (829993, 1)]) (.cons p2 (.cons p353 (.cons p829993 .nil))) (by decide +kernel)
private theorem p8203650827 : Nat.Prime 8203650827 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (585975059, 1)]) (.cons p2 (.cons p7 (.cons p585975059 .nil))) (by decide +kernel)
private theorem row22642 : Covered 22642 22643 :=
  one (certified_pair (j:=22642) (d:=1353) p8203648121 p8203650827 (by decide +kernel))
private theorem p22651 : Nat.Prime 22651 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (151, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p151 .nil)))) (by decide +kernel)
private theorem p24417779 : Nat.Prime 24417779 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (11, 1), (22651, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p22651 .nil)))) (by decide +kernel)
private theorem p293013349 : Nat.Prime 293013349 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (24417779, 1)]) (.cons p2 (.cons p3 (.cons p24417779 .nil))) (by decide +kernel)
private theorem p8204373773 : Nat.Prime 8204373773 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (293013349, 1)]) (.cons p2 (.cons p7 (.cons p293013349 .nil))) (by decide +kernel)
private theorem p6607 : Nat.Prime 6607 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (367, 1)]) (.cons p2 (.cons p3 (.cons p367 .nil))) (by decide +kernel)
private theorem p8204374391 : Nat.Prime 8204374391 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (5, 1), (23, 1), (5399, 1), (6607, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p5399 (.cons p6607 .nil))))) (by decide +kernel)
private theorem row22643 : Covered 22643 22644 :=
  one (certified_pair (j:=22643) (d:=309) p8204373773 p8204374391 (by decide +kernel))
private theorem p1951 : Nat.Prime 1951 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p9103 : Nat.Prime 9103 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (37, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p41 .nil)))) (by decide +kernel)
private theorem p8205098287 : Nat.Prime 8205098287 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (1951, 1), (9103, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p1951 (.cons p9103 .nil)))))) (by decide +kernel)
private theorem p66643 : Nat.Prime 66643 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (29, 1), (383, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p383 .nil)))) (by decide +kernel)
private theorem p666431 : Nat.Prime 666431 :=
  certified_prime (a:=23) (f:=[(2, 1), (5, 1), (66643, 1)]) (.cons p2 (.cons p5 (.cons p66643 .nil))) (by decide +kernel)
private theorem p11995759 : Nat.Prime 11995759 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (666431, 1)]) (.cons p2 (.cons p3 (.cons p666431 .nil))) (by decide +kernel)
private theorem p8205099157 : Nat.Prime 8205099157 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 2), (3, 2), (19, 1), (11995759, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p11995759 .nil)))) (by decide +kernel)
private theorem row22644 : Covered 22644 22645 :=
  one (certified_pair (j:=22644) (d:=435) p8205098287 p8205099157 (by decide +kernel))
private theorem p39163 : Nat.Prime 39163 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (61, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p107 .nil)))) (by decide +kernel)
private theorem p8205823391 : Nat.Prime 8205823391 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 1), (5, 1), (23, 1), (911, 1), (39163, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p911 (.cons p39163 .nil))))) (by decide +kernel)
private theorem p45293 : Nat.Prime 45293 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 2), (67, 1)]) (.cons p2 (.cons p13 (.cons p67 .nil))) (by decide +kernel)
private theorem p8205823397 : Nat.Prime 8205823397 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (45293, 2)]) (.cons p2 (.cons p45293 .nil)) (by decide +kernel)
private theorem row22645 : Covered 22645 22646 :=
  one (certified_pair (j:=22645) (d:=3) p8205823391 p8205823397 (by decide +kernel))
private theorem p661 : Nat.Prime 661 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p506327 : Nat.Prime 506327 :=
  certified_prime (a:=5) (f:=[(2, 1), (383, 1), (661, 1)]) (.cons p2 (.cons p383 (.cons p661 .nil))) (by decide +kernel)
private theorem p8206548017 : Nat.Prime 8206548017 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (1013, 1), (506327, 1)]) (.cons p2 (.cons p1013 (.cons p506327 .nil))) (by decide +kernel)
private theorem p21617 : Nat.Prime 21617 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (193, 1)]) (.cons p2 (.cons p7 (.cons p193 .nil))) (by decide +kernel)
private theorem p719 : Nat.Prime 719 :=
  certified_prime (a:=11) (f:=[(2, 1), (359, 1)]) (.cons p2 (.cons p359 .nil)) (by decide +kernel)
private theorem p189817 : Nat.Prime 189817 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (11, 1), (719, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p719 .nil)))) (by decide +kernel)
private theorem p8206548179 : Nat.Prime 8206548179 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (21617, 1), (189817, 1)]) (.cons p2 (.cons p21617 (.cons p189817 .nil))) (by decide +kernel)
private theorem row22646 : Covered 22646 22647 :=
  one (certified_pair (j:=22646) (d:=81) p8206548017 p8206548179 (by decide +kernel))
private theorem p6991 : Nat.Prime 6991 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (233, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p233 .nil)))) (by decide +kernel)
private theorem p69911 : Nat.Prime 69911 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (6991, 1)]) (.cons p2 (.cons p5 (.cons p6991 .nil))) (by decide +kernel)
private theorem p8207271757 : Nat.Prime 8207271757 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 3), (1087, 1), (69911, 1)]) (.cons p2 (.cons p3 (.cons p1087 (.cons p69911 .nil)))) (by decide +kernel)
private theorem p14401 : Nat.Prime 14401 :=
  certified_prime (a:=11) (f:=[(2, 6), (3, 2), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p8207273911 : Nat.Prime 8207273911 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (11, 2), (157, 1), (14401, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p157 (.cons p14401 .nil)))))) (by decide +kernel)
private theorem row22647 : Covered 22647 22648 :=
  one (certified_pair (j:=22647) (d:=1077) p8207271757 p8207273911 (by decide +kernel))
private theorem p30757 : Nat.Prime 30757 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (11, 1), (233, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p233 .nil)))) (by decide +kernel)
private theorem p8207997563 : Nat.Prime 8207997563 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (17, 1), (47, 1), (167, 1), (30757, 1)]) (.cons p2 (.cons p17 (.cons p47 (.cons p167 (.cons p30757 .nil))))) (by decide +kernel)
private theorem p6529 : Nat.Prime 6529 :=
  certified_prime (a:=7) (f:=[(2, 7), (3, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p8207997641 : Nat.Prime 8207997641 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 3), (5, 1), (53, 1), (593, 1), (6529, 1)]) (.cons p2 (.cons p5 (.cons p53 (.cons p593 (.cons p6529 .nil))))) (by decide +kernel)
private theorem row22648 : Covered 22648 22649 :=
  one (certified_pair (j:=22648) (d:=39) p8207997563 p8207997641 (by decide +kernel))
private theorem p2503 : Nat.Prime 2503 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (139, 1)]) (.cons p2 (.cons p3 (.cons p139 .nil))) (by decide +kernel)
private theorem p2758307 : Nat.Prime 2758307 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (29, 1), (2503, 1)]) (.cons p2 (.cons p19 (.cons p29 (.cons p2503 .nil)))) (by decide +kernel)
private theorem p2052180409 : Nat.Prime 2052180409 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (31, 1), (2758307, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p2758307 .nil)))) (by decide +kernel)
private theorem p8208721637 : Nat.Prime 8208721637 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (2052180409, 1)]) (.cons p2 (.cons p2052180409 .nil)) (by decide +kernel)
private theorem p586337369 : Nat.Prime 586337369 :=
  certified_prime (a:=3) (f:=[(2, 3), (61, 1), (67, 1), (79, 1), (227, 1)]) (.cons p2 (.cons p61 (.cons p67 (.cons p79 (.cons p227 .nil))))) (by decide +kernel)
private theorem p8208723167 : Nat.Prime 8208723167 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (586337369, 1)]) (.cons p2 (.cons p7 (.cons p586337369 .nil))) (by decide +kernel)
private theorem row22649 : Covered 22649 22650 :=
  one (certified_pair (j:=22649) (d:=765) p8208721637 p8208723167 (by decide +kernel))
private theorem p12216439 : Nat.Prime 12216439 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (13, 1), (17, 1), (37, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 (.cons p37 (.cons p83 .nil)))))) (by decide +kernel)
private theorem p8209447009 : Nat.Prime 8209447009 :=
  certified_prime_with_fuel (fuel:=33) (a:=23) (f:=[(2, 5), (3, 1), (7, 1), (12216439, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p12216439 .nil)))) (by decide +kernel)
private theorem p41941 : Nat.Prime 41941 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (233, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p233 .nil)))) (by decide +kernel)
private theorem p8209447459 : Nat.Prime 8209447459 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (17, 1), (19, 1), (101, 1), (41941, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p19 (.cons p101 (.cons p41941 .nil)))))) (by decide +kernel)
private theorem row22650 : Covered 22650 22651 :=
  one (certified_pair (j:=22650) (d:=225) p8209447009 p8209447459 (by decide +kernel))
private theorem p139439 : Nat.Prime 139439 :=
  certified_prime (a:=11) (f:=[(2, 1), (13, 1), (31, 1), (173, 1)]) (.cons p2 (.cons p13 (.cons p31 (.cons p173 .nil)))) (by decide +kernel)
private theorem p2788781 : Nat.Prime 2788781 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (139439, 1)]) (.cons p2 (.cons p5 (.cons p139439 .nil))) (by decide +kernel)
private theorem p1026271409 : Nat.Prime 1026271409 :=
  certified_prime (a:=3) (f:=[(2, 4), (23, 1), (2788781, 1)]) (.cons p2 (.cons p23 (.cons p2788781 .nil))) (by decide +kernel)
private theorem p8210171273 : Nat.Prime 8210171273 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (1026271409, 1)]) (.cons p2 (.cons p1026271409 .nil)) (by decide +kernel)
private theorem p751 : Nat.Prime 751 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 3)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p13638161 : Nat.Prime 13638161 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (227, 1), (751, 1)]) (.cons p2 (.cons p5 (.cons p227 (.cons p751 .nil)))) (by decide +kernel)
private theorem p8210172923 : Nat.Prime 8210172923 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (43, 1), (13638161, 1)]) (.cons p2 (.cons p7 (.cons p43 (.cons p13638161 .nil)))) (by decide +kernel)
private theorem row22651 : Covered 22651 22652 :=
  one (certified_pair (j:=22651) (d:=825) p8210171273 p8210172923 (by decide +kernel))
private theorem p3203 : Nat.Prime 3203 :=
  certified_prime (a:=2) (f:=[(2, 1), (1601, 1)]) (.cons p2 (.cons p1601 .nil)) (by decide +kernel)
private theorem p1709 : Nat.Prime 1709 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (61, 1)]) (.cons p2 (.cons p7 (.cons p61 .nil))) (by decide +kernel)
private theorem p1281751 : Nat.Prime 1281751 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 3), (1709, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1709 .nil)))) (by decide +kernel)
private theorem p8210896907 : Nat.Prime 8210896907 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3203, 1), (1281751, 1)]) (.cons p2 (.cons p3203 (.cons p1281751 .nil))) (by decide +kernel)
private theorem p2399 : Nat.Prime 2399 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 1), (109, 1)]) (.cons p2 (.cons p11 (.cons p109 .nil))) (by decide +kernel)
private theorem p4799 : Nat.Prime 4799 :=
  certified_prime (a:=7) (f:=[(2, 1), (2399, 1)]) (.cons p2 (.cons p2399 .nil)) (by decide +kernel)
private theorem p7129 : Nat.Prime 7129 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 4), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p205272427 : Nat.Prime 205272427 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (4799, 1), (7129, 1)]) (.cons p2 (.cons p3 (.cons p4799 (.cons p7129 .nil)))) (by decide +kernel)
private theorem p8210897081 : Nat.Prime 8210897081 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 3), (5, 1), (205272427, 1)]) (.cons p2 (.cons p5 (.cons p205272427 .nil))) (by decide +kernel)
private theorem row22652 : Covered 22652 22653 :=
  one (certified_pair (j:=22652) (d:=87) p8210896907 p8210897081 (by decide +kernel))
private theorem p2287 : Nat.Prime 2287 :=
  certified_prime (a:=19) (f:=[(2, 1), (3, 2), (127, 1)]) (.cons p2 (.cons p3 (.cons p127 .nil))) (by decide +kernel)
private theorem p22871 : Nat.Prime 22871 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (2287, 1)]) (.cons p2 (.cons p5 (.cons p2287 .nil))) (by decide +kernel)
private theorem p457421 : Nat.Prime 457421 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (22871, 1)]) (.cons p2 (.cons p5 (.cons p22871 .nil))) (by decide +kernel)
private theorem p8211621793 : Nat.Prime 8211621793 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 5), (3, 1), (11, 1), (17, 1), (457421, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 (.cons p457421 .nil))))) (by decide +kernel)
private theorem p2027561 : Nat.Prime 2027561 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (173, 1), (293, 1)]) (.cons p2 (.cons p5 (.cons p173 (.cons p293 .nil)))) (by decide +kernel)
private theorem p8211622051 : Nat.Prime 8211622051 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 4), (5, 2), (2027561, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2027561 .nil)))) (by decide +kernel)
private theorem row22653 : Covered 22653 22654 :=
  one (certified_pair (j:=22653) (d:=129) p8211621793 p8211622051 (by decide +kernel))
private theorem p1105891 : Nat.Prime 1105891 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (191, 1), (193, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p191 (.cons p193 .nil))))) (by decide +kernel)
private theorem p8212346567 : Nat.Prime 8212346567 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (47, 1), (79, 1), (1105891, 1)]) (.cons p2 (.cons p47 (.cons p79 (.cons p1105891 .nil)))) (by decide +kernel)
private theorem p1039 : Nat.Prime 1039 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (173, 1)]) (.cons p2 (.cons p3 (.cons p173 .nil))) (by decide +kernel)
private theorem p10391 : Nat.Prime 10391 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 1), (1039, 1)]) (.cons p2 (.cons p5 (.cons p1039 .nil))) (by decide +kernel)
private theorem p62347 : Nat.Prime 62347 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (10391, 1)]) (.cons p2 (.cons p3 (.cons p10391 .nil))) (by decide +kernel)
private theorem p23068391 : Nat.Prime 23068391 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (37, 1), (62347, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p62347 .nil)))) (by decide +kernel)
private theorem p8212347197 : Nat.Prime 8212347197 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (89, 1), (23068391, 1)]) (.cons p2 (.cons p89 (.cons p23068391 .nil))) (by decide +kernel)
private theorem row22654 : Covered 22654 22655 :=
  one (certified_pair (j:=22654) (d:=315) p8212346567 p8212347197 (by decide +kernel))
private theorem p7177 : Nat.Prime 7177 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (13, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p23 .nil)))) (by decide +kernel)
private theorem p8213071721 : Nat.Prime 8213071721 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (7, 1), (61, 1), (67, 1), (7177, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p61 (.cons p67 (.cons p7177 .nil)))))) (by decide +kernel)
private theorem p8793439 : Nat.Prime 8793439 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (29, 1), (97, 1), (521, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p97 (.cons p521 .nil))))) (by decide +kernel)
private theorem p8213072027 : Nat.Prime 8213072027 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (467, 1), (8793439, 1)]) (.cons p2 (.cons p467 (.cons p8793439 .nil))) (by decide +kernel)
private theorem row22655 : Covered 22655 22656 :=
  one (certified_pair (j:=22655) (d:=153) p8213071721 p8213072027 (by decide +kernel))
private theorem p8213796793 : Nat.Prime 8213796793 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 3), (107, 1), (277, 1), (1283, 1)]) (.cons p2 (.cons p3 (.cons p107 (.cons p277 (.cons p1283 .nil))))) (by decide +kernel)
private theorem p3581 : Nat.Prime 3581 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (179, 1)]) (.cons p2 (.cons p5 (.cons p179 .nil))) (by decide +kernel)
private theorem p191143 : Nat.Prime 191143 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (37, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p37 (.cons p41 .nil))))) (by decide +kernel)
private theorem p1368966167 : Nat.Prime 1368966167 :=
  certified_prime (a:=5) (f:=[(2, 1), (3581, 1), (191143, 1)]) (.cons p2 (.cons p3581 (.cons p191143 .nil))) (by decide +kernel)
private theorem p8213797003 : Nat.Prime 8213797003 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (1368966167, 1)]) (.cons p2 (.cons p3 (.cons p1368966167 .nil))) (by decide +kernel)
private theorem row22656 : Covered 22656 22657 :=
  one (certified_pair (j:=22656) (d:=105) p8213796793 p8213797003 (by decide +kernel))
private theorem p8214521789 : Nat.Prime 8214521789 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 1), (17, 1), (19, 2), (29, 1), (1049, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p19 (.cons p29 (.cons p1049 .nil)))))) (by decide +kernel)
private theorem p8214522119 : Nat.Prime 8214522119 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (11, 1), (41, 1), (83, 1), (113, 1), (971, 1)]) (.cons p2 (.cons p11 (.cons p41 (.cons p83 (.cons p113 (.cons p971 .nil)))))) (by decide +kernel)
private theorem row22657 : Covered 22657 22658 :=
  one (certified_pair (j:=22657) (d:=165) p8214521789 p8214522119 (by decide +kernel))
private theorem p30271 : Nat.Prime 30271 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (1009, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1009 .nil)))) (by decide +kernel)
private theorem p8215246691 : Nat.Prime 8215246691 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (3877, 1), (30271, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p3877 (.cons p30271 .nil))))) (by decide +kernel)
private theorem p23338771 : Nat.Prime 23338771 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (13, 1), (83, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 (.cons p83 (.cons p103 .nil))))))) (by decide +kernel)
private theorem p8215247393 : Nat.Prime 8215247393 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (11, 1), (23338771, 1)]) (.cons p2 (.cons p11 (.cons p23338771 .nil))) (by decide +kernel)
private theorem row22658 : Covered 22658 22659 :=
  one (certified_pair (j:=22658) (d:=351) p8215246691 p8215247393 (by decide +kernel))
private theorem p10657 : Nat.Prime 10657 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 2), (37, 1)]) (.cons p2 (.cons p3 (.cons p37 .nil))) (by decide +kernel)
private theorem p11681 : Nat.Prime 11681 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (73, 1)]) (.cons p2 (.cons p5 (.cons p73 .nil))) (by decide +kernel)
private theorem p8215971523 : Nat.Prime 8215971523 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (10657, 1), (11681, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p10657 (.cons p11681 .nil))))) (by decide +kernel)
private theorem p439 : Nat.Prime 439 :=
  certified_prime (a:=15) (f:=[(2, 1), (3, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p73 .nil))) (by decide +kernel)
private theorem p8215972801 : Nat.Prime 8215972801 :=
  certified_prime_with_fuel (fuel:=33) (a:=23) (f:=[(2, 6), (3, 1), (5, 2), (7, 1), (439, 1), (557, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p439 (.cons p557 .nil)))))) (by decide +kernel)
private theorem row22659 : Covered 22659 22660 :=
  one (certified_pair (j:=22659) (d:=639) p8215971523 p8215972801 (by decide +kernel))
private theorem p3251 : Nat.Prime 3251 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 3), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p221069 : Nat.Prime 221069 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (3251, 1)]) (.cons p2 (.cons p17 (.cons p3251 .nil))) (by decide +kernel)
private theorem p1768553 : Nat.Prime 1768553 :=
  certified_prime (a:=3) (f:=[(2, 3), (221069, 1)]) (.cons p2 (.cons p221069 .nil)) (by decide +kernel)
private theorem p8216697239 : Nat.Prime 8216697239 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (23, 1), (101, 1), (1768553, 1)]) (.cons p2 (.cons p23 (.cons p101 (.cons p1768553 .nil)))) (by decide +kernel)
private theorem p6761 : Nat.Prime 6761 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (13, 2)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p303827 : Nat.Prime 303827 :=
  certified_prime (a:=2) (f:=[(2, 1), (73, 1), (2081, 1)]) (.cons p2 (.cons p73 (.cons p2081 .nil))) (by decide +kernel)
private theorem p8216697389 : Nat.Prime 8216697389 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (6761, 1), (303827, 1)]) (.cons p2 (.cons p6761 (.cons p303827 .nil))) (by decide +kernel)
private theorem row22660 : Covered 22660 22661 :=
  one (certified_pair (j:=22660) (d:=75) p8216697239 p8216697389 (by decide +kernel))
private theorem p337 : Nat.Prime 337 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p3371 : Nat.Prime 3371 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (337, 1)]) (.cons p2 (.cons p5 (.cons p337 .nil))) (by decide +kernel)
private theorem p2831641 : Nat.Prime 2831641 :=
  certified_prime (a:=19) (f:=[(2, 3), (3, 1), (5, 1), (7, 1), (3371, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p3371 .nil))))) (by decide +kernel)
private theorem p8217422183 : Nat.Prime 8217422183 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (1451, 1), (2831641, 1)]) (.cons p2 (.cons p1451 (.cons p2831641 .nil))) (by decide +kernel)
private theorem p1511 : Nat.Prime 1511 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (151, 1)]) (.cons p2 (.cons p5 (.cons p151 .nil))) (by decide +kernel)
private theorem p19945201 : Nat.Prime 19945201 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 2), (11, 1), (1511, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p1511 .nil))))) (by decide +kernel)
private theorem p8217422813 : Nat.Prime 8217422813 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (103, 1), (19945201, 1)]) (.cons p2 (.cons p103 (.cons p19945201 .nil))) (by decide +kernel)
private theorem row22661 : Covered 22661 22662 :=
  one (certified_pair (j:=22661) (d:=315) p8217422183 p8217422813 (by decide +kernel))
private theorem p463 : Nat.Prime 463 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p5557 : Nat.Prime 5557 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (463, 1)]) (.cons p2 (.cons p3 (.cons p463 .nil))) (by decide +kernel)
private theorem p722411 : Nat.Prime 722411 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (13, 1), (5557, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p5557 .nil)))) (by decide +kernel)
private theorem p8218147537 : Nat.Prime 8218147537 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 4), (3, 2), (79, 1), (722411, 1)]) (.cons p2 (.cons p3 (.cons p79 (.cons p722411 .nil)))) (by decide +kernel)
private theorem p113809 : Nat.Prime 113809 :=
  certified_prime (a:=14) (f:=[(2, 4), (3, 1), (2371, 1)]) (.cons p2 (.cons p3 (.cons p2371 .nil))) (by decide +kernel)
private theorem p8218147891 : Nat.Prime 8218147891 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (29, 1), (83, 1), (113809, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p83 (.cons p113809 .nil)))))) (by decide +kernel)
private theorem row22662 : Covered 22662 22663 :=
  one (certified_pair (j:=22662) (d:=177) p8218147537 p8218147891 (by decide +kernel))
private theorem p44017 : Nat.Prime 44017 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (7, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p131 .nil)))) (by decide +kernel)
private theorem p440171 : Nat.Prime 440171 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (44017, 1)]) (.cons p2 (.cons p5 (.cons p44017 .nil))) (by decide +kernel)
private theorem p2054718229 : Nat.Prime 2054718229 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (389, 1), (440171, 1)]) (.cons p2 (.cons p3 (.cons p389 (.cons p440171 .nil)))) (by decide +kernel)
private theorem p8218872917 : Nat.Prime 8218872917 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (2054718229, 1)]) (.cons p2 (.cons p2054718229 .nil)) (by decide +kernel)
private theorem p69463 : Nat.Prime 69463 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (17, 1), (227, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p227 .nil)))) (by decide +kernel)
private theorem p833557 : Nat.Prime 833557 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (69463, 1)]) (.cons p2 (.cons p3 (.cons p69463 .nil))) (by decide +kernel)
private theorem p8335571 : Nat.Prime 8335571 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (833557, 1)]) (.cons p2 (.cons p5 (.cons p833557 .nil))) (by decide +kernel)
private theorem p8218873007 : Nat.Prime 8218873007 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (17, 1), (29, 1), (8335571, 1)]) (.cons p2 (.cons p17 (.cons p29 (.cons p8335571 .nil)))) (by decide +kernel)
private theorem row22663 : Covered 22663 22664 :=
  one (certified_pair (j:=22663) (d:=45) p8218872917 p8218873007 (by decide +kernel))
private theorem p1669 : Nat.Prime 1669 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p139 .nil))) (by decide +kernel)
private theorem p8219598017 : Nat.Prime 8219598017 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 6), (7, 1), (1669, 1), (10993, 1)]) (.cons p2 (.cons p7 (.cons p1669 (.cons p10993 .nil)))) (by decide +kernel)
private theorem p23311 : Nat.Prime 23311 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (7, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p37 .nil))))) (by decide +kernel)
private theorem p176303 : Nat.Prime 176303 :=
  certified_prime (a:=15) (f:=[(2, 1), (7, 3), (257, 1)]) (.cons p2 (.cons p7 (.cons p257 .nil))) (by decide +kernel)
private theorem p8219598467 : Nat.Prime 8219598467 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (23311, 1), (176303, 1)]) (.cons p2 (.cons p23311 (.cons p176303 .nil))) (by decide +kernel)
private theorem row22664 : Covered 22664 22665 :=
  one (certified_pair (j:=22664) (d:=225) p8219598017 p8219598467 (by decide +kernel))
private theorem p150721 : Nat.Prime 150721 :=
  certified_prime (a:=31) (f:=[(2, 6), (3, 1), (5, 1), (157, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p157 .nil)))) (by decide +kernel)
private theorem p8220323341 : Nat.Prime 8220323341 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 3), (5, 1), (101, 1), (150721, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p101 (.cons p150721 .nil))))) (by decide +kernel)
private theorem p1201 : Nat.Prime 1201 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p18701 : Nat.Prime 18701 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (11, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p17 .nil)))) (by decide +kernel)
private theorem p8220323767 : Nat.Prime 8220323767 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 1), (61, 1), (1201, 1), (18701, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p1201 (.cons p18701 .nil))))) (by decide +kernel)
private theorem row22665 : Covered 22665 22666 :=
  one (certified_pair (j:=22665) (d:=213) p8220323341 p8220323767 (by decide +kernel))
private theorem p369253 : Nat.Prime 369253 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 3), (13, 1), (263, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p263 .nil)))) (by decide +kernel)
private theorem p8221048793 : Nat.Prime 8221048793 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (11, 2), (23, 1), (369253, 1)]) (.cons p2 (.cons p11 (.cons p23 (.cons p369253 .nil)))) (by decide +kernel)
private theorem p5863801 : Nat.Prime 5863801 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 2), (29, 1), (337, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p337 .nil))))) (by decide +kernel)
private theorem p8221049003 : Nat.Prime 8221049003 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (701, 1), (5863801, 1)]) (.cons p2 (.cons p701 (.cons p5863801 .nil))) (by decide +kernel)
private theorem row22666 : Covered 22666 22667 :=
  one (certified_pair (j:=22666) (d:=105) p8221048793 p8221049003 (by decide +kernel))
private theorem p286453 : Nat.Prime 286453 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (73, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p73 (.cons p109 .nil)))) (by decide +kernel)
private theorem p8221774007 : Nat.Prime 8221774007 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (113, 1), (127, 1), (286453, 1)]) (.cons p2 (.cons p113 (.cons p127 (.cons p286453 .nil)))) (by decide +kernel)
private theorem p307471 : Nat.Prime 307471 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (37, 1), (277, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 (.cons p277 .nil))))) (by decide +kernel)
private theorem p8221774541 : Nat.Prime 8221774541 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (191, 1), (307471, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p191 (.cons p307471 .nil))))) (by decide +kernel)
private theorem row22667 : Covered 22667 22668 :=
  one (certified_pair (j:=22667) (d:=267) p8221774007 p8221774541 (by decide +kernel))
private theorem p21491 : Nat.Prime 21491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (307, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p307 .nil)))) (by decide +kernel)
private theorem p8222499583 : Nat.Prime 8222499583 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (11, 2), (17, 1), (31, 1), (21491, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 (.cons p31 (.cons p21491 .nil)))))) (by decide +kernel)
private theorem p12119 : Nat.Prime 12119 :=
  certified_prime (a:=7) (f:=[(2, 1), (73, 1), (83, 1)]) (.cons p2 (.cons p73 (.cons p83 .nil))) (by decide +kernel)
private theorem p12458333 : Nat.Prime 12458333 :=
  certified_prime (a:=2) (f:=[(2, 2), (257, 1), (12119, 1)]) (.cons p2 (.cons p257 (.cons p12119 .nil))) (by decide +kernel)
private theorem p8222499781 : Nat.Prime 8222499781 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (11, 1), (12458333, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p12458333 .nil))))) (by decide +kernel)
private theorem row22668 : Covered 22668 22669 :=
  one (certified_pair (j:=22668) (d:=99) p8222499583 p8222499781 (by decide +kernel))
private theorem p527671 : Nat.Prime 527671 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (11, 1), (13, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p13 (.cons p41 .nil)))))) (by decide +kernel)
private theorem p1027903109 : Nat.Prime 1027903109 :=
  certified_prime (a:=2) (f:=[(2, 2), (487, 1), (527671, 1)]) (.cons p2 (.cons p487 (.cons p527671 .nil))) (by decide +kernel)
private theorem p8223224873 : Nat.Prime 8223224873 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (1027903109, 1)]) (.cons p2 (.cons p1027903109 .nil)) (by decide +kernel)
private theorem p4894777 : Nat.Prime 4894777 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 3), (17, 1), (31, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p31 (.cons p43 .nil))))) (by decide +kernel)
private theorem p822322537 : Nat.Prime 822322537 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (7, 1), (4894777, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p4894777 .nil)))) (by decide +kernel)
private theorem p8223225371 : Nat.Prime 8223225371 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (822322537, 1)]) (.cons p2 (.cons p5 (.cons p822322537 .nil))) (by decide +kernel)
private theorem row22669 : Covered 22669 22670 :=
  one (certified_pair (j:=22669) (d:=249) p8223224873 p8223225371 (by decide +kernel))
private theorem p4831933 : Nat.Prime 4831933 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (23, 1), (41, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 (.cons p41 (.cons p61 .nil)))))) (by decide +kernel)
private theorem p8223949967 : Nat.Prime 8223949967 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (23, 1), (37, 1), (4831933, 1)]) (.cons p2 (.cons p23 (.cons p37 (.cons p4831933 .nil)))) (by decide +kernel)
private theorem p13723 : Nat.Prime 13723 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (2287, 1)]) (.cons p2 (.cons p3 (.cons p2287 .nil))) (by decide +kernel)
private theorem p301907 : Nat.Prime 301907 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (13723, 1)]) (.cons p2 (.cons p11 (.cons p13723 .nil))) (by decide +kernel)
private theorem p1811443 : Nat.Prime 1811443 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (301907, 1)]) (.cons p2 (.cons p3 (.cons p301907 .nil))) (by decide +kernel)
private theorem p8223951221 : Nat.Prime 8223951221 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (5, 1), (227, 1), (1811443, 1)]) (.cons p2 (.cons p5 (.cons p227 (.cons p1811443 .nil)))) (by decide +kernel)
private theorem row22670 : Covered 22670 22671 :=
  one (certified_pair (j:=22670) (d:=627) p8223949967 p8223951221 (by decide +kernel))
private theorem p2753 : Nat.Prime 2753 :=
  certified_prime (a:=3) (f:=[(2, 6), (43, 1)]) (.cons p2 (.cons p43 .nil)) (by decide +kernel)
private theorem p44218687 : Nat.Prime 44218687 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (2677, 1), (2753, 1)]) (.cons p2 (.cons p3 (.cons p2677 (.cons p2753 .nil)))) (by decide +kernel)
private theorem p8224675783 : Nat.Prime 8224675783 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (31, 1), (44218687, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p44218687 .nil)))) (by decide +kernel)
private theorem p5419 : Nat.Prime 5419 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p43 .nil)))) (by decide +kernel)
private theorem p8224676413 : Nat.Prime 8224676413 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 2), (3, 1), (79, 1), (1601, 1), (5419, 1)]) (.cons p2 (.cons p3 (.cons p79 (.cons p1601 (.cons p5419 .nil))))) (by decide +kernel)
private theorem row22671 : Covered 22671 22672 :=
  one (certified_pair (j:=22671) (d:=315) p8224675783 p8224676413 (by decide +kernel))
private theorem p1973 : Nat.Prime 1973 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (29, 1)]) (.cons p2 (.cons p17 (.cons p29 .nil))) (by decide +kernel)
private theorem p71879 : Nat.Prime 71879 :=
  certified_prime (a:=11) (f:=[(2, 1), (83, 1), (433, 1)]) (.cons p2 (.cons p83 (.cons p433 .nil))) (by decide +kernel)
private theorem p8225401487 : Nat.Prime 8225401487 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (29, 1), (1973, 1), (71879, 1)]) (.cons p2 (.cons p29 (.cons p1973 (.cons p71879 .nil)))) (by decide +kernel)
private theorem p7759813 : Nat.Prime 7759813 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (293, 1), (2207, 1)]) (.cons p2 (.cons p3 (.cons p293 (.cons p2207 .nil)))) (by decide +kernel)
private theorem p8225401781 : Nat.Prime 8225401781 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (53, 1), (7759813, 1)]) (.cons p2 (.cons p5 (.cons p53 (.cons p7759813 .nil)))) (by decide +kernel)
private theorem row22672 : Covered 22672 22673 :=
  one (certified_pair (j:=22672) (d:=147) p8225401487 p8225401781 (by decide +kernel))
private theorem p5581 : Nat.Prime 5581 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (5, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 .nil)))) (by decide +kernel)
private theorem p46061 : Nat.Prime 46061 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 2), (47, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p47 .nil)))) (by decide +kernel)
private theorem p8226126113 : Nat.Prime 8226126113 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (5581, 1), (46061, 1)]) (.cons p2 (.cons p5581 (.cons p46061 .nil))) (by decide +kernel)
private theorem p3898639 : Nat.Prime 3898639 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (23, 1), (43, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p43 (.cons p73 .nil))))) (by decide +kernel)
private theorem p8226128291 : Nat.Prime 8226128291 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (211, 1), (3898639, 1)]) (.cons p2 (.cons p5 (.cons p211 (.cons p3898639 .nil)))) (by decide +kernel)
private theorem row22673 : Covered 22673 22674 :=
  one (certified_pair (j:=22673) (d:=1089) p8226126113 p8226128291 (by decide +kernel))
private theorem p271 : Nat.Prime 271 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p3907 : Nat.Prime 3907 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 .nil)))) (by decide +kernel)
private theorem p8226852691 : Nat.Prime 8226852691 :=
  certified_prime_with_fuel (fuel:=33) (a:=12) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (37, 1), (271, 1), (3907, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p37 (.cons p271 (.cons p3907 .nil))))))) (by decide +kernel)
private theorem p2767 : Nat.Prime 2767 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (461, 1)]) (.cons p2 (.cons p3 (.cons p461 .nil))) (by decide +kernel)
private theorem p16603 : Nat.Prime 16603 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (2767, 1)]) (.cons p2 (.cons p3 (.cons p2767 .nil))) (by decide +kernel)
private theorem p8226852913 : Nat.Prime 8226852913 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 4), (3, 3), (31, 1), (37, 1), (16603, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p37 (.cons p16603 .nil))))) (by decide +kernel)
private theorem row22674 : Covered 22674 22675 :=
  one (certified_pair (j:=22674) (d:=111) p8226852691 p8226852913 (by decide +kernel))
private theorem p220673 : Nat.Prime 220673 :=
  certified_prime (a:=3) (f:=[(2, 9), (431, 1)]) (.cons p2 (.cons p431 .nil)) (by decide +kernel)
private theorem p1324039 : Nat.Prime 1324039 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (220673, 1)]) (.cons p2 (.cons p3 (.cons p220673 .nil))) (by decide +kernel)
private theorem p8227578347 : Nat.Prime 8227578347 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (13, 1), (239, 1), (1324039, 1)]) (.cons p2 (.cons p13 (.cons p239 (.cons p1324039 .nil)))) (by decide +kernel)
private theorem p1667 : Nat.Prime 1667 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (17, 1)]) (.cons p2 (.cons p7 (.cons p17 .nil))) (by decide +kernel)
private theorem p1259 : Nat.Prime 1259 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (37, 1)]) (.cons p2 (.cons p17 (.cons p37 .nil))) (by decide +kernel)
private theorem p17627 : Nat.Prime 17627 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (1259, 1)]) (.cons p2 (.cons p7 (.cons p1259 .nil))) (by decide +kernel)
private theorem p8227578521 : Nat.Prime 8227578521 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 3), (5, 1), (7, 1), (1667, 1), (17627, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p1667 (.cons p17627 .nil))))) (by decide +kernel)
private theorem row22675 : Covered 22675 22676 :=
  one (certified_pair (j:=22675) (d:=87) p8227578347 p8227578521 (by decide +kernel))
private theorem p186871 : Nat.Prime 186871 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (6229, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p6229 .nil)))) (by decide +kernel)
private theorem p8228303873 : Nat.Prime 8228303873 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 10), (43, 1), (186871, 1)]) (.cons p2 (.cons p43 (.cons p186871 .nil))) (by decide +kernel)
private theorem p4993 : Nat.Prime 4993 :=
  certified_prime (a:=5) (f:=[(2, 7), (3, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p83962289 : Nat.Prime 83962289 :=
  certified_prime (a:=3) (f:=[(2, 4), (1051, 1), (4993, 1)]) (.cons p2 (.cons p1051 (.cons p4993 .nil))) (by decide +kernel)
private theorem p8228304323 : Nat.Prime 8228304323 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 2), (83962289, 1)]) (.cons p2 (.cons p7 (.cons p83962289 .nil))) (by decide +kernel)
private theorem row22676 : Covered 22676 22677 :=
  one (certified_pair (j:=22676) (d:=225) p8228303873 p8228304323 (by decide +kernel))
private theorem p10781 : Nat.Prime 10781 :=
  certified_prime (a:=10) (f:=[(2, 2), (5, 1), (7, 2), (11, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p8229029491 : Nat.Prime 8229029491 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 1), (3, 3), (5, 1), (11, 1), (257, 1), (10781, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p257 (.cons p10781 .nil)))))) (by decide +kernel)
private theorem p3001 : Nat.Prime 3001 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 1), (5, 3)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p8161 : Nat.Prime 8161 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (5, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p8229030097 : Nat.Prime 8229030097 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 4), (3, 1), (7, 1), (3001, 1), (8161, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p3001 (.cons p8161 .nil))))) (by decide +kernel)
private theorem row22677 : Covered 22677 22678 :=
  one (certified_pair (j:=22677) (d:=303) p8229029491 p8229030097 (by decide +kernel))
private theorem p691 : Nat.Prime 691 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 .nil)))) (by decide +kernel)
private theorem p2057438681 : Nat.Prime 2057438681 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (11, 1), (67, 1), (101, 1), (691, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p67 (.cons p101 (.cons p691 .nil)))))) (by decide +kernel)
private theorem p4114877363 : Nat.Prime 4114877363 :=
  certified_prime (a:=2) (f:=[(2, 1), (2057438681, 1)]) (.cons p2 (.cons p2057438681 .nil)) (by decide +kernel)
private theorem p8229754727 : Nat.Prime 8229754727 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (4114877363, 1)]) (.cons p2 (.cons p4114877363 .nil)) (by decide +kernel)
private theorem p26497 : Nat.Prime 26497 :=
  certified_prime (a:=5) (f:=[(2, 7), (3, 2), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p89453873 : Nat.Prime 89453873 :=
  certified_prime (a:=3) (f:=[(2, 4), (211, 1), (26497, 1)]) (.cons p2 (.cons p211 (.cons p26497 .nil))) (by decide +kernel)
private theorem p8229756317 : Nat.Prime 8229756317 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (23, 1), (89453873, 1)]) (.cons p2 (.cons p23 (.cons p89453873 .nil))) (by decide +kernel)
private theorem row22678 : Covered 22678 22679 :=
  one (certified_pair (j:=22678) (d:=795) p8229754727 p8229756317 (by decide +kernel))
private theorem p4337 : Nat.Prime 4337 :=
  certified_prime (a:=3) (f:=[(2, 4), (271, 1)]) (.cons p2 (.cons p271 .nil)) (by decide +kernel)
private theorem p237217 : Nat.Prime 237217 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (7, 1), (353, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p353 .nil)))) (by decide +kernel)
private theorem p8230481033 : Nat.Prime 8230481033 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (4337, 1), (237217, 1)]) (.cons p2 (.cons p4337 (.cons p237217 .nil))) (by decide +kernel)
private theorem p34293673 : Nat.Prime 34293673 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (7, 1), (37, 1), (613, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p37 (.cons p613 .nil))))) (by decide +kernel)
private theorem p823048153 : Nat.Prime 823048153 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (34293673, 1)]) (.cons p2 (.cons p3 (.cons p34293673 .nil))) (by decide +kernel)
private theorem p8230481531 : Nat.Prime 8230481531 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (823048153, 1)]) (.cons p2 (.cons p5 (.cons p823048153 .nil))) (by decide +kernel)
private theorem row22679 : Covered 22679 22680 :=
  one (certified_pair (j:=22679) (d:=249) p8230481033 p8230481531 (by decide +kernel))
private theorem p8011 : Nat.Prime 8011 :=
  certified_prime (a:=14) (f:=[(2, 1), (3, 2), (5, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p89 .nil)))) (by decide +kernel)
private theorem p24497639 : Nat.Prime 24497639 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 1), (139, 1), (8011, 1)]) (.cons p2 (.cons p11 (.cons p139 (.cons p8011 .nil)))) (by decide +kernel)
private theorem p342966947 : Nat.Prime 342966947 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (24497639, 1)]) (.cons p2 (.cons p7 (.cons p24497639 .nil))) (by decide +kernel)
private theorem p8231206729 : Nat.Prime 8231206729 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 3), (3, 1), (342966947, 1)]) (.cons p2 (.cons p3 (.cons p342966947 .nil))) (by decide +kernel)
private theorem p8231207419 : Nat.Prime 8231207419 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 3), (7, 1), (73, 1), (317, 1), (941, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p73 (.cons p317 (.cons p941 .nil)))))) (by decide +kernel)
private theorem row22680 : Covered 22680 22681 :=
  one (certified_pair (j:=22680) (d:=345) p8231206729 p8231207419 (by decide +kernel))
private theorem p2339 : Nat.Prime 2339 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (167, 1)]) (.cons p2 (.cons p7 (.cons p167 .nil))) (by decide +kernel)
private theorem p4115966369 : Nat.Prime 4115966369 :=
  certified_prime (a:=3) (f:=[(2, 5), (127, 1), (433, 1), (2339, 1)]) (.cons p2 (.cons p127 (.cons p433 (.cons p2339 .nil)))) (by decide +kernel)
private theorem p8231932739 : Nat.Prime 8231932739 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (4115966369, 1)]) (.cons p2 (.cons p4115966369 .nil)) (by decide +kernel)
private theorem p134263 : Nat.Prime 134263 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7459, 1)]) (.cons p2 (.cons p3 (.cons p7459 .nil))) (by decide +kernel)
private theorem p8231933057 : Nat.Prime 8231933057 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 7), (479, 1), (134263, 1)]) (.cons p2 (.cons p479 (.cons p134263 .nil))) (by decide +kernel)
private theorem row22681 : Covered 22681 22682 :=
  one (certified_pair (j:=22681) (d:=159) p8231932739 p8231933057 (by decide +kernel))
private theorem p1889 : Nat.Prime 1889 :=
  certified_prime (a:=3) (f:=[(2, 5), (59, 1)]) (.cons p2 (.cons p59 .nil)) (by decide +kernel)
private theorem p4493 : Nat.Prime 4493 :=
  certified_prime (a:=2) (f:=[(2, 2), (1123, 1)]) (.cons p2 (.cons p1123 .nil)) (by decide +kernel)
private theorem p8232658691 : Nat.Prime 8232658691 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (97, 1), (1889, 1), (4493, 1)]) (.cons p2 (.cons p5 (.cons p97 (.cons p1889 (.cons p4493 .nil))))) (by decide +kernel)
private theorem p3783391 : Nat.Prime 3783391 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (89, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p89 (.cons p109 .nil)))))) (by decide +kernel)
private theorem p8232658817 : Nat.Prime 8232658817 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 7), (17, 1), (3783391, 1)]) (.cons p2 (.cons p17 (.cons p3783391 .nil))) (by decide +kernel)
private theorem row22682 : Covered 22682 22683 :=
  one (certified_pair (j:=22682) (d:=63) p8232658691 p8232658817 (by decide +kernel))
private theorem p1555817 : Nat.Prime 1555817 :=
  certified_prime (a:=3) (f:=[(2, 3), (439, 1), (443, 1)]) (.cons p2 (.cons p439 (.cons p443 .nil))) (by decide +kernel)
private theorem p9334903 : Nat.Prime 9334903 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1555817, 1)]) (.cons p2 (.cons p3 (.cons p1555817 .nil))) (by decide +kernel)
private theorem p8233384447 : Nat.Prime 8233384447 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (7, 2), (9334903, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p9334903 .nil)))) (by decide +kernel)
private theorem p7561 : Nat.Prime 7561 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 3), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p36111337 : Nat.Prime 36111337 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (199, 1), (7561, 1)]) (.cons p2 (.cons p3 (.cons p199 (.cons p7561 .nil)))) (by decide +kernel)
private theorem p8233384837 : Nat.Prime 8233384837 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (19, 1), (36111337, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p36111337 .nil)))) (by decide +kernel)
private theorem row22683 : Covered 22683 22684 :=
  one (certified_pair (j:=22683) (d:=195) p8233384447 p8233384837 (by decide +kernel))
private theorem p23459 : Nat.Prime 23459 :=
  certified_prime (a:=2) (f:=[(2, 1), (37, 1), (317, 1)]) (.cons p2 (.cons p37 (.cons p317 .nil))) (by decide +kernel)
private theorem p6333931 : Nat.Prime 6333931 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (5, 1), (23459, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23459 .nil)))) (by decide +kernel)
private theorem p8234110301 : Nat.Prime 8234110301 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 2), (5, 2), (13, 1), (6333931, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p6333931 .nil)))) (by decide +kernel)
private theorem p34591 : Nat.Prime 34591 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (1153, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1153 .nil)))) (by decide +kernel)
private theorem p8234110823 : Nat.Prime 8234110823 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 3), (347, 1), (34591, 1)]) (.cons p2 (.cons p7 (.cons p347 (.cons p34591 .nil)))) (by decide +kernel)
private theorem row22684 : Covered 22684 22685 :=
  one (certified_pair (j:=22684) (d:=261) p8234110301 p8234110823 (by decide +kernel))
private theorem p2819 : Nat.Prime 2819 :=
  certified_prime (a:=2) (f:=[(2, 1), (1409, 1)]) (.cons p2 (.cons p1409 .nil)) (by decide +kernel)
private theorem p456679 : Nat.Prime 456679 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (2819, 1)]) (.cons p2 (.cons p3 (.cons p2819 .nil))) (by decide +kernel)
private theorem p84028937 : Nat.Prime 84028937 :=
  certified_prime (a:=3) (f:=[(2, 3), (23, 1), (456679, 1)]) (.cons p2 (.cons p23 (.cons p456679 .nil))) (by decide +kernel)
private theorem p8234835827 : Nat.Prime 8234835827 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 2), (84028937, 1)]) (.cons p2 (.cons p7 (.cons p84028937 .nil))) (by decide +kernel)
private theorem p38917 : Nat.Prime 38917 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (23, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p47 .nil)))) (by decide +kernel)
private theorem p8234837201 : Nat.Prime 8234837201 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (5, 2), (23, 2), (38917, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p38917 .nil)))) (by decide +kernel)
private theorem row22685 : Covered 22685 22686 :=
  one (certified_pair (j:=22685) (d:=687) p8234835827 p8234837201 (by decide +kernel))
private theorem p7687 : Nat.Prime 7687 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (7, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p61 .nil)))) (by decide +kernel)
private theorem p491969 : Nat.Prime 491969 :=
  certified_prime (a:=3) (f:=[(2, 6), (7687, 1)]) (.cons p2 (.cons p7687 .nil)) (by decide +kernel)
private theorem p14759071 : Nat.Prime 14759071 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (491969, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p491969 .nil)))) (by decide +kernel)
private theorem p8235561619 : Nat.Prime 8235561619 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 1), (3, 2), (31, 1), (14759071, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p14759071 .nil)))) (by decide +kernel)
private theorem p2377 : Nat.Prime 2377 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p8235563377 : Nat.Prime 8235563377 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 4), (3, 1), (19, 1), (29, 1), (131, 1), (2377, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p29 (.cons p131 (.cons p2377 .nil)))))) (by decide +kernel)
private theorem row22686 : Covered 22686 22687 :=
  one (certified_pair (j:=22686) (d:=879) p8235561619 p8235563377 (by decide +kernel))
private theorem p599 : Nat.Prime 599 :=
  certified_prime (a:=7) (f:=[(2, 1), (13, 1), (23, 1)]) (.cons p2 (.cons p13 (.cons p23 .nil))) (by decide +kernel)
private theorem p4801 : Nat.Prime 4801 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 1), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p8236288337 : Nat.Prime 8236288337 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (179, 1), (599, 1), (4801, 1)]) (.cons p2 (.cons p179 (.cons p599 (.cons p4801 .nil)))) (by decide +kernel)
private theorem p8236288691 : Nat.Prime 8236288691 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (17, 1), (41, 1), (223, 1), (757, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 (.cons p41 (.cons p223 (.cons p757 .nil))))))) (by decide +kernel)
private theorem row22687 : Covered 22687 22688 :=
  one (certified_pair (j:=22687) (d:=177) p8236288337 p8236288691 (by decide +kernel))
private theorem p2917 : Nat.Prime 2917 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 6)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p705949 : Nat.Prime 705949 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (89, 1), (661, 1)]) (.cons p2 (.cons p3 (.cons p89 (.cons p661 .nil)))) (by decide +kernel)
private theorem p8237012933 : Nat.Prime 8237012933 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (2917, 1), (705949, 1)]) (.cons p2 (.cons p2917 (.cons p705949 .nil))) (by decide +kernel)
private theorem p116047 : Nat.Prime 116047 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 3), (7, 1), (307, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p307 .nil)))) (by decide +kernel)
private theorem p63361663 : Nat.Prime 63361663 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (13, 1), (116047, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p116047 .nil))))) (by decide +kernel)
private theorem p8237016191 : Nat.Prime 8237016191 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 1), (5, 1), (13, 1), (63361663, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p63361663 .nil)))) (by decide +kernel)
private theorem row22688 : Covered 22688 22689 :=
  one (certified_pair (j:=22688) (d:=1629) p8237012933 p8237016191 (by decide +kernel))
private theorem p9283 : Nat.Prime 9283 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (13, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p17 .nil))))) (by decide +kernel)
private theorem p1392451 : Nat.Prime 1392451 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 2), (9283, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p9283 .nil)))) (by decide +kernel)
private theorem p8237740117 : Nat.Prime 8237740117 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (17, 1), (29, 1), (1392451, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p29 (.cons p1392451 .nil))))) (by decide +kernel)
private theorem p2521 : Nat.Prime 2521 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 2), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p14762977 : Nat.Prime 14762977 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (61, 1), (2521, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p2521 .nil)))) (by decide +kernel)
private theorem p8237741167 : Nat.Prime 8237741167 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (31, 1), (14762977, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p14762977 .nil)))) (by decide +kernel)
private theorem row22689 : Covered 22689 22690 :=
  one (certified_pair (j:=22689) (d:=525) p8237740117 p8237741167 (by decide +kernel))
private theorem p269 : Nat.Prime 269 :=
  certified_prime (a:=2) (f:=[(2, 2), (67, 1)]) (.cons p2 (.cons p67 .nil)) (by decide +kernel)
private theorem p1931 : Nat.Prime 1931 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (193, 1)]) (.cons p2 (.cons p5 (.cons p193 .nil))) (by decide +kernel)
private theorem p50207 : Nat.Prime 50207 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (1931, 1)]) (.cons p2 (.cons p13 (.cons p1931 .nil))) (by decide +kernel)
private theorem p8238466631 : Nat.Prime 8238466631 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 1), (5, 1), (61, 1), (269, 1), (50207, 1)]) (.cons p2 (.cons p5 (.cons p61 (.cons p269 (.cons p50207 .nil))))) (by decide +kernel)
private theorem p19387 : Nat.Prime 19387 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (359, 1)]) (.cons p2 (.cons p3 (.cons p359 .nil))) (by decide +kernel)
private theorem p8238466877 : Nat.Prime 8238466877 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (23, 1), (31, 1), (149, 1), (19387, 1)]) (.cons p2 (.cons p23 (.cons p31 (.cons p149 (.cons p19387 .nil))))) (by decide +kernel)
private theorem row22690 : Covered 22690 22691 :=
  one (certified_pair (j:=22690) (d:=123) p8238466631 p8238466877 (by decide +kernel))
private theorem p71027521 : Nat.Prime 71027521 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 1), (5, 1), (241, 1), (307, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p241 (.cons p307 .nil))))) (by decide +kernel)
private theorem p4119596219 : Nat.Prime 4119596219 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (71027521, 1)]) (.cons p2 (.cons p29 (.cons p71027521 .nil))) (by decide +kernel)
private theorem p8239192439 : Nat.Prime 8239192439 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (4119596219, 1)]) (.cons p2 (.cons p4119596219 .nil)) (by decide +kernel)
private theorem p2059798339 : Nat.Prime 2059798339 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (13, 1), (2381, 1), (3697, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p2381 (.cons p3697 .nil))))) (by decide +kernel)
private theorem p8239193357 : Nat.Prime 8239193357 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (2059798339, 1)]) (.cons p2 (.cons p2059798339 .nil)) (by decide +kernel)
private theorem row22691 : Covered 22691 22692 :=
  one (certified_pair (j:=22691) (d:=459) p8239192439 p8239193357 (by decide +kernel))
private theorem p37171 : Nat.Prime 37171 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (7, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p59 .nil))))) (by decide +kernel)
private theorem p8239918597 : Nat.Prime 8239918597 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (7, 2), (13, 1), (29, 1), (37171, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p29 (.cons p37171 .nil)))))) (by decide +kernel)
private theorem p3643 : Nat.Prime 3643 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (607, 1)]) (.cons p2 (.cons p3 (.cons p607 .nil))) (by decide +kernel)
private theorem p8239919551 : Nat.Prime 8239919551 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 1), (5, 2), (17, 1), (887, 1), (3643, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p887 (.cons p3643 .nil)))))) (by decide +kernel)
private theorem row22692 : Covered 22692 22693 :=
  one (certified_pair (j:=22692) (d:=477) p8239918597 p8239919551 (by decide +kernel))
private theorem p15847393 : Nat.Prime 15847393 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (11, 1), (43, 1), (349, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p43 (.cons p349 .nil))))) (by decide +kernel)
private theorem p8240644361 : Nat.Prime 8240644361 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (13, 1), (15847393, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p15847393 .nil)))) (by decide +kernel)
private theorem p2999 : Nat.Prime 2999 :=
  certified_prime (a:=17) (f:=[(2, 1), (1499, 1)]) (.cons p2 (.cons p1499 .nil)) (by decide +kernel)
private theorem p8240646203 : Nat.Prime 8240646203 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (83, 1), (2999, 1), (16553, 1)]) (.cons p2 (.cons p83 (.cons p2999 (.cons p16553 .nil)))) (by decide +kernel)
private theorem row22693 : Covered 22693 22694 :=
  one (certified_pair (j:=22693) (d:=921) p8240644361 p8240646203 (by decide +kernel))
private theorem p142871 : Nat.Prime 142871 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (7, 1), (13, 1), (157, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p157 .nil))))) (by decide +kernel)
private theorem p19716199 : Nat.Prime 19716199 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (23, 1), (142871, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p142871 .nil)))) (by decide +kernel)
private theorem p8241371183 : Nat.Prime 8241371183 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (11, 1), (19, 1), (19716199, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p19716199 .nil)))) (by decide +kernel)
private theorem p9227 : Nat.Prime 9227 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (659, 1)]) (.cons p2 (.cons p7 (.cons p659 .nil))) (by decide +kernel)
private theorem p8241371861 : Nat.Prime 8241371861 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (17, 1), (37, 1), (71, 1), (9227, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p37 (.cons p71 (.cons p9227 .nil)))))) (by decide +kernel)
private theorem row22694 : Covered 22694 22695 :=
  one (certified_pair (j:=22694) (d:=339) p8241371183 p8241371861 (by decide +kernel))
private theorem p2137 : Nat.Prime 2137 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p89 .nil))) (by decide +kernel)
private theorem p4229 : Nat.Prime 4229 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (151, 1)]) (.cons p2 (.cons p7 (.cons p151 .nil))) (by decide +kernel)
private theorem p642809 : Nat.Prime 642809 :=
  certified_prime (a:=3) (f:=[(2, 3), (19, 1), (4229, 1)]) (.cons p2 (.cons p19 (.cons p4229 .nil))) (by decide +kernel)
private theorem p8242096999 : Nat.Prime 8242096999 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 1), (2137, 1), (642809, 1)]) (.cons p2 (.cons p3 (.cons p2137 (.cons p642809 .nil)))) (by decide +kernel)
private theorem p10909 : Nat.Prime 10909 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (101, 1)]) (.cons p2 (.cons p3 (.cons p101 .nil))) (by decide +kernel)
private theorem p8242098589 : Nat.Prime 8242098589 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 2), (31, 1), (677, 1), (10909, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p677 (.cons p10909 .nil))))) (by decide +kernel)
private theorem row22695 : Covered 22695 22696 :=
  one (certified_pair (j:=22695) (d:=795) p8242096999 p8242098589 (by decide +kernel))
private theorem p1949 : Nat.Prime 1949 :=
  certified_prime (a:=2) (f:=[(2, 2), (487, 1)]) (.cons p2 (.cons p487 .nil)) (by decide +kernel)
private theorem p192239 : Nat.Prime 192239 :=
  certified_prime (a:=11) (f:=[(2, 1), (277, 1), (347, 1)]) (.cons p2 (.cons p277 (.cons p347 .nil))) (by decide +kernel)
private theorem p8242823843 : Nat.Prime 8242823843 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (11, 1), (1949, 1), (192239, 1)]) (.cons p2 (.cons p11 (.cons p1949 (.cons p192239 .nil)))) (by decide +kernel)
private theorem p421 : Nat.Prime 421 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p17683 : Nat.Prime 17683 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (421, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p421 .nil)))) (by decide +kernel)
private theorem p8242824353 : Nat.Prime 8242824353 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (7, 1), (2081, 1), (17683, 1)]) (.cons p2 (.cons p7 (.cons p2081 (.cons p17683 .nil)))) (by decide +kernel)
private theorem row22696 : Covered 22696 22697 :=
  one (certified_pair (j:=22696) (d:=255) p8242823843 p8242824353 (by decide +kernel))
private theorem p499 : Nat.Prime 499 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p83 .nil))) (by decide +kernel)
private theorem p8243549861 : Nat.Prime 8243549861 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (5, 1), (7, 1), (13, 1), (29, 1), (313, 1), (499, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p29 (.cons p313 (.cons p499 .nil))))))) (by decide +kernel)
private theorem p9787 : Nat.Prime 9787 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (233, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p233 .nil)))) (by decide +kernel)
private theorem p158529827 : Nat.Prime 158529827 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (13, 1), (89, 1), (9787, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p89 (.cons p9787 .nil))))) (by decide +kernel)
private theorem p4121775503 : Nat.Prime 4121775503 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (158529827, 1)]) (.cons p2 (.cons p13 (.cons p158529827 .nil))) (by decide +kernel)
private theorem p8243551007 : Nat.Prime 8243551007 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (4121775503, 1)]) (.cons p2 (.cons p4121775503 .nil)) (by decide +kernel)
private theorem row22697 : Covered 22697 22698 :=
  one (certified_pair (j:=22697) (d:=573) p8243549861 p8243551007 (by decide +kernel))
private theorem p8244276613 : Nat.Prime 8244276613 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (13, 1), (71, 1), (157, 1), (431, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p71 (.cons p157 (.cons p431 .nil))))))) (by decide +kernel)
private theorem p2591 : Nat.Prime 2591 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (37, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p37 .nil)))) (by decide +kernel)
private theorem p8244276991 : Nat.Prime 8244276991 :=
  certified_prime_with_fuel (fuel:=33) (a:=12) (f:=[(2, 1), (3, 1), (5, 1), (17, 2), (367, 1), (2591, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p367 (.cons p2591 .nil)))))) (by decide +kernel)
private theorem row22698 : Covered 22698 22699 :=
  one (certified_pair (j:=22698) (d:=189) p8244276613 p8244276991 (by decide +kernel))
private theorem p1279 : Nat.Prime 1279 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (71, 1)]) (.cons p2 (.cons p3 (.cons p71 .nil))) (by decide +kernel)
private theorem p1378763 : Nat.Prime 1378763 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (11, 1), (1279, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p1279 .nil)))) (by decide +kernel)
private theorem p35847839 : Nat.Prime 35847839 :=
  certified_prime (a:=11) (f:=[(2, 1), (13, 1), (1378763, 1)]) (.cons p2 (.cons p13 (.cons p1378763 .nil))) (by decide +kernel)
private theorem p8245002971 : Nat.Prime 8245002971 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (23, 1), (35847839, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p35847839 .nil)))) (by decide +kernel)
private theorem p3083 : Nat.Prime 3083 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (67, 1)]) (.cons p2 (.cons p23 (.cons p67 .nil))) (by decide +kernel)
private theorem p36997 : Nat.Prime 36997 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (3083, 1)]) (.cons p2 (.cons p3 (.cons p3083 .nil))) (by decide +kernel)
private theorem p8245003433 : Nat.Prime 8245003433 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (89, 1), (313, 1), (36997, 1)]) (.cons p2 (.cons p89 (.cons p313 (.cons p36997 .nil)))) (by decide +kernel)
private theorem row22699 : Covered 22699 22700 :=
  one (certified_pair (j:=22699) (d:=231) p8245002971 p8245003433 (by decide +kernel))
private theorem p733 : Nat.Prime 733 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p61 .nil))) (by decide +kernel)
private theorem p86533 : Nat.Prime 86533 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7211, 1)]) (.cons p2 (.cons p3 (.cons p7211 .nil))) (by decide +kernel)
private theorem p8245729571 : Nat.Prime 8245729571 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (13, 1), (733, 1), (86533, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p733 (.cons p86533 .nil))))) (by decide +kernel)
private theorem p14249 : Nat.Prime 14249 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (137, 1)]) (.cons p2 (.cons p13 (.cons p137 .nil))) (by decide +kernel)
private theorem p1880869 : Nat.Prime 1880869 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (14249, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p14249 .nil)))) (by decide +kernel)
private theorem p8245729697 : Nat.Prime 8245729697 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (137, 1), (1880869, 1)]) (.cons p2 (.cons p137 (.cons p1880869 .nil))) (by decide +kernel)
private theorem row22700 : Covered 22700 22701 :=
  one (certified_pair (j:=22700) (d:=63) p8245729571 p8245729697 (by decide +kernel))
private theorem p317269 : Nat.Prime 317269 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (7, 1), (1259, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1259 .nil)))) (by decide +kernel)
private theorem p72337333 : Nat.Prime 72337333 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (19, 1), (317269, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p317269 .nil)))) (by decide +kernel)
private theorem p8246455963 : Nat.Prime 8246455963 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (19, 1), (72337333, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p72337333 .nil)))) (by decide +kernel)
private theorem p49086049 : Nat.Prime 49086049 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (11, 1), (23, 1), (43, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p23 (.cons p43 (.cons p47 .nil)))))) (by decide +kernel)
private theorem p8246456233 : Nat.Prime 8246456233 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 1), (7, 1), (49086049, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p49086049 .nil)))) (by decide +kernel)
private theorem row22701 : Covered 22701 22702 :=
  one (certified_pair (j:=22701) (d:=135) p8246455963 p8246456233 (by decide +kernel))
private theorem p5147 : Nat.Prime 5147 :=
  certified_prime (a:=2) (f:=[(2, 1), (31, 1), (83, 1)]) (.cons p2 (.cons p31 (.cons p83 .nil))) (by decide +kernel)
private theorem p45314189 : Nat.Prime 45314189 :=
  certified_prime (a:=2) (f:=[(2, 2), (31, 1), (71, 1), (5147, 1)]) (.cons p2 (.cons p31 (.cons p71 (.cons p5147 .nil)))) (by decide +kernel)
private theorem p8247182399 : Nat.Prime 8247182399 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (7, 1), (13, 1), (45314189, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p45314189 .nil)))) (by decide +kernel)
private theorem p5059 : Nat.Prime 5059 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (281, 1)]) (.cons p2 (.cons p3 (.cons p281 .nil))) (by decide +kernel)
private theorem p8347351 : Nat.Prime 8347351 :=
  certified_prime (a:=15) (f:=[(2, 1), (3, 1), (5, 2), (11, 1), (5059, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p5059 .nil))))) (by decide +kernel)
private theorem p8247182789 : Nat.Prime 8247182789 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (13, 1), (19, 1), (8347351, 1)]) (.cons p2 (.cons p13 (.cons p19 (.cons p8347351 .nil)))) (by decide +kernel)
private theorem row22702 : Covered 22702 22703 :=
  one (certified_pair (j:=22702) (d:=195) p8247182399 p8247182789 (by decide +kernel))
private theorem p82651 : Nat.Prime 82651 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 2), (19, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p29 .nil))))) (by decide +kernel)
private theorem p2061977149 : Nat.Prime 2061977149 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 4), (7, 1), (11, 1), (82651, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p82651 .nil))))) (by decide +kernel)
private theorem p8247908597 : Nat.Prime 8247908597 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (2061977149, 1)]) (.cons p2 (.cons p2061977149 .nil)) (by decide +kernel)
private theorem p2477 : Nat.Prime 2477 :=
  certified_prime (a:=2) (f:=[(2, 2), (619, 1)]) (.cons p2 (.cons p619 .nil)) (by decide +kernel)
private theorem p8247909647 : Nat.Prime 8247909647 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (887, 1), (1877, 1), (2477, 1)]) (.cons p2 (.cons p887 (.cons p1877 (.cons p2477 .nil)))) (by decide +kernel)
private theorem row22703 : Covered 22703 22704 :=
  one (certified_pair (j:=22703) (d:=525) p8247908597 p8247909647 (by decide +kernel))
private theorem p2969 : Nat.Prime 2969 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (53, 1)]) (.cons p2 (.cons p7 (.cons p53 .nil))) (by decide +kernel)
private theorem p5939 : Nat.Prime 5939 :=
  certified_prime (a:=2) (f:=[(2, 1), (2969, 1)]) (.cons p2 (.cons p2969 .nil)) (by decide +kernel)
private theorem p106903 : Nat.Prime 106903 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (5939, 1)]) (.cons p2 (.cons p3 (.cons p5939 .nil))) (by decide +kernel)
private theorem p8248635481 : Nat.Prime 8248635481 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 3), (3, 1), (5, 1), (643, 1), (106903, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p643 (.cons p106903 .nil))))) (by decide +kernel)
private theorem p33469 : Nat.Prime 33469 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (2789, 1)]) (.cons p2 (.cons p3 (.cons p2789 .nil))) (by decide +kernel)
private theorem p458257549 : Nat.Prime 458257549 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (163, 1), (33469, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p163 (.cons p33469 .nil))))) (by decide +kernel)
private theorem p8248635883 : Nat.Prime 8248635883 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 2), (458257549, 1)]) (.cons p2 (.cons p3 (.cons p458257549 .nil))) (by decide +kernel)
private theorem row22704 : Covered 22704 22705 :=
  one (certified_pair (j:=22704) (d:=201) p8248635481 p8248635883 (by decide +kernel))
private theorem p3529 : Nat.Prime 3529 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 2), (7, 2)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p6217 : Nat.Prime 6217 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (7, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p37 .nil)))) (by decide +kernel)
private theorem p8249362169 : Nat.Prime 8249362169 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (47, 1), (3529, 1), (6217, 1)]) (.cons p2 (.cons p47 (.cons p3529 (.cons p6217 .nil)))) (by decide +kernel)
private theorem p2731 : Nat.Prime 2731 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 .nil))))) (by decide +kernel)
private theorem p32833 : Nat.Prime 32833 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 3), (19, 1)]) (.cons p2 (.cons p3 (.cons p19 .nil))) (by decide +kernel)
private theorem p1510319 : Nat.Prime 1510319 :=
  certified_prime (a:=13) (f:=[(2, 1), (23, 1), (32833, 1)]) (.cons p2 (.cons p23 (.cons p32833 .nil))) (by decide +kernel)
private theorem p8249362379 : Nat.Prime 8249362379 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (2731, 1), (1510319, 1)]) (.cons p2 (.cons p2731 (.cons p1510319 .nil))) (by decide +kernel)
private theorem row22705 : Covered 22705 22706 :=
  one (certified_pair (j:=22705) (d:=105) p8249362169 p8249362379 (by decide +kernel))
private theorem p647 : Nat.Prime 647 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (19, 1)]) (.cons p2 (.cons p17 (.cons p19 .nil))) (by decide +kernel)
private theorem p9059 : Nat.Prime 9059 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (647, 1)]) (.cons p2 (.cons p7 (.cons p647 .nil))) (by decide +kernel)
private theorem p18119 : Nat.Prime 18119 :=
  certified_prime (a:=17) (f:=[(2, 1), (9059, 1)]) (.cons p2 (.cons p9059 .nil)) (by decide +kernel)
private theorem p30331207 : Nat.Prime 30331207 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (31, 1), (18119, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p18119 .nil)))) (by decide +kernel)
private theorem p1031261039 : Nat.Prime 1031261039 :=
  certified_prime (a:=7) (f:=[(2, 1), (17, 1), (30331207, 1)]) (.cons p2 (.cons p17 (.cons p30331207 .nil))) (by decide +kernel)
private theorem p8250088313 : Nat.Prime 8250088313 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (1031261039, 1)]) (.cons p2 (.cons p1031261039 .nil)) (by decide +kernel)
private theorem p1927591 : Nat.Prime 1927591 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (67, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p67 (.cons p137 .nil)))))) (by decide +kernel)
private theorem p4125044741 : Nat.Prime 4125044741 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (107, 1), (1927591, 1)]) (.cons p2 (.cons p5 (.cons p107 (.cons p1927591 .nil)))) (by decide +kernel)
private theorem p8250089483 : Nat.Prime 8250089483 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (4125044741, 1)]) (.cons p2 (.cons p4125044741 .nil)) (by decide +kernel)
private theorem row22706 : Covered 22706 22707 :=
  one (certified_pair (j:=22706) (d:=585) p8250088313 p8250089483 (by decide +kernel))
private theorem p41221 : Nat.Prime 41221 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (229, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p229 .nil)))) (by decide +kernel)
private theorem p412211 : Nat.Prime 412211 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (41221, 1)]) (.cons p2 (.cons p5 (.cons p41221 .nil))) (by decide +kernel)
private theorem p687567949 : Nat.Prime 687567949 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (139, 1), (412211, 1)]) (.cons p2 (.cons p3 (.cons p139 (.cons p412211 .nil)))) (by decide +kernel)
private theorem p8250815389 : Nat.Prime 8250815389 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (687567949, 1)]) (.cons p2 (.cons p3 (.cons p687567949 .nil))) (by decide +kernel)
private theorem p22469 : Nat.Prime 22469 :=
  certified_prime (a:=2) (f:=[(2, 2), (41, 1), (137, 1)]) (.cons p2 (.cons p41 (.cons p137 .nil))) (by decide +kernel)
private theorem p44939 : Nat.Prime 44939 :=
  certified_prime (a:=2) (f:=[(2, 1), (22469, 1)]) (.cons p2 (.cons p22469 .nil)) (by decide +kernel)
private theorem p539269 : Nat.Prime 539269 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (44939, 1)]) (.cons p2 (.cons p3 (.cons p44939 .nil))) (by decide +kernel)
private theorem p458378651 : Nat.Prime 458378651 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (17, 1), (539269, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p539269 .nil)))) (by decide +kernel)
private theorem p8250815719 : Nat.Prime 8250815719 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 2), (458378651, 1)]) (.cons p2 (.cons p3 (.cons p458378651 .nil))) (by decide +kernel)
private theorem row22707 : Covered 22707 22708 :=
  one (certified_pair (j:=22707) (d:=165) p8250815389 p8250815719 (by decide +kernel))
private theorem p108572917 : Nat.Prime 108572917 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (19, 2), (71, 1), (353, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p71 (.cons p353 .nil))))) (by decide +kernel)
private theorem p8251541693 : Nat.Prime 8251541693 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (19, 1), (108572917, 1)]) (.cons p2 (.cons p19 (.cons p108572917 .nil))) (by decide +kernel)
private theorem p57037 : Nat.Prime 57037 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 2), (97, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p97 .nil)))) (by decide +kernel)
private theorem p8251542791 : Nat.Prime 8251542791 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 1), (5, 1), (17, 1), (23, 1), (37, 1), (57037, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p23 (.cons p37 (.cons p57037 .nil)))))) (by decide +kernel)
private theorem row22708 : Covered 22708 22709 :=
  one (certified_pair (j:=22708) (d:=549) p8251541693 p8251542791 (by decide +kernel))
private theorem p6427 : Nat.Prime 6427 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (7, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p33009073 : Nat.Prime 33009073 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (107, 1), (6427, 1)]) (.cons p2 (.cons p3 (.cons p107 (.cons p6427 .nil)))) (by decide +kernel)
private theorem p8252268251 : Nat.Prime 8252268251 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 3), (33009073, 1)]) (.cons p2 (.cons p5 (.cons p33009073 .nil))) (by decide +kernel)
private theorem p55021 : Nat.Prime 55021 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p131 .nil))))) (by decide +kernel)
private theorem p1031533709 : Nat.Prime 1031533709 :=
  certified_prime (a:=2) (f:=[(2, 2), (43, 1), (109, 1), (55021, 1)]) (.cons p2 (.cons p43 (.cons p109 (.cons p55021 .nil)))) (by decide +kernel)
private theorem p8252269673 : Nat.Prime 8252269673 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (1031533709, 1)]) (.cons p2 (.cons p1031533709 .nil)) (by decide +kernel)
private theorem row22709 : Covered 22709 22710 :=
  one (certified_pair (j:=22709) (d:=711) p8252268251 p8252269673 (by decide +kernel))
private theorem p13451 : Nat.Prime 13451 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (269, 1)]) (.cons p2 (.cons p5 (.cons p269 .nil))) (by decide +kernel)
private theorem p8252995561 : Nat.Prime 8252995561 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 3), (3, 1), (5, 1), (5113, 1), (13451, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p5113 (.cons p13451 .nil))))) (by decide +kernel)
private theorem p22571 : Nat.Prime 22571 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (37, 1), (61, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p61 .nil)))) (by decide +kernel)
private theorem p8252995867 : Nat.Prime 8252995867 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (149, 1), (409, 1), (22571, 1)]) (.cons p2 (.cons p3 (.cons p149 (.cons p409 (.cons p22571 .nil))))) (by decide +kernel)
private theorem row22710 : Covered 22710 22711 :=
  one (certified_pair (j:=22710) (d:=153) p8252995561 p8252995867 (by decide +kernel))
private theorem p4129 : Nat.Prime 4129 :=
  certified_prime (a:=13) (f:=[(2, 5), (3, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p43 .nil))) (by decide +kernel)
private theorem p8253722357 : Nat.Prime 8253722357 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 1), (181, 1), (251, 1), (4129, 1)]) (.cons p2 (.cons p11 (.cons p181 (.cons p251 (.cons p4129 .nil))))) (by decide +kernel)
private theorem p1447 : Nat.Prime 1447 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (241, 1)]) (.cons p2 (.cons p3 (.cons p241 .nil))) (by decide +kernel)
private theorem p49199 : Nat.Prime 49199 :=
  certified_prime (a:=13) (f:=[(2, 1), (17, 1), (1447, 1)]) (.cons p2 (.cons p17 (.cons p1447 .nil))) (by decide +kernel)
private theorem p8253722639 : Nat.Prime 8253722639 :=
  certified_prime_with_fuel (fuel:=33) (a:=14) (f:=[(2, 1), (7, 1), (23, 1), (521, 1), (49199, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p521 (.cons p49199 .nil))))) (by decide +kernel)
private theorem row22711 : Covered 22711 22712 :=
  one (certified_pair (j:=22711) (d:=141) p8253722357 p8253722639 (by decide +kernel))
private theorem p6619 : Nat.Prime 6619 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1103, 1)]) (.cons p2 (.cons p3 (.cons p1103 .nil))) (by decide +kernel)
private theorem p4127224499 : Nat.Prime 4127224499 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (61, 1), (269, 1), (6619, 1)]) (.cons p2 (.cons p19 (.cons p61 (.cons p269 (.cons p6619 .nil))))) (by decide +kernel)
private theorem p8254448999 : Nat.Prime 8254448999 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (4127224499, 1)]) (.cons p2 (.cons p4127224499 .nil)) (by decide +kernel)
private theorem p11351 : Nat.Prime 11351 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (227, 1)]) (.cons p2 (.cons p5 (.cons p227 .nil))) (by decide +kernel)
private theorem p3405301 : Nat.Prime 3405301 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 2), (11351, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11351 .nil)))) (by decide +kernel)
private theorem p2063612407 : Nat.Prime 2063612407 :=
  certified_prime (a:=19) (f:=[(2, 1), (3, 1), (101, 1), (3405301, 1)]) (.cons p2 (.cons p3 (.cons p101 (.cons p3405301 .nil)))) (by decide +kernel)
private theorem p8254449629 : Nat.Prime 8254449629 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (2063612407, 1)]) (.cons p2 (.cons p2063612407 .nil)) (by decide +kernel)
private theorem row22712 : Covered 22712 22713 :=
  one (certified_pair (j:=22712) (d:=315) p8254448999 p8254449629 (by decide +kernel))
private theorem p33119 : Nat.Prime 33119 :=
  certified_prime (a:=7) (f:=[(2, 1), (29, 1), (571, 1)]) (.cons p2 (.cons p29 (.cons p571 .nil))) (by decide +kernel)
private theorem p20771 : Nat.Prime 20771 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (31, 1), (67, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p67 .nil)))) (by decide +kernel)
private theorem p41543 : Nat.Prime 41543 :=
  certified_prime (a:=5) (f:=[(2, 1), (20771, 1)]) (.cons p2 (.cons p20771 .nil)) (by decide +kernel)
private theorem p8255175703 : Nat.Prime 8255175703 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 1), (33119, 1), (41543, 1)]) (.cons p2 (.cons p3 (.cons p33119 (.cons p41543 .nil)))) (by decide +kernel)
private theorem p8255176621 : Nat.Prime 8255176621 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (19, 1), (31, 1), (191, 1), (1223, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p31 (.cons p191 (.cons p1223 .nil))))))) (by decide +kernel)
private theorem row22713 : Covered 22713 22714 :=
  one (certified_pair (j:=22713) (d:=459) p8255175703 p8255176621 (by decide +kernel))
private theorem p5897 : Nat.Prime 5897 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (67, 1)]) (.cons p2 (.cons p11 (.cons p67 .nil))) (by decide +kernel)
private theorem p82559 : Nat.Prime 82559 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (5897, 1)]) (.cons p2 (.cons p7 (.cons p5897 .nil))) (by decide +kernel)
private theorem p4127951 : Nat.Prime 4127951 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (82559, 1)]) (.cons p2 (.cons p5 (.cons p82559 .nil))) (by decide +kernel)
private theorem p8255903 : Nat.Prime 8255903 :=
  certified_prime (a:=5) (f:=[(2, 1), (4127951, 1)]) (.cons p2 (.cons p4127951 .nil)) (by decide +kernel)
private theorem p412795151 : Nat.Prime 412795151 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 2), (8255903, 1)]) (.cons p2 (.cons p5 (.cons p8255903 .nil))) (by decide +kernel)
private theorem p8255903021 : Nat.Prime 8255903021 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (412795151, 1)]) (.cons p2 (.cons p5 (.cons p412795151 .nil))) (by decide +kernel)
private theorem p375268321 : Nat.Prime 375268321 :=
  certified_prime (a:=22) (f:=[(2, 5), (3, 2), (5, 1), (7, 1), (59, 1), (631, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p59 (.cons p631 .nil)))))) (by decide +kernel)
private theorem p8255903063 : Nat.Prime 8255903063 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (11, 1), (375268321, 1)]) (.cons p2 (.cons p11 (.cons p375268321 .nil))) (by decide +kernel)
private theorem row22714 : Covered 22714 22715 :=
  one (certified_pair (j:=22714) (d:=21) p8255903021 p8255903063 (by decide +kernel))
private theorem p8256629789 : Nat.Prime 8256629789 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 1), (29, 1), (1669, 1), (3877, 1)]) (.cons p2 (.cons p11 (.cons p29 (.cons p1669 (.cons p3877 .nil))))) (by decide +kernel)
private theorem p2393 : Nat.Prime 2393 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (23, 1)]) (.cons p2 (.cons p13 (.cons p23 .nil))) (by decide +kernel)
private theorem p156833 : Nat.Prime 156833 :=
  certified_prime (a:=3) (f:=[(2, 5), (13, 2), (29, 1)]) (.cons p2 (.cons p13 (.cons p29 .nil))) (by decide +kernel)
private theorem p8256630119 : Nat.Prime 8256630119 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (11, 1), (2393, 1), (156833, 1)]) (.cons p2 (.cons p11 (.cons p2393 (.cons p156833 .nil)))) (by decide +kernel)
private theorem row22715 : Covered 22715 22716 :=
  one (certified_pair (j:=22715) (d:=165) p8256629789 p8256630119 (by decide +kernel))
private theorem p2177573 : Nat.Prime 2177573 :=
  certified_prime (a:=2) (f:=[(2, 2), (59, 1), (9227, 1)]) (.cons p2 (.cons p59 (.cons p9227 .nil))) (by decide +kernel)
private theorem p8257356817 : Nat.Prime 8257356817 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 4), (3, 1), (79, 1), (2177573, 1)]) (.cons p2 (.cons p3 (.cons p79 (.cons p2177573 .nil)))) (by decide +kernel)
private theorem p131671 : Nat.Prime 131671 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (7, 1), (11, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p19 .nil)))))) (by decide +kernel)
private theorem p1580053 : Nat.Prime 1580053 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (131671, 1)]) (.cons p2 (.cons p3 (.cons p131671 .nil))) (by decide +kernel)
private theorem p8257356979 : Nat.Prime 8257356979 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (67, 1), (1580053, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p67 (.cons p1580053 .nil))))) (by decide +kernel)
private theorem row22716 : Covered 22716 22717 :=
  one (certified_pair (j:=22716) (d:=81) p8257356817 p8257356979 (by decide +kernel))
private theorem p47189 : Nat.Prime 47189 :=
  certified_prime (a:=2) (f:=[(2, 2), (47, 1), (251, 1)]) (.cons p2 (.cons p47 (.cons p251 .nil))) (by decide +kernel)
private theorem p943781 : Nat.Prime 943781 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (47189, 1)]) (.cons p2 (.cons p5 (.cons p47189 .nil))) (by decide +kernel)
private theorem p8258083751 : Nat.Prime 8258083751 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 4), (7, 1), (943781, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p943781 .nil)))) (by decide +kernel)
private theorem p7351 : Nat.Prime 7351 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 2), (7, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p8258083997 : Nat.Prime 8258083997 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (163, 1), (1723, 1), (7351, 1)]) (.cons p2 (.cons p163 (.cons p1723 (.cons p7351 .nil)))) (by decide +kernel)
private theorem row22717 : Covered 22717 22718 :=
  one (certified_pair (j:=22717) (d:=123) p8258083751 p8258083997 (by decide +kernel))
private theorem p1557091 : Nat.Prime 1557091 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 3), (5, 1), (73, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p73 (.cons p79 .nil))))) (by decide +kernel)
private theorem p158823283 : Nat.Prime 158823283 :=
  certified_prime (a:=29) (f:=[(2, 1), (3, 1), (17, 1), (1557091, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p1557091 .nil)))) (by decide +kernel)
private theorem p8258810717 : Nat.Prime 8258810717 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (13, 1), (158823283, 1)]) (.cons p2 (.cons p13 (.cons p158823283 .nil))) (by decide +kernel)
private theorem p1195543 : Nat.Prime 1195543 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (17, 1), (3907, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p3907 .nil)))) (by decide +kernel)
private theorem p4129405523 : Nat.Prime 4129405523 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (157, 1), (1195543, 1)]) (.cons p2 (.cons p11 (.cons p157 (.cons p1195543 .nil)))) (by decide +kernel)
private theorem p8258811047 : Nat.Prime 8258811047 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (4129405523, 1)]) (.cons p2 (.cons p4129405523 .nil)) (by decide +kernel)
private theorem row22718 : Covered 22718 22719 :=
  one (certified_pair (j:=22718) (d:=165) p8258810717 p8258811047 (by decide +kernel))
private theorem p578399 : Nat.Prime 578399 :=
  certified_prime (a:=19) (f:=[(2, 1), (19, 1), (31, 1), (491, 1)]) (.cons p2 (.cons p19 (.cons p31 (.cons p491 .nil)))) (by decide +kernel)
private theorem p8259537721 : Nat.Prime 8259537721 :=
  certified_prime_with_fuel (fuel:=33) (a:=19) (f:=[(2, 3), (3, 1), (5, 1), (7, 1), (17, 1), (578399, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p17 (.cons p578399 .nil)))))) (by decide +kernel)
private theorem p3217 : Nat.Prime 3217 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p67 .nil))) (by decide +kernel)
private theorem p2161 : Nat.Prime 2161 :=
  certified_prime (a:=23) (f:=[(2, 4), (3, 3), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p12967 : Nat.Prime 12967 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (2161, 1)]) (.cons p2 (.cons p3 (.cons p2161 .nil))) (by decide +kernel)
private theorem p8259538123 : Nat.Prime 8259538123 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 2), (11, 1), (3217, 1), (12967, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p3217 (.cons p12967 .nil))))) (by decide +kernel)
private theorem row22719 : Covered 22719 22720 :=
  one (certified_pair (j:=22719) (d:=201) p8259537721 p8259538123 (by decide +kernel))
private theorem p11117 : Nat.Prime 11117 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (397, 1)]) (.cons p2 (.cons p7 (.cons p397 .nil))) (by decide +kernel)
private theorem p8260264511 : Nat.Prime 8260264511 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (5, 1), (67, 1), (1109, 1), (11117, 1)]) (.cons p2 (.cons p5 (.cons p67 (.cons p1109 (.cons p11117 .nil))))) (by decide +kernel)
private theorem p55441 : Nat.Prime 55441 :=
  certified_prime (a:=38) (f:=[(2, 4), (3, 2), (5, 1), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 .nil))))) (by decide +kernel)
private theorem p2065066369 : Nat.Prime 2065066369 :=
  certified_prime (a:=13) (f:=[(2, 7), (3, 1), (97, 1), (55441, 1)]) (.cons p2 (.cons p3 (.cons p97 (.cons p55441 .nil)))) (by decide +kernel)
private theorem p8260265477 : Nat.Prime 8260265477 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (2065066369, 1)]) (.cons p2 (.cons p2065066369 .nil)) (by decide +kernel)
private theorem row22720 : Covered 22720 22721 :=
  one (certified_pair (j:=22720) (d:=483) p8260264511 p8260265477 (by decide +kernel))
private theorem p3041 : Nat.Prime 3041 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (19, 1)]) (.cons p2 (.cons p5 (.cons p19 .nil))) (by decide +kernel)
private theorem p123479 : Nat.Prime 123479 :=
  certified_prime (a:=11) (f:=[(2, 1), (107, 1), (577, 1)]) (.cons p2 (.cons p107 (.cons p577 .nil))) (by decide +kernel)
private theorem p8260992059 : Nat.Prime 8260992059 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (11, 1), (3041, 1), (123479, 1)]) (.cons p2 (.cons p11 (.cons p3041 (.cons p123479 .nil)))) (by decide +kernel)
private theorem p53239 : Nat.Prime 53239 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (19, 1), (467, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p467 .nil)))) (by decide +kernel)
private theorem p2768429 : Nat.Prime 2768429 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (53239, 1)]) (.cons p2 (.cons p13 (.cons p53239 .nil))) (by decide +kernel)
private theorem p8260992137 : Nat.Prime 8260992137 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (373, 1), (2768429, 1)]) (.cons p2 (.cons p373 (.cons p2768429 .nil))) (by decide +kernel)
private theorem row22721 : Covered 22721 22722 :=
  one (certified_pair (j:=22721) (d:=39) p8260992059 p8260992137 (by decide +kernel))
private theorem p8261718697 : Nat.Prime 8261718697 :=
  certified_prime_with_fuel (fuel:=33) (a:=20) (f:=[(2, 3), (3, 2), (7, 2), (11, 1), (359, 1), (593, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p359 (.cons p593 .nil)))))) (by decide +kernel)
private theorem p2719 : Nat.Prime 2719 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (151, 1)]) (.cons p2 (.cons p3 (.cons p151 .nil))) (by decide +kernel)
private theorem p27191 : Nat.Prime 27191 :=
  certified_prime (a:=26) (f:=[(2, 1), (5, 1), (2719, 1)]) (.cons p2 (.cons p5 (.cons p2719 .nil))) (by decide +kernel)
private theorem p1305169 : Nat.Prime 1305169 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (27191, 1)]) (.cons p2 (.cons p3 (.cons p27191 .nil))) (by decide +kernel)
private theorem p8261719771 : Nat.Prime 8261719771 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (211, 1), (1305169, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p211 (.cons p1305169 .nil))))) (by decide +kernel)
private theorem row22722 : Covered 22722 22723 :=
  one (certified_pair (j:=22722) (d:=537) p8261718697 p8261719771 (by decide +kernel))
private theorem p947 : Nat.Prime 947 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (43, 1)]) (.cons p2 (.cons p11 (.cons p43 .nil))) (by decide +kernel)
private theorem p22721 : Nat.Prime 22721 :=
  certified_prime (a:=3) (f:=[(2, 6), (5, 1), (71, 1)]) (.cons p2 (.cons p5 (.cons p71 .nil))) (by decide +kernel)
private theorem p129100723 : Nat.Prime 129100723 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (947, 1), (22721, 1)]) (.cons p2 (.cons p3 (.cons p947 (.cons p22721 .nil)))) (by decide +kernel)
private theorem p8262446273 : Nat.Prime 8262446273 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 6), (129100723, 1)]) (.cons p2 (.cons p129100723 .nil)) (by decide +kernel)
private theorem p63557281 : Nat.Prime 63557281 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 2), (5, 1), (19, 1), (23, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p23 (.cons p101 .nil)))))) (by decide +kernel)
private theorem p8262446531 : Nat.Prime 8262446531 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (13, 1), (63557281, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p63557281 .nil)))) (by decide +kernel)
private theorem row22723 : Covered 22723 22724 :=
  one (certified_pair (j:=22723) (d:=129) p8262446273 p8262446531 (by decide +kernel))
private theorem p199151 : Nat.Prime 199151 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (7, 1), (569, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p569 .nil)))) (by decide +kernel)
private theorem p8263173293 : Nat.Prime 8263173293 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 1), (23, 1), (41, 1), (199151, 1)]) (.cons p2 (.cons p11 (.cons p23 (.cons p41 (.cons p199151 .nil))))) (by decide +kernel)
private theorem p57149 : Nat.Prime 57149 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (13, 1), (157, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p157 .nil)))) (by decide +kernel)
private theorem p8263173911 : Nat.Prime 8263173911 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (5, 1), (19, 1), (761, 1), (57149, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p761 (.cons p57149 .nil))))) (by decide +kernel)
private theorem row22724 : Covered 22724 22725 :=
  one (certified_pair (j:=22724) (d:=309) p8263173293 p8263173911 (by decide +kernel))
private theorem p7577 : Nat.Prime 7577 :=
  certified_prime (a:=3) (f:=[(2, 3), (947, 1)]) (.cons p2 (.cons p947 .nil)) (by decide +kernel)
private theorem p98379769 : Nat.Prime 98379769 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 1), (541, 1), (7577, 1)]) (.cons p2 (.cons p3 (.cons p541 (.cons p7577 .nil)))) (by decide +kernel)
private theorem p8263900597 : Nat.Prime 8263900597 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (98379769, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p98379769 .nil)))) (by decide +kernel)
private theorem p3571 : Nat.Prime 3571 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p17 .nil))))) (by decide +kernel)
private theorem p8263901071 : Nat.Prime 8263901071 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 4), (5, 1), (2857, 1), (3571, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2857 (.cons p3571 .nil))))) (by decide +kernel)
private theorem row22725 : Covered 22725 22726 :=
  one (certified_pair (j:=22725) (d:=237) p8263900597 p8263901071 (by decide +kernel))
private theorem p1373 : Nat.Prime 1373 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 3)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p5711 : Nat.Prime 5711 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 1), (571, 1)]) (.cons p2 (.cons p5 (.cons p571 .nil))) (by decide +kernel)
private theorem p8264627963 : Nat.Prime 8264627963 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (17, 1), (31, 1), (1373, 1), (5711, 1)]) (.cons p2 (.cons p17 (.cons p31 (.cons p1373 (.cons p5711 .nil))))) (by decide +kernel)
private theorem p114761 : Nat.Prime 114761 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (19, 1), (151, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p151 .nil)))) (by decide +kernel)
private theorem p147582647 : Nat.Prime 147582647 :=
  certified_prime (a:=5) (f:=[(2, 1), (643, 1), (114761, 1)]) (.cons p2 (.cons p643 (.cons p114761 .nil))) (by decide +kernel)
private theorem p8264628233 : Nat.Prime 8264628233 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (7, 1), (147582647, 1)]) (.cons p2 (.cons p7 (.cons p147582647 .nil))) (by decide +kernel)
private theorem row22726 : Covered 22726 22727 :=
  one (certified_pair (j:=22726) (d:=135) p8264627963 p8264628233 (by decide +kernel))
private theorem p4969 : Nat.Prime 4969 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 3), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p727 : Nat.Prime 727 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (11, 2)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p207923 : Nat.Prime 207923 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (13, 1), (727, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p727 .nil)))) (by decide +kernel)
private theorem p8265355097 : Nat.Prime 8265355097 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (4969, 1), (207923, 1)]) (.cons p2 (.cons p4969 (.cons p207923 .nil))) (by decide +kernel)
private theorem p8233 : Nat.Prime 8233 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (7, 3)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p100393 : Nat.Prime 100393 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (47, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p89 .nil)))) (by decide +kernel)
private theorem p8265355691 : Nat.Prime 8265355691 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (8233, 1), (100393, 1)]) (.cons p2 (.cons p5 (.cons p8233 (.cons p100393 .nil)))) (by decide +kernel)
private theorem row22727 : Covered 22727 22728 :=
  one (certified_pair (j:=22727) (d:=297) p8265355097 p8265355691 (by decide +kernel))
private theorem p8266082701 : Nat.Prime 8266082701 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 2), (3, 1), (5, 2), (23, 1), (47, 1), (71, 1), (359, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p47 (.cons p71 (.cons p359 .nil))))))) (by decide +kernel)
private theorem p11489 : Nat.Prime 11489 :=
  certified_prime (a:=3) (f:=[(2, 5), (359, 1)]) (.cons p2 (.cons p359 .nil)) (by decide +kernel)
private theorem p39971 : Nat.Prime 39971 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (571, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p571 .nil)))) (by decide +kernel)
private theorem p8266082743 : Nat.Prime 8266082743 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (11489, 1), (39971, 1)]) (.cons p2 (.cons p3 (.cons p11489 (.cons p39971 .nil)))) (by decide +kernel)
private theorem row22728 : Covered 22728 22729 :=
  one (certified_pair (j:=22728) (d:=21) p8266082701 p8266082743 (by decide +kernel))
private theorem p21893 : Nat.Prime 21893 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (421, 1)]) (.cons p2 (.cons p13 (.cons p421 .nil))) (by decide +kernel)
private theorem p700577 : Nat.Prime 700577 :=
  certified_prime (a:=3) (f:=[(2, 5), (21893, 1)]) (.cons p2 (.cons p21893 .nil)) (by decide +kernel)
private theorem p14011541 : Nat.Prime 14011541 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (700577, 1)]) (.cons p2 (.cons p5 (.cons p700577 .nil))) (by decide +kernel)
private theorem p8266809191 : Nat.Prime 8266809191 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (5, 1), (59, 1), (14011541, 1)]) (.cons p2 (.cons p5 (.cons p59 (.cons p14011541 .nil)))) (by decide +kernel)
private theorem p9551 : Nat.Prime 9551 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 2), (191, 1)]) (.cons p2 (.cons p5 (.cons p191 .nil))) (by decide +kernel)
private theorem p114613 : Nat.Prime 114613 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (9551, 1)]) (.cons p2 (.cons p3 (.cons p9551 .nil))) (by decide +kernel)
private theorem p1833809 : Nat.Prime 1833809 :=
  certified_prime (a:=3) (f:=[(2, 4), (114613, 1)]) (.cons p2 (.cons p114613 .nil)) (by decide +kernel)
private theorem p8266810973 : Nat.Prime 8266810973 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 2), (23, 1), (1833809, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p1833809 .nil)))) (by decide +kernel)
private theorem row22729 : Covered 22729 22730 :=
  one (certified_pair (j:=22729) (d:=891) p8266809191 p8266810973 (by decide +kernel))
private theorem p3389 : Nat.Prime 3389 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (11, 2)]) (.cons p2 (.cons p7 (.cons p11 .nil))) (by decide +kernel)
private theorem p2141849 : Nat.Prime 2141849 :=
  certified_prime (a:=3) (f:=[(2, 3), (79, 1), (3389, 1)]) (.cons p2 (.cons p79 (.cons p3389 .nil))) (by decide +kernel)
private theorem p8267537141 : Nat.Prime 8267537141 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (193, 1), (2141849, 1)]) (.cons p2 (.cons p5 (.cons p193 (.cons p2141849 .nil)))) (by decide +kernel)
private theorem p7151 : Nat.Prime 7151 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (11, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p14303 : Nat.Prime 14303 :=
  certified_prime (a:=5) (f:=[(2, 1), (7151, 1)]) (.cons p2 (.cons p7151 .nil)) (by decide +kernel)
private theorem p2488723 : Nat.Prime 2488723 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (29, 1), (14303, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p14303 .nil)))) (by decide +kernel)
private theorem p8267537807 : Nat.Prime 8267537807 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (11, 1), (151, 1), (2488723, 1)]) (.cons p2 (.cons p11 (.cons p151 (.cons p2488723 .nil)))) (by decide +kernel)
private theorem row22730 : Covered 22730 22731 :=
  one (certified_pair (j:=22730) (d:=333) p8267537141 p8267537807 (by decide +kernel))
private theorem p8268264643 : Nat.Prime 8268264643 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (61, 1), (103, 1), (127, 1), (157, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p61 (.cons p103 (.cons p127 (.cons p157 .nil))))))) (by decide +kernel)
private theorem p2251 : Nat.Prime 2251 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (5, 3)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p8268265153 : Nat.Prime 8268265153 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 6), (3, 2), (7, 1), (911, 1), (2251, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p911 (.cons p2251 .nil))))) (by decide +kernel)
private theorem row22731 : Covered 22731 22732 :=
  one (certified_pair (j:=22731) (d:=255) p8268264643 p8268265153 (by decide +kernel))
private theorem p2273 : Nat.Prime 2273 :=
  certified_prime (a:=3) (f:=[(2, 5), (71, 1)]) (.cons p2 (.cons p71 .nil)) (by decide +kernel)
private theorem p137816537 : Nat.Prime 137816537 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (13, 1), (53, 1), (2273, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p53 (.cons p2273 .nil))))) (by decide +kernel)
private theorem p826899223 : Nat.Prime 826899223 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (137816537, 1)]) (.cons p2 (.cons p3 (.cons p137816537 .nil))) (by decide +kernel)
private theorem p8268992231 : Nat.Prime 8268992231 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (5, 1), (826899223, 1)]) (.cons p2 (.cons p5 (.cons p826899223 .nil))) (by decide +kernel)
private theorem p349729 : Nat.Prime 349729 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 1), (3643, 1)]) (.cons p2 (.cons p3 (.cons p3643 .nil))) (by decide +kernel)
private theorem p8268992477 : Nat.Prime 8268992477 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (23, 1), (257, 1), (349729, 1)]) (.cons p2 (.cons p23 (.cons p257 (.cons p349729 .nil)))) (by decide +kernel)
private theorem row22732 : Covered 22732 22733 :=
  one (certified_pair (j:=22732) (d:=123) p8268992231 p8268992477 (by decide +kernel))
private theorem p10093 : Nat.Prime 10093 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (29, 2)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p8269719737 : Nat.Prime 8269719737 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (23, 1), (61, 1), (73, 1), (10093, 1)]) (.cons p2 (.cons p23 (.cons p61 (.cons p73 (.cons p10093 .nil))))) (by decide +kernel)
private theorem p14851 : Nat.Prime 14851 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (5, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p8269719947 : Nat.Prime 8269719947 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (509, 1), (547, 1), (14851, 1)]) (.cons p2 (.cons p509 (.cons p547 (.cons p14851 .nil)))) (by decide +kernel)
private theorem row22733 : Covered 22733 22734 :=
  one (certified_pair (j:=22733) (d:=105) p8269719737 p8269719947 (by decide +kernel))
private theorem p8270447221 : Nat.Prime 8270447221 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 3), (5, 1), (7, 1), (31, 1), (163, 1), (433, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p31 (.cons p163 (.cons p433 .nil))))))) (by decide +kernel)
private theorem p22279 : Nat.Prime 22279 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (47, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p79 .nil)))) (by decide +kernel)
private theorem p222791 : Nat.Prime 222791 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (22279, 1)]) (.cons p2 (.cons p5 (.cons p22279 .nil))) (by decide +kernel)
private theorem p8270447503 : Nat.Prime 8270447503 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (23, 1), (269, 1), (222791, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p269 (.cons p222791 .nil))))) (by decide +kernel)
private theorem row22734 : Covered 22734 22735 :=
  one (certified_pair (j:=22734) (d:=141) p8270447221 p8270447503 (by decide +kernel))
private theorem p937 : Nat.Prime 937 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p1433 : Nat.Prime 1433 :=
  certified_prime (a:=3) (f:=[(2, 3), (179, 1)]) (.cons p2 (.cons p179 .nil)) (by decide +kernel)
private theorem p630521 : Nat.Prime 630521 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (11, 1), (1433, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p1433 .nil)))) (by decide +kernel)
private theorem p8271174479 : Nat.Prime 8271174479 :=
  certified_prime_with_fuel (fuel:=33) (a:=14) (f:=[(2, 1), (7, 1), (937, 1), (630521, 1)]) (.cons p2 (.cons p7 (.cons p937 (.cons p630521 .nil)))) (by decide +kernel)
private theorem p4099 : Nat.Prime 4099 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (683, 1)]) (.cons p2 (.cons p3 (.cons p683 .nil))) (by decide +kernel)
private theorem p16273 : Nat.Prime 16273 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 2), (113, 1)]) (.cons p2 (.cons p3 (.cons p113 .nil))) (by decide +kernel)
private theorem p8271175349 : Nat.Prime 8271175349 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (31, 1), (4099, 1), (16273, 1)]) (.cons p2 (.cons p31 (.cons p4099 (.cons p16273 .nil)))) (by decide +kernel)
private theorem row22735 : Covered 22735 22736 :=
  one (certified_pair (j:=22735) (d:=435) p8271174479 p8271175349 (by decide +kernel))
private theorem p51853 : Nat.Prime 51853 :=
  certified_prime (a:=11) (f:=[(2, 2), (3, 1), (29, 1), (149, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p149 .nil)))) (by decide +kernel)
private theorem p8271901679 : Nat.Prime 8271901679 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 1), (31, 2), (83, 1), (51853, 1)]) (.cons p2 (.cons p31 (.cons p83 (.cons p51853 .nil)))) (by decide +kernel)
private theorem p2111 : Nat.Prime 2111 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (211, 1)]) (.cons p2 (.cons p5 (.cons p211 .nil))) (by decide +kernel)
private theorem p88663 : Nat.Prime 88663 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (2111, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p2111 .nil)))) (by decide +kernel)
private theorem p121645637 : Nat.Prime 121645637 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 3), (88663, 1)]) (.cons p2 (.cons p7 (.cons p88663 .nil))) (by decide +kernel)
private theorem p8271903317 : Nat.Prime 8271903317 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (17, 1), (121645637, 1)]) (.cons p2 (.cons p17 (.cons p121645637 .nil))) (by decide +kernel)
private theorem row22736 : Covered 22736 22737 :=
  one (certified_pair (j:=22736) (d:=819) p8271901679 p8271903317 (by decide +kernel))
private theorem p473479 : Nat.Prime 473479 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (23, 1), (47, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p47 (.cons p73 .nil))))) (by decide +kernel)
private theorem p1893917 : Nat.Prime 1893917 :=
  certified_prime (a:=2) (f:=[(2, 2), (473479, 1)]) (.cons p2 (.cons p473479 .nil)) (by decide +kernel)
private theorem p8272629457 : Nat.Prime 8272629457 :=
  certified_prime_with_fuel (fuel:=33) (a:=23) (f:=[(2, 4), (3, 1), (7, 1), (13, 1), (1893917, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p1893917 .nil))))) (by decide +kernel)
private theorem p18251 : Nat.Prime 18251 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 3), (73, 1)]) (.cons p2 (.cons p5 (.cons p73 .nil))) (by decide +kernel)
private theorem p8272630771 : Nat.Prime 8272630771 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (29, 1), (521, 1), (18251, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p521 (.cons p18251 .nil)))))) (by decide +kernel)
private theorem row22737 : Covered 22737 22738 :=
  one (certified_pair (j:=22737) (d:=657) p8272629457 p8272630771 (by decide +kernel))
private theorem p1721 : Nat.Prime 1721 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p43 .nil))) (by decide +kernel)
private theorem p9665137 : Nat.Prime 9665137 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 3), (13, 1), (1721, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p1721 .nil)))) (by decide +kernel)
private theorem p8273357273 : Nat.Prime 8273357273 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (107, 1), (9665137, 1)]) (.cons p2 (.cons p107 (.cons p9665137 .nil))) (by decide +kernel)
private theorem p5107 : Nat.Prime 5107 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p37 .nil)))) (by decide +kernel)
private theorem p459631 : Nat.Prime 459631 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (5107, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p5107 .nil)))) (by decide +kernel)
private theorem p33093433 : Nat.Prime 33093433 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (459631, 1)]) (.cons p2 (.cons p3 (.cons p459631 .nil))) (by decide +kernel)
private theorem p8273358251 : Nat.Prime 8273358251 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 3), (33093433, 1)]) (.cons p2 (.cons p5 (.cons p33093433 .nil))) (by decide +kernel)
private theorem row22738 : Covered 22738 22739 :=
  one (certified_pair (j:=22738) (d:=489) p8273357273 p8273358251 (by decide +kernel))
private theorem p4547 : Nat.Prime 4547 :=
  certified_prime (a:=2) (f:=[(2, 1), (2273, 1)]) (.cons p2 (.cons p2273 .nil)) (by decide +kernel)
private theorem p827408497 : Nat.Prime 827408497 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (17, 1), (223, 1), (4547, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p223 (.cons p4547 .nil))))) (by decide +kernel)
private theorem p8274084971 : Nat.Prime 8274084971 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (827408497, 1)]) (.cons p2 (.cons p5 (.cons p827408497 .nil))) (by decide +kernel)
private theorem p3023 : Nat.Prime 3023 :=
  certified_prime (a:=5) (f:=[(2, 1), (1511, 1)]) (.cons p2 (.cons p1511 .nil)) (by decide +kernel)
private theorem p6047 : Nat.Prime 6047 :=
  certified_prime (a:=5) (f:=[(2, 1), (3023, 1)]) (.cons p2 (.cons p3023 .nil)) (by decide +kernel)
private theorem p503 : Nat.Prime 503 :=
  certified_prime (a:=5) (f:=[(2, 1), (251, 1)]) (.cons p2 (.cons p251 .nil)) (by decide +kernel)
private theorem p10061 : Nat.Prime 10061 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (503, 1)]) (.cons p2 (.cons p5 (.cons p503 .nil))) (by decide +kernel)
private theorem p8274085913 : Nat.Prime 8274085913 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (17, 1), (6047, 1), (10061, 1)]) (.cons p2 (.cons p17 (.cons p6047 (.cons p10061 .nil)))) (by decide +kernel)
private theorem row22739 : Covered 22739 22740 :=
  one (certified_pair (j:=22739) (d:=471) p8274084971 p8274085913 (by decide +kernel))
private theorem p929 : Nat.Prime 929 :=
  certified_prime (a:=3) (f:=[(2, 5), (29, 1)]) (.cons p2 (.cons p29 .nil)) (by decide +kernel)
private theorem p230393 : Nat.Prime 230393 :=
  certified_prime (a:=3) (f:=[(2, 3), (31, 1), (929, 1)]) (.cons p2 (.cons p31 (.cons p929 .nil))) (by decide +kernel)
private theorem p460787 : Nat.Prime 460787 :=
  certified_prime (a:=2) (f:=[(2, 1), (230393, 1)]) (.cons p2 (.cons p230393 .nil)) (by decide +kernel)
private theorem p8274812947 : Nat.Prime 8274812947 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 1), (41, 1), (73, 1), (460787, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p73 (.cons p460787 .nil))))) (by decide +kernel)
private theorem p3037 : Nat.Prime 3037 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p23 .nil)))) (by decide +kernel)
private theorem p18223 : Nat.Prime 18223 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (3037, 1)]) (.cons p2 (.cons p3 (.cons p3037 .nil))) (by decide +kernel)
private theorem p72893 : Nat.Prime 72893 :=
  certified_prime (a:=2) (f:=[(2, 2), (18223, 1)]) (.cons p2 (.cons p18223 .nil)) (by decide +kernel)
private theorem p8274813361 : Nat.Prime 8274813361 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 4), (3, 1), (5, 1), (11, 1), (43, 1), (72893, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p43 (.cons p72893 .nil)))))) (by decide +kernel)
private theorem row22740 : Covered 22740 22741 :=
  one (certified_pair (j:=22740) (d:=207) p8274812947 p8274813361 (by decide +kernel))
private theorem p34763 : Nat.Prime 34763 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (13, 1), (191, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p191 .nil)))) (by decide +kernel)
private theorem p2068885183 : Nat.Prime 2068885183 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (13, 1), (109, 1), (34763, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p109 (.cons p34763 .nil)))))) (by decide +kernel)
private theorem p8275540733 : Nat.Prime 8275540733 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (2068885183, 1)]) (.cons p2 (.cons p2068885183 .nil)) (by decide +kernel)
private theorem p49852657 : Nat.Prime 49852657 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (7, 1), (19, 2), (137, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p137 .nil))))) (by decide +kernel)
private theorem p8275541063 : Nat.Prime 8275541063 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (83, 1), (49852657, 1)]) (.cons p2 (.cons p83 (.cons p49852657 .nil))) (by decide +kernel)
private theorem row22741 : Covered 22741 22742 :=
  one (certified_pair (j:=22741) (d:=165) p8275540733 p8275541063 (by decide +kernel))
private theorem p13421 : Nat.Prime 13421 :=
  certified_prime (a:=10) (f:=[(2, 2), (5, 1), (11, 1), (61, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p61 .nil)))) (by decide +kernel)
private theorem p80527 : Nat.Prime 80527 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13421, 1)]) (.cons p2 (.cons p3 (.cons p13421 .nil))) (by decide +kernel)
private theorem p322109 : Nat.Prime 322109 :=
  certified_prime (a:=2) (f:=[(2, 2), (80527, 1)]) (.cons p2 (.cons p80527 .nil)) (by decide +kernel)
private theorem p8276268647 : Nat.Prime 8276268647 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (29, 1), (443, 1), (322109, 1)]) (.cons p2 (.cons p29 (.cons p443 (.cons p322109 .nil)))) (by decide +kernel)
private theorem p11823241 : Nat.Prime 11823241 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 1), (5, 1), (11, 1), (13, 2), (53, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p13 (.cons p53 .nil)))))) (by decide +kernel)
private theorem p8276268701 : Nat.Prime 8276268701 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 2), (7, 1), (11823241, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11823241 .nil)))) (by decide +kernel)
private theorem row22742 : Covered 22742 22743 :=
  one (certified_pair (j:=22742) (d:=27) p8276268647 p8276268701 (by decide +kernel))
private theorem p8276996461 : Nat.Prime 8276996461 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (101, 1), (191, 1), (7151, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p101 (.cons p191 (.cons p7151 .nil)))))) (by decide +kernel)
private theorem p2441 : Nat.Prime 2441 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (61, 1)]) (.cons p2 (.cons p5 (.cons p61 .nil))) (by decide +kernel)
private theorem p6977 : Nat.Prime 6977 :=
  certified_prime (a:=3) (f:=[(2, 6), (109, 1)]) (.cons p2 (.cons p109 .nil)) (by decide +kernel)
private theorem p8276996503 : Nat.Prime 8276996503 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 5), (2441, 1), (6977, 1)]) (.cons p2 (.cons p3 (.cons p2441 (.cons p6977 .nil)))) (by decide +kernel)
private theorem row22743 : Covered 22743 22744 :=
  one (certified_pair (j:=22743) (d:=21) p8276996461 p8276996503 (by decide +kernel))
private theorem p8277723893 : Nat.Prime 8277723893 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (131, 1), (157, 1), (239, 1), (421, 1)]) (.cons p2 (.cons p131 (.cons p157 (.cons p239 (.cons p421 .nil))))) (by decide +kernel)
private theorem p3851 : Nat.Prime 3851 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (7, 1), (11, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p33110899 : Nat.Prime 33110899 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1433, 1), (3851, 1)]) (.cons p2 (.cons p3 (.cons p1433 (.cons p3851 .nil)))) (by decide +kernel)
private theorem p8277724751 : Nat.Prime 8277724751 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 3), (33110899, 1)]) (.cons p2 (.cons p5 (.cons p33110899 .nil))) (by decide +kernel)
private theorem row22744 : Covered 22744 22745 :=
  one (certified_pair (j:=22744) (d:=429) p8277723893 p8277724751 (by decide +kernel))
private theorem p9693737 : Nat.Prime 9693737 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (83, 1), (1123, 1)]) (.cons p2 (.cons p13 (.cons p83 (.cons p1123 .nil)))) (by decide +kernel)
private theorem p8278451399 : Nat.Prime 8278451399 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (7, 1), (61, 1), (9693737, 1)]) (.cons p2 (.cons p7 (.cons p61 (.cons p9693737 .nil)))) (by decide +kernel)
private theorem p42533 : Nat.Prime 42533 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 3), (31, 1)]) (.cons p2 (.cons p7 (.cons p31 .nil))) (by decide +kernel)
private theorem p8278452989 : Nat.Prime 8278452989 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (13, 1), (19, 1), (197, 1), (42533, 1)]) (.cons p2 (.cons p13 (.cons p19 (.cons p197 (.cons p42533 .nil))))) (by decide +kernel)
private theorem row22745 : Covered 22745 22746 :=
  one (certified_pair (j:=22745) (d:=795) p8278451399 p8278452989 (by decide +kernel))
private theorem p4721 : Nat.Prime 4721 :=
  certified_prime (a:=6) (f:=[(2, 4), (5, 1), (59, 1)]) (.cons p2 (.cons p5 (.cons p59 .nil))) (by decide +kernel)
private theorem p7307 : Nat.Prime 7307 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (281, 1)]) (.cons p2 (.cons p13 (.cons p281 .nil))) (by decide +kernel)
private theorem p146141 : Nat.Prime 146141 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7307, 1)]) (.cons p2 (.cons p5 (.cons p7307 .nil))) (by decide +kernel)
private theorem p8279179933 : Nat.Prime 8279179933 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (4721, 1), (146141, 1)]) (.cons p2 (.cons p3 (.cons p4721 (.cons p146141 .nil)))) (by decide +kernel)
private theorem p51106051 : Nat.Prime 51106051 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 2), (5, 2), (337, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p337 .nil)))) (by decide +kernel)
private theorem p8279180263 : Nat.Prime 8279180263 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 4), (51106051, 1)]) (.cons p2 (.cons p3 (.cons p51106051 .nil))) (by decide +kernel)
private theorem row22746 : Covered 22746 22747 :=
  one (certified_pair (j:=22746) (d:=165) p8279179933 p8279180263 (by decide +kernel))
private theorem p432959 : Nat.Prime 432959 :=
  certified_prime (a:=7) (f:=[(2, 1), (71, 1), (3049, 1)]) (.cons p2 (.cons p71 (.cons p3049 .nil))) (by decide +kernel)
private theorem p8279907917 : Nat.Prime 8279907917 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (683, 1), (432959, 1)]) (.cons p2 (.cons p7 (.cons p683 (.cons p432959 .nil)))) (by decide +kernel)
private theorem p401 : Nat.Prime 401 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 2)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p8279908151 : Nat.Prime 8279908151 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 2), (401, 1), (503, 1), (821, 1)]) (.cons p2 (.cons p5 (.cons p401 (.cons p503 (.cons p821 .nil))))) (by decide +kernel)
private theorem row22747 : Covered 22747 22748 :=
  one (certified_pair (j:=22747) (d:=117) p8279907917 p8279908151 (by decide +kernel))
private theorem p857 : Nat.Prime 857 :=
  certified_prime (a:=3) (f:=[(2, 3), (107, 1)]) (.cons p2 (.cons p107 .nil)) (by decide +kernel)
private theorem p27787369 : Nat.Prime 27787369 :=
  certified_prime (a:=19) (f:=[(2, 3), (3, 1), (7, 1), (193, 1), (857, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p193 (.cons p857 .nil))))) (by decide +kernel)
private theorem p8280635963 : Nat.Prime 8280635963 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (149, 1), (27787369, 1)]) (.cons p2 (.cons p149 (.cons p27787369 .nil))) (by decide +kernel)
private theorem p7583 : Nat.Prime 7583 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (223, 1)]) (.cons p2 (.cons p17 (.cons p223 .nil))) (by decide +kernel)
private theorem p207015901 : Nat.Prime 207015901 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 2), (7, 1), (13, 1), (7583, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 (.cons p7583 .nil)))))) (by decide +kernel)
private theorem p8280636041 : Nat.Prime 8280636041 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (207015901, 1)]) (.cons p2 (.cons p5 (.cons p207015901 .nil))) (by decide +kernel)
private theorem row22748 : Covered 22748 22749 :=
  one (certified_pair (j:=22748) (d:=39) p8280635963 p8280636041 (by decide +kernel))
private theorem p2143 : Nat.Prime 2143 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p8573 : Nat.Prime 8573 :=
  certified_prime (a:=2) (f:=[(2, 2), (2143, 1)]) (.cons p2 (.cons p2143 .nil)) (by decide +kernel)
private theorem p3659 : Nat.Prime 3659 :=
  certified_prime (a:=2) (f:=[(2, 1), (31, 1), (59, 1)]) (.cons p2 (.cons p31 (.cons p59 .nil))) (by decide +kernel)
private theorem p160997 : Nat.Prime 160997 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (3659, 1)]) (.cons p2 (.cons p11 (.cons p3659 .nil))) (by decide +kernel)
private theorem p8281363687 : Nat.Prime 8281363687 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 1), (8573, 1), (160997, 1)]) (.cons p2 (.cons p3 (.cons p8573 (.cons p160997 .nil)))) (by decide +kernel)
private theorem p27967 : Nat.Prime 27967 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (59, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p79 .nil)))) (by decide +kernel)
private theorem p690113693 : Nat.Prime 690113693 :=
  certified_prime (a:=2) (f:=[(2, 2), (31, 1), (199, 1), (27967, 1)]) (.cons p2 (.cons p31 (.cons p199 (.cons p27967 .nil)))) (by decide +kernel)
private theorem p8281364317 : Nat.Prime 8281364317 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 2), (3, 1), (690113693, 1)]) (.cons p2 (.cons p3 (.cons p690113693 .nil))) (by decide +kernel)
private theorem row22749 : Covered 22749 22750 :=
  one (certified_pair (j:=22749) (d:=315) p8281363687 p8281364317 (by decide +kernel))
private theorem p42667 : Nat.Prime 42667 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (13, 1), (547, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p547 .nil)))) (by decide +kernel)
private theorem p8282091371 : Nat.Prime 8282091371 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (47, 1), (59, 1), (42667, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p47 (.cons p59 (.cons p42667 .nil)))))) (by decide +kernel)
private theorem p6856037 : Nat.Prime 6856037 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (19, 1), (59, 1), (139, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p59 (.cons p139 .nil))))) (by decide +kernel)
private theorem p8282092697 : Nat.Prime 8282092697 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (151, 1), (6856037, 1)]) (.cons p2 (.cons p151 (.cons p6856037 .nil))) (by decide +kernel)
private theorem row22750 : Covered 22750 22751 :=
  one (certified_pair (j:=22750) (d:=663) p8282091371 p8282092697 (by decide +kernel))
private theorem p47237 : Nat.Prime 47237 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (241, 1)]) (.cons p2 (.cons p7 (.cons p241 .nil))) (by decide +kernel)
private theorem p8282819003 : Nat.Prime 8282819003 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (73, 1), (1201, 1), (47237, 1)]) (.cons p2 (.cons p73 (.cons p1201 (.cons p47237 .nil)))) (by decide +kernel)
private theorem p8282821193 : Nat.Prime 8282821193 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (17, 1), (73, 1), (281, 1), (2969, 1)]) (.cons p2 (.cons p17 (.cons p73 (.cons p281 (.cons p2969 .nil))))) (by decide +kernel)
private theorem row22751 : Covered 22751 22752 :=
  one (certified_pair (j:=22751) (d:=1095) p8282819003 p8282821193 (by decide +kernel))
private theorem p27409 : Nat.Prime 27409 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 1), (571, 1)]) (.cons p2 (.cons p3 (.cons p571 .nil))) (by decide +kernel)
private theorem p8283547981 : Nat.Prime 8283547981 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 2), (5, 1), (23, 1), (73, 1), (27409, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p73 (.cons p27409 .nil)))))) (by decide +kernel)
private theorem p14533 : Nat.Prime 14533 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (173, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p173 .nil)))) (by decide +kernel)
private theorem p8283548407 : Nat.Prime 8283548407 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (41, 1), (331, 1), (14533, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p41 (.cons p331 (.cons p14533 .nil)))))) (by decide +kernel)
private theorem row22752 : Covered 22752 22753 :=
  one (certified_pair (j:=22752) (d:=213) p8283547981 p8283548407 (by decide +kernel))
private theorem p39828251 : Nat.Prime 39828251 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 3), (7, 1), (11, 1), (2069, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p2069 .nil))))) (by decide +kernel)
private theorem p79656503 : Nat.Prime 79656503 :=
  certified_prime (a:=5) (f:=[(2, 1), (39828251, 1)]) (.cons p2 (.cons p39828251 .nil)) (by decide +kernel)
private theorem p8284276313 : Nat.Prime 8284276313 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (13, 1), (79656503, 1)]) (.cons p2 (.cons p13 (.cons p79656503 .nil))) (by decide +kernel)
private theorem p505447 : Nat.Prime 505447 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (61, 1), (1381, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p1381 .nil)))) (by decide +kernel)
private theorem p8284276331 : Nat.Prime 8284276331 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (149, 1), (505447, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p149 (.cons p505447 .nil))))) (by decide +kernel)
private theorem row22753 : Covered 22753 22754 :=
  one (certified_pair (j:=22753) (d:=9) p8284276313 p8284276331 (by decide +kernel))
private theorem p14423 : Nat.Prime 14423 :=
  certified_prime (a:=5) (f:=[(2, 1), (7211, 1)]) (.cons p2 (.cons p7211 .nil)) (by decide +kernel)
private theorem p8285003891 : Nat.Prime 8285003891 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (17, 1), (31, 1), (109, 1), (14423, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p31 (.cons p109 (.cons p14423 .nil)))))) (by decide +kernel)
private theorem p5689 : Nat.Prime 5689 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (79, 1)]) (.cons p2 (.cons p3 (.cons p79 .nil))) (by decide +kernel)
private theorem p13994941 : Nat.Prime 13994941 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (41, 1), (5689, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 (.cons p5689 .nil))))) (by decide +kernel)
private theorem p8285005073 : Nat.Prime 8285005073 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 4), (37, 1), (13994941, 1)]) (.cons p2 (.cons p37 (.cons p13994941 .nil))) (by decide +kernel)
private theorem row22754 : Covered 22754 22755 :=
  one (certified_pair (j:=22754) (d:=591) p8285003891 p8285005073 (by decide +kernel))
private theorem p3287989 : Nat.Prime 3287989 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (11, 1), (19, 2), (23, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p19 (.cons p23 .nil))))) (by decide +kernel)
private theorem p8285732281 : Nat.Prime 8285732281 :=
  certified_prime_with_fuel (fuel:=33) (a:=19) (f:=[(2, 3), (3, 2), (5, 1), (7, 1), (3287989, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p3287989 .nil))))) (by decide +kernel)
private theorem p5590913 : Nat.Prime 5590913 :=
  certified_prime (a:=3) (f:=[(2, 7), (31, 1), (1409, 1)]) (.cons p2 (.cons p31 (.cons p1409 .nil))) (by decide +kernel)
private theorem p8285733067 : Nat.Prime 8285733067 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (19, 1), (5590913, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 (.cons p5590913 .nil))))) (by decide +kernel)
private theorem row22755 : Covered 22755 22756 :=
  one (certified_pair (j:=22755) (d:=393) p8285732281 p8285733067 (by decide +kernel))
private theorem p44279 : Nat.Prime 44279 :=
  certified_prime (a:=7) (f:=[(2, 1), (13, 2), (131, 1)]) (.cons p2 (.cons p13 (.cons p131 .nil))) (by decide +kernel)
private theorem p8286460619 : Nat.Prime 8286460619 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (137, 1), (683, 1), (44279, 1)]) (.cons p2 (.cons p137 (.cons p683 (.cons p44279 .nil)))) (by decide +kernel)
private theorem p4591 : Nat.Prime 4591 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 3), (5, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p8286461177 : Nat.Prime 8286461177 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (7, 1), (167, 1), (193, 1), (4591, 1)]) (.cons p2 (.cons p7 (.cons p167 (.cons p193 (.cons p4591 .nil))))) (by decide +kernel)
private theorem row22756 : Covered 22756 22757 :=
  one (certified_pair (j:=22756) (d:=279) p8286460619 p8286461177 (by decide +kernel))
private theorem p2557 : Nat.Prime 2557 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (71, 1)]) (.cons p2 (.cons p3 (.cons p71 .nil))) (by decide +kernel)
private theorem p153421 : Nat.Prime 153421 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (2557, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2557 .nil)))) (by decide +kernel)
private theorem p8287188737 : Nat.Prime 8287188737 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 8), (211, 1), (153421, 1)]) (.cons p2 (.cons p211 (.cons p153421 .nil))) (by decide +kernel)
private theorem p881 : Nat.Prime 881 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (11, 1)]) (.cons p2 (.cons p5 (.cons p11 .nil))) (by decide +kernel)
private theorem p297779 : Nat.Prime 297779 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 2), (881, 1)]) (.cons p2 (.cons p13 (.cons p881 .nil))) (by decide +kernel)
private theorem p8287189571 : Nat.Prime 8287189571 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (11, 2), (23, 1), (297779, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p23 (.cons p297779 .nil))))) (by decide +kernel)
private theorem row22757 : Covered 22757 22758 :=
  one (certified_pair (j:=22757) (d:=417) p8287188737 p8287189571 (by decide +kernel))
private theorem p1091 : Nat.Prime 1091 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (109, 1)]) (.cons p2 (.cons p5 (.cons p109 .nil))) (by decide +kernel)
private theorem p197331353 : Nat.Prime 197331353 :=
  certified_prime (a:=3) (f:=[(2, 3), (23, 1), (983, 1), (1091, 1)]) (.cons p2 (.cons p23 (.cons p983 (.cons p1091 .nil)))) (by decide +kernel)
private theorem p8287916827 : Nat.Prime 8287916827 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (197331353, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p197331353 .nil)))) (by decide +kernel)
private theorem p20047 : Nat.Prime 20047 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (257, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p257 .nil)))) (by decide +kernel)
private theorem p1162727 : Nat.Prime 1162727 :=
  certified_prime (a:=5) (f:=[(2, 1), (29, 1), (20047, 1)]) (.cons p2 (.cons p29 (.cons p20047 .nil))) (by decide +kernel)
private theorem p8287918057 : Nat.Prime 8287918057 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 4), (11, 1), (1162727, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p1162727 .nil)))) (by decide +kernel)
private theorem row22758 : Covered 22758 22759 :=
  one (certified_pair (j:=22758) (d:=615) p8287916827 p8287918057 (by decide +kernel))
private theorem p3539 : Nat.Prime 3539 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (61, 1)]) (.cons p2 (.cons p29 (.cons p61 .nil))) (by decide +kernel)
private theorem p7079 : Nat.Prime 7079 :=
  certified_prime (a:=7) (f:=[(2, 1), (3539, 1)]) (.cons p2 (.cons p3539 .nil)) (by decide +kernel)
private theorem p8288645363 : Nat.Prime 8288645363 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (41, 1), (109, 1), (131, 1), (7079, 1)]) (.cons p2 (.cons p41 (.cons p109 (.cons p131 (.cons p7079 .nil))))) (by decide +kernel)
private theorem p22751 : Nat.Prime 22751 :=
  certified_prime (a:=21) (f:=[(2, 1), (5, 3), (7, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p4504699 : Nat.Prime 4504699 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (11, 1), (22751, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p22751 .nil)))) (by decide +kernel)
private theorem p8288646161 : Nat.Prime 8288646161 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (5, 1), (23, 1), (4504699, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p4504699 .nil)))) (by decide +kernel)
private theorem row22759 : Covered 22759 22760 :=
  one (certified_pair (j:=22759) (d:=399) p8288645363 p8288646161 (by decide +kernel))
private theorem p16087 : Nat.Prime 16087 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (383, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p383 .nil)))) (by decide +kernel)
private theorem p8289373709 : Nat.Prime 8289373709 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 2), (11, 1), (239, 1), (16087, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p239 (.cons p16087 .nil))))) (by decide +kernel)
private theorem p583841 : Nat.Prime 583841 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (41, 1), (89, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p89 .nil)))) (by decide +kernel)
private theorem p8289374519 : Nat.Prime 8289374519 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 1), (31, 1), (229, 1), (583841, 1)]) (.cons p2 (.cons p31 (.cons p229 (.cons p583841 .nil)))) (by decide +kernel)
private theorem row22760 : Covered 22760 22761 :=
  one (certified_pair (j:=22760) (d:=405) p8289373709 p8289374519 (by decide +kernel))
private theorem p715157 : Nat.Prime 715157 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (17, 1), (809, 1)]) (.cons p2 (.cons p13 (.cons p17 (.cons p809 .nil)))) (by decide +kernel)
private theorem p4290943 : Nat.Prime 4290943 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (715157, 1)]) (.cons p2 (.cons p3 (.cons p715157 .nil))) (by decide +kernel)
private theorem p8290101877 : Nat.Prime 8290101877 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (23, 1), (4290943, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 (.cons p4290943 .nil))))) (by decide +kernel)
private theorem p12671 : Nat.Prime 12671 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (7, 1), (181, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p181 .nil)))) (by decide +kernel)
private theorem p8290103119 : Nat.Prime 8290103119 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 1), (11, 1), (23, 1), (431, 1), (12671, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p23 (.cons p431 (.cons p12671 .nil)))))) (by decide +kernel)
private theorem row22761 : Covered 22761 22762 :=
  one (certified_pair (j:=22761) (d:=621) p8290101877 p8290103119 (by decide +kernel))
private theorem p769 : Nat.Prime 769 :=
  certified_prime (a:=11) (f:=[(2, 8), (3, 1)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p7019 : Nat.Prime 7019 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 2), (29, 1)]) (.cons p2 (.cons p11 (.cons p29 .nil))) (by decide +kernel)
private theorem p84229 : Nat.Prime 84229 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7019, 1)]) (.cons p2 (.cons p3 (.cons p7019 .nil))) (by decide +kernel)
private theorem p5390657 : Nat.Prime 5390657 :=
  certified_prime (a:=3) (f:=[(2, 6), (84229, 1)]) (.cons p2 (.cons p84229 .nil)) (by decide +kernel)
private theorem p8290830467 : Nat.Prime 8290830467 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (769, 1), (5390657, 1)]) (.cons p2 (.cons p769 (.cons p5390657 .nil))) (by decide +kernel)
private theorem p8290831361 : Nat.Prime 8290831361 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 10), (5, 1), (7, 3), (4721, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p4721 .nil)))) (by decide +kernel)
private theorem row22762 : Covered 22762 22763 :=
  one (certified_pair (j:=22762) (d:=447) p8290830467 p8290831361 (by decide +kernel))
private theorem p28387 : Nat.Prime 28387 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (19, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p83 .nil)))) (by decide +kernel)
private theorem p1217 : Nat.Prime 1217 :=
  certified_prime (a:=3) (f:=[(2, 6), (19, 1)]) (.cons p2 (.cons p19 .nil)) (by decide +kernel)
private theorem p29209 : Nat.Prime 29209 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (1217, 1)]) (.cons p2 (.cons p3 (.cons p1217 .nil))) (by decide +kernel)
private theorem p8291558831 : Nat.Prime 8291558831 :=
  certified_prime_with_fuel (fuel:=33) (a:=19) (f:=[(2, 1), (5, 1), (28387, 1), (29209, 1)]) (.cons p2 (.cons p5 (.cons p28387 (.cons p29209 .nil)))) (by decide +kernel)
private theorem p1327 : Nat.Prime 1327 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 .nil)))) (by decide +kernel)
private theorem p23887 : Nat.Prime 23887 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (1327, 1)]) (.cons p2 (.cons p3 (.cons p1327 .nil))) (by decide +kernel)
private theorem p8291559893 : Nat.Prime 8291559893 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 3), (11, 1), (23, 1), (23887, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p23 (.cons p23887 .nil))))) (by decide +kernel)
private theorem row22763 : Covered 22763 22764 :=
  one (certified_pair (j:=22763) (d:=531) p8291558831 p8291559893 (by decide +kernel))
private theorem p38390221 : Nat.Prime 38390221 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 3), (5, 1), (11, 1), (23, 1), (281, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p23 (.cons p281 .nil)))))) (by decide +kernel)
private theorem p8292287737 : Nat.Prime 8292287737 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 3), (38390221, 1)]) (.cons p2 (.cons p3 (.cons p38390221 .nil))) (by decide +kernel)
private theorem p1163 : Nat.Prime 1163 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (83, 1)]) (.cons p2 (.cons p7 (.cons p83 .nil))) (by decide +kernel)
private theorem p65129 : Nat.Prime 65129 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (1163, 1)]) (.cons p2 (.cons p7 (.cons p1163 .nil))) (by decide +kernel)
private theorem p130259 : Nat.Prime 130259 :=
  certified_prime (a:=2) (f:=[(2, 1), (65129, 1)]) (.cons p2 (.cons p65129 .nil)) (by decide +kernel)
private theorem p1382047991 : Nat.Prime 1382047991 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (1061, 1), (130259, 1)]) (.cons p2 (.cons p5 (.cons p1061 (.cons p130259 .nil)))) (by decide +kernel)
private theorem p8292287947 : Nat.Prime 8292287947 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (1382047991, 1)]) (.cons p2 (.cons p3 (.cons p1382047991 .nil))) (by decide +kernel)
private theorem row22764 : Covered 22764 22765 :=
  one (certified_pair (j:=22764) (d:=105) p8292287737 p8292287947 (by decide +kernel))
private theorem p1553 : Nat.Prime 1553 :=
  certified_prime (a:=3) (f:=[(2, 4), (97, 1)]) (.cons p2 (.cons p97 .nil)) (by decide +kernel)
private theorem p86969 : Nat.Prime 86969 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (1553, 1)]) (.cons p2 (.cons p7 (.cons p1553 .nil))) (by decide +kernel)
private theorem p133758323 : Nat.Prime 133758323 :=
  certified_prime (a:=2) (f:=[(2, 1), (769, 1), (86969, 1)]) (.cons p2 (.cons p769 (.cons p86969 .nil))) (by decide +kernel)
private theorem p8293016027 : Nat.Prime 8293016027 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (31, 1), (133758323, 1)]) (.cons p2 (.cons p31 (.cons p133758323 .nil))) (by decide +kernel)
private theorem p15948109 : Nat.Prime 15948109 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (11, 1), (17, 1), (23, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 (.cons p23 (.cons p103 .nil)))))) (by decide +kernel)
private theorem p8293016681 : Nat.Prime 8293016681 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (13, 1), (15948109, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p15948109 .nil)))) (by decide +kernel)
private theorem row22765 : Covered 22765 22766 :=
  one (certified_pair (j:=22765) (d:=327) p8293016027 p8293016681 (by decide +kernel))
private theorem p8293744577 : Nat.Prime 8293744577 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 6), (13, 1), (17, 1), (103, 1), (5693, 1)]) (.cons p2 (.cons p13 (.cons p17 (.cons p103 (.cons p5693 .nil))))) (by decide +kernel)
private theorem p870643 : Nat.Prime 870643 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (23, 1), (701, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p701 .nil)))) (by decide +kernel)
private theorem p8293745219 : Nat.Prime 8293745219 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (11, 1), (433, 1), (870643, 1)]) (.cons p2 (.cons p11 (.cons p433 (.cons p870643 .nil)))) (by decide +kernel)
private theorem row22766 : Covered 22766 22767 :=
  one (certified_pair (j:=22766) (d:=321) p8293744577 p8293745219 (by decide +kernel))
private theorem p198851 : Nat.Prime 198851 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (41, 1), (97, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p97 .nil)))) (by decide +kernel)
private theorem p31418459 : Nat.Prime 31418459 :=
  certified_prime (a:=2) (f:=[(2, 1), (79, 1), (198851, 1)]) (.cons p2 (.cons p79 (.cons p198851 .nil))) (by decide +kernel)
private theorem p8294473177 : Nat.Prime 8294473177 :=
  certified_prime_with_fuel (fuel:=33) (a:=15) (f:=[(2, 3), (3, 1), (11, 1), (31418459, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p31418459 .nil)))) (by decide +kernel)
private theorem p18427 : Nat.Prime 18427 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (37, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p83 .nil)))) (by decide +kernel)
private theorem p73709 : Nat.Prime 73709 :=
  certified_prime (a:=2) (f:=[(2, 2), (18427, 1)]) (.cons p2 (.cons p18427 .nil)) (by decide +kernel)
private theorem p8294473771 : Nat.Prime 8294473771 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (11, 2), (31, 1), (73709, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p31 (.cons p73709 .nil)))))) (by decide +kernel)
private theorem row22767 : Covered 22767 22768 :=
  one (certified_pair (j:=22767) (d:=297) p8294473177 p8294473771 (by decide +kernel))
private theorem p8295201851 : Nat.Prime 8295201851 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 1), (5, 2), (13, 1), (17, 1), (23, 1), (127, 1), (257, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p17 (.cons p23 (.cons p127 (.cons p257 .nil))))))) (by decide +kernel)
private theorem p8295202313 : Nat.Prime 8295202313 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (349, 1), (1187, 1), (2503, 1)]) (.cons p2 (.cons p349 (.cons p1187 (.cons p2503 .nil)))) (by decide +kernel)
private theorem row22768 : Covered 22768 22769 :=
  one (certified_pair (j:=22768) (d:=231) p8295201851 p8295202313 (by decide +kernel))
private theorem p8295929333 : Nat.Prime 8295929333 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (809, 1), (1433, 1), (1789, 1)]) (.cons p2 (.cons p809 (.cons p1433 (.cons p1789 .nil)))) (by decide +kernel)
private theorem p2068811 : Nat.Prime 2068811 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (443, 1), (467, 1)]) (.cons p2 (.cons p5 (.cons p443 (.cons p467 .nil)))) (by decide +kernel)
private theorem p8295932111 : Nat.Prime 8295932111 :=
  certified_prime_with_fuel (fuel:=33) (a:=19) (f:=[(2, 1), (5, 1), (401, 1), (2068811, 1)]) (.cons p2 (.cons p5 (.cons p401 (.cons p2068811 .nil)))) (by decide +kernel)
private theorem row22769 : Covered 22769 22770 :=
  one (certified_pair (j:=22769) (d:=1389) p8295929333 p8295932111 (by decide +kernel))
private theorem p45757 : Nat.Prime 45757 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (31, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p41 .nil)))) (by decide +kernel)
private theorem p1382776541 : Nat.Prime 1382776541 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (1511, 1), (45757, 1)]) (.cons p2 (.cons p5 (.cons p1511 (.cons p45757 .nil)))) (by decide +kernel)
private theorem p8296659247 : Nat.Prime 8296659247 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (1382776541, 1)]) (.cons p2 (.cons p3 (.cons p1382776541 .nil))) (by decide +kernel)
private theorem p272737 : Nat.Prime 272737 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 2), (947, 1)]) (.cons p2 (.cons p3 (.cons p947 .nil))) (by decide +kernel)
private theorem p8296659541 : Nat.Prime 8296659541 :=
  certified_prime_with_fuel (fuel:=33) (a:=19) (f:=[(2, 2), (3, 2), (5, 1), (13, 2), (272737, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p272737 .nil))))) (by decide +kernel)
private theorem row22770 : Covered 22770 22771 :=
  one (certified_pair (j:=22770) (d:=147) p8296659247 p8296659541 (by decide +kernel))
private theorem p159565129 : Nat.Prime 159565129 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (17, 1), (103, 1), (3797, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p103 (.cons p3797 .nil))))) (by decide +kernel)
private theorem p8297386709 : Nat.Prime 8297386709 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (13, 1), (159565129, 1)]) (.cons p2 (.cons p13 (.cons p159565129 .nil))) (by decide +kernel)
private theorem p1229 : Nat.Prime 1229 :=
  certified_prime (a:=2) (f:=[(2, 2), (307, 1)]) (.cons p2 (.cons p307 .nil)) (by decide +kernel)
private theorem p3375667 : Nat.Prime 3375667 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (73, 1), (367, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p73 (.cons p367 .nil))))) (by decide +kernel)
private theorem p8297389487 : Nat.Prime 8297389487 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (1229, 1), (3375667, 1)]) (.cons p2 (.cons p1229 (.cons p3375667 .nil))) (by decide +kernel)
private theorem row22771 : Covered 22771 22772 :=
  one (certified_pair (j:=22771) (d:=1389) p8297386709 p8297389487 (by decide +kernel))
private theorem p7589 : Nat.Prime 7589 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (271, 1)]) (.cons p2 (.cons p7 (.cons p271 .nil))) (by decide +kernel)
private theorem p12385249 : Nat.Prime 12385249 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 1), (17, 1), (7589, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p7589 .nil)))) (by decide +kernel)
private theorem p8298116831 : Nat.Prime 8298116831 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (67, 1), (12385249, 1)]) (.cons p2 (.cons p5 (.cons p67 (.cons p12385249 .nil)))) (by decide +kernel)
private theorem p1231 : Nat.Prime 1231 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 .nil)))) (by decide +kernel)
private theorem p8298116837 : Nat.Prime 8298116837 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (37, 2), (1231, 2)]) (.cons p2 (.cons p37 (.cons p1231 .nil))) (by decide +kernel)
private theorem row22772 : Covered 22772 22773 :=
  one (certified_pair (j:=22772) (d:=3) p8298116831 p8298116837 (by decide +kernel))
private theorem p8298845461 : Nat.Prime 8298845461 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 2), (5, 1), (17, 1), (19, 1), (47, 1), (3037, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p19 (.cons p47 (.cons p3037 .nil))))))) (by decide +kernel)
private theorem p8298845743 : Nat.Prime 8298845743 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (11, 2), (47, 1), (107, 1), (2273, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p47 (.cons p107 (.cons p2273 .nil)))))) (by decide +kernel)
private theorem row22773 : Covered 22773 22774 :=
  one (certified_pair (j:=22773) (d:=141) p8298845461 p8298845743 (by decide +kernel))
private theorem p8299573727 : Nat.Prime 8299573727 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (449, 1), (1367, 1), (6761, 1)]) (.cons p2 (.cons p449 (.cons p1367 (.cons p6761 .nil)))) (by decide +kernel)
private theorem p2221 : Nat.Prime 2221 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 .nil)))) (by decide +kernel)
private theorem p93283 : Nat.Prime 93283 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (2221, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p2221 .nil)))) (by decide +kernel)
private theorem p8299575077 : Nat.Prime 8299575077 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (13, 1), (29, 1), (59, 1), (93283, 1)]) (.cons p2 (.cons p13 (.cons p29 (.cons p59 (.cons p93283 .nil))))) (by decide +kernel)
private theorem row22774 : Covered 22774 22775 :=
  one (certified_pair (j:=22774) (d:=675) p8299573727 p8299575077 (by decide +kernel))
private theorem p2749 : Nat.Prime 2749 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (229, 1)]) (.cons p2 (.cons p3 (.cons p229 .nil))) (by decide +kernel)
private theorem p27449 : Nat.Prime 27449 :=
  certified_prime (a:=3) (f:=[(2, 3), (47, 1), (73, 1)]) (.cons p2 (.cons p47 (.cons p73 .nil))) (by decide +kernel)
private theorem p8300303111 : Nat.Prime 8300303111 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (11, 1), (2749, 1), (27449, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p2749 (.cons p27449 .nil))))) (by decide +kernel)
private theorem p20939 : Nat.Prime 20939 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 2), (29, 1)]) (.cons p2 (.cons p19 (.cons p29 .nil))) (by decide +kernel)
private theorem p8300303357 : Nat.Prime 8300303357 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (113, 1), (877, 1), (20939, 1)]) (.cons p2 (.cons p113 (.cons p877 (.cons p20939 .nil)))) (by decide +kernel)
private theorem row22775 : Covered 22775 22776 :=
  one (certified_pair (j:=22775) (d:=123) p8300303111 p8300303357 (by decide +kernel))
private theorem p9769 : Nat.Prime 9769 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (11, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p37 .nil)))) (by decide +kernel)
private theorem p106423487 : Nat.Prime 106423487 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (419, 1), (9769, 1)]) (.cons p2 (.cons p13 (.cons p419 (.cons p9769 .nil)))) (by decide +kernel)
private theorem p8301031987 : Nat.Prime 8301031987 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (106423487, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p106423487 .nil)))) (by decide +kernel)
private theorem p1901 : Nat.Prime 1901 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (19, 1)]) (.cons p2 (.cons p5 (.cons p19 .nil))) (by decide +kernel)
private theorem p433429 : Nat.Prime 433429 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (19, 1), (1901, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p1901 .nil)))) (by decide +kernel)
private theorem p8301032209 : Nat.Prime 8301032209 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 4), (3, 2), (7, 1), (19, 1), (433429, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p433429 .nil))))) (by decide +kernel)
private theorem row22776 : Covered 22776 22777 :=
  one (certified_pair (j:=22776) (d:=111) p8301031987 p8301032209 (by decide +kernel))
private theorem p1427 : Nat.Prime 1427 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (31, 1)]) (.cons p2 (.cons p23 (.cons p31 .nil))) (by decide +kernel)
private theorem p362459 : Nat.Prime 362459 :=
  certified_prime (a:=2) (f:=[(2, 1), (127, 1), (1427, 1)]) (.cons p2 (.cons p127 (.cons p1427 .nil))) (by decide +kernel)
private theorem p8301760937 : Nat.Prime 8301760937 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (7, 1), (409, 1), (362459, 1)]) (.cons p2 (.cons p7 (.cons p409 (.cons p362459 .nil)))) (by decide +kernel)
private theorem p99961 : Nat.Prime 99961 :=
  certified_prime (a:=31) (f:=[(2, 3), (3, 1), (5, 1), (7, 2), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p17 .nil))))) (by decide +kernel)
private theorem p8301761051 : Nat.Prime 8301761051 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 2), (11, 1), (151, 1), (99961, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p151 (.cons p99961 .nil))))) (by decide +kernel)
private theorem row22777 : Covered 22777 22778 :=
  one (certified_pair (j:=22777) (d:=57) p8301760937 p8301761051 (by decide +kernel))
private theorem p1459 : Nat.Prime 1459 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 6)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p393931 : Nat.Prime 393931 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (5, 1), (1459, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1459 .nil)))) (by decide +kernel)
private theorem p8302489757 : Nat.Prime 8302489757 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 1), (479, 1), (393931, 1)]) (.cons p2 (.cons p11 (.cons p479 (.cons p393931 .nil)))) (by decide +kernel)
private theorem p5347 : Nat.Prime 5347 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 5), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p8302490087 : Nat.Prime 8302490087 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (11, 1), (163, 1), (433, 1), (5347, 1)]) (.cons p2 (.cons p11 (.cons p163 (.cons p433 (.cons p5347 .nil))))) (by decide +kernel)
private theorem row22778 : Covered 22778 22779 :=
  one (certified_pair (j:=22778) (d:=165) p8302489757 p8302490087 (by decide +kernel))
private theorem p8089 : Nat.Prime 8089 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 1), (337, 1)]) (.cons p2 (.cons p3 (.cons p337 .nil))) (by decide +kernel)
private theorem p566231 : Nat.Prime 566231 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (8089, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p8089 .nil)))) (by decide +kernel)
private theorem p1132463 : Nat.Prime 1132463 :=
  certified_prime (a:=5) (f:=[(2, 1), (566231, 1)]) (.cons p2 (.cons p566231 .nil)) (by decide +kernel)
private theorem p8303218717 : Nat.Prime 8303218717 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 1), (13, 1), (47, 1), (1132463, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p47 (.cons p1132463 .nil))))) (by decide +kernel)
private theorem p4311121 : Nat.Prime 4311121 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 1), (11, 1), (23, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p23 (.cons p71 .nil)))))) (by decide +kernel)
private theorem p8303219047 : Nat.Prime 8303219047 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (107, 1), (4311121, 1)]) (.cons p2 (.cons p3 (.cons p107 (.cons p4311121 .nil)))) (by decide +kernel)
private theorem row22779 : Covered 22779 22780 :=
  one (certified_pair (j:=22779) (d:=165) p8303218717 p8303219047 (by decide +kernel))
private theorem p2543 : Nat.Prime 2543 :=
  certified_prime (a:=5) (f:=[(2, 1), (31, 1), (41, 1)]) (.cons p2 (.cons p31 (.cons p41 .nil))) (by decide +kernel)
private theorem p15259 : Nat.Prime 15259 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (2543, 1)]) (.cons p2 (.cons p3 (.cons p2543 .nil))) (by decide +kernel)
private theorem p830394781 : Nat.Prime 830394781 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (907, 1), (15259, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p907 (.cons p15259 .nil))))) (by decide +kernel)
private theorem p8303947811 : Nat.Prime 8303947811 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (830394781, 1)]) (.cons p2 (.cons p5 (.cons p830394781 .nil))) (by decide +kernel)
private theorem p8303947937 : Nat.Prime 8303947937 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (331, 1), (571, 1), (1373, 1)]) (.cons p2 (.cons p331 (.cons p571 (.cons p1373 .nil)))) (by decide +kernel)
private theorem row22780 : Covered 22780 22781 :=
  one (certified_pair (j:=22780) (d:=63) p8303947811 p8303947937 (by decide +kernel))
private theorem p68071121 : Nat.Prime 68071121 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (13, 1), (29, 1), (37, 1), (61, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p29 (.cons p37 (.cons p61 .nil)))))) (by decide +kernel)
private theorem p8304676763 : Nat.Prime 8304676763 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (61, 1), (68071121, 1)]) (.cons p2 (.cons p61 (.cons p68071121 .nil))) (by decide +kernel)
private theorem p513649 : Nat.Prime 513649 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 3), (29, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p41 .nil)))) (by decide +kernel)
private theorem p8304677033 : Nat.Prime 8304677033 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (43, 1), (47, 1), (513649, 1)]) (.cons p2 (.cons p43 (.cons p47 (.cons p513649 .nil)))) (by decide +kernel)
private theorem row22781 : Covered 22781 22782 :=
  one (certified_pair (j:=22781) (d:=135) p8304676763 p8304677033 (by decide +kernel))
private theorem p853 : Nat.Prime 853 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p71 .nil))) (by decide +kernel)
private theorem p3413 : Nat.Prime 3413 :=
  certified_prime (a:=2) (f:=[(2, 2), (853, 1)]) (.cons p2 (.cons p853 .nil)) (by decide +kernel)
private theorem p405577 : Nat.Prime 405577 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (43, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p131 .nil)))) (by decide +kernel)
private theorem p8305405807 : Nat.Prime 8305405807 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 1), (3413, 1), (405577, 1)]) (.cons p2 (.cons p3 (.cons p3413 (.cons p405577 .nil)))) (by decide +kernel)
private theorem p542837 : Nat.Prime 542837 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (19387, 1)]) (.cons p2 (.cons p7 (.cons p19387 .nil))) (by decide +kernel)
private theorem p8305406101 : Nat.Prime 8305406101 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 2), (5, 2), (17, 1), (542837, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p542837 .nil))))) (by decide +kernel)
private theorem row22782 : Covered 22782 22783 :=
  one (certified_pair (j:=22782) (d:=147) p8305405807 p8305406101 (by decide +kernel))
private theorem p8306134583 : Nat.Prime 8306134583 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (19, 1), (107, 1), (1187, 1), (1721, 1)]) (.cons p2 (.cons p19 (.cons p107 (.cons p1187 (.cons p1721 .nil))))) (by decide +kernel)
private theorem p638933 : Nat.Prime 638933 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (19, 1), (1201, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p1201 .nil)))) (by decide +kernel)
private theorem p1277867 : Nat.Prime 1277867 :=
  certified_prime (a:=2) (f:=[(2, 1), (638933, 1)]) (.cons p2 (.cons p638933 .nil)) (by decide +kernel)
private theorem p8306135501 : Nat.Prime 8306135501 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (5, 3), (13, 1), (1277867, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p1277867 .nil)))) (by decide +kernel)
private theorem row22783 : Covered 22783 22784 :=
  one (certified_pair (j:=22783) (d:=459) p8306134583 p8306135501 (by decide +kernel))
private theorem p1072961 : Nat.Prime 1072961 :=
  certified_prime (a:=6) (f:=[(2, 6), (5, 1), (7, 1), (479, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p479 .nil)))) (by decide +kernel)
private theorem p8306864063 : Nat.Prime 8306864063 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 2), (79, 1), (1072961, 1)]) (.cons p2 (.cons p7 (.cons p79 (.cons p1072961 .nil)))) (by decide +kernel)
private theorem p30853 : Nat.Prime 30853 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (857, 1)]) (.cons p2 (.cons p3 (.cons p857 .nil))) (by decide +kernel)
private theorem p3270419 : Nat.Prime 3270419 :=
  certified_prime (a:=6) (f:=[(2, 1), (53, 1), (30853, 1)]) (.cons p2 (.cons p53 (.cons p30853 .nil))) (by decide +kernel)
private theorem p8306864261 : Nat.Prime 8306864261 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (127, 1), (3270419, 1)]) (.cons p2 (.cons p5 (.cons p127 (.cons p3270419 .nil)))) (by decide +kernel)
private theorem row22784 : Covered 22784 22785 :=
  one (certified_pair (j:=22784) (d:=99) p8306864063 p8306864261 (by decide +kernel))
private theorem p15193 : Nat.Prime 15193 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (211, 1)]) (.cons p2 (.cons p3 (.cons p211 .nil))) (by decide +kernel)
private theorem p1384598863 : Nat.Prime 1384598863 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (61, 1), (83, 1), (15193, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p83 (.cons p15193 .nil))))) (by decide +kernel)
private theorem p8307593179 : Nat.Prime 8307593179 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (1384598863, 1)]) (.cons p2 (.cons p3 (.cons p1384598863 .nil))) (by decide +kernel)
private theorem p10729 : Nat.Prime 10729 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (149, 1)]) (.cons p2 (.cons p3 (.cons p149 .nil))) (by decide +kernel)
private theorem p8307593449 : Nat.Prime 8307593449 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 3), (3, 1), (7, 1), (11, 1), (419, 1), (10729, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p419 (.cons p10729 .nil)))))) (by decide +kernel)
private theorem row22785 : Covered 22785 22786 :=
  one (certified_pair (j:=22785) (d:=135) p8307593179 p8307593449 (by decide +kernel))
private theorem p517717 : Nat.Prime 517717 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (73, 1), (197, 1)]) (.cons p2 (.cons p3 (.cons p73 (.cons p197 .nil)))) (by decide +kernel)
private theorem p8308322417 : Nat.Prime 8308322417 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (17, 1), (59, 1), (517717, 1)]) (.cons p2 (.cons p17 (.cons p59 (.cons p517717 .nil)))) (by decide +kernel)
private theorem p4019 : Nat.Prime 4019 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (41, 1)]) (.cons p2 (.cons p7 (.cons p41 .nil))) (by decide +kernel)
private theorem p8039 : Nat.Prime 8039 :=
  certified_prime (a:=11) (f:=[(2, 1), (4019, 1)]) (.cons p2 (.cons p4019 .nil)) (by decide +kernel)
private theorem p8308322579 : Nat.Prime 8308322579 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (29, 1), (103, 1), (173, 1), (8039, 1)]) (.cons p2 (.cons p29 (.cons p103 (.cons p173 (.cons p8039 .nil))))) (by decide +kernel)
private theorem row22786 : Covered 22786 22787 :=
  one (certified_pair (j:=22786) (d:=81) p8308322417 p8308322579 (by decide +kernel))
private theorem p1999 : Nat.Prime 1999 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (37, 1)]) (.cons p2 (.cons p3 (.cons p37 .nil))) (by decide +kernel)
private theorem p33521 : Nat.Prime 33521 :=
  certified_prime (a:=6) (f:=[(2, 4), (5, 1), (419, 1)]) (.cons p2 (.cons p5 (.cons p419 .nil))) (by decide +kernel)
private theorem p134016959 : Nat.Prime 134016959 :=
  certified_prime (a:=13) (f:=[(2, 1), (1999, 1), (33521, 1)]) (.cons p2 (.cons p1999 (.cons p33521 .nil))) (by decide +kernel)
private theorem p8309051459 : Nat.Prime 8309051459 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (31, 1), (134016959, 1)]) (.cons p2 (.cons p31 (.cons p134016959 .nil))) (by decide +kernel)
private theorem p1429 : Nat.Prime 1429 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p12979 : Nat.Prime 12979 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p103 .nil)))) (by decide +kernel)
private theorem p8309051969 : Nat.Prime 8309051969 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 6), (7, 1), (1429, 1), (12979, 1)]) (.cons p2 (.cons p7 (.cons p1429 (.cons p12979 .nil)))) (by decide +kernel)
private theorem row22787 : Covered 22787 22788 :=
  one (certified_pair (j:=22787) (d:=255) p8309051459 p8309051969 (by decide +kernel))
private theorem p2531 : Nat.Prime 2531 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p23 .nil)))) (by decide +kernel)
private theorem p7289281 : Nat.Prime 7289281 :=
  certified_prime (a:=14) (f:=[(2, 6), (3, 2), (5, 1), (2531, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2531 .nil)))) (by decide +kernel)
private theorem p8309780341 : Nat.Prime 8309780341 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (19, 1), (7289281, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p7289281 .nil))))) (by decide +kernel)
private theorem p1097 : Nat.Prime 1097 :=
  certified_prime (a:=3) (f:=[(2, 3), (137, 1)]) (.cons p2 (.cons p137 .nil)) (by decide +kernel)
private theorem p1801 : Nat.Prime 1801 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p8309781583 : Nat.Prime 8309781583 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 1), (701, 1), (1097, 1), (1801, 1)]) (.cons p2 (.cons p3 (.cons p701 (.cons p1097 (.cons p1801 .nil))))) (by decide +kernel)
private theorem row22788 : Covered 22788 22789 :=
  one (certified_pair (j:=22788) (d:=621) p8309780341 p8309781583 (by decide +kernel))
private theorem p35281 : Nat.Prime 35281 :=
  certified_prime (a:=23) (f:=[(2, 4), (3, 2), (5, 1), (7, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p8310510113 : Nat.Prime 8310510113 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (17, 1), (433, 1), (35281, 1)]) (.cons p2 (.cons p17 (.cons p433 (.cons p35281 .nil)))) (by decide +kernel)
private theorem p739369 : Nat.Prime 739369 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 4), (7, 1), (163, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p163 .nil)))) (by decide +kernel)
private theorem p2957477 : Nat.Prime 2957477 :=
  certified_prime (a:=2) (f:=[(2, 2), (739369, 1)]) (.cons p2 (.cons p739369 .nil)) (by decide +kernel)
private theorem p8310510371 : Nat.Prime 8310510371 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (281, 1), (2957477, 1)]) (.cons p2 (.cons p5 (.cons p281 (.cons p2957477 .nil)))) (by decide +kernel)
private theorem row22789 : Covered 22789 22790 :=
  one (certified_pair (j:=22789) (d:=129) p8310510113 p8310510371 (by decide +kernel))
private theorem p5309 : Nat.Prime 5309 :=
  certified_prime (a:=2) (f:=[(2, 2), (1327, 1)]) (.cons p2 (.cons p1327 .nil)) (by decide +kernel)
private theorem p166224791 : Nat.Prime 166224791 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (31, 1), (101, 1), (5309, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p101 (.cons p5309 .nil))))) (by decide +kernel)
private theorem p8311239551 : Nat.Prime 8311239551 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 1), (5, 2), (166224791, 1)]) (.cons p2 (.cons p5 (.cons p166224791 .nil))) (by decide +kernel)
private theorem p8311239557 : Nat.Prime 8311239557 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (79, 2), (577, 2)]) (.cons p2 (.cons p79 (.cons p577 .nil))) (by decide +kernel)
private theorem row22790 : Covered 22790 22791 :=
  one (certified_pair (j:=22790) (d:=3) p8311239551 p8311239557 (by decide +kernel))
private theorem p709 : Nat.Prime 709 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p59 .nil))) (by decide +kernel)
private theorem p1385327863 : Nat.Prime 1385327863 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (73, 1), (709, 1), (1487, 1)]) (.cons p2 (.cons p3 (.cons p73 (.cons p709 (.cons p1487 .nil))))) (by decide +kernel)
private theorem p8311967179 : Nat.Prime 8311967179 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (1385327863, 1)]) (.cons p2 (.cons p3 (.cons p1385327863 .nil))) (by decide +kernel)
private theorem p8311970617 : Nat.Prime 8311970617 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 3), (3, 1), (17, 3), (157, 1), (449, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p157 (.cons p449 .nil))))) (by decide +kernel)
private theorem row22791 : Covered 22791 22792 :=
  one (certified_pair (j:=22791) (d:=1719) p8311967179 p8311970617 (by decide +kernel))
private theorem p2835163 : Nat.Prime 2835163 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (11, 1), (37, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p37 (.cons p43 .nil))))) (by decide +kernel)
private theorem p8312697917 : Nat.Prime 8312697917 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (733, 1), (2835163, 1)]) (.cons p2 (.cons p733 (.cons p2835163 .nil))) (by decide +kernel)
private theorem p290959 : Nat.Prime 290959 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (71, 1), (683, 1)]) (.cons p2 (.cons p3 (.cons p71 (.cons p683 .nil)))) (by decide +kernel)
private theorem p8312698631 : Nat.Prime 8312698631 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 1), (5, 1), (2857, 1), (290959, 1)]) (.cons p2 (.cons p5 (.cons p2857 (.cons p290959 .nil)))) (by decide +kernel)
private theorem row22792 : Covered 22792 22793 :=
  one (certified_pair (j:=22792) (d:=357) p8312697917 p8312698631 (by decide +kernel))
private theorem p4156713713 : Nat.Prime 4156713713 :=
  certified_prime (a:=3) (f:=[(2, 4), (137, 1), (827, 1), (2293, 1)]) (.cons p2 (.cons p137 (.cons p827 (.cons p2293 .nil)))) (by decide +kernel)
private theorem p8313427427 : Nat.Prime 8313427427 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (4156713713, 1)]) (.cons p2 (.cons p4156713713 .nil)) (by decide +kernel)
private theorem p1747 : Nat.Prime 1747 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (97, 1)]) (.cons p2 (.cons p3 (.cons p97 .nil))) (by decide +kernel)
private theorem p8313427937 : Nat.Prime 8313427937 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (11, 2), (1229, 1), (1747, 1)]) (.cons p2 (.cons p11 (.cons p1229 (.cons p1747 .nil)))) (by decide +kernel)
private theorem row22793 : Covered 22793 22794 :=
  one (certified_pair (j:=22793) (d:=255) p8313427427 p8313427937 (by decide +kernel))
private theorem p61751 : Nat.Prime 61751 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 3), (13, 1), (19, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p19 .nil)))) (by decide +kernel)
private theorem p4075567 : Nat.Prime 4075567 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (61751, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p61751 .nil)))) (by decide +kernel)
private theorem p8314156681 : Nat.Prime 8314156681 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (17, 1), (4075567, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p4075567 .nil))))) (by decide +kernel)
private theorem p3853 : Nat.Prime 3853 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (107, 1)]) (.cons p2 (.cons p3 (.cons p107 .nil))) (by decide +kernel)
private theorem p230948821 : Nat.Prime 230948821 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 4), (5, 1), (37, 1), (3853, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 (.cons p3853 .nil))))) (by decide +kernel)
private theorem p1385692927 : Nat.Prime 1385692927 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (230948821, 1)]) (.cons p2 (.cons p3 (.cons p230948821 .nil))) (by decide +kernel)
private theorem p8314157563 : Nat.Prime 8314157563 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (1385692927, 1)]) (.cons p2 (.cons p3 (.cons p1385692927 .nil))) (by decide +kernel)
private theorem row22794 : Covered 22794 22795 :=
  one (certified_pair (j:=22794) (d:=441) p8314156681 p8314157563 (by decide +kernel))
private theorem p1741 : Nat.Prime 1741 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 .nil)))) (by decide +kernel)
private theorem p240259 : Nat.Prime 240259 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 1), (1741, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p1741 .nil)))) (by decide +kernel)
private theorem p2883109 : Nat.Prime 2883109 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (240259, 1)]) (.cons p2 (.cons p3 (.cons p240259 .nil))) (by decide +kernel)
private theorem p8314886357 : Nat.Prime 8314886357 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (103, 1), (2883109, 1)]) (.cons p2 (.cons p7 (.cons p103 (.cons p2883109 .nil)))) (by decide +kernel)
private theorem p11177 : Nat.Prime 11177 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (127, 1)]) (.cons p2 (.cons p11 (.cons p127 .nil))) (by decide +kernel)
private theorem p89417 : Nat.Prime 89417 :=
  certified_prime (a:=3) (f:=[(2, 3), (11177, 1)]) (.cons p2 (.cons p11177 .nil)) (by decide +kernel)
private theorem p8314886831 : Nat.Prime 8314886831 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (5, 1), (17, 1), (547, 1), (89417, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p547 (.cons p89417 .nil))))) (by decide +kernel)
private theorem row22795 : Covered 22795 22796 :=
  one (certified_pair (j:=22795) (d:=237) p8314886357 p8314886831 (by decide +kernel))
private theorem p8315615687 : Nat.Prime 8315615687 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (331, 1), (709, 1), (2531, 1)]) (.cons p2 (.cons p7 (.cons p331 (.cons p709 (.cons p2531 .nil))))) (by decide +kernel)
private theorem p13767577 : Nat.Prime 13767577 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (29, 1), (131, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p131 (.cons p151 .nil))))) (by decide +kernel)
private theorem p8315616509 : Nat.Prime 8315616509 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (151, 1), (13767577, 1)]) (.cons p2 (.cons p151 (.cons p13767577 .nil))) (by decide +kernel)
private theorem row22796 : Covered 22796 22797 :=
  one (certified_pair (j:=22796) (d:=411) p8315615687 p8315616509 (by decide +kernel))
private theorem p13901 : Nat.Prime 13901 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (139, 1)]) (.cons p2 (.cons p5 (.cons p139 .nil))) (by decide +kernel)
private theorem p83407 : Nat.Prime 83407 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (13901, 1)]) (.cons p2 (.cons p3 (.cons p13901 .nil))) (by decide +kernel)
private theorem p8316345157 : Nat.Prime 8316345157 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (1187, 1), (83407, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1187 (.cons p83407 .nil))))) (by decide +kernel)
private theorem p397721 : Nat.Prime 397721 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (61, 1), (163, 1)]) (.cons p2 (.cons p5 (.cons p61 (.cons p163 .nil)))) (by decide +kernel)
private theorem p8316346111 : Nat.Prime 8316346111 :=
  certified_prime_with_fuel (fuel:=33) (a:=12) (f:=[(2, 1), (3, 1), (5, 1), (17, 1), (41, 1), (397721, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p41 (.cons p397721 .nil)))))) (by decide +kernel)
private theorem row22797 : Covered 22797 22798 :=
  one (certified_pair (j:=22797) (d:=477) p8316345157 p8316346111 (by decide +kernel))
private theorem p953 : Nat.Prime 953 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (17, 1)]) (.cons p2 (.cons p7 (.cons p17 .nil))) (by decide +kernel)
private theorem p64171 : Nat.Prime 64171 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (5, 1), (23, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p31 .nil))))) (by decide +kernel)
private theorem p122309927 : Nat.Prime 122309927 :=
  certified_prime (a:=5) (f:=[(2, 1), (953, 1), (64171, 1)]) (.cons p2 (.cons p953 (.cons p64171 .nil))) (by decide +kernel)
private theorem p8317075037 : Nat.Prime 8317075037 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (17, 1), (122309927, 1)]) (.cons p2 (.cons p17 (.cons p122309927 .nil))) (by decide +kernel)
private theorem p402881 : Nat.Prime 402881 :=
  certified_prime (a:=11) (f:=[(2, 6), (5, 1), (1259, 1)]) (.cons p2 (.cons p5 (.cons p1259 .nil))) (by decide +kernel)
private theorem p4158537683 : Nat.Prime 4158537683 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (397, 1), (402881, 1)]) (.cons p2 (.cons p13 (.cons p397 (.cons p402881 .nil)))) (by decide +kernel)
private theorem p8317075367 : Nat.Prime 8317075367 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (4158537683, 1)]) (.cons p2 (.cons p4158537683 .nil)) (by decide +kernel)
private theorem row22798 : Covered 22798 22799 :=
  one (certified_pair (j:=22798) (d:=165) p8317075037 p8317075367 (by decide +kernel))
private theorem p5209 : Nat.Prime 5209 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 1), (7, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 .nil)))) (by decide +kernel)
private theorem p823 : Nat.Prime 823 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p137 .nil))) (by decide +kernel)
private theorem p8231 : Nat.Prime 8231 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (823, 1)]) (.cons p2 (.cons p5 (.cons p823 .nil))) (by decide +kernel)
private theorem p8317804127 : Nat.Prime 8317804127 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (97, 1), (5209, 1), (8231, 1)]) (.cons p2 (.cons p97 (.cons p5209 (.cons p8231 .nil)))) (by decide +kernel)
private theorem p2791 : Nat.Prime 2791 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 .nil)))) (by decide +kernel)
private theorem p28881269 : Nat.Prime 28881269 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (199, 1), (2791, 1)]) (.cons p2 (.cons p13 (.cons p199 (.cons p2791 .nil)))) (by decide +kernel)
private theorem p2079451369 : Nat.Prime 2079451369 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (28881269, 1)]) (.cons p2 (.cons p3 (.cons p28881269 .nil))) (by decide +kernel)
private theorem p8317805477 : Nat.Prime 8317805477 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (2079451369, 1)]) (.cons p2 (.cons p2079451369 .nil)) (by decide +kernel)
private theorem row22799 : Covered 22799 22800 :=
  one (certified_pair (j:=22799) (d:=675) p8317804127 p8317805477 (by decide +kernel))
private theorem p2534593 : Nat.Prime 2534593 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1), (43, 1), (307, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p307 .nil)))) (by decide +kernel)
private theorem p8318534227 : Nat.Prime 8318534227 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (547, 1), (2534593, 1)]) (.cons p2 (.cons p3 (.cons p547 (.cons p2534593 .nil)))) (by decide +kernel)
private theorem p2666197 : Nat.Prime 2666197 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 5), (13, 1), (211, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p211 .nil)))) (by decide +kernel)
private theorem p8318534641 : Nat.Prime 8318534641 :=
  certified_prime_with_fuel (fuel:=33) (a:=22) (f:=[(2, 4), (3, 1), (5, 1), (13, 1), (2666197, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p2666197 .nil))))) (by decide +kernel)
private theorem row22800 : Covered 22800 22801 :=
  one (certified_pair (j:=22800) (d:=207) p8318534227 p8318534641 (by decide +kernel))
private theorem p1663 : Nat.Prime 1663 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (277, 1)]) (.cons p2 (.cons p3 (.cons p277 .nil))) (by decide +kernel)
private theorem p8319263933 : Nat.Prime 8319263933 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (53, 1), (1663, 1), (3371, 1)]) (.cons p2 (.cons p7 (.cons p53 (.cons p1663 (.cons p3371 .nil))))) (by decide +kernel)
private theorem p244684243 : Nat.Prime 244684243 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (11, 1), (19, 1), (193, 1), (337, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p19 (.cons p193 (.cons p337 .nil)))))) (by decide +kernel)
private theorem p8319264263 : Nat.Prime 8319264263 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (17, 1), (244684243, 1)]) (.cons p2 (.cons p17 (.cons p244684243 .nil))) (by decide +kernel)
private theorem row22801 : Covered 22801 22802 :=
  one (certified_pair (j:=22801) (d:=165) p8319263933 p8319264263 (by decide +kernel))
private theorem p16519 : Nat.Prime 16519 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (2753, 1)]) (.cons p2 (.cons p3 (.cons p2753 .nil))) (by decide +kernel)
private theorem p1399 : Nat.Prime 1399 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 1), (233, 1)]) (.cons p2 (.cons p3 (.cons p233 .nil))) (by decide +kernel)
private theorem p25183 : Nat.Prime 25183 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (1399, 1)]) (.cons p2 (.cons p3 (.cons p1399 .nil))) (by decide +kernel)
private theorem p251831 : Nat.Prime 251831 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (25183, 1)]) (.cons p2 (.cons p5 (.cons p25183 .nil))) (by decide +kernel)
private theorem p8319992579 : Nat.Prime 8319992579 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (16519, 1), (251831, 1)]) (.cons p2 (.cons p16519 (.cons p251831 .nil))) (by decide +kernel)
private theorem p1237 : Nat.Prime 1237 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p103 .nil))) (by decide +kernel)
private theorem p116279 : Nat.Prime 116279 :=
  certified_prime (a:=7) (f:=[(2, 1), (47, 1), (1237, 1)]) (.cons p2 (.cons p47 (.cons p1237 .nil))) (by decide +kernel)
private theorem p8319995009 : Nat.Prime 8319995009 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 7), (13, 1), (43, 1), (116279, 1)]) (.cons p2 (.cons p13 (.cons p43 (.cons p116279 .nil)))) (by decide +kernel)
private theorem row22802 : Covered 22802 22803 :=
  one (certified_pair (j:=22802) (d:=1215) p8319992579 p8319995009 (by decide +kernel))
private theorem p24571 : Nat.Prime 24571 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 3), (5, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 .nil))))) (by decide +kernel)
private theorem p8320723441 : Nat.Prime 8320723441 :=
  certified_prime_with_fuel (fuel:=33) (a:=22) (f:=[(2, 4), (3, 1), (5, 1), (17, 1), (83, 1), (24571, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p83 (.cons p24571 .nil)))))) (by decide +kernel)
private theorem p51043 : Nat.Prime 51043 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (47, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p181 .nil)))) (by decide +kernel)
private theorem p8320723603 : Nat.Prime 8320723603 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (101, 1), (269, 1), (51043, 1)]) (.cons p2 (.cons p3 (.cons p101 (.cons p269 (.cons p51043 .nil))))) (by decide +kernel)
private theorem row22803 : Covered 22803 22804 :=
  one (certified_pair (j:=22803) (d:=81) p8320723441 p8320723603 (by decide +kernel))
private theorem p12383113 : Nat.Prime 12383113 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (7, 1), (73709, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p73709 .nil)))) (by decide +kernel)
private theorem p49532453 : Nat.Prime 49532453 :=
  certified_prime (a:=2) (f:=[(2, 2), (12383113, 1)]) (.cons p2 (.cons p12383113 .nil)) (by decide +kernel)
private theorem p297194719 : Nat.Prime 297194719 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (49532453, 1)]) (.cons p2 (.cons p3 (.cons p49532453 .nil))) (by decide +kernel)
private theorem p8321452133 : Nat.Prime 8321452133 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (7, 1), (297194719, 1)]) (.cons p2 (.cons p7 (.cons p297194719 .nil))) (by decide +kernel)
private theorem p9929 : Nat.Prime 9929 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (73, 1)]) (.cons p2 (.cons p17 (.cons p73 .nil))) (by decide +kernel)
private theorem p79433 : Nat.Prime 79433 :=
  certified_prime (a:=3) (f:=[(2, 3), (9929, 1)]) (.cons p2 (.cons p9929 .nil)) (by decide +kernel)
private theorem p158867 : Nat.Prime 158867 :=
  certified_prime (a:=2) (f:=[(2, 1), (79433, 1)]) (.cons p2 (.cons p79433 .nil)) (by decide +kernel)
private theorem p8578819 : Nat.Prime 8578819 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 3), (158867, 1)]) (.cons p2 (.cons p3 (.cons p158867 .nil))) (by decide +kernel)
private theorem p8321454431 : Nat.Prime 8321454431 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (5, 1), (97, 1), (8578819, 1)]) (.cons p2 (.cons p5 (.cons p97 (.cons p8578819 .nil)))) (by decide +kernel)
private theorem row22804 : Covered 22804 22805 :=
  one (certified_pair (j:=22804) (d:=1149) p8321452133 p8321454431 (by decide +kernel))
private theorem p1867 : Nat.Prime 1867 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (311, 1)]) (.cons p2 (.cons p3 (.cons p311 .nil))) (by decide +kernel)
private theorem p594441599 : Nat.Prime 594441599 :=
  certified_prime (a:=11) (f:=[(2, 1), (397, 1), (401, 1), (1867, 1)]) (.cons p2 (.cons p397 (.cons p401 (.cons p1867 .nil)))) (by decide +kernel)
private theorem p8322182387 : Nat.Prime 8322182387 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (594441599, 1)]) (.cons p2 (.cons p7 (.cons p594441599 .nil))) (by decide +kernel)
private theorem p2281 : Nat.Prime 2281 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p9457027 : Nat.Prime 9457027 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (691, 1), (2281, 1)]) (.cons p2 (.cons p3 (.cons p691 (.cons p2281 .nil)))) (by decide +kernel)
private theorem p8322183761 : Nat.Prime 8322183761 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 4), (5, 1), (11, 1), (9457027, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p9457027 .nil)))) (by decide +kernel)
private theorem row22805 : Covered 22805 22806 :=
  one (certified_pair (j:=22805) (d:=687) p8322182387 p8322183761 (by decide +kernel))
private theorem p1365307 : Nat.Prime 1365307 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (313, 1), (727, 1)]) (.cons p2 (.cons p3 (.cons p313 (.cons p727 .nil)))) (by decide +kernel)
private theorem p8322911473 : Nat.Prime 8322911473 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 4), (3, 1), (127, 1), (1365307, 1)]) (.cons p2 (.cons p3 (.cons p127 (.cons p1365307 .nil)))) (by decide +kernel)
private theorem p1440449 : Nat.Prime 1440449 :=
  certified_prime (a:=3) (f:=[(2, 6), (71, 1), (317, 1)]) (.cons p2 (.cons p71 (.cons p317 .nil))) (by decide +kernel)
private theorem p8322914323 : Nat.Prime 8322914323 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 3), (107, 1), (1440449, 1)]) (.cons p2 (.cons p3 (.cons p107 (.cons p1440449 .nil)))) (by decide +kernel)
private theorem row22806 : Covered 22806 22807 :=
  one (certified_pair (j:=22806) (d:=1425) p8322911473 p8322914323 (by decide +kernel))
private theorem p13537 : Nat.Prime 13537 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 2), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p812221 : Nat.Prime 812221 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (13537, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13537 .nil)))) (by decide +kernel)
private theorem p4873327 : Nat.Prime 4873327 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (812221, 1)]) (.cons p2 (.cons p3 (.cons p812221 .nil))) (by decide +kernel)
private theorem p8323642517 : Nat.Prime 8323642517 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (61, 1), (4873327, 1)]) (.cons p2 (.cons p7 (.cons p61 (.cons p4873327 .nil)))) (by decide +kernel)
private theorem p10671337 : Nat.Prime 10671337 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (13, 2), (877, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p877 .nil)))) (by decide +kernel)
private theorem p64028023 : Nat.Prime 64028023 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (10671337, 1)]) (.cons p2 (.cons p3 (.cons p10671337 .nil))) (by decide +kernel)
private theorem p8323642991 : Nat.Prime 8323642991 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (5, 1), (13, 1), (64028023, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p64028023 .nil)))) (by decide +kernel)
private theorem row22807 : Covered 22807 22808 :=
  one (certified_pair (j:=22807) (d:=237) p8323642517 p8323642991 (by decide +kernel))
private theorem p10487 : Nat.Prime 10487 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 2), (107, 1)]) (.cons p2 (.cons p7 (.cons p107 .nil))) (by decide +kernel)
private theorem p11724467 : Nat.Prime 11724467 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (43, 1), (10487, 1)]) (.cons p2 (.cons p13 (.cons p43 (.cons p10487 .nil)))) (by decide +kernel)
private theorem p8324371571 : Nat.Prime 8324371571 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (71, 1), (11724467, 1)]) (.cons p2 (.cons p5 (.cons p71 (.cons p11724467 .nil)))) (by decide +kernel)
private theorem p2459 : Nat.Prime 2459 :=
  certified_prime (a:=2) (f:=[(2, 1), (1229, 1)]) (.cons p2 (.cons p1229 .nil)) (by decide +kernel)
private theorem p4919 : Nat.Prime 4919 :=
  certified_prime (a:=13) (f:=[(2, 1), (2459, 1)]) (.cons p2 (.cons p2459 .nil)) (by decide +kernel)
private theorem p1151047 : Nat.Prime 1151047 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (13, 1), (4919, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p4919 .nil)))) (by decide +kernel)
private theorem p4604189 : Nat.Prime 4604189 :=
  certified_prime (a:=2) (f:=[(2, 2), (1151047, 1)]) (.cons p2 (.cons p1151047 .nil)) (by decide +kernel)
private theorem p8324373713 : Nat.Prime 8324373713 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (113, 1), (4604189, 1)]) (.cons p2 (.cons p113 (.cons p4604189 .nil))) (by decide +kernel)
private theorem row22808 : Covered 22808 22809 :=
  one (certified_pair (j:=22808) (d:=1071) p8324371571 p8324373713 (by decide +kernel))
private theorem p95929 : Nat.Prime 95929 :=
  certified_prime (a:=26) (f:=[(2, 3), (3, 1), (7, 1), (571, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p571 .nil)))) (by decide +kernel)
private theorem p8325102337 : Nat.Prime 8325102337 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 8), (3, 1), (113, 1), (95929, 1)]) (.cons p2 (.cons p3 (.cons p113 (.cons p95929 .nil)))) (by decide +kernel)
private theorem p1873 : Nat.Prime 1873 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p18731 : Nat.Prime 18731 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (1873, 1)]) (.cons p2 (.cons p5 (.cons p1873 .nil))) (by decide +kernel)
private theorem p37463 : Nat.Prime 37463 :=
  certified_prime (a:=5) (f:=[(2, 1), (18731, 1)]) (.cons p2 (.cons p18731 .nil)) (by decide +kernel)
private theorem p8325102787 : Nat.Prime 8325102787 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (13, 1), (37, 1), (37463, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p13 (.cons p37 (.cons p37463 .nil))))))) (by decide +kernel)
private theorem row22809 : Covered 22809 22810 :=
  one (certified_pair (j:=22809) (d:=225) p8325102337 p8325102787 (by decide +kernel))
private theorem p832583197 : Nat.Prime 832583197 :=
  certified_prime (a:=11) (f:=[(2, 2), (3, 2), (103, 1), (151, 1), (1487, 1)]) (.cons p2 (.cons p3 (.cons p103 (.cons p151 (.cons p1487 .nil))))) (by decide +kernel)
private theorem p8325831971 : Nat.Prime 8325831971 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (832583197, 1)]) (.cons p2 (.cons p5 (.cons p832583197 .nil))) (by decide +kernel)
private theorem p517261 : Nat.Prime 517261 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (37, 1), (233, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 (.cons p233 .nil))))) (by decide +kernel)
private theorem p8325833057 : Nat.Prime 8325833057 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (503, 1), (517261, 1)]) (.cons p2 (.cons p503 (.cons p517261 .nil))) (by decide +kernel)
private theorem row22810 : Covered 22810 22811 :=
  one (certified_pair (j:=22810) (d:=543) p8325831971 p8325833057 (by decide +kernel))
private theorem p40879 : Nat.Prime 40879 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (757, 1)]) (.cons p2 (.cons p3 (.cons p757 .nil))) (by decide +kernel)
private theorem p181012213 : Nat.Prime 181012213 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (41, 1), (40879, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p40879 .nil)))) (by decide +kernel)
private theorem p8326561799 : Nat.Prime 8326561799 :=
  certified_prime_with_fuel (fuel:=33) (a:=23) (f:=[(2, 1), (23, 1), (181012213, 1)]) (.cons p2 (.cons p23 (.cons p181012213 .nil))) (by decide +kernel)
private theorem p406253 : Nat.Prime 406253 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (11, 1), (1319, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p1319 .nil)))) (by decide +kernel)
private theorem p4875037 : Nat.Prime 4875037 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (406253, 1)]) (.cons p2 (.cons p3 (.cons p406253 .nil))) (by decide +kernel)
private theorem p8326563197 : Nat.Prime 8326563197 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (61, 1), (4875037, 1)]) (.cons p2 (.cons p7 (.cons p61 (.cons p4875037 .nil)))) (by decide +kernel)
private theorem row22811 : Covered 22811 22812 :=
  one (certified_pair (j:=22811) (d:=699) p8326561799 p8326563197 (by decide +kernel))
private theorem p305029 : Nat.Prime 305029 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 2), (37, 1), (229, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p229 .nil)))) (by decide +kernel)
private theorem p8327291701 : Nat.Prime 8327291701 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 1), (5, 2), (7, 1), (13, 1), (305029, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 (.cons p305029 .nil)))))) (by decide +kernel)
private theorem p72139 : Nat.Prime 72139 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (1093, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p1093 .nil)))) (by decide +kernel)
private theorem p8327293327 : Nat.Prime 8327293327 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (11, 2), (53, 1), (72139, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p53 (.cons p72139 .nil))))) (by decide +kernel)
private theorem row22812 : Covered 22812 22813 :=
  one (certified_pair (j:=22812) (d:=813) p8327291701 p8327293327 (by decide +kernel))
private theorem p1746649 : Nat.Prime 1746649 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 2), (17, 1), (1427, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p1427 .nil)))) (by decide +kernel)
private theorem p8328022433 : Nat.Prime 8328022433 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (149, 1), (1746649, 1)]) (.cons p2 (.cons p149 (.cons p1746649 .nil))) (by decide +kernel)
private theorem p4111 : Nat.Prime 4111 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 1), (5, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p137 .nil)))) (by decide +kernel)
private theorem p15583 : Nat.Prime 15583 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 2), (53, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p53 .nil)))) (by decide +kernel)
private theorem p8328022691 : Nat.Prime 8328022691 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (13, 1), (4111, 1), (15583, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p4111 (.cons p15583 .nil))))) (by decide +kernel)
private theorem row22813 : Covered 22813 22814 :=
  one (certified_pair (j:=22813) (d:=129) p8328022433 p8328022691 (by decide +kernel))
private theorem p15991 : Nat.Prime 15991 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p41 .nil))))) (by decide +kernel)
private theorem p8328752441 : Nat.Prime 8328752441 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (29, 1), (449, 1), (15991, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p449 (.cons p15991 .nil))))) (by decide +kernel)
private theorem p13304717 : Nat.Prime 13304717 :=
  certified_prime (a:=2) (f:=[(2, 2), (43, 1), (103, 1), (751, 1)]) (.cons p2 (.cons p43 (.cons p103 (.cons p751 .nil)))) (by decide +kernel)
private theorem p8328752843 : Nat.Prime 8328752843 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (313, 1), (13304717, 1)]) (.cons p2 (.cons p313 (.cons p13304717 .nil))) (by decide +kernel)
private theorem row22814 : Covered 22814 22815 :=
  one (certified_pair (j:=22814) (d:=201) p8328752441 p8328752843 (by decide +kernel))
private theorem p5021 : Nat.Prime 5021 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (251, 1)]) (.cons p2 (.cons p5 (.cons p251 .nil))) (by decide +kernel)
private theorem p2148989 : Nat.Prime 2148989 :=
  certified_prime (a:=2) (f:=[(2, 2), (107, 1), (5021, 1)]) (.cons p2 (.cons p107 (.cons p5021 .nil))) (by decide +kernel)
private theorem p81661583 : Nat.Prime 81661583 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (2148989, 1)]) (.cons p2 (.cons p19 (.cons p2148989 .nil))) (by decide +kernel)
private theorem p8329481467 : Nat.Prime 8329481467 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (17, 1), (81661583, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p81661583 .nil)))) (by decide +kernel)
private theorem p3067 : Nat.Prime 3067 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p73 .nil)))) (by decide +kernel)
private theorem p3017929 : Nat.Prime 3017929 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (41, 1), (3067, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p3067 .nil)))) (by decide +kernel)
private theorem p8329484041 : Nat.Prime 8329484041 :=
  certified_prime_with_fuel (fuel:=33) (a:=22) (f:=[(2, 3), (3, 1), (5, 1), (23, 1), (3017929, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p3017929 .nil))))) (by decide +kernel)
private theorem row22815 : Covered 22815 22816 :=
  one (certified_pair (j:=22815) (d:=1287) p8329481467 p8329484041 (by decide +kernel))
private theorem p5091817 : Nat.Prime 5091817 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (53, 1), (4003, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p4003 .nil)))) (by decide +kernel)
private theorem p8330212613 : Nat.Prime 8330212613 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (409, 1), (5091817, 1)]) (.cons p2 (.cons p409 (.cons p5091817 .nil))) (by decide +kernel)
private theorem p5843 : Nat.Prime 5843 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (127, 1)]) (.cons p2 (.cons p23 (.cons p127 .nil))) (by decide +kernel)
private theorem p19801 : Nat.Prime 19801 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 2), (5, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p712837 : Nat.Prime 712837 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (19801, 1)]) (.cons p2 (.cons p3 (.cons p19801 .nil))) (by decide +kernel)
private theorem p8330213183 : Nat.Prime 8330213183 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (5843, 1), (712837, 1)]) (.cons p2 (.cons p5843 (.cons p712837 .nil))) (by decide +kernel)
private theorem row22816 : Covered 22816 22817 :=
  one (certified_pair (j:=22816) (d:=285) p8330212613 p8330213183 (by decide +kernel))
private theorem p15147169 : Nat.Prime 15147169 :=
  certified_prime (a:=13) (f:=[(2, 5), (3, 1), (83, 1), (1901, 1)]) (.cons p2 (.cons p3 (.cons p83 (.cons p1901 .nil)))) (by decide +kernel)
private theorem p8330942951 : Nat.Prime 8330942951 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 2), (11, 1), (15147169, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p15147169 .nil)))) (by decide +kernel)
private theorem p3011 : Nat.Prime 3011 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p43 .nil)))) (by decide +kernel)
private theorem p691709 : Nat.Prime 691709 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (67, 1), (89, 1)]) (.cons p2 (.cons p29 (.cons p67 (.cons p89 .nil)))) (by decide +kernel)
private theorem p8330943197 : Nat.Prime 8330943197 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3011, 1), (691709, 1)]) (.cons p2 (.cons p3011 (.cons p691709 .nil))) (by decide +kernel)
private theorem row22817 : Covered 22817 22818 :=
  one (certified_pair (j:=22817) (d:=123) p8330942951 p8330943197 (by decide +kernel))
private theorem p3944921 : Nat.Prime 3944921 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (7, 1), (73, 1), (193, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p73 (.cons p193 .nil))))) (by decide +kernel)
private theorem p8331673153 : Nat.Prime 8331673153 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 6), (3, 1), (11, 1), (3944921, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p3944921 .nil)))) (by decide +kernel)
private theorem p1571 : Nat.Prime 1571 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (157, 1)]) (.cons p2 (.cons p5 (.cons p157 .nil))) (by decide +kernel)
private theorem p65983 : Nat.Prime 65983 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (1571, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1571 .nil)))) (by decide +kernel)
private theorem p8331673411 : Nat.Prime 8331673411 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (23, 1), (61, 1), (65983, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p61 (.cons p65983 .nil)))))) (by decide +kernel)
private theorem row22818 : Covered 22818 22819 :=
  one (certified_pair (j:=22818) (d:=129) p8331673153 p8331673411 (by decide +kernel))
private theorem p128833 : Nat.Prime 128833 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1), (11, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p61 .nil)))) (by decide +kernel)
private theorem p219273767 : Nat.Prime 219273767 :=
  certified_prime (a:=5) (f:=[(2, 1), (23, 1), (37, 1), (128833, 1)]) (.cons p2 (.cons p23 (.cons p37 (.cons p128833 .nil)))) (by decide +kernel)
private theorem p8332403147 : Nat.Prime 8332403147 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (19, 1), (219273767, 1)]) (.cons p2 (.cons p19 (.cons p219273767 .nil))) (by decide +kernel)
private theorem p24499 : Nat.Prime 24499 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (1361, 1)]) (.cons p2 (.cons p3 (.cons p1361 .nil))) (by decide +kernel)
private theorem p1041550487 : Nat.Prime 1041550487 :=
  certified_prime (a:=5) (f:=[(2, 1), (29, 1), (733, 1), (24499, 1)]) (.cons p2 (.cons p29 (.cons p733 (.cons p24499 .nil)))) (by decide +kernel)
private theorem p8332403897 : Nat.Prime 8332403897 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (1041550487, 1)]) (.cons p2 (.cons p1041550487 .nil)) (by decide +kernel)
private theorem row22819 : Covered 22819 22820 :=
  one (certified_pair (j:=22819) (d:=375) p8332403147 p8332403897 (by decide +kernel))
private theorem p62501 : Nat.Prime 62501 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 6)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p8333133329 : Nat.Prime 8333133329 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (13, 1), (641, 1), (62501, 1)]) (.cons p2 (.cons p13 (.cons p641 (.cons p62501 .nil)))) (by decide +kernel)
private theorem p839 : Nat.Prime 839 :=
  certified_prime (a:=11) (f:=[(2, 1), (419, 1)]) (.cons p2 (.cons p419 .nil)) (by decide +kernel)
private theorem p1213 : Nat.Prime 1213 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p101 .nil))) (by decide +kernel)
private theorem p55799 : Nat.Prime 55799 :=
  certified_prime (a:=7) (f:=[(2, 1), (23, 1), (1213, 1)]) (.cons p2 (.cons p23 (.cons p1213 .nil))) (by decide +kernel)
private theorem p8333134259 : Nat.Prime 8333134259 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (89, 1), (839, 1), (55799, 1)]) (.cons p2 (.cons p89 (.cons p839 (.cons p55799 .nil)))) (by decide +kernel)
private theorem row22820 : Covered 22820 22821 :=
  one (certified_pair (j:=22820) (d:=465) p8333133329 p8333134259 (by decide +kernel))
private theorem p2131 : Nat.Prime 2131 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p71 .nil)))) (by decide +kernel)
private theorem p1733 : Nat.Prime 1733 :=
  certified_prime (a:=2) (f:=[(2, 2), (433, 1)]) (.cons p2 (.cons p433 .nil)) (by decide +kernel)
private theorem p3467 : Nat.Prime 3467 :=
  certified_prime (a:=2) (f:=[(2, 1), (1733, 1)]) (.cons p2 (.cons p1733 .nil)) (by decide +kernel)
private theorem p1388977277 : Nat.Prime 1388977277 :=
  certified_prime (a:=2) (f:=[(2, 2), (47, 1), (2131, 1), (3467, 1)]) (.cons p2 (.cons p47 (.cons p2131 (.cons p3467 .nil)))) (by decide +kernel)
private theorem p8333863663 : Nat.Prime 8333863663 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 1), (1388977277, 1)]) (.cons p2 (.cons p3 (.cons p1388977277 .nil))) (by decide +kernel)
private theorem p8333864533 : Nat.Prime 8333864533 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 2), (7, 2), (349, 1), (13537, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p349 (.cons p13537 .nil))))) (by decide +kernel)
private theorem row22821 : Covered 22821 22822 :=
  one (certified_pair (j:=22821) (d:=435) p8333863663 p8333864533 (by decide +kernel))
private theorem p53633 : Nat.Prime 53633 :=
  certified_prime (a:=3) (f:=[(2, 7), (419, 1)]) (.cons p2 (.cons p419 .nil)) (by decide +kernel)
private theorem p321799 : Nat.Prime 321799 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (53633, 1)]) (.cons p2 (.cons p3 (.cons p53633 .nil))) (by decide +kernel)
private theorem p8334594101 : Nat.Prime 8334594101 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 2), (5, 2), (7, 1), (37, 1), (321799, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p37 (.cons p321799 .nil))))) (by decide +kernel)
private theorem p241177 : Nat.Prime 241177 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (13, 1), (773, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p773 .nil)))) (by decide +kernel)
private theorem p8334594767 : Nat.Prime 8334594767 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (37, 1), (467, 1), (241177, 1)]) (.cons p2 (.cons p37 (.cons p467 (.cons p241177 .nil)))) (by decide +kernel)
private theorem row22822 : Covered 22822 22823 :=
  one (certified_pair (j:=22822) (d:=333) p8334594101 p8334594767 (by decide +kernel))
private theorem p1697 : Nat.Prime 1697 :=
  certified_prime (a:=3) (f:=[(2, 5), (53, 1)]) (.cons p2 (.cons p53 .nil)) (by decide +kernel)
private theorem p8335324601 : Nat.Prime 8335324601 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 2), (41, 1), (599, 1), (1697, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p599 (.cons p1697 .nil))))) (by decide +kernel)
private theorem p30643 : Nat.Prime 30643 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5107, 1)]) (.cons p2 (.cons p3 (.cons p5107 .nil))) (by decide +kernel)
private theorem p8335325003 : Nat.Prime 8335325003 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (277, 1), (491, 1), (30643, 1)]) (.cons p2 (.cons p277 (.cons p491 (.cons p30643 .nil)))) (by decide +kernel)
private theorem row22823 : Covered 22823 22824 :=
  one (certified_pair (j:=22823) (d:=201) p8335324601 p8335325003 (by decide +kernel))
private theorem p7718569 : Nat.Prime 7718569 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 1), (11, 1), (13, 2), (173, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p173 .nil))))) (by decide +kernel)
private theorem p8336054521 : Nat.Prime 8336054521 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 3), (3, 3), (5, 1), (7718569, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7718569 .nil)))) (by decide +kernel)
private theorem p17467 : Nat.Prime 17467 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (41, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p71 .nil)))) (by decide +kernel)
private theorem p8336055883 : Nat.Prime 8336055883 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (1033, 1), (17467, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p1033 (.cons p17467 .nil)))))) (by decide +kernel)
private theorem row22824 : Covered 22824 22825 :=
  one (certified_pair (j:=22824) (d:=681) p8336054521 p8336055883 (by decide +kernel))
private theorem p1607 : Nat.Prime 1607 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (73, 1)]) (.cons p2 (.cons p11 (.cons p73 .nil))) (by decide +kernel)
private theorem p18013 : Nat.Prime 18013 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (19, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p79 .nil)))) (by decide +kernel)
private theorem p108079 : Nat.Prime 108079 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (18013, 1)]) (.cons p2 (.cons p3 (.cons p18013 .nil))) (by decide +kernel)
private theorem p2593897 : Nat.Prime 2593897 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (108079, 1)]) (.cons p2 (.cons p3 (.cons p108079 .nil))) (by decide +kernel)
private theorem p8336784959 : Nat.Prime 8336784959 :=
  certified_prime_with_fuel (fuel:=33) (a:=23) (f:=[(2, 1), (1607, 1), (2593897, 1)]) (.cons p2 (.cons p1607 (.cons p2593897 .nil))) (by decide +kernel)
private theorem p34167157 : Nat.Prime 34167157 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (283, 1), (10061, 1)]) (.cons p2 (.cons p3 (.cons p283 (.cons p10061 .nil)))) (by decide +kernel)
private theorem p8336786309 : Nat.Prime 8336786309 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (61, 1), (34167157, 1)]) (.cons p2 (.cons p61 (.cons p34167157 .nil))) (by decide +kernel)
private theorem row22825 : Covered 22825 22826 :=
  one (certified_pair (j:=22825) (d:=675) p8336784959 p8336786309 (by decide +kernel))
private theorem p12251 : Nat.Prime 12251 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 3), (7, 2)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p8337516059 : Nat.Prime 8337516059 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (179, 1), (1901, 1), (12251, 1)]) (.cons p2 (.cons p179 (.cons p1901 (.cons p12251 .nil)))) (by decide +kernel)
private theorem p6947 : Nat.Prime 6947 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (151, 1)]) (.cons p2 (.cons p23 (.cons p151 .nil))) (by decide +kernel)
private theorem p1806221 : Nat.Prime 1806221 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (13, 1), (6947, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p6947 .nil)))) (by decide +kernel)
private theorem p8337516137 : Nat.Prime 8337516137 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (577, 1), (1806221, 1)]) (.cons p2 (.cons p577 (.cons p1806221 .nil))) (by decide +kernel)
private theorem row22826 : Covered 22826 22827 :=
  one (certified_pair (j:=22826) (d:=39) p8337516059 p8337516137 (by decide +kernel))
private theorem p85531 : Nat.Prime 85531 :=
  certified_prime (a:=14) (f:=[(2, 1), (3, 1), (5, 1), (2851, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2851 .nil)))) (by decide +kernel)
private theorem p8338246129 : Nat.Prime 8338246129 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 4), (3, 2), (677, 1), (85531, 1)]) (.cons p2 (.cons p3 (.cons p677 (.cons p85531 .nil)))) (by decide +kernel)
private theorem p2909 : Nat.Prime 2909 :=
  certified_prime (a:=2) (f:=[(2, 2), (727, 1)]) (.cons p2 (.cons p727 .nil)) (by decide +kernel)
private theorem p79621 : Nat.Prime 79621 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (1327, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1327 .nil)))) (by decide +kernel)
private theorem p477727 : Nat.Prime 477727 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (79621, 1)]) (.cons p2 (.cons p3 (.cons p79621 .nil))) (by decide +kernel)
private theorem p8338247059 : Nat.Prime 8338247059 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (2909, 1), (477727, 1)]) (.cons p2 (.cons p3 (.cons p2909 (.cons p477727 .nil)))) (by decide +kernel)
private theorem row22827 : Covered 22827 22828 :=
  one (certified_pair (j:=22827) (d:=465) p8338246129 p8338247059 (by decide +kernel))
private theorem p17099 : Nat.Prime 17099 :=
  certified_prime (a:=2) (f:=[(2, 1), (83, 1), (103, 1)]) (.cons p2 (.cons p83 (.cons p103 .nil))) (by decide +kernel)
private theorem p60961 : Nat.Prime 60961 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (5, 1), (127, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p127 .nil)))) (by decide +kernel)
private theorem p8338977113 : Nat.Prime 8338977113 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (17099, 1), (60961, 1)]) (.cons p2 (.cons p17099 (.cons p60961 .nil))) (by decide +kernel)
private theorem p8338977131 : Nat.Prime 8338977131 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (101, 1), (773, 1), (971, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p101 (.cons p773 (.cons p971 .nil)))))) (by decide +kernel)
private theorem row22828 : Covered 22828 22829 :=
  one (certified_pair (j:=22828) (d:=9) p8338977113 p8338977131 (by decide +kernel))
private theorem p162289 : Nat.Prime 162289 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 2), (7, 2), (23, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 .nil)))) (by decide +kernel)
private theorem p8339707133 : Nat.Prime 8339707133 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (29, 1), (443, 1), (162289, 1)]) (.cons p2 (.cons p29 (.cons p443 (.cons p162289 .nil)))) (by decide +kernel)
private theorem p1579 : Nat.Prime 1579 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (263, 1)]) (.cons p2 (.cons p3 (.cons p263 .nil))) (by decide +kernel)
private theorem p6317 : Nat.Prime 6317 :=
  certified_prime (a:=2) (f:=[(2, 2), (1579, 1)]) (.cons p2 (.cons p1579 .nil)) (by decide +kernel)
private theorem p2589971 : Nat.Prime 2589971 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (41, 1), (6317, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p6317 .nil)))) (by decide +kernel)
private theorem p5179943 : Nat.Prime 5179943 :=
  certified_prime (a:=5) (f:=[(2, 1), (2589971, 1)]) (.cons p2 (.cons p2589971 .nil)) (by decide +kernel)
private theorem p8339708231 : Nat.Prime 8339708231 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (23, 1), (5179943, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p23 (.cons p5179943 .nil))))) (by decide +kernel)
private theorem row22829 : Covered 22829 22830 :=
  one (certified_pair (j:=22829) (d:=549) p8339707133 p8339708231 (by decide +kernel))
private theorem p1753 : Nat.Prime 1753 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p73 .nil))) (by decide +kernel)
private theorem p31592567 : Nat.Prime 31592567 :=
  certified_prime (a:=5) (f:=[(2, 1), (1753, 1), (9011, 1)]) (.cons p2 (.cons p1753 (.cons p9011 .nil))) (by decide +kernel)
private theorem p8340437689 : Nat.Prime 8340437689 :=
  certified_prime_with_fuel (fuel:=33) (a:=14) (f:=[(2, 3), (3, 1), (11, 1), (31592567, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p31592567 .nil)))) (by decide +kernel)
private theorem p80917 : Nat.Prime 80917 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (11, 1), (613, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p613 .nil)))) (by decide +kernel)
private theorem p8340438859 : Nat.Prime 8340438859 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (41, 1), (419, 1), (80917, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p419 (.cons p80917 .nil))))) (by decide +kernel)
private theorem row22830 : Covered 22830 22831 :=
  one (certified_pair (j:=22830) (d:=585) p8340437689 p8340438859 (by decide +kernel))
private theorem p36313 : Nat.Prime 36313 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (17, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p89 .nil)))) (by decide +kernel)
private theorem p8341168727 : Nat.Prime 8341168727 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (11, 1), (53, 1), (197, 1), (36313, 1)]) (.cons p2 (.cons p11 (.cons p53 (.cons p197 (.cons p36313 .nil))))) (by decide +kernel)
private theorem p8341169069 : Nat.Prime 8341169069 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (17, 1), (41, 2), (43, 1), (1697, 1)]) (.cons p2 (.cons p17 (.cons p41 (.cons p43 (.cons p1697 .nil))))) (by decide +kernel)
private theorem row22831 : Covered 22831 22832 :=
  one (certified_pair (j:=22831) (d:=171) p8341168727 p8341169069 (by decide +kernel))
private theorem p21837433 : Nat.Prime 21837433 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (607, 1), (1499, 1)]) (.cons p2 (.cons p3 (.cons p607 (.cons p1499 .nil)))) (by decide +kernel)
private theorem p8341899407 : Nat.Prime 8341899407 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (191, 1), (21837433, 1)]) (.cons p2 (.cons p191 (.cons p21837433 .nil))) (by decide +kernel)
private theorem p6951583 : Nat.Prime 6951583 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 4), (11, 1), (47, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p47 (.cons p83 .nil))))) (by decide +kernel)
private theorem p83418997 : Nat.Prime 83418997 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (6951583, 1)]) (.cons p2 (.cons p3 (.cons p6951583 .nil))) (by decide +kernel)
private theorem p8341899701 : Nat.Prime 8341899701 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 2), (83418997, 1)]) (.cons p2 (.cons p5 (.cons p83418997 .nil))) (by decide +kernel)
private theorem row22832 : Covered 22832 22833 :=
  one (certified_pair (j:=22832) (d:=147) p8341899407 p8341899701 (by decide +kernel))
private theorem p8342630017 : Nat.Prime 8342630017 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 7), (3, 1), (7, 1), (349, 1), (8893, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p349 (.cons p8893 .nil))))) (by decide +kernel)
private theorem p8342630467 : Nat.Prime 8342630467 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (19, 1), (43, 1), (53, 1), (163, 1), (197, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p43 (.cons p53 (.cons p163 (.cons p197 .nil))))))) (by decide +kernel)
private theorem row22833 : Covered 22833 22834 :=
  one (certified_pair (j:=22833) (d:=225) p8342630017 p8342630467 (by decide +kernel))
private theorem p339161 : Nat.Prime 339161 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (61, 1), (139, 1)]) (.cons p2 (.cons p5 (.cons p61 (.cons p139 .nil)))) (by decide +kernel)
private theorem p139056011 : Nat.Prime 139056011 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (41, 1), (339161, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p339161 .nil)))) (by decide +kernel)
private theorem p834336067 : Nat.Prime 834336067 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (139056011, 1)]) (.cons p2 (.cons p3 (.cons p139056011 .nil))) (by decide +kernel)
private theorem p8343360671 : Nat.Prime 8343360671 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (834336067, 1)]) (.cons p2 (.cons p5 (.cons p834336067 .nil))) (by decide +kernel)
private theorem p15337061 : Nat.Prime 15337061 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (17, 1), (79, 1), (571, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p79 (.cons p571 .nil))))) (by decide +kernel)
private theorem p122696489 : Nat.Prime 122696489 :=
  certified_prime (a:=3) (f:=[(2, 3), (15337061, 1)]) (.cons p2 (.cons p15337061 .nil)) (by decide +kernel)
private theorem p8343361253 : Nat.Prime 8343361253 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (17, 1), (122696489, 1)]) (.cons p2 (.cons p17 (.cons p122696489 .nil))) (by decide +kernel)
private theorem row22834 : Covered 22834 22835 :=
  one (certified_pair (j:=22834) (d:=291) p8343360671 p8343361253 (by decide +kernel))
private theorem p2086022899 : Nat.Prime 2086022899 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (83, 1), (263, 1), (5309, 1)]) (.cons p2 (.cons p3 (.cons p83 (.cons p263 (.cons p5309 .nil))))) (by decide +kernel)
private theorem p8344091597 : Nat.Prime 8344091597 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (2086022899, 1)]) (.cons p2 (.cons p2086022899 .nil)) (by decide +kernel)
private theorem p1958707 : Nat.Prime 1958707 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (17, 1), (37, 1), (173, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p37 (.cons p173 .nil))))) (by decide +kernel)
private theorem p834409183 : Nat.Prime 834409183 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (71, 1), (1958707, 1)]) (.cons p2 (.cons p3 (.cons p71 (.cons p1958707 .nil)))) (by decide +kernel)
private theorem p8344091831 : Nat.Prime 8344091831 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (5, 1), (834409183, 1)]) (.cons p2 (.cons p5 (.cons p834409183 .nil))) (by decide +kernel)
private theorem row22835 : Covered 22835 22836 :=
  one (certified_pair (j:=22835) (d:=117) p8344091597 p8344091831 (by decide +kernel))
private theorem p8344822333 : Nat.Prime 8344822333 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (11, 1), (41, 1), (167, 1), (1319, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p41 (.cons p167 (.cons p1319 .nil))))))) (by decide +kernel)
private theorem p8344822663 : Nat.Prime 8344822663 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 5), (11, 1), (907, 1), (1721, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p907 (.cons p1721 .nil))))) (by decide +kernel)
private theorem row22836 : Covered 22836 22837 :=
  one (certified_pair (j:=22836) (d:=165) p8344822333 p8344822663 (by decide +kernel))
private theorem p1307 : Nat.Prime 1307 :=
  certified_prime (a:=2) (f:=[(2, 1), (653, 1)]) (.cons p2 (.cons p653 .nil)) (by decide +kernel)
private theorem p456091 : Nat.Prime 456091 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (5, 1), (23, 1), (661, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p661 .nil))))) (by decide +kernel)
private theorem p8345553119 : Nat.Prime 8345553119 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (7, 1), (1307, 1), (456091, 1)]) (.cons p2 (.cons p7 (.cons p1307 (.cons p456091 .nil)))) (by decide +kernel)
private theorem p18461 : Nat.Prime 18461 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (13, 1), (71, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p71 .nil)))) (by decide +kernel)
private theorem p2086388377 : Nat.Prime 2086388377 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (17, 1), (277, 1), (18461, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p277 (.cons p18461 .nil))))) (by decide +kernel)
private theorem p8345553509 : Nat.Prime 8345553509 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (2086388377, 1)]) (.cons p2 (.cons p2086388377 .nil)) (by decide +kernel)
private theorem row22837 : Covered 22837 22838 :=
  one (certified_pair (j:=22837) (d:=195) p8345553119 p8345553509 (by decide +kernel))
private theorem p6367 : Nat.Prime 6367 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1061, 1)]) (.cons p2 (.cons p3 (.cons p1061 .nil))) (by decide +kernel)
private theorem p21143 : Nat.Prime 21143 :=
  certified_prime (a:=10) (f:=[(2, 1), (11, 1), (31, 2)]) (.cons p2 (.cons p11 (.cons p31 .nil))) (by decide +kernel)
private theorem p8346283823 : Nat.Prime 8346283823 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (31, 1), (6367, 1), (21143, 1)]) (.cons p2 (.cons p31 (.cons p6367 (.cons p21143 .nil)))) (by decide +kernel)
private theorem p208657 : Nat.Prime 208657 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 4), (7, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 .nil)))) (by decide +kernel)
private theorem p2086571 : Nat.Prime 2086571 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (208657, 1)]) (.cons p2 (.cons p5 (.cons p208657 .nil))) (by decide +kernel)
private theorem p16692569 : Nat.Prime 16692569 :=
  certified_prime (a:=3) (f:=[(2, 3), (2086571, 1)]) (.cons p2 (.cons p2086571 .nil)) (by decide +kernel)
private theorem p8346284501 : Nat.Prime 8346284501 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 3), (16692569, 1)]) (.cons p2 (.cons p5 (.cons p16692569 .nil))) (by decide +kernel)
private theorem row22838 : Covered 22838 22839 :=
  one (certified_pair (j:=22838) (d:=339) p8346283823 p8346284501 (by decide +kernel))
private theorem p617 : Nat.Prime 617 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (11, 1)]) (.cons p2 (.cons p7 (.cons p11 .nil))) (by decide +kernel)
private theorem p8347014163 : Nat.Prime 8347014163 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 2), (47, 1), (617, 1), (15991, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p617 (.cons p15991 .nil))))) (by decide +kernel)
private theorem p2269 : Nat.Prime 2269 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 4), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p34779233 : Nat.Prime 34779233 :=
  certified_prime (a:=3) (f:=[(2, 5), (479, 1), (2269, 1)]) (.cons p2 (.cons p479 (.cons p2269 .nil))) (by decide +kernel)
private theorem p8347015921 : Nat.Prime 8347015921 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 4), (3, 1), (5, 1), (34779233, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p34779233 .nil)))) (by decide +kernel)
private theorem row22839 : Covered 22839 22840 :=
  one (certified_pair (j:=22839) (d:=879) p8347014163 p8347015921 (by decide +kernel))
private theorem p5393 : Nat.Prime 5393 :=
  certified_prime (a:=3) (f:=[(2, 4), (337, 1)]) (.cons p2 (.cons p337 .nil)) (by decide +kernel)
private theorem p1110959 : Nat.Prime 1110959 :=
  certified_prime (a:=11) (f:=[(2, 1), (103, 1), (5393, 1)]) (.cons p2 (.cons p103 (.cons p5393 .nil))) (by decide +kernel)
private theorem p8347745927 : Nat.Prime 8347745927 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 1), (13, 1), (17, 2), (1110959, 1)]) (.cons p2 (.cons p13 (.cons p17 (.cons p1110959 .nil)))) (by decide +kernel)
private theorem p1010623 : Nat.Prime 1010623 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (389, 1), (433, 1)]) (.cons p2 (.cons p3 (.cons p389 (.cons p433 .nil)))) (by decide +kernel)
private theorem p8347745981 : Nat.Prime 8347745981 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (5, 1), (7, 1), (59, 1), (1010623, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p59 (.cons p1010623 .nil))))) (by decide +kernel)
private theorem row22840 : Covered 22840 22841 :=
  one (certified_pair (j:=22840) (d:=27) p8347745927 p8347745981 (by decide +kernel))
private theorem p117119 : Nat.Prime 117119 :=
  certified_prime (a:=7) (f:=[(2, 1), (31, 1), (1889, 1)]) (.cons p2 (.cons p31 (.cons p1889 .nil))) (by decide +kernel)
private theorem p8348476559 : Nat.Prime 8348476559 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (29, 1), (1229, 1), (117119, 1)]) (.cons p2 (.cons p29 (.cons p1229 (.cons p117119 .nil)))) (by decide +kernel)
private theorem p2351 : Nat.Prime 2351 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 2), (47, 1)]) (.cons p2 (.cons p5 (.cons p47 .nil))) (by decide +kernel)
private theorem p4703 : Nat.Prime 4703 :=
  certified_prime (a:=5) (f:=[(2, 1), (2351, 1)]) (.cons p2 (.cons p2351 .nil)) (by decide +kernel)
private theorem p771293 : Nat.Prime 771293 :=
  certified_prime (a:=2) (f:=[(2, 2), (41, 1), (4703, 1)]) (.cons p2 (.cons p41 (.cons p4703 .nil))) (by decide +kernel)
private theorem p4627759 : Nat.Prime 4627759 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (771293, 1)]) (.cons p2 (.cons p3 (.cons p771293 .nil))) (by decide +kernel)
private theorem p8348477237 : Nat.Prime 8348477237 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (11, 1), (41, 1), (4627759, 1)]) (.cons p2 (.cons p11 (.cons p41 (.cons p4627759 .nil)))) (by decide +kernel)
private theorem row22841 : Covered 22841 22842 :=
  one (certified_pair (j:=22841) (d:=339) p8348476559 p8348477237 (by decide +kernel))
private theorem p152681 : Nat.Prime 152681 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (11, 1), (347, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p347 .nil)))) (by decide +kernel)
private theorem p198790663 : Nat.Prime 198790663 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (7, 1), (31, 1), (152681, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 (.cons p152681 .nil))))) (by decide +kernel)
private theorem p8349207847 : Nat.Prime 8349207847 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (198790663, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p198790663 .nil)))) (by decide +kernel)
private theorem p46853 : Nat.Prime 46853 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (17, 1), (53, 1)]) (.cons p2 (.cons p13 (.cons p17 (.cons p53 .nil)))) (by decide +kernel)
private theorem p2530063 : Nat.Prime 2530063 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (46853, 1)]) (.cons p2 (.cons p3 (.cons p46853 .nil))) (by decide +kernel)
private theorem p8349207901 : Nat.Prime 8349207901 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 2), (3, 1), (5, 2), (11, 1), (2530063, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p2530063 .nil))))) (by decide +kernel)
private theorem row22842 : Covered 22842 22843 :=
  one (certified_pair (j:=22842) (d:=27) p8349207847 p8349207901 (by decide +kernel))
private theorem p21031 : Nat.Prime 21031 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 1), (5, 1), (701, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p701 .nil)))) (by decide +kernel)
private theorem p39703 : Nat.Prime 39703 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (13, 1), (509, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p509 .nil)))) (by decide +kernel)
private theorem p8349937931 : Nat.Prime 8349937931 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 1), (5, 1), (21031, 1), (39703, 1)]) (.cons p2 (.cons p5 (.cons p21031 (.cons p39703 .nil)))) (by decide +kernel)
private theorem p6175991 : Nat.Prime 6175991 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (97, 1), (6367, 1)]) (.cons p2 (.cons p5 (.cons p97 (.cons p6367 .nil)))) (by decide +kernel)
private theorem p8349939833 : Nat.Prime 8349939833 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (13, 2), (6175991, 1)]) (.cons p2 (.cons p13 (.cons p6175991 .nil))) (by decide +kernel)
private theorem row22843 : Covered 22843 22844 :=
  one (certified_pair (j:=22843) (d:=951) p8349937931 p8349939833 (by decide +kernel))
private theorem p2713 : Nat.Prime 2713 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p113 .nil))) (by decide +kernel)
private theorem p5073311 : Nat.Prime 5073311 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (11, 1), (17, 1), (2713, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p17 (.cons p2713 .nil))))) (by decide +kernel)
private theorem p8350669907 : Nat.Prime 8350669907 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (823, 1), (5073311, 1)]) (.cons p2 (.cons p823 (.cons p5073311 .nil))) (by decide +kernel)
private theorem p3924187 : Nat.Prime 3924187 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (233, 1), (401, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p233 (.cons p401 .nil))))) (by decide +kernel)
private theorem p8350669937 : Nat.Prime 8350669937 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (7, 1), (19, 1), (3924187, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p3924187 .nil)))) (by decide +kernel)
private theorem row22844 : Covered 22844 22845 :=
  one (certified_pair (j:=22844) (d:=15) p8350669907 p8350669937 (by decide +kernel))
private theorem p356989 : Nat.Prime 356989 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (71, 1), (419, 1)]) (.cons p2 (.cons p3 (.cons p71 (.cons p419 .nil)))) (by decide +kernel)
private theorem p8351400667 : Nat.Prime 8351400667 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (557, 1), (356989, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p557 (.cons p356989 .nil))))) (by decide +kernel)
private theorem p2577593 : Nat.Prime 2577593 :=
  certified_prime (a:=3) (f:=[(2, 3), (43, 1), (59, 1), (127, 1)]) (.cons p2 (.cons p43 (.cons p59 (.cons p127 .nil)))) (by decide +kernel)
private theorem p8351401321 : Nat.Prime 8351401321 :=
  certified_prime_with_fuel (fuel:=33) (a:=22) (f:=[(2, 3), (3, 4), (5, 1), (2577593, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2577593 .nil)))) (by decide +kernel)
private theorem row22845 : Covered 22845 22846 :=
  one (certified_pair (j:=22845) (d:=327) p8351400667 p8351401321 (by decide +kernel))
private theorem p1962437 : Nat.Prime 1962437 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (109, 1), (643, 1)]) (.cons p2 (.cons p7 (.cons p109 (.cons p643 .nil)))) (by decide +kernel)
private theorem p8352131873 : Nat.Prime 8352131873 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (7, 1), (19, 1), (1962437, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p1962437 .nil)))) (by decide +kernel)
private theorem p4831 : Nat.Prime 4831 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p23 .nil))))) (by decide +kernel)
private theorem p8352132323 : Nat.Prime 8352132323 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (37, 1), (61, 1), (383, 1), (4831, 1)]) (.cons p2 (.cons p37 (.cons p61 (.cons p383 (.cons p4831 .nil))))) (by decide +kernel)
private theorem row22846 : Covered 22846 22847 :=
  one (certified_pair (j:=22846) (d:=225) p8352131873 p8352132323 (by decide +kernel))
private theorem p4409 : Nat.Prime 4409 :=
  certified_prime (a:=3) (f:=[(2, 3), (19, 1), (29, 1)]) (.cons p2 (.cons p19 (.cons p29 .nil))) (by decide +kernel)
private theorem p8819 : Nat.Prime 8819 :=
  certified_prime (a:=2) (f:=[(2, 1), (4409, 1)]) (.cons p2 (.cons p4409 .nil)) (by decide +kernel)
private theorem p8352862937 : Nat.Prime 8352862937 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (11, 1), (47, 1), (229, 1), (8819, 1)]) (.cons p2 (.cons p11 (.cons p47 (.cons p229 (.cons p8819 .nil))))) (by decide +kernel)
private theorem p8352863531 : Nat.Prime 8352863531 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (11, 3), (83, 1), (7561, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p83 (.cons p7561 .nil))))) (by decide +kernel)
private theorem row22847 : Covered 22847 22848 :=
  one (certified_pair (j:=22847) (d:=297) p8352862937 p8352863531 (by decide +kernel))
private theorem p56633 : Nat.Prime 56633 :=
  certified_prime (a:=3) (f:=[(2, 3), (7079, 1)]) (.cons p2 (.cons p7079 .nil)) (by decide +kernel)
private theorem p8353594033 : Nat.Prime 8353594033 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 4), (3, 1), (7, 1), (439, 1), (56633, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p439 (.cons p56633 .nil))))) (by decide +kernel)
private theorem p110849 : Nat.Prime 110849 :=
  certified_prime (a:=3) (f:=[(2, 8), (433, 1)]) (.cons p2 (.cons p433 .nil)) (by decide +kernel)
private theorem p886793 : Nat.Prime 886793 :=
  certified_prime (a:=3) (f:=[(2, 3), (110849, 1)]) (.cons p2 (.cons p110849 .nil)) (by decide +kernel)
private theorem p1773587 : Nat.Prime 1773587 :=
  certified_prime (a:=2) (f:=[(2, 1), (886793, 1)]) (.cons p2 (.cons p886793 .nil)) (by decide +kernel)
private theorem p8353594771 : Nat.Prime 8353594771 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (157, 1), (1773587, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p157 (.cons p1773587 .nil))))) (by decide +kernel)
private theorem row22848 : Covered 22848 22849 :=
  one (certified_pair (j:=22848) (d:=369) p8353594033 p8353594771 (by decide +kernel))
private theorem p15569 : Nat.Prime 15569 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (139, 1)]) (.cons p2 (.cons p7 (.cons p139 .nil))) (by decide +kernel)
private theorem p8354325401 : Nat.Prime 8354325401 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 2), (2683, 1), (15569, 1)]) (.cons p2 (.cons p5 (.cons p2683 (.cons p15569 .nil)))) (by decide +kernel)
private theorem p44129 : Nat.Prime 44129 :=
  certified_prime (a:=3) (f:=[(2, 5), (7, 1), (197, 1)]) (.cons p2 (.cons p7 (.cons p197 .nil))) (by decide +kernel)
private theorem p219850679 : Nat.Prime 219850679 :=
  certified_prime (a:=11) (f:=[(2, 1), (47, 1), (53, 1), (44129, 1)]) (.cons p2 (.cons p47 (.cons p53 (.cons p44129 .nil)))) (by decide +kernel)
private theorem p8354325803 : Nat.Prime 8354325803 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (19, 1), (219850679, 1)]) (.cons p2 (.cons p19 (.cons p219850679 .nil))) (by decide +kernel)
private theorem row22849 : Covered 22849 22850 :=
  one (certified_pair (j:=22849) (d:=201) p8354325401 p8354325803 (by decide +kernel))
private theorem p31769 : Nat.Prime 31769 :=
  certified_prime (a:=6) (f:=[(2, 3), (11, 1), (19, 2)]) (.cons p2 (.cons p11 (.cons p19 .nil))) (by decide +kernel)
private theorem p5479 : Nat.Prime 5479 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p83 .nil)))) (by decide +kernel)
private theorem p131497 : Nat.Prime 131497 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (5479, 1)]) (.cons p2 (.cons p3 (.cons p5479 .nil))) (by decide +kernel)
private theorem p8355056387 : Nat.Prime 8355056387 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (31769, 1), (131497, 1)]) (.cons p2 (.cons p31769 (.cons p131497 .nil))) (by decide +kernel)
private theorem p5023 : Nat.Prime 5023 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p8355057281 : Nat.Prime 8355057281 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 7), (5, 1), (23, 1), (113, 1), (5023, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p113 (.cons p5023 .nil))))) (by decide +kernel)
private theorem row22850 : Covered 22850 22851 :=
  one (certified_pair (j:=22850) (d:=447) p8355056387 p8355057281 (by decide +kernel))
private theorem p43541 : Nat.Prime 43541 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (311, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p311 .nil)))) (by decide +kernel)
private theorem p87083 : Nat.Prime 87083 :=
  certified_prime (a:=2) (f:=[(2, 1), (43541, 1)]) (.cons p2 (.cons p43541 .nil)) (by decide +kernel)
private theorem p8355788017 : Nat.Prime 8355788017 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 4), (3, 1), (1999, 1), (87083, 1)]) (.cons p2 (.cons p3 (.cons p1999 (.cons p87083 .nil)))) (by decide +kernel)
private theorem p2539 : Nat.Prime 2539 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p77368409 : Nat.Prime 77368409 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (293, 1), (2539, 1)]) (.cons p2 (.cons p13 (.cons p293 (.cons p2539 .nil)))) (by decide +kernel)
private theorem p1392631363 : Nat.Prime 1392631363 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (77368409, 1)]) (.cons p2 (.cons p3 (.cons p77368409 .nil))) (by decide +kernel)
private theorem p8355788179 : Nat.Prime 8355788179 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (1392631363, 1)]) (.cons p2 (.cons p3 (.cons p1392631363 .nil))) (by decide +kernel)
private theorem row22851 : Covered 22851 22852 :=
  one (certified_pair (j:=22851) (d:=81) p8355788017 p8355788179 (by decide +kernel))
private theorem p28219 : Nat.Prime 28219 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (4703, 1)]) (.cons p2 (.cons p3 (.cons p4703 .nil))) (by decide +kernel)
private theorem p112877 : Nat.Prime 112877 :=
  certified_prime (a:=2) (f:=[(2, 2), (28219, 1)]) (.cons p2 (.cons p28219 .nil)) (by decide +kernel)
private theorem p903017 : Nat.Prime 903017 :=
  certified_prime (a:=3) (f:=[(2, 3), (112877, 1)]) (.cons p2 (.cons p112877 .nil)) (by decide +kernel)
private theorem p8356519319 : Nat.Prime 8356519319 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (7, 1), (661, 1), (903017, 1)]) (.cons p2 (.cons p7 (.cons p661 (.cons p903017 .nil)))) (by decide +kernel)
private theorem p8356519469 : Nat.Prime 8356519469 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 1), (41, 1), (499, 1), (9283, 1)]) (.cons p2 (.cons p11 (.cons p41 (.cons p499 (.cons p9283 .nil))))) (by decide +kernel)
private theorem row22852 : Covered 22852 22853 :=
  one (certified_pair (j:=22852) (d:=75) p8356519319 p8356519469 (by decide +kernel))
private theorem p61091 : Nat.Prime 61091 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (41, 1), (149, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p149 .nil)))) (by decide +kernel)
private theorem p4398553 : Nat.Prime 4398553 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (61091, 1)]) (.cons p2 (.cons p3 (.cons p61091 .nil))) (by decide +kernel)
private theorem p8357250701 : Nat.Prime 8357250701 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (5, 2), (19, 1), (4398553, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p4398553 .nil)))) (by decide +kernel)
private theorem p13553 : Nat.Prime 13553 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (11, 2)]) (.cons p2 (.cons p7 (.cons p11 .nil))) (by decide +kernel)
private theorem p27107 : Nat.Prime 27107 :=
  certified_prime (a:=2) (f:=[(2, 1), (13553, 1)]) (.cons p2 (.cons p13553 .nil)) (by decide +kernel)
private theorem p154153 : Nat.Prime 154153 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (2141, 1)]) (.cons p2 (.cons p3 (.cons p2141 .nil))) (by decide +kernel)
private theorem p8357250743 : Nat.Prime 8357250743 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (27107, 1), (154153, 1)]) (.cons p2 (.cons p27107 (.cons p154153 .nil))) (by decide +kernel)
private theorem row22853 : Covered 22853 22854 :=
  one (certified_pair (j:=22853) (d:=21) p8357250701 p8357250743 (by decide +kernel))
private theorem p8357982001 : Nat.Prime 8357982001 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 4), (3, 1), (5, 3), (17, 1), (67, 1), (1223, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p67 (.cons p1223 .nil)))))) (by decide +kernel)
private theorem p73315633 : Nat.Prime 73315633 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (13, 1), (293, 1), (401, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p293 (.cons p401 .nil))))) (by decide +kernel)
private theorem p8357982163 : Nat.Prime 8357982163 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 1), (19, 1), (73315633, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p73315633 .nil)))) (by decide +kernel)
private theorem row22854 : Covered 22854 22855 :=
  one (certified_pair (j:=22854) (d:=81) p8357982001 p8357982163 (by decide +kernel))
private theorem p11131 : Nat.Prime 11131 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p53 .nil))))) (by decide +kernel)
private theorem p18773 : Nat.Prime 18773 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (19, 2)]) (.cons p2 (.cons p13 (.cons p19 .nil))) (by decide +kernel)
private theorem p37547 : Nat.Prime 37547 :=
  certified_prime (a:=2) (f:=[(2, 1), (18773, 1)]) (.cons p2 (.cons p18773 .nil)) (by decide +kernel)
private theorem p8358713141 : Nat.Prime 8358713141 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (5, 1), (11131, 1), (37547, 1)]) (.cons p2 (.cons p5 (.cons p11131 (.cons p37547 .nil)))) (by decide +kernel)
private theorem p1523089 : Nat.Prime 1523089 :=
  certified_prime (a:=33) (f:=[(2, 4), (3, 2), (7, 1), (1511, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1511 .nil)))) (by decide +kernel)
private theorem p6092357 : Nat.Prime 6092357 :=
  certified_prime (a:=2) (f:=[(2, 2), (1523089, 1)]) (.cons p2 (.cons p1523089 .nil)) (by decide +kernel)
private theorem p4179356903 : Nat.Prime 4179356903 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 3), (6092357, 1)]) (.cons p2 (.cons p7 (.cons p6092357 .nil))) (by decide +kernel)
private theorem p8358713807 : Nat.Prime 8358713807 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (4179356903, 1)]) (.cons p2 (.cons p4179356903 .nil)) (by decide +kernel)
private theorem row22855 : Covered 22855 22856 :=
  one (certified_pair (j:=22855) (d:=333) p8358713141 p8358713807 (by decide +kernel))
private theorem p58109 : Nat.Prime 58109 :=
  certified_prime (a:=2) (f:=[(2, 2), (73, 1), (199, 1)]) (.cons p2 (.cons p73 (.cons p199 .nil))) (by decide +kernel)
private theorem p8359444523 : Nat.Prime 8359444523 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (11, 1), (13, 1), (503, 1), (58109, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p503 (.cons p58109 .nil))))) (by decide +kernel)
private theorem p24300713 : Nat.Prime 24300713 :=
  certified_prime (a:=5) (f:=[(2, 3), (37, 1), (53, 1), (1549, 1)]) (.cons p2 (.cons p37 (.cons p53 (.cons p1549 .nil)))) (by decide +kernel)
private theorem p8359445273 : Nat.Prime 8359445273 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (43, 1), (24300713, 1)]) (.cons p2 (.cons p43 (.cons p24300713 .nil))) (by decide +kernel)
private theorem row22856 : Covered 22856 22857 :=
  one (certified_pair (j:=22856) (d:=375) p8359444523 p8359445273 (by decide +kernel))
private theorem p11593 : Nat.Prime 11593 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (7, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 .nil)))) (by decide +kernel)
private theorem p8360176021 : Nat.Prime 8360176021 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (17, 1), (101, 1), (11593, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p17 (.cons p101 (.cons p11593 .nil))))))) (by decide +kernel)
private theorem p23222713 : Nat.Prime 23222713 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (19, 1), (127, 1), (401, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p127 (.cons p401 .nil))))) (by decide +kernel)
private theorem p1393362781 : Nat.Prime 1393362781 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (23222713, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23222713 .nil)))) (by decide +kernel)
private theorem p8360176687 : Nat.Prime 8360176687 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (1393362781, 1)]) (.cons p2 (.cons p3 (.cons p1393362781 .nil))) (by decide +kernel)
private theorem row22857 : Covered 22857 22858 :=
  one (certified_pair (j:=22857) (d:=333) p8360176021 p8360176687 (by decide +kernel))
private theorem p3363197 : Nat.Prime 3363197 :=
  certified_prime (a:=2) (f:=[(2, 2), (601, 1), (1399, 1)]) (.cons p2 (.cons p601 (.cons p1399 .nil))) (by decide +kernel)
private theorem p8360907743 : Nat.Prime 8360907743 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (11, 1), (113, 1), (3363197, 1)]) (.cons p2 (.cons p11 (.cons p113 (.cons p3363197 .nil)))) (by decide +kernel)
private theorem p25609 : Nat.Prime 25609 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (11, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p97 .nil)))) (by decide +kernel)
private theorem p102437 : Nat.Prime 102437 :=
  certified_prime (a:=2) (f:=[(2, 2), (25609, 1)]) (.cons p2 (.cons p25609 .nil)) (by decide +kernel)
private theorem p8360907941 : Nat.Prime 8360907941 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (11, 1), (53, 1), (102437, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p53 (.cons p102437 .nil)))))) (by decide +kernel)
private theorem row22858 : Covered 22858 22859 :=
  one (certified_pair (j:=22858) (d:=99) p8360907743 p8360907941 (by decide +kernel))
private theorem p23890397 : Nat.Prime 23890397 :=
  certified_prime (a:=2) (f:=[(2, 2), (1117, 1), (5347, 1)]) (.cons p2 (.cons p1117 (.cons p5347 .nil))) (by decide +kernel)
private theorem p8361638951 : Nat.Prime 8361638951 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 2), (7, 1), (23890397, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p23890397 .nil)))) (by decide +kernel)
private theorem p8857669 : Nat.Prime 8857669 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (23, 1), (67, 1), (479, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p67 (.cons p479 .nil))))) (by decide +kernel)
private theorem p35430677 : Nat.Prime 35430677 :=
  certified_prime (a:=2) (f:=[(2, 2), (8857669, 1)]) (.cons p2 (.cons p8857669 .nil)) (by decide +kernel)
private theorem p8361639773 : Nat.Prime 8361639773 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (59, 1), (35430677, 1)]) (.cons p2 (.cons p59 (.cons p35430677 .nil))) (by decide +kernel)
private theorem row22859 : Covered 22859 22860 :=
  one (certified_pair (j:=22859) (d:=411) p8361638951 p8361639773 (by decide +kernel))
private theorem p1489 : Nat.Prime 1489 :=
  certified_prime (a:=14) (f:=[(2, 4), (3, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p59561 : Nat.Prime 59561 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (1489, 1)]) (.cons p2 (.cons p5 (.cons p1489 .nil))) (by decide +kernel)
private theorem p1548587 : Nat.Prime 1548587 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (59561, 1)]) (.cons p2 (.cons p13 (.cons p59561 .nil))) (by decide +kernel)
private theorem p9291523 : Nat.Prime 9291523 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1548587, 1)]) (.cons p2 (.cons p3 (.cons p1548587 .nil))) (by decide +kernel)
private theorem p92915231 : Nat.Prime 92915231 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (9291523, 1)]) (.cons p2 (.cons p5 (.cons p9291523 .nil))) (by decide +kernel)
private theorem p8362370791 : Nat.Prime 8362370791 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (92915231, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p92915231 .nil)))) (by decide +kernel)
private theorem p5981 : Nat.Prime 5981 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (13, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p23 .nil)))) (by decide +kernel)
private theorem p8362371037 : Nat.Prime 8362371037 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (37, 1), (47, 1), (67, 1), (5981, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p47 (.cons p67 (.cons p5981 .nil)))))) (by decide +kernel)
private theorem row22860 : Covered 22860 22861 :=
  one (certified_pair (j:=22860) (d:=123) p8362370791 p8362371037 (by decide +kernel))
private theorem p3527 : Nat.Prime 3527 :=
  certified_prime (a:=5) (f:=[(2, 1), (41, 1), (43, 1)]) (.cons p2 (.cons p41 (.cons p43 .nil))) (by decide +kernel)
private theorem p7057 : Nat.Prime 7057 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (7, 2)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p169369 : Nat.Prime 169369 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (7057, 1)]) (.cons p2 (.cons p3 (.cons p7057 .nil))) (by decide +kernel)
private theorem p8363102483 : Nat.Prime 8363102483 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (3527, 1), (169369, 1)]) (.cons p2 (.cons p7 (.cons p3527 (.cons p169369 .nil)))) (by decide +kernel)
private theorem p869707 : Nat.Prime 869707 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (19, 1), (2543, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p2543 .nil)))) (by decide +kernel)
private theorem p8363102513 : Nat.Prime 8363102513 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (601, 1), (869707, 1)]) (.cons p2 (.cons p601 (.cons p869707 .nil))) (by decide +kernel)
private theorem row22861 : Covered 22861 22862 :=
  one (certified_pair (j:=22861) (d:=15) p8363102483 p8363102513 (by decide +kernel))
private theorem p4999 : Nat.Prime 4999 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 2), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p1169767 : Nat.Prime 1169767 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (13, 1), (4999, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p4999 .nil)))) (by decide +kernel)
private theorem p8363834051 : Nat.Prime 8363834051 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (5, 2), (11, 1), (13, 1), (1169767, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p13 (.cons p1169767 .nil))))) (by decide +kernel)
private theorem p811 : Nat.Prime 811 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p8111 : Nat.Prime 8111 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (811, 1)]) (.cons p2 (.cons p5 (.cons p811 .nil))) (by decide +kernel)
private theorem p308219 : Nat.Prime 308219 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (8111, 1)]) (.cons p2 (.cons p19 (.cons p8111 .nil))) (by decide +kernel)
private theorem p2465753 : Nat.Prime 2465753 :=
  certified_prime (a:=3) (f:=[(2, 3), (308219, 1)]) (.cons p2 (.cons p308219 .nil)) (by decide +kernel)
private theorem p8363834177 : Nat.Prime 8363834177 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 6), (53, 1), (2465753, 1)]) (.cons p2 (.cons p53 (.cons p2465753 .nil))) (by decide +kernel)
private theorem row22862 : Covered 22862 22863 :=
  one (certified_pair (j:=22862) (d:=63) p8363834051 p8363834177 (by decide +kernel))
private theorem p4073 : Nat.Prime 4073 :=
  certified_prime (a:=3) (f:=[(2, 3), (509, 1)]) (.cons p2 (.cons p509 .nil)) (by decide +kernel)
private theorem p8147 : Nat.Prime 8147 :=
  certified_prime (a:=2) (f:=[(2, 1), (4073, 1)]) (.cons p2 (.cons p4073 .nil)) (by decide +kernel)
private theorem p48883 : Nat.Prime 48883 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (8147, 1)]) (.cons p2 (.cons p3 (.cons p8147 .nil))) (by decide +kernel)
private theorem p8364565663 : Nat.Prime 8364565663 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (19, 2), (79, 1), (48883, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p79 (.cons p48883 .nil))))) (by decide +kernel)
private theorem p12799 : Nat.Prime 12799 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 4), (79, 1)]) (.cons p2 (.cons p3 (.cons p79 .nil))) (by decide +kernel)
private theorem p51197 : Nat.Prime 51197 :=
  certified_prime (a:=2) (f:=[(2, 2), (12799, 1)]) (.cons p2 (.cons p12799 .nil)) (by decide +kernel)
private theorem p8364565861 : Nat.Prime 8364565861 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (389, 1), (51197, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p389 (.cons p51197 .nil)))))) (by decide +kernel)
private theorem row22863 : Covered 22863 22864 :=
  one (certified_pair (j:=22863) (d:=99) p8364565663 p8364565861 (by decide +kernel))
private theorem p4297 : Nat.Prime 4297 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (179, 1)]) (.cons p2 (.cons p3 (.cons p179 .nil))) (by decide +kernel)
private theorem p18719 : Nat.Prime 18719 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 2), (191, 1)]) (.cons p2 (.cons p7 (.cons p191 .nil))) (by decide +kernel)
private theorem p8365296473 : Nat.Prime 8365296473 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (13, 1), (4297, 1), (18719, 1)]) (.cons p2 (.cons p13 (.cons p4297 (.cons p18719 .nil)))) (by decide +kernel)
private theorem p9337 : Nat.Prime 9337 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (389, 1)]) (.cons p2 (.cons p3 (.cons p389 .nil))) (by decide +kernel)
private theorem p8365298411 : Nat.Prime 8365298411 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (9337, 1), (12799, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p9337 (.cons p12799 .nil))))) (by decide +kernel)
private theorem row22864 : Covered 22864 22865 :=
  one (certified_pair (j:=22864) (d:=969) p8365296473 p8365298411 (by decide +kernel))
private theorem p23561 : Nat.Prime 23561 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (19, 1), (31, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p31 .nil)))) (by decide +kernel)
private theorem p47123 : Nat.Prime 47123 :=
  certified_prime (a:=2) (f:=[(2, 1), (23561, 1)]) (.cons p2 (.cons p23561 .nil)) (by decide +kernel)
private theorem p8366028929 : Nat.Prime 8366028929 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 7), (19, 1), (73, 1), (47123, 1)]) (.cons p2 (.cons p19 (.cons p73 (.cons p47123 .nil)))) (by decide +kernel)
private theorem p27162433 : Nat.Prime 27162433 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 3), (11, 1), (1429, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p1429 .nil)))) (by decide +kernel)
private theorem p597573527 : Nat.Prime 597573527 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (27162433, 1)]) (.cons p2 (.cons p11 (.cons p27162433 .nil))) (by decide +kernel)
private theorem p8366029379 : Nat.Prime 8366029379 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (597573527, 1)]) (.cons p2 (.cons p7 (.cons p597573527 .nil))) (by decide +kernel)
private theorem row22865 : Covered 22865 22866 :=
  one (certified_pair (j:=22865) (d:=225) p8366028929 p8366029379 (by decide +kernel))
private theorem p6053 : Nat.Prime 6053 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (89, 1)]) (.cons p2 (.cons p17 (.cons p89 .nil))) (by decide +kernel)
private theorem p12107 : Nat.Prime 12107 :=
  certified_prime (a:=2) (f:=[(2, 1), (6053, 1)]) (.cons p2 (.cons p6053 .nil)) (by decide +kernel)
private theorem p8366760277 : Nat.Prime 8366760277 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (19, 1), (433, 1), (12107, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p433 (.cons p12107 .nil)))))) (by decide +kernel)
private theorem p45949 : Nat.Prime 45949 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (547, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p547 .nil)))) (by decide +kernel)
private theorem p1394460253 : Nat.Prime 1394460253 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (281, 1), (45949, 1)]) (.cons p2 (.cons p3 (.cons p281 (.cons p45949 .nil)))) (by decide +kernel)
private theorem p8366761519 : Nat.Prime 8366761519 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 1), (1394460253, 1)]) (.cons p2 (.cons p3 (.cons p1394460253 .nil))) (by decide +kernel)
private theorem row22866 : Covered 22866 22867 :=
  one (certified_pair (j:=22866) (d:=621) p8366760277 p8366761519 (by decide +kernel))
private theorem p5653 : Nat.Prime 5653 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (157, 1)]) (.cons p2 (.cons p3 (.cons p157 .nil))) (by decide +kernel)
private theorem p56531 : Nat.Prime 56531 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (5653, 1)]) (.cons p2 (.cons p5 (.cons p5653 .nil))) (by decide +kernel)
private theorem p95085143 : Nat.Prime 95085143 :=
  certified_prime (a:=5) (f:=[(2, 1), (29, 2), (56531, 1)]) (.cons p2 (.cons p29 (.cons p56531 .nil))) (by decide +kernel)
private theorem p190170287 : Nat.Prime 190170287 :=
  certified_prime (a:=5) (f:=[(2, 1), (95085143, 1)]) (.cons p2 (.cons p95085143 .nil)) (by decide +kernel)
private theorem p8367492629 : Nat.Prime 8367492629 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 1), (190170287, 1)]) (.cons p2 (.cons p11 (.cons p190170287 .nil))) (by decide +kernel)
private theorem p556793 : Nat.Prime 556793 :=
  certified_prime (a:=3) (f:=[(2, 3), (79, 1), (881, 1)]) (.cons p2 (.cons p79 (.cons p881 .nil))) (by decide +kernel)
private theorem p1113587 : Nat.Prime 1113587 :=
  certified_prime (a:=2) (f:=[(2, 1), (556793, 1)]) (.cons p2 (.cons p556793 .nil)) (by decide +kernel)
private theorem p8367492719 : Nat.Prime 8367492719 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (13, 1), (17, 2), (1113587, 1)]) (.cons p2 (.cons p13 (.cons p17 (.cons p1113587 .nil)))) (by decide +kernel)
private theorem row22867 : Covered 22867 22868 :=
  one (certified_pair (j:=22867) (d:=45) p8367492629 p8367492719 (by decide +kernel))
private theorem p2092056079 : Nat.Prime 2092056079 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (7, 2), (41, 1), (197, 1), (881, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p41 (.cons p197 (.cons p881 .nil)))))) (by decide +kernel)
private theorem p8368224317 : Nat.Prime 8368224317 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (2092056079, 1)]) (.cons p2 (.cons p2092056079 .nil)) (by decide +kernel)
private theorem p18089 : Nat.Prime 18089 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (17, 1), (19, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p19 .nil)))) (by decide +kernel)
private theorem p8368224647 : Nat.Prime 8368224647 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (313, 1), (739, 1), (18089, 1)]) (.cons p2 (.cons p313 (.cons p739 (.cons p18089 .nil)))) (by decide +kernel)
private theorem row22868 : Covered 22868 22869 :=
  one (certified_pair (j:=22868) (d:=165) p8368224317 p8368224647 (by decide +kernel))
private theorem p919 : Nat.Prime 919 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 3), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p374953 : Nat.Prime 374953 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (17, 1), (919, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p919 .nil)))) (by decide +kernel)
private theorem p2249719 : Nat.Prime 2249719 :=
  certified_prime (a:=29) (f:=[(2, 1), (3, 1), (374953, 1)]) (.cons p2 (.cons p3 (.cons p374953 .nil))) (by decide +kernel)
private theorem p8998877 : Nat.Prime 8998877 :=
  certified_prime (a:=2) (f:=[(2, 2), (2249719, 1)]) (.cons p2 (.cons p2249719 .nil)) (by decide +kernel)
private theorem p8368955611 : Nat.Prime 8368955611 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (31, 1), (8998877, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 (.cons p8998877 .nil))))) (by decide +kernel)
private theorem p2411 : Nat.Prime 2411 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (241, 1)]) (.cons p2 (.cons p5 (.cons p241 .nil))) (by decide +kernel)
private theorem p19289 : Nat.Prime 19289 :=
  certified_prime (a:=3) (f:=[(2, 3), (2411, 1)]) (.cons p2 (.cons p2411 .nil)) (by decide +kernel)
private theorem p348706543 : Nat.Prime 348706543 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (23, 1), (131, 1), (19289, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p131 (.cons p19289 .nil))))) (by decide +kernel)
private theorem p8368957033 : Nat.Prime 8368957033 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 3), (3, 1), (348706543, 1)]) (.cons p2 (.cons p3 (.cons p348706543 .nil))) (by decide +kernel)
private theorem row22869 : Covered 22869 22870 :=
  one (certified_pair (j:=22869) (d:=711) p8368955611 p8368957033 (by decide +kernel))
private theorem p3593 : Nat.Prime 3593 :=
  certified_prime (a:=3) (f:=[(2, 3), (449, 1)]) (.cons p2 (.cons p449 .nil)) (by decide +kernel)
private theorem p826391 : Nat.Prime 826391 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (23, 1), (3593, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p3593 .nil)))) (by decide +kernel)
private theorem p348737003 : Nat.Prime 348737003 :=
  certified_prime (a:=2) (f:=[(2, 1), (211, 1), (826391, 1)]) (.cons p2 (.cons p211 (.cons p826391 .nil))) (by decide +kernel)
private theorem p2092422019 : Nat.Prime 2092422019 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (348737003, 1)]) (.cons p2 (.cons p3 (.cons p348737003 .nil))) (by decide +kernel)
private theorem p8369688077 : Nat.Prime 8369688077 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (2092422019, 1)]) (.cons p2 (.cons p2092422019 .nil)) (by decide +kernel)
private theorem p13049 : Nat.Prime 13049 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (233, 1)]) (.cons p2 (.cons p7 (.cons p233 .nil))) (by decide +kernel)
private theorem p26099 : Nat.Prime 26099 :=
  certified_prime (a:=2) (f:=[(2, 1), (13049, 1)]) (.cons p2 (.cons p13049 .nil)) (by decide +kernel)
private theorem p8017 : Nat.Prime 8017 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (167, 1)]) (.cons p2 (.cons p3 (.cons p167 .nil))) (by decide +kernel)
private theorem p32069 : Nat.Prime 32069 :=
  certified_prime (a:=2) (f:=[(2, 2), (8017, 1)]) (.cons p2 (.cons p8017 .nil)) (by decide +kernel)
private theorem p8369688311 : Nat.Prime 8369688311 :=
  certified_prime_with_fuel (fuel:=33) (a:=31) (f:=[(2, 1), (5, 1), (26099, 1), (32069, 1)]) (.cons p2 (.cons p5 (.cons p26099 (.cons p32069 .nil)))) (by decide +kernel)
private theorem row22870 : Covered 22870 22871 :=
  one (certified_pair (j:=22870) (d:=117) p8369688077 p8369688311 (by decide +kernel))
private theorem p18217 : Nat.Prime 18217 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (11, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p23 .nil)))) (by decide +kernel)
private theorem p8370420029 : Nat.Prime 8370420029 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (313, 1), (367, 1), (18217, 1)]) (.cons p2 (.cons p313 (.cons p367 (.cons p18217 .nil)))) (by decide +kernel)
private theorem p3868031 : Nat.Prime 3868031 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (613, 1), (631, 1)]) (.cons p2 (.cons p5 (.cons p613 (.cons p631 .nil)))) (by decide +kernel)
private theorem p7736063 : Nat.Prime 7736063 :=
  certified_prime (a:=5) (f:=[(2, 1), (3868031, 1)]) (.cons p2 (.cons p3868031 .nil)) (by decide +kernel)
private theorem p8370420167 : Nat.Prime 8370420167 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (541, 1), (7736063, 1)]) (.cons p2 (.cons p541 (.cons p7736063 .nil))) (by decide +kernel)
private theorem row22871 : Covered 22871 22872 :=
  one (certified_pair (j:=22871) (d:=69) p8370420029 p8370420167 (by decide +kernel))
private theorem p232531993 : Nat.Prime 232531993 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (7, 1), (11, 2), (31, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p31 (.cons p41 .nil)))))) (by decide +kernel)
private theorem p8371151749 : Nat.Prime 8371151749 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 2), (232531993, 1)]) (.cons p2 (.cons p3 (.cons p232531993 .nil))) (by decide +kernel)
private theorem p15797 : Nat.Prime 15797 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (359, 1)]) (.cons p2 (.cons p11 (.cons p359 .nil))) (by decide +kernel)
private theorem p1516513 : Nat.Prime 1516513 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (15797, 1)]) (.cons p2 (.cons p3 (.cons p15797 .nil))) (by decide +kernel)
private theorem p15165131 : Nat.Prime 15165131 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (1516513, 1)]) (.cons p2 (.cons p5 (.cons p1516513 .nil))) (by decide +kernel)
private theorem p1395192053 : Nat.Prime 1395192053 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 1), (15165131, 1)]) (.cons p2 (.cons p23 (.cons p15165131 .nil))) (by decide +kernel)
private theorem p8371152319 : Nat.Prime 8371152319 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (1395192053, 1)]) (.cons p2 (.cons p3 (.cons p1395192053 .nil))) (by decide +kernel)
private theorem row22872 : Covered 22872 22873 :=
  one (certified_pair (j:=22872) (d:=285) p8371151749 p8371152319 (by decide +kernel))
private theorem p1777 : Nat.Prime 1777 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p37 .nil))) (by decide +kernel)
private theorem p10663 : Nat.Prime 10663 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1777, 1)]) (.cons p2 (.cons p3 (.cons p1777 .nil))) (by decide +kernel)
private theorem p8371883843 : Nat.Prime 8371883843 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (10663, 1), (56081, 1)]) (.cons p2 (.cons p7 (.cons p10663 (.cons p56081 .nil)))) (by decide +kernel)
private theorem p12329 : Nat.Prime 12329 :=
  certified_prime (a:=3) (f:=[(2, 3), (23, 1), (67, 1)]) (.cons p2 (.cons p23 (.cons p67 .nil))) (by decide +kernel)
private theorem p8371884161 : Nat.Prime 8371884161 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 7), (5, 1), (1061, 1), (12329, 1)]) (.cons p2 (.cons p5 (.cons p1061 (.cons p12329 .nil)))) (by decide +kernel)
private theorem row22873 : Covered 22873 22874 :=
  one (certified_pair (j:=22873) (d:=159) p8371883843 p8371884161 (by decide +kernel))
private theorem p1783 : Nat.Prime 1783 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 4), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p1889981 : Nat.Prime 1889981 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (53, 1), (1783, 1)]) (.cons p2 (.cons p5 (.cons p53 (.cons p1783 .nil)))) (by decide +kernel)
private theorem p8372615831 : Nat.Prime 8372615831 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 1), (5, 1), (443, 1), (1889981, 1)]) (.cons p2 (.cons p5 (.cons p443 (.cons p1889981 .nil)))) (by decide +kernel)
private theorem p218287 : Nat.Prime 218287 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (67, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p67 (.cons p181 .nil)))) (by decide +kernel)
private theorem p8372616173 : Nat.Prime 8372616173 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (43, 1), (223, 1), (218287, 1)]) (.cons p2 (.cons p43 (.cons p223 (.cons p218287 .nil)))) (by decide +kernel)
private theorem row22874 : Covered 22874 22875 :=
  one (certified_pair (j:=22874) (d:=171) p8372615831 p8372616173 (by decide +kernel))
private theorem p6673 : Nat.Prime 6673 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p139 .nil))) (by decide +kernel)
private theorem p8373347131 : Nat.Prime 8373347131 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (151, 1), (277, 1), (6673, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p151 (.cons p277 (.cons p6673 .nil)))))) (by decide +kernel)
private theorem p3143149 : Nat.Prime 3143149 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (103, 1), (2543, 1)]) (.cons p2 (.cons p3 (.cons p103 (.cons p2543 .nil)))) (by decide +kernel)
private theorem p8373348937 : Nat.Prime 8373348937 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 2), (37, 1), (3143149, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p3143149 .nil)))) (by decide +kernel)
private theorem row22875 : Covered 22875 22876 :=
  one (certified_pair (j:=22875) (d:=903) p8373347131 p8373348937 (by decide +kernel))
private theorem p3673 : Nat.Prime 3673 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p3257 : Nat.Prime 3257 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (37, 1)]) (.cons p2 (.cons p11 (.cons p37 .nil))) (by decide +kernel)
private theorem p1139951 : Nat.Prime 1139951 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (7, 1), (3257, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p3257 .nil)))) (by decide +kernel)
private theorem p8374080047 : Nat.Prime 8374080047 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3673, 1), (1139951, 1)]) (.cons p2 (.cons p3673 (.cons p1139951 .nil))) (by decide +kernel)
private theorem p299074291 : Nat.Prime 299074291 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (23, 1), (149, 1), (2909, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p149 (.cons p2909 .nil)))))) (by decide +kernel)
private theorem p8374080149 : Nat.Prime 8374080149 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (299074291, 1)]) (.cons p2 (.cons p7 (.cons p299074291 .nil))) (by decide +kernel)
private theorem row22876 : Covered 22876 22877 :=
  one (certified_pair (j:=22876) (d:=51) p8374080047 p8374080149 (by decide +kernel))
private theorem p6199 : Nat.Prime 6199 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1033, 1)]) (.cons p2 (.cons p3 (.cons p1033 .nil))) (by decide +kernel)
private theorem p23293 : Nat.Prime 23293 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (647, 1)]) (.cons p2 (.cons p3 (.cons p647 .nil))) (by decide +kernel)
private theorem p8374811807 : Nat.Prime 8374811807 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (29, 1), (6199, 1), (23293, 1)]) (.cons p2 (.cons p29 (.cons p6199 (.cons p23293 .nil)))) (by decide +kernel)
private theorem p55691 : Nat.Prime 55691 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (5569, 1)]) (.cons p2 (.cons p5 (.cons p5569 .nil))) (by decide +kernel)
private theorem p8374812581 : Nat.Prime 8374812581 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (73, 1), (103, 1), (55691, 1)]) (.cons p2 (.cons p5 (.cons p73 (.cons p103 (.cons p55691 .nil))))) (by decide +kernel)
private theorem row22877 : Covered 22877 22878 :=
  one (certified_pair (j:=22877) (d:=387) p8374811807 p8374812581 (by decide +kernel))
private theorem p6791 : Nat.Prime 6791 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (97, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p97 .nil)))) (by decide +kernel)
private theorem p8375544031 : Nat.Prime 8375544031 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 2), (839, 1), (6791, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p839 (.cons p6791 .nil)))))) (by decide +kernel)
private theorem p274033 : Nat.Prime 274033 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (11, 1), (173, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p173 .nil)))) (by decide +kernel)
private theorem p8375544613 : Nat.Prime 8375544613 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 3), (283, 1), (274033, 1)]) (.cons p2 (.cons p3 (.cons p283 (.cons p274033 .nil)))) (by decide +kernel)
private theorem row22878 : Covered 22878 22879 :=
  one (certified_pair (j:=22878) (d:=291) p8375544031 p8375544613 (by decide +kernel))
private theorem p5483 : Nat.Prime 5483 :=
  certified_prime (a:=2) (f:=[(2, 1), (2741, 1)]) (.cons p2 (.cons p2741 .nil)) (by decide +kernel)
private theorem p1228193 : Nat.Prime 1228193 :=
  certified_prime (a:=5) (f:=[(2, 5), (7, 1), (5483, 1)]) (.cons p2 (.cons p7 (.cons p5483 .nil))) (by decide +kernel)
private theorem p135101231 : Nat.Prime 135101231 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (11, 1), (1228193, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p1228193 .nil)))) (by decide +kernel)
private theorem p8376276323 : Nat.Prime 8376276323 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (31, 1), (135101231, 1)]) (.cons p2 (.cons p31 (.cons p135101231 .nil))) (by decide +kernel)
private theorem p95707 : Nat.Prime 95707 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (13, 1), (409, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p409 .nil)))) (by decide +kernel)
private theorem p8376276641 : Nat.Prime 8376276641 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (5, 1), (547, 1), (95707, 1)]) (.cons p2 (.cons p5 (.cons p547 (.cons p95707 .nil)))) (by decide +kernel)
private theorem row22879 : Covered 22879 22880 :=
  one (certified_pair (j:=22879) (d:=159) p8376276323 p8376276641 (by decide +kernel))
private theorem p2393431 : Nat.Prime 2393431 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (17, 1), (19, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p17 (.cons p19 .nil)))))) (by decide +kernel)
private theorem p167540171 : Nat.Prime 167540171 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (2393431, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p2393431 .nil)))) (by decide +kernel)
private theorem p8377008551 : Nat.Prime 8377008551 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 2), (167540171, 1)]) (.cons p2 (.cons p5 (.cons p167540171 .nil))) (by decide +kernel)
private theorem p988321 : Nat.Prime 988321 :=
  certified_prime (a:=14) (f:=[(2, 5), (3, 1), (5, 1), (29, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p71 .nil))))) (by decide +kernel)
private theorem p8377008797 : Nat.Prime 8377008797 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (13, 1), (163, 1), (988321, 1)]) (.cons p2 (.cons p13 (.cons p163 (.cons p988321 .nil)))) (by decide +kernel)
private theorem row22880 : Covered 22880 22881 :=
  one (certified_pair (j:=22880) (d:=123) p8377008551 p8377008797 (by decide +kernel))
private theorem p66949 : Nat.Prime 66949 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (7, 1), (797, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p797 .nil)))) (by decide +kernel)
private theorem p803389 : Nat.Prime 803389 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (66949, 1)]) (.cons p2 (.cons p3 (.cons p66949 .nil))) (by decide +kernel)
private theorem p8377740493 : Nat.Prime 8377740493 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (79, 1), (803389, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p79 (.cons p803389 .nil))))) (by decide +kernel)
private theorem p629243 : Nat.Prime 629243 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (29, 1), (571, 1)]) (.cons p2 (.cons p19 (.cons p29 (.cons p571 .nil)))) (by decide +kernel)
private theorem p8377741303 : Nat.Prime 8377741303 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (317, 1), (629243, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p317 (.cons p629243 .nil))))) (by decide +kernel)
private theorem row22881 : Covered 22881 22882 :=
  one (certified_pair (j:=22881) (d:=405) p8377740493 p8377741303 (by decide +kernel))
private theorem p4391 : Nat.Prime 4391 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (439, 1)]) (.cons p2 (.cons p5 (.cons p439 .nil))) (by decide +kernel)
private theorem p8783 : Nat.Prime 8783 :=
  certified_prime (a:=5) (f:=[(2, 1), (4391, 1)]) (.cons p2 (.cons p4391 .nil)) (by decide +kernel)
private theorem p8378472587 : Nat.Prime 8378472587 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (11, 1), (131, 1), (331, 1), (8783, 1)]) (.cons p2 (.cons p11 (.cons p131 (.cons p331 (.cons p8783 .nil))))) (by decide +kernel)
private theorem p7789 : Nat.Prime 7789 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p59 .nil)))) (by decide +kernel)
private theorem p3878923 : Nat.Prime 3878923 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (83, 1), (7789, 1)]) (.cons p2 (.cons p3 (.cons p83 (.cons p7789 .nil)))) (by decide +kernel)
private theorem p209461843 : Nat.Prime 209461843 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 3), (3878923, 1)]) (.cons p2 (.cons p3 (.cons p3878923 .nil))) (by decide +kernel)
private theorem p8378473721 : Nat.Prime 8378473721 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (209461843, 1)]) (.cons p2 (.cons p5 (.cons p209461843 .nil))) (by decide +kernel)
private theorem row22882 : Covered 22882 22883 :=
  one (certified_pair (j:=22882) (d:=567) p8378472587 p8378473721 (by decide +kernel))
private theorem p1181 : Nat.Prime 1181 :=
  certified_prime (a:=7) (f:=[(2, 2), (5, 1), (59, 1)]) (.cons p2 (.cons p5 (.cons p59 .nil))) (by decide +kernel)
private theorem p5279 : Nat.Prime 5279 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (13, 1), (29, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p29 .nil)))) (by decide +kernel)
private theorem p221719 : Nat.Prime 221719 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (7, 1), (5279, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p5279 .nil)))) (by decide +kernel)
private theorem p523700279 : Nat.Prime 523700279 :=
  certified_prime (a:=7) (f:=[(2, 1), (1181, 1), (221719, 1)]) (.cons p2 (.cons p1181 (.cons p221719 .nil))) (by decide +kernel)
private theorem p4189602233 : Nat.Prime 4189602233 :=
  certified_prime (a:=3) (f:=[(2, 3), (523700279, 1)]) (.cons p2 (.cons p523700279 .nil)) (by decide +kernel)
private theorem p8379204467 : Nat.Prime 8379204467 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (4189602233, 1)]) (.cons p2 (.cons p4189602233 .nil)) (by decide +kernel)
private theorem p49843 : Nat.Prime 49843 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (13, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p71 .nil)))) (by decide +kernel)
private theorem p8379206417 : Nat.Prime 8379206417 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 4), (7, 1), (19, 1), (79, 1), (49843, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p79 (.cons p49843 .nil))))) (by decide +kernel)
private theorem row22883 : Covered 22883 22884 :=
  one (certified_pair (j:=22883) (d:=975) p8379204467 p8379206417 (by decide +kernel))
private theorem p42391 : Nat.Prime 42391 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (5, 1), (157, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p157 .nil)))) (by decide +kernel)
private theorem p8379937663 : Nat.Prime 8379937663 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (47, 1), (701, 1), (42391, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p701 (.cons p42391 .nil))))) (by decide +kernel)
private theorem p27673 : Nat.Prime 27673 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (1153, 1)]) (.cons p2 (.cons p3 (.cons p1153 .nil))) (by decide +kernel)
private theorem p8379937861 : Nat.Prime 8379937861 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 2), (103, 1), (27673, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p103 (.cons p27673 .nil)))))) (by decide +kernel)
private theorem row22884 : Covered 22884 22885 :=
  one (certified_pair (j:=22884) (d:=99) p8379937663 p8379937861 (by decide +kernel))
private theorem p16116673 : Nat.Prime 16116673 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 1), (11, 1), (13, 1), (587, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p587 .nil))))) (by decide +kernel)
private theorem p8380669961 : Nat.Prime 8380669961 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (13, 1), (16116673, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p16116673 .nil)))) (by decide +kernel)
private theorem p98689 : Nat.Prime 98689 :=
  certified_prime (a:=7) (f:=[(2, 7), (3, 1), (257, 1)]) (.cons p2 (.cons p3 (.cons p257 .nil))) (by decide +kernel)
private theorem p21711581 : Nat.Prime 21711581 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (98689, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p98689 .nil)))) (by decide +kernel)
private theorem p8380670267 : Nat.Prime 8380670267 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (193, 1), (21711581, 1)]) (.cons p2 (.cons p193 (.cons p21711581 .nil))) (by decide +kernel)
private theorem row22885 : Covered 22885 22886 :=
  one (certified_pair (j:=22885) (d:=153) p8380669961 p8380670267 (by decide +kernel))
private theorem p1471 : Nat.Prime 1471 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (7, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p405997 : Nat.Prime 405997 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (23, 1), (1471, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p1471 .nil)))) (by decide +kernel)
private theorem p8381402069 : Nat.Prime 8381402069 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (13, 1), (397, 1), (405997, 1)]) (.cons p2 (.cons p13 (.cons p397 (.cons p405997 .nil)))) (by decide +kernel)
private theorem p25321 : Nat.Prime 25321 :=
  certified_prime (a:=19) (f:=[(2, 3), (3, 1), (5, 1), (211, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p211 .nil)))) (by decide +kernel)
private theorem p8381402927 : Nat.Prime 8381402927 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (13, 1), (29, 1), (439, 1), (25321, 1)]) (.cons p2 (.cons p13 (.cons p29 (.cons p439 (.cons p25321 .nil))))) (by decide +kernel)
private theorem row22886 : Covered 22886 22887 :=
  one (certified_pair (j:=22886) (d:=429) p8381402069 p8381402927 (by decide +kernel))
private theorem p88937 : Nat.Prime 88937 :=
  certified_prime (a:=3) (f:=[(2, 3), (11117, 1)]) (.cons p2 (.cons p11117 .nil)) (by decide +kernel)
private theorem p8382134377 : Nat.Prime 8382134377 :=
  certified_prime_with_fuel (fuel:=33) (a:=30) (f:=[(2, 3), (3, 2), (7, 1), (11, 1), (17, 1), (88937, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p17 (.cons p88937 .nil)))))) (by decide +kernel)
private theorem p24847 : Nat.Prime 24847 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (41, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p101 .nil)))) (by decide +kernel)
private theorem p8382135451 : Nat.Prime 8382135451 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (3, 1), (5, 2), (13, 1), (173, 1), (24847, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p173 (.cons p24847 .nil)))))) (by decide +kernel)
private theorem row22887 : Covered 22887 22888 :=
  one (certified_pair (j:=22887) (d:=537) p8382134377 p8382135451 (by decide +kernel))
private theorem p26669 : Nat.Prime 26669 :=
  certified_prime (a:=2) (f:=[(2, 2), (59, 1), (113, 1)]) (.cons p2 (.cons p59 (.cons p113 .nil))) (by decide +kernel)
private theorem p8382866771 : Nat.Prime 8382866771 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (17, 1), (43, 2), (26669, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p43 (.cons p26669 .nil))))) (by decide +kernel)
private theorem p34487 : Nat.Prime 34487 :=
  certified_prime (a:=5) (f:=[(2, 1), (43, 1), (401, 1)]) (.cons p2 (.cons p43 (.cons p401 .nil))) (by decide +kernel)
private theorem p206923 : Nat.Prime 206923 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (34487, 1)]) (.cons p2 (.cons p3 (.cons p34487 .nil))) (by decide +kernel)
private theorem p2483077 : Nat.Prime 2483077 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (206923, 1)]) (.cons p2 (.cons p3 (.cons p206923 .nil))) (by decide +kernel)
private theorem p8382867953 : Nat.Prime 8382867953 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (211, 1), (2483077, 1)]) (.cons p2 (.cons p211 (.cons p2483077 .nil))) (by decide +kernel)
private theorem row22888 : Covered 22888 22889 :=
  one (certified_pair (j:=22888) (d:=591) p8382866771 p8382867953 (by decide +kernel))
private theorem p244619 : Nat.Prime 244619 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (11119, 1)]) (.cons p2 (.cons p11 (.cons p11119 .nil))) (by decide +kernel)
private theorem p489239 : Nat.Prime 489239 :=
  certified_prime (a:=7) (f:=[(2, 1), (244619, 1)]) (.cons p2 (.cons p244619 .nil)) (by decide +kernel)
private theorem p35225209 : Nat.Prime 35225209 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (489239, 1)]) (.cons p2 (.cons p3 (.cons p489239 .nil))) (by decide +kernel)
private theorem p8383599743 : Nat.Prime 8383599743 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (17, 1), (35225209, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p35225209 .nil)))) (by decide +kernel)
private theorem p4150297 : Nat.Prime 4150297 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (59, 1), (977, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p977 .nil)))) (by decide +kernel)
private theorem p8383599941 : Nat.Prime 8383599941 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (5, 1), (101, 1), (4150297, 1)]) (.cons p2 (.cons p5 (.cons p101 (.cons p4150297 .nil)))) (by decide +kernel)
private theorem row22889 : Covered 22889 22890 :=
  one (certified_pair (j:=22889) (d:=99) p8383599743 p8383599941 (by decide +kernel))
private theorem p7411 : Nat.Prime 7411 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p19 .nil))))) (by decide +kernel)
private theorem p8384331097 : Nat.Prime 8384331097 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 2), (19, 1), (827, 1), (7411, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p827 (.cons p7411 .nil))))) (by decide +kernel)
private theorem p13241 : Nat.Prime 13241 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (331, 1)]) (.cons p2 (.cons p5 (.cons p331 .nil))) (by decide +kernel)
private theorem p21107 : Nat.Prime 21107 :=
  certified_prime (a:=2) (f:=[(2, 1), (61, 1), (173, 1)]) (.cons p2 (.cons p61 (.cons p173 .nil))) (by decide +kernel)
private theorem p8384333611 : Nat.Prime 8384333611 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (13241, 1), (21107, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13241 (.cons p21107 .nil))))) (by decide +kernel)
private theorem row22890 : Covered 22890 22891 :=
  one (certified_pair (j:=22890) (d:=1257) p8384331097 p8384333611 (by decide +kernel))
private theorem p17293 : Nat.Prime 17293 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (11, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p131 .nil)))) (by decide +kernel)
private theorem p242441 : Nat.Prime 242441 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (11, 1), (19, 1), (29, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p19 (.cons p29 .nil))))) (by decide +kernel)
private theorem p8385064427 : Nat.Prime 8385064427 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (17293, 1), (242441, 1)]) (.cons p2 (.cons p17293 (.cons p242441 .nil))) (by decide +kernel)
private theorem p1609 : Nat.Prime 1609 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p67 .nil))) (by decide +kernel)
private theorem p8385065369 : Nat.Prime 8385065369 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (59, 1), (61, 1), (181, 1), (1609, 1)]) (.cons p2 (.cons p59 (.cons p61 (.cons p181 (.cons p1609 .nil))))) (by decide +kernel)
private theorem row22891 : Covered 22891 22892 :=
  one (certified_pair (j:=22891) (d:=471) p8385064427 p8385065369 (by decide +kernel))
private theorem p749803 : Nat.Prime 749803 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (17, 1), (7351, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p7351 .nil)))) (by decide +kernel)
private theorem p17995273 : Nat.Prime 17995273 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (749803, 1)]) (.cons p2 (.cons p3 (.cons p749803 .nil))) (by decide +kernel)
private theorem p8385797219 : Nat.Prime 8385797219 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (233, 1), (17995273, 1)]) (.cons p2 (.cons p233 (.cons p17995273 .nil))) (by decide +kernel)
private theorem p19013 : Nat.Prime 19013 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (97, 1)]) (.cons p2 (.cons p7 (.cons p97 .nil))) (by decide +kernel)
private theorem p8385797729 : Nat.Prime 8385797729 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (7, 1), (11, 1), (179, 1), (19013, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p179 (.cons p19013 .nil))))) (by decide +kernel)
private theorem row22892 : Covered 22892 22893 :=
  one (certified_pair (j:=22892) (d:=255) p8385797219 p8385797729 (by decide +kernel))
private theorem p18787 : Nat.Prime 18787 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (31, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p101 .nil)))) (by decide +kernel)
private theorem p751481 : Nat.Prime 751481 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (18787, 1)]) (.cons p2 (.cons p5 (.cons p18787 .nil))) (by decide +kernel)
private theorem p4508887 : Nat.Prime 4508887 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (751481, 1)]) (.cons p2 (.cons p3 (.cons p751481 .nil))) (by decide +kernel)
private theorem p8386529821 : Nat.Prime 8386529821 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (31, 1), (4508887, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 (.cons p4508887 .nil))))) (by decide +kernel)
private theorem p3947 : Nat.Prime 3947 :=
  certified_prime (a:=2) (f:=[(2, 1), (1973, 1)]) (.cons p2 (.cons p1973 .nil)) (by decide +kernel)
private theorem p8386530343 : Nat.Prime 8386530343 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 1), (23, 1), (89, 1), (173, 1), (3947, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p89 (.cons p173 (.cons p3947 .nil)))))) (by decide +kernel)
private theorem row22893 : Covered 22893 22894 :=
  one (certified_pair (j:=22893) (d:=261) p8386529821 p8386530343 (by decide +kernel))
private theorem p74929 : Nat.Prime 74929 :=
  certified_prime (a:=17) (f:=[(2, 4), (3, 1), (7, 1), (223, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p223 .nil)))) (by decide +kernel)
private theorem p899149 : Nat.Prime 899149 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (74929, 1)]) (.cons p2 (.cons p3 (.cons p74929 .nil))) (by decide +kernel)
private theorem p8387261873 : Nat.Prime 8387261873 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (11, 1), (53, 1), (899149, 1)]) (.cons p2 (.cons p11 (.cons p53 (.cons p899149 .nil)))) (by decide +kernel)
private theorem p72617 : Nat.Prime 72617 :=
  certified_prime (a:=3) (f:=[(2, 3), (29, 1), (313, 1)]) (.cons p2 (.cons p29 (.cons p313 .nil))) (by decide +kernel)
private theorem p119818051 : Nat.Prime 119818051 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (11, 1), (72617, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p72617 .nil))))) (by decide +kernel)
private theorem p8387263571 : Nat.Prime 8387263571 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (119818051, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p119818051 .nil)))) (by decide +kernel)
private theorem row22894 : Covered 22894 22895 :=
  one (certified_pair (j:=22894) (d:=849) p8387261873 p8387263571 (by decide +kernel))
private theorem p1627 : Nat.Prime 1627 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (271, 1)]) (.cons p2 (.cons p3 (.cons p271 .nil))) (by decide +kernel)
private theorem p13567 : Nat.Prime 13567 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (17, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p19 .nil))))) (by decide +kernel)
private theorem p135671 : Nat.Prime 135671 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (13567, 1)]) (.cons p2 (.cons p5 (.cons p13567 .nil))) (by decide +kernel)
private theorem p8387995247 : Nat.Prime 8387995247 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (19, 1), (1627, 1), (135671, 1)]) (.cons p2 (.cons p19 (.cons p1627 (.cons p135671 .nil)))) (by decide +kernel)
private theorem p1543 : Nat.Prime 1543 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (257, 1)]) (.cons p2 (.cons p3 (.cons p257 .nil))) (by decide +kernel)
private theorem p13106243 : Nat.Prime 13106243 :=
  certified_prime (a:=2) (f:=[(2, 1), (31, 1), (137, 1), (1543, 1)]) (.cons p2 (.cons p31 (.cons p137 (.cons p1543 .nil)))) (by decide +kernel)
private theorem p419399777 : Nat.Prime 419399777 :=
  certified_prime (a:=3) (f:=[(2, 5), (13106243, 1)]) (.cons p2 (.cons p13106243 .nil)) (by decide +kernel)
private theorem p8387995541 : Nat.Prime 8387995541 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (419399777, 1)]) (.cons p2 (.cons p5 (.cons p419399777 .nil))) (by decide +kernel)
private theorem row22895 : Covered 22895 22896 :=
  one (certified_pair (j:=22895) (d:=147) p8387995247 p8387995541 (by decide +kernel))
private theorem p3307 : Nat.Prime 3307 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (19, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p29 .nil)))) (by decide +kernel)
private theorem p13229 : Nat.Prime 13229 :=
  certified_prime (a:=2) (f:=[(2, 2), (3307, 1)]) (.cons p2 (.cons p3307 .nil)) (by decide +kernel)
private theorem p26459 : Nat.Prime 26459 :=
  certified_prime (a:=2) (f:=[(2, 1), (13229, 1)]) (.cons p2 (.cons p13229 .nil)) (by decide +kernel)
private theorem p52919 : Nat.Prime 52919 :=
  certified_prime (a:=11) (f:=[(2, 1), (26459, 1)]) (.cons p2 (.cons p26459 .nil)) (by decide +kernel)
private theorem p1058381 : Nat.Prime 1058381 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (52919, 1)]) (.cons p2 (.cons p5 (.cons p52919 .nil))) (by decide +kernel)
private theorem p8388727807 : Nat.Prime 8388727807 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (1321, 1), (1058381, 1)]) (.cons p2 (.cons p3 (.cons p1321 (.cons p1058381 .nil)))) (by decide +kernel)
private theorem p958931 : Nat.Prime 958931 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 2), (19, 1), (103, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p19 (.cons p103 .nil))))) (by decide +kernel)
private theorem p8388728389 : Nat.Prime 8388728389 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 7), (958931, 1)]) (.cons p2 (.cons p3 (.cons p958931 .nil))) (by decide +kernel)
private theorem row22896 : Covered 22896 22897 :=
  one (certified_pair (j:=22896) (d:=291) p8388727807 p8388728389 (by decide +kernel))
private theorem p16579961 : Nat.Prime 16579961 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (457, 1), (907, 1)]) (.cons p2 (.cons p5 (.cons p457 (.cons p907 .nil)))) (by decide +kernel)
private theorem p8389460267 : Nat.Prime 8389460267 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (11, 1), (23, 1), (16579961, 1)]) (.cons p2 (.cons p11 (.cons p23 (.cons p16579961 .nil)))) (by decide +kernel)
private theorem p59669 : Nat.Prime 59669 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (2131, 1)]) (.cons p2 (.cons p7 (.cons p2131 .nil))) (by decide +kernel)
private theorem p8389461401 : Nat.Prime 8389461401 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 2), (19, 1), (37, 1), (59669, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p37 (.cons p59669 .nil))))) (by decide +kernel)
private theorem row22897 : Covered 22897 22898 :=
  one (certified_pair (j:=22897) (d:=567) p8389460267 p8389461401 (by decide +kernel))
private theorem p4827499 : Nat.Prime 4827499 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (13, 1), (59, 1), (1049, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p59 (.cons p1049 .nil))))) (by decide +kernel)
private theorem p8390193263 : Nat.Prime 8390193263 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (11, 1), (79, 1), (4827499, 1)]) (.cons p2 (.cons p11 (.cons p79 (.cons p4827499 .nil)))) (by decide +kernel)
private theorem p24677041 : Nat.Prime 24677041 :=
  certified_prime (a:=19) (f:=[(2, 4), (3, 1), (5, 1), (229, 1), (449, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p229 (.cons p449 .nil))))) (by decide +kernel)
private theorem p8390193941 : Nat.Prime 8390193941 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (5, 1), (17, 1), (24677041, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p24677041 .nil)))) (by decide +kernel)
private theorem row22898 : Covered 22898 22899 :=
  one (certified_pair (j:=22898) (d:=339) p8390193263 p8390193941 (by decide +kernel))
private theorem p1297 : Nat.Prime 1297 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 4)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p3209 : Nat.Prime 3209 :=
  certified_prime (a:=3) (f:=[(2, 3), (401, 1)]) (.cons p2 (.cons p401 .nil)) (by decide +kernel)
private theorem p44927 : Nat.Prime 44927 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (3209, 1)]) (.cons p2 (.cons p7 (.cons p3209 .nil))) (by decide +kernel)
private theorem p8390925937 : Nat.Prime 8390925937 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 4), (3, 2), (1297, 1), (44927, 1)]) (.cons p2 (.cons p3 (.cons p1297 (.cons p44927 .nil)))) (by decide +kernel)
private theorem p101723 : Nat.Prime 101723 :=
  certified_prime (a:=2) (f:=[(2, 1), (181, 1), (281, 1)]) (.cons p2 (.cons p181 (.cons p281 .nil))) (by decide +kernel)
private theorem p199783973 : Nat.Prime 199783973 :=
  certified_prime (a:=2) (f:=[(2, 2), (491, 1), (101723, 1)]) (.cons p2 (.cons p491 (.cons p101723 .nil))) (by decide +kernel)
private theorem p8390926867 : Nat.Prime 8390926867 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (199783973, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p199783973 .nil)))) (by decide +kernel)
private theorem row22899 : Covered 22899 22900 :=
  one (certified_pair (j:=22899) (d:=465) p8390925937 p8390926867 (by decide +kernel))
private theorem p45589 : Nat.Prime 45589 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (29, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p131 .nil)))) (by decide +kernel)
private theorem p8391658409 : Nat.Prime 8391658409 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 3), (7, 1), (19, 1), (173, 1), (45589, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p173 (.cons p45589 .nil))))) (by decide +kernel)
private theorem p8243281 : Nat.Prime 8243281 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 2), (5, 1), (107, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p107 .nil)))) (by decide +kernel)
private theorem p8391660059 : Nat.Prime 8391660059 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (509, 1), (8243281, 1)]) (.cons p2 (.cons p509 (.cons p8243281 .nil))) (by decide +kernel)
private theorem row22900 : Covered 22900 22901 :=
  one (certified_pair (j:=22900) (d:=825) p8391658409 p8391660059 (by decide +kernel))
private theorem p11042621 : Nat.Prime 11042621 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (29, 1), (79, 1), (241, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p79 (.cons p241 .nil))))) (by decide +kernel)
private theorem p4196195981 : Nat.Prime 4196195981 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (19, 1), (11042621, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p11042621 .nil)))) (by decide +kernel)
private theorem p8392391963 : Nat.Prime 8392391963 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (4196195981, 1)]) (.cons p2 (.cons p4196195981 .nil)) (by decide +kernel)
private theorem p7433 : Nat.Prime 7433 :=
  certified_prime (a:=3) (f:=[(2, 3), (929, 1)]) (.cons p2 (.cons p929 .nil)) (by decide +kernel)
private theorem p149864147 : Nat.Prime 149864147 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (593, 1), (7433, 1)]) (.cons p2 (.cons p17 (.cons p593 (.cons p7433 .nil)))) (by decide +kernel)
private theorem p8392392233 : Nat.Prime 8392392233 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (7, 1), (149864147, 1)]) (.cons p2 (.cons p7 (.cons p149864147 .nil))) (by decide +kernel)
private theorem row22901 : Covered 22901 22902 :=
  one (certified_pair (j:=22901) (d:=135) p8392391963 p8392392233 (by decide +kernel))
private theorem p37813 : Nat.Prime 37813 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (23, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p137 .nil)))) (by decide +kernel)
private theorem p1398854123 : Nat.Prime 1398854123 :=
  certified_prime (a:=5) (f:=[(2, 1), (53, 1), (349, 1), (37813, 1)]) (.cons p2 (.cons p53 (.cons p349 (.cons p37813 .nil)))) (by decide +kernel)
private theorem p8393124739 : Nat.Prime 8393124739 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (1398854123, 1)]) (.cons p2 (.cons p3 (.cons p1398854123 .nil))) (by decide +kernel)
private theorem p251231 : Nat.Prime 251231 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (7, 1), (37, 1), (97, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p37 (.cons p97 .nil))))) (by decide +kernel)
private theorem p8393125249 : Nat.Prime 8393125249 :=
  certified_prime_with_fuel (fuel:=33) (a:=14) (f:=[(2, 7), (3, 2), (29, 1), (251231, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p251231 .nil)))) (by decide +kernel)
private theorem row22902 : Covered 22902 22903 :=
  one (certified_pair (j:=22902) (d:=255) p8393124739 p8393125249 (by decide +kernel))
private theorem p6073 : Nat.Prime 6073 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (11, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p23 .nil)))) (by decide +kernel)
private theorem p161420341 : Nat.Prime 161420341 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (5, 1), (443, 1), (6073, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p443 (.cons p6073 .nil))))) (by decide +kernel)
private theorem p8393857733 : Nat.Prime 8393857733 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (13, 1), (161420341, 1)]) (.cons p2 (.cons p13 (.cons p161420341 .nil))) (by decide +kernel)
private theorem p8393858111 : Nat.Prime 8393858111 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (11, 1), (37, 1), (811, 1), (2543, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p37 (.cons p811 (.cons p2543 .nil)))))) (by decide +kernel)
private theorem row22903 : Covered 22903 22904 :=
  one (certified_pair (j:=22903) (d:=189) p8393857733 p8393858111 (by decide +kernel))
private theorem p64433 : Nat.Prime 64433 :=
  certified_prime (a:=3) (f:=[(2, 4), (4027, 1)]) (.cons p2 (.cons p4027 .nil)) (by decide +kernel)
private theorem p89304139 : Nat.Prime 89304139 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (11, 1), (64433, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p64433 .nil))))) (by decide +kernel)
private theorem p8394589067 : Nat.Prime 8394589067 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (47, 1), (89304139, 1)]) (.cons p2 (.cons p47 (.cons p89304139 .nil))) (by decide +kernel)
private theorem p2017 : Nat.Prime 2017 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p149903441 : Nat.Prime 149903441 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (929, 1), (2017, 1)]) (.cons p2 (.cons p5 (.cons p929 (.cons p2017 .nil)))) (by decide +kernel)
private theorem p8394592697 : Nat.Prime 8394592697 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (7, 1), (149903441, 1)]) (.cons p2 (.cons p7 (.cons p149903441 .nil))) (by decide +kernel)
private theorem row22904 : Covered 22904 22905 :=
  one (certified_pair (j:=22904) (d:=1815) p8394589067 p8394592697 (by decide +kernel))
private theorem p39977731 : Nat.Prime 39977731 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (13, 1), (47, 1), (727, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p47 (.cons p727 .nil)))))) (by decide +kernel)
private theorem p8395323511 : Nat.Prime 8395323511 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (39977731, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p39977731 .nil))))) (by decide +kernel)
private theorem p11717 : Nat.Prime 11717 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (101, 1)]) (.cons p2 (.cons p29 (.cons p101 .nil))) (by decide +kernel)
private theorem p8395324237 : Nat.Prime 8395324237 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 2), (13, 1), (1531, 1), (11717, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p1531 (.cons p11717 .nil))))) (by decide +kernel)
private theorem row22905 : Covered 22905 22906 :=
  one (certified_pair (j:=22905) (d:=363) p8395323511 p8395324237 (by decide +kernel))
private theorem p3911 : Nat.Prime 3911 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (17, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p23 .nil)))) (by decide +kernel)
private theorem p107339 : Nat.Prime 107339 :=
  certified_prime (a:=6) (f:=[(2, 1), (7, 1), (11, 1), (17, 1), (41, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p17 (.cons p41 .nil))))) (by decide +kernel)
private theorem p4198028291 : Nat.Prime 4198028291 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (3911, 1), (107339, 1)]) (.cons p2 (.cons p5 (.cons p3911 (.cons p107339 .nil)))) (by decide +kernel)
private theorem p8396056583 : Nat.Prime 8396056583 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (4198028291, 1)]) (.cons p2 (.cons p4198028291 .nil)) (by decide +kernel)
private theorem p110474437 : Nat.Prime 110474437 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (19, 1), (181, 1), (2677, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p181 (.cons p2677 .nil))))) (by decide +kernel)
private theorem p8396057213 : Nat.Prime 8396057213 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (19, 1), (110474437, 1)]) (.cons p2 (.cons p19 (.cons p110474437 .nil))) (by decide +kernel)
private theorem row22906 : Covered 22906 22907 :=
  one (certified_pair (j:=22906) (d:=315) p8396056583 p8396057213 (by decide +kernel))
private theorem p67607 : Nat.Prime 67607 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (11, 1), (439, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p439 .nil)))) (by decide +kernel)
private theorem p18253891 : Nat.Prime 18253891 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (5, 1), (67607, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p67607 .nil)))) (by decide +kernel)
private theorem p8396789861 : Nat.Prime 8396789861 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (5, 1), (23, 1), (18253891, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p18253891 .nil)))) (by decide +kernel)
private theorem p91269457 : Nat.Prime 91269457 :=
  certified_prime (a:=15) (f:=[(2, 4), (3, 1), (31, 1), (83, 1), (739, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p83 (.cons p739 .nil))))) (by decide +kernel)
private theorem p4198395023 : Nat.Prime 4198395023 :=
  certified_prime (a:=5) (f:=[(2, 1), (23, 1), (91269457, 1)]) (.cons p2 (.cons p23 (.cons p91269457 .nil))) (by decide +kernel)
private theorem p8396790047 : Nat.Prime 8396790047 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (4198395023, 1)]) (.cons p2 (.cons p4198395023 .nil)) (by decide +kernel)
private theorem row22907 : Covered 22907 22908 :=
  one (certified_pair (j:=22907) (d:=93) p8396789861 p8396790047 (by decide +kernel))
private theorem p17981 : Nat.Prime 17981 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (29, 1), (31, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p31 .nil)))) (by decide +kernel)
private theorem p8397522583 : Nat.Prime 8397522583 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (277, 1), (281, 1), (17981, 1)]) (.cons p2 (.cons p3 (.cons p277 (.cons p281 (.cons p17981 .nil))))) (by decide +kernel)
private theorem p51361 : Nat.Prime 51361 :=
  certified_prime (a:=37) (f:=[(2, 5), (3, 1), (5, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p107 .nil)))) (by decide +kernel)
private theorem p8397523501 : Nat.Prime 8397523501 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 1), (5, 3), (109, 1), (51361, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p109 (.cons p51361 .nil))))) (by decide +kernel)
private theorem row22908 : Covered 22908 22909 :=
  one (certified_pair (j:=22908) (d:=459) p8397522583 p8397523501 (by decide +kernel))
private theorem p5527 : Nat.Prime 5527 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (307, 1)]) (.cons p2 (.cons p3 (.cons p307 .nil))) (by decide +kernel)
private theorem p6157079 : Nat.Prime 6157079 :=
  certified_prime (a:=11) (f:=[(2, 1), (557, 1), (5527, 1)]) (.cons p2 (.cons p557 (.cons p5527 .nil))) (by decide +kernel)
private theorem p8398255757 : Nat.Prime 8398255757 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 1), (31, 1), (6157079, 1)]) (.cons p2 (.cons p11 (.cons p31 (.cons p6157079 .nil)))) (by decide +kernel)
private theorem p12613 : Nat.Prime 12613 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1051, 1)]) (.cons p2 (.cons p3 (.cons p1051 .nil))) (by decide +kernel)
private theorem p504521 : Nat.Prime 504521 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (12613, 1)]) (.cons p2 (.cons p5 (.cons p12613 .nil))) (by decide +kernel)
private theorem p8398256567 : Nat.Prime 8398256567 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (29, 1), (41, 1), (504521, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p41 (.cons p504521 .nil))))) (by decide +kernel)
private theorem row22909 : Covered 22909 22910 :=
  one (certified_pair (j:=22909) (d:=405) p8398255757 p8398256567 (by decide +kernel))
private theorem p220933 : Nat.Prime 220933 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (17, 1), (19, 2)]) (.cons p2 (.cons p3 (.cons p17 (.cons p19 .nil)))) (by decide +kernel)
private theorem p95443057 : Nat.Prime 95443057 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 3), (220933, 1)]) (.cons p2 (.cons p3 (.cons p220933 .nil))) (by decide +kernel)
private theorem p8398989017 : Nat.Prime 8398989017 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (11, 1), (95443057, 1)]) (.cons p2 (.cons p11 (.cons p95443057 .nil))) (by decide +kernel)
private theorem p2843 : Nat.Prime 2843 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (29, 1)]) (.cons p2 (.cons p7 (.cons p29 .nil))) (by decide +kernel)
private theorem p8398989611 : Nat.Prime 8398989611 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (5, 1), (11, 1), (107, 1), (251, 1), (2843, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p107 (.cons p251 (.cons p2843 .nil)))))) (by decide +kernel)
private theorem row22910 : Covered 22910 22911 :=
  one (certified_pair (j:=22910) (d:=297) p8398989017 p8398989611 (by decide +kernel))
private theorem p3301 : Nat.Prime 3301 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p72623 : Nat.Prime 72623 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (3301, 1)]) (.cons p2 (.cons p11 (.cons p3301 .nil))) (by decide +kernel)
private theorem p8399721427 : Nat.Prime 8399721427 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 1), (37, 1), (521, 1), (72623, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p521 (.cons p72623 .nil))))) (by decide +kernel)
private theorem p4159 : Nat.Prime 4159 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p1114613 : Nat.Prime 1114613 :=
  certified_prime (a:=2) (f:=[(2, 2), (67, 1), (4159, 1)]) (.cons p2 (.cons p67 (.cons p4159 .nil))) (by decide +kernel)
private theorem p8399723569 : Nat.Prime 8399723569 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 4), (3, 1), (157, 1), (1114613, 1)]) (.cons p2 (.cons p3 (.cons p157 (.cons p1114613 .nil)))) (by decide +kernel)
private theorem row22911 : Covered 22911 22912 :=
  one (certified_pair (j:=22911) (d:=1071) p8399721427 p8399723569 (by decide +kernel))
private theorem p42463 : Nat.Prime 42463 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (337, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p337 .nil)))) (by decide +kernel)
private theorem p8400455291 : Nat.Prime 8400455291 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (73, 1), (271, 1), (42463, 1)]) (.cons p2 (.cons p5 (.cons p73 (.cons p271 (.cons p42463 .nil))))) (by decide +kernel)
private theorem p3461 : Nat.Prime 3461 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (173, 1)]) (.cons p2 (.cons p5 (.cons p173 .nil))) (by decide +kernel)
private theorem p8400456137 : Nat.Prime 8400456137 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (31, 1), (3461, 1), (9787, 1)]) (.cons p2 (.cons p31 (.cons p3461 (.cons p9787 .nil)))) (by decide +kernel)
private theorem row22912 : Covered 22912 22913 :=
  one (certified_pair (j:=22912) (d:=423) p8400455291 p8400456137 (by decide +kernel))
private theorem p829 : Nat.Prime 829 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p8401188797 : Nat.Prime 8401188797 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (11, 1), (13, 1), (829, 1), (2531, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p13 (.cons p829 (.cons p2531 .nil)))))) (by decide +kernel)
private theorem p2903 : Nat.Prime 2903 :=
  certified_prime (a:=5) (f:=[(2, 1), (1451, 1)]) (.cons p2 (.cons p1451 .nil)) (by decide +kernel)
private theorem p381872233 : Nat.Prime 381872233 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 4), (7, 1), (29, 1), (2903, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 (.cons p2903 .nil))))) (by decide +kernel)
private theorem p8401189127 : Nat.Prime 8401189127 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (11, 1), (381872233, 1)]) (.cons p2 (.cons p11 (.cons p381872233 .nil))) (by decide +kernel)
private theorem row22913 : Covered 22913 22914 :=
  one (certified_pair (j:=22913) (d:=165) p8401188797 p8401189127 (by decide +kernel))
private theorem p16529 : Nat.Prime 16529 :=
  certified_prime (a:=3) (f:=[(2, 4), (1033, 1)]) (.cons p2 (.cons p1033 .nil)) (by decide +kernel)
private theorem p2647 : Nat.Prime 2647 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (7, 2)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p10589 : Nat.Prime 10589 :=
  certified_prime (a:=2) (f:=[(2, 2), (2647, 1)]) (.cons p2 (.cons p2647 .nil)) (by decide +kernel)
private theorem p21179 : Nat.Prime 21179 :=
  certified_prime (a:=2) (f:=[(2, 1), (10589, 1)]) (.cons p2 (.cons p10589 .nil)) (by decide +kernel)
private theorem p42359 : Nat.Prime 42359 :=
  certified_prime (a:=7) (f:=[(2, 1), (21179, 1)]) (.cons p2 (.cons p21179 .nil)) (by decide +kernel)
private theorem p84719 : Nat.Prime 84719 :=
  certified_prime (a:=13) (f:=[(2, 1), (42359, 1)]) (.cons p2 (.cons p42359 .nil)) (by decide +kernel)
private theorem p8401922107 : Nat.Prime 8401922107 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (16529, 1), (84719, 1)]) (.cons p2 (.cons p3 (.cons p16529 (.cons p84719 .nil)))) (by decide +kernel)
private theorem p8513 : Nat.Prime 8513 :=
  certified_prime (a:=5) (f:=[(2, 6), (7, 1), (19, 1)]) (.cons p2 (.cons p7 (.cons p19 .nil))) (by decide +kernel)
private theorem p8401922377 : Nat.Prime 8401922377 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 3), (3, 1), (17, 1), (41, 1), (59, 1), (8513, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p41 (.cons p59 (.cons p8513 .nil)))))) (by decide +kernel)
private theorem row22914 : Covered 22914 22915 :=
  one (certified_pair (j:=22914) (d:=135) p8401922107 p8401922377 (by decide +kernel))
private theorem p12011 : Nat.Prime 12011 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (1201, 1)]) (.cons p2 (.cons p5 (.cons p1201 .nil))) (by decide +kernel)
private theorem p221122511 : Nat.Prime 221122511 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (263, 1), (12011, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p263 (.cons p12011 .nil))))) (by decide +kernel)
private theorem p8402655419 : Nat.Prime 8402655419 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (19, 1), (221122511, 1)]) (.cons p2 (.cons p19 (.cons p221122511 .nil))) (by decide +kernel)
private theorem p47969 : Nat.Prime 47969 :=
  certified_prime (a:=3) (f:=[(2, 5), (1499, 1)]) (.cons p2 (.cons p1499 .nil)) (by decide +kernel)
private theorem p383753 : Nat.Prime 383753 :=
  certified_prime (a:=3) (f:=[(2, 3), (47969, 1)]) (.cons p2 (.cons p47969 .nil)) (by decide +kernel)
private theorem p8402655689 : Nat.Prime 8402655689 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 3), (7, 1), (17, 1), (23, 1), (383753, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p23 (.cons p383753 .nil))))) (by decide +kernel)
private theorem row22915 : Covered 22915 22916 :=
  one (certified_pair (j:=22915) (d:=135) p8402655419 p8402655689 (by decide +kernel))
private theorem p310363 : Nat.Prime 310363 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (23, 1), (173, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p23 (.cons p173 .nil))))) (by decide +kernel)
private theorem p8403388589 : Nat.Prime 8403388589 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (967, 1), (310363, 1)]) (.cons p2 (.cons p7 (.cons p967 (.cons p310363 .nil)))) (by decide +kernel)
private theorem p21328399 : Nat.Prime 21328399 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (7, 1), (13, 1), (29, 1), (449, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p29 (.cons p449 .nil)))))) (by decide +kernel)
private theorem p8403389207 : Nat.Prime 8403389207 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (197, 1), (21328399, 1)]) (.cons p2 (.cons p197 (.cons p21328399 .nil))) (by decide +kernel)
private theorem row22916 : Covered 22916 22917 :=
  one (certified_pair (j:=22916) (d:=309) p8403388589 p8403389207 (by decide +kernel))
private theorem p8404121881 : Nat.Prime 8404121881 :=
  certified_prime_with_fuel (fuel:=33) (a:=31) (f:=[(2, 3), (3, 2), (5, 1), (7, 1), (11, 1), (113, 1), (2683, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p113 (.cons p2683 .nil))))))) (by decide +kernel)
private theorem p299933 : Nat.Prime 299933 :=
  certified_prime (a:=2) (f:=[(2, 2), (167, 1), (449, 1)]) (.cons p2 (.cons p167 (.cons p449 .nil))) (by decide +kernel)
private theorem p1400687111 : Nat.Prime 1400687111 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (467, 1), (299933, 1)]) (.cons p2 (.cons p5 (.cons p467 (.cons p299933 .nil)))) (by decide +kernel)
private theorem p8404122667 : Nat.Prime 8404122667 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (1400687111, 1)]) (.cons p2 (.cons p3 (.cons p1400687111 .nil))) (by decide +kernel)
private theorem row22917 : Covered 22917 22918 :=
  one (certified_pair (j:=22917) (d:=393) p8404121881 p8404122667 (by decide +kernel))
private theorem p10501 : Nat.Prime 10501 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 3), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p546053 : Nat.Prime 546053 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (10501, 1)]) (.cons p2 (.cons p13 (.cons p10501 .nil))) (by decide +kernel)
private theorem p1092107 : Nat.Prime 1092107 :=
  certified_prime (a:=2) (f:=[(2, 1), (546053, 1)]) (.cons p2 (.cons p546053 .nil)) (by decide +kernel)
private theorem p80815919 : Nat.Prime 80815919 :=
  certified_prime (a:=7) (f:=[(2, 1), (37, 1), (1092107, 1)]) (.cons p2 (.cons p37 (.cons p1092107 .nil))) (by decide +kernel)
private theorem p8404855577 : Nat.Prime 8404855577 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (13, 1), (80815919, 1)]) (.cons p2 (.cons p13 (.cons p80815919 .nil))) (by decide +kernel)
private theorem p80815921 : Nat.Prime 80815921 :=
  certified_prime (a:=22) (f:=[(2, 4), (3, 1), (5, 1), (41, 1), (43, 1), (191, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 (.cons p43 (.cons p191 .nil)))))) (by decide +kernel)
private theorem p4202427893 : Nat.Prime 4202427893 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (80815921, 1)]) (.cons p2 (.cons p13 (.cons p80815921 .nil))) (by decide +kernel)
private theorem p8404855787 : Nat.Prime 8404855787 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (4202427893, 1)]) (.cons p2 (.cons p4202427893 .nil)) (by decide +kernel)
private theorem row22918 : Covered 22918 22919 :=
  one (certified_pair (j:=22918) (d:=105) p8404855577 p8404855787 (by decide +kernel))
private theorem p115019 : Nat.Prime 115019 :=
  certified_prime (a:=2) (f:=[(2, 1), (131, 1), (439, 1)]) (.cons p2 (.cons p131 (.cons p439 .nil))) (by decide +kernel)
private theorem p20703421 : Nat.Prime 20703421 :=
  certified_prime (a:=13) (f:=[(2, 2), (3, 2), (5, 1), (115019, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p115019 .nil)))) (by decide +kernel)
private theorem p8405588927 : Nat.Prime 8405588927 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (29, 1), (20703421, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p20703421 .nil)))) (by decide +kernel)
private theorem p8405589317 : Nat.Prime 8405589317 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (373, 1), (1399, 1), (4027, 1)]) (.cons p2 (.cons p373 (.cons p1399 (.cons p4027 .nil)))) (by decide +kernel)
private theorem row22919 : Covered 22919 22920 :=
  one (certified_pair (j:=22919) (d:=195) p8405588927 p8405589317 (by decide +kernel))
private theorem p11059 : Nat.Prime 11059 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (19, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p97 .nil)))) (by decide +kernel)
private theorem p8406321907 : Nat.Prime 8406321907 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (151, 1), (839, 1), (11059, 1)]) (.cons p2 (.cons p3 (.cons p151 (.cons p839 (.cons p11059 .nil))))) (by decide +kernel)
private theorem p11675449 : Nat.Prime 11675449 :=
  certified_prime (a:=23) (f:=[(2, 3), (3, 3), (191, 1), (283, 1)]) (.cons p2 (.cons p3 (.cons p191 (.cons p283 .nil)))) (by decide +kernel)
private theorem p8406323281 : Nat.Prime 8406323281 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 4), (3, 2), (5, 1), (11675449, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11675449 .nil)))) (by decide +kernel)
private theorem row22920 : Covered 22920 22921 :=
  one (certified_pair (j:=22920) (d:=687) p8406321907 p8406323281 (by decide +kernel))
private theorem p1439 : Nat.Prime 1439 :=
  certified_prime (a:=7) (f:=[(2, 1), (719, 1)]) (.cons p2 (.cons p719 .nil)) (by decide +kernel)
private theorem p2299523 : Nat.Prime 2299523 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (47, 1), (1439, 1)]) (.cons p2 (.cons p17 (.cons p47 (.cons p1439 .nil)))) (by decide +kernel)
private theorem p8407056089 : Nat.Prime 8407056089 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (457, 1), (2299523, 1)]) (.cons p2 (.cons p457 (.cons p2299523 .nil))) (by decide +kernel)
private theorem p7546729 : Nat.Prime 7546729 :=
  certified_prime (a:=23) (f:=[(2, 3), (3, 1), (7, 1), (29, 1), (1549, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 (.cons p1549 .nil))))) (by decide +kernel)
private theorem p8407056107 : Nat.Prime 8407056107 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (557, 1), (7546729, 1)]) (.cons p2 (.cons p557 (.cons p7546729 .nil))) (by decide +kernel)
private theorem row22921 : Covered 22921 22922 :=
  one (certified_pair (j:=22921) (d:=9) p8407056089 p8407056107 (by decide +kernel))
private theorem p5153 : Nat.Prime 5153 :=
  certified_prime (a:=5) (f:=[(2, 5), (7, 1), (23, 1)]) (.cons p2 (.cons p7 (.cons p23 .nil))) (by decide +kernel)
private theorem p8407789391 : Nat.Prime 8407789391 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (11, 1), (13, 1), (163, 1), (5153, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p13 (.cons p163 (.cons p5153 .nil))))))) (by decide +kernel)
private theorem p91997 : Nat.Prime 91997 :=
  certified_prime (a:=2) (f:=[(2, 2), (109, 1), (211, 1)]) (.cons p2 (.cons p109 (.cons p211 .nil))) (by decide +kernel)
private theorem p175162289 : Nat.Prime 175162289 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (17, 1), (91997, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p91997 .nil)))) (by decide +kernel)
private theorem p2101947469 : Nat.Prime 2101947469 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (175162289, 1)]) (.cons p2 (.cons p3 (.cons p175162289 .nil))) (by decide +kernel)
private theorem p8407789877 : Nat.Prime 8407789877 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (2101947469, 1)]) (.cons p2 (.cons p2101947469 .nil)) (by decide +kernel)
private theorem row22922 : Covered 22922 22923 :=
  one (certified_pair (j:=22922) (d:=243) p8407789391 p8407789877 (by decide +kernel))
private theorem p21991 : Nat.Prime 21991 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (733, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p733 .nil)))) (by decide +kernel)
private theorem p63727 : Nat.Prime 63727 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (13, 1), (19, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 (.cons p43 .nil))))) (by decide +kernel)
private theorem p8408522743 : Nat.Prime 8408522743 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (21991, 1), (63727, 1)]) (.cons p2 (.cons p3 (.cons p21991 (.cons p63727 .nil)))) (by decide +kernel)
private theorem p778567 : Nat.Prime 778567 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 2), (449, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p449 .nil)))) (by decide +kernel)
private theorem p140142061 : Nat.Prime 140142061 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (5, 1), (778567, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p778567 .nil)))) (by decide +kernel)
private theorem p8408523661 : Nat.Prime 8408523661 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (140142061, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p140142061 .nil)))) (by decide +kernel)
private theorem row22923 : Covered 22923 22924 :=
  one (certified_pair (j:=22923) (d:=459) p8408522743 p8408523661 (by decide +kernel))
private theorem p3547 : Nat.Prime 3547 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (197, 1)]) (.cons p2 (.cons p3 (.cons p197 .nil))) (by decide +kernel)
private theorem p8409255977 : Nat.Prime 8409255977 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (11, 1), (29, 1), (929, 1), (3547, 1)]) (.cons p2 (.cons p11 (.cons p29 (.cons p929 (.cons p3547 .nil))))) (by decide +kernel)
private theorem p54605569 : Nat.Prime 54605569 :=
  certified_prime (a:=17) (f:=[(2, 8), (3, 1), (97, 1), (733, 1)]) (.cons p2 (.cons p3 (.cons p97 (.cons p733 .nil)))) (by decide +kernel)
private theorem p8409257627 : Nat.Prime 8409257627 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (11, 1), (54605569, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p54605569 .nil)))) (by decide +kernel)
private theorem row22924 : Covered 22924 22925 :=
  one (certified_pair (j:=22924) (d:=825) p8409255977 p8409257627 (by decide +kernel))
private theorem p763157 : Nat.Prime 763157 :=
  certified_prime (a:=2) (f:=[(2, 2), (101, 1), (1889, 1)]) (.cons p2 (.cons p101 (.cons p1889 .nil))) (by decide +kernel)
private theorem p28999967 : Nat.Prime 28999967 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (763157, 1)]) (.cons p2 (.cons p19 (.cons p763157 .nil))) (by decide +kernel)
private theorem p8409990431 : Nat.Prime 8409990431 :=
  certified_prime_with_fuel (fuel:=33) (a:=19) (f:=[(2, 1), (5, 1), (29, 1), (28999967, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p28999967 .nil)))) (by decide +kernel)
private theorem p3821 : Nat.Prime 3821 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (191, 1)]) (.cons p2 (.cons p5 (.cons p191 .nil))) (by decide +kernel)
private theorem p45853 : Nat.Prime 45853 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (3821, 1)]) (.cons p2 (.cons p3 (.cons p3821 .nil))) (by decide +kernel)
private theorem p8409990437 : Nat.Prime 8409990437 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (45853, 2)]) (.cons p2 (.cons p45853 .nil)) (by decide +kernel)
private theorem row22925 : Covered 22925 22926 :=
  one (certified_pair (j:=22925) (d:=3) p8409990431 p8409990437 (by decide +kernel))
private theorem p4903 : Nat.Prime 4903 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (19, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p43 .nil)))) (by decide +kernel)
private theorem p350446829 : Nat.Prime 350446829 :=
  certified_prime (a:=2) (f:=[(2, 2), (107, 1), (167, 1), (4903, 1)]) (.cons p2 (.cons p107 (.cons p167 (.cons p4903 .nil)))) (by decide +kernel)
private theorem p8410723897 : Nat.Prime 8410723897 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 1), (350446829, 1)]) (.cons p2 (.cons p3 (.cons p350446829 .nil))) (by decide +kernel)
private theorem p4626361 : Nat.Prime 4626361 :=
  certified_prime (a:=19) (f:=[(2, 3), (3, 2), (5, 1), (71, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p71 (.cons p181 .nil))))) (by decide +kernel)
private theorem p8410724299 : Nat.Prime 8410724299 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (101, 1), (4626361, 1)]) (.cons p2 (.cons p3 (.cons p101 (.cons p4626361 .nil)))) (by decide +kernel)
private theorem row22926 : Covered 22926 22927 :=
  one (certified_pair (j:=22926) (d:=201) p8410723897 p8410724299 (by decide +kernel))
private theorem p13394041 : Nat.Prime 13394041 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 1), (5, 1), (11, 1), (73, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p73 (.cons p139 .nil)))))) (by decide +kernel)
private theorem p8411457749 : Nat.Prime 8411457749 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (157, 1), (13394041, 1)]) (.cons p2 (.cons p157 (.cons p13394041 .nil))) (by decide +kernel)
private theorem p6553 : Nat.Prime 6553 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 2), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p10183363 : Nat.Prime 10183363 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (37, 1), (6553, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p37 (.cons p6553 .nil))))) (by decide +kernel)
private theorem p8411457839 : Nat.Prime 8411457839 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (7, 1), (59, 1), (10183363, 1)]) (.cons p2 (.cons p7 (.cons p59 (.cons p10183363 .nil)))) (by decide +kernel)
private theorem row22927 : Covered 22927 22928 :=
  one (certified_pair (j:=22927) (d:=45) p8411457749 p8411457839 (by decide +kernel))
private theorem p2087 : Nat.Prime 2087 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (149, 1)]) (.cons p2 (.cons p7 (.cons p149 .nil))) (by decide +kernel)
private theorem p75133 : Nat.Prime 75133 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (2087, 1)]) (.cons p2 (.cons p3 (.cons p2087 .nil))) (by decide +kernel)
private theorem p8412191213 : Nat.Prime 8412191213 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (23, 1), (1217, 1), (75133, 1)]) (.cons p2 (.cons p23 (.cons p1217 (.cons p75133 .nil)))) (by decide +kernel)
private theorem p4561 : Nat.Prime 4561 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (5, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p127709 : Nat.Prime 127709 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (4561, 1)]) (.cons p2 (.cons p7 (.cons p4561 .nil))) (by decide +kernel)
private theorem p8412191831 : Nat.Prime 8412191831 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (941, 1), (127709, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p941 (.cons p127709 .nil))))) (by decide +kernel)
private theorem row22928 : Covered 22928 22929 :=
  one (certified_pair (j:=22928) (d:=309) p8412191213 p8412191831 (by decide +kernel))
private theorem p7643 : Nat.Prime 7643 :=
  certified_prime (a:=2) (f:=[(2, 1), (3821, 1)]) (.cons p2 (.cons p3821 .nil)) (by decide +kernel)
private theorem p350538553 : Nat.Prime 350538553 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (7, 2), (13, 1), (7643, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p7643 .nil))))) (by decide +kernel)
private theorem p8412925273 : Nat.Prime 8412925273 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 1), (350538553, 1)]) (.cons p2 (.cons p3 (.cons p350538553 .nil))) (by decide +kernel)
private theorem p8412925291 : Nat.Prime 8412925291 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (11, 1), (101, 1), (107, 1), (337, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p101 (.cons p107 (.cons p337 .nil)))))))) (by decide +kernel)
private theorem row22929 : Covered 22929 22930 :=
  one (certified_pair (j:=22929) (d:=9) p8412925273 p8412925291 (by decide +kernel))
private theorem p27997 : Nat.Prime 27997 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (2333, 1)]) (.cons p2 (.cons p3 (.cons p2333 .nil))) (by decide +kernel)
private theorem p8413658441 : Nat.Prime 8413658441 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (11, 1), (683, 1), (27997, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p683 (.cons p27997 .nil))))) (by decide +kernel)
private theorem p22283 : Nat.Prime 22283 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (857, 1)]) (.cons p2 (.cons p13 (.cons p857 .nil))) (by decide +kernel)
private theorem p188791 : Nat.Prime 188791 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (29, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p29 (.cons p31 .nil)))))) (by decide +kernel)
private theorem p8413659707 : Nat.Prime 8413659707 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (22283, 1), (188791, 1)]) (.cons p2 (.cons p22283 (.cons p188791 .nil))) (by decide +kernel)
private theorem row22930 : Covered 22930 22931 :=
  one (certified_pair (j:=22930) (d:=633) p8413658441 p8413659707 (by decide +kernel))
private theorem p3442877 : Nat.Prime 3442877 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (89, 1), (509, 1)]) (.cons p2 (.cons p19 (.cons p89 (.cons p509 .nil)))) (by decide +kernel)
private theorem p8414391389 : Nat.Prime 8414391389 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (13, 1), (47, 1), (3442877, 1)]) (.cons p2 (.cons p13 (.cons p47 (.cons p3442877 .nil)))) (by decide +kernel)
private theorem p43691 : Nat.Prime 43691 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (17, 1), (257, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p257 .nil)))) (by decide +kernel)
private theorem p262147 : Nat.Prime 262147 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (43691, 1)]) (.cons p2 (.cons p3 (.cons p43691 .nil))) (by decide +kernel)
private theorem p8414394407 : Nat.Prime 8414394407 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (11, 1), (1459, 1), (262147, 1)]) (.cons p2 (.cons p11 (.cons p1459 (.cons p262147 .nil)))) (by decide +kernel)
private theorem row22931 : Covered 22931 22932 :=
  one (certified_pair (j:=22931) (d:=1509) p8414391389 p8414394407 (by decide +kernel))
private theorem p2062531 : Nat.Prime 2062531 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 3), (5, 1), (7639, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7639 .nil)))) (by decide +kernel)
private theorem p8415126481 : Nat.Prime 8415126481 :=
  certified_prime_with_fuel (fuel:=33) (a:=14) (f:=[(2, 4), (3, 1), (5, 1), (17, 1), (2062531, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p2062531 .nil))))) (by decide +kernel)
private theorem p3191 : Nat.Prime 3191 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (11, 1), (29, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p29 .nil)))) (by decide +kernel)
private theorem p16120933 : Nat.Prime 16120933 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (421, 1), (3191, 1)]) (.cons p2 (.cons p3 (.cons p421 (.cons p3191 .nil)))) (by decide +kernel)
private theorem p8415127027 : Nat.Prime 8415127027 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 2), (29, 1), (16120933, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p16120933 .nil)))) (by decide +kernel)
private theorem row22932 : Covered 22932 22933 :=
  one (certified_pair (j:=22932) (d:=273) p8415126481 p8415127027 (by decide +kernel))
private theorem p6011329 : Nat.Prime 6011329 :=
  certified_prime (a:=34) (f:=[(2, 6), (3, 1), (131, 1), (239, 1)]) (.cons p2 (.cons p3 (.cons p131 (.cons p239 .nil)))) (by decide +kernel)
private theorem p4207930301 : Nat.Prime 4207930301 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (7, 1), (6011329, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p6011329 .nil)))) (by decide +kernel)
private theorem p8415860603 : Nat.Prime 8415860603 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (4207930301, 1)]) (.cons p2 (.cons p4207930301 .nil)) (by decide +kernel)
private theorem p1535741 : Nat.Prime 1535741 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (31, 1), (2477, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p2477 .nil)))) (by decide +kernel)
private theorem p8415860681 : Nat.Prime 8415860681 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (137, 1), (1535741, 1)]) (.cons p2 (.cons p5 (.cons p137 (.cons p1535741 .nil)))) (by decide +kernel)
private theorem row22933 : Covered 22933 22934 :=
  one (certified_pair (j:=22933) (d:=39) p8415860603 p8415860681 (by decide +kernel))
private theorem p5749 : Nat.Prime 5749 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (479, 1)]) (.cons p2 (.cons p3 (.cons p479 .nil))) (by decide +kernel)
private theorem p8416593491 : Nat.Prime 8416593491 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (281, 1), (521, 1), (5749, 1)]) (.cons p2 (.cons p5 (.cons p281 (.cons p521 (.cons p5749 .nil))))) (by decide +kernel)
private theorem p272417 : Nat.Prime 272417 :=
  certified_prime (a:=3) (f:=[(2, 5), (8513, 1)]) (.cons p2 (.cons p8513 .nil)) (by decide +kernel)
private theorem p8416595633 : Nat.Prime 8416595633 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (1931, 1), (272417, 1)]) (.cons p2 (.cons p1931 (.cons p272417 .nil))) (by decide +kernel)
private theorem row22934 : Covered 22934 22935 :=
  one (certified_pair (j:=22934) (d:=1071) p8416593491 p8416595633 (by decide +kernel))
private theorem p8417328457 : Nat.Prime 8417328457 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 1), (17, 2), (59, 1), (67, 1), (307, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p59 (.cons p67 (.cons p307 .nil)))))) (by decide +kernel)
private theorem p185567 : Nat.Prime 185567 :=
  certified_prime (a:=5) (f:=[(2, 1), (31, 1), (41, 1), (73, 1)]) (.cons p2 (.cons p31 (.cons p41 (.cons p73 .nil)))) (by decide +kernel)
private theorem p1113403 : Nat.Prime 1113403 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (185567, 1)]) (.cons p2 (.cons p3 (.cons p185567 .nil))) (by decide +kernel)
private theorem p4453613 : Nat.Prime 4453613 :=
  certified_prime (a:=2) (f:=[(2, 2), (1113403, 1)]) (.cons p2 (.cons p1113403 .nil)) (by decide +kernel)
private theorem p8417328571 : Nat.Prime 8417328571 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 3), (5, 1), (7, 1), (4453613, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p4453613 .nil))))) (by decide +kernel)
private theorem row22935 : Covered 22935 22936 :=
  one (certified_pair (j:=22935) (d:=57) p8417328457 p8417328571 (by decide +kernel))
private theorem p17431 : Nat.Prime 17431 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p83 .nil))))) (by decide +kernel)
private theorem p1847687 : Nat.Prime 1847687 :=
  certified_prime (a:=5) (f:=[(2, 1), (53, 1), (17431, 1)]) (.cons p2 (.cons p53 (.cons p17431 .nil))) (by decide +kernel)
private theorem p8418061973 : Nat.Prime 8418061973 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (17, 1), (67, 1), (1847687, 1)]) (.cons p2 (.cons p17 (.cons p67 (.cons p1847687 .nil)))) (by decide +kernel)
private theorem p1453 : Nat.Prime 1453 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 2)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p19841 : Nat.Prime 19841 :=
  certified_prime (a:=3) (f:=[(2, 7), (5, 1), (31, 1)]) (.cons p2 (.cons p5 (.cons p31 .nil))) (by decide +kernel)
private theorem p2896787 : Nat.Prime 2896787 :=
  certified_prime (a:=2) (f:=[(2, 1), (73, 1), (19841, 1)]) (.cons p2 (.cons p73 (.cons p19841 .nil))) (by decide +kernel)
private theorem p8418063023 : Nat.Prime 8418063023 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (1453, 1), (2896787, 1)]) (.cons p2 (.cons p1453 (.cons p2896787 .nil))) (by decide +kernel)
private theorem row22936 : Covered 22936 22937 :=
  one (certified_pair (j:=22936) (d:=525) p8418061973 p8418063023 (by decide +kernel))
private theorem p8418796259 : Nat.Prime 8418796259 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (37, 1), (59, 1), (97, 1), (103, 1), (193, 1)]) (.cons p2 (.cons p37 (.cons p59 (.cons p97 (.cons p103 (.cons p193 .nil)))))) (by decide +kernel)
private theorem p56167 : Nat.Prime 56167 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (23, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p23 (.cons p37 .nil))))) (by decide +kernel)
private theorem p224669 : Nat.Prime 224669 :=
  certified_prime (a:=2) (f:=[(2, 2), (56167, 1)]) (.cons p2 (.cons p56167 .nil)) (by decide +kernel)
private theorem p8418796769 : Nat.Prime 8418796769 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (1171, 1), (224669, 1)]) (.cons p2 (.cons p1171 (.cons p224669 .nil))) (by decide +kernel)
private theorem row22937 : Covered 22937 22938 :=
  one (certified_pair (j:=22937) (d:=255) p8418796259 p8418796769 (by decide +kernel))
private theorem p99191 : Nat.Prime 99191 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (7, 1), (13, 1), (109, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p109 .nil))))) (by decide +kernel)
private theorem p8419530463 : Nat.Prime 8419530463 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (43, 1), (47, 1), (99191, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p43 (.cons p47 (.cons p99191 .nil)))))) (by decide +kernel)
private theorem p128621 : Nat.Prime 128621 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (59, 1), (109, 1)]) (.cons p2 (.cons p5 (.cons p59 (.cons p109 .nil)))) (by decide +kernel)
private theorem p8419530661 : Nat.Prime 8419530661 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (1091, 1), (128621, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1091 (.cons p128621 .nil))))) (by decide +kernel)
private theorem row22938 : Covered 22938 22939 :=
  one (certified_pair (j:=22938) (d:=99) p8419530463 p8419530661 (by decide +kernel))
private theorem p87649 : Nat.Prime 87649 :=
  certified_prime (a:=17) (f:=[(2, 5), (3, 1), (11, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p83 .nil)))) (by decide +kernel)
private theorem p601447439 : Nat.Prime 601447439 :=
  certified_prime (a:=13) (f:=[(2, 1), (47, 1), (73, 1), (87649, 1)]) (.cons p2 (.cons p47 (.cons p73 (.cons p87649 .nil)))) (by decide +kernel)
private theorem p8420264147 : Nat.Prime 8420264147 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (601447439, 1)]) (.cons p2 (.cons p7 (.cons p601447439 .nil))) (by decide +kernel)
private theorem p2549 : Nat.Prime 2549 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (13, 1)]) (.cons p2 (.cons p7 (.cons p13 .nil))) (by decide +kernel)
private theorem p16976341 : Nat.Prime 16976341 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (37, 1), (2549, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 (.cons p2549 .nil))))) (by decide +kernel)
private theorem p8420265137 : Nat.Prime 8420265137 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (31, 1), (16976341, 1)]) (.cons p2 (.cons p31 (.cons p16976341 .nil))) (by decide +kernel)
private theorem row22939 : Covered 22939 22940 :=
  one (certified_pair (j:=22939) (d:=495) p8420264147 p8420265137 (by decide +kernel))
private theorem p863 : Nat.Prime 863 :=
  certified_prime (a:=5) (f:=[(2, 1), (431, 1)]) (.cons p2 (.cons p431 .nil)) (by decide +kernel)
private theorem p487891 : Nat.Prime 487891 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (5, 1), (13, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p139 .nil))))) (by decide +kernel)
private theorem p8420998661 : Nat.Prime 8420998661 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (863, 1), (487891, 1)]) (.cons p2 (.cons p5 (.cons p863 (.cons p487891 .nil)))) (by decide +kernel)
private theorem p5489569 : Nat.Prime 5489569 :=
  certified_prime (a:=13) (f:=[(2, 5), (3, 2), (7, 2), (389, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p389 .nil)))) (by decide +kernel)
private theorem p8420998847 : Nat.Prime 8420998847 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (13, 1), (59, 1), (5489569, 1)]) (.cons p2 (.cons p13 (.cons p59 (.cons p5489569 .nil)))) (by decide +kernel)
private theorem row22940 : Covered 22940 22941 :=
  one (certified_pair (j:=22940) (d:=93) p8420998661 p8420998847 (by decide +kernel))
private theorem p341597 : Nat.Prime 341597 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 1), (47, 1), (79, 1)]) (.cons p2 (.cons p23 (.cons p47 (.cons p79 .nil)))) (by decide +kernel)
private theorem p8421732439 : Nat.Prime 8421732439 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (587, 1), (341597, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p587 (.cons p341597 .nil))))) (by decide +kernel)
private theorem p2237 : Nat.Prime 2237 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (43, 1)]) (.cons p2 (.cons p13 (.cons p43 .nil))) (by decide +kernel)
private theorem p577147 : Nat.Prime 577147 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (43, 1), (2237, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p2237 .nil)))) (by decide +kernel)
private theorem p2308589 : Nat.Prime 2308589 :=
  certified_prime (a:=2) (f:=[(2, 2), (577147, 1)]) (.cons p2 (.cons p577147 .nil)) (by decide +kernel)
private theorem p18468713 : Nat.Prime 18468713 :=
  certified_prime (a:=3) (f:=[(2, 3), (2308589, 1)]) (.cons p2 (.cons p2308589 .nil)) (by decide +kernel)
private theorem p36937427 : Nat.Prime 36937427 :=
  certified_prime (a:=2) (f:=[(2, 1), (18468713, 1)]) (.cons p2 (.cons p18468713 .nil)) (by decide +kernel)
private theorem p8421733357 : Nat.Prime 8421733357 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (19, 1), (36937427, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p36937427 .nil)))) (by decide +kernel)
private theorem row22941 : Covered 22941 22942 :=
  one (certified_pair (j:=22941) (d:=459) p8421732439 p8421733357 (by decide +kernel))
private theorem p16979 : Nat.Prime 16979 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (653, 1)]) (.cons p2 (.cons p13 (.cons p653 .nil))) (by decide +kernel)
private theorem p8422466909 : Nat.Prime 8422466909 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (19, 1), (61, 1), (107, 1), (16979, 1)]) (.cons p2 (.cons p19 (.cons p61 (.cons p107 (.cons p16979 .nil))))) (by decide +kernel)
private theorem p74897 : Nat.Prime 74897 :=
  certified_prime (a:=3) (f:=[(2, 4), (31, 1), (151, 1)]) (.cons p2 (.cons p31 (.cons p151 .nil))) (by decide +kernel)
private theorem p8422467239 : Nat.Prime 8422467239 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (59, 1), (953, 1), (74897, 1)]) (.cons p2 (.cons p59 (.cons p953 (.cons p74897 .nil)))) (by decide +kernel)
private theorem row22942 : Covered 22942 22943 :=
  one (certified_pair (j:=22942) (d:=165) p8422466909 p8422467239 (by decide +kernel))
private theorem p37270801 : Nat.Prime 37270801 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 3), (5, 2), (7, 1), (17, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p17 (.cons p29 .nil)))))) (by decide +kernel)
private theorem p8423201027 : Nat.Prime 8423201027 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (113, 1), (37270801, 1)]) (.cons p2 (.cons p113 (.cons p37270801 .nil))) (by decide +kernel)
private theorem p32903131 : Nat.Prime 32903131 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (239, 1), (353, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p239 (.cons p353 .nil)))))) (by decide +kernel)
private theorem p8423201537 : Nat.Prime 8423201537 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 8), (32903131, 1)]) (.cons p2 (.cons p32903131 .nil)) (by decide +kernel)
private theorem row22943 : Covered 22943 22944 :=
  one (certified_pair (j:=22943) (d:=255) p8423201027 p8423201537 (by decide +kernel))
private theorem p6311 : Nat.Prime 6311 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (631, 1)]) (.cons p2 (.cons p5 (.cons p631 .nil))) (by decide +kernel)
private theorem p8423935423 : Nat.Prime 8423935423 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (61, 1), (521, 1), (6311, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p61 (.cons p521 (.cons p6311 .nil)))))) (by decide +kernel)
private theorem p6011 : Nat.Prime 6011 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (601, 1)]) (.cons p2 (.cons p5 (.cons p601 .nil))) (by decide +kernel)
private theorem p5839 : Nat.Prime 5839 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (7, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p139 .nil)))) (by decide +kernel)
private theorem p23357 : Nat.Prime 23357 :=
  certified_prime (a:=2) (f:=[(2, 2), (5839, 1)]) (.cons p2 (.cons p5839 .nil)) (by decide +kernel)
private theorem p8423935621 : Nat.Prime 8423935621 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (6011, 1), (23357, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p6011 (.cons p23357 .nil))))) (by decide +kernel)
private theorem row22944 : Covered 22944 22945 :=
  one (certified_pair (j:=22944) (d:=99) p8423935423 p8423935621 (by decide +kernel))
private theorem p671609 : Nat.Prime 671609 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (67, 1), (179, 1)]) (.cons p2 (.cons p7 (.cons p67 (.cons p179 .nil)))) (by decide +kernel)
private theorem p1343219 : Nat.Prime 1343219 :=
  certified_prime (a:=2) (f:=[(2, 1), (671609, 1)]) (.cons p2 (.cons p671609 .nil)) (by decide +kernel)
private theorem p300881057 : Nat.Prime 300881057 :=
  certified_prime (a:=3) (f:=[(2, 5), (7, 1), (1343219, 1)]) (.cons p2 (.cons p7 (.cons p1343219 .nil))) (by decide +kernel)
private theorem p4212334799 : Nat.Prime 4212334799 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (300881057, 1)]) (.cons p2 (.cons p7 (.cons p300881057 .nil))) (by decide +kernel)
private theorem p8424669599 : Nat.Prime 8424669599 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (4212334799, 1)]) (.cons p2 (.cons p4212334799 .nil)) (by decide +kernel)
private theorem p859 : Nat.Prime 859 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p11299 : Nat.Prime 11299 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (269, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p269 .nil)))) (by decide +kernel)
private theorem p8424669989 : Nat.Prime 8424669989 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (31, 1), (859, 1), (11299, 1)]) (.cons p2 (.cons p7 (.cons p31 (.cons p859 (.cons p11299 .nil))))) (by decide +kernel)
private theorem row22945 : Covered 22945 22946 :=
  one (certified_pair (j:=22945) (d:=195) p8424669599 p8424669989 (by decide +kernel))
private theorem p7933 : Nat.Prime 7933 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (661, 1)]) (.cons p2 (.cons p3 (.cons p661 .nil))) (by decide +kernel)
private theorem p47599 : Nat.Prime 47599 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7933, 1)]) (.cons p2 (.cons p3 (.cons p7933 .nil))) (by decide +kernel)
private theorem p28464203 : Nat.Prime 28464203 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (23, 1), (47599, 1)]) (.cons p2 (.cons p13 (.cons p23 (.cons p47599 .nil)))) (by decide +kernel)
private theorem p8425404089 : Nat.Prime 8425404089 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (37, 1), (28464203, 1)]) (.cons p2 (.cons p37 (.cons p28464203 .nil))) (by decide +kernel)
private theorem p1129 : Nat.Prime 1129 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p1523 : Nat.Prime 1523 :=
  certified_prime (a:=2) (f:=[(2, 1), (761, 1)]) (.cons p2 (.cons p761 .nil)) (by decide +kernel)
private theorem p533051 : Nat.Prime 533051 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 2), (7, 1), (1523, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p1523 .nil)))) (by decide +kernel)
private theorem p8425404107 : Nat.Prime 8425404107 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (1129, 1), (533051, 1)]) (.cons p2 (.cons p7 (.cons p1129 (.cons p533051 .nil)))) (by decide +kernel)
private theorem row22946 : Covered 22946 22947 :=
  one (certified_pair (j:=22946) (d:=9) p8425404089 p8425404107 (by decide +kernel))
private theorem p2969041 : Nat.Prime 2969041 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 1), (89, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p89 (.cons p139 .nil))))) (by decide +kernel)
private theorem p8426138359 : Nat.Prime 8426138359 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (43, 1), (2969041, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p43 (.cons p2969041 .nil))))) (by decide +kernel)
private theorem p59557 : Nat.Prime 59557 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (709, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p709 .nil)))) (by decide +kernel)
private theorem p595571 : Nat.Prime 595571 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (59557, 1)]) (.cons p2 (.cons p5 (.cons p59557 .nil))) (by decide +kernel)
private theorem p8426138509 : Nat.Prime 8426138509 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 3), (131, 1), (595571, 1)]) (.cons p2 (.cons p3 (.cons p131 (.cons p595571 .nil)))) (by decide +kernel)
private theorem row22947 : Covered 22947 22948 :=
  one (certified_pair (j:=22947) (d:=75) p8426138359 p8426138509 (by decide +kernel))
private theorem p5381 : Nat.Prime 5381 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (269, 1)]) (.cons p2 (.cons p5 (.cons p269 .nil))) (by decide +kernel)
private theorem p753341 : Nat.Prime 753341 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (5381, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p5381 .nil)))) (by decide +kernel)
private theorem p8426872427 : Nat.Prime 8426872427 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (17, 1), (47, 1), (753341, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p47 (.cons p753341 .nil))))) (by decide +kernel)
private theorem p1053359147 : Nat.Prime 1053359147 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (107, 1), (641, 1), (1097, 1)]) (.cons p2 (.cons p7 (.cons p107 (.cons p641 (.cons p1097 .nil))))) (by decide +kernel)
private theorem p8426873177 : Nat.Prime 8426873177 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (1053359147, 1)]) (.cons p2 (.cons p1053359147 .nil)) (by decide +kernel)
private theorem row22948 : Covered 22948 22949 :=
  one (certified_pair (j:=22948) (d:=375) p8426872427 p8426873177 (by decide +kernel))
private theorem p318191 : Nat.Prime 318191 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (47, 1), (677, 1)]) (.cons p2 (.cons p5 (.cons p47 (.cons p677 .nil)))) (by decide +kernel)
private theorem p8427606827 : Nat.Prime 8427606827 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (17, 1), (19, 1), (41, 1), (318191, 1)]) (.cons p2 (.cons p17 (.cons p19 (.cons p41 (.cons p318191 .nil))))) (by decide +kernel)
private theorem p526725473 : Nat.Prime 526725473 :=
  certified_prime (a:=3) (f:=[(2, 5), (7, 1), (13, 1), (277, 1), (653, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p277 (.cons p653 .nil))))) (by decide +kernel)
private theorem p1053450947 : Nat.Prime 1053450947 :=
  certified_prime (a:=2) (f:=[(2, 1), (526725473, 1)]) (.cons p2 (.cons p526725473 .nil)) (by decide +kernel)
private theorem p8427607577 : Nat.Prime 8427607577 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (1053450947, 1)]) (.cons p2 (.cons p1053450947 .nil)) (by decide +kernel)
private theorem row22949 : Covered 22949 22950 :=
  one (certified_pair (j:=22949) (d:=375) p8427606827 p8427607577 (by decide +kernel))
private theorem p3739 : Nat.Prime 3739 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (7, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p89 .nil)))) (by decide +kernel)
private theorem p8428341631 : Nat.Prime 8428341631 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (29, 1), (2591, 1), (3739, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p2591 (.cons p3739 .nil)))))) (by decide +kernel)
private theorem p8428341637 : Nat.Prime 8428341637 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 2), (11, 2), (13, 2), (107, 2)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p107 .nil))))) (by decide +kernel)
private theorem row22950 : Covered 22950 22951 :=
  one (certified_pair (j:=22950) (d:=3) p8428341631 p8428341637 (by decide +kernel))
private theorem p6544313 : Nat.Prime 6544313 :=
  certified_prime (a:=3) (f:=[(2, 3), (563, 1), (1453, 1)]) (.cons p2 (.cons p563 (.cons p1453 .nil))) (by decide +kernel)
private theorem p13088627 : Nat.Prime 13088627 :=
  certified_prime (a:=2) (f:=[(2, 1), (6544313, 1)]) (.cons p2 (.cons p6544313 .nil)) (by decide +kernel)
private theorem p8429075789 : Nat.Prime 8429075789 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (23, 1), (13088627, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p13088627 .nil)))) (by decide +kernel)
private theorem p59359693 : Nat.Prime 59359693 :=
  certified_prime (a:=11) (f:=[(2, 2), (3, 1), (7, 1), (37, 1), (71, 1), (269, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p37 (.cons p71 (.cons p269 .nil)))))) (by decide +kernel)
private theorem p8429076407 : Nat.Prime 8429076407 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (71, 1), (59359693, 1)]) (.cons p2 (.cons p71 (.cons p59359693 .nil))) (by decide +kernel)
private theorem row22951 : Covered 22951 22952 :=
  one (certified_pair (j:=22951) (d:=309) p8429075789 p8429076407 (by decide +kernel))
private theorem p53441 : Nat.Prime 53441 :=
  certified_prime (a:=3) (f:=[(2, 6), (5, 1), (167, 1)]) (.cons p2 (.cons p5 (.cons p167 .nil))) (by decide +kernel)
private theorem p320647 : Nat.Prime 320647 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (53441, 1)]) (.cons p2 (.cons p3 (.cons p53441 .nil))) (by decide +kernel)
private theorem p8429809631 : Nat.Prime 8429809631 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (5, 1), (11, 1), (239, 1), (320647, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p239 (.cons p320647 .nil))))) (by decide +kernel)
private theorem p2213711 : Nat.Prime 2213711 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (31, 1), (37, 1), (193, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p37 (.cons p193 .nil))))) (by decide +kernel)
private theorem p123967817 : Nat.Prime 123967817 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (2213711, 1)]) (.cons p2 (.cons p7 (.cons p2213711 .nil))) (by decide +kernel)
private theorem p8429811557 : Nat.Prime 8429811557 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (17, 1), (123967817, 1)]) (.cons p2 (.cons p17 (.cons p123967817 .nil))) (by decide +kernel)
private theorem row22952 : Covered 22952 22953 :=
  one (certified_pair (j:=22952) (d:=963) p8429809631 p8429811557 (by decide +kernel))
private theorem p23531 : Nat.Prime 23531 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (13, 1), (181, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p181 .nil)))) (by decide +kernel)
private theorem p188249 : Nat.Prime 188249 :=
  certified_prime (a:=3) (f:=[(2, 3), (23531, 1)]) (.cons p2 (.cons p23531 .nil)) (by decide +kernel)
private theorem p4517977 : Nat.Prime 4517977 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (188249, 1)]) (.cons p2 (.cons p3 (.cons p188249 .nil))) (by decide +kernel)
private theorem p8430545083 : Nat.Prime 8430545083 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (311, 1), (4517977, 1)]) (.cons p2 (.cons p3 (.cons p311 (.cons p4517977 .nil)))) (by decide +kernel)
private theorem p2153 : Nat.Prime 2153 :=
  certified_prime (a:=3) (f:=[(2, 3), (269, 1)]) (.cons p2 (.cons p269 .nil)) (by decide +kernel)
private theorem p8430545161 : Nat.Prime 8430545161 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 3), (3, 2), (5, 1), (73, 1), (149, 1), (2153, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p73 (.cons p149 (.cons p2153 .nil)))))) (by decide +kernel)
private theorem row22953 : Covered 22953 22954 :=
  one (certified_pair (j:=22953) (d:=39) p8430545083 p8430545161 (by decide +kernel))
private theorem p2773447 : Nat.Prime 2773447 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (13, 1), (31, 2), (37, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p31 (.cons p37 .nil))))) (by decide +kernel)
private theorem p8431278881 : Nat.Prime 8431278881 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 5), (5, 1), (19, 1), (2773447, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p2773447 .nil)))) (by decide +kernel)
private theorem p14449 : Nat.Prime 14449 :=
  certified_prime (a:=22) (f:=[(2, 4), (3, 1), (7, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p43 .nil)))) (by decide +kernel)
private theorem p4215640241 : Nat.Prime 4215640241 :=
  certified_prime (a:=6) (f:=[(2, 4), (5, 1), (7, 1), (521, 1), (14449, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p521 (.cons p14449 .nil))))) (by decide +kernel)
private theorem p8431280483 : Nat.Prime 8431280483 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (4215640241, 1)]) (.cons p2 (.cons p4215640241 .nil)) (by decide +kernel)
private theorem row22954 : Covered 22954 22955 :=
  one (certified_pair (j:=22954) (d:=801) p8431278881 p8431280483 (by decide +kernel))
private theorem p22079 : Nat.Prime 22079 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (19, 1), (83, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p83 .nil)))) (by decide +kernel)
private theorem p8432014259 : Nat.Prime 8432014259 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (257, 1), (743, 1), (22079, 1)]) (.cons p2 (.cons p257 (.cons p743 (.cons p22079 .nil)))) (by decide +kernel)
private theorem p156241 : Nat.Prime 156241 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 2), (5, 1), (7, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p31 .nil))))) (by decide +kernel)
private theorem p8432014289 : Nat.Prime 8432014289 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (3373, 1), (156241, 1)]) (.cons p2 (.cons p3373 (.cons p156241 .nil))) (by decide +kernel)
private theorem row22955 : Covered 22955 22956 :=
  one (certified_pair (j:=22955) (d:=15) p8432014259 p8432014289 (by decide +kernel))
private theorem p2607529 : Nat.Prime 2607529 :=
  certified_prime (a:=31) (f:=[(2, 3), (3, 1), (7, 1), (11, 1), (17, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p17 (.cons p83 .nil)))))) (by decide +kernel)
private theorem p8432748787 : Nat.Prime 8432748787 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (7, 2), (11, 1), (2607529, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p2607529 .nil))))) (by decide +kernel)
private theorem p1913 : Nat.Prime 1913 :=
  certified_prime (a:=3) (f:=[(2, 3), (239, 1)]) (.cons p2 (.cons p239 .nil)) (by decide +kernel)
private theorem p2551 : Nat.Prime 2551 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 2), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p58560757 : Nat.Prime 58560757 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1913, 1), (2551, 1)]) (.cons p2 (.cons p3 (.cons p1913 (.cons p2551 .nil)))) (by decide +kernel)
private theorem p8432749009 : Nat.Prime 8432749009 :=
  certified_prime_with_fuel (fuel:=33) (a:=14) (f:=[(2, 4), (3, 2), (58560757, 1)]) (.cons p2 (.cons p3 (.cons p58560757 .nil))) (by decide +kernel)
private theorem row22956 : Covered 22956 22957 :=
  one (certified_pair (j:=22956) (d:=111) p8432748787 p8432749009 (by decide +kernel))
private theorem p2729 : Nat.Prime 2729 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (31, 1)]) (.cons p2 (.cons p11 (.cons p31 .nil))) (by decide +kernel)
private theorem p38629 : Nat.Prime 38629 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (29, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p37 .nil)))) (by decide +kernel)
private theorem p8433483281 : Nat.Prime 8433483281 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (5, 1), (2729, 1), (38629, 1)]) (.cons p2 (.cons p5 (.cons p2729 (.cons p38629 .nil)))) (by decide +kernel)
private theorem p4972573 : Nat.Prime 4972573 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (11, 1), (29, 1), (433, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p29 (.cons p433 .nil))))) (by decide +kernel)
private theorem p527092739 : Nat.Prime 527092739 :=
  certified_prime (a:=2) (f:=[(2, 1), (53, 1), (4972573, 1)]) (.cons p2 (.cons p53 (.cons p4972573 .nil))) (by decide +kernel)
private theorem p4216741913 : Nat.Prime 4216741913 :=
  certified_prime (a:=3) (f:=[(2, 3), (527092739, 1)]) (.cons p2 (.cons p527092739 .nil)) (by decide +kernel)
private theorem p8433483827 : Nat.Prime 8433483827 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (4216741913, 1)]) (.cons p2 (.cons p4216741913 .nil)) (by decide +kernel)
private theorem row22957 : Covered 22957 22958 :=
  one (certified_pair (j:=22957) (d:=273) p8433483281 p8433483827 (by decide +kernel))
private theorem p523 : Nat.Prime 523 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p8434218077 : Nat.Prime 8434218077 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (41, 1), (107, 1), (523, 1), (919, 1)]) (.cons p2 (.cons p41 (.cons p107 (.cons p523 (.cons p919 .nil))))) (by decide +kernel)
private theorem p30781819 : Nat.Prime 30781819 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (29, 1), (109, 1), (541, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p109 (.cons p541 .nil))))) (by decide +kernel)
private theorem p8434218407 : Nat.Prime 8434218407 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (137, 1), (30781819, 1)]) (.cons p2 (.cons p137 (.cons p30781819 .nil))) (by decide +kernel)
private theorem row22958 : Covered 22958 22959 :=
  one (certified_pair (j:=22958) (d:=165) p8434218077 p8434218407 (by decide +kernel))
private theorem p1256323 : Nat.Prime 1256323 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (41, 1), (5107, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p5107 .nil)))) (by decide +kernel)
private theorem p8434952623 : Nat.Prime 8434952623 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (373, 1), (1256323, 1)]) (.cons p2 (.cons p3 (.cons p373 (.cons p1256323 .nil)))) (by decide +kernel)
private theorem p6143 : Nat.Prime 6143 :=
  certified_prime (a:=5) (f:=[(2, 1), (37, 1), (83, 1)]) (.cons p2 (.cons p37 (.cons p83 .nil))) (by decide +kernel)
private theorem p8434953301 : Nat.Prime 8434953301 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 2), (3, 1), (5, 2), (23, 1), (199, 1), (6143, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p199 (.cons p6143 .nil)))))) (by decide +kernel)
private theorem row22959 : Covered 22959 22960 :=
  one (certified_pair (j:=22959) (d:=339) p8434952623 p8434953301 (by decide +kernel))
private theorem p9851 : Nat.Prime 9851 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (197, 1)]) (.cons p2 (.cons p5 (.cons p197 .nil))) (by decide +kernel)
private theorem p8435687129 : Nat.Prime 8435687129 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (11, 1), (37, 1), (263, 1), (9851, 1)]) (.cons p2 (.cons p11 (.cons p37 (.cons p263 (.cons p9851 .nil))))) (by decide +kernel)
private theorem p216233 : Nat.Prime 216233 :=
  certified_prime (a:=3) (f:=[(2, 3), (151, 1), (179, 1)]) (.cons p2 (.cons p151 (.cons p179 .nil))) (by decide +kernel)
private theorem p1297399 : Nat.Prime 1297399 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (216233, 1)]) (.cons p2 (.cons p3 (.cons p216233 .nil))) (by decide +kernel)
private theorem p8435688299 : Nat.Prime 8435688299 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3251, 1), (1297399, 1)]) (.cons p2 (.cons p3251 (.cons p1297399 .nil))) (by decide +kernel)
private theorem row22960 : Covered 22960 22961 :=
  one (certified_pair (j:=22960) (d:=585) p8435687129 p8435688299 (by decide +kernel))
private theorem p47713 : Nat.Prime 47713 :=
  certified_prime (a:=10) (f:=[(2, 5), (3, 1), (7, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p71 .nil)))) (by decide +kernel)
private theorem p24524483 : Nat.Prime 24524483 :=
  certified_prime (a:=2) (f:=[(2, 1), (257, 1), (47713, 1)]) (.cons p2 (.cons p257 (.cons p47713 .nil))) (by decide +kernel)
private theorem p8436422153 : Nat.Prime 8436422153 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (43, 1), (24524483, 1)]) (.cons p2 (.cons p43 (.cons p24524483 .nil))) (by decide +kernel)
private theorem p6997 : Nat.Prime 6997 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (11, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p53 .nil)))) (by decide +kernel)
private theorem p4218211421 : Nat.Prime 4218211421 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (43, 1), (701, 1), (6997, 1)]) (.cons p2 (.cons p5 (.cons p43 (.cons p701 (.cons p6997 .nil))))) (by decide +kernel)
private theorem p8436422843 : Nat.Prime 8436422843 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (4218211421, 1)]) (.cons p2 (.cons p4218211421 .nil)) (by decide +kernel)
private theorem row22961 : Covered 22961 22962 :=
  one (certified_pair (j:=22961) (d:=345) p8436422153 p8436422843 (by decide +kernel))
private theorem p4909 : Nat.Prime 4909 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (409, 1)]) (.cons p2 (.cons p3 (.cons p409 .nil))) (by decide +kernel)
private theorem p468730957 : Nat.Prime 468730957 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (73, 1), (109, 1), (4909, 1)]) (.cons p2 (.cons p3 (.cons p73 (.cons p109 (.cons p4909 .nil))))) (by decide +kernel)
private theorem p8437157227 : Nat.Prime 8437157227 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 2), (468730957, 1)]) (.cons p2 (.cons p3 (.cons p468730957 .nil))) (by decide +kernel)
private theorem p8437157401 : Nat.Prime 8437157401 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 3), (3, 1), (5, 2), (7, 1), (811, 1), (2477, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p811 (.cons p2477 .nil)))))) (by decide +kernel)
private theorem row22962 : Covered 22962 22963 :=
  one (certified_pair (j:=22962) (d:=87) p8437157227 p8437157401 (by decide +kernel))
private theorem p3121 : Nat.Prime 3121 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p71147 : Nat.Prime 71147 :=
  certified_prime (a:=2) (f:=[(2, 1), (35573, 1)]) (.cons p2 (.cons p35573 .nil)) (by decide +kernel)
private theorem p8437891907 : Nat.Prime 8437891907 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (19, 1), (3121, 1), (71147, 1)]) (.cons p2 (.cons p19 (.cons p3121 (.cons p71147 .nil)))) (by decide +kernel)
private theorem p58937 : Nat.Prime 58937 :=
  certified_prime (a:=3) (f:=[(2, 3), (53, 1), (139, 1)]) (.cons p2 (.cons p53 (.cons p139 .nil))) (by decide +kernel)
private theorem p8437892417 : Nat.Prime 8437892417 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 6), (2237, 1), (58937, 1)]) (.cons p2 (.cons p2237 (.cons p58937 .nil))) (by decide +kernel)
private theorem row22963 : Covered 22963 22964 :=
  one (certified_pair (j:=22963) (d:=255) p8437891907 p8437892417 (by decide +kernel))
private theorem p6301 : Nat.Prime 6301 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 2), (5, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p9049 : Nat.Prime 9049 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (13, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p29 .nil)))) (by decide +kernel)
private theorem p8438626853 : Nat.Prime 8438626853 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (37, 1), (6301, 1), (9049, 1)]) (.cons p2 (.cons p37 (.cons p6301 (.cons p9049 .nil)))) (by decide +kernel)
private theorem p170857 : Nat.Prime 170857 :=
  certified_prime (a:=15) (f:=[(2, 3), (3, 3), (7, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p113 .nil)))) (by decide +kernel)
private theorem p8438627231 : Nat.Prime 8438627231 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (5, 1), (11, 1), (449, 1), (170857, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p449 (.cons p170857 .nil))))) (by decide +kernel)
private theorem row22964 : Covered 22964 22965 :=
  one (certified_pair (j:=22964) (d:=189) p8438626853 p8438627231 (by decide +kernel))
private theorem p8439361729 : Nat.Prime 8439361729 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 6), (3, 1), (7, 2), (571, 1), (1571, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p571 (.cons p1571 .nil))))) (by decide +kernel)
private theorem p61933 : Nat.Prime 61933 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (13, 1), (397, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p397 .nil)))) (by decide +kernel)
private theorem p8439362179 : Nat.Prime 8439362179 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (1747, 1), (61933, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p1747 (.cons p61933 .nil))))) (by decide +kernel)
private theorem row22965 : Covered 22965 22966 :=
  one (certified_pair (j:=22965) (d:=225) p8439361729 p8439362179 (by decide +kernel))
private theorem p8440096439 : Nat.Prime 8440096439 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (19, 1), (59, 1), (1103, 1), (3413, 1)]) (.cons p2 (.cons p19 (.cons p59 (.cons p1103 (.cons p3413 .nil))))) (by decide +kernel)
private theorem p688201 : Nat.Prime 688201 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 2), (31, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 (.cons p37 .nil))))) (by decide +kernel)
private theorem p28904443 : Nat.Prime 28904443 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (688201, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p688201 .nil)))) (by decide +kernel)
private theorem p8440097357 : Nat.Prime 8440097357 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (73, 1), (28904443, 1)]) (.cons p2 (.cons p73 (.cons p28904443 .nil))) (by decide +kernel)
private theorem row22966 : Covered 22966 22967 :=
  one (certified_pair (j:=22966) (d:=459) p8440096439 p8440097357 (by decide +kernel))
private theorem p4339 : Nat.Prime 4339 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 2), (241, 1)]) (.cons p2 (.cons p3 (.cons p241 .nil))) (by decide +kernel)
private theorem p36699263 : Nat.Prime 36699263 :=
  certified_prime (a:=5) (f:=[(2, 1), (4229, 1), (4339, 1)]) (.cons p2 (.cons p4229 (.cons p4339 .nil))) (by decide +kernel)
private theorem p8440830491 : Nat.Prime 8440830491 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (23, 1), (36699263, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p36699263 .nil)))) (by decide +kernel)
private theorem p188681 : Nat.Prime 188681 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (53, 1), (89, 1)]) (.cons p2 (.cons p5 (.cons p53 (.cons p89 .nil)))) (by decide +kernel)
private theorem p263776039 : Nat.Prime 263776039 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (233, 1), (188681, 1)]) (.cons p2 (.cons p3 (.cons p233 (.cons p188681 .nil)))) (by decide +kernel)
private theorem p1055104157 : Nat.Prime 1055104157 :=
  certified_prime (a:=2) (f:=[(2, 2), (263776039, 1)]) (.cons p2 (.cons p263776039 .nil)) (by decide +kernel)
private theorem p8440833257 : Nat.Prime 8440833257 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (1055104157, 1)]) (.cons p2 (.cons p1055104157 .nil)) (by decide +kernel)
private theorem row22967 : Covered 22967 22968 :=
  one (certified_pair (j:=22967) (d:=1383) p8440830491 p8440833257 (by decide +kernel))
private theorem p9803 : Nat.Prime 9803 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 2), (29, 1)]) (.cons p2 (.cons p13 (.cons p29 .nil))) (by decide +kernel)
private theorem p1176361 : Nat.Prime 1176361 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (5, 1), (9803, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p9803 .nil)))) (by decide +kernel)
private theorem p8441566537 : Nat.Prime 8441566537 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 1), (13, 1), (23, 1), (1176361, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p23 (.cons p1176361 .nil))))) (by decide +kernel)
private theorem p2897 : Nat.Prime 2897 :=
  certified_prime (a:=3) (f:=[(2, 4), (181, 1)]) (.cons p2 (.cons p181 .nil)) (by decide +kernel)
private theorem p17383 : Nat.Prime 17383 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (2897, 1)]) (.cons p2 (.cons p3 (.cons p2897 .nil))) (by decide +kernel)
private theorem p8441567227 : Nat.Prime 8441567227 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 3), (17, 1), (23, 2), (17383, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p23 (.cons p17383 .nil))))) (by decide +kernel)
private theorem row22968 : Covered 22968 22969 :=
  one (certified_pair (j:=22968) (d:=345) p8441566537 p8441567227 (by decide +kernel))
private theorem p22961 : Nat.Prime 22961 :=
  certified_prime (a:=6) (f:=[(2, 4), (5, 1), (7, 1), (41, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p41 .nil)))) (by decide +kernel)
private theorem p11021281 : Nat.Prime 11021281 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 1), (5, 1), (22961, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p22961 .nil)))) (by decide +kernel)
private theorem p8442301247 : Nat.Prime 8442301247 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (383, 1), (11021281, 1)]) (.cons p2 (.cons p383 (.cons p11021281 .nil))) (by decide +kernel)
private theorem p147727 : Nat.Prime 147727 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (29, 1), (283, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p283 .nil)))) (by decide +kernel)
private theorem p8442302597 : Nat.Prime 8442302597 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (13, 1), (157, 1), (147727, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p157 (.cons p147727 .nil))))) (by decide +kernel)
private theorem row22969 : Covered 22969 22970 :=
  one (certified_pair (j:=22969) (d:=675) p8442301247 p8442302597 (by decide +kernel))
private theorem p1055379613 : Nat.Prime 1055379613 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (103, 1), (223, 1), (547, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p103 (.cons p223 (.cons p547 .nil)))))) (by decide +kernel)
private theorem p4221518453 : Nat.Prime 4221518453 :=
  certified_prime (a:=2) (f:=[(2, 2), (1055379613, 1)]) (.cons p2 (.cons p1055379613 .nil)) (by decide +kernel)
private theorem p8443036907 : Nat.Prime 8443036907 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (4221518453, 1)]) (.cons p2 (.cons p4221518453 .nil)) (by decide +kernel)
private theorem p2609 : Nat.Prime 2609 :=
  certified_prime (a:=3) (f:=[(2, 4), (163, 1)]) (.cons p2 (.cons p163 .nil)) (by decide +kernel)
private theorem p4759 : Nat.Prime 4759 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p61 .nil)))) (by decide +kernel)
private theorem p8443037081 : Nat.Prime 8443037081 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (17, 1), (2609, 1), (4759, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p2609 (.cons p4759 .nil))))) (by decide +kernel)
private theorem row22970 : Covered 22970 22971 :=
  one (certified_pair (j:=22970) (d:=87) p8443036907 p8443037081 (by decide +kernel))
private theorem p3590039 : Nat.Prime 3590039 :=
  certified_prime (a:=13) (f:=[(2, 1), (1117, 1), (1607, 1)]) (.cons p2 (.cons p1117 (.cons p1607 .nil))) (by decide +kernel)
private theorem p28720313 : Nat.Prime 28720313 :=
  certified_prime (a:=3) (f:=[(2, 3), (3590039, 1)]) (.cons p2 (.cons p3590039 .nil)) (by decide +kernel)
private theorem p8443772023 : Nat.Prime 8443772023 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 1), (7, 2), (28720313, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p28720313 .nil)))) (by decide +kernel)
private theorem p21713 : Nat.Prime 21713 :=
  certified_prime (a:=3) (f:=[(2, 4), (23, 1), (59, 1)]) (.cons p2 (.cons p23 (.cons p59 .nil))) (by decide +kernel)
private theorem p43427 : Nat.Prime 43427 :=
  certified_prime (a:=2) (f:=[(2, 1), (21713, 1)]) (.cons p2 (.cons p21713 .nil)) (by decide +kernel)
private theorem p8443772173 : Nat.Prime 8443772173 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 2), (11, 1), (491, 1), (43427, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p491 (.cons p43427 .nil))))) (by decide +kernel)
private theorem row22971 : Covered 22971 22972 :=
  one (certified_pair (j:=22971) (d:=75) p8443772023 p8443772173 (by decide +kernel))
private theorem p2089 : Nat.Prime 2089 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p31986769 : Nat.Prime 31986769 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (11, 1), (29, 1), (2089, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p29 (.cons p2089 .nil))))) (by decide +kernel)
private theorem p383841229 : Nat.Prime 383841229 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (31986769, 1)]) (.cons p2 (.cons p3 (.cons p31986769 .nil))) (by decide +kernel)
private theorem p8444507039 : Nat.Prime 8444507039 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (11, 1), (383841229, 1)]) (.cons p2 (.cons p11 (.cons p383841229 .nil))) (by decide +kernel)
private theorem p35569 : Nat.Prime 35569 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 2), (13, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 .nil)))) (by decide +kernel)
private theorem p8444507429 : Nat.Prime 8444507429 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (61, 1), (139, 1), (35569, 1)]) (.cons p2 (.cons p7 (.cons p61 (.cons p139 (.cons p35569 .nil))))) (by decide +kernel)
private theorem row22972 : Covered 22972 22973 :=
  one (certified_pair (j:=22972) (d:=195) p8444507039 p8444507429 (by decide +kernel))
private theorem p45943 : Nat.Prime 45943 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (13, 1), (19, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 (.cons p31 .nil))))) (by decide +kernel)
private theorem p8445242261 : Nat.Prime 8445242261 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (5, 1), (7, 1), (13, 1), (101, 1), (45943, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p101 (.cons p45943 .nil)))))) (by decide +kernel)
private theorem p5258557 : Nat.Prime 5258557 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (43, 2), (79, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p79 .nil)))) (by decide +kernel)
private theorem p8445242543 : Nat.Prime 8445242543 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (11, 1), (73, 1), (5258557, 1)]) (.cons p2 (.cons p11 (.cons p73 (.cons p5258557 .nil)))) (by decide +kernel)
private theorem row22973 : Covered 22973 22974 :=
  one (certified_pair (j:=22973) (d:=141) p8445242261 p8445242543 (by decide +kernel))
private theorem p38047 : Nat.Prime 38047 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (373, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p373 .nil)))) (by decide +kernel)
private theorem p8445977437 : Nat.Prime 8445977437 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (1423, 1), (38047, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p1423 (.cons p38047 .nil))))) (by decide +kernel)
private theorem p469220987 : Nat.Prime 469220987 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (29, 1), (653, 1), (953, 1)]) (.cons p2 (.cons p13 (.cons p29 (.cons p653 (.cons p953 .nil))))) (by decide +kernel)
private theorem p8445977767 : Nat.Prime 8445977767 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (469220987, 1)]) (.cons p2 (.cons p3 (.cons p469220987 .nil))) (by decide +kernel)
private theorem row22974 : Covered 22974 22975 :=
  one (certified_pair (j:=22974) (d:=165) p8445977437 p8445977767 (by decide +kernel))
private theorem p15359 : Nat.Prime 15359 :=
  certified_prime (a:=11) (f:=[(2, 1), (7, 1), (1097, 1)]) (.cons p2 (.cons p7 (.cons p1097 .nil))) (by decide +kernel)
private theorem p1055839097 : Nat.Prime 1055839097 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (661, 1), (15359, 1)]) (.cons p2 (.cons p13 (.cons p661 (.cons p15359 .nil)))) (by decide +kernel)
private theorem p8446712777 : Nat.Prime 8446712777 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (1055839097, 1)]) (.cons p2 (.cons p1055839097 .nil)) (by decide +kernel)
private theorem p63409 : Nat.Prime 63409 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (1321, 1)]) (.cons p2 (.cons p3 (.cons p1321 .nil))) (by decide +kernel)
private theorem p8446712891 : Nat.Prime 8446712891 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (11, 1), (173, 1), (63409, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p173 (.cons p63409 .nil)))))) (by decide +kernel)
private theorem row22975 : Covered 22975 22976 :=
  one (certified_pair (j:=22975) (d:=57) p8446712777 p8446712891 (by decide +kernel))
private theorem p247421 : Nat.Prime 247421 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (89, 1), (139, 1)]) (.cons p2 (.cons p5 (.cons p89 (.cons p139 .nil)))) (by decide +kernel)
private theorem p8447447783 : Nat.Prime 8447447783 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (43, 1), (397, 1), (247421, 1)]) (.cons p2 (.cons p43 (.cons p397 (.cons p247421 .nil)))) (by decide +kernel)
private theorem p39953 : Nat.Prime 39953 :=
  certified_prime (a:=3) (f:=[(2, 4), (11, 1), (227, 1)]) (.cons p2 (.cons p11 (.cons p227 .nil))) (by decide +kernel)
private theorem p79907 : Nat.Prime 79907 :=
  certified_prime (a:=2) (f:=[(2, 1), (39953, 1)]) (.cons p2 (.cons p39953 .nil)) (by decide +kernel)
private theorem p8447448413 : Nat.Prime 8447448413 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (13, 1), (19, 1), (107, 1), (79907, 1)]) (.cons p2 (.cons p13 (.cons p19 (.cons p107 (.cons p79907 .nil))))) (by decide +kernel)
private theorem row22976 : Covered 22976 22977 :=
  one (certified_pair (j:=22976) (d:=315) p8447447783 p8447448413 (by decide +kernel))
private theorem p10831 : Nat.Prime 10831 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (19, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p2707751 : Nat.Prime 2707751 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 3), (10831, 1)]) (.cons p2 (.cons p5 (.cons p10831 .nil))) (by decide +kernel)
private theorem p54155021 : Nat.Prime 54155021 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (2707751, 1)]) (.cons p2 (.cons p5 (.cons p2707751 .nil))) (by decide +kernel)
private theorem p8448183277 : Nat.Prime 8448183277 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (54155021, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p54155021 .nil)))) (by decide +kernel)
private theorem p8448183511 : Nat.Prime 8448183511 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (127, 1), (281, 1), (607, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p127 (.cons p281 (.cons p607 .nil))))))) (by decide +kernel)
private theorem row22977 : Covered 22977 22978 :=
  one (certified_pair (j:=22977) (d:=117) p8448183277 p8448183511 (by decide +kernel))
private theorem p5639 : Nat.Prime 5639 :=
  certified_prime (a:=7) (f:=[(2, 1), (2819, 1)]) (.cons p2 (.cons p2819 .nil)) (by decide +kernel)
private theorem p11279 : Nat.Prime 11279 :=
  certified_prime (a:=7) (f:=[(2, 1), (5639, 1)]) (.cons p2 (.cons p5639 .nil)) (by decide +kernel)
private theorem p8448918437 : Nat.Prime 8448918437 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (31, 1), (863, 1), (11279, 1)]) (.cons p2 (.cons p7 (.cons p31 (.cons p863 (.cons p11279 .nil))))) (by decide +kernel)
private theorem p883 : Nat.Prime 883 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 2)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p10597 : Nat.Prime 10597 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (883, 1)]) (.cons p2 (.cons p3 (.cons p883 .nil))) (by decide +kernel)
private theorem p105971 : Nat.Prime 105971 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (10597, 1)]) (.cons p2 (.cons p5 (.cons p10597 .nil))) (by decide +kernel)
private theorem p211943 : Nat.Prime 211943 :=
  certified_prime (a:=5) (f:=[(2, 1), (105971, 1)]) (.cons p2 (.cons p105971 .nil)) (by decide +kernel)
private theorem p423887 : Nat.Prime 423887 :=
  certified_prime (a:=5) (f:=[(2, 1), (211943, 1)]) (.cons p2 (.cons p211943 .nil)) (by decide +kernel)
private theorem p2543323 : Nat.Prime 2543323 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (423887, 1)]) (.cons p2 (.cons p3 (.cons p423887 .nil))) (by decide +kernel)
private theorem p8448919007 : Nat.Prime 8448919007 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (11, 1), (151, 1), (2543323, 1)]) (.cons p2 (.cons p11 (.cons p151 (.cons p2543323 .nil)))) (by decide +kernel)
private theorem row22978 : Covered 22978 22979 :=
  one (certified_pair (j:=22978) (d:=285) p8448918437 p8448919007 (by decide +kernel))
private theorem p4951 : Nat.Prime 4951 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p8449653857 : Nat.Prime 8449653857 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 5), (7, 1), (19, 1), (401, 1), (4951, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p401 (.cons p4951 .nil))))) (by decide +kernel)
private theorem p16301 : Nat.Prime 16301 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (163, 1)]) (.cons p2 (.cons p5 (.cons p163 .nil))) (by decide +kernel)
private theorem p32603 : Nat.Prime 32603 :=
  certified_prime (a:=2) (f:=[(2, 1), (16301, 1)]) (.cons p2 (.cons p16301 .nil)) (by decide +kernel)
private theorem p4224827153 : Nat.Prime 4224827153 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (13, 1), (89, 1), (32603, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p89 (.cons p32603 .nil))))) (by decide +kernel)
private theorem p8449654307 : Nat.Prime 8449654307 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (4224827153, 1)]) (.cons p2 (.cons p4224827153 .nil)) (by decide +kernel)
private theorem row22979 : Covered 22979 22980 :=
  one (certified_pair (j:=22979) (d:=225) p8449653857 p8449654307 (by decide +kernel))
private theorem p8450389471 : Nat.Prime 8450389471 :=
  certified_prime_with_fuel (fuel:=33) (a:=15) (f:=[(2, 1), (3, 1), (5, 1), (71, 1), (883, 1), (4493, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p71 (.cons p883 (.cons p4493 .nil)))))) (by decide +kernel)
private theorem p8450389477 : Nat.Prime 8450389477 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 2), (3, 4), (5107, 2)]) (.cons p2 (.cons p3 (.cons p5107 .nil))) (by decide +kernel)
private theorem row22980 : Covered 22980 22981 :=
  one (certified_pair (j:=22980) (d:=3) p8450389471 p8450389477 (by decide +kernel))
private theorem p218873 : Nat.Prime 218873 :=
  certified_prime (a:=3) (f:=[(2, 3), (109, 1), (251, 1)]) (.cons p2 (.cons p109 (.cons p251 .nil))) (by decide +kernel)
private theorem p8451124277 : Nat.Prime 8451124277 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 2), (197, 1), (218873, 1)]) (.cons p2 (.cons p7 (.cons p197 (.cons p218873 .nil)))) (by decide +kernel)
private theorem p6397 : Nat.Prime 6397 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p41 .nil)))) (by decide +kernel)
private theorem p25589 : Nat.Prime 25589 :=
  certified_prime (a:=2) (f:=[(2, 2), (6397, 1)]) (.cons p2 (.cons p6397 .nil)) (by decide +kernel)
private theorem p384142069 : Nat.Prime 384142069 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (139, 1), (25589, 1)]) (.cons p2 (.cons p3 (.cons p139 (.cons p25589 .nil)))) (by decide +kernel)
private theorem p8451125519 : Nat.Prime 8451125519 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (11, 1), (384142069, 1)]) (.cons p2 (.cons p11 (.cons p384142069 .nil))) (by decide +kernel)
private theorem row22981 : Covered 22981 22982 :=
  one (certified_pair (j:=22981) (d:=621) p8451124277 p8451125519 (by decide +kernel))
private theorem p11491 : Nat.Prime 11491 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (383, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p383 .nil)))) (by decide +kernel)
private theorem p8451860321 : Nat.Prime 8451860321 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (5, 1), (4597, 1), (11491, 1)]) (.cons p2 (.cons p5 (.cons p4597 (.cons p11491 .nil)))) (by decide +kernel)
private theorem p2461229 : Nat.Prime 2461229 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (11, 1), (61, 1), (131, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p61 (.cons p131 .nil))))) (by decide +kernel)
private theorem p8451860387 : Nat.Prime 8451860387 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (17, 1), (101, 1), (2461229, 1)]) (.cons p2 (.cons p17 (.cons p101 (.cons p2461229 .nil)))) (by decide +kernel)
private theorem row22982 : Covered 22982 22983 :=
  one (certified_pair (j:=22982) (d:=33) p8451860321 p8451860387 (by decide +kernel))
private theorem p6067 : Nat.Prime 6067 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (337, 1)]) (.cons p2 (.cons p3 (.cons p337 .nil))) (by decide +kernel)
private theorem p182011 : Nat.Prime 182011 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (6067, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p6067 .nil)))) (by decide +kernel)
private theorem p1820111 : Nat.Prime 1820111 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (182011, 1)]) (.cons p2 (.cons p5 (.cons p182011 .nil))) (by decide +kernel)
private theorem p32761999 : Nat.Prime 32761999 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (1820111, 1)]) (.cons p2 (.cons p3 (.cons p1820111 .nil))) (by decide +kernel)
private theorem p8452595743 : Nat.Prime 8452595743 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 1), (43, 1), (32761999, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p32761999 .nil)))) (by decide +kernel)
private theorem p16811 : Nat.Prime 16811 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (41, 2)]) (.cons p2 (.cons p5 (.cons p41 .nil))) (by decide +kernel)
private theorem p336221 : Nat.Prime 336221 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (16811, 1)]) (.cons p2 (.cons p5 (.cons p16811 .nil))) (by decide +kernel)
private theorem p8452595941 : Nat.Prime 8452595941 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (419, 1), (336221, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p419 (.cons p336221 .nil))))) (by decide +kernel)
private theorem row22983 : Covered 22983 22984 :=
  one (certified_pair (j:=22983) (d:=99) p8452595743 p8452595941 (by decide +kernel))
private theorem p2129 : Nat.Prime 2129 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (19, 1)]) (.cons p2 (.cons p7 (.cons p19 .nil))) (by decide +kernel)
private theorem p4259 : Nat.Prime 4259 :=
  certified_prime (a:=2) (f:=[(2, 1), (2129, 1)]) (.cons p2 (.cons p2129 .nil)) (by decide +kernel)
private theorem p1056666419 : Nat.Prime 1056666419 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (4259, 1), (6529, 1)]) (.cons p2 (.cons p19 (.cons p4259 (.cons p6529 .nil)))) (by decide +kernel)
private theorem p8453331353 : Nat.Prime 8453331353 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (1056666419, 1)]) (.cons p2 (.cons p1056666419 .nil)) (by decide +kernel)
private theorem p76163 : Nat.Prime 76163 :=
  certified_prime (a:=2) (f:=[(2, 1), (113, 1), (337, 1)]) (.cons p2 (.cons p113 (.cons p337 .nil))) (by decide +kernel)
private theorem p8453331371 : Nat.Prime 8453331371 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (1009, 1), (76163, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p1009 (.cons p76163 .nil))))) (by decide +kernel)
private theorem row22984 : Covered 22984 22985 :=
  one (certified_pair (j:=22984) (d:=9) p8453331353 p8453331371 (by decide +kernel))
private theorem p3347 : Nat.Prime 3347 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (239, 1)]) (.cons p2 (.cons p7 (.cons p239 .nil))) (by decide +kernel)
private theorem p28703 : Nat.Prime 28703 :=
  certified_prime (a:=5) (f:=[(2, 1), (113, 1), (127, 1)]) (.cons p2 (.cons p113 (.cons p127 .nil))) (by decide +kernel)
private theorem p8454066809 : Nat.Prime 8454066809 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (11, 1), (3347, 1), (28703, 1)]) (.cons p2 (.cons p11 (.cons p3347 (.cons p28703 .nil)))) (by decide +kernel)
private theorem p1275893 : Nat.Prime 1275893 :=
  certified_prime (a:=2) (f:=[(2, 2), (307, 1), (1039, 1)]) (.cons p2 (.cons p307 (.cons p1039 .nil))) (by decide +kernel)
private theorem p8454067019 : Nat.Prime 8454067019 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3313, 1), (1275893, 1)]) (.cons p2 (.cons p3313 (.cons p1275893 .nil))) (by decide +kernel)
private theorem row22985 : Covered 22985 22986 :=
  one (certified_pair (j:=22985) (d:=105) p8454066809 p8454067019 (by decide +kernel))
private theorem p8454802399 : Nat.Prime 8454802399 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (61, 1), (1709, 1), (1931, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p61 (.cons p1709 (.cons p1931 .nil)))))) (by decide +kernel)
private theorem p4403543 : Nat.Prime 4403543 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (13, 1), (89, 1), (173, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p89 (.cons p173 .nil))))) (by decide +kernel)
private theorem p352283441 : Nat.Prime 352283441 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (4403543, 1)]) (.cons p2 (.cons p5 (.cons p4403543 .nil))) (by decide +kernel)
private theorem p704566883 : Nat.Prime 704566883 :=
  certified_prime (a:=2) (f:=[(2, 1), (352283441, 1)]) (.cons p2 (.cons p352283441 .nil)) (by decide +kernel)
private theorem p8454802597 : Nat.Prime 8454802597 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 2), (3, 1), (704566883, 1)]) (.cons p2 (.cons p3 (.cons p704566883 .nil))) (by decide +kernel)
private theorem row22986 : Covered 22986 22987 :=
  one (certified_pair (j:=22986) (d:=99) p8454802399 p8454802597 (by decide +kernel))
private theorem p3637 : Nat.Prime 3637 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (101, 1)]) (.cons p2 (.cons p3 (.cons p101 .nil))) (by decide +kernel)
private theorem p1192937 : Nat.Prime 1192937 :=
  certified_prime (a:=3) (f:=[(2, 3), (41, 1), (3637, 1)]) (.cons p2 (.cons p41 (.cons p3637 .nil))) (by decide +kernel)
private theorem p8455537457 : Nat.Prime 8455537457 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (443, 1), (1192937, 1)]) (.cons p2 (.cons p443 (.cons p1192937 .nil))) (by decide +kernel)
private theorem p15427 : Nat.Prime 15427 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (857, 1)]) (.cons p2 (.cons p3 (.cons p857 .nil))) (by decide +kernel)
private theorem p120793411 : Nat.Prime 120793411 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (5, 1), (29, 1), (15427, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p15427 .nil))))) (by decide +kernel)
private theorem p8455538771 : Nat.Prime 8455538771 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (120793411, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p120793411 .nil)))) (by decide +kernel)
private theorem row22987 : Covered 22987 22988 :=
  one (certified_pair (j:=22987) (d:=657) p8455537457 p8455538771 (by decide +kernel))
private theorem p326951 : Nat.Prime 326951 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 2), (13, 1), (503, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p503 .nil)))) (by decide +kernel)
private theorem p653903 : Nat.Prime 653903 :=
  certified_prime (a:=5) (f:=[(2, 1), (326951, 1)]) (.cons p2 (.cons p326951 .nil)) (by decide +kernel)
private theorem p8456273597 : Nat.Prime 8456273597 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (53, 1), (61, 1), (653903, 1)]) (.cons p2 (.cons p53 (.cons p61 (.cons p653903 .nil)))) (by decide +kernel)
private theorem p57347 : Nat.Prime 57347 :=
  certified_prime (a:=2) (f:=[(2, 1), (53, 1), (541, 1)]) (.cons p2 (.cons p53 (.cons p541 .nil))) (by decide +kernel)
private theorem p8456273927 : Nat.Prime 8456273927 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (17, 1), (4337, 1), (57347, 1)]) (.cons p2 (.cons p17 (.cons p4337 (.cons p57347 .nil)))) (by decide +kernel)
private theorem row22988 : Covered 22988 22989 :=
  one (certified_pair (j:=22988) (d:=165) p8456273597 p8456273927 (by decide +kernel))
private theorem p8457008431 : Nat.Prime 8457008431 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (13, 2), (293, 1), (5693, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p293 (.cons p5693 .nil)))))) (by decide +kernel)
private theorem p3187 : Nat.Prime 3187 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (59, 1)]) (.cons p2 (.cons p3 (.cons p59 .nil))) (by decide +kernel)
private theorem p6701 : Nat.Prime 6701 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (67, 1)]) (.cons p2 (.cons p5 (.cons p67 .nil))) (by decide +kernel)
private theorem p8457010453 : Nat.Prime 8457010453 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 2), (11, 1), (3187, 1), (6701, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p3187 (.cons p6701 .nil))))) (by decide +kernel)
private theorem row22989 : Covered 22989 22990 :=
  one (certified_pair (j:=22989) (d:=1011) p8457008431 p8457010453 (by decide +kernel))
private theorem p28933 : Nat.Prime 28933 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (2411, 1)]) (.cons p2 (.cons p3 (.cons p2411 .nil))) (by decide +kernel)
private theorem p173599 : Nat.Prime 173599 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (28933, 1)]) (.cons p2 (.cons p3 (.cons p28933 .nil))) (by decide +kernel)
private theorem p30206227 : Nat.Prime 30206227 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (29, 1), (173599, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p173599 .nil)))) (by decide +kernel)
private theorem p8457743561 : Nat.Prime 8457743561 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (7, 1), (30206227, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p30206227 .nil)))) (by decide +kernel)
private theorem p8761 : Nat.Prime 8761 :=
  certified_prime (a:=23) (f:=[(2, 3), (3, 1), (5, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p73 .nil)))) (by decide +kernel)
private theorem p8457746747 : Nat.Prime 8457746747 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (41, 1), (61, 1), (193, 1), (8761, 1)]) (.cons p2 (.cons p41 (.cons p61 (.cons p193 (.cons p8761 .nil))))) (by decide +kernel)
private theorem row22990 : Covered 22990 22991 :=
  one (certified_pair (j:=22990) (d:=1593) p8457743561 p8457746747 (by decide +kernel))
private theorem p2579 : Nat.Prime 2579 :=
  certified_prime (a:=2) (f:=[(2, 1), (1289, 1)]) (.cons p2 (.cons p1289 .nil)) (by decide +kernel)
private theorem p58567 : Nat.Prime 58567 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (43, 1), (227, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p227 .nil)))) (by decide +kernel)
private theorem p8458480409 : Nat.Prime 8458480409 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (7, 1), (2579, 1), (58567, 1)]) (.cons p2 (.cons p7 (.cons p2579 (.cons p58567 .nil)))) (by decide +kernel)
private theorem p4229240693 : Nat.Prime 4229240693 :=
  certified_prime (a:=2) (f:=[(2, 2), (41, 1), (73, 1), (457, 1), (773, 1)]) (.cons p2 (.cons p41 (.cons p73 (.cons p457 (.cons p773 .nil))))) (by decide +kernel)
private theorem p8458481387 : Nat.Prime 8458481387 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (4229240693, 1)]) (.cons p2 (.cons p4229240693 .nil)) (by decide +kernel)
private theorem row22991 : Covered 22991 22992 :=
  one (certified_pair (j:=22991) (d:=489) p8458480409 p8458481387 (by decide +kernel))
private theorem p8459215771 : Nat.Prime 8459215771 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (23, 1), (97, 1), (211, 1), (599, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p97 (.cons p211 (.cons p599 .nil))))))) (by decide +kernel)
private theorem p105277 : Nat.Prime 105277 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (31, 1), (283, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p283 .nil)))) (by decide +kernel)
private theorem p117489133 : Nat.Prime 117489133 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (31, 1), (105277, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p105277 .nil)))) (by decide +kernel)
private theorem p8459217577 : Nat.Prime 8459217577 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 2), (117489133, 1)]) (.cons p2 (.cons p3 (.cons p117489133 .nil))) (by decide +kernel)
private theorem row22992 : Covered 22992 22993 :=
  one (certified_pair (j:=22992) (d:=903) p8459215771 p8459217577 (by decide +kernel))
private theorem p1831 : Nat.Prime 1831 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p61 .nil)))) (by decide +kernel)
private theorem p11551 : Nat.Prime 11551 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 2), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 .nil))))) (by decide +kernel)
private theorem p8459952401 : Nat.Prime 8459952401 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (5, 2), (1831, 1), (11551, 1)]) (.cons p2 (.cons p5 (.cons p1831 (.cons p11551 .nil)))) (by decide +kernel)
private theorem p21061 : Nat.Prime 21061 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 4), (5, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p5307373 : Nat.Prime 5307373 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (7, 1), (21061, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p21061 .nil)))) (by decide +kernel)
private theorem p8459952563 : Nat.Prime 8459952563 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (797, 1), (5307373, 1)]) (.cons p2 (.cons p797 (.cons p5307373 .nil))) (by decide +kernel)
private theorem row22993 : Covered 22993 22994 :=
  one (certified_pair (j:=22993) (d:=81) p8459952401 p8459952563 (by decide +kernel))
private theorem p620467 : Nat.Prime 620467 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (17, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p17 (.cons p79 .nil)))))) (by decide +kernel)
private theorem p8460688013 : Nat.Prime 8460688013 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 2), (7, 1), (487, 1), (620467, 1)]) (.cons p2 (.cons p7 (.cons p487 (.cons p620467 .nil)))) (by decide +kernel)
private theorem p16631 : Nat.Prime 16631 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 1), (1663, 1)]) (.cons p2 (.cons p5 (.cons p1663 .nil))) (by decide +kernel)
private theorem p6359 : Nat.Prime 6359 :=
  certified_prime (a:=13) (f:=[(2, 1), (11, 1), (17, 2)]) (.cons p2 (.cons p11 (.cons p17 .nil))) (by decide +kernel)
private theorem p50873 : Nat.Prime 50873 :=
  certified_prime (a:=3) (f:=[(2, 3), (6359, 1)]) (.cons p2 (.cons p6359 .nil)) (by decide +kernel)
private theorem p8460688631 : Nat.Prime 8460688631 :=
  certified_prime_with_fuel (fuel:=33) (a:=26) (f:=[(2, 1), (5, 1), (16631, 1), (50873, 1)]) (.cons p2 (.cons p5 (.cons p16631 (.cons p50873 .nil)))) (by decide +kernel)
private theorem row22994 : Covered 22994 22995 :=
  one (certified_pair (j:=22994) (d:=309) p8460688013 p8460688631 (by decide +kernel))
private theorem p1291 : Nat.Prime 1291 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43 .nil)))) (by decide +kernel)
private theorem p28403 : Nat.Prime 28403 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (1291, 1)]) (.cons p2 (.cons p11 (.cons p1291 .nil))) (by decide +kernel)
private theorem p8461424119 : Nat.Prime 8461424119 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (41, 1), (173, 1), (28403, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p41 (.cons p173 (.cons p28403 .nil)))))) (by decide +kernel)
private theorem p87931 : Nat.Prime 87931 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 2), (5, 1), (977, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p977 .nil)))) (by decide +kernel)
private theorem p8461424269 : Nat.Prime 8461424269 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 7), (11, 1), (87931, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p87931 .nil)))) (by decide +kernel)
private theorem row22995 : Covered 22995 22996 :=
  one (certified_pair (j:=22995) (d:=75) p8461424119 p8461424269 (by decide +kernel))
private theorem p23003 : Nat.Prime 23003 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (31, 1), (53, 1)]) (.cons p2 (.cons p7 (.cons p31 (.cons p53 .nil)))) (by decide +kernel)
private theorem p1057769953 : Nat.Prime 1057769953 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (479, 1), (23003, 1)]) (.cons p2 (.cons p3 (.cons p479 (.cons p23003 .nil)))) (by decide +kernel)
private theorem p4231079813 : Nat.Prime 4231079813 :=
  certified_prime (a:=2) (f:=[(2, 2), (1057769953, 1)]) (.cons p2 (.cons p1057769953 .nil)) (by decide +kernel)
private theorem p8462159627 : Nat.Prime 8462159627 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (4231079813, 1)]) (.cons p2 (.cons p4231079813 .nil)) (by decide +kernel)
private theorem p8462160569 : Nat.Prime 8462160569 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (19, 2), (67, 1), (101, 1), (433, 1)]) (.cons p2 (.cons p19 (.cons p67 (.cons p101 (.cons p433 .nil))))) (by decide +kernel)
private theorem row22996 : Covered 22996 22997 :=
  one (certified_pair (j:=22996) (d:=471) p8462159627 p8462160569 (by decide +kernel))
private theorem p486653 : Nat.Prime 486653 :=
  certified_prime (a:=2) (f:=[(2, 2), (89, 1), (1367, 1)]) (.cons p2 (.cons p89 (.cons p1367 .nil))) (by decide +kernel)
private theorem p8462895671 : Nat.Prime 8462895671 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 1), (5, 1), (37, 1), (47, 1), (486653, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p47 (.cons p486653 .nil))))) (by decide +kernel)
private theorem p12301 : Nat.Prime 12301 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 2), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 .nil)))) (by decide +kernel)
private theorem p1623733 : Nat.Prime 1623733 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (12301, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p12301 .nil)))) (by decide +kernel)
private theorem p8462896397 : Nat.Prime 8462896397 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1303, 1), (1623733, 1)]) (.cons p2 (.cons p1303 (.cons p1623733 .nil))) (by decide +kernel)
private theorem row22997 : Covered 22997 22998 :=
  one (certified_pair (j:=22997) (d:=363) p8462895671 p8462896397 (by decide +kernel))
private theorem p6949 : Nat.Prime 6949 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (193, 1)]) (.cons p2 (.cons p3 (.cons p193 .nil))) (by decide +kernel)
private theorem p8463631837 : Nat.Prime 8463631837 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (6949, 1), (9227, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p6949 (.cons p9227 .nil))))) (by decide +kernel)
private theorem p1583171 : Nat.Prime 1583171 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (31, 1), (5107, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p5107 .nil)))) (by decide +kernel)
private theorem p8463632167 : Nat.Prime 8463632167 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 5), (11, 1), (1583171, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p1583171 .nil)))) (by decide +kernel)
private theorem row22998 : Covered 22998 22999 :=
  one (certified_pair (j:=22998) (d:=165) p8463631837 p8463632167 (by decide +kernel))
private theorem p46649 : Nat.Prime 46649 :=
  certified_prime (a:=15) (f:=[(2, 3), (7, 3), (17, 1)]) (.cons p2 (.cons p7 (.cons p17 .nil))) (by decide +kernel)
private theorem p8464367753 : Nat.Prime 8464367753 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (37, 1), (613, 1), (46649, 1)]) (.cons p2 (.cons p37 (.cons p613 (.cons p46649 .nil)))) (by decide +kernel)
private theorem p35677 : Nat.Prime 35677 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (991, 1)]) (.cons p2 (.cons p3 (.cons p991 .nil))) (by decide +kernel)
private theorem p8464368251 : Nat.Prime 8464368251 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 3), (13, 1), (73, 1), (35677, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p73 (.cons p35677 .nil))))) (by decide +kernel)
private theorem row22999 : Covered 22999 23000 :=
  one (certified_pair (j:=22999) (d:=249) p8464367753 p8464368251 (by decide +kernel))
private theorem p52906891 : Nat.Prime 52906891 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (17, 1), (227, 1), (457, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p227 (.cons p457 .nil)))))) (by decide +kernel)
private theorem p8465102561 : Nat.Prime 8465102561 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 5), (5, 1), (52906891, 1)]) (.cons p2 (.cons p5 (.cons p52906891 .nil))) (by decide +kernel)
private theorem p225941 : Nat.Prime 225941 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (13, 1), (79, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p13 (.cons p79 .nil))))) (by decide +kernel)
private theorem p8465105507 : Nat.Prime 8465105507 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (11, 1), (13, 1), (131, 1), (225941, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p131 (.cons p225941 .nil))))) (by decide +kernel)
private theorem row23000 : Covered 23000 23001 :=
  one (certified_pair (j:=23000) (d:=1473) p8465102561 p8465105507 (by decide +kernel))
private theorem p4019867 : Nat.Prime 4019867 :=
  certified_prime (a:=2) (f:=[(2, 1), (67, 1), (131, 1), (229, 1)]) (.cons p2 (.cons p67 (.cons p131 (.cons p229 .nil)))) (by decide +kernel)
private theorem p8465839903 : Nat.Prime 8465839903 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 4), (13, 1), (4019867, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p4019867 .nil)))) (by decide +kernel)
private theorem p7752601 : Nat.Prime 7752601 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 2), (5, 2), (59, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p59 (.cons p73 .nil))))) (by decide +kernel)
private theorem p8465840293 : Nat.Prime 8465840293 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (13, 1), (7752601, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p7752601 .nil))))) (by decide +kernel)
private theorem row23001 : Covered 23001 23002 :=
  one (certified_pair (j:=23001) (d:=195) p8465839903 p8465840293 (by decide +kernel))
private theorem p7669 : Nat.Prime 7669 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (71, 1)]) (.cons p2 (.cons p3 (.cons p71 .nil))) (by decide +kernel)
private theorem p184056001 : Nat.Prime 184056001 :=
  certified_prime (a:=14) (f:=[(2, 6), (3, 1), (5, 3), (7669, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7669 .nil)))) (by decide +kernel)
private theorem p8466576047 : Nat.Prime 8466576047 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (23, 1), (184056001, 1)]) (.cons p2 (.cons p23 (.cons p184056001 .nil))) (by decide +kernel)
private theorem p2841133 : Nat.Prime 2841133 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (149, 1), (227, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p149 (.cons p227 .nil))))) (by decide +kernel)
private theorem p8466576341 : Nat.Prime 8466576341 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (149, 1), (2841133, 1)]) (.cons p2 (.cons p5 (.cons p149 (.cons p2841133 .nil)))) (by decide +kernel)
private theorem row23002 : Covered 23002 23003 :=
  one (certified_pair (j:=23002) (d:=147) p8466576047 p8466576341 (by decide +kernel))
private theorem p482743 : Nat.Prime 482743 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (13, 1), (2063, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p2063 .nil)))) (by decide +kernel)
private theorem p4233656111 : Nat.Prime 4233656111 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (877, 1), (482743, 1)]) (.cons p2 (.cons p5 (.cons p877 (.cons p482743 .nil)))) (by decide +kernel)
private theorem p8467312223 : Nat.Prime 8467312223 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (4233656111, 1)]) (.cons p2 (.cons p4233656111 .nil)) (by decide +kernel)
private theorem p30240401 : Nat.Prime 30240401 :=
  certified_prime (a:=6) (f:=[(2, 4), (5, 2), (19, 1), (23, 1), (173, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p23 (.cons p173 .nil))))) (by decide +kernel)
private theorem p60480803 : Nat.Prime 60480803 :=
  certified_prime (a:=2) (f:=[(2, 1), (30240401, 1)]) (.cons p2 (.cons p30240401 .nil)) (by decide +kernel)
private theorem p8467312421 : Nat.Prime 8467312421 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (5, 1), (7, 1), (60480803, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p60480803 .nil)))) (by decide +kernel)
private theorem row23003 : Covered 23003 23004 :=
  one (certified_pair (j:=23003) (d:=99) p8467312223 p8467312421 (by decide +kernel))
private theorem p79111 : Nat.Prime 79111 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (5, 1), (293, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p293 .nil)))) (by decide +kernel)
private theorem p1265777 : Nat.Prime 1265777 :=
  certified_prime (a:=3) (f:=[(2, 4), (79111, 1)]) (.cons p2 (.cons p79111 .nil)) (by decide +kernel)
private theorem p8468048131 : Nat.Prime 8468048131 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 1), (3, 1), (5, 1), (223, 1), (1265777, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p223 (.cons p1265777 .nil))))) (by decide +kernel)
private theorem p1483 : Nat.Prime 1483 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 .nil)))) (by decide +kernel)
private theorem p44104421 : Nat.Prime 44104421 :=
  certified_prime (a:=14) (f:=[(2, 2), (5, 1), (1483, 1), (1487, 1)]) (.cons p2 (.cons p5 (.cons p1483 (.cons p1487 .nil)))) (by decide +kernel)
private theorem p8468048833 : Nat.Prime 8468048833 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 6), (3, 1), (44104421, 1)]) (.cons p2 (.cons p3 (.cons p44104421 .nil))) (by decide +kernel)
private theorem row23004 : Covered 23004 23005 :=
  one (certified_pair (j:=23004) (d:=351) p8468048131 p8468048833 (by decide +kernel))
private theorem p13928921 : Nat.Prime 13928921 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (31, 1), (47, 1), (239, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p47 (.cons p239 .nil))))) (by decide +kernel)
private theorem p8468783969 : Nat.Prime 8468783969 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (19, 1), (13928921, 1)]) (.cons p2 (.cons p19 (.cons p13928921 .nil))) (by decide +kernel)
private theorem p6421 : Nat.Prime 6421 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p107 .nil)))) (by decide +kernel)
private theorem p146013541 : Nat.Prime 146013541 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (379, 1), (6421, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p379 (.cons p6421 .nil))))) (by decide +kernel)
private theorem p8468785379 : Nat.Prime 8468785379 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (29, 1), (146013541, 1)]) (.cons p2 (.cons p29 (.cons p146013541 .nil))) (by decide +kernel)
private theorem row23005 : Covered 23005 23006 :=
  one (certified_pair (j:=23005) (d:=705) p8468783969 p8468785379 (by decide +kernel))
private theorem p5171 : Nat.Prime 5171 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (47, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p47 .nil)))) (by decide +kernel)
private theorem p4633217 : Nat.Prime 4633217 :=
  certified_prime (a:=3) (f:=[(2, 7), (7, 1), (5171, 1)]) (.cons p2 (.cons p7 (.cons p5171 .nil))) (by decide +kernel)
private theorem p4234760339 : Nat.Prime 4234760339 :=
  certified_prime (a:=2) (f:=[(2, 1), (457, 1), (4633217, 1)]) (.cons p2 (.cons p457 (.cons p4633217 .nil))) (by decide +kernel)
private theorem p8469520679 : Nat.Prime 8469520679 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (4234760339, 1)]) (.cons p2 (.cons p4234760339 .nil)) (by decide +kernel)
private theorem p13033 : Nat.Prime 13033 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (181, 1)]) (.cons p2 (.cons p3 (.cons p181 .nil))) (by decide +kernel)
private theorem p23209 : Nat.Prime 23209 :=
  certified_prime (a:=31) (f:=[(2, 3), (3, 1), (967, 1)]) (.cons p2 (.cons p3 (.cons p967 .nil))) (by decide +kernel)
private theorem p8469521117 : Nat.Prime 8469521117 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (13033, 1), (23209, 1)]) (.cons p2 (.cons p7 (.cons p13033 (.cons p23209 .nil)))) (by decide +kernel)
private theorem row23006 : Covered 23006 23007 :=
  one (certified_pair (j:=23006) (d:=219) p8469520679 p8469521117 (by decide +kernel))
private theorem p10613 : Nat.Prime 10613 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (379, 1)]) (.cons p2 (.cons p7 (.cons p379 .nil))) (by decide +kernel)
private theorem p8470256527 : Nat.Prime 8470256527 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (101, 1), (439, 1), (10613, 1)]) (.cons p2 (.cons p3 (.cons p101 (.cons p439 (.cons p10613 .nil))))) (by decide +kernel)
private theorem p2276951 : Nat.Prime 2276951 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 2), (13, 1), (31, 1), (113, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p31 (.cons p113 .nil))))) (by decide +kernel)
private theorem p141170963 : Nat.Prime 141170963 :=
  certified_prime (a:=5) (f:=[(2, 1), (31, 1), (2276951, 1)]) (.cons p2 (.cons p31 (.cons p2276951 .nil))) (by decide +kernel)
private theorem p8470257781 : Nat.Prime 8470257781 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (141170963, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p141170963 .nil)))) (by decide +kernel)
private theorem row23007 : Covered 23007 23008 :=
  one (certified_pair (j:=23007) (d:=627) p8470256527 p8470257781 (by decide +kernel))
private theorem p18908467 : Nat.Prime 18908467 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (137, 1), (23003, 1)]) (.cons p2 (.cons p3 (.cons p137 (.cons p23003 .nil)))) (by decide +kernel)
private theorem p8470993217 : Nat.Prime 8470993217 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 6), (7, 1), (18908467, 1)]) (.cons p2 (.cons p7 (.cons p18908467 .nil))) (by decide +kernel)
private theorem p6449 : Nat.Prime 6449 :=
  certified_prime (a:=3) (f:=[(2, 4), (13, 1), (31, 1)]) (.cons p2 (.cons p13 (.cons p31 .nil))) (by decide +kernel)
private theorem p4235496833 : Nat.Prime 4235496833 :=
  certified_prime (a:=3) (f:=[(2, 7), (7, 1), (733, 1), (6449, 1)]) (.cons p2 (.cons p7 (.cons p733 (.cons p6449 .nil)))) (by decide +kernel)
private theorem p8470993667 : Nat.Prime 8470993667 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (4235496833, 1)]) (.cons p2 (.cons p4235496833 .nil)) (by decide +kernel)
private theorem row23008 : Covered 23008 23009 :=
  one (certified_pair (j:=23008) (d:=225) p8470993217 p8470993667 (by decide +kernel))
private theorem p6079 : Nat.Prime 6079 :=
  certified_prime (a:=17) (f:=[(2, 1), (3, 1), (1013, 1)]) (.cons p2 (.cons p3 (.cons p1013 .nil))) (by decide +kernel)
private theorem p243161 : Nat.Prime 243161 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (6079, 1)]) (.cons p2 (.cons p5 (.cons p6079 .nil))) (by decide +kernel)
private theorem p423586463 : Nat.Prime 423586463 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (67, 1), (243161, 1)]) (.cons p2 (.cons p13 (.cons p67 (.cons p243161 .nil)))) (by decide +kernel)
private theorem p8471729261 : Nat.Prime 8471729261 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (423586463, 1)]) (.cons p2 (.cons p5 (.cons p423586463 .nil))) (by decide +kernel)
private theorem p1993 : Nat.Prime 1993 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p83 .nil))) (by decide +kernel)
private theorem p67763 : Nat.Prime 67763 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (1993, 1)]) (.cons p2 (.cons p17 (.cons p1993 .nil))) (by decide +kernel)
private theorem p4235865131 : Nat.Prime 4235865131 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (19, 1), (47, 1), (67763, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p19 (.cons p47 (.cons p67763 .nil)))))) (by decide +kernel)
private theorem p8471730263 : Nat.Prime 8471730263 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (4235865131, 1)]) (.cons p2 (.cons p4235865131 .nil)) (by decide +kernel)
private theorem row23009 : Covered 23009 23010 :=
  one (certified_pair (j:=23009) (d:=501) p8471729261 p8471730263 (by decide +kernel))
private theorem p59021 : Nat.Prime 59021 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (13, 1), (227, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p227 .nil)))) (by decide +kernel)
private theorem p8472464551 : Nat.Prime 8472464551 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (5, 2), (11, 1), (29, 1), (59021, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p29 (.cons p59021 .nil)))))) (by decide +kernel)
private theorem p16419511 : Nat.Prime 16419511 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 5), (5, 1), (29, 1), (233, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p233 .nil))))) (by decide +kernel)
private theorem p8472467677 : Nat.Prime 8472467677 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (43, 1), (16419511, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p16419511 .nil)))) (by decide +kernel)
private theorem row23010 : Covered 23010 23011 :=
  one (certified_pair (j:=23010) (d:=1563) p8472464551 p8472467677 (by decide +kernel))
private theorem p1633231 : Nat.Prime 1633231 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (5, 1), (23, 1), (263, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p263 .nil))))) (by decide +kernel)
private theorem p8473202429 : Nat.Prime 8473202429 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1297, 1), (1633231, 1)]) (.cons p2 (.cons p1297 (.cons p1633231 .nil))) (by decide +kernel)
private theorem p5743 : Nat.Prime 5743 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 2), (11, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p29 .nil)))) (by decide +kernel)
private theorem p2538407 : Nat.Prime 2538407 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (17, 1), (5743, 1)]) (.cons p2 (.cons p13 (.cons p17 (.cons p5743 .nil)))) (by decide +kernel)
private theorem p8473202567 : Nat.Prime 8473202567 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (1669, 1), (2538407, 1)]) (.cons p2 (.cons p1669 (.cons p2538407 .nil))) (by decide +kernel)
private theorem row23011 : Covered 23011 23012 :=
  one (certified_pair (j:=23011) (d:=69) p8473202429 p8473202567 (by decide +kernel))
private theorem p418177 : Nat.Prime 418177 :=
  certified_prime (a:=15) (f:=[(2, 7), (3, 3), (11, 2)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p124616747 : Nat.Prime 124616747 :=
  certified_prime (a:=2) (f:=[(2, 1), (149, 1), (418177, 1)]) (.cons p2 (.cons p149 (.cons p418177 .nil))) (by decide +kernel)
private theorem p8473938797 : Nat.Prime 8473938797 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (17, 1), (124616747, 1)]) (.cons p2 (.cons p17 (.cons p124616747 .nil))) (by decide +kernel)
private theorem p1987 : Nat.Prime 1987 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (331, 1)]) (.cons p2 (.cons p3 (.cons p331 .nil))) (by decide +kernel)
private theorem p5077 : Nat.Prime 5077 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p426469 : Nat.Prime 426469 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (5077, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p5077 .nil)))) (by decide +kernel)
private theorem p8473939031 : Nat.Prime 8473939031 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 1), (5, 1), (1987, 1), (426469, 1)]) (.cons p2 (.cons p5 (.cons p1987 (.cons p426469 .nil)))) (by decide +kernel)
private theorem row23012 : Covered 23012 23013 :=
  one (certified_pair (j:=23012) (d:=117) p8473938797 p8473939031 (by decide +kernel))
private theorem p121553 : Nat.Prime 121553 :=
  certified_prime (a:=3) (f:=[(2, 4), (71, 1), (107, 1)]) (.cons p2 (.cons p71 (.cons p107 .nil))) (by decide +kernel)
private theorem p706222931 : Nat.Prime 706222931 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (83, 1), (121553, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p83 (.cons p121553 .nil))))) (by decide +kernel)
private theorem p8474675173 : Nat.Prime 8474675173 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (706222931, 1)]) (.cons p2 (.cons p3 (.cons p706222931 .nil))) (by decide +kernel)
private theorem p18149 : Nat.Prime 18149 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (349, 1)]) (.cons p2 (.cons p13 (.cons p349 .nil))) (by decide +kernel)
private theorem p8474675551 : Nat.Prime 8474675551 :=
  certified_prime_with_fuel (fuel:=33) (a:=12) (f:=[(2, 1), (3, 1), (5, 2), (11, 1), (283, 1), (18149, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p283 (.cons p18149 .nil)))))) (by decide +kernel)
private theorem row23013 : Covered 23013 23014 :=
  one (certified_pair (j:=23013) (d:=189) p8474675173 p8474675551 (by decide +kernel))
private theorem p26513 : Nat.Prime 26513 :=
  certified_prime (a:=3) (f:=[(2, 4), (1657, 1)]) (.cons p2 (.cons p1657 .nil)) (by decide +kernel)
private theorem p159079 : Nat.Prime 159079 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (26513, 1)]) (.cons p2 (.cons p3 (.cons p26513 .nil))) (by decide +kernel)
private theorem p8475410963 : Nat.Prime 8475410963 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (17, 1), (1567, 1), (159079, 1)]) (.cons p2 (.cons p17 (.cons p1567 (.cons p159079 .nil)))) (by decide +kernel)
private theorem p2777 : Nat.Prime 2777 :=
  certified_prime (a:=3) (f:=[(2, 3), (347, 1)]) (.cons p2 (.cons p347 .nil)) (by decide +kernel)
private theorem p971951 : Nat.Prime 971951 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 2), (7, 1), (2777, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p2777 .nil)))) (by decide +kernel)
private theorem p8475412721 : Nat.Prime 8475412721 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (5, 1), (109, 1), (971951, 1)]) (.cons p2 (.cons p5 (.cons p109 (.cons p971951 .nil)))) (by decide +kernel)
private theorem row23014 : Covered 23014 23015 :=
  one (certified_pair (j:=23014) (d:=879) p8475410963 p8475412721 (by decide +kernel))
private theorem p1597 : Nat.Prime 1597 :=
  certified_prime (a:=11) (f:=[(2, 2), (3, 1), (7, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 .nil)))) (by decide +kernel)
private theorem p8476147769 : Nat.Prime 8476147769 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (11, 2), (1597, 1), (5483, 1)]) (.cons p2 (.cons p11 (.cons p1597 (.cons p5483 .nil)))) (by decide +kernel)
private theorem p251473 : Nat.Prime 251473 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (13, 2), (31, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p31 .nil)))) (by decide +kernel)
private theorem p8476148939 : Nat.Prime 8476148939 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (19, 1), (887, 1), (251473, 1)]) (.cons p2 (.cons p19 (.cons p887 (.cons p251473 .nil)))) (by decide +kernel)
private theorem row23015 : Covered 23015 23016 :=
  one (certified_pair (j:=23015) (d:=585) p8476147769 p8476148939 (by decide +kernel))
private theorem p88873 : Nat.Prime 88873 :=
  certified_prime (a:=15) (f:=[(2, 3), (3, 1), (7, 1), (23, 2)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 .nil)))) (by decide +kernel)
private theorem p8476884487 : Nat.Prime 8476884487 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 2), (7, 1), (757, 1), (88873, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p757 (.cons p88873 .nil))))) (by decide +kernel)
private theorem p62129 : Nat.Prime 62129 :=
  certified_prime (a:=3) (f:=[(2, 4), (11, 1), (353, 1)]) (.cons p2 (.cons p11 (.cons p353 .nil))) (by decide +kernel)
private theorem p1863871 : Nat.Prime 1863871 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (62129, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p62129 .nil)))) (by decide +kernel)
private theorem p8476885309 : Nat.Prime 8476885309 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 1), (379, 1), (1863871, 1)]) (.cons p2 (.cons p3 (.cons p379 (.cons p1863871 .nil)))) (by decide +kernel)
private theorem row23016 : Covered 23016 23017 :=
  one (certified_pair (j:=23016) (d:=411) p8476884487 p8476885309 (by decide +kernel))
private theorem p46049 : Nat.Prime 46049 :=
  certified_prime (a:=3) (f:=[(2, 5), (1439, 1)]) (.cons p2 (.cons p1439 .nil)) (by decide +kernel)
private theorem p8477620901 : Nat.Prime 8477620901 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (5, 2), (7, 1), (263, 1), (46049, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p263 (.cons p46049 .nil))))) (by decide +kernel)
private theorem p204487 : Nat.Prime 204487 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (173, 1), (197, 1)]) (.cons p2 (.cons p3 (.cons p173 (.cons p197 .nil)))) (by decide +kernel)
private theorem p8477622047 : Nat.Prime 8477622047 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (19, 1), (1091, 1), (204487, 1)]) (.cons p2 (.cons p19 (.cons p1091 (.cons p204487 .nil)))) (by decide +kernel)
private theorem row23017 : Covered 23017 23018 :=
  one (certified_pair (j:=23017) (d:=573) p8477620901 p8477622047 (by decide +kernel))
private theorem p14081 : Nat.Prime 14081 :=
  certified_prime (a:=3) (f:=[(2, 8), (5, 1), (11, 1)]) (.cons p2 (.cons p5 (.cons p11 .nil))) (by decide +kernel)
private theorem p591403 : Nat.Prime 591403 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (14081, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p14081 .nil)))) (by decide +kernel)
private theorem p2365613 : Nat.Prime 2365613 :=
  certified_prime (a:=2) (f:=[(2, 2), (591403, 1)]) (.cons p2 (.cons p591403 .nil)) (by decide +kernel)
private theorem p8478356993 : Nat.Prime 8478356993 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 9), (7, 1), (2365613, 1)]) (.cons p2 (.cons p7 (.cons p2365613 .nil))) (by decide +kernel)
private theorem p4057 : Nat.Prime 4057 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (13, 2)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p8478359171 : Nat.Prime 8478359171 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (5, 1), (17, 1), (19, 1), (647, 1), (4057, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p19 (.cons p647 (.cons p4057 .nil)))))) (by decide +kernel)
private theorem row23018 : Covered 23018 23019 :=
  one (certified_pair (j:=23018) (d:=1089) p8478356993 p8478359171 (by decide +kernel))
private theorem p8479094473 : Nat.Prime 8479094473 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 3), (29, 1), (131, 1), (10333, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p131 (.cons p10333 .nil))))) (by decide +kernel)
private theorem p6481 : Nat.Prime 6481 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 4), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p3175691 : Nat.Prime 3175691 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 2), (6481, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p6481 .nil)))) (by decide +kernel)
private theorem p8479094971 : Nat.Prime 8479094971 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (89, 1), (3175691, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p89 (.cons p3175691 .nil))))) (by decide +kernel)
private theorem row23019 : Covered 23019 23020 :=
  one (certified_pair (j:=23019) (d:=249) p8479094473 p8479094971 (by decide +kernel))
private theorem p1823 : Nat.Prime 1823 :=
  certified_prime (a:=5) (f:=[(2, 1), (911, 1)]) (.cons p2 (.cons p911 .nil)) (by decide +kernel)
private theorem p12241 : Nat.Prime 12241 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 2), (5, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p8479830341 : Nat.Prime 8479830341 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (19, 1), (1823, 1), (12241, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p1823 (.cons p12241 .nil))))) (by decide +kernel)
private theorem p6547 : Nat.Prime 6547 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1091, 1)]) (.cons p2 (.cons p3 (.cons p1091 .nil))) (by decide +kernel)
private theorem p9257459 : Nat.Prime 9257459 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (101, 1), (6547, 1)]) (.cons p2 (.cons p7 (.cons p101 (.cons p6547 .nil)))) (by decide +kernel)
private theorem p4239916223 : Nat.Prime 4239916223 :=
  certified_prime (a:=5) (f:=[(2, 1), (229, 1), (9257459, 1)]) (.cons p2 (.cons p229 (.cons p9257459 .nil))) (by decide +kernel)
private theorem p8479832447 : Nat.Prime 8479832447 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (4239916223, 1)]) (.cons p2 (.cons p4239916223 .nil)) (by decide +kernel)
private theorem row23020 : Covered 23020 23021 :=
  one (certified_pair (j:=23020) (d:=1053) p8479830341 p8479832447 (by decide +kernel))
private theorem p23017 : Nat.Prime 23017 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (7, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p137 .nil)))) (by decide +kernel)
private theorem p41983009 : Nat.Prime 41983009 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (19, 1), (23017, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p23017 .nil)))) (by decide +kernel)
private theorem p8480567819 : Nat.Prime 8480567819 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (101, 1), (41983009, 1)]) (.cons p2 (.cons p101 (.cons p41983009 .nil))) (by decide +kernel)
private theorem p284659 : Nat.Prime 284659 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (19, 1), (227, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p19 (.cons p227 .nil))))) (by decide +kernel)
private theorem p1138637 : Nat.Prime 1138637 :=
  certified_prime (a:=2) (f:=[(2, 2), (284659, 1)]) (.cons p2 (.cons p284659 .nil)) (by decide +kernel)
private theorem p8480568377 : Nat.Prime 8480568377 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (7, 2), (19, 1), (1138637, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p1138637 .nil)))) (by decide +kernel)
private theorem row23021 : Covered 23021 23022 :=
  one (certified_pair (j:=23021) (d:=279) p8480567819 p8480568377 (by decide +kernel))
private theorem p7853 : Nat.Prime 7853 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (151, 1)]) (.cons p2 (.cons p13 (.cons p151 .nil))) (by decide +kernel)
private theorem p157061 : Nat.Prime 157061 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7853, 1)]) (.cons p2 (.cons p5 (.cons p7853 .nil))) (by decide +kernel)
private theorem p942367 : Nat.Prime 942367 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (157061, 1)]) (.cons p2 (.cons p3 (.cons p157061 .nil))) (by decide +kernel)
private theorem p5654203 : Nat.Prime 5654203 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (942367, 1)]) (.cons p2 (.cons p3 (.cons p942367 .nil))) (by decide +kernel)
private theorem p8481304501 : Nat.Prime 8481304501 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 2), (3, 1), (5, 3), (5654203, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p5654203 .nil)))) (by decide +kernel)
private theorem p4050289 : Nat.Prime 4050289 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 2), (11, 1), (2557, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p2557 .nil)))) (by decide +kernel)
private theorem p8481305167 : Nat.Prime 8481305167 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (349, 1), (4050289, 1)]) (.cons p2 (.cons p3 (.cons p349 (.cons p4050289 .nil)))) (by decide +kernel)
private theorem row23022 : Covered 23022 23023 :=
  one (certified_pair (j:=23022) (d:=333) p8481304501 p8481305167 (by decide +kernel))
private theorem p3767 : Nat.Prime 3767 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (269, 1)]) (.cons p2 (.cons p7 (.cons p269 .nil))) (by decide +kernel)
private theorem p112583 : Nat.Prime 112583 :=
  certified_prime (a:=5) (f:=[(2, 1), (181, 1), (311, 1)]) (.cons p2 (.cons p181 (.cons p311 .nil))) (by decide +kernel)
private theorem p225167 : Nat.Prime 225167 :=
  certified_prime (a:=5) (f:=[(2, 1), (112583, 1)]) (.cons p2 (.cons p112583 .nil)) (by decide +kernel)
private theorem p8482040891 : Nat.Prime 8482040891 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (3767, 1), (225167, 1)]) (.cons p2 (.cons p5 (.cons p3767 (.cons p225167 .nil)))) (by decide +kernel)
private theorem p43177 : Nat.Prime 43177 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (7, 1), (257, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p257 .nil)))) (by decide +kernel)
private theorem p1208957 : Nat.Prime 1208957 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (43177, 1)]) (.cons p2 (.cons p7 (.cons p43177 .nil))) (by decide +kernel)
private theorem p8482042313 : Nat.Prime 8482042313 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (877, 1), (1208957, 1)]) (.cons p2 (.cons p877 (.cons p1208957 .nil))) (by decide +kernel)
private theorem row23023 : Covered 23023 23024 :=
  one (certified_pair (j:=23023) (d:=711) p8482040891 p8482042313 (by decide +kernel))
private theorem p8482778021 : Nat.Prime 8482778021 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (139, 1), (461, 1), (6619, 1)]) (.cons p2 (.cons p5 (.cons p139 (.cons p461 (.cons p6619 .nil))))) (by decide +kernel)
private theorem p7951 : Nat.Prime 7951 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 2), (53, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p53 .nil)))) (by decide +kernel)
private theorem p8482778783 : Nat.Prime 8482778783 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (83, 1), (6427, 1), (7951, 1)]) (.cons p2 (.cons p83 (.cons p6427 (.cons p7951 .nil)))) (by decide +kernel)
private theorem row23024 : Covered 23024 23025 :=
  one (certified_pair (j:=23024) (d:=381) p8482778021 p8482778783 (by decide +kernel))
private theorem p82787 : Nat.Prime 82787 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (53, 1), (71, 1)]) (.cons p2 (.cons p11 (.cons p53 (.cons p71 .nil)))) (by decide +kernel)
private theorem p8483515039 : Nat.Prime 8483515039 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 1), (3, 2), (5693, 1), (82787, 1)]) (.cons p2 (.cons p3 (.cons p5693 (.cons p82787 .nil)))) (by decide +kernel)
private theorem p8483515429 : Nat.Prime 8483515429 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 1), (19, 1), (31, 1), (421, 1), (2851, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p31 (.cons p421 (.cons p2851 .nil)))))) (by decide +kernel)
private theorem row23025 : Covered 23025 23026 :=
  one (certified_pair (j:=23025) (d:=195) p8483515039 p8483515429 (by decide +kernel))
private theorem p17107 : Nat.Prime 17107 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (2851, 1)]) (.cons p2 (.cons p3 (.cons p2851 .nil))) (by decide +kernel)
private theorem p9511493 : Nat.Prime 9511493 :=
  certified_prime (a:=2) (f:=[(2, 2), (139, 1), (17107, 1)]) (.cons p2 (.cons p139 (.cons p17107 .nil))) (by decide +kernel)
private theorem p4242125879 : Nat.Prime 4242125879 :=
  certified_prime (a:=17) (f:=[(2, 1), (223, 1), (9511493, 1)]) (.cons p2 (.cons p223 (.cons p9511493 .nil))) (by decide +kernel)
private theorem p8484251759 : Nat.Prime 8484251759 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (4242125879, 1)]) (.cons p2 (.cons p4242125879 .nil)) (by decide +kernel)
private theorem p2053 : Nat.Prime 2053 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (19, 1)]) (.cons p2 (.cons p3 (.cons p19 .nil))) (by decide +kernel)
private theorem p93923 : Nat.Prime 93923 :=
  certified_prime (a:=2) (f:=[(2, 1), (151, 1), (311, 1)]) (.cons p2 (.cons p151 (.cons p311 .nil))) (by decide +kernel)
private theorem p8484252437 : Nat.Prime 8484252437 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 1), (2053, 1), (93923, 1)]) (.cons p2 (.cons p11 (.cons p2053 (.cons p93923 .nil)))) (by decide +kernel)
private theorem row23026 : Covered 23026 23027 :=
  one (certified_pair (j:=23026) (d:=339) p8484251759 p8484252437 (by decide +kernel))
private theorem p8484988907 : Nat.Prime 8484988907 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (71, 1), (83, 1), (89, 1), (8089, 1)]) (.cons p2 (.cons p71 (.cons p83 (.cons p89 (.cons p8089 .nil))))) (by decide +kernel)
private theorem p568699 : Nat.Prime 568699 :=
  certified_prime (a:=14) (f:=[(2, 1), (3, 1), (13, 1), (23, 1), (317, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p23 (.cons p317 .nil))))) (by decide +kernel)
private theorem p8484989081 : Nat.Prime 8484989081 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (373, 1), (568699, 1)]) (.cons p2 (.cons p5 (.cons p373 (.cons p568699 .nil)))) (by decide +kernel)
private theorem row23027 : Covered 23027 23028 :=
  one (certified_pair (j:=23027) (d:=87) p8484988907 p8484989081 (by decide +kernel))
private theorem p20639 : Nat.Prime 20639 :=
  certified_prime (a:=11) (f:=[(2, 1), (17, 1), (607, 1)]) (.cons p2 (.cons p17 (.cons p607 .nil))) (by decide +kernel)
private theorem p8485724851 : Nat.Prime 8485724851 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (5, 2), (2741, 1), (20639, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2741 (.cons p20639 .nil))))) (by decide +kernel)
private theorem p4523 : Nat.Prime 4523 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (17, 1), (19, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p19 .nil)))) (by decide +kernel)
private theorem p19543 : Nat.Prime 19543 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (3257, 1)]) (.cons p2 (.cons p3 (.cons p3257 .nil))) (by decide +kernel)
private theorem p176785979 : Nat.Prime 176785979 :=
  certified_prime (a:=2) (f:=[(2, 1), (4523, 1), (19543, 1)]) (.cons p2 (.cons p4523 (.cons p19543 .nil))) (by decide +kernel)
private theorem p8485726993 : Nat.Prime 8485726993 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 4), (3, 1), (176785979, 1)]) (.cons p2 (.cons p3 (.cons p176785979 .nil))) (by decide +kernel)
private theorem row23028 : Covered 23028 23029 :=
  one (certified_pair (j:=23028) (d:=1071) p8485724851 p8485726993 (by decide +kernel))
private theorem p3181 : Nat.Prime 3181 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (5, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p53 .nil)))) (by decide +kernel)
private theorem p326402411 : Nat.Prime 326402411 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (31, 1), (331, 1), (3181, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p331 (.cons p3181 .nil))))) (by decide +kernel)
private theorem p8486462687 : Nat.Prime 8486462687 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (13, 1), (326402411, 1)]) (.cons p2 (.cons p13 (.cons p326402411 .nil))) (by decide +kernel)
private theorem p49711 : Nat.Prime 49711 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (1657, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1657 .nil)))) (by decide +kernel)
private theorem p8486463077 : Nat.Prime 8486463077 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (7, 2), (13, 1), (67, 1), (49711, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p67 (.cons p49711 .nil))))) (by decide +kernel)
private theorem row23029 : Covered 23029 23030 :=
  one (certified_pair (j:=23029) (d:=195) p8486462687 p8486463077 (by decide +kernel))
private theorem p8487197291 : Nat.Prime 8487197291 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (13, 1), (71, 1), (179, 1), (467, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p13 (.cons p71 (.cons p179 (.cons p467 .nil))))))) (by decide +kernel)
private theorem p38821 : Nat.Prime 38821 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (647, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p647 .nil)))) (by decide +kernel)
private theorem p66306269 : Nat.Prime 66306269 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (61, 1), (38821, 1)]) (.cons p2 (.cons p7 (.cons p61 (.cons p38821 .nil)))) (by decide +kernel)
private theorem p530450153 : Nat.Prime 530450153 :=
  certified_prime (a:=3) (f:=[(2, 3), (66306269, 1)]) (.cons p2 (.cons p66306269 .nil)) (by decide +kernel)
private theorem p1060900307 : Nat.Prime 1060900307 :=
  certified_prime (a:=2) (f:=[(2, 1), (530450153, 1)]) (.cons p2 (.cons p530450153 .nil)) (by decide +kernel)
private theorem p8487202457 : Nat.Prime 8487202457 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (1060900307, 1)]) (.cons p2 (.cons p1060900307 .nil)) (by decide +kernel)
private theorem row23030 : Covered 23030 23031 :=
  one (certified_pair (j:=23030) (d:=2583) p8487197291 p8487202457 (by decide +kernel))
private theorem p8681 : Nat.Prime 8681 :=
  certified_prime (a:=15) (f:=[(2, 3), (5, 1), (7, 1), (31, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p31 .nil)))) (by decide +kernel)
private theorem p3646021 : Nat.Prime 3646021 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (8681, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p8681 .nil))))) (by decide +kernel)
private theorem p8487936889 : Nat.Prime 8487936889 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 3), (3, 1), (97, 1), (3646021, 1)]) (.cons p2 (.cons p3 (.cons p97 (.cons p3646021 .nil)))) (by decide +kernel)
private theorem p1414656151 : Nat.Prime 1414656151 :=
  certified_prime (a:=19) (f:=[(2, 1), (3, 1), (5, 2), (37, 2), (83, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 (.cons p83 .nil))))) (by decide +kernel)
private theorem p8487936907 : Nat.Prime 8487936907 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (1414656151, 1)]) (.cons p2 (.cons p3 (.cons p1414656151 .nil))) (by decide +kernel)
private theorem row23031 : Covered 23031 23032 :=
  one (certified_pair (j:=23031) (d:=9) p8487936889 p8487936907 (by decide +kernel))
private theorem p46134097 : Nat.Prime 46134097 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 1), (71, 1), (13537, 1)]) (.cons p2 (.cons p3 (.cons p71 (.cons p13537 .nil)))) (by decide +kernel)
private theorem p8488673849 : Nat.Prime 8488673849 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (23, 1), (46134097, 1)]) (.cons p2 (.cons p23 (.cons p46134097 .nil))) (by decide +kernel)
private theorem p2879 : Nat.Prime 2879 :=
  certified_prime (a:=7) (f:=[(2, 1), (1439, 1)]) (.cons p2 (.cons p1439 .nil)) (by decide +kernel)
private theorem p62416721 : Nat.Prime 62416721 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (271, 1), (2879, 1)]) (.cons p2 (.cons p5 (.cons p271 (.cons p2879 .nil)))) (by decide +kernel)
private theorem p4244337029 : Nat.Prime 4244337029 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (62416721, 1)]) (.cons p2 (.cons p17 (.cons p62416721 .nil))) (by decide +kernel)
private theorem p8488674059 : Nat.Prime 8488674059 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (4244337029, 1)]) (.cons p2 (.cons p4244337029 .nil)) (by decide +kernel)
private theorem row23032 : Covered 23032 23033 :=
  one (certified_pair (j:=23032) (d:=105) p8488673849 p8488674059 (by decide +kernel))
private theorem p21803 : Nat.Prime 21803 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (991, 1)]) (.cons p2 (.cons p11 (.cons p991 .nil))) (by decide +kernel)
private theorem p43607 : Nat.Prime 43607 :=
  certified_prime (a:=5) (f:=[(2, 1), (21803, 1)]) (.cons p2 (.cons p21803 .nil)) (by decide +kernel)
private theorem p424470539 : Nat.Prime 424470539 :=
  certified_prime (a:=2) (f:=[(2, 1), (31, 1), (157, 1), (43607, 1)]) (.cons p2 (.cons p31 (.cons p157 (.cons p43607 .nil)))) (by decide +kernel)
private theorem p8489410781 : Nat.Prime 8489410781 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (5, 1), (424470539, 1)]) (.cons p2 (.cons p5 (.cons p424470539 .nil))) (by decide +kernel)
private theorem p3904973 : Nat.Prime 3904973 :=
  certified_prime (a:=2) (f:=[(2, 2), (641, 1), (1523, 1)]) (.cons p2 (.cons p641 (.cons p1523 .nil))) (by decide +kernel)
private theorem p8489411303 : Nat.Prime 8489411303 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (1087, 1), (3904973, 1)]) (.cons p2 (.cons p1087 (.cons p3904973 .nil))) (by decide +kernel)
private theorem row23033 : Covered 23033 23034 :=
  one (certified_pair (j:=23033) (d:=261) p8489410781 p8489411303 (by decide +kernel))
private theorem p31444993 : Nat.Prime 31444993 :=
  certified_prime (a:=5) (f:=[(2, 12), (3, 2), (853, 1)]) (.cons p2 (.cons p3 (.cons p853 .nil))) (by decide +kernel)
private theorem p8490148111 : Nat.Prime 8490148111 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 3), (5, 1), (31444993, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31444993 .nil)))) (by decide +kernel)
private theorem p71329 : Nat.Prime 71329 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (743, 1)]) (.cons p2 (.cons p3 (.cons p743 .nil))) (by decide +kernel)
private theorem p8490148213 : Nat.Prime 8490148213 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (13, 1), (109, 1), (71329, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p109 (.cons p71329 .nil)))))) (by decide +kernel)
private theorem row23034 : Covered 23034 23035 :=
  one (certified_pair (j:=23034) (d:=51) p8490148111 p8490148213 (by decide +kernel))
private theorem p1332949 : Nat.Prime 1332949 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (113, 1), (983, 1)]) (.cons p2 (.cons p3 (.cons p113 (.cons p983 .nil)))) (by decide +kernel)
private theorem p8490885131 : Nat.Prime 8490885131 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (5, 1), (7, 2), (13, 1), (1332949, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p1332949 .nil))))) (by decide +kernel)
private theorem p957043 : Nat.Prime 957043 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (37, 1), (479, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p479 .nil)))) (by decide +kernel)
private theorem p8490885497 : Nat.Prime 8490885497 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (1109, 1), (957043, 1)]) (.cons p2 (.cons p1109 (.cons p957043 .nil))) (by decide +kernel)
private theorem row23035 : Covered 23035 23036 :=
  one (certified_pair (j:=23035) (d:=183) p8490885131 p8490885497 (by decide +kernel))
private theorem p1512041 : Nat.Prime 1512041 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (103, 1), (367, 1)]) (.cons p2 (.cons p5 (.cons p103 (.cons p367 .nil)))) (by decide +kernel)
private theorem p163300429 : Nat.Prime 163300429 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (1512041, 1)]) (.cons p2 (.cons p3 (.cons p1512041 .nil))) (by decide +kernel)
private theorem p8491622309 : Nat.Prime 8491622309 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (13, 1), (163300429, 1)]) (.cons p2 (.cons p13 (.cons p163300429 .nil))) (by decide +kernel)
private theorem p20959 : Nat.Prime 20959 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (7, 1), (499, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p499 .nil)))) (by decide +kernel)
private theorem p1151 : Nat.Prime 1151 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 2), (23, 1)]) (.cons p2 (.cons p5 (.cons p23 .nil))) (by decide +kernel)
private theorem p202577 : Nat.Prime 202577 :=
  certified_prime (a:=3) (f:=[(2, 4), (11, 1), (1151, 1)]) (.cons p2 (.cons p11 (.cons p1151 .nil))) (by decide +kernel)
private theorem p8491622687 : Nat.Prime 8491622687 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (20959, 1), (202577, 1)]) (.cons p2 (.cons p20959 (.cons p202577 .nil))) (by decide +kernel)
private theorem row23036 : Covered 23036 23037 :=
  one (certified_pair (j:=23036) (d:=189) p8491622309 p8491622687 (by decide +kernel))
private theorem p40153 : Nat.Prime 40153 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (7, 1), (239, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p239 .nil)))) (by decide +kernel)
private theorem p8492359501 : Nat.Prime 8492359501 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 2), (5, 3), (47, 1), (40153, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p47 (.cons p40153 .nil))))) (by decide +kernel)
private theorem p139861 : Nat.Prime 139861 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 3), (5, 1), (7, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p37 .nil))))) (by decide +kernel)
private theorem p1415393321 : Nat.Prime 1415393321 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (11, 1), (23, 1), (139861, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p23 (.cons p139861 .nil))))) (by decide +kernel)
private theorem p8492359927 : Nat.Prime 8492359927 :=
  certified_prime_with_fuel (fuel:=33) (a:=29) (f:=[(2, 1), (3, 1), (1415393321, 1)]) (.cons p2 (.cons p3 (.cons p1415393321 .nil))) (by decide +kernel)
private theorem row23037 : Covered 23037 23038 :=
  one (certified_pair (j:=23037) (d:=213) p8492359501 p8492359927 (by decide +kernel))
private theorem p14009 : Nat.Prime 14009 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (103, 1)]) (.cons p2 (.cons p17 (.cons p103 .nil))) (by decide +kernel)
private theorem p30313 : Nat.Prime 30313 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (421, 1)]) (.cons p2 (.cons p3 (.cons p421 .nil))) (by decide +kernel)
private theorem p8493096341 : Nat.Prime 8493096341 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (14009, 1), (30313, 1)]) (.cons p2 (.cons p5 (.cons p14009 (.cons p30313 .nil)))) (by decide +kernel)
private theorem p4871 : Nat.Prime 4871 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (487, 1)]) (.cons p2 (.cons p5 (.cons p487 .nil))) (by decide +kernel)
private theorem p3399959 : Nat.Prime 3399959 :=
  certified_prime (a:=17) (f:=[(2, 1), (349, 1), (4871, 1)]) (.cons p2 (.cons p349 (.cons p4871 .nil))) (by decide +kernel)
private theorem p8493097583 : Nat.Prime 8493097583 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (1249, 1), (3399959, 1)]) (.cons p2 (.cons p1249 (.cons p3399959 .nil))) (by decide +kernel)
private theorem row23038 : Covered 23038 23039 :=
  one (certified_pair (j:=23038) (d:=621) p8493096341 p8493097583 (by decide +kernel))
private theorem p18464857 : Nat.Prime 18464857 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (17, 1), (167, 1), (271, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p167 (.cons p271 .nil))))) (by decide +kernel)
private theorem p8493834221 : Nat.Prime 8493834221 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (23, 1), (18464857, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p18464857 .nil)))) (by decide +kernel)
private theorem p44959 : Nat.Prime 44959 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (59, 1), (127, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p127 .nil)))) (by decide +kernel)
private theorem p58176947 : Nat.Prime 58176947 :=
  certified_prime (a:=2) (f:=[(2, 1), (647, 1), (44959, 1)]) (.cons p2 (.cons p647 (.cons p44959 .nil))) (by decide +kernel)
private theorem p8493834263 : Nat.Prime 8493834263 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 1), (73, 1), (58176947, 1)]) (.cons p2 (.cons p73 (.cons p58176947 .nil))) (by decide +kernel)
private theorem row23039 : Covered 23039 23040 :=
  one (certified_pair (j:=23039) (d:=21) p8493834221 p8493834263 (by decide +kernel))

theorem block22528 : Covered 22528 23040 :=
  (join (join (join (join (join (join (join (join (join row22528 row22529) (join row22530 row22531)) (join (join row22532 row22533) (join row22534 row22535))) (join (join (join row22536 row22537) (join row22538 row22539)) (join (join row22540 row22541) (join row22542 row22543)))) (join (join (join (join row22544 row22545) (join row22546 row22547)) (join (join row22548 row22549) (join row22550 row22551))) (join (join (join row22552 row22553) (join row22554 row22555)) (join (join row22556 row22557) (join row22558 row22559))))) (join (join (join (join (join row22560 row22561) (join row22562 row22563)) (join (join row22564 row22565) (join row22566 row22567))) (join (join (join row22568 row22569) (join row22570 row22571)) (join (join row22572 row22573) (join row22574 row22575)))) (join (join (join (join row22576 row22577) (join row22578 row22579)) (join (join row22580 row22581) (join row22582 row22583))) (join (join (join row22584 row22585) (join row22586 row22587)) (join (join row22588 row22589) (join row22590 row22591)))))) (join (join (join (join (join (join row22592 row22593) (join row22594 row22595)) (join (join row22596 row22597) (join row22598 row22599))) (join (join (join row22600 row22601) (join row22602 row22603)) (join (join row22604 row22605) (join row22606 row22607)))) (join (join (join (join row22608 row22609) (join row22610 row22611)) (join (join row22612 row22613) (join row22614 row22615))) (join (join (join row22616 row22617) (join row22618 row22619)) (join (join row22620 row22621) (join row22622 row22623))))) (join (join (join (join (join row22624 row22625) (join row22626 row22627)) (join (join row22628 row22629) (join row22630 row22631))) (join (join (join row22632 row22633) (join row22634 row22635)) (join (join row22636 row22637) (join row22638 row22639)))) (join (join (join (join row22640 row22641) (join row22642 row22643)) (join (join row22644 row22645) (join row22646 row22647))) (join (join (join row22648 row22649) (join row22650 row22651)) (join (join row22652 row22653) (join row22654 row22655))))))) (join (join (join (join (join (join (join row22656 row22657) (join row22658 row22659)) (join (join row22660 row22661) (join row22662 row22663))) (join (join (join row22664 row22665) (join row22666 row22667)) (join (join row22668 row22669) (join row22670 row22671)))) (join (join (join (join row22672 row22673) (join row22674 row22675)) (join (join row22676 row22677) (join row22678 row22679))) (join (join (join row22680 row22681) (join row22682 row22683)) (join (join row22684 row22685) (join row22686 row22687))))) (join (join (join (join (join row22688 row22689) (join row22690 row22691)) (join (join row22692 row22693) (join row22694 row22695))) (join (join (join row22696 row22697) (join row22698 row22699)) (join (join row22700 row22701) (join row22702 row22703)))) (join (join (join (join row22704 row22705) (join row22706 row22707)) (join (join row22708 row22709) (join row22710 row22711))) (join (join (join row22712 row22713) (join row22714 row22715)) (join (join row22716 row22717) (join row22718 row22719)))))) (join (join (join (join (join (join row22720 row22721) (join row22722 row22723)) (join (join row22724 row22725) (join row22726 row22727))) (join (join (join row22728 row22729) (join row22730 row22731)) (join (join row22732 row22733) (join row22734 row22735)))) (join (join (join (join row22736 row22737) (join row22738 row22739)) (join (join row22740 row22741) (join row22742 row22743))) (join (join (join row22744 row22745) (join row22746 row22747)) (join (join row22748 row22749) (join row22750 row22751))))) (join (join (join (join (join row22752 row22753) (join row22754 row22755)) (join (join row22756 row22757) (join row22758 row22759))) (join (join (join row22760 row22761) (join row22762 row22763)) (join (join row22764 row22765) (join row22766 row22767)))) (join (join (join (join row22768 row22769) (join row22770 row22771)) (join (join row22772 row22773) (join row22774 row22775))) (join (join (join row22776 row22777) (join row22778 row22779)) (join (join row22780 row22781) (join row22782 row22783)))))))) (join (join (join (join (join (join (join (join row22784 row22785) (join row22786 row22787)) (join (join row22788 row22789) (join row22790 row22791))) (join (join (join row22792 row22793) (join row22794 row22795)) (join (join row22796 row22797) (join row22798 row22799)))) (join (join (join (join row22800 row22801) (join row22802 row22803)) (join (join row22804 row22805) (join row22806 row22807))) (join (join (join row22808 row22809) (join row22810 row22811)) (join (join row22812 row22813) (join row22814 row22815))))) (join (join (join (join (join row22816 row22817) (join row22818 row22819)) (join (join row22820 row22821) (join row22822 row22823))) (join (join (join row22824 row22825) (join row22826 row22827)) (join (join row22828 row22829) (join row22830 row22831)))) (join (join (join (join row22832 row22833) (join row22834 row22835)) (join (join row22836 row22837) (join row22838 row22839))) (join (join (join row22840 row22841) (join row22842 row22843)) (join (join row22844 row22845) (join row22846 row22847)))))) (join (join (join (join (join (join row22848 row22849) (join row22850 row22851)) (join (join row22852 row22853) (join row22854 row22855))) (join (join (join row22856 row22857) (join row22858 row22859)) (join (join row22860 row22861) (join row22862 row22863)))) (join (join (join (join row22864 row22865) (join row22866 row22867)) (join (join row22868 row22869) (join row22870 row22871))) (join (join (join row22872 row22873) (join row22874 row22875)) (join (join row22876 row22877) (join row22878 row22879))))) (join (join (join (join (join row22880 row22881) (join row22882 row22883)) (join (join row22884 row22885) (join row22886 row22887))) (join (join (join row22888 row22889) (join row22890 row22891)) (join (join row22892 row22893) (join row22894 row22895)))) (join (join (join (join row22896 row22897) (join row22898 row22899)) (join (join row22900 row22901) (join row22902 row22903))) (join (join (join row22904 row22905) (join row22906 row22907)) (join (join row22908 row22909) (join row22910 row22911))))))) (join (join (join (join (join (join (join row22912 row22913) (join row22914 row22915)) (join (join row22916 row22917) (join row22918 row22919))) (join (join (join row22920 row22921) (join row22922 row22923)) (join (join row22924 row22925) (join row22926 row22927)))) (join (join (join (join row22928 row22929) (join row22930 row22931)) (join (join row22932 row22933) (join row22934 row22935))) (join (join (join row22936 row22937) (join row22938 row22939)) (join (join row22940 row22941) (join row22942 row22943))))) (join (join (join (join (join row22944 row22945) (join row22946 row22947)) (join (join row22948 row22949) (join row22950 row22951))) (join (join (join row22952 row22953) (join row22954 row22955)) (join (join row22956 row22957) (join row22958 row22959)))) (join (join (join (join row22960 row22961) (join row22962 row22963)) (join (join row22964 row22965) (join row22966 row22967))) (join (join (join row22968 row22969) (join row22970 row22971)) (join (join row22972 row22973) (join row22974 row22975)))))) (join (join (join (join (join (join row22976 row22977) (join row22978 row22979)) (join (join row22980 row22981) (join row22982 row22983))) (join (join (join row22984 row22985) (join row22986 row22987)) (join (join row22988 row22989) (join row22990 row22991)))) (join (join (join (join row22992 row22993) (join row22994 row22995)) (join (join row22996 row22997) (join row22998 row22999))) (join (join (join row23000 row23001) (join row23002 row23003)) (join (join row23004 row23005) (join row23006 row23007))))) (join (join (join (join (join row23008 row23009) (join row23010 row23011)) (join (join row23012 row23013) (join row23014 row23015))) (join (join (join row23016 row23017) (join row23018 row23019)) (join (join row23020 row23021) (join row23022 row23023)))) (join (join (join (join row23024 row23025) (join row23026 row23027)) (join (join row23028 row23029) (join row23030 row23031))) (join (join (join row23032 row23033) (join row23034 row23035)) (join (join row23036 row23037) (join row23038 row23039)))))))))

end Erdos470PrimePairs.Finite
