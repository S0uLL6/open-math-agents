module
public import PairLucas

public section
namespace Erdos470PrimePairs.Finite

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

private theorem p2 : Nat.Prime 2 := by norm_num
private theorem p3 : Nat.Prime 3 := by norm_num
private theorem p5 : Nat.Prime 5 := by norm_num
private theorem p97 : Nat.Prime 97 := by norm_num
private theorem p389 : Nat.Prime 389 :=
  certified_prime (a:=2) (f:=[(2, 2), (97, 1)]) (.cons p2 (.cons p97 .nil)) (by decide +kernel)
private theorem p971 : Nat.Prime 971 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (97, 1)]) (.cons p2 (.cons p5 (.cons p97 .nil))) (by decide +kernel)
private theorem p29131 : Nat.Prime 29131 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (971, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p971 .nil)))) (by decide +kernel)
private theorem p339958771 : Nat.Prime 339958771 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (389, 1), (29131, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p389 (.cons p29131 .nil))))) (by decide +kernel)
private theorem p7 : Nat.Prime 7 := by norm_num
private theorem p19 : Nat.Prime 19 := by norm_num
private theorem p13 : Nat.Prime 13 := by norm_num
private theorem p13313 : Nat.Prime 13313 :=
  certified_prime (a:=3) (f:=[(2, 10), (13, 1)]) (.cons p2 (.cons p13 .nil)) (by decide +kernel)
private theorem p3541259 : Nat.Prime 3541259 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (19, 1), (13313, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p13313 .nil)))) (by decide +kernel)
private theorem p7082519 : Nat.Prime 7082519 :=
  certified_prime (a:=11) (f:=[(2, 1), (3541259, 1)]) (.cons p2 (.cons p3541259 .nil)) (by decide +kernel)
private theorem p339960913 : Nat.Prime 339960913 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (7082519, 1)]) (.cons p2 (.cons p3 (.cons p7082519 .nil))) (by decide +kernel)
private theorem row4608 : Covered 4608 4609 :=
  one (certified_pair (j:=4608) (d:=1071) p339958771 p339960913 (by decide +kernel))
private theorem p11 : Nat.Prime 11 := by norm_num
private theorem p419 : Nat.Prime 419 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (19, 1)]) (.cons p2 (.cons p11 (.cons p19 .nil))) (by decide +kernel)
private theorem p1153 : Nat.Prime 1153 :=
  certified_prime (a:=5) (f:=[(2, 7), (3, 2)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p21256709 : Nat.Prime 21256709 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (419, 1), (1153, 1)]) (.cons p2 (.cons p11 (.cons p419 (.cons p1153 .nil)))) (by decide +kernel)
private theorem p170053673 : Nat.Prime 170053673 :=
  certified_prime (a:=3) (f:=[(2, 3), (21256709, 1)]) (.cons p2 (.cons p21256709 .nil)) (by decide +kernel)
private theorem p340107347 : Nat.Prime 340107347 :=
  certified_prime (a:=2) (f:=[(2, 1), (170053673, 1)]) (.cons p2 (.cons p170053673 .nil)) (by decide +kernel)
private theorem p421 : Nat.Prime 421 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p601 : Nat.Prime 601 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p7213 : Nat.Prime 7213 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (601, 1)]) (.cons p2 (.cons p3 (.cons p601 .nil))) (by decide +kernel)
private theorem p340107377 : Nat.Prime 340107377 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (421, 1), (7213, 1)]) (.cons p2 (.cons p7 (.cons p421 (.cons p7213 .nil)))) (by decide +kernel)
private theorem row4609 : Covered 4609 4610 :=
  one (certified_pair (j:=4609) (d:=15) p340107347 p340107377 (by decide +kernel))
private theorem p109 : Nat.Prime 109 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 3)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p1951 : Nat.Prime 1951 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p850637 : Nat.Prime 850637 :=
  certified_prime (a:=2) (f:=[(2, 2), (109, 1), (1951, 1)]) (.cons p2 (.cons p109 (.cons p1951 .nil))) (by decide +kernel)
private theorem p17012741 : Nat.Prime 17012741 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (850637, 1)]) (.cons p2 (.cons p5 (.cons p850637 .nil))) (by decide +kernel)
private theorem p340254821 : Nat.Prime 340254821 :=
  certified_prime (a:=10) (f:=[(2, 2), (5, 1), (17012741, 1)]) (.cons p2 (.cons p5 (.cons p17012741 .nil))) (by decide +kernel)
private theorem p59 : Nat.Prime 59 := by norm_num
private theorem p5281 : Nat.Prime 5281 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p31687 : Nat.Prime 31687 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5281, 1)]) (.cons p2 (.cons p3 (.cons p5281 .nil))) (by decide +kernel)
private theorem p340255007 : Nat.Prime 340255007 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (13, 1), (59, 1), (31687, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p59 (.cons p31687 .nil))))) (by decide +kernel)
private theorem row4610 : Covered 4610 4611 :=
  one (certified_pair (j:=4610) (d:=93) p340254821 p340255007 (by decide +kernel))
private theorem p547 : Nat.Prime 547 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p43 : Nat.Prime 43 := by norm_num
private theorem p67 : Nat.Prime 67 := by norm_num
private theorem p51859 : Nat.Prime 51859 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (43, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p67 .nil)))) (by decide +kernel)
private theorem p340402477 : Nat.Prime 340402477 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (547, 1), (51859, 1)]) (.cons p2 (.cons p3 (.cons p547 (.cons p51859 .nil)))) (by decide +kernel)
private theorem p995329 : Nat.Prime 995329 :=
  certified_prime (a:=7) (f:=[(2, 12), (3, 5)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p340402519 : Nat.Prime 340402519 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (19, 1), (995329, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p995329 .nil)))) (by decide +kernel)
private theorem row4611 : Covered 4611 4612 :=
  one (certified_pair (j:=4611) (d:=21) p340402477 p340402519 (by decide +kernel))
private theorem p163 : Nat.Prime 163 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 4)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p653 : Nat.Prime 653 :=
  certified_prime (a:=2) (f:=[(2, 2), (163, 1)]) (.cons p2 (.cons p163 .nil)) (by decide +kernel)
private theorem p47 : Nat.Prime 47 := by norm_num
private theorem p73 : Nat.Prime 73 := by norm_num
private theorem p130379 : Nat.Prime 130379 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (47, 1), (73, 1)]) (.cons p2 (.cons p19 (.cons p47 (.cons p73 .nil)))) (by decide +kernel)
private theorem p340549949 : Nat.Prime 340549949 :=
  certified_prime (a:=2) (f:=[(2, 2), (653, 1), (130379, 1)]) (.cons p2 (.cons p653 (.cons p130379 .nil))) (by decide +kernel)
private theorem p23 : Nat.Prime 23 := by norm_num
private theorem p139 : Nat.Prime 139 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p17 : Nat.Prime 17 := by norm_num
private theorem p103 : Nat.Prime 103 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p619 : Nat.Prime 619 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p103 .nil))) (by decide +kernel)
private theorem p1979 : Nat.Prime 1979 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (43, 1)]) (.cons p2 (.cons p23 (.cons p43 .nil))) (by decide +kernel)
private theorem p340550279 : Nat.Prime 340550279 :=
  certified_prime (a:=11) (f:=[(2, 1), (139, 1), (619, 1), (1979, 1)]) (.cons p2 (.cons p139 (.cons p619 (.cons p1979 .nil)))) (by decide +kernel)
private theorem row4612 : Covered 4612 4613 :=
  one (certified_pair (j:=4612) (d:=165) p340549949 p340550279 (by decide +kernel))
private theorem p29 : Nat.Prime 29 := by norm_num
private theorem p9397 : Nat.Prime 9397 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 4), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p340697633 : Nat.Prime 340697633 :=
  certified_prime (a:=3) (f:=[(2, 5), (11, 1), (103, 1), (9397, 1)]) (.cons p2 (.cons p11 (.cons p103 (.cons p9397 .nil)))) (by decide +kernel)
private theorem p523 : Nat.Prime 523 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p83 : Nat.Prime 83 := by norm_num
private theorem p167 : Nat.Prime 167 :=
  certified_prime (a:=5) (f:=[(2, 1), (83, 1)]) (.cons p2 (.cons p83 .nil)) (by decide +kernel)
private theorem p5011 : Nat.Prime 5011 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (167, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p167 .nil)))) (by decide +kernel)
private theorem p340697891 : Nat.Prime 340697891 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (13, 1), (523, 1), (5011, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p523 (.cons p5011 .nil))))) (by decide +kernel)
private theorem row4613 : Covered 4613 4614 :=
  one (certified_pair (j:=4613) (d:=129) p340697633 p340697891 (by decide +kernel))
private theorem p24071 : Nat.Prime 24071 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (29, 1), (83, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p83 .nil)))) (by decide +kernel)
private theorem p340845361 : Nat.Prime 340845361 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 1), (59, 1), (24071, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p59 (.cons p24071 .nil))))) (by decide +kernel)
private theorem p307 : Nat.Prime 307 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p541 : Nat.Prime 541 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p9739 : Nat.Prime 9739 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (541, 1)]) (.cons p2 (.cons p3 (.cons p541 .nil))) (by decide +kernel)
private theorem p340845523 : Nat.Prime 340845523 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (19, 1), (307, 1), (9739, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p307 (.cons p9739 .nil))))) (by decide +kernel)
private theorem row4614 : Covered 4614 4615 :=
  one (certified_pair (j:=4614) (d:=81) p340845361 p340845523 (by decide +kernel))
private theorem p233 : Nat.Prime 233 :=
  certified_prime (a:=3) (f:=[(2, 3), (29, 1)]) (.cons p2 (.cons p29 .nil)) (by decide +kernel)
private theorem p467 : Nat.Prime 467 :=
  certified_prime (a:=2) (f:=[(2, 1), (233, 1)]) (.cons p2 (.cons p233 .nil)) (by decide +kernel)
private theorem p1901 : Nat.Prime 1901 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (19, 1)]) (.cons p2 (.cons p5 (.cons p19 .nil))) (by decide +kernel)
private theorem p3803 : Nat.Prime 3803 :=
  certified_prime (a:=2) (f:=[(2, 1), (1901, 1)]) (.cons p2 (.cons p1901 .nil)) (by decide +kernel)
private theorem p365089 : Nat.Prime 365089 :=
  certified_prime (a:=23) (f:=[(2, 5), (3, 1), (3803, 1)]) (.cons p2 (.cons p3 (.cons p3803 .nil))) (by decide +kernel)
private theorem p340993127 : Nat.Prime 340993127 :=
  certified_prime (a:=5) (f:=[(2, 1), (467, 1), (365089, 1)]) (.cons p2 (.cons p467 (.cons p365089 .nil))) (by decide +kernel)
private theorem p31 : Nat.Prime 31 := by norm_num
private theorem p641 : Nat.Prime 641 :=
  certified_prime (a:=3) (f:=[(2, 7), (5, 1)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p49999 : Nat.Prime 49999 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (641, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p641 .nil)))) (by decide +kernel)
private theorem p340993181 : Nat.Prime 340993181 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (31, 1), (49999, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p31 (.cons p49999 .nil))))) (by decide +kernel)
private theorem row4615 : Covered 4615 4616 :=
  one (certified_pair (j:=4615) (d:=27) p340993127 p340993181 (by decide +kernel))
private theorem p127 : Nat.Prime 127 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p671537 : Nat.Prime 671537 :=
  certified_prime (a:=3) (f:=[(2, 4), (19, 1), (47, 2)]) (.cons p2 (.cons p19 (.cons p47 .nil))) (by decide +kernel)
private theorem p170570399 : Nat.Prime 170570399 :=
  certified_prime (a:=29) (f:=[(2, 1), (127, 1), (671537, 1)]) (.cons p2 (.cons p127 (.cons p671537 .nil))) (by decide +kernel)
private theorem p341140799 : Nat.Prime 341140799 :=
  certified_prime (a:=17) (f:=[(2, 1), (170570399, 1)]) (.cons p2 (.cons p170570399 .nil)) (by decide +kernel)
private theorem p1877 : Nat.Prime 1877 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (67, 1)]) (.cons p2 (.cons p7 (.cons p67 .nil))) (by decide +kernel)
private theorem p6491 : Nat.Prime 6491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (59, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p59 .nil)))) (by decide +kernel)
private theorem p341140997 : Nat.Prime 341140997 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (1877, 1), (6491, 1)]) (.cons p2 (.cons p7 (.cons p1877 (.cons p6491 .nil)))) (by decide +kernel)
private theorem row4616 : Covered 4616 4617 :=
  one (certified_pair (j:=4616) (d:=99) p341140799 p341140997 (by decide +kernel))
private theorem p211 : Nat.Prime 211 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p1123 : Nat.Prime 1123 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 .nil)))) (by decide +kernel)
private theorem p4493 : Nat.Prime 4493 :=
  certified_prime (a:=2) (f:=[(2, 2), (1123, 1)]) (.cons p2 (.cons p1123 .nil)) (by decide +kernel)
private theorem p5688139 : Nat.Prime 5688139 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (211, 1), (4493, 1)]) (.cons p2 (.cons p3 (.cons p211 (.cons p4493 .nil)))) (by decide +kernel)
private theorem p341288341 : Nat.Prime 341288341 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (5688139, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p5688139 .nil)))) (by decide +kernel)
private theorem p79 : Nat.Prime 79 := by norm_num
private theorem p181 : Nat.Prime 181 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p720019 : Nat.Prime 720019 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (13, 1), (17, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 (.cons p181 .nil))))) (by decide +kernel)
private theorem p341289007 : Nat.Prime 341289007 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (79, 1), (720019, 1)]) (.cons p2 (.cons p3 (.cons p79 (.cons p720019 .nil)))) (by decide +kernel)
private theorem row4617 : Covered 4617 4618 :=
  one (certified_pair (j:=4617) (d:=333) p341288341 p341289007 (by decide +kernel))
private theorem p41 : Nat.Prime 41 := by norm_num
private theorem p7873 : Nat.Prime 7873 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p41 .nil))) (by decide +kernel)
private theorem p6566083 : Nat.Prime 6566083 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (139, 1), (7873, 1)]) (.cons p2 (.cons p3 (.cons p139 (.cons p7873 .nil)))) (by decide +kernel)
private theorem p341436317 : Nat.Prime 341436317 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (6566083, 1)]) (.cons p2 (.cons p13 (.cons p6566083 .nil))) (by decide +kernel)
private theorem p131 : Nat.Prime 131 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p263 : Nat.Prime 263 :=
  certified_prime (a:=5) (f:=[(2, 1), (131, 1)]) (.cons p2 (.cons p131 .nil)) (by decide +kernel)
private theorem p1579 : Nat.Prime 1579 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (263, 1)]) (.cons p2 (.cons p3 (.cons p263 .nil))) (by decide +kernel)
private theorem p151 : Nat.Prime 151 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p89 : Nat.Prime 89 := by norm_num
private theorem p179 : Nat.Prime 179 :=
  certified_prime (a:=2) (f:=[(2, 1), (89, 1)]) (.cons p2 (.cons p89 .nil)) (by decide +kernel)
private theorem p54059 : Nat.Prime 54059 :=
  certified_prime (a:=2) (f:=[(2, 1), (151, 1), (179, 1)]) (.cons p2 (.cons p151 (.cons p179 .nil))) (by decide +kernel)
private theorem p170718323 : Nat.Prime 170718323 :=
  certified_prime (a:=2) (f:=[(2, 1), (1579, 1), (54059, 1)]) (.cons p2 (.cons p1579 (.cons p54059 .nil))) (by decide +kernel)
private theorem p341436647 : Nat.Prime 341436647 :=
  certified_prime (a:=5) (f:=[(2, 1), (170718323, 1)]) (.cons p2 (.cons p170718323 .nil)) (by decide +kernel)
private theorem row4618 : Covered 4618 4619 :=
  one (certified_pair (j:=4618) (d:=165) p341436317 p341436647 (by decide +kernel))
private theorem p277 : Nat.Prime 277 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p1663 : Nat.Prime 1663 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (277, 1)]) (.cons p2 (.cons p3 (.cons p277 .nil))) (by decide +kernel)
private theorem p86477 : Nat.Prime 86477 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (1663, 1)]) (.cons p2 (.cons p13 (.cons p1663 .nil))) (by decide +kernel)
private theorem p341584151 : Nat.Prime 341584151 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 2), (79, 1), (86477, 1)]) (.cons p2 (.cons p5 (.cons p79 (.cons p86477 .nil)))) (by decide +kernel)
private theorem p14321 : Nat.Prime 14321 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (179, 1)]) (.cons p2 (.cons p5 (.cons p179 .nil))) (by decide +kernel)
private theorem p341584493 : Nat.Prime 341584493 :=
  certified_prime (a:=2) (f:=[(2, 2), (67, 1), (89, 1), (14321, 1)]) (.cons p2 (.cons p67 (.cons p89 (.cons p14321 .nil)))) (by decide +kernel)
private theorem row4619 : Covered 4619 4620 :=
  one (certified_pair (j:=4619) (d:=171) p341584151 p341584493 (by decide +kernel))
private theorem p11391073 : Nat.Prime 11391073 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (7, 1), (11, 1), (23, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p23 (.cons p67 .nil)))))) (by decide +kernel)
private theorem p341732191 : Nat.Prime 341732191 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (11391073, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11391073 .nil)))) (by decide +kernel)
private theorem p341732197 : Nat.Prime 341732197 :=
  certified_prime (a:=15) (f:=[(2, 2), (3, 4), (13, 2), (79, 2)]) (.cons p2 (.cons p3 (.cons p13 (.cons p79 .nil)))) (by decide +kernel)
private theorem row4620 : Covered 4620 4621 :=
  one (certified_pair (j:=4620) (d:=3) p341732191 p341732197 (by decide +kernel))
private theorem p5563 : Nat.Prime 5563 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (103, 1)]) (.cons p2 (.cons p3 (.cons p103 .nil))) (by decide +kernel)
private theorem p341879729 : Nat.Prime 341879729 :=
  certified_prime (a:=3) (f:=[(2, 4), (23, 1), (167, 1), (5563, 1)]) (.cons p2 (.cons p23 (.cons p167 (.cons p5563 .nil)))) (by decide +kernel)
private theorem p2311 : Nat.Prime 2311 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 .nil))))) (by decide +kernel)
private theorem p929023 : Nat.Prime 929023 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (67, 1), (2311, 1)]) (.cons p2 (.cons p3 (.cons p67 (.cons p2311 .nil)))) (by decide +kernel)
private theorem p170940233 : Nat.Prime 170940233 :=
  certified_prime (a:=3) (f:=[(2, 3), (23, 1), (929023, 1)]) (.cons p2 (.cons p23 (.cons p929023 .nil))) (by decide +kernel)
private theorem p341880467 : Nat.Prime 341880467 :=
  certified_prime (a:=2) (f:=[(2, 1), (170940233, 1)]) (.cons p2 (.cons p170940233 .nil)) (by decide +kernel)
private theorem row4621 : Covered 4621 4622 :=
  one (certified_pair (j:=4621) (d:=369) p341879729 p341880467 (by decide +kernel))
private theorem p191 : Nat.Prime 191 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 1), (19, 1)]) (.cons p2 (.cons p5 (.cons p19 .nil))) (by decide +kernel)
private theorem p383 : Nat.Prime 383 :=
  certified_prime (a:=5) (f:=[(2, 1), (191, 1)]) (.cons p2 (.cons p191 .nil)) (by decide +kernel)
private theorem p4597 : Nat.Prime 4597 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (383, 1)]) (.cons p2 (.cons p3 (.cons p383 .nil))) (by decide +kernel)
private theorem p45971 : Nat.Prime 45971 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (4597, 1)]) (.cons p2 (.cons p5 (.cons p4597 .nil))) (by decide +kernel)
private theorem p91943 : Nat.Prime 91943 :=
  certified_prime (a:=5) (f:=[(2, 1), (45971, 1)]) (.cons p2 (.cons p45971 .nil)) (by decide +kernel)
private theorem p34202797 : Nat.Prime 34202797 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (31, 1), (91943, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p91943 .nil)))) (by decide +kernel)
private theorem p342027971 : Nat.Prime 342027971 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (34202797, 1)]) (.cons p2 (.cons p5 (.cons p34202797 .nil))) (by decide +kernel)
private theorem p5344189 : Nat.Prime 5344189 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (17, 2), (23, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p23 (.cons p67 .nil))))) (by decide +kernel)
private theorem p342028097 : Nat.Prime 342028097 :=
  certified_prime (a:=3) (f:=[(2, 6), (5344189, 1)]) (.cons p2 (.cons p5344189 .nil)) (by decide +kernel)
private theorem row4622 : Covered 4622 4623 :=
  one (certified_pair (j:=4622) (d:=63) p342027971 p342028097 (by decide +kernel))
private theorem p257 : Nat.Prime 257 :=
  certified_prime (a:=3) (f:=[(2, 8)]) (.cons p2 .nil) (by decide +kernel)
private theorem p14257333 : Nat.Prime 14257333 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (23, 1), (67, 1), (257, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p67 (.cons p257 .nil))))) (by decide +kernel)
private theorem p342175993 : Nat.Prime 342175993 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (14257333, 1)]) (.cons p2 (.cons p3 (.cons p14257333 .nil))) (by decide +kernel)
private theorem p199 : Nat.Prime 199 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p797 : Nat.Prime 797 :=
  certified_prime (a:=2) (f:=[(2, 2), (199, 1)]) (.cons p2 (.cons p199 .nil)) (by decide +kernel)
private theorem p1301 : Nat.Prime 1301 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p342176011 : Nat.Prime 342176011 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (797, 1), (1301, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p797 (.cons p1301 .nil)))))) (by decide +kernel)
private theorem row4623 : Covered 4623 4624 :=
  one (certified_pair (j:=4623) (d:=9) p342175993 p342176011 (by decide +kernel))
private theorem p499 : Nat.Prime 499 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p83 .nil))) (by decide +kernel)
private theorem p34301 : Nat.Prime 34301 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 2), (7, 3)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p342323981 : Nat.Prime 342323981 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (499, 1), (34301, 1)]) (.cons p2 (.cons p5 (.cons p499 (.cons p34301 .nil)))) (by decide +kernel)
private theorem p269 : Nat.Prime 269 :=
  certified_prime (a:=2) (f:=[(2, 2), (67, 1)]) (.cons p2 (.cons p67 .nil)) (by decide +kernel)
private theorem p241 : Nat.Prime 241 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p15907 : Nat.Prime 15907 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (241, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p241 .nil)))) (by decide +kernel)
private theorem p63629 : Nat.Prime 63629 :=
  certified_prime (a:=2) (f:=[(2, 2), (15907, 1)]) (.cons p2 (.cons p15907 .nil)) (by decide +kernel)
private theorem p171162011 : Nat.Prime 171162011 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (269, 1), (63629, 1)]) (.cons p2 (.cons p5 (.cons p269 (.cons p63629 .nil)))) (by decide +kernel)
private theorem p342324023 : Nat.Prime 342324023 :=
  certified_prime (a:=5) (f:=[(2, 1), (171162011, 1)]) (.cons p2 (.cons p171162011 .nil)) (by decide +kernel)
private theorem row4624 : Covered 4624 4625 :=
  one (certified_pair (j:=4624) (d:=21) p342323981 p342324023 (by decide +kernel))
private theorem p61 : Nat.Prime 61 := by norm_num
private theorem p977 : Nat.Prime 977 :=
  certified_prime (a:=3) (f:=[(2, 4), (61, 1)]) (.cons p2 (.cons p61 .nil)) (by decide +kernel)
private theorem p53 : Nat.Prime 53 := by norm_num
private theorem p107 : Nat.Prime 107 :=
  certified_prime (a:=2) (f:=[(2, 1), (53, 1)]) (.cons p2 (.cons p53 .nil)) (by decide +kernel)
private theorem p175267 : Nat.Prime 175267 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (13, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p107 .nil))))) (by decide +kernel)
private theorem p342471719 : Nat.Prime 342471719 :=
  certified_prime (a:=7) (f:=[(2, 1), (977, 1), (175267, 1)]) (.cons p2 (.cons p977 (.cons p175267 .nil))) (by decide +kernel)
private theorem p173 : Nat.Prime 173 :=
  certified_prime (a:=2) (f:=[(2, 2), (43, 1)]) (.cons p2 (.cons p43 .nil)) (by decide +kernel)
private theorem p347 : Nat.Prime 347 :=
  certified_prime (a:=2) (f:=[(2, 1), (173, 1)]) (.cons p2 (.cons p173 .nil)) (by decide +kernel)
private theorem p85618087 : Nat.Prime 85618087 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (41, 1), (59, 1), (347, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p41 (.cons p59 (.cons p347 .nil)))))) (by decide +kernel)
private theorem p342472349 : Nat.Prime 342472349 :=
  certified_prime (a:=2) (f:=[(2, 2), (85618087, 1)]) (.cons p2 (.cons p85618087 .nil)) (by decide +kernel)
private theorem row4625 : Covered 4625 4626 :=
  one (certified_pair (j:=4625) (d:=315) p342471719 p342472349 (by decide +kernel))
private theorem p311 : Nat.Prime 311 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (31, 1)]) (.cons p2 (.cons p5 (.cons p31 .nil))) (by decide +kernel)
private theorem p342619993 : Nat.Prime 342619993 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (11, 1), (13, 1), (107, 1), (311, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p107 (.cons p311 .nil)))))) (by decide +kernel)
private theorem p17957 : Nat.Prime 17957 :=
  certified_prime (a:=2) (f:=[(2, 2), (67, 2)]) (.cons p2 (.cons p67 .nil)) (by decide +kernel)
private theorem p538711 : Nat.Prime 538711 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (17957, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17957 .nil)))) (by decide +kernel)
private theorem p57103367 : Nat.Prime 57103367 :=
  certified_prime (a:=5) (f:=[(2, 1), (53, 1), (538711, 1)]) (.cons p2 (.cons p53 (.cons p538711 .nil))) (by decide +kernel)
private theorem p342620203 : Nat.Prime 342620203 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (57103367, 1)]) (.cons p2 (.cons p3 (.cons p57103367 .nil))) (by decide +kernel)
private theorem row4626 : Covered 4626 4627 :=
  one (certified_pair (j:=4626) (d:=105) p342619993 p342620203 (by decide +kernel))
private theorem p5231 : Nat.Prime 5231 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (523, 1)]) (.cons p2 (.cons p5 (.cons p523 .nil))) (by decide +kernel)
private theorem p10463 : Nat.Prime 10463 :=
  certified_prime (a:=5) (f:=[(2, 1), (5231, 1)]) (.cons p2 (.cons p5231 .nil)) (by decide +kernel)
private theorem p34276789 : Nat.Prime 34276789 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (7, 1), (13, 1), (10463, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p10463 .nil))))) (by decide +kernel)
private theorem p342767891 : Nat.Prime 342767891 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (34276789, 1)]) (.cons p2 (.cons p5 (.cons p34276789 .nil))) (by decide +kernel)
private theorem p401 : Nat.Prime 401 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 2)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p3060433 : Nat.Prime 3060433 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 2), (53, 1), (401, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p401 .nil)))) (by decide +kernel)
private theorem p342768497 : Nat.Prime 342768497 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (3060433, 1)]) (.cons p2 (.cons p7 (.cons p3060433 .nil))) (by decide +kernel)
private theorem row4627 : Covered 4627 4628 :=
  one (certified_pair (j:=4627) (d:=303) p342767891 p342768497 (by decide +kernel))
private theorem p487 : Nat.Prime 487 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 5)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p342916181 : Nat.Prime 342916181 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (17, 1), (19, 1), (109, 1), (487, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p19 (.cons p109 (.cons p487 .nil)))))) (by decide +kernel)
private theorem p8849 : Nat.Prime 8849 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (79, 1)]) (.cons p2 (.cons p7 (.cons p79 .nil))) (by decide +kernel)
private theorem p24494033 : Nat.Prime 24494033 :=
  certified_prime (a:=3) (f:=[(2, 4), (173, 1), (8849, 1)]) (.cons p2 (.cons p173 (.cons p8849 .nil))) (by decide +kernel)
private theorem p342916463 : Nat.Prime 342916463 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (24494033, 1)]) (.cons p2 (.cons p7 (.cons p24494033 .nil))) (by decide +kernel)
private theorem row4628 : Covered 4628 4629 :=
  one (certified_pair (j:=4628) (d:=141) p342916181 p342916463 (by decide +kernel))
private theorem p2953 : Nat.Prime 2953 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 2), (41, 1)]) (.cons p2 (.cons p3 (.cons p41 .nil))) (by decide +kernel)
private theorem p11813 : Nat.Prime 11813 :=
  certified_prime (a:=2) (f:=[(2, 2), (2953, 1)]) (.cons p2 (.cons p2953 .nil)) (by decide +kernel)
private theorem p23627 : Nat.Prime 23627 :=
  certified_prime (a:=2) (f:=[(2, 1), (11813, 1)]) (.cons p2 (.cons p11813 .nil)) (by decide +kernel)
private theorem p343064041 : Nat.Prime 343064041 :=
  certified_prime (a:=23) (f:=[(2, 3), (3, 1), (5, 1), (11, 2), (23627, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p23627 .nil))))) (by decide +kernel)
private theorem p3821 : Nat.Prime 3821 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (191, 1)]) (.cons p2 (.cons p5 (.cons p191 .nil))) (by decide +kernel)
private theorem p1329709 : Nat.Prime 1329709 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (29, 1), (3821, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p3821 .nil)))) (by decide +kernel)
private theorem p343064923 : Nat.Prime 343064923 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (43, 1), (1329709, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p1329709 .nil)))) (by decide +kernel)
private theorem row4629 : Covered 4629 4630 :=
  one (certified_pair (j:=4629) (d:=441) p343064041 p343064923 (by decide +kernel))
private theorem p137 : Nat.Prime 137 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1)]) (.cons p2 (.cons p17 .nil)) (by decide +kernel)
private theorem p919 : Nat.Prime 919 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 3), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p343211579 : Nat.Prime 343211579 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (47, 1), (137, 1), (919, 1)]) (.cons p2 (.cons p29 (.cons p47 (.cons p137 (.cons p919 .nil))))) (by decide +kernel)
private theorem p178757 : Nat.Prime 178757 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 1), (29, 1), (67, 1)]) (.cons p2 (.cons p23 (.cons p29 (.cons p67 .nil)))) (by decide +kernel)
private theorem p1072543 : Nat.Prime 1072543 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (178757, 1)]) (.cons p2 (.cons p3 (.cons p178757 .nil))) (by decide +kernel)
private theorem p42901721 : Nat.Prime 42901721 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (1072543, 1)]) (.cons p2 (.cons p5 (.cons p1072543 .nil))) (by decide +kernel)
private theorem p343213769 : Nat.Prime 343213769 :=
  certified_prime (a:=3) (f:=[(2, 3), (42901721, 1)]) (.cons p2 (.cons p42901721 .nil)) (by decide +kernel)
private theorem row4630 : Covered 4630 4631 :=
  one (certified_pair (j:=4630) (d:=1095) p343211579 p343213769 (by decide +kernel))
private theorem p293 : Nat.Prime 293 :=
  certified_prime (a:=2) (f:=[(2, 2), (73, 1)]) (.cons p2 (.cons p73 .nil)) (by decide +kernel)
private theorem p1831 : Nat.Prime 1831 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p61 .nil)))) (by decide +kernel)
private theorem p29297 : Nat.Prime 29297 :=
  certified_prime (a:=3) (f:=[(2, 4), (1831, 1)]) (.cons p2 (.cons p1831 .nil)) (by decide +kernel)
private theorem p85840211 : Nat.Prime 85840211 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (293, 1), (29297, 1)]) (.cons p2 (.cons p5 (.cons p293 (.cons p29297 .nil)))) (by decide +kernel)
private theorem p171680423 : Nat.Prime 171680423 :=
  certified_prime (a:=5) (f:=[(2, 1), (85840211, 1)]) (.cons p2 (.cons p85840211 .nil)) (by decide +kernel)
private theorem p343360847 : Nat.Prime 343360847 :=
  certified_prime (a:=5) (f:=[(2, 1), (171680423, 1)]) (.cons p2 (.cons p171680423 .nil)) (by decide +kernel)
private theorem p6701 : Nat.Prime 6701 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (67, 1)]) (.cons p2 (.cons p5 (.cons p67 .nil))) (by decide +kernel)
private theorem p201031 : Nat.Prime 201031 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (6701, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p6701 .nil)))) (by decide +kernel)
private theorem p343360949 : Nat.Prime 343360949 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (61, 1), (201031, 1)]) (.cons p2 (.cons p7 (.cons p61 (.cons p201031 .nil)))) (by decide +kernel)
private theorem row4631 : Covered 4631 4632 :=
  one (certified_pair (j:=4631) (d:=51) p343360847 p343360949 (by decide +kernel))
private theorem p929 : Nat.Prime 929 :=
  certified_prime (a:=3) (f:=[(2, 5), (29, 1)]) (.cons p2 (.cons p29 .nil)) (by decide +kernel)
private theorem p10271 : Nat.Prime 10271 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (13, 1), (79, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p79 .nil)))) (by decide +kernel)
private theorem p61627 : Nat.Prime 61627 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (10271, 1)]) (.cons p2 (.cons p3 (.cons p10271 .nil))) (by decide +kernel)
private theorem p343508899 : Nat.Prime 343508899 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (929, 1), (61627, 1)]) (.cons p2 (.cons p3 (.cons p929 (.cons p61627 .nil)))) (by decide +kernel)
private theorem p3739 : Nat.Prime 3739 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (7, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p89 .nil)))) (by decide +kernel)
private theorem p343509409 : Nat.Prime 343509409 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 2), (11, 1), (29, 1), (3739, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p29 (.cons p3739 .nil))))) (by decide +kernel)
private theorem row4632 : Covered 4632 4633 :=
  one (certified_pair (j:=4632) (d:=255) p343508899 p343509409 (by decide +kernel))
private theorem p4339 : Nat.Prime 4339 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 2), (241, 1)]) (.cons p2 (.cons p3 (.cons p241 .nil))) (by decide +kernel)
private theorem p43391 : Nat.Prime 43391 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (4339, 1)]) (.cons p2 (.cons p5 (.cons p4339 .nil))) (by decide +kernel)
private theorem p5727613 : Nat.Prime 5727613 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (11, 1), (43391, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p43391 .nil)))) (by decide +kernel)
private theorem p34365679 : Nat.Prime 34365679 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5727613, 1)]) (.cons p2 (.cons p3 (.cons p5727613 .nil))) (by decide +kernel)
private theorem p343656791 : Nat.Prime 343656791 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (34365679, 1)]) (.cons p2 (.cons p5 (.cons p34365679 .nil))) (by decide +kernel)
private theorem p4831 : Nat.Prime 4831 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p23 .nil))))) (by decide +kernel)
private theorem p4521817 : Nat.Prime 4521817 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (13, 1), (4831, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p4831 .nil)))) (by decide +kernel)
private theorem p343658093 : Nat.Prime 343658093 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (4521817, 1)]) (.cons p2 (.cons p19 (.cons p4521817 .nil))) (by decide +kernel)
private theorem row4633 : Covered 4633 4634 :=
  one (certified_pair (j:=4633) (d:=651) p343656791 p343658093 (by decide +kernel))
private theorem p160357 : Nat.Prime 160357 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (23, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 (.cons p83 .nil))))) (by decide +kernel)
private theorem p2565713 : Nat.Prime 2565713 :=
  certified_prime (a:=3) (f:=[(2, 4), (160357, 1)]) (.cons p2 (.cons p160357 .nil)) (by decide +kernel)
private theorem p343805543 : Nat.Prime 343805543 :=
  certified_prime (a:=5) (f:=[(2, 1), (67, 1), (2565713, 1)]) (.cons p2 (.cons p67 (.cons p2565713 .nil))) (by decide +kernel)
private theorem p343805981 : Nat.Prime 343805981 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (7, 1), (59, 1), (107, 1), (389, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p59 (.cons p107 (.cons p389 .nil)))))) (by decide +kernel)
private theorem row4634 : Covered 4634 4635 :=
  one (certified_pair (j:=4634) (d:=219) p343805543 p343805981 (by decide +kernel))
private theorem p431 : Nat.Prime 431 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p43 .nil))) (by decide +kernel)
private theorem p863 : Nat.Prime 863 :=
  certified_prime (a:=5) (f:=[(2, 1), (431, 1)]) (.cons p2 (.cons p431 .nil)) (by decide +kernel)
private theorem p11071 : Nat.Prime 11071 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (5, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 .nil)))) (by decide +kernel)
private theorem p343953829 : Nat.Prime 343953829 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (863, 1), (11071, 1)]) (.cons p2 (.cons p3 (.cons p863 (.cons p11071 .nil)))) (by decide +kernel)
private theorem p1433 : Nat.Prime 1433 :=
  certified_prime (a:=3) (f:=[(2, 3), (179, 1)]) (.cons p2 (.cons p179 .nil)) (by decide +kernel)
private theorem p57325733 : Nat.Prime 57325733 :=
  certified_prime (a:=3) (f:=[(2, 2), (73, 1), (137, 1), (1433, 1)]) (.cons p2 (.cons p73 (.cons p137 (.cons p1433 .nil)))) (by decide +kernel)
private theorem p343954399 : Nat.Prime 343954399 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (57325733, 1)]) (.cons p2 (.cons p3 (.cons p57325733 .nil))) (by decide +kernel)
private theorem row4635 : Covered 4635 4636 :=
  one (certified_pair (j:=4635) (d:=285) p343953829 p343954399 (by decide +kernel))
private theorem p9281 : Nat.Prime 9281 :=
  certified_prime (a:=3) (f:=[(2, 6), (5, 1), (29, 1)]) (.cons p2 (.cons p5 (.cons p29 .nil))) (by decide +kernel)
private theorem p344102357 : Nat.Prime 344102357 :=
  certified_prime (a:=3) (f:=[(2, 2), (13, 1), (23, 1), (31, 1), (9281, 1)]) (.cons p2 (.cons p13 (.cons p23 (.cons p31 (.cons p9281 .nil))))) (by decide +kernel)
private theorem p1621 : Nat.Prime 1621 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 4), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p9649 : Nat.Prime 9649 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 2), (67, 1)]) (.cons p2 (.cons p3 (.cons p67 .nil))) (by decide +kernel)
private theorem p344102639 : Nat.Prime 344102639 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 1), (1621, 1), (9649, 1)]) (.cons p2 (.cons p11 (.cons p1621 (.cons p9649 .nil)))) (by decide +kernel)
private theorem row4636 : Covered 4636 4637 :=
  one (certified_pair (j:=4636) (d:=141) p344102357 p344102639 (by decide +kernel))
private theorem p107713 : Nat.Prime 107713 :=
  certified_prime (a:=10) (f:=[(2, 6), (3, 2), (11, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 .nil)))) (by decide +kernel)
private theorem p344250749 : Nat.Prime 344250749 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (47, 1), (107713, 1)]) (.cons p2 (.cons p17 (.cons p47 (.cons p107713 .nil)))) (by decide +kernel)
private theorem p101 : Nat.Prime 101 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p5657 : Nat.Prime 5657 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (101, 1)]) (.cons p2 (.cons p7 (.cons p101 .nil))) (by decide +kernel)
private theorem p461 : Nat.Prime 461 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p23 .nil))) (by decide +kernel)
private theorem p30427 : Nat.Prime 30427 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (11, 1), (461, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p461 .nil)))) (by decide +kernel)
private theorem p344251079 : Nat.Prime 344251079 :=
  certified_prime (a:=7) (f:=[(2, 1), (5657, 1), (30427, 1)]) (.cons p2 (.cons p5657 (.cons p30427 .nil))) (by decide +kernel)
private theorem row4637 : Covered 4637 4638 :=
  one (certified_pair (j:=4637) (d:=165) p344250749 p344251079 (by decide +kernel))
private theorem p4783321 : Nat.Prime 4783321 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 3), (5, 1), (43, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43 (.cons p103 .nil))))) (by decide +kernel)
private theorem p344399113 : Nat.Prime 344399113 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (4783321, 1)]) (.cons p2 (.cons p3 (.cons p4783321 .nil))) (by decide +kernel)
private theorem p251 : Nat.Prime 251 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 3)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p1429 : Nat.Prime 1429 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p5717 : Nat.Prime 5717 :=
  certified_prime (a:=2) (f:=[(2, 2), (1429, 1)]) (.cons p2 (.cons p1429 .nil)) (by decide +kernel)
private theorem p45737 : Nat.Prime 45737 :=
  certified_prime (a:=3) (f:=[(2, 3), (5717, 1)]) (.cons p2 (.cons p5717 .nil)) (by decide +kernel)
private theorem p344399611 : Nat.Prime 344399611 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (251, 1), (45737, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p251 (.cons p45737 .nil))))) (by decide +kernel)
private theorem row4638 : Covered 4638 4639 :=
  one (certified_pair (j:=4638) (d:=249) p344399113 p344399611 (by decide +kernel))
private theorem p49193 : Nat.Prime 49193 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (13, 1), (43, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p43 .nil)))) (by decide +kernel)
private theorem p344547773 : Nat.Prime 344547773 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (103, 1), (49193, 1)]) (.cons p2 (.cons p17 (.cons p103 (.cons p49193 .nil)))) (by decide +kernel)
private theorem p6451 : Nat.Prime 6451 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (43, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43 .nil)))) (by decide +kernel)
private theorem p344547911 : Nat.Prime 344547911 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 2), (109, 1), (6451, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p109 (.cons p6451 .nil))))) (by decide +kernel)
private theorem row4639 : Covered 4639 4640 :=
  one (certified_pair (j:=4639) (d:=69) p344547773 p344547911 (by decide +kernel))
private theorem p63131 : Nat.Prime 63131 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (59, 1), (107, 1)]) (.cons p2 (.cons p5 (.cons p59 (.cons p107 .nil)))) (by decide +kernel)
private theorem p2651503 : Nat.Prime 2651503 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (63131, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p63131 .nil)))) (by decide +kernel)
private theorem p344695391 : Nat.Prime 344695391 :=
  certified_prime (a:=23) (f:=[(2, 1), (5, 1), (13, 1), (2651503, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p2651503 .nil)))) (by decide +kernel)
private theorem p4535491 : Nat.Prime 4535491 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (19, 1), (73, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p73 (.cons p109 .nil)))))) (by decide +kernel)
private theorem p344697317 : Nat.Prime 344697317 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (4535491, 1)]) (.cons p2 (.cons p19 (.cons p4535491 .nil))) (by decide +kernel)
private theorem row4640 : Covered 4640 4641 :=
  one (certified_pair (j:=4640) (d:=963) p344695391 p344697317 (by decide +kernel))
private theorem p330311 : Nat.Prime 330311 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (17, 1), (29, 1), (67, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p29 (.cons p67 .nil))))) (by decide +kernel)
private theorem p1981867 : Nat.Prime 1981867 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (330311, 1)]) (.cons p2 (.cons p3 (.cons p330311 .nil))) (by decide +kernel)
private theorem p344844859 : Nat.Prime 344844859 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (29, 1), (1981867, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p1981867 .nil)))) (by decide +kernel)
private theorem p4789513 : Nat.Prime 4789513 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (7, 1), (13, 1), (17, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p17 (.cons p43 .nil)))))) (by decide +kernel)
private theorem p344844937 : Nat.Prime 344844937 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (4789513, 1)]) (.cons p2 (.cons p3 (.cons p4789513 .nil))) (by decide +kernel)
private theorem row4641 : Covered 4641 4642 :=
  one (certified_pair (j:=4641) (d:=39) p344844859 p344844937 (by decide +kernel))
private theorem p37 : Nat.Prime 37 := by norm_num
private theorem p149 : Nat.Prime 149 :=
  certified_prime (a:=2) (f:=[(2, 2), (37, 1)]) (.cons p2 (.cons p37 .nil)) (by decide +kernel)
private theorem p344993111 : Nat.Prime 344993111 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (7, 1), (11, 1), (31, 1), (97, 1), (149, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p31 (.cons p97 (.cons p149 .nil))))))) (by decide +kernel)
private theorem p340903 : Nat.Prime 340903 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 3), (59, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p107 .nil)))) (by decide +kernel)
private theorem p344993837 : Nat.Prime 344993837 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (23, 1), (340903, 1)]) (.cons p2 (.cons p11 (.cons p23 (.cons p340903 .nil)))) (by decide +kernel)
private theorem row4642 : Covered 4642 4643 :=
  one (certified_pair (j:=4642) (d:=363) p344993111 p344993837 (by decide +kernel))
private theorem p2267 : Nat.Prime 2267 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (103, 1)]) (.cons p2 (.cons p11 (.cons p103 .nil))) (by decide +kernel)
private theorem p4229 : Nat.Prime 4229 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (151, 1)]) (.cons p2 (.cons p7 (.cons p151 .nil))) (by decide +kernel)
private theorem p76123 : Nat.Prime 76123 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (4229, 1)]) (.cons p2 (.cons p3 (.cons p4229 .nil))) (by decide +kernel)
private theorem p345141683 : Nat.Prime 345141683 :=
  certified_prime (a:=2) (f:=[(2, 1), (2267, 1), (76123, 1)]) (.cons p2 (.cons p2267 (.cons p76123 .nil))) (by decide +kernel)
private theorem p107857 : Nat.Prime 107857 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (7, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p107 .nil)))) (by decide +kernel)
private theorem p4314281 : Nat.Prime 4314281 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (107857, 1)]) (.cons p2 (.cons p5 (.cons p107857 .nil))) (by decide +kernel)
private theorem p345142481 : Nat.Prime 345142481 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (4314281, 1)]) (.cons p2 (.cons p5 (.cons p4314281 .nil))) (by decide +kernel)
private theorem row4643 : Covered 4643 4644 :=
  one (certified_pair (j:=4643) (d:=399) p345141683 p345142481 (by decide +kernel))
private theorem p2753 : Nat.Prime 2753 :=
  certified_prime (a:=3) (f:=[(2, 6), (43, 1)]) (.cons p2 (.cons p43 .nil)) (by decide +kernel)
private theorem p5507 : Nat.Prime 5507 :=
  certified_prime (a:=2) (f:=[(2, 1), (2753, 1)]) (.cons p2 (.cons p2753 .nil)) (by decide +kernel)
private theorem p345288901 : Nat.Prime 345288901 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (5, 2), (11, 1), (19, 1), (5507, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p19 (.cons p5507 .nil)))))) (by decide +kernel)
private theorem p161201 : Nat.Prime 161201 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 2), (13, 1), (31, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p31 .nil)))) (by decide +kernel)
private theorem p345292543 : Nat.Prime 345292543 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (7, 1), (17, 1), (161201, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p161201 .nil))))) (by decide +kernel)
private theorem row4644 : Covered 4644 4645 :=
  one (certified_pair (j:=4644) (d:=1821) p345288901 p345292543 (by decide +kernel))
private theorem p5179 : Nat.Prime 5179 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (863, 1)]) (.cons p2 (.cons p3 (.cons p863 .nil))) (by decide +kernel)
private theorem p345439301 : Nat.Prime 345439301 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (23, 1), (29, 1), (5179, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p29 (.cons p5179 .nil))))) (by decide +kernel)
private theorem p239 : Nat.Prime 239 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p7 (.cons p17 .nil))) (by decide +kernel)
private theorem p479 : Nat.Prime 479 :=
  certified_prime (a:=13) (f:=[(2, 1), (239, 1)]) (.cons p2 (.cons p239 .nil)) (by decide +kernel)
private theorem p24674249 : Nat.Prime 24674249 :=
  certified_prime (a:=3) (f:=[(2, 3), (47, 1), (137, 1), (479, 1)]) (.cons p2 (.cons p47 (.cons p137 (.cons p479 .nil)))) (by decide +kernel)
private theorem p345439487 : Nat.Prime 345439487 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (24674249, 1)]) (.cons p2 (.cons p7 (.cons p24674249 .nil))) (by decide +kernel)
private theorem row4645 : Covered 4645 4646 :=
  one (certified_pair (j:=4645) (d:=93) p345439301 p345439487 (by decide +kernel))
private theorem p15107 : Nat.Prime 15107 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (13, 1), (83, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p83 .nil)))) (by decide +kernel)
private theorem p1299203 : Nat.Prime 1299203 :=
  certified_prime (a:=2) (f:=[(2, 1), (43, 1), (15107, 1)]) (.cons p2 (.cons p43 (.cons p15107 .nil))) (by decide +kernel)
private theorem p345587999 : Nat.Prime 345587999 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (19, 1), (1299203, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p1299203 .nil)))) (by decide +kernel)
private theorem p8317 : Nat.Prime 8317 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 3), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p1630133 : Nat.Prime 1630133 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (8317, 1)]) (.cons p2 (.cons p7 (.cons p8317 .nil))) (by decide +kernel)
private theorem p345588197 : Nat.Prime 345588197 :=
  certified_prime (a:=2) (f:=[(2, 2), (53, 1), (1630133, 1)]) (.cons p2 (.cons p53 (.cons p1630133 .nil))) (by decide +kernel)
private theorem row4646 : Covered 4646 4647 :=
  one (certified_pair (j:=4646) (d:=99) p345587999 p345588197 (by decide +kernel))
private theorem p5237 : Nat.Prime 5237 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (11, 1), (17, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p17 .nil)))) (by decide +kernel)
private theorem p5501 : Nat.Prime 5501 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 3), (11, 1)]) (.cons p2 (.cons p5 (.cons p11 .nil))) (by decide +kernel)
private theorem p11003 : Nat.Prime 11003 :=
  certified_prime (a:=2) (f:=[(2, 1), (5501, 1)]) (.cons p2 (.cons p5501 .nil)) (by decide +kernel)
private theorem p345736267 : Nat.Prime 345736267 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5237, 1), (11003, 1)]) (.cons p2 (.cons p3 (.cons p5237 (.cons p11003 .nil)))) (by decide +kernel)
private theorem p2411 : Nat.Prime 2411 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (241, 1)]) (.cons p2 (.cons p5 (.cons p241 .nil))) (by decide +kernel)
private theorem p345737401 : Nat.Prime 345737401 :=
  certified_prime (a:=23) (f:=[(2, 3), (3, 1), (5, 2), (239, 1), (2411, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p239 (.cons p2411 .nil))))) (by decide +kernel)
private theorem row4647 : Covered 4647 4648 :=
  one (certified_pair (j:=4647) (d:=567) p345736267 p345737401 (by decide +kernel))
private theorem p661 : Nat.Prime 661 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p345885437 : Nat.Prime 345885437 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (29, 1), (347, 1), (661, 1)]) (.cons p2 (.cons p13 (.cons p29 (.cons p347 (.cons p661 .nil))))) (by decide +kernel)
private theorem p1489 : Nat.Prime 1489 :=
  certified_prime (a:=14) (f:=[(2, 4), (3, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p6113 : Nat.Prime 6113 :=
  certified_prime (a:=3) (f:=[(2, 5), (191, 1)]) (.cons p2 (.cons p191 .nil)) (by decide +kernel)
private theorem p345885767 : Nat.Prime 345885767 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (1489, 1), (6113, 1)]) (.cons p2 (.cons p19 (.cons p1489 (.cons p6113 .nil)))) (by decide +kernel)
private theorem row4648 : Covered 4648 4649 :=
  one (certified_pair (j:=4648) (d:=165) p345885437 p345885767 (by decide +kernel))
private theorem p254437 : Nat.Prime 254437 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (13, 1), (233, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p233 .nil))))) (by decide +kernel)
private theorem p346034321 : Nat.Prime 346034321 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (17, 1), (254437, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p254437 .nil)))) (by decide +kernel)
private theorem p154067 : Nat.Prime 154067 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (47, 1), (149, 1)]) (.cons p2 (.cons p11 (.cons p47 (.cons p149 .nil)))) (by decide +kernel)
private theorem p346034483 : Nat.Prime 346034483 :=
  certified_prime (a:=2) (f:=[(2, 1), (1123, 1), (154067, 1)]) (.cons p2 (.cons p1123 (.cons p154067 .nil))) (by decide +kernel)
private theorem row4649 : Covered 4649 4650 :=
  one (certified_pair (j:=4649) (d:=81) p346034321 p346034483 (by decide +kernel))
private theorem p281 : Nat.Prime 281 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (7, 1)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p563 : Nat.Prime 563 :=
  certified_prime (a:=2) (f:=[(2, 1), (281, 1)]) (.cons p2 (.cons p281 .nil)) (by decide +kernel)
private theorem p68687 : Nat.Prime 68687 :=
  certified_prime (a:=5) (f:=[(2, 1), (61, 1), (563, 1)]) (.cons p2 (.cons p61 (.cons p563 .nil))) (by decide +kernel)
private theorem p346182481 : Nat.Prime 346182481 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 2), (5, 1), (7, 1), (68687, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p68687 .nil))))) (by decide +kernel)
private theorem p439 : Nat.Prime 439 :=
  certified_prime (a:=15) (f:=[(2, 1), (3, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p73 .nil))) (by decide +kernel)
private theorem p787 : Nat.Prime 787 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p131 .nil))) (by decide +kernel)
private theorem p346183987 : Nat.Prime 346183987 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (167, 1), (439, 1), (787, 1)]) (.cons p2 (.cons p3 (.cons p167 (.cons p439 (.cons p787 .nil))))) (by decide +kernel)
private theorem row4650 : Covered 4650 4651 :=
  one (certified_pair (j:=4650) (d:=753) p346182481 p346183987 (by decide +kernel))
private theorem p1129 : Nat.Prime 1129 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p71 : Nat.Prime 71 := by norm_num
private theorem p7669 : Nat.Prime 7669 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (71, 1)]) (.cons p2 (.cons p3 (.cons p71 .nil))) (by decide +kernel)
private theorem p86583011 : Nat.Prime 86583011 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (1129, 1), (7669, 1)]) (.cons p2 (.cons p5 (.cons p1129 (.cons p7669 .nil)))) (by decide +kernel)
private theorem p173166023 : Nat.Prime 173166023 :=
  certified_prime (a:=5) (f:=[(2, 1), (86583011, 1)]) (.cons p2 (.cons p86583011 .nil)) (by decide +kernel)
private theorem p346332047 : Nat.Prime 346332047 :=
  certified_prime (a:=5) (f:=[(2, 1), (173166023, 1)]) (.cons p2 (.cons p173166023 .nil)) (by decide +kernel)
private theorem p27583 : Nat.Prime 27583 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (4597, 1)]) (.cons p2 (.cons p3 (.cons p4597 .nil))) (by decide +kernel)
private theorem p346332149 : Nat.Prime 346332149 :=
  certified_prime (a:=2) (f:=[(2, 2), (43, 1), (73, 1), (27583, 1)]) (.cons p2 (.cons p43 (.cons p73 (.cons p27583 .nil)))) (by decide +kernel)
private theorem row4651 : Covered 4651 4652 :=
  one (certified_pair (j:=4651) (d:=51) p346332047 p346332149 (by decide +kernel))
private theorem p1553 : Nat.Prime 1553 :=
  certified_prime (a:=3) (f:=[(2, 4), (97, 1)]) (.cons p2 (.cons p97 .nil)) (by decide +kernel)
private theorem p2087233 : Nat.Prime 2087233 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1), (7, 1), (1553, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1553 .nil)))) (by decide +kernel)
private theorem p346480679 : Nat.Prime 346480679 :=
  certified_prime (a:=17) (f:=[(2, 1), (83, 1), (2087233, 1)]) (.cons p2 (.cons p83 (.cons p2087233 .nil))) (by decide +kernel)
private theorem p1427 : Nat.Prime 1427 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (31, 1)]) (.cons p2 (.cons p23 (.cons p31 .nil))) (by decide +kernel)
private theorem p346481309 : Nat.Prime 346481309 :=
  certified_prime (a:=2) (f:=[(2, 2), (101, 1), (601, 1), (1427, 1)]) (.cons p2 (.cons p101 (.cons p601 (.cons p1427 .nil)))) (by decide +kernel)
private theorem row4652 : Covered 4652 4653 :=
  one (certified_pair (j:=4652) (d:=315) p346480679 p346481309 (by decide +kernel))
private theorem p53591 : Nat.Prime 53591 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (23, 1), (233, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p233 .nil)))) (by decide +kernel)
private theorem p107183 : Nat.Prime 107183 :=
  certified_prime (a:=5) (f:=[(2, 1), (53591, 1)]) (.cons p2 (.cons p53591 .nil)) (by decide +kernel)
private theorem p346629823 : Nat.Prime 346629823 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 2), (11, 1), (107183, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p107183 .nil))))) (by decide +kernel)
private theorem p2549 : Nat.Prime 2549 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (13, 1)]) (.cons p2 (.cons p7 (.cons p13 .nil))) (by decide +kernel)
private theorem p5099 : Nat.Prime 5099 :=
  certified_prime (a:=2) (f:=[(2, 1), (2549, 1)]) (.cons p2 (.cons p2549 .nil)) (by decide +kernel)
private theorem p346630021 : Nat.Prime 346630021 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (11, 1), (103, 1), (5099, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p103 (.cons p5099 .nil)))))) (by decide +kernel)
private theorem row4653 : Covered 4653 4654 :=
  one (certified_pair (j:=4653) (d:=99) p346629823 p346630021 (by decide +kernel))
private theorem p3083 : Nat.Prime 3083 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (67, 1)]) (.cons p2 (.cons p23 (.cons p67 .nil))) (by decide +kernel)
private theorem p246641 : Nat.Prime 246641 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (3083, 1)]) (.cons p2 (.cons p5 (.cons p3083 .nil))) (by decide +kernel)
private theorem p346777247 : Nat.Prime 346777247 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (37, 1), (246641, 1)]) (.cons p2 (.cons p19 (.cons p37 (.cons p246641 .nil)))) (by decide +kernel)
private theorem p359 : Nat.Prime 359 :=
  certified_prime (a:=7) (f:=[(2, 1), (179, 1)]) (.cons p2 (.cons p179 .nil)) (by decide +kernel)
private theorem p92623 : Nat.Prime 92623 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (43, 1), (359, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p359 .nil)))) (by decide +kernel)
private theorem p86695129 : Nat.Prime 86695129 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (13, 1), (92623, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p92623 .nil)))) (by decide +kernel)
private theorem p346780517 : Nat.Prime 346780517 :=
  certified_prime (a:=2) (f:=[(2, 2), (86695129, 1)]) (.cons p2 (.cons p86695129 .nil)) (by decide +kernel)
private theorem row4654 : Covered 4654 4655 :=
  one (certified_pair (j:=4654) (d:=1635) p346777247 p346780517 (by decide +kernel))
private theorem p1229 : Nat.Prime 1229 :=
  certified_prime (a:=2) (f:=[(2, 2), (307, 1)]) (.cons p2 (.cons p307 .nil)) (by decide +kernel)
private theorem p2459 : Nat.Prime 2459 :=
  certified_prime (a:=2) (f:=[(2, 1), (1229, 1)]) (.cons p2 (.cons p1229 .nil)) (by decide +kernel)
private theorem p4919 : Nat.Prime 4919 :=
  certified_prime (a:=13) (f:=[(2, 1), (2459, 1)]) (.cons p2 (.cons p2459 .nil)) (by decide +kernel)
private theorem p2990753 : Nat.Prime 2990753 :=
  certified_prime (a:=5) (f:=[(2, 5), (19, 1), (4919, 1)]) (.cons p2 (.cons p19 (.cons p4919 .nil))) (by decide +kernel)
private theorem p346927349 : Nat.Prime 346927349 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (2990753, 1)]) (.cons p2 (.cons p29 (.cons p2990753 .nil))) (by decide +kernel)
private theorem p751 : Nat.Prime 751 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 3)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p9013 : Nat.Prime 9013 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (751, 1)]) (.cons p2 (.cons p3 (.cons p751 .nil))) (by decide +kernel)
private theorem p283 : Nat.Prime 283 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p9623 : Nat.Prime 9623 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (283, 1)]) (.cons p2 (.cons p17 (.cons p283 .nil))) (by decide +kernel)
private theorem p173464199 : Nat.Prime 173464199 :=
  certified_prime (a:=17) (f:=[(2, 1), (9013, 1), (9623, 1)]) (.cons p2 (.cons p9013 (.cons p9623 .nil))) (by decide +kernel)
private theorem p346928399 : Nat.Prime 346928399 :=
  certified_prime (a:=11) (f:=[(2, 1), (173464199, 1)]) (.cons p2 (.cons p173464199 .nil)) (by decide +kernel)
private theorem row4655 : Covered 4655 4656 :=
  one (certified_pair (j:=4655) (d:=525) p346927349 p346928399 (by decide +kernel))
private theorem p113 : Nat.Prime 113 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p1049 : Nat.Prime 1049 :=
  certified_prime (a:=3) (f:=[(2, 3), (131, 1)]) (.cons p2 (.cons p131 .nil)) (by decide +kernel)
private theorem p347076337 : Nat.Prime 347076337 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (61, 1), (113, 1), (1049, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p113 (.cons p1049 .nil))))) (by decide +kernel)
private theorem p1009 : Nat.Prime 1009 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p211891 : Nat.Prime 211891 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (1009, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p1009 .nil))))) (by decide +kernel)
private theorem p347077459 : Nat.Prime 347077459 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (13, 1), (211891, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p211891 .nil))))) (by decide +kernel)
private theorem row4656 : Covered 4656 4657 :=
  one (certified_pair (j:=4656) (d:=561) p347076337 p347077459 (by decide +kernel))
private theorem p6803 : Nat.Prime 6803 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (179, 1)]) (.cons p2 (.cons p19 (.cons p179 .nil))) (by decide +kernel)
private theorem p789149 : Nat.Prime 789149 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (6803, 1)]) (.cons p2 (.cons p29 (.cons p6803 .nil))) (by decide +kernel)
private theorem p1578299 : Nat.Prime 1578299 :=
  certified_prime (a:=2) (f:=[(2, 1), (789149, 1)]) (.cons p2 (.cons p789149 .nil)) (by decide +kernel)
private theorem p3156599 : Nat.Prime 3156599 :=
  certified_prime (a:=17) (f:=[(2, 1), (1578299, 1)]) (.cons p2 (.cons p1578299 .nil)) (by decide +kernel)
private theorem p347225891 : Nat.Prime 347225891 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (3156599, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p3156599 .nil)))) (by decide +kernel)
private theorem p387529 : Nat.Prime 387529 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (67, 1), (241, 1)]) (.cons p2 (.cons p3 (.cons p67 (.cons p241 .nil)))) (by decide +kernel)
private theorem p10850813 : Nat.Prime 10850813 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (387529, 1)]) (.cons p2 (.cons p7 (.cons p387529 .nil))) (by decide +kernel)
private theorem p347226017 : Nat.Prime 347226017 :=
  certified_prime (a:=3) (f:=[(2, 5), (10850813, 1)]) (.cons p2 (.cons p10850813 .nil)) (by decide +kernel)
private theorem row4657 : Covered 4657 4658 :=
  one (certified_pair (j:=4657) (d:=63) p347225891 p347226017 (by decide +kernel))
private theorem p105907 : Nat.Prime 105907 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (19, 1), (929, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p929 .nil)))) (by decide +kernel)
private theorem p347374961 : Nat.Prime 347374961 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (41, 1), (105907, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p105907 .nil)))) (by decide +kernel)
private theorem p17207 : Nat.Prime 17207 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (1229, 1)]) (.cons p2 (.cons p7 (.cons p1229 .nil))) (by decide +kernel)
private theorem p1686287 : Nat.Prime 1686287 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 2), (17207, 1)]) (.cons p2 (.cons p7 (.cons p17207 .nil))) (by decide +kernel)
private theorem p347375123 : Nat.Prime 347375123 :=
  certified_prime (a:=2) (f:=[(2, 1), (103, 1), (1686287, 1)]) (.cons p2 (.cons p103 (.cons p1686287 .nil))) (by decide +kernel)
private theorem row4658 : Covered 4658 4659 :=
  one (certified_pair (j:=4658) (d:=81) p347374961 p347375123 (by decide +kernel))
private theorem p313 : Nat.Prime 313 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p3701 : Nat.Prime 3701 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (37, 1)]) (.cons p2 (.cons p5 (.cons p37 .nil))) (by decide +kernel)
private theorem p347523901 : Nat.Prime 347523901 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 2), (313, 1), (3701, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p313 (.cons p3701 .nil))))) (by decide +kernel)
private theorem p677 : Nat.Prime 677 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 2)]) (.cons p2 (.cons p13 .nil)) (by decide +kernel)
private theorem p85303 : Nat.Prime 85303 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (7, 1), (677, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p677 .nil)))) (by decide +kernel)
private theorem p347524423 : Nat.Prime 347524423 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (97, 1), (85303, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p97 (.cons p85303 .nil))))) (by decide +kernel)
private theorem row4659 : Covered 4659 4660 :=
  one (certified_pair (j:=4659) (d:=261) p347523901 p347524423 (by decide +kernel))
private theorem p821 : Nat.Prime 821 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (41, 1)]) (.cons p2 (.cons p5 (.cons p41 .nil))) (by decide +kernel)
private theorem p124793 : Nat.Prime 124793 :=
  certified_prime (a:=3) (f:=[(2, 3), (19, 1), (821, 1)]) (.cons p2 (.cons p19 (.cons p821 .nil))) (by decide +kernel)
private theorem p347673299 : Nat.Prime 347673299 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (199, 1), (124793, 1)]) (.cons p2 (.cons p7 (.cons p199 (.cons p124793 .nil)))) (by decide +kernel)
private theorem p21729583 : Nat.Prime 21729583 :=
  certified_prime (a:=19) (f:=[(2, 1), (3, 2), (7, 1), (37, 1), (59, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p37 (.cons p59 (.cons p79 .nil)))))) (by decide +kernel)
private theorem p347673329 : Nat.Prime 347673329 :=
  certified_prime (a:=3) (f:=[(2, 4), (21729583, 1)]) (.cons p2 (.cons p21729583 .nil)) (by decide +kernel)
private theorem row4660 : Covered 4660 4661 :=
  one (certified_pair (j:=4660) (d:=15) p347673299 p347673329 (by decide +kernel))
private theorem p443 : Nat.Prime 443 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (17, 1)]) (.cons p2 (.cons p13 (.cons p17 .nil))) (by decide +kernel)
private theorem p3067 : Nat.Prime 3067 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p73 .nil)))) (by decide +kernel)
private theorem p10869449 : Nat.Prime 10869449 :=
  certified_prime (a:=3) (f:=[(2, 3), (443, 1), (3067, 1)]) (.cons p2 (.cons p443 (.cons p3067 .nil))) (by decide +kernel)
private theorem p347822369 : Nat.Prime 347822369 :=
  certified_prime (a:=3) (f:=[(2, 5), (10869449, 1)]) (.cons p2 (.cons p10869449 .nil)) (by decide +kernel)
private theorem p9153227 : Nat.Prime 9153227 :=
  certified_prime (a:=2) (f:=[(2, 1), (101, 1), (113, 1), (401, 1)]) (.cons p2 (.cons p101 (.cons p113 (.cons p401 .nil)))) (by decide +kernel)
private theorem p347822627 : Nat.Prime 347822627 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (9153227, 1)]) (.cons p2 (.cons p19 (.cons p9153227 .nil))) (by decide +kernel)
private theorem row4661 : Covered 4661 4662 :=
  one (certified_pair (j:=4661) (d:=129) p347822369 p347822627 (by decide +kernel))
private theorem p11599039 : Nat.Prime 11599039 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (11, 1), (23, 1), (283, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p23 (.cons p283 .nil))))) (by decide +kernel)
private theorem p347971171 : Nat.Prime 347971171 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (11599039, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11599039 .nil)))) (by decide +kernel)
private theorem p571 : Nat.Prime 571 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p1208237 : Nat.Prime 1208237 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 2), (571, 1)]) (.cons p2 (.cons p23 (.cons p571 .nil))) (by decide +kernel)
private theorem p347972257 : Nat.Prime 347972257 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 2), (1208237, 1)]) (.cons p2 (.cons p3 (.cons p1208237 .nil))) (by decide +kernel)
private theorem row4662 : Covered 4662 4663 :=
  one (certified_pair (j:=4662) (d:=543) p347971171 p347972257 (by decide +kernel))
private theorem p967 : Nat.Prime 967 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 .nil)))) (by decide +kernel)
private theorem p870301 : Nat.Prime 870301 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 2), (967, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p967 .nil)))) (by decide +kernel)
private theorem p348120401 : Nat.Prime 348120401 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 2), (870301, 1)]) (.cons p2 (.cons p5 (.cons p870301 .nil))) (by decide +kernel)
private theorem p1283 : Nat.Prime 1283 :=
  certified_prime (a:=2) (f:=[(2, 1), (641, 1)]) (.cons p2 (.cons p641 .nil)) (by decide +kernel)
private theorem p19381 : Nat.Prime 19381 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (5, 1), (17, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p19 .nil))))) (by decide +kernel)
private theorem p348121523 : Nat.Prime 348121523 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (1283, 1), (19381, 1)]) (.cons p2 (.cons p7 (.cons p1283 (.cons p19381 .nil)))) (by decide +kernel)
private theorem row4663 : Covered 4663 4664 :=
  one (certified_pair (j:=4663) (d:=561) p348120401 p348121523 (by decide +kernel))
private theorem p757 : Nat.Prime 757 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p6053 : Nat.Prime 6053 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (89, 1)]) (.cons p2 (.cons p17 (.cons p89 .nil))) (by decide +kernel)
private theorem p12107 : Nat.Prime 12107 :=
  certified_prime (a:=2) (f:=[(2, 1), (6053, 1)]) (.cons p2 (.cons p6053 .nil)) (by decide +kernel)
private theorem p348269963 : Nat.Prime 348269963 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (757, 1), (12107, 1)]) (.cons p2 (.cons p19 (.cons p757 (.cons p12107 .nil)))) (by decide +kernel)
private theorem p1481 : Nat.Prime 1481 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (37, 1)]) (.cons p2 (.cons p5 (.cons p37 .nil))) (by decide +kernel)
private theorem p2963 : Nat.Prime 2963 :=
  certified_prime (a:=2) (f:=[(2, 1), (1481, 1)]) (.cons p2 (.cons p1481 .nil)) (by decide +kernel)
private theorem p5927 : Nat.Prime 5927 :=
  certified_prime (a:=5) (f:=[(2, 1), (2963, 1)]) (.cons p2 (.cons p2963 .nil)) (by decide +kernel)
private theorem p348270521 : Nat.Prime 348270521 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (13, 1), (113, 1), (5927, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p113 (.cons p5927 .nil))))) (by decide +kernel)
private theorem row4664 : Covered 4664 4665 :=
  one (certified_pair (j:=4664) (d:=279) p348269963 p348270521 (by decide +kernel))
private theorem p348419347 : Nat.Prime 348419347 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (139, 1), (163, 1), (233, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p139 (.cons p163 (.cons p233 .nil)))))) (by decide +kernel)
private theorem p6569 : Nat.Prime 6569 :=
  certified_prime (a:=3) (f:=[(2, 3), (821, 1)]) (.cons p2 (.cons p821 .nil)) (by decide +kernel)
private theorem p348419761 : Nat.Prime 348419761 :=
  certified_prime (a:=29) (f:=[(2, 4), (3, 1), (5, 1), (13, 1), (17, 1), (6569, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p17 (.cons p6569 .nil)))))) (by decide +kernel)
private theorem row4665 : Covered 4665 4666 :=
  one (certified_pair (j:=4665) (d:=207) p348419347 p348419761 (by decide +kernel))
private theorem p2843 : Nat.Prime 2843 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (29, 1)]) (.cons p2 (.cons p7 (.cons p29 .nil))) (by decide +kernel)
private theorem p5573 : Nat.Prime 5573 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (199, 1)]) (.cons p2 (.cons p7 (.cons p199 .nil))) (by decide +kernel)
private theorem p348568859 : Nat.Prime 348568859 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (2843, 1), (5573, 1)]) (.cons p2 (.cons p11 (.cons p2843 (.cons p5573 .nil)))) (by decide +kernel)
private theorem p10892779 : Nat.Prime 10892779 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (359, 1), (389, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p359 (.cons p389 .nil))))) (by decide +kernel)
private theorem p43571117 : Nat.Prime 43571117 :=
  certified_prime (a:=2) (f:=[(2, 2), (10892779, 1)]) (.cons p2 (.cons p10892779 .nil)) (by decide +kernel)
private theorem p348568937 : Nat.Prime 348568937 :=
  certified_prime (a:=3) (f:=[(2, 3), (43571117, 1)]) (.cons p2 (.cons p43571117 .nil)) (by decide +kernel)
private theorem row4666 : Covered 4666 4667 :=
  one (certified_pair (j:=4666) (d:=39) p348568859 p348568937 (by decide +kernel))
private theorem p141181 : Nat.Prime 141181 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (13, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p181 .nil))))) (by decide +kernel)
private theorem p348717071 : Nat.Prime 348717071 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 1), (13, 1), (19, 1), (141181, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p19 (.cons p141181 .nil))))) (by decide +kernel)
private theorem p643 : Nat.Prime 643 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p107 .nil))) (by decide +kernel)
private theorem p2767 : Nat.Prime 2767 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (461, 1)]) (.cons p2 (.cons p3 (.cons p461 .nil))) (by decide +kernel)
private theorem p348719477 : Nat.Prime 348719477 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 2), (643, 1), (2767, 1)]) (.cons p2 (.cons p7 (.cons p643 (.cons p2767 .nil)))) (by decide +kernel)
private theorem row4667 : Covered 4667 4668 :=
  one (certified_pair (j:=4667) (d:=1203) p348717071 p348719477 (by decide +kernel))
private theorem p739 : Nat.Prime 739 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (41, 1)]) (.cons p2 (.cons p3 (.cons p41 .nil))) (by decide +kernel)
private theorem p348867121 : Nat.Prime 348867121 :=
  certified_prime (a:=17) (f:=[(2, 4), (3, 1), (5, 1), (7, 1), (281, 1), (739, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p281 (.cons p739 .nil)))))) (by decide +kernel)
private theorem p587 : Nat.Prime 587 :=
  certified_prime (a:=2) (f:=[(2, 1), (293, 1)]) (.cons p2 (.cons p293 .nil)) (by decide +kernel)
private theorem p5503 : Nat.Prime 5503 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p131 .nil)))) (by decide +kernel)
private theorem p6460523 : Nat.Prime 6460523 :=
  certified_prime (a:=2) (f:=[(2, 1), (587, 1), (5503, 1)]) (.cons p2 (.cons p587 (.cons p5503 .nil))) (by decide +kernel)
private theorem p348868243 : Nat.Prime 348868243 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (6460523, 1)]) (.cons p2 (.cons p3 (.cons p6460523 .nil))) (by decide +kernel)
private theorem row4668 : Covered 4668 4669 :=
  one (certified_pair (j:=4668) (d:=561) p348867121 p348868243 (by decide +kernel))
private theorem p2296163 : Nat.Prime 2296163 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (29, 1), (59, 1), (61, 1)]) (.cons p2 (.cons p11 (.cons p29 (.cons p59 (.cons p61 .nil))))) (by decide +kernel)
private theorem p349016777 : Nat.Prime 349016777 :=
  certified_prime (a:=3) (f:=[(2, 3), (19, 1), (2296163, 1)]) (.cons p2 (.cons p19 (.cons p2296163 .nil))) (by decide +kernel)
private theorem p144103 : Nat.Prime 144103 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (47, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p47 (.cons p73 .nil))))) (by decide +kernel)
private theorem p349017467 : Nat.Prime 349017467 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (173, 1), (144103, 1)]) (.cons p2 (.cons p7 (.cons p173 (.cons p144103 .nil)))) (by decide +kernel)
private theorem row4669 : Covered 4669 4670 :=
  one (certified_pair (j:=4669) (d:=345) p349016777 p349017467 (by decide +kernel))
private theorem p229 : Nat.Prime 229 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p19 .nil))) (by decide +kernel)
private theorem p6714739 : Nat.Prime 6714739 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 4), (181, 1), (229, 1)]) (.cons p2 (.cons p3 (.cons p181 (.cons p229 .nil)))) (by decide +kernel)
private theorem p349166429 : Nat.Prime 349166429 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (6714739, 1)]) (.cons p2 (.cons p13 (.cons p6714739 .nil))) (by decide +kernel)
private theorem p3169 : Nat.Prime 3169 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p349166759 : Nat.Prime 349166759 :=
  certified_prime (a:=7) (f:=[(2, 1), (89, 1), (619, 1), (3169, 1)]) (.cons p2 (.cons p89 (.cons p619 (.cons p3169 .nil)))) (by decide +kernel)
private theorem row4670 : Covered 4670 4671 :=
  one (certified_pair (j:=4670) (d:=165) p349166429 p349166759 (by decide +kernel))
private theorem p1063 : Nat.Prime 1063 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (59, 1)]) (.cons p2 (.cons p3 (.cons p59 .nil))) (by decide +kernel)
private theorem p4253 : Nat.Prime 4253 :=
  certified_prime (a:=2) (f:=[(2, 2), (1063, 1)]) (.cons p2 (.cons p1063 .nil)) (by decide +kernel)
private theorem p349315903 : Nat.Prime 349315903 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 5), (13, 2), (4253, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p4253 .nil)))) (by decide +kernel)
private theorem p1759 : Nat.Prime 1759 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (293, 1)]) (.cons p2 (.cons p3 (.cons p293 .nil))) (by decide +kernel)
private theorem p349316293 : Nat.Prime 349316293 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (19, 1), (67, 1), (1759, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 (.cons p67 (.cons p1759 .nil)))))) (by decide +kernel)
private theorem row4671 : Covered 4671 4672 :=
  one (certified_pair (j:=4671) (d:=195) p349315903 p349316293 (by decide +kernel))
private theorem p9883 : Nat.Prime 9883 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 4), (61, 1)]) (.cons p2 (.cons p3 (.cons p61 .nil))) (by decide +kernel)
private theorem p158129 : Nat.Prime 158129 :=
  certified_prime (a:=3) (f:=[(2, 4), (9883, 1)]) (.cons p2 (.cons p9883 .nil)) (by decide +kernel)
private theorem p349465091 : Nat.Prime 349465091 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (13, 1), (17, 1), (158129, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p17 (.cons p158129 .nil))))) (by decide +kernel)
private theorem p39857 : Nat.Prime 39857 :=
  certified_prime (a:=3) (f:=[(2, 4), (47, 1), (53, 1)]) (.cons p2 (.cons p47 (.cons p53 .nil))) (by decide +kernel)
private theorem p349466177 : Nat.Prime 349466177 :=
  certified_prime (a:=3) (f:=[(2, 6), (137, 1), (39857, 1)]) (.cons p2 (.cons p137 (.cons p39857 .nil))) (by decide +kernel)
private theorem row4672 : Covered 4672 4673 :=
  one (certified_pair (j:=4672) (d:=543) p349465091 p349466177 (by decide +kernel))
private theorem p532949 : Nat.Prime 532949 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (37, 1), (277, 1)]) (.cons p2 (.cons p13 (.cons p37 (.cons p277 .nil)))) (by decide +kernel)
private theorem p1065899 : Nat.Prime 1065899 :=
  certified_prime (a:=2) (f:=[(2, 1), (532949, 1)]) (.cons p2 (.cons p532949 .nil)) (by decide +kernel)
private theorem p2131799 : Nat.Prime 2131799 :=
  certified_prime (a:=13) (f:=[(2, 1), (1065899, 1)]) (.cons p2 (.cons p1065899 .nil)) (by decide +kernel)
private theorem p349615037 : Nat.Prime 349615037 :=
  certified_prime (a:=2) (f:=[(2, 2), (41, 1), (2131799, 1)]) (.cons p2 (.cons p41 (.cons p2131799 .nil))) (by decide +kernel)
private theorem p55849 : Nat.Prime 55849 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 1), (13, 1), (179, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p179 .nil)))) (by decide +kernel)
private theorem p558491 : Nat.Prime 558491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (55849, 1)]) (.cons p2 (.cons p5 (.cons p55849 .nil))) (by decide +kernel)
private theorem p349615367 : Nat.Prime 349615367 :=
  certified_prime (a:=5) (f:=[(2, 1), (313, 1), (558491, 1)]) (.cons p2 (.cons p313 (.cons p558491 .nil))) (by decide +kernel)
private theorem row4673 : Covered 4673 4674 :=
  one (certified_pair (j:=4673) (d:=165) p349615037 p349615367 (by decide +kernel))
private theorem p1619281 : Nat.Prime 1619281 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 2), (5, 1), (13, 1), (173, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p173 .nil))))) (by decide +kernel)
private theorem p349764697 : Nat.Prime 349764697 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (1619281, 1)]) (.cons p2 (.cons p3 (.cons p1619281 .nil))) (by decide +kernel)
private theorem p187441 : Nat.Prime 187441 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 1), (5, 1), (11, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p71 .nil))))) (by decide +kernel)
private theorem p349764907 : Nat.Prime 349764907 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (311, 1), (187441, 1)]) (.cons p2 (.cons p3 (.cons p311 (.cons p187441 .nil)))) (by decide +kernel)
private theorem row4674 : Covered 4674 4675 :=
  one (certified_pair (j:=4674) (d:=105) p349764697 p349764907 (by decide +kernel))
private theorem p337 : Nat.Prime 337 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p12979 : Nat.Prime 12979 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p103 .nil)))) (by decide +kernel)
private theorem p43739231 : Nat.Prime 43739231 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (337, 1), (12979, 1)]) (.cons p2 (.cons p5 (.cons p337 (.cons p12979 .nil)))) (by decide +kernel)
private theorem p349913849 : Nat.Prime 349913849 :=
  certified_prime (a:=3) (f:=[(2, 3), (43739231, 1)]) (.cons p2 (.cons p43739231 .nil)) (by decide +kernel)
private theorem p839 : Nat.Prime 839 :=
  certified_prime (a:=11) (f:=[(2, 1), (419, 1)]) (.cons p2 (.cons p419 .nil)) (by decide +kernel)
private theorem p1381 : Nat.Prime 1381 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 .nil)))) (by decide +kernel)
private theorem p349915019 : Nat.Prime 349915019 :=
  certified_prime (a:=2) (f:=[(2, 1), (151, 1), (839, 1), (1381, 1)]) (.cons p2 (.cons p151 (.cons p839 (.cons p1381 .nil)))) (by decide +kernel)
private theorem row4675 : Covered 4675 4676 :=
  one (certified_pair (j:=4675) (d:=585) p349913849 p349915019 (by decide +kernel))
private theorem p433 : Nat.Prime 433 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 3)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p350064047 : Nat.Prime 350064047 :=
  certified_prime (a:=5) (f:=[(2, 1), (29, 1), (53, 1), (263, 1), (433, 1)]) (.cons p2 (.cons p29 (.cons p53 (.cons p263 (.cons p433 .nil))))) (by decide +kernel)
private theorem p5021 : Nat.Prime 5021 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (251, 1)]) (.cons p2 (.cons p5 (.cons p251 .nil))) (by decide +kernel)
private theorem p12502291 : Nat.Prime 12502291 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (83, 1), (5021, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p83 (.cons p5021 .nil))))) (by decide +kernel)
private theorem p350064149 : Nat.Prime 350064149 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (12502291, 1)]) (.cons p2 (.cons p7 (.cons p12502291 .nil))) (by decide +kernel)
private theorem row4676 : Covered 4676 4677 :=
  one (certified_pair (j:=4676) (d:=51) p350064047 p350064149 (by decide +kernel))
private theorem p947 : Nat.Prime 947 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (43, 1)]) (.cons p2 (.cons p11 (.cons p43 .nil))) (by decide +kernel)
private theorem p17047 : Nat.Prime 17047 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (947, 1)]) (.cons p2 (.cons p3 (.cons p947 .nil))) (by decide +kernel)
private theorem p350213569 : Nat.Prime 350213569 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 1), (107, 1), (17047, 1)]) (.cons p2 (.cons p3 (.cons p107 (.cons p17047 .nil)))) (by decide +kernel)
private theorem p761 : Nat.Prime 761 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (19, 1)]) (.cons p2 (.cons p5 (.cons p19 .nil))) (by decide +kernel)
private theorem p9133 : Nat.Prime 9133 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (761, 1)]) (.cons p2 (.cons p3 (.cons p761 .nil))) (by decide +kernel)
private theorem p350214019 : Nat.Prime 350214019 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (83, 1), (9133, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p83 (.cons p9133 .nil)))))) (by decide +kernel)
private theorem row4677 : Covered 4677 4678 :=
  one (certified_pair (j:=4677) (d:=225) p350213569 p350214019 (by decide +kernel))
private theorem p4201 : Nat.Prime 4201 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (5, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p35036341 : Nat.Prime 35036341 :=
  certified_prime (a:=31) (f:=[(2, 2), (3, 1), (5, 1), (139, 1), (4201, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p139 (.cons p4201 .nil))))) (by decide +kernel)
private theorem p350363411 : Nat.Prime 350363411 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (35036341, 1)]) (.cons p2 (.cons p5 (.cons p35036341 .nil))) (by decide +kernel)
private theorem p577 : Nat.Prime 577 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 2)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p37951 : Nat.Prime 37951 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (11, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p23 .nil))))) (by decide +kernel)
private theorem p350363633 : Nat.Prime 350363633 :=
  certified_prime (a:=3) (f:=[(2, 4), (577, 1), (37951, 1)]) (.cons p2 (.cons p577 (.cons p37951 .nil))) (by decide +kernel)
private theorem row4678 : Covered 4678 4679 :=
  one (certified_pair (j:=4678) (d:=111) p350363411 p350363633 (by decide +kernel))
private theorem p223 : Nat.Prime 223 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p37 .nil))) (by decide +kernel)
private theorem p2339 : Nat.Prime 2339 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (167, 1)]) (.cons p2 (.cons p7 (.cons p167 .nil))) (by decide +kernel)
private theorem p12518329 : Nat.Prime 12518329 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (223, 1), (2339, 1)]) (.cons p2 (.cons p3 (.cons p223 (.cons p2339 .nil)))) (by decide +kernel)
private theorem p350513213 : Nat.Prime 350513213 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (12518329, 1)]) (.cons p2 (.cons p7 (.cons p12518329 .nil))) (by decide +kernel)
private theorem p637297 : Nat.Prime 637297 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (11, 1), (17, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 (.cons p71 .nil))))) (by decide +kernel)
private theorem p350513351 : Nat.Prime 350513351 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 2), (11, 1), (637297, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p637297 .nil)))) (by decide +kernel)
private theorem row4679 : Covered 4679 4680 :=
  one (certified_pair (j:=4679) (d:=69) p350513213 p350513351 (by decide +kernel))
private theorem p4003 : Nat.Prime 4003 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p29 .nil)))) (by decide +kernel)
private theorem p2922191 : Nat.Prime 2922191 :=
  certified_prime (a:=23) (f:=[(2, 1), (5, 1), (73, 1), (4003, 1)]) (.cons p2 (.cons p5 (.cons p73 (.cons p4003 .nil)))) (by decide +kernel)
private theorem p5844383 : Nat.Prime 5844383 :=
  certified_prime (a:=5) (f:=[(2, 1), (2922191, 1)]) (.cons p2 (.cons p2922191 .nil)) (by decide +kernel)
private theorem p350662981 : Nat.Prime 350662981 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (5844383, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p5844383 .nil)))) (by decide +kernel)
private theorem p2783041 : Nat.Prime 2783041 :=
  certified_prime (a:=17) (f:=[(2, 6), (3, 1), (5, 1), (13, 1), (223, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p223 .nil))))) (by decide +kernel)
private theorem p350663167 : Nat.Prime 350663167 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (2783041, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p2783041 .nil)))) (by decide +kernel)
private theorem row4680 : Covered 4680 4681 :=
  one (certified_pair (j:=4680) (d:=93) p350662981 p350663167 (by decide +kernel))
private theorem p937 : Nat.Prime 937 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p9371 : Nat.Prime 9371 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (937, 1)]) (.cons p2 (.cons p5 (.cons p937 .nil))) (by decide +kernel)
private theorem p350812757 : Nat.Prime 350812757 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 2), (191, 1), (9371, 1)]) (.cons p2 (.cons p7 (.cons p191 (.cons p9371 .nil)))) (by decide +kernel)
private theorem p157 : Nat.Prime 157 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p32971 : Nat.Prime 32971 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (157, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p157 .nil))))) (by decide +kernel)
private theorem p329711 : Nat.Prime 329711 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (32971, 1)]) (.cons p2 (.cons p5 (.cons p32971 .nil))) (by decide +kernel)
private theorem p659423 : Nat.Prime 659423 :=
  certified_prime (a:=5) (f:=[(2, 1), (329711, 1)]) (.cons p2 (.cons p329711 .nil)) (by decide +kernel)
private theorem p175406519 : Nat.Prime 175406519 :=
  certified_prime (a:=13) (f:=[(2, 1), (7, 1), (19, 1), (659423, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p659423 .nil)))) (by decide +kernel)
private theorem p350813039 : Nat.Prime 350813039 :=
  certified_prime (a:=11) (f:=[(2, 1), (175406519, 1)]) (.cons p2 (.cons p175406519 .nil)) (by decide +kernel)
private theorem row4681 : Covered 4681 4682 :=
  one (certified_pair (j:=4681) (d:=141) p350812757 p350813039 (by decide +kernel))
private theorem p7603 : Nat.Prime 7603 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p181 .nil)))) (by decide +kernel)
private theorem p76031 : Nat.Prime 76031 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7603, 1)]) (.cons p2 (.cons p5 (.cons p7603 .nil))) (by decide +kernel)
private theorem p152063 : Nat.Prime 152063 :=
  certified_prime (a:=5) (f:=[(2, 1), (76031, 1)]) (.cons p2 (.cons p76031 .nil)) (by decide +kernel)
private theorem p304127 : Nat.Prime 304127 :=
  certified_prime (a:=5) (f:=[(2, 1), (152063, 1)]) (.cons p2 (.cons p152063 .nil)) (by decide +kernel)
private theorem p350962559 : Nat.Prime 350962559 :=
  certified_prime (a:=17) (f:=[(2, 1), (577, 1), (304127, 1)]) (.cons p2 (.cons p577 (.cons p304127 .nil))) (by decide +kernel)
private theorem p1471 : Nat.Prime 1471 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (7, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p8521 : Nat.Prime 8521 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p71 .nil)))) (by decide +kernel)
private theorem p350962949 : Nat.Prime 350962949 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (1471, 1), (8521, 1)]) (.cons p2 (.cons p7 (.cons p1471 (.cons p8521 .nil)))) (by decide +kernel)
private theorem row4682 : Covered 4682 4683 :=
  one (certified_pair (j:=4682) (d:=195) p350962559 p350962949 (by decide +kernel))
private theorem p691 : Nat.Prime 691 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 .nil)))) (by decide +kernel)
private theorem p7057 : Nat.Prime 7057 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (7, 2)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p28229 : Nat.Prime 28229 :=
  certified_prime (a:=2) (f:=[(2, 2), (7057, 1)]) (.cons p2 (.cons p7057 .nil)) (by decide +kernel)
private theorem p351112303 : Nat.Prime 351112303 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (691, 1), (28229, 1)]) (.cons p2 (.cons p3 (.cons p691 (.cons p28229 .nil)))) (by decide +kernel)
private theorem p1451 : Nat.Prime 1451 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (29, 1)]) (.cons p2 (.cons p5 (.cons p29 .nil))) (by decide +kernel)
private theorem p351112981 : Nat.Prime 351112981 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (37, 1), (109, 1), (1451, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 (.cons p109 (.cons p1451 .nil)))))) (by decide +kernel)
private theorem row4683 : Covered 4683 4684 :=
  one (certified_pair (j:=4683) (d:=339) p351112303 p351112981 (by decide +kernel))
private theorem p4691 : Nat.Prime 4691 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (67, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p67 .nil)))) (by decide +kernel)
private theorem p6755041 : Nat.Prime 6755041 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 2), (5, 1), (4691, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p4691 .nil)))) (by decide +kernel)
private theorem p351262133 : Nat.Prime 351262133 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (6755041, 1)]) (.cons p2 (.cons p13 (.cons p6755041 .nil))) (by decide +kernel)
private theorem p1117 : Nat.Prime 1117 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p351262991 : Nat.Prime 351262991 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (13, 1), (41, 1), (59, 1), (1117, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p41 (.cons p59 (.cons p1117 .nil)))))) (by decide +kernel)
private theorem row4684 : Covered 4684 4685 :=
  one (certified_pair (j:=4684) (d:=429) p351262133 p351262991 (by decide +kernel))
private theorem p5441 : Nat.Prime 5441 :=
  certified_prime (a:=3) (f:=[(2, 6), (5, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p17 .nil))) (by decide +kernel)
private theorem p351412427 : Nat.Prime 351412427 :=
  certified_prime (a:=2) (f:=[(2, 1), (43, 1), (751, 1), (5441, 1)]) (.cons p2 (.cons p43 (.cons p751 (.cons p5441 .nil)))) (by decide +kernel)
private theorem p1201 : Nat.Prime 1201 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p351412601 : Nat.Prime 351412601 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (7, 1), (11, 1), (19, 1), (1201, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p19 (.cons p1201 .nil)))))) (by decide +kernel)
private theorem row4685 : Covered 4685 4686 :=
  one (certified_pair (j:=4685) (d:=87) p351412427 p351412601 (by decide +kernel))
private theorem p68053 : Nat.Prime 68053 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (53, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p107 .nil)))) (by decide +kernel)
private theorem p351561799 : Nat.Prime 351561799 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (41, 1), (68053, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p41 (.cons p68053 .nil))))) (by decide +kernel)
private theorem p991 : Nat.Prime 991 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p351563197 : Nat.Prime 351563197 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (17, 1), (37, 1), (47, 1), (991, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p37 (.cons p47 (.cons p991 .nil)))))) (by decide +kernel)
private theorem row4686 : Covered 4686 4687 :=
  one (certified_pair (j:=4686) (d:=699) p351561799 p351563197 (by decide +kernel))
private theorem p379 : Nat.Prime 379 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p22741 : Nat.Prime 22741 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (5, 1), (379, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p379 .nil)))) (by decide +kernel)
private theorem p351712307 : Nat.Prime 351712307 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (19, 1), (37, 1), (22741, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p37 (.cons p22741 .nil))))) (by decide +kernel)
private theorem p549551 : Nat.Prime 549551 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (29, 1), (379, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p379 .nil)))) (by decide +kernel)
private theorem p4396409 : Nat.Prime 4396409 :=
  certified_prime (a:=3) (f:=[(2, 3), (549551, 1)]) (.cons p2 (.cons p549551 .nil)) (by decide +kernel)
private theorem p351712721 : Nat.Prime 351712721 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (4396409, 1)]) (.cons p2 (.cons p5 (.cons p4396409 .nil))) (by decide +kernel)
private theorem row4687 : Covered 4687 4688 :=
  one (certified_pair (j:=4687) (d:=207) p351712307 p351712721 (by decide +kernel))
private theorem p613 : Nat.Prime 613 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p351862001 : Nat.Prime 351862001 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 3), (7, 1), (41, 1), (613, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p41 (.cons p613 .nil))))) (by decide +kernel)
private theorem p21863 : Nat.Prime 21863 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (643, 1)]) (.cons p2 (.cons p17 (.cons p643 .nil))) (by decide +kernel)
private theorem p351863123 : Nat.Prime 351863123 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (619, 1), (21863, 1)]) (.cons p2 (.cons p13 (.cons p619 (.cons p21863 .nil)))) (by decide +kernel)
private theorem row4688 : Covered 4688 4689 :=
  one (certified_pair (j:=4688) (d:=561) p351862001 p351863123 (by decide +kernel))
private theorem p457 : Nat.Prime 457 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p19 .nil))) (by decide +kernel)
private theorem p1783 : Nat.Prime 1783 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 4), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p64189 : Nat.Prime 64189 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (1783, 1)]) (.cons p2 (.cons p3 (.cons p1783 .nil))) (by decide +kernel)
private theorem p352012477 : Nat.Prime 352012477 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (457, 1), (64189, 1)]) (.cons p2 (.cons p3 (.cons p457 (.cons p64189 .nil)))) (by decide +kernel)
private theorem p20161 : Nat.Prime 20161 :=
  certified_prime (a:=13) (f:=[(2, 6), (3, 2), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p201611 : Nat.Prime 201611 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (20161, 1)]) (.cons p2 (.cons p5 (.cons p20161 .nil))) (by decide +kernel)
private theorem p352012807 : Nat.Prime 352012807 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (97, 1), (201611, 1)]) (.cons p2 (.cons p3 (.cons p97 (.cons p201611 .nil)))) (by decide +kernel)
private theorem row4689 : Covered 4689 4690 :=
  one (certified_pair (j:=4689) (d:=165) p352012477 p352012807 (by decide +kernel))
private theorem p53569 : Nat.Prime 53569 :=
  certified_prime (a:=19) (f:=[(2, 6), (3, 3), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p352162607 : Nat.Prime 352162607 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (173, 1), (53569, 1)]) (.cons p2 (.cons p19 (.cons p173 (.cons p53569 .nil)))) (by decide +kernel)
private theorem p5393 : Nat.Prime 5393 :=
  certified_prime (a:=3) (f:=[(2, 4), (337, 1)]) (.cons p2 (.cons p337 .nil)) (by decide +kernel)
private theorem p352162901 : Nat.Prime 352162901 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (653, 1), (5393, 1)]) (.cons p2 (.cons p5 (.cons p653 (.cons p5393 .nil)))) (by decide +kernel)
private theorem row4690 : Covered 4690 4691 :=
  one (certified_pair (j:=4690) (d:=147) p352162607 p352162901 (by decide +kernel))
private theorem p6211 : Nat.Prime 6211 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (5, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 .nil)))) (by decide +kernel)
private theorem p6074359 : Nat.Prime 6074359 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (163, 1), (6211, 1)]) (.cons p2 (.cons p3 (.cons p163 (.cons p6211 .nil)))) (by decide +kernel)
private theorem p352312823 : Nat.Prime 352312823 :=
  certified_prime (a:=5) (f:=[(2, 1), (29, 1), (6074359, 1)]) (.cons p2 (.cons p29 (.cons p6074359 .nil))) (by decide +kernel)
private theorem p3217 : Nat.Prime 3217 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p67 .nil))) (by decide +kernel)
private theorem p352312973 : Nat.Prime 352312973 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (19, 1), (131, 1), (3217, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p131 (.cons p3217 .nil))))) (by decide +kernel)
private theorem row4691 : Covered 4691 4692 :=
  one (certified_pair (j:=4691) (d:=75) p352312823 p352312973 (by decide +kernel))
private theorem p12451 : Nat.Prime 12451 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (83, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p83 .nil)))) (by decide +kernel)
private theorem p352462909 : Nat.Prime 352462909 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (337, 1), (12451, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p337 (.cons p12451 .nil))))) (by decide +kernel)
private theorem p953 : Nat.Prime 953 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (17, 1)]) (.cons p2 (.cons p7 (.cons p17 .nil))) (by decide +kernel)
private theorem p352463239 : Nat.Prime 352463239 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 5), (761, 1), (953, 1)]) (.cons p2 (.cons p3 (.cons p761 (.cons p953 .nil)))) (by decide +kernel)
private theorem row4692 : Covered 4692 4693 :=
  one (certified_pair (j:=4692) (d:=165) p352462909 p352463239 (by decide +kernel))
private theorem p331 : Nat.Prime 331 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p1987 : Nat.Prime 1987 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (331, 1)]) (.cons p2 (.cons p3 (.cons p331 .nil))) (by decide +kernel)
private theorem p352613021 : Nat.Prime 352613021 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (19, 1), (467, 1), (1987, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p467 (.cons p1987 .nil))))) (by decide +kernel)
private theorem p8353 : Nat.Prime 8353 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 2), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p21107 : Nat.Prime 21107 :=
  certified_prime (a:=2) (f:=[(2, 1), (61, 1), (173, 1)]) (.cons p2 (.cons p61 (.cons p173 .nil))) (by decide +kernel)
private theorem p352613543 : Nat.Prime 352613543 :=
  certified_prime (a:=5) (f:=[(2, 1), (8353, 1), (21107, 1)]) (.cons p2 (.cons p8353 (.cons p21107 .nil))) (by decide +kernel)
private theorem row4693 : Covered 4693 4694 :=
  one (certified_pair (j:=4693) (d:=261) p352613021 p352613543 (by decide +kernel))
private theorem p8221 : Nat.Prime 8221 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p137 .nil)))) (by decide +kernel)
private theorem p352763111 : Nat.Prime 352763111 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (613, 1), (8221, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p613 (.cons p8221 .nil))))) (by decide +kernel)
private theorem p352763933 : Nat.Prime 352763933 :=
  certified_prime (a:=2) (f:=[(2, 2), (181, 1), (277, 1), (1759, 1)]) (.cons p2 (.cons p181 (.cons p277 (.cons p1759 .nil)))) (by decide +kernel)
private theorem row4694 : Covered 4694 4695 :=
  one (certified_pair (j:=4694) (d:=411) p352763111 p352763933 (by decide +kernel))
private theorem p352913401 : Nat.Prime 352913401 :=
  certified_prime (a:=34) (f:=[(2, 3), (3, 2), (5, 2), (7, 1), (37, 1), (757, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p37 (.cons p757 .nil)))))) (by decide +kernel)
private theorem p10453 : Nat.Prime 10453 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (13, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p67 .nil)))) (by decide +kernel)
private theorem p352914187 : Nat.Prime 352914187 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (17, 1), (331, 1), (10453, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p331 (.cons p10453 .nil))))) (by decide +kernel)
private theorem row4695 : Covered 4695 4696 :=
  one (certified_pair (j:=4695) (d:=393) p352913401 p352914187 (by decide +kernel))
private theorem p42071 : Nat.Prime 42071 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (601, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p601 .nil)))) (by decide +kernel)
private theorem p84143 : Nat.Prime 84143 :=
  certified_prime (a:=5) (f:=[(2, 1), (42071, 1)]) (.cons p2 (.cons p42071 .nil)) (by decide +kernel)
private theorem p353064029 : Nat.Prime 353064029 :=
  certified_prime (a:=2) (f:=[(2, 2), (1049, 1), (84143, 1)]) (.cons p2 (.cons p1049 (.cons p84143 .nil))) (by decide +kernel)
private theorem p811 : Nat.Prime 811 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p1939913 : Nat.Prime 1939913 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (23, 1), (811, 1)]) (.cons p2 (.cons p13 (.cons p23 (.cons p811 .nil)))) (by decide +kernel)
private theorem p353064167 : Nat.Prime 353064167 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (13, 1), (1939913, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p1939913 .nil)))) (by decide +kernel)
private theorem row4696 : Covered 4696 4697 :=
  one (certified_pair (j:=4696) (d:=69) p353064029 p353064167 (by decide +kernel))
private theorem p120551 : Nat.Prime 120551 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (2411, 1)]) (.cons p2 (.cons p5 (.cons p2411 .nil))) (by decide +kernel)
private theorem p353214431 : Nat.Prime 353214431 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (293, 1), (120551, 1)]) (.cons p2 (.cons p5 (.cons p293 (.cons p120551 .nil)))) (by decide +kernel)
private theorem p353214437 : Nat.Prime 353214437 :=
  certified_prime (a:=2) (f:=[(2, 2), (9397, 2)]) (.cons p2 (.cons p9397 .nil)) (by decide +kernel)
private theorem row4697 : Covered 4697 4698 :=
  one (certified_pair (j:=4697) (d:=3) p353214431 p353214437 (by decide +kernel))
private theorem p349 : Nat.Prime 349 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p157051 : Nat.Prime 157051 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 2), (349, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p349 .nil)))) (by decide +kernel)
private theorem p353364751 : Nat.Prime 353364751 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 2), (5, 3), (157051, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p157051 .nil)))) (by decide +kernel)
private theorem p162691 : Nat.Prime 162691 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (17, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p17 (.cons p29 .nil)))))) (by decide +kernel)
private theorem p353364853 : Nat.Prime 353364853 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (181, 1), (162691, 1)]) (.cons p2 (.cons p3 (.cons p181 (.cons p162691 .nil)))) (by decide +kernel)
private theorem row4698 : Covered 4698 4699 :=
  one (certified_pair (j:=4698) (d:=51) p353364751 p353364853 (by decide +kernel))
private theorem p17675759 : Nat.Prime 17675759 :=
  certified_prime (a:=23) (f:=[(2, 1), (107, 1), (151, 1), (547, 1)]) (.cons p2 (.cons p107 (.cons p151 (.cons p547 .nil)))) (by decide +kernel)
private theorem p353515181 : Nat.Prime 353515181 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (17675759, 1)]) (.cons p2 (.cons p5 (.cons p17675759 .nil))) (by decide +kernel)
private theorem p907 : Nat.Prime 907 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p151 .nil))) (by decide +kernel)
private theorem p152377 : Nat.Prime 152377 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (7, 1), (907, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p907 .nil)))) (by decide +kernel)
private theorem p609509 : Nat.Prime 609509 :=
  certified_prime (a:=2) (f:=[(2, 2), (152377, 1)]) (.cons p2 (.cons p152377 .nil)) (by decide +kernel)
private theorem p176757611 : Nat.Prime 176757611 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (29, 1), (609509, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p609509 .nil)))) (by decide +kernel)
private theorem p353515223 : Nat.Prime 353515223 :=
  certified_prime (a:=5) (f:=[(2, 1), (176757611, 1)]) (.cons p2 (.cons p176757611 .nil)) (by decide +kernel)
private theorem row4699 : Covered 4699 4700 :=
  one (certified_pair (j:=4699) (d:=21) p353515181 p353515223 (by decide +kernel))
private theorem p2399 : Nat.Prime 2399 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 1), (109, 1)]) (.cons p2 (.cons p11 (.cons p109 .nil))) (by decide +kernel)
private theorem p353665379 : Nat.Prime 353665379 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (2399, 1), (6701, 1)]) (.cons p2 (.cons p11 (.cons p2399 (.cons p6701 .nil)))) (by decide +kernel)
private theorem p178259 : Nat.Prime 178259 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (4691, 1)]) (.cons p2 (.cons p19 (.cons p4691 .nil))) (by decide +kernel)
private theorem p11052059 : Nat.Prime 11052059 :=
  certified_prime (a:=2) (f:=[(2, 1), (31, 1), (178259, 1)]) (.cons p2 (.cons p31 (.cons p178259 .nil))) (by decide +kernel)
private theorem p353665889 : Nat.Prime 353665889 :=
  certified_prime (a:=3) (f:=[(2, 5), (11052059, 1)]) (.cons p2 (.cons p11052059 .nil)) (by decide +kernel)
private theorem row4700 : Covered 4700 4701 :=
  one (certified_pair (j:=4700) (d:=255) p353665379 p353665889 (by decide +kernel))
private theorem p395767 : Nat.Prime 395767 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (7, 1), (349, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p349 .nil)))) (by decide +kernel)
private theorem p353815699 : Nat.Prime 353815699 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (149, 1), (395767, 1)]) (.cons p2 (.cons p3 (.cons p149 (.cons p395767 .nil)))) (by decide +kernel)
private theorem p503 : Nat.Prime 503 :=
  certified_prime (a:=5) (f:=[(2, 1), (251, 1)]) (.cons p2 (.cons p251 .nil)) (by decide +kernel)
private theorem p6037 : Nat.Prime 6037 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (503, 1)]) (.cons p2 (.cons p3 (.cons p503 .nil))) (by decide +kernel)
private theorem p353816497 : Nat.Prime 353816497 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (11, 1), (37, 1), (6037, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p37 (.cons p6037 .nil))))) (by decide +kernel)
private theorem row4701 : Covered 4701 4702 :=
  one (certified_pair (j:=4701) (d:=399) p353815699 p353816497 (by decide +kernel))
private theorem p574621 : Nat.Prime 574621 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (5, 1), (61, 1), (157, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p61 (.cons p157 .nil))))) (by decide +kernel)
private theorem p12641663 : Nat.Prime 12641663 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 1), (574621, 1)]) (.cons p2 (.cons p11 (.cons p574621 .nil))) (by decide +kernel)
private theorem p176983283 : Nat.Prime 176983283 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (12641663, 1)]) (.cons p2 (.cons p7 (.cons p12641663 .nil))) (by decide +kernel)
private theorem p353966567 : Nat.Prime 353966567 :=
  certified_prime (a:=5) (f:=[(2, 1), (176983283, 1)]) (.cons p2 (.cons p176983283 .nil)) (by decide +kernel)
private theorem p25033 : Nat.Prime 25033 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (7, 1), (149, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p149 .nil)))) (by decide +kernel)
private theorem p353966621 : Nat.Prime 353966621 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (101, 1), (25033, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p101 (.cons p25033 .nil))))) (by decide +kernel)
private theorem row4702 : Covered 4702 4703 :=
  one (certified_pair (j:=4702) (d:=27) p353966567 p353966621 (by decide +kernel))
private theorem p1699 : Nat.Prime 1699 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (283, 1)]) (.cons p2 (.cons p3 (.cons p283 .nil))) (by decide +kernel)
private theorem p20389 : Nat.Prime 20389 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (1699, 1)]) (.cons p2 (.cons p3 (.cons p1699 .nil))) (by decide +kernel)
private theorem p354116153 : Nat.Prime 354116153 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (167, 1), (20389, 1)]) (.cons p2 (.cons p13 (.cons p167 (.cons p20389 .nil)))) (by decide +kernel)
private theorem p941 : Nat.Prime 941 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (47, 1)]) (.cons p2 (.cons p5 (.cons p47 .nil))) (by decide +kernel)
private theorem p368873 : Nat.Prime 368873 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 2), (941, 1)]) (.cons p2 (.cons p7 (.cons p941 .nil))) (by decide +kernel)
private theorem p35411809 : Nat.Prime 35411809 :=
  certified_prime (a:=14) (f:=[(2, 5), (3, 1), (368873, 1)]) (.cons p2 (.cons p3 (.cons p368873 .nil))) (by decide +kernel)
private theorem p354118091 : Nat.Prime 354118091 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (35411809, 1)]) (.cons p2 (.cons p5 (.cons p35411809 .nil))) (by decide +kernel)
private theorem row4703 : Covered 4703 4704 :=
  one (certified_pair (j:=4703) (d:=969) p354116153 p354118091 (by decide +kernel))
private theorem p84349 : Nat.Prime 84349 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (11, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p71 .nil)))) (by decide +kernel)
private theorem p337397 : Nat.Prime 337397 :=
  certified_prime (a:=2) (f:=[(2, 2), (84349, 1)]) (.cons p2 (.cons p84349 .nil)) (by decide +kernel)
private theorem p354266851 : Nat.Prime 354266851 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 2), (7, 1), (337397, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p337397 .nil))))) (by decide +kernel)
private theorem p31541 : Nat.Prime 31541 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (19, 1), (83, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p83 .nil)))) (by decide +kernel)
private theorem p354268513 : Nat.Prime 354268513 :=
  certified_prime (a:=15) (f:=[(2, 5), (3, 3), (13, 1), (31541, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p31541 .nil)))) (by decide +kernel)
private theorem row4704 : Covered 4704 4705 :=
  one (certified_pair (j:=4704) (d:=831) p354266851 p354268513 (by decide +kernel))
private theorem p3793 : Nat.Prime 3793 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p79 .nil))) (by decide +kernel)
private theorem p2427521 : Nat.Prime 2427521 :=
  certified_prime (a:=3) (f:=[(2, 7), (5, 1), (3793, 1)]) (.cons p2 (.cons p5 (.cons p3793 .nil))) (by decide +kernel)
private theorem p354418067 : Nat.Prime 354418067 :=
  certified_prime (a:=2) (f:=[(2, 1), (73, 1), (2427521, 1)]) (.cons p2 (.cons p73 (.cons p2427521 .nil))) (by decide +kernel)
private theorem p170393 : Nat.Prime 170393 :=
  certified_prime (a:=3) (f:=[(2, 3), (19, 2), (59, 1)]) (.cons p2 (.cons p19 (.cons p59 .nil))) (by decide +kernel)
private theorem p340787 : Nat.Prime 340787 :=
  certified_prime (a:=2) (f:=[(2, 1), (170393, 1)]) (.cons p2 (.cons p170393 .nil)) (by decide +kernel)
private theorem p354418481 : Nat.Prime 354418481 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (13, 1), (340787, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p340787 .nil)))) (by decide +kernel)
private theorem row4705 : Covered 4705 4706 :=
  one (certified_pair (j:=4705) (d:=207) p354418067 p354418481 (by decide +kernel))
private theorem p3209 : Nat.Prime 3209 :=
  certified_prime (a:=3) (f:=[(2, 3), (401, 1)]) (.cons p2 (.cons p401 .nil)) (by decide +kernel)
private theorem p354568829 : Nat.Prime 354568829 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 1), (1201, 1), (3209, 1)]) (.cons p2 (.cons p23 (.cons p1201 (.cons p3209 .nil)))) (by decide +kernel)
private theorem p7433 : Nat.Prime 7433 :=
  certified_prime (a:=3) (f:=[(2, 3), (929, 1)]) (.cons p2 (.cons p929 .nil)) (by decide +kernel)
private theorem p354568967 : Nat.Prime 354568967 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (23, 1), (61, 1), (7433, 1)]) (.cons p2 (.cons p17 (.cons p23 (.cons p61 (.cons p7433 .nil))))) (by decide +kernel)
private theorem row4706 : Covered 4706 4707 :=
  one (certified_pair (j:=4706) (d:=69) p354568829 p354568967 (by decide +kernel))
private theorem p1571 : Nat.Prime 1571 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (157, 1)]) (.cons p2 (.cons p5 (.cons p157 .nil))) (by decide +kernel)
private theorem p1206529 : Nat.Prime 1206529 :=
  certified_prime (a:=17) (f:=[(2, 8), (3, 1), (1571, 1)]) (.cons p2 (.cons p3 (.cons p1571 .nil))) (by decide +kernel)
private theorem p354719527 : Nat.Prime 354719527 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 2), (1206529, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1206529 .nil)))) (by decide +kernel)
private theorem p5911993 : Nat.Prime 5911993 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (157, 1), (523, 1)]) (.cons p2 (.cons p3 (.cons p157 (.cons p523 .nil)))) (by decide +kernel)
private theorem p354719581 : Nat.Prime 354719581 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (5911993, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p5911993 .nil)))) (by decide +kernel)
private theorem row4707 : Covered 4707 4708 :=
  one (certified_pair (j:=4707) (d:=27) p354719527 p354719581 (by decide +kernel))
private theorem p1307 : Nat.Prime 1307 :=
  certified_prime (a:=2) (f:=[(2, 1), (653, 1)]) (.cons p2 (.cons p653 .nil)) (by decide +kernel)
private theorem p10457 : Nat.Prime 10457 :=
  certified_prime (a:=3) (f:=[(2, 3), (1307, 1)]) (.cons p2 (.cons p1307 .nil)) (by decide +kernel)
private theorem p250969 : Nat.Prime 250969 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (10457, 1)]) (.cons p2 (.cons p3 (.cons p10457 .nil))) (by decide +kernel)
private theorem p354870167 : Nat.Prime 354870167 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (101, 1), (250969, 1)]) (.cons p2 (.cons p7 (.cons p101 (.cons p250969 .nil)))) (by decide +kernel)
private theorem p7753 : Nat.Prime 7753 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (17, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p19 .nil)))) (by decide +kernel)
private theorem p1907 : Nat.Prime 1907 :=
  certified_prime (a:=2) (f:=[(2, 1), (953, 1)]) (.cons p2 (.cons p953 .nil)) (by decide +kernel)
private theorem p11443 : Nat.Prime 11443 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1907, 1)]) (.cons p2 (.cons p3 (.cons p1907 .nil))) (by decide +kernel)
private theorem p354870317 : Nat.Prime 354870317 :=
  certified_prime (a:=2) (f:=[(2, 2), (7753, 1), (11443, 1)]) (.cons p2 (.cons p7753 (.cons p11443 .nil))) (by decide +kernel)
private theorem row4708 : Covered 4708 4709 :=
  one (certified_pair (j:=4708) (d:=75) p354870167 p354870317 (by decide +kernel))
private theorem p355020557 : Nat.Prime 355020557 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (31, 1), (43, 1), (6053, 1)]) (.cons p2 (.cons p11 (.cons p31 (.cons p43 (.cons p6053 .nil))))) (by decide +kernel)
private theorem p32059 : Nat.Prime 32059 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (13, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p137 .nil)))) (by decide +kernel)
private theorem p355021367 : Nat.Prime 355021367 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 2), (113, 1), (32059, 1)]) (.cons p2 (.cons p7 (.cons p113 (.cons p32059 .nil)))) (by decide +kernel)
private theorem row4709 : Covered 4709 4710 :=
  one (certified_pair (j:=4709) (d:=405) p355020557 p355021367 (by decide +kernel))
private theorem p353 : Nat.Prime 353 :=
  certified_prime (a:=3) (f:=[(2, 5), (11, 1)]) (.cons p2 (.cons p11 .nil)) (by decide +kernel)
private theorem p355171657 : Nat.Prime 355171657 :=
  certified_prime (a:=15) (f:=[(2, 3), (3, 1), (7, 1), (53, 1), (113, 1), (353, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p53 (.cons p113 (.cons p353 .nil)))))) (by decide +kernel)
private theorem p6577 : Nat.Prime 6577 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p137 .nil))) (by decide +kernel)
private theorem p26309 : Nat.Prime 26309 :=
  certified_prime (a:=2) (f:=[(2, 2), (6577, 1)]) (.cons p2 (.cons p6577 .nil)) (by decide +kernel)
private theorem p1315451 : Nat.Prime 1315451 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (26309, 1)]) (.cons p2 (.cons p5 (.cons p26309 .nil))) (by decide +kernel)
private theorem p355171771 : Nat.Prime 355171771 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (5, 1), (1315451, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1315451 .nil)))) (by decide +kernel)
private theorem row4710 : Covered 4710 4711 :=
  one (certified_pair (j:=4710) (d:=57) p355171657 p355171771 (by decide +kernel))
private theorem p516457 : Nat.Prime 516457 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 4), (797, 1)]) (.cons p2 (.cons p3 (.cons p797 .nil))) (by decide +kernel)
private theorem p355322417 : Nat.Prime 355322417 :=
  certified_prime (a:=3) (f:=[(2, 4), (43, 1), (516457, 1)]) (.cons p2 (.cons p43 (.cons p516457 .nil))) (by decide +kernel)
private theorem p3416563 : Nat.Prime 3416563 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (347, 1), (547, 1)]) (.cons p2 (.cons p3 (.cons p347 (.cons p547 .nil)))) (by decide +kernel)
private theorem p13666253 : Nat.Prime 13666253 :=
  certified_prime (a:=2) (f:=[(2, 2), (3416563, 1)]) (.cons p2 (.cons p3416563 .nil)) (by decide +kernel)
private theorem p355322579 : Nat.Prime 355322579 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (13666253, 1)]) (.cons p2 (.cons p13 (.cons p13666253 .nil))) (by decide +kernel)
private theorem row4711 : Covered 4711 4712 :=
  one (certified_pair (j:=4711) (d:=81) p355322417 p355322579 (by decide +kernel))
private theorem p227 : Nat.Prime 227 :=
  certified_prime (a:=2) (f:=[(2, 1), (113, 1)]) (.cons p2 (.cons p113 .nil)) (by decide +kernel)
private theorem p593 : Nat.Prime 593 :=
  certified_prime (a:=3) (f:=[(2, 4), (37, 1)]) (.cons p2 (.cons p37 .nil)) (by decide +kernel)
private theorem p3559 : Nat.Prime 3559 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (593, 1)]) (.cons p2 (.cons p3 (.cons p593 .nil))) (by decide +kernel)
private theorem p355472921 : Nat.Prime 355472921 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (11, 1), (227, 1), (3559, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p227 (.cons p3559 .nil))))) (by decide +kernel)
private theorem p2341 : Nat.Prime 2341 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 2), (5, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p51503 : Nat.Prime 51503 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (2341, 1)]) (.cons p2 (.cons p11 (.cons p2341 .nil))) (by decide +kernel)
private theorem p355473707 : Nat.Prime 355473707 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (17, 1), (29, 1), (51503, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p29 (.cons p51503 .nil))))) (by decide +kernel)
private theorem row4712 : Covered 4712 4713 :=
  one (certified_pair (j:=4712) (d:=393) p355472921 p355473707 (by decide +kernel))
private theorem p202289 : Nat.Prime 202289 :=
  certified_prime (a:=3) (f:=[(2, 4), (47, 1), (269, 1)]) (.cons p2 (.cons p47 (.cons p269 .nil))) (by decide +kernel)
private theorem p355624063 : Nat.Prime 355624063 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (293, 1), (202289, 1)]) (.cons p2 (.cons p3 (.cons p293 (.cons p202289 .nil)))) (by decide +kernel)
private theorem p19889 : Nat.Prime 19889 :=
  certified_prime (a:=3) (f:=[(2, 4), (11, 1), (113, 1)]) (.cons p2 (.cons p11 (.cons p113 .nil))) (by decide +kernel)
private theorem p39779 : Nat.Prime 39779 :=
  certified_prime (a:=2) (f:=[(2, 1), (19889, 1)]) (.cons p2 (.cons p19889 .nil)) (by decide +kernel)
private theorem p355624261 : Nat.Prime 355624261 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (149, 1), (39779, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p149 (.cons p39779 .nil))))) (by decide +kernel)
private theorem row4713 : Covered 4713 4714 :=
  one (certified_pair (j:=4713) (d:=99) p355624063 p355624261 (by decide +kernel))
private theorem p2531 : Nat.Prime 2531 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p23 .nil)))) (by decide +kernel)
private theorem p20249 : Nat.Prime 20249 :=
  certified_prime (a:=3) (f:=[(2, 3), (2531, 1)]) (.cons p2 (.cons p2531 .nil)) (by decide +kernel)
private theorem p355774931 : Nat.Prime 355774931 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (251, 1), (20249, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p251 (.cons p20249 .nil))))) (by decide +kernel)
private theorem p1249 : Nat.Prime 1249 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p355775153 : Nat.Prime 355775153 :=
  certified_prime (a:=3) (f:=[(2, 4), (19, 1), (937, 1), (1249, 1)]) (.cons p2 (.cons p19 (.cons p937 (.cons p1249 .nil)))) (by decide +kernel)
private theorem row4714 : Covered 4714 4715 :=
  one (certified_pair (j:=4714) (d:=111) p355774931 p355775153 (by decide +kernel))
private theorem p701 : Nat.Prime 701 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (7, 1)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p355925741 : Nat.Prime 355925741 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (53, 1), (479, 1), (701, 1)]) (.cons p2 (.cons p5 (.cons p53 (.cons p479 (.cons p701 .nil))))) (by decide +kernel)
private theorem p911 : Nat.Prime 911 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p1823 : Nat.Prime 1823 :=
  certified_prime (a:=5) (f:=[(2, 1), (911, 1)]) (.cons p2 (.cons p911 .nil)) (by decide +kernel)
private theorem p2381 : Nat.Prime 2381 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p355926167 : Nat.Prime 355926167 :=
  certified_prime (a:=5) (f:=[(2, 1), (41, 1), (1823, 1), (2381, 1)]) (.cons p2 (.cons p41 (.cons p1823 (.cons p2381 .nil)))) (by decide +kernel)
private theorem row4715 : Covered 4715 4716 :=
  one (certified_pair (j:=4715) (d:=213) p355925741 p355926167 (by decide +kernel))
private theorem p36011 : Nat.Prime 36011 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (13, 1), (277, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p277 .nil)))) (by decide +kernel)
private theorem p356076769 : Nat.Prime 356076769 :=
  certified_prime (a:=17) (f:=[(2, 5), (3, 1), (103, 1), (36011, 1)]) (.cons p2 (.cons p3 (.cons p103 (.cons p36011 .nil)))) (by decide +kernel)
private theorem p1213 : Nat.Prime 1213 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p101 .nil))) (by decide +kernel)
private theorem p43669 : Nat.Prime 43669 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (1213, 1)]) (.cons p2 (.cons p3 (.cons p1213 .nil))) (by decide +kernel)
private theorem p356077027 : Nat.Prime 356077027 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (151, 1), (43669, 1)]) (.cons p2 (.cons p3 (.cons p151 (.cons p43669 .nil)))) (by decide +kernel)
private theorem row4716 : Covered 4716 4717 :=
  one (certified_pair (j:=4716) (d:=129) p356076769 p356077027 (by decide +kernel))
private theorem p118901 : Nat.Prime 118901 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (29, 1), (41, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p41 .nil)))) (by decide +kernel)
private theorem p356227397 : Nat.Prime 356227397 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (107, 1), (118901, 1)]) (.cons p2 (.cons p7 (.cons p107 (.cons p118901 .nil)))) (by decide +kernel)
private theorem p356228351 : Nat.Prime 356228351 :=
  certified_prime (a:=23) (f:=[(2, 1), (5, 2), (109, 1), (163, 1), (401, 1)]) (.cons p2 (.cons p5 (.cons p109 (.cons p163 (.cons p401 .nil))))) (by decide +kernel)
private theorem row4717 : Covered 4717 4718 :=
  one (certified_pair (j:=4717) (d:=477) p356227397 p356228351 (by decide +kernel))
private theorem p2357 : Nat.Prime 2357 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (31, 1)]) (.cons p2 (.cons p19 (.cons p31 .nil))) (by decide +kernel)
private theorem p3181951 : Nat.Prime 3181951 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (5, 2), (2357, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2357 .nil)))) (by decide +kernel)
private theorem p356378513 : Nat.Prime 356378513 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (3181951, 1)]) (.cons p2 (.cons p7 (.cons p3181951 .nil))) (by decide +kernel)
private theorem p61979 : Nat.Prime 61979 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (19, 1), (233, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p233 .nil)))) (by decide +kernel)
private theorem p356379251 : Nat.Prime 356379251 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 3), (23, 1), (61979, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p61979 .nil)))) (by decide +kernel)
private theorem row4718 : Covered 4718 4719 :=
  one (certified_pair (j:=4718) (d:=369) p356378513 p356379251 (by decide +kernel))
private theorem p2423 : Nat.Prime 2423 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (173, 1)]) (.cons p2 (.cons p7 (.cons p173 .nil))) (by decide +kernel)
private theorem p6131 : Nat.Prime 6131 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (613, 1)]) (.cons p2 (.cons p5 (.cons p613 .nil))) (by decide +kernel)
private theorem p356529913 : Nat.Prime 356529913 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (2423, 1), (6131, 1)]) (.cons p2 (.cons p3 (.cons p2423 (.cons p6131 .nil)))) (by decide +kernel)
private theorem p317 : Nat.Prime 317 :=
  certified_prime (a:=2) (f:=[(2, 2), (79, 1)]) (.cons p2 (.cons p79 .nil)) (by decide +kernel)
private theorem p11884331 : Nat.Prime 11884331 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (23, 1), (163, 1), (317, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p163 (.cons p317 .nil))))) (by decide +kernel)
private theorem p356529931 : Nat.Prime 356529931 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (11884331, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11884331 .nil)))) (by decide +kernel)
private theorem row4719 : Covered 4719 4720 :=
  one (certified_pair (j:=4719) (d:=9) p356529913 p356529931 (by decide +kernel))
private theorem p356680967 : Nat.Prime 356680967 :=
  certified_prime (a:=5) (f:=[(2, 1), (103, 1), (331, 1), (5231, 1)]) (.cons p2 (.cons p103 (.cons p331 (.cons p5231 .nil)))) (by decide +kernel)
private theorem p103087 : Nat.Prime 103087 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (23, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p83 .nil)))) (by decide +kernel)
private theorem p356681021 : Nat.Prime 356681021 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (173, 1), (103087, 1)]) (.cons p2 (.cons p5 (.cons p173 (.cons p103087 .nil)))) (by decide +kernel)
private theorem row4720 : Covered 4720 4721 :=
  one (certified_pair (j:=4720) (d:=27) p356680967 p356681021 (by decide +kernel))
private theorem p554087 : Nat.Prime 554087 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (101, 1), (211, 1)]) (.cons p2 (.cons p13 (.cons p101 (.cons p211 .nil)))) (by decide +kernel)
private theorem p356832029 : Nat.Prime 356832029 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (23, 1), (554087, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p554087 .nil)))) (by decide +kernel)
private theorem p509 : Nat.Prime 509 :=
  certified_prime (a:=2) (f:=[(2, 2), (127, 1)]) (.cons p2 (.cons p127 .nil)) (by decide +kernel)
private theorem p129287 : Nat.Prime 129287 :=
  certified_prime (a:=5) (f:=[(2, 1), (127, 1), (509, 1)]) (.cons p2 (.cons p127 (.cons p509 .nil))) (by decide +kernel)
private theorem p7757221 : Nat.Prime 7757221 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (129287, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p129287 .nil)))) (by decide +kernel)
private theorem p356832167 : Nat.Prime 356832167 :=
  certified_prime (a:=5) (f:=[(2, 1), (23, 1), (7757221, 1)]) (.cons p2 (.cons p23 (.cons p7757221 .nil))) (by decide +kernel)
private theorem row4721 : Covered 4721 4722 :=
  one (certified_pair (j:=4721) (d:=69) p356832029 p356832167 (by decide +kernel))
private theorem p1187 : Nat.Prime 1187 :=
  certified_prime (a:=2) (f:=[(2, 1), (593, 1)]) (.cons p2 (.cons p593 .nil)) (by decide +kernel)
private theorem p4177 : Nat.Prime 4177 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p356983129 : Nat.Prime 356983129 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (1187, 1), (4177, 1)]) (.cons p2 (.cons p3 (.cons p1187 (.cons p4177 .nil)))) (by decide +kernel)
private theorem p358417 : Nat.Prime 358417 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (19, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p131 .nil)))) (by decide +kernel)
private theorem p59497223 : Nat.Prime 59497223 :=
  certified_prime (a:=5) (f:=[(2, 1), (83, 1), (358417, 1)]) (.cons p2 (.cons p83 (.cons p358417 .nil))) (by decide +kernel)
private theorem p356983339 : Nat.Prime 356983339 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (59497223, 1)]) (.cons p2 (.cons p3 (.cons p59497223 .nil))) (by decide +kernel)
private theorem row4722 : Covered 4722 4723 :=
  one (certified_pair (j:=4722) (d:=105) p356983129 p356983339 (by decide +kernel))
private theorem p449 : Nat.Prime 449 :=
  certified_prime (a:=3) (f:=[(2, 6), (7, 1)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p1069 : Nat.Prime 1069 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p89 .nil))) (by decide +kernel)
private theorem p12829 : Nat.Prime 12829 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1069, 1)]) (.cons p2 (.cons p3 (.cons p1069 .nil))) (by decide +kernel)
private theorem p357133703 : Nat.Prime 357133703 :=
  certified_prime (a:=5) (f:=[(2, 1), (31, 1), (449, 1), (12829, 1)]) (.cons p2 (.cons p31 (.cons p449 (.cons p12829 .nil)))) (by decide +kernel)
private theorem p13789 : Nat.Prime 13789 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 2), (383, 1)]) (.cons p2 (.cons p3 (.cons p383 .nil))) (by decide +kernel)
private theorem p357135101 : Nat.Prime 357135101 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 2), (7, 1), (37, 1), (13789, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p37 (.cons p13789 .nil))))) (by decide +kernel)
private theorem row4723 : Covered 4723 4724 :=
  one (certified_pair (j:=4723) (d:=699) p357133703 p357135101 (by decide +kernel))
private theorem p733 : Nat.Prime 733 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p61 .nil))) (by decide +kernel)
private theorem p664099 : Nat.Prime 664099 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (151, 1), (733, 1)]) (.cons p2 (.cons p3 (.cons p151 (.cons p733 .nil)))) (by decide +kernel)
private theorem p357285263 : Nat.Prime 357285263 :=
  certified_prime (a:=5) (f:=[(2, 1), (269, 1), (664099, 1)]) (.cons p2 (.cons p269 (.cons p664099 .nil))) (by decide +kernel)
private theorem p95531 : Nat.Prime 95531 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (41, 1), (233, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p233 .nil)))) (by decide +kernel)
private theorem p357285941 : Nat.Prime 357285941 :=
  certified_prime (a:=7) (f:=[(2, 2), (5, 1), (11, 1), (17, 1), (95531, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p17 (.cons p95531 .nil))))) (by decide +kernel)
private theorem row4724 : Covered 4724 4725 :=
  one (certified_pair (j:=4724) (d:=339) p357285263 p357285941 (by decide +kernel))
private theorem p1805231 : Nat.Prime 1805231 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (17, 1), (37, 1), (41, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 (.cons p37 (.cons p41 .nil)))))) (by decide +kernel)
private theorem p357435739 : Nat.Prime 357435739 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (11, 1), (1805231, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p1805231 .nil)))) (by decide +kernel)
private theorem p367 : Nat.Prime 367 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p61 .nil))) (by decide +kernel)
private theorem p3671 : Nat.Prime 3671 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (367, 1)]) (.cons p2 (.cons p5 (.cons p367 .nil))) (by decide +kernel)
private theorem p4057 : Nat.Prime 4057 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (13, 2)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p357437929 : Nat.Prime 357437929 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (3671, 1), (4057, 1)]) (.cons p2 (.cons p3 (.cons p3671 (.cons p4057 .nil)))) (by decide +kernel)
private theorem row4725 : Covered 4725 4726 :=
  one (certified_pair (j:=4725) (d:=1095) p357435739 p357437929 (by decide +kernel))
private theorem p853 : Nat.Prime 853 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p71 .nil))) (by decide +kernel)
private theorem p17467 : Nat.Prime 17467 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (41, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p71 .nil)))) (by decide +kernel)
private theorem p104803 : Nat.Prime 104803 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17467, 1)]) (.cons p2 (.cons p3 (.cons p17467 .nil))) (by decide +kernel)
private theorem p357587837 : Nat.Prime 357587837 :=
  certified_prime (a:=2) (f:=[(2, 2), (853, 1), (104803, 1)]) (.cons p2 (.cons p853 (.cons p104803 .nil))) (by decide +kernel)
private theorem p3761 : Nat.Prime 3761 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (47, 1)]) (.cons p2 (.cons p5 (.cons p47 .nil))) (by decide +kernel)
private theorem p357588359 : Nat.Prime 357588359 :=
  certified_prime (a:=7) (f:=[(2, 1), (137, 1), (347, 1), (3761, 1)]) (.cons p2 (.cons p137 (.cons p347 (.cons p3761 .nil)))) (by decide +kernel)
private theorem row4726 : Covered 4726 4727 :=
  one (certified_pair (j:=4726) (d:=261) p357587837 p357588359 (by decide +kernel))
private theorem p45817 : Nat.Prime 45817 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (23, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p83 .nil)))) (by decide +kernel)
private theorem p178869569 : Nat.Prime 178869569 :=
  certified_prime (a:=3) (f:=[(2, 6), (61, 1), (45817, 1)]) (.cons p2 (.cons p61 (.cons p45817 .nil))) (by decide +kernel)
private theorem p357739139 : Nat.Prime 357739139 :=
  certified_prime (a:=2) (f:=[(2, 1), (178869569, 1)]) (.cons p2 (.cons p178869569 .nil)) (by decide +kernel)
private theorem p11743 : Nat.Prime 11743 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (19, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p103 .nil)))) (by decide +kernel)
private theorem p399263 : Nat.Prime 399263 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (11743, 1)]) (.cons p2 (.cons p17 (.cons p11743 .nil))) (by decide +kernel)
private theorem p357739649 : Nat.Prime 357739649 :=
  certified_prime (a:=3) (f:=[(2, 7), (7, 1), (399263, 1)]) (.cons p2 (.cons p7 (.cons p399263 .nil))) (by decide +kernel)
private theorem row4727 : Covered 4727 4728 :=
  one (certified_pair (j:=4727) (d:=255) p357739139 p357739649 (by decide +kernel))
private theorem p357890551 : Nat.Prime 357890551 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 2), (67, 1), (149, 1), (239, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p67 (.cons p149 (.cons p239 .nil)))))) (by decide +kernel)
private theorem p357890893 : Nat.Prime 357890893 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (43, 1), (389, 1), (1783, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p389 (.cons p1783 .nil))))) (by decide +kernel)
private theorem row4728 : Covered 4728 4729 :=
  one (certified_pair (j:=4728) (d:=171) p357890551 p357890893 (by decide +kernel))
private theorem p162451 : Nat.Prime 162451 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 2), (5, 2), (19, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p9422159 : Nat.Prime 9422159 :=
  certified_prime (a:=13) (f:=[(2, 1), (29, 1), (162451, 1)]) (.cons p2 (.cons p29 (.cons p162451 .nil))) (by decide +kernel)
private theorem p358042043 : Nat.Prime 358042043 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (9422159, 1)]) (.cons p2 (.cons p19 (.cons p9422159 .nil))) (by decide +kernel)
private theorem p358042121 : Nat.Prime 358042121 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (29, 1), (257, 1), (1201, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p257 (.cons p1201 .nil))))) (by decide +kernel)
private theorem row4729 : Covered 4729 4730 :=
  one (certified_pair (j:=4729) (d:=39) p358042043 p358042121 (by decide +kernel))
private theorem p11471 : Nat.Prime 11471 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (31, 1), (37, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p37 .nil)))) (by decide +kernel)
private theorem p358193447 : Nat.Prime 358193447 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (1201, 1), (11471, 1)]) (.cons p2 (.cons p13 (.cons p1201 (.cons p11471 .nil)))) (by decide +kernel)
private theorem p3529 : Nat.Prime 3529 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 2), (7, 2)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p358193501 : Nat.Prime 358193501 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 3), (7, 1), (29, 1), (3529, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p29 (.cons p3529 .nil))))) (by decide +kernel)
private theorem row4730 : Covered 4730 4731 :=
  one (certified_pair (j:=4730) (d:=27) p358193447 p358193501 (by decide +kernel))
private theorem p823 : Nat.Prime 823 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p137 .nil))) (by decide +kernel)
private theorem p8231 : Nat.Prime 8231 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (823, 1)]) (.cons p2 (.cons p5 (.cons p823 .nil))) (by decide +kernel)
private theorem p358344817 : Nat.Prime 358344817 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (907, 1), (8231, 1)]) (.cons p2 (.cons p3 (.cons p907 (.cons p8231 .nil)))) (by decide +kernel)
private theorem p358344979 : Nat.Prime 358344979 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (19, 1), (53, 1), (127, 1), (467, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p53 (.cons p127 (.cons p467 .nil)))))) (by decide +kernel)
private theorem row4731 : Covered 4731 4732 :=
  one (certified_pair (j:=4731) (d:=81) p358344817 p358344979 (by decide +kernel))
private theorem p358495661 : Nat.Prime 358495661 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (17, 1), (383, 1), (2753, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p383 (.cons p2753 .nil))))) (by decide +kernel)
private theorem p1061 : Nat.Prime 1061 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (53, 1)]) (.cons p2 (.cons p5 (.cons p53 .nil))) (by decide +kernel)
private theorem p168943 : Nat.Prime 168943 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (37, 1), (761, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p761 .nil)))) (by decide +kernel)
private theorem p358497047 : Nat.Prime 358497047 :=
  certified_prime (a:=5) (f:=[(2, 1), (1061, 1), (168943, 1)]) (.cons p2 (.cons p1061 (.cons p168943 .nil))) (by decide +kernel)
private theorem row4732 : Covered 4732 4733 :=
  one (certified_pair (j:=4732) (d:=693) p358495661 p358497047 (by decide +kernel))
private theorem p4519 : Nat.Prime 4519 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (251, 1)]) (.cons p2 (.cons p3 (.cons p251 .nil))) (by decide +kernel)
private theorem p18077 : Nat.Prime 18077 :=
  certified_prime (a:=2) (f:=[(2, 2), (4519, 1)]) (.cons p2 (.cons p4519 .nil)) (by decide +kernel)
private theorem p4483097 : Nat.Prime 4483097 :=
  certified_prime (a:=3) (f:=[(2, 3), (31, 1), (18077, 1)]) (.cons p2 (.cons p31 (.cons p18077 .nil))) (by decide +kernel)
private theorem p358647761 : Nat.Prime 358647761 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (4483097, 1)]) (.cons p2 (.cons p5 (.cons p4483097 .nil))) (by decide +kernel)
private theorem p2371 : Nat.Prime 2371 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p79 .nil)))) (by decide +kernel)
private theorem p550073 : Nat.Prime 550073 :=
  certified_prime (a:=3) (f:=[(2, 3), (29, 1), (2371, 1)]) (.cons p2 (.cons p29 (.cons p2371 .nil))) (by decide +kernel)
private theorem p1100147 : Nat.Prime 1100147 :=
  certified_prime (a:=2) (f:=[(2, 1), (550073, 1)]) (.cons p2 (.cons p550073 .nil)) (by decide +kernel)
private theorem p358647923 : Nat.Prime 358647923 :=
  certified_prime (a:=2) (f:=[(2, 1), (163, 1), (1100147, 1)]) (.cons p2 (.cons p163 (.cons p1100147 .nil))) (by decide +kernel)
private theorem row4733 : Covered 4733 4734 :=
  one (certified_pair (j:=4733) (d:=81) p358647761 p358647923 (by decide +kernel))
private theorem p23497 : Nat.Prime 23497 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (11, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p89 .nil)))) (by decide +kernel)
private theorem p358799191 : Nat.Prime 358799191 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (509, 1), (23497, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p509 (.cons p23497 .nil))))) (by decide +kernel)
private theorem p5569 : Nat.Prime 5569 :=
  certified_prime (a:=13) (f:=[(2, 6), (3, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p358799533 : Nat.Prime 358799533 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (13, 1), (59, 1), (5569, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p59 (.cons p5569 .nil)))))) (by decide +kernel)
private theorem row4734 : Covered 4734 4735 :=
  one (certified_pair (j:=4734) (d:=171) p358799191 p358799533 (by decide +kernel))
private theorem p4561 : Nat.Prime 4561 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (5, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p358950701 : Nat.Prime 358950701 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (787, 1), (4561, 1)]) (.cons p2 (.cons p5 (.cons p787 (.cons p4561 .nil)))) (by decide +kernel)
private theorem p22073 : Nat.Prime 22073 :=
  certified_prime (a:=3) (f:=[(2, 3), (31, 1), (89, 1)]) (.cons p2 (.cons p31 (.cons p89 .nil))) (by decide +kernel)
private theorem p358951127 : Nat.Prime 358951127 :=
  certified_prime (a:=5) (f:=[(2, 1), (47, 1), (173, 1), (22073, 1)]) (.cons p2 (.cons p47 (.cons p173 (.cons p22073 .nil)))) (by decide +kernel)
private theorem row4735 : Covered 4735 4736 :=
  one (certified_pair (j:=4735) (d:=213) p358950701 p358951127 (by decide +kernel))
private theorem p373 : Nat.Prime 373 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p1493 : Nat.Prime 1493 :=
  certified_prime (a:=2) (f:=[(2, 2), (373, 1)]) (.cons p2 (.cons p373 .nil)) (by decide +kernel)
private theorem p359102333 : Nat.Prime 359102333 :=
  certified_prime (a:=2) (f:=[(2, 2), (157, 1), (383, 1), (1493, 1)]) (.cons p2 (.cons p157 (.cons p383 (.cons p1493 .nil)))) (by decide +kernel)
private theorem p37321 : Nat.Prime 37321 :=
  certified_prime (a:=23) (f:=[(2, 3), (3, 1), (5, 1), (311, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p311 .nil)))) (by decide +kernel)
private theorem p359102663 : Nat.Prime 359102663 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (283, 1), (37321, 1)]) (.cons p2 (.cons p17 (.cons p283 (.cons p37321 .nil)))) (by decide +kernel)
private theorem row4736 : Covered 4736 4737 :=
  one (certified_pair (j:=4736) (d:=165) p359102333 p359102663 (by decide +kernel))
private theorem p359253901 : Nat.Prime 359253901 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 3), (5, 2), (19, 1), (47, 1), (149, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p47 (.cons p149 .nil)))))) (by decide +kernel)
private theorem p727 : Nat.Prime 727 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (11, 2)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p59875721 : Nat.Prime 59875721 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (29, 1), (71, 1), (727, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p71 (.cons p727 .nil))))) (by decide +kernel)
private theorem p359254327 : Nat.Prime 359254327 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (59875721, 1)]) (.cons p2 (.cons p3 (.cons p59875721 .nil))) (by decide +kernel)
private theorem row4737 : Covered 4737 4738 :=
  one (certified_pair (j:=4737) (d:=213) p359253901 p359254327 (by decide +kernel))
private theorem p1531 : Nat.Prime 1531 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p9187 : Nat.Prime 9187 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1531, 1)]) (.cons p2 (.cons p3 (.cons p1531 .nil))) (by decide +kernel)
private theorem p36749 : Nat.Prime 36749 :=
  certified_prime (a:=2) (f:=[(2, 2), (9187, 1)]) (.cons p2 (.cons p9187 .nil)) (by decide +kernel)
private theorem p35940523 : Nat.Prime 35940523 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (163, 1), (36749, 1)]) (.cons p2 (.cons p3 (.cons p163 (.cons p36749 .nil)))) (by decide +kernel)
private theorem p359405231 : Nat.Prime 359405231 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (35940523, 1)]) (.cons p2 (.cons p5 (.cons p35940523 .nil))) (by decide +kernel)
private theorem p46507 : Nat.Prime 46507 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 1), (337, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p337 .nil)))) (by decide +kernel)
private theorem p2139323 : Nat.Prime 2139323 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (46507, 1)]) (.cons p2 (.cons p23 (.cons p46507 .nil))) (by decide +kernel)
private theorem p12835939 : Nat.Prime 12835939 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (2139323, 1)]) (.cons p2 (.cons p3 (.cons p2139323 .nil))) (by decide +kernel)
private theorem p359406293 : Nat.Prime 359406293 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (12835939, 1)]) (.cons p2 (.cons p7 (.cons p12835939 .nil))) (by decide +kernel)
private theorem row4738 : Covered 4738 4739 :=
  one (certified_pair (j:=4738) (d:=531) p359405231 p359406293 (by decide +kernel))
private theorem p5849 : Nat.Prime 5849 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (43, 1)]) (.cons p2 (.cons p17 (.cons p43 .nil))) (by decide +kernel)
private theorem p11699 : Nat.Prime 11699 :=
  certified_prime (a:=2) (f:=[(2, 1), (5849, 1)]) (.cons p2 (.cons p5849 .nil)) (by decide +kernel)
private theorem p359557067 : Nat.Prime 359557067 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 2), (127, 1), (11699, 1)]) (.cons p2 (.cons p11 (.cons p127 (.cons p11699 .nil)))) (by decide +kernel)
private theorem p491 : Nat.Prime 491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 2)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p983 : Nat.Prime 983 :=
  certified_prime (a:=5) (f:=[(2, 1), (491, 1)]) (.cons p2 (.cons p491 .nil)) (by decide +kernel)
private theorem p22861 : Nat.Prime 22861 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (127, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p127 .nil)))) (by decide +kernel)
private theorem p44944727 : Nat.Prime 44944727 :=
  certified_prime (a:=5) (f:=[(2, 1), (983, 1), (22861, 1)]) (.cons p2 (.cons p983 (.cons p22861 .nil))) (by decide +kernel)
private theorem p359557817 : Nat.Prime 359557817 :=
  certified_prime (a:=3) (f:=[(2, 3), (44944727, 1)]) (.cons p2 (.cons p44944727 .nil)) (by decide +kernel)
private theorem row4739 : Covered 4739 4740 :=
  one (certified_pair (j:=4739) (d:=375) p359557067 p359557817 (by decide +kernel))
private theorem p3163 : Nat.Prime 3163 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p31 .nil)))) (by decide +kernel)
private theorem p6661279 : Nat.Prime 6661279 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (13, 1), (3163, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p3163 .nil)))) (by decide +kernel)
private theorem p359709067 : Nat.Prime 359709067 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (6661279, 1)]) (.cons p2 (.cons p3 (.cons p6661279 .nil))) (by decide +kernel)
private theorem p272507 : Nat.Prime 272507 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (47, 1), (223, 1)]) (.cons p2 (.cons p13 (.cons p47 (.cons p223 .nil)))) (by decide +kernel)
private theorem p359709241 : Nat.Prime 359709241 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (11, 1), (272507, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p272507 .nil))))) (by decide +kernel)
private theorem row4740 : Covered 4740 4741 :=
  one (certified_pair (j:=4740) (d:=87) p359709067 p359709241 (by decide +kernel))
private theorem p1549 : Nat.Prime 1549 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (43, 1)]) (.cons p2 (.cons p3 (.cons p43 .nil))) (by decide +kernel)
private theorem p8297 : Nat.Prime 8297 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (61, 1)]) (.cons p2 (.cons p17 (.cons p61 .nil))) (by decide +kernel)
private theorem p116159 : Nat.Prime 116159 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (8297, 1)]) (.cons p2 (.cons p7 (.cons p8297 .nil))) (by decide +kernel)
private theorem p359860583 : Nat.Prime 359860583 :=
  certified_prime (a:=5) (f:=[(2, 1), (1549, 1), (116159, 1)]) (.cons p2 (.cons p1549 (.cons p116159 .nil))) (by decide +kernel)
private theorem p7243 : Nat.Prime 7243 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (17, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p71 .nil)))) (by decide +kernel)
private theorem p12421 : Nat.Prime 12421 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 3), (5, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 .nil)))) (by decide +kernel)
private theorem p359861213 : Nat.Prime 359861213 :=
  certified_prime (a:=2) (f:=[(2, 2), (7243, 1), (12421, 1)]) (.cons p2 (.cons p7243 (.cons p12421 .nil))) (by decide +kernel)
private theorem row4741 : Covered 4741 4742 :=
  one (certified_pair (j:=4741) (d:=315) p359860583 p359861213 (by decide +kernel))
private theorem p1583 : Nat.Prime 1583 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (113, 1)]) (.cons p2 (.cons p7 (.cons p113 .nil))) (by decide +kernel)
private theorem p1956589 : Nat.Prime 1956589 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (103, 1), (1583, 1)]) (.cons p2 (.cons p3 (.cons p103 (.cons p1583 .nil)))) (by decide +kernel)
private theorem p360012377 : Nat.Prime 360012377 :=
  certified_prime (a:=3) (f:=[(2, 3), (23, 1), (1956589, 1)]) (.cons p2 (.cons p23 (.cons p1956589 .nil))) (by decide +kernel)
private theorem p6133 : Nat.Prime 6133 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p73 .nil)))) (by decide +kernel)
private theorem p61331 : Nat.Prime 61331 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (6133, 1)]) (.cons p2 (.cons p5 (.cons p6133 .nil))) (by decide +kernel)
private theorem p360012971 : Nat.Prime 360012971 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (587, 1), (61331, 1)]) (.cons p2 (.cons p5 (.cons p587 (.cons p61331 .nil)))) (by decide +kernel)
private theorem row4742 : Covered 4742 4743 :=
  one (certified_pair (j:=4742) (d:=297) p360012377 p360012971 (by decide +kernel))
private theorem p193 : Nat.Prime 193 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p12739 : Nat.Prime 12739 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (193, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p193 .nil)))) (by decide +kernel)
private theorem p50957 : Nat.Prime 50957 :=
  certified_prime (a:=2) (f:=[(2, 2), (12739, 1)]) (.cons p2 (.cons p12739 .nil)) (by decide +kernel)
private theorem p60027347 : Nat.Prime 60027347 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (31, 1), (50957, 1)]) (.cons p2 (.cons p19 (.cons p31 (.cons p50957 .nil)))) (by decide +kernel)
private theorem p360164083 : Nat.Prime 360164083 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (60027347, 1)]) (.cons p2 (.cons p3 (.cons p60027347 .nil))) (by decide +kernel)
private theorem p360164881 : Nat.Prime 360164881 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 5), (5, 1), (97, 1), (191, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p97 (.cons p191 .nil))))) (by decide +kernel)
private theorem row4743 : Covered 4743 4744 :=
  one (certified_pair (j:=4743) (d:=399) p360164083 p360164881 (by decide +kernel))
private theorem p909889 : Nat.Prime 909889 :=
  certified_prime (a:=13) (f:=[(2, 6), (3, 1), (7, 1), (677, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p677 .nil)))) (by decide +kernel)
private theorem p16378003 : Nat.Prime 16378003 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (909889, 1)]) (.cons p2 (.cons p3 (.cons p909889 .nil))) (by decide +kernel)
private theorem p360316067 : Nat.Prime 360316067 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (16378003, 1)]) (.cons p2 (.cons p11 (.cons p16378003 .nil))) (by decide +kernel)
private theorem p82189 : Nat.Prime 82189 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 3), (761, 1)]) (.cons p2 (.cons p3 (.cons p761 .nil))) (by decide +kernel)
private theorem p360316577 : Nat.Prime 360316577 :=
  certified_prime (a:=3) (f:=[(2, 5), (137, 1), (82189, 1)]) (.cons p2 (.cons p137 (.cons p82189 .nil))) (by decide +kernel)
private theorem row4744 : Covered 4744 4745 :=
  one (certified_pair (j:=4744) (d:=255) p360316067 p360316577 (by decide +kernel))
private theorem p643693 : Nat.Prime 643693 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (79, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p79 (.cons p97 .nil))))) (by decide +kernel)
private theorem p45058511 : Nat.Prime 45058511 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (7, 1), (643693, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p643693 .nil)))) (by decide +kernel)
private theorem p360468089 : Nat.Prime 360468089 :=
  certified_prime (a:=3) (f:=[(2, 3), (45058511, 1)]) (.cons p2 (.cons p45058511 .nil)) (by decide +kernel)
private theorem p464521 : Nat.Prime 464521 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (5, 1), (7, 2), (79, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p79 .nil))))) (by decide +kernel)
private theorem p180234149 : Nat.Prime 180234149 :=
  certified_prime (a:=2) (f:=[(2, 2), (97, 1), (464521, 1)]) (.cons p2 (.cons p97 (.cons p464521 .nil))) (by decide +kernel)
private theorem p360468299 : Nat.Prime 360468299 :=
  certified_prime (a:=2) (f:=[(2, 1), (180234149, 1)]) (.cons p2 (.cons p180234149 .nil)) (by decide +kernel)
private theorem row4745 : Covered 4745 4746 :=
  one (certified_pair (j:=4745) (d:=105) p360468089 p360468299 (by decide +kernel))
private theorem p16603 : Nat.Prime 16603 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (2767, 1)]) (.cons p2 (.cons p3 (.cons p2767 .nil))) (by decide +kernel)
private theorem p166031 : Nat.Prime 166031 :=
  certified_prime (a:=39) (f:=[(2, 1), (5, 1), (16603, 1)]) (.cons p2 (.cons p5 (.cons p16603 .nil))) (by decide +kernel)
private theorem p360619333 : Nat.Prime 360619333 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (181, 1), (166031, 1)]) (.cons p2 (.cons p3 (.cons p181 (.cons p166031 .nil)))) (by decide +kernel)
private theorem p360620863 : Nat.Prime 360620863 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (59, 1), (269, 1), (541, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p59 (.cons p269 (.cons p541 .nil)))))) (by decide +kernel)
private theorem row4746 : Covered 4746 4747 :=
  one (certified_pair (j:=4746) (d:=765) p360619333 p360620863 (by decide +kernel))
private theorem p43943 : Nat.Prime 43943 :=
  certified_prime (a:=5) (f:=[(2, 1), (127, 1), (173, 1)]) (.cons p2 (.cons p127 (.cons p173 .nil))) (by decide +kernel)
private theorem p360772031 : Nat.Prime 360772031 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (821, 1), (43943, 1)]) (.cons p2 (.cons p5 (.cons p821 (.cons p43943 .nil)))) (by decide +kernel)
private theorem p9497 : Nat.Prime 9497 :=
  certified_prime (a:=3) (f:=[(2, 3), (1187, 1)]) (.cons p2 (.cons p1187 .nil)) (by decide +kernel)
private theorem p360772037 : Nat.Prime 360772037 :=
  certified_prime (a:=2) (f:=[(2, 2), (9497, 2)]) (.cons p2 (.cons p9497 .nil)) (by decide +kernel)
private theorem row4747 : Covered 4747 4748 :=
  one (certified_pair (j:=4747) (d:=3) p360772031 p360772037 (by decide +kernel))
private theorem p6379 : Nat.Prime 6379 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1063, 1)]) (.cons p2 (.cons p3 (.cons p1063 .nil))) (by decide +kernel)
private theorem p36092383 : Nat.Prime 36092383 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (23, 1), (41, 1), (6379, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p41 (.cons p6379 .nil))))) (by decide +kernel)
private theorem p360923831 : Nat.Prime 360923831 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (36092383, 1)]) (.cons p2 (.cons p5 (.cons p36092383 .nil))) (by decide +kernel)
private theorem p11093 : Nat.Prime 11093 :=
  certified_prime (a:=2) (f:=[(2, 2), (47, 1), (59, 1)]) (.cons p2 (.cons p47 (.cons p59 .nil))) (by decide +kernel)
private theorem p155303 : Nat.Prime 155303 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (11093, 1)]) (.cons p2 (.cons p7 (.cons p11093 .nil))) (by decide +kernel)
private theorem p360924173 : Nat.Prime 360924173 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (83, 1), (155303, 1)]) (.cons p2 (.cons p7 (.cons p83 (.cons p155303 .nil)))) (by decide +kernel)
private theorem row4748 : Covered 4748 4749 :=
  one (certified_pair (j:=4748) (d:=171) p360923831 p360924173 (by decide +kernel))
private theorem p361075963 : Nat.Prime 361075963 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (19, 1), (53, 1), (4597, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 (.cons p53 (.cons p4597 .nil)))))) (by decide +kernel)
private theorem p77153 : Nat.Prime 77153 :=
  certified_prime (a:=3) (f:=[(2, 5), (2411, 1)]) (.cons p2 (.cons p2411 .nil)) (by decide +kernel)
private theorem p361076041 : Nat.Prime 361076041 :=
  certified_prime (a:=19) (f:=[(2, 3), (3, 2), (5, 1), (13, 1), (77153, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p77153 .nil))))) (by decide +kernel)
private theorem row4749 : Covered 4749 4750 :=
  one (certified_pair (j:=4749) (d:=39) p361075963 p361076041 (by decide +kernel))
private theorem p361227749 : Nat.Prime 361227749 :=
  certified_prime (a:=10) (f:=[(2, 2), (7, 1), (31, 1), (281, 1), (1481, 1)]) (.cons p2 (.cons p7 (.cons p31 (.cons p281 (.cons p1481 .nil))))) (by decide +kernel)
private theorem p14779 : Nat.Prime 14779 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (821, 1)]) (.cons p2 (.cons p3 (.cons p821 .nil))) (by decide +kernel)
private theorem p361228319 : Nat.Prime 361228319 :=
  certified_prime (a:=7) (f:=[(2, 1), (11, 2), (101, 1), (14779, 1)]) (.cons p2 (.cons p11 (.cons p101 (.cons p14779 .nil)))) (by decide +kernel)
private theorem row4750 : Covered 4750 4751 :=
  one (certified_pair (j:=4750) (d:=285) p361227749 p361228319 (by decide +kernel))
private theorem p1447 : Nat.Prime 1447 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (241, 1)]) (.cons p2 (.cons p3 (.cons p241 .nil))) (by decide +kernel)
private theorem p746653 : Nat.Prime 746653 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (43, 1), (1447, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p1447 .nil)))) (by decide +kernel)
private theorem p361380053 : Nat.Prime 361380053 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 2), (746653, 1)]) (.cons p2 (.cons p11 (.cons p746653 .nil))) (by decide +kernel)
private theorem p11903 : Nat.Prime 11903 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (541, 1)]) (.cons p2 (.cons p11 (.cons p541 .nil))) (by decide +kernel)
private theorem p71419 : Nat.Prime 71419 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11903, 1)]) (.cons p2 (.cons p3 (.cons p11903 .nil))) (by decide +kernel)
private theorem p180690071 : Nat.Prime 180690071 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (11, 1), (23, 1), (71419, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p23 (.cons p71419 .nil))))) (by decide +kernel)
private theorem p361380143 : Nat.Prime 361380143 :=
  certified_prime (a:=5) (f:=[(2, 1), (180690071, 1)]) (.cons p2 (.cons p180690071 .nil)) (by decide +kernel)
private theorem row4751 : Covered 4751 4752 :=
  one (certified_pair (j:=4751) (d:=45) p361380053 p361380143 (by decide +kernel))
private theorem p683 : Nat.Prime 683 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (31, 1)]) (.cons p2 (.cons p11 (.cons p31 .nil))) (by decide +kernel)
private theorem p4099 : Nat.Prime 4099 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (683, 1)]) (.cons p2 (.cons p3 (.cons p683 .nil))) (by decide +kernel)
private theorem p2869301 : Nat.Prime 2869301 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 2), (7, 1), (4099, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p4099 .nil)))) (by decide +kernel)
private theorem p361531927 : Nat.Prime 361531927 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (2869301, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p2869301 .nil)))) (by decide +kernel)
private theorem p128203 : Nat.Prime 128203 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 1), (929, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p929 .nil)))) (by decide +kernel)
private theorem p361532461 : Nat.Prime 361532461 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (47, 1), (128203, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p47 (.cons p128203 .nil))))) (by decide +kernel)
private theorem row4752 : Covered 4752 4753 :=
  one (certified_pair (j:=4752) (d:=267) p361531927 p361532461 (by decide +kernel))
private theorem p85829 : Nat.Prime 85829 :=
  certified_prime (a:=2) (f:=[(2, 2), (43, 1), (499, 1)]) (.cons p2 (.cons p43 (.cons p499 .nil))) (by decide +kernel)
private theorem p361683407 : Nat.Prime 361683407 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 2), (43, 1), (85829, 1)]) (.cons p2 (.cons p7 (.cons p43 (.cons p85829 .nil)))) (by decide +kernel)
private theorem p361685237 : Nat.Prime 361685237 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (131, 2), (479, 1)]) (.cons p2 (.cons p11 (.cons p131 (.cons p479 .nil)))) (by decide +kernel)
private theorem row4753 : Covered 4753 4754 :=
  one (certified_pair (j:=4753) (d:=915) p361683407 p361685237 (by decide +kernel))
private theorem p361836131 : Nat.Prime 361836131 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (191, 1), (389, 1), (487, 1)]) (.cons p2 (.cons p5 (.cons p191 (.cons p389 (.cons p487 .nil))))) (by decide +kernel)
private theorem p34369 : Nat.Prime 34369 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 1), (179, 1)]) (.cons p2 (.cons p3 (.cons p179 .nil))) (by decide +kernel)
private theorem p361836833 : Nat.Prime 361836833 :=
  certified_prime (a:=6) (f:=[(2, 5), (7, 1), (47, 1), (34369, 1)]) (.cons p2 (.cons p7 (.cons p47 (.cons p34369 .nil)))) (by decide +kernel)
private theorem row4754 : Covered 4754 4755 :=
  one (certified_pair (j:=4754) (d:=351) p361836131 p361836833 (by decide +kernel))
private theorem p52553 : Nat.Prime 52553 :=
  certified_prime (a:=3) (f:=[(2, 3), (6569, 1)]) (.cons p2 (.cons p6569 .nil)) (by decide +kernel)
private theorem p105107 : Nat.Prime 105107 :=
  certified_prime (a:=2) (f:=[(2, 1), (52553, 1)]) (.cons p2 (.cons p52553 .nil)) (by decide +kernel)
private theorem p361988509 : Nat.Prime 361988509 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (41, 1), (105107, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p41 (.cons p105107 .nil))))) (by decide +kernel)
private theorem p744833 : Nat.Prime 744833 :=
  certified_prime (a:=5) (f:=[(2, 7), (11, 1), (23, 2)]) (.cons p2 (.cons p11 (.cons p23 .nil))) (by decide +kernel)
private theorem p361988839 : Nat.Prime 361988839 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 5), (744833, 1)]) (.cons p2 (.cons p3 (.cons p744833 .nil))) (by decide +kernel)
private theorem row4755 : Covered 4755 4756 :=
  one (certified_pair (j:=4755) (d:=165) p361988509 p361988839 (by decide +kernel))
private theorem p1692247 : Nat.Prime 1692247 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (89, 1), (3169, 1)]) (.cons p2 (.cons p3 (.cons p89 (.cons p3169 .nil)))) (by decide +kernel)
private theorem p362140859 : Nat.Prime 362140859 :=
  certified_prime (a:=2) (f:=[(2, 1), (107, 1), (1692247, 1)]) (.cons p2 (.cons p107 (.cons p1692247 .nil))) (by decide +kernel)
private theorem p9613 : Nat.Prime 9613 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (89, 1)]) (.cons p2 (.cons p3 (.cons p89 .nil))) (by decide +kernel)
private theorem p362140937 : Nat.Prime 362140937 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (277, 1), (9613, 1)]) (.cons p2 (.cons p17 (.cons p277 (.cons p9613 .nil)))) (by decide +kernel)
private theorem row4756 : Covered 4756 4757 :=
  one (certified_pair (j:=4756) (d:=39) p362140859 p362140937 (by decide +kernel))
private theorem p1181 : Nat.Prime 1181 :=
  certified_prime (a:=7) (f:=[(2, 2), (5, 1), (59, 1)]) (.cons p2 (.cons p5 (.cons p59 .nil))) (by decide +kernel)
private theorem p12939037 : Nat.Prime 12939037 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (11, 1), (83, 1), (1181, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p83 (.cons p1181 .nil))))) (by decide +kernel)
private theorem p362293037 : Nat.Prime 362293037 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (12939037, 1)]) (.cons p2 (.cons p7 (.cons p12939037 .nil))) (by decide +kernel)
private theorem p979171 : Nat.Prime 979171 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (5, 1), (127, 1), (257, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p127 (.cons p257 .nil))))) (by decide +kernel)
private theorem p362293271 : Nat.Prime 362293271 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (37, 1), (979171, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p979171 .nil)))) (by decide +kernel)
private theorem row4757 : Covered 4757 4758 :=
  one (certified_pair (j:=4757) (d:=117) p362293037 p362293271 (by decide +kernel))
private theorem p41603 : Nat.Prime 41603 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (31, 1), (61, 1)]) (.cons p2 (.cons p11 (.cons p31 (.cons p61 .nil)))) (by decide +kernel)
private theorem p5491597 : Nat.Prime 5491597 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (41603, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p41603 .nil)))) (by decide +kernel)
private theorem p362445403 : Nat.Prime 362445403 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (11, 1), (5491597, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p5491597 .nil)))) (by decide +kernel)
private theorem p362445481 : Nat.Prime 362445481 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 2), (5, 1), (29, 1), (149, 1), (233, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p149 (.cons p233 .nil)))))) (by decide +kernel)
private theorem row4758 : Covered 4758 4759 :=
  one (certified_pair (j:=4758) (d:=39) p362445403 p362445481 (by decide +kernel))
private theorem p143093 : Nat.Prime 143093 :=
  certified_prime (a:=2) (f:=[(2, 2), (83, 1), (431, 1)]) (.cons p2 (.cons p83 (.cons p431 .nil))) (by decide +kernel)
private theorem p362597663 : Nat.Prime 362597663 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (181, 1), (143093, 1)]) (.cons p2 (.cons p7 (.cons p181 (.cons p143093 .nil)))) (by decide +kernel)
private theorem p631 : Nat.Prime 631 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p18129893 : Nat.Prime 18129893 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (631, 1), (653, 1)]) (.cons p2 (.cons p11 (.cons p631 (.cons p653 .nil)))) (by decide +kernel)
private theorem p362597861 : Nat.Prime 362597861 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (18129893, 1)]) (.cons p2 (.cons p5 (.cons p18129893 .nil))) (by decide +kernel)
private theorem row4759 : Covered 4759 4760 :=
  one (certified_pair (j:=4759) (d:=99) p362597663 p362597861 (by decide +kernel))
private theorem p9521 : Nat.Prime 9521 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p36275011 : Nat.Prime 36275011 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (5, 1), (127, 1), (9521, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p127 (.cons p9521 .nil))))) (by decide +kernel)
private theorem p362750111 : Nat.Prime 362750111 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (36275011, 1)]) (.cons p2 (.cons p5 (.cons p36275011 .nil))) (by decide +kernel)
private theorem p362750117 : Nat.Prime 362750117 :=
  certified_prime (a:=2) (f:=[(2, 2), (89, 2), (107, 2)]) (.cons p2 (.cons p89 (.cons p107 .nil))) (by decide +kernel)
private theorem row4760 : Covered 4760 4761 :=
  one (certified_pair (j:=4760) (d:=3) p362750111 p362750117 (by decide +kernel))
private theorem p785503 : Nat.Prime 785503 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (17, 2), (151, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p151 .nil)))) (by decide +kernel)
private theorem p362902387 : Nat.Prime 362902387 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (785503, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p785503 .nil))))) (by decide +kernel)
private theorem p25981 : Nat.Prime 25981 :=
  certified_prime (a:=11) (f:=[(2, 2), (3, 1), (5, 1), (433, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p433 .nil)))) (by decide +kernel)
private theorem p362902609 : Nat.Prime 362902609 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 2), (97, 1), (25981, 1)]) (.cons p2 (.cons p3 (.cons p97 (.cons p25981 .nil)))) (by decide +kernel)
private theorem row4761 : Covered 4761 4762 :=
  one (certified_pair (j:=4761) (d:=111) p362902387 p362902609 (by decide +kernel))
private theorem p12966241 : Nat.Prime 12966241 :=
  certified_prime (a:=19) (f:=[(2, 5), (3, 1), (5, 1), (7, 1), (17, 1), (227, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p17 (.cons p227 .nil)))))) (by decide +kernel)
private theorem p363054749 : Nat.Prime 363054749 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (12966241, 1)]) (.cons p2 (.cons p7 (.cons p12966241 .nil))) (by decide +kernel)
private theorem p9554081 : Nat.Prime 9554081 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (211, 1), (283, 1)]) (.cons p2 (.cons p5 (.cons p211 (.cons p283 .nil)))) (by decide +kernel)
private theorem p363055079 : Nat.Prime 363055079 :=
  certified_prime (a:=7) (f:=[(2, 1), (19, 1), (9554081, 1)]) (.cons p2 (.cons p19 (.cons p9554081 .nil))) (by decide +kernel)
private theorem row4762 : Covered 4762 4763 :=
  one (certified_pair (j:=4762) (d:=165) p363054749 p363055079 (by decide +kernel))
private theorem p41999 : Nat.Prime 41999 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 1), (23, 1), (83, 1)]) (.cons p2 (.cons p11 (.cons p23 (.cons p83 .nil)))) (by decide +kernel)
private theorem p363207353 : Nat.Prime 363207353 :=
  certified_prime (a:=3) (f:=[(2, 3), (23, 1), (47, 1), (41999, 1)]) (.cons p2 (.cons p23 (.cons p47 (.cons p41999 .nil)))) (by decide +kernel)
private theorem p397 : Nat.Prime 397 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p36320737 : Nat.Prime 36320737 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (397, 1), (953, 1)]) (.cons p2 (.cons p3 (.cons p397 (.cons p953 .nil)))) (by decide +kernel)
private theorem p363207371 : Nat.Prime 363207371 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (36320737, 1)]) (.cons p2 (.cons p5 (.cons p36320737 .nil))) (by decide +kernel)
private theorem row4763 : Covered 4763 4764 :=
  one (certified_pair (j:=4763) (d:=9) p363207353 p363207371 (by decide +kernel))
private theorem p140837 : Nat.Prime 140837 :=
  certified_prime (a:=2) (f:=[(2, 2), (137, 1), (257, 1)]) (.cons p2 (.cons p137 (.cons p257 .nil))) (by decide +kernel)
private theorem p363359461 : Nat.Prime 363359461 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (5, 1), (43, 1), (140837, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43 (.cons p140837 .nil))))) (by decide +kernel)
private theorem p81071 : Nat.Prime 81071 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (11, 2), (67, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p67 .nil)))) (by decide +kernel)
private theorem p363360223 : Nat.Prime 363360223 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 3), (83, 1), (81071, 1)]) (.cons p2 (.cons p3 (.cons p83 (.cons p81071 .nil)))) (by decide +kernel)
private theorem row4764 : Covered 4764 4765 :=
  one (certified_pair (j:=4764) (d:=381) p363359461 p363360223 (by decide +kernel))
private theorem p3541 : Nat.Prime 3541 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (5, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p59 .nil)))) (by decide +kernel)
private theorem p51329 : Nat.Prime 51329 :=
  certified_prime (a:=3) (f:=[(2, 7), (401, 1)]) (.cons p2 (.cons p401 .nil)) (by decide +kernel)
private theorem p363511979 : Nat.Prime 363511979 :=
  certified_prime (a:=2) (f:=[(2, 1), (3541, 1), (51329, 1)]) (.cons p2 (.cons p3541 (.cons p51329 .nil))) (by decide +kernel)
private theorem p237901 : Nat.Prime 237901 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 2), (13, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p61 .nil))))) (by decide +kernel)
private theorem p363512729 : Nat.Prime 363512729 :=
  certified_prime (a:=3) (f:=[(2, 3), (191, 1), (237901, 1)]) (.cons p2 (.cons p191 (.cons p237901 .nil))) (by decide +kernel)
private theorem row4765 : Covered 4765 4766 :=
  one (certified_pair (j:=4765) (d:=375) p363511979 p363512729 (by decide +kernel))
private theorem p174169 : Nat.Prime 174169 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (41, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p59 .nil)))) (by decide +kernel)
private theorem p90916219 : Nat.Prime 90916219 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (29, 1), (174169, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p174169 .nil)))) (by decide +kernel)
private theorem p363664877 : Nat.Prime 363664877 :=
  certified_prime (a:=2) (f:=[(2, 2), (90916219, 1)]) (.cons p2 (.cons p90916219 .nil)) (by decide +kernel)
private theorem p1051 : Nat.Prime 1051 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p10177 : Nat.Prime 10177 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p53 .nil))) (by decide +kernel)
private theorem p363664919 : Nat.Prime 363664919 :=
  certified_prime (a:=7) (f:=[(2, 1), (17, 1), (1051, 1), (10177, 1)]) (.cons p2 (.cons p17 (.cons p1051 (.cons p10177 .nil)))) (by decide +kernel)
private theorem row4766 : Covered 4766 4767 :=
  one (certified_pair (j:=4766) (d:=21) p363664877 p363664919 (by decide +kernel))
private theorem p41221 : Nat.Prime 41221 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (229, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p229 .nil)))) (by decide +kernel)
private theorem p363816547 : Nat.Prime 363816547 :=
  certified_prime (a:=19) (f:=[(2, 1), (3, 1), (1471, 1), (41221, 1)]) (.cons p2 (.cons p3 (.cons p1471 (.cons p41221 .nil)))) (by decide +kernel)
private theorem p13781 : Nat.Prime 13781 :=
  certified_prime (a:=7) (f:=[(2, 2), (5, 1), (13, 1), (53, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p53 .nil)))) (by decide +kernel)
private theorem p363818401 : Nat.Prime 363818401 :=
  certified_prime (a:=29) (f:=[(2, 5), (3, 1), (5, 2), (11, 1), (13781, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p13781 .nil))))) (by decide +kernel)
private theorem row4767 : Covered 4767 4768 :=
  one (certified_pair (j:=4767) (d:=927) p363816547 p363818401 (by decide +kernel))
private theorem p191563 : Nat.Prime 191563 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (4561, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p4561 .nil)))) (by decide +kernel)
private theorem p363969701 : Nat.Prime 363969701 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (19, 1), (191563, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p191563 .nil)))) (by decide +kernel)
private theorem p181985231 : Nat.Prime 181985231 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (7, 1), (19, 1), (293, 1), (467, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p19 (.cons p293 (.cons p467 .nil)))))) (by decide +kernel)
private theorem p363970463 : Nat.Prime 363970463 :=
  certified_prime (a:=5) (f:=[(2, 1), (181985231, 1)]) (.cons p2 (.cons p181985231 .nil)) (by decide +kernel)
private theorem row4768 : Covered 4768 4769 :=
  one (certified_pair (j:=4768) (d:=381) p363969701 p363970463 (by decide +kernel))
private theorem p318289 : Nat.Prime 318289 :=
  certified_prime (a:=14) (f:=[(2, 4), (3, 1), (19, 1), (349, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p349 .nil)))) (by decide +kernel)
private theorem p364122617 : Nat.Prime 364122617 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (13, 1), (318289, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p318289 .nil)))) (by decide +kernel)
private theorem p20693 : Nat.Prime 20693 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (739, 1)]) (.cons p2 (.cons p7 (.cons p739 .nil))) (by decide +kernel)
private theorem p41387 : Nat.Prime 41387 :=
  certified_prime (a:=2) (f:=[(2, 1), (20693, 1)]) (.cons p2 (.cons p20693 .nil)) (by decide +kernel)
private theorem p364122827 : Nat.Prime 364122827 :=
  certified_prime (a:=5) (f:=[(2, 1), (53, 1), (83, 1), (41387, 1)]) (.cons p2 (.cons p53 (.cons p83 (.cons p41387 .nil)))) (by decide +kernel)
private theorem row4769 : Covered 4769 4770 :=
  one (certified_pair (j:=4769) (d:=105) p364122617 p364122827 (by decide +kernel))
private theorem p809 : Nat.Prime 809 :=
  certified_prime (a:=3) (f:=[(2, 3), (101, 1)]) (.cons p2 (.cons p101 .nil)) (by decide +kernel)
private theorem p1619 : Nat.Prime 1619 :=
  certified_prime (a:=2) (f:=[(2, 1), (809, 1)]) (.cons p2 (.cons p809 .nil)) (by decide +kernel)
private theorem p60712501 : Nat.Prime 60712501 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 5), (1619, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1619 .nil)))) (by decide +kernel)
private theorem p364275007 : Nat.Prime 364275007 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (60712501, 1)]) (.cons p2 (.cons p3 (.cons p60712501 .nil))) (by decide +kernel)
private theorem p137983 : Nat.Prime 137983 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (13, 1), (29, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p29 (.cons p61 .nil))))) (by decide +kernel)
private theorem p551933 : Nat.Prime 551933 :=
  certified_prime (a:=2) (f:=[(2, 2), (137983, 1)]) (.cons p2 (.cons p137983 .nil)) (by decide +kernel)
private theorem p364275781 : Nat.Prime 364275781 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (11, 1), (551933, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p551933 .nil))))) (by decide +kernel)
private theorem row4770 : Covered 4770 4771 :=
  one (certified_pair (j:=4770) (d:=387) p364275007 p364275781 (by decide +kernel))
private theorem p10859 : Nat.Prime 10859 :=
  certified_prime (a:=2) (f:=[(2, 1), (61, 1), (89, 1)]) (.cons p2 (.cons p61 (.cons p89 .nil))) (by decide +kernel)
private theorem p91107011 : Nat.Prime 91107011 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (839, 1), (10859, 1)]) (.cons p2 (.cons p5 (.cons p839 (.cons p10859 .nil)))) (by decide +kernel)
private theorem p182214023 : Nat.Prime 182214023 :=
  certified_prime (a:=5) (f:=[(2, 1), (91107011, 1)]) (.cons p2 (.cons p91107011 .nil)) (by decide +kernel)
private theorem p364428047 : Nat.Prime 364428047 :=
  certified_prime (a:=5) (f:=[(2, 1), (182214023, 1)]) (.cons p2 (.cons p182214023 .nil)) (by decide +kernel)
private theorem p13015291 : Nat.Prime 13015291 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (467, 1), (929, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p467 (.cons p929 .nil))))) (by decide +kernel)
private theorem p364428149 : Nat.Prime 364428149 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (13015291, 1)]) (.cons p2 (.cons p7 (.cons p13015291 .nil))) (by decide +kernel)
private theorem row4771 : Covered 4771 4772 :=
  one (certified_pair (j:=4771) (d:=51) p364428047 p364428149 (by decide +kernel))
private theorem p17807 : Nat.Prime 17807 :=
  certified_prime (a:=5) (f:=[(2, 1), (29, 1), (307, 1)]) (.cons p2 (.cons p29 (.cons p307 .nil))) (by decide +kernel)
private theorem p364580519 : Nat.Prime 364580519 :=
  certified_prime (a:=7) (f:=[(2, 1), (29, 1), (353, 1), (17807, 1)]) (.cons p2 (.cons p29 (.cons p353 (.cons p17807 .nil)))) (by decide +kernel)
private theorem p1103 : Nat.Prime 1103 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (29, 1)]) (.cons p2 (.cons p19 (.cons p29 .nil))) (by decide +kernel)
private theorem p48533 : Nat.Prime 48533 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (1103, 1)]) (.cons p2 (.cons p11 (.cons p1103 .nil))) (by decide +kernel)
private theorem p291199 : Nat.Prime 291199 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (48533, 1)]) (.cons p2 (.cons p3 (.cons p48533 .nil))) (by decide +kernel)
private theorem p364581149 : Nat.Prime 364581149 :=
  certified_prime (a:=2) (f:=[(2, 2), (313, 1), (291199, 1)]) (.cons p2 (.cons p313 (.cons p291199 .nil))) (by decide +kernel)
private theorem row4772 : Covered 4772 4773 :=
  one (certified_pair (j:=4772) (d:=315) p364580519 p364581149 (by decide +kernel))
private theorem p364733167 : Nat.Prime 364733167 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 3), (31, 1), (5717, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 (.cons p5717 .nil))))) (by decide +kernel)
private theorem p3377167 : Nat.Prime 3377167 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (29, 1), (1493, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p29 (.cons p1493 .nil))))) (by decide +kernel)
private theorem p364734037 : Nat.Prime 364734037 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (3377167, 1)]) (.cons p2 (.cons p3 (.cons p3377167 .nil))) (by decide +kernel)
private theorem row4773 : Covered 4773 4774 :=
  one (certified_pair (j:=4773) (d:=435) p364733167 p364734037 (by decide +kernel))
private theorem p859 : Nat.Prime 859 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p364886021 : Nat.Prime 364886021 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (67, 1), (317, 1), (859, 1)]) (.cons p2 (.cons p5 (.cons p67 (.cons p317 (.cons p859 .nil))))) (by decide +kernel)
private theorem p73477 : Nat.Prime 73477 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (13, 1), (157, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p157 .nil)))) (by decide +kernel)
private theorem p364886783 : Nat.Prime 364886783 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (191, 1), (73477, 1)]) (.cons p2 (.cons p13 (.cons p191 (.cons p73477 .nil)))) (by decide +kernel)
private theorem row4774 : Covered 4774 4775 :=
  one (certified_pair (j:=4774) (d:=381) p364886021 p364886783 (by decide +kernel))
private theorem p3881 : Nat.Prime 3881 :=
  certified_prime (a:=13) (f:=[(2, 3), (5, 1), (97, 1)]) (.cons p2 (.cons p5 (.cons p97 .nil))) (by decide +kernel)
private theorem p365039099 : Nat.Prime 365039099 :=
  certified_prime (a:=2) (f:=[(2, 1), (131, 1), (359, 1), (3881, 1)]) (.cons p2 (.cons p131 (.cons p359 (.cons p3881 .nil)))) (by decide +kernel)
private theorem p2467 : Nat.Prime 2467 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (137, 1)]) (.cons p2 (.cons p3 (.cons p137 .nil))) (by decide +kernel)
private theorem p157889 : Nat.Prime 157889 :=
  certified_prime (a:=3) (f:=[(2, 6), (2467, 1)]) (.cons p2 (.cons p2467 .nil)) (by decide +kernel)
private theorem p365039369 : Nat.Prime 365039369 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 2), (157889, 1)]) (.cons p2 (.cons p17 (.cons p157889 .nil))) (by decide +kernel)
private theorem row4775 : Covered 4775 4776 :=
  one (certified_pair (j:=4775) (d:=135) p365039099 p365039369 (by decide +kernel))
private theorem p19249 : Nat.Prime 19249 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (401, 1)]) (.cons p2 (.cons p3 (.cons p401 .nil))) (by decide +kernel)
private theorem p365192029 : Nat.Prime 365192029 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (17, 1), (31, 1), (19249, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p31 (.cons p19249 .nil))))) (by decide +kernel)
private theorem p569 : Nat.Prime 569 :=
  certified_prime (a:=3) (f:=[(2, 3), (71, 1)]) (.cons p2 (.cons p71 .nil)) (by decide +kernel)
private theorem p2609 : Nat.Prime 2609 :=
  certified_prime (a:=3) (f:=[(2, 4), (163, 1)]) (.cons p2 (.cons p163 .nil)) (by decide +kernel)
private theorem p365192167 : Nat.Prime 365192167 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (41, 1), (569, 1), (2609, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p569 (.cons p2609 .nil))))) (by decide +kernel)
private theorem row4776 : Covered 4776 4777 :=
  one (certified_pair (j:=4776) (d:=69) p365192029 p365192167 (by decide +kernel))
private theorem p365344961 : Nat.Prime 365344961 :=
  certified_prime (a:=12) (f:=[(2, 6), (5, 1), (17, 1), (239, 1), (281, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p239 (.cons p281 .nil))))) (by decide +kernel)
private theorem p3037 : Nat.Prime 3037 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p23 .nil)))) (by decide +kernel)
private theorem p1367 : Nat.Prime 1367 :=
  certified_prime (a:=5) (f:=[(2, 1), (683, 1)]) (.cons p2 (.cons p683 .nil)) (by decide +kernel)
private theorem p60149 : Nat.Prime 60149 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (1367, 1)]) (.cons p2 (.cons p11 (.cons p1367 .nil))) (by decide +kernel)
private theorem p365345027 : Nat.Prime 365345027 :=
  certified_prime (a:=2) (f:=[(2, 1), (3037, 1), (60149, 1)]) (.cons p2 (.cons p3037 (.cons p60149 .nil))) (by decide +kernel)
private theorem row4777 : Covered 4777 4778 :=
  one (certified_pair (j:=4777) (d:=33) p365344961 p365345027 (by decide +kernel))
private theorem p3001 : Nat.Prime 3001 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 1), (5, 3)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p365497793 : Nat.Prime 365497793 :=
  certified_prime (a:=3) (f:=[(2, 6), (11, 1), (173, 1), (3001, 1)]) (.cons p2 (.cons p11 (.cons p173 (.cons p3001 .nil)))) (by decide +kernel)
private theorem p4603 : Nat.Prime 4603 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p59 .nil)))) (by decide +kernel)
private theorem p18413 : Nat.Prime 18413 :=
  certified_prime (a:=2) (f:=[(2, 2), (4603, 1)]) (.cons p2 (.cons p4603 .nil)) (by decide +kernel)
private theorem p365498051 : Nat.Prime 365498051 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (397, 1), (18413, 1)]) (.cons p2 (.cons p5 (.cons p397 (.cons p18413 .nil)))) (by decide +kernel)
private theorem row4778 : Covered 4778 4779 :=
  one (certified_pair (j:=4778) (d:=129) p365497793 p365498051 (by decide +kernel))
private theorem p365650561 : Nat.Prime 365650561 :=
  certified_prime (a:=14) (f:=[(2, 7), (3, 2), (5, 1), (11, 1), (29, 1), (199, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p29 (.cons p199 .nil)))))) (by decide +kernel)
private theorem p365651203 : Nat.Prime 365651203 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (41, 1), (59, 2), (61, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p41 (.cons p59 (.cons p61 .nil)))))) (by decide +kernel)
private theorem row4779 : Covered 4779 4780 :=
  one (certified_pair (j:=4779) (d:=321) p365650561 p365651203 (by decide +kernel))
private theorem p19441 : Nat.Prime 19441 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 5), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p233293 : Nat.Prime 233293 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (19441, 1)]) (.cons p2 (.cons p3 (.cons p19441 .nil))) (by decide +kernel)
private theorem p933173 : Nat.Prime 933173 :=
  certified_prime (a:=2) (f:=[(2, 2), (233293, 1)]) (.cons p2 (.cons p233293 .nil)) (by decide +kernel)
private theorem p365803817 : Nat.Prime 365803817 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 2), (933173, 1)]) (.cons p2 (.cons p7 (.cons p933173 .nil))) (by decide +kernel)
private theorem p271 : Nat.Prime 271 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p365803931 : Nat.Prime 365803931 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (271, 1), (347, 1), (389, 1)]) (.cons p2 (.cons p5 (.cons p271 (.cons p347 (.cons p389 .nil))))) (by decide +kernel)
private theorem row4780 : Covered 4780 4781 :=
  one (certified_pair (j:=4780) (d:=57) p365803817 p365803931 (by decide +kernel))
private theorem p15013 : Nat.Prime 15013 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (139, 1)]) (.cons p2 (.cons p3 (.cons p139 .nil))) (by decide +kernel)
private theorem p365956889 : Nat.Prime 365956889 :=
  certified_prime (a:=6) (f:=[(2, 3), (11, 1), (277, 1), (15013, 1)]) (.cons p2 (.cons p11 (.cons p277 (.cons p15013 .nil)))) (by decide +kernel)
private theorem p244297 : Nat.Prime 244297 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 4), (13, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p29 .nil)))) (by decide +kernel)
private theorem p365956907 : Nat.Prime 365956907 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (107, 1), (244297, 1)]) (.cons p2 (.cons p7 (.cons p107 (.cons p244297 .nil)))) (by decide +kernel)
private theorem row4781 : Covered 4781 4782 :=
  one (certified_pair (j:=4781) (d:=9) p365956889 p365956907 (by decide +kernel))
private theorem p366109201 : Nat.Prime 366109201 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 3), (5, 2), (109, 1), (311, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p109 (.cons p311 .nil))))) (by decide +kernel)
private theorem p10477 : Nat.Prime 10477 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (97, 1)]) (.cons p2 (.cons p3 (.cons p97 .nil))) (by decide +kernel)
private theorem p167633 : Nat.Prime 167633 :=
  certified_prime (a:=3) (f:=[(2, 4), (10477, 1)]) (.cons p2 (.cons p10477 .nil)) (by decide +kernel)
private theorem p2346863 : Nat.Prime 2346863 :=
  certified_prime (a:=10) (f:=[(2, 1), (7, 1), (167633, 1)]) (.cons p2 (.cons p7 (.cons p167633 .nil))) (by decide +kernel)
private theorem p4693727 : Nat.Prime 4693727 :=
  certified_prime (a:=5) (f:=[(2, 1), (2346863, 1)]) (.cons p2 (.cons p2346863 .nil)) (by decide +kernel)
private theorem p366110707 : Nat.Prime 366110707 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (4693727, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p4693727 .nil)))) (by decide +kernel)
private theorem row4782 : Covered 4782 4783 :=
  one (certified_pair (j:=4782) (d:=753) p366109201 p366110707 (by decide +kernel))
private theorem p1193 : Nat.Prime 1193 :=
  certified_prime (a:=3) (f:=[(2, 3), (149, 1)]) (.cons p2 (.cons p149 .nil)) (by decide +kernel)
private theorem p2791 : Nat.Prime 2791 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 .nil)))) (by decide +kernel)
private theorem p366262931 : Nat.Prime 366262931 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (11, 1), (1193, 1), (2791, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p1193 (.cons p2791 .nil))))) (by decide +kernel)
private theorem p1204813 : Nat.Prime 1204813 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (7, 2), (683, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p683 .nil)))) (by decide +kernel)
private theorem p366263153 : Nat.Prime 366263153 :=
  certified_prime (a:=3) (f:=[(2, 4), (19, 1), (1204813, 1)]) (.cons p2 (.cons p19 (.cons p1204813 .nil))) (by decide +kernel)
private theorem row4783 : Covered 4783 4784 :=
  one (certified_pair (j:=4783) (d:=111) p366262931 p366263153 (by decide +kernel))
private theorem p100333 : Nat.Prime 100333 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (929, 1)]) (.cons p2 (.cons p3 (.cons p929 .nil))) (by decide +kernel)
private theorem p366416117 : Nat.Prime 366416117 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (83, 1), (100333, 1)]) (.cons p2 (.cons p11 (.cons p83 (.cons p100333 .nil)))) (by decide +kernel)
private theorem p63197 : Nat.Prime 63197 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (37, 1), (61, 1)]) (.cons p2 (.cons p7 (.cons p37 (.cons p61 .nil)))) (by decide +kernel)
private theorem p366416207 : Nat.Prime 366416207 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (223, 1), (63197, 1)]) (.cons p2 (.cons p13 (.cons p223 (.cons p63197 .nil)))) (by decide +kernel)
private theorem row4784 : Covered 4784 4785 :=
  one (certified_pair (j:=4784) (d:=45) p366416117 p366416207 (by decide +kernel))
private theorem p45289 : Nat.Prime 45289 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 2), (17, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p37 .nil)))) (by decide +kernel)
private theorem p366569167 : Nat.Prime 366569167 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (19, 1), (71, 1), (45289, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p71 (.cons p45289 .nil))))) (by decide +kernel)
private theorem p8893 : Nat.Prime 8893 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (13, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 .nil)))) (by decide +kernel)
private theorem p366569461 : Nat.Prime 366569461 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (229, 1), (8893, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p229 (.cons p8893 .nil))))) (by decide +kernel)
private theorem row4785 : Covered 4785 4786 :=
  one (certified_pair (j:=4785) (d:=147) p366569167 p366569461 (by decide +kernel))
private theorem p5171 : Nat.Prime 5171 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (47, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p47 .nil)))) (by decide +kernel)
private theorem p10343 : Nat.Prime 10343 :=
  certified_prime (a:=5) (f:=[(2, 1), (5171, 1)]) (.cons p2 (.cons p5171 .nil)) (by decide +kernel)
private theorem p366721409 : Nat.Prime 366721409 :=
  certified_prime (a:=3) (f:=[(2, 7), (277, 1), (10343, 1)]) (.cons p2 (.cons p277 (.cons p10343 .nil))) (by decide +kernel)
private theorem p172657 : Nat.Prime 172657 :=
  certified_prime (a:=15) (f:=[(2, 4), (3, 2), (11, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p109 .nil)))) (by decide +kernel)
private theorem p3107827 : Nat.Prime 3107827 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (172657, 1)]) (.cons p2 (.cons p3 (.cons p172657 .nil))) (by decide +kernel)
private theorem p366723587 : Nat.Prime 366723587 :=
  certified_prime (a:=2) (f:=[(2, 1), (59, 1), (3107827, 1)]) (.cons p2 (.cons p59 (.cons p3107827 .nil))) (by decide +kernel)
private theorem row4786 : Covered 4786 4787 :=
  one (certified_pair (j:=4786) (d:=1089) p366721409 p366723587 (by decide +kernel))
private theorem p673 : Nat.Prime 673 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p24229 : Nat.Prime 24229 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (673, 1)]) (.cons p2 (.cons p3 (.cons p673 .nil))) (by decide +kernel)
private theorem p366875519 : Nat.Prime 366875519 :=
  certified_prime (a:=19) (f:=[(2, 1), (67, 1), (113, 1), (24229, 1)]) (.cons p2 (.cons p67 (.cons p113 (.cons p24229 .nil)))) (by decide +kernel)
private theorem p436757 : Nat.Prime 436757 :=
  certified_prime (a:=2) (f:=[(2, 2), (137, 1), (797, 1)]) (.cons p2 (.cons p137 (.cons p797 .nil))) (by decide +kernel)
private theorem p13102711 : Nat.Prime 13102711 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (436757, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p436757 .nil)))) (by decide +kernel)
private theorem p366875909 : Nat.Prime 366875909 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (13102711, 1)]) (.cons p2 (.cons p7 (.cons p13102711 .nil))) (by decide +kernel)
private theorem row4787 : Covered 4787 4788 :=
  one (certified_pair (j:=4787) (d:=195) p366875519 p366875909 (by decide +kernel))
private theorem p44263 : Nat.Prime 44263 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (2459, 1)]) (.cons p2 (.cons p3 (.cons p2459 .nil))) (by decide +kernel)
private theorem p367028797 : Nat.Prime 367028797 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (691, 1), (44263, 1)]) (.cons p2 (.cons p3 (.cons p691 (.cons p44263 .nil)))) (by decide +kernel)
private theorem p15601 : Nat.Prime 15601 :=
  certified_prime (a:=23) (f:=[(2, 4), (3, 1), (5, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p367029127 : Nat.Prime 367029127 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (1307, 1), (15601, 1)]) (.cons p2 (.cons p3 (.cons p1307 (.cons p15601 .nil)))) (by decide +kernel)
private theorem row4788 : Covered 4788 4789 :=
  one (certified_pair (j:=4788) (d:=165) p367028797 p367029127 (by decide +kernel))
private theorem p30181 : Nat.Prime 30181 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (503, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p503 .nil)))) (by decide +kernel)
private theorem p367182047 : Nat.Prime 367182047 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (11, 1), (79, 1), (30181, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p79 (.cons p30181 .nil))))) (by decide +kernel)
private theorem p56629 : Nat.Prime 56629 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (11, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p367182437 : Nat.Prime 367182437 :=
  certified_prime (a:=2) (f:=[(2, 2), (1621, 1), (56629, 1)]) (.cons p2 (.cons p1621 (.cons p56629 .nil))) (by decide +kernel)
private theorem row4789 : Covered 4789 4790 :=
  one (certified_pair (j:=4789) (d:=195) p367182047 p367182437 (by decide +kernel))
private theorem p1327 : Nat.Prime 1327 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 .nil)))) (by decide +kernel)
private theorem p581227 : Nat.Prime 581227 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (73, 1), (1327, 1)]) (.cons p2 (.cons p3 (.cons p73 (.cons p1327 .nil)))) (by decide +kernel)
private theorem p183667733 : Nat.Prime 183667733 :=
  certified_prime (a:=2) (f:=[(2, 2), (79, 1), (581227, 1)]) (.cons p2 (.cons p79 (.cons p581227 .nil))) (by decide +kernel)
private theorem p367335467 : Nat.Prime 367335467 :=
  certified_prime (a:=2) (f:=[(2, 1), (183667733, 1)]) (.cons p2 (.cons p183667733 .nil)) (by decide +kernel)
private theorem p4877 : Nat.Prime 4877 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 1), (53, 1)]) (.cons p2 (.cons p23 (.cons p53 .nil))) (by decide +kernel)
private theorem p367335641 : Nat.Prime 367335641 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (7, 1), (269, 1), (4877, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p269 (.cons p4877 .nil))))) (by decide +kernel)
private theorem row4790 : Covered 4790 4791 :=
  one (certified_pair (j:=4790) (d:=87) p367335467 p367335641 (by decide +kernel))
private theorem p367488703 : Nat.Prime 367488703 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (7, 1), (67, 1), (101, 1), (431, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p67 (.cons p101 (.cons p431 .nil)))))) (by decide +kernel)
private theorem p36457 : Nat.Prime 36457 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (7, 2), (31, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 .nil)))) (by decide +kernel)
private theorem p145829 : Nat.Prime 145829 :=
  certified_prime (a:=2) (f:=[(2, 2), (36457, 1)]) (.cons p2 (.cons p36457 .nil)) (by decide +kernel)
private theorem p30624091 : Nat.Prime 30624091 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (145829, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p145829 .nil))))) (by decide +kernel)
private theorem p367489093 : Nat.Prime 367489093 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (30624091, 1)]) (.cons p2 (.cons p3 (.cons p30624091 .nil))) (by decide +kernel)
private theorem row4791 : Covered 4791 4792 :=
  one (certified_pair (j:=4791) (d:=195) p367488703 p367489093 (by decide +kernel))
private theorem p599 : Nat.Prime 599 :=
  certified_prime (a:=7) (f:=[(2, 1), (13, 1), (23, 1)]) (.cons p2 (.cons p13 (.cons p23 .nil))) (by decide +kernel)
private theorem p367642241 : Nat.Prime 367642241 :=
  certified_prime (a:=6) (f:=[(2, 7), (5, 1), (7, 1), (137, 1), (599, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p137 (.cons p599 .nil))))) (by decide +kernel)
private theorem p24631 : Nat.Prime 24631 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (821, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p821 .nil)))) (by decide +kernel)
private theorem p367642307 : Nat.Prime 367642307 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (439, 1), (24631, 1)]) (.cons p2 (.cons p17 (.cons p439 (.cons p24631 .nil)))) (by decide +kernel)
private theorem row4792 : Covered 4792 4793 :=
  one (certified_pair (j:=4792) (d:=33) p367642241 p367642307 (by decide +kernel))
private theorem p2388283 : Nat.Prime 2388283 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (67, 1), (457, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p67 (.cons p457 .nil))))) (by decide +kernel)
private theorem p367795583 : Nat.Prime 367795583 :=
  certified_prime (a:=10) (f:=[(2, 1), (7, 1), (11, 1), (2388283, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p2388283 .nil)))) (by decide +kernel)
private theorem p367795781 : Nat.Prime 367795781 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (31, 1), (199, 1), (271, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p31 (.cons p199 (.cons p271 .nil)))))) (by decide +kernel)
private theorem row4793 : Covered 4793 4794 :=
  one (certified_pair (j:=4793) (d:=99) p367795583 p367795781 (by decide +kernel))
private theorem p28603 : Nat.Prime 28603 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (227, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p227 .nil)))) (by decide +kernel)
private theorem p367948993 : Nat.Prime 367948993 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1), (67, 1), (28603, 1)]) (.cons p2 (.cons p3 (.cons p67 (.cons p28603 .nil)))) (by decide +kernel)
private theorem p367949251 : Nat.Prime 367949251 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (5, 3), (19, 2), (151, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p151 .nil))))) (by decide +kernel)
private theorem row4794 : Covered 4794 4795 :=
  one (certified_pair (j:=4794) (d:=129) p367948993 p367949251 (by decide +kernel))
private theorem p89519 : Nat.Prime 89519 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 1), (13, 1), (313, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p313 .nil)))) (by decide +kernel)
private theorem p368102129 : Nat.Prime 368102129 :=
  certified_prime (a:=3) (f:=[(2, 4), (257, 1), (89519, 1)]) (.cons p2 (.cons p257 (.cons p89519 .nil))) (by decide +kernel)
private theorem p1697 : Nat.Prime 1697 :=
  certified_prime (a:=3) (f:=[(2, 5), (53, 1)]) (.cons p2 (.cons p53 .nil)) (by decide +kernel)
private theorem p108457 : Nat.Prime 108457 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (4519, 1)]) (.cons p2 (.cons p3 (.cons p4519 .nil))) (by decide +kernel)
private theorem p368103059 : Nat.Prime 368103059 :=
  certified_prime (a:=2) (f:=[(2, 1), (1697, 1), (108457, 1)]) (.cons p2 (.cons p1697 (.cons p108457 .nil))) (by decide +kernel)
private theorem row4795 : Covered 4795 4796 :=
  one (certified_pair (j:=4795) (d:=465) p368102129 p368103059 (by decide +kernel))
private theorem p3359 : Nat.Prime 3359 :=
  certified_prime (a:=11) (f:=[(2, 1), (23, 1), (73, 1)]) (.cons p2 (.cons p23 (.cons p73 .nil))) (by decide +kernel)
private theorem p6719 : Nat.Prime 6719 :=
  certified_prime (a:=11) (f:=[(2, 1), (3359, 1)]) (.cons p2 (.cons p3359 .nil)) (by decide +kernel)
private theorem p416579 : Nat.Prime 416579 :=
  certified_prime (a:=2) (f:=[(2, 1), (31, 1), (6719, 1)]) (.cons p2 (.cons p31 (.cons p6719 .nil))) (by decide +kernel)
private theorem p368255837 : Nat.Prime 368255837 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (17, 1), (416579, 1)]) (.cons p2 (.cons p13 (.cons p17 (.cons p416579 .nil)))) (by decide +kernel)
private theorem p8005573 : Nat.Prime 8005573 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (17, 1), (103, 1), (127, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p103 (.cons p127 .nil))))) (by decide +kernel)
private theorem p368256359 : Nat.Prime 368256359 :=
  certified_prime (a:=7) (f:=[(2, 1), (23, 1), (8005573, 1)]) (.cons p2 (.cons p23 (.cons p8005573 .nil))) (by decide +kernel)
private theorem row4796 : Covered 4796 4797 :=
  one (certified_pair (j:=4796) (d:=261) p368255837 p368256359 (by decide +kernel))
private theorem p1597 : Nat.Prime 1597 :=
  certified_prime (a:=11) (f:=[(2, 2), (3, 1), (7, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 .nil)))) (by decide +kernel)
private theorem p852799 : Nat.Prime 852799 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (89, 1), (1597, 1)]) (.cons p2 (.cons p3 (.cons p89 (.cons p1597 .nil)))) (by decide +kernel)
private theorem p15350383 : Nat.Prime 15350383 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (852799, 1)]) (.cons p2 (.cons p3 (.cons p852799 .nil))) (by decide +kernel)
private theorem p61401533 : Nat.Prime 61401533 :=
  certified_prime (a:=2) (f:=[(2, 2), (15350383, 1)]) (.cons p2 (.cons p15350383 .nil)) (by decide +kernel)
private theorem p368409199 : Nat.Prime 368409199 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (61401533, 1)]) (.cons p2 (.cons p3 (.cons p61401533 .nil))) (by decide +kernel)
private theorem p18307 : Nat.Prime 18307 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 4), (113, 1)]) (.cons p2 (.cons p3 (.cons p113 .nil))) (by decide +kernel)
private theorem p368410069 : Nat.Prime 368410069 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (13, 1), (43, 1), (18307, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p43 (.cons p18307 .nil))))) (by decide +kernel)
private theorem row4797 : Covered 4797 4798 :=
  one (certified_pair (j:=4797) (d:=435) p368409199 p368410069 (by decide +kernel))
private theorem p6481 : Nat.Prime 6481 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 4), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p272203 : Nat.Prime 272203 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (6481, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p6481 .nil)))) (by decide +kernel)
private theorem p368562863 : Nat.Prime 368562863 :=
  certified_prime (a:=5) (f:=[(2, 1), (677, 1), (272203, 1)]) (.cons p2 (.cons p677 (.cons p272203 .nil))) (by decide +kernel)
private theorem p4663 : Nat.Prime 4663 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p37 .nil)))) (by decide +kernel)
private theorem p18428177 : Nat.Prime 18428177 :=
  certified_prime (a:=3) (f:=[(2, 4), (13, 1), (19, 1), (4663, 1)]) (.cons p2 (.cons p13 (.cons p19 (.cons p4663 .nil)))) (by decide +kernel)
private theorem p368563541 : Nat.Prime 368563541 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (18428177, 1)]) (.cons p2 (.cons p5 (.cons p18428177 .nil))) (by decide +kernel)
private theorem row4798 : Covered 4798 4799 :=
  one (certified_pair (j:=4798) (d:=339) p368562863 p368563541 (by decide +kernel))
private theorem p2168921 : Nat.Prime 2168921 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (13, 1), (43, 1), (97, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p43 (.cons p97 .nil))))) (by decide +kernel)
private theorem p368716571 : Nat.Prime 368716571 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (17, 1), (2168921, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p2168921 .nil)))) (by decide +kernel)
private theorem p517861 : Nat.Prime 517861 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 3), (5, 1), (7, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p137 .nil))))) (by decide +kernel)
private theorem p368717033 : Nat.Prime 368717033 :=
  certified_prime (a:=3) (f:=[(2, 3), (89, 1), (517861, 1)]) (.cons p2 (.cons p89 (.cons p517861 .nil))) (by decide +kernel)
private theorem row4799 : Covered 4799 4800 :=
  one (certified_pair (j:=4799) (d:=231) p368716571 p368717033 (by decide +kernel))
private theorem p1862981 : Nat.Prime 1862981 :=
  certified_prime (a:=11) (f:=[(2, 2), (5, 1), (7, 2), (1901, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p1901 .nil)))) (by decide +kernel)
private theorem p368870239 : Nat.Prime 368870239 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (11, 1), (1862981, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p1862981 .nil)))) (by decide +kernel)
private theorem p368870629 : Nat.Prime 368870629 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 2), (439, 1), (1429, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p439 (.cons p1429 .nil))))) (by decide +kernel)
private theorem row4800 : Covered 4800 4801 :=
  one (certified_pair (j:=4800) (d:=195) p368870239 p368870629 (by decide +kernel))
private theorem p1373 : Nat.Prime 1373 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 3)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p369023957 : Nat.Prime 369023957 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (29, 1), (331, 1), (1373, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p331 (.cons p1373 .nil))))) (by decide +kernel)
private theorem p16773829 : Nat.Prime 16773829 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (251, 1), (5569, 1)]) (.cons p2 (.cons p3 (.cons p251 (.cons p5569 .nil)))) (by decide +kernel)
private theorem p369024239 : Nat.Prime 369024239 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 1), (16773829, 1)]) (.cons p2 (.cons p11 (.cons p16773829 .nil))) (by decide +kernel)
private theorem row4801 : Covered 4801 4802 :=
  one (certified_pair (j:=4801) (d:=141) p369023957 p369024239 (by decide +kernel))
private theorem p22621 : Nat.Prime 22621 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (13, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p29 .nil))))) (by decide +kernel)
private theorem p135727 : Nat.Prime 135727 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (22621, 1)]) (.cons p2 (.cons p3 (.cons p22621 .nil))) (by decide +kernel)
private theorem p4614719 : Nat.Prime 4614719 :=
  certified_prime (a:=7) (f:=[(2, 1), (17, 1), (135727, 1)]) (.cons p2 (.cons p17 (.cons p135727 .nil))) (by decide +kernel)
private theorem p369177521 : Nat.Prime 369177521 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (4614719, 1)]) (.cons p2 (.cons p5 (.cons p4614719 .nil))) (by decide +kernel)
private theorem p23073629 : Nat.Prime 23073629 :=
  certified_prime (a:=2) (f:=[(2, 2), (43, 1), (163, 1), (823, 1)]) (.cons p2 (.cons p43 (.cons p163 (.cons p823 .nil)))) (by decide +kernel)
private theorem p184589033 : Nat.Prime 184589033 :=
  certified_prime (a:=3) (f:=[(2, 3), (23073629, 1)]) (.cons p2 (.cons p23073629 .nil)) (by decide +kernel)
private theorem p369178067 : Nat.Prime 369178067 :=
  certified_prime (a:=2) (f:=[(2, 1), (184589033, 1)]) (.cons p2 (.cons p184589033 .nil)) (by decide +kernel)
private theorem row4802 : Covered 4802 4803 :=
  one (certified_pair (j:=4802) (d:=273) p369177521 p369178067 (by decide +kernel))
private theorem p11927 : Nat.Prime 11927 :=
  certified_prime (a:=5) (f:=[(2, 1), (67, 1), (89, 1)]) (.cons p2 (.cons p67 (.cons p89 .nil))) (by decide +kernel)
private theorem p369331483 : Nat.Prime 369331483 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (397, 1), (11927, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p397 (.cons p11927 .nil))))) (by decide +kernel)
private theorem p369331561 : Nat.Prime 369331561 :=
  certified_prime (a:=29) (f:=[(2, 3), (3, 2), (5, 1), (13, 1), (53, 1), (1489, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p53 (.cons p1489 .nil)))))) (by decide +kernel)
private theorem row4803 : Covered 4803 4804 :=
  one (certified_pair (j:=4803) (d:=39) p369331483 p369331561 (by decide +kernel))
private theorem p369485141 : Nat.Prime 369485141 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (17, 1), (59, 1), (113, 1), (163, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p59 (.cons p113 (.cons p163 .nil)))))) (by decide +kernel)
private theorem p1223 : Nat.Prime 1223 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (47, 1)]) (.cons p2 (.cons p13 (.cons p47 .nil))) (by decide +kernel)
private theorem p151057 : Nat.Prime 151057 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 2), (1049, 1)]) (.cons p2 (.cons p3 (.cons p1049 .nil))) (by decide +kernel)
private theorem p369485423 : Nat.Prime 369485423 :=
  certified_prime (a:=5) (f:=[(2, 1), (1223, 1), (151057, 1)]) (.cons p2 (.cons p1223 (.cons p151057 .nil))) (by decide +kernel)
private theorem row4804 : Covered 4804 4805 :=
  one (certified_pair (j:=4804) (d:=141) p369485141 p369485423 (by decide +kernel))
private theorem p4813 : Nat.Prime 4813 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (401, 1)]) (.cons p2 (.cons p3 (.cons p401 .nil))) (by decide +kernel)
private theorem p9240961 : Nat.Prime 9240961 :=
  certified_prime (a:=13) (f:=[(2, 7), (3, 1), (5, 1), (4813, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p4813 .nil)))) (by decide +kernel)
private theorem p369638441 : Nat.Prime 369638441 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (9240961, 1)]) (.cons p2 (.cons p5 (.cons p9240961 .nil))) (by decide +kernel)
private theorem p2081 : Nat.Prime 2081 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p88813 : Nat.Prime 88813 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (2467, 1)]) (.cons p2 (.cons p3 (.cons p2467 .nil))) (by decide +kernel)
private theorem p369639707 : Nat.Prime 369639707 :=
  certified_prime (a:=2) (f:=[(2, 1), (2081, 1), (88813, 1)]) (.cons p2 (.cons p2081 (.cons p88813 .nil))) (by decide +kernel)
private theorem row4805 : Covered 4805 4806 :=
  one (certified_pair (j:=4805) (d:=633) p369638441 p369639707 (by decide +kernel))
private theorem p3852001 : Nat.Prime 3852001 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 2), (5, 3), (107, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p107 .nil)))) (by decide +kernel)
private theorem p61632017 : Nat.Prime 61632017 :=
  certified_prime (a:=3) (f:=[(2, 4), (3852001, 1)]) (.cons p2 (.cons p3852001 .nil)) (by decide +kernel)
private theorem p369792103 : Nat.Prime 369792103 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (61632017, 1)]) (.cons p2 (.cons p3 (.cons p61632017 .nil))) (by decide +kernel)
private theorem p27539 : Nat.Prime 27539 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (281, 1)]) (.cons p2 (.cons p7 (.cons p281 .nil))) (by decide +kernel)
private theorem p369793693 : Nat.Prime 369793693 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (373, 1), (27539, 1)]) (.cons p2 (.cons p3 (.cons p373 (.cons p27539 .nil)))) (by decide +kernel)
private theorem row4806 : Covered 4806 4807 :=
  one (certified_pair (j:=4806) (d:=795) p369792103 p369793693 (by decide +kernel))
private theorem p1667 : Nat.Prime 1667 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (17, 1)]) (.cons p2 (.cons p7 (.cons p17 .nil))) (by decide +kernel)
private theorem p63347 : Nat.Prime 63347 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (1667, 1)]) (.cons p2 (.cons p19 (.cons p1667 .nil))) (by decide +kernel)
private theorem p369946481 : Nat.Prime 369946481 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (73, 1), (63347, 1)]) (.cons p2 (.cons p5 (.cons p73 (.cons p63347 .nil)))) (by decide +kernel)
private theorem p6378397 : Nat.Prime 6378397 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (461, 1), (1153, 1)]) (.cons p2 (.cons p3 (.cons p461 (.cons p1153 .nil)))) (by decide +kernel)
private theorem p369947027 : Nat.Prime 369947027 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (6378397, 1)]) (.cons p2 (.cons p29 (.cons p6378397 .nil))) (by decide +kernel)
private theorem row4807 : Covered 4807 4808 :=
  one (certified_pair (j:=4807) (d:=273) p369946481 p369947027 (by decide +kernel))
private theorem p108917 : Nat.Prime 108917 :=
  certified_prime (a:=2) (f:=[(2, 2), (73, 1), (373, 1)]) (.cons p2 (.cons p73 (.cons p373 .nil))) (by decide +kernel)
private theorem p370099967 : Nat.Prime 370099967 :=
  certified_prime (a:=5) (f:=[(2, 1), (1699, 1), (108917, 1)]) (.cons p2 (.cons p1699 (.cons p108917 .nil))) (by decide +kernel)
private theorem p85751 : Nat.Prime 85751 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 3), (7, 3)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p370101317 : Nat.Prime 370101317 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (83, 1), (85751, 1)]) (.cons p2 (.cons p13 (.cons p83 (.cons p85751 .nil)))) (by decide +kernel)
private theorem row4808 : Covered 4808 4809 :=
  one (certified_pair (j:=4808) (d:=675) p370099967 p370101317 (by decide +kernel))
private theorem p1993 : Nat.Prime 1993 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p83 .nil))) (by decide +kernel)
private theorem p11959 : Nat.Prime 11959 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1993, 1)]) (.cons p2 (.cons p3 (.cons p1993 .nil))) (by decide +kernel)
private theorem p119591 : Nat.Prime 119591 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 1), (11959, 1)]) (.cons p2 (.cons p5 (.cons p11959 .nil))) (by decide +kernel)
private theorem p61708957 : Nat.Prime 61708957 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (43, 1), (119591, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p119591 .nil)))) (by decide +kernel)
private theorem p370253743 : Nat.Prime 370253743 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (61708957, 1)]) (.cons p2 (.cons p3 (.cons p61708957 .nil))) (by decide +kernel)
private theorem p24391 : Nat.Prime 24391 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (271, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p271 .nil)))) (by decide +kernel)
private theorem p370255381 : Nat.Prime 370255381 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (11, 1), (23, 1), (24391, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p23 (.cons p24391 .nil)))))) (by decide +kernel)
private theorem row4809 : Covered 4809 4810 :=
  one (certified_pair (j:=4809) (d:=819) p370253743 p370255381 (by decide +kernel))
private theorem p294911 : Nat.Prime 294911 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (7, 1), (11, 1), (383, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p383 .nil))))) (by decide +kernel)
private theorem p370408217 : Nat.Prime 370408217 :=
  certified_prime (a:=3) (f:=[(2, 3), (157, 1), (294911, 1)]) (.cons p2 (.cons p157 (.cons p294911 .nil))) (by decide +kernel)
private theorem p8123 : Nat.Prime 8123 :=
  certified_prime (a:=2) (f:=[(2, 1), (31, 1), (131, 1)]) (.cons p2 (.cons p31 (.cons p131 .nil))) (by decide +kernel)
private theorem p37040881 : Nat.Prime 37040881 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 1), (19, 1), (8123, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p8123 .nil))))) (by decide +kernel)
private theorem p370408811 : Nat.Prime 370408811 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (37040881, 1)]) (.cons p2 (.cons p5 (.cons p37040881 .nil))) (by decide +kernel)
private theorem row4810 : Covered 4810 4811 :=
  one (certified_pair (j:=4810) (d:=297) p370408217 p370408811 (by decide +kernel))
private theorem p69109 : Nat.Prime 69109 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (443, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p443 .nil)))) (by decide +kernel)
private theorem p370562459 : Nat.Prime 370562459 :=
  certified_prime (a:=6) (f:=[(2, 1), (7, 1), (383, 1), (69109, 1)]) (.cons p2 (.cons p7 (.cons p383 (.cons p69109 .nil)))) (by decide +kernel)
private theorem p5153 : Nat.Prime 5153 :=
  certified_prime (a:=5) (f:=[(2, 5), (7, 1), (23, 1)]) (.cons p2 (.cons p7 (.cons p23 .nil))) (by decide +kernel)
private theorem p370562537 : Nat.Prime 370562537 :=
  certified_prime (a:=3) (f:=[(2, 3), (89, 1), (101, 1), (5153, 1)]) (.cons p2 (.cons p89 (.cons p101 (.cons p5153 .nil)))) (by decide +kernel)
private theorem row4811 : Covered 4811 4812 :=
  one (certified_pair (j:=4811) (d:=39) p370562459 p370562537 (by decide +kernel))
private theorem p7723 : Nat.Prime 7723 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (11, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p30893 : Nat.Prime 30893 :=
  certified_prime (a:=2) (f:=[(2, 2), (7723, 1)]) (.cons p2 (.cons p7723 .nil)) (by decide +kernel)
private theorem p1544651 : Nat.Prime 1544651 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (30893, 1)]) (.cons p2 (.cons p5 (.cons p30893 .nil))) (by decide +kernel)
private theorem p12357209 : Nat.Prime 12357209 :=
  certified_prime (a:=3) (f:=[(2, 3), (1544651, 1)]) (.cons p2 (.cons p1544651 .nil)) (by decide +kernel)
private theorem p370716271 : Nat.Prime 370716271 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (12357209, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p12357209 .nil)))) (by decide +kernel)
private theorem p370716757 : Nat.Prime 370716757 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (17, 1), (347, 1), (5237, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p347 (.cons p5237 .nil))))) (by decide +kernel)
private theorem row4812 : Covered 4812 4813 :=
  one (certified_pair (j:=4812) (d:=243) p370716271 p370716757 (by decide +kernel))
private theorem p50023 : Nat.Prime 50023 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (397, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p397 .nil)))) (by decide +kernel)
private theorem p370870523 : Nat.Prime 370870523 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (337, 1), (50023, 1)]) (.cons p2 (.cons p11 (.cons p337 (.cons p50023 .nil)))) (by decide +kernel)
private theorem p5039 : Nat.Prime 5039 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 1), (229, 1)]) (.cons p2 (.cons p11 (.cons p229 .nil))) (by decide +kernel)
private theorem p1854353 : Nat.Prime 1854353 :=
  certified_prime (a:=3) (f:=[(2, 4), (23, 1), (5039, 1)]) (.cons p2 (.cons p23 (.cons p5039 .nil))) (by decide +kernel)
private theorem p370870601 : Nat.Prime 370870601 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (1854353, 1)]) (.cons p2 (.cons p5 (.cons p1854353 .nil))) (by decide +kernel)
private theorem row4813 : Covered 4813 4814 :=
  one (certified_pair (j:=4813) (d:=39) p370870523 p370870601 (by decide +kernel))
private theorem p16273 : Nat.Prime 16273 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 2), (113, 1)]) (.cons p2 (.cons p3 (.cons p113 .nil))) (by decide +kernel)
private theorem p37102441 : Nat.Prime 37102441 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (5, 1), (19, 1), (16273, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p16273 .nil))))) (by decide +kernel)
private theorem p371024411 : Nat.Prime 371024411 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (37102441, 1)]) (.cons p2 (.cons p5 (.cons p37102441 .nil))) (by decide +kernel)
private theorem p92203 : Nat.Prime 92203 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 2), (127, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p127 .nil)))) (by decide +kernel)
private theorem p371024873 : Nat.Prime 371024873 :=
  certified_prime (a:=3) (f:=[(2, 3), (503, 1), (92203, 1)]) (.cons p2 (.cons p503 (.cons p92203 .nil))) (by decide +kernel)
private theorem row4814 : Covered 4814 4815 :=
  one (certified_pair (j:=4814) (d:=231) p371024411 p371024873 (by decide +kernel))
private theorem p371178331 : Nat.Prime 371178331 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (41, 1), (523, 1), (577, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 (.cons p523 (.cons p577 .nil)))))) (by decide +kernel)
private theorem p37357 : Nat.Prime 37357 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (11, 1), (283, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p283 .nil)))) (by decide +kernel)
private theorem p15465799 : Nat.Prime 15465799 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (23, 1), (37357, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p37357 .nil)))) (by decide +kernel)
private theorem p371179177 : Nat.Prime 371179177 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (15465799, 1)]) (.cons p2 (.cons p3 (.cons p15465799 .nil))) (by decide +kernel)
private theorem row4815 : Covered 4815 4816 :=
  one (certified_pair (j:=4815) (d:=423) p371178331 p371179177 (by decide +kernel))
private theorem p3677 : Nat.Prime 3677 :=
  certified_prime (a:=2) (f:=[(2, 2), (919, 1)]) (.cons p2 (.cons p919 .nil)) (by decide +kernel)
private theorem p25247 : Nat.Prime 25247 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (971, 1)]) (.cons p2 (.cons p13 (.cons p971 .nil))) (by decide +kernel)
private theorem p371332877 : Nat.Prime 371332877 :=
  certified_prime (a:=2) (f:=[(2, 2), (3677, 1), (25247, 1)]) (.cons p2 (.cons p3677 (.cons p25247 .nil))) (by decide +kernel)
private theorem p4817 : Nat.Prime 4817 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (43, 1)]) (.cons p2 (.cons p7 (.cons p43 .nil))) (by decide +kernel)
private theorem p16878769 : Nat.Prime 16878769 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (73, 1), (4817, 1)]) (.cons p2 (.cons p3 (.cons p73 (.cons p4817 .nil)))) (by decide +kernel)
private theorem p371332919 : Nat.Prime 371332919 :=
  certified_prime (a:=22) (f:=[(2, 1), (11, 1), (16878769, 1)]) (.cons p2 (.cons p11 (.cons p16878769 .nil))) (by decide +kernel)
private theorem row4816 : Covered 4816 4817 :=
  one (certified_pair (j:=4816) (d:=21) p371332877 p371332919 (by decide +kernel))
private theorem p371486891 : Nat.Prime 371486891 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (17, 1), (43, 1), (89, 1), (571, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p43 (.cons p89 (.cons p571 .nil)))))) (by decide +kernel)
private theorem p66337 : Nat.Prime 66337 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (691, 1)]) (.cons p2 (.cons p3 (.cons p691 .nil))) (by decide +kernel)
private theorem p6633701 : Nat.Prime 6633701 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (66337, 1)]) (.cons p2 (.cons p5 (.cons p66337 .nil))) (by decide +kernel)
private theorem p371487257 : Nat.Prime 371487257 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (6633701, 1)]) (.cons p2 (.cons p7 (.cons p6633701 .nil))) (by decide +kernel)
private theorem row4817 : Covered 4817 4818 :=
  one (certified_pair (j:=4817) (d:=183) p371486891 p371487257 (by decide +kernel))
private theorem p430139 : Nat.Prime 430139 :=
  certified_prime (a:=2) (f:=[(2, 1), (431, 1), (499, 1)]) (.cons p2 (.cons p431 (.cons p499 .nil))) (by decide +kernel)
private theorem p61940017 : Nat.Prime 61940017 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (430139, 1)]) (.cons p2 (.cons p3 (.cons p430139 .nil))) (by decide +kernel)
private theorem p371640103 : Nat.Prime 371640103 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (61940017, 1)]) (.cons p2 (.cons p3 (.cons p61940017 .nil))) (by decide +kernel)
private theorem p1523 : Nat.Prime 1523 :=
  certified_prime (a:=2) (f:=[(2, 1), (761, 1)]) (.cons p2 (.cons p761 .nil)) (by decide +kernel)
private theorem p371642461 : Nat.Prime 371642461 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 2), (83, 1), (1523, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p83 (.cons p1523 .nil)))))) (by decide +kernel)
private theorem row4818 : Covered 4818 4819 :=
  one (certified_pair (j:=4818) (d:=1179) p371640103 p371642461 (by decide +kernel))
private theorem p36251 : Nat.Prime 36251 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 4), (29, 1)]) (.cons p2 (.cons p5 (.cons p29 .nil))) (by decide +kernel)
private theorem p72503 : Nat.Prime 72503 :=
  certified_prime (a:=5) (f:=[(2, 1), (36251, 1)]) (.cons p2 (.cons p36251 .nil)) (by decide +kernel)
private theorem p185897693 : Nat.Prime 185897693 :=
  certified_prime (a:=2) (f:=[(2, 2), (641, 1), (72503, 1)]) (.cons p2 (.cons p641 (.cons p72503 .nil))) (by decide +kernel)
private theorem p371795387 : Nat.Prime 371795387 :=
  certified_prime (a:=2) (f:=[(2, 1), (185897693, 1)]) (.cons p2 (.cons p185897693 .nil)) (by decide +kernel)
private theorem p1409 : Nat.Prime 1409 :=
  certified_prime (a:=3) (f:=[(2, 7), (11, 1)]) (.cons p2 (.cons p11 .nil)) (by decide +kernel)
private theorem p46474457 : Nat.Prime 46474457 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (19, 1), (31, 1), (1409, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p31 (.cons p1409 .nil))))) (by decide +kernel)
private theorem p371795657 : Nat.Prime 371795657 :=
  certified_prime (a:=3) (f:=[(2, 3), (46474457, 1)]) (.cons p2 (.cons p46474457 .nil)) (by decide +kernel)
private theorem row4819 : Covered 4819 4820 :=
  one (certified_pair (j:=4819) (d:=135) p371795387 p371795657 (by decide +kernel))
private theorem p11399 : Nat.Prime 11399 :=
  certified_prime (a:=11) (f:=[(2, 1), (41, 1), (139, 1)]) (.cons p2 (.cons p41 (.cons p139 .nil))) (by decide +kernel)
private theorem p371949371 : Nat.Prime 371949371 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (13, 1), (251, 1), (11399, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p251 (.cons p11399 .nil))))) (by decide +kernel)
private theorem p21347 : Nat.Prime 21347 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (821, 1)]) (.cons p2 (.cons p13 (.cons p821 .nil))) (by decide +kernel)
private theorem p4226707 : Nat.Prime 4226707 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (11, 1), (21347, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p21347 .nil)))) (by decide +kernel)
private theorem p371950217 : Nat.Prime 371950217 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (4226707, 1)]) (.cons p2 (.cons p11 (.cons p4226707 .nil))) (by decide +kernel)
private theorem row4820 : Covered 4820 4821 :=
  one (certified_pair (j:=4820) (d:=423) p371949371 p371950217 (by decide +kernel))
private theorem p887 : Nat.Prime 887 :=
  certified_prime (a:=5) (f:=[(2, 1), (443, 1)]) (.cons p2 (.cons p443 .nil)) (by decide +kernel)
private theorem p372103597 : Nat.Prime 372103597 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (43, 1), (271, 1), (887, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p271 (.cons p887 .nil))))) (by decide +kernel)
private theorem p602111 : Nat.Prime 602111 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (19, 1), (3169, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p3169 .nil)))) (by decide +kernel)
private theorem p372104599 : Nat.Prime 372104599 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (103, 1), (602111, 1)]) (.cons p2 (.cons p3 (.cons p103 (.cons p602111 .nil)))) (by decide +kernel)
private theorem row4821 : Covered 4821 4822 :=
  one (certified_pair (j:=4821) (d:=501) p372103597 p372104599 (by decide +kernel))
private theorem p9091 : Nat.Prime 9091 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p101 .nil)))) (by decide +kernel)
private theorem p372258269 : Nat.Prime 372258269 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (353, 1), (9091, 1)]) (.cons p2 (.cons p29 (.cons p353 (.cons p9091 .nil)))) (by decide +kernel)
private theorem p108089 : Nat.Prime 108089 :=
  certified_prime (a:=6) (f:=[(2, 3), (59, 1), (229, 1)]) (.cons p2 (.cons p59 (.cons p229 .nil))) (by decide +kernel)
private theorem p4539739 : Nat.Prime 4539739 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (108089, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p108089 .nil)))) (by decide +kernel)
private theorem p372258599 : Nat.Prime 372258599 :=
  certified_prime (a:=11) (f:=[(2, 1), (41, 1), (4539739, 1)]) (.cons p2 (.cons p41 (.cons p4539739 .nil))) (by decide +kernel)
private theorem row4822 : Covered 4822 4823 :=
  one (certified_pair (j:=4822) (d:=165) p372258269 p372258599 (by decide +kernel))
private theorem p659 : Nat.Prime 659 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (47, 1)]) (.cons p2 (.cons p7 (.cons p47 .nil))) (by decide +kernel)
private theorem p47093 : Nat.Prime 47093 :=
  certified_prime (a:=2) (f:=[(2, 2), (61, 1), (193, 1)]) (.cons p2 (.cons p61 (.cons p193 .nil))) (by decide +kernel)
private theorem p282559 : Nat.Prime 282559 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (47093, 1)]) (.cons p2 (.cons p3 (.cons p47093 .nil))) (by decide +kernel)
private theorem p372412763 : Nat.Prime 372412763 :=
  certified_prime (a:=2) (f:=[(2, 1), (659, 1), (282559, 1)]) (.cons p2 (.cons p659 (.cons p282559 .nil))) (by decide +kernel)
private theorem p227081 : Nat.Prime 227081 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (7, 1), (811, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p811 .nil)))) (by decide +kernel)
private theorem p372412841 : Nat.Prime 372412841 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (41, 1), (227081, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p227081 .nil)))) (by decide +kernel)
private theorem row4823 : Covered 4823 4824 :=
  one (certified_pair (j:=4823) (d:=39) p372412763 p372412841 (by decide +kernel))
private theorem p7761799 : Nat.Prime 7761799 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (11, 1), (73, 1), (179, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p73 (.cons p179 .nil))))) (by decide +kernel)
private theorem p372566353 : Nat.Prime 372566353 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (7761799, 1)]) (.cons p2 (.cons p3 (.cons p7761799 .nil))) (by decide +kernel)
private theorem p3833 : Nat.Prime 3833 :=
  certified_prime (a:=3) (f:=[(2, 3), (479, 1)]) (.cons p2 (.cons p479 .nil)) (by decide +kernel)
private theorem p827929 : Nat.Prime 827929 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 3), (3833, 1)]) (.cons p2 (.cons p3 (.cons p3833 .nil))) (by decide +kernel)
private theorem p372568051 : Nat.Prime 372568051 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 2), (827929, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p827929 .nil)))) (by decide +kernel)
private theorem row4824 : Covered 4824 4825 :=
  one (certified_pair (j:=4824) (d:=849) p372566353 p372568051 (by decide +kernel))
private theorem p21379 : Nat.Prime 21379 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (509, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p509 .nil)))) (by decide +kernel)
private theorem p372721487 : Nat.Prime 372721487 :=
  certified_prime (a:=5) (f:=[(2, 1), (23, 1), (379, 1), (21379, 1)]) (.cons p2 (.cons p23 (.cons p379 (.cons p21379 .nil)))) (by decide +kernel)
private theorem p4297 : Nat.Prime 4297 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (179, 1)]) (.cons p2 (.cons p3 (.cons p179 .nil))) (by decide +kernel)
private theorem p4337 : Nat.Prime 4337 :=
  certified_prime (a:=3) (f:=[(2, 4), (271, 1)]) (.cons p2 (.cons p271 .nil)) (by decide +kernel)
private theorem p372721781 : Nat.Prime 372721781 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (4297, 1), (4337, 1)]) (.cons p2 (.cons p5 (.cons p4297 (.cons p4337 .nil)))) (by decide +kernel)
private theorem row4825 : Covered 4825 4826 :=
  one (certified_pair (j:=4825) (d:=147) p372721487 p372721781 (by decide +kernel))
private theorem p8929 : Nat.Prime 8929 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 2), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p803611 : Nat.Prime 803611 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (8929, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p8929 .nil)))) (by decide +kernel)
private theorem p186437753 : Nat.Prime 186437753 :=
  certified_prime (a:=3) (f:=[(2, 3), (29, 1), (803611, 1)]) (.cons p2 (.cons p29 (.cons p803611 .nil))) (by decide +kernel)
private theorem p372875507 : Nat.Prime 372875507 :=
  certified_prime (a:=2) (f:=[(2, 1), (186437753, 1)]) (.cons p2 (.cons p186437753 .nil)) (by decide +kernel)
private theorem p23304793 : Nat.Prime 23304793 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (7, 3), (19, 1), (149, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p149 .nil))))) (by decide +kernel)
private theorem p372876689 : Nat.Prime 372876689 :=
  certified_prime (a:=3) (f:=[(2, 4), (23304793, 1)]) (.cons p2 (.cons p23304793 .nil)) (by decide +kernel)
private theorem row4826 : Covered 4826 4827 :=
  one (certified_pair (j:=4826) (d:=591) p372875507 p372876689 (by decide +kernel))
private theorem p42467 : Nat.Prime 42467 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (1249, 1)]) (.cons p2 (.cons p17 (.cons p1249 .nil))) (by decide +kernel)
private theorem p373030129 : Nat.Prime 373030129 :=
  certified_prime (a:=14) (f:=[(2, 4), (3, 2), (61, 1), (42467, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p42467 .nil)))) (by decide +kernel)
private theorem p373031059 : Nat.Prime 373031059 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (157, 1), (461, 1), (859, 1)]) (.cons p2 (.cons p3 (.cons p157 (.cons p461 (.cons p859 .nil))))) (by decide +kernel)
private theorem row4827 : Covered 4827 4828 :=
  one (certified_pair (j:=4827) (d:=465) p373030129 p373031059 (by decide +kernel))
private theorem p1235711 : Nat.Prime 1235711 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (7, 1), (127, 1), (139, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p127 (.cons p139 .nil))))) (by decide +kernel)
private theorem p373184723 : Nat.Prime 373184723 :=
  certified_prime (a:=2) (f:=[(2, 1), (151, 1), (1235711, 1)]) (.cons p2 (.cons p151 (.cons p1235711 .nil))) (by decide +kernel)
private theorem p2687 : Nat.Prime 2687 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (79, 1)]) (.cons p2 (.cons p17 (.cons p79 .nil))) (by decide +kernel)
private theorem p37619 : Nat.Prime 37619 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (2687, 1)]) (.cons p2 (.cons p7 (.cons p2687 .nil))) (by decide +kernel)
private theorem p75239 : Nat.Prime 75239 :=
  certified_prime (a:=13) (f:=[(2, 1), (37619, 1)]) (.cons p2 (.cons p37619 .nil)) (by decide +kernel)
private theorem p4664819 : Nat.Prime 4664819 :=
  certified_prime (a:=2) (f:=[(2, 1), (31, 1), (75239, 1)]) (.cons p2 (.cons p31 (.cons p75239 .nil))) (by decide +kernel)
private theorem p373185521 : Nat.Prime 373185521 :=
  certified_prime (a:=6) (f:=[(2, 4), (5, 1), (4664819, 1)]) (.cons p2 (.cons p5 (.cons p4664819 .nil))) (by decide +kernel)
private theorem row4828 : Covered 4828 4829 :=
  one (certified_pair (j:=4828) (d:=399) p373184723 p373185521 (by decide +kernel))
private theorem p365303 : Nat.Prime 365303 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (97, 1), (269, 1)]) (.cons p2 (.cons p7 (.cons p97 (.cons p269 .nil)))) (by decide +kernel)
private theorem p373339667 : Nat.Prime 373339667 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (73, 1), (365303, 1)]) (.cons p2 (.cons p7 (.cons p73 (.cons p365303 .nil)))) (by decide +kernel)
private theorem p752701 : Nat.Prime 752701 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (5, 2), (13, 1), (193, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p193 .nil))))) (by decide +kernel)
private theorem p373339697 : Nat.Prime 373339697 :=
  certified_prime (a:=3) (f:=[(2, 4), (31, 1), (752701, 1)]) (.cons p2 (.cons p31 (.cons p752701 .nil))) (by decide +kernel)
private theorem row4829 : Covered 4829 4830 :=
  one (certified_pair (j:=4829) (d:=15) p373339667 p373339697 (by decide +kernel))
private theorem p19183 : Nat.Prime 19183 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (23, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p139 .nil)))) (by decide +kernel)
private theorem p373493011 : Nat.Prime 373493011 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (59, 1), (19183, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p59 (.cons p19183 .nil)))))) (by decide +kernel)
private theorem p288191 : Nat.Prime 288191 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (23, 1), (179, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p23 (.cons p179 .nil))))) (by decide +kernel)
private theorem p373495537 : Nat.Prime 373495537 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 4), (288191, 1)]) (.cons p2 (.cons p3 (.cons p288191 .nil))) (by decide +kernel)
private theorem row4830 : Covered 4830 4831 :=
  one (certified_pair (j:=4830) (d:=1263) p373493011 p373495537 (by decide +kernel))
private theorem p317189 : Nat.Prime 317189 :=
  certified_prime (a:=2) (f:=[(2, 2), (179, 1), (443, 1)]) (.cons p2 (.cons p179 (.cons p443 .nil))) (by decide +kernel)
private theorem p373648643 : Nat.Prime 373648643 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (31, 1), (317189, 1)]) (.cons p2 (.cons p19 (.cons p31 (.cons p317189 .nil)))) (by decide +kernel)
private theorem p373649153 : Nat.Prime 373649153 :=
  certified_prime (a:=3) (f:=[(2, 8), (53, 1), (27539, 1)]) (.cons p2 (.cons p53 (.cons p27539 .nil))) (by decide +kernel)
private theorem row4831 : Covered 4831 4832 :=
  one (certified_pair (j:=4831) (d:=255) p373648643 p373649153 (by decide +kernel))
private theorem p460349 : Nat.Prime 460349 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (41, 1), (401, 1)]) (.cons p2 (.cons p7 (.cons p41 (.cons p401 .nil)))) (by decide +kernel)
private theorem p373803389 : Nat.Prime 373803389 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (29, 1), (460349, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p460349 .nil)))) (by decide +kernel)
private theorem p7577 : Nat.Prime 7577 :=
  certified_prime (a:=3) (f:=[(2, 3), (947, 1)]) (.cons p2 (.cons p947 .nil)) (by decide +kernel)
private theorem p373803719 : Nat.Prime 373803719 :=
  certified_prime (a:=7) (f:=[(2, 1), (17, 1), (1451, 1), (7577, 1)]) (.cons p2 (.cons p17 (.cons p1451 (.cons p7577 .nil)))) (by decide +kernel)
private theorem row4832 : Covered 4832 4833 :=
  one (certified_pair (j:=4832) (d:=165) p373803389 p373803719 (by decide +kernel))
private theorem p881 : Nat.Prime 881 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (11, 1)]) (.cons p2 (.cons p5 (.cons p11 .nil))) (by decide +kernel)
private theorem p14149 : Nat.Prime 14149 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 3), (131, 1)]) (.cons p2 (.cons p3 (.cons p131 .nil))) (by decide +kernel)
private theorem p373958071 : Nat.Prime 373958071 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (881, 1), (14149, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p881 (.cons p14149 .nil))))) (by decide +kernel)
private theorem p373958413 : Nat.Prime 373958413 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (149, 1), (199, 1), (1051, 1)]) (.cons p2 (.cons p3 (.cons p149 (.cons p199 (.cons p1051 .nil))))) (by decide +kernel)
private theorem row4833 : Covered 4833 4834 :=
  one (certified_pair (j:=4833) (d:=171) p373958071 p373958413 (by decide +kernel))
private theorem p2153 : Nat.Prime 2153 :=
  certified_prime (a:=3) (f:=[(2, 3), (269, 1)]) (.cons p2 (.cons p269 .nil)) (by decide +kernel)
private theorem p51673 : Nat.Prime 51673 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (2153, 1)]) (.cons p2 (.cons p3 (.cons p2153 .nil))) (by decide +kernel)
private theorem p374112521 : Nat.Prime 374112521 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (181, 1), (51673, 1)]) (.cons p2 (.cons p5 (.cons p181 (.cons p51673 .nil)))) (by decide +kernel)
private theorem p26597 : Nat.Prime 26597 :=
  certified_prime (a:=2) (f:=[(2, 2), (61, 1), (109, 1)]) (.cons p2 (.cons p61 (.cons p109 .nil))) (by decide +kernel)
private theorem p374113403 : Nat.Prime 374113403 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (541, 1), (26597, 1)]) (.cons p2 (.cons p13 (.cons p541 (.cons p26597 .nil)))) (by decide +kernel)
private theorem row4834 : Covered 4834 4835 :=
  one (certified_pair (j:=4834) (d:=441) p374112521 p374113403 (by decide +kernel))
private theorem p5867 : Nat.Prime 5867 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (419, 1)]) (.cons p2 (.cons p7 (.cons p419 .nil))) (by decide +kernel)
private theorem p93566917 : Nat.Prime 93566917 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (443, 1), (5867, 1)]) (.cons p2 (.cons p3 (.cons p443 (.cons p5867 .nil)))) (by decide +kernel)
private theorem p374267669 : Nat.Prime 374267669 :=
  certified_prime (a:=2) (f:=[(2, 2), (93566917, 1)]) (.cons p2 (.cons p93566917 .nil)) (by decide +kernel)
private theorem p34501 : Nat.Prime 34501 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (5, 3), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 .nil)))) (by decide +kernel)
private theorem p414013 : Nat.Prime 414013 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (34501, 1)]) (.cons p2 (.cons p3 (.cons p34501 .nil))) (by decide +kernel)
private theorem p93566939 : Nat.Prime 93566939 :=
  certified_prime (a:=2) (f:=[(2, 1), (113, 1), (414013, 1)]) (.cons p2 (.cons p113 (.cons p414013 .nil))) (by decide +kernel)
private theorem p187133879 : Nat.Prime 187133879 :=
  certified_prime (a:=7) (f:=[(2, 1), (93566939, 1)]) (.cons p2 (.cons p93566939 .nil)) (by decide +kernel)
private theorem p374267759 : Nat.Prime 374267759 :=
  certified_prime (a:=13) (f:=[(2, 1), (187133879, 1)]) (.cons p2 (.cons p187133879 .nil)) (by decide +kernel)
private theorem row4835 : Covered 4835 4836 :=
  one (certified_pair (j:=4835) (d:=45) p374267669 p374267759 (by decide +kernel))
private theorem p2971607 : Nat.Prime 2971607 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (293, 1), (461, 1)]) (.cons p2 (.cons p11 (.cons p293 (.cons p461 .nil)))) (by decide +kernel)
private theorem p374422483 : Nat.Prime 374422483 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (2971607, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p2971607 .nil)))) (by decide +kernel)
private theorem p410551 : Nat.Prime 410551 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 2), (7, 1), (17, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p17 (.cons p23 .nil)))))) (by decide +kernel)
private theorem p374422513 : Nat.Prime 374422513 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (19, 1), (410551, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p410551 .nil)))) (by decide +kernel)
private theorem row4836 : Covered 4836 4837 :=
  one (certified_pair (j:=4836) (d:=15) p374422483 p374422513 (by decide +kernel))
private theorem p17351 : Nat.Prime 17351 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 2), (347, 1)]) (.cons p2 (.cons p5 (.cons p347 .nil))) (by decide +kernel)
private theorem p104107 : Nat.Prime 104107 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (17351, 1)]) (.cons p2 (.cons p3 (.cons p17351 .nil))) (by decide +kernel)
private theorem p374576987 : Nat.Prime 374576987 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (257, 1), (104107, 1)]) (.cons p2 (.cons p7 (.cons p257 (.cons p104107 .nil)))) (by decide +kernel)
private theorem p1543 : Nat.Prime 1543 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (257, 1)]) (.cons p2 (.cons p3 (.cons p257 .nil))) (by decide +kernel)
private theorem p6173 : Nat.Prime 6173 :=
  certified_prime (a:=2) (f:=[(2, 2), (1543, 1)]) (.cons p2 (.cons p1543 .nil)) (by decide +kernel)
private theorem p374577641 : Nat.Prime 374577641 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (37, 1), (41, 1), (6173, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p41 (.cons p6173 .nil))))) (by decide +kernel)
private theorem row4837 : Covered 4837 4838 :=
  one (certified_pair (j:=4837) (d:=327) p374576987 p374577641 (by decide +kernel))
private theorem p3499 : Nat.Prime 3499 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p53 .nil)))) (by decide +kernel)
private theorem p13997 : Nat.Prime 13997 :=
  certified_prime (a:=2) (f:=[(2, 2), (3499, 1)]) (.cons p2 (.cons p3499 .nil)) (by decide +kernel)
private theorem p83983 : Nat.Prime 83983 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (13997, 1)]) (.cons p2 (.cons p3 (.cons p13997 .nil))) (by decide +kernel)
private theorem p374732147 : Nat.Prime 374732147 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (97, 1), (83983, 1)]) (.cons p2 (.cons p23 (.cons p97 (.cons p83983 .nil)))) (by decide +kernel)
private theorem p257371 : Nat.Prime 257371 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (23, 1), (373, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p373 .nil))))) (by decide +kernel)
private theorem p374732177 : Nat.Prime 374732177 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (13, 1), (257371, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p257371 .nil)))) (by decide +kernel)
private theorem row4838 : Covered 4838 4839 :=
  one (certified_pair (j:=4838) (d:=15) p374732147 p374732177 (by decide +kernel))
private theorem p446293 : Nat.Prime 446293 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (7, 2), (11, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p23 .nil))))) (by decide +kernel)
private theorem p374886121 : Nat.Prime 374886121 :=
  certified_prime (a:=41) (f:=[(2, 3), (3, 1), (5, 1), (7, 1), (446293, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p446293 .nil))))) (by decide +kernel)
private theorem p206209 : Nat.Prime 206209 :=
  certified_prime (a:=7) (f:=[(2, 7), (3, 2), (179, 1)]) (.cons p2 (.cons p3 (.cons p179 .nil))) (by decide +kernel)
private theorem p374887963 : Nat.Prime 374887963 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (101, 1), (206209, 1)]) (.cons p2 (.cons p3 (.cons p101 (.cons p206209 .nil)))) (by decide +kernel)
private theorem row4839 : Covered 4839 4840 :=
  one (certified_pair (j:=4839) (d:=921) p374886121 p374887963 (by decide +kernel))
private theorem p30119 : Nat.Prime 30119 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 1), (37, 2)]) (.cons p2 (.cons p11 (.cons p37 .nil))) (by decide +kernel)
private theorem p375041789 : Nat.Prime 375041789 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (283, 1), (30119, 1)]) (.cons p2 (.cons p11 (.cons p283 (.cons p30119 .nil)))) (by decide +kernel)
private theorem p17047369 : Nat.Prime 17047369 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 3), (13, 2), (467, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p467 .nil)))) (by decide +kernel)
private theorem p375042119 : Nat.Prime 375042119 :=
  certified_prime (a:=7) (f:=[(2, 1), (11, 1), (17047369, 1)]) (.cons p2 (.cons p11 (.cons p17047369 .nil))) (by decide +kernel)
private theorem row4840 : Covered 4840 4841 :=
  one (certified_pair (j:=4840) (d:=165) p375041789 p375042119 (by decide +kernel))
private theorem p62201 : Nat.Prime 62201 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (311, 1)]) (.cons p2 (.cons p5 (.cons p311 .nil))) (by decide +kernel)
private theorem p375196433 : Nat.Prime 375196433 :=
  certified_prime (a:=3) (f:=[(2, 4), (13, 1), (29, 1), (62201, 1)]) (.cons p2 (.cons p13 (.cons p29 (.cons p62201 .nil)))) (by decide +kernel)
private theorem p997 : Nat.Prime 997 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p83 .nil))) (by decide +kernel)
private theorem p3989 : Nat.Prime 3989 :=
  certified_prime (a:=2) (f:=[(2, 2), (997, 1)]) (.cons p2 (.cons p997 .nil)) (by decide +kernel)
private theorem p375197363 : Nat.Prime 375197363 :=
  certified_prime (a:=2) (f:=[(2, 1), (131, 1), (359, 1), (3989, 1)]) (.cons p2 (.cons p131 (.cons p359 (.cons p3989 .nil)))) (by decide +kernel)
private theorem row4841 : Covered 4841 4842 :=
  one (certified_pair (j:=4841) (d:=465) p375196433 p375197363 (by decide +kernel))
private theorem p4943 : Nat.Prime 4943 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (353, 1)]) (.cons p2 (.cons p7 (.cons p353 .nil))) (by decide +kernel)
private theorem p375351649 : Nat.Prime 375351649 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 1), (7, 1), (113, 1), (4943, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p113 (.cons p4943 .nil))))) (by decide +kernel)
private theorem p22129 : Nat.Prime 22129 :=
  certified_prime (a:=19) (f:=[(2, 4), (3, 1), (461, 1)]) (.cons p2 (.cons p3 (.cons p461 .nil))) (by decide +kernel)
private theorem p375352099 : Nat.Prime 375352099 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (257, 1), (22129, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p257 (.cons p22129 .nil))))) (by decide +kernel)
private theorem row4842 : Covered 4842 4843 :=
  one (certified_pair (j:=4842) (d:=225) p375351649 p375352099 (by decide +kernel))
private theorem p37550581 : Nat.Prime 37550581 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (107, 1), (5849, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p107 (.cons p5849 .nil))))) (by decide +kernel)
private theorem p375505811 : Nat.Prime 375505811 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (37550581, 1)]) (.cons p2 (.cons p5 (.cons p37550581 .nil))) (by decide +kernel)
private theorem p1613 : Nat.Prime 1613 :=
  certified_prime (a:=3) (f:=[(2, 2), (13, 1), (31, 1)]) (.cons p2 (.cons p13 (.cons p31 .nil))) (by decide +kernel)
private theorem p241951 : Nat.Prime 241951 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (1613, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1613 .nil)))) (by decide +kernel)
private theorem p375507953 : Nat.Prime 375507953 :=
  certified_prime (a:=3) (f:=[(2, 4), (97, 1), (241951, 1)]) (.cons p2 (.cons p97 (.cons p241951 .nil))) (by decide +kernel)
private theorem row4843 : Covered 4843 4844 :=
  one (certified_pair (j:=4843) (d:=1071) p375505811 p375507953 (by decide +kernel))
private theorem p3391 : Nat.Prime 3391 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p113 .nil)))) (by decide +kernel)
private theorem p375661763 : Nat.Prime 375661763 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (41, 1), (193, 1), (3391, 1)]) (.cons p2 (.cons p7 (.cons p41 (.cons p193 (.cons p3391 .nil))))) (by decide +kernel)
private theorem p146743 : Nat.Prime 146743 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (37, 1), (661, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p661 .nil)))) (by decide +kernel)
private theorem p375662081 : Nat.Prime 375662081 :=
  certified_prime (a:=3) (f:=[(2, 9), (5, 1), (146743, 1)]) (.cons p2 (.cons p5 (.cons p146743 .nil))) (by decide +kernel)
private theorem row4844 : Covered 4844 4845 :=
  one (certified_pair (j:=4844) (d:=159) p375661763 p375662081 (by decide +kernel))
private theorem p21211 : Nat.Prime 21211 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p101 .nil))))) (by decide +kernel)
private theorem p375816499 : Nat.Prime 375816499 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (2953, 1), (21211, 1)]) (.cons p2 (.cons p3 (.cons p2953 (.cons p21211 .nil)))) (by decide +kernel)
private theorem p147727 : Nat.Prime 147727 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (29, 1), (283, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p283 .nil)))) (by decide +kernel)
private theorem p375817489 : Nat.Prime 375817489 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (53, 1), (147727, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p147727 .nil)))) (by decide +kernel)
private theorem row4845 : Covered 4845 4846 :=
  one (certified_pair (j:=4845) (d:=495) p375816499 p375817489 (by decide +kernel))
private theorem p343667 : Nat.Prime 343667 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (31, 1), (241, 1)]) (.cons p2 (.cons p23 (.cons p31 (.cons p241 .nil)))) (by decide +kernel)
private theorem p375971699 : Nat.Prime 375971699 :=
  certified_prime (a:=2) (f:=[(2, 1), (547, 1), (343667, 1)]) (.cons p2 (.cons p547 (.cons p343667 .nil))) (by decide +kernel)
private theorem p1039 : Nat.Prime 1039 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (173, 1)]) (.cons p2 (.cons p3 (.cons p173 .nil))) (by decide +kernel)
private theorem p91433 : Nat.Prime 91433 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (1039, 1)]) (.cons p2 (.cons p11 (.cons p1039 .nil))) (by decide +kernel)
private theorem p375972497 : Nat.Prime 375972497 :=
  certified_prime (a:=3) (f:=[(2, 4), (257, 1), (91433, 1)]) (.cons p2 (.cons p257 (.cons p91433 .nil))) (by decide +kernel)
private theorem row4846 : Covered 4846 4847 :=
  one (certified_pair (j:=4846) (d:=399) p375971699 p375972497 (by decide +kernel))
private theorem p7451 : Nat.Prime 7451 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (149, 1)]) (.cons p2 (.cons p5 (.cons p149 .nil))) (by decide +kernel)
private theorem p376126481 : Nat.Prime 376126481 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (631, 1), (7451, 1)]) (.cons p2 (.cons p5 (.cons p631 (.cons p7451 .nil)))) (by decide +kernel)
private theorem p409 : Nat.Prime 409 :=
  certified_prime (a:=21) (f:=[(2, 3), (3, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p110431 : Nat.Prime 110431 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (5, 1), (409, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p409 .nil)))) (by decide +kernel)
private theorem p376127987 : Nat.Prime 376127987 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (131, 1), (110431, 1)]) (.cons p2 (.cons p13 (.cons p131 (.cons p110431 .nil)))) (by decide +kernel)
private theorem row4847 : Covered 4847 4848 :=
  one (certified_pair (j:=4847) (d:=753) p376126481 p376127987 (by decide +kernel))
private theorem p89591 : Nat.Prime 89591 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (17, 2), (31, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p31 .nil)))) (by decide +kernel)
private theorem p376282201 : Nat.Prime 376282201 :=
  certified_prime (a:=37) (f:=[(2, 3), (3, 1), (5, 2), (7, 1), (89591, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p89591 .nil))))) (by decide +kernel)
private theorem p4721 : Nat.Prime 4721 :=
  certified_prime (a:=6) (f:=[(2, 4), (5, 1), (59, 1)]) (.cons p2 (.cons p5 (.cons p59 .nil))) (by decide +kernel)
private theorem p20904589 : Nat.Prime 20904589 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (41, 1), (4721, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p4721 .nil)))) (by decide +kernel)
private theorem p376282603 : Nat.Prime 376282603 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (20904589, 1)]) (.cons p2 (.cons p3 (.cons p20904589 .nil))) (by decide +kernel)
private theorem row4848 : Covered 4848 4849 :=
  one (certified_pair (j:=4848) (d:=201) p376282201 p376282603 (by decide +kernel))
private theorem p1109 : Nat.Prime 1109 :=
  certified_prime (a:=2) (f:=[(2, 2), (277, 1)]) (.cons p2 (.cons p277 .nil)) (by decide +kernel)
private theorem p15527 : Nat.Prime 15527 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (1109, 1)]) (.cons p2 (.cons p7 (.cons p1109 .nil))) (by decide +kernel)
private theorem p590027 : Nat.Prime 590027 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (15527, 1)]) (.cons p2 (.cons p19 (.cons p15527 .nil))) (by decide +kernel)
private theorem p376437227 : Nat.Prime 376437227 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (29, 1), (590027, 1)]) (.cons p2 (.cons p11 (.cons p29 (.cons p590027 .nil)))) (by decide +kernel)
private theorem p2741 : Nat.Prime 2741 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (137, 1)]) (.cons p2 (.cons p5 (.cons p137 .nil))) (by decide +kernel)
private theorem p2861 : Nat.Prime 2861 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p17167 : Nat.Prime 17167 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (2861, 1)]) (.cons p2 (.cons p3 (.cons p2861 .nil))) (by decide +kernel)
private theorem p376437977 : Nat.Prime 376437977 :=
  certified_prime (a:=3) (f:=[(2, 3), (2741, 1), (17167, 1)]) (.cons p2 (.cons p2741 (.cons p17167 .nil))) (by decide +kernel)
private theorem row4849 : Covered 4849 4850 :=
  one (certified_pair (j:=4849) (d:=375) p376437227 p376437977 (by decide +kernel))
private theorem p11768513 : Nat.Prime 11768513 :=
  certified_prime (a:=3) (f:=[(2, 6), (7, 1), (109, 1), (241, 1)]) (.cons p2 (.cons p7 (.cons p109 (.cons p241 .nil)))) (by decide +kernel)
private theorem p376592417 : Nat.Prime 376592417 :=
  certified_prime (a:=3) (f:=[(2, 5), (11768513, 1)]) (.cons p2 (.cons p11768513 .nil)) (by decide +kernel)
private theorem p136943 : Nat.Prime 136943 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (23, 1), (229, 1)]) (.cons p2 (.cons p13 (.cons p23 (.cons p229 .nil)))) (by decide +kernel)
private theorem p376593251 : Nat.Prime 376593251 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 3), (11, 1), (136943, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p136943 .nil)))) (by decide +kernel)
private theorem row4850 : Covered 4850 4851 :=
  one (certified_pair (j:=4850) (d:=417) p376592417 p376593251 (by decide +kernel))
private theorem p98419 : Nat.Prime 98419 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (47, 1), (349, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p349 .nil)))) (by decide +kernel)
private theorem p376747933 : Nat.Prime 376747933 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (11, 1), (29, 1), (98419, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p29 (.cons p98419 .nil))))) (by decide +kernel)
private theorem p4219 : Nat.Prime 4219 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (19, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p37 .nil)))) (by decide +kernel)
private theorem p376748263 : Nat.Prime 376748263 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (11, 2), (41, 1), (4219, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p41 (.cons p4219 .nil))))) (by decide +kernel)
private theorem row4851 : Covered 4851 4852 :=
  one (certified_pair (j:=4851) (d:=165) p376747933 p376748263 (by decide +kernel))
private theorem p272329 : Nat.Prime 272329 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (7, 1), (1621, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1621 .nil)))) (by decide +kernel)
private theorem p376903337 : Nat.Prime 376903337 :=
  certified_prime (a:=3) (f:=[(2, 3), (173, 1), (272329, 1)]) (.cons p2 (.cons p173 (.cons p272329 .nil))) (by decide +kernel)
private theorem p376903451 : Nat.Prime 376903451 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (7, 1), (11, 1), (223, 1), (439, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p223 (.cons p439 .nil)))))) (by decide +kernel)
private theorem row4852 : Covered 4852 4853 :=
  one (certified_pair (j:=4852) (d:=57) p376903337 p376903451 (by decide +kernel))
private theorem p5923 : Nat.Prime 5923 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p47 .nil)))) (by decide +kernel)
private theorem p37705819 : Nat.Prime 37705819 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1061, 1), (5923, 1)]) (.cons p2 (.cons p3 (.cons p1061 (.cons p5923 .nil)))) (by decide +kernel)
private theorem p377058191 : Nat.Prime 377058191 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (37705819, 1)]) (.cons p2 (.cons p5 (.cons p37705819 .nil))) (by decide +kernel)
private theorem p9973 : Nat.Prime 9973 :=
  certified_prime (a:=11) (f:=[(2, 2), (3, 2), (277, 1)]) (.cons p2 (.cons p3 (.cons p277 .nil))) (by decide +kernel)
private theorem p5544989 : Nat.Prime 5544989 :=
  certified_prime (a:=2) (f:=[(2, 2), (139, 1), (9973, 1)]) (.cons p2 (.cons p139 (.cons p9973 .nil))) (by decide +kernel)
private theorem p377059253 : Nat.Prime 377059253 :=
  certified_prime (a:=5) (f:=[(2, 2), (17, 1), (5544989, 1)]) (.cons p2 (.cons p17 (.cons p5544989 .nil))) (by decide +kernel)
private theorem row4853 : Covered 4853 4854 :=
  one (certified_pair (j:=4853) (d:=531) p377058191 p377059253 (by decide +kernel))
private theorem p22721 : Nat.Prime 22721 :=
  certified_prime (a:=3) (f:=[(2, 6), (5, 1), (71, 1)]) (.cons p2 (.cons p5 (.cons p71 .nil))) (by decide +kernel)
private theorem p377214043 : Nat.Prime 377214043 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (2767, 1), (22721, 1)]) (.cons p2 (.cons p3 (.cons p2767 (.cons p22721 .nil)))) (by decide +kernel)
private theorem p377214121 : Nat.Prime 377214121 :=
  certified_prime (a:=26) (f:=[(2, 3), (3, 2), (5, 1), (109, 1), (9613, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p109 (.cons p9613 .nil))))) (by decide +kernel)
private theorem row4854 : Covered 4854 4855 :=
  one (certified_pair (j:=4854) (d:=39) p377214043 p377214121 (by decide +kernel))
private theorem p1237 : Nat.Prime 1237 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p103 .nil))) (by decide +kernel)
private theorem p719 : Nat.Prime 719 :=
  certified_prime (a:=11) (f:=[(2, 1), (359, 1)]) (.cons p2 (.cons p359 .nil)) (by decide +kernel)
private theorem p1439 : Nat.Prime 1439 :=
  certified_prime (a:=7) (f:=[(2, 1), (719, 1)]) (.cons p2 (.cons p719 .nil)) (by decide +kernel)
private theorem p377369117 : Nat.Prime 377369117 :=
  certified_prime (a:=2) (f:=[(2, 2), (53, 1), (1237, 1), (1439, 1)]) (.cons p2 (.cons p53 (.cons p1237 (.cons p1439 .nil)))) (by decide +kernel)
private theorem p3631 : Nat.Prime 3631 :=
  certified_prime (a:=15) (f:=[(2, 1), (3, 1), (5, 1), (11, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p377369831 : Nat.Prime 377369831 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (19, 1), (547, 1), (3631, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p547 (.cons p3631 .nil))))) (by decide +kernel)
private theorem row4855 : Covered 4855 4856 :=
  one (certified_pair (j:=4855) (d:=357) p377369117 p377369831 (by decide +kernel))
private theorem p9721 : Nat.Prime 9721 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 5), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p377524757 : Nat.Prime 377524757 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (19, 1), (73, 1), (9721, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p73 (.cons p9721 .nil))))) (by decide +kernel)
private theorem p5479 : Nat.Prime 5479 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p83 .nil)))) (by decide +kernel)
private theorem p17160229 : Nat.Prime 17160229 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 3), (29, 1), (5479, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p5479 .nil)))) (by decide +kernel)
private theorem p377525039 : Nat.Prime 377525039 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 1), (17160229, 1)]) (.cons p2 (.cons p11 (.cons p17160229 .nil))) (by decide +kernel)
private theorem row4856 : Covered 4856 4857 :=
  one (certified_pair (j:=4856) (d:=141) p377524757 p377525039 (by decide +kernel))
private theorem p104911 : Nat.Prime 104911 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (269, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p269 .nil))))) (by decide +kernel)
private theorem p629467 : Nat.Prime 629467 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (104911, 1)]) (.cons p2 (.cons p3 (.cons p104911 .nil))) (by decide +kernel)
private theorem p2517869 : Nat.Prime 2517869 :=
  certified_prime (a:=2) (f:=[(2, 2), (629467, 1)]) (.cons p2 (.cons p629467 .nil)) (by decide +kernel)
private theorem p377680351 : Nat.Prime 377680351 :=
  certified_prime (a:=15) (f:=[(2, 1), (3, 1), (5, 2), (2517869, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2517869 .nil)))) (by decide +kernel)
private theorem p377680357 : Nat.Prime 377680357 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (41, 2), (79, 2)]) (.cons p2 (.cons p3 (.cons p41 (.cons p79 .nil)))) (by decide +kernel)
private theorem row4857 : Covered 4857 4858 :=
  one (certified_pair (j:=4857) (d:=3) p377680351 p377680357 (by decide +kernel))
private theorem p7523 : Nat.Prime 7523 :=
  certified_prime (a:=2) (f:=[(2, 1), (3761, 1)]) (.cons p2 (.cons p3761 .nil)) (by decide +kernel)
private theorem p646979 : Nat.Prime 646979 :=
  certified_prime (a:=2) (f:=[(2, 1), (43, 1), (7523, 1)]) (.cons p2 (.cons p43 (.cons p7523 .nil))) (by decide +kernel)
private theorem p377835737 : Nat.Prime 377835737 :=
  certified_prime (a:=3) (f:=[(2, 3), (73, 1), (646979, 1)]) (.cons p2 (.cons p73 (.cons p646979 .nil))) (by decide +kernel)
private theorem p1093 : Nat.Prime 1093 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p4373 : Nat.Prime 4373 :=
  certified_prime (a:=2) (f:=[(2, 2), (1093, 1)]) (.cons p2 (.cons p1093 .nil)) (by decide +kernel)
private theorem p43201 : Nat.Prime 43201 :=
  certified_prime (a:=23) (f:=[(2, 6), (3, 3), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p377835947 : Nat.Prime 377835947 :=
  certified_prime (a:=2) (f:=[(2, 1), (4373, 1), (43201, 1)]) (.cons p2 (.cons p4373 (.cons p43201 .nil))) (by decide +kernel)
private theorem row4858 : Covered 4858 4859 :=
  one (certified_pair (j:=4858) (d:=105) p377835737 p377835947 (by decide +kernel))
private theorem p23624431 : Nat.Prime 23624431 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (811, 1), (971, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p811 (.cons p971 .nil))))) (by decide +kernel)
private theorem p377990897 : Nat.Prime 377990897 :=
  certified_prime (a:=3) (f:=[(2, 4), (23624431, 1)]) (.cons p2 (.cons p23624431 .nil)) (by decide +kernel)
private theorem p9323 : Nat.Prime 9323 :=
  certified_prime (a:=2) (f:=[(2, 1), (59, 1), (79, 1)]) (.cons p2 (.cons p59 (.cons p79 .nil))) (by decide +kernel)
private theorem p3374927 : Nat.Prime 3374927 :=
  certified_prime (a:=5) (f:=[(2, 1), (181, 1), (9323, 1)]) (.cons p2 (.cons p181 (.cons p9323 .nil))) (by decide +kernel)
private theorem p188995913 : Nat.Prime 188995913 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (3374927, 1)]) (.cons p2 (.cons p7 (.cons p3374927 .nil))) (by decide +kernel)
private theorem p377991827 : Nat.Prime 377991827 :=
  certified_prime (a:=2) (f:=[(2, 1), (188995913, 1)]) (.cons p2 (.cons p188995913 .nil)) (by decide +kernel)
private theorem row4859 : Covered 4859 4860 :=
  one (certified_pair (j:=4859) (d:=465) p377990897 p377991827 (by decide +kernel))
private theorem p2819 : Nat.Prime 2819 :=
  certified_prime (a:=2) (f:=[(2, 1), (1409, 1)]) (.cons p2 (.cons p1409 .nil)) (by decide +kernel)
private theorem p378146299 : Nat.Prime 378146299 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (79, 1), (283, 1), (2819, 1)]) (.cons p2 (.cons p3 (.cons p79 (.cons p283 (.cons p2819 .nil))))) (by decide +kernel)
private theorem p53051 : Nat.Prime 53051 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 2), (1061, 1)]) (.cons p2 (.cons p5 (.cons p1061 .nil))) (by decide +kernel)
private theorem p378147529 : Nat.Prime 378147529 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 4), (11, 1), (53051, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p53051 .nil)))) (by decide +kernel)
private theorem row4860 : Covered 4860 4861 :=
  one (certified_pair (j:=4860) (d:=615) p378146299 p378147529 (by decide +kernel))
private theorem p4759 : Nat.Prime 4759 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p61 .nil)))) (by decide +kernel)
private theorem p378302429 : Nat.Prime 378302429 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (17, 1), (167, 1), (4759, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p167 (.cons p4759 .nil))))) (by decide +kernel)
private theorem p378302567 : Nat.Prime 378302567 :=
  certified_prime (a:=5) (f:=[(2, 1), (107, 1), (1063, 1), (1663, 1)]) (.cons p2 (.cons p107 (.cons p1063 (.cons p1663 .nil)))) (by decide +kernel)
private theorem row4861 : Covered 4861 4862 :=
  one (certified_pair (j:=4861) (d:=69) p378302429 p378302567 (by decide +kernel))
private theorem p2126167 : Nat.Prime 2126167 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (23, 1), (31, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 (.cons p31 (.cons p71 .nil)))))) (by decide +kernel)
private theorem p378457727 : Nat.Prime 378457727 :=
  certified_prime (a:=5) (f:=[(2, 1), (89, 1), (2126167, 1)]) (.cons p2 (.cons p89 (.cons p2126167 .nil))) (by decide +kernel)
private theorem p108131 : Nat.Prime 108131 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (11, 1), (983, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p983 .nil)))) (by decide +kernel)
private theorem p378458501 : Nat.Prime 378458501 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 3), (7, 1), (108131, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p108131 .nil)))) (by decide +kernel)
private theorem row4862 : Covered 4862 4863 :=
  one (certified_pair (j:=4862) (d:=387) p378457727 p378458501 (by decide +kernel))
private theorem p1231 : Nat.Prime 1231 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 .nil)))) (by decide +kernel)
private theorem p2441 : Nat.Prime 2441 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (61, 1)]) (.cons p2 (.cons p5 (.cons p61 .nil))) (by decide +kernel)
private theorem p378613747 : Nat.Prime 378613747 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (1231, 1), (2441, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1231 (.cons p2441 .nil))))) (by decide +kernel)
private theorem p52237 : Nat.Prime 52237 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (1451, 1)]) (.cons p2 (.cons p3 (.cons p1451 .nil))) (by decide +kernel)
private theorem p378613777 : Nat.Prime 378613777 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (151, 1), (52237, 1)]) (.cons p2 (.cons p3 (.cons p151 (.cons p52237 .nil)))) (by decide +kernel)
private theorem row4863 : Covered 4863 4864 :=
  one (certified_pair (j:=4863) (d:=15) p378613747 p378613777 (by decide +kernel))
private theorem p1861 : Nat.Prime 1861 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 .nil)))) (by decide +kernel)
private theorem p20353 : Nat.Prime 20353 :=
  certified_prime (a:=5) (f:=[(2, 7), (3, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p53 .nil))) (by decide +kernel)
private theorem p378769331 : Nat.Prime 378769331 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (1861, 1), (20353, 1)]) (.cons p2 (.cons p5 (.cons p1861 (.cons p20353 .nil)))) (by decide +kernel)
private theorem p46327 : Nat.Prime 46327 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (1103, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1103 .nil)))) (by decide +kernel)
private theorem p378769553 : Nat.Prime 378769553 :=
  certified_prime (a:=5) (f:=[(2, 4), (7, 1), (73, 1), (46327, 1)]) (.cons p2 (.cons p7 (.cons p73 (.cons p46327 .nil)))) (by decide +kernel)
private theorem row4864 : Covered 4864 4865 :=
  one (certified_pair (j:=4864) (d:=111) p378769331 p378769553 (by decide +kernel))
private theorem p3191 : Nat.Prime 3191 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (11, 1), (29, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p29 .nil)))) (by decide +kernel)
private theorem p4241 : Nat.Prime 4241 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (53, 1)]) (.cons p2 (.cons p5 (.cons p53 .nil))) (by decide +kernel)
private theorem p378924869 : Nat.Prime 378924869 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (3191, 1), (4241, 1)]) (.cons p2 (.cons p7 (.cons p3191 (.cons p4241 .nil)))) (by decide +kernel)
private theorem p2539 : Nat.Prime 2539 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p378925439 : Nat.Prime 378925439 :=
  certified_prime (a:=7) (f:=[(2, 1), (71, 1), (1051, 1), (2539, 1)]) (.cons p2 (.cons p71 (.cons p1051 (.cons p2539 .nil)))) (by decide +kernel)
private theorem row4865 : Covered 4865 4866 :=
  one (certified_pair (j:=4865) (d:=285) p378924869 p378925439 (by decide +kernel))
private theorem p1279 : Nat.Prime 1279 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (71, 1)]) (.cons p2 (.cons p3 (.cons p71 .nil))) (by decide +kernel)
private theorem p8233 : Nat.Prime 8233 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (7, 3)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p63180043 : Nat.Prime 63180043 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1279, 1), (8233, 1)]) (.cons p2 (.cons p3 (.cons p1279 (.cons p8233 .nil)))) (by decide +kernel)
private theorem p379080259 : Nat.Prime 379080259 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (63180043, 1)]) (.cons p2 (.cons p3 (.cons p63180043 .nil))) (by decide +kernel)
private theorem p2903 : Nat.Prime 2903 :=
  certified_prime (a:=5) (f:=[(2, 1), (1451, 1)]) (.cons p2 (.cons p1451 .nil)) (by decide +kernel)
private theorem p5807 : Nat.Prime 5807 :=
  certified_prime (a:=5) (f:=[(2, 1), (2903, 1)]) (.cons p2 (.cons p2903 .nil)) (by decide +kernel)
private theorem p987191 : Nat.Prime 987191 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (17, 1), (5807, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p5807 .nil)))) (by decide +kernel)
private theorem p1974383 : Nat.Prime 1974383 :=
  certified_prime (a:=5) (f:=[(2, 1), (987191, 1)]) (.cons p2 (.cons p987191 .nil)) (by decide +kernel)
private theorem p379081537 : Nat.Prime 379081537 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1), (1974383, 1)]) (.cons p2 (.cons p3 (.cons p1974383 .nil))) (by decide +kernel)
private theorem row4866 : Covered 4866 4867 :=
  one (certified_pair (j:=4866) (d:=639) p379080259 p379081537 (by decide +kernel))
private theorem p2204863 : Nat.Prime 2204863 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 2), (3037, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p3037 .nil)))) (by decide +kernel)
private theorem p379236437 : Nat.Prime 379236437 :=
  certified_prime (a:=2) (f:=[(2, 2), (43, 1), (2204863, 1)]) (.cons p2 (.cons p43 (.cons p2204863 .nil))) (by decide +kernel)
private theorem p11351 : Nat.Prime 11351 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (227, 1)]) (.cons p2 (.cons p5 (.cons p227 .nil))) (by decide +kernel)
private theorem p379236911 : Nat.Prime 379236911 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (13, 1), (257, 1), (11351, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p257 (.cons p11351 .nil))))) (by decide +kernel)
private theorem row4867 : Covered 4867 4868 :=
  one (certified_pair (j:=4867) (d:=237) p379236437 p379236911 (by decide +kernel))
private theorem p1949 : Nat.Prime 1949 :=
  certified_prime (a:=2) (f:=[(2, 2), (487, 1)]) (.cons p2 (.cons p487 .nil)) (by decide +kernel)
private theorem p9733 : Nat.Prime 9733 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (811, 1)]) (.cons p2 (.cons p3 (.cons p811 .nil))) (by decide +kernel)
private theorem p379392341 : Nat.Prime 379392341 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (1949, 1), (9733, 1)]) (.cons p2 (.cons p5 (.cons p1949 (.cons p9733 .nil)))) (by decide +kernel)
private theorem p27099473 : Nat.Prime 27099473 :=
  certified_prime (a:=3) (f:=[(2, 4), (19, 1), (97, 1), (919, 1)]) (.cons p2 (.cons p19 (.cons p97 (.cons p919 .nil)))) (by decide +kernel)
private theorem p379392623 : Nat.Prime 379392623 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (27099473, 1)]) (.cons p2 (.cons p7 (.cons p27099473 .nil))) (by decide +kernel)
private theorem row4868 : Covered 4868 4869 :=
  one (certified_pair (j:=4868) (d:=141) p379392341 p379392623 (by decide +kernel))
private theorem p63257917 : Nat.Prime 63257917 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (19, 1), (41, 1), (67, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p41 (.cons p67 (.cons p101 .nil)))))) (by decide +kernel)
private theorem p379547503 : Nat.Prime 379547503 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (63257917, 1)]) (.cons p2 (.cons p3 (.cons p63257917 .nil))) (by decide +kernel)
private theorem p3797 : Nat.Prime 3797 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (73, 1)]) (.cons p2 (.cons p13 (.cons p73 .nil))) (by decide +kernel)
private theorem p372107 : Nat.Prime 372107 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 2), (3797, 1)]) (.cons p2 (.cons p7 (.cons p3797 .nil))) (by decide +kernel)
private theorem p379549141 : Nat.Prime 379549141 :=
  certified_prime (a:=22) (f:=[(2, 2), (3, 1), (5, 1), (17, 1), (372107, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p372107 .nil))))) (by decide +kernel)
private theorem row4869 : Covered 4869 4870 :=
  one (certified_pair (j:=4869) (d:=819) p379547503 p379549141 (by decide +kernel))
private theorem p1695107 : Nat.Prime 1695107 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 4), (353, 1)]) (.cons p2 (.cons p7 (.cons p353 .nil))) (by decide +kernel)
private theorem p379703969 : Nat.Prime 379703969 :=
  certified_prime (a:=3) (f:=[(2, 5), (7, 1), (1695107, 1)]) (.cons p2 (.cons p7 (.cons p1695107 .nil))) (by decide +kernel)
private theorem p2281 : Nat.Prime 2281 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p11167777 : Nat.Prime 11167777 :=
  certified_prime (a:=10) (f:=[(2, 5), (3, 2), (17, 1), (2281, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p2281 .nil)))) (by decide +kernel)
private theorem p379704419 : Nat.Prime 379704419 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (11167777, 1)]) (.cons p2 (.cons p17 (.cons p11167777 .nil))) (by decide +kernel)
private theorem row4870 : Covered 4870 4871 :=
  one (certified_pair (j:=4870) (d:=225) p379703969 p379704419 (by decide +kernel))
private theorem p4549 : Nat.Prime 4549 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (379, 1)]) (.cons p2 (.cons p3 (.cons p379 .nil))) (by decide +kernel)
private theorem p189929849 : Nat.Prime 189929849 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (307, 1), (4549, 1)]) (.cons p2 (.cons p17 (.cons p307 (.cons p4549 .nil)))) (by decide +kernel)
private theorem p379859699 : Nat.Prime 379859699 :=
  certified_prime (a:=2) (f:=[(2, 1), (189929849, 1)]) (.cons p2 (.cons p189929849 .nil)) (by decide +kernel)
private theorem p2237 : Nat.Prime 2237 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (43, 1)]) (.cons p2 (.cons p13 (.cons p43 .nil))) (by decide +kernel)
private theorem p10613 : Nat.Prime 10613 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (379, 1)]) (.cons p2 (.cons p7 (.cons p379 .nil))) (by decide +kernel)
private theorem p379860497 : Nat.Prime 379860497 :=
  certified_prime (a:=3) (f:=[(2, 4), (2237, 1), (10613, 1)]) (.cons p2 (.cons p2237 (.cons p10613 .nil))) (by decide +kernel)
private theorem row4871 : Covered 4871 4872 :=
  one (certified_pair (j:=4871) (d:=399) p379859699 p379860497 (by decide +kernel))
private theorem p380016001 : Nat.Prime 380016001 :=
  certified_prime (a:=11) (f:=[(2, 7), (3, 2), (5, 3), (7, 1), (13, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 (.cons p29 .nil)))))) (by decide +kernel)
private theorem p483481 : Nat.Prime 483481 :=
  certified_prime (a:=23) (f:=[(2, 3), (3, 2), (5, 1), (17, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p79 .nil))))) (by decide +kernel)
private theorem p380016067 : Nat.Prime 380016067 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (131, 1), (483481, 1)]) (.cons p2 (.cons p3 (.cons p131 (.cons p483481 .nil)))) (by decide +kernel)
private theorem row4872 : Covered 4872 4873 :=
  one (certified_pair (j:=4872) (d:=33) p380016001 p380016067 (by decide +kernel))
private theorem p380171747 : Nat.Prime 380171747 :=
  certified_prime (a:=2) (f:=[(2, 1), (163, 1), (971, 1), (1201, 1)]) (.cons p2 (.cons p163 (.cons p971 (.cons p1201 .nil)))) (by decide +kernel)
private theorem p58237 : Nat.Prime 58237 :=
  certified_prime (a:=15) (f:=[(2, 2), (3, 1), (23, 1), (211, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p211 .nil)))) (by decide +kernel)
private theorem p349423 : Nat.Prime 349423 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (58237, 1)]) (.cons p2 (.cons p3 (.cons p58237 .nil))) (by decide +kernel)
private theorem p11880383 : Nat.Prime 11880383 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (349423, 1)]) (.cons p2 (.cons p17 (.cons p349423 .nil))) (by decide +kernel)
private theorem p380172257 : Nat.Prime 380172257 :=
  certified_prime (a:=3) (f:=[(2, 5), (11880383, 1)]) (.cons p2 (.cons p11880383 .nil)) (by decide +kernel)
private theorem row4873 : Covered 4873 4874 :=
  one (certified_pair (j:=4873) (d:=255) p380171747 p380172257 (by decide +kernel))
private theorem p3929 : Nat.Prime 3929 :=
  certified_prime (a:=3) (f:=[(2, 3), (491, 1)]) (.cons p2 (.cons p491 .nil)) (by decide +kernel)
private theorem p785801 : Nat.Prime 785801 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (3929, 1)]) (.cons p2 (.cons p5 (.cons p3929 .nil))) (by decide +kernel)
private theorem p190163843 : Nat.Prime 190163843 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 2), (785801, 1)]) (.cons p2 (.cons p11 (.cons p785801 .nil))) (by decide +kernel)
private theorem p380327687 : Nat.Prime 380327687 :=
  certified_prime (a:=5) (f:=[(2, 1), (190163843, 1)]) (.cons p2 (.cons p190163843 .nil)) (by decide +kernel)
private theorem p8707 : Nat.Prime 8707 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (1451, 1)]) (.cons p2 (.cons p3 (.cons p1451 .nil))) (by decide +kernel)
private theorem p87071 : Nat.Prime 87071 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (8707, 1)]) (.cons p2 (.cons p5 (.cons p8707 .nil))) (by decide +kernel)
private theorem p174143 : Nat.Prime 174143 :=
  certified_prime (a:=5) (f:=[(2, 1), (87071, 1)]) (.cons p2 (.cons p87071 .nil)) (by decide +kernel)
private theorem p95082079 : Nat.Prime 95082079 :=
  certified_prime (a:=35) (f:=[(2, 1), (3, 1), (7, 1), (13, 1), (174143, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p174143 .nil))))) (by decide +kernel)
private theorem p380328317 : Nat.Prime 380328317 :=
  certified_prime (a:=2) (f:=[(2, 2), (95082079, 1)]) (.cons p2 (.cons p95082079 .nil)) (by decide +kernel)
private theorem row4874 : Covered 4874 4875 :=
  one (certified_pair (j:=4874) (d:=315) p380327687 p380328317 (by decide +kernel))
private theorem p380484001 : Nat.Prime 380484001 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 3), (5, 3), (13, 1), (271, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p271 .nil))))) (by decide +kernel)
private theorem p2749 : Nat.Prime 2749 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (229, 1)]) (.cons p2 (.cons p3 (.cons p229 .nil))) (by decide +kernel)
private theorem p802709 : Nat.Prime 802709 :=
  certified_prime (a:=2) (f:=[(2, 2), (73, 1), (2749, 1)]) (.cons p2 (.cons p73 (.cons p2749 .nil))) (by decide +kernel)
private theorem p380484067 : Nat.Prime 380484067 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (79, 1), (802709, 1)]) (.cons p2 (.cons p3 (.cons p79 (.cons p802709 .nil)))) (by decide +kernel)
private theorem row4875 : Covered 4875 4876 :=
  one (certified_pair (j:=4875) (d:=33) p380484001 p380484067 (by decide +kernel))
private theorem p6263 : Nat.Prime 6263 :=
  certified_prime (a:=5) (f:=[(2, 1), (31, 1), (101, 1)]) (.cons p2 (.cons p31 (.cons p101 .nil))) (by decide +kernel)
private theorem p380640089 : Nat.Prime 380640089 :=
  certified_prime (a:=3) (f:=[(2, 3), (71, 1), (107, 1), (6263, 1)]) (.cons p2 (.cons p71 (.cons p107 (.cons p6263 .nil)))) (by decide +kernel)
private theorem p28087 : Nat.Prime 28087 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (31, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p151 .nil)))) (by decide +kernel)
private theorem p112349 : Nat.Prime 112349 :=
  certified_prime (a:=2) (f:=[(2, 2), (28087, 1)]) (.cons p2 (.cons p28087 .nil)) (by decide +kernel)
private theorem p224699 : Nat.Prime 224699 :=
  certified_prime (a:=2) (f:=[(2, 1), (112349, 1)]) (.cons p2 (.cons p112349 .nil)) (by decide +kernel)
private theorem p380640107 : Nat.Prime 380640107 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (11, 2), (224699, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p224699 .nil)))) (by decide +kernel)
private theorem row4876 : Covered 4876 4877 :=
  one (certified_pair (j:=4876) (d:=9) p380640089 p380640107 (by decide +kernel))
private theorem p550283 : Nat.Prime 550283 :=
  certified_prime (a:=2) (f:=[(2, 1), (503, 1), (547, 1)]) (.cons p2 (.cons p503 (.cons p547 .nil))) (by decide +kernel)
private theorem p380795837 : Nat.Prime 380795837 :=
  certified_prime (a:=2) (f:=[(2, 2), (173, 1), (550283, 1)]) (.cons p2 (.cons p173 (.cons p550283 .nil))) (by decide +kernel)
private theorem p1511 : Nat.Prime 1511 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (151, 1)]) (.cons p2 (.cons p5 (.cons p151 .nil))) (by decide +kernel)
private theorem p18133 : Nat.Prime 18133 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (1511, 1)]) (.cons p2 (.cons p3 (.cons p1511 .nil))) (by decide +kernel)
private theorem p108799 : Nat.Prime 108799 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (18133, 1)]) (.cons p2 (.cons p3 (.cons p18133 .nil))) (by decide +kernel)
private theorem p7615931 : Nat.Prime 7615931 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (108799, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p108799 .nil)))) (by decide +kernel)
private theorem p380796551 : Nat.Prime 380796551 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 2), (7615931, 1)]) (.cons p2 (.cons p5 (.cons p7615931 .nil))) (by decide +kernel)
private theorem row4877 : Covered 4877 4878 :=
  one (certified_pair (j:=4877) (d:=357) p380795837 p380796551 (by decide +kernel))
private theorem p380952073 : Nat.Prime 380952073 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 6), (83, 1), (787, 1)]) (.cons p2 (.cons p3 (.cons p83 (.cons p787 .nil)))) (by decide +kernel)
private theorem p152993 : Nat.Prime 152993 :=
  certified_prime (a:=3) (f:=[(2, 5), (7, 1), (683, 1)]) (.cons p2 (.cons p7 (.cons p683 .nil))) (by decide +kernel)
private theorem p380952571 : Nat.Prime 380952571 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (83, 1), (152993, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p83 (.cons p152993 .nil))))) (by decide +kernel)
private theorem row4878 : Covered 4878 4879 :=
  one (certified_pair (j:=4878) (d:=249) p380952073 p380952571 (by decide +kernel))
private theorem p8741 : Nat.Prime 8741 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (19, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p23 .nil)))) (by decide +kernel)
private theorem p19055381 : Nat.Prime 19055381 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (109, 1), (8741, 1)]) (.cons p2 (.cons p5 (.cons p109 (.cons p8741 .nil)))) (by decide +kernel)
private theorem p381107621 : Nat.Prime 381107621 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (19055381, 1)]) (.cons p2 (.cons p5 (.cons p19055381 .nil))) (by decide +kernel)
private theorem p20233 : Nat.Prime 20233 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (281, 1)]) (.cons p2 (.cons p3 (.cons p281 .nil))) (by decide +kernel)
private theorem p687923 : Nat.Prime 687923 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (20233, 1)]) (.cons p2 (.cons p17 (.cons p20233 .nil))) (by decide +kernel)
private theorem p381109343 : Nat.Prime 381109343 :=
  certified_prime (a:=5) (f:=[(2, 1), (277, 1), (687923, 1)]) (.cons p2 (.cons p277 (.cons p687923 .nil))) (by decide +kernel)
private theorem row4879 : Covered 4879 4880 :=
  one (certified_pair (j:=4879) (d:=861) p381107621 p381109343 (by decide +kernel))
private theorem p381264407 : Nat.Prime 381264407 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 2), (443, 1), (1489, 1)]) (.cons p2 (.cons p17 (.cons p443 (.cons p1489 .nil)))) (by decide +kernel)
private theorem p57943 : Nat.Prime 57943 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 3), (29, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p37 .nil)))) (by decide +kernel)
private theorem p381264941 : Nat.Prime 381264941 :=
  certified_prime (a:=10) (f:=[(2, 2), (5, 1), (7, 1), (47, 1), (57943, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p47 (.cons p57943 .nil))))) (by decide +kernel)
private theorem row4880 : Covered 4880 4881 :=
  one (certified_pair (j:=4880) (d:=267) p381264407 p381264941 (by decide +kernel))
private theorem p1361 : Nat.Prime 1361 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p17 .nil))) (by decide +kernel)
private theorem p10889 : Nat.Prime 10889 :=
  certified_prime (a:=3) (f:=[(2, 3), (1361, 1)]) (.cons p2 (.cons p1361 .nil)) (by decide +kernel)
private theorem p457339 : Nat.Prime 457339 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (10889, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p10889 .nil)))) (by decide +kernel)
private theorem p381420727 : Nat.Prime 381420727 :=
  certified_prime (a:=17) (f:=[(2, 1), (3, 1), (139, 1), (457339, 1)]) (.cons p2 (.cons p3 (.cons p139 (.cons p457339 .nil)))) (by decide +kernel)
private theorem p10181 : Nat.Prime 10181 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (509, 1)]) (.cons p2 (.cons p5 (.cons p509 .nil))) (by decide +kernel)
private theorem p4540727 : Nat.Prime 4540727 :=
  certified_prime (a:=5) (f:=[(2, 1), (223, 1), (10181, 1)]) (.cons p2 (.cons p223 (.cons p10181 .nil))) (by decide +kernel)
private theorem p381421069 : Nat.Prime 381421069 :=
  certified_prime (a:=11) (f:=[(2, 2), (3, 1), (7, 1), (4540727, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p4540727 .nil)))) (by decide +kernel)
private theorem row4881 : Covered 4881 4882 :=
  one (certified_pair (j:=4881) (d:=171) p381420727 p381421069 (by decide +kernel))
private theorem p64109 : Nat.Prime 64109 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (31, 1), (47, 1)]) (.cons p2 (.cons p11 (.cons p31 (.cons p47 .nil)))) (by decide +kernel)
private theorem p3974759 : Nat.Prime 3974759 :=
  certified_prime (a:=17) (f:=[(2, 1), (31, 1), (64109, 1)]) (.cons p2 (.cons p31 (.cons p64109 .nil))) (by decide +kernel)
private theorem p95394217 : Nat.Prime 95394217 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (3974759, 1)]) (.cons p2 (.cons p3 (.cons p3974759 .nil))) (by decide +kernel)
private theorem p381576869 : Nat.Prime 381576869 :=
  certified_prime (a:=2) (f:=[(2, 2), (95394217, 1)]) (.cons p2 (.cons p95394217 .nil)) (by decide +kernel)
private theorem p877 : Nat.Prime 877 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p73 .nil))) (by decide +kernel)
private theorem p19777 : Nat.Prime 19777 :=
  certified_prime (a:=11) (f:=[(2, 6), (3, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p103 .nil))) (by decide +kernel)
private theorem p381577439 : Nat.Prime 381577439 :=
  certified_prime (a:=17) (f:=[(2, 1), (11, 1), (877, 1), (19777, 1)]) (.cons p2 (.cons p11 (.cons p877 (.cons p19777 .nil)))) (by decide +kernel)
private theorem row4882 : Covered 4882 4883 :=
  one (certified_pair (j:=4882) (d:=285) p381576869 p381577439 (by decide +kernel))
private theorem p110969 : Nat.Prime 110969 :=
  certified_prime (a:=6) (f:=[(2, 3), (11, 1), (13, 1), (97, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p97 .nil)))) (by decide +kernel)
private theorem p381733361 : Nat.Prime 381733361 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (43, 1), (110969, 1)]) (.cons p2 (.cons p5 (.cons p43 (.cons p110969 .nil)))) (by decide +kernel)
private theorem p1021 : Nat.Prime 1021 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p9839 : Nat.Prime 9839 :=
  certified_prime (a:=7) (f:=[(2, 1), (4919, 1)]) (.cons p2 (.cons p4919 .nil)) (by decide +kernel)
private theorem p381733523 : Nat.Prime 381733523 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (1021, 1), (9839, 1)]) (.cons p2 (.cons p19 (.cons p1021 (.cons p9839 .nil)))) (by decide +kernel)
private theorem row4883 : Covered 4883 4884 :=
  one (certified_pair (j:=4883) (d:=81) p381733361 p381733523 (by decide +kernel))
private theorem p1627 : Nat.Prime 1627 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (271, 1)]) (.cons p2 (.cons p3 (.cons p271 .nil))) (by decide +kernel)
private theorem p1591207 : Nat.Prime 1591207 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (163, 1), (1627, 1)]) (.cons p2 (.cons p3 (.cons p163 (.cons p1627 .nil)))) (by decide +kernel)
private theorem p381889681 : Nat.Prime 381889681 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 1), (1591207, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1591207 .nil)))) (by decide +kernel)
private theorem p208001 : Nat.Prime 208001 :=
  certified_prime (a:=3) (f:=[(2, 7), (5, 3), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p63648307 : Nat.Prime 63648307 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (17, 1), (208001, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p208001 .nil)))) (by decide +kernel)
private theorem p381889843 : Nat.Prime 381889843 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (63648307, 1)]) (.cons p2 (.cons p3 (.cons p63648307 .nil))) (by decide +kernel)
private theorem row4884 : Covered 4884 4885 :=
  one (certified_pair (j:=4884) (d:=81) p381889681 p381889843 (by decide +kernel))
private theorem p382045949 : Nat.Prime 382045949 :=
  certified_prime (a:=2) (f:=[(2, 2), (139, 1), (673, 1), (1021, 1)]) (.cons p2 (.cons p139 (.cons p673 (.cons p1021 .nil)))) (by decide +kernel)
private theorem p30593 : Nat.Prime 30593 :=
  certified_prime (a:=3) (f:=[(2, 7), (239, 1)]) (.cons p2 (.cons p239 .nil)) (by decide +kernel)
private theorem p428303 : Nat.Prime 428303 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (30593, 1)]) (.cons p2 (.cons p7 (.cons p30593 .nil))) (by decide +kernel)
private theorem p191023139 : Nat.Prime 191023139 :=
  certified_prime (a:=2) (f:=[(2, 1), (223, 1), (428303, 1)]) (.cons p2 (.cons p223 (.cons p428303 .nil))) (by decide +kernel)
private theorem p382046279 : Nat.Prime 382046279 :=
  certified_prime (a:=19) (f:=[(2, 1), (191023139, 1)]) (.cons p2 (.cons p191023139 .nil)) (by decide +kernel)
private theorem row4885 : Covered 4885 4886 :=
  one (certified_pair (j:=4885) (d:=165) p382045949 p382046279 (by decide +kernel))
private theorem p401473 : Nat.Prime 401473 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 2), (17, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p41 .nil)))) (by decide +kernel)
private theorem p382202297 : Nat.Prime 382202297 :=
  certified_prime (a:=5) (f:=[(2, 3), (7, 1), (17, 1), (401473, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p401473 .nil)))) (by decide +kernel)
private theorem p32297 : Nat.Prime 32297 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (367, 1)]) (.cons p2 (.cons p11 (.cons p367 .nil))) (by decide +kernel)
private theorem p382202699 : Nat.Prime 382202699 :=
  certified_prime (a:=2) (f:=[(2, 1), (61, 1), (97, 1), (32297, 1)]) (.cons p2 (.cons p61 (.cons p97 (.cons p32297 .nil)))) (by decide +kernel)
private theorem row4886 : Covered 4886 4887 :=
  one (certified_pair (j:=4886) (d:=201) p382202297 p382202699 (by decide +kernel))
private theorem p5793313 : Nat.Prime 5793313 :=
  certified_prime (a:=10) (f:=[(2, 5), (3, 1), (7, 1), (37, 1), (233, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p37 (.cons p233 .nil))))) (by decide +kernel)
private theorem p382358659 : Nat.Prime 382358659 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (5793313, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p5793313 .nil)))) (by decide +kernel)
private theorem p331909 : Nat.Prime 331909 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (17, 1), (1627, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p1627 .nil)))) (by decide +kernel)
private theorem p382359169 : Nat.Prime 382359169 :=
  certified_prime (a:=7) (f:=[(2, 7), (3, 2), (331909, 1)]) (.cons p2 (.cons p3 (.cons p331909 .nil))) (by decide +kernel)
private theorem row4887 : Covered 4887 4888 :=
  one (certified_pair (j:=4887) (d:=255) p382358659 p382359169 (by decide +kernel))
private theorem p3181 : Nat.Prime 3181 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (5, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p53 .nil)))) (by decide +kernel)
private theorem p382515251 : Nat.Prime 382515251 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 3), (13, 1), (37, 1), (3181, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p37 (.cons p3181 .nil))))) (by decide +kernel)
private theorem p8179 : Nat.Prime 8179 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (29, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p47 .nil)))) (by decide +kernel)
private theorem p382515473 : Nat.Prime 382515473 :=
  certified_prime (a:=3) (f:=[(2, 4), (37, 1), (79, 1), (8179, 1)]) (.cons p2 (.cons p37 (.cons p79 (.cons p8179 .nil)))) (by decide +kernel)
private theorem row4888 : Covered 4888 4889 :=
  one (certified_pair (j:=4888) (d:=111) p382515251 p382515473 (by decide +kernel))
private theorem p883 : Nat.Prime 883 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 2)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p824723 : Nat.Prime 824723 :=
  certified_prime (a:=2) (f:=[(2, 1), (467, 1), (883, 1)]) (.cons p2 (.cons p467 (.cons p883 .nil))) (by decide +kernel)
private theorem p382671473 : Nat.Prime 382671473 :=
  certified_prime (a:=3) (f:=[(2, 4), (29, 1), (824723, 1)]) (.cons p2 (.cons p29 (.cons p824723 .nil))) (by decide +kernel)
private theorem p9661 : Nat.Prime 9661 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p23 .nil))))) (by decide +kernel)
private theorem p382672211 : Nat.Prime 382672211 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (17, 1), (233, 1), (9661, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p233 (.cons p9661 .nil))))) (by decide +kernel)
private theorem row4889 : Covered 4889 4890 :=
  one (certified_pair (j:=4889) (d:=369) p382671473 p382672211 (by decide +kernel))
private theorem p382827901 : Nat.Prime 382827901 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 2), (7, 1), (13, 1), (37, 1), (379, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 (.cons p37 (.cons p379 .nil))))))) (by decide +kernel)
private theorem p95803 : Nat.Prime 95803 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (2281, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p2281 .nil)))) (by decide +kernel)
private theorem p21268267 : Nat.Prime 21268267 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (37, 1), (95803, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p95803 .nil)))) (by decide +kernel)
private theorem p382828807 : Nat.Prime 382828807 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (21268267, 1)]) (.cons p2 (.cons p3 (.cons p21268267 .nil))) (by decide +kernel)
private theorem row4890 : Covered 4890 4891 :=
  one (certified_pair (j:=4890) (d:=453) p382827901 p382828807 (by decide +kernel))
private theorem p2089 : Nat.Prime 2089 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p2957 : Nat.Prime 2957 :=
  certified_prime (a:=2) (f:=[(2, 2), (739, 1)]) (.cons p2 (.cons p739 .nil)) (by decide +kernel)
private theorem p382984727 : Nat.Prime 382984727 :=
  certified_prime (a:=5) (f:=[(2, 1), (31, 1), (2089, 1), (2957, 1)]) (.cons p2 (.cons p31 (.cons p2089 (.cons p2957 .nil)))) (by decide +kernel)
private theorem p23027 : Nat.Prime 23027 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (397, 1)]) (.cons p2 (.cons p29 (.cons p397 .nil))) (by decide +kernel)
private theorem p95746267 : Nat.Prime 95746267 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 3), (7, 1), (11, 1), (23027, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p23027 .nil))))) (by decide +kernel)
private theorem p382985069 : Nat.Prime 382985069 :=
  certified_prime (a:=2) (f:=[(2, 2), (95746267, 1)]) (.cons p2 (.cons p95746267 .nil)) (by decide +kernel)
private theorem row4891 : Covered 4891 4892 :=
  one (certified_pair (j:=4891) (d:=171) p382984727 p382985069 (by decide +kernel))
private theorem p8287 : Nat.Prime 8287 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1381, 1)]) (.cons p2 (.cons p3 (.cons p1381 .nil))) (by decide +kernel)
private theorem p5779 : Nat.Prime 5779 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (107, 1)]) (.cons p2 (.cons p3 (.cons p107 .nil))) (by decide +kernel)
private theorem p23117 : Nat.Prime 23117 :=
  certified_prime (a:=2) (f:=[(2, 2), (5779, 1)]) (.cons p2 (.cons p5779 .nil)) (by decide +kernel)
private theorem p383141159 : Nat.Prime 383141159 :=
  certified_prime (a:=7) (f:=[(2, 1), (8287, 1), (23117, 1)]) (.cons p2 (.cons p8287 (.cons p23117 .nil))) (by decide +kernel)
private theorem p2663 : Nat.Prime 2663 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 3)]) (.cons p2 (.cons p11 .nil)) (by decide +kernel)
private theorem p35969 : Nat.Prime 35969 :=
  certified_prime (a:=3) (f:=[(2, 7), (281, 1)]) (.cons p2 (.cons p281 .nil)) (by decide +kernel)
private theorem p383141789 : Nat.Prime 383141789 :=
  certified_prime (a:=2) (f:=[(2, 2), (2663, 1), (35969, 1)]) (.cons p2 (.cons p2663 (.cons p35969 .nil))) (by decide +kernel)
private theorem row4892 : Covered 4892 4893 :=
  one (certified_pair (j:=4892) (d:=315) p383141159 p383141789 (by decide +kernel))
private theorem p383297527 : Nat.Prime 383297527 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (19, 2), (61, 1), (967, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p61 (.cons p967 .nil))))) (by decide +kernel)
private theorem p45179 : Nat.Prime 45179 :=
  certified_prime (a:=6) (f:=[(2, 1), (7, 2), (461, 1)]) (.cons p2 (.cons p7 (.cons p461 .nil))) (by decide +kernel)
private theorem p383298637 : Nat.Prime 383298637 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (101, 1), (45179, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p101 (.cons p45179 .nil))))) (by decide +kernel)
private theorem row4893 : Covered 4893 4894 :=
  one (certified_pair (j:=4893) (d:=555) p383297527 p383298637 (by decide +kernel))
private theorem p54779 : Nat.Prime 54779 :=
  certified_prime (a:=2) (f:=[(2, 1), (61, 1), (449, 1)]) (.cons p2 (.cons p61 (.cons p449 .nil))) (by decide +kernel)
private theorem p1095581 : Nat.Prime 1095581 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (54779, 1)]) (.cons p2 (.cons p5 (.cons p54779 .nil))) (by decide +kernel)
private theorem p383453351 : Nat.Prime 383453351 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (7, 1), (1095581, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p1095581 .nil)))) (by decide +kernel)
private theorem p521 : Nat.Prime 521 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p4168001 : Nat.Prime 4168001 :=
  certified_prime (a:=3) (f:=[(2, 6), (5, 3), (521, 1)]) (.cons p2 (.cons p5 (.cons p521 .nil))) (by decide +kernel)
private theorem p383456093 : Nat.Prime 383456093 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 1), (4168001, 1)]) (.cons p2 (.cons p23 (.cons p4168001 .nil))) (by decide +kernel)
private theorem row4894 : Covered 4894 4895 :=
  one (certified_pair (j:=4894) (d:=1371) p383453351 p383456093 (by decide +kernel))
private theorem p110233 : Nat.Prime 110233 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 2), (1531, 1)]) (.cons p2 (.cons p3 (.cons p1531 .nil))) (by decide +kernel)
private theorem p3306991 : Nat.Prime 3306991 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (110233, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p110233 .nil)))) (by decide +kernel)
private theorem p191805479 : Nat.Prime 191805479 :=
  certified_prime (a:=13) (f:=[(2, 1), (29, 1), (3306991, 1)]) (.cons p2 (.cons p29 (.cons p3306991 .nil))) (by decide +kernel)
private theorem p383610959 : Nat.Prime 383610959 :=
  certified_prime (a:=7) (f:=[(2, 1), (191805479, 1)]) (.cons p2 (.cons p191805479 .nil)) (by decide +kernel)
private theorem p31957 : Nat.Prime 31957 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (2663, 1)]) (.cons p2 (.cons p3 (.cons p2663 .nil))) (by decide +kernel)
private theorem p383611829 : Nat.Prime 383611829 :=
  certified_prime (a:=2) (f:=[(2, 2), (3001, 1), (31957, 1)]) (.cons p2 (.cons p3001 (.cons p31957 .nil))) (by decide +kernel)
private theorem row4895 : Covered 4895 4896 :=
  one (certified_pair (j:=4895) (d:=435) p383610959 p383611829 (by decide +kernel))
private theorem p857 : Nat.Prime 857 :=
  certified_prime (a:=3) (f:=[(2, 3), (107, 1)]) (.cons p2 (.cons p107 .nil)) (by decide +kernel)
private theorem p1777 : Nat.Prime 1777 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p37 .nil))) (by decide +kernel)
private theorem p383768029 : Nat.Prime 383768029 :=
  certified_prime (a:=11) (f:=[(2, 2), (3, 2), (7, 1), (857, 1), (1777, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p857 (.cons p1777 .nil))))) (by decide +kernel)
private theorem p3762433 : Nat.Prime 3762433 :=
  certified_prime (a:=7) (f:=[(2, 8), (3, 2), (23, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p71 .nil)))) (by decide +kernel)
private theorem p383768167 : Nat.Prime 383768167 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (3762433, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p3762433 .nil)))) (by decide +kernel)
private theorem row4896 : Covered 4896 4897 :=
  one (certified_pair (j:=4896) (d:=69) p383768029 p383768167 (by decide +kernel))
private theorem p1142633 : Nat.Prime 1142633 :=
  certified_prime (a:=3) (f:=[(2, 3), (233, 1), (613, 1)]) (.cons p2 (.cons p233 (.cons p613 .nil))) (by decide +kernel)
private theorem p6855799 : Nat.Prime 6855799 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1142633, 1)]) (.cons p2 (.cons p3 (.cons p1142633 .nil))) (by decide +kernel)
private theorem p27423197 : Nat.Prime 27423197 :=
  certified_prime (a:=2) (f:=[(2, 2), (6855799, 1)]) (.cons p2 (.cons p6855799 .nil)) (by decide +kernel)
private theorem p383924759 : Nat.Prime 383924759 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (27423197, 1)]) (.cons p2 (.cons p7 (.cons p27423197 .nil))) (by decide +kernel)
private theorem p1163 : Nat.Prime 1163 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (83, 1)]) (.cons p2 (.cons p7 (.cons p83 .nil))) (by decide +kernel)
private theorem p1289 : Nat.Prime 1289 :=
  certified_prime (a:=6) (f:=[(2, 3), (7, 1), (23, 1)]) (.cons p2 (.cons p7 (.cons p23 .nil))) (by decide +kernel)
private theorem p2579 : Nat.Prime 2579 :=
  certified_prime (a:=2) (f:=[(2, 1), (1289, 1)]) (.cons p2 (.cons p1289 .nil)) (by decide +kernel)
private theorem p82529 : Nat.Prime 82529 :=
  certified_prime (a:=3) (f:=[(2, 5), (2579, 1)]) (.cons p2 (.cons p2579 .nil)) (by decide +kernel)
private theorem p383924909 : Nat.Prime 383924909 :=
  certified_prime (a:=2) (f:=[(2, 2), (1163, 1), (82529, 1)]) (.cons p2 (.cons p1163 (.cons p82529 .nil))) (by decide +kernel)
private theorem row4897 : Covered 4897 4898 :=
  one (certified_pair (j:=4897) (d:=75) p383924759 p383924909 (by decide +kernel))
private theorem p57223 : Nat.Prime 57223 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (11, 1), (17, 2)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 .nil)))) (by decide +kernel)
private theorem p384080777 : Nat.Prime 384080777 :=
  certified_prime (a:=3) (f:=[(2, 3), (839, 1), (57223, 1)]) (.cons p2 (.cons p839 (.cons p57223 .nil))) (by decide +kernel)
private theorem p2110343 : Nat.Prime 2110343 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (23, 1), (3529, 1)]) (.cons p2 (.cons p13 (.cons p23 (.cons p3529 .nil)))) (by decide +kernel)
private theorem p384082427 : Nat.Prime 384082427 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (13, 1), (2110343, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p2110343 .nil)))) (by decide +kernel)
private theorem row4898 : Covered 4898 4899 :=
  one (certified_pair (j:=4898) (d:=825) p384080777 p384082427 (by decide +kernel))
private theorem p384238111 : Nat.Prime 384238111 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (29, 1), (43, 1), (10271, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p43 (.cons p10271 .nil)))))) (by decide +kernel)
private theorem p627841 : Nat.Prime 627841 :=
  certified_prime (a:=23) (f:=[(2, 7), (3, 2), (5, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p109 .nil)))) (by decide +kernel)
private theorem p384238693 : Nat.Prime 384238693 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (17, 1), (627841, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p627841 .nil)))) (by decide +kernel)
private theorem row4899 : Covered 4899 4900 :=
  one (certified_pair (j:=4899) (d:=291) p384238111 p384238693 (by decide +kernel))
private theorem p3494501 : Nat.Prime 3494501 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 3), (29, 1), (241, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p241 .nil)))) (by decide +kernel)
private theorem p384395111 : Nat.Prime 384395111 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (11, 1), (3494501, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p3494501 .nil)))) (by decide +kernel)
private theorem p1216441 : Nat.Prime 1216441 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (5, 1), (31, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 (.cons p109 .nil))))) (by decide +kernel)
private theorem p384395357 : Nat.Prime 384395357 :=
  certified_prime (a:=2) (f:=[(2, 2), (79, 1), (1216441, 1)]) (.cons p2 (.cons p79 (.cons p1216441 .nil))) (by decide +kernel)
private theorem row4900 : Covered 4900 4901 :=
  one (certified_pair (j:=4900) (d:=123) p384395111 p384395357 (by decide +kernel))
private theorem p9811 : Nat.Prime 9811 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p109 .nil)))) (by decide +kernel)
private theorem p384551957 : Nat.Prime 384551957 :=
  certified_prime (a:=2) (f:=[(2, 2), (41, 1), (239, 1), (9811, 1)]) (.cons p2 (.cons p41 (.cons p239 (.cons p9811 .nil)))) (by decide +kernel)
private theorem p5233 : Nat.Prime 5233 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p109 .nil))) (by decide +kernel)
private theorem p384552239 : Nat.Prime 384552239 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (29, 1), (181, 1), (5233, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p181 (.cons p5233 .nil))))) (by decide +kernel)
private theorem row4901 : Covered 4901 4902 :=
  one (certified_pair (j:=4901) (d:=141) p384551957 p384552239 (by decide +kernel))
private theorem p42017 : Nat.Prime 42017 :=
  certified_prime (a:=3) (f:=[(2, 5), (13, 1), (101, 1)]) (.cons p2 (.cons p13 (.cons p101 .nil))) (by decide +kernel)
private theorem p588239 : Nat.Prime 588239 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (42017, 1)]) (.cons p2 (.cons p7 (.cons p42017 .nil))) (by decide +kernel)
private theorem p384708307 : Nat.Prime 384708307 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (109, 1), (588239, 1)]) (.cons p2 (.cons p3 (.cons p109 (.cons p588239 .nil)))) (by decide +kernel)
private theorem p384709681 : Nat.Prime 384709681 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 2), (5, 1), (349, 1), (1531, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p349 (.cons p1531 .nil))))) (by decide +kernel)
private theorem row4902 : Covered 4902 4903 :=
  one (certified_pair (j:=4902) (d:=687) p384708307 p384709681 (by decide +kernel))
private theorem p7211 : Nat.Prime 7211 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (103, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p103 .nil)))) (by decide +kernel)
private theorem p384865493 : Nat.Prime 384865493 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (1213, 1), (7211, 1)]) (.cons p2 (.cons p11 (.cons p1213 (.cons p7211 .nil)))) (by decide +kernel)
private theorem p197 : Nat.Prime 197 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p58313 : Nat.Prime 58313 :=
  certified_prime (a:=3) (f:=[(2, 3), (37, 1), (197, 1)]) (.cons p2 (.cons p37 (.cons p197 .nil))) (by decide +kernel)
private theorem p699757 : Nat.Prime 699757 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (58313, 1)]) (.cons p2 (.cons p3 (.cons p58313 .nil))) (by decide +kernel)
private theorem p384866351 : Nat.Prime 384866351 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (11, 1), (699757, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p699757 .nil)))) (by decide +kernel)
private theorem row4903 : Covered 4903 4904 :=
  one (certified_pair (j:=4903) (d:=429) p384865493 p384866351 (by decide +kernel))
private theorem p38502283 : Nat.Prime 38502283 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (13, 1), (151, 1), (467, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p151 (.cons p467 .nil)))))) (by decide +kernel)
private theorem p385022831 : Nat.Prime 385022831 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (38502283, 1)]) (.cons p2 (.cons p5 (.cons p38502283 .nil))) (by decide +kernel)
private theorem p174061 : Nat.Prime 174061 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (967, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p967 .nil)))) (by decide +kernel)
private theorem p385022933 : Nat.Prime 385022933 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (79, 1), (174061, 1)]) (.cons p2 (.cons p7 (.cons p79 (.cons p174061 .nil)))) (by decide +kernel)
private theorem row4904 : Covered 4904 4905 :=
  one (certified_pair (j:=4904) (d:=51) p385022831 p385022933 (by decide +kernel))
private theorem p4243 : Nat.Prime 4243 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p101 .nil)))) (by decide +kernel)
private theorem p385179541 : Nat.Prime 385179541 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (17, 1), (89, 1), (4243, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p89 (.cons p4243 .nil)))))) (by decide +kernel)
private theorem p213989 : Nat.Prime 213989 :=
  certified_prime (a:=2) (f:=[(2, 2), (61, 1), (877, 1)]) (.cons p2 (.cons p61 (.cons p877 .nil))) (by decide +kernel)
private theorem p64196701 : Nat.Prime 64196701 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 2), (213989, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p213989 .nil)))) (by decide +kernel)
private theorem p385180207 : Nat.Prime 385180207 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (64196701, 1)]) (.cons p2 (.cons p3 (.cons p64196701 .nil))) (by decide +kernel)
private theorem row4905 : Covered 4905 4906 :=
  one (certified_pair (j:=4905) (d:=333) p385179541 p385180207 (by decide +kernel))
private theorem p491501 : Nat.Prime 491501 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 3), (983, 1)]) (.cons p2 (.cons p5 (.cons p983 .nil))) (by decide +kernel)
private theorem p48167099 : Nat.Prime 48167099 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (491501, 1)]) (.cons p2 (.cons p7 (.cons p491501 .nil))) (by decide +kernel)
private theorem p385336793 : Nat.Prime 385336793 :=
  certified_prime (a:=3) (f:=[(2, 3), (48167099, 1)]) (.cons p2 (.cons p48167099 .nil)) (by decide +kernel)
private theorem p6317 : Nat.Prime 6317 :=
  certified_prime (a:=2) (f:=[(2, 2), (1579, 1)]) (.cons p2 (.cons p1579 .nil)) (by decide +kernel)
private theorem p192668501 : Nat.Prime 192668501 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 3), (61, 1), (6317, 1)]) (.cons p2 (.cons p5 (.cons p61 (.cons p6317 .nil)))) (by decide +kernel)
private theorem p385337003 : Nat.Prime 385337003 :=
  certified_prime (a:=2) (f:=[(2, 1), (192668501, 1)]) (.cons p2 (.cons p192668501 .nil)) (by decide +kernel)
private theorem row4906 : Covered 4906 4907 :=
  one (certified_pair (j:=4906) (d:=105) p385336793 p385337003 (by decide +kernel))
private theorem p31859 : Nat.Prime 31859 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (937, 1)]) (.cons p2 (.cons p17 (.cons p937 .nil))) (by decide +kernel)
private theorem p7709879 : Nat.Prime 7709879 :=
  certified_prime (a:=7) (f:=[(2, 1), (11, 2), (31859, 1)]) (.cons p2 (.cons p11 (.cons p31859 .nil))) (by decide +kernel)
private theorem p385493951 : Nat.Prime 385493951 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 2), (7709879, 1)]) (.cons p2 (.cons p5 (.cons p7709879 .nil))) (by decide +kernel)
private theorem p9817 : Nat.Prime 9817 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (409, 1)]) (.cons p2 (.cons p3 (.cons p409 .nil))) (by decide +kernel)
private theorem p385493957 : Nat.Prime 385493957 :=
  certified_prime (a:=2) (f:=[(2, 2), (9817, 2)]) (.cons p2 (.cons p9817 .nil)) (by decide +kernel)
private theorem row4907 : Covered 4907 4908 :=
  one (certified_pair (j:=4907) (d:=3) p385493951 p385493957 (by decide +kernel))
private theorem p32137583 : Nat.Prime 32137583 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (71, 1), (13313, 1)]) (.cons p2 (.cons p17 (.cons p71 (.cons p13313 .nil)))) (by decide +kernel)
private theorem p385650997 : Nat.Prime 385650997 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (32137583, 1)]) (.cons p2 (.cons p3 (.cons p32137583 .nil))) (by decide +kernel)
private theorem p3780893 : Nat.Prime 3780893 :=
  certified_prime (a:=2) (f:=[(2, 2), (71, 1), (13313, 1)]) (.cons p2 (.cons p71 (.cons p13313 .nil))) (by decide +kernel)
private theorem p385651087 : Nat.Prime 385651087 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (3780893, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p3780893 .nil)))) (by decide +kernel)
private theorem row4908 : Covered 4908 4909 :=
  one (certified_pair (j:=4908) (d:=45) p385650997 p385651087 (by decide +kernel))
private theorem p31189 : Nat.Prime 31189 :=
  certified_prime (a:=13) (f:=[(2, 2), (3, 1), (23, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p113 .nil)))) (by decide +kernel)
private theorem p385807931 : Nat.Prime 385807931 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (1237, 1), (31189, 1)]) (.cons p2 (.cons p5 (.cons p1237 (.cons p31189 .nil)))) (by decide +kernel)
private theorem p13411 : Nat.Prime 13411 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (149, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p149 .nil)))) (by decide +kernel)
private theorem p777839 : Nat.Prime 777839 :=
  certified_prime (a:=19) (f:=[(2, 1), (29, 1), (13411, 1)]) (.cons p2 (.cons p29 (.cons p13411 .nil))) (by decide +kernel)
private theorem p1555679 : Nat.Prime 1555679 :=
  certified_prime (a:=11) (f:=[(2, 1), (777839, 1)]) (.cons p2 (.cons p777839 .nil)) (by decide +kernel)
private theorem p385808393 : Nat.Prime 385808393 :=
  certified_prime (a:=3) (f:=[(2, 3), (31, 1), (1555679, 1)]) (.cons p2 (.cons p31 (.cons p1555679 .nil))) (by decide +kernel)
private theorem row4909 : Covered 4909 4910 :=
  one (certified_pair (j:=4909) (d:=231) p385807931 p385808393 (by decide +kernel))
private theorem p10079 : Nat.Prime 10079 :=
  certified_prime (a:=11) (f:=[(2, 1), (5039, 1)]) (.cons p2 (.cons p5039 .nil)) (by decide +kernel)
private theorem p385965227 : Nat.Prime 385965227 :=
  certified_prime (a:=5) (f:=[(2, 1), (41, 1), (467, 1), (10079, 1)]) (.cons p2 (.cons p41 (.cons p467 (.cons p10079 .nil)))) (by decide +kernel)
private theorem p773 : Nat.Prime 773 :=
  certified_prime (a:=2) (f:=[(2, 2), (193, 1)]) (.cons p2 (.cons p193 .nil)) (by decide +kernel)
private theorem p4639 : Nat.Prime 4639 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (773, 1)]) (.cons p2 (.cons p3 (.cons p773 .nil))) (by decide +kernel)
private theorem p964913 : Nat.Prime 964913 :=
  certified_prime (a:=3) (f:=[(2, 4), (13, 1), (4639, 1)]) (.cons p2 (.cons p13 (.cons p4639 .nil))) (by decide +kernel)
private theorem p1929827 : Nat.Prime 1929827 :=
  certified_prime (a:=2) (f:=[(2, 1), (964913, 1)]) (.cons p2 (.cons p964913 .nil)) (by decide +kernel)
private theorem p385965401 : Nat.Prime 385965401 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (1929827, 1)]) (.cons p2 (.cons p5 (.cons p1929827 .nil))) (by decide +kernel)
private theorem row4910 : Covered 4910 4911 :=
  one (certified_pair (j:=4910) (d:=87) p385965227 p385965401 (by decide +kernel))
private theorem p579763 : Nat.Prime 579763 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (31, 1), (1039, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p1039 .nil)))) (by decide +kernel)
private theorem p386122159 : Nat.Prime 386122159 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (37, 1), (579763, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p579763 .nil)))) (by decide +kernel)
private theorem p172069 : Nat.Prime 172069 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (1103, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p1103 .nil)))) (by decide +kernel)
private theorem p386122837 : Nat.Prime 386122837 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (17, 1), (172069, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 (.cons p172069 .nil))))) (by decide +kernel)
private theorem row4911 : Covered 4911 4912 :=
  one (certified_pair (j:=4911) (d:=339) p386122159 p386122837 (by decide +kernel))
private theorem p862231 : Nat.Prime 862231 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (41, 1), (701, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 (.cons p701 .nil))))) (by decide +kernel)
private theorem p386279489 : Nat.Prime 386279489 :=
  certified_prime (a:=3) (f:=[(2, 6), (7, 1), (862231, 1)]) (.cons p2 (.cons p7 (.cons p862231 .nil))) (by decide +kernel)
private theorem p3943 : Nat.Prime 3943 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (73, 1)]) (.cons p2 (.cons p3 (.cons p73 .nil))) (by decide +kernel)
private theorem p386279939 : Nat.Prime 386279939 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (61, 1), (73, 1), (3943, 1)]) (.cons p2 (.cons p11 (.cons p61 (.cons p73 (.cons p3943 .nil))))) (by decide +kernel)
private theorem row4912 : Covered 4912 4913 :=
  one (certified_pair (j:=4912) (d:=225) p386279489 p386279939 (by decide +kernel))
private theorem p4049 : Nat.Prime 4049 :=
  certified_prime (a:=3) (f:=[(2, 4), (11, 1), (23, 1)]) (.cons p2 (.cons p11 (.cons p23 .nil))) (by decide +kernel)
private theorem p19321829 : Nat.Prime 19321829 :=
  certified_prime (a:=2) (f:=[(2, 2), (1193, 1), (4049, 1)]) (.cons p2 (.cons p1193 (.cons p4049 .nil))) (by decide +kernel)
private theorem p386436581 : Nat.Prime 386436581 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (19321829, 1)]) (.cons p2 (.cons p5 (.cons p19321829 .nil))) (by decide +kernel)
private theorem p3167 : Nat.Prime 3167 :=
  certified_prime (a:=5) (f:=[(2, 1), (1583, 1)]) (.cons p2 (.cons p1583 .nil)) (by decide +kernel)
private theorem p6101 : Nat.Prime 6101 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (61, 1)]) (.cons p2 (.cons p5 (.cons p61 .nil))) (by decide +kernel)
private theorem p193218671 : Nat.Prime 193218671 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (3167, 1), (6101, 1)]) (.cons p2 (.cons p5 (.cons p3167 (.cons p6101 .nil)))) (by decide +kernel)
private theorem p386437343 : Nat.Prime 386437343 :=
  certified_prime (a:=5) (f:=[(2, 1), (193218671, 1)]) (.cons p2 (.cons p193218671 .nil)) (by decide +kernel)
private theorem row4913 : Covered 4913 4914 :=
  one (certified_pair (j:=4913) (d:=381) p386436581 p386437343 (by decide +kernel))
private theorem p827 : Nat.Prime 827 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (59, 1)]) (.cons p2 (.cons p7 (.cons p59 .nil))) (by decide +kernel)
private theorem p81047 : Nat.Prime 81047 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 2), (827, 1)]) (.cons p2 (.cons p7 (.cons p827 .nil))) (by decide +kernel)
private theorem p386594191 : Nat.Prime 386594191 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (53, 1), (81047, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p53 (.cons p81047 .nil))))) (by decide +kernel)
private theorem p13457 : Nat.Prime 13457 :=
  certified_prime (a:=3) (f:=[(2, 4), (29, 2)]) (.cons p2 (.cons p29 .nil)) (by decide +kernel)
private theorem p242227 : Nat.Prime 242227 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (13457, 1)]) (.cons p2 (.cons p3 (.cons p13457 .nil))) (by decide +kernel)
private theorem p386594293 : Nat.Prime 386594293 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (19, 1), (242227, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p242227 .nil))))) (by decide +kernel)
private theorem row4914 : Covered 4914 4915 :=
  one (certified_pair (j:=4914) (d:=51) p386594191 p386594293 (by decide +kernel))
private theorem p73471 : Nat.Prime 73471 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (31, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 (.cons p79 .nil))))) (by decide +kernel)
private theorem p27625097 : Nat.Prime 27625097 :=
  certified_prime (a:=3) (f:=[(2, 3), (47, 1), (73471, 1)]) (.cons p2 (.cons p47 (.cons p73471 .nil))) (by decide +kernel)
private theorem p386751359 : Nat.Prime 386751359 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (27625097, 1)]) (.cons p2 (.cons p7 (.cons p27625097 .nil))) (by decide +kernel)
private theorem p2029 : Nat.Prime 2029 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 2)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p47653 : Nat.Prime 47653 :=
  certified_prime (a:=13) (f:=[(2, 2), (3, 1), (11, 1), (19, 2)]) (.cons p2 (.cons p3 (.cons p11 (.cons p19 .nil)))) (by decide +kernel)
private theorem p386751749 : Nat.Prime 386751749 :=
  certified_prime (a:=2) (f:=[(2, 2), (2029, 1), (47653, 1)]) (.cons p2 (.cons p2029 (.cons p47653 .nil))) (by decide +kernel)
private theorem row4915 : Covered 4915 4916 :=
  one (certified_pair (j:=4915) (d:=195) p386751359 p386751749 (by decide +kernel))
private theorem p386908289 : Nat.Prime 386908289 :=
  certified_prime (a:=3) (f:=[(2, 7), (13, 1), (157, 1), (1481, 1)]) (.cons p2 (.cons p13 (.cons p157 (.cons p1481 .nil)))) (by decide +kernel)
private theorem p4723 : Nat.Prime 4723 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (787, 1)]) (.cons p2 (.cons p3 (.cons p787 .nil))) (by decide +kernel)
private theorem p302273 : Nat.Prime 302273 :=
  certified_prime (a:=3) (f:=[(2, 6), (4723, 1)]) (.cons p2 (.cons p4723 .nil)) (by decide +kernel)
private theorem p6045461 : Nat.Prime 6045461 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (302273, 1)]) (.cons p2 (.cons p5 (.cons p302273 .nil))) (by decide +kernel)
private theorem p193454753 : Nat.Prime 193454753 :=
  certified_prime (a:=3) (f:=[(2, 5), (6045461, 1)]) (.cons p2 (.cons p6045461 .nil)) (by decide +kernel)
private theorem p386909507 : Nat.Prime 386909507 :=
  certified_prime (a:=2) (f:=[(2, 1), (193454753, 1)]) (.cons p2 (.cons p193454753 .nil)) (by decide +kernel)
private theorem row4916 : Covered 4916 4917 :=
  one (certified_pair (j:=4916) (d:=609) p386908289 p386909507 (by decide +kernel))
private theorem p29059 : Nat.Prime 29059 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (29, 1), (167, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p167 .nil)))) (by decide +kernel)
private theorem p6451099 : Nat.Prime 6451099 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (37, 1), (29059, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p29059 .nil)))) (by decide +kernel)
private theorem p64510991 : Nat.Prime 64510991 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (6451099, 1)]) (.cons p2 (.cons p5 (.cons p6451099 .nil))) (by decide +kernel)
private theorem p387065947 : Nat.Prime 387065947 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (64510991, 1)]) (.cons p2 (.cons p3 (.cons p64510991 .nil))) (by decide +kernel)
private theorem p23893 : Nat.Prime 23893 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (11, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p181 .nil)))) (by decide +kernel)
private theorem p387066601 : Nat.Prime 387066601 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 4), (5, 2), (23893, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23893 .nil)))) (by decide +kernel)
private theorem row4917 : Covered 4917 4918 :=
  one (certified_pair (j:=4917) (d:=327) p387065947 p387066601 (by decide +kernel))
private theorem p201889 : Nat.Prime 201889 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 2), (701, 1)]) (.cons p2 (.cons p3 (.cons p701 .nil))) (by decide +kernel)
private theorem p387223103 : Nat.Prime 387223103 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (137, 1), (201889, 1)]) (.cons p2 (.cons p7 (.cons p137 (.cons p201889 .nil)))) (by decide +kernel)
private theorem p19361213 : Nat.Prime 19361213 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (29, 1), (37, 1), (347, 1)]) (.cons p2 (.cons p13 (.cons p29 (.cons p37 (.cons p347 .nil))))) (by decide +kernel)
private theorem p387224261 : Nat.Prime 387224261 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (19361213, 1)]) (.cons p2 (.cons p5 (.cons p19361213 .nil))) (by decide +kernel)
private theorem row4918 : Covered 4918 4919 :=
  one (certified_pair (j:=4918) (d:=579) p387223103 p387224261 (by decide +kernel))
private theorem p1733 : Nat.Prime 1733 :=
  certified_prime (a:=2) (f:=[(2, 2), (433, 1)]) (.cons p2 (.cons p433 .nil)) (by decide +kernel)
private theorem p387380957 : Nat.Prime 387380957 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (41, 1), (47, 1), (1733, 1)]) (.cons p2 (.cons p29 (.cons p41 (.cons p47 (.cons p1733 .nil))))) (by decide +kernel)
private theorem p193690643 : Nat.Prime 193690643 :=
  certified_prime (a:=2) (f:=[(2, 1), (41, 1), (887, 1), (2663, 1)]) (.cons p2 (.cons p41 (.cons p887 (.cons p2663 .nil)))) (by decide +kernel)
private theorem p387381287 : Nat.Prime 387381287 :=
  certified_prime (a:=5) (f:=[(2, 1), (193690643, 1)]) (.cons p2 (.cons p193690643 .nil)) (by decide +kernel)
private theorem row4919 : Covered 4919 4920 :=
  one (certified_pair (j:=4919) (d:=165) p387380957 p387381287 (by decide +kernel))
private theorem p1753 : Nat.Prime 1753 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p73 .nil))) (by decide +kernel)
private theorem p7013 : Nat.Prime 7013 :=
  certified_prime (a:=2) (f:=[(2, 2), (1753, 1)]) (.cons p2 (.cons p1753 .nil)) (by decide +kernel)
private theorem p387538381 : Nat.Prime 387538381 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (5, 1), (307, 1), (7013, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p307 (.cons p7013 .nil))))) (by decide +kernel)
private theorem p14723 : Nat.Prime 14723 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (433, 1)]) (.cons p2 (.cons p17 (.cons p433 .nil))) (by decide +kernel)
private theorem p387538807 : Nat.Prime 387538807 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (41, 1), (107, 1), (14723, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p107 (.cons p14723 .nil))))) (by decide +kernel)
private theorem row4920 : Covered 4920 4921 :=
  one (certified_pair (j:=4920) (d:=213) p387538381 p387538807 (by decide +kernel))
private theorem p2850697 : Nat.Prime 2850697 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (17, 2), (137, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p137 .nil)))) (by decide +kernel)
private theorem p96923699 : Nat.Prime 96923699 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (2850697, 1)]) (.cons p2 (.cons p17 (.cons p2850697 .nil))) (by decide +kernel)
private theorem p193847399 : Nat.Prime 193847399 :=
  certified_prime (a:=7) (f:=[(2, 1), (96923699, 1)]) (.cons p2 (.cons p96923699 .nil)) (by decide +kernel)
private theorem p387694799 : Nat.Prime 387694799 :=
  certified_prime (a:=7) (f:=[(2, 1), (193847399, 1)]) (.cons p2 (.cons p193847399 .nil)) (by decide +kernel)
private theorem p19121 : Nat.Prime 19121 :=
  certified_prime (a:=6) (f:=[(2, 4), (5, 1), (239, 1)]) (.cons p2 (.cons p5 (.cons p239 .nil))) (by decide +kernel)
private theorem p387697397 : Nat.Prime 387697397 :=
  certified_prime (a:=2) (f:=[(2, 2), (37, 1), (137, 1), (19121, 1)]) (.cons p2 (.cons p37 (.cons p137 (.cons p19121 .nil)))) (by decide +kernel)
private theorem row4921 : Covered 4921 4922 :=
  one (certified_pair (j:=4921) (d:=1299) p387694799 p387697397 (by decide +kernel))
private theorem p2003 : Nat.Prime 2003 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p4007 : Nat.Prime 4007 :=
  certified_prime (a:=5) (f:=[(2, 1), (2003, 1)]) (.cons p2 (.cons p2003 .nil)) (by decide +kernel)
private theorem p48397 : Nat.Prime 48397 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (37, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p109 .nil)))) (by decide +kernel)
private theorem p387853559 : Nat.Prime 387853559 :=
  certified_prime (a:=7) (f:=[(2, 1), (4007, 1), (48397, 1)]) (.cons p2 (.cons p4007 (.cons p48397 .nil))) (by decide +kernel)
private theorem p518521 : Nat.Prime 518521 :=
  certified_prime (a:=21) (f:=[(2, 3), (3, 1), (5, 1), (29, 1), (149, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p149 .nil))))) (by decide +kernel)
private theorem p387853709 : Nat.Prime 387853709 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (17, 1), (518521, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p518521 .nil)))) (by decide +kernel)
private theorem row4922 : Covered 4922 4923 :=
  one (certified_pair (j:=4922) (d:=75) p387853559 p387853709 (by decide +kernel))
private theorem p743 : Nat.Prime 743 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (53, 1)]) (.cons p2 (.cons p7 (.cons p53 .nil))) (by decide +kernel)
private theorem p7253 : Nat.Prime 7253 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (37, 1)]) (.cons p2 (.cons p7 (.cons p37 .nil))) (by decide +kernel)
private theorem p87037 : Nat.Prime 87037 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7253, 1)]) (.cons p2 (.cons p3 (.cons p7253 .nil))) (by decide +kernel)
private theorem p388010947 : Nat.Prime 388010947 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (743, 1), (87037, 1)]) (.cons p2 (.cons p3 (.cons p743 (.cons p87037 .nil)))) (by decide +kernel)
private theorem p96233 : Nat.Prime 96233 :=
  certified_prime (a:=3) (f:=[(2, 3), (23, 1), (523, 1)]) (.cons p2 (.cons p23 (.cons p523 .nil))) (by decide +kernel)
private theorem p388011457 : Nat.Prime 388011457 :=
  certified_prime (a:=10) (f:=[(2, 6), (3, 2), (7, 1), (96233, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p96233 .nil)))) (by decide +kernel)
private theorem row4923 : Covered 4923 4924 :=
  one (certified_pair (j:=4923) (d:=255) p388010947 p388011457 (by decide +kernel))
private theorem p2203 : Nat.Prime 2203 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (367, 1)]) (.cons p2 (.cons p3 (.cons p367 .nil))) (by decide +kernel)
private theorem p388168601 : Nat.Prime 388168601 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (881, 1), (2203, 1)]) (.cons p2 (.cons p5 (.cons p881 (.cons p2203 .nil)))) (by decide +kernel)
private theorem p388169003 : Nat.Prime 388169003 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 2), (29, 1), (199, 2)]) (.cons p2 (.cons p13 (.cons p29 (.cons p199 .nil)))) (by decide +kernel)
private theorem row4924 : Covered 4924 4925 :=
  one (certified_pair (j:=4924) (d:=201) p388168601 p388169003 (by decide +kernel))
private theorem p9851 : Nat.Prime 9851 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (197, 1)]) (.cons p2 (.cons p5 (.cons p197 .nil))) (by decide +kernel)
private theorem p38832643 : Nat.Prime 38832643 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (73, 1), (9851, 1)]) (.cons p2 (.cons p3 (.cons p73 (.cons p9851 .nil)))) (by decide +kernel)
private theorem p388326431 : Nat.Prime 388326431 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (38832643, 1)]) (.cons p2 (.cons p5 (.cons p38832643 .nil))) (by decide +kernel)
private theorem p388326437 : Nat.Prime 388326437 :=
  certified_prime (a:=2) (f:=[(2, 2), (59, 2), (167, 2)]) (.cons p2 (.cons p59 (.cons p167 .nil))) (by decide +kernel)
private theorem row4925 : Covered 4925 4926 :=
  one (certified_pair (j:=4925) (d:=3) p388326431 p388326437 (by decide +kernel))
private theorem p5886121 : Nat.Prime 5886121 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (5, 1), (181, 1), (271, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p181 (.cons p271 .nil))))) (by decide +kernel)
private theorem p388483987 : Nat.Prime 388483987 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (11, 1), (5886121, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p5886121 .nil)))) (by decide +kernel)
private theorem p128467 : Nat.Prime 128467 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (13, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p61 .nil)))) (by decide +kernel)
private theorem p388484209 : Nat.Prime 388484209 :=
  certified_prime (a:=31) (f:=[(2, 4), (3, 3), (7, 1), (128467, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p128467 .nil)))) (by decide +kernel)
private theorem row4926 : Covered 4926 4927 :=
  one (certified_pair (j:=4926) (d:=111) p388483987 p388484209 (by decide +kernel))
private theorem p17519 : Nat.Prime 17519 :=
  certified_prime (a:=13) (f:=[(2, 1), (19, 1), (461, 1)]) (.cons p2 (.cons p19 (.cons p461 .nil))) (by decide +kernel)
private theorem p388641497 : Nat.Prime 388641497 :=
  certified_prime (a:=3) (f:=[(2, 3), (47, 1), (59, 1), (17519, 1)]) (.cons p2 (.cons p47 (.cons p59 (.cons p17519 .nil)))) (by decide +kernel)
private theorem p19403 : Nat.Prime 19403 :=
  certified_prime (a:=2) (f:=[(2, 1), (89, 1), (109, 1)]) (.cons p2 (.cons p89 (.cons p109 .nil))) (by decide +kernel)
private theorem p388642091 : Nat.Prime 388642091 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (2003, 1), (19403, 1)]) (.cons p2 (.cons p5 (.cons p2003 (.cons p19403 .nil)))) (by decide +kernel)
private theorem row4927 : Covered 4927 4928 :=
  one (certified_pair (j:=4927) (d:=297) p388641497 p388642091 (by decide +kernel))
private theorem p3733 : Nat.Prime 3733 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (311, 1)]) (.cons p2 (.cons p3 (.cons p311 .nil))) (by decide +kernel)
private theorem p388799417 : Nat.Prime 388799417 :=
  certified_prime (a:=3) (f:=[(2, 3), (47, 1), (277, 1), (3733, 1)]) (.cons p2 (.cons p47 (.cons p277 (.cons p3733 .nil)))) (by decide +kernel)
private theorem p99133 : Nat.Prime 99133 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (751, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p751 .nil)))) (by decide +kernel)
private theorem p388799627 : Nat.Prime 388799627 :=
  certified_prime (a:=2) (f:=[(2, 1), (37, 1), (53, 1), (99133, 1)]) (.cons p2 (.cons p37 (.cons p53 (.cons p99133 .nil)))) (by decide +kernel)
private theorem row4928 : Covered 4928 4929 :=
  one (certified_pair (j:=4928) (d:=105) p388799417 p388799627 (by decide +kernel))
private theorem p2543 : Nat.Prime 2543 :=
  certified_prime (a:=5) (f:=[(2, 1), (31, 1), (41, 1)]) (.cons p2 (.cons p31 (.cons p41 .nil))) (by decide +kernel)
private theorem p6373 : Nat.Prime 6373 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (59, 1)]) (.cons p2 (.cons p3 (.cons p59 .nil))) (by decide +kernel)
private theorem p388956937 : Nat.Prime 388956937 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (2543, 1), (6373, 1)]) (.cons p2 (.cons p3 (.cons p2543 (.cons p6373 .nil)))) (by decide +kernel)
private theorem p388957627 : Nat.Prime 388957627 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (19, 1), (107, 1), (1181, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p107 (.cons p1181 .nil))))) (by decide +kernel)
private theorem row4929 : Covered 4929 4930 :=
  one (certified_pair (j:=4929) (d:=345) p388956937 p388957627 (by decide +kernel))
private theorem p115259 : Nat.Prime 115259 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (13, 2), (31, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p31 .nil)))) (by decide +kernel)
private theorem p922073 : Nat.Prime 922073 :=
  certified_prime (a:=3) (f:=[(2, 3), (115259, 1)]) (.cons p2 (.cons p115259 .nil)) (by decide +kernel)
private theorem p389114807 : Nat.Prime 389114807 :=
  certified_prime (a:=5) (f:=[(2, 1), (211, 1), (922073, 1)]) (.cons p2 (.cons p211 (.cons p922073 .nil))) (by decide +kernel)
private theorem p1019 : Nat.Prime 1019 :=
  certified_prime (a:=2) (f:=[(2, 1), (509, 1)]) (.cons p2 (.cons p509 .nil)) (by decide +kernel)
private theorem p389115341 : Nat.Prime 389115341 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (61, 1), (313, 1), (1019, 1)]) (.cons p2 (.cons p5 (.cons p61 (.cons p313 (.cons p1019 .nil))))) (by decide +kernel)
private theorem row4930 : Covered 4930 4931 :=
  one (certified_pair (j:=4930) (d:=267) p389114807 p389115341 (by decide +kernel))
private theorem p194636441 : Nat.Prime 194636441 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (941, 1), (5171, 1)]) (.cons p2 (.cons p5 (.cons p941 (.cons p5171 .nil)))) (by decide +kernel)
private theorem p389272883 : Nat.Prime 389272883 :=
  certified_prime (a:=2) (f:=[(2, 1), (194636441, 1)]) (.cons p2 (.cons p194636441 .nil)) (by decide +kernel)
private theorem p182929 : Nat.Prime 182929 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (37, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p103 .nil)))) (by decide +kernel)
private theorem p389272913 : Nat.Prime 389272913 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (19, 1), (182929, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p182929 .nil)))) (by decide +kernel)
private theorem row4931 : Covered 4931 4932 :=
  one (certified_pair (j:=4931) (d:=15) p389272883 p389272913 (by decide +kernel))
private theorem p11353 : Nat.Prime 11353 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (11, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p43 .nil)))) (by decide +kernel)
private theorem p389430607 : Nat.Prime 389430607 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (5717, 1), (11353, 1)]) (.cons p2 (.cons p3 (.cons p5717 (.cons p11353 .nil)))) (by decide +kernel)
private theorem p25453 : Nat.Prime 25453 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (7, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p101 .nil)))) (by decide +kernel)
private theorem p389430901 : Nat.Prime 389430901 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (5, 2), (17, 1), (25453, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p25453 .nil))))) (by decide +kernel)
private theorem row4932 : Covered 4932 4933 :=
  one (certified_pair (j:=4932) (d:=147) p389430607 p389430901 (by decide +kernel))
private theorem p389588321 : Nat.Prime 389588321 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (11, 1), (17, 1), (29, 1), (449, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p17 (.cons p29 (.cons p449 .nil)))))) (by decide +kernel)
private theorem p13913891 : Nat.Prime 13913891 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (19, 1), (67, 1), (1093, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p67 (.cons p1093 .nil))))) (by decide +kernel)
private theorem p27827783 : Nat.Prime 27827783 :=
  certified_prime (a:=5) (f:=[(2, 1), (13913891, 1)]) (.cons p2 (.cons p13913891 .nil)) (by decide +kernel)
private theorem p389588963 : Nat.Prime 389588963 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (27827783, 1)]) (.cons p2 (.cons p7 (.cons p27827783 .nil))) (by decide +kernel)
private theorem row4933 : Covered 4933 4934 :=
  one (certified_pair (j:=4933) (d:=321) p389588321 p389588963 (by decide +kernel))
private theorem p389746001 : Nat.Prime 389746001 :=
  certified_prime (a:=11) (f:=[(2, 4), (5, 3), (7, 2), (41, 1), (97, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p41 (.cons p97 .nil))))) (by decide +kernel)
private theorem p7127 : Nat.Prime 7127 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (509, 1)]) (.cons p2 (.cons p7 (.cons p509 .nil))) (by decide +kernel)
private theorem p389747123 : Nat.Prime 389747123 :=
  certified_prime (a:=2) (f:=[(2, 1), (37, 1), (739, 1), (7127, 1)]) (.cons p2 (.cons p37 (.cons p739 (.cons p7127 .nil)))) (by decide +kernel)
private theorem row4934 : Covered 4934 4935 :=
  one (certified_pair (j:=4934) (d:=561) p389746001 p389747123 (by decide +kernel))
private theorem p4217 : Nat.Prime 4217 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (31, 1)]) (.cons p2 (.cons p17 (.cons p31 .nil))) (by decide +kernel)
private theorem p389903821 : Nat.Prime 389903821 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (23, 1), (67, 1), (4217, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p67 (.cons p4217 .nil)))))) (by decide +kernel)
private theorem p306529 : Nat.Prime 306529 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (31, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p103 .nil)))) (by decide +kernel)
private theorem p1226117 : Nat.Prime 1226117 :=
  certified_prime (a:=2) (f:=[(2, 2), (306529, 1)]) (.cons p2 (.cons p306529 .nil)) (by decide +kernel)
private theorem p389905207 : Nat.Prime 389905207 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (53, 1), (1226117, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p1226117 .nil)))) (by decide +kernel)
private theorem row4935 : Covered 4935 4936 :=
  one (certified_pair (j:=4935) (d:=693) p389903821 p389905207 (by decide +kernel))
private theorem p13619 : Nat.Prime 13619 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (619, 1)]) (.cons p2 (.cons p11 (.cons p619 .nil))) (by decide +kernel)
private theorem p27239 : Nat.Prime 27239 :=
  certified_prime (a:=7) (f:=[(2, 1), (13619, 1)]) (.cons p2 (.cons p13619 .nil)) (by decide +kernel)
private theorem p48757811 : Nat.Prime 48757811 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (179, 1), (27239, 1)]) (.cons p2 (.cons p5 (.cons p179 (.cons p27239 .nil)))) (by decide +kernel)
private theorem p390062489 : Nat.Prime 390062489 :=
  certified_prime (a:=3) (f:=[(2, 3), (48757811, 1)]) (.cons p2 (.cons p48757811 .nil)) (by decide +kernel)
private theorem p6679 : Nat.Prime 6679 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (7, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p53 .nil)))) (by decide +kernel)
private theorem p66791 : Nat.Prime 66791 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (6679, 1)]) (.cons p2 (.cons p5 (.cons p6679 .nil))) (by decide +kernel)
private theorem p133583 : Nat.Prime 133583 :=
  certified_prime (a:=5) (f:=[(2, 1), (66791, 1)]) (.cons p2 (.cons p66791 .nil)) (by decide +kernel)
private theorem p2671661 : Nat.Prime 2671661 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (133583, 1)]) (.cons p2 (.cons p5 (.cons p133583 .nil))) (by decide +kernel)
private theorem p390062507 : Nat.Prime 390062507 :=
  certified_prime (a:=2) (f:=[(2, 1), (73, 1), (2671661, 1)]) (.cons p2 (.cons p73 (.cons p2671661 .nil))) (by decide +kernel)
private theorem row4936 : Covered 4936 4937 :=
  one (certified_pair (j:=4936) (d:=9) p390062489 p390062507 (by decide +kernel))
private theorem p156841 : Nat.Prime 156841 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 1), (5, 1), (1307, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1307 .nil)))) (by decide +kernel)
private theorem p390220409 : Nat.Prime 390220409 :=
  certified_prime (a:=3) (f:=[(2, 3), (311, 1), (156841, 1)]) (.cons p2 (.cons p311 (.cons p156841 .nil))) (by decide +kernel)
private theorem p73571 : Nat.Prime 73571 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (1051, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p1051 .nil)))) (by decide +kernel)
private theorem p11477077 : Nat.Prime 11477077 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (13, 1), (73571, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p73571 .nil)))) (by decide +kernel)
private theorem p390220619 : Nat.Prime 390220619 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (11477077, 1)]) (.cons p2 (.cons p17 (.cons p11477077 .nil))) (by decide +kernel)
private theorem row4937 : Covered 4937 4938 :=
  one (certified_pair (j:=4937) (d:=105) p390220409 p390220619 (by decide +kernel))
private theorem p463 : Nat.Prime 463 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p390378451 : Nat.Prime 390378451 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (7, 1), (11, 1), (73, 1), (463, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p73 (.cons p463 .nil))))))) (by decide +kernel)
private theorem p2710963 : Nat.Prime 2710963 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (61, 1), (823, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p823 .nil)))) (by decide +kernel)
private theorem p390378673 : Nat.Prime 390378673 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (2710963, 1)]) (.cons p2 (.cons p3 (.cons p2710963 .nil))) (by decide +kernel)
private theorem row4938 : Covered 4938 4939 :=
  one (certified_pair (j:=4938) (d:=111) p390378451 p390378673 (by decide +kernel))
private theorem p10487 : Nat.Prime 10487 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 2), (107, 1)]) (.cons p2 (.cons p7 (.cons p107 .nil))) (by decide +kernel)
private theorem p1027727 : Nat.Prime 1027727 :=
  certified_prime (a:=10) (f:=[(2, 1), (7, 2), (10487, 1)]) (.cons p2 (.cons p7 (.cons p10487 .nil))) (by decide +kernel)
private theorem p390536261 : Nat.Prime 390536261 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (19, 1), (1027727, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p1027727 .nil)))) (by decide +kernel)
private theorem p3931 : Nat.Prime 3931 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p131 .nil)))) (by decide +kernel)
private theorem p11486383 : Nat.Prime 11486383 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (487, 1), (3931, 1)]) (.cons p2 (.cons p3 (.cons p487 (.cons p3931 .nil)))) (by decide +kernel)
private theorem p390537023 : Nat.Prime 390537023 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (11486383, 1)]) (.cons p2 (.cons p17 (.cons p11486383 .nil))) (by decide +kernel)
private theorem row4939 : Covered 4939 4940 :=
  one (certified_pair (j:=4939) (d:=381) p390536261 p390537023 (by decide +kernel))
private theorem p3488339 : Nat.Prime 3488339 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (101, 1), (2467, 1)]) (.cons p2 (.cons p7 (.cons p101 (.cons p2467 .nil)))) (by decide +kernel)
private theorem p48836747 : Nat.Prime 48836747 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (3488339, 1)]) (.cons p2 (.cons p7 (.cons p3488339 .nil))) (by decide +kernel)
private theorem p390693977 : Nat.Prime 390693977 :=
  certified_prime (a:=3) (f:=[(2, 3), (48836747, 1)]) (.cons p2 (.cons p48836747 .nil)) (by decide +kernel)
private theorem p6529 : Nat.Prime 6529 :=
  certified_prime (a:=7) (f:=[(2, 7), (3, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p2298209 : Nat.Prime 2298209 :=
  certified_prime (a:=3) (f:=[(2, 5), (11, 1), (6529, 1)]) (.cons p2 (.cons p11 (.cons p6529 .nil))) (by decide +kernel)
private theorem p390695531 : Nat.Prime 390695531 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (17, 1), (2298209, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p2298209 .nil)))) (by decide +kernel)
private theorem row4940 : Covered 4940 4941 :=
  one (certified_pair (j:=4940) (d:=777) p390693977 p390695531 (by decide +kernel))
private theorem p390852199 : Nat.Prime 390852199 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (11, 1), (29, 1), (43, 1), (1583, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p29 (.cons p43 (.cons p1583 .nil)))))) (by decide +kernel)
private theorem p390853597 : Nat.Prime 390853597 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 2), (17, 1), (61, 1), (641, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p61 (.cons p641 .nil)))))) (by decide +kernel)
private theorem row4941 : Covered 4941 4942 :=
  one (certified_pair (j:=4941) (d:=699) p390852199 p390853597 (by decide +kernel))
private theorem p2333 : Nat.Prime 2333 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (53, 1)]) (.cons p2 (.cons p11 (.cons p53 .nil))) (by decide +kernel)
private theorem p391010801 : Nat.Prime 391010801 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 2), (419, 1), (2333, 1)]) (.cons p2 (.cons p5 (.cons p419 (.cons p2333 .nil)))) (by decide +kernel)
private theorem p6329 : Nat.Prime 6329 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (113, 1)]) (.cons p2 (.cons p7 (.cons p113 .nil))) (by decide +kernel)
private theorem p12659 : Nat.Prime 12659 :=
  certified_prime (a:=2) (f:=[(2, 1), (6329, 1)]) (.cons p2 (.cons p6329 .nil)) (by decide +kernel)
private theorem p2962207 : Nat.Prime 2962207 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (13, 1), (12659, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p12659 .nil)))) (by decide +kernel)
private theorem p17773243 : Nat.Prime 17773243 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (2962207, 1)]) (.cons p2 (.cons p3 (.cons p2962207 .nil))) (by decide +kernel)
private theorem p391011347 : Nat.Prime 391011347 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (17773243, 1)]) (.cons p2 (.cons p11 (.cons p17773243 .nil))) (by decide +kernel)
private theorem row4942 : Covered 4942 4943 :=
  one (certified_pair (j:=4942) (d:=273) p391010801 p391011347 (by decide +kernel))
private theorem p391169153 : Nat.Prime 391169153 :=
  certified_prime (a:=5) (f:=[(2, 7), (11, 1), (367, 1), (757, 1)]) (.cons p2 (.cons p11 (.cons p367 (.cons p757 .nil)))) (by decide +kernel)
private theorem p662999 : Nat.Prime 662999 :=
  certified_prime (a:=14) (f:=[(2, 1), (7, 1), (23, 1), (29, 1), (71, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p29 (.cons p71 .nil))))) (by decide +kernel)
private theorem p391169411 : Nat.Prime 391169411 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (59, 1), (662999, 1)]) (.cons p2 (.cons p5 (.cons p59 (.cons p662999 .nil)))) (by decide +kernel)
private theorem row4943 : Covered 4943 4944 :=
  one (certified_pair (j:=4943) (d:=129) p391169153 p391169411 (by decide +kernel))
private theorem p1035257 : Nat.Prime 1035257 :=
  certified_prime (a:=3) (f:=[(2, 3), (151, 1), (857, 1)]) (.cons p2 (.cons p151 (.cons p857 .nil))) (by decide +kernel)
private theorem p391327147 : Nat.Prime 391327147 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 3), (7, 1), (1035257, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1035257 .nil)))) (by decide +kernel)
private theorem p7001 : Nat.Prime 7001 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 3), (7, 1)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p391327897 : Nat.Prime 391327897 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (17, 1), (137, 1), (7001, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p137 (.cons p7001 .nil))))) (by decide +kernel)
private theorem row4944 : Covered 4944 4945 :=
  one (certified_pair (j:=4944) (d:=375) p391327147 p391327897 (by decide +kernel))
private theorem p1471751 : Nat.Prime 1471751 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 3), (7, 1), (29, 2)]) (.cons p2 (.cons p5 (.cons p7 (.cons p29 .nil)))) (by decide +kernel)
private theorem p391485767 : Nat.Prime 391485767 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (19, 1), (1471751, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p1471751 .nil)))) (by decide +kernel)
private theorem p161771 : Nat.Prime 161771 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (7, 1), (2311, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p2311 .nil)))) (by decide +kernel)
private theorem p391485821 : Nat.Prime 391485821 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (11, 2), (161771, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p161771 .nil)))) (by decide +kernel)
private theorem row4945 : Covered 4945 4946 :=
  one (certified_pair (j:=4945) (d:=27) p391485767 p391485821 (by decide +kernel))
private theorem p90199 : Nat.Prime 90199 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5011, 1)]) (.cons p2 (.cons p3 (.cons p5011 .nil))) (by decide +kernel)
private theorem p391644059 : Nat.Prime 391644059 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (167, 1), (90199, 1)]) (.cons p2 (.cons p13 (.cons p167 (.cons p90199 .nil)))) (by decide +kernel)
private theorem p391644137 : Nat.Prime 391644137 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (41, 1), (53, 1), (1733, 1)]) (.cons p2 (.cons p13 (.cons p41 (.cons p53 (.cons p1733 .nil))))) (by decide +kernel)
private theorem row4946 : Covered 4946 4947 :=
  one (certified_pair (j:=4946) (d:=39) p391644059 p391644137 (by decide +kernel))
private theorem p9677 : Nat.Prime 9677 :=
  certified_prime (a:=2) (f:=[(2, 2), (41, 1), (59, 1)]) (.cons p2 (.cons p41 (.cons p59 .nil))) (by decide +kernel)
private theorem p391802377 : Nat.Prime 391802377 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (7, 1), (241, 1), (9677, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p241 (.cons p9677 .nil))))) (by decide +kernel)
private theorem p391802491 : Nat.Prime 391802491 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (31, 1), (317, 1), (443, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 (.cons p317 (.cons p443 .nil)))))) (by decide +kernel)
private theorem row4947 : Covered 4947 4948 :=
  one (certified_pair (j:=4947) (d:=57) p391802377 p391802491 (by decide +kernel))
private theorem p391960691 : Nat.Prime 391960691 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (11, 1), (19, 1), (167, 1), (1123, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p19 (.cons p167 (.cons p1123 .nil)))))) (by decide +kernel)
private theorem p3499651 : Nat.Prime 3499651 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 2), (7, 1), (11, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p101 .nil)))))) (by decide +kernel)
private theorem p391960913 : Nat.Prime 391960913 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (3499651, 1)]) (.cons p2 (.cons p7 (.cons p3499651 .nil))) (by decide +kernel)
private theorem row4948 : Covered 4948 4949 :=
  one (certified_pair (j:=4948) (d:=111) p391960691 p391960913 (by decide +kernel))
private theorem p3547 : Nat.Prime 3547 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (197, 1)]) (.cons p2 (.cons p3 (.cons p197 .nil))) (by decide +kernel)
private theorem p21283 : Nat.Prime 21283 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (3547, 1)]) (.cons p2 (.cons p3 (.cons p3547 .nil))) (by decide +kernel)
private theorem p392117993 : Nat.Prime 392117993 :=
  certified_prime (a:=5) (f:=[(2, 3), (7, 2), (47, 1), (21283, 1)]) (.cons p2 (.cons p7 (.cons p47 (.cons p21283 .nil)))) (by decide +kernel)
private theorem p10273 : Nat.Prime 10273 :=
  certified_prime (a:=10) (f:=[(2, 5), (3, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p107 .nil))) (by decide +kernel)
private theorem p392120411 : Nat.Prime 392120411 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (11, 1), (347, 1), (10273, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p347 (.cons p10273 .nil))))) (by decide +kernel)
private theorem row4949 : Covered 4949 4950 :=
  one (certified_pair (j:=4949) (d:=1209) p392117993 p392120411 (by decide +kernel))
private theorem p392277289 : Nat.Prime 392277289 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 1), (13, 1), (397, 1), (3167, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p397 (.cons p3167 .nil))))) (by decide +kernel)
private theorem p1601 : Nat.Prime 1601 :=
  certified_prime (a:=3) (f:=[(2, 6), (5, 2)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p3203 : Nat.Prime 3203 :=
  certified_prime (a:=2) (f:=[(2, 1), (1601, 1)]) (.cons p2 (.cons p1601 .nil)) (by decide +kernel)
private theorem p2421469 : Nat.Prime 2421469 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 3), (7, 1), (3203, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p3203 .nil)))) (by decide +kernel)
private theorem p392277979 : Nat.Prime 392277979 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 4), (2421469, 1)]) (.cons p2 (.cons p3 (.cons p2421469 .nil))) (by decide +kernel)
private theorem row4950 : Covered 4950 4951 :=
  one (certified_pair (j:=4950) (d:=345) p392277289 p392277979 (by decide +kernel))
private theorem p1031 : Nat.Prime 1031 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (103, 1)]) (.cons p2 (.cons p5 (.cons p103 .nil))) (by decide +kernel)
private theorem p2213 : Nat.Prime 2213 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (79, 1)]) (.cons p2 (.cons p7 (.cons p79 .nil))) (by decide +kernel)
private theorem p392435717 : Nat.Prime 392435717 :=
  certified_prime (a:=2) (f:=[(2, 2), (43, 1), (1031, 1), (2213, 1)]) (.cons p2 (.cons p43 (.cons p1031 (.cons p2213 .nil)))) (by decide +kernel)
private theorem p74551 : Nat.Prime 74551 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (5, 2), (7, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p71 .nil))))) (by decide +kernel)
private theorem p28031177 : Nat.Prime 28031177 :=
  certified_prime (a:=3) (f:=[(2, 3), (47, 1), (74551, 1)]) (.cons p2 (.cons p47 (.cons p74551 .nil))) (by decide +kernel)
private theorem p392436479 : Nat.Prime 392436479 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (28031177, 1)]) (.cons p2 (.cons p7 (.cons p28031177 .nil))) (by decide +kernel)
private theorem row4951 : Covered 4951 4952 :=
  one (certified_pair (j:=4951) (d:=381) p392435717 p392436479 (by decide +kernel))
private theorem p233687 : Nat.Prime 233687 :=
  certified_prime (a:=5) (f:=[(2, 1), (331, 1), (353, 1)]) (.cons p2 (.cons p331 (.cons p353 .nil))) (by decide +kernel)
private theorem p1402123 : Nat.Prime 1402123 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (233687, 1)]) (.cons p2 (.cons p3 (.cons p233687 .nil))) (by decide +kernel)
private theorem p392594441 : Nat.Prime 392594441 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (7, 1), (1402123, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p1402123 .nil)))) (by decide +kernel)
private theorem p196297373 : Nat.Prime 196297373 :=
  certified_prime (a:=2) (f:=[(2, 2), (53, 1), (881, 1), (1051, 1)]) (.cons p2 (.cons p53 (.cons p881 (.cons p1051 .nil)))) (by decide +kernel)
private theorem p392594747 : Nat.Prime 392594747 :=
  certified_prime (a:=2) (f:=[(2, 1), (196297373, 1)]) (.cons p2 (.cons p196297373 .nil)) (by decide +kernel)
private theorem row4952 : Covered 4952 4953 :=
  one (certified_pair (j:=4952) (d:=153) p392594441 p392594747 (by decide +kernel))
private theorem p25411 : Nat.Prime 25411 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (11, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 .nil))))) (by decide +kernel)
private theorem p392752417 : Nat.Prime 392752417 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (7, 1), (23, 1), (25411, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 (.cons p25411 .nil))))) (by decide +kernel)
private theorem p382801 : Nat.Prime 382801 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 2), (11, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p29 .nil))))) (by decide +kernel)
private theorem p392753827 : Nat.Prime 392753827 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (19, 1), (382801, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p382801 .nil)))) (by decide +kernel)
private theorem row4953 : Covered 4953 4954 :=
  one (certified_pair (j:=4953) (d:=705) p392752417 p392753827 (by decide +kernel))
private theorem p19645583 : Nat.Prime 19645583 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 1), (19, 1), (43, 1), (1093, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p43 (.cons p1093 .nil))))) (by decide +kernel)
private theorem p392911661 : Nat.Prime 392911661 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (19645583, 1)]) (.cons p2 (.cons p5 (.cons p19645583 .nil))) (by decide +kernel)
private theorem p2017 : Nat.Prime 2017 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p3929117 : Nat.Prime 3929117 :=
  certified_prime (a:=2) (f:=[(2, 2), (487, 1), (2017, 1)]) (.cons p2 (.cons p487 (.cons p2017 .nil))) (by decide +kernel)
private theorem p196455851 : Nat.Prime 196455851 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 2), (3929117, 1)]) (.cons p2 (.cons p5 (.cons p3929117 .nil))) (by decide +kernel)
private theorem p392911703 : Nat.Prime 392911703 :=
  certified_prime (a:=5) (f:=[(2, 1), (196455851, 1)]) (.cons p2 (.cons p196455851 .nil)) (by decide +kernel)
private theorem row4954 : Covered 4954 4955 :=
  one (certified_pair (j:=4954) (d:=21) p392911661 p392911703 (by decide +kernel))
private theorem p2377 : Nat.Prime 2377 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p41341 : Nat.Prime 41341 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (13, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p53 .nil))))) (by decide +kernel)
private theorem p393070229 : Nat.Prime 393070229 :=
  certified_prime (a:=2) (f:=[(2, 2), (2377, 1), (41341, 1)]) (.cons p2 (.cons p2377 (.cons p41341 .nil))) (by decide +kernel)
private theorem p8837 : Nat.Prime 8837 :=
  certified_prime (a:=2) (f:=[(2, 2), (47, 2)]) (.cons p2 (.cons p47 .nil)) (by decide +kernel)
private theorem p706961 : Nat.Prime 706961 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (8837, 1)]) (.cons p2 (.cons p5 (.cons p8837 .nil))) (by decide +kernel)
private theorem p196535159 : Nat.Prime 196535159 :=
  certified_prime (a:=7) (f:=[(2, 1), (139, 1), (706961, 1)]) (.cons p2 (.cons p139 (.cons p706961 .nil))) (by decide +kernel)
private theorem p393070319 : Nat.Prime 393070319 :=
  certified_prime (a:=11) (f:=[(2, 1), (196535159, 1)]) (.cons p2 (.cons p196535159 .nil)) (by decide +kernel)
private theorem row4955 : Covered 4955 4956 :=
  one (certified_pair (j:=4955) (d:=45) p393070229 p393070319 (by decide +kernel))
private theorem p21587 : Nat.Prime 21587 :=
  certified_prime (a:=2) (f:=[(2, 1), (43, 1), (251, 1)]) (.cons p2 (.cons p43 (.cons p251 .nil))) (by decide +kernel)
private theorem p393228793 : Nat.Prime 393228793 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (11, 1), (23, 1), (21587, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p23 (.cons p21587 .nil))))) (by decide +kernel)
private theorem p16384541 : Nat.Prime 16384541 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (409, 1), (2003, 1)]) (.cons p2 (.cons p5 (.cons p409 (.cons p2003 .nil)))) (by decide +kernel)
private theorem p32769083 : Nat.Prime 32769083 :=
  certified_prime (a:=2) (f:=[(2, 1), (16384541, 1)]) (.cons p2 (.cons p16384541 .nil)) (by decide +kernel)
private theorem p65538167 : Nat.Prime 65538167 :=
  certified_prime (a:=5) (f:=[(2, 1), (32769083, 1)]) (.cons p2 (.cons p32769083 .nil)) (by decide +kernel)
private theorem p393229003 : Nat.Prime 393229003 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (65538167, 1)]) (.cons p2 (.cons p3 (.cons p65538167 .nil))) (by decide +kernel)
private theorem row4956 : Covered 4956 4957 :=
  one (certified_pair (j:=4956) (d:=105) p393228793 p393229003 (by decide +kernel))
private theorem p393387539 : Nat.Prime 393387539 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (41, 1), (167, 1), (1249, 1)]) (.cons p2 (.cons p23 (.cons p41 (.cons p167 (.cons p1249 .nil))))) (by decide +kernel)
private theorem p3512389 : Nat.Prime 3512389 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (11, 2), (41, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p41 (.cons p59 .nil))))) (by decide +kernel)
private theorem p393387569 : Nat.Prime 393387569 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (3512389, 1)]) (.cons p2 (.cons p7 (.cons p3512389 .nil))) (by decide +kernel)
private theorem row4957 : Covered 4957 4958 :=
  one (certified_pair (j:=4957) (d:=15) p393387539 p393387569 (by decide +kernel))
private theorem p393545951 : Nat.Prime 393545951 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (7, 2), (29, 2), (191, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p29 (.cons p191 .nil))))) (by decide +kernel)
private theorem p44179 : Nat.Prime 44179 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (37, 1), (199, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p199 .nil)))) (by decide +kernel)
private theorem p393546533 : Nat.Prime 393546533 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (131, 1), (44179, 1)]) (.cons p2 (.cons p17 (.cons p131 (.cons p44179 .nil)))) (by decide +kernel)
private theorem row4958 : Covered 4958 4959 :=
  one (certified_pair (j:=4958) (d:=291) p393545951 p393546533 (by decide +kernel))
private theorem p393704713 : Nat.Prime 393704713 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 5), (31, 1), (47, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p47 (.cons p139 .nil))))) (by decide +kernel)
private theorem p771971 : Nat.Prime 771971 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (17, 1), (19, 1), (239, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p19 (.cons p239 .nil))))) (by decide +kernel)
private theorem p393705211 : Nat.Prime 393705211 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (17, 1), (771971, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p771971 .nil))))) (by decide +kernel)
private theorem row4959 : Covered 4959 4960 :=
  one (certified_pair (j:=4959) (d:=249) p393704713 p393705211 (by decide +kernel))
private theorem p10364831 : Nat.Prime 10364831 :=
  certified_prime (a:=22) (f:=[(2, 1), (5, 1), (7, 1), (263, 1), (563, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p263 (.cons p563 .nil))))) (by decide +kernel)
private theorem p393863579 : Nat.Prime 393863579 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (10364831, 1)]) (.cons p2 (.cons p19 (.cons p10364831 .nil))) (by decide +kernel)
private theorem p8363 : Nat.Prime 8363 :=
  certified_prime (a:=2) (f:=[(2, 1), (37, 1), (113, 1)]) (.cons p2 (.cons p37 (.cons p113 .nil))) (by decide +kernel)
private theorem p393863849 : Nat.Prime 393863849 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (29, 2), (8363, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p8363 .nil)))) (by decide +kernel)
private theorem row4960 : Covered 4960 4961 :=
  one (certified_pair (j:=4960) (d:=135) p393863579 p393863849 (by decide +kernel))
private theorem p617 : Nat.Prime 617 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (11, 1)]) (.cons p2 (.cons p7 (.cons p11 .nil))) (by decide +kernel)
private theorem p412157 : Nat.Prime 412157 :=
  certified_prime (a:=2) (f:=[(2, 2), (167, 1), (617, 1)]) (.cons p2 (.cons p167 (.cons p617 .nil))) (by decide +kernel)
private theorem p394022093 : Nat.Prime 394022093 :=
  certified_prime (a:=2) (f:=[(2, 2), (239, 1), (412157, 1)]) (.cons p2 (.cons p239 (.cons p412157 .nil))) (by decide +kernel)
private theorem p394022903 : Nat.Prime 394022903 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (13, 1), (47, 1), (73, 1), (631, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p47 (.cons p73 (.cons p631 .nil)))))) (by decide +kernel)
private theorem row4961 : Covered 4961 4962 :=
  one (certified_pair (j:=4961) (d:=405) p394022093 p394022903 (by decide +kernel))
private theorem p21023 : Nat.Prime 21023 :=
  certified_prime (a:=5) (f:=[(2, 1), (23, 1), (457, 1)]) (.cons p2 (.cons p23 (.cons p457 .nil))) (by decide +kernel)
private theorem p394181251 : Nat.Prime 394181251 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 5), (21023, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p21023 .nil)))) (by decide +kernel)
private theorem p64157 : Nat.Prime 64157 :=
  certified_prime (a:=2) (f:=[(2, 2), (43, 1), (373, 1)]) (.cons p2 (.cons p43 (.cons p373 .nil))) (by decide +kernel)
private theorem p513257 : Nat.Prime 513257 :=
  certified_prime (a:=3) (f:=[(2, 3), (64157, 1)]) (.cons p2 (.cons p64157 .nil)) (by decide +kernel)
private theorem p394181377 : Nat.Prime 394181377 :=
  certified_prime (a:=10) (f:=[(2, 8), (3, 1), (513257, 1)]) (.cons p2 (.cons p3 (.cons p513257 .nil))) (by decide +kernel)
private theorem row4962 : Covered 4962 4963 :=
  one (certified_pair (j:=4962) (d:=63) p394181251 p394181377 (by decide +kernel))
private theorem p394340033 : Nat.Prime 394340033 :=
  certified_prime (a:=3) (f:=[(2, 6), (103, 1), (163, 1), (367, 1)]) (.cons p2 (.cons p103 (.cons p163 (.cons p367 .nil)))) (by decide +kernel)
private theorem p7487 : Nat.Prime 7487 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (197, 1)]) (.cons p2 (.cons p19 (.cons p197 .nil))) (by decide +kernel)
private theorem p394340291 : Nat.Prime 394340291 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (23, 1), (229, 1), (7487, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p229 (.cons p7487 .nil))))) (by decide +kernel)
private theorem row4963 : Covered 4963 4964 :=
  one (certified_pair (j:=4963) (d:=129) p394340033 p394340291 (by decide +kernel))
private theorem p557 : Nat.Prime 557 :=
  certified_prime (a:=2) (f:=[(2, 2), (139, 1)]) (.cons p2 (.cons p139 .nil)) (by decide +kernel)
private theorem p24509 : Nat.Prime 24509 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (557, 1)]) (.cons p2 (.cons p11 (.cons p557 .nil))) (by decide +kernel)
private theorem p196073 : Nat.Prime 196073 :=
  certified_prime (a:=3) (f:=[(2, 3), (24509, 1)]) (.cons p2 (.cons p24509 .nil)) (by decide +kernel)
private theorem p394498877 : Nat.Prime 394498877 :=
  certified_prime (a:=2) (f:=[(2, 2), (503, 1), (196073, 1)]) (.cons p2 (.cons p503 (.cons p196073 .nil))) (by decide +kernel)
private theorem p42899 : Nat.Prime 42899 :=
  certified_prime (a:=2) (f:=[(2, 1), (89, 1), (241, 1)]) (.cons p2 (.cons p89 (.cons p241 .nil))) (by decide +kernel)
private theorem p197249603 : Nat.Prime 197249603 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 2), (19, 1), (42899, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p42899 .nil)))) (by decide +kernel)
private theorem p394499207 : Nat.Prime 394499207 :=
  certified_prime (a:=5) (f:=[(2, 1), (197249603, 1)]) (.cons p2 (.cons p197249603 .nil)) (by decide +kernel)
private theorem row4964 : Covered 4964 4965 :=
  one (certified_pair (j:=4964) (d:=165) p394498877 p394499207 (by decide +kernel))
private theorem p6571 : Nat.Prime 6571 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p73 .nil)))) (by decide +kernel)
private theorem p144563 : Nat.Prime 144563 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (6571, 1)]) (.cons p2 (.cons p11 (.cons p6571 .nil))) (by decide +kernel)
private theorem p394656991 : Nat.Prime 394656991 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (13, 1), (144563, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 (.cons p144563 .nil)))))) (by decide +kernel)
private theorem p394658917 : Nat.Prime 394658917 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (109, 1), (181, 1), (1667, 1)]) (.cons p2 (.cons p3 (.cons p109 (.cons p181 (.cons p1667 .nil))))) (by decide +kernel)
private theorem row4965 : Covered 4965 4966 :=
  one (certified_pair (j:=4965) (d:=963) p394656991 p394658917 (by decide +kernel))
private theorem p809051 : Nat.Prime 809051 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (11, 1), (1471, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p1471 .nil)))) (by decide +kernel)
private theorem p394816889 : Nat.Prime 394816889 :=
  certified_prime (a:=3) (f:=[(2, 3), (61, 1), (809051, 1)]) (.cons p2 (.cons p61 (.cons p809051 .nil))) (by decide +kernel)
private theorem p17946223 : Nat.Prime 17946223 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (7, 1), (19, 1), (43, 1), (523, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p43 (.cons p523 .nil)))))) (by decide +kernel)
private theorem p394816907 : Nat.Prime 394816907 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (17946223, 1)]) (.cons p2 (.cons p11 (.cons p17946223 .nil))) (by decide +kernel)
private theorem row4966 : Covered 4966 4967 :=
  one (certified_pair (j:=4966) (d:=9) p394816889 p394816907 (by decide +kernel))
private theorem p1789 : Nat.Prime 1789 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (149, 1)]) (.cons p2 (.cons p3 (.cons p149 .nil))) (by decide +kernel)
private theorem p394975421 : Nat.Prime 394975421 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (19, 1), (83, 1), (1789, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p19 (.cons p83 (.cons p1789 .nil)))))) (by decide +kernel)
private theorem p3347257 : Nat.Prime 3347257 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (11, 1), (31, 1), (409, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p31 (.cons p409 .nil))))) (by decide +kernel)
private theorem p394976327 : Nat.Prime 394976327 :=
  certified_prime (a:=5) (f:=[(2, 1), (59, 1), (3347257, 1)]) (.cons p2 (.cons p59 (.cons p3347257 .nil))) (by decide +kernel)
private theorem row4967 : Covered 4967 4968 :=
  one (certified_pair (j:=4967) (d:=453) p394975421 p394976327 (by decide +kernel))
private theorem p2195191 : Nat.Prime 2195191 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 2), (5, 1), (24391, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p24391 .nil)))) (by decide +kernel)
private theorem p395134381 : Nat.Prime 395134381 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (5, 1), (2195191, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2195191 .nil)))) (by decide +kernel)
private theorem p14557 : Nat.Prime 14557 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1213, 1)]) (.cons p2 (.cons p3 (.cons p1213 .nil))) (by decide +kernel)
private theorem p2270893 : Nat.Prime 2270893 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (14557, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p14557 .nil)))) (by decide +kernel)
private theorem p395135383 : Nat.Prime 395135383 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (29, 1), (2270893, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p2270893 .nil)))) (by decide +kernel)
private theorem row4968 : Covered 4968 4969 :=
  one (certified_pair (j:=4968) (d:=501) p395134381 p395135383 (by decide +kernel))
private theorem p3271 : Nat.Prime 3271 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p109 .nil)))) (by decide +kernel)
private theorem p49411727 : Nat.Prime 49411727 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (13, 1), (83, 1), (3271, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p83 (.cons p3271 .nil))))) (by decide +kernel)
private theorem p395293817 : Nat.Prime 395293817 :=
  certified_prime (a:=3) (f:=[(2, 3), (49411727, 1)]) (.cons p2 (.cons p49411727 .nil)) (by decide +kernel)
private theorem p5279 : Nat.Prime 5279 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (13, 1), (29, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p29 .nil)))) (by decide +kernel)
private theorem p158371 : Nat.Prime 158371 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (5279, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p5279 .nil)))) (by decide +kernel)
private theorem p49411753 : Nat.Prime 49411753 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (13, 1), (158371, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p158371 .nil)))) (by decide +kernel)
private theorem p197647013 : Nat.Prime 197647013 :=
  certified_prime (a:=2) (f:=[(2, 2), (49411753, 1)]) (.cons p2 (.cons p49411753 .nil)) (by decide +kernel)
private theorem p395294027 : Nat.Prime 395294027 :=
  certified_prime (a:=2) (f:=[(2, 1), (197647013, 1)]) (.cons p2 (.cons p197647013 .nil)) (by decide +kernel)
private theorem row4969 : Covered 4969 4970 :=
  one (certified_pair (j:=4969) (d:=105) p395293817 p395294027 (by decide +kernel))
private theorem p3011 : Nat.Prime 3011 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p43 .nil)))) (by decide +kernel)
private theorem p16417 : Nat.Prime 16417 :=
  certified_prime (a:=10) (f:=[(2, 5), (3, 3), (19, 1)]) (.cons p2 (.cons p3 (.cons p19 .nil))) (by decide +kernel)
private theorem p395452697 : Nat.Prime 395452697 :=
  certified_prime (a:=3) (f:=[(2, 3), (3011, 1), (16417, 1)]) (.cons p2 (.cons p3011 (.cons p16417 .nil))) (by decide +kernel)
private theorem p17749 : Nat.Prime 17749 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (17, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p29 .nil)))) (by decide +kernel)
private theorem p70997 : Nat.Prime 70997 :=
  certified_prime (a:=2) (f:=[(2, 2), (17749, 1)]) (.cons p2 (.cons p17749 .nil)) (by decide +kernel)
private theorem p395453291 : Nat.Prime 395453291 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (557, 1), (70997, 1)]) (.cons p2 (.cons p5 (.cons p557 (.cons p70997 .nil)))) (by decide +kernel)
private theorem row4970 : Covered 4970 4971 :=
  one (certified_pair (j:=4970) (d:=297) p395452697 p395453291 (by decide +kernel))
private theorem p130307 : Nat.Prime 130307 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (5923, 1)]) (.cons p2 (.cons p11 (.cons p5923 .nil))) (by decide +kernel)
private theorem p65935343 : Nat.Prime 65935343 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (23, 1), (130307, 1)]) (.cons p2 (.cons p11 (.cons p23 (.cons p130307 .nil)))) (by decide +kernel)
private theorem p395612059 : Nat.Prime 395612059 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (65935343, 1)]) (.cons p2 (.cons p3 (.cons p65935343 .nil))) (by decide +kernel)
private theorem p829 : Nat.Prime 829 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p1657 : Nat.Prime 1657 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p5494613 : Nat.Prime 5494613 :=
  certified_prime (a:=2) (f:=[(2, 2), (829, 1), (1657, 1)]) (.cons p2 (.cons p829 (.cons p1657 .nil))) (by decide +kernel)
private theorem p395612137 : Nat.Prime 395612137 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 2), (5494613, 1)]) (.cons p2 (.cons p3 (.cons p5494613 .nil))) (by decide +kernel)
private theorem row4971 : Covered 4971 4972 :=
  one (certified_pair (j:=4971) (d:=39) p395612059 p395612137 (by decide +kernel))
private theorem p197885489 : Nat.Prime 197885489 :=
  certified_prime (a:=3) (f:=[(2, 4), (977, 1), (12659, 1)]) (.cons p2 (.cons p977 (.cons p12659 .nil))) (by decide +kernel)
private theorem p395770979 : Nat.Prime 395770979 :=
  certified_prime (a:=2) (f:=[(2, 1), (197885489, 1)]) (.cons p2 (.cons p197885489 .nil)) (by decide +kernel)
private theorem p76819 : Nat.Prime 76819 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (7, 1), (31, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 (.cons p59 .nil))))) (by decide +kernel)
private theorem p395771489 : Nat.Prime 395771489 :=
  certified_prime (a:=3) (f:=[(2, 5), (7, 1), (23, 1), (76819, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p76819 .nil)))) (by decide +kernel)
private theorem row4972 : Covered 4972 4973 :=
  one (certified_pair (j:=4972) (d:=255) p395770979 p395771489 (by decide +kernel))
private theorem p395930207 : Nat.Prime 395930207 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (89, 1), (197, 1), (1613, 1)]) (.cons p2 (.cons p7 (.cons p89 (.cons p197 (.cons p1613 .nil))))) (by decide +kernel)
private theorem p63901 : Nat.Prime 63901 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 2), (5, 2), (71, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p71 .nil)))) (by decide +kernel)
private theorem p395930597 : Nat.Prime 395930597 :=
  certified_prime (a:=2) (f:=[(2, 2), (1549, 1), (63901, 1)]) (.cons p2 (.cons p1549 (.cons p63901 .nil))) (by decide +kernel)
private theorem row4973 : Covered 4973 4974 :=
  one (certified_pair (j:=4973) (d:=195) p395930207 p395930597 (by decide +kernel))
private theorem p607 : Nat.Prime 607 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p101 .nil))) (by decide +kernel)
private theorem p3474469 : Nat.Prime 3474469 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (53, 1), (607, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p607 .nil)))) (by decide +kernel)
private theorem p396089467 : Nat.Prime 396089467 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (19, 1), (3474469, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p3474469 .nil)))) (by decide +kernel)
private theorem p9103 : Nat.Prime 9103 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (37, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p41 .nil)))) (by decide +kernel)
private theorem p396089737 : Nat.Prime 396089737 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (7, 2), (37, 1), (9103, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p37 (.cons p9103 .nil))))) (by decide +kernel)
private theorem row4974 : Covered 4974 4975 :=
  one (certified_pair (j:=4974) (d:=135) p396089467 p396089737 (by decide +kernel))
private theorem p5953 : Nat.Prime 5953 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p23813 : Nat.Prime 23813 :=
  certified_prime (a:=2) (f:=[(2, 2), (5953, 1)]) (.cons p2 (.cons p5953 .nil)) (by decide +kernel)
private theorem p1905041 : Nat.Prime 1905041 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (23813, 1)]) (.cons p2 (.cons p5 (.cons p23813 .nil))) (by decide +kernel)
private theorem p49531067 : Nat.Prime 49531067 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (1905041, 1)]) (.cons p2 (.cons p13 (.cons p1905041 .nil))) (by decide +kernel)
private theorem p396248537 : Nat.Prime 396248537 :=
  certified_prime (a:=3) (f:=[(2, 3), (49531067, 1)]) (.cons p2 (.cons p49531067 .nil)) (by decide +kernel)
private theorem p41233 : Nat.Prime 41233 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (859, 1)]) (.cons p2 (.cons p3 (.cons p859 .nil))) (by decide +kernel)
private theorem p396249131 : Nat.Prime 396249131 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (31, 2), (41233, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p41233 .nil)))) (by decide +kernel)
private theorem row4975 : Covered 4975 4976 :=
  one (certified_pair (j:=4975) (d:=297) p396248537 p396249131 (by decide +kernel))
private theorem p38833 : Nat.Prime 38833 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (809, 1)]) (.cons p2 (.cons p3 (.cons p809 .nil))) (by decide +kernel)
private theorem p49550909 : Nat.Prime 49550909 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (29, 1), (38833, 1)]) (.cons p2 (.cons p11 (.cons p29 (.cons p38833 .nil)))) (by decide +kernel)
private theorem p396407273 : Nat.Prime 396407273 :=
  certified_prime (a:=3) (f:=[(2, 3), (49550909, 1)]) (.cons p2 (.cons p49550909 .nil)) (by decide +kernel)
private theorem p19447 : Nat.Prime 19447 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (463, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p463 .nil)))) (by decide +kernel)
private theorem p311153 : Nat.Prime 311153 :=
  certified_prime (a:=3) (f:=[(2, 4), (19447, 1)]) (.cons p2 (.cons p19447 .nil)) (by decide +kernel)
private theorem p396408923 : Nat.Prime 396408923 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (13, 1), (311153, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p311153 .nil)))) (by decide +kernel)
private theorem row4976 : Covered 4976 4977 :=
  one (certified_pair (j:=4976) (d:=825) p396407273 p396408923 (by decide +kernel))
private theorem p2389 : Nat.Prime 2389 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (199, 1)]) (.cons p2 (.cons p3 (.cons p199 .nil))) (by decide +kernel)
private theorem p138563 : Nat.Prime 138563 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (2389, 1)]) (.cons p2 (.cons p29 (.cons p2389 .nil))) (by decide +kernel)
private theorem p396567307 : Nat.Prime 396567307 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (53, 1), (138563, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p138563 .nil)))) (by decide +kernel)
private theorem p89317 : Nat.Prime 89317 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (827, 1)]) (.cons p2 (.cons p3 (.cons p827 .nil))) (by decide +kernel)
private theorem p396567481 : Nat.Prime 396567481 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 1), (37, 1), (89317, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 (.cons p89317 .nil))))) (by decide +kernel)
private theorem row4977 : Covered 4977 4978 :=
  one (certified_pair (j:=4977) (d:=87) p396567307 p396567481 (by decide +kernel))
private theorem p5667523 : Nat.Prime 5667523 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (23, 1), (5867, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 (.cons p5867 .nil))))) (by decide +kernel)
private theorem p396726611 : Nat.Prime 396726611 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (5667523, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p5667523 .nil)))) (by decide +kernel)
private theorem p370081 : Nat.Prime 370081 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 2), (5, 1), (257, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p257 .nil)))) (by decide +kernel)
private theorem p396726833 : Nat.Prime 396726833 :=
  certified_prime (a:=3) (f:=[(2, 4), (67, 1), (370081, 1)]) (.cons p2 (.cons p67 (.cons p370081 .nil))) (by decide +kernel)
private theorem row4978 : Covered 4978 4979 :=
  one (certified_pair (j:=4978) (d:=111) p396726611 p396726833 (by decide +kernel))
private theorem p2647 : Nat.Prime 2647 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (7, 2)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p396885887 : Nat.Prime 396885887 :=
  certified_prime (a:=5) (f:=[(2, 1), (61, 1), (1229, 1), (2647, 1)]) (.cons p2 (.cons p61 (.cons p1229 (.cons p2647 .nil)))) (by decide +kernel)
private theorem p3491 : Nat.Prime 3491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (349, 1)]) (.cons p2 (.cons p5 (.cons p349 .nil))) (by decide +kernel)
private theorem p6983 : Nat.Prime 6983 :=
  certified_prime (a:=5) (f:=[(2, 1), (3491, 1)]) (.cons p2 (.cons p3491 .nil)) (by decide +kernel)
private theorem p13967 : Nat.Prime 13967 :=
  certified_prime (a:=5) (f:=[(2, 1), (6983, 1)]) (.cons p2 (.cons p6983 .nil)) (by decide +kernel)
private theorem p99221569 : Nat.Prime 99221569 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 1), (37, 1), (13967, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p13967 .nil)))) (by decide +kernel)
private theorem p396886277 : Nat.Prime 396886277 :=
  certified_prime (a:=2) (f:=[(2, 2), (99221569, 1)]) (.cons p2 (.cons p99221569 .nil)) (by decide +kernel)
private theorem row4979 : Covered 4979 4980 :=
  one (certified_pair (j:=4979) (d:=195) p396885887 p396886277 (by decide +kernel))
private theorem p397045171 : Nat.Prime 397045171 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (619, 1), (7127, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p619 (.cons p7127 .nil))))) (by decide +kernel)
private theorem p42859 : Nat.Prime 42859 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 2), (2381, 1)]) (.cons p2 (.cons p3 (.cons p2381 .nil))) (by decide +kernel)
private theorem p397045777 : Nat.Prime 397045777 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (193, 1), (42859, 1)]) (.cons p2 (.cons p3 (.cons p193 (.cons p42859 .nil)))) (by decide +kernel)
private theorem row4980 : Covered 4980 4981 :=
  one (certified_pair (j:=4980) (d:=303) p397045171 p397045777 (by decide +kernel))
private theorem p53359 : Nat.Prime 53359 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (8893, 1)]) (.cons p2 (.cons p3 (.cons p8893 .nil))) (by decide +kernel)
private theorem p397204397 : Nat.Prime 397204397 :=
  certified_prime (a:=2) (f:=[(2, 2), (1861, 1), (53359, 1)]) (.cons p2 (.cons p1861 (.cons p53359 .nil))) (by decide +kernel)
private theorem p74383 : Nat.Prime 74383 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 2), (11, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p23 .nil))))) (by decide +kernel)
private theorem p2231491 : Nat.Prime 2231491 :=
  certified_prime (a:=17) (f:=[(2, 1), (3, 1), (5, 1), (74383, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p74383 .nil)))) (by decide +kernel)
private theorem p397205399 : Nat.Prime 397205399 :=
  certified_prime (a:=13) (f:=[(2, 1), (89, 1), (2231491, 1)]) (.cons p2 (.cons p89 (.cons p2231491 .nil))) (by decide +kernel)
private theorem row4981 : Covered 4981 4982 :=
  one (certified_pair (j:=4981) (d:=501) p397204397 p397205399 (by decide +kernel))
private theorem p4987 : Nat.Prime 4987 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (277, 1)]) (.cons p2 (.cons p3 (.cons p277 .nil))) (by decide +kernel)
private theorem p2393761 : Nat.Prime 2393761 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 1), (5, 1), (4987, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p4987 .nil)))) (by decide +kernel)
private theorem p397364327 : Nat.Prime 397364327 :=
  certified_prime (a:=5) (f:=[(2, 1), (83, 1), (2393761, 1)]) (.cons p2 (.cons p83 (.cons p2393761 .nil))) (by decide +kernel)
private theorem p397364381 : Nat.Prime 397364381 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (29, 1), (97, 1), (1009, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p29 (.cons p97 (.cons p1009 .nil)))))) (by decide +kernel)
private theorem row4982 : Covered 4982 4983 :=
  one (certified_pair (j:=4982) (d:=27) p397364327 p397364381 (by decide +kernel))
private theorem p397523827 : Nat.Prime 397523827 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (751, 1), (4201, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p751 (.cons p4201 .nil))))) (by decide +kernel)
private theorem p223831 : Nat.Prime 223831 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (5, 1), (829, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p829 .nil)))) (by decide +kernel)
private theorem p397523857 : Nat.Prime 397523857 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (37, 1), (223831, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p223831 .nil)))) (by decide +kernel)
private theorem row4983 : Covered 4983 4984 :=
  one (certified_pair (j:=4983) (d:=15) p397523827 p397523857 (by decide +kernel))
private theorem p5167 : Nat.Prime 5167 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (7, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p41 .nil)))) (by decide +kernel)
private theorem p397683323 : Nat.Prime 397683323 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (1327, 1), (5167, 1)]) (.cons p2 (.cons p29 (.cons p1327 (.cons p5167 .nil)))) (by decide +kernel)
private theorem p397683401 : Nat.Prime 397683401 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (37, 1), (61, 1), (881, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p61 (.cons p881 .nil))))) (by decide +kernel)
private theorem row4984 : Covered 4984 4985 :=
  one (certified_pair (j:=4984) (d:=39) p397683323 p397683401 (by decide +kernel))
private theorem p397842911 : Nat.Prime 397842911 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (53, 1), (173, 1), (4339, 1)]) (.cons p2 (.cons p5 (.cons p53 (.cons p173 (.cons p4339 .nil))))) (by decide +kernel)
private theorem p397842917 : Nat.Prime 397842917 :=
  certified_prime (a:=2) (f:=[(2, 2), (9973, 2)]) (.cons p2 (.cons p9973 .nil)) (by decide +kernel)
private theorem row4985 : Covered 4985 4986 :=
  one (certified_pair (j:=4985) (d:=3) p397842911 p397842917 (by decide +kernel))
private theorem p9871 : Nat.Prime 9871 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p47 .nil))))) (by decide +kernel)
private theorem p118453 : Nat.Prime 118453 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (9871, 1)]) (.cons p2 (.cons p3 (.cons p9871 .nil))) (by decide +kernel)
private theorem p33166841 : Nat.Prime 33166841 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (7, 1), (118453, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p118453 .nil)))) (by decide +kernel)
private theorem p398002093 : Nat.Prime 398002093 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (33166841, 1)]) (.cons p2 (.cons p3 (.cons p33166841 .nil))) (by decide +kernel)
private theorem p9041 : Nat.Prime 9041 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (113, 1)]) (.cons p2 (.cons p5 (.cons p113 .nil))) (by decide +kernel)
private theorem p398002903 : Nat.Prime 398002903 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (23, 1), (29, 1), (9041, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p23 (.cons p29 (.cons p9041 .nil)))))) (by decide +kernel)
private theorem row4986 : Covered 4986 4987 :=
  one (certified_pair (j:=4986) (d:=405) p398002093 p398002903 (by decide +kernel))
private theorem p55331 : Nat.Prime 55331 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (503, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p503 .nil)))) (by decide +kernel)
private theorem p398161877 : Nat.Prime 398161877 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (257, 1), (55331, 1)]) (.cons p2 (.cons p7 (.cons p257 (.cons p55331 .nil)))) (by decide +kernel)
private theorem p8693 : Nat.Prime 8693 :=
  certified_prime (a:=2) (f:=[(2, 2), (41, 1), (53, 1)]) (.cons p2 (.cons p41 (.cons p53 .nil))) (by decide +kernel)
private theorem p17387 : Nat.Prime 17387 :=
  certified_prime (a:=2) (f:=[(2, 1), (8693, 1)]) (.cons p2 (.cons p8693 .nil)) (by decide +kernel)
private theorem p7963247 : Nat.Prime 7963247 :=
  certified_prime (a:=5) (f:=[(2, 1), (229, 1), (17387, 1)]) (.cons p2 (.cons p229 (.cons p17387 .nil))) (by decide +kernel)
private theorem p398162351 : Nat.Prime 398162351 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 2), (7963247, 1)]) (.cons p2 (.cons p5 (.cons p7963247 .nil))) (by decide +kernel)
private theorem row4987 : Covered 4987 4988 :=
  one (certified_pair (j:=4987) (d:=237) p398161877 p398162351 (by decide +kernel))
private theorem p1459 : Nat.Prime 1459 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 6)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p398321591 : Nat.Prime 398321591 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (23, 1), (1187, 1), (1459, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p1187 (.cons p1459 .nil))))) (by decide +kernel)
private theorem p99580483 : Nat.Prime 99580483 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (19, 1), (71, 1), (1367, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p71 (.cons p1367 .nil))))) (by decide +kernel)
private theorem p398321933 : Nat.Prime 398321933 :=
  certified_prime (a:=2) (f:=[(2, 2), (99580483, 1)]) (.cons p2 (.cons p99580483 .nil)) (by decide +kernel)
private theorem row4988 : Covered 4988 4989 :=
  one (certified_pair (j:=4988) (d:=171) p398321591 p398321933 (by decide +kernel))
private theorem p37061 : Nat.Prime 37061 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (17, 1), (109, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p109 .nil)))) (by decide +kernel)
private theorem p296489 : Nat.Prime 296489 :=
  certified_prime (a:=3) (f:=[(2, 3), (37061, 1)]) (.cons p2 (.cons p37061 .nil)) (by decide +kernel)
private theorem p4150847 : Nat.Prime 4150847 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (296489, 1)]) (.cons p2 (.cons p7 (.cons p296489 .nil))) (by decide +kernel)
private theorem p398481313 : Nat.Prime 398481313 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (4150847, 1)]) (.cons p2 (.cons p3 (.cons p4150847 .nil))) (by decide +kernel)
private theorem p10567 : Nat.Prime 10567 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (587, 1)]) (.cons p2 (.cons p3 (.cons p587 .nil))) (by decide +kernel)
private theorem p398481571 : Nat.Prime 398481571 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 2), (5, 1), (419, 1), (10567, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p419 (.cons p10567 .nil))))) (by decide +kernel)
private theorem row4989 : Covered 4989 4990 :=
  one (certified_pair (j:=4989) (d:=129) p398481313 p398481571 (by decide +kernel))
private theorem p27211 : Nat.Prime 27211 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (5, 1), (907, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p907 .nil)))) (by decide +kernel)
private theorem p398641151 : Nat.Prime 398641151 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 2), (293, 1), (27211, 1)]) (.cons p2 (.cons p5 (.cons p293 (.cons p27211 .nil)))) (by decide +kernel)
private theorem p398641157 : Nat.Prime 398641157 :=
  certified_prime (a:=2) (f:=[(2, 2), (67, 2), (149, 2)]) (.cons p2 (.cons p67 (.cons p149 .nil))) (by decide +kernel)
private theorem row4990 : Covered 4990 4991 :=
  one (certified_pair (j:=4990) (d:=3) p398641151 p398641157 (by decide +kernel))
private theorem p7669247 : Nat.Prime 7669247 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (397, 1), (743, 1)]) (.cons p2 (.cons p13 (.cons p397 (.cons p743 .nil)))) (by decide +kernel)
private theorem p199400423 : Nat.Prime 199400423 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (7669247, 1)]) (.cons p2 (.cons p13 (.cons p7669247 .nil))) (by decide +kernel)
private theorem p398800847 : Nat.Prime 398800847 :=
  certified_prime (a:=5) (f:=[(2, 1), (199400423, 1)]) (.cons p2 (.cons p199400423 .nil)) (by decide +kernel)
private theorem p29611 : Nat.Prime 29611 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (7, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p47 .nil))))) (by decide +kernel)
private theorem p398800949 : Nat.Prime 398800949 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (13, 1), (37, 1), (29611, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p37 (.cons p29611 .nil))))) (by decide +kernel)
private theorem row4991 : Covered 4991 4992 :=
  one (certified_pair (j:=4991) (d:=51) p398800847 p398800949 (by decide +kernel))
private theorem p398960479 : Nat.Prime 398960479 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (7, 1), (59, 1), (67, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p59 (.cons p67 (.cons p89 .nil)))))) (by decide +kernel)
private theorem p263863 : Nat.Prime 263863 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (107, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p107 (.cons p137 .nil)))) (by decide +kernel)
private theorem p33246739 : Nat.Prime 33246739 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (263863, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p263863 .nil)))) (by decide +kernel)
private theorem p398960869 : Nat.Prime 398960869 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (33246739, 1)]) (.cons p2 (.cons p3 (.cons p33246739 .nil))) (by decide +kernel)
private theorem row4992 : Covered 4992 4993 :=
  one (certified_pair (j:=4992) (d:=195) p398960479 p398960869 (by decide +kernel))
private theorem p4993 : Nat.Prime 4993 :=
  certified_prime (a:=5) (f:=[(2, 7), (3, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p24945029 : Nat.Prime 24945029 :=
  certified_prime (a:=2) (f:=[(2, 2), (1249, 1), (4993, 1)]) (.cons p2 (.cons p1249 (.cons p4993 .nil))) (by decide +kernel)
private theorem p199560233 : Nat.Prime 199560233 :=
  certified_prime (a:=3) (f:=[(2, 3), (24945029, 1)]) (.cons p2 (.cons p24945029 .nil)) (by decide +kernel)
private theorem p399120467 : Nat.Prime 399120467 :=
  certified_prime (a:=2) (f:=[(2, 1), (199560233, 1)]) (.cons p2 (.cons p199560233 .nil)) (by decide +kernel)
private theorem p399120497 : Nat.Prime 399120497 :=
  certified_prime (a:=3) (f:=[(2, 4), (43, 1), (163, 1), (3559, 1)]) (.cons p2 (.cons p43 (.cons p163 (.cons p3559 .nil)))) (by decide +kernel)
private theorem row4993 : Covered 4993 4994 :=
  one (certified_pair (j:=4993) (d:=15) p399120467 p399120497 (by decide +kernel))
private theorem p6238751 : Nat.Prime 6238751 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 4), (7, 1), (23, 1), (31, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p23 (.cons p31 .nil))))) (by decide +kernel)
private theorem p199640033 : Nat.Prime 199640033 :=
  certified_prime (a:=3) (f:=[(2, 5), (6238751, 1)]) (.cons p2 (.cons p6238751 .nil)) (by decide +kernel)
private theorem p399280067 : Nat.Prime 399280067 :=
  certified_prime (a:=2) (f:=[(2, 1), (199640033, 1)]) (.cons p2 (.cons p199640033 .nil)) (by decide +kernel)
private theorem p2593 : Nat.Prime 2593 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 4)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p6238759 : Nat.Prime 6238759 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (401, 1), (2593, 1)]) (.cons p2 (.cons p3 (.cons p401 (.cons p2593 .nil)))) (by decide +kernel)
private theorem p399280577 : Nat.Prime 399280577 :=
  certified_prime (a:=3) (f:=[(2, 6), (6238759, 1)]) (.cons p2 (.cons p6238759 .nil)) (by decide +kernel)
private theorem row4994 : Covered 4994 4995 :=
  one (certified_pair (j:=4994) (d:=255) p399280067 p399280577 (by decide +kernel))
private theorem p8017 : Nat.Prime 8017 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (167, 1)]) (.cons p2 (.cons p3 (.cons p167 .nil))) (by decide +kernel)
private theorem p384817 : Nat.Prime 384817 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (8017, 1)]) (.cons p2 (.cons p3 (.cons p8017 .nil))) (by decide +kernel)
private theorem p399440047 : Nat.Prime 399440047 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (173, 1), (384817, 1)]) (.cons p2 (.cons p3 (.cons p173 (.cons p384817 .nil)))) (by decide +kernel)
private theorem p170701 : Nat.Prime 170701 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 2), (569, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p569 .nil)))) (by decide +kernel)
private theorem p399440341 : Nat.Prime 399440341 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 2), (5, 1), (13, 1), (170701, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p170701 .nil))))) (by decide +kernel)
private theorem row4995 : Covered 4995 4996 :=
  one (certified_pair (j:=4995) (d:=147) p399440047 p399440341 (by decide +kernel))
private theorem p1768141 : Nat.Prime 1768141 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (5, 1), (11, 1), (19, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p19 (.cons p47 .nil)))))) (by decide +kernel)
private theorem p399599867 : Nat.Prime 399599867 :=
  certified_prime (a:=2) (f:=[(2, 1), (113, 1), (1768141, 1)]) (.cons p2 (.cons p113 (.cons p1768141 .nil))) (by decide +kernel)
private theorem p9437 : Nat.Prime 9437 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (337, 1)]) (.cons p2 (.cons p7 (.cons p337 .nil))) (by decide +kernel)
private theorem p399600329 : Nat.Prime 399600329 :=
  certified_prime (a:=3) (f:=[(2, 3), (67, 1), (79, 1), (9437, 1)]) (.cons p2 (.cons p67 (.cons p79 (.cons p9437 .nil)))) (by decide +kernel)
private theorem row4996 : Covered 4996 4997 :=
  one (certified_pair (j:=4996) (d:=231) p399599867 p399600329 (by decide +kernel))
private theorem p71233 : Nat.Prime 71233 :=
  certified_prime (a:=11) (f:=[(2, 6), (3, 1), (7, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p53 .nil)))) (by decide +kernel)
private theorem p3276719 : Nat.Prime 3276719 :=
  certified_prime (a:=17) (f:=[(2, 1), (23, 1), (71233, 1)]) (.cons p2 (.cons p23 (.cons p71233 .nil))) (by decide +kernel)
private theorem p399759719 : Nat.Prime 399759719 :=
  certified_prime (a:=7) (f:=[(2, 1), (61, 1), (3276719, 1)]) (.cons p2 (.cons p61 (.cons p3276719 .nil))) (by decide +kernel)
private theorem p1281283 : Nat.Prime 1281283 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (179, 1), (1193, 1)]) (.cons p2 (.cons p3 (.cons p179 (.cons p1193 .nil)))) (by decide +kernel)
private theorem p7687699 : Nat.Prime 7687699 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1281283, 1)]) (.cons p2 (.cons p3 (.cons p1281283 .nil))) (by decide +kernel)
private theorem p399760349 : Nat.Prime 399760349 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (7687699, 1)]) (.cons p2 (.cons p13 (.cons p7687699 .nil))) (by decide +kernel)
private theorem row4997 : Covered 4997 4998 :=
  one (certified_pair (j:=4997) (d:=315) p399759719 p399760349 (by decide +kernel))
private theorem p1171 : Nat.Prime 1171 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p1423 : Nat.Prime 1423 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (79, 1)]) (.cons p2 (.cons p3 (.cons p79 .nil))) (by decide +kernel)
private theorem p399919921 : Nat.Prime 399919921 :=
  certified_prime (a:=23) (f:=[(2, 4), (3, 1), (5, 1), (1171, 1), (1423, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1171 (.cons p1423 .nil))))) (by decide +kernel)
private theorem p399920083 : Nat.Prime 399920083 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (2213, 1), (30119, 1)]) (.cons p2 (.cons p3 (.cons p2213 (.cons p30119 .nil)))) (by decide +kernel)
private theorem row4998 : Covered 4998 4999 :=
  one (certified_pair (j:=4998) (d:=81) p399919921 p399920083 (by decide +kernel))
private theorem p400079891 : Nat.Prime 400079891 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (37, 1), (113, 1), (1367, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p37 (.cons p113 (.cons p1367 .nil)))))) (by decide +kernel)
private theorem p35569 : Nat.Prime 35569 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 2), (13, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 .nil)))) (by decide +kernel)
private theorem p400080113 : Nat.Prime 400080113 :=
  certified_prime (a:=3) (f:=[(2, 4), (19, 1), (37, 1), (35569, 1)]) (.cons p2 (.cons p19 (.cons p37 (.cons p35569 .nil)))) (by decide +kernel)
private theorem row4999 : Covered 4999 5000 :=
  one (certified_pair (j:=4999) (d:=111) p400079891 p400080113 (by decide +kernel))
private theorem p769 : Nat.Prime 769 :=
  certified_prime (a:=11) (f:=[(2, 8), (3, 1)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p7691 : Nat.Prime 7691 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (769, 1)]) (.cons p2 (.cons p5 (.cons p769 .nil))) (by decide +kernel)
private theorem p400239641 : Nat.Prime 400239641 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (1301, 1), (7691, 1)]) (.cons p2 (.cons p5 (.cons p1301 (.cons p7691 .nil)))) (by decide +kernel)
private theorem p709 : Nat.Prime 709 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p59 .nil))) (by decide +kernel)
private theorem p400240427 : Nat.Prime 400240427 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (709, 1), (9733, 1)]) (.cons p2 (.cons p29 (.cons p709 (.cons p9733 .nil)))) (by decide +kernel)
private theorem row5000 : Covered 5000 5001 :=
  one (certified_pair (j:=5000) (d:=393) p400239641 p400240427 (by decide +kernel))
private theorem p260677 : Nat.Prime 260677 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (13, 1), (557, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p557 .nil)))) (by decide +kernel)
private theorem p400399873 : Nat.Prime 400399873 :=
  certified_prime (a:=5) (f:=[(2, 9), (3, 1), (260677, 1)]) (.cons p2 (.cons p3 (.cons p260677 .nil))) (by decide +kernel)
private theorem p32537 : Nat.Prime 32537 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 2), (83, 1)]) (.cons p2 (.cons p7 (.cons p83 .nil))) (by decide +kernel)
private theorem p400400323 : Nat.Prime 400400323 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (293, 1), (32537, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p293 (.cons p32537 .nil))))) (by decide +kernel)
private theorem row5001 : Covered 5001 5002 :=
  one (certified_pair (j:=5001) (d:=225) p400399873 p400400323 (by decide +kernel))
private theorem p10009 : Nat.Prime 10009 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (139, 1)]) (.cons p2 (.cons p3 (.cons p139 .nil))) (by decide +kernel)
private theorem p40056019 : Nat.Prime 40056019 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (23, 1), (29, 1), (10009, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p29 (.cons p10009 .nil))))) (by decide +kernel)
private theorem p400560191 : Nat.Prime 400560191 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (40056019, 1)]) (.cons p2 (.cons p5 (.cons p40056019 .nil))) (by decide +kernel)
private theorem p5003 : Nat.Prime 5003 :=
  certified_prime (a:=2) (f:=[(2, 1), (41, 1), (61, 1)]) (.cons p2 (.cons p41 (.cons p61 .nil))) (by decide +kernel)
private theorem p10007 : Nat.Prime 10007 :=
  certified_prime (a:=5) (f:=[(2, 1), (5003, 1)]) (.cons p2 (.cons p5003 .nil)) (by decide +kernel)
private theorem p400560197 : Nat.Prime 400560197 :=
  certified_prime (a:=2) (f:=[(2, 2), (10007, 2)]) (.cons p2 (.cons p10007 .nil)) (by decide +kernel)
private theorem row5002 : Covered 5002 5003 :=
  one (certified_pair (j:=5002) (d:=3) p400560191 p400560197 (by decide +kernel))
private theorem p7109 : Nat.Prime 7109 :=
  certified_prime (a:=2) (f:=[(2, 2), (1777, 1)]) (.cons p2 (.cons p1777 .nil)) (by decide +kernel)
private theorem p3853079 : Nat.Prime 3853079 :=
  certified_prime (a:=17) (f:=[(2, 1), (271, 1), (7109, 1)]) (.cons p2 (.cons p271 (.cons p7109 .nil))) (by decide +kernel)
private theorem p400720217 : Nat.Prime 400720217 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (3853079, 1)]) (.cons p2 (.cons p13 (.cons p3853079 .nil))) (by decide +kernel)
private theorem p1151 : Nat.Prime 1151 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 2), (23, 1)]) (.cons p2 (.cons p5 (.cons p23 .nil))) (by decide +kernel)
private theorem p9209 : Nat.Prime 9209 :=
  certified_prime (a:=3) (f:=[(2, 3), (1151, 1)]) (.cons p2 (.cons p1151 .nil)) (by decide +kernel)
private theorem p21757 : Nat.Prime 21757 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 2), (37, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p37 .nil)))) (by decide +kernel)
private theorem p400720427 : Nat.Prime 400720427 :=
  certified_prime (a:=2) (f:=[(2, 1), (9209, 1), (21757, 1)]) (.cons p2 (.cons p9209 (.cons p21757 .nil))) (by decide +kernel)
private theorem row5003 : Covered 5003 5004 :=
  one (certified_pair (j:=5003) (d:=105) p400720217 p400720427 (by decide +kernel))
private theorem p3253 : Nat.Prime 3253 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (271, 1)]) (.cons p2 (.cons p3 (.cons p271 .nil))) (by decide +kernel)
private theorem p400880203 : Nat.Prime 400880203 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (19, 1), (23, 1), (47, 1), (3253, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p23 (.cons p47 (.cons p3253 .nil)))))) (by decide +kernel)
private theorem p400880761 : Nat.Prime 400880761 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (5, 1), (7, 2), (79, 1), (863, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p79 (.cons p863 .nil)))))) (by decide +kernel)
private theorem row5004 : Covered 5004 5005 :=
  one (certified_pair (j:=5004) (d:=279) p400880203 p400880761 (by decide +kernel))
private theorem p25065013 : Nat.Prime 25065013 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (179, 1), (1667, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p179 (.cons p1667 .nil))))) (by decide +kernel)
private theorem p401040209 : Nat.Prime 401040209 :=
  certified_prime (a:=3) (f:=[(2, 4), (25065013, 1)]) (.cons p2 (.cons p25065013 .nil)) (by decide +kernel)
private theorem p5857 : Nat.Prime 5857 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p61 .nil))) (by decide +kernel)
private theorem p632557 : Nat.Prime 632557 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 3), (5857, 1)]) (.cons p2 (.cons p3 (.cons p5857 .nil))) (by decide +kernel)
private theorem p401041139 : Nat.Prime 401041139 :=
  certified_prime (a:=2) (f:=[(2, 1), (317, 1), (632557, 1)]) (.cons p2 (.cons p317 (.cons p632557 .nil))) (by decide +kernel)
private theorem row5005 : Covered 5005 5006 :=
  one (certified_pair (j:=5005) (d:=465) p401040209 p401041139 (by decide +kernel))
private theorem p6277 : Nat.Prime 6277 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (523, 1)]) (.cons p2 (.cons p3 (.cons p523 .nil))) (by decide +kernel)
private theorem p401200733 : Nat.Prime 401200733 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (29, 2), (6277, 1)]) (.cons p2 (.cons p19 (.cons p29 (.cons p6277 .nil)))) (by decide +kernel)
private theorem p8971 : Nat.Prime 8971 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p23 .nil))))) (by decide +kernel)
private theorem p401201063 : Nat.Prime 401201063 :=
  certified_prime (a:=5) (f:=[(2, 1), (59, 1), (379, 1), (8971, 1)]) (.cons p2 (.cons p59 (.cons p379 (.cons p8971 .nil)))) (by decide +kernel)
private theorem row5006 : Covered 5006 5007 :=
  one (certified_pair (j:=5006) (d:=165) p401200733 p401201063 (by decide +kernel))
private theorem p760153 : Nat.Prime 760153 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (19, 1), (1667, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p1667 .nil)))) (by decide +kernel)
private theorem p3040613 : Nat.Prime 3040613 :=
  certified_prime (a:=2) (f:=[(2, 2), (760153, 1)]) (.cons p2 (.cons p760153 .nil)) (by decide +kernel)
private theorem p401360917 : Nat.Prime 401360917 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (11, 1), (3040613, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p3040613 .nil)))) (by decide +kernel)
private theorem p2879 : Nat.Prime 2879 :=
  certified_prime (a:=7) (f:=[(2, 1), (1439, 1)]) (.cons p2 (.cons p1439 .nil)) (by decide +kernel)
private theorem p401361391 : Nat.Prime 401361391 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 2), (5, 1), (1549, 1), (2879, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1549 (.cons p2879 .nil))))) (by decide +kernel)
private theorem row5007 : Covered 5007 5008 :=
  one (certified_pair (j:=5007) (d:=237) p401360917 p401361391 (by decide +kernel))
private theorem p401521301 : Nat.Prime 401521301 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (17, 1), (19, 1), (31, 1), (401, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p19 (.cons p31 (.cons p401 .nil)))))) (by decide +kernel)
private theorem p401521583 : Nat.Prime 401521583 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 2), (11, 1), (173, 1), (2153, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p173 (.cons p2153 .nil))))) (by decide +kernel)
private theorem row5008 : Covered 5008 5009 :=
  one (certified_pair (j:=5008) (d:=141) p401521301 p401521583 (by decide +kernel))
private theorem p2114113 : Nat.Prime 2114113 :=
  certified_prime (a:=10) (f:=[(2, 6), (3, 1), (7, 1), (11, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p13 .nil))))) (by decide +kernel)
private theorem p401681471 : Nat.Prime 401681471 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (19, 1), (2114113, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p2114113 .nil)))) (by decide +kernel)
private theorem p33563 : Nat.Prime 33563 :=
  certified_prime (a:=2) (f:=[(2, 1), (97, 1), (173, 1)]) (.cons p2 (.cons p97 (.cons p173 .nil))) (by decide +kernel)
private theorem p5907089 : Nat.Prime 5907089 :=
  certified_prime (a:=3) (f:=[(2, 4), (11, 1), (33563, 1)]) (.cons p2 (.cons p11 (.cons p33563 .nil))) (by decide +kernel)
private theorem p401682053 : Nat.Prime 401682053 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (5907089, 1)]) (.cons p2 (.cons p17 (.cons p5907089 .nil))) (by decide +kernel)
private theorem row5009 : Covered 5009 5010 :=
  one (certified_pair (j:=5009) (d:=291) p401681471 p401682053 (by decide +kernel))
private theorem p1669 : Nat.Prime 1669 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p139 .nil))) (by decide +kernel)
private theorem p2790569 : Nat.Prime 2790569 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (19, 1), (1669, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p1669 .nil)))) (by decide +kernel)
private theorem p33486829 : Nat.Prime 33486829 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (2790569, 1)]) (.cons p2 (.cons p3 (.cons p2790569 .nil))) (by decide +kernel)
private theorem p401841949 : Nat.Prime 401841949 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (33486829, 1)]) (.cons p2 (.cons p3 (.cons p33486829 .nil))) (by decide +kernel)
private theorem p131321 : Nat.Prime 131321 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (7, 2), (67, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p67 .nil)))) (by decide +kernel)
private theorem p22324571 : Nat.Prime 22324571 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (17, 1), (131321, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p131321 .nil)))) (by decide +kernel)
private theorem p401842279 : Nat.Prime 401842279 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (22324571, 1)]) (.cons p2 (.cons p3 (.cons p22324571 .nil))) (by decide +kernel)
private theorem row5010 : Covered 5010 5011 :=
  one (certified_pair (j:=5010) (d:=165) p401841949 p401842279 (by decide +kernel))
private theorem p3463 : Nat.Prime 3463 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (577, 1)]) (.cons p2 (.cons p3 (.cons p577 .nil))) (by decide +kernel)
private theorem p34631 : Nat.Prime 34631 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (3463, 1)]) (.cons p2 (.cons p5 (.cons p3463 .nil))) (by decide +kernel)
private theorem p69263 : Nat.Prime 69263 :=
  certified_prime (a:=5) (f:=[(2, 1), (34631, 1)]) (.cons p2 (.cons p34631 .nil)) (by decide +kernel)
private theorem p402002453 : Nat.Prime 402002453 :=
  certified_prime (a:=2) (f:=[(2, 2), (1451, 1), (69263, 1)]) (.cons p2 (.cons p1451 (.cons p69263 .nil))) (by decide +kernel)
private theorem p8117 : Nat.Prime 8117 :=
  certified_prime (a:=2) (f:=[(2, 2), (2029, 1)]) (.cons p2 (.cons p2029 .nil)) (by decide +kernel)
private theorem p2063 : Nat.Prime 2063 :=
  certified_prime (a:=5) (f:=[(2, 1), (1031, 1)]) (.cons p2 (.cons p1031 .nil)) (by decide +kernel)
private theorem p4127 : Nat.Prime 4127 :=
  certified_prime (a:=5) (f:=[(2, 1), (2063, 1)]) (.cons p2 (.cons p2063 .nil)) (by decide +kernel)
private theorem p24763 : Nat.Prime 24763 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (4127, 1)]) (.cons p2 (.cons p3 (.cons p4127 .nil))) (by decide +kernel)
private theorem p402002543 : Nat.Prime 402002543 :=
  certified_prime (a:=5) (f:=[(2, 1), (8117, 1), (24763, 1)]) (.cons p2 (.cons p8117 (.cons p24763 .nil))) (by decide +kernel)
private theorem row5011 : Covered 5011 5012 :=
  one (certified_pair (j:=5011) (d:=45) p402002453 p402002543 (by decide +kernel))
private theorem p402161801 : Nat.Prime 402161801 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (43, 1), (101, 1), (463, 1)]) (.cons p2 (.cons p5 (.cons p43 (.cons p101 (.cons p463 .nil))))) (by decide +kernel)
private theorem p402164027 : Nat.Prime 402164027 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (37, 1), (557, 1), (887, 1)]) (.cons p2 (.cons p11 (.cons p37 (.cons p557 (.cons p887 .nil))))) (by decide +kernel)
private theorem row5012 : Covered 5012 5013 :=
  one (certified_pair (j:=5012) (d:=1113) p402161801 p402164027 (by decide +kernel))
private theorem p9419 : Nat.Prime 9419 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (277, 1)]) (.cons p2 (.cons p17 (.cons p277 .nil))) (by decide +kernel)
private theorem p402323167 : Nat.Prime 402323167 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (7, 1), (113, 1), (9419, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p113 (.cons p9419 .nil))))) (by decide +kernel)
private theorem p1764577 : Nat.Prime 1764577 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 2), (11, 1), (557, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p557 .nil)))) (by decide +kernel)
private theorem p402323557 : Nat.Prime 402323557 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (19, 1), (1764577, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p1764577 .nil)))) (by decide +kernel)
private theorem row5013 : Covered 5013 5014 :=
  one (certified_pair (j:=5013) (d:=195) p402323167 p402323557 (by decide +kernel))
private theorem p5031041 : Nat.Prime 5031041 :=
  certified_prime (a:=3) (f:=[(2, 7), (5, 1), (7, 1), (1123, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p1123 .nil)))) (by decide +kernel)
private theorem p402483281 : Nat.Prime 402483281 :=
  certified_prime (a:=6) (f:=[(2, 4), (5, 1), (5031041, 1)]) (.cons p2 (.cons p5 (.cons p5031041 .nil))) (by decide +kernel)
private theorem p2713 : Nat.Prime 2713 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p113 .nil))) (by decide +kernel)
private theorem p74177 : Nat.Prime 74177 :=
  certified_prime (a:=3) (f:=[(2, 6), (19, 1), (61, 1)]) (.cons p2 (.cons p19 (.cons p61 .nil))) (by decide +kernel)
private theorem p402484403 : Nat.Prime 402484403 :=
  certified_prime (a:=2) (f:=[(2, 1), (2713, 1), (74177, 1)]) (.cons p2 (.cons p2713 (.cons p74177 .nil))) (by decide +kernel)
private theorem row5014 : Covered 5014 5015 :=
  one (certified_pair (j:=5014) (d:=561) p402483281 p402484403 (by decide +kernel))
private theorem p565511 : Nat.Prime 565511 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (11, 1), (53, 1), (97, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p53 (.cons p97 .nil))))) (by decide +kernel)
private theorem p1131023 : Nat.Prime 1131023 :=
  certified_prime (a:=5) (f:=[(2, 1), (565511, 1)]) (.cons p2 (.cons p565511 .nil)) (by decide +kernel)
private theorem p402644189 : Nat.Prime 402644189 :=
  certified_prime (a:=2) (f:=[(2, 2), (89, 1), (1131023, 1)]) (.cons p2 (.cons p89 (.cons p1131023 .nil))) (by decide +kernel)
private theorem p114193 : Nat.Prime 114193 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 2), (13, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p61 .nil)))) (by decide +kernel)
private theorem p402644519 : Nat.Prime 402644519 :=
  certified_prime (a:=7) (f:=[(2, 1), (41, 1), (43, 1), (114193, 1)]) (.cons p2 (.cons p41 (.cons p43 (.cons p114193 .nil)))) (by decide +kernel)
private theorem row5015 : Covered 5015 5016 :=
  one (certified_pair (j:=5015) (d:=165) p402644189 p402644519 (by decide +kernel))
private theorem p2034367 : Nat.Prime 2034367 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (409, 1), (829, 1)]) (.cons p2 (.cons p3 (.cons p409 (.cons p829 .nil)))) (by decide +kernel)
private theorem p402804667 : Nat.Prime 402804667 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (11, 1), (2034367, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p2034367 .nil)))) (by decide +kernel)
private theorem p4783 : Nat.Prime 4783 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (797, 1)]) (.cons p2 (.cons p3 (.cons p797 .nil))) (by decide +kernel)
private theorem p402805129 : Nat.Prime 402805129 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (11, 2), (29, 1), (4783, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p29 (.cons p4783 .nil))))) (by decide +kernel)
private theorem row5016 : Covered 5016 5017 :=
  one (certified_pair (j:=5016) (d:=231) p402804667 p402805129 (by decide +kernel))
private theorem p8863 : Nat.Prime 8863 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (211, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p211 .nil)))) (by decide +kernel)
private theorem p402965159 : Nat.Prime 402965159 :=
  certified_prime (a:=7) (f:=[(2, 1), (127, 1), (179, 1), (8863, 1)]) (.cons p2 (.cons p127 (.cons p179 (.cons p8863 .nil)))) (by decide +kernel)
private theorem p1736921 : Nat.Prime 1736921 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (173, 1), (251, 1)]) (.cons p2 (.cons p5 (.cons p173 (.cons p251 .nil)))) (by decide +kernel)
private theorem p3473843 : Nat.Prime 3473843 :=
  certified_prime (a:=2) (f:=[(2, 1), (1736921, 1)]) (.cons p2 (.cons p1736921 .nil)) (by decide +kernel)
private theorem p402965789 : Nat.Prime 402965789 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (3473843, 1)]) (.cons p2 (.cons p29 (.cons p3473843 .nil))) (by decide +kernel)
private theorem row5017 : Covered 5017 5018 :=
  one (certified_pair (j:=5017) (d:=315) p402965159 p402965789 (by decide +kernel))
private theorem p1319 : Nat.Prime 1319 :=
  certified_prime (a:=13) (f:=[(2, 1), (659, 1)]) (.cons p2 (.cons p659 .nil)) (by decide +kernel)
private theorem p2351 : Nat.Prime 2351 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 2), (47, 1)]) (.cons p2 (.cons p5 (.cons p47 .nil))) (by decide +kernel)
private theorem p403125971 : Nat.Prime 403125971 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (13, 1), (1319, 1), (2351, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p1319 (.cons p2351 .nil))))) (by decide +kernel)
private theorem p31573 : Nat.Prime 31573 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (877, 1)]) (.cons p2 (.cons p3 (.cons p877 .nil))) (by decide +kernel)
private theorem p189439 : Nat.Prime 189439 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (31573, 1)]) (.cons p2 (.cons p3 (.cons p31573 .nil))) (by decide +kernel)
private theorem p403126193 : Nat.Prime 403126193 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (19, 1), (189439, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p189439 .nil)))) (by decide +kernel)
private theorem row5018 : Covered 5018 5019 :=
  one (certified_pair (j:=5018) (d:=111) p403125971 p403126193 (by decide +kernel))
private theorem p5827 : Nat.Prime 5827 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (971, 1)]) (.cons p2 (.cons p3 (.cons p971 .nil))) (by decide +kernel)
private theorem p403286671 : Nat.Prime 403286671 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (769, 1), (5827, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p769 (.cons p5827 .nil))))) (by decide +kernel)
private theorem p4801033 : Nat.Prime 4801033 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 4), (31, 1), (239, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p239 .nil)))) (by decide +kernel)
private theorem p403286773 : Nat.Prime 403286773 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (4801033, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p4801033 .nil)))) (by decide +kernel)
private theorem row5019 : Covered 5019 5020 :=
  one (certified_pair (j:=5019) (d:=51) p403286671 p403286773 (by decide +kernel))
private theorem p7121 : Nat.Prime 7121 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (89, 1)]) (.cons p2 (.cons p5 (.cons p89 .nil))) (by decide +kernel)
private theorem p201723689 : Nat.Prime 201723689 :=
  certified_prime (a:=3) (f:=[(2, 3), (3541, 1), (7121, 1)]) (.cons p2 (.cons p3541 (.cons p7121 .nil))) (by decide +kernel)
private theorem p403447379 : Nat.Prime 403447379 :=
  certified_prime (a:=2) (f:=[(2, 1), (201723689, 1)]) (.cons p2 (.cons p201723689 .nil)) (by decide +kernel)
private theorem p7489 : Nat.Prime 7489 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p403447409 : Nat.Prime 403447409 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (13, 1), (37, 1), (7489, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p37 (.cons p7489 .nil))))) (by decide +kernel)
private theorem row5020 : Covered 5020 5021 :=
  one (certified_pair (j:=5020) (d:=15) p403447379 p403447409 (by decide +kernel))
private theorem p403607273 : Nat.Prime 403607273 :=
  certified_prime (a:=5) (f:=[(2, 3), (19, 1), (1361, 1), (1951, 1)]) (.cons p2 (.cons p19 (.cons p1361 (.cons p1951 .nil)))) (by decide +kernel)
private theorem p403608923 : Nat.Prime 403608923 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (43, 1), (107, 1), (1907, 1)]) (.cons p2 (.cons p23 (.cons p43 (.cons p107 (.cons p1907 .nil))))) (by decide +kernel)
private theorem row5021 : Covered 5021 5022 :=
  one (certified_pair (j:=5021) (d:=825) p403607273 p403608923 (by decide +kernel))
private theorem p304501 : Nat.Prime 304501 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 3), (7, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p29 .nil))))) (by decide +kernel)
private theorem p403768327 : Nat.Prime 403768327 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (17, 1), (304501, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 (.cons p304501 .nil))))) (by decide +kernel)
private theorem p403769341 : Nat.Prime 403769341 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 3), (5, 1), (13, 1), (113, 1), (509, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p113 (.cons p509 .nil)))))) (by decide +kernel)
private theorem row5022 : Covered 5022 5023 :=
  one (certified_pair (j:=5022) (d:=507) p403768327 p403769341 (by decide +kernel))
private theorem p13441 : Nat.Prime 13441 :=
  certified_prime (a:=11) (f:=[(2, 7), (3, 1), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p403928933 : Nat.Prime 403928933 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (683, 1), (13441, 1)]) (.cons p2 (.cons p11 (.cons p683 (.cons p13441 .nil)))) (by decide +kernel)
private theorem p5197 : Nat.Prime 5197 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (433, 1)]) (.cons p2 (.cons p3 (.cons p433 .nil))) (by decide +kernel)
private theorem p20789 : Nat.Prime 20789 :=
  certified_prime (a:=2) (f:=[(2, 2), (5197, 1)]) (.cons p2 (.cons p5197 .nil)) (by decide +kernel)
private theorem p403930271 : Nat.Prime 403930271 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (29, 1), (67, 1), (20789, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p67 (.cons p20789 .nil))))) (by decide +kernel)
private theorem row5023 : Covered 5023 5024 :=
  one (certified_pair (j:=5023) (d:=669) p403928933 p403930271 (by decide +kernel))
private theorem p92809 : Nat.Prime 92809 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 2), (1289, 1)]) (.cons p2 (.cons p3 (.cons p1289 .nil))) (by decide +kernel)
private theorem p404090387 : Nat.Prime 404090387 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (311, 1), (92809, 1)]) (.cons p2 (.cons p7 (.cons p311 (.cons p92809 .nil)))) (by decide +kernel)
private theorem p25255651 : Nat.Prime 25255651 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 2), (7, 1), (67, 1), (359, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p67 (.cons p359 .nil)))))) (by decide +kernel)
private theorem p404090417 : Nat.Prime 404090417 :=
  certified_prime (a:=3) (f:=[(2, 4), (25255651, 1)]) (.cons p2 (.cons p25255651 .nil)) (by decide +kernel)
private theorem row5024 : Covered 5024 5025 :=
  one (certified_pair (j:=5024) (d:=15) p404090387 p404090417 (by decide +kernel))
private theorem p3208343 : Nat.Prime 3208343 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (197, 1), (479, 1)]) (.cons p2 (.cons p17 (.cons p197 (.cons p479 .nil)))) (by decide +kernel)
private theorem p404251219 : Nat.Prime 404251219 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (3208343, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p3208343 .nil)))) (by decide +kernel)
private theorem p8421901 : Nat.Prime 8421901 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 2), (67, 1), (419, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p67 (.cons p419 .nil))))) (by decide +kernel)
private theorem p404251249 : Nat.Prime 404251249 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (8421901, 1)]) (.cons p2 (.cons p3 (.cons p8421901 .nil))) (by decide +kernel)
private theorem row5025 : Covered 5025 5026 :=
  one (certified_pair (j:=5025) (d:=15) p404251219 p404251249 (by decide +kernel))
private theorem p6733 : Nat.Prime 6733 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (11, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 .nil)))) (by decide +kernel)
private theorem p404410913 : Nat.Prime 404410913 :=
  certified_prime (a:=3) (f:=[(2, 5), (1877, 1), (6733, 1)]) (.cons p2 (.cons p1877 (.cons p6733 .nil))) (by decide +kernel)
private theorem p170927 : Nat.Prime 170927 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (29, 1), (421, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p421 .nil)))) (by decide +kernel)
private theorem p404413283 : Nat.Prime 404413283 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (13, 2), (170927, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p170927 .nil)))) (by decide +kernel)
private theorem row5026 : Covered 5026 5027 :=
  one (certified_pair (j:=5026) (d:=1185) p404410913 p404413283 (by decide +kernel))
private theorem p404572811 : Nat.Prime 404572811 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (43, 1), (809, 1), (1163, 1)]) (.cons p2 (.cons p5 (.cons p43 (.cons p809 (.cons p1163 .nil))))) (by decide +kernel)
private theorem p7224521 : Nat.Prime 7224521 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (109, 1), (1657, 1)]) (.cons p2 (.cons p5 (.cons p109 (.cons p1657 .nil)))) (by decide +kernel)
private theorem p404573177 : Nat.Prime 404573177 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (7224521, 1)]) (.cons p2 (.cons p7 (.cons p7224521 .nil))) (by decide +kernel)
private theorem row5027 : Covered 5027 5028 :=
  one (certified_pair (j:=5027) (d:=183) p404572811 p404573177 (by decide +kernel))
private theorem p14389 : Nat.Prime 14389 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p109 .nil)))) (by decide +kernel)
private theorem p404733793 : Nat.Prime 404733793 :=
  certified_prime (a:=10) (f:=[(2, 5), (3, 1), (293, 1), (14389, 1)]) (.cons p2 (.cons p3 (.cons p293 (.cons p14389 .nil)))) (by decide +kernel)
private theorem p42829 : Nat.Prime 42829 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (43, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p83 .nil)))) (by decide +kernel)
private theorem p404734051 : Nat.Prime 404734051 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (5, 2), (7, 1), (42829, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p42829 .nil))))) (by decide +kernel)
private theorem row5028 : Covered 5028 5029 :=
  one (certified_pair (j:=5028) (d:=129) p404733793 p404734051 (by decide +kernel))
private theorem p647 : Nat.Prime 647 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (19, 1)]) (.cons p2 (.cons p17 (.cons p19 .nil))) (by decide +kernel)
private theorem p194101 : Nat.Prime 194101 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 2), (647, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p647 .nil)))) (by decide +kernel)
private theorem p404894687 : Nat.Prime 404894687 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (149, 1), (194101, 1)]) (.cons p2 (.cons p7 (.cons p149 (.cons p194101 .nil)))) (by decide +kernel)
private theorem p1013 : Nat.Prime 1013 :=
  certified_prime (a:=3) (f:=[(2, 2), (11, 1), (23, 1)]) (.cons p2 (.cons p11 (.cons p23 .nil))) (by decide +kernel)
private theorem p133717 : Nat.Prime 133717 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (11, 1), (1013, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p1013 .nil)))) (by decide +kernel)
private theorem p404895077 : Nat.Prime 404895077 :=
  certified_prime (a:=2) (f:=[(2, 2), (757, 1), (133717, 1)]) (.cons p2 (.cons p757 (.cons p133717 .nil))) (by decide +kernel)
private theorem row5029 : Covered 5029 5030 :=
  one (certified_pair (j:=5029) (d:=195) p404894687 p404895077 (by decide +kernel))
private theorem p2689 : Nat.Prime 2689 :=
  certified_prime (a:=19) (f:=[(2, 7), (3, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p405054827 : Nat.Prime 405054827 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (41, 1), (167, 1), (2689, 1)]) (.cons p2 (.cons p11 (.cons p41 (.cons p167 (.cons p2689 .nil))))) (by decide +kernel)
private theorem p7591 : Nat.Prime 7591 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p23 .nil))))) (by decide +kernel)
private theorem p349187 : Nat.Prime 349187 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (7591, 1)]) (.cons p2 (.cons p23 (.cons p7591 .nil))) (by decide +kernel)
private theorem p405056921 : Nat.Prime 405056921 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (29, 1), (349187, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p349187 .nil)))) (by decide +kernel)
private theorem row5030 : Covered 5030 5031 :=
  one (certified_pair (j:=5030) (d:=1047) p405054827 p405056921 (by decide +kernel))
private theorem p67536103 : Nat.Prime 67536103 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (41, 1), (281, 1), (977, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p281 (.cons p977 .nil))))) (by decide +kernel)
private theorem p405216619 : Nat.Prime 405216619 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (67536103, 1)]) (.cons p2 (.cons p3 (.cons p67536103 .nil))) (by decide +kernel)
private theorem p185539 : Nat.Prime 185539 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (17, 2), (107, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p107 .nil)))) (by decide +kernel)
private theorem p405217177 : Nat.Prime 405217177 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (7, 1), (13, 1), (185539, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p185539 .nil))))) (by decide +kernel)
private theorem row5031 : Covered 5031 5032 :=
  one (certified_pair (j:=5031) (d:=279) p405216619 p405217177 (by decide +kernel))
private theorem p5431 : Nat.Prime 5431 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p181 .nil)))) (by decide +kernel)
private theorem p54311 : Nat.Prime 54311 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (5431, 1)]) (.cons p2 (.cons p5 (.cons p5431 .nil))) (by decide +kernel)
private theorem p651733 : Nat.Prime 651733 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (54311, 1)]) (.cons p2 (.cons p3 (.cons p54311 .nil))) (by decide +kernel)
private theorem p405377927 : Nat.Prime 405377927 :=
  certified_prime (a:=5) (f:=[(2, 1), (311, 1), (651733, 1)]) (.cons p2 (.cons p311 (.cons p651733 .nil))) (by decide +kernel)
private theorem p59093 : Nat.Prime 59093 :=
  certified_prime (a:=3) (f:=[(2, 2), (11, 1), (17, 1), (79, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p79 .nil)))) (by decide +kernel)
private theorem p405377981 : Nat.Prime 405377981 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (7, 3), (59093, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p59093 .nil)))) (by decide +kernel)
private theorem row5032 : Covered 5032 5033 :=
  one (certified_pair (j:=5032) (d:=27) p405377927 p405377981 (by decide +kernel))
private theorem p405539003 : Nat.Prime 405539003 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 2), (19, 1), (89, 1), (991, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p89 (.cons p991 .nil))))) (by decide +kernel)
private theorem p405539081 : Nat.Prime 405539081 :=
  certified_prime (a:=7) (f:=[(2, 3), (5, 1), (17, 1), (277, 1), (2153, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p277 (.cons p2153 .nil))))) (by decide +kernel)
private theorem row5033 : Covered 5033 5034 :=
  one (certified_pair (j:=5033) (d:=39) p405539003 p405539081 (by decide +kernel))
private theorem p36451 : Nat.Prime 36451 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 6), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p405699631 : Nat.Prime 405699631 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (53, 1), (36451, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p53 (.cons p36451 .nil)))))) (by decide +kernel)
private theorem p6073 : Nat.Prime 6073 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (11, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p23 .nil)))) (by decide +kernel)
private theorem p405700693 : Nat.Prime 405700693 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (19, 1), (293, 1), (6073, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p293 (.cons p6073 .nil))))) (by decide +kernel)
private theorem row5034 : Covered 5034 5035 :=
  one (certified_pair (j:=5034) (d:=531) p405699631 p405700693 (by decide +kernel))
private theorem p2251 : Nat.Prime 2251 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (5, 3)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p67531 : Nat.Prime 67531 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (5, 1), (2251, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2251 .nil)))) (by decide +kernel)
private theorem p405861311 : Nat.Prime 405861311 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (601, 1), (67531, 1)]) (.cons p2 (.cons p5 (.cons p601 (.cons p67531 .nil)))) (by decide +kernel)
private theorem p405861317 : Nat.Prime 405861317 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (1439, 2)]) (.cons p2 (.cons p7 (.cons p1439 .nil))) (by decide +kernel)
private theorem row5035 : Covered 5035 5036 :=
  one (certified_pair (j:=5035) (d:=3) p405861311 p405861317 (by decide +kernel))
private theorem p406022459 : Nat.Prime 406022459 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 2), (181, 1), (3881, 1)]) (.cons p2 (.cons p17 (.cons p181 (.cons p3881 .nil)))) (by decide +kernel)
private theorem p3172051 : Nat.Prime 3172051 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 2), (7, 1), (19, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p19 (.cons p53 .nil)))))) (by decide +kernel)
private theorem p50752817 : Nat.Prime 50752817 :=
  certified_prime (a:=3) (f:=[(2, 4), (3172051, 1)]) (.cons p2 (.cons p3172051 .nil)) (by decide +kernel)
private theorem p406022537 : Nat.Prime 406022537 :=
  certified_prime (a:=3) (f:=[(2, 3), (50752817, 1)]) (.cons p2 (.cons p50752817 .nil)) (by decide +kernel)
private theorem row5036 : Covered 5036 5037 :=
  one (certified_pair (j:=5036) (d:=39) p406022459 p406022537 (by decide +kernel))
private theorem p187009 : Nat.Prime 187009 :=
  certified_prime (a:=23) (f:=[(2, 7), (3, 1), (487, 1)]) (.cons p2 (.cons p3 (.cons p487 .nil))) (by decide +kernel)
private theorem p406183549 : Nat.Prime 406183549 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (181, 1), (187009, 1)]) (.cons p2 (.cons p3 (.cons p181 (.cons p187009 .nil)))) (by decide +kernel)
private theorem p12041 : Nat.Prime 12041 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (7, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p43 .nil)))) (by decide +kernel)
private theorem p24083 : Nat.Prime 24083 :=
  certified_prime (a:=2) (f:=[(2, 1), (12041, 1)]) (.cons p2 (.cons p12041 .nil)) (by decide +kernel)
private theorem p406183879 : Nat.Prime 406183879 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (937, 1), (24083, 1)]) (.cons p2 (.cons p3 (.cons p937 (.cons p24083 .nil)))) (by decide +kernel)
private theorem row5037 : Covered 5037 5038 :=
  one (certified_pair (j:=5037) (d:=165) p406183549 p406183879 (by decide +kernel))
private theorem p406344821 : Nat.Prime 406344821 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (1439, 1), (2017, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p1439 (.cons p2017 .nil))))) (by decide +kernel)
private theorem p64153 : Nat.Prime 64153 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 6), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p406345103 : Nat.Prime 406345103 :=
  certified_prime (a:=5) (f:=[(2, 1), (3167, 1), (64153, 1)]) (.cons p2 (.cons p3167 (.cons p64153 .nil))) (by decide +kernel)
private theorem row5038 : Covered 5038 5039 :=
  one (certified_pair (j:=5038) (d:=141) p406344821 p406345103 (by decide +kernel))
private theorem p149341 : Nat.Prime 149341 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (19, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p131 .nil))))) (by decide +kernel)
private theorem p406506203 : Nat.Prime 406506203 :=
  certified_prime (a:=2) (f:=[(2, 1), (1361, 1), (149341, 1)]) (.cons p2 (.cons p1361 (.cons p149341 .nil))) (by decide +kernel)
private theorem p10162657 : Nat.Prime 10162657 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 2), (7, 1), (71, 2)]) (.cons p2 (.cons p3 (.cons p7 (.cons p71 .nil)))) (by decide +kernel)
private theorem p406506281 : Nat.Prime 406506281 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (10162657, 1)]) (.cons p2 (.cons p5 (.cons p10162657 .nil))) (by decide +kernel)
private theorem row5039 : Covered 5039 5040 :=
  one (certified_pair (j:=5039) (d:=39) p406506203 p406506281 (by decide +kernel))
private theorem p13555561 : Nat.Prime 13555561 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 1), (83, 1), (1361, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p83 (.cons p1361 .nil))))) (by decide +kernel)
private theorem p406666831 : Nat.Prime 406666831 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (13555561, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13555561 .nil)))) (by decide +kernel)
private theorem p406668277 : Nat.Prime 406668277 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 7), (7, 1), (29, 1), (229, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 (.cons p229 .nil))))) (by decide +kernel)
private theorem row5040 : Covered 5040 5041 :=
  one (certified_pair (j:=5040) (d:=723) p406666831 p406668277 (by decide +kernel))
private theorem p329683 : Nat.Prime 329683 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 1), (2389, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p2389 .nil)))) (by decide +kernel)
private theorem p406828823 : Nat.Prime 406828823 :=
  certified_prime (a:=5) (f:=[(2, 1), (617, 1), (329683, 1)]) (.cons p2 (.cons p617 (.cons p329683 .nil))) (by decide +kernel)
private theorem p1259 : Nat.Prime 1259 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (37, 1)]) (.cons p2 (.cons p17 (.cons p37 .nil))) (by decide +kernel)
private theorem p543889 : Nat.Prime 543889 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 3), (1259, 1)]) (.cons p2 (.cons p3 (.cons p1259 .nil))) (by decide +kernel)
private theorem p406828973 : Nat.Prime 406828973 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (17, 1), (543889, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p543889 .nil)))) (by decide +kernel)
private theorem row5041 : Covered 5041 5042 :=
  one (certified_pair (j:=5041) (d:=75) p406828823 p406828973 (by decide +kernel))
private theorem p406989827 : Nat.Prime 406989827 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (47, 1), (257, 1), (991, 1)]) (.cons p2 (.cons p17 (.cons p47 (.cons p257 (.cons p991 .nil))))) (by decide +kernel)
private theorem p635923 : Nat.Prime 635923 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 3), (103, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p103 .nil)))) (by decide +kernel)
private theorem p406990721 : Nat.Prime 406990721 :=
  certified_prime (a:=3) (f:=[(2, 7), (5, 1), (635923, 1)]) (.cons p2 (.cons p5 (.cons p635923 .nil))) (by decide +kernel)
private theorem row5042 : Covered 5042 5043 :=
  one (certified_pair (j:=5042) (d:=447) p406989827 p406990721 (by decide +kernel))
private theorem p5653 : Nat.Prime 5653 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (157, 1)]) (.cons p2 (.cons p3 (.cons p157 .nil))) (by decide +kernel)
private theorem p407151673 : Nat.Prime 407151673 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (3001, 1), (5653, 1)]) (.cons p2 (.cons p3 (.cons p3001 (.cons p5653 .nil)))) (by decide +kernel)
private theorem p56081 : Nat.Prime 56081 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (701, 1)]) (.cons p2 (.cons p5 (.cons p701 .nil))) (by decide +kernel)
private theorem p112163 : Nat.Prime 112163 :=
  certified_prime (a:=2) (f:=[(2, 1), (56081, 1)]) (.cons p2 (.cons p56081 .nil)) (by decide +kernel)
private theorem p407151691 : Nat.Prime 407151691 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (11, 2), (112163, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p112163 .nil))))) (by decide +kernel)
private theorem row5043 : Covered 5043 5044 :=
  one (certified_pair (j:=5043) (d:=9) p407151673 p407151691 (by decide +kernel))
private theorem p8681 : Nat.Prime 8681 :=
  certified_prime (a:=15) (f:=[(2, 3), (5, 1), (7, 1), (31, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p31 .nil)))) (by decide +kernel)
private theorem p8854621 : Nat.Prime 8854621 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (5, 1), (17, 1), (8681, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p8681 .nil))))) (by decide +kernel)
private theorem p407312567 : Nat.Prime 407312567 :=
  certified_prime (a:=5) (f:=[(2, 1), (23, 1), (8854621, 1)]) (.cons p2 (.cons p23 (.cons p8854621 .nil))) (by decide +kernel)
private theorem p11113 : Nat.Prime 11113 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (463, 1)]) (.cons p2 (.cons p3 (.cons p463 .nil))) (by decide +kernel)
private theorem p407313677 : Nat.Prime 407313677 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (11, 1), (17, 1), (11113, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p17 (.cons p11113 .nil))))) (by decide +kernel)
private theorem row5044 : Covered 5044 5045 :=
  one (certified_pair (j:=5044) (d:=555) p407312567 p407313677 (by decide +kernel))
private theorem p142673 : Nat.Prime 142673 :=
  certified_prime (a:=3) (f:=[(2, 4), (37, 1), (241, 1)]) (.cons p2 (.cons p37 (.cons p241 .nil))) (by decide +kernel)
private theorem p14552647 : Nat.Prime 14552647 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (17, 1), (142673, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p142673 .nil)))) (by decide +kernel)
private theorem p407474117 : Nat.Prime 407474117 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (14552647, 1)]) (.cons p2 (.cons p7 (.cons p14552647 .nil))) (by decide +kernel)
private theorem p6203 : Nat.Prime 6203 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (443, 1)]) (.cons p2 (.cons p7 (.cons p443 .nil))) (by decide +kernel)
private theorem p407475071 : Nat.Prime 407475071 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (6203, 1), (6569, 1)]) (.cons p2 (.cons p5 (.cons p6203 (.cons p6569 .nil)))) (by decide +kernel)
private theorem row5045 : Covered 5045 5046 :=
  one (certified_pair (j:=5045) (d:=477) p407474117 p407475071 (by decide +kernel))
private theorem p4051 : Nat.Prime 4051 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 4), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p407635927 : Nat.Prime 407635927 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (31, 1), (541, 1), (4051, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p541 (.cons p4051 .nil))))) (by decide +kernel)
private theorem p407636269 : Nat.Prime 407636269 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (17, 1), (23, 1), (41, 1), (163, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 (.cons p23 (.cons p41 (.cons p163 .nil))))))) (by decide +kernel)
private theorem row5046 : Covered 5046 5047 :=
  one (certified_pair (j:=5046) (d:=171) p407635927 p407636269 (by decide +kernel))
private theorem p121949 : Nat.Prime 121949 :=
  certified_prime (a:=2) (f:=[(2, 2), (43, 1), (709, 1)]) (.cons p2 (.cons p43 (.cons p709 .nil))) (by decide +kernel)
private theorem p407797457 : Nat.Prime 407797457 :=
  certified_prime (a:=3) (f:=[(2, 4), (11, 1), (19, 1), (121949, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p121949 .nil)))) (by decide +kernel)
private theorem p2221 : Nat.Prime 2221 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 .nil)))) (by decide +kernel)
private theorem p407797811 : Nat.Prime 407797811 :=
  certified_prime (a:=10) (f:=[(2, 1), (5, 1), (7, 1), (43, 1), (61, 1), (2221, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p43 (.cons p61 (.cons p2221 .nil)))))) (by decide +kernel)
private theorem row5047 : Covered 5047 5048 :=
  one (certified_pair (j:=5047) (d:=177) p407797457 p407797811 (by decide +kernel))
private theorem p407958953 : Nat.Prime 407958953 :=
  certified_prime (a:=3) (f:=[(2, 3), (227, 1), (277, 1), (811, 1)]) (.cons p2 (.cons p227 (.cons p277 (.cons p811 .nil)))) (by decide +kernel)
private theorem p42943 : Nat.Prime 42943 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (421, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p421 .nil)))) (by decide +kernel)
private theorem p429431 : Nat.Prime 429431 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (42943, 1)]) (.cons p2 (.cons p5 (.cons p42943 .nil))) (by decide +kernel)
private theorem p407959451 : Nat.Prime 407959451 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (19, 1), (429431, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p429431 .nil)))) (by decide +kernel)
private theorem row5048 : Covered 5048 5049 :=
  one (certified_pair (j:=5048) (d:=249) p407958953 p407959451 (by decide +kernel))
private theorem p354271 : Nat.Prime 354271 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 2), (241, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p241 .nil))))) (by decide +kernel)
private theorem p4251253 : Nat.Prime 4251253 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (354271, 1)]) (.cons p2 (.cons p3 (.cons p354271 .nil))) (by decide +kernel)
private theorem p17005013 : Nat.Prime 17005013 :=
  certified_prime (a:=2) (f:=[(2, 2), (4251253, 1)]) (.cons p2 (.cons p4251253 .nil)) (by decide +kernel)
private theorem p408120313 : Nat.Prime 408120313 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (17005013, 1)]) (.cons p2 (.cons p3 (.cons p17005013 .nil))) (by decide +kernel)
private theorem p408121291 : Nat.Prime 408121291 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (59, 1), (151, 1), (509, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p59 (.cons p151 (.cons p509 .nil)))))) (by decide +kernel)
private theorem row5049 : Covered 5049 5050 :=
  one (certified_pair (j:=5049) (d:=489) p408120313 p408121291 (by decide +kernel))
private theorem p639941 : Nat.Prime 639941 :=
  certified_prime (a:=10) (f:=[(2, 2), (5, 1), (7, 2), (653, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p653 .nil)))) (by decide +kernel)
private theorem p408282359 : Nat.Prime 408282359 :=
  certified_prime (a:=7) (f:=[(2, 1), (11, 1), (29, 1), (639941, 1)]) (.cons p2 (.cons p11 (.cons p29 (.cons p639941 .nil)))) (by decide +kernel)
private theorem p1033 : Nat.Prime 1033 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p43 .nil))) (by decide +kernel)
private theorem p4133 : Nat.Prime 4133 :=
  certified_prime (a:=2) (f:=[(2, 2), (1033, 1)]) (.cons p2 (.cons p1033 .nil)) (by decide +kernel)
private theorem p49597 : Nat.Prime 49597 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (4133, 1)]) (.cons p2 (.cons p3 (.cons p4133 .nil))) (by decide +kernel)
private theorem p102070627 : Nat.Prime 102070627 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 3), (49597, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p49597 .nil)))) (by decide +kernel)
private theorem p408282509 : Nat.Prime 408282509 :=
  certified_prime (a:=2) (f:=[(2, 2), (102070627, 1)]) (.cons p2 (.cons p102070627 .nil)) (by decide +kernel)
private theorem row5050 : Covered 5050 5051 :=
  one (certified_pair (j:=5050) (d:=75) p408282359 p408282509 (by decide +kernel))
private theorem p1487 : Nat.Prime 1487 :=
  certified_prime (a:=5) (f:=[(2, 1), (743, 1)]) (.cons p2 (.cons p743 .nil)) (by decide +kernel)
private theorem p68669 : Nat.Prime 68669 :=
  certified_prime (a:=2) (f:=[(2, 2), (17167, 1)]) (.cons p2 (.cons p17167 .nil)) (by decide +kernel)
private theorem p408443213 : Nat.Prime 408443213 :=
  certified_prime (a:=2) (f:=[(2, 2), (1487, 1), (68669, 1)]) (.cons p2 (.cons p1487 (.cons p68669 .nil))) (by decide +kernel)
private theorem p18565681 : Nat.Prime 18565681 :=
  certified_prime (a:=19) (f:=[(2, 4), (3, 1), (5, 1), (7, 1), (43, 1), (257, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p43 (.cons p257 .nil)))))) (by decide +kernel)
private theorem p408444983 : Nat.Prime 408444983 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (18565681, 1)]) (.cons p2 (.cons p11 (.cons p18565681 .nil))) (by decide +kernel)
private theorem row5051 : Covered 5051 5052 :=
  one (certified_pair (j:=5051) (d:=885) p408443213 p408444983 (by decide +kernel))
private theorem p2801 : Nat.Prime 2801 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 2), (7, 1)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p22409 : Nat.Prime 22409 :=
  certified_prime (a:=3) (f:=[(2, 3), (2801, 1)]) (.cons p2 (.cons p2801 .nil)) (by decide +kernel)
private theorem p408605707 : Nat.Prime 408605707 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (1013, 1), (22409, 1)]) (.cons p2 (.cons p3 (.cons p1013 (.cons p22409 .nil)))) (by decide +kernel)
private theorem p25037 : Nat.Prime 25037 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (569, 1)]) (.cons p2 (.cons p11 (.cons p569 .nil))) (by decide +kernel)
private theorem p200297 : Nat.Prime 200297 :=
  certified_prime (a:=3) (f:=[(2, 3), (25037, 1)]) (.cons p2 (.cons p25037 .nil)) (by decide +kernel)
private theorem p408605881 : Nat.Prime 408605881 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 1), (5, 1), (17, 1), (200297, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p200297 .nil))))) (by decide +kernel)
private theorem row5052 : Covered 5052 5053 :=
  one (certified_pair (j:=5052) (d:=87) p408605707 p408605881 (by decide +kernel))
private theorem p222883 : Nat.Prime 222883 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 2), (307, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p307 .nil)))) (by decide +kernel)
private theorem p408767423 : Nat.Prime 408767423 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (131, 1), (222883, 1)]) (.cons p2 (.cons p7 (.cons p131 (.cons p222883 .nil)))) (by decide +kernel)
private theorem p1567 : Nat.Prime 1567 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p6521 : Nat.Prime 6521 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (163, 1)]) (.cons p2 (.cons p5 (.cons p163 .nil))) (by decide +kernel)
private theorem p13043 : Nat.Prime 13043 :=
  certified_prime (a:=2) (f:=[(2, 1), (6521, 1)]) (.cons p2 (.cons p6521 .nil)) (by decide +kernel)
private theorem p408767621 : Nat.Prime 408767621 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (1567, 1), (13043, 1)]) (.cons p2 (.cons p5 (.cons p1567 (.cons p13043 .nil)))) (by decide +kernel)
private theorem row5053 : Covered 5053 5054 :=
  one (certified_pair (j:=5053) (d:=99) p408767423 p408767621 (by decide +kernel))
private theorem p2971 : Nat.Prime 2971 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 3), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p659563 : Nat.Prime 659563 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (37, 1), (2971, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p2971 .nil)))) (by decide +kernel)
private theorem p204464531 : Nat.Prime 204464531 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (31, 1), (659563, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p659563 .nil)))) (by decide +kernel)
private theorem p408929063 : Nat.Prime 408929063 :=
  certified_prime (a:=5) (f:=[(2, 1), (204464531, 1)]) (.cons p2 (.cons p204464531 .nil)) (by decide +kernel)
private theorem p16691 : Nat.Prime 16691 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (1669, 1)]) (.cons p2 (.cons p5 (.cons p1669 .nil))) (by decide +kernel)
private theorem p408929501 : Nat.Prime 408929501 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 3), (7, 2), (16691, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p16691 .nil)))) (by decide +kernel)
private theorem row5054 : Covered 5054 5055 :=
  one (certified_pair (j:=5054) (d:=219) p408929063 p408929501 (by decide +kernel))
private theorem p841751 : Nat.Prime 841751 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 3), (7, 1), (13, 1), (37, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p37 .nil))))) (by decide +kernel)
private theorem p409090987 : Nat.Prime 409090987 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 5), (841751, 1)]) (.cons p2 (.cons p3 (.cons p841751 .nil))) (by decide +kernel)
private theorem p3409093 : Nat.Prime 3409093 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (281, 1), (337, 1)]) (.cons p2 (.cons p3 (.cons p281 (.cons p337 .nil)))) (by decide +kernel)
private theorem p409091161 : Nat.Prime 409091161 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 1), (5, 1), (3409093, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p3409093 .nil)))) (by decide +kernel)
private theorem row5055 : Covered 5055 5056 :=
  one (certified_pair (j:=5055) (d:=87) p409090987 p409091161 (by decide +kernel))
private theorem p6269 : Nat.Prime 6269 :=
  certified_prime (a:=2) (f:=[(2, 2), (1567, 1)]) (.cons p2 (.cons p1567 .nil)) (by decide +kernel)
private theorem p409252859 : Nat.Prime 409252859 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (4663, 1), (6269, 1)]) (.cons p2 (.cons p7 (.cons p4663 (.cons p6269 .nil)))) (by decide +kernel)
private theorem p343333 : Nat.Prime 343333 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 3), (11, 1), (17, 2)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 .nil)))) (by decide +kernel)
private theorem p409252937 : Nat.Prime 409252937 :=
  certified_prime (a:=3) (f:=[(2, 3), (149, 1), (343333, 1)]) (.cons p2 (.cons p149 (.cons p343333 .nil))) (by decide +kernel)
private theorem row5056 : Covered 5056 5057 :=
  one (certified_pair (j:=5056) (d:=39) p409252859 p409252937 (by decide +kernel))
private theorem p31253 : Nat.Prime 31253 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (601, 1)]) (.cons p2 (.cons p13 (.cons p601 .nil))) (by decide +kernel)
private theorem p409414301 : Nat.Prime 409414301 :=
  certified_prime (a:=11) (f:=[(2, 2), (5, 2), (131, 1), (31253, 1)]) (.cons p2 (.cons p5 (.cons p131 (.cons p31253 .nil)))) (by decide +kernel)
private theorem p1091 : Nat.Prime 1091 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (109, 1)]) (.cons p2 (.cons p5 (.cons p109 .nil))) (by decide +kernel)
private theorem p1303 : Nat.Prime 1303 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (7, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 .nil)))) (by decide +kernel)
private theorem p187633 : Nat.Prime 187633 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (1303, 1)]) (.cons p2 (.cons p3 (.cons p1303 .nil))) (by decide +kernel)
private theorem p409415207 : Nat.Prime 409415207 :=
  certified_prime (a:=5) (f:=[(2, 1), (1091, 1), (187633, 1)]) (.cons p2 (.cons p1091 (.cons p187633 .nil))) (by decide +kernel)
private theorem row5057 : Covered 5057 5058 :=
  one (certified_pair (j:=5057) (d:=453) p409414301 p409415207 (by decide +kernel))
private theorem p12841 : Nat.Prime 12841 :=
  certified_prime (a:=21) (f:=[(2, 3), (3, 1), (5, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p107 .nil)))) (by decide +kernel)
private theorem p409576537 : Nat.Prime 409576537 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (443, 1), (12841, 1)]) (.cons p2 (.cons p3 (.cons p443 (.cons p12841 .nil)))) (by decide +kernel)
private theorem p146173 : Nat.Prime 146173 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (13, 1), (937, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p937 .nil)))) (by decide +kernel)
private theorem p409576747 : Nat.Prime 409576747 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (467, 1), (146173, 1)]) (.cons p2 (.cons p3 (.cons p467 (.cons p146173 .nil)))) (by decide +kernel)
private theorem row5058 : Covered 5058 5059 :=
  one (certified_pair (j:=5058) (d:=105) p409576537 p409576747 (by decide +kernel))
private theorem p8167 : Nat.Prime 8167 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1361, 1)]) (.cons p2 (.cons p3 (.cons p1361 .nil))) (by decide +kernel)
private theorem p409738391 : Nat.Prime 409738391 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (29, 1), (173, 1), (8167, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p173 (.cons p8167 .nil))))) (by decide +kernel)
private theorem p32969 : Nat.Prime 32969 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (317, 1)]) (.cons p2 (.cons p13 (.cons p317 .nil))) (by decide +kernel)
private theorem p409738733 : Nat.Prime 409738733 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (239, 1), (32969, 1)]) (.cons p2 (.cons p13 (.cons p239 (.cons p32969 .nil)))) (by decide +kernel)
private theorem row5059 : Covered 5059 5060 :=
  one (certified_pair (j:=5059) (d:=171) p409738391 p409738733 (by decide +kernel))
private theorem p272903 : Nat.Prime 272903 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (101, 1), (193, 1)]) (.cons p2 (.cons p7 (.cons p101 (.cons p193 .nil)))) (by decide +kernel)
private theorem p409900307 : Nat.Prime 409900307 :=
  certified_prime (a:=2) (f:=[(2, 1), (751, 1), (272903, 1)]) (.cons p2 (.cons p751 (.cons p272903 .nil))) (by decide +kernel)
private theorem p45343 : Nat.Prime 45343 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (11, 1), (229, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p229 .nil)))) (by decide +kernel)
private theorem p409900721 : Nat.Prime 409900721 :=
  certified_prime (a:=6) (f:=[(2, 4), (5, 1), (113, 1), (45343, 1)]) (.cons p2 (.cons p5 (.cons p113 (.cons p45343 .nil)))) (by decide +kernel)
private theorem row5060 : Covered 5060 5061 :=
  one (certified_pair (j:=5060) (d:=207) p409900307 p409900721 (by decide +kernel))
private theorem p410062339 : Nat.Prime 410062339 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (7, 1), (17, 1), (89, 1), (239, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p89 (.cons p239 .nil)))))) (by decide +kernel)
private theorem p2135743 : Nat.Prime 2135743 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (7, 1), (211, 1), (241, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p211 (.cons p241 .nil))))) (by decide +kernel)
private theorem p410062657 : Nat.Prime 410062657 :=
  certified_prime (a:=10) (f:=[(2, 6), (3, 1), (2135743, 1)]) (.cons p2 (.cons p3 (.cons p2135743 .nil))) (by decide +kernel)
private theorem row5061 : Covered 5061 5062 :=
  one (certified_pair (j:=5061) (d:=159) p410062339 p410062657 (by decide +kernel))
private theorem p102556117 : Nat.Prime 102556117 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (13, 1), (419, 1), (523, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p419 (.cons p523 .nil))))) (by decide +kernel)
private theorem p410224469 : Nat.Prime 410224469 :=
  certified_prime (a:=2) (f:=[(2, 2), (102556117, 1)]) (.cons p2 (.cons p102556117 .nil)) (by decide +kernel)
private theorem p90001 : Nat.Prime 90001 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 2), (5, 4)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p410224559 : Nat.Prime 410224559 :=
  certified_prime (a:=17) (f:=[(2, 1), (43, 1), (53, 1), (90001, 1)]) (.cons p2 (.cons p43 (.cons p53 (.cons p90001 .nil)))) (by decide +kernel)
private theorem row5062 : Covered 5062 5063 :=
  one (certified_pair (j:=5062) (d:=45) p410224469 p410224559 (by decide +kernel))
private theorem p25649159 : Nat.Prime 25649159 :=
  certified_prime (a:=7) (f:=[(2, 1), (17, 1), (61, 1), (83, 1), (149, 1)]) (.cons p2 (.cons p17 (.cons p61 (.cons p83 (.cons p149 .nil))))) (by decide +kernel)
private theorem p205193273 : Nat.Prime 205193273 :=
  certified_prime (a:=3) (f:=[(2, 3), (25649159, 1)]) (.cons p2 (.cons p25649159 .nil)) (by decide +kernel)
private theorem p410386547 : Nat.Prime 410386547 :=
  certified_prime (a:=2) (f:=[(2, 1), (205193273, 1)]) (.cons p2 (.cons p205193273 .nil)) (by decide +kernel)
private theorem p25649161 : Nat.Prime 25649161 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (5, 1), (211, 1), (1013, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p211 (.cons p1013 .nil))))) (by decide +kernel)
private theorem p410386577 : Nat.Prime 410386577 :=
  certified_prime (a:=3) (f:=[(2, 4), (25649161, 1)]) (.cons p2 (.cons p25649161 .nil)) (by decide +kernel)
private theorem row5063 : Covered 5063 5064 :=
  one (certified_pair (j:=5063) (d:=15) p410386547 p410386577 (by decide +kernel))
private theorem p11404121 : Nat.Prime 11404121 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (7, 1), (13, 2), (241, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p241 .nil))))) (by decide +kernel)
private theorem p410548357 : Nat.Prime 410548357 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (11404121, 1)]) (.cons p2 (.cons p3 (.cons p11404121 .nil))) (by decide +kernel)
private theorem p2851 : Nat.Prime 2851 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 2), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p85531 : Nat.Prime 85531 :=
  certified_prime (a:=14) (f:=[(2, 1), (3, 1), (5, 1), (2851, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2851 .nil)))) (by decide +kernel)
private theorem p3421241 : Nat.Prime 3421241 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (85531, 1)]) (.cons p2 (.cons p5 (.cons p85531 .nil))) (by decide +kernel)
private theorem p68424821 : Nat.Prime 68424821 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (3421241, 1)]) (.cons p2 (.cons p5 (.cons p3421241 .nil))) (by decide +kernel)
private theorem p410548927 : Nat.Prime 410548927 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (68424821, 1)]) (.cons p2 (.cons p3 (.cons p68424821 .nil))) (by decide +kernel)
private theorem row5064 : Covered 5064 5065 :=
  one (certified_pair (j:=5064) (d:=285) p410548357 p410548927 (by decide +kernel))
private theorem p410710721 : Nat.Prime 410710721 :=
  certified_prime (a:=12) (f:=[(2, 6), (5, 1), (7, 1), (181, 1), (1013, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p181 (.cons p1013 .nil))))) (by decide +kernel)
private theorem p2927 : Nat.Prime 2927 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (11, 1), (19, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p19 .nil)))) (by decide +kernel)
private theorem p410710787 : Nat.Prime 410710787 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (2927, 1), (4127, 1)]) (.cons p2 (.cons p17 (.cons p2927 (.cons p4127 .nil)))) (by decide +kernel)
private theorem row5065 : Covered 5065 5066 :=
  one (certified_pair (j:=5065) (d:=33) p410710721 p410710787 (by decide +kernel))
private theorem p102718183 : Nat.Prime 102718183 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (17, 1), (293, 1), (491, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p293 (.cons p491 .nil)))))) (by decide +kernel)
private theorem p410872733 : Nat.Prime 410872733 :=
  certified_prime (a:=2) (f:=[(2, 2), (102718183, 1)]) (.cons p2 (.cons p102718183 .nil)) (by decide +kernel)
private theorem p10812449 : Nat.Prime 10812449 :=
  certified_prime (a:=3) (f:=[(2, 5), (71, 1), (4759, 1)]) (.cons p2 (.cons p71 (.cons p4759 .nil))) (by decide +kernel)
private theorem p410873063 : Nat.Prime 410873063 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (10812449, 1)]) (.cons p2 (.cons p19 (.cons p10812449 .nil))) (by decide +kernel)
private theorem row5066 : Covered 5066 5067 :=
  one (certified_pair (j:=5066) (d:=165) p410872733 p410873063 (by decide +kernel))
private theorem p78203 : Nat.Prime 78203 :=
  certified_prime (a:=2) (f:=[(2, 1), (61, 1), (641, 1)]) (.cons p2 (.cons p61 (.cons p641 .nil))) (by decide +kernel)
private theorem p411034969 : Nat.Prime 411034969 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 2), (73, 1), (78203, 1)]) (.cons p2 (.cons p3 (.cons p73 (.cons p78203 .nil)))) (by decide +kernel)
private theorem p106541 : Nat.Prime 106541 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (7, 1), (761, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p761 .nil)))) (by decide +kernel)
private theorem p411035179 : Nat.Prime 411035179 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (643, 1), (106541, 1)]) (.cons p2 (.cons p3 (.cons p643 (.cons p106541 .nil)))) (by decide +kernel)
private theorem row5067 : Covered 5067 5068 :=
  one (certified_pair (j:=5067) (d:=105) p411034969 p411035179 (by decide +kernel))
private theorem p246817 : Nat.Prime 246817 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 2), (857, 1)]) (.cons p2 (.cons p3 (.cons p857 .nil))) (by decide +kernel)
private theorem p411197123 : Nat.Prime 411197123 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 2), (17, 1), (246817, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p246817 .nil)))) (by decide +kernel)
private theorem p10039 : Nat.Prime 10039 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (239, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p239 .nil)))) (by decide +kernel)
private theorem p411197441 : Nat.Prime 411197441 :=
  certified_prime (a:=3) (f:=[(2, 13), (5, 1), (10039, 1)]) (.cons p2 (.cons p5 (.cons p10039 .nil))) (by decide +kernel)
private theorem row5068 : Covered 5068 5069 :=
  one (certified_pair (j:=5068) (d:=159) p411197123 p411197441 (by decide +kernel))
private theorem p1469141 : Nat.Prime 1469141 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (17, 1), (29, 1), (149, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p29 (.cons p149 .nil))))) (by decide +kernel)
private theorem p205679741 : Nat.Prime 205679741 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (7, 1), (1469141, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p1469141 .nil)))) (by decide +kernel)
private theorem p411359483 : Nat.Prime 411359483 :=
  certified_prime (a:=2) (f:=[(2, 1), (205679741, 1)]) (.cons p2 (.cons p205679741 .nil)) (by decide +kernel)
private theorem p250829 : Nat.Prime 250829 :=
  certified_prime (a:=2) (f:=[(2, 2), (73, 1), (859, 1)]) (.cons p2 (.cons p73 (.cons p859 .nil))) (by decide +kernel)
private theorem p411359561 : Nat.Prime 411359561 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (41, 1), (250829, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p250829 .nil)))) (by decide +kernel)
private theorem row5069 : Covered 5069 5070 :=
  one (certified_pair (j:=5069) (d:=39) p411359483 p411359561 (by decide +kernel))
private theorem p2437 : Nat.Prime 2437 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 .nil)))) (by decide +kernel)
private theorem p411521569 : Nat.Prime 411521569 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 1), (1759, 1), (2437, 1)]) (.cons p2 (.cons p3 (.cons p1759 (.cons p2437 .nil)))) (by decide +kernel)
private theorem p4441 : Nat.Prime 4441 :=
  certified_prime (a:=21) (f:=[(2, 3), (3, 1), (5, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 .nil)))) (by decide +kernel)
private theorem p346399 : Nat.Prime 346399 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (4441, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p4441 .nil)))) (by decide +kernel)
private theorem p68587003 : Nat.Prime 68587003 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (11, 1), (346399, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p346399 .nil)))) (by decide +kernel)
private theorem p411522019 : Nat.Prime 411522019 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (68587003, 1)]) (.cons p2 (.cons p3 (.cons p68587003 .nil))) (by decide +kernel)
private theorem row5070 : Covered 5070 5071 :=
  one (certified_pair (j:=5070) (d:=225) p411521569 p411522019 (by decide +kernel))
private theorem p47737 : Nat.Prime 47737 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (13, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 .nil)))) (by decide +kernel)
private theorem p9356453 : Nat.Prime 9356453 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (47737, 1)]) (.cons p2 (.cons p7 (.cons p47737 .nil))) (by decide +kernel)
private theorem p411683933 : Nat.Prime 411683933 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (9356453, 1)]) (.cons p2 (.cons p11 (.cons p9356453 .nil))) (by decide +kernel)
private theorem p2293 : Nat.Prime 2293 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (191, 1)]) (.cons p2 (.cons p3 (.cons p191 .nil))) (by decide +kernel)
private theorem p9173 : Nat.Prime 9173 :=
  certified_prime (a:=2) (f:=[(2, 2), (2293, 1)]) (.cons p2 (.cons p2293 .nil)) (by decide +kernel)
private theorem p18712921 : Nat.Prime 18712921 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (5, 1), (17, 1), (9173, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p9173 .nil))))) (by decide +kernel)
private theorem p411684263 : Nat.Prime 411684263 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (18712921, 1)]) (.cons p2 (.cons p11 (.cons p18712921 .nil))) (by decide +kernel)
private theorem row5071 : Covered 5071 5072 :=
  one (certified_pair (j:=5071) (d:=165) p411683933 p411684263 (by decide +kernel))
private theorem p3617 : Nat.Prime 3617 :=
  certified_prime (a:=3) (f:=[(2, 5), (113, 1)]) (.cons p2 (.cons p113 .nil)) (by decide +kernel)
private theorem p411846089 : Nat.Prime 411846089 :=
  certified_prime (a:=3) (f:=[(2, 3), (43, 1), (331, 1), (3617, 1)]) (.cons p2 (.cons p43 (.cons p331 (.cons p3617 .nil)))) (by decide +kernel)
private theorem p795071 : Nat.Prime 795071 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (43, 3)]) (.cons p2 (.cons p5 (.cons p43 .nil))) (by decide +kernel)
private theorem p411846779 : Nat.Prime 411846779 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (37, 1), (795071, 1)]) (.cons p2 (.cons p7 (.cons p37 (.cons p795071 .nil)))) (by decide +kernel)
private theorem row5072 : Covered 5072 5073 :=
  one (certified_pair (j:=5072) (d:=345) p411846089 p411846779 (by decide +kernel))
private theorem p23581 : Nat.Prime 23581 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (5, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p131 .nil)))) (by decide +kernel)
private theorem p377297 : Nat.Prime 377297 :=
  certified_prime (a:=3) (f:=[(2, 4), (23581, 1)]) (.cons p2 (.cons p23581 .nil)) (by decide +kernel)
private theorem p5282159 : Nat.Prime 5282159 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (377297, 1)]) (.cons p2 (.cons p7 (.cons p377297 .nil))) (by decide +kernel)
private theorem p412008403 : Nat.Prime 412008403 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (5282159, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p5282159 .nil)))) (by decide +kernel)
private theorem p38149 : Nat.Prime 38149 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (11, 1), (17, 2)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 .nil)))) (by decide +kernel)
private theorem p412009201 : Nat.Prime 412009201 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 3), (5, 2), (38149, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p38149 .nil)))) (by decide +kernel)
private theorem row5073 : Covered 5073 5074 :=
  one (certified_pair (j:=5073) (d:=399) p412008403 p412009201 (by decide +kernel))
private theorem p3697 : Nat.Prime 3697 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p15852737 : Nat.Prime 15852737 :=
  certified_prime (a:=3) (f:=[(2, 6), (67, 1), (3697, 1)]) (.cons p2 (.cons p67 (.cons p3697 .nil))) (by decide +kernel)
private theorem p412171163 : Nat.Prime 412171163 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (15852737, 1)]) (.cons p2 (.cons p13 (.cons p15852737 .nil))) (by decide +kernel)
private theorem p5081 : Nat.Prime 5081 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (127, 1)]) (.cons p2 (.cons p5 (.cons p127 .nil))) (by decide +kernel)
private theorem p792637 : Nat.Prime 792637 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (5081, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p5081 .nil)))) (by decide +kernel)
private theorem p412171241 : Nat.Prime 412171241 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (13, 1), (792637, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p792637 .nil)))) (by decide +kernel)
private theorem row5074 : Covered 5074 5075 :=
  one (certified_pair (j:=5074) (d:=39) p412171163 p412171241 (by decide +kernel))
private theorem p8963761 : Nat.Prime 8963761 :=
  certified_prime (a:=53) (f:=[(2, 4), (3, 1), (5, 1), (13, 3), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p17 .nil))))) (by decide +kernel)
private theorem p412333007 : Nat.Prime 412333007 :=
  certified_prime (a:=5) (f:=[(2, 1), (23, 1), (8963761, 1)]) (.cons p2 (.cons p23 (.cons p8963761 .nil))) (by decide +kernel)
private theorem p15859 : Nat.Prime 15859 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (881, 1)]) (.cons p2 (.cons p3 (.cons p881 .nil))) (by decide +kernel)
private theorem p1585901 : Nat.Prime 1585901 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (15859, 1)]) (.cons p2 (.cons p5 (.cons p15859 .nil))) (by decide +kernel)
private theorem p412334261 : Nat.Prime 412334261 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (13, 1), (1585901, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p1585901 .nil)))) (by decide +kernel)
private theorem row5075 : Covered 5075 5076 :=
  one (certified_pair (j:=5075) (d:=627) p412333007 p412334261 (by decide +kernel))
private theorem p157321 : Nat.Prime 157321 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (5, 1), (19, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p23 .nil))))) (by decide +kernel)
private theorem p412495663 : Nat.Prime 412495663 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (19, 1), (23, 1), (157321, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p23 (.cons p157321 .nil))))) (by decide +kernel)
private theorem p27281 : Nat.Prime 27281 :=
  certified_prime (a:=6) (f:=[(2, 4), (5, 1), (11, 1), (31, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p31 .nil)))) (by decide +kernel)
private theorem p54563 : Nat.Prime 54563 :=
  certified_prime (a:=2) (f:=[(2, 1), (27281, 1)]) (.cons p2 (.cons p27281 .nil)) (by decide +kernel)
private theorem p1636891 : Nat.Prime 1636891 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (54563, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p54563 .nil)))) (by decide +kernel)
private theorem p412496533 : Nat.Prime 412496533 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (7, 1), (1636891, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1636891 .nil)))) (by decide +kernel)
private theorem row5076 : Covered 5076 5077 :=
  one (certified_pair (j:=5076) (d:=435) p412495663 p412496533 (by decide +kernel))
private theorem p6833 : Nat.Prime 6833 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (61, 1)]) (.cons p2 (.cons p7 (.cons p61 .nil))) (by decide +kernel)
private theorem p7549 : Nat.Prime 7549 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (17, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p37 .nil)))) (by decide +kernel)
private theorem p412658537 : Nat.Prime 412658537 :=
  certified_prime (a:=3) (f:=[(2, 3), (6833, 1), (7549, 1)]) (.cons p2 (.cons p6833 (.cons p7549 .nil))) (by decide +kernel)
private theorem p2063293 : Nat.Prime 2063293 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 2), (11, 2), (29, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p29 .nil))))) (by decide +kernel)
private theorem p8253173 : Nat.Prime 8253173 :=
  certified_prime (a:=2) (f:=[(2, 2), (2063293, 1)]) (.cons p2 (.cons p2063293 .nil)) (by decide +kernel)
private theorem p412658651 : Nat.Prime 412658651 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (8253173, 1)]) (.cons p2 (.cons p5 (.cons p8253173 .nil))) (by decide +kernel)
private theorem row5077 : Covered 5077 5078 :=
  one (certified_pair (j:=5077) (d:=57) p412658537 p412658651 (by decide +kernel))
private theorem p51551 : Nat.Prime 51551 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 2), (1031, 1)]) (.cons p2 (.cons p5 (.cons p1031 .nil))) (by decide +kernel)
private theorem p1340327 : Nat.Prime 1340327 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (51551, 1)]) (.cons p2 (.cons p13 (.cons p51551 .nil))) (by decide +kernel)
private theorem p412820717 : Nat.Prime 412820717 :=
  certified_prime (a:=5) (f:=[(2, 2), (7, 1), (11, 1), (1340327, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p1340327 .nil)))) (by decide +kernel)
private theorem p11317 : Nat.Prime 11317 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (23, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p41 .nil)))) (by decide +kernel)
private theorem p412821527 : Nat.Prime 412821527 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (23, 1), (61, 1), (11317, 1)]) (.cons p2 (.cons p13 (.cons p23 (.cons p61 (.cons p11317 .nil))))) (by decide +kernel)
private theorem row5078 : Covered 5078 5079 :=
  one (certified_pair (j:=5078) (d:=405) p412820717 p412821527 (by decide +kernel))
private theorem p17483 : Nat.Prime 17483 :=
  certified_prime (a:=2) (f:=[(2, 1), (8741, 1)]) (.cons p2 (.cons p8741 .nil)) (by decide +kernel)
private theorem p412983427 : Nat.Prime 412983427 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (31, 1), (127, 1), (17483, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p127 (.cons p17483 .nil))))) (by decide +kernel)
private theorem p9689 : Nat.Prime 9689 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (173, 1)]) (.cons p2 (.cons p7 (.cons p173 .nil))) (by decide +kernel)
private theorem p412983937 : Nat.Prime 412983937 :=
  certified_prime (a:=5) (f:=[(2, 7), (3, 2), (37, 1), (9689, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p9689 .nil)))) (by decide +kernel)
private theorem row5079 : Covered 5079 5080 :=
  one (certified_pair (j:=5079) (d:=255) p412983427 p412983937 (by decide +kernel))
private theorem p301127 : Nat.Prime 301127 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (137, 1), (157, 1)]) (.cons p2 (.cons p7 (.cons p137 (.cons p157 .nil)))) (by decide +kernel)
private theorem p206573123 : Nat.Prime 206573123 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 3), (301127, 1)]) (.cons p2 (.cons p7 (.cons p301127 .nil))) (by decide +kernel)
private theorem p413146247 : Nat.Prime 413146247 :=
  certified_prime (a:=5) (f:=[(2, 1), (206573123, 1)]) (.cons p2 (.cons p206573123 .nil)) (by decide +kernel)
private theorem p413146301 : Nat.Prime 413146301 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (7, 1), (31, 1), (79, 1), (241, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p31 (.cons p79 (.cons p241 .nil)))))) (by decide +kernel)
private theorem row5080 : Covered 5080 5081 :=
  one (certified_pair (j:=5080) (d:=27) p413146247 p413146301 (by decide +kernel))
private theorem p6078071 : Nat.Prime 6078071 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (397, 1), (1531, 1)]) (.cons p2 (.cons p5 (.cons p397 (.cons p1531 .nil)))) (by decide +kernel)
private theorem p413308829 : Nat.Prime 413308829 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (6078071, 1)]) (.cons p2 (.cons p17 (.cons p6078071 .nil))) (by decide +kernel)
private theorem p10987 : Nat.Prime 10987 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1831, 1)]) (.cons p2 (.cons p3 (.cons p1831 .nil))) (by decide +kernel)
private theorem p413308967 : Nat.Prime 413308967 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (2687, 1), (10987, 1)]) (.cons p2 (.cons p7 (.cons p2687 (.cons p10987 .nil)))) (by decide +kernel)
private theorem row5081 : Covered 5081 5082 :=
  one (certified_pair (j:=5081) (d:=69) p413308829 p413308967 (by decide +kernel))
private theorem p2671 : Nat.Prime 2671 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p89 .nil)))) (by decide +kernel)
private theorem p413470801 : Nat.Prime 413470801 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 2), (5, 2), (43, 1), (2671, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43 (.cons p2671 .nil))))) (by decide +kernel)
private theorem p2650463 : Nat.Prime 2650463 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 2), (3671, 1)]) (.cons p2 (.cons p19 (.cons p3671 .nil))) (by decide +kernel)
private theorem p5300927 : Nat.Prime 5300927 :=
  certified_prime (a:=5) (f:=[(2, 1), (2650463, 1)]) (.cons p2 (.cons p2650463 .nil)) (by decide +kernel)
private theorem p413472307 : Nat.Prime 413472307 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (5300927, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p5300927 .nil)))) (by decide +kernel)
private theorem row5082 : Covered 5082 5083 :=
  one (certified_pair (j:=5082) (d:=753) p413470801 p413472307 (by decide +kernel))
private theorem p5087 : Nat.Prime 5087 :=
  certified_prime (a:=5) (f:=[(2, 1), (2543, 1)]) (.cons p2 (.cons p2543 .nil)) (by decide +kernel)
private theorem p18801553 : Nat.Prime 18801553 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (7, 1), (11, 1), (5087, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p5087 .nil))))) (by decide +kernel)
private theorem p413634167 : Nat.Prime 413634167 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (18801553, 1)]) (.cons p2 (.cons p11 (.cons p18801553 .nil))) (by decide +kernel)
private theorem p103408579 : Nat.Prime 103408579 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (13, 1), (63131, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p63131 .nil))))) (by decide +kernel)
private theorem p413634317 : Nat.Prime 413634317 :=
  certified_prime (a:=2) (f:=[(2, 2), (103408579, 1)]) (.cons p2 (.cons p103408579 .nil)) (by decide +kernel)
private theorem row5083 : Covered 5083 5084 :=
  one (certified_pair (j:=5083) (d:=75) p413634167 p413634317 (by decide +kernel))
private theorem p12983 : Nat.Prime 12983 :=
  certified_prime (a:=5) (f:=[(2, 1), (6491, 1)]) (.cons p2 (.cons p6491 .nil)) (by decide +kernel)
private theorem p155797 : Nat.Prime 155797 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (12983, 1)]) (.cons p2 (.cons p3 (.cons p12983 .nil))) (by decide +kernel)
private theorem p413796833 : Nat.Prime 413796833 :=
  certified_prime (a:=3) (f:=[(2, 5), (83, 1), (155797, 1)]) (.cons p2 (.cons p83 (.cons p155797 .nil))) (by decide +kernel)
private theorem p100193 : Nat.Prime 100193 :=
  certified_prime (a:=3) (f:=[(2, 5), (31, 1), (101, 1)]) (.cons p2 (.cons p31 (.cons p101 .nil))) (by decide +kernel)
private theorem p413797091 : Nat.Prime 413797091 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (59, 1), (100193, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p59 (.cons p100193 .nil))))) (by decide +kernel)
private theorem row5084 : Covered 5084 5085 :=
  one (certified_pair (j:=5084) (d:=129) p413796833 p413797091 (by decide +kernel))
private theorem p413959561 : Nat.Prime 413959561 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 1), (7, 1), (461, 1), (1069, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p461 (.cons p1069 .nil)))))) (by decide +kernel)
private theorem p135281 : Nat.Prime 135281 :=
  certified_prime (a:=6) (f:=[(2, 4), (5, 1), (19, 1), (89, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p89 .nil)))) (by decide +kernel)
private theorem p68993311 : Nat.Prime 68993311 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (17, 1), (135281, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p135281 .nil))))) (by decide +kernel)
private theorem p413959867 : Nat.Prime 413959867 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (68993311, 1)]) (.cons p2 (.cons p3 (.cons p68993311 .nil))) (by decide +kernel)
private theorem row5085 : Covered 5085 5086 :=
  one (certified_pair (j:=5085) (d:=153) p413959561 p413959867 (by decide +kernel))
private theorem p414122039 : Nat.Prime 414122039 :=
  certified_prime (a:=7) (f:=[(2, 1), (11, 1), (23, 1), (163, 1), (5021, 1)]) (.cons p2 (.cons p11 (.cons p23 (.cons p163 (.cons p5021 .nil))))) (by decide +kernel)
private theorem p414122957 : Nat.Prime 414122957 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (107, 1), (263, 1), (283, 1)]) (.cons p2 (.cons p13 (.cons p107 (.cons p263 (.cons p283 .nil))))) (by decide +kernel)
private theorem row5086 : Covered 5086 5087 :=
  one (certified_pair (j:=5086) (d:=459) p414122039 p414122957 (by decide +kernel))
private theorem p66541 : Nat.Prime 66541 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (1109, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1109 .nil)))) (by decide +kernel)
private theorem p414284267 : Nat.Prime 414284267 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (283, 1), (66541, 1)]) (.cons p2 (.cons p11 (.cons p283 (.cons p66541 .nil)))) (by decide +kernel)
private theorem p11369 : Nat.Prime 11369 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 2), (29, 1)]) (.cons p2 (.cons p7 (.cons p29 .nil))) (by decide +kernel)
private theorem p414286361 : Nat.Prime 414286361 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (911, 1), (11369, 1)]) (.cons p2 (.cons p5 (.cons p911 (.cons p11369 .nil)))) (by decide +kernel)
private theorem row5087 : Covered 5087 5088 :=
  one (certified_pair (j:=5087) (d:=1047) p414284267 p414286361 (by decide +kernel))
private theorem p8669 : Nat.Prime 8669 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (197, 1)]) (.cons p2 (.cons p11 (.cons p197 .nil))) (by decide +kernel)
private theorem p17268649 : Nat.Prime 17268649 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (83, 1), (8669, 1)]) (.cons p2 (.cons p3 (.cons p83 (.cons p8669 .nil)))) (by decide +kernel)
private theorem p414447577 : Nat.Prime 414447577 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (17268649, 1)]) (.cons p2 (.cons p3 (.cons p17268649 .nil))) (by decide +kernel)
private theorem p99103 : Nat.Prime 99103 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (83, 1), (199, 1)]) (.cons p2 (.cons p3 (.cons p83 (.cons p199 .nil)))) (by decide +kernel)
private theorem p414448747 : Nat.Prime 414448747 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (17, 1), (41, 1), (99103, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p41 (.cons p99103 .nil))))) (by decide +kernel)
private theorem row5088 : Covered 5088 5089 :=
  one (certified_pair (j:=5088) (d:=585) p414447577 p414448747 (by decide +kernel))
private theorem p33179 : Nat.Prime 33179 :=
  certified_prime (a:=2) (f:=[(2, 1), (53, 1), (313, 1)]) (.cons p2 (.cons p53 (.cons p313 .nil))) (by decide +kernel)
private theorem p66359 : Nat.Prime 66359 :=
  certified_prime (a:=13) (f:=[(2, 1), (33179, 1)]) (.cons p2 (.cons p33179 .nil)) (by decide +kernel)
private theorem p414611033 : Nat.Prime 414611033 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (71, 1), (66359, 1)]) (.cons p2 (.cons p11 (.cons p71 (.cons p66359 .nil)))) (by decide +kernel)
private theorem p414611051 : Nat.Prime 414611051 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (7, 2), (31, 1), (53, 1), (103, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p31 (.cons p53 (.cons p103 .nil)))))) (by decide +kernel)
private theorem row5089 : Covered 5089 5090 :=
  one (certified_pair (j:=5089) (d:=9) p414611033 p414611051 (by decide +kernel))
private theorem p5101 : Nat.Prime 5101 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 2), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p336667 : Nat.Prime 336667 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (5101, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p5101 .nil)))) (by decide +kernel)
private theorem p29626697 : Nat.Prime 29626697 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (336667, 1)]) (.cons p2 (.cons p11 (.cons p336667 .nil))) (by decide +kernel)
private theorem p414773759 : Nat.Prime 414773759 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (29626697, 1)]) (.cons p2 (.cons p7 (.cons p29626697 .nil))) (by decide +kernel)
private theorem p103693537 : Nat.Prime 103693537 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 2), (37, 2), (263, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p263 .nil)))) (by decide +kernel)
private theorem p414774149 : Nat.Prime 414774149 :=
  certified_prime (a:=2) (f:=[(2, 2), (103693537, 1)]) (.cons p2 (.cons p103693537 .nil)) (by decide +kernel)
private theorem row5090 : Covered 5090 5091 :=
  one (certified_pair (j:=5090) (d:=195) p414773759 p414774149 (by decide +kernel))
private theorem p5791 : Nat.Prime 5791 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (193, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p193 .nil)))) (by decide +kernel)
private theorem p414936733 : Nat.Prime 414936733 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (853, 1), (5791, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p853 (.cons p5791 .nil))))) (by decide +kernel)
private theorem p28181 : Nat.Prime 28181 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (1409, 1)]) (.cons p2 (.cons p5 (.cons p1409 .nil))) (by decide +kernel)
private theorem p23052059 : Nat.Prime 23052059 :=
  certified_prime (a:=2) (f:=[(2, 1), (409, 1), (28181, 1)]) (.cons p2 (.cons p409 (.cons p28181 .nil))) (by decide +kernel)
private theorem p414937063 : Nat.Prime 414937063 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (23052059, 1)]) (.cons p2 (.cons p3 (.cons p23052059 .nil))) (by decide +kernel)
private theorem row5091 : Covered 5091 5092 :=
  one (certified_pair (j:=5091) (d:=165) p414936733 p414937063 (by decide +kernel))
private theorem p85201 : Nat.Prime 85201 :=
  certified_prime (a:=22) (f:=[(2, 4), (3, 1), (5, 2), (71, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p71 .nil)))) (by decide +kernel)
private theorem p103774819 : Nat.Prime 103774819 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (29, 1), (85201, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 (.cons p85201 .nil))))) (by decide +kernel)
private theorem p415099277 : Nat.Prime 415099277 :=
  certified_prime (a:=2) (f:=[(2, 2), (103774819, 1)]) (.cons p2 (.cons p103774819 .nil)) (by decide +kernel)
private theorem p6918341 : Nat.Prime 6918341 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (13, 1), (41, 1), (59, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p13 (.cons p41 (.cons p59 .nil)))))) (by decide +kernel)
private theorem p41510047 : Nat.Prime 41510047 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (6918341, 1)]) (.cons p2 (.cons p3 (.cons p6918341 .nil))) (by decide +kernel)
private theorem p415100471 : Nat.Prime 415100471 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (41510047, 1)]) (.cons p2 (.cons p5 (.cons p41510047 .nil))) (by decide +kernel)
private theorem row5092 : Covered 5092 5093 :=
  one (certified_pair (j:=5092) (d:=597) p415099277 p415100471 (by decide +kernel))
private theorem p215833 : Nat.Prime 215833 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (17, 1), (23, 2)]) (.cons p2 (.cons p3 (.cons p17 (.cons p23 .nil)))) (by decide +kernel)
private theorem p415262693 : Nat.Prime 415262693 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (37, 1), (215833, 1)]) (.cons p2 (.cons p13 (.cons p37 (.cons p215833 .nil)))) (by decide +kernel)
private theorem p1291 : Nat.Prime 1291 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43 .nil)))) (by decide +kernel)
private theorem p1787 : Nat.Prime 1787 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (47, 1)]) (.cons p2 (.cons p19 (.cons p47 .nil))) (by decide +kernel)
private theorem p41526307 : Nat.Prime 41526307 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (1291, 1), (1787, 1)]) (.cons p2 (.cons p3 (.cons p1291 (.cons p1787 .nil)))) (by decide +kernel)
private theorem p415263071 : Nat.Prime 415263071 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (41526307, 1)]) (.cons p2 (.cons p5 (.cons p41526307 .nil))) (by decide +kernel)
private theorem row5093 : Covered 5093 5094 :=
  one (certified_pair (j:=5093) (d:=189) p415262693 p415263071 (by decide +kernel))
private theorem p961633 : Nat.Prime 961633 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 4), (7, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p53 .nil)))) (by decide +kernel)
private theorem p415425457 : Nat.Prime 415425457 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 3), (961633, 1)]) (.cons p2 (.cons p3 (.cons p961633 .nil))) (by decide +kernel)
private theorem p187129 : Nat.Prime 187129 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (23, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p113 .nil)))) (by decide +kernel)
private theorem p69237731 : Nat.Prime 69237731 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (37, 1), (187129, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p187129 .nil)))) (by decide +kernel)
private theorem p415426387 : Nat.Prime 415426387 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (69237731, 1)]) (.cons p2 (.cons p3 (.cons p69237731 .nil))) (by decide +kernel)
private theorem row5094 : Covered 5094 5095 :=
  one (certified_pair (j:=5094) (d:=465) p415425457 p415426387 (by decide +kernel))
private theorem p41558887 : Nat.Prime 41558887 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (269, 1), (2861, 1)]) (.cons p2 (.cons p3 (.cons p269 (.cons p2861 .nil)))) (by decide +kernel)
private theorem p415588871 : Nat.Prime 415588871 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (41558887, 1)]) (.cons p2 (.cons p5 (.cons p41558887 .nil))) (by decide +kernel)
private theorem p34483 : Nat.Prime 34483 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (821, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p821 .nil)))) (by decide +kernel)
private theorem p415589117 : Nat.Prime 415589117 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 1), (131, 1), (34483, 1)]) (.cons p2 (.cons p23 (.cons p131 (.cons p34483 .nil)))) (by decide +kernel)
private theorem row5095 : Covered 5095 5096 :=
  one (certified_pair (j:=5095) (d:=123) p415588871 p415589117 (by decide +kernel))
private theorem p415751879 : Nat.Prime 415751879 :=
  certified_prime (a:=7) (f:=[(2, 1), (59, 1), (79, 1), (103, 1), (433, 1)]) (.cons p2 (.cons p59 (.cons p79 (.cons p103 (.cons p433 .nil))))) (by decide +kernel)
private theorem p415752317 : Nat.Prime 415752317 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (149, 1), (227, 1), (439, 1)]) (.cons p2 (.cons p7 (.cons p149 (.cons p227 (.cons p439 .nil))))) (by decide +kernel)
private theorem row5096 : Covered 5096 5097 :=
  one (certified_pair (j:=5096) (d:=219) p415751879 p415752317 (by decide +kernel))
private theorem p1925533 : Nat.Prime 1925533 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 5), (7, 1), (283, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p283 .nil)))) (by decide +kernel)
private theorem p23106397 : Nat.Prime 23106397 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1925533, 1)]) (.cons p2 (.cons p3 (.cons p1925533 .nil))) (by decide +kernel)
private theorem p415915147 : Nat.Prime 415915147 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (23106397, 1)]) (.cons p2 (.cons p3 (.cons p23106397 .nil))) (by decide +kernel)
private theorem p9601 : Nat.Prime 9601 :=
  certified_prime (a:=13) (f:=[(2, 7), (3, 1), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p415915321 : Nat.Prime 415915321 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 1), (5, 1), (19, 2), (9601, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p9601 .nil))))) (by decide +kernel)
private theorem row5097 : Covered 5097 5098 :=
  one (certified_pair (j:=5097) (d:=87) p415915147 p415915321 (by decide +kernel))
private theorem p416078177 : Nat.Prime 416078177 :=
  certified_prime (a:=3) (f:=[(2, 5), (71, 1), (367, 1), (499, 1)]) (.cons p2 (.cons p71 (.cons p367 (.cons p499 .nil)))) (by decide +kernel)
private theorem p1396237 : Nat.Prime 1396237 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (307, 1), (379, 1)]) (.cons p2 (.cons p3 (.cons p307 (.cons p379 .nil)))) (by decide +kernel)
private theorem p416078627 : Nat.Prime 416078627 :=
  certified_prime (a:=2) (f:=[(2, 1), (149, 1), (1396237, 1)]) (.cons p2 (.cons p149 (.cons p1396237 .nil))) (by decide +kernel)
private theorem row5098 : Covered 5098 5099 :=
  one (certified_pair (j:=5098) (d:=225) p416078177 p416078627 (by decide +kernel))
private theorem p2683 : Nat.Prime 2683 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (149, 1)]) (.cons p2 (.cons p3 (.cons p149 .nil))) (by decide +kernel)
private theorem p7757 : Nat.Prime 7757 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (277, 1)]) (.cons p2 (.cons p7 (.cons p277 .nil))) (by decide +kernel)
private theorem p416240621 : Nat.Prime 416240621 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (2683, 1), (7757, 1)]) (.cons p2 (.cons p5 (.cons p2683 (.cons p7757 .nil)))) (by decide +kernel)
private theorem p128153 : Nat.Prime 128153 :=
  certified_prime (a:=3) (f:=[(2, 3), (83, 1), (193, 1)]) (.cons p2 (.cons p83 (.cons p193 .nil))) (by decide +kernel)
private theorem p256307 : Nat.Prime 256307 :=
  certified_prime (a:=2) (f:=[(2, 1), (128153, 1)]) (.cons p2 (.cons p128153 .nil)) (by decide +kernel)
private theorem p29731613 : Nat.Prime 29731613 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (256307, 1)]) (.cons p2 (.cons p29 (.cons p256307 .nil))) (by decide +kernel)
private theorem p416242583 : Nat.Prime 416242583 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (29731613, 1)]) (.cons p2 (.cons p7 (.cons p29731613 .nil))) (by decide +kernel)
private theorem row5099 : Covered 5099 5100 :=
  one (certified_pair (j:=5099) (d:=981) p416240621 p416242583 (by decide +kernel))
private theorem p1334629 : Nat.Prime 1334629 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (131, 1), (283, 1)]) (.cons p2 (.cons p3 (.cons p131 (.cons p283 .nil)))) (by decide +kernel)
private theorem p416404249 : Nat.Prime 416404249 :=
  certified_prime (a:=19) (f:=[(2, 3), (3, 1), (13, 1), (1334629, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p1334629 .nil)))) (by decide +kernel)
private theorem p9157 : Nat.Prime 9157 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p109 .nil)))) (by decide +kernel)
private theorem p416405419 : Nat.Prime 416405419 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (13, 1), (53, 1), (9157, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p53 (.cons p9157 .nil)))))) (by decide +kernel)
private theorem row5100 : Covered 5100 5101 :=
  one (certified_pair (j:=5100) (d:=585) p416404249 p416405419 (by decide +kernel))
private theorem p86389 : Nat.Prime 86389 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (23, 1), (313, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p313 .nil)))) (by decide +kernel)
private theorem p416567759 : Nat.Prime 416567759 :=
  certified_prime (a:=11) (f:=[(2, 1), (2411, 1), (86389, 1)]) (.cons p2 (.cons p2411 (.cons p86389 .nil))) (by decide +kernel)
private theorem p3911 : Nat.Prime 3911 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (17, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p23 .nil)))) (by decide +kernel)
private theorem p104142109 : Nat.Prime 104142109 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (317, 1), (3911, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p317 (.cons p3911 .nil))))) (by decide +kernel)
private theorem p416568437 : Nat.Prime 416568437 :=
  certified_prime (a:=2) (f:=[(2, 2), (104142109, 1)]) (.cons p2 (.cons p104142109 .nil)) (by decide +kernel)
private theorem row5101 : Covered 5101 5102 :=
  one (certified_pair (j:=5101) (d:=339) p416567759 p416568437 (by decide +kernel))
private theorem p416731391 : Nat.Prime 416731391 :=
  certified_prime (a:=23) (f:=[(2, 1), (5, 1), (193, 1), (263, 1), (821, 1)]) (.cons p2 (.cons p5 (.cons p193 (.cons p263 (.cons p821 .nil))))) (by decide +kernel)
private theorem p416731397 : Nat.Prime 416731397 :=
  certified_prime (a:=2) (f:=[(2, 2), (59, 2), (173, 2)]) (.cons p2 (.cons p59 (.cons p173 .nil))) (by decide +kernel)
private theorem row5102 : Covered 5102 5103 :=
  one (certified_pair (j:=5102) (d:=3) p416731391 p416731397 (by decide +kernel))
private theorem p48589 : Nat.Prime 48589 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (4049, 1)]) (.cons p2 (.cons p3 (.cons p4049 .nil))) (by decide +kernel)
private theorem p416893621 : Nat.Prime 416893621 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (11, 1), (13, 1), (48589, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p13 (.cons p48589 .nil)))))) (by decide +kernel)
private theorem p1811 : Nat.Prime 1811 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (181, 1)]) (.cons p2 (.cons p5 (.cons p181 .nil))) (by decide +kernel)
private theorem p416895823 : Nat.Prime 416895823 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 4), (7, 2), (29, 1), (1811, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 (.cons p1811 .nil))))) (by decide +kernel)
private theorem row5103 : Covered 5103 5104 :=
  one (certified_pair (j:=5103) (d:=1101) p416893621 p416895823 (by decide +kernel))
private theorem p13033 : Nat.Prime 13033 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (181, 1)]) (.cons p2 (.cons p3 (.cons p181 .nil))) (by decide +kernel)
private theorem p208529 : Nat.Prime 208529 :=
  certified_prime (a:=3) (f:=[(2, 4), (13033, 1)]) (.cons p2 (.cons p13033 .nil)) (by decide +kernel)
private theorem p417058001 : Nat.Prime 417058001 :=
  certified_prime (a:=6) (f:=[(2, 4), (5, 3), (208529, 1)]) (.cons p2 (.cons p5 (.cons p208529 .nil))) (by decide +kernel)
private theorem p19237 : Nat.Prime 19237 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (229, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p229 .nil)))) (by decide +kernel)
private theorem p208529081 : Nat.Prime 208529081 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (271, 1), (19237, 1)]) (.cons p2 (.cons p5 (.cons p271 (.cons p19237 .nil)))) (by decide +kernel)
private theorem p417058163 : Nat.Prime 417058163 :=
  certified_prime (a:=2) (f:=[(2, 1), (208529081, 1)]) (.cons p2 (.cons p208529081 .nil)) (by decide +kernel)
private theorem row5104 : Covered 5104 5105 :=
  one (certified_pair (j:=5104) (d:=81) p417058001 p417058163 (by decide +kernel))
private theorem p209659 : Nat.Prime 209659 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (83, 1), (421, 1)]) (.cons p2 (.cons p3 (.cons p83 (.cons p421 .nil)))) (by decide +kernel)
private theorem p417221411 : Nat.Prime 417221411 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (199, 1), (209659, 1)]) (.cons p2 (.cons p5 (.cons p199 (.cons p209659 .nil)))) (by decide +kernel)
private theorem p27919 : Nat.Prime 27919 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (11, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p47 .nil)))) (by decide +kernel)
private theorem p417221537 : Nat.Prime 417221537 :=
  certified_prime (a:=3) (f:=[(2, 5), (467, 1), (27919, 1)]) (.cons p2 (.cons p467 (.cons p27919 .nil))) (by decide +kernel)
private theorem row5105 : Covered 5105 5106 :=
  one (certified_pair (j:=5105) (d:=63) p417221411 p417221537 (by decide +kernel))
private theorem p3407 : Nat.Prime 3407 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (131, 1)]) (.cons p2 (.cons p13 (.cons p131 .nil))) (by decide +kernel)
private theorem p417384757 : Nat.Prime 417384757 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (41, 1), (83, 1), (3407, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p83 (.cons p3407 .nil))))) (by decide +kernel)
private theorem p2069 : Nat.Prime 2069 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (47, 1)]) (.cons p2 (.cons p11 (.cons p47 .nil))) (by decide +kernel)
private theorem p4139 : Nat.Prime 4139 :=
  certified_prime (a:=2) (f:=[(2, 1), (2069, 1)]) (.cons p2 (.cons p2069 .nil)) (by decide +kernel)
private theorem p417385039 : Nat.Prime 417385039 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (7, 5), (4139, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p4139 .nil)))) (by decide +kernel)
private theorem row5106 : Covered 5106 5107 :=
  one (certified_pair (j:=5106) (d:=141) p417384757 p417385039 (by decide +kernel))
private theorem p5219351 : Nat.Prime 5219351 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (47, 1), (2221, 1)]) (.cons p2 (.cons p5 (.cons p47 (.cons p2221 .nil)))) (by decide +kernel)
private theorem p417548081 : Nat.Prime 417548081 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (5219351, 1)]) (.cons p2 (.cons p5 (.cons p5219351 .nil))) (by decide +kernel)
private theorem p512959 : Nat.Prime 512959 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (47, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p47 (.cons p107 .nil))))) (by decide +kernel)
private theorem p417548627 : Nat.Prime 417548627 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (37, 1), (512959, 1)]) (.cons p2 (.cons p11 (.cons p37 (.cons p512959 .nil)))) (by decide +kernel)
private theorem row5107 : Covered 5107 5108 :=
  one (certified_pair (j:=5107) (d:=273) p417548081 p417548627 (by decide +kernel))
private theorem p3361 : Nat.Prime 3361 :=
  certified_prime (a:=22) (f:=[(2, 5), (3, 1), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p62141 : Nat.Prime 62141 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (13, 1), (239, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p239 .nil)))) (by decide +kernel)
private theorem p417711803 : Nat.Prime 417711803 :=
  certified_prime (a:=2) (f:=[(2, 1), (3361, 1), (62141, 1)]) (.cons p2 (.cons p3361 (.cons p62141 .nil))) (by decide +kernel)
private theorem p14897 : Nat.Prime 14897 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 2), (19, 1)]) (.cons p2 (.cons p7 (.cons p19 .nil))) (by decide +kernel)
private theorem p417711881 : Nat.Prime 417711881 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (701, 1), (14897, 1)]) (.cons p2 (.cons p5 (.cons p701 (.cons p14897 .nil)))) (by decide +kernel)
private theorem row5108 : Covered 5108 5109 :=
  one (certified_pair (j:=5108) (d:=39) p417711803 p417711881 (by decide +kernel))
private theorem p6689 : Nat.Prime 6689 :=
  certified_prime (a:=3) (f:=[(2, 5), (11, 1), (19, 1)]) (.cons p2 (.cons p11 (.cons p19 .nil))) (by decide +kernel)
private theorem p3665573 : Nat.Prime 3665573 :=
  certified_prime (a:=2) (f:=[(2, 2), (137, 1), (6689, 1)]) (.cons p2 (.cons p137 (.cons p6689 .nil))) (by decide +kernel)
private theorem p417875323 : Nat.Prime 417875323 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (19, 1), (3665573, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p3665573 .nil)))) (by decide +kernel)
private theorem p232153 : Nat.Prime 232153 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (17, 1), (569, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p569 .nil)))) (by decide +kernel)
private theorem p417875401 : Nat.Prime 417875401 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 2), (5, 2), (232153, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p232153 .nil)))) (by decide +kernel)
private theorem row5109 : Covered 5109 5110 :=
  one (certified_pair (j:=5109) (d:=39) p417875323 p417875401 (by decide +kernel))
private theorem p21493 : Nat.Prime 21493 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (199, 1)]) (.cons p2 (.cons p3 (.cons p199 .nil))) (by decide +kernel)
private theorem p418038851 : Nat.Prime 418038851 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 2), (389, 1), (21493, 1)]) (.cons p2 (.cons p5 (.cons p389 (.cons p21493 .nil)))) (by decide +kernel)
private theorem p12007 : Nat.Prime 12007 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 2), (23, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p29 .nil)))) (by decide +kernel)
private theorem p192113 : Nat.Prime 192113 :=
  certified_prime (a:=3) (f:=[(2, 4), (12007, 1)]) (.cons p2 (.cons p12007 .nil)) (by decide +kernel)
private theorem p384227 : Nat.Prime 384227 :=
  certified_prime (a:=2) (f:=[(2, 1), (192113, 1)]) (.cons p2 (.cons p192113 .nil)) (by decide +kernel)
private theorem p418038977 : Nat.Prime 418038977 :=
  certified_prime (a:=3) (f:=[(2, 6), (17, 1), (384227, 1)]) (.cons p2 (.cons p17 (.cons p384227 .nil))) (by decide +kernel)
private theorem row5110 : Covered 5110 5111 :=
  one (certified_pair (j:=5110) (d:=63) p418038851 p418038977 (by decide +kernel))
private theorem p3917 : Nat.Prime 3917 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (89, 1)]) (.cons p2 (.cons p11 (.cons p89 .nil))) (by decide +kernel)
private theorem p418202423 : Nat.Prime 418202423 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (23, 1), (211, 1), (3917, 1)]) (.cons p2 (.cons p11 (.cons p23 (.cons p211 (.cons p3917 .nil))))) (by decide +kernel)
private theorem p276589 : Nat.Prime 276589 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 3), (13, 1), (197, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p197 .nil)))) (by decide +kernel)
private theorem p104550643 : Nat.Prime 104550643 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (7, 1), (276589, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p276589 .nil)))) (by decide +kernel)
private theorem p418202573 : Nat.Prime 418202573 :=
  certified_prime (a:=2) (f:=[(2, 2), (104550643, 1)]) (.cons p2 (.cons p104550643 .nil)) (by decide +kernel)
private theorem row5111 : Covered 5111 5112 :=
  one (certified_pair (j:=5111) (d:=75) p418202423 p418202573 (by decide +kernel))
private theorem p1025407 : Nat.Prime 1025407 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 3), (17, 1), (1117, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p1117 .nil)))) (by decide +kernel)
private theorem p418366057 : Nat.Prime 418366057 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (17, 1), (1025407, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p1025407 .nil)))) (by decide +kernel)
private theorem p4648513 : Nat.Prime 4648513 :=
  certified_prime (a:=10) (f:=[(2, 6), (3, 1), (11, 1), (31, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p31 (.cons p71 .nil))))) (by decide +kernel)
private theorem p418366171 : Nat.Prime 418366171 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (4648513, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p4648513 .nil)))) (by decide +kernel)
private theorem row5112 : Covered 5112 5113 :=
  one (certified_pair (j:=5112) (d:=57) p418366057 p418366171 (by decide +kernel))
private theorem p2897 : Nat.Prime 2897 :=
  certified_prime (a:=3) (f:=[(2, 4), (181, 1)]) (.cons p2 (.cons p181 .nil)) (by decide +kernel)
private theorem p14447 : Nat.Prime 14447 :=
  certified_prime (a:=5) (f:=[(2, 1), (31, 1), (233, 1)]) (.cons p2 (.cons p31 (.cons p233 .nil))) (by decide +kernel)
private theorem p418529591 : Nat.Prime 418529591 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (2897, 1), (14447, 1)]) (.cons p2 (.cons p5 (.cons p2897 (.cons p14447 .nil)))) (by decide +kernel)
private theorem p3877 : Nat.Prime 3877 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (17, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p19 .nil)))) (by decide +kernel)
private theorem p17438747 : Nat.Prime 17438747 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (173, 1), (3877, 1)]) (.cons p2 (.cons p13 (.cons p173 (.cons p3877 .nil)))) (by decide +kernel)
private theorem p104632483 : Nat.Prime 104632483 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (17438747, 1)]) (.cons p2 (.cons p3 (.cons p17438747 .nil))) (by decide +kernel)
private theorem p418529933 : Nat.Prime 418529933 :=
  certified_prime (a:=2) (f:=[(2, 2), (104632483, 1)]) (.cons p2 (.cons p104632483 .nil)) (by decide +kernel)
private theorem row5113 : Covered 5113 5114 :=
  one (certified_pair (j:=5113) (d:=171) p418529591 p418529933 (by decide +kernel))
private theorem p19213 : Nat.Prime 19213 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (1601, 1)]) (.cons p2 (.cons p3 (.cons p1601 .nil))) (by decide +kernel)
private theorem p115279 : Nat.Prime 115279 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 1), (19213, 1)]) (.cons p2 (.cons p3 (.cons p19213 .nil))) (by decide +kernel)
private theorem p52336667 : Nat.Prime 52336667 :=
  certified_prime (a:=2) (f:=[(2, 1), (227, 1), (115279, 1)]) (.cons p2 (.cons p227 (.cons p115279 .nil))) (by decide +kernel)
private theorem p418693337 : Nat.Prime 418693337 :=
  certified_prime (a:=3) (f:=[(2, 3), (52336667, 1)]) (.cons p2 (.cons p52336667 .nil)) (by decide +kernel)
private theorem p209346773 : Nat.Prime 209346773 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (73, 1), (181, 1), (233, 1)]) (.cons p2 (.cons p17 (.cons p73 (.cons p181 (.cons p233 .nil))))) (by decide +kernel)
private theorem p418693547 : Nat.Prime 418693547 :=
  certified_prime (a:=2) (f:=[(2, 1), (209346773, 1)]) (.cons p2 (.cons p209346773 .nil)) (by decide +kernel)
private theorem row5114 : Covered 5114 5115 :=
  one (certified_pair (j:=5114) (d:=105) p418693337 p418693547 (by decide +kernel))
private theorem p35617 : Nat.Prime 35617 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 1), (7, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p53 .nil)))) (by decide +kernel)
private theorem p356171 : Nat.Prime 356171 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (35617, 1)]) (.cons p2 (.cons p5 (.cons p35617 .nil))) (by decide +kernel)
private theorem p418857097 : Nat.Prime 418857097 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (7, 2), (356171, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p356171 .nil)))) (by decide +kernel)
private theorem p418857211 : Nat.Prime 418857211 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (5, 1), (73, 1), (79, 1), (269, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p73 (.cons p79 (.cons p269 .nil)))))) (by decide +kernel)
private theorem row5115 : Covered 5115 5116 :=
  one (certified_pair (j:=5115) (d:=57) p418857097 p418857211 (by decide +kernel))
private theorem p5051 : Nat.Prime 5051 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (101, 1)]) (.cons p2 (.cons p5 (.cons p101 .nil))) (by decide +kernel)
private theorem p41479 : Nat.Prime 41479 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (31, 1), (223, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p223 .nil)))) (by decide +kernel)
private theorem p419020859 : Nat.Prime 419020859 :=
  certified_prime (a:=2) (f:=[(2, 1), (5051, 1), (41479, 1)]) (.cons p2 (.cons p5051 (.cons p41479 .nil))) (by decide +kernel)
private theorem p3273601 : Nat.Prime 3273601 :=
  certified_prime (a:=23) (f:=[(2, 7), (3, 1), (5, 2), (11, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p31 .nil))))) (by decide +kernel)
private theorem p52377617 : Nat.Prime 52377617 :=
  certified_prime (a:=3) (f:=[(2, 4), (3273601, 1)]) (.cons p2 (.cons p3273601 .nil)) (by decide +kernel)
private theorem p419020937 : Nat.Prime 419020937 :=
  certified_prime (a:=3) (f:=[(2, 3), (52377617, 1)]) (.cons p2 (.cons p52377617 .nil)) (by decide +kernel)
private theorem row5116 : Covered 5116 5117 :=
  one (certified_pair (j:=5116) (d:=39) p419020859 p419020937 (by decide +kernel))
private theorem p7919 : Nat.Prime 7919 :=
  certified_prime (a:=7) (f:=[(2, 1), (37, 1), (107, 1)]) (.cons p2 (.cons p37 (.cons p107 .nil))) (by decide +kernel)
private theorem p419184347 : Nat.Prime 419184347 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (19, 1), (199, 1), (7919, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p199 (.cons p7919 .nil))))) (by decide +kernel)
private theorem p6449 : Nat.Prime 6449 :=
  certified_prime (a:=3) (f:=[(2, 4), (13, 1), (31, 1)]) (.cons p2 (.cons p13 (.cons p31 .nil))) (by decide +kernel)
private theorem p419185001 : Nat.Prime 419185001 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 4), (13, 1), (6449, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p6449 .nil)))) (by decide +kernel)
private theorem row5117 : Covered 5117 5118 :=
  one (certified_pair (j:=5117) (d:=327) p419184347 p419185001 (by decide +kernel))
private theorem p419348233 : Nat.Prime 419348233 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (37, 1), (137, 1), (383, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p137 (.cons p383 .nil))))) (by decide +kernel)
private theorem p1913 : Nat.Prime 1913 :=
  certified_prime (a:=3) (f:=[(2, 3), (239, 1)]) (.cons p2 (.cons p239 .nil)) (by decide +kernel)
private theorem p7307 : Nat.Prime 7307 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (281, 1)]) (.cons p2 (.cons p13 (.cons p281 .nil))) (by decide +kernel)
private theorem p419348731 : Nat.Prime 419348731 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (1913, 1), (7307, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1913 (.cons p7307 .nil))))) (by decide +kernel)
private theorem row5118 : Covered 5118 5119 :=
  one (certified_pair (j:=5118) (d:=249) p419348233 p419348731 (by decide +kernel))
private theorem p900241 : Nat.Prime 900241 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 1), (11, 2), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p31 .nil))))) (by decide +kernel)
private theorem p419512307 : Nat.Prime 419512307 :=
  certified_prime (a:=2) (f:=[(2, 1), (233, 1), (900241, 1)]) (.cons p2 (.cons p233 (.cons p900241 .nil))) (by decide +kernel)
private theorem p3121 : Nat.Prime 3121 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p419512337 : Nat.Prime 419512337 :=
  certified_prime (a:=3) (f:=[(2, 4), (31, 1), (271, 1), (3121, 1)]) (.cons p2 (.cons p31 (.cons p271 (.cons p3121 .nil)))) (by decide +kernel)
private theorem row5119 : Covered 5119 5120 :=
  one (certified_pair (j:=5119) (d:=15) p419512307 p419512337 (by decide +kernel))

theorem block4608 : Covered 4608 5120 :=
  (join (join (join (join (join (join (join (join (join row4608 row4609) (join row4610 row4611)) (join (join row4612 row4613) (join row4614 row4615))) (join (join (join row4616 row4617) (join row4618 row4619)) (join (join row4620 row4621) (join row4622 row4623)))) (join (join (join (join row4624 row4625) (join row4626 row4627)) (join (join row4628 row4629) (join row4630 row4631))) (join (join (join row4632 row4633) (join row4634 row4635)) (join (join row4636 row4637) (join row4638 row4639))))) (join (join (join (join (join row4640 row4641) (join row4642 row4643)) (join (join row4644 row4645) (join row4646 row4647))) (join (join (join row4648 row4649) (join row4650 row4651)) (join (join row4652 row4653) (join row4654 row4655)))) (join (join (join (join row4656 row4657) (join row4658 row4659)) (join (join row4660 row4661) (join row4662 row4663))) (join (join (join row4664 row4665) (join row4666 row4667)) (join (join row4668 row4669) (join row4670 row4671)))))) (join (join (join (join (join (join row4672 row4673) (join row4674 row4675)) (join (join row4676 row4677) (join row4678 row4679))) (join (join (join row4680 row4681) (join row4682 row4683)) (join (join row4684 row4685) (join row4686 row4687)))) (join (join (join (join row4688 row4689) (join row4690 row4691)) (join (join row4692 row4693) (join row4694 row4695))) (join (join (join row4696 row4697) (join row4698 row4699)) (join (join row4700 row4701) (join row4702 row4703))))) (join (join (join (join (join row4704 row4705) (join row4706 row4707)) (join (join row4708 row4709) (join row4710 row4711))) (join (join (join row4712 row4713) (join row4714 row4715)) (join (join row4716 row4717) (join row4718 row4719)))) (join (join (join (join row4720 row4721) (join row4722 row4723)) (join (join row4724 row4725) (join row4726 row4727))) (join (join (join row4728 row4729) (join row4730 row4731)) (join (join row4732 row4733) (join row4734 row4735))))))) (join (join (join (join (join (join (join row4736 row4737) (join row4738 row4739)) (join (join row4740 row4741) (join row4742 row4743))) (join (join (join row4744 row4745) (join row4746 row4747)) (join (join row4748 row4749) (join row4750 row4751)))) (join (join (join (join row4752 row4753) (join row4754 row4755)) (join (join row4756 row4757) (join row4758 row4759))) (join (join (join row4760 row4761) (join row4762 row4763)) (join (join row4764 row4765) (join row4766 row4767))))) (join (join (join (join (join row4768 row4769) (join row4770 row4771)) (join (join row4772 row4773) (join row4774 row4775))) (join (join (join row4776 row4777) (join row4778 row4779)) (join (join row4780 row4781) (join row4782 row4783)))) (join (join (join (join row4784 row4785) (join row4786 row4787)) (join (join row4788 row4789) (join row4790 row4791))) (join (join (join row4792 row4793) (join row4794 row4795)) (join (join row4796 row4797) (join row4798 row4799)))))) (join (join (join (join (join (join row4800 row4801) (join row4802 row4803)) (join (join row4804 row4805) (join row4806 row4807))) (join (join (join row4808 row4809) (join row4810 row4811)) (join (join row4812 row4813) (join row4814 row4815)))) (join (join (join (join row4816 row4817) (join row4818 row4819)) (join (join row4820 row4821) (join row4822 row4823))) (join (join (join row4824 row4825) (join row4826 row4827)) (join (join row4828 row4829) (join row4830 row4831))))) (join (join (join (join (join row4832 row4833) (join row4834 row4835)) (join (join row4836 row4837) (join row4838 row4839))) (join (join (join row4840 row4841) (join row4842 row4843)) (join (join row4844 row4845) (join row4846 row4847)))) (join (join (join (join row4848 row4849) (join row4850 row4851)) (join (join row4852 row4853) (join row4854 row4855))) (join (join (join row4856 row4857) (join row4858 row4859)) (join (join row4860 row4861) (join row4862 row4863)))))))) (join (join (join (join (join (join (join (join row4864 row4865) (join row4866 row4867)) (join (join row4868 row4869) (join row4870 row4871))) (join (join (join row4872 row4873) (join row4874 row4875)) (join (join row4876 row4877) (join row4878 row4879)))) (join (join (join (join row4880 row4881) (join row4882 row4883)) (join (join row4884 row4885) (join row4886 row4887))) (join (join (join row4888 row4889) (join row4890 row4891)) (join (join row4892 row4893) (join row4894 row4895))))) (join (join (join (join (join row4896 row4897) (join row4898 row4899)) (join (join row4900 row4901) (join row4902 row4903))) (join (join (join row4904 row4905) (join row4906 row4907)) (join (join row4908 row4909) (join row4910 row4911)))) (join (join (join (join row4912 row4913) (join row4914 row4915)) (join (join row4916 row4917) (join row4918 row4919))) (join (join (join row4920 row4921) (join row4922 row4923)) (join (join row4924 row4925) (join row4926 row4927)))))) (join (join (join (join (join (join row4928 row4929) (join row4930 row4931)) (join (join row4932 row4933) (join row4934 row4935))) (join (join (join row4936 row4937) (join row4938 row4939)) (join (join row4940 row4941) (join row4942 row4943)))) (join (join (join (join row4944 row4945) (join row4946 row4947)) (join (join row4948 row4949) (join row4950 row4951))) (join (join (join row4952 row4953) (join row4954 row4955)) (join (join row4956 row4957) (join row4958 row4959))))) (join (join (join (join (join row4960 row4961) (join row4962 row4963)) (join (join row4964 row4965) (join row4966 row4967))) (join (join (join row4968 row4969) (join row4970 row4971)) (join (join row4972 row4973) (join row4974 row4975)))) (join (join (join (join row4976 row4977) (join row4978 row4979)) (join (join row4980 row4981) (join row4982 row4983))) (join (join (join row4984 row4985) (join row4986 row4987)) (join (join row4988 row4989) (join row4990 row4991))))))) (join (join (join (join (join (join (join row4992 row4993) (join row4994 row4995)) (join (join row4996 row4997) (join row4998 row4999))) (join (join (join row5000 row5001) (join row5002 row5003)) (join (join row5004 row5005) (join row5006 row5007)))) (join (join (join (join row5008 row5009) (join row5010 row5011)) (join (join row5012 row5013) (join row5014 row5015))) (join (join (join row5016 row5017) (join row5018 row5019)) (join (join row5020 row5021) (join row5022 row5023))))) (join (join (join (join (join row5024 row5025) (join row5026 row5027)) (join (join row5028 row5029) (join row5030 row5031))) (join (join (join row5032 row5033) (join row5034 row5035)) (join (join row5036 row5037) (join row5038 row5039)))) (join (join (join (join row5040 row5041) (join row5042 row5043)) (join (join row5044 row5045) (join row5046 row5047))) (join (join (join row5048 row5049) (join row5050 row5051)) (join (join row5052 row5053) (join row5054 row5055)))))) (join (join (join (join (join (join row5056 row5057) (join row5058 row5059)) (join (join row5060 row5061) (join row5062 row5063))) (join (join (join row5064 row5065) (join row5066 row5067)) (join (join row5068 row5069) (join row5070 row5071)))) (join (join (join (join row5072 row5073) (join row5074 row5075)) (join (join row5076 row5077) (join row5078 row5079))) (join (join (join row5080 row5081) (join row5082 row5083)) (join (join row5084 row5085) (join row5086 row5087))))) (join (join (join (join (join row5088 row5089) (join row5090 row5091)) (join (join row5092 row5093) (join row5094 row5095))) (join (join (join row5096 row5097) (join row5098 row5099)) (join (join row5100 row5101) (join row5102 row5103)))) (join (join (join (join row5104 row5105) (join row5106 row5107)) (join (join row5108 row5109) (join row5110 row5111))) (join (join (join row5112 row5113) (join row5114 row5115)) (join (join row5116 row5117) (join row5118 row5119)))))))))

end Erdos470PrimePairs.Finite
