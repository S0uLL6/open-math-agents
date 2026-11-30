module
public import PairLucas

public section
namespace Erdos470PrimePairs.Finite

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

private theorem p2 : Nat.Prime 2 := by norm_num
private theorem p3 : Nat.Prime 3 := by norm_num
private theorem p11 : Nat.Prime 11 := by norm_num
private theorem p59 : Nat.Prime 59 := by norm_num
private theorem p5 : Nat.Prime 5 := by norm_num
private theorem p7 : Nat.Prime 7 := by norm_num
private theorem p19 : Nat.Prime 19 := by norm_num
private theorem p35911 : Nat.Prime 35911 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 3), (5, 1), (7, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p19 .nil))))) (by decide +kernel)
private theorem p3775610719 : Nat.Prime 3775610719 :=
  certified_prime (a:=15) (f:=[(2, 1), (3, 4), (11, 1), (59, 1), (35911, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p59 (.cons p35911 .nil))))) (by decide +kernel)
private theorem p13 : Nat.Prime 13 := by norm_num
private theorem p1093 : Nat.Prime 1093 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p37 : Nat.Prime 37 := by norm_num
private theorem p1999 : Nat.Prime 1999 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (37, 1)]) (.cons p2 (.cons p3 (.cons p37 .nil))) (by decide +kernel)
private theorem p47977 : Nat.Prime 47977 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (1999, 1)]) (.cons p2 (.cons p3 (.cons p1999 .nil))) (by decide +kernel)
private theorem p287863 : Nat.Prime 287863 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (47977, 1)]) (.cons p2 (.cons p3 (.cons p47977 .nil))) (by decide +kernel)
private theorem p3775611109 : Nat.Prime 3775611109 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1093, 1), (287863, 1)]) (.cons p2 (.cons p3 (.cons p1093 (.cons p287863 .nil)))) (by decide +kernel)
private theorem row15360 : Covered 15360 15361 :=
  one (certified_pair (j:=15360) (d:=195) p3775610719 p3775611109 (by decide +kernel))
private theorem p353 : Nat.Prime 353 :=
  certified_prime (a:=3) (f:=[(2, 5), (11, 1)]) (.cons p2 (.cons p11 .nil)) (by decide +kernel)
private theorem p29 : Nat.Prime 29 := by norm_num
private theorem p521 : Nat.Prime 521 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p5348587 : Nat.Prime 5348587 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (29, 1), (59, 1), (521, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p59 (.cons p521 .nil))))) (by decide +kernel)
private theorem p3776102423 : Nat.Prime 3776102423 :=
  certified_prime (a:=5) (f:=[(2, 1), (353, 1), (5348587, 1)]) (.cons p2 (.cons p353 (.cons p5348587 .nil))) (by decide +kernel)
private theorem p449 : Nat.Prime 449 :=
  certified_prime (a:=3) (f:=[(2, 6), (7, 1)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p181 : Nat.Prime 181 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p191137 : Nat.Prime 191137 :=
  certified_prime (a:=13) (f:=[(2, 5), (3, 1), (11, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p181 .nil)))) (by decide +kernel)
private theorem p3776102573 : Nat.Prime 3776102573 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (449, 1), (191137, 1)]) (.cons p2 (.cons p11 (.cons p449 (.cons p191137 .nil)))) (by decide +kernel)
private theorem row15361 : Covered 15361 15362 :=
  one (certified_pair (j:=15361) (d:=75) p3776102423 p3776102573 (by decide +kernel))
private theorem p61 : Nat.Prime 61 := by norm_num
private theorem p83 : Nat.Prime 83 := by norm_num
private theorem p3869461 : Nat.Prime 3869461 :=
  certified_prime (a:=23) (f:=[(2, 2), (3, 2), (5, 1), (7, 1), (37, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p37 (.cons p83 .nil)))))) (by decide +kernel)
private theorem p3776593937 : Nat.Prime 3776593937 :=
  certified_prime (a:=3) (f:=[(2, 4), (61, 1), (3869461, 1)]) (.cons p2 (.cons p61 (.cons p3869461 .nil))) (by decide +kernel)
private theorem p47 : Nat.Prime 47 := by norm_num
private theorem p31 : Nat.Prime 31 := by norm_num
private theorem p311 : Nat.Prime 311 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (31, 1)]) (.cons p2 (.cons p5 (.cons p31 .nil))) (by decide +kernel)
private theorem p41 : Nat.Prime 41 := by norm_num
private theorem p3691 : Nat.Prime 3691 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 .nil)))) (by decide +kernel)
private theorem p3776594291 : Nat.Prime 3776594291 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (7, 1), (47, 1), (311, 1), (3691, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p47 (.cons p311 (.cons p3691 .nil)))))) (by decide +kernel)
private theorem row15362 : Covered 15362 15363 :=
  one (certified_pair (j:=15362) (d:=177) p3776593937 p3776594291 (by decide +kernel))
private theorem p1741 : Nat.Prime 1741 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 .nil)))) (by decide +kernel)
private theorem p17 : Nat.Prime 17 := by norm_num
private theorem p409 : Nat.Prime 409 :=
  certified_prime (a:=21) (f:=[(2, 3), (3, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p13907 : Nat.Prime 13907 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (409, 1)]) (.cons p2 (.cons p17 (.cons p409 .nil))) (by decide +kernel)
private theorem p3777085573 : Nat.Prime 3777085573 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (1741, 1), (13907, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p1741 (.cons p13907 .nil))))) (by decide +kernel)
private theorem p239 : Nat.Prime 239 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p7 (.cons p17 .nil))) (by decide +kernel)
private theorem p4789 : Nat.Prime 4789 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (7, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 .nil)))) (by decide +kernel)
private theorem p2289143 : Nat.Prime 2289143 :=
  certified_prime (a:=5) (f:=[(2, 1), (239, 1), (4789, 1)]) (.cons p2 (.cons p239 (.cons p4789 .nil))) (by decide +kernel)
private theorem p3777085951 : Nat.Prime 3777085951 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 2), (11, 1), (2289143, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p2289143 .nil))))) (by decide +kernel)
private theorem row15363 : Covered 15363 15364 :=
  one (certified_pair (j:=15363) (d:=189) p3777085573 p3777085951 (by decide +kernel))
private theorem p397 : Nat.Prime 397 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p53 : Nat.Prime 53 := by norm_num
private theorem p12721 : Nat.Prime 12721 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 1), (5, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p53 .nil)))) (by decide +kernel)
private theorem p3777577277 : Nat.Prime 3777577277 :=
  certified_prime (a:=3) (f:=[(2, 2), (11, 1), (17, 1), (397, 1), (12721, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p397 (.cons p12721 .nil))))) (by decide +kernel)
private theorem p43 : Nat.Prime 43 := by norm_num
private theorem p23 : Nat.Prime 23 := by norm_num
private theorem p139 : Nat.Prime 139 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p210169 : Nat.Prime 210169 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 3), (7, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p139 .nil)))) (by decide +kernel)
private theorem p3777577607 : Nat.Prime 3777577607 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (19, 1), (43, 1), (210169, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p43 (.cons p210169 .nil))))) (by decide +kernel)
private theorem row15364 : Covered 15364 15365 :=
  one (certified_pair (j:=15364) (d:=165) p3777577277 p3777577607 (by decide +kernel))
private theorem p67 : Nat.Prime 67 := by norm_num
private theorem p911 : Nat.Prime 911 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p1289 : Nat.Prime 1289 :=
  certified_prime (a:=6) (f:=[(2, 3), (7, 1), (23, 1)]) (.cons p2 (.cons p7 (.cons p23 .nil))) (by decide +kernel)
private theorem p2579 : Nat.Prime 2579 :=
  certified_prime (a:=2) (f:=[(2, 1), (1289, 1)]) (.cons p2 (.cons p1289 .nil)) (by decide +kernel)
private theorem p30949 : Nat.Prime 30949 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (2579, 1)]) (.cons p2 (.cons p3 (.cons p2579 .nil))) (by decide +kernel)
private theorem p3778068227 : Nat.Prime 3778068227 :=
  certified_prime (a:=2) (f:=[(2, 1), (67, 1), (911, 1), (30949, 1)]) (.cons p2 (.cons p67 (.cons p911 (.cons p30949 .nil)))) (by decide +kernel)
private theorem p15373 : Nat.Prime 15373 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (7, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p61 .nil)))) (by decide +kernel)
private theorem p2951617 : Nat.Prime 2951617 :=
  certified_prime (a:=10) (f:=[(2, 6), (3, 1), (15373, 1)]) (.cons p2 (.cons p3 (.cons p15373 .nil))) (by decide +kernel)
private theorem p11806469 : Nat.Prime 11806469 :=
  certified_prime (a:=2) (f:=[(2, 2), (2951617, 1)]) (.cons p2 (.cons p2951617 .nil)) (by decide +kernel)
private theorem p3778070081 : Nat.Prime 3778070081 :=
  certified_prime (a:=3) (f:=[(2, 6), (5, 1), (11806469, 1)]) (.cons p2 (.cons p5 (.cons p11806469 .nil))) (by decide +kernel)
private theorem row15365 : Covered 15365 15366 :=
  one (certified_pair (j:=15365) (d:=927) p3778068227 p3778070081 (by decide +kernel))
private theorem p149 : Nat.Prime 149 :=
  certified_prime (a:=2) (f:=[(2, 2), (37, 1)]) (.cons p2 (.cons p37 .nil)) (by decide +kernel)
private theorem p9109 : Nat.Prime 9109 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 2), (11, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p23 .nil)))) (by decide +kernel)
private theorem p2113289 : Nat.Prime 2113289 :=
  certified_prime (a:=3) (f:=[(2, 3), (29, 1), (9109, 1)]) (.cons p2 (.cons p29 (.cons p9109 .nil))) (by decide +kernel)
private theorem p3778560733 : Nat.Prime 3778560733 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (149, 1), (2113289, 1)]) (.cons p2 (.cons p3 (.cons p149 (.cons p2113289 .nil)))) (by decide +kernel)
private theorem p617 : Nat.Prime 617 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (11, 1)]) (.cons p2 (.cons p7 (.cons p11 .nil))) (by decide +kernel)
private theorem p12601 : Nat.Prime 12601 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (5, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p3778561063 : Nat.Prime 3778561063 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 5), (617, 1), (12601, 1)]) (.cons p2 (.cons p3 (.cons p617 (.cons p12601 .nil)))) (by decide +kernel)
private theorem row15366 : Covered 15366 15367 :=
  one (certified_pair (j:=15366) (d:=165) p3778560733 p3778561063 (by decide +kernel))
private theorem p109 : Nat.Prime 109 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 3)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p151 : Nat.Prime 151 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p941 : Nat.Prime 941 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (47, 1)]) (.cons p2 (.cons p5 (.cons p47 .nil))) (by decide +kernel)
private theorem p30975839 : Nat.Prime 30975839 :=
  certified_prime (a:=11) (f:=[(2, 1), (109, 1), (151, 1), (941, 1)]) (.cons p2 (.cons p109 (.cons p151 (.cons p941 .nil)))) (by decide +kernel)
private theorem p3779052359 : Nat.Prime 3779052359 :=
  certified_prime (a:=11) (f:=[(2, 1), (61, 1), (30975839, 1)]) (.cons p2 (.cons p61 (.cons p30975839 .nil))) (by decide +kernel)
private theorem p251 : Nat.Prime 251 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 3)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p129793 : Nat.Prime 129793 :=
  certified_prime (a:=7) (f:=[(2, 8), (3, 1), (13, 2)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p3779052989 : Nat.Prime 3779052989 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (251, 1), (129793, 1)]) (.cons p2 (.cons p29 (.cons p251 (.cons p129793 .nil)))) (by decide +kernel)
private theorem row15367 : Covered 15367 15368 :=
  one (certified_pair (j:=15367) (d:=315) p3779052359 p3779052989 (by decide +kernel))
private theorem p89 : Nat.Prime 89 := by norm_num
private theorem p101 : Nat.Prime 101 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p607 : Nat.Prime 607 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p101 .nil))) (by decide +kernel)
private theorem p40063 : Nat.Prime 40063 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (607, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p607 .nil)))) (by decide +kernel)
private theorem p4246679 : Nat.Prime 4246679 :=
  certified_prime (a:=13) (f:=[(2, 1), (53, 1), (40063, 1)]) (.cons p2 (.cons p53 (.cons p40063 .nil))) (by decide +kernel)
private theorem p3779544311 : Nat.Prime 3779544311 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (89, 1), (4246679, 1)]) (.cons p2 (.cons p5 (.cons p89 (.cons p4246679 .nil)))) (by decide +kernel)
private theorem p661 : Nat.Prime 661 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p27763 : Nat.Prime 27763 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (661, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p661 .nil)))) (by decide +kernel)
private theorem p4275503 : Nat.Prime 4275503 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (11, 1), (27763, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p27763 .nil)))) (by decide +kernel)
private theorem p3779544653 : Nat.Prime 3779544653 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (17, 1), (4275503, 1)]) (.cons p2 (.cons p13 (.cons p17 (.cons p4275503 .nil)))) (by decide +kernel)
private theorem row15368 : Covered 15368 15369 :=
  one (certified_pair (j:=15368) (d:=171) p3779544311 p3779544653 (by decide +kernel))
private theorem p641 : Nat.Prime 641 :=
  certified_prime (a:=3) (f:=[(2, 7), (5, 1)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p1283 : Nat.Prime 1283 :=
  certified_prime (a:=2) (f:=[(2, 1), (641, 1)]) (.cons p2 (.cons p641 .nil)) (by decide +kernel)
private theorem p477277 : Nat.Prime 477277 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (31, 1), (1283, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p1283 .nil)))) (by decide +kernel)
private theorem p1909109 : Nat.Prime 1909109 :=
  certified_prime (a:=2) (f:=[(2, 2), (477277, 1)]) (.cons p2 (.cons p477277 .nil)) (by decide +kernel)
private theorem p3780035821 : Nat.Prime 3780035821 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (11, 1), (1909109, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p1909109 .nil))))) (by decide +kernel)
private theorem p233 : Nat.Prime 233 :=
  certified_prime (a:=3) (f:=[(2, 3), (29, 1)]) (.cons p2 (.cons p29 .nil)) (by decide +kernel)
private theorem p71 : Nat.Prime 71 := by norm_num
private theorem p569 : Nat.Prime 569 :=
  certified_prime (a:=3) (f:=[(2, 3), (71, 1)]) (.cons p2 (.cons p71 .nil)) (by decide +kernel)
private theorem p2703889 : Nat.Prime 2703889 :=
  certified_prime (a:=14) (f:=[(2, 4), (3, 3), (11, 1), (569, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p569 .nil)))) (by decide +kernel)
private theorem p3780036823 : Nat.Prime 3780036823 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (233, 1), (2703889, 1)]) (.cons p2 (.cons p3 (.cons p233 (.cons p2703889 .nil)))) (by decide +kernel)
private theorem row15369 : Covered 15369 15370 :=
  one (certified_pair (j:=15369) (d:=501) p3780035821 p3780036823 (by decide +kernel))
private theorem p73 : Nat.Prime 73 := by norm_num
private theorem p439 : Nat.Prime 439 :=
  certified_prime (a:=15) (f:=[(2, 1), (3, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p73 .nil))) (by decide +kernel)
private theorem p8592109 : Nat.Prime 8592109 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (233, 1), (439, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p233 (.cons p439 .nil))))) (by decide +kernel)
private theorem p189026399 : Nat.Prime 189026399 :=
  certified_prime (a:=7) (f:=[(2, 1), (11, 1), (8592109, 1)]) (.cons p2 (.cons p11 (.cons p8592109 .nil))) (by decide +kernel)
private theorem p3780527981 : Nat.Prime 3780527981 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (189026399, 1)]) (.cons p2 (.cons p5 (.cons p189026399 .nil))) (by decide +kernel)
private theorem p1777 : Nat.Prime 1777 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p37 .nil))) (by decide +kernel)
private theorem p163 : Nat.Prime 163 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 4)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p1063739 : Nat.Prime 1063739 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (163, 1), (251, 1)]) (.cons p2 (.cons p13 (.cons p163 (.cons p251 .nil)))) (by decide +kernel)
private theorem p3780528407 : Nat.Prime 3780528407 :=
  certified_prime (a:=5) (f:=[(2, 1), (1777, 1), (1063739, 1)]) (.cons p2 (.cons p1777 (.cons p1063739 .nil))) (by decide +kernel)
private theorem row15370 : Covered 15370 15371 :=
  one (certified_pair (j:=15370) (d:=213) p3780527981 p3780528407 (by decide +kernel))
private theorem p331 : Nat.Prime 331 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p5297 : Nat.Prime 5297 :=
  certified_prime (a:=3) (f:=[(2, 4), (331, 1)]) (.cons p2 (.cons p331 .nil)) (by decide +kernel)
private theorem p3781019789 : Nat.Prime 3781019789 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (13, 1), (37, 1), (53, 1), (5297, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p37 (.cons p53 (.cons p5297 .nil)))))) (by decide +kernel)
private theorem p31769 : Nat.Prime 31769 :=
  certified_prime (a:=6) (f:=[(2, 3), (11, 1), (19, 2)]) (.cons p2 (.cons p11 (.cons p19 .nil))) (by decide +kernel)
private theorem p3431053 : Nat.Prime 3431053 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (31769, 1)]) (.cons p2 (.cons p3 (.cons p31769 .nil))) (by decide +kernel)
private theorem p3781020407 : Nat.Prime 3781020407 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (29, 1), (3431053, 1)]) (.cons p2 (.cons p19 (.cons p29 (.cons p3431053 .nil)))) (by decide +kernel)
private theorem row15371 : Covered 15371 15372 :=
  one (certified_pair (j:=15371) (d:=309) p3781019789 p3781020407 (by decide +kernel))
private theorem p2017 : Nat.Prime 2017 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p919 : Nat.Prime 919 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 3), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p31247 : Nat.Prime 31247 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (919, 1)]) (.cons p2 (.cons p17 (.cons p919 .nil))) (by decide +kernel)
private theorem p3781511941 : Nat.Prime 3781511941 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (2017, 1), (31247, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2017 (.cons p31247 .nil))))) (by decide +kernel)
private theorem p131 : Nat.Prime 131 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p263 : Nat.Prime 263 :=
  certified_prime (a:=5) (f:=[(2, 1), (131, 1)]) (.cons p2 (.cons p131 .nil)) (by decide +kernel)
private theorem p1579579 : Nat.Prime 1579579 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (13, 1), (263, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p13 (.cons p263 .nil)))))) (by decide +kernel)
private theorem p3781512127 : Nat.Prime 3781512127 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (7, 1), (19, 1), (1579579, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p1579579 .nil))))) (by decide +kernel)
private theorem row15372 : Covered 15372 15373 :=
  one (certified_pair (j:=15372) (d:=93) p3781511941 p3781512127 (by decide +kernel))
private theorem p11117 : Nat.Prime 11117 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (397, 1)]) (.cons p2 (.cons p7 (.cons p397 .nil))) (by decide +kernel)
private theorem p9004771 : Nat.Prime 9004771 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (5, 1), (11117, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11117 .nil)))) (by decide +kernel)
private theorem p54028627 : Nat.Prime 54028627 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (9004771, 1)]) (.cons p2 (.cons p3 (.cons p9004771 .nil))) (by decide +kernel)
private theorem p3782003891 : Nat.Prime 3782003891 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (54028627, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p54028627 .nil)))) (by decide +kernel)
private theorem p349 : Nat.Prime 349 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p829 : Nat.Prime 829 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p3782004113 : Nat.Prime 3782004113 :=
  certified_prime (a:=3) (f:=[(2, 4), (19, 1), (43, 1), (349, 1), (829, 1)]) (.cons p2 (.cons p19 (.cons p43 (.cons p349 (.cons p829 .nil))))) (by decide +kernel)
private theorem row15373 : Covered 15373 15374 :=
  one (certified_pair (j:=15373) (d:=111) p3782003891 p3782004113 (by decide +kernel))
private theorem p419 : Nat.Prime 419 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (19, 1)]) (.cons p2 (.cons p11 (.cons p19 .nil))) (by decide +kernel)
private theorem p347209 : Nat.Prime 347209 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (17, 1), (23, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p23 (.cons p37 .nil))))) (by decide +kernel)
private theorem p3782494847 : Nat.Prime 3782494847 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (419, 1), (347209, 1)]) (.cons p2 (.cons p13 (.cons p419 (.cons p347209 .nil)))) (by decide +kernel)
private theorem p113 : Nat.Prime 113 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p2713 : Nat.Prime 2713 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p113 .nil))) (by decide +kernel)
private theorem p103 : Nat.Prime 103 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p348553 : Nat.Prime 348553 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (47, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p103 .nil)))) (by decide +kernel)
private theorem p3782497157 : Nat.Prime 3782497157 :=
  certified_prime (a:=2) (f:=[(2, 2), (2713, 1), (348553, 1)]) (.cons p2 (.cons p2713 (.cons p348553 .nil))) (by decide +kernel)
private theorem row15374 : Covered 15374 15375 :=
  one (certified_pair (j:=15374) (d:=1155) p3782494847 p3782497157 (by decide +kernel))
private theorem p271 : Nat.Prime 271 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p4260121 : Nat.Prime 4260121 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (131, 1), (271, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p131 (.cons p271 .nil))))) (by decide +kernel)
private theorem p3782987449 : Nat.Prime 3782987449 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (37, 1), (4260121, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p4260121 .nil)))) (by decide +kernel)
private theorem p2347 : Nat.Prime 2347 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p23 .nil)))) (by decide +kernel)
private theorem p27412961 : Nat.Prime 27412961 :=
  certified_prime (a:=15) (f:=[(2, 5), (5, 1), (73, 1), (2347, 1)]) (.cons p2 (.cons p5 (.cons p73 (.cons p2347 .nil)))) (by decide +kernel)
private theorem p3782988619 : Nat.Prime 3782988619 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 1), (27412961, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p27412961 .nil)))) (by decide +kernel)
private theorem row15375 : Covered 15375 15376 :=
  one (certified_pair (j:=15375) (d:=585) p3782987449 p3782988619 (by decide +kernel))
private theorem p54217 : Nat.Prime 54217 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (251, 1)]) (.cons p2 (.cons p3 (.cons p251 .nil))) (by decide +kernel)
private theorem p3783479129 : Nat.Prime 3783479129 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (13, 1), (61, 1), (54217, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p61 (.cons p54217 .nil))))) (by decide +kernel)
private theorem p127 : Nat.Prime 127 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p401 : Nat.Prime 401 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 2)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p305563 : Nat.Prime 305563 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (127, 1), (401, 1)]) (.cons p2 (.cons p3 (.cons p127 (.cons p401 .nil)))) (by decide +kernel)
private theorem p3783481067 : Nat.Prime 3783481067 :=
  certified_prime (a:=2) (f:=[(2, 1), (41, 1), (151, 1), (305563, 1)]) (.cons p2 (.cons p41 (.cons p151 (.cons p305563 .nil)))) (by decide +kernel)
private theorem row15376 : Covered 15376 15377 :=
  one (certified_pair (j:=15376) (d:=969) p3783479129 p3783481067 (by decide +kernel))
private theorem p19801 : Nat.Prime 19801 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 2), (5, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p4158211 : Nat.Prime 4158211 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (19801, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p19801 .nil))))) (by decide +kernel)
private theorem p3783972011 : Nat.Prime 3783972011 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (13, 1), (4158211, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p4158211 .nil))))) (by decide +kernel)
private theorem p21499843 : Nat.Prime 21499843 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (13, 3), (233, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p233 .nil))))) (by decide +kernel)
private theorem p472996547 : Nat.Prime 472996547 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (21499843, 1)]) (.cons p2 (.cons p11 (.cons p21499843 .nil))) (by decide +kernel)
private theorem p3783972377 : Nat.Prime 3783972377 :=
  certified_prime (a:=3) (f:=[(2, 3), (472996547, 1)]) (.cons p2 (.cons p472996547 .nil)) (by decide +kernel)
private theorem row15377 : Covered 15377 15378 :=
  one (certified_pair (j:=15377) (d:=183) p3783972011 p3783972377 (by decide +kernel))
private theorem p229 : Nat.Prime 229 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p19 .nil))) (by decide +kernel)
private theorem p8101 : Nat.Prime 8101 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 4), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p3784463161 : Nat.Prime 3784463161 :=
  certified_prime (a:=26) (f:=[(2, 3), (3, 1), (5, 1), (17, 1), (229, 1), (8101, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p229 (.cons p8101 .nil)))))) (by decide +kernel)
private theorem p187721 : Nat.Prime 187721 :=
  certified_prime (a:=11) (f:=[(2, 3), (5, 1), (13, 1), (19, 2)]) (.cons p2 (.cons p5 (.cons p13 (.cons p19 .nil)))) (by decide +kernel)
private theorem p375443 : Nat.Prime 375443 :=
  certified_prime (a:=2) (f:=[(2, 1), (187721, 1)]) (.cons p2 (.cons p187721 .nil)) (by decide +kernel)
private theorem p90106321 : Nat.Prime 90106321 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (5, 1), (375443, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p375443 .nil)))) (by decide +kernel)
private theorem p3784465483 : Nat.Prime 3784465483 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 1), (7, 1), (90106321, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p90106321 .nil)))) (by decide +kernel)
private theorem row15378 : Covered 15378 15379 :=
  one (certified_pair (j:=15378) (d:=1161) p3784463161 p3784465483 (by decide +kernel))
private theorem p97 : Nat.Prime 97 := by norm_num
private theorem p3299 : Nat.Prime 3299 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (97, 1)]) (.cons p2 (.cons p17 (.cons p97 .nil))) (by decide +kernel)
private theorem p143413 : Nat.Prime 143413 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (17, 1), (19, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p19 (.cons p37 .nil))))) (by decide +kernel)
private theorem p3784955897 : Nat.Prime 3784955897 :=
  certified_prime (a:=3) (f:=[(2, 3), (3299, 1), (143413, 1)]) (.cons p2 (.cons p3299 (.cons p143413 .nil))) (by decide +kernel)
private theorem p601 : Nat.Prime 601 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p3491 : Nat.Prime 3491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (349, 1)]) (.cons p2 (.cons p5 (.cons p349 .nil))) (by decide +kernel)
private theorem p4196183 : Nat.Prime 4196183 :=
  certified_prime (a:=5) (f:=[(2, 1), (601, 1), (3491, 1)]) (.cons p2 (.cons p601 (.cons p3491 .nil))) (by decide +kernel)
private theorem p3784957067 : Nat.Prime 3784957067 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (41, 1), (4196183, 1)]) (.cons p2 (.cons p11 (.cons p41 (.cons p4196183 .nil)))) (by decide +kernel)
private theorem row15379 : Covered 15379 15380 :=
  one (certified_pair (j:=15379) (d:=585) p3784955897 p3784957067 (by decide +kernel))
private theorem p191 : Nat.Prime 191 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 1), (19, 1)]) (.cons p2 (.cons p5 (.cons p19 .nil))) (by decide +kernel)
private theorem p1231 : Nat.Prime 1231 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 .nil)))) (by decide +kernel)
private theorem p3785448101 : Nat.Prime 3785448101 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (7, 1), (23, 1), (191, 1), (1231, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p23 (.cons p191 (.cons p1231 .nil)))))) (by decide +kernel)
private theorem p293 : Nat.Prime 293 :=
  certified_prime (a:=2) (f:=[(2, 2), (73, 1)]) (.cons p2 (.cons p73 .nil)) (by decide +kernel)
private theorem p1091 : Nat.Prime 1091 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (109, 1)]) (.cons p2 (.cons p5 (.cons p109 .nil))) (by decide +kernel)
private theorem p3785449247 : Nat.Prime 3785449247 :=
  certified_prime (a:=5) (f:=[(2, 1), (31, 1), (191, 1), (293, 1), (1091, 1)]) (.cons p2 (.cons p31 (.cons p191 (.cons p293 (.cons p1091 .nil))))) (by decide +kernel)
private theorem row15380 : Covered 15380 15381 :=
  one (certified_pair (j:=15380) (d:=573) p3785448101 p3785449247 (by decide +kernel))
private theorem p193 : Nat.Prime 193 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p1089793 : Nat.Prime 1089793 :=
  certified_prime (a:=7) (f:=[(2, 8), (3, 2), (11, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p43 .nil)))) (by decide +kernel)
private theorem p3785940883 : Nat.Prime 3785940883 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (193, 1), (1089793, 1)]) (.cons p2 (.cons p3 (.cons p193 (.cons p1089793 .nil)))) (by decide +kernel)
private theorem p7603 : Nat.Prime 7603 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p181 .nil)))) (by decide +kernel)
private theorem p319327 : Nat.Prime 319327 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (7603, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p7603 .nil)))) (by decide +kernel)
private theorem p3785940913 : Nat.Prime 3785940913 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (13, 1), (19, 1), (319327, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 (.cons p319327 .nil))))) (by decide +kernel)
private theorem row15381 : Covered 15381 15382 :=
  one (certified_pair (j:=15381) (d:=15) p3785940883 p3785940913 (by decide +kernel))
private theorem p1163 : Nat.Prime 1163 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (83, 1)]) (.cons p2 (.cons p7 (.cons p83 .nil))) (by decide +kernel)
private theorem p2087 : Nat.Prime 2087 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (149, 1)]) (.cons p2 (.cons p7 (.cons p149 .nil))) (by decide +kernel)
private theorem p125221 : Nat.Prime 125221 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (2087, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2087 .nil)))) (by decide +kernel)
private theorem p3786432599 : Nat.Prime 3786432599 :=
  certified_prime (a:=11) (f:=[(2, 1), (13, 1), (1163, 1), (125221, 1)]) (.cons p2 (.cons p13 (.cons p1163 (.cons p125221 .nil)))) (by decide +kernel)
private theorem p9787 : Nat.Prime 9787 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (233, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p233 .nil)))) (by decide +kernel)
private theorem p3786433709 : Nat.Prime 3786433709 :=
  certified_prime (a:=2) (f:=[(2, 2), (311, 2), (9787, 1)]) (.cons p2 (.cons p311 (.cons p9787 .nil))) (by decide +kernel)
private theorem row15382 : Covered 15382 15383 :=
  one (certified_pair (j:=15382) (d:=555) p3786432599 p3786433709 (by decide +kernel))
private theorem p307 : Nat.Prime 307 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p412609 : Nat.Prime 412609 :=
  certified_prime (a:=11) (f:=[(2, 6), (3, 1), (7, 1), (307, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p307 .nil)))) (by decide +kernel)
private theorem p3786925403 : Nat.Prime 3786925403 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (353, 1), (412609, 1)]) (.cons p2 (.cons p13 (.cons p353 (.cons p412609 .nil)))) (by decide +kernel)
private theorem p7282549 : Nat.Prime 7282549 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 4), (7, 1), (13, 2), (19, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p19 .nil))))) (by decide +kernel)
private theorem p3786925481 : Nat.Prime 3786925481 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (13, 1), (7282549, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p7282549 .nil)))) (by decide +kernel)
private theorem row15383 : Covered 15383 15384 :=
  one (certified_pair (j:=15383) (d:=39) p3786925403 p3786925481 (by decide +kernel))
private theorem p19301 : Nat.Prime 19301 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (193, 1)]) (.cons p2 (.cons p5 (.cons p193 .nil))) (by decide +kernel)
private theorem p38603 : Nat.Prime 38603 :=
  certified_prime (a:=2) (f:=[(2, 1), (19301, 1)]) (.cons p2 (.cons p19301 .nil)) (by decide +kernel)
private theorem p3787417537 : Nat.Prime 3787417537 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1), (7, 1), (73, 1), (38603, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p73 (.cons p38603 .nil))))) (by decide +kernel)
private theorem p6343 : Nat.Prime 6343 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p151 .nil)))) (by decide +kernel)
private theorem p3787417987 : Nat.Prime 3787417987 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (83, 1), (109, 1), (6343, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p83 (.cons p109 (.cons p6343 .nil)))))) (by decide +kernel)
private theorem row15384 : Covered 15384 15385 :=
  one (certified_pair (j:=15384) (d:=225) p3787417537 p3787417987 (by decide +kernel))
private theorem p3271 : Nat.Prime 3271 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p109 .nil)))) (by decide +kernel)
private theorem p3787909589 : Nat.Prime 3787909589 :=
  certified_prime (a:=3) (f:=[(2, 2), (29, 1), (67, 1), (149, 1), (3271, 1)]) (.cons p2 (.cons p29 (.cons p67 (.cons p149 (.cons p3271 .nil))))) (by decide +kernel)
private theorem p107 : Nat.Prime 107 :=
  certified_prime (a:=2) (f:=[(2, 1), (53, 1)]) (.cons p2 (.cons p53 .nil)) (by decide +kernel)
private theorem p773 : Nat.Prime 773 :=
  certified_prime (a:=2) (f:=[(2, 2), (193, 1)]) (.cons p2 (.cons p193 .nil)) (by decide +kernel)
private theorem p9277 : Nat.Prime 9277 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (773, 1)]) (.cons p2 (.cons p3 (.cons p773 .nil))) (by decide +kernel)
private theorem p17700517 : Nat.Prime 17700517 :=
  certified_prime (a:=11) (f:=[(2, 2), (3, 2), (53, 1), (9277, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p9277 .nil)))) (by decide +kernel)
private theorem p3787910639 : Nat.Prime 3787910639 :=
  certified_prime (a:=13) (f:=[(2, 1), (107, 1), (17700517, 1)]) (.cons p2 (.cons p107 (.cons p17700517 .nil))) (by decide +kernel)
private theorem row15385 : Covered 15385 15386 :=
  one (certified_pair (j:=15385) (d:=525) p3787909589 p3787910639 (by decide +kernel))
private theorem p173 : Nat.Prime 173 :=
  certified_prime (a:=2) (f:=[(2, 2), (43, 1)]) (.cons p2 (.cons p43 .nil)) (by decide +kernel)
private theorem p8171 : Nat.Prime 8171 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (19, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p43 .nil)))) (by decide +kernel)
private theorem p947100611 : Nat.Prime 947100611 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (67, 1), (173, 1), (8171, 1)]) (.cons p2 (.cons p5 (.cons p67 (.cons p173 (.cons p8171 .nil))))) (by decide +kernel)
private theorem p1894201223 : Nat.Prime 1894201223 :=
  certified_prime (a:=5) (f:=[(2, 1), (947100611, 1)]) (.cons p2 (.cons p947100611 .nil)) (by decide +kernel)
private theorem p3788402447 : Nat.Prime 3788402447 :=
  certified_prime (a:=5) (f:=[(2, 1), (1894201223, 1)]) (.cons p2 (.cons p1894201223 .nil)) (by decide +kernel)
private theorem p379 : Nat.Prime 379 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p6823 : Nat.Prime 6823 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (379, 1)]) (.cons p2 (.cons p3 (.cons p379 .nil))) (by decide +kernel)
private theorem p135300091 : Nat.Prime 135300091 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (661, 1), (6823, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p661 (.cons p6823 .nil))))) (by decide +kernel)
private theorem p3788402549 : Nat.Prime 3788402549 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (135300091, 1)]) (.cons p2 (.cons p7 (.cons p135300091 .nil))) (by decide +kernel)
private theorem row15386 : Covered 15386 15387 :=
  one (certified_pair (j:=15386) (d:=51) p3788402447 p3788402549 (by decide +kernel))
private theorem p223 : Nat.Prime 223 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p37 .nil))) (by decide +kernel)
private theorem p3788894881 : Nat.Prime 3788894881 :=
  certified_prime (a:=26) (f:=[(2, 5), (3, 5), (5, 1), (19, 1), (23, 1), (223, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p23 (.cons p223 .nil)))))) (by decide +kernel)
private theorem p13633 : Nat.Prime 13633 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p71 .nil))) (by decide +kernel)
private theorem p327193 : Nat.Prime 327193 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (13633, 1)]) (.cons p2 (.cons p3 (.cons p13633 .nil))) (by decide +kernel)
private theorem p631482491 : Nat.Prime 631482491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (193, 1), (327193, 1)]) (.cons p2 (.cons p5 (.cons p193 (.cons p327193 .nil)))) (by decide +kernel)
private theorem p3788894947 : Nat.Prime 3788894947 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (631482491, 1)]) (.cons p2 (.cons p3 (.cons p631482491 .nil))) (by decide +kernel)
private theorem row15387 : Covered 15387 15388 :=
  one (certified_pair (j:=15387) (d:=33) p3788894881 p3788894947 (by decide +kernel))
private theorem p3637 : Nat.Prime 3637 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (101, 1)]) (.cons p2 (.cons p3 (.cons p101 .nil))) (by decide +kernel)
private theorem p341879 : Nat.Prime 341879 :=
  certified_prime (a:=13) (f:=[(2, 1), (47, 1), (3637, 1)]) (.cons p2 (.cons p47 (.cons p3637 .nil))) (by decide +kernel)
private theorem p3789386837 : Nat.Prime 3789386837 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (163, 1), (341879, 1)]) (.cons p2 (.cons p17 (.cons p163 (.cons p341879 .nil)))) (by decide +kernel)
private theorem p6273821 : Nat.Prime 6273821 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (41, 1), (1093, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p41 (.cons p1093 .nil))))) (by decide +kernel)
private theorem p1894693943 : Nat.Prime 1894693943 :=
  certified_prime (a:=5) (f:=[(2, 1), (151, 1), (6273821, 1)]) (.cons p2 (.cons p151 (.cons p6273821 .nil))) (by decide +kernel)
private theorem p3789387887 : Nat.Prime 3789387887 :=
  certified_prime (a:=5) (f:=[(2, 1), (1894693943, 1)]) (.cons p2 (.cons p1894693943 .nil)) (by decide +kernel)
private theorem row15388 : Covered 15388 15389 :=
  one (certified_pair (j:=15388) (d:=525) p3789386837 p3789387887 (by decide +kernel))
private theorem p953 : Nat.Prime 953 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (17, 1)]) (.cons p2 (.cons p7 (.cons p17 .nil))) (by decide +kernel)
private theorem p308773 : Nat.Prime 308773 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 4), (953, 1)]) (.cons p2 (.cons p3 (.cons p953 .nil))) (by decide +kernel)
private theorem p3789879803 : Nat.Prime 3789879803 :=
  certified_prime (a:=6) (f:=[(2, 1), (17, 1), (19, 2), (308773, 1)]) (.cons p2 (.cons p17 (.cons p19 (.cons p308773 .nil)))) (by decide +kernel)
private theorem p157 : Nat.Prime 157 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p9421 : Nat.Prime 9421 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (157, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p157 .nil)))) (by decide +kernel)
private theorem p3789879881 : Nat.Prime 3789879881 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (89, 1), (113, 1), (9421, 1)]) (.cons p2 (.cons p5 (.cons p89 (.cons p113 (.cons p9421 .nil))))) (by decide +kernel)
private theorem row15389 : Covered 15389 15390 :=
  one (certified_pair (j:=15389) (d:=39) p3789879803 p3789879881 (by decide +kernel))
private theorem p277 : Nat.Prime 277 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p300823 : Nat.Prime 300823 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (181, 1), (277, 1)]) (.cons p2 (.cons p3 (.cons p181 (.cons p277 .nil)))) (by decide +kernel)
private theorem p1804939 : Nat.Prime 1804939 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (300823, 1)]) (.cons p2 (.cons p3 (.cons p300823 .nil))) (by decide +kernel)
private theorem p126345731 : Nat.Prime 126345731 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (1804939, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p1804939 .nil)))) (by decide +kernel)
private theorem p3790371931 : Nat.Prime 3790371931 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (126345731, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p126345731 .nil)))) (by decide +kernel)
private theorem p1279 : Nat.Prime 1279 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (71, 1)]) (.cons p2 (.cons p3 (.cons p71 .nil))) (by decide +kernel)
private theorem p3790372777 : Nat.Prime 3790372777 :=
  certified_prime (a:=15) (f:=[(2, 3), (3, 1), (19, 1), (67, 1), (97, 1), (1279, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p67 (.cons p97 (.cons p1279 .nil)))))) (by decide +kernel)
private theorem row15390 : Covered 15390 15391 :=
  one (certified_pair (j:=15390) (d:=423) p3790371931 p3790372777 (by decide +kernel))
private theorem p199 : Nat.Prime 199 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p1783 : Nat.Prime 1783 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 4), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p2671 : Nat.Prime 2671 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p89 .nil)))) (by decide +kernel)
private theorem p3790864829 : Nat.Prime 3790864829 :=
  certified_prime (a:=2) (f:=[(2, 2), (199, 1), (1783, 1), (2671, 1)]) (.cons p2 (.cons p199 (.cons p1783 (.cons p2671 .nil)))) (by decide +kernel)
private theorem p5569 : Nat.Prime 5569 :=
  certified_prime (a:=13) (f:=[(2, 6), (3, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p1793219 : Nat.Prime 1793219 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (23, 1), (5569, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p5569 .nil)))) (by decide +kernel)
private theorem p3790864967 : Nat.Prime 3790864967 :=
  certified_prime (a:=13) (f:=[(2, 1), (7, 1), (151, 1), (1793219, 1)]) (.cons p2 (.cons p7 (.cons p151 (.cons p1793219 .nil)))) (by decide +kernel)
private theorem row15391 : Covered 15391 15392 :=
  one (certified_pair (j:=15391) (d:=69) p3790864829 p3790864967 (by decide +kernel))
private theorem p2141 : Nat.Prime 2141 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (107, 1)]) (.cons p2 (.cons p5 (.cons p107 .nil))) (by decide +kernel)
private theorem p697967 : Nat.Prime 697967 :=
  certified_prime (a:=5) (f:=[(2, 1), (163, 1), (2141, 1)]) (.cons p2 (.cons p163 (.cons p2141 .nil))) (by decide +kernel)
private theorem p9771539 : Nat.Prime 9771539 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (697967, 1)]) (.cons p2 (.cons p7 (.cons p697967 .nil))) (by decide +kernel)
private theorem p19543079 : Nat.Prime 19543079 :=
  certified_prime (a:=23) (f:=[(2, 1), (9771539, 1)]) (.cons p2 (.cons p9771539 .nil)) (by decide +kernel)
private theorem p3791357327 : Nat.Prime 3791357327 :=
  certified_prime (a:=5) (f:=[(2, 1), (97, 1), (19543079, 1)]) (.cons p2 (.cons p97 (.cons p19543079 .nil))) (by decide +kernel)
private theorem p122777 : Nat.Prime 122777 :=
  certified_prime (a:=3) (f:=[(2, 3), (103, 1), (149, 1)]) (.cons p2 (.cons p103 (.cons p149 .nil))) (by decide +kernel)
private theorem p982217 : Nat.Prime 982217 :=
  certified_prime (a:=3) (f:=[(2, 3), (122777, 1)]) (.cons p2 (.cons p122777 .nil)) (by decide +kernel)
private theorem p3791357621 : Nat.Prime 3791357621 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (193, 1), (982217, 1)]) (.cons p2 (.cons p5 (.cons p193 (.cons p982217 .nil)))) (by decide +kernel)
private theorem row15392 : Covered 15392 15393 :=
  one (certified_pair (j:=15392) (d:=147) p3791357327 p3791357621 (by decide +kernel))
private theorem p2143 : Nat.Prime 2143 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p491 : Nat.Prime 491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 2)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p983 : Nat.Prime 983 :=
  certified_prime (a:=5) (f:=[(2, 1), (491, 1)]) (.cons p2 (.cons p491 .nil)) (by decide +kernel)
private theorem p147451 : Nat.Prime 147451 :=
  certified_prime (a:=14) (f:=[(2, 1), (3, 1), (5, 2), (983, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p983 .nil)))) (by decide +kernel)
private theorem p3791849917 : Nat.Prime 3791849917 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (2143, 1), (147451, 1)]) (.cons p2 (.cons p3 (.cons p2143 (.cons p147451 .nil)))) (by decide +kernel)
private theorem p7802161 : Nat.Prime 7802161 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 1), (19, 1), (29, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p29 (.cons p59 .nil)))))) (by decide +kernel)
private theorem p3791850247 : Nat.Prime 3791850247 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 5), (7802161, 1)]) (.cons p2 (.cons p3 (.cons p7802161 .nil))) (by decide +kernel)
private theorem row15393 : Covered 15393 15394 :=
  one (certified_pair (j:=15393) (d:=165) p3791849917 p3791850247 (by decide +kernel))
private theorem p3792342581 : Nat.Prime 3792342581 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (13, 1), (23, 1), (47, 1), (103, 1), (131, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p23 (.cons p47 (.cons p103 (.cons p131 .nil))))))) (by decide +kernel)
private theorem p383 : Nat.Prime 383 :=
  certified_prime (a:=5) (f:=[(2, 1), (191, 1)]) (.cons p2 (.cons p191 .nil)) (by decide +kernel)
private theorem p130987 : Nat.Prime 130987 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (19, 1), (383, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p383 .nil)))) (by decide +kernel)
private theorem p523949 : Nat.Prime 523949 :=
  certified_prime (a:=2) (f:=[(2, 2), (130987, 1)]) (.cons p2 (.cons p130987 .nil)) (by decide +kernel)
private theorem p3792342863 : Nat.Prime 3792342863 :=
  certified_prime (a:=11) (f:=[(2, 1), (7, 1), (11, 1), (47, 1), (523949, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p47 (.cons p523949 .nil))))) (by decide +kernel)
private theorem row15394 : Covered 15394 15395 :=
  one (certified_pair (j:=15394) (d:=141) p3792342581 p3792342863 (by decide +kernel))
private theorem p167 : Nat.Prime 167 :=
  certified_prime (a:=5) (f:=[(2, 1), (83, 1)]) (.cons p2 (.cons p83 .nil)) (by decide +kernel)
private theorem p33797 : Nat.Prime 33797 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (17, 1), (71, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p71 .nil)))) (by decide +kernel)
private theorem p5677897 : Nat.Prime 5677897 :=
  certified_prime (a:=30) (f:=[(2, 3), (3, 1), (7, 1), (33797, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p33797 .nil)))) (by decide +kernel)
private theorem p1896417599 : Nat.Prime 1896417599 :=
  certified_prime (a:=13) (f:=[(2, 1), (167, 1), (5677897, 1)]) (.cons p2 (.cons p167 (.cons p5677897 .nil))) (by decide +kernel)
private theorem p3792835199 : Nat.Prime 3792835199 :=
  certified_prime (a:=19) (f:=[(2, 1), (1896417599, 1)]) (.cons p2 (.cons p1896417599 .nil)) (by decide +kernel)
private theorem p137183 : Nat.Prime 137183 :=
  certified_prime (a:=5) (f:=[(2, 1), (113, 1), (607, 1)]) (.cons p2 (.cons p113 (.cons p607 .nil))) (by decide +kernel)
private theorem p948208897 : Nat.Prime 948208897 :=
  certified_prime (a:=7) (f:=[(2, 8), (3, 3), (137183, 1)]) (.cons p2 (.cons p3 (.cons p137183 .nil))) (by decide +kernel)
private theorem p3792835589 : Nat.Prime 3792835589 :=
  certified_prime (a:=2) (f:=[(2, 2), (948208897, 1)]) (.cons p2 (.cons p948208897 .nil)) (by decide +kernel)
private theorem row15395 : Covered 15395 15396 :=
  one (certified_pair (j:=15395) (d:=195) p3792835199 p3792835589 (by decide +kernel))
private theorem p19441 : Nat.Prime 19441 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 5), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p316110661 : Nat.Prime 316110661 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (271, 1), (19441, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p271 (.cons p19441 .nil))))) (by decide +kernel)
private theorem p3793327933 : Nat.Prime 3793327933 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (316110661, 1)]) (.cons p2 (.cons p3 (.cons p316110661 .nil))) (by decide +kernel)
private theorem p179 : Nat.Prime 179 :=
  certified_prime (a:=2) (f:=[(2, 1), (89, 1)]) (.cons p2 (.cons p89 .nil)) (by decide +kernel)
private theorem p5501 : Nat.Prime 5501 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 3), (11, 1)]) (.cons p2 (.cons p5 (.cons p11 .nil))) (by decide +kernel)
private theorem p11003 : Nat.Prime 11003 :=
  certified_prime (a:=2) (f:=[(2, 1), (5501, 1)]) (.cons p2 (.cons p5501 .nil)) (by decide +kernel)
private theorem p3793328263 : Nat.Prime 3793328263 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (107, 1), (179, 1), (11003, 1)]) (.cons p2 (.cons p3 (.cons p107 (.cons p179 (.cons p11003 .nil))))) (by decide +kernel)
private theorem row15396 : Covered 15396 15397 :=
  one (certified_pair (j:=15396) (d:=165) p3793327933 p3793328263 (by decide +kernel))
private theorem p3083 : Nat.Prime 3083 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (67, 1)]) (.cons p2 (.cons p23 (.cons p67 .nil))) (by decide +kernel)
private theorem p36997 : Nat.Prime 36997 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (3083, 1)]) (.cons p2 (.cons p3 (.cons p3083 .nil))) (by decide +kernel)
private theorem p3793820369 : Nat.Prime 3793820369 :=
  certified_prime (a:=3) (f:=[(2, 4), (13, 1), (17, 1), (29, 1), (36997, 1)]) (.cons p2 (.cons p13 (.cons p17 (.cons p29 (.cons p36997 .nil))))) (by decide +kernel)
private theorem p433 : Nat.Prime 433 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 3)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p821 : Nat.Prime 821 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (41, 1)]) (.cons p2 (.cons p5 (.cons p41 .nil))) (by decide +kernel)
private theorem p1896910649 : Nat.Prime 1896910649 :=
  certified_prime (a:=3) (f:=[(2, 3), (23, 1), (29, 1), (433, 1), (821, 1)]) (.cons p2 (.cons p23 (.cons p29 (.cons p433 (.cons p821 .nil))))) (by decide +kernel)
private theorem p3793821299 : Nat.Prime 3793821299 :=
  certified_prime (a:=2) (f:=[(2, 1), (1896910649, 1)]) (.cons p2 (.cons p1896910649 .nil)) (by decide +kernel)
private theorem row15397 : Covered 15397 15398 :=
  one (certified_pair (j:=15397) (d:=465) p3793820369 p3793821299 (by decide +kernel))
private theorem p35897 : Nat.Prime 35897 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (641, 1)]) (.cons p2 (.cons p7 (.cons p641 .nil))) (by decide +kernel)
private theorem p12563951 : Nat.Prime 12563951 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (7, 1), (35897, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p35897 .nil)))) (by decide +kernel)
private theorem p3794313203 : Nat.Prime 3794313203 :=
  certified_prime (a:=2) (f:=[(2, 1), (151, 1), (12563951, 1)]) (.cons p2 (.cons p151 (.cons p12563951 .nil))) (by decide +kernel)
private theorem p3794314001 : Nat.Prime 3794314001 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 3), (103, 1), (113, 1), (163, 1)]) (.cons p2 (.cons p5 (.cons p103 (.cons p113 (.cons p163 .nil))))) (by decide +kernel)
private theorem row15398 : Covered 15398 15399 :=
  one (certified_pair (j:=15398) (d:=399) p3794313203 p3794314001 (by decide +kernel))
private theorem p523 : Nat.Prime 523 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p6871 : Nat.Prime 6871 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (229, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p229 .nil)))) (by decide +kernel)
private theorem p109937 : Nat.Prime 109937 :=
  certified_prime (a:=3) (f:=[(2, 4), (6871, 1)]) (.cons p2 (.cons p6871 .nil)) (by decide +kernel)
private theorem p3794805367 : Nat.Prime 3794805367 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (11, 1), (523, 1), (109937, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p523 (.cons p109937 .nil))))) (by decide +kernel)
private theorem p281 : Nat.Prime 281 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (7, 1)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p143873 : Nat.Prime 143873 :=
  certified_prime (a:=3) (f:=[(2, 9), (281, 1)]) (.cons p2 (.cons p281 .nil)) (by decide +kernel)
private theorem p287747 : Nat.Prime 287747 :=
  certified_prime (a:=2) (f:=[(2, 1), (143873, 1)]) (.cons p2 (.cons p143873 .nil)) (by decide +kernel)
private theorem p3794807437 : Nat.Prime 3794807437 :=
  certified_prime (a:=14) (f:=[(2, 2), (3, 1), (7, 1), (157, 1), (287747, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p157 (.cons p287747 .nil))))) (by decide +kernel)
private theorem row15399 : Covered 15399 15400 :=
  one (certified_pair (j:=15399) (d:=1035) p3794805367 p3794807437 (by decide +kernel))
private theorem p30607249 : Nat.Prime 30607249 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (7, 1), (71, 1), (1283, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p71 (.cons p1283 .nil))))) (by decide +kernel)
private theorem p3795298877 : Nat.Prime 3795298877 :=
  certified_prime (a:=2) (f:=[(2, 2), (31, 1), (30607249, 1)]) (.cons p2 (.cons p31 (.cons p30607249 .nil))) (by decide +kernel)
private theorem p332921 : Nat.Prime 332921 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (7, 1), (29, 1), (41, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p29 (.cons p41 .nil))))) (by decide +kernel)
private theorem p19975261 : Nat.Prime 19975261 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (332921, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p332921 .nil)))) (by decide +kernel)
private theorem p3795299591 : Nat.Prime 3795299591 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (19, 1), (19975261, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p19975261 .nil)))) (by decide +kernel)
private theorem row15400 : Covered 15400 15401 :=
  one (certified_pair (j:=15400) (d:=357) p3795298877 p3795299591 (by decide +kernel))
private theorem p346711 : Nat.Prime 346711 :=
  certified_prime (a:=15) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (13, 1), (127, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 (.cons p127 .nil)))))) (by decide +kernel)
private theorem p3795792029 : Nat.Prime 3795792029 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (17, 1), (23, 1), (346711, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p23 (.cons p346711 .nil))))) (by decide +kernel)
private theorem p563 : Nat.Prime 563 :=
  certified_prime (a:=2) (f:=[(2, 1), (281, 1)]) (.cons p2 (.cons p281 .nil)) (by decide +kernel)
private theorem p1511 : Nat.Prime 1511 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (151, 1)]) (.cons p2 (.cons p5 (.cons p151 .nil))) (by decide +kernel)
private theorem p3795792167 : Nat.Prime 3795792167 :=
  certified_prime (a:=5) (f:=[(2, 1), (23, 1), (97, 1), (563, 1), (1511, 1)]) (.cons p2 (.cons p23 (.cons p97 (.cons p563 (.cons p1511 .nil))))) (by decide +kernel)
private theorem row15401 : Covered 15401 15402 :=
  one (certified_pair (j:=15401) (d:=69) p3795792029 p3795792167 (by decide +kernel))
private theorem p211 : Nat.Prime 211 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p46133 : Nat.Prime 46133 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (607, 1)]) (.cons p2 (.cons p19 (.cons p607 .nil))) (by decide +kernel)
private theorem p3796284571 : Nat.Prime 3796284571 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (211, 1), (46133, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p211 (.cons p46133 .nil)))))) (by decide +kernel)
private theorem p12301 : Nat.Prime 12301 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 2), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 .nil)))) (by decide +kernel)
private theorem p3796285417 : Nat.Prime 3796285417 :=
  certified_prime (a:=15) (f:=[(2, 3), (3, 1), (7, 1), (11, 1), (167, 1), (12301, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p167 (.cons p12301 .nil)))))) (by decide +kernel)
private theorem row15402 : Covered 15402 15403 :=
  one (certified_pair (j:=15402) (d:=423) p3796284571 p3796285417 (by decide +kernel))
private theorem p137 : Nat.Prime 137 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1)]) (.cons p2 (.cons p17 .nil)) (by decide +kernel)
private theorem p4447 : Nat.Prime 4447 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (13, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 .nil)))) (by decide +kernel)
private theorem p23151083 : Nat.Prime 23151083 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (137, 1), (4447, 1)]) (.cons p2 (.cons p19 (.cons p137 (.cons p4447 .nil)))) (by decide +kernel)
private theorem p3796777613 : Nat.Prime 3796777613 :=
  certified_prime (a:=2) (f:=[(2, 2), (41, 1), (23151083, 1)]) (.cons p2 (.cons p41 (.cons p23151083 .nil))) (by decide +kernel)
private theorem p4967 : Nat.Prime 4967 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (191, 1)]) (.cons p2 (.cons p13 (.cons p191 .nil))) (by decide +kernel)
private theorem p1291421 : Nat.Prime 1291421 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (13, 1), (4967, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p4967 .nil)))) (by decide +kernel)
private theorem p7748527 : Nat.Prime 7748527 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1291421, 1)]) (.cons p2 (.cons p3 (.cons p1291421 .nil))) (by decide +kernel)
private theorem p3796778231 : Nat.Prime 3796778231 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 2), (7748527, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p7748527 .nil)))) (by decide +kernel)
private theorem row15403 : Covered 15403 15404 :=
  one (certified_pair (j:=15403) (d:=309) p3796777613 p3796778231 (by decide +kernel))
private theorem p6361 : Nat.Prime 6361 :=
  certified_prime (a:=19) (f:=[(2, 3), (3, 1), (5, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p53 .nil)))) (by decide +kernel)
private theorem p521603 : Nat.Prime 521603 :=
  certified_prime (a:=2) (f:=[(2, 1), (41, 1), (6361, 1)]) (.cons p2 (.cons p41 (.cons p6361 .nil))) (by decide +kernel)
private theorem p7302443 : Nat.Prime 7302443 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (521603, 1)]) (.cons p2 (.cons p7 (.cons p521603 .nil))) (by decide +kernel)
private theorem p189863519 : Nat.Prime 189863519 :=
  certified_prime (a:=29) (f:=[(2, 1), (13, 1), (7302443, 1)]) (.cons p2 (.cons p13 (.cons p7302443 .nil))) (by decide +kernel)
private theorem p3797270381 : Nat.Prime 3797270381 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (189863519, 1)]) (.cons p2 (.cons p5 (.cons p189863519 .nil))) (by decide +kernel)
private theorem p9940501 : Nat.Prime 9940501 :=
  certified_prime (a:=11) (f:=[(2, 2), (3, 2), (5, 3), (47, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p47 .nil)))) (by decide +kernel)
private theorem p3797271383 : Nat.Prime 3797271383 :=
  certified_prime (a:=5) (f:=[(2, 1), (191, 1), (9940501, 1)]) (.cons p2 (.cons p191 (.cons p9940501 .nil))) (by decide +kernel)
private theorem row15404 : Covered 15404 15405 :=
  one (certified_pair (j:=15404) (d:=501) p3797270381 p3797271383 (by decide +kernel))
private theorem p15438061 : Nat.Prime 15438061 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (5, 1), (11, 1), (23, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p23 (.cons p113 .nil)))))) (by decide +kernel)
private theorem p3797763007 : Nat.Prime 3797763007 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (41, 1), (15438061, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p15438061 .nil)))) (by decide +kernel)
private theorem p8839 : Nat.Prime 8839 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (491, 1)]) (.cons p2 (.cons p3 (.cons p491 .nil))) (by decide +kernel)
private theorem p3797764741 : Nat.Prime 3797764741 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (7, 1), (11, 1), (31, 1), (8839, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p31 (.cons p8839 .nil))))))) (by decide +kernel)
private theorem row15405 : Covered 15405 15406 :=
  one (certified_pair (j:=15405) (d:=867) p3797763007 p3797764741 (by decide +kernel))
private theorem p827 : Nat.Prime 827 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (59, 1)]) (.cons p2 (.cons p7 (.cons p59 .nil))) (by decide +kernel)
private theorem p2689 : Nat.Prime 2689 :=
  certified_prime (a:=19) (f:=[(2, 7), (3, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p4447607 : Nat.Prime 4447607 :=
  certified_prime (a:=5) (f:=[(2, 1), (827, 1), (2689, 1)]) (.cons p2 (.cons p827 (.cons p2689 .nil))) (by decide +kernel)
private theorem p3798256379 : Nat.Prime 3798256379 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (61, 1), (4447607, 1)]) (.cons p2 (.cons p7 (.cons p61 (.cons p4447607 .nil)))) (by decide +kernel)
private theorem p3821 : Nat.Prime 3821 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (191, 1)]) (.cons p2 (.cons p5 (.cons p191 .nil))) (by decide +kernel)
private theorem p474782177 : Nat.Prime 474782177 :=
  certified_prime (a:=5) (f:=[(2, 5), (11, 1), (353, 1), (3821, 1)]) (.cons p2 (.cons p11 (.cons p353 (.cons p3821 .nil)))) (by decide +kernel)
private theorem p3798257417 : Nat.Prime 3798257417 :=
  certified_prime (a:=3) (f:=[(2, 3), (474782177, 1)]) (.cons p2 (.cons p474782177 .nil)) (by decide +kernel)
private theorem row15406 : Covered 15406 15407 :=
  one (certified_pair (j:=15406) (d:=519) p3798256379 p3798257417 (by decide +kernel))
private theorem p8311 : Nat.Prime 8311 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (277, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p277 .nil)))) (by decide +kernel)
private theorem p232709 : Nat.Prime 232709 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (8311, 1)]) (.cons p2 (.cons p7 (.cons p8311 .nil))) (by decide +kernel)
private theorem p465419 : Nat.Prime 465419 :=
  certified_prime (a:=2) (f:=[(2, 1), (232709, 1)]) (.cons p2 (.cons p232709 .nil)) (by decide +kernel)
private theorem p3798749879 : Nat.Prime 3798749879 :=
  certified_prime (a:=11) (f:=[(2, 1), (7, 1), (11, 1), (53, 1), (465419, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p53 (.cons p465419 .nil))))) (by decide +kernel)
private theorem p2281 : Nat.Prime 2281 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p3798750029 : Nat.Prime 3798750029 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (19, 1), (1289, 1), (2281, 1)]) (.cons p2 (.cons p17 (.cons p19 (.cons p1289 (.cons p2281 .nil))))) (by decide +kernel)
private theorem row15407 : Covered 15407 15408 :=
  one (certified_pair (j:=15407) (d:=75) p3798749879 p3798750029 (by decide +kernel))
private theorem p2729 : Nat.Prime 2729 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (31, 1)]) (.cons p2 (.cons p11 (.cons p31 .nil))) (by decide +kernel)
private theorem p3799242847 : Nat.Prime 3799242847 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (7, 1), (29, 1), (127, 1), (2729, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 (.cons p127 (.cons p2729 .nil)))))) (by decide +kernel)
private theorem p1663 : Nat.Prime 1663 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (277, 1)]) (.cons p2 (.cons p3 (.cons p277 .nil))) (by decide +kernel)
private theorem p3121 : Nat.Prime 3121 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p3799243237 : Nat.Prime 3799243237 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (61, 1), (1663, 1), (3121, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p1663 (.cons p3121 .nil))))) (by decide +kernel)
private theorem row15408 : Covered 15408 15409 :=
  one (certified_pair (j:=15408) (d:=195) p3799242847 p3799243237 (by decide +kernel))
private theorem p6113 : Nat.Prime 6113 :=
  certified_prime (a:=3) (f:=[(2, 5), (191, 1)]) (.cons p2 (.cons p191 .nil)) (by decide +kernel)
private theorem p12227 : Nat.Prime 12227 :=
  certified_prime (a:=2) (f:=[(2, 1), (6113, 1)]) (.cons p2 (.cons p6113 .nil)) (by decide +kernel)
private theorem p155383 : Nat.Prime 155383 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (19, 1), (29, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p29 (.cons p47 .nil))))) (by decide +kernel)
private theorem p3799735883 : Nat.Prime 3799735883 :=
  certified_prime (a:=2) (f:=[(2, 1), (12227, 1), (155383, 1)]) (.cons p2 (.cons p12227 (.cons p155383 .nil))) (by decide +kernel)
private theorem p389 : Nat.Prime 389 :=
  certified_prime (a:=2) (f:=[(2, 2), (97, 1)]) (.cons p2 (.cons p97 .nil)) (by decide +kernel)
private theorem p1489 : Nat.Prime 1489 :=
  certified_prime (a:=14) (f:=[(2, 4), (3, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p122099 : Nat.Prime 122099 :=
  certified_prime (a:=2) (f:=[(2, 1), (41, 1), (1489, 1)]) (.cons p2 (.cons p41 (.cons p1489 .nil))) (by decide +kernel)
private theorem p244199 : Nat.Prime 244199 :=
  certified_prime (a:=7) (f:=[(2, 1), (122099, 1)]) (.cons p2 (.cons p122099 .nil)) (by decide +kernel)
private theorem p3799736441 : Nat.Prime 3799736441 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (389, 1), (244199, 1)]) (.cons p2 (.cons p5 (.cons p389 (.cons p244199 .nil)))) (by decide +kernel)
private theorem row15409 : Covered 15409 15410 :=
  one (certified_pair (j:=15409) (d:=279) p3799735883 p3799736441 (by decide +kernel))
private theorem p709 : Nat.Prime 709 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p59 .nil))) (by decide +kernel)
private theorem p997 : Nat.Prime 997 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p83 .nil))) (by decide +kernel)
private theorem p47857 : Nat.Prime 47857 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (997, 1)]) (.cons p2 (.cons p3 (.cons p997 .nil))) (by decide +kernel)
private theorem p3800228657 : Nat.Prime 3800228657 :=
  certified_prime (a:=5) (f:=[(2, 4), (7, 1), (709, 1), (47857, 1)]) (.cons p2 (.cons p7 (.cons p709 (.cons p47857 .nil)))) (by decide +kernel)
private theorem p18523 : Nat.Prime 18523 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (7, 3)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p74093 : Nat.Prime 74093 :=
  certified_prime (a:=2) (f:=[(2, 2), (18523, 1)]) (.cons p2 (.cons p18523 .nil)) (by decide +kernel)
private theorem p3800229971 : Nat.Prime 3800229971 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (23, 1), (223, 1), (74093, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p223 (.cons p74093 .nil))))) (by decide +kernel)
private theorem row15410 : Covered 15410 15411 :=
  one (certified_pair (j:=15410) (d:=657) p3800228657 p3800229971 (by decide +kernel))
private theorem p1607 : Nat.Prime 1607 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (73, 1)]) (.cons p2 (.cons p11 (.cons p73 .nil))) (by decide +kernel)
private theorem p7039 : Nat.Prime 7039 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (17, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p23 .nil)))) (by decide +kernel)
private theorem p3800722129 : Nat.Prime 3800722129 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (7, 1), (1607, 1), (7039, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1607 (.cons p7039 .nil))))) (by decide +kernel)
private theorem p373 : Nat.Prime 373 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p512503 : Nat.Prime 512503 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (229, 1), (373, 1)]) (.cons p2 (.cons p3 (.cons p229 (.cons p373 .nil)))) (by decide +kernel)
private theorem p6150037 : Nat.Prime 6150037 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (512503, 1)]) (.cons p2 (.cons p3 (.cons p512503 .nil))) (by decide +kernel)
private theorem p3800722867 : Nat.Prime 3800722867 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (103, 1), (6150037, 1)]) (.cons p2 (.cons p3 (.cons p103 (.cons p6150037 .nil)))) (by decide +kernel)
private theorem row15411 : Covered 15411 15412 :=
  one (certified_pair (j:=15411) (d:=369) p3800722129 p3800722867 (by decide +kernel))
private theorem p9539 : Nat.Prime 9539 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (251, 1)]) (.cons p2 (.cons p19 (.cons p251 .nil))) (by decide +kernel)
private theorem p49811 : Nat.Prime 49811 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (17, 1), (293, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p293 .nil)))) (by decide +kernel)
private theorem p99623 : Nat.Prime 99623 :=
  certified_prime (a:=5) (f:=[(2, 1), (49811, 1)]) (.cons p2 (.cons p49811 .nil)) (by decide +kernel)
private theorem p3801215189 : Nat.Prime 3801215189 :=
  certified_prime (a:=2) (f:=[(2, 2), (9539, 1), (99623, 1)]) (.cons p2 (.cons p9539 (.cons p99623 .nil))) (by decide +kernel)
private theorem p21341 : Nat.Prime 21341 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (97, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p97 .nil)))) (by decide +kernel)
private theorem p3801216239 : Nat.Prime 3801216239 :=
  certified_prime (a:=7) (f:=[(2, 1), (29, 1), (37, 1), (83, 1), (21341, 1)]) (.cons p2 (.cons p29 (.cons p37 (.cons p83 (.cons p21341 .nil))))) (by decide +kernel)
private theorem row15412 : Covered 15412 15413 :=
  one (certified_pair (j:=15412) (d:=525) p3801215189 p3801216239 (by decide +kernel))
private theorem p137983 : Nat.Prime 137983 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (13, 1), (29, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p29 (.cons p61 .nil))))) (by decide +kernel)
private theorem p3311593 : Nat.Prime 3311593 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (137983, 1)]) (.cons p2 (.cons p3 (.cons p137983 .nil))) (by decide +kernel)
private theorem p1900854383 : Nat.Prime 1900854383 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (41, 1), (3311593, 1)]) (.cons p2 (.cons p7 (.cons p41 (.cons p3311593 .nil)))) (by decide +kernel)
private theorem p3801708767 : Nat.Prime 3801708767 :=
  certified_prime (a:=5) (f:=[(2, 1), (1900854383, 1)]) (.cons p2 (.cons p1900854383 .nil)) (by decide +kernel)
private theorem p1601 : Nat.Prime 1601 :=
  certified_prime (a:=3) (f:=[(2, 6), (5, 2)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p3203 : Nat.Prime 3203 :=
  certified_prime (a:=2) (f:=[(2, 1), (1601, 1)]) (.cons p2 (.cons p1601 .nil)) (by decide +kernel)
private theorem p864811 : Nat.Prime 864811 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (5, 1), (3203, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p3203 .nil)))) (by decide +kernel)
private theorem p3801709157 : Nat.Prime 3801709157 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (157, 1), (864811, 1)]) (.cons p2 (.cons p7 (.cons p157 (.cons p864811 .nil)))) (by decide +kernel)
private theorem row15413 : Covered 15413 15414 :=
  one (certified_pair (j:=15413) (d:=195) p3801708767 p3801709157 (by decide +kernel))
private theorem p337 : Nat.Prime 337 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p5393 : Nat.Prime 5393 :=
  certified_prime (a:=3) (f:=[(2, 4), (337, 1)]) (.cons p2 (.cons p337 .nil)) (by decide +kernel)
private theorem p517729 : Nat.Prime 517729 :=
  certified_prime (a:=17) (f:=[(2, 5), (3, 1), (5393, 1)]) (.cons p2 (.cons p3 (.cons p5393 .nil))) (by decide +kernel)
private theorem p52808359 : Nat.Prime 52808359 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (517729, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p517729 .nil)))) (by decide +kernel)
private theorem p211233437 : Nat.Prime 211233437 :=
  certified_prime (a:=2) (f:=[(2, 2), (52808359, 1)]) (.cons p2 (.cons p52808359 .nil)) (by decide +kernel)
private theorem p3802201867 : Nat.Prime 3802201867 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (211233437, 1)]) (.cons p2 (.cons p3 (.cons p211233437 .nil))) (by decide +kernel)
private theorem p1223 : Nat.Prime 1223 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (47, 1)]) (.cons p2 (.cons p13 (.cons p47 .nil))) (by decide +kernel)
private theorem p31799 : Nat.Prime 31799 :=
  certified_prime (a:=11) (f:=[(2, 1), (13, 1), (1223, 1)]) (.cons p2 (.cons p13 (.cons p1223 .nil))) (by decide +kernel)
private theorem p63599 : Nat.Prime 63599 :=
  certified_prime (a:=7) (f:=[(2, 1), (31799, 1)]) (.cons p2 (.cons p31799 .nil)) (by decide +kernel)
private theorem p3802202617 : Nat.Prime 3802202617 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (47, 1), (53, 1), (63599, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p53 (.cons p63599 .nil))))) (by decide +kernel)
private theorem row15414 : Covered 15414 15415 :=
  one (certified_pair (j:=15414) (d:=375) p3802201867 p3802202617 (by decide +kernel))
private theorem p5941711 : Nat.Prime 5941711 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (107, 1), (617, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p107 (.cons p617 .nil))))) (by decide +kernel)
private theorem p237668441 : Nat.Prime 237668441 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (5941711, 1)]) (.cons p2 (.cons p5 (.cons p5941711 .nil))) (by decide +kernel)
private theorem p1901347529 : Nat.Prime 1901347529 :=
  certified_prime (a:=3) (f:=[(2, 3), (237668441, 1)]) (.cons p2 (.cons p237668441 .nil)) (by decide +kernel)
private theorem p3802695059 : Nat.Prime 3802695059 :=
  certified_prime (a:=2) (f:=[(2, 1), (1901347529, 1)]) (.cons p2 (.cons p1901347529 .nil)) (by decide +kernel)
private theorem p509 : Nat.Prime 509 :=
  certified_prime (a:=2) (f:=[(2, 2), (127, 1)]) (.cons p2 (.cons p127 .nil)) (by decide +kernel)
private theorem p1019 : Nat.Prime 1019 :=
  certified_prime (a:=2) (f:=[(2, 1), (509, 1)]) (.cons p2 (.cons p509 .nil)) (by decide +kernel)
private theorem p1303 : Nat.Prime 1303 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (7, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 .nil)))) (by decide +kernel)
private theorem p3802696049 : Nat.Prime 3802696049 :=
  certified_prime (a:=3) (f:=[(2, 4), (179, 1), (1019, 1), (1303, 1)]) (.cons p2 (.cons p179 (.cons p1019 (.cons p1303 .nil)))) (by decide +kernel)
private theorem row15415 : Covered 15415 15416 :=
  one (certified_pair (j:=15415) (d:=495) p3802695059 p3802696049 (by decide +kernel))
private theorem p2003 : Nat.Prime 2003 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p4007 : Nat.Prime 4007 :=
  certified_prime (a:=5) (f:=[(2, 1), (2003, 1)]) (.cons p2 (.cons p2003 .nil)) (by decide +kernel)
private theorem p950796989 : Nat.Prime 950796989 :=
  certified_prime (a:=2) (f:=[(2, 2), (137, 1), (433, 1), (4007, 1)]) (.cons p2 (.cons p137 (.cons p433 (.cons p4007 .nil)))) (by decide +kernel)
private theorem p1901593979 : Nat.Prime 1901593979 :=
  certified_prime (a:=2) (f:=[(2, 1), (950796989, 1)]) (.cons p2 (.cons p950796989 .nil)) (by decide +kernel)
private theorem p3803187959 : Nat.Prime 3803187959 :=
  certified_prime (a:=7) (f:=[(2, 1), (1901593979, 1)]) (.cons p2 (.cons p1901593979 .nil)) (by decide +kernel)
private theorem p1697 : Nat.Prime 1697 :=
  certified_prime (a:=3) (f:=[(2, 5), (53, 1)]) (.cons p2 (.cons p53 .nil)) (by decide +kernel)
private theorem p13577 : Nat.Prime 13577 :=
  certified_prime (a:=3) (f:=[(2, 3), (1697, 1)]) (.cons p2 (.cons p1697 .nil)) (by decide +kernel)
private theorem p6381191 : Nat.Prime 6381191 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (47, 1), (13577, 1)]) (.cons p2 (.cons p5 (.cons p47 (.cons p13577 .nil)))) (by decide +kernel)
private theorem p3803189837 : Nat.Prime 3803189837 :=
  certified_prime (a:=2) (f:=[(2, 2), (149, 1), (6381191, 1)]) (.cons p2 (.cons p149 (.cons p6381191 .nil))) (by decide +kernel)
private theorem row15416 : Covered 15416 15417 :=
  one (certified_pair (j:=15416) (d:=939) p3803187959 p3803189837 (by decide +kernel))
private theorem p79 : Nat.Prime 79 := by norm_num
private theorem p2213 : Nat.Prime 2213 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (79, 1)]) (.cons p2 (.cons p7 (.cons p79 .nil))) (by decide +kernel)
private theorem p3803682271 : Nat.Prime 3803682271 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (23, 1), (47, 1), (53, 1), (2213, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p47 (.cons p53 (.cons p2213 .nil))))))) (by decide +kernel)
private theorem p541 : Nat.Prime 541 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p3803682277 : Nat.Prime 3803682277 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (19, 2), (541, 2)]) (.cons p2 (.cons p3 (.cons p19 (.cons p541 .nil)))) (by decide +kernel)
private theorem row15417 : Covered 15417 15418 :=
  one (certified_pair (j:=15417) (d:=3) p3803682271 p3803682277 (by decide +kernel))
private theorem p751 : Nat.Prime 751 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 3)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p3804175481 : Nat.Prime 3804175481 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (7, 1), (79, 1), (229, 1), (751, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p79 (.cons p229 (.cons p751 .nil)))))) (by decide +kernel)
private theorem p19081 : Nat.Prime 19081 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 2), (5, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p53 .nil)))) (by decide +kernel)
private theorem p114487 : Nat.Prime 114487 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (19081, 1)]) (.cons p2 (.cons p3 (.cons p19081 .nil))) (by decide +kernel)
private theorem p2060767 : Nat.Prime 2060767 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (114487, 1)]) (.cons p2 (.cons p3 (.cons p114487 .nil))) (by decide +kernel)
private theorem p3804175883 : Nat.Prime 3804175883 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (71, 1), (2060767, 1)]) (.cons p2 (.cons p13 (.cons p71 (.cons p2060767 .nil)))) (by decide +kernel)
private theorem row15418 : Covered 15418 15419 :=
  one (certified_pair (j:=15418) (d:=201) p3804175481 p3804175883 (by decide +kernel))
private theorem p2393 : Nat.Prime 2393 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (23, 1)]) (.cons p2 (.cons p13 (.cons p23 .nil))) (by decide +kernel)
private theorem p1409 : Nat.Prime 1409 :=
  certified_prime (a:=3) (f:=[(2, 7), (11, 1)]) (.cons p2 (.cons p11 .nil)) (by decide +kernel)
private theorem p2819 : Nat.Prime 2819 :=
  certified_prime (a:=2) (f:=[(2, 1), (1409, 1)]) (.cons p2 (.cons p1409 .nil)) (by decide +kernel)
private theorem p40475203 : Nat.Prime 40475203 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (2393, 1), (2819, 1)]) (.cons p2 (.cons p3 (.cons p2393 (.cons p2819 .nil)))) (by decide +kernel)
private theorem p3804669083 : Nat.Prime 3804669083 :=
  certified_prime (a:=2) (f:=[(2, 1), (47, 1), (40475203, 1)]) (.cons p2 (.cons p47 (.cons p40475203 .nil))) (by decide +kernel)
private theorem p257 : Nat.Prime 257 :=
  certified_prime (a:=3) (f:=[(2, 8)]) (.cons p2 .nil) (by decide +kernel)
private theorem p367 : Nat.Prime 367 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p61 .nil))) (by decide +kernel)
private theorem p2203 : Nat.Prime 2203 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (367, 1)]) (.cons p2 (.cons p3 (.cons p367 .nil))) (by decide +kernel)
private theorem p95116729 : Nat.Prime 95116729 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (7, 1), (257, 1), (2203, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p257 (.cons p2203 .nil))))) (by decide +kernel)
private theorem p3804669161 : Nat.Prime 3804669161 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (95116729, 1)]) (.cons p2 (.cons p5 (.cons p95116729 .nil))) (by decide +kernel)
private theorem row15419 : Covered 15419 15420 :=
  one (certified_pair (j:=15419) (d:=39) p3804669083 p3804669161 (by decide +kernel))
private theorem p467 : Nat.Prime 467 :=
  certified_prime (a:=2) (f:=[(2, 1), (233, 1)]) (.cons p2 (.cons p233 .nil)) (by decide +kernel)
private theorem p643 : Nat.Prime 643 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p107 .nil))) (by decide +kernel)
private theorem p3603373 : Nat.Prime 3603373 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (467, 1), (643, 1)]) (.cons p2 (.cons p3 (.cons p467 (.cons p643 .nil)))) (by decide +kernel)
private theorem p79274207 : Nat.Prime 79274207 :=
  certified_prime (a:=10) (f:=[(2, 1), (11, 1), (3603373, 1)]) (.cons p2 (.cons p11 (.cons p3603373 .nil))) (by decide +kernel)
private theorem p3805161937 : Nat.Prime 3805161937 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (79274207, 1)]) (.cons p2 (.cons p3 (.cons p79274207 .nil))) (by decide +kernel)
private theorem p1031 : Nat.Prime 1031 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (103, 1)]) (.cons p2 (.cons p5 (.cons p103 .nil))) (by decide +kernel)
private theorem p3805163251 : Nat.Prime 3805163251 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 3), (7, 1), (19, 1), (37, 1), (1031, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p19 (.cons p37 (.cons p1031 .nil))))))) (by decide +kernel)
private theorem row15420 : Covered 15420 15421 :=
  one (certified_pair (j:=15420) (d:=657) p3805161937 p3805163251 (by decide +kernel))
private theorem p971 : Nat.Prime 971 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (97, 1)]) (.cons p2 (.cons p5 (.cons p97 .nil))) (by decide +kernel)
private theorem p57637 : Nat.Prime 57637 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (1601, 1)]) (.cons p2 (.cons p3 (.cons p1601 .nil))) (by decide +kernel)
private theorem p3805655837 : Nat.Prime 3805655837 :=
  certified_prime (a:=3) (f:=[(2, 2), (17, 1), (971, 1), (57637, 1)]) (.cons p2 (.cons p17 (.cons p971 (.cons p57637 .nil)))) (by decide +kernel)
private theorem p1386901 : Nat.Prime 1386901 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 2), (23, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p67 .nil))))) (by decide +kernel)
private theorem p271832597 : Nat.Prime 271832597 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 2), (1386901, 1)]) (.cons p2 (.cons p7 (.cons p1386901 .nil))) (by decide +kernel)
private theorem p3805656359 : Nat.Prime 3805656359 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (271832597, 1)]) (.cons p2 (.cons p7 (.cons p271832597 .nil))) (by decide +kernel)
private theorem row15421 : Covered 15421 15422 :=
  one (certified_pair (j:=15421) (d:=261) p3805655837 p3805656359 (by decide +kernel))
private theorem p2939 : Nat.Prime 2939 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (113, 1)]) (.cons p2 (.cons p13 (.cons p113 .nil))) (by decide +kernel)
private theorem p141073 : Nat.Prime 141073 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (2939, 1)]) (.cons p2 (.cons p3 (.cons p2939 .nil))) (by decide +kernel)
private theorem p3806149541 : Nat.Prime 3806149541 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (19, 1), (71, 1), (141073, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p71 (.cons p141073 .nil))))) (by decide +kernel)
private theorem p8681 : Nat.Prime 8681 :=
  certified_prime (a:=15) (f:=[(2, 3), (5, 1), (7, 1), (31, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p31 .nil)))) (by decide +kernel)
private theorem p219223 : Nat.Prime 219223 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (19, 1), (641, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p641 .nil)))) (by decide +kernel)
private theorem p3806149727 : Nat.Prime 3806149727 :=
  certified_prime (a:=5) (f:=[(2, 1), (8681, 1), (219223, 1)]) (.cons p2 (.cons p8681 (.cons p219223 .nil))) (by decide +kernel)
private theorem row15422 : Covered 15422 15423 :=
  one (certified_pair (j:=15422) (d:=93) p3806149541 p3806149727 (by decide +kernel))
private theorem p1489297 : Nat.Prime 1489297 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (19, 1), (23, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p23 (.cons p71 .nil))))) (by decide +kernel)
private theorem p3806643133 : Nat.Prime 3806643133 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (71, 1), (1489297, 1)]) (.cons p2 (.cons p3 (.cons p71 (.cons p1489297 .nil)))) (by decide +kernel)
private theorem p2441 : Nat.Prime 2441 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (61, 1)]) (.cons p2 (.cons p5 (.cons p61 .nil))) (by decide +kernel)
private theorem p2699747 : Nat.Prime 2699747 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (79, 1), (2441, 1)]) (.cons p2 (.cons p7 (.cons p79 (.cons p2441 .nil)))) (by decide +kernel)
private theorem p3806643271 : Nat.Prime 3806643271 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (47, 1), (2699747, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p47 (.cons p2699747 .nil))))) (by decide +kernel)
private theorem row15423 : Covered 15423 15424 :=
  one (certified_pair (j:=15423) (d:=69) p3806643133 p3806643271 (by decide +kernel))
private theorem p431 : Nat.Prime 431 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p43 .nil))) (by decide +kernel)
private theorem p863 : Nat.Prime 863 :=
  certified_prime (a:=5) (f:=[(2, 1), (431, 1)]) (.cons p2 (.cons p431 .nil)) (by decide +kernel)
private theorem p3807136583 : Nat.Prime 3807136583 :=
  certified_prime (a:=5) (f:=[(2, 1), (47, 1), (71, 1), (661, 1), (863, 1)]) (.cons p2 (.cons p47 (.cons p71 (.cons p661 (.cons p863 .nil))))) (by decide +kernel)
private theorem p967 : Nat.Prime 967 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 .nil)))) (by decide +kernel)
private theorem p196853 : Nat.Prime 196853 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (1697, 1)]) (.cons p2 (.cons p29 (.cons p1697 .nil))) (by decide +kernel)
private theorem p3807137021 : Nat.Prime 3807137021 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (967, 1), (196853, 1)]) (.cons p2 (.cons p5 (.cons p967 (.cons p196853 .nil)))) (by decide +kernel)
private theorem row15424 : Covered 15424 15425 :=
  one (certified_pair (j:=15424) (d:=219) p3807136583 p3807137021 (by decide +kernel))
private theorem p4177 : Nat.Prime 4177 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p350869 : Nat.Prime 350869 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (4177, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p4177 .nil)))) (by decide +kernel)
private theorem p3807630389 : Nat.Prime 3807630389 :=
  certified_prime (a:=2) (f:=[(2, 2), (2713, 1), (350869, 1)]) (.cons p2 (.cons p2713 (.cons p350869 .nil))) (by decide +kernel)
private theorem p499 : Nat.Prime 499 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p83 .nil))) (by decide +kernel)
private theorem p1069 : Nat.Prime 1069 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p89 .nil))) (by decide +kernel)
private theorem p3807630479 : Nat.Prime 3807630479 :=
  certified_prime (a:=7) (f:=[(2, 1), (43, 1), (83, 1), (499, 1), (1069, 1)]) (.cons p2 (.cons p43 (.cons p83 (.cons p499 (.cons p1069 .nil))))) (by decide +kernel)
private theorem row15425 : Covered 15425 15426 :=
  one (certified_pair (j:=15425) (d:=45) p3807630389 p3807630479 (by decide +kernel))
private theorem p101323 : Nat.Prime 101323 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (13, 1), (433, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p433 .nil)))) (by decide +kernel)
private theorem p3808123633 : Nat.Prime 3808123633 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 4), (29, 1), (101323, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p101323 .nil)))) (by decide +kernel)
private theorem p3808124563 : Nat.Prime 3808124563 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (409, 1), (141073, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p409 (.cons p141073 .nil))))) (by decide +kernel)
private theorem row15426 : Covered 15426 15427 :=
  one (certified_pair (j:=15426) (d:=465) p3808123633 p3808124563 (by decide +kernel))
private theorem p5059 : Nat.Prime 5059 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (281, 1)]) (.cons p2 (.cons p3 (.cons p281 .nil))) (by decide +kernel)
private theorem p190430879 : Nat.Prime 190430879 :=
  certified_prime (a:=7) (f:=[(2, 1), (11, 1), (29, 1), (59, 1), (5059, 1)]) (.cons p2 (.cons p11 (.cons p29 (.cons p59 (.cons p5059 .nil))))) (by decide +kernel)
private theorem p3808617581 : Nat.Prime 3808617581 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (190430879, 1)]) (.cons p2 (.cons p5 (.cons p190430879 .nil))) (by decide +kernel)
private theorem p1051 : Nat.Prime 1051 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p647 : Nat.Prime 647 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (19, 1)]) (.cons p2 (.cons p17 (.cons p19 .nil))) (by decide +kernel)
private theorem p9059 : Nat.Prime 9059 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (647, 1)]) (.cons p2 (.cons p7 (.cons p647 .nil))) (by decide +kernel)
private theorem p18119 : Nat.Prime 18119 :=
  certified_prime (a:=17) (f:=[(2, 1), (9059, 1)]) (.cons p2 (.cons p9059 .nil)) (by decide +kernel)
private theorem p905951 : Nat.Prime 905951 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 2), (18119, 1)]) (.cons p2 (.cons p5 (.cons p18119 .nil))) (by decide +kernel)
private theorem p1904309003 : Nat.Prime 1904309003 :=
  certified_prime (a:=2) (f:=[(2, 1), (1051, 1), (905951, 1)]) (.cons p2 (.cons p1051 (.cons p905951 .nil))) (by decide +kernel)
private theorem p3808618007 : Nat.Prime 3808618007 :=
  certified_prime (a:=5) (f:=[(2, 1), (1904309003, 1)]) (.cons p2 (.cons p1904309003 .nil)) (by decide +kernel)
private theorem row15427 : Covered 15427 15428 :=
  one (certified_pair (j:=15427) (d:=213) p3808617581 p3808618007 (by decide +kernel))
private theorem p313 : Nat.Prime 313 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p587 : Nat.Prime 587 :=
  certified_prime (a:=2) (f:=[(2, 1), (293, 1)]) (.cons p2 (.cons p293 .nil)) (by decide +kernel)
private theorem p3809111093 : Nat.Prime 3809111093 :=
  certified_prime (a:=2) (f:=[(2, 2), (71, 1), (73, 1), (313, 1), (587, 1)]) (.cons p2 (.cons p71 (.cons p73 (.cons p313 (.cons p587 .nil))))) (by decide +kernel)
private theorem p1657 : Nat.Prime 1657 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p10883177 : Nat.Prime 10883177 :=
  certified_prime (a:=3) (f:=[(2, 3), (821, 1), (1657, 1)]) (.cons p2 (.cons p821 (.cons p1657 .nil))) (by decide +kernel)
private theorem p3809111951 : Nat.Prime 3809111951 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (7, 1), (10883177, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p10883177 .nil)))) (by decide +kernel)
private theorem row15428 : Covered 15428 15429 :=
  one (certified_pair (j:=15428) (d:=429) p3809111093 p3809111951 (by decide +kernel))
private theorem p571 : Nat.Prime 571 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p1356697 : Nat.Prime 1356697 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (11, 1), (571, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p571 .nil)))) (by decide +kernel)
private theorem p634934197 : Nat.Prime 634934197 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (13, 1), (1356697, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p1356697 .nil)))) (by decide +kernel)
private theorem p3809605183 : Nat.Prime 3809605183 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (634934197, 1)]) (.cons p2 (.cons p3 (.cons p634934197 .nil))) (by decide +kernel)
private theorem p1061 : Nat.Prime 1061 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (53, 1)]) (.cons p2 (.cons p5 (.cons p53 .nil))) (by decide +kernel)
private theorem p3809605381 : Nat.Prime 3809605381 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (83, 1), (103, 1), (1061, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p83 (.cons p103 (.cons p1061 .nil))))))) (by decide +kernel)
private theorem row15429 : Covered 15429 15430 :=
  one (certified_pair (j:=15429) (d:=99) p3809605183 p3809605381 (by decide +kernel))
private theorem p347 : Nat.Prime 347 :=
  certified_prime (a:=2) (f:=[(2, 1), (173, 1)]) (.cons p2 (.cons p173 .nil)) (by decide +kernel)
private theorem p2399 : Nat.Prime 2399 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 1), (109, 1)]) (.cons p2 (.cons p11 (.cons p109 .nil))) (by decide +kernel)
private theorem p4799 : Nat.Prime 4799 :=
  certified_prime (a:=7) (f:=[(2, 1), (2399, 1)]) (.cons p2 (.cons p2399 .nil)) (by decide +kernel)
private theorem p36635567 : Nat.Prime 36635567 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (347, 1), (4799, 1)]) (.cons p2 (.cons p11 (.cons p347 (.cons p4799 .nil)))) (by decide +kernel)
private theorem p3810098969 : Nat.Prime 3810098969 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (36635567, 1)]) (.cons p2 (.cons p13 (.cons p36635567 .nil))) (by decide +kernel)
private theorem p329993 : Nat.Prime 329993 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (19, 1), (167, 1)]) (.cons p2 (.cons p13 (.cons p19 (.cons p167 .nil)))) (by decide +kernel)
private theorem p3810099179 : Nat.Prime 3810099179 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (251, 1), (329993, 1)]) (.cons p2 (.cons p23 (.cons p251 (.cons p329993 .nil)))) (by decide +kernel)
private theorem row15430 : Covered 15430 15431 :=
  one (certified_pair (j:=15430) (d:=105) p3810098969 p3810099179 (by decide +kernel))
private theorem p5171 : Nat.Prime 5171 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (47, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p47 .nil)))) (by decide +kernel)
private theorem p10837 : Nat.Prime 10837 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (7, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p43 .nil)))) (by decide +kernel)
private theorem p3810592637 : Nat.Prime 3810592637 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (5171, 1), (10837, 1)]) (.cons p2 (.cons p17 (.cons p5171 (.cons p10837 .nil)))) (by decide +kernel)
private theorem p227 : Nat.Prime 227 :=
  certified_prime (a:=2) (f:=[(2, 1), (113, 1)]) (.cons p2 (.cons p113 .nil)) (by decide +kernel)
private theorem p3810593159 : Nat.Prime 3810593159 :=
  certified_prime (a:=7) (f:=[(2, 1), (157, 1), (193, 1), (227, 1), (277, 1)]) (.cons p2 (.cons p157 (.cons p193 (.cons p227 (.cons p277 .nil))))) (by decide +kernel)
private theorem row15431 : Covered 15431 15432 :=
  one (certified_pair (j:=15431) (d:=261) p3810592637 p3810593159 (by decide +kernel))
private theorem p1063 : Nat.Prime 1063 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (59, 1)]) (.cons p2 (.cons p3 (.cons p59 .nil))) (by decide +kernel)
private theorem p2415137 : Nat.Prime 2415137 :=
  certified_prime (a:=3) (f:=[(2, 5), (71, 1), (1063, 1)]) (.cons p2 (.cons p71 (.cons p1063 .nil))) (by decide +kernel)
private theorem p3811086187 : Nat.Prime 3811086187 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (263, 1), (2415137, 1)]) (.cons p2 (.cons p3 (.cons p263 (.cons p2415137 .nil)))) (by decide +kernel)
private theorem p8849 : Nat.Prime 8849 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (79, 1)]) (.cons p2 (.cons p7 (.cons p79 .nil))) (by decide +kernel)
private theorem p3811087321 : Nat.Prime 3811087321 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (37, 1), (97, 1), (8849, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 (.cons p97 (.cons p8849 .nil)))))) (by decide +kernel)
private theorem row15432 : Covered 15432 15433 :=
  one (certified_pair (j:=15432) (d:=567) p3811086187 p3811087321 (by decide +kernel))
private theorem p1559 : Nat.Prime 1559 :=
  certified_prime (a:=19) (f:=[(2, 1), (19, 1), (41, 1)]) (.cons p2 (.cons p19 (.cons p41 .nil))) (by decide +kernel)
private theorem p305611 : Nat.Prime 305611 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (61, 1), (167, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p61 (.cons p167 .nil))))) (by decide +kernel)
private theorem p3811580393 : Nat.Prime 3811580393 :=
  certified_prime (a:=3) (f:=[(2, 3), (1559, 1), (305611, 1)]) (.cons p2 (.cons p1559 (.cons p305611 .nil))) (by decide +kernel)
private theorem p599 : Nat.Prime 599 :=
  certified_prime (a:=7) (f:=[(2, 1), (13, 1), (23, 1)]) (.cons p2 (.cons p13 (.cons p23 .nil))) (by decide +kernel)
private theorem p2039 : Nat.Prime 2039 :=
  certified_prime (a:=7) (f:=[(2, 1), (1019, 1)]) (.cons p2 (.cons p1019 .nil)) (by decide +kernel)
private theorem p4079 : Nat.Prime 4079 :=
  certified_prime (a:=11) (f:=[(2, 1), (2039, 1)]) (.cons p2 (.cons p2039 .nil)) (by decide +kernel)
private theorem p29319853 : Nat.Prime 29319853 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (599, 1), (4079, 1)]) (.cons p2 (.cons p3 (.cons p599 (.cons p4079 .nil)))) (by decide +kernel)
private theorem p3811580891 : Nat.Prime 3811580891 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (13, 1), (29319853, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p29319853 .nil)))) (by decide +kernel)
private theorem row15433 : Covered 15433 15434 :=
  one (certified_pair (j:=15433) (d:=249) p3811580393 p3811580891 (by decide +kernel))
private theorem p22147 : Nat.Prime 22147 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (3691, 1)]) (.cons p2 (.cons p3 (.cons p3691 .nil))) (by decide +kernel)
private theorem p3812074523 : Nat.Prime 3812074523 :=
  certified_prime (a:=2) (f:=[(2, 1), (89, 1), (967, 1), (22147, 1)]) (.cons p2 (.cons p89 (.cons p967 (.cons p22147 .nil)))) (by decide +kernel)
private theorem p261101 : Nat.Prime 261101 :=
  certified_prime (a:=10) (f:=[(2, 2), (5, 2), (7, 1), (373, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p373 .nil)))) (by decide +kernel)
private theorem p3812074601 : Nat.Prime 3812074601 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (73, 1), (261101, 1)]) (.cons p2 (.cons p5 (.cons p73 (.cons p261101 .nil)))) (by decide +kernel)
private theorem row15434 : Covered 15434 15435 :=
  one (certified_pair (j:=15434) (d:=39) p3812074523 p3812074601 (by decide +kernel))
private theorem p1901 : Nat.Prime 1901 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (19, 1)]) (.cons p2 (.cons p5 (.cons p19 .nil))) (by decide +kernel)
private theorem p3803 : Nat.Prime 3803 :=
  certified_prime (a:=2) (f:=[(2, 1), (1901, 1)]) (.cons p2 (.cons p1901 .nil)) (by decide +kernel)
private theorem p4397 : Nat.Prime 4397 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (157, 1)]) (.cons p2 (.cons p7 (.cons p157 .nil))) (by decide +kernel)
private theorem p3812568349 : Nat.Prime 3812568349 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (19, 1), (3803, 1), (4397, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p3803 (.cons p4397 .nil))))) (by decide +kernel)
private theorem p12049 : Nat.Prime 12049 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 1), (251, 1)]) (.cons p2 (.cons p3 (.cons p251 .nil))) (by decide +kernel)
private theorem p17579 : Nat.Prime 17579 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (17, 1), (47, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p47 .nil)))) (by decide +kernel)
private theorem p3812568679 : Nat.Prime 3812568679 :=
  certified_prime (a:=17) (f:=[(2, 1), (3, 2), (12049, 1), (17579, 1)]) (.cons p2 (.cons p3 (.cons p12049 (.cons p17579 .nil)))) (by decide +kernel)
private theorem row15435 : Covered 15435 15436 :=
  one (certified_pair (j:=15435) (d:=165) p3812568349 p3812568679 (by decide +kernel))
private theorem p811 : Nat.Prime 811 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p653 : Nat.Prime 653 :=
  certified_prime (a:=2) (f:=[(2, 2), (163, 1)]) (.cons p2 (.cons p163 .nil)) (by decide +kernel)
private theorem p58771 : Nat.Prime 58771 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 2), (5, 1), (653, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p653 .nil)))) (by decide +kernel)
private theorem p476632811 : Nat.Prime 476632811 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (811, 1), (58771, 1)]) (.cons p2 (.cons p5 (.cons p811 (.cons p58771 .nil)))) (by decide +kernel)
private theorem p3813062489 : Nat.Prime 3813062489 :=
  certified_prime (a:=3) (f:=[(2, 3), (476632811, 1)]) (.cons p2 (.cons p476632811 .nil)) (by decide +kernel)
private theorem p197 : Nat.Prime 197 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p18913 : Nat.Prime 18913 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (197, 1)]) (.cons p2 (.cons p3 (.cons p197 .nil))) (by decide +kernel)
private theorem p75653 : Nat.Prime 75653 :=
  certified_prime (a:=2) (f:=[(2, 2), (18913, 1)]) (.cons p2 (.cons p18913 .nil)) (by decide +kernel)
private theorem p3813062507 : Nat.Prime 3813062507 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (29, 1), (79, 1), (75653, 1)]) (.cons p2 (.cons p11 (.cons p29 (.cons p79 (.cons p75653 .nil))))) (by decide +kernel)
private theorem row15436 : Covered 15436 15437 :=
  one (certified_pair (j:=15436) (d:=9) p3813062489 p3813062507 (by decide +kernel))
private theorem p283 : Nat.Prime 283 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p18679 : Nat.Prime 18679 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (11, 1), (283, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p283 .nil)))) (by decide +kernel)
private theorem p74717 : Nat.Prime 74717 :=
  certified_prime (a:=2) (f:=[(2, 2), (18679, 1)]) (.cons p2 (.cons p18679 .nil)) (by decide +kernel)
private theorem p476694461 : Nat.Prime 476694461 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (29, 1), (74717, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p29 (.cons p74717 .nil))))) (by decide +kernel)
private theorem p3813555689 : Nat.Prime 3813555689 :=
  certified_prime (a:=3) (f:=[(2, 3), (476694461, 1)]) (.cons p2 (.cons p476694461 .nil)) (by decide +kernel)
private theorem p15641 : Nat.Prime 15641 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (17, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p23 .nil)))) (by decide +kernel)
private theorem p1693 : Nat.Prime 1693 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p10159 : Nat.Prime 10159 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1693, 1)]) (.cons p2 (.cons p3 (.cons p1693 .nil))) (by decide +kernel)
private theorem p121909 : Nat.Prime 121909 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (10159, 1)]) (.cons p2 (.cons p3 (.cons p10159 .nil))) (by decide +kernel)
private theorem p3813557339 : Nat.Prime 3813557339 :=
  certified_prime (a:=2) (f:=[(2, 1), (15641, 1), (121909, 1)]) (.cons p2 (.cons p15641 (.cons p121909 .nil))) (by decide +kernel)
private theorem row15437 : Covered 15437 15438 :=
  one (certified_pair (j:=15437) (d:=825) p3813555689 p3813557339 (by decide +kernel))
private theorem p883 : Nat.Prime 883 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 2)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p3533 : Nat.Prime 3533 :=
  certified_prime (a:=2) (f:=[(2, 2), (883, 1)]) (.cons p2 (.cons p883 .nil)) (by decide +kernel)
private theorem p3814050151 : Nat.Prime 3814050151 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 2), (2399, 1), (3533, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2399 (.cons p3533 .nil))))) (by decide +kernel)
private theorem p2089 : Nat.Prime 2089 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p777109 : Nat.Prime 777109 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (31, 1), (2089, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p2089 .nil)))) (by decide +kernel)
private theorem p3814050973 : Nat.Prime 3814050973 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (409, 1), (777109, 1)]) (.cons p2 (.cons p3 (.cons p409 (.cons p777109 .nil)))) (by decide +kernel)
private theorem row15438 : Covered 15438 15439 :=
  one (certified_pair (j:=15438) (d:=411) p3814050151 p3814050973 (by decide +kernel))
private theorem p269 : Nat.Prime 269 :=
  certified_prime (a:=2) (f:=[(2, 2), (67, 1)]) (.cons p2 (.cons p67 .nil)) (by decide +kernel)
private theorem p61333 : Nat.Prime 61333 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (19, 1), (269, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p269 .nil)))) (by decide +kernel)
private theorem p3814544603 : Nat.Prime 3814544603 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 2), (257, 1), (61333, 1)]) (.cons p2 (.cons p11 (.cons p257 (.cons p61333 .nil)))) (by decide +kernel)
private theorem p1009 : Nat.Prime 1009 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p94513 : Nat.Prime 94513 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (11, 1), (179, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p179 .nil)))) (by decide +kernel)
private theorem p3814544681 : Nat.Prime 3814544681 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (1009, 1), (94513, 1)]) (.cons p2 (.cons p5 (.cons p1009 (.cons p94513 .nil)))) (by decide +kernel)
private theorem row15439 : Covered 15439 15440 :=
  one (certified_pair (j:=15439) (d:=39) p3814544603 p3814544681 (by decide +kernel))
private theorem p3319 : Nat.Prime 3319 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (7, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p79 .nil)))) (by decide +kernel)
private theorem p4289 : Nat.Prime 4289 :=
  certified_prime (a:=3) (f:=[(2, 6), (67, 1)]) (.cons p2 (.cons p67 .nil)) (by decide +kernel)
private theorem p574727 : Nat.Prime 574727 :=
  certified_prime (a:=5) (f:=[(2, 1), (67, 1), (4289, 1)]) (.cons p2 (.cons p67 (.cons p4289 .nil))) (by decide +kernel)
private theorem p3815037827 : Nat.Prime 3815037827 :=
  certified_prime (a:=2) (f:=[(2, 1), (3319, 1), (574727, 1)]) (.cons p2 (.cons p3319 (.cons p574727 .nil))) (by decide +kernel)
private theorem p11921999 : Nat.Prime 11921999 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 1), (17, 1), (127, 1), (251, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p127 (.cons p251 .nil))))) (by decide +kernel)
private theorem p3815039681 : Nat.Prime 3815039681 :=
  certified_prime (a:=3) (f:=[(2, 6), (5, 1), (11921999, 1)]) (.cons p2 (.cons p5 (.cons p11921999 .nil))) (by decide +kernel)
private theorem row15440 : Covered 15440 15441 :=
  one (certified_pair (j:=15440) (d:=927) p3815037827 p3815039681 (by decide +kernel))
private theorem p246577 : Nat.Prime 246577 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (11, 1), (467, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p467 .nil)))) (by decide +kernel)
private theorem p3815532499 : Nat.Prime 3815532499 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (2579, 1), (246577, 1)]) (.cons p2 (.cons p3 (.cons p2579 (.cons p246577 .nil)))) (by decide +kernel)
private theorem p2803 : Nat.Prime 2803 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (467, 1)]) (.cons p2 (.cons p3 (.cons p467 .nil))) (by decide +kernel)
private theorem p3815533297 : Nat.Prime 3815533297 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 3), (23, 1), (137, 1), (2803, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p137 (.cons p2803 .nil))))) (by decide +kernel)
private theorem row15441 : Covered 15441 15442 :=
  one (certified_pair (j:=15441) (d:=399) p3815532499 p3815533297 (by decide +kernel))
private theorem p2287 : Nat.Prime 2287 :=
  certified_prime (a:=19) (f:=[(2, 1), (3, 2), (127, 1)]) (.cons p2 (.cons p3 (.cons p127 .nil))) (by decide +kernel)
private theorem p22871 : Nat.Prime 22871 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (2287, 1)]) (.cons p2 (.cons p5 (.cons p2287 .nil))) (by decide +kernel)
private theorem p3816026351 : Nat.Prime 3816026351 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (47, 1), (71, 1), (22871, 1)]) (.cons p2 (.cons p5 (.cons p47 (.cons p71 (.cons p22871 .nil))))) (by decide +kernel)
private theorem p593 : Nat.Prime 593 :=
  certified_prime (a:=3) (f:=[(2, 4), (37, 1)]) (.cons p2 (.cons p37 .nil)) (by decide +kernel)
private theorem p1187 : Nat.Prime 1187 :=
  certified_prime (a:=2) (f:=[(2, 1), (593, 1)]) (.cons p2 (.cons p593 .nil)) (by decide +kernel)
private theorem p1481377 : Nat.Prime 1481377 :=
  certified_prime (a:=10) (f:=[(2, 5), (3, 1), (13, 1), (1187, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p1187 .nil)))) (by decide +kernel)
private theorem p5925509 : Nat.Prime 5925509 :=
  certified_prime (a:=2) (f:=[(2, 2), (1481377, 1)]) (.cons p2 (.cons p1481377 .nil)) (by decide +kernel)
private theorem p3816027797 : Nat.Prime 3816027797 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (23, 1), (5925509, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p5925509 .nil)))) (by decide +kernel)
private theorem row15442 : Covered 15442 15443 :=
  one (certified_pair (j:=15442) (d:=723) p3816026351 p3816027797 (by decide +kernel))
private theorem p1885633 : Nat.Prime 1885633 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1), (7, 1), (23, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 (.cons p61 .nil))))) (by decide +kernel)
private theorem p86739119 : Nat.Prime 86739119 :=
  certified_prime (a:=11) (f:=[(2, 1), (23, 1), (1885633, 1)]) (.cons p2 (.cons p23 (.cons p1885633 .nil))) (by decide +kernel)
private theorem p3816521237 : Nat.Prime 3816521237 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (86739119, 1)]) (.cons p2 (.cons p11 (.cons p86739119 .nil))) (by decide +kernel)
private theorem p47933 : Nat.Prime 47933 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 1), (521, 1)]) (.cons p2 (.cons p23 (.cons p521 .nil))) (by decide +kernel)
private theorem p3816521327 : Nat.Prime 3816521327 :=
  certified_prime (a:=5) (f:=[(2, 1), (41, 1), (971, 1), (47933, 1)]) (.cons p2 (.cons p41 (.cons p971 (.cons p47933 .nil)))) (by decide +kernel)
private theorem row15443 : Covered 15443 15444 :=
  one (certified_pair (j:=15443) (d:=45) p3816521237 p3816521327 (by decide +kernel))
private theorem p247633 : Nat.Prime 247633 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (7, 1), (11, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p67 .nil))))) (by decide +kernel)
private theorem p3817015063 : Nat.Prime 3817015063 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (367, 1), (247633, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p367 (.cons p247633 .nil))))) (by decide +kernel)
private theorem p2153 : Nat.Prime 2153 :=
  certified_prime (a:=3) (f:=[(2, 3), (269, 1)]) (.cons p2 (.cons p269 .nil)) (by decide +kernel)
private theorem p714797 : Nat.Prime 714797 :=
  certified_prime (a:=2) (f:=[(2, 2), (83, 1), (2153, 1)]) (.cons p2 (.cons p83 (.cons p2153 .nil))) (by decide +kernel)
private theorem p3817015981 : Nat.Prime 3817015981 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (89, 1), (714797, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p89 (.cons p714797 .nil))))) (by decide +kernel)
private theorem row15444 : Covered 15444 15445 :=
  one (certified_pair (j:=15444) (d:=459) p3817015063 p3817015981 (by decide +kernel))
private theorem p3547871 : Nat.Prime 3547871 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (19, 1), (71, 1), (263, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p71 (.cons p263 .nil))))) (by decide +kernel)
private theorem p3817509197 : Nat.Prime 3817509197 :=
  certified_prime (a:=2) (f:=[(2, 2), (269, 1), (3547871, 1)]) (.cons p2 (.cons p269 (.cons p3547871 .nil))) (by decide +kernel)
private theorem p991 : Nat.Prime 991 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p21401 : Nat.Prime 21401 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (107, 1)]) (.cons p2 (.cons p5 (.cons p107 .nil))) (by decide +kernel)
private theorem p381751039 : Nat.Prime 381751039 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (991, 1), (21401, 1)]) (.cons p2 (.cons p3 (.cons p991 (.cons p21401 .nil)))) (by decide +kernel)
private theorem p3817510391 : Nat.Prime 3817510391 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (381751039, 1)]) (.cons p2 (.cons p5 (.cons p381751039 .nil))) (by decide +kernel)
private theorem row15445 : Covered 15445 15446 :=
  one (certified_pair (j:=15445) (d:=597) p3817509197 p3817510391 (by decide +kernel))
private theorem p2297 : Nat.Prime 2297 :=
  certified_prime (a:=5) (f:=[(2, 3), (7, 1), (41, 1)]) (.cons p2 (.cons p7 (.cons p41 .nil))) (by decide +kernel)
private theorem p59723 : Nat.Prime 59723 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (2297, 1)]) (.cons p2 (.cons p13 (.cons p2297 .nil))) (by decide +kernel)
private theorem p119447 : Nat.Prime 119447 :=
  certified_prime (a:=5) (f:=[(2, 1), (59723, 1)]) (.cons p2 (.cons p59723 .nil)) (by decide +kernel)
private theorem p3818003909 : Nat.Prime 3818003909 :=
  certified_prime (a:=2) (f:=[(2, 2), (61, 1), (131, 1), (119447, 1)]) (.cons p2 (.cons p61 (.cons p131 (.cons p119447 .nil)))) (by decide +kernel)
private theorem p12809 : Nat.Prime 12809 :=
  certified_prime (a:=3) (f:=[(2, 3), (1601, 1)]) (.cons p2 (.cons p1601 .nil)) (by decide +kernel)
private theorem p100473797 : Nat.Prime 100473797 :=
  certified_prime (a:=2) (f:=[(2, 2), (37, 1), (53, 1), (12809, 1)]) (.cons p2 (.cons p37 (.cons p53 (.cons p12809 .nil)))) (by decide +kernel)
private theorem p3818004287 : Nat.Prime 3818004287 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (100473797, 1)]) (.cons p2 (.cons p19 (.cons p100473797 .nil))) (by decide +kernel)
private theorem row15446 : Covered 15446 15447 :=
  one (certified_pair (j:=15446) (d:=189) p3818003909 p3818004287 (by decide +kernel))
private theorem p3529 : Nat.Prime 3529 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 2), (7, 2)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p3818497987 : Nat.Prime 3818497987 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (47, 1), (1279, 1), (3529, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p1279 (.cons p3529 .nil))))) (by decide +kernel)
private theorem p9631 : Nat.Prime 9631 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p107 .nil)))) (by decide +kernel)
private theorem p3818498881 : Nat.Prime 3818498881 :=
  certified_prime (a:=11) (f:=[(2, 6), (3, 1), (5, 1), (7, 1), (59, 1), (9631, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p59 (.cons p9631 .nil)))))) (by decide +kernel)
private theorem row15447 : Covered 15447 15448 :=
  one (certified_pair (j:=15447) (d:=447) p3818497987 p3818498881 (by decide +kernel))
private theorem p5651 : Nat.Prime 5651 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (113, 1)]) (.cons p2 (.cons p5 (.cons p113 .nil))) (by decide +kernel)
private theorem p2215193 : Nat.Prime 2215193 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 2), (5651, 1)]) (.cons p2 (.cons p7 (.cons p5651 .nil))) (by decide +kernel)
private theorem p3818992733 : Nat.Prime 3818992733 :=
  certified_prime (a:=2) (f:=[(2, 2), (431, 1), (2215193, 1)]) (.cons p2 (.cons p431 (.cons p2215193 .nil))) (by decide +kernel)
private theorem p797 : Nat.Prime 797 :=
  certified_prime (a:=2) (f:=[(2, 2), (199, 1)]) (.cons p2 (.cons p199 .nil)) (by decide +kernel)
private theorem p3818992871 : Nat.Prime 3818992871 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 3), (11, 1), (127, 1), (797, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p127 (.cons p797 .nil)))))) (by decide +kernel)
private theorem row15448 : Covered 15448 15449 :=
  one (certified_pair (j:=15448) (d:=69) p3818992733 p3818992871 (by decide +kernel))
private theorem p3457 : Nat.Prime 3457 :=
  certified_prime (a:=7) (f:=[(2, 7), (3, 3)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p138107 : Nat.Prime 138107 :=
  certified_prime (a:=2) (f:=[(2, 1), (199, 1), (347, 1)]) (.cons p2 (.cons p199 (.cons p347 .nil))) (by decide +kernel)
private theorem p3819487193 : Nat.Prime 3819487193 :=
  certified_prime (a:=3) (f:=[(2, 3), (3457, 1), (138107, 1)]) (.cons p2 (.cons p3457 (.cons p138107 .nil))) (by decide +kernel)
private theorem p4421 : Nat.Prime 4421 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (13, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p17 .nil)))) (by decide +kernel)
private theorem p450943 : Nat.Prime 450943 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (4421, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p4421 .nil)))) (by decide +kernel)
private theorem p3819487211 : Nat.Prime 3819487211 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (11, 2), (450943, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p450943 .nil))))) (by decide +kernel)
private theorem row15449 : Covered 15449 15450 :=
  one (certified_pair (j:=15449) (d:=9) p3819487193 p3819487211 (by decide +kernel))
private theorem p1153 : Nat.Prime 1153 :=
  certified_prime (a:=5) (f:=[(2, 7), (3, 2)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p9203 : Nat.Prime 9203 :=
  certified_prime (a:=2) (f:=[(2, 1), (43, 1), (107, 1)]) (.cons p2 (.cons p43 (.cons p107 .nil))) (by decide +kernel)
private theorem p3819981241 : Nat.Prime 3819981241 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (5, 1), (1153, 1), (9203, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1153 (.cons p9203 .nil))))) (by decide +kernel)
private theorem p1213 : Nat.Prime 1213 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p101 .nil))) (by decide +kernel)
private theorem p3819982027 : Nat.Prime 3819982027 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (7, 1), (97, 1), (773, 1), (1213, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p97 (.cons p773 (.cons p1213 .nil)))))) (by decide +kernel)
private theorem row15450 : Covered 15450 15451 :=
  one (certified_pair (j:=15450) (d:=393) p3819981241 p3819982027 (by decide +kernel))
private theorem p1381 : Nat.Prime 1381 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 .nil)))) (by decide +kernel)
private theorem p12404143 : Nat.Prime 12404143 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (499, 1), (1381, 1)]) (.cons p2 (.cons p3 (.cons p499 (.cons p1381 .nil)))) (by decide +kernel)
private theorem p272891147 : Nat.Prime 272891147 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (12404143, 1)]) (.cons p2 (.cons p11 (.cons p12404143 .nil))) (by decide +kernel)
private theorem p3820476059 : Nat.Prime 3820476059 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (272891147, 1)]) (.cons p2 (.cons p7 (.cons p272891147 .nil))) (by decide +kernel)
private theorem p457 : Nat.Prime 457 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p19 .nil))) (by decide +kernel)
private theorem p37321 : Nat.Prime 37321 :=
  certified_prime (a:=23) (f:=[(2, 3), (3, 1), (5, 1), (311, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p311 .nil)))) (by decide +kernel)
private theorem p477559517 : Nat.Prime 477559517 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (457, 1), (37321, 1)]) (.cons p2 (.cons p7 (.cons p457 (.cons p37321 .nil)))) (by decide +kernel)
private theorem p3820476137 : Nat.Prime 3820476137 :=
  certified_prime (a:=3) (f:=[(2, 3), (477559517, 1)]) (.cons p2 (.cons p477559517 .nil)) (by decide +kernel)
private theorem row15451 : Covered 15451 15452 :=
  one (certified_pair (j:=15451) (d:=39) p3820476059 p3820476137 (by decide +kernel))
private theorem p7639 : Nat.Prime 7639 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (19, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p67 .nil)))) (by decide +kernel)
private theorem p1176407 : Nat.Prime 1176407 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (11, 1), (7639, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p7639 .nil)))) (by decide +kernel)
private theorem p3820969937 : Nat.Prime 3820969937 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (29, 1), (1176407, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p1176407 .nil)))) (by decide +kernel)
private theorem p160883 : Nat.Prime 160883 :=
  certified_prime (a:=2) (f:=[(2, 1), (257, 1), (313, 1)]) (.cons p2 (.cons p257 (.cons p313 .nil))) (by decide +kernel)
private theorem p3820971251 : Nat.Prime 3820971251 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 4), (19, 1), (160883, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p160883 .nil)))) (by decide +kernel)
private theorem row15452 : Covered 15452 15453 :=
  one (certified_pair (j:=15452) (d:=657) p3820969937 p3820971251 (by decide +kernel))
private theorem p11701 : Nat.Prime 11701 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (5, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p327629 : Nat.Prime 327629 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (11701, 1)]) (.cons p2 (.cons p7 (.cons p11701 .nil))) (by decide +kernel)
private theorem p17691967 : Nat.Prime 17691967 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 3), (327629, 1)]) (.cons p2 (.cons p3 (.cons p327629 .nil))) (by decide +kernel)
private theorem p3821464873 : Nat.Prime 3821464873 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (17691967, 1)]) (.cons p2 (.cons p3 (.cons p17691967 .nil))) (by decide +kernel)
private theorem p102397 : Nat.Prime 102397 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (23, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 (.cons p53 .nil))))) (by decide +kernel)
private theorem p409589 : Nat.Prime 409589 :=
  certified_prime (a:=2) (f:=[(2, 2), (102397, 1)]) (.cons p2 (.cons p102397 .nil)) (by decide +kernel)
private theorem p3821465371 : Nat.Prime 3821465371 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (311, 1), (409589, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p311 (.cons p409589 .nil))))) (by decide +kernel)
private theorem row15453 : Covered 15453 15454 :=
  one (certified_pair (j:=15453) (d:=249) p3821464873 p3821465371 (by decide +kernel))
private theorem p1453 : Nat.Prime 1453 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 2)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p3821959577 : Nat.Prime 3821959577 :=
  certified_prime (a:=3) (f:=[(2, 3), (277, 1), (1187, 1), (1453, 1)]) (.cons p2 (.cons p277 (.cons p1187 (.cons p1453 .nil)))) (by decide +kernel)
private theorem p1427 : Nat.Prime 1427 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (31, 1)]) (.cons p2 (.cons p23 (.cons p31 .nil))) (by decide +kernel)
private theorem p947 : Nat.Prime 947 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (43, 1)]) (.cons p2 (.cons p11 (.cons p43 .nil))) (by decide +kernel)
private theorem p13259 : Nat.Prime 13259 :=
  certified_prime (a:=6) (f:=[(2, 1), (7, 1), (947, 1)]) (.cons p2 (.cons p7 (.cons p947 .nil))) (by decide +kernel)
private theorem p3821959787 : Nat.Prime 3821959787 :=
  certified_prime (a:=2) (f:=[(2, 1), (101, 1), (1427, 1), (13259, 1)]) (.cons p2 (.cons p101 (.cons p1427 (.cons p13259 .nil)))) (by decide +kernel)
private theorem row15454 : Covered 15454 15455 :=
  one (certified_pair (j:=15454) (d:=105) p3821959577 p3821959787 (by decide +kernel))
private theorem p2083 : Nat.Prime 2083 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (347, 1)]) (.cons p2 (.cons p3 (.cons p347 .nil))) (by decide +kernel)
private theorem p262459 : Nat.Prime 262459 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (2083, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p2083 .nil)))) (by decide +kernel)
private theorem p5774099 : Nat.Prime 5774099 :=
  certified_prime (a:=6) (f:=[(2, 1), (11, 1), (262459, 1)]) (.cons p2 (.cons p11 (.cons p262459 .nil))) (by decide +kernel)
private theorem p3822453539 : Nat.Prime 3822453539 :=
  certified_prime (a:=2) (f:=[(2, 1), (331, 1), (5774099, 1)]) (.cons p2 (.cons p331 (.cons p5774099 .nil))) (by decide +kernel)
private theorem p5193553 : Nat.Prime 5193553 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (7, 1), (13, 1), (29, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p29 (.cons p41 .nil)))))) (by decide +kernel)
private theorem p3822455009 : Nat.Prime 3822455009 :=
  certified_prime (a:=3) (f:=[(2, 5), (23, 1), (5193553, 1)]) (.cons p2 (.cons p23 (.cons p5193553 .nil))) (by decide +kernel)
private theorem row15455 : Covered 15455 15456 :=
  one (certified_pair (j:=15455) (d:=735) p3822453539 p3822455009 (by decide +kernel))
private theorem p26437 : Nat.Prime 26437 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (2203, 1)]) (.cons p2 (.cons p3 (.cons p2203 .nil))) (by decide +kernel)
private theorem p3822948823 : Nat.Prime 3822948823 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (313, 1), (26437, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p313 (.cons p26437 .nil)))))) (by decide +kernel)
private theorem p3583 : Nat.Prime 3583 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (199, 1)]) (.cons p2 (.cons p3 (.cons p199 .nil))) (by decide +kernel)
private theorem p1454699 : Nat.Prime 1454699 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (29, 1), (3583, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p3583 .nil)))) (by decide +kernel)
private theorem p3822948973 : Nat.Prime 3822948973 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (73, 1), (1454699, 1)]) (.cons p2 (.cons p3 (.cons p73 (.cons p1454699 .nil)))) (by decide +kernel)
private theorem row15456 : Covered 15456 15457 :=
  one (certified_pair (j:=15456) (d:=75) p3822948823 p3822948973 (by decide +kernel))
private theorem p15467 : Nat.Prime 15467 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (19, 1), (37, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p37 .nil)))) (by decide +kernel)
private theorem p382344241 : Nat.Prime 382344241 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 1), (103, 1), (15467, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p103 (.cons p15467 .nil))))) (by decide +kernel)
private theorem p3823442411 : Nat.Prime 3823442411 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (382344241, 1)]) (.cons p2 (.cons p5 (.cons p382344241 .nil))) (by decide +kernel)
private theorem p503 : Nat.Prime 503 :=
  certified_prime (a:=5) (f:=[(2, 1), (251, 1)]) (.cons p2 (.cons p251 .nil)) (by decide +kernel)
private theorem p4466641 : Nat.Prime 4466641 :=
  certified_prime (a:=29) (f:=[(2, 4), (3, 1), (5, 1), (37, 1), (503, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 (.cons p503 .nil))))) (by decide +kernel)
private theorem p3823444697 : Nat.Prime 3823444697 :=
  certified_prime (a:=3) (f:=[(2, 3), (107, 1), (4466641, 1)]) (.cons p2 (.cons p107 (.cons p4466641 .nil))) (by decide +kernel)
private theorem row15457 : Covered 15457 15458 :=
  one (certified_pair (j:=15457) (d:=1143) p3823442411 p3823444697 (by decide +kernel))
private theorem p82619 : Nat.Prime 82619 :=
  certified_prime (a:=2) (f:=[(2, 1), (101, 1), (409, 1)]) (.cons p2 (.cons p101 (.cons p409 .nil))) (by decide +kernel)
private theorem p9418567 : Nat.Prime 9418567 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (19, 1), (82619, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p82619 .nil)))) (by decide +kernel)
private theorem p3823938203 : Nat.Prime 3823938203 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (29, 1), (9418567, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p9418567 .nil)))) (by decide +kernel)
private theorem p5153 : Nat.Prime 5153 :=
  certified_prime (a:=5) (f:=[(2, 5), (7, 1), (23, 1)]) (.cons p2 (.cons p7 (.cons p23 .nil))) (by decide +kernel)
private theorem p95598457 : Nat.Prime 95598457 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (773, 1), (5153, 1)]) (.cons p2 (.cons p3 (.cons p773 (.cons p5153 .nil)))) (by decide +kernel)
private theorem p3823938281 : Nat.Prime 3823938281 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (95598457, 1)]) (.cons p2 (.cons p5 (.cons p95598457 .nil))) (by decide +kernel)
private theorem row15458 : Covered 15458 15459 :=
  one (certified_pair (j:=15458) (d:=39) p3823938203 p3823938281 (by decide +kernel))
private theorem p28309 : Nat.Prime 28309 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (337, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p337 .nil)))) (by decide +kernel)
private theorem p49031189 : Nat.Prime 49031189 :=
  certified_prime (a:=2) (f:=[(2, 2), (433, 1), (28309, 1)]) (.cons p2 (.cons p433 (.cons p28309 .nil))) (by decide +kernel)
private theorem p3824432743 : Nat.Prime 3824432743 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (49031189, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p49031189 .nil)))) (by decide +kernel)
private theorem p14653 : Nat.Prime 14653 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (11, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p37 .nil)))) (by decide +kernel)
private theorem p21246851 : Nat.Prime 21246851 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (29, 1), (14653, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p14653 .nil)))) (by decide +kernel)
private theorem p3824433181 : Nat.Prime 3824433181 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (21246851, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p21246851 .nil)))) (by decide +kernel)
private theorem row15459 : Covered 15459 15460 :=
  one (certified_pair (j:=15459) (d:=219) p3824432743 p3824433181 (by decide +kernel))
private theorem p2549 : Nat.Prime 2549 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (13, 1)]) (.cons p2 (.cons p7 (.cons p13 .nil))) (by decide +kernel)
private theorem p18757 : Nat.Prime 18757 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (521, 1)]) (.cons p2 (.cons p3 (.cons p521 .nil))) (by decide +kernel)
private theorem p3824927441 : Nat.Prime 3824927441 :=
  certified_prime (a:=6) (f:=[(2, 4), (5, 1), (2549, 1), (18757, 1)]) (.cons p2 (.cons p5 (.cons p2549 (.cons p18757 .nil)))) (by decide +kernel)
private theorem p1201 : Nat.Prime 1201 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p1049 : Nat.Prime 1049 :=
  certified_prime (a:=3) (f:=[(2, 3), (131, 1)]) (.cons p2 (.cons p131 .nil)) (by decide +kernel)
private theorem p144763 : Nat.Prime 144763 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 1), (1049, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p1049 .nil)))) (by decide +kernel)
private theorem p3824927987 : Nat.Prime 3824927987 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (1201, 1), (144763, 1)]) (.cons p2 (.cons p11 (.cons p1201 (.cons p144763 .nil)))) (by decide +kernel)
private theorem row15460 : Covered 15460 15461 :=
  one (certified_pair (j:=15460) (d:=273) p3824927441 p3824927987 (by decide +kernel))
private theorem p9967 : Nat.Prime 9967 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p151 .nil)))) (by decide +kernel)
private theorem p478417 : Nat.Prime 478417 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 1), (9967, 1)]) (.cons p2 (.cons p3 (.cons p9967 .nil))) (by decide +kernel)
private theorem p3825422333 : Nat.Prime 3825422333 :=
  certified_prime (a:=2) (f:=[(2, 2), (1999, 1), (478417, 1)]) (.cons p2 (.cons p1999 (.cons p478417 .nil))) (by decide +kernel)
private theorem p15137 : Nat.Prime 15137 :=
  certified_prime (a:=3) (f:=[(2, 5), (11, 1), (43, 1)]) (.cons p2 (.cons p11 (.cons p43 .nil))) (by decide +kernel)
private theorem p191271133 : Nat.Prime 191271133 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 5), (13, 1), (15137, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p15137 .nil)))) (by decide +kernel)
private theorem p1912711331 : Nat.Prime 1912711331 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (191271133, 1)]) (.cons p2 (.cons p5 (.cons p191271133 .nil))) (by decide +kernel)
private theorem p3825422663 : Nat.Prime 3825422663 :=
  certified_prime (a:=5) (f:=[(2, 1), (1912711331, 1)]) (.cons p2 (.cons p1912711331 .nil)) (by decide +kernel)
private theorem row15461 : Covered 15461 15462 :=
  one (certified_pair (j:=15461) (d:=165) p3825422333 p3825422663 (by decide +kernel))
private theorem p7537 : Nat.Prime 7537 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (157, 1)]) (.cons p2 (.cons p3 (.cons p157 .nil))) (by decide +kernel)
private theorem p28201 : Nat.Prime 28201 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (5, 2), (47, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p47 .nil)))) (by decide +kernel)
private theorem p3825916867 : Nat.Prime 3825916867 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7537, 1), (28201, 1)]) (.cons p2 (.cons p3 (.cons p7537 (.cons p28201 .nil)))) (by decide +kernel)
private theorem p6397 : Nat.Prime 6397 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p41 .nil)))) (by decide +kernel)
private theorem p3825917761 : Nat.Prime 3825917761 :=
  certified_prime (a:=22) (f:=[(2, 6), (3, 1), (5, 1), (7, 1), (89, 1), (6397, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p89 (.cons p6397 .nil)))))) (by decide +kernel)
private theorem row15462 : Covered 15462 15463 :=
  one (certified_pair (j:=15462) (d:=447) p3825916867 p3825917761 (by decide +kernel))
private theorem p4153 : Nat.Prime 4153 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (173, 1)]) (.cons p2 (.cons p3 (.cons p173 .nil))) (by decide +kernel)
private theorem p1096393 : Nat.Prime 1096393 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (11, 1), (4153, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p4153 .nil)))) (by decide +kernel)
private theorem p3826411571 : Nat.Prime 3826411571 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (349, 1), (1096393, 1)]) (.cons p2 (.cons p5 (.cons p349 (.cons p1096393 .nil)))) (by decide +kernel)
private theorem p9623 : Nat.Prime 9623 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (283, 1)]) (.cons p2 (.cons p17 (.cons p283 .nil))) (by decide +kernel)
private theorem p239150797 : Nat.Prime 239150797 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (19, 1), (109, 1), (9623, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p109 (.cons p9623 .nil))))) (by decide +kernel)
private theorem p3826412753 : Nat.Prime 3826412753 :=
  certified_prime (a:=3) (f:=[(2, 4), (239150797, 1)]) (.cons p2 (.cons p239150797 .nil)) (by decide +kernel)
private theorem row15463 : Covered 15463 15464 :=
  one (certified_pair (j:=15463) (d:=591) p3826411571 p3826412753 (by decide +kernel))
private theorem p421 : Nat.Prime 421 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p227251 : Nat.Prime 227251 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 3), (101, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p101 .nil)))) (by decide +kernel)
private theorem p3826906841 : Nat.Prime 3826906841 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (421, 1), (227251, 1)]) (.cons p2 (.cons p5 (.cons p421 (.cons p227251 .nil)))) (by decide +kernel)
private theorem p2711 : Nat.Prime 2711 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (271, 1)]) (.cons p2 (.cons p5 (.cons p271 .nil))) (by decide +kernel)
private theorem p9941 : Nat.Prime 9941 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (71, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p71 .nil)))) (by decide +kernel)
private theorem p3826907243 : Nat.Prime 3826907243 :=
  certified_prime (a:=2) (f:=[(2, 1), (71, 1), (2711, 1), (9941, 1)]) (.cons p2 (.cons p71 (.cons p2711 (.cons p9941 .nil)))) (by decide +kernel)
private theorem row15464 : Covered 15464 15465 :=
  one (certified_pair (j:=15464) (d:=201) p3826906841 p3826907243 (by decide +kernel))
private theorem p5011 : Nat.Prime 5011 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (167, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p167 .nil)))) (by decide +kernel)
private theorem p25516013 : Nat.Prime 25516013 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (67, 1), (5011, 1)]) (.cons p2 (.cons p19 (.cons p67 (.cons p5011 .nil)))) (by decide +kernel)
private theorem p3827401951 : Nat.Prime 3827401951 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 2), (25516013, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p25516013 .nil)))) (by decide +kernel)
private theorem p3827401957 : Nat.Prime 3827401957 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 4), (7, 2), (491, 2)]) (.cons p2 (.cons p3 (.cons p7 (.cons p491 .nil)))) (by decide +kernel)
private theorem row15465 : Covered 15465 15466 :=
  one (certified_pair (j:=15465) (d:=3) p3827401951 p3827401957 (by decide +kernel))
private theorem p3643 : Nat.Prime 3643 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (607, 1)]) (.cons p2 (.cons p3 (.cons p607 .nil))) (by decide +kernel)
private theorem p8209 : Nat.Prime 8209 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 3), (19, 1)]) (.cons p2 (.cons p3 (.cons p19 .nil))) (by decide +kernel)
private theorem p525377 : Nat.Prime 525377 :=
  certified_prime (a:=3) (f:=[(2, 6), (8209, 1)]) (.cons p2 (.cons p8209 .nil)) (by decide +kernel)
private theorem p3827896823 : Nat.Prime 3827896823 :=
  certified_prime (a:=5) (f:=[(2, 1), (3643, 1), (525377, 1)]) (.cons p2 (.cons p3643 (.cons p525377 .nil))) (by decide +kernel)
private theorem p547 : Nat.Prime 547 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p8753 : Nat.Prime 8753 :=
  certified_prime (a:=3) (f:=[(2, 4), (547, 1)]) (.cons p2 (.cons p547 .nil)) (by decide +kernel)
private theorem p109331 : Nat.Prime 109331 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (13, 1), (29, 2)]) (.cons p2 (.cons p5 (.cons p13 (.cons p29 .nil)))) (by decide +kernel)
private theorem p3827896973 : Nat.Prime 3827896973 :=
  certified_prime (a:=2) (f:=[(2, 2), (8753, 1), (109331, 1)]) (.cons p2 (.cons p8753 (.cons p109331 .nil))) (by decide +kernel)
private theorem row15466 : Covered 15466 15467 :=
  one (certified_pair (j:=15466) (d:=75) p3827896823 p3827896973 (by decide +kernel))
private theorem p769 : Nat.Prime 769 :=
  certified_prime (a:=11) (f:=[(2, 8), (3, 1)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p3828391139 : Nat.Prime 3828391139 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (13, 3), (103, 1), (769, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p103 (.cons p769 .nil))))) (by decide +kernel)
private theorem p3613 : Nat.Prime 3613 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p43 .nil)))) (by decide +kernel)
private theorem p2069 : Nat.Prime 2069 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (47, 1)]) (.cons p2 (.cons p11 (.cons p47 .nil))) (by decide +kernel)
private theorem p4139 : Nat.Prime 4139 :=
  certified_prime (a:=2) (f:=[(2, 1), (2069, 1)]) (.cons p2 (.cons p2069 .nil)) (by decide +kernel)
private theorem p33113 : Nat.Prime 33113 :=
  certified_prime (a:=3) (f:=[(2, 3), (4139, 1)]) (.cons p2 (.cons p4139 .nil)) (by decide +kernel)
private theorem p3828392609 : Nat.Prime 3828392609 :=
  certified_prime (a:=3) (f:=[(2, 5), (3613, 1), (33113, 1)]) (.cons p2 (.cons p3613 (.cons p33113 .nil))) (by decide +kernel)
private theorem row15467 : Covered 15467 15468 :=
  one (certified_pair (j:=15467) (d:=735) p3828391139 p3828392609 (by decide +kernel))
private theorem p3469 : Nat.Prime 3469 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (17, 2)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p13877 : Nat.Prime 13877 :=
  certified_prime (a:=2) (f:=[(2, 2), (3469, 1)]) (.cons p2 (.cons p3469 .nil)) (by decide +kernel)
private theorem p479 : Nat.Prime 479 :=
  certified_prime (a:=13) (f:=[(2, 1), (239, 1)]) (.cons p2 (.cons p239 .nil)) (by decide +kernel)
private theorem p22993 : Nat.Prime 22993 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (479, 1)]) (.cons p2 (.cons p3 (.cons p479 .nil))) (by decide +kernel)
private theorem p3828886333 : Nat.Prime 3828886333 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13877, 1), (22993, 1)]) (.cons p2 (.cons p3 (.cons p13877 (.cons p22993 .nil)))) (by decide +kernel)
private theorem p75431 : Nat.Prime 75431 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 1), (19, 1), (397, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p397 .nil)))) (by decide +kernel)
private theorem p452587 : Nat.Prime 452587 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (75431, 1)]) (.cons p2 (.cons p3 (.cons p75431 .nil))) (by decide +kernel)
private theorem p2715523 : Nat.Prime 2715523 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (452587, 1)]) (.cons p2 (.cons p3 (.cons p452587 .nil))) (by decide +kernel)
private theorem p3828887431 : Nat.Prime 3828887431 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (47, 1), (2715523, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p47 (.cons p2715523 .nil))))) (by decide +kernel)
private theorem row15468 : Covered 15468 15469 :=
  one (certified_pair (j:=15468) (d:=549) p3828886333 p3828887431 (by decide +kernel))
private theorem p2411449 : Nat.Prime 2411449 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (13, 1), (59, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p59 (.cons p131 .nil))))) (by decide +kernel)
private theorem p3829381013 : Nat.Prime 3829381013 :=
  certified_prime (a:=2) (f:=[(2, 2), (397, 1), (2411449, 1)]) (.cons p2 (.cons p397 (.cons p2411449 .nil))) (by decide +kernel)
private theorem p3829382831 : Nat.Prime 3829382831 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 2), (13, 2), (131, 1), (353, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p131 (.cons p353 .nil)))))) (by decide +kernel)
private theorem row15469 : Covered 15469 15470 :=
  one (certified_pair (j:=15469) (d:=909) p3829381013 p3829382831 (by decide +kernel))
private theorem p75821 : Nat.Prime 75821 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (17, 1), (223, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p223 .nil)))) (by decide +kernel)
private theorem p606569 : Nat.Prime 606569 :=
  certified_prime (a:=3) (f:=[(2, 3), (75821, 1)]) (.cons p2 (.cons p75821 .nil)) (by decide +kernel)
private theorem p3829876667 : Nat.Prime 3829876667 :=
  certified_prime (a:=11) (f:=[(2, 1), (7, 1), (11, 1), (41, 1), (606569, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p41 (.cons p606569 .nil))))) (by decide +kernel)
private theorem p3209 : Nat.Prime 3209 :=
  certified_prime (a:=3) (f:=[(2, 3), (401, 1)]) (.cons p2 (.cons p401 .nil)) (by decide +kernel)
private theorem p7459 : Nat.Prime 7459 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p113 .nil)))) (by decide +kernel)
private theorem p29837 : Nat.Prime 29837 :=
  certified_prime (a:=2) (f:=[(2, 2), (7459, 1)]) (.cons p2 (.cons p7459 .nil)) (by decide +kernel)
private theorem p3829877321 : Nat.Prime 3829877321 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (3209, 1), (29837, 1)]) (.cons p2 (.cons p5 (.cons p3209 (.cons p29837 .nil)))) (by decide +kernel)
private theorem row15470 : Covered 15470 15471 :=
  one (certified_pair (j:=15470) (d:=327) p3829876667 p3829877321 (by decide +kernel))
private theorem p1993 : Nat.Prime 1993 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p83 .nil))) (by decide +kernel)
private theorem p11959 : Nat.Prime 11959 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1993, 1)]) (.cons p2 (.cons p3 (.cons p1993 .nil))) (by decide +kernel)
private theorem p212798447 : Nat.Prime 212798447 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (31, 1), (41, 1), (11959, 1)]) (.cons p2 (.cons p7 (.cons p31 (.cons p41 (.cons p11959 .nil))))) (by decide +kernel)
private theorem p3830372047 : Nat.Prime 3830372047 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (212798447, 1)]) (.cons p2 (.cons p3 (.cons p212798447 .nil))) (by decide +kernel)
private theorem p3943 : Nat.Prime 3943 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (73, 1)]) (.cons p2 (.cons p3 (.cons p73 .nil))) (by decide +kernel)
private theorem p3373 : Nat.Prime 3373 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (281, 1)]) (.cons p2 (.cons p3 (.cons p281 .nil))) (by decide +kernel)
private theorem p80953 : Nat.Prime 80953 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (3373, 1)]) (.cons p2 (.cons p3 (.cons p3373 .nil))) (by decide +kernel)
private theorem p3830372149 : Nat.Prime 3830372149 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (3943, 1), (80953, 1)]) (.cons p2 (.cons p3 (.cons p3943 (.cons p80953 .nil)))) (by decide +kernel)
private theorem row15471 : Covered 15471 15472 :=
  one (certified_pair (j:=15471) (d:=51) p3830372047 p3830372149 (by decide +kernel))
private theorem p1549 : Nat.Prime 1549 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (43, 1)]) (.cons p2 (.cons p3 (.cons p43 .nil))) (by decide +kernel)
private theorem p898421 : Nat.Prime 898421 :=
  certified_prime (a:=26) (f:=[(2, 2), (5, 1), (29, 1), (1549, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p1549 .nil)))) (by decide +kernel)
private theorem p1915433573 : Nat.Prime 1915433573 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (41, 1), (898421, 1)]) (.cons p2 (.cons p13 (.cons p41 (.cons p898421 .nil)))) (by decide +kernel)
private theorem p3830867147 : Nat.Prime 3830867147 :=
  certified_prime (a:=2) (f:=[(2, 1), (1915433573, 1)]) (.cons p2 (.cons p1915433573 .nil)) (by decide +kernel)
private theorem p13681669 : Nat.Prime 13681669 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (11, 1), (13, 1), (17, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p13 (.cons p17 (.cons p67 .nil))))))) (by decide +kernel)
private theorem p3830867321 : Nat.Prime 3830867321 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (7, 1), (13681669, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13681669 .nil)))) (by decide +kernel)
private theorem row15472 : Covered 15472 15473 :=
  one (certified_pair (j:=15472) (d:=87) p3830867147 p3830867321 (by decide +kernel))
private theorem p739 : Nat.Prime 739 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (41, 1)]) (.cons p2 (.cons p3 (.cons p41 .nil))) (by decide +kernel)
private theorem p490697 : Nat.Prime 490697 :=
  certified_prime (a:=3) (f:=[(2, 3), (83, 1), (739, 1)]) (.cons p2 (.cons p83 (.cons p739 .nil))) (by decide +kernel)
private theorem p3831362177 : Nat.Prime 3831362177 :=
  certified_prime (a:=5) (f:=[(2, 7), (61, 1), (490697, 1)]) (.cons p2 (.cons p61 (.cons p490697 .nil))) (by decide +kernel)
private theorem p12743 : Nat.Prime 12743 :=
  certified_prime (a:=5) (f:=[(2, 1), (23, 1), (277, 1)]) (.cons p2 (.cons p23 (.cons p277 .nil))) (by decide +kernel)
private theorem p3007349 : Nat.Prime 3007349 :=
  certified_prime (a:=2) (f:=[(2, 2), (59, 1), (12743, 1)]) (.cons p2 (.cons p59 (.cons p12743 .nil))) (by decide +kernel)
private theorem p3831362627 : Nat.Prime 3831362627 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (13, 1), (3007349, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p3007349 .nil)))) (by decide +kernel)
private theorem row15473 : Covered 15473 15474 :=
  one (certified_pair (j:=15473) (d:=225) p3831362177 p3831362627 (by decide +kernel))
private theorem p5737 : Nat.Prime 5737 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (239, 1)]) (.cons p2 (.cons p3 (.cons p239 .nil))) (by decide +kernel)
private theorem p6941771 : Nat.Prime 6941771 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 2), (5737, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p5737 .nil)))) (by decide +kernel)
private theorem p3831857593 : Nat.Prime 3831857593 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (23, 1), (6941771, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p6941771 .nil)))) (by decide +kernel)
private theorem p2593 : Nat.Prime 2593 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 4)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p3831857611 : Nat.Prime 3831857611 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (31, 1), (227, 1), (2593, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p31 (.cons p227 (.cons p2593 .nil))))))) (by decide +kernel)
private theorem row15474 : Covered 15474 15475 :=
  one (certified_pair (j:=15474) (d:=9) p3831857593 p3831857611 (by decide +kernel))
private theorem p62213 : Nat.Prime 62213 :=
  certified_prime (a:=2) (f:=[(2, 2), (103, 1), (151, 1)]) (.cons p2 (.cons p103 (.cons p151 .nil))) (by decide +kernel)
private theorem p124427 : Nat.Prime 124427 :=
  certified_prime (a:=2) (f:=[(2, 1), (62213, 1)]) (.cons p2 (.cons p62213 .nil)) (by decide +kernel)
private theorem p5474789 : Nat.Prime 5474789 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (124427, 1)]) (.cons p2 (.cons p11 (.cons p124427 .nil))) (by decide +kernel)
private theorem p10949579 : Nat.Prime 10949579 :=
  certified_prime (a:=2) (f:=[(2, 1), (5474789, 1)]) (.cons p2 (.cons p5474789 .nil)) (by decide +kernel)
private theorem p3832352651 : Nat.Prime 3832352651 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (7, 1), (10949579, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p10949579 .nil)))) (by decide +kernel)
private theorem p130069 : Nat.Prime 130069 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (3613, 1)]) (.cons p2 (.cons p3 (.cons p3613 .nil))) (by decide +kernel)
private theorem p3832353017 : Nat.Prime 3832353017 :=
  certified_prime (a:=3) (f:=[(2, 3), (29, 1), (127, 1), (130069, 1)]) (.cons p2 (.cons p29 (.cons p127 (.cons p130069 .nil)))) (by decide +kernel)
private theorem row15475 : Covered 15475 15476 :=
  one (certified_pair (j:=15475) (d:=183) p3832352651 p3832353017 (by decide +kernel))
private theorem p8521 : Nat.Prime 8521 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p71 .nil)))) (by decide +kernel)
private theorem p10223 : Nat.Prime 10223 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (269, 1)]) (.cons p2 (.cons p19 (.cons p269 .nil))) (by decide +kernel)
private theorem p3832848053 : Nat.Prime 3832848053 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (8521, 1), (10223, 1)]) (.cons p2 (.cons p11 (.cons p8521 (.cons p10223 .nil)))) (by decide +kernel)
private theorem p1039 : Nat.Prime 1039 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (173, 1)]) (.cons p2 (.cons p3 (.cons p173 .nil))) (by decide +kernel)
private theorem p7177 : Nat.Prime 7177 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (13, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p23 .nil)))) (by decide +kernel)
private theorem p3832848143 : Nat.Prime 3832848143 :=
  certified_prime (a:=5) (f:=[(2, 1), (257, 1), (1039, 1), (7177, 1)]) (.cons p2 (.cons p257 (.cons p1039 (.cons p7177 .nil)))) (by decide +kernel)
private theorem row15476 : Covered 15476 15477 :=
  one (certified_pair (j:=15476) (d:=45) p3832848053 p3832848143 (by decide +kernel))
private theorem p143249 : Nat.Prime 143249 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (1279, 1)]) (.cons p2 (.cons p7 (.cons p1279 .nil))) (by decide +kernel)
private theorem p638890541 : Nat.Prime 638890541 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (223, 1), (143249, 1)]) (.cons p2 (.cons p5 (.cons p223 (.cons p143249 .nil)))) (by decide +kernel)
private theorem p3833343247 : Nat.Prime 3833343247 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (638890541, 1)]) (.cons p2 (.cons p3 (.cons p638890541 .nil))) (by decide +kernel)
private theorem p56489 : Nat.Prime 56489 :=
  certified_prime (a:=3) (f:=[(2, 3), (23, 1), (307, 1)]) (.cons p2 (.cons p23 (.cons p307 .nil))) (by decide +kernel)
private theorem p3833343541 : Nat.Prime 3833343541 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (13, 1), (29, 1), (56489, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p29 (.cons p56489 .nil)))))) (by decide +kernel)
private theorem row15477 : Covered 15477 15478 :=
  one (certified_pair (j:=15477) (d:=147) p3833343247 p3833343541 (by decide +kernel))
private theorem p20178097 : Nat.Prime 20178097 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 1), (163, 1), (2579, 1)]) (.cons p2 (.cons p3 (.cons p163 (.cons p2579 .nil)))) (by decide +kernel)
private theorem p3833838431 : Nat.Prime 3833838431 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (19, 1), (20178097, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p20178097 .nil)))) (by decide +kernel)
private theorem p1033 : Nat.Prime 1033 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p43 .nil))) (by decide +kernel)
private theorem p1933 : Nat.Prime 1933 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 .nil)))) (by decide +kernel)
private theorem p927841 : Nat.Prime 927841 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (5, 1), (1933, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1933 .nil)))) (by decide +kernel)
private theorem p3833839013 : Nat.Prime 3833839013 :=
  certified_prime (a:=2) (f:=[(2, 2), (1033, 1), (927841, 1)]) (.cons p2 (.cons p1033 (.cons p927841 .nil))) (by decide +kernel)
private theorem row15478 : Covered 15478 15479 :=
  one (certified_pair (j:=15478) (d:=291) p3833838431 p3833839013 (by decide +kernel))
private theorem p137777 : Nat.Prime 137777 :=
  certified_prime (a:=3) (f:=[(2, 4), (79, 1), (109, 1)]) (.cons p2 (.cons p79 (.cons p109 .nil))) (by decide +kernel)
private theorem p3834333911 : Nat.Prime 3834333911 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (11, 2), (23, 1), (137777, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p23 (.cons p137777 .nil))))) (by decide +kernel)
private theorem p14281 : Nat.Prime 14281 :=
  certified_prime (a:=19) (f:=[(2, 3), (3, 1), (5, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p17 .nil))))) (by decide +kernel)
private theorem p3834334253 : Nat.Prime 3834334253 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (43, 1), (223, 1), (14281, 1)]) (.cons p2 (.cons p7 (.cons p43 (.cons p223 (.cons p14281 .nil))))) (by decide +kernel)
private theorem row15479 : Covered 15479 15480 :=
  one (certified_pair (j:=15479) (d:=171) p3834333911 p3834334253 (by decide +kernel))
private theorem p25939 : Nat.Prime 25939 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (11, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p131 .nil)))) (by decide +kernel)
private theorem p570659 : Nat.Prime 570659 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (25939, 1)]) (.cons p2 (.cons p11 (.cons p25939 .nil))) (by decide +kernel)
private theorem p4565273 : Nat.Prime 4565273 :=
  certified_prime (a:=3) (f:=[(2, 3), (570659, 1)]) (.cons p2 (.cons p570659 .nil)) (by decide +kernel)
private theorem p63913823 : Nat.Prime 63913823 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (4565273, 1)]) (.cons p2 (.cons p7 (.cons p4565273 .nil))) (by decide +kernel)
private theorem p3834829381 : Nat.Prime 3834829381 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (63913823, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p63913823 .nil)))) (by decide +kernel)
private theorem p531287 : Nat.Prime 531287 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (137, 1), (277, 1)]) (.cons p2 (.cons p7 (.cons p137 (.cons p277 .nil)))) (by decide +kernel)
private theorem p3834829567 : Nat.Prime 3834829567 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (401, 1), (531287, 1)]) (.cons p2 (.cons p3 (.cons p401 (.cons p531287 .nil)))) (by decide +kernel)
private theorem row15480 : Covered 15480 15481 :=
  one (certified_pair (j:=15480) (d:=93) p3834829381 p3834829567 (by decide +kernel))
private theorem p3677 : Nat.Prime 3677 :=
  certified_prime (a:=2) (f:=[(2, 2), (919, 1)]) (.cons p2 (.cons p919 .nil)) (by decide +kernel)
private theorem p492719 : Nat.Prime 492719 :=
  certified_prime (a:=13) (f:=[(2, 1), (67, 1), (3677, 1)]) (.cons p2 (.cons p67 (.cons p3677 .nil))) (by decide +kernel)
private theorem p3835324697 : Nat.Prime 3835324697 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (139, 1), (492719, 1)]) (.cons p2 (.cons p7 (.cons p139 (.cons p492719 .nil)))) (by decide +kernel)
private theorem p727 : Nat.Prime 727 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (11, 2)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p17449 : Nat.Prime 17449 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 1), (727, 1)]) (.cons p2 (.cons p3 (.cons p727 .nil))) (by decide +kernel)
private theorem p3835325099 : Nat.Prime 3835325099 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (97, 1), (103, 1), (17449, 1)]) (.cons p2 (.cons p11 (.cons p97 (.cons p103 (.cons p17449 .nil))))) (by decide +kernel)
private theorem row15481 : Covered 15481 15482 :=
  one (certified_pair (j:=15481) (d:=201) p3835324697 p3835325099 (by decide +kernel))
private theorem p91573 : Nat.Prime 91573 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (13, 1), (587, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p587 .nil)))) (by decide +kernel)
private theorem p366293 : Nat.Prime 366293 :=
  certified_prime (a:=2) (f:=[(2, 2), (91573, 1)]) (.cons p2 (.cons p91573 .nil)) (by decide +kernel)
private theorem p3835820297 : Nat.Prime 3835820297 :=
  certified_prime (a:=5) (f:=[(2, 3), (7, 1), (11, 1), (17, 1), (366293, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p17 (.cons p366293 .nil))))) (by decide +kernel)
private theorem p75389 : Nat.Prime 75389 :=
  certified_prime (a:=2) (f:=[(2, 2), (47, 1), (401, 1)]) (.cons p2 (.cons p47 (.cons p401 .nil))) (by decide +kernel)
private theorem p150779 : Nat.Prime 150779 :=
  certified_prime (a:=2) (f:=[(2, 1), (75389, 1)]) (.cons p2 (.cons p75389 .nil)) (by decide +kernel)
private theorem p1809349 : Nat.Prime 1809349 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (150779, 1)]) (.cons p2 (.cons p3 (.cons p150779 .nil))) (by decide +kernel)
private theorem p7237397 : Nat.Prime 7237397 :=
  certified_prime (a:=2) (f:=[(2, 2), (1809349, 1)]) (.cons p2 (.cons p1809349 .nil)) (by decide +kernel)
private theorem p3835820411 : Nat.Prime 3835820411 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (53, 1), (7237397, 1)]) (.cons p2 (.cons p5 (.cons p53 (.cons p7237397 .nil)))) (by decide +kernel)
private theorem row15482 : Covered 15482 15483 :=
  one (certified_pair (j:=15482) (d:=57) p3835820297 p3835820411 (by decide +kernel))
private theorem p443 : Nat.Prime 443 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (17, 1)]) (.cons p2 (.cons p13 (.cons p17 .nil))) (by decide +kernel)
private theorem p68729 : Nat.Prime 68729 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 2), (71, 1)]) (.cons p2 (.cons p11 (.cons p71 .nil))) (by decide +kernel)
private theorem p3836315323 : Nat.Prime 3836315323 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (443, 1), (68729, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p443 (.cons p68729 .nil))))) (by decide +kernel)
private theorem p1721 : Nat.Prime 1721 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p43 .nil))) (by decide +kernel)
private theorem p5328217 : Nat.Prime 5328217 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (43, 1), (1721, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p1721 .nil)))) (by decide +kernel)
private theorem p31969303 : Nat.Prime 31969303 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5328217, 1)]) (.cons p2 (.cons p3 (.cons p5328217 .nil))) (by decide +kernel)
private theorem p3836316361 : Nat.Prime 3836316361 :=
  certified_prime (a:=19) (f:=[(2, 3), (3, 1), (5, 1), (31969303, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31969303 .nil)))) (by decide +kernel)
private theorem row15483 : Covered 15483 15484 :=
  one (certified_pair (j:=15483) (d:=519) p3836315323 p3836316361 (by decide +kernel))
private theorem p715823 : Nat.Prime 715823 :=
  certified_prime (a:=5) (f:=[(2, 1), (71, 3)]) (.cons p2 (.cons p71 .nil)) (by decide +kernel)
private theorem p3836811281 : Nat.Prime 3836811281 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (67, 1), (715823, 1)]) (.cons p2 (.cons p5 (.cons p67 (.cons p715823 .nil)))) (by decide +kernel)
private theorem p659 : Nat.Prime 659 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (47, 1)]) (.cons p2 (.cons p7 (.cons p47 .nil))) (by decide +kernel)
private theorem p40817143 : Nat.Prime 40817143 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (31, 1), (37, 1), (659, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p37 (.cons p659 .nil))))) (by decide +kernel)
private theorem p3836811443 : Nat.Prime 3836811443 :=
  certified_prime (a:=2) (f:=[(2, 1), (47, 1), (40817143, 1)]) (.cons p2 (.cons p47 (.cons p40817143 .nil))) (by decide +kernel)
private theorem row15484 : Covered 15484 15485 :=
  one (certified_pair (j:=15484) (d:=81) p3836811281 p3836811443 (by decide +kernel))
private theorem p30971 : Nat.Prime 30971 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (19, 1), (163, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p163 .nil)))) (by decide +kernel)
private theorem p383730691 : Nat.Prime 383730691 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (59, 1), (30971, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p59 (.cons p30971 .nil)))))) (by decide +kernel)
private theorem p3837306911 : Nat.Prime 3837306911 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (383730691, 1)]) (.cons p2 (.cons p5 (.cons p383730691 .nil))) (by decide +kernel)
private theorem p3837306917 : Nat.Prime 3837306917 :=
  certified_prime (a:=2) (f:=[(2, 2), (47, 2), (659, 2)]) (.cons p2 (.cons p47 (.cons p659 .nil))) (by decide +kernel)
private theorem row15485 : Covered 15485 15486 :=
  one (certified_pair (j:=15485) (d:=3) p3837306911 p3837306917 (by decide +kernel))
private theorem p4261 : Nat.Prime 4261 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p71 .nil)))) (by decide +kernel)
private theorem p42611 : Nat.Prime 42611 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (4261, 1)]) (.cons p2 (.cons p5 (.cons p4261 .nil))) (by decide +kernel)
private theorem p3837802327 : Nat.Prime 3837802327 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (883, 1), (42611, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p883 (.cons p42611 .nil))))) (by decide +kernel)
private theorem p1733 : Nat.Prime 1733 :=
  certified_prime (a:=2) (f:=[(2, 2), (433, 1)]) (.cons p2 (.cons p433 .nil)) (by decide +kernel)
private theorem p3467 : Nat.Prime 3467 :=
  certified_prime (a:=2) (f:=[(2, 1), (1733, 1)]) (.cons p2 (.cons p1733 .nil)) (by decide +kernel)
private theorem p45688127 : Nat.Prime 45688127 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (599, 1), (3467, 1)]) (.cons p2 (.cons p11 (.cons p599 (.cons p3467 .nil)))) (by decide +kernel)
private theorem p3837802669 : Nat.Prime 3837802669 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (7, 1), (45688127, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p45688127 .nil)))) (by decide +kernel)
private theorem row15486 : Covered 15486 15487 :=
  one (certified_pair (j:=15486) (d:=171) p3837802327 p3837802669 (by decide +kernel))
private theorem p15497 : Nat.Prime 15497 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (149, 1)]) (.cons p2 (.cons p13 (.cons p149 .nil))) (by decide +kernel)
private theorem p5578921 : Nat.Prime 5578921 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (5, 1), (15497, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p15497 .nil)))) (by decide +kernel)
private theorem p3838297649 : Nat.Prime 3838297649 :=
  certified_prime (a:=3) (f:=[(2, 4), (43, 1), (5578921, 1)]) (.cons p2 (.cons p43 (.cons p5578921 .nil))) (by decide +kernel)
private theorem p5521 : Nat.Prime 5521 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (5, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 .nil)))) (by decide +kernel)
private theorem p43451 : Nat.Prime 43451 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (11, 1), (79, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p79 .nil)))) (by decide +kernel)
private theorem p347609 : Nat.Prime 347609 :=
  certified_prime (a:=3) (f:=[(2, 3), (43451, 1)]) (.cons p2 (.cons p43451 .nil)) (by decide +kernel)
private theorem p3838298579 : Nat.Prime 3838298579 :=
  certified_prime (a:=2) (f:=[(2, 1), (5521, 1), (347609, 1)]) (.cons p2 (.cons p5521 (.cons p347609 .nil))) (by decide +kernel)
private theorem row15487 : Covered 15487 15488 :=
  one (certified_pair (j:=15487) (d:=465) p3838297649 p3838298579 (by decide +kernel))
private theorem p929 : Nat.Prime 929 :=
  certified_prime (a:=3) (f:=[(2, 5), (29, 1)]) (.cons p2 (.cons p29 .nil)) (by decide +kernel)
private theorem p4931 : Nat.Prime 4931 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (17, 1), (29, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p29 .nil)))) (by decide +kernel)
private theorem p3838793363 : Nat.Prime 3838793363 :=
  certified_prime (a:=2) (f:=[(2, 1), (419, 1), (929, 1), (4931, 1)]) (.cons p2 (.cons p419 (.cons p929 (.cons p4931 .nil)))) (by decide +kernel)
private theorem p839 : Nat.Prime 839 :=
  certified_prime (a:=11) (f:=[(2, 1), (419, 1)]) (.cons p2 (.cons p419 .nil)) (by decide +kernel)
private theorem p2383 : Nat.Prime 2383 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (397, 1)]) (.cons p2 (.cons p3 (.cons p397 .nil))) (by decide +kernel)
private theorem p57193 : Nat.Prime 57193 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (2383, 1)]) (.cons p2 (.cons p3 (.cons p2383 .nil))) (by decide +kernel)
private theorem p3838794161 : Nat.Prime 3838794161 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (839, 1), (57193, 1)]) (.cons p2 (.cons p5 (.cons p839 (.cons p57193 .nil)))) (by decide +kernel)
private theorem row15488 : Covered 15488 15489 :=
  one (certified_pair (j:=15488) (d:=399) p3838793363 p3838794161 (by decide +kernel))
private theorem p158269 : Nat.Prime 158269 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 2), (109, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p109 .nil)))) (by decide +kernel)
private theorem p3839289403 : Nat.Prime 3839289403 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (311, 1), (158269, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p311 (.cons p158269 .nil))))) (by decide +kernel)
private theorem p1709 : Nat.Prime 1709 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (61, 1)]) (.cons p2 (.cons p7 (.cons p61 .nil))) (by decide +kernel)
private theorem p20509 : Nat.Prime 20509 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1709, 1)]) (.cons p2 (.cons p3 (.cons p1709 .nil))) (by decide +kernel)
private theorem p820361 : Nat.Prime 820361 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (20509, 1)]) (.cons p2 (.cons p5 (.cons p20509 .nil))) (by decide +kernel)
private theorem p3839289481 : Nat.Prime 3839289481 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (5, 1), (13, 1), (820361, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p820361 .nil))))) (by decide +kernel)
private theorem row15489 : Covered 15489 15490 :=
  one (certified_pair (j:=15489) (d:=39) p3839289403 p3839289481 (by decide +kernel))
private theorem p106637 : Nat.Prime 106637 :=
  certified_prime (a:=2) (f:=[(2, 2), (53, 1), (503, 1)]) (.cons p2 (.cons p53 (.cons p503 .nil))) (by decide +kernel)
private theorem p3839785097 : Nat.Prime 3839785097 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (643, 1), (106637, 1)]) (.cons p2 (.cons p7 (.cons p643 (.cons p106637 .nil)))) (by decide +kernel)
private theorem p859 : Nat.Prime 859 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p1046263 : Nat.Prime 1046263 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (29, 1), (859, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 (.cons p859 .nil))))) (by decide +kernel)
private theorem p3839785211 : Nat.Prime 3839785211 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (367, 1), (1046263, 1)]) (.cons p2 (.cons p5 (.cons p367 (.cons p1046263 .nil)))) (by decide +kernel)
private theorem row15490 : Covered 15490 15491 :=
  one (certified_pair (j:=15490) (d:=57) p3839785097 p3839785211 (by decide +kernel))
private theorem p691 : Nat.Prime 691 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 .nil)))) (by decide +kernel)
private theorem p6911 : Nat.Prime 6911 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (691, 1)]) (.cons p2 (.cons p5 (.cons p691 .nil))) (by decide +kernel)
private theorem p1009007 : Nat.Prime 1009007 :=
  certified_prime (a:=10) (f:=[(2, 1), (73, 1), (6911, 1)]) (.cons p2 (.cons p73 (.cons p6911 .nil))) (by decide +kernel)
private theorem p3840280643 : Nat.Prime 3840280643 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (173, 1), (1009007, 1)]) (.cons p2 (.cons p11 (.cons p173 (.cons p1009007 .nil)))) (by decide +kernel)
private theorem p48119 : Nat.Prime 48119 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 2), (491, 1)]) (.cons p2 (.cons p7 (.cons p491 .nil))) (by decide +kernel)
private theorem p3840281153 : Nat.Prime 3840281153 :=
  certified_prime (a:=3) (f:=[(2, 6), (29, 1), (43, 1), (48119, 1)]) (.cons p2 (.cons p29 (.cons p43 (.cons p48119 .nil)))) (by decide +kernel)
private theorem row15491 : Covered 15491 15492 :=
  one (certified_pair (j:=15491) (d:=255) p3840280643 p3840281153 (by decide +kernel))
private theorem p1801 : Nat.Prime 1801 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p683 : Nat.Prime 683 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (31, 1)]) (.cons p2 (.cons p11 (.cons p31 .nil))) (by decide +kernel)
private theorem p1367 : Nat.Prime 1367 :=
  certified_prime (a:=5) (f:=[(2, 1), (683, 1)]) (.cons p2 (.cons p683 .nil)) (by decide +kernel)
private theorem p35543 : Nat.Prime 35543 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (1367, 1)]) (.cons p2 (.cons p13 (.cons p1367 .nil))) (by decide +kernel)
private theorem p3840776581 : Nat.Prime 3840776581 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (1801, 1), (35543, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1801 (.cons p35543 .nil))))) (by decide +kernel)
private theorem p907 : Nat.Prime 907 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p151 .nil))) (by decide +kernel)
private theorem p5443 : Nat.Prime 5443 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (907, 1)]) (.cons p2 (.cons p3 (.cons p907 .nil))) (by decide +kernel)
private theorem p213376487 : Nat.Prime 213376487 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (1153, 1), (5443, 1)]) (.cons p2 (.cons p17 (.cons p1153 (.cons p5443 .nil)))) (by decide +kernel)
private theorem p3840776767 : Nat.Prime 3840776767 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (213376487, 1)]) (.cons p2 (.cons p3 (.cons p213376487 .nil))) (by decide +kernel)
private theorem row15492 : Covered 15492 15493 :=
  one (certified_pair (j:=15492) (d:=93) p3840776581 p3840776767 (by decide +kernel))
private theorem p86077 : Nat.Prime 86077 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 3), (797, 1)]) (.cons p2 (.cons p3 (.cons p797 .nil))) (by decide +kernel)
private theorem p3841272203 : Nat.Prime 3841272203 :=
  certified_prime (a:=2) (f:=[(2, 1), (53, 1), (421, 1), (86077, 1)]) (.cons p2 (.cons p53 (.cons p421 (.cons p86077 .nil)))) (by decide +kernel)
private theorem p4243 : Nat.Prime 4243 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p101 .nil)))) (by decide +kernel)
private theorem p3841272761 : Nat.Prime 3841272761 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (13, 1), (1741, 1), (4243, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p1741 (.cons p4243 .nil))))) (by decide +kernel)
private theorem row15493 : Covered 15493 15494 :=
  one (certified_pair (j:=15493) (d:=279) p3841272203 p3841272761 (by decide +kernel))
private theorem p21727 : Nat.Prime 21727 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (17, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p71 .nil)))) (by decide +kernel)
private theorem p54882403 : Nat.Prime 54882403 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (421, 1), (21727, 1)]) (.cons p2 (.cons p3 (.cons p421 (.cons p21727 .nil)))) (by decide +kernel)
private theorem p3841768211 : Nat.Prime 3841768211 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (54882403, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p54882403 .nil)))) (by decide +kernel)
private theorem p40018421 : Nat.Prime 40018421 :=
  certified_prime (a:=10) (f:=[(2, 2), (5, 1), (13, 1), (149, 1), (1033, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p149 (.cons p1033 .nil))))) (by decide +kernel)
private theorem p240110527 : Nat.Prime 240110527 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (40018421, 1)]) (.cons p2 (.cons p3 (.cons p40018421 .nil))) (by decide +kernel)
private theorem p3841768433 : Nat.Prime 3841768433 :=
  certified_prime (a:=3) (f:=[(2, 4), (240110527, 1)]) (.cons p2 (.cons p240110527 .nil)) (by decide +kernel)
private theorem row15494 : Covered 15494 15495 :=
  one (certified_pair (j:=15494) (d:=111) p3841768211 p3841768433 (by decide +kernel))
private theorem p3842263849 : Nat.Prime 3842263849 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (349, 1), (647, 1), (709, 1)]) (.cons p2 (.cons p3 (.cons p349 (.cons p647 (.cons p709 .nil))))) (by decide +kernel)
private theorem p7297 : Nat.Prime 7297 :=
  certified_prime (a:=5) (f:=[(2, 7), (3, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p19 .nil))) (by decide +kernel)
private theorem p3842264539 : Nat.Prime 3842264539 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 3), (7, 2), (199, 1), (7297, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p199 (.cons p7297 .nil))))) (by decide +kernel)
private theorem row15495 : Covered 15495 15496 :=
  one (certified_pair (j:=15495) (d:=345) p3842263849 p3842264539 (by decide +kernel))
private theorem p177511 : Nat.Prime 177511 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (61, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p61 (.cons p97 .nil))))) (by decide +kernel)
private theorem p2130133 : Nat.Prime 2130133 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (177511, 1)]) (.cons p2 (.cons p3 (.cons p177511 .nil))) (by decide +kernel)
private theorem p3842759933 : Nat.Prime 3842759933 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (41, 1), (2130133, 1)]) (.cons p2 (.cons p11 (.cons p41 (.cons p2130133 .nil)))) (by decide +kernel)
private theorem p47947 : Nat.Prime 47947 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (61, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p131 .nil)))) (by decide +kernel)
private theorem p3842760263 : Nat.Prime 3842760263 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (3643, 1), (47947, 1)]) (.cons p2 (.cons p11 (.cons p3643 (.cons p47947 .nil)))) (by decide +kernel)
private theorem row15496 : Covered 15496 15497 :=
  one (certified_pair (j:=15496) (d:=165) p3842759933 p3842760263 (by decide +kernel))
private theorem p5711 : Nat.Prime 5711 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 1), (571, 1)]) (.cons p2 (.cons p5 (.cons p571 .nil))) (by decide +kernel)
private theorem p11423 : Nat.Prime 11423 :=
  certified_prime (a:=5) (f:=[(2, 1), (5711, 1)]) (.cons p2 (.cons p5711 .nil)) (by decide +kernel)
private theorem p365537 : Nat.Prime 365537 :=
  certified_prime (a:=3) (f:=[(2, 5), (11423, 1)]) (.cons p2 (.cons p11423 .nil)) (by decide +kernel)
private theorem p3843256019 : Nat.Prime 3843256019 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (751, 1), (365537, 1)]) (.cons p2 (.cons p7 (.cons p751 (.cons p365537 .nil)))) (by decide +kernel)
private theorem p240203503 : Nat.Prime 240203503 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 3), (7, 1), (11, 1), (41, 1), (1409, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p41 (.cons p1409 .nil)))))) (by decide +kernel)
private theorem p3843256049 : Nat.Prime 3843256049 :=
  certified_prime (a:=3) (f:=[(2, 4), (240203503, 1)]) (.cons p2 (.cons p240203503 .nil)) (by decide +kernel)
private theorem row15497 : Covered 15497 15498 :=
  one (certified_pair (j:=15497) (d:=15) p3843256019 p3843256049 (by decide +kernel))
private theorem p3843751297 : Nat.Prime 3843751297 :=
  certified_prime (a:=10) (f:=[(2, 7), (3, 1), (7, 4), (11, 1), (379, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p379 .nil))))) (by decide +kernel)
private theorem p274123 : Nat.Prime 274123 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (97, 1), (157, 1)]) (.cons p2 (.cons p3 (.cons p97 (.cons p157 .nil)))) (by decide +kernel)
private theorem p3843752707 : Nat.Prime 3843752707 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (19, 1), (41, 1), (274123, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p41 (.cons p274123 .nil))))) (by decide +kernel)
private theorem row15498 : Covered 15498 15499 :=
  one (certified_pair (j:=15498) (d:=705) p3843751297 p3843752707 (by decide +kernel))
private theorem p3844247831 : Nat.Prime 3844247831 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (23, 1), (29, 1), (37, 2), (421, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p29 (.cons p37 (.cons p421 .nil)))))) (by decide +kernel)
private theorem p3853 : Nat.Prime 3853 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (107, 1)]) (.cons p2 (.cons p3 (.cons p107 .nil))) (by decide +kernel)
private theorem p1756969 : Nat.Prime 1756969 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (19, 1), (3853, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p3853 .nil)))) (by decide +kernel)
private theorem p3844248173 : Nat.Prime 3844248173 :=
  certified_prime (a:=2) (f:=[(2, 2), (547, 1), (1756969, 1)]) (.cons p2 (.cons p547 (.cons p1756969 .nil))) (by decide +kernel)
private theorem row15499 : Covered 15499 15500 :=
  one (certified_pair (j:=15499) (d:=171) p3844247831 p3844248173 (by decide +kernel))
private theorem p4817 : Nat.Prime 4817 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (43, 1)]) (.cons p2 (.cons p7 (.cons p43 .nil))) (by decide +kernel)
private theorem p529871 : Nat.Prime 529871 :=
  certified_prime (a:=22) (f:=[(2, 1), (5, 1), (11, 1), (4817, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p4817 .nil)))) (by decide +kernel)
private theorem p3844743977 : Nat.Prime 3844743977 :=
  certified_prime (a:=3) (f:=[(2, 3), (907, 1), (529871, 1)]) (.cons p2 (.cons p907 (.cons p529871 .nil))) (by decide +kernel)
private theorem p757 : Nat.Prime 757 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p2496587 : Nat.Prime 2496587 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (97, 1), (757, 1)]) (.cons p2 (.cons p17 (.cons p97 (.cons p757 .nil)))) (by decide +kernel)
private theorem p34952219 : Nat.Prime 34952219 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (2496587, 1)]) (.cons p2 (.cons p7 (.cons p2496587 .nil))) (by decide +kernel)
private theorem p3844744091 : Nat.Prime 3844744091 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (34952219, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p34952219 .nil)))) (by decide +kernel)
private theorem row15500 : Covered 15500 15501 :=
  one (certified_pair (j:=15500) (d:=57) p3844743977 p3844744091 (by decide +kernel))
private theorem p1723 : Nat.Prime 1723 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p41 .nil)))) (by decide +kernel)
private theorem p15258889 : Nat.Prime 15258889 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 3), (41, 1), (1723, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p1723 .nil)))) (by decide +kernel)
private theorem p3845240029 : Nat.Prime 3845240029 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (7, 1), (15258889, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p15258889 .nil)))) (by decide +kernel)
private theorem p5167 : Nat.Prime 5167 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (7, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p41 .nil)))) (by decide +kernel)
private theorem p37698433 : Nat.Prime 37698433 :=
  certified_prime (a:=5) (f:=[(2, 7), (3, 1), (19, 1), (5167, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p5167 .nil)))) (by decide +kernel)
private theorem p3845240167 : Nat.Prime 3845240167 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (37698433, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p37698433 .nil)))) (by decide +kernel)
private theorem row15501 : Covered 15501 15502 :=
  one (certified_pair (j:=15501) (d:=69) p3845240029 p3845240167 (by decide +kernel))
private theorem p4523 : Nat.Prime 4523 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (17, 1), (19, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p19 .nil)))) (by decide +kernel)
private theorem p241 : Nat.Prime 241 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p60733 : Nat.Prime 60733 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (7, 1), (241, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p241 .nil)))) (by decide +kernel)
private theorem p3845735027 : Nat.Prime 3845735027 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (4523, 1), (60733, 1)]) (.cons p2 (.cons p7 (.cons p4523 (.cons p60733 .nil)))) (by decide +kernel)
private theorem p673 : Nat.Prime 673 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p2551 : Nat.Prime 2551 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 2), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p71429 : Nat.Prime 71429 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (2551, 1)]) (.cons p2 (.cons p7 (.cons p2551 .nil))) (by decide +kernel)
private theorem p3845737361 : Nat.Prime 3845737361 :=
  certified_prime (a:=6) (f:=[(2, 4), (5, 1), (673, 1), (71429, 1)]) (.cons p2 (.cons p5 (.cons p673 (.cons p71429 .nil)))) (by decide +kernel)
private theorem row15502 : Covered 15502 15503 :=
  one (certified_pair (j:=15502) (d:=1167) p3845735027 p3845737361 (by decide +kernel))
private theorem p67537 : Nat.Prime 67537 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (7, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p67 .nil)))) (by decide +kernel)
private theorem p3846232151 : Nat.Prime 3846232151 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 2), (17, 1), (67, 1), (67537, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p67 (.cons p67537 .nil))))) (by decide +kernel)
private theorem p22894241 : Nat.Prime 22894241 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (17, 1), (19, 1), (443, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p19 (.cons p443 .nil))))) (by decide +kernel)
private theorem p961558123 : Nat.Prime 961558123 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (22894241, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p22894241 .nil)))) (by decide +kernel)
private theorem p3846232493 : Nat.Prime 3846232493 :=
  certified_prime (a:=2) (f:=[(2, 2), (961558123, 1)]) (.cons p2 (.cons p961558123 .nil)) (by decide +kernel)
private theorem row15503 : Covered 15503 15504 :=
  one (certified_pair (j:=15503) (d:=171) p3846232151 p3846232493 (by decide +kernel))
private theorem p641121361 : Nat.Prime 641121361 :=
  certified_prime (a:=14) (f:=[(2, 4), (3, 1), (5, 1), (11, 1), (47, 1), (5167, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p47 (.cons p5167 .nil)))))) (by decide +kernel)
private theorem p3846728167 : Nat.Prime 3846728167 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (641121361, 1)]) (.cons p2 (.cons p3 (.cons p641121361 .nil))) (by decide +kernel)
private theorem p14551 : Nat.Prime 14551 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (97, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p97 .nil)))) (by decide +kernel)
private theorem p145511 : Nat.Prime 145511 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (14551, 1)]) (.cons p2 (.cons p5 (.cons p14551 .nil))) (by decide +kernel)
private theorem p3846728797 : Nat.Prime 3846728797 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (2203, 1), (145511, 1)]) (.cons p2 (.cons p3 (.cons p2203 (.cons p145511 .nil)))) (by decide +kernel)
private theorem row15504 : Covered 15504 15505 :=
  one (certified_pair (j:=15504) (d:=315) p3846728167 p3846728797 (by decide +kernel))
private theorem p743 : Nat.Prime 743 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (53, 1)]) (.cons p2 (.cons p7 (.cons p53 .nil))) (by decide +kernel)
private theorem p1487 : Nat.Prime 1487 :=
  certified_prime (a:=5) (f:=[(2, 1), (743, 1)]) (.cons p2 (.cons p743 .nil)) (by decide +kernel)
private theorem p8923 : Nat.Prime 8923 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1487, 1)]) (.cons p2 (.cons p3 (.cons p1487 .nil))) (by decide +kernel)
private theorem p196307 : Nat.Prime 196307 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (8923, 1)]) (.cons p2 (.cons p11 (.cons p8923 .nil))) (by decide +kernel)
private theorem p3847224587 : Nat.Prime 3847224587 :=
  certified_prime (a:=2) (f:=[(2, 1), (41, 1), (239, 1), (196307, 1)]) (.cons p2 (.cons p41 (.cons p239 (.cons p196307 .nil)))) (by decide +kernel)
private theorem p882391 : Nat.Prime 882391 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (67, 1), (439, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p67 (.cons p439 .nil))))) (by decide +kernel)
private theorem p3847224761 : Nat.Prime 3847224761 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (109, 1), (882391, 1)]) (.cons p2 (.cons p5 (.cons p109 (.cons p882391 .nil)))) (by decide +kernel)
private theorem row15505 : Covered 15505 15506 :=
  one (certified_pair (j:=15505) (d:=87) p3847224587 p3847224761 (by decide +kernel))
private theorem p10333 : Nat.Prime 10333 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (7, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p41 .nil)))) (by decide +kernel)
private theorem p5641819 : Nat.Prime 5641819 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (13, 1), (10333, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p10333 .nil))))) (by decide +kernel)
private theorem p3847720559 : Nat.Prime 3847720559 :=
  certified_prime (a:=13) (f:=[(2, 1), (11, 1), (31, 1), (5641819, 1)]) (.cons p2 (.cons p11 (.cons p31 (.cons p5641819 .nil)))) (by decide +kernel)
private theorem p937 : Nat.Prime 937 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p28111 : Nat.Prime 28111 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (937, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p937 .nil)))) (by decide +kernel)
private theorem p3847721237 : Nat.Prime 3847721237 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (1801, 1), (28111, 1)]) (.cons p2 (.cons p19 (.cons p1801 (.cons p28111 .nil)))) (by decide +kernel)
private theorem row15506 : Covered 15506 15507 :=
  one (certified_pair (j:=15506) (d:=339) p3847720559 p3847721237 (by decide +kernel))
private theorem p1471031 : Nat.Prime 1471031 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (11, 1), (43, 1), (311, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p43 (.cons p311 .nil))))) (by decide +kernel)
private theorem p3848217097 : Nat.Prime 3848217097 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (109, 1), (1471031, 1)]) (.cons p2 (.cons p3 (.cons p109 (.cons p1471031 .nil)))) (by decide +kernel)
private theorem p42757969 : Nat.Prime 42757969 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 1), (11, 1), (47, 1), (1723, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p47 (.cons p1723 .nil))))) (by decide +kernel)
private theorem p3848217211 : Nat.Prime 3848217211 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (42757969, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p42757969 .nil)))) (by decide +kernel)
private theorem row15507 : Covered 15507 15508 :=
  one (certified_pair (j:=15507) (d:=57) p3848217097 p3848217211 (by decide +kernel))
private theorem p7576207 : Nat.Prime 7576207 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (191, 1), (601, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p191 (.cons p601 .nil))))) (by decide +kernel)
private theorem p3848713157 : Nat.Prime 3848713157 :=
  certified_prime (a:=2) (f:=[(2, 2), (127, 1), (7576207, 1)]) (.cons p2 (.cons p127 (.cons p7576207 .nil))) (by decide +kernel)
private theorem p5783 : Nat.Prime 5783 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 2), (59, 1)]) (.cons p2 (.cons p7 (.cons p59 .nil))) (by decide +kernel)
private theorem p3848713727 : Nat.Prime 3848713727 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (13, 2), (179, 1), (5783, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p179 (.cons p5783 .nil))))) (by decide +kernel)
private theorem row15508 : Covered 15508 15509 :=
  one (certified_pair (j:=15508) (d:=285) p3848713157 p3848713727 (by decide +kernel))
private theorem p8669 : Nat.Prime 8669 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (197, 1)]) (.cons p2 (.cons p11 (.cons p197 .nil))) (by decide +kernel)
private theorem p3849209381 : Nat.Prime 3849209381 :=
  certified_prime (a:=7) (f:=[(2, 2), (5, 1), (149, 2), (8669, 1)]) (.cons p2 (.cons p5 (.cons p149 (.cons p8669 .nil)))) (by decide +kernel)
private theorem p1361 : Nat.Prime 1361 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p17 .nil))) (by decide +kernel)
private theorem p3849210143 : Nat.Prime 3849210143 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (193, 1), (431, 1), (1361, 1)]) (.cons p2 (.cons p17 (.cons p193 (.cons p431 (.cons p1361 .nil))))) (by decide +kernel)
private theorem row15509 : Covered 15509 15510 :=
  one (certified_pair (j:=15509) (d:=381) p3849209381 p3849210143 (by decide +kernel))
private theorem p5728729 : Nat.Prime 5728729 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (17, 1), (19, 1), (739, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p19 (.cons p739 .nil))))) (by decide +kernel)
private theorem p3849705889 : Nat.Prime 3849705889 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 1), (7, 1), (5728729, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p5728729 .nil)))) (by decide +kernel)
private theorem p4513 : Nat.Prime 4513 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p8363 : Nat.Prime 8363 :=
  certified_prime (a:=2) (f:=[(2, 1), (37, 1), (113, 1)]) (.cons p2 (.cons p37 (.cons p113 .nil))) (by decide +kernel)
private theorem p3849706339 : Nat.Prime 3849706339 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (4513, 1), (8363, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p4513 (.cons p8363 .nil))))) (by decide +kernel)
private theorem row15510 : Covered 15510 15511 :=
  one (certified_pair (j:=15510) (d:=225) p3849705889 p3849706339 (by decide +kernel))
private theorem p585493 : Nat.Prime 585493 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (97, 1), (503, 1)]) (.cons p2 (.cons p3 (.cons p97 (.cons p503 .nil)))) (by decide +kernel)
private theorem p14051833 : Nat.Prime 14051833 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (585493, 1)]) (.cons p2 (.cons p3 (.cons p585493 .nil))) (by decide +kernel)
private theorem p3850202243 : Nat.Prime 3850202243 :=
  certified_prime (a:=2) (f:=[(2, 1), (137, 1), (14051833, 1)]) (.cons p2 (.cons p137 (.cons p14051833 .nil))) (by decide +kernel)
private theorem p3850202753 : Nat.Prime 3850202753 :=
  certified_prime (a:=3) (f:=[(2, 7), (11, 1), (571, 1), (4789, 1)]) (.cons p2 (.cons p11 (.cons p571 (.cons p4789 .nil)))) (by decide +kernel)
private theorem row15511 : Covered 15511 15512 :=
  one (certified_pair (j:=15511) (d:=255) p3850202243 p3850202753 (by decide +kernel))
private theorem p3917 : Nat.Prime 3917 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (89, 1)]) (.cons p2 (.cons p11 (.cons p89 .nil))) (by decide +kernel)
private theorem p31337 : Nat.Prime 31337 :=
  certified_prime (a:=3) (f:=[(2, 3), (3917, 1)]) (.cons p2 (.cons p3917 .nil)) (by decide +kernel)
private theorem p626741 : Nat.Prime 626741 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (31337, 1)]) (.cons p2 (.cons p5 (.cons p31337 .nil))) (by decide +kernel)
private theorem p3760447 : Nat.Prime 3760447 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (626741, 1)]) (.cons p2 (.cons p3 (.cons p626741 .nil))) (by decide +kernel)
private theorem p3850697729 : Nat.Prime 3850697729 :=
  certified_prime (a:=3) (f:=[(2, 10), (3760447, 1)]) (.cons p2 (.cons p3760447 .nil)) (by decide +kernel)
private theorem p1613 : Nat.Prime 1613 :=
  certified_prime (a:=3) (f:=[(2, 2), (13, 1), (31, 1)]) (.cons p2 (.cons p13 (.cons p31 .nil))) (by decide +kernel)
private theorem p225821 : Nat.Prime 225821 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (7, 1), (1613, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p1613 .nil)))) (by decide +kernel)
private theorem p9484483 : Nat.Prime 9484483 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (225821, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p225821 .nil)))) (by decide +kernel)
private theorem p3850700099 : Nat.Prime 3850700099 :=
  certified_prime (a:=6) (f:=[(2, 1), (7, 1), (29, 1), (9484483, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p9484483 .nil)))) (by decide +kernel)
private theorem row15512 : Covered 15512 15513 :=
  one (certified_pair (j:=15512) (d:=1185) p3850697729 p3850700099 (by decide +kernel))
private theorem p44773 : Nat.Prime 44773 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (13, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p41 .nil))))) (by decide +kernel)
private theorem p5014577 : Nat.Prime 5014577 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (44773, 1)]) (.cons p2 (.cons p7 (.cons p44773 .nil))) (by decide +kernel)
private theorem p641865857 : Nat.Prime 641865857 :=
  certified_prime (a:=3) (f:=[(2, 7), (5014577, 1)]) (.cons p2 (.cons p5014577 .nil)) (by decide +kernel)
private theorem p3851195143 : Nat.Prime 3851195143 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (641865857, 1)]) (.cons p2 (.cons p3 (.cons p641865857 .nil))) (by decide +kernel)
private theorem p823 : Nat.Prime 823 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p137 .nil))) (by decide +kernel)
private theorem p25997 : Nat.Prime 25997 :=
  certified_prime (a:=2) (f:=[(2, 2), (67, 1), (97, 1)]) (.cons p2 (.cons p67 (.cons p97 .nil))) (by decide +kernel)
private theorem p3851195581 : Nat.Prime 3851195581 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (823, 1), (25997, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p823 (.cons p25997 .nil))))) (by decide +kernel)
private theorem row15513 : Covered 15513 15514 :=
  one (certified_pair (j:=15513) (d:=219) p3851195143 p3851195581 (by decide +kernel))
private theorem p876181 : Nat.Prime 876181 :=
  certified_prime (a:=21) (f:=[(2, 2), (3, 1), (5, 1), (17, 1), (859, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p859 .nil))))) (by decide +kernel)
private theorem p3851691677 : Nat.Prime 3851691677 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (157, 1), (876181, 1)]) (.cons p2 (.cons p7 (.cons p157 (.cons p876181 .nil)))) (by decide +kernel)
private theorem p256301 : Nat.Prime 256301 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (11, 1), (233, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p233 .nil)))) (by decide +kernel)
private theorem p6663827 : Nat.Prime 6663827 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (256301, 1)]) (.cons p2 (.cons p13 (.cons p256301 .nil))) (by decide +kernel)
private theorem p3851692007 : Nat.Prime 3851692007 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 2), (6663827, 1)]) (.cons p2 (.cons p17 (.cons p6663827 .nil))) (by decide +kernel)
private theorem row15514 : Covered 15514 15515 :=
  one (certified_pair (j:=15514) (d:=165) p3851691677 p3851692007 (by decide +kernel))
private theorem p9859 : Nat.Prime 9859 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (31, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p53 .nil)))) (by decide +kernel)
private theorem p4357679 : Nat.Prime 4357679 :=
  certified_prime (a:=7) (f:=[(2, 1), (13, 1), (17, 1), (9859, 1)]) (.cons p2 (.cons p13 (.cons p17 (.cons p9859 .nil)))) (by decide +kernel)
private theorem p3852188237 : Nat.Prime 3852188237 :=
  certified_prime (a:=5) (f:=[(2, 2), (13, 1), (17, 1), (4357679, 1)]) (.cons p2 (.cons p13 (.cons p17 (.cons p4357679 .nil)))) (by decide +kernel)
private theorem p359 : Nat.Prime 359 :=
  certified_prime (a:=7) (f:=[(2, 1), (179, 1)]) (.cons p2 (.cons p179 .nil)) (by decide +kernel)
private theorem p1399 : Nat.Prime 1399 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 1), (233, 1)]) (.cons p2 (.cons p3 (.cons p233 .nil))) (by decide +kernel)
private theorem p3852188471 : Nat.Prime 3852188471 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (13, 1), (59, 1), (359, 1), (1399, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p59 (.cons p359 (.cons p1399 .nil)))))) (by decide +kernel)
private theorem row15515 : Covered 15515 15516 :=
  one (certified_pair (j:=15515) (d:=117) p3852188237 p3852188471 (by decide +kernel))
private theorem p7069 : Nat.Prime 7069 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (19, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p31 .nil)))) (by decide +kernel)
private theorem p28277 : Nat.Prime 28277 :=
  certified_prime (a:=2) (f:=[(2, 2), (7069, 1)]) (.cons p2 (.cons p7069 .nil)) (by decide +kernel)
private theorem p3852684697 : Nat.Prime 3852684697 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (7, 1), (811, 1), (28277, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p811 (.cons p28277 .nil))))) (by decide +kernel)
private theorem p3567301 : Nat.Prime 3567301 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 2), (11, 1), (23, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p23 (.cons p47 .nil)))))) (by decide +kernel)
private theorem p214038061 : Nat.Prime 214038061 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (3567301, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p3567301 .nil)))) (by decide +kernel)
private theorem p3852685099 : Nat.Prime 3852685099 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (214038061, 1)]) (.cons p2 (.cons p3 (.cons p214038061 .nil))) (by decide +kernel)
private theorem row15516 : Covered 15516 15517 :=
  one (certified_pair (j:=15516) (d:=201) p3852684697 p3852685099 (by decide +kernel))
private theorem p317 : Nat.Prime 317 :=
  certified_prime (a:=2) (f:=[(2, 2), (79, 1)]) (.cons p2 (.cons p79 .nil)) (by decide +kernel)
private theorem p1228693 : Nat.Prime 1228693 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (17, 1), (19, 1), (317, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p19 (.cons p317 .nil))))) (by decide +kernel)
private theorem p137613617 : Nat.Prime 137613617 :=
  certified_prime (a:=5) (f:=[(2, 4), (7, 1), (1228693, 1)]) (.cons p2 (.cons p7 (.cons p1228693 .nil))) (by decide +kernel)
private theorem p1926590639 : Nat.Prime 1926590639 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (137613617, 1)]) (.cons p2 (.cons p7 (.cons p137613617 .nil))) (by decide +kernel)
private theorem p3853181279 : Nat.Prime 3853181279 :=
  certified_prime (a:=17) (f:=[(2, 1), (1926590639, 1)]) (.cons p2 (.cons p1926590639 .nil)) (by decide +kernel)
private theorem p1229 : Nat.Prime 1229 :=
  certified_prime (a:=2) (f:=[(2, 2), (307, 1)]) (.cons p2 (.cons p307 .nil)) (by decide +kernel)
private theorem p3200317 : Nat.Prime 3200317 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (31, 1), (1229, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 (.cons p1229 .nil))))) (by decide +kernel)
private theorem p3853181669 : Nat.Prime 3853181669 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (43, 1), (3200317, 1)]) (.cons p2 (.cons p7 (.cons p43 (.cons p3200317 .nil)))) (by decide +kernel)
private theorem row15517 : Covered 15517 15518 :=
  one (certified_pair (j:=15517) (d:=195) p3853181279 p3853181669 (by decide +kernel))
private theorem p97021 : Nat.Prime 97021 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (7, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 .nil))))) (by decide +kernel)
private theorem p1164253 : Nat.Prime 1164253 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (97021, 1)]) (.cons p2 (.cons p3 (.cons p97021 .nil))) (by decide +kernel)
private theorem p3853677431 : Nat.Prime 3853677431 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (331, 1), (1164253, 1)]) (.cons p2 (.cons p5 (.cons p331 (.cons p1164253 .nil)))) (by decide +kernel)
private theorem p28657 : Nat.Prime 28657 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (199, 1)]) (.cons p2 (.cons p3 (.cons p199 .nil))) (by decide +kernel)
private theorem p33619 : Nat.Prime 33619 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (431, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p431 .nil)))) (by decide +kernel)
private theorem p3853678733 : Nat.Prime 3853678733 :=
  certified_prime (a:=2) (f:=[(2, 2), (28657, 1), (33619, 1)]) (.cons p2 (.cons p28657 (.cons p33619 .nil))) (by decide +kernel)
private theorem row15518 : Covered 15518 15519 :=
  one (certified_pair (j:=15518) (d:=651) p3853677431 p3853678733 (by decide +kernel))
private theorem p4583 : Nat.Prime 4583 :=
  certified_prime (a:=5) (f:=[(2, 1), (29, 1), (79, 1)]) (.cons p2 (.cons p29 (.cons p79 .nil))) (by decide +kernel)
private theorem p3854174677 : Nat.Prime 3854174677 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (23, 1), (277, 1), (4583, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p23 (.cons p277 (.cons p4583 .nil)))))) (by decide +kernel)
private theorem p49412497 : Nat.Prime 49412497 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (7, 1), (199, 1), (739, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p199 (.cons p739 .nil))))) (by decide +kernel)
private theorem p3854174767 : Nat.Prime 3854174767 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (49412497, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p49412497 .nil)))) (by decide +kernel)
private theorem row15519 : Covered 15519 15520 :=
  one (certified_pair (j:=15519) (d:=45) p3854174677 p3854174767 (by decide +kernel))
private theorem p3517 : Nat.Prime 3517 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (293, 1)]) (.cons p2 (.cons p3 (.cons p293 .nil))) (by decide +kernel)
private theorem p35171 : Nat.Prime 35171 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (3517, 1)]) (.cons p2 (.cons p5 (.cons p3517 .nil))) (by decide +kernel)
private theorem p761 : Nat.Prime 761 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (19, 1)]) (.cons p2 (.cons p5 (.cons p19 .nil))) (by decide +kernel)
private theorem p9133 : Nat.Prime 9133 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (761, 1)]) (.cons p2 (.cons p3 (.cons p761 .nil))) (by decide +kernel)
private theorem p54799 : Nat.Prime 54799 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (9133, 1)]) (.cons p2 (.cons p3 (.cons p9133 .nil))) (by decide +kernel)
private theorem p3854671259 : Nat.Prime 3854671259 :=
  certified_prime (a:=2) (f:=[(2, 1), (35171, 1), (54799, 1)]) (.cons p2 (.cons p35171 (.cons p54799 .nil))) (by decide +kernel)
private theorem p29741 : Nat.Prime 29741 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (1487, 1)]) (.cons p2 (.cons p5 (.cons p1487 .nil))) (by decide +kernel)
private theorem p3854671529 : Nat.Prime 3854671529 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (953, 1), (29741, 1)]) (.cons p2 (.cons p17 (.cons p953 (.cons p29741 .nil)))) (by decide +kernel)
private theorem row15520 : Covered 15520 15521 :=
  one (certified_pair (j:=15520) (d:=135) p3854671259 p3854671529 (by decide +kernel))
private theorem p3855168059 : Nat.Prime 3855168059 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (19, 1), (127, 1), (139, 1), (821, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p127 (.cons p139 (.cons p821 .nil)))))) (by decide +kernel)
private theorem p148367 : Nat.Prime 148367 :=
  certified_prime (a:=5) (f:=[(2, 1), (31, 1), (2393, 1)]) (.cons p2 (.cons p31 (.cons p2393 .nil))) (by decide +kernel)
private theorem p481896017 : Nat.Prime 481896017 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (29, 1), (148367, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p148367 .nil)))) (by decide +kernel)
private theorem p3855168137 : Nat.Prime 3855168137 :=
  certified_prime (a:=3) (f:=[(2, 3), (481896017, 1)]) (.cons p2 (.cons p481896017 .nil)) (by decide +kernel)
private theorem row15521 : Covered 15521 15522 :=
  one (certified_pair (j:=15521) (d:=39) p3855168059 p3855168137 (by decide +kernel))
private theorem p5400089 : Nat.Prime 5400089 :=
  certified_prime (a:=3) (f:=[(2, 3), (337, 1), (2003, 1)]) (.cons p2 (.cons p337 (.cons p2003 .nil))) (by decide +kernel)
private theorem p3855663547 : Nat.Prime 3855663547 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (7, 1), (17, 1), (5400089, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p5400089 .nil))))) (by decide +kernel)
private theorem p22159 : Nat.Prime 22159 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (1231, 1)]) (.cons p2 (.cons p3 (.cons p1231 .nil))) (by decide +kernel)
private theorem p32130551 : Nat.Prime 32130551 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 2), (29, 1), (22159, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p22159 .nil)))) (by decide +kernel)
private theorem p3855666121 : Nat.Prime 3855666121 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (32130551, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p32130551 .nil)))) (by decide +kernel)
private theorem row15522 : Covered 15522 15523 :=
  one (certified_pair (j:=15522) (d:=1287) p3855663547 p3855666121 (by decide +kernel))
private theorem p10039 : Nat.Prime 10039 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (239, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p239 .nil)))) (by decide +kernel)
private theorem p27437 : Nat.Prime 27437 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 3)]) (.cons p2 (.cons p19 .nil)) (by decide +kernel)
private theorem p3856160603 : Nat.Prime 3856160603 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (10039, 1), (27437, 1)]) (.cons p2 (.cons p7 (.cons p10039 (.cons p27437 .nil)))) (by decide +kernel)
private theorem p1249 : Nat.Prime 1249 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p3856162601 : Nat.Prime 3856162601 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (43, 1), (359, 1), (1249, 1)]) (.cons p2 (.cons p5 (.cons p43 (.cons p359 (.cons p1249 .nil))))) (by decide +kernel)
private theorem row15523 : Covered 15523 15524 :=
  one (certified_pair (j:=15523) (d:=999) p3856160603 p3856162601 (by decide +kernel))
private theorem p15541 : Nat.Prime 15541 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p37 .nil))))) (by decide +kernel)
private theorem p1025707 : Nat.Prime 1025707 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (15541, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p15541 .nil)))) (by decide +kernel)
private theorem p3856658321 : Nat.Prime 3856658321 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (47, 1), (1025707, 1)]) (.cons p2 (.cons p5 (.cons p47 (.cons p1025707 .nil)))) (by decide +kernel)
private theorem p719 : Nat.Prime 719 :=
  certified_prime (a:=11) (f:=[(2, 1), (359, 1)]) (.cons p2 (.cons p359 .nil)) (by decide +kernel)
private theorem p67049 : Nat.Prime 67049 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 2), (29, 1)]) (.cons p2 (.cons p17 (.cons p29 .nil))) (by decide +kernel)
private theorem p1928329241 : Nat.Prime 1928329241 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (719, 1), (67049, 1)]) (.cons p2 (.cons p5 (.cons p719 (.cons p67049 .nil)))) (by decide +kernel)
private theorem p3856658483 : Nat.Prime 3856658483 :=
  certified_prime (a:=2) (f:=[(2, 1), (1928329241, 1)]) (.cons p2 (.cons p1928329241 .nil)) (by decide +kernel)
private theorem row15524 : Covered 15524 15525 :=
  one (certified_pair (j:=15524) (d:=81) p3856658321 p3856658483 (by decide +kernel))
private theorem p3857155051 : Nat.Prime 3857155051 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (7, 3), (61, 1), (1229, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p61 (.cons p1229 .nil)))))) (by decide +kernel)
private theorem p3527 : Nat.Prime 3527 :=
  certified_prime (a:=5) (f:=[(2, 1), (41, 1), (43, 1)]) (.cons p2 (.cons p41 (.cons p43 .nil))) (by decide +kernel)
private theorem p3857155417 : Nat.Prime 3857155417 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (61, 1), (83, 1), (3527, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p83 (.cons p3527 .nil))))) (by decide +kernel)
private theorem row15525 : Covered 15525 15526 :=
  one (certified_pair (j:=15525) (d:=183) p3857155051 p3857155417 (by decide +kernel))
private theorem p463 : Nat.Prime 463 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p5557 : Nat.Prime 5557 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (463, 1)]) (.cons p2 (.cons p3 (.cons p463 .nil))) (by decide +kernel)
private theorem p33343 : Nat.Prime 33343 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5557, 1)]) (.cons p2 (.cons p3 (.cons p5557 .nil))) (by decide +kernel)
private theorem p3857651729 : Nat.Prime 3857651729 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (1033, 1), (33343, 1)]) (.cons p2 (.cons p7 (.cons p1033 (.cons p33343 .nil)))) (by decide +kernel)
private theorem p1151 : Nat.Prime 1151 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 2), (23, 1)]) (.cons p2 (.cons p5 (.cons p23 .nil))) (by decide +kernel)
private theorem p853 : Nat.Prime 853 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p71 .nil))) (by decide +kernel)
private theorem p3413 : Nat.Prime 3413 :=
  certified_prime (a:=2) (f:=[(2, 2), (853, 1)]) (.cons p2 (.cons p853 .nil)) (by decide +kernel)
private theorem p3857652467 : Nat.Prime 3857652467 :=
  certified_prime (a:=2) (f:=[(2, 1), (491, 1), (1151, 1), (3413, 1)]) (.cons p2 (.cons p491 (.cons p1151 (.cons p3413 .nil)))) (by decide +kernel)
private theorem row15526 : Covered 15526 15527 :=
  one (certified_pair (j:=15526) (d:=369) p3857651729 p3857652467 (by decide +kernel))
private theorem p3858148289 : Nat.Prime 3858148289 :=
  certified_prime (a:=3) (f:=[(2, 6), (101, 1), (727, 1), (821, 1)]) (.cons p2 (.cons p101 (.cons p727 (.cons p821 .nil)))) (by decide +kernel)
private theorem p3581 : Nat.Prime 3581 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (179, 1)]) (.cons p2 (.cons p5 (.cons p179 .nil))) (by decide +kernel)
private theorem p21487 : Nat.Prime 21487 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (3581, 1)]) (.cons p2 (.cons p3 (.cons p3581 .nil))) (by decide +kernel)
private theorem p128923 : Nat.Prime 128923 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (21487, 1)]) (.cons p2 (.cons p3 (.cons p21487 .nil))) (by decide +kernel)
private theorem p3858149699 : Nat.Prime 3858149699 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (1151, 1), (128923, 1)]) (.cons p2 (.cons p13 (.cons p1151 (.cons p128923 .nil)))) (by decide +kernel)
private theorem row15527 : Covered 15527 15528 :=
  one (certified_pair (j:=15527) (d:=705) p3858148289 p3858149699 (by decide +kernel))
private theorem p143263 : Nat.Prime 143263 :=
  certified_prime (a:=29) (f:=[(2, 1), (3, 3), (7, 1), (379, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p379 .nil)))) (by decide +kernel)
private theorem p3858645643 : Nat.Prime 3858645643 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (67, 2), (143263, 1)]) (.cons p2 (.cons p3 (.cons p67 (.cons p143263 .nil)))) (by decide +kernel)
private theorem p6791 : Nat.Prime 6791 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (97, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p97 .nil)))) (by decide +kernel)
private theorem p3858646201 : Nat.Prime 3858646201 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 1), (5, 2), (947, 1), (6791, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p947 (.cons p6791 .nil))))) (by decide +kernel)
private theorem row15528 : Covered 15528 15529 :=
  one (certified_pair (j:=15528) (d:=279) p3858645643 p3858646201 (by decide +kernel))
private theorem p21149 : Nat.Prime 21149 :=
  certified_prime (a:=3) (f:=[(2, 2), (17, 1), (311, 1)]) (.cons p2 (.cons p17 (.cons p311 .nil))) (by decide +kernel)
private theorem p91237 : Nat.Prime 91237 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7603, 1)]) (.cons p2 (.cons p3 (.cons p7603 .nil))) (by decide +kernel)
private theorem p3859142627 : Nat.Prime 3859142627 :=
  certified_prime (a:=2) (f:=[(2, 1), (21149, 1), (91237, 1)]) (.cons p2 (.cons p21149 (.cons p91237 .nil))) (by decide +kernel)
private theorem p38273 : Nat.Prime 38273 :=
  certified_prime (a:=3) (f:=[(2, 7), (13, 1), (23, 1)]) (.cons p2 (.cons p13 (.cons p23 .nil))) (by decide +kernel)
private theorem p3859143137 : Nat.Prime 3859143137 :=
  certified_prime (a:=3) (f:=[(2, 5), (23, 1), (137, 1), (38273, 1)]) (.cons p2 (.cons p23 (.cons p137 (.cons p38273 .nil)))) (by decide +kernel)
private theorem row15529 : Covered 15529 15530 :=
  one (certified_pair (j:=15529) (d:=255) p3859142627 p3859143137 (by decide +kernel))
private theorem p6011 : Nat.Prime 6011 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (601, 1)]) (.cons p2 (.cons p5 (.cons p601 .nil))) (by decide +kernel)
private theorem p9846019 : Nat.Prime 9846019 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (13, 1), (6011, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p6011 .nil))))) (by decide +kernel)
private theorem p39384077 : Nat.Prime 39384077 :=
  certified_prime (a:=2) (f:=[(2, 2), (9846019, 1)]) (.cons p2 (.cons p9846019 .nil)) (by decide +kernel)
private theorem p3859639547 : Nat.Prime 3859639547 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (39384077, 1)]) (.cons p2 (.cons p7 (.cons p39384077 .nil))) (by decide +kernel)
private theorem p3859640201 : Nat.Prime 3859640201 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (13, 1), (37, 1), (53, 1), (757, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p37 (.cons p53 (.cons p757 .nil)))))) (by decide +kernel)
private theorem row15530 : Covered 15530 15531 :=
  one (certified_pair (j:=15530) (d:=327) p3859639547 p3859640201 (by decide +kernel))
private theorem p54983 : Nat.Prime 54983 :=
  certified_prime (a:=5) (f:=[(2, 1), (37, 1), (743, 1)]) (.cons p2 (.cons p37 (.cons p743 .nil))) (by decide +kernel)
private theorem p3860136499 : Nat.Prime 3860136499 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (11701, 1), (54983, 1)]) (.cons p2 (.cons p3 (.cons p11701 (.cons p54983 .nil)))) (by decide +kernel)
private theorem p2978501 : Nat.Prime 2978501 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 3), (7, 1), (23, 1), (37, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p23 (.cons p37 .nil))))) (by decide +kernel)
private theorem p3860137297 : Nat.Prime 3860137297 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 4), (2978501, 1)]) (.cons p2 (.cons p3 (.cons p2978501 .nil))) (by decide +kernel)
private theorem row15531 : Covered 15531 15532 :=
  one (certified_pair (j:=15531) (d:=399) p3860136499 p3860137297 (by decide +kernel))
private theorem p3860633951 : Nat.Prime 3860633951 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 2), (23, 1), (53, 1), (97, 1), (653, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p53 (.cons p97 (.cons p653 .nil)))))) (by decide +kernel)
private theorem p3860633957 : Nat.Prime 3860633957 :=
  certified_prime (a:=2) (f:=[(2, 2), (47, 2), (661, 2)]) (.cons p2 (.cons p47 (.cons p661 .nil))) (by decide +kernel)
private theorem row15532 : Covered 15532 15533 :=
  one (certified_pair (j:=15532) (d:=3) p3860633951 p3860633957 (by decide +kernel))
private theorem p26017 : Nat.Prime 26017 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (271, 1)]) (.cons p2 (.cons p3 (.cons p271 .nil))) (by decide +kernel)
private theorem p3861130937 : Nat.Prime 3861130937 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (1427, 1), (26017, 1)]) (.cons p2 (.cons p13 (.cons p1427 (.cons p26017 .nil)))) (by decide +kernel)
private theorem p15217 : Nat.Prime 15217 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 1), (317, 1)]) (.cons p2 (.cons p3 (.cons p317 .nil))) (by decide +kernel)
private theorem p3861131147 : Nat.Prime 3861131147 :=
  certified_prime (a:=2) (f:=[(2, 1), (293, 1), (433, 1), (15217, 1)]) (.cons p2 (.cons p293 (.cons p433 (.cons p15217 .nil)))) (by decide +kernel)
private theorem row15533 : Covered 15533 15534 :=
  one (certified_pair (j:=15533) (d:=105) p3861130937 p3861131147 (by decide +kernel))
private theorem p5821 : Nat.Prime 5821 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p97 .nil)))) (by decide +kernel)
private theorem p3861628117 : Nat.Prime 3861628117 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (59, 1), (937, 1), (5821, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p937 (.cons p5821 .nil))))) (by decide +kernel)
private theorem p9029 : Nat.Prime 9029 :=
  certified_prime (a:=2) (f:=[(2, 2), (37, 1), (61, 1)]) (.cons p2 (.cons p37 (.cons p61 .nil))) (by decide +kernel)
private theorem p18059 : Nat.Prime 18059 :=
  certified_prime (a:=2) (f:=[(2, 1), (9029, 1)]) (.cons p2 (.cons p9029 .nil)) (by decide +kernel)
private theorem p3861628207 : Nat.Prime 3861628207 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (157, 1), (227, 1), (18059, 1)]) (.cons p2 (.cons p3 (.cons p157 (.cons p227 (.cons p18059 .nil))))) (by decide +kernel)
private theorem row15534 : Covered 15534 15535 :=
  one (certified_pair (j:=15534) (d:=45) p3861628117 p3861628207 (by decide +kernel))
private theorem p11563249 : Nat.Prime 11563249 :=
  certified_prime (a:=35) (f:=[(2, 4), (3, 1), (19, 1), (31, 1), (409, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p31 (.cons p409 .nil))))) (by decide +kernel)
private theorem p3862125167 : Nat.Prime 3862125167 :=
  certified_prime (a:=5) (f:=[(2, 1), (167, 1), (11563249, 1)]) (.cons p2 (.cons p167 (.cons p11563249 .nil))) (by decide +kernel)
private theorem p6658837 : Nat.Prime 6658837 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (523, 1), (1061, 1)]) (.cons p2 (.cons p3 (.cons p523 (.cons p1061 .nil)))) (by decide +kernel)
private theorem p3862125461 : Nat.Prime 3862125461 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (29, 1), (6658837, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p6658837 .nil)))) (by decide +kernel)
private theorem row15535 : Covered 15535 15536 :=
  one (certified_pair (j:=15535) (d:=147) p3862125167 p3862125461 (by decide +kernel))
private theorem p3862622429 : Nat.Prime 3862622429 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (17, 1), (73, 1), (89, 1), (1249, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p73 (.cons p89 (.cons p1249 .nil)))))) (by decide +kernel)
private theorem p1097 : Nat.Prime 1097 :=
  certified_prime (a:=3) (f:=[(2, 3), (137, 1)]) (.cons p2 (.cons p137 .nil)) (by decide +kernel)
private theorem p1429 : Nat.Prime 1429 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p160049 : Nat.Prime 160049 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (1429, 1)]) (.cons p2 (.cons p7 (.cons p1429 .nil))) (by decide +kernel)
private theorem p3862622567 : Nat.Prime 3862622567 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (1097, 1), (160049, 1)]) (.cons p2 (.cons p11 (.cons p1097 (.cons p160049 .nil)))) (by decide +kernel)
private theorem row15536 : Covered 15536 15537 :=
  one (certified_pair (j:=15536) (d:=69) p3862622429 p3862622567 (by decide +kernel))
private theorem p5179 : Nat.Prime 5179 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (863, 1)]) (.cons p2 (.cons p3 (.cons p863 .nil))) (by decide +kernel)
private theorem p3863119681 : Nat.Prime 3863119681 :=
  certified_prime (a:=13) (f:=[(2, 6), (3, 2), (5, 1), (7, 1), (37, 1), (5179, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p37 (.cons p5179 .nil)))))) (by decide +kernel)
private theorem p3461 : Nat.Prime 3461 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (173, 1)]) (.cons p2 (.cons p5 (.cons p173 .nil))) (by decide +kernel)
private theorem p3863119747 : Nat.Prime 3863119747 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (17, 1), (31, 1), (353, 1), (3461, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p31 (.cons p353 (.cons p3461 .nil)))))) (by decide +kernel)
private theorem row15537 : Covered 15537 15538 :=
  one (certified_pair (j:=15537) (d:=33) p3863119681 p3863119747 (by decide +kernel))
private theorem p4943 : Nat.Prime 4943 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (353, 1)]) (.cons p2 (.cons p7 (.cons p353 .nil))) (by decide +kernel)
private theorem p3863616863 : Nat.Prime 3863616863 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (31, 1), (1801, 1), (4943, 1)]) (.cons p2 (.cons p7 (.cons p31 (.cons p1801 (.cons p4943 .nil))))) (by decide +kernel)
private theorem p3511 : Nat.Prime 3511 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 3), (5, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p35111 : Nat.Prime 35111 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (3511, 1)]) (.cons p2 (.cons p5 (.cons p3511 .nil))) (by decide +kernel)
private theorem p1474663 : Nat.Prime 1474663 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (7, 1), (35111, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p35111 .nil)))) (by decide +kernel)
private theorem p3863617061 : Nat.Prime 3863617061 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (131, 1), (1474663, 1)]) (.cons p2 (.cons p5 (.cons p131 (.cons p1474663 .nil)))) (by decide +kernel)
private theorem row15538 : Covered 15538 15539 :=
  one (certified_pair (j:=15538) (d:=99) p3863616863 p3863617061 (by decide +kernel))
private theorem p4057 : Nat.Prime 4057 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (13, 2)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p119057 : Nat.Prime 119057 :=
  certified_prime (a:=5) (f:=[(2, 4), (7, 1), (1063, 1)]) (.cons p2 (.cons p7 (.cons p1063 .nil))) (by decide +kernel)
private theorem p3864113993 : Nat.Prime 3864113993 :=
  certified_prime (a:=3) (f:=[(2, 3), (4057, 1), (119057, 1)]) (.cons p2 (.cons p4057 (.cons p119057 .nil))) (by decide +kernel)
private theorem p21157 : Nat.Prime 21157 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (41, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p43 .nil)))) (by decide +kernel)
private theorem p386411449 : Nat.Prime 386411449 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (761, 1), (21157, 1)]) (.cons p2 (.cons p3 (.cons p761 (.cons p21157 .nil)))) (by decide +kernel)
private theorem p3864114491 : Nat.Prime 3864114491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (386411449, 1)]) (.cons p2 (.cons p5 (.cons p386411449 .nil))) (by decide +kernel)
private theorem row15539 : Covered 15539 15540 :=
  one (certified_pair (j:=15539) (d:=249) p3864113993 p3864114491 (by decide +kernel))
private theorem p3864611521 : Nat.Prime 3864611521 :=
  certified_prime (a:=23) (f:=[(2, 6), (3, 3), (5, 1), (7, 1), (11, 1), (37, 1), (157, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p37 (.cons p157 .nil))))))) (by decide +kernel)
private theorem p1867 : Nat.Prime 1867 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (311, 1)]) (.cons p2 (.cons p3 (.cons p311 .nil))) (by decide +kernel)
private theorem p3864611587 : Nat.Prime 3864611587 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (79, 1), (397, 1), (1867, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p79 (.cons p397 (.cons p1867 .nil)))))) (by decide +kernel)
private theorem row15540 : Covered 15540 15541 :=
  one (certified_pair (j:=15540) (d:=33) p3864611521 p3864611587 (by decide +kernel))
private theorem p2467 : Nat.Prime 2467 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (137, 1)]) (.cons p2 (.cons p3 (.cons p137 .nil))) (by decide +kernel)
private theorem p394721 : Nat.Prime 394721 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (2467, 1)]) (.cons p2 (.cons p5 (.cons p2467 .nil))) (by decide +kernel)
private theorem p4736653 : Nat.Prime 4736653 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (394721, 1)]) (.cons p2 (.cons p3 (.cons p394721 .nil))) (by decide +kernel)
private theorem p113679673 : Nat.Prime 113679673 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (4736653, 1)]) (.cons p2 (.cons p3 (.cons p4736653 .nil))) (by decide +kernel)
private theorem p3865108883 : Nat.Prime 3865108883 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (113679673, 1)]) (.cons p2 (.cons p17 (.cons p113679673 .nil))) (by decide +kernel)
private theorem p3109 : Nat.Prime 3109 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p37 .nil)))) (by decide +kernel)
private theorem p34509901 : Nat.Prime 34509901 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 2), (37, 1), (3109, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 (.cons p3109 .nil))))) (by decide +kernel)
private theorem p3865108913 : Nat.Prime 3865108913 :=
  certified_prime (a:=6) (f:=[(2, 4), (7, 1), (34509901, 1)]) (.cons p2 (.cons p7 (.cons p34509901 .nil))) (by decide +kernel)
private theorem row15541 : Covered 15541 15542 :=
  one (certified_pair (j:=15541) (d:=15) p3865108883 p3865108913 (by decide +kernel))
private theorem p1871 : Nat.Prime 1871 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (11, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p17 .nil)))) (by decide +kernel)
private theorem p966401437 : Nat.Prime 966401437 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (11, 1), (13, 1), (43, 1), (1871, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p13 (.cons p43 (.cons p1871 .nil))))))) (by decide +kernel)
private theorem p3865605749 : Nat.Prime 3865605749 :=
  certified_prime (a:=2) (f:=[(2, 2), (966401437, 1)]) (.cons p2 (.cons p966401437 .nil)) (by decide +kernel)
private theorem p1789 : Nat.Prime 1789 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (149, 1)]) (.cons p2 (.cons p3 (.cons p149 .nil))) (by decide +kernel)
private theorem p1932803399 : Nat.Prime 1932803399 :=
  certified_prime (a:=7) (f:=[(2, 1), (137, 1), (1789, 1), (3943, 1)]) (.cons p2 (.cons p137 (.cons p1789 (.cons p3943 .nil)))) (by decide +kernel)
private theorem p3865606799 : Nat.Prime 3865606799 :=
  certified_prime (a:=13) (f:=[(2, 1), (1932803399, 1)]) (.cons p2 (.cons p1932803399 .nil)) (by decide +kernel)
private theorem row15542 : Covered 15542 15543 :=
  one (certified_pair (j:=15542) (d:=525) p3865605749 p3865606799 (by decide +kernel))
private theorem p1579 : Nat.Prime 1579 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (263, 1)]) (.cons p2 (.cons p3 (.cons p263 .nil))) (by decide +kernel)
private theorem p132637 : Nat.Prime 132637 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (1579, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1579 .nil)))) (by decide +kernel)
private theorem p3866103277 : Nat.Prime 3866103277 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (347, 1), (132637, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p347 (.cons p132637 .nil))))) (by decide +kernel)
private theorem p619 : Nat.Prime 619 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p103 .nil))) (by decide +kernel)
private theorem p2477 : Nat.Prime 2477 :=
  certified_prime (a:=2) (f:=[(2, 2), (619, 1)]) (.cons p2 (.cons p619 .nil)) (by decide +kernel)
private theorem p74311 : Nat.Prime 74311 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 1), (5, 1), (2477, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2477 .nil)))) (by decide +kernel)
private theorem p3866104087 : Nat.Prime 3866104087 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (23, 1), (29, 1), (74311, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p23 (.cons p29 (.cons p74311 .nil)))))) (by decide +kernel)
private theorem row15543 : Covered 15543 15544 :=
  one (certified_pair (j:=15543) (d:=405) p3866103277 p3866104087 (by decide +kernel))
private theorem p10017101 : Nat.Prime 10017101 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (109, 1), (919, 1)]) (.cons p2 (.cons p5 (.cons p109 (.cons p919 .nil)))) (by decide +kernel)
private theorem p3866600987 : Nat.Prime 3866600987 :=
  certified_prime (a:=2) (f:=[(2, 1), (193, 1), (10017101, 1)]) (.cons p2 (.cons p193 (.cons p10017101 .nil))) (by decide +kernel)
private theorem p463399 : Nat.Prime 463399 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 2), (457, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p457 .nil)))) (by decide +kernel)
private theorem p3866601257 : Nat.Prime 3866601257 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (149, 1), (463399, 1)]) (.cons p2 (.cons p7 (.cons p149 (.cons p463399 .nil)))) (by decide +kernel)
private theorem row15544 : Covered 15544 15545 :=
  one (certified_pair (j:=15544) (d:=135) p3866600987 p3866601257 (by decide +kernel))
private theorem p191251 : Nat.Prime 191251 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 2), (5, 4), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p1147507 : Nat.Prime 1147507 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (191251, 1)]) (.cons p2 (.cons p3 (.cons p191251 .nil))) (by decide +kernel)
private theorem p3867098591 : Nat.Prime 3867098591 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (337, 1), (1147507, 1)]) (.cons p2 (.cons p5 (.cons p337 (.cons p1147507 .nil)))) (by decide +kernel)
private theorem p3867098597 : Nat.Prime 3867098597 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 2), (31, 2), (59, 2)]) (.cons p2 (.cons p17 (.cons p31 (.cons p59 .nil)))) (by decide +kernel)
private theorem row15545 : Covered 15545 15546 :=
  one (certified_pair (j:=15545) (d:=3) p3867098591 p3867098597 (by decide +kernel))
private theorem p1200371 : Nat.Prime 1200371 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (17, 1), (23, 1), (307, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p23 (.cons p307 .nil))))) (by decide +kernel)
private theorem p3867595363 : Nat.Prime 3867595363 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (179, 1), (1200371, 1)]) (.cons p2 (.cons p3 (.cons p179 (.cons p1200371 .nil)))) (by decide +kernel)
private theorem p3867596833 : Nat.Prime 3867596833 :=
  certified_prime (a:=10) (f:=[(2, 5), (3, 1), (11, 1), (17, 2), (19, 1), (23, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 (.cons p19 (.cons p23 (.cons p29 .nil))))))) (by decide +kernel)
private theorem row15546 : Covered 15546 15547 :=
  one (certified_pair (j:=15546) (d:=735) p3867595363 p3867596833 (by decide +kernel))
private theorem p1451 : Nat.Prime 1451 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (29, 1)]) (.cons p2 (.cons p5 (.cons p29 .nil))) (by decide +kernel)
private theorem p29021 : Nat.Prime 29021 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (1451, 1)]) (.cons p2 (.cons p5 (.cons p1451 .nil))) (by decide +kernel)
private theorem p66643 : Nat.Prime 66643 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (29, 1), (383, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p383 .nil)))) (by decide +kernel)
private theorem p3868093007 : Nat.Prime 3868093007 :=
  certified_prime (a:=5) (f:=[(2, 1), (29021, 1), (66643, 1)]) (.cons p2 (.cons p29021 (.cons p66643 .nil))) (by decide +kernel)
private theorem p461 : Nat.Prime 461 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p23 .nil))) (by decide +kernel)
private theorem p1493 : Nat.Prime 1493 :=
  certified_prime (a:=2) (f:=[(2, 2), (373, 1)]) (.cons p2 (.cons p373 .nil)) (by decide +kernel)
private theorem p3868094261 : Nat.Prime 3868094261 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (281, 1), (461, 1), (1493, 1)]) (.cons p2 (.cons p5 (.cons p281 (.cons p461 (.cons p1493 .nil))))) (by decide +kernel)
private theorem row15547 : Covered 15547 15548 :=
  one (certified_pair (j:=15547) (d:=627) p3868093007 p3868094261 (by decide +kernel))
private theorem p1567 : Nat.Prime 1567 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p3868590797 : Nat.Prime 3868590797 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (37, 1), (1567, 1), (2383, 1)]) (.cons p2 (.cons p7 (.cons p37 (.cons p1567 (.cons p2383 .nil))))) (by decide +kernel)
private theorem p28537 : Nat.Prime 28537 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (29, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p41 .nil)))) (by decide +kernel)
private theorem p2225887 : Nat.Prime 2225887 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (28537, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p28537 .nil)))) (by decide +kernel)
private theorem p3868591607 : Nat.Prime 3868591607 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (79, 1), (2225887, 1)]) (.cons p2 (.cons p11 (.cons p79 (.cons p2225887 .nil)))) (by decide +kernel)
private theorem row15548 : Covered 15548 15549 :=
  one (certified_pair (j:=15548) (d:=405) p3868590797 p3868591607 (by decide +kernel))
private theorem p1300097 : Nat.Prime 1300097 :=
  certified_prime (a:=3) (f:=[(2, 7), (7, 1), (1451, 1)]) (.cons p2 (.cons p7 (.cons p1451 .nil))) (by decide +kernel)
private theorem p3869088673 : Nat.Prime 3869088673 :=
  certified_prime (a:=10) (f:=[(2, 5), (3, 1), (31, 1), (1300097, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p1300097 .nil)))) (by decide +kernel)
private theorem p5209 : Nat.Prime 5209 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 1), (7, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 .nil)))) (by decide +kernel)
private theorem p3869088931 : Nat.Prime 3869088931 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 4), (5, 1), (7, 1), (131, 1), (5209, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p131 (.cons p5209 .nil)))))) (by decide +kernel)
private theorem row15549 : Covered 15549 15550 :=
  one (certified_pair (j:=15549) (d:=129) p3869088673 p3869088931 (by decide +kernel))
private theorem p1987 : Nat.Prime 1987 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (331, 1)]) (.cons p2 (.cons p3 (.cons p331 .nil))) (by decide +kernel)
private theorem p11923 : Nat.Prime 11923 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (1987, 1)]) (.cons p2 (.cons p3 (.cons p1987 .nil))) (by decide +kernel)
private theorem p1934792903 : Nat.Prime 1934792903 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (67, 1), (173, 1), (11923, 1)]) (.cons p2 (.cons p7 (.cons p67 (.cons p173 (.cons p11923 .nil))))) (by decide +kernel)
private theorem p3869585807 : Nat.Prime 3869585807 :=
  certified_prime (a:=5) (f:=[(2, 1), (1934792903, 1)]) (.cons p2 (.cons p1934792903 .nil)) (by decide +kernel)
private theorem p2029 : Nat.Prime 2029 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 2)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p3869587061 : Nat.Prime 3869587061 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (167, 1), (571, 1), (2029, 1)]) (.cons p2 (.cons p5 (.cons p167 (.cons p571 (.cons p2029 .nil))))) (by decide +kernel)
private theorem row15550 : Covered 15550 15551 :=
  one (certified_pair (j:=15550) (d:=627) p3869585807 p3869587061 (by decide +kernel))
private theorem p9042251 : Nat.Prime 9042251 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 3), (7, 1), (5167, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p5167 .nil)))) (by decide +kernel)
private theorem p3870083429 : Nat.Prime 3870083429 :=
  certified_prime (a:=2) (f:=[(2, 2), (107, 1), (9042251, 1)]) (.cons p2 (.cons p107 (.cons p9042251 .nil))) (by decide +kernel)
private theorem p34297 : Nat.Prime 34297 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (1429, 1)]) (.cons p2 (.cons p3 (.cons p1429 .nil))) (by decide +kernel)
private theorem p342971 : Nat.Prime 342971 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (34297, 1)]) (.cons p2 (.cons p5 (.cons p34297 .nil))) (by decide +kernel)
private theorem p1935042383 : Nat.Prime 1935042383 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (13, 1), (31, 1), (342971, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p31 (.cons p342971 .nil))))) (by decide +kernel)
private theorem p3870084767 : Nat.Prime 3870084767 :=
  certified_prime (a:=5) (f:=[(2, 1), (1935042383, 1)]) (.cons p2 (.cons p1935042383 .nil)) (by decide +kernel)
private theorem row15551 : Covered 15551 15552 :=
  one (certified_pair (j:=15551) (d:=669) p3870083429 p3870084767 (by decide +kernel))
private theorem p9829 : Nat.Prime 9829 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 3), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p3870581569 : Nat.Prime 3870581569 :=
  certified_prime (a:=19) (f:=[(2, 6), (3, 1), (7, 1), (293, 1), (9829, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p293 (.cons p9829 .nil))))) (by decide +kernel)
private theorem p30931 : Nat.Prime 30931 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (1031, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1031 .nil)))) (by decide +kernel)
private theorem p9774197 : Nat.Prime 9774197 :=
  certified_prime (a:=2) (f:=[(2, 2), (79, 1), (30931, 1)]) (.cons p2 (.cons p79 (.cons p30931 .nil))) (by decide +kernel)
private theorem p645097003 : Nat.Prime 645097003 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (11, 1), (9774197, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p9774197 .nil)))) (by decide +kernel)
private theorem p3870582019 : Nat.Prime 3870582019 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (645097003, 1)]) (.cons p2 (.cons p3 (.cons p645097003 .nil))) (by decide +kernel)
private theorem row15552 : Covered 15552 15553 :=
  one (certified_pair (j:=15552) (d:=225) p3870581569 p3870582019 (by decide +kernel))
private theorem p1087 : Nat.Prime 1087 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p181 .nil))) (by decide +kernel)
private theorem p3871078751 : Nat.Prime 3871078751 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 4), (7, 1), (11, 1), (37, 1), (1087, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p37 (.cons p1087 .nil)))))) (by decide +kernel)
private theorem p2829737 : Nat.Prime 2829737 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (13, 3), (23, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p23 .nil)))) (by decide +kernel)
private theorem p50935267 : Nat.Prime 50935267 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (2829737, 1)]) (.cons p2 (.cons p3 (.cons p2829737 .nil))) (by decide +kernel)
private theorem p3871080293 : Nat.Prime 3871080293 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (50935267, 1)]) (.cons p2 (.cons p19 (.cons p50935267 .nil))) (by decide +kernel)
private theorem row15553 : Covered 15553 15554 :=
  one (certified_pair (j:=15553) (d:=771) p3871078751 p3871080293 (by decide +kernel))
private theorem p3673 : Nat.Prime 3673 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p87990389 : Nat.Prime 87990389 :=
  certified_prime (a:=2) (f:=[(2, 2), (53, 1), (113, 1), (3673, 1)]) (.cons p2 (.cons p53 (.cons p113 (.cons p3673 .nil)))) (by decide +kernel)
private theorem p3871577117 : Nat.Prime 3871577117 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (87990389, 1)]) (.cons p2 (.cons p11 (.cons p87990389 .nil))) (by decide +kernel)
private theorem p138241 : Nat.Prime 138241 :=
  certified_prime (a:=7) (f:=[(2, 10), (3, 3), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p3871577447 : Nat.Prime 3871577447 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (19, 1), (67, 1), (138241, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p67 (.cons p138241 .nil))))) (by decide +kernel)
private theorem row15554 : Covered 15554 15555 :=
  one (certified_pair (j:=15554) (d:=165) p3871577117 p3871577447 (by decide +kernel))
private theorem p8269 : Nat.Prime 8269 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p53 .nil)))) (by decide +kernel)
private theorem p3872075017 : Nat.Prime 3872075017 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (109, 1), (179, 1), (8269, 1)]) (.cons p2 (.cons p3 (.cons p109 (.cons p179 (.cons p8269 .nil))))) (by decide +kernel)
private theorem p3449 : Nat.Prime 3449 :=
  certified_prime (a:=3) (f:=[(2, 3), (431, 1)]) (.cons p2 (.cons p431 .nil)) (by decide +kernel)
private theorem p186247 : Nat.Prime 186247 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 3), (3449, 1)]) (.cons p2 (.cons p3 (.cons p3449 .nil))) (by decide +kernel)
private theorem p3872075131 : Nat.Prime 3872075131 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 3), (5, 1), (7, 1), (11, 1), (186247, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p186247 .nil)))))) (by decide +kernel)
private theorem row15555 : Covered 15555 15556 :=
  one (certified_pair (j:=15555) (d:=57) p3872075017 p3872075131 (by decide +kernel))
private theorem p2063 : Nat.Prime 2063 :=
  certified_prime (a:=5) (f:=[(2, 1), (1031, 1)]) (.cons p2 (.cons p1031 .nil)) (by decide +kernel)
private theorem p3872572829 : Nat.Prime 3872572829 :=
  certified_prime (a:=2) (f:=[(2, 2), (113, 1), (2063, 1), (4153, 1)]) (.cons p2 (.cons p113 (.cons p2063 (.cons p4153 .nil)))) (by decide +kernel)
private theorem p1109 : Nat.Prime 1109 :=
  certified_prime (a:=2) (f:=[(2, 2), (277, 1)]) (.cons p2 (.cons p277 .nil)) (by decide +kernel)
private theorem p13309 : Nat.Prime 13309 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (1109, 1)]) (.cons p2 (.cons p3 (.cons p1109 .nil))) (by decide +kernel)
private theorem p145487 : Nat.Prime 145487 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (17, 1), (389, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p389 .nil)))) (by decide +kernel)
private theorem p3872572967 : Nat.Prime 3872572967 :=
  certified_prime (a:=5) (f:=[(2, 1), (13309, 1), (145487, 1)]) (.cons p2 (.cons p13309 (.cons p145487 .nil))) (by decide +kernel)
private theorem row15556 : Covered 15556 15557 :=
  one (certified_pair (j:=15556) (d:=69) p3872572829 p3872572967 (by decide +kernel))
private theorem p3896449 : Nat.Prime 3896449 :=
  certified_prime (a:=11) (f:=[(2, 7), (3, 1), (73, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p73 (.cons p139 .nil)))) (by decide +kernel)
private theorem p3873070307 : Nat.Prime 3873070307 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (71, 1), (3896449, 1)]) (.cons p2 (.cons p7 (.cons p71 (.cons p3896449 .nil)))) (by decide +kernel)
private theorem p5689 : Nat.Prime 5689 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (79, 1)]) (.cons p2 (.cons p3 (.cons p79 .nil))) (by decide +kernel)
private theorem p3873071201 : Nat.Prime 3873071201 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 2), (23, 1), (37, 1), (5689, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p37 (.cons p5689 .nil))))) (by decide +kernel)
private theorem row15557 : Covered 15557 15558 :=
  one (certified_pair (j:=15557) (d:=447) p3873070307 p3873071201 (by decide +kernel))
private theorem p3137 : Nat.Prime 3137 :=
  certified_prime (a:=3) (f:=[(2, 6), (7, 2)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p21519821 : Nat.Prime 21519821 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 3), (3137, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p3137 .nil)))) (by decide +kernel)
private theorem p3873567781 : Nat.Prime 3873567781 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (21519821, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p21519821 .nil)))) (by decide +kernel)
private theorem p137771 : Nat.Prime 137771 :=
  certified_prime (a:=10) (f:=[(2, 1), (5, 1), (23, 1), (599, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p599 .nil)))) (by decide +kernel)
private theorem p58690447 : Nat.Prime 58690447 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (71, 1), (137771, 1)]) (.cons p2 (.cons p3 (.cons p71 (.cons p137771 .nil)))) (by decide +kernel)
private theorem p3873569503 : Nat.Prime 3873569503 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (58690447, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p58690447 .nil)))) (by decide +kernel)
private theorem row15558 : Covered 15558 15559 :=
  one (certified_pair (j:=15558) (d:=861) p3873567781 p3873569503 (by decide +kernel))
private theorem p26597 : Nat.Prime 26597 :=
  certified_prime (a:=2) (f:=[(2, 2), (61, 1), (109, 1)]) (.cons p2 (.cons p61 (.cons p109 .nil))) (by decide +kernel)
private theorem p3874065827 : Nat.Prime 3874065827 :=
  certified_prime (a:=2) (f:=[(2, 1), (67, 1), (1087, 1), (26597, 1)]) (.cons p2 (.cons p67 (.cons p1087 (.cons p26597 .nil)))) (by decide +kernel)
private theorem p26267 : Nat.Prime 26267 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (571, 1)]) (.cons p2 (.cons p23 (.cons p571 .nil))) (by decide +kernel)
private theorem p3874067297 : Nat.Prime 3874067297 :=
  certified_prime (a:=3) (f:=[(2, 5), (11, 1), (419, 1), (26267, 1)]) (.cons p2 (.cons p11 (.cons p419 (.cons p26267 .nil)))) (by decide +kernel)
private theorem row15559 : Covered 15559 15560 :=
  one (certified_pair (j:=15559) (d:=735) p3874065827 p3874067297 (by decide +kernel))
private theorem p1951 : Nat.Prime 1951 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p113159 : Nat.Prime 113159 :=
  certified_prime (a:=7) (f:=[(2, 1), (29, 1), (1951, 1)]) (.cons p2 (.cons p29 (.cons p1951 .nil))) (by decide +kernel)
private theorem p48432053 : Nat.Prime 48432053 :=
  certified_prime (a:=2) (f:=[(2, 2), (107, 1), (113159, 1)]) (.cons p2 (.cons p107 (.cons p113159 .nil))) (by decide +kernel)
private theorem p3874564241 : Nat.Prime 3874564241 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (48432053, 1)]) (.cons p2 (.cons p5 (.cons p48432053 .nil))) (by decide +kernel)
private theorem p5849 : Nat.Prime 5849 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (43, 1)]) (.cons p2 (.cons p17 (.cons p43 .nil))) (by decide +kernel)
private theorem p242160299 : Nat.Prime 242160299 :=
  certified_prime (a:=2) (f:=[(2, 1), (127, 1), (163, 1), (5849, 1)]) (.cons p2 (.cons p127 (.cons p163 (.cons p5849 .nil)))) (by decide +kernel)
private theorem p1937282393 : Nat.Prime 1937282393 :=
  certified_prime (a:=3) (f:=[(2, 3), (242160299, 1)]) (.cons p2 (.cons p242160299 .nil)) (by decide +kernel)
private theorem p3874564787 : Nat.Prime 3874564787 :=
  certified_prime (a:=2) (f:=[(2, 1), (1937282393, 1)]) (.cons p2 (.cons p1937282393 .nil)) (by decide +kernel)
private theorem row15560 : Covered 15560 15561 :=
  one (certified_pair (j:=15560) (d:=273) p3874564241 p3874564787 (by decide +kernel))
private theorem p3251 : Nat.Prime 3251 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 3), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p8387581 : Nat.Prime 8387581 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (43, 1), (3251, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43 (.cons p3251 .nil))))) (by decide +kernel)
private theorem p3875062423 : Nat.Prime 3875062423 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (8387581, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p8387581 .nil))))) (by decide +kernel)
private theorem p258131 : Nat.Prime 258131 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (83, 1), (311, 1)]) (.cons p2 (.cons p5 (.cons p83 (.cons p311 .nil)))) (by decide +kernel)
private theorem p3875062573 : Nat.Prime 3875062573 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 3), (139, 1), (258131, 1)]) (.cons p2 (.cons p3 (.cons p139 (.cons p258131 .nil)))) (by decide +kernel)
private theorem row15561 : Covered 15561 15562 :=
  one (certified_pair (j:=15561) (d:=75) p3875062423 p3875062573 (by decide +kernel))
private theorem p84251311 : Nat.Prime 84251311 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (13, 1), (41, 1), (479, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p13 (.cons p41 (.cons p479 .nil))))))) (by decide +kernel)
private theorem p3875560307 : Nat.Prime 3875560307 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (84251311, 1)]) (.cons p2 (.cons p23 (.cons p84251311 .nil))) (by decide +kernel)
private theorem p6521 : Nat.Prime 6521 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (163, 1)]) (.cons p2 (.cons p5 (.cons p163 .nil))) (by decide +kernel)
private theorem p3875560721 : Nat.Prime 3875560721 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (17, 1), (19, 1), (23, 1), (6521, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p19 (.cons p23 (.cons p6521 .nil)))))) (by decide +kernel)
private theorem row15562 : Covered 15562 15563 :=
  one (certified_pair (j:=15562) (d:=207) p3875560307 p3875560721 (by decide +kernel))
private theorem p6763 : Nat.Prime 6763 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 2), (23, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 .nil)))) (by decide +kernel)
private theorem p81157 : Nat.Prime 81157 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (6763, 1)]) (.cons p2 (.cons p3 (.cons p6763 .nil))) (by decide +kernel)
private theorem p96901459 : Nat.Prime 96901459 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (199, 1), (81157, 1)]) (.cons p2 (.cons p3 (.cons p199 (.cons p81157 .nil)))) (by decide +kernel)
private theorem p969014591 : Nat.Prime 969014591 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (96901459, 1)]) (.cons p2 (.cons p5 (.cons p96901459 .nil))) (by decide +kernel)
private theorem p1938029183 : Nat.Prime 1938029183 :=
  certified_prime (a:=5) (f:=[(2, 1), (969014591, 1)]) (.cons p2 (.cons p969014591 .nil)) (by decide +kernel)
private theorem p3876058367 : Nat.Prime 3876058367 :=
  certified_prime (a:=5) (f:=[(2, 1), (1938029183, 1)]) (.cons p2 (.cons p1938029183 .nil)) (by decide +kernel)
private theorem p2640367 : Nat.Prime 2640367 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (47, 1), (3121, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p3121 .nil)))) (by decide +kernel)
private theorem p3876058757 : Nat.Prime 3876058757 :=
  certified_prime (a:=2) (f:=[(2, 2), (367, 1), (2640367, 1)]) (.cons p2 (.cons p367 (.cons p2640367 .nil))) (by decide +kernel)
private theorem row15563 : Covered 15563 15564 :=
  one (certified_pair (j:=15563) (d:=195) p3876058367 p3876058757 (by decide +kernel))
private theorem p3876555931 : Nat.Prime 3876555931 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (23, 1), (131, 1), (3299, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p23 (.cons p131 (.cons p3299 .nil))))))) (by decide +kernel)
private theorem p7321 : Nat.Prime 7321 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p61 .nil)))) (by decide +kernel)
private theorem p22063 : Nat.Prime 22063 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (3677, 1)]) (.cons p2 (.cons p3 (.cons p3677 .nil))) (by decide +kernel)
private theorem p3876557353 : Nat.Prime 3876557353 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (7321, 1), (22063, 1)]) (.cons p2 (.cons p3 (.cons p7321 (.cons p22063 .nil)))) (by decide +kernel)
private theorem row15564 : Covered 15564 15565 :=
  one (certified_pair (j:=15564) (d:=711) p3876555931 p3876557353 (by decide +kernel))
private theorem p4597 : Nat.Prime 4597 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (383, 1)]) (.cons p2 (.cons p3 (.cons p383 .nil))) (by decide +kernel)
private theorem p3877054637 : Nat.Prime 3877054637 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (13, 1), (331, 1), (4597, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p331 (.cons p4597 .nil))))) (by decide +kernel)
private theorem p2251 : Nat.Prime 2251 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (5, 3)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p13249 : Nat.Prime 13249 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 2), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p3877054871 : Nat.Prime 3877054871 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (13, 1), (2251, 1), (13249, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p2251 (.cons p13249 .nil))))) (by decide +kernel)
private theorem row15565 : Covered 15565 15566 :=
  one (certified_pair (j:=15565) (d:=117) p3877054637 p3877054871 (by decide +kernel))
private theorem p969388099 : Nat.Prime 969388099 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (1693, 1), (13633, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1693 (.cons p13633 .nil))))) (by decide +kernel)
private theorem p3877552397 : Nat.Prime 3877552397 :=
  certified_prime (a:=2) (f:=[(2, 2), (969388099, 1)]) (.cons p2 (.cons p969388099 .nil)) (by decide +kernel)
private theorem p1487933 : Nat.Prime 1487933 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (101, 1), (127, 1)]) (.cons p2 (.cons p29 (.cons p101 (.cons p127 .nil)))) (by decide +kernel)
private theorem p3877553399 : Nat.Prime 3877553399 :=
  certified_prime (a:=11) (f:=[(2, 1), (1303, 1), (1487933, 1)]) (.cons p2 (.cons p1303 (.cons p1487933 .nil))) (by decide +kernel)
private theorem row15566 : Covered 15566 15567 :=
  one (certified_pair (j:=15566) (d:=501) p3877552397 p3877553399 (by decide +kernel))
private theorem p248593 : Nat.Prime 248593 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (5179, 1)]) (.cons p2 (.cons p3 (.cons p5179 .nil))) (by decide +kernel)
private theorem p3878050801 : Nat.Prime 3878050801 :=
  certified_prime (a:=34) (f:=[(2, 4), (3, 1), (5, 2), (13, 1), (248593, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p248593 .nil))))) (by decide +kernel)
private theorem p16572869 : Nat.Prime 16572869 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (89, 1), (3581, 1)]) (.cons p2 (.cons p13 (.cons p89 (.cons p3581 .nil)))) (by decide +kernel)
private theorem p3878051347 : Nat.Prime 3878051347 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (13, 1), (16572869, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p16572869 .nil)))) (by decide +kernel)
private theorem row15567 : Covered 15567 15568 :=
  one (certified_pair (j:=15567) (d:=273) p3878050801 p3878051347 (by decide +kernel))
private theorem p20353 : Nat.Prime 20353 :=
  certified_prime (a:=5) (f:=[(2, 7), (3, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p53 .nil))) (by decide +kernel)
private theorem p3878549093 : Nat.Prime 3878549093 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (61, 1), (71, 1), (20353, 1)]) (.cons p2 (.cons p11 (.cons p61 (.cons p71 (.cons p20353 .nil))))) (by decide +kernel)
private theorem p4231 : Nat.Prime 4231 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p47 .nil)))) (by decide +kernel)
private theorem p50773 : Nat.Prime 50773 :=
  certified_prime (a:=11) (f:=[(2, 2), (3, 1), (4231, 1)]) (.cons p2 (.cons p3 (.cons p4231 .nil))) (by decide +kernel)
private theorem p3878549471 : Nat.Prime 3878549471 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (7639, 1), (50773, 1)]) (.cons p2 (.cons p5 (.cons p7639 (.cons p50773 .nil)))) (by decide +kernel)
private theorem row15568 : Covered 15568 15569 :=
  one (certified_pair (j:=15568) (d:=189) p3878549093 p3878549471 (by decide +kernel))
private theorem p66880129 : Nat.Prime 66880129 :=
  certified_prime (a:=19) (f:=[(2, 7), (3, 1), (7, 1), (139, 1), (179, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p139 (.cons p179 .nil))))) (by decide +kernel)
private theorem p3879047483 : Nat.Prime 3879047483 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (66880129, 1)]) (.cons p2 (.cons p29 (.cons p66880129 .nil))) (by decide +kernel)
private theorem p677 : Nat.Prime 677 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 2)]) (.cons p2 (.cons p13 .nil)) (by decide +kernel)
private theorem p96976189 : Nat.Prime 96976189 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (23, 1), (173, 1), (677, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p173 (.cons p677 .nil))))) (by decide +kernel)
private theorem p3879047561 : Nat.Prime 3879047561 :=
  certified_prime (a:=15) (f:=[(2, 3), (5, 1), (96976189, 1)]) (.cons p2 (.cons p5 (.cons p96976189 .nil))) (by decide +kernel)
private theorem row15569 : Covered 15569 15570 :=
  one (certified_pair (j:=15569) (d:=39) p3879047483 p3879047561 (by decide +kernel))
private theorem p1297 : Nat.Prime 1297 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 4)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p5189 : Nat.Prime 5189 :=
  certified_prime (a:=2) (f:=[(2, 2), (1297, 1)]) (.cons p2 (.cons p1297 .nil)) (by decide +kernel)
private theorem p14695249 : Nat.Prime 14695249 :=
  certified_prime (a:=17) (f:=[(2, 4), (3, 1), (59, 1), (5189, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p5189 .nil)))) (by decide +kernel)
private theorem p3879545737 : Nat.Prime 3879545737 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (11, 1), (14695249, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p14695249 .nil)))) (by decide +kernel)
private theorem p113437 : Nat.Prime 113437 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (23, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p137 .nil)))) (by decide +kernel)
private theorem p8621213 : Nat.Prime 8621213 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (113437, 1)]) (.cons p2 (.cons p19 (.cons p113437 .nil))) (by decide +kernel)
private theorem p3879545851 : Nat.Prime 3879545851 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 2), (8621213, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p8621213 .nil)))) (by decide +kernel)
private theorem row15570 : Covered 15570 15571 :=
  one (certified_pair (j:=15570) (d:=57) p3879545737 p3879545851 (by decide +kernel))
private theorem p1648277 : Nat.Prime 1648277 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (37, 2), (43, 1)]) (.cons p2 (.cons p7 (.cons p37 (.cons p43 .nil)))) (by decide +kernel)
private theorem p3880044059 : Nat.Prime 3880044059 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (107, 1), (1648277, 1)]) (.cons p2 (.cons p11 (.cons p107 (.cons p1648277 .nil)))) (by decide +kernel)
private theorem p1887181 : Nat.Prime 1887181 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (71, 1), (443, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p71 (.cons p443 .nil))))) (by decide +kernel)
private theorem p3880044137 : Nat.Prime 3880044137 :=
  certified_prime (a:=3) (f:=[(2, 3), (257, 1), (1887181, 1)]) (.cons p2 (.cons p257 (.cons p1887181 .nil))) (by decide +kernel)
private theorem row15571 : Covered 15571 15572 :=
  one (certified_pair (j:=15571) (d:=39) p3880044059 p3880044137 (by decide +kernel))
private theorem p1471 : Nat.Prime 1471 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (7, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p263803 : Nat.Prime 263803 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (571, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p571 .nil))))) (by decide +kernel)
private theorem p3880542131 : Nat.Prime 3880542131 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (1471, 1), (263803, 1)]) (.cons p2 (.cons p5 (.cons p1471 (.cons p263803 .nil)))) (by decide +kernel)
private theorem p3253 : Nat.Prime 3253 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (271, 1)]) (.cons p2 (.cons p3 (.cons p271 .nil))) (by decide +kernel)
private theorem p10651 : Nat.Prime 10651 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 2), (71, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p71 .nil)))) (by decide +kernel)
private theorem p3880542737 : Nat.Prime 3880542737 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (3253, 1), (10651, 1)]) (.cons p2 (.cons p7 (.cons p3253 (.cons p10651 .nil)))) (by decide +kernel)
private theorem row15572 : Covered 15572 15573 :=
  one (certified_pair (j:=15572) (d:=303) p3880542131 p3880542737 (by decide +kernel))
private theorem p3881040511 : Nat.Prime 3881040511 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (19, 1), (47, 1), (317, 1), (457, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p47 (.cons p317 (.cons p457 .nil))))))) (by decide +kernel)
private theorem p30013 : Nat.Prime 30013 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (41, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p61 .nil)))) (by decide +kernel)
private theorem p107806697 : Nat.Prime 107806697 :=
  certified_prime (a:=3) (f:=[(2, 3), (449, 1), (30013, 1)]) (.cons p2 (.cons p449 (.cons p30013 .nil))) (by decide +kernel)
private theorem p3881041093 : Nat.Prime 3881041093 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (107806697, 1)]) (.cons p2 (.cons p3 (.cons p107806697 .nil))) (by decide +kernel)
private theorem row15573 : Covered 15573 15574 :=
  one (certified_pair (j:=15573) (d:=291) p3881040511 p3881041093 (by decide +kernel))
private theorem p8237 : Nat.Prime 8237 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (71, 1)]) (.cons p2 (.cons p29 (.cons p71 .nil))) (by decide +kernel)
private theorem p9752609 : Nat.Prime 9752609 :=
  certified_prime (a:=3) (f:=[(2, 5), (37, 1), (8237, 1)]) (.cons p2 (.cons p37 (.cons p8237 .nil))) (by decide +kernel)
private theorem p3881538383 : Nat.Prime 3881538383 :=
  certified_prime (a:=5) (f:=[(2, 1), (199, 1), (9752609, 1)]) (.cons p2 (.cons p199 (.cons p9752609 .nil))) (by decide +kernel)
private theorem p1319 : Nat.Prime 1319 :=
  certified_prime (a:=13) (f:=[(2, 1), (659, 1)]) (.cons p2 (.cons p659 .nil)) (by decide +kernel)
private theorem p42209 : Nat.Prime 42209 :=
  certified_prime (a:=3) (f:=[(2, 5), (1319, 1)]) (.cons p2 (.cons p1319 .nil)) (by decide +kernel)
private theorem p10214579 : Nat.Prime 10214579 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 2), (42209, 1)]) (.cons p2 (.cons p11 (.cons p42209 .nil))) (by decide +kernel)
private theorem p3881540021 : Nat.Prime 3881540021 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (19, 1), (10214579, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p10214579 .nil)))) (by decide +kernel)
private theorem row15574 : Covered 15574 15575 :=
  one (certified_pair (j:=15574) (d:=819) p3881538383 p3881540021 (by decide +kernel))
private theorem p16349 : Nat.Prime 16349 :=
  certified_prime (a:=2) (f:=[(2, 2), (61, 1), (67, 1)]) (.cons p2 (.cons p61 (.cons p67 .nil))) (by decide +kernel)
private theorem p28970429 : Nat.Prime 28970429 :=
  certified_prime (a:=2) (f:=[(2, 2), (443, 1), (16349, 1)]) (.cons p2 (.cons p443 (.cons p16349 .nil))) (by decide +kernel)
private theorem p3882037487 : Nat.Prime 3882037487 :=
  certified_prime (a:=5) (f:=[(2, 1), (67, 1), (28970429, 1)]) (.cons p2 (.cons p67 (.cons p28970429 .nil))) (by decide +kernel)
private theorem p5245997 : Nat.Prime 5245997 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (17, 1), (103, 1), (107, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p103 (.cons p107 .nil))))) (by decide +kernel)
private theorem p3882037781 : Nat.Prime 3882037781 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (37, 1), (5245997, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p5245997 .nil)))) (by decide +kernel)
private theorem row15575 : Covered 15575 15576 :=
  one (certified_pair (j:=15575) (d:=147) p3882037487 p3882037781 (by decide +kernel))
private theorem p1423 : Nat.Prime 1423 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (79, 1)]) (.cons p2 (.cons p3 (.cons p79 .nil))) (by decide +kernel)
private theorem p80886167 : Nat.Prime 80886167 :=
  certified_prime (a:=5) (f:=[(2, 1), (97, 1), (293, 1), (1423, 1)]) (.cons p2 (.cons p97 (.cons p293 (.cons p1423 .nil)))) (by decide +kernel)
private theorem p3882536017 : Nat.Prime 3882536017 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (80886167, 1)]) (.cons p2 (.cons p3 (.cons p80886167 .nil))) (by decide +kernel)
private theorem p2521 : Nat.Prime 2521 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 2), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p70589 : Nat.Prime 70589 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (2521, 1)]) (.cons p2 (.cons p7 (.cons p2521 .nil))) (by decide +kernel)
private theorem p3882536179 : Nat.Prime 3882536179 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (89, 1), (103, 1), (70589, 1)]) (.cons p2 (.cons p3 (.cons p89 (.cons p103 (.cons p70589 .nil))))) (by decide +kernel)
private theorem row15576 : Covered 15576 15577 :=
  one (certified_pair (j:=15576) (d:=81) p3882536017 p3882536179 (by decide +kernel))
private theorem p27653 : Nat.Prime 27653 :=
  certified_prime (a:=2) (f:=[(2, 2), (31, 1), (223, 1)]) (.cons p2 (.cons p31 (.cons p223 .nil))) (by decide +kernel)
private theorem p3883034261 : Nat.Prime 3883034261 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (7, 1), (17, 1), (59, 1), (27653, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 (.cons p59 (.cons p27653 .nil)))))) (by decide +kernel)
private theorem p30689 : Nat.Prime 30689 :=
  certified_prime (a:=3) (f:=[(2, 5), (7, 1), (137, 1)]) (.cons p2 (.cons p7 (.cons p137 .nil))) (by decide +kernel)
private theorem p245513 : Nat.Prime 245513 :=
  certified_prime (a:=3) (f:=[(2, 3), (30689, 1)]) (.cons p2 (.cons p30689 .nil)) (by decide +kernel)
private theorem p2946157 : Nat.Prime 2946157 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (245513, 1)]) (.cons p2 (.cons p3 (.cons p245513 .nil))) (by decide +kernel)
private theorem p3883034927 : Nat.Prime 3883034927 :=
  certified_prime (a:=5) (f:=[(2, 1), (659, 1), (2946157, 1)]) (.cons p2 (.cons p659 (.cons p2946157 .nil))) (by decide +kernel)
private theorem row15577 : Covered 15577 15578 :=
  one (certified_pair (j:=15577) (d:=333) p3883034261 p3883034927 (by decide +kernel))
private theorem p190837 : Nat.Prime 190837 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 4), (19, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p31 .nil)))) (by decide +kernel)
private theorem p3883532951 : Nat.Prime 3883532951 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 2), (11, 1), (37, 1), (190837, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p37 (.cons p190837 .nil))))) (by decide +kernel)
private theorem p51797 : Nat.Prime 51797 :=
  certified_prime (a:=3) (f:=[(2, 2), (23, 1), (563, 1)]) (.cons p2 (.cons p23 (.cons p563 .nil))) (by decide +kernel)
private theorem p3418603 : Nat.Prime 3418603 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (51797, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p51797 .nil)))) (by decide +kernel)
private theorem p13674413 : Nat.Prime 13674413 :=
  certified_prime (a:=2) (f:=[(2, 2), (3418603, 1)]) (.cons p2 (.cons p3418603 .nil)) (by decide +kernel)
private theorem p3883533293 : Nat.Prime 3883533293 :=
  certified_prime (a:=2) (f:=[(2, 2), (71, 1), (13674413, 1)]) (.cons p2 (.cons p71 (.cons p13674413 .nil))) (by decide +kernel)
private theorem row15578 : Covered 15578 15579 :=
  one (certified_pair (j:=15578) (d:=171) p3883532951 p3883533293 (by decide +kernel))
private theorem p5641 : Nat.Prime 5641 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 1), (5, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p47 .nil)))) (by decide +kernel)
private theorem p3884031577 : Nat.Prime 3884031577 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (73, 1), (131, 1), (5641, 1)]) (.cons p2 (.cons p3 (.cons p73 (.cons p131 (.cons p5641 .nil))))) (by decide +kernel)
private theorem p40639 : Nat.Prime 40639 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (13, 1), (521, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p521 .nil)))) (by decide +kernel)
private theorem p3884031787 : Nat.Prime 3884031787 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (17, 1), (937, 1), (40639, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p937 (.cons p40639 .nil))))) (by decide +kernel)
private theorem row15579 : Covered 15579 15580 :=
  one (certified_pair (j:=15579) (d:=105) p3884031577 p3884031787 (by decide +kernel))
private theorem p6229 : Nat.Prime 6229 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (173, 1)]) (.cons p2 (.cons p3 (.cons p173 .nil))) (by decide +kernel)
private theorem p149497 : Nat.Prime 149497 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (6229, 1)]) (.cons p2 (.cons p3 (.cons p6229 .nil))) (by decide +kernel)
private theorem p3884530049 : Nat.Prime 3884530049 :=
  certified_prime (a:=3) (f:=[(2, 7), (7, 1), (29, 1), (149497, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p149497 .nil)))) (by decide +kernel)
private theorem p66541 : Nat.Prime 66541 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (1109, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1109 .nil)))) (by decide +kernel)
private theorem p3884530499 : Nat.Prime 3884530499 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 2), (101, 1), (66541, 1)]) (.cons p2 (.cons p17 (.cons p101 (.cons p66541 .nil)))) (by decide +kernel)
private theorem row15580 : Covered 15580 15581 :=
  one (certified_pair (j:=15580) (d:=225) p3884530049 p3884530499 (by decide +kernel))
private theorem p41189 : Nat.Prime 41189 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (1471, 1)]) (.cons p2 (.cons p7 (.cons p1471 .nil))) (by decide +kernel)
private theorem p47161 : Nat.Prime 47161 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 2), (5, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p131 .nil)))) (by decide +kernel)
private theorem p3885028859 : Nat.Prime 3885028859 :=
  certified_prime (a:=2) (f:=[(2, 1), (41189, 1), (47161, 1)]) (.cons p2 (.cons p41189 (.cons p47161 .nil))) (by decide +kernel)
private theorem p5518507 : Nat.Prime 5518507 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (17, 1), (59, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p59 (.cons p131 .nil)))))) (by decide +kernel)
private theorem p485628617 : Nat.Prime 485628617 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (5518507, 1)]) (.cons p2 (.cons p11 (.cons p5518507 .nil))) (by decide +kernel)
private theorem p3885028937 : Nat.Prime 3885028937 :=
  certified_prime (a:=3) (f:=[(2, 3), (485628617, 1)]) (.cons p2 (.cons p485628617 .nil)) (by decide +kernel)
private theorem row15581 : Covered 15581 15582 :=
  one (certified_pair (j:=15581) (d:=39) p3885028859 p3885028937 (by decide +kernel))
private theorem p12343 : Nat.Prime 12343 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (11, 2), (17, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 .nil)))) (by decide +kernel)
private theorem p3885527029 : Nat.Prime 3885527029 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (37, 1), (709, 1), (12343, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p709 (.cons p12343 .nil))))) (by decide +kernel)
private theorem p3181 : Nat.Prime 3181 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (5, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p53 .nil)))) (by decide +kernel)
private theorem p21586267 : Nat.Prime 21586267 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (13, 1), (29, 1), (3181, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p29 (.cons p3181 .nil))))) (by decide +kernel)
private theorem p215862671 : Nat.Prime 215862671 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (21586267, 1)]) (.cons p2 (.cons p5 (.cons p21586267 .nil))) (by decide +kernel)
private theorem p3885528079 : Nat.Prime 3885528079 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (215862671, 1)]) (.cons p2 (.cons p3 (.cons p215862671 .nil))) (by decide +kernel)
private theorem row15582 : Covered 15582 15583 :=
  one (certified_pair (j:=15582) (d:=525) p3885527029 p3885528079 (by decide +kernel))
private theorem p520357 : Nat.Prime 520357 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (103, 1), (421, 1)]) (.cons p2 (.cons p3 (.cons p103 (.cons p421 .nil)))) (by decide +kernel)
private theorem p3886026077 : Nat.Prime 3886026077 :=
  certified_prime (a:=2) (f:=[(2, 2), (1867, 1), (520357, 1)]) (.cons p2 (.cons p1867 (.cons p520357 .nil))) (by decide +kernel)
private theorem p2971 : Nat.Prime 2971 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 3), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p81749 : Nat.Prime 81749 :=
  certified_prime (a:=2) (f:=[(2, 2), (107, 1), (191, 1)]) (.cons p2 (.cons p107 (.cons p191 .nil))) (by decide +kernel)
private theorem p653993 : Nat.Prime 653993 :=
  certified_prime (a:=3) (f:=[(2, 3), (81749, 1)]) (.cons p2 (.cons p81749 .nil)) (by decide +kernel)
private theorem p3886026407 : Nat.Prime 3886026407 :=
  certified_prime (a:=5) (f:=[(2, 1), (2971, 1), (653993, 1)]) (.cons p2 (.cons p2971 (.cons p653993 .nil))) (by decide +kernel)
private theorem row15583 : Covered 15583 15584 :=
  one (certified_pair (j:=15583) (d:=165) p3886026077 p3886026407 (by decide +kernel))
private theorem p2147251 : Nat.Prime 2147251 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 3), (7, 1), (409, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p409 .nil))))) (by decide +kernel)
private theorem p3886524311 : Nat.Prime 3886524311 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (181, 1), (2147251, 1)]) (.cons p2 (.cons p5 (.cons p181 (.cons p2147251 .nil)))) (by decide +kernel)
private theorem p22453 : Nat.Prime 22453 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (1871, 1)]) (.cons p2 (.cons p3 (.cons p1871 .nil))) (by decide +kernel)
private theorem p3457763 : Nat.Prime 3457763 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (11, 1), (22453, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p22453 .nil)))) (by decide +kernel)
private theorem p3886525613 : Nat.Prime 3886525613 :=
  certified_prime (a:=2) (f:=[(2, 2), (281, 1), (3457763, 1)]) (.cons p2 (.cons p281 (.cons p3457763 .nil))) (by decide +kernel)
private theorem row15584 : Covered 15584 15585 :=
  one (certified_pair (j:=15584) (d:=651) p3886524311 p3886525613 (by decide +kernel))
private theorem p74047 : Nat.Prime 74047 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (41, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p41 (.cons p43 .nil))))) (by decide +kernel)
private theorem p3887023219 : Nat.Prime 3887023219 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (673, 1), (74047, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p673 (.cons p74047 .nil))))) (by decide +kernel)
private theorem p2647 : Nat.Prime 2647 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (7, 2)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p30593 : Nat.Prime 30593 :=
  certified_prime (a:=3) (f:=[(2, 7), (239, 1)]) (.cons p2 (.cons p239 .nil)) (by decide +kernel)
private theorem p3887024209 : Nat.Prime 3887024209 :=
  certified_prime (a:=19) (f:=[(2, 4), (3, 1), (2647, 1), (30593, 1)]) (.cons p2 (.cons p3 (.cons p2647 (.cons p30593 .nil)))) (by decide +kernel)
private theorem row15585 : Covered 15585 15586 :=
  one (certified_pair (j:=15585) (d:=495) p3887023219 p3887024209 (by decide +kernel))
private theorem p19889 : Nat.Prime 19889 :=
  certified_prime (a:=3) (f:=[(2, 4), (11, 1), (113, 1)]) (.cons p2 (.cons p11 (.cons p113 .nil))) (by decide +kernel)
private theorem p39779 : Nat.Prime 39779 :=
  certified_prime (a:=2) (f:=[(2, 1), (19889, 1)]) (.cons p2 (.cons p19889 .nil)) (by decide +kernel)
private theorem p971880529 : Nat.Prime 971880529 :=
  certified_prime (a:=19) (f:=[(2, 4), (3, 1), (509, 1), (39779, 1)]) (.cons p2 (.cons p3 (.cons p509 (.cons p39779 .nil)))) (by decide +kernel)
private theorem p3887522117 : Nat.Prime 3887522117 :=
  certified_prime (a:=2) (f:=[(2, 2), (971880529, 1)]) (.cons p2 (.cons p971880529 .nil)) (by decide +kernel)
private theorem p2719 : Nat.Prime 2719 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (151, 1)]) (.cons p2 (.cons p3 (.cons p151 .nil))) (by decide +kernel)
private theorem p1117 : Nat.Prime 1117 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p714881 : Nat.Prime 714881 :=
  certified_prime (a:=6) (f:=[(2, 7), (5, 1), (1117, 1)]) (.cons p2 (.cons p5 (.cons p1117 .nil))) (by decide +kernel)
private theorem p3887522879 : Nat.Prime 3887522879 :=
  certified_prime (a:=7) (f:=[(2, 1), (2719, 1), (714881, 1)]) (.cons p2 (.cons p2719 (.cons p714881 .nil))) (by decide +kernel)
private theorem row15586 : Covered 15586 15587 :=
  one (certified_pair (j:=15586) (d:=381) p3887522117 p3887522879 (by decide +kernel))
private theorem p37253 : Nat.Prime 37253 :=
  certified_prime (a:=2) (f:=[(2, 2), (67, 1), (139, 1)]) (.cons p2 (.cons p67 (.cons p139 .nil))) (by decide +kernel)
private theorem p1944010553 : Nat.Prime 1944010553 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (593, 1), (37253, 1)]) (.cons p2 (.cons p11 (.cons p593 (.cons p37253 .nil)))) (by decide +kernel)
private theorem p3888021107 : Nat.Prime 3888021107 :=
  certified_prime (a:=2) (f:=[(2, 1), (1944010553, 1)]) (.cons p2 (.cons p1944010553 .nil)) (by decide +kernel)
private theorem p487 : Nat.Prime 487 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 5)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p1949 : Nat.Prime 1949 :=
  certified_prime (a:=2) (f:=[(2, 2), (487, 1)]) (.cons p2 (.cons p487 .nil)) (by decide +kernel)
private theorem p12150067 : Nat.Prime 12150067 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1039, 1), (1949, 1)]) (.cons p2 (.cons p3 (.cons p1039 (.cons p1949 .nil)))) (by decide +kernel)
private theorem p48600269 : Nat.Prime 48600269 :=
  certified_prime (a:=2) (f:=[(2, 2), (12150067, 1)]) (.cons p2 (.cons p12150067 .nil)) (by decide +kernel)
private theorem p3888021521 : Nat.Prime 3888021521 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (48600269, 1)]) (.cons p2 (.cons p5 (.cons p48600269 .nil))) (by decide +kernel)
private theorem row15587 : Covered 15587 15588 :=
  one (certified_pair (j:=15587) (d:=207) p3888021107 p3888021521 (by decide +kernel))
private theorem p43205777 : Nat.Prime 43205777 :=
  certified_prime (a:=3) (f:=[(2, 4), (23, 1), (113, 1), (1039, 1)]) (.cons p2 (.cons p23 (.cons p113 (.cons p1039 .nil)))) (by decide +kernel)
private theorem p3888519931 : Nat.Prime 3888519931 :=
  certified_prime (a:=22) (f:=[(2, 1), (3, 2), (5, 1), (43205777, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43205777 .nil)))) (by decide +kernel)
private theorem p1013 : Nat.Prime 1013 :=
  certified_prime (a:=3) (f:=[(2, 2), (11, 1), (23, 1)]) (.cons p2 (.cons p11 (.cons p23 .nil))) (by decide +kernel)
private theorem p370759 : Nat.Prime 370759 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (61, 1), (1013, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p1013 .nil)))) (by decide +kernel)
private theorem p3888520393 : Nat.Prime 3888520393 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (19, 1), (23, 1), (370759, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p23 (.cons p370759 .nil))))) (by decide +kernel)
private theorem row15588 : Covered 15588 15589 :=
  one (certified_pair (j:=15588) (d:=231) p3888519931 p3888520393 (by decide +kernel))
private theorem p3191 : Nat.Prime 3191 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (11, 1), (29, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p29 .nil)))) (by decide +kernel)
private theorem p16927 : Nat.Prime 16927 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (7, 1), (13, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p31 .nil))))) (by decide +kernel)
private theorem p609373 : Nat.Prime 609373 :=
  certified_prime (a:=14) (f:=[(2, 2), (3, 2), (16927, 1)]) (.cons p2 (.cons p3 (.cons p16927 .nil))) (by decide +kernel)
private theorem p3889018487 : Nat.Prime 3889018487 :=
  certified_prime (a:=5) (f:=[(2, 1), (3191, 1), (609373, 1)]) (.cons p2 (.cons p3191 (.cons p609373 .nil))) (by decide +kernel)
private theorem p733 : Nat.Prime 733 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p61 .nil))) (by decide +kernel)
private theorem p435403 : Nat.Prime 435403 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (11, 1), (733, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p733 .nil)))) (by decide +kernel)
private theorem p3889019597 : Nat.Prime 3889019597 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (11, 1), (29, 1), (435403, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p29 (.cons p435403 .nil))))) (by decide +kernel)
private theorem row15589 : Covered 15589 15590 :=
  one (certified_pair (j:=15589) (d:=555) p3889018487 p3889019597 (by decide +kernel))
private theorem p4018097 : Nat.Prime 4018097 :=
  certified_prime (a:=3) (f:=[(2, 4), (31, 1), (8101, 1)]) (.cons p2 (.cons p31 (.cons p8101 .nil))) (by decide +kernel)
private theorem p3889517897 : Nat.Prime 3889517897 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 2), (4018097, 1)]) (.cons p2 (.cons p11 (.cons p4018097 .nil))) (by decide +kernel)
private theorem p31181 : Nat.Prime 31181 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (1559, 1)]) (.cons p2 (.cons p5 (.cons p1559 .nil))) (by decide +kernel)
private theorem p55564543 : Nat.Prime 55564543 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (11, 1), (31181, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p31181 .nil)))) (by decide +kernel)
private theorem p3889518011 : Nat.Prime 3889518011 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (55564543, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p55564543 .nil)))) (by decide +kernel)
private theorem row15590 : Covered 15590 15591 :=
  one (certified_pair (j:=15590) (d:=57) p3889517897 p3889518011 (by decide +kernel))
private theorem p5273 : Nat.Prime 5273 :=
  certified_prime (a:=3) (f:=[(2, 3), (659, 1)]) (.cons p2 (.cons p659 .nil)) (by decide +kernel)
private theorem p63277 : Nat.Prime 63277 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5273, 1)]) (.cons p2 (.cons p3 (.cons p5273 .nil))) (by decide +kernel)
private theorem p3890016853 : Nat.Prime 3890016853 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (47, 1), (109, 1), (63277, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p109 (.cons p63277 .nil))))) (by decide +kernel)
private theorem p3890016943 : Nat.Prime 3890016943 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (17, 1), (41, 1), (83, 1), (1601, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p41 (.cons p83 (.cons p1601 .nil))))))) (by decide +kernel)
private theorem row15591 : Covered 15591 15592 :=
  one (certified_pair (j:=15591) (d:=45) p3890016853 p3890016943 (by decide +kernel))
private theorem p174197 : Nat.Prime 174197 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (37, 1), (107, 1)]) (.cons p2 (.cons p11 (.cons p37 (.cons p107 .nil)))) (by decide +kernel)
private theorem p3890515799 : Nat.Prime 3890515799 :=
  certified_prime (a:=7) (f:=[(2, 1), (13, 1), (859, 1), (174197, 1)]) (.cons p2 (.cons p13 (.cons p859 (.cons p174197 .nil)))) (by decide +kernel)
private theorem p3890515949 : Nat.Prime 3890515949 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (163, 1), (457, 1), (1187, 1)]) (.cons p2 (.cons p11 (.cons p163 (.cons p457 (.cons p1187 .nil))))) (by decide +kernel)
private theorem row15592 : Covered 15592 15593 :=
  one (certified_pair (j:=15592) (d:=75) p3890515799 p3890515949 (by decide +kernel))
private theorem p2161 : Nat.Prime 2161 :=
  certified_prime (a:=23) (f:=[(2, 4), (3, 3), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p2543 : Nat.Prime 2543 :=
  certified_prime (a:=5) (f:=[(2, 1), (31, 1), (41, 1)]) (.cons p2 (.cons p31 (.cons p41 .nil))) (by decide +kernel)
private theorem p15259 : Nat.Prime 15259 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (2543, 1)]) (.cons p2 (.cons p3 (.cons p2543 .nil))) (by decide +kernel)
private theorem p3891014483 : Nat.Prime 3891014483 :=
  certified_prime (a:=2) (f:=[(2, 1), (59, 1), (2161, 1), (15259, 1)]) (.cons p2 (.cons p59 (.cons p2161 (.cons p15259 .nil)))) (by decide +kernel)
private theorem p121291 : Nat.Prime 121291 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (311, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p311 .nil))))) (by decide +kernel)
private theorem p3891015281 : Nat.Prime 3891015281 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (401, 1), (121291, 1)]) (.cons p2 (.cons p5 (.cons p401 (.cons p121291 .nil)))) (by decide +kernel)
private theorem row15593 : Covered 15593 15594 :=
  one (certified_pair (j:=15593) (d:=399) p3891014483 p3891015281 (by decide +kernel))
private theorem p439421 : Nat.Prime 439421 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (127, 1), (173, 1)]) (.cons p2 (.cons p5 (.cons p127 (.cons p173 .nil)))) (by decide +kernel)
private theorem p2636527 : Nat.Prime 2636527 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (439421, 1)]) (.cons p2 (.cons p3 (.cons p439421 .nil))) (by decide +kernel)
private theorem p3891513853 : Nat.Prime 3891513853 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (41, 1), (2636527, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p2636527 .nil)))) (by decide +kernel)
private theorem p2333 : Nat.Prime 2333 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (53, 1)]) (.cons p2 (.cons p11 (.cons p53 .nil))) (by decide +kernel)
private theorem p3891513991 : Nat.Prime 3891513991 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (13, 2), (47, 1), (2333, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 (.cons p47 (.cons p2333 .nil))))))) (by decide +kernel)
private theorem row15594 : Covered 15594 15595 :=
  one (certified_pair (j:=15594) (d:=69) p3891513853 p3891513991 (by decide +kernel))
private theorem p9397 : Nat.Prime 9397 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 4), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p11313989 : Nat.Prime 11313989 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (43, 1), (9397, 1)]) (.cons p2 (.cons p7 (.cons p43 (.cons p9397 .nil)))) (by decide +kernel)
private theorem p3892012217 : Nat.Prime 3892012217 :=
  certified_prime (a:=3) (f:=[(2, 3), (43, 1), (11313989, 1)]) (.cons p2 (.cons p43 (.cons p11313989 .nil))) (by decide +kernel)
private theorem p2221 : Nat.Prime 2221 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 .nil)))) (by decide +kernel)
private theorem p3892013771 : Nat.Prime 3892013771 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (19, 1), (23, 1), (401, 1), (2221, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p23 (.cons p401 (.cons p2221 .nil)))))) (by decide +kernel)
private theorem row15595 : Covered 15595 15596 :=
  one (certified_pair (j:=15595) (d:=777) p3892012217 p3892013771 (by decide +kernel))
private theorem p235967 : Nat.Prime 235967 :=
  certified_prime (a:=5) (f:=[(2, 1), (127, 1), (929, 1)]) (.cons p2 (.cons p127 (.cons p929 .nil))) (by decide +kernel)
private theorem p3892511633 : Nat.Prime 3892511633 :=
  certified_prime (a:=3) (f:=[(2, 4), (1031, 1), (235967, 1)]) (.cons p2 (.cons p1031 (.cons p235967 .nil))) (by decide +kernel)
private theorem p4463 : Nat.Prime 4463 :=
  certified_prime (a:=5) (f:=[(2, 1), (23, 1), (97, 1)]) (.cons p2 (.cons p23 (.cons p97 .nil))) (by decide +kernel)
private theorem p436087 : Nat.Prime 436087 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (7, 1), (3461, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p3461 .nil)))) (by decide +kernel)
private theorem p3892512563 : Nat.Prime 3892512563 :=
  certified_prime (a:=2) (f:=[(2, 1), (4463, 1), (436087, 1)]) (.cons p2 (.cons p4463 (.cons p436087 .nil))) (by decide +kernel)
private theorem row15596 : Covered 15596 15597 :=
  one (certified_pair (j:=15596) (d:=465) p3892511633 p3892512563 (by decide +kernel))
private theorem p1433 : Nat.Prime 1433 :=
  certified_prime (a:=3) (f:=[(2, 3), (179, 1)]) (.cons p2 (.cons p179 .nil)) (by decide +kernel)
private theorem p3593 : Nat.Prime 3593 :=
  certified_prime (a:=3) (f:=[(2, 3), (449, 1)]) (.cons p2 (.cons p449 .nil)) (by decide +kernel)
private theorem p7187 : Nat.Prime 7187 :=
  certified_prime (a:=2) (f:=[(2, 1), (3593, 1)]) (.cons p2 (.cons p3593 .nil)) (by decide +kernel)
private theorem p3893011039 : Nat.Prime 3893011039 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 3), (7, 1), (1433, 1), (7187, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1433 (.cons p7187 .nil))))) (by decide +kernel)
private theorem p324417619 : Nat.Prime 324417619 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (67, 1), (83, 1), (463, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p67 (.cons p83 (.cons p463 .nil)))))) (by decide +kernel)
private theorem p3893011429 : Nat.Prime 3893011429 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (324417619, 1)]) (.cons p2 (.cons p3 (.cons p324417619 .nil))) (by decide +kernel)
private theorem row15597 : Covered 15597 15598 :=
  one (certified_pair (j:=15597) (d:=195) p3893011039 p3893011429 (by decide +kernel))
private theorem p1171 : Nat.Prime 1171 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p4241 : Nat.Prime 4241 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (53, 1)]) (.cons p2 (.cons p5 (.cons p53 .nil))) (by decide +kernel)
private theorem p9932423 : Nat.Prime 9932423 :=
  certified_prime (a:=5) (f:=[(2, 1), (1171, 1), (4241, 1)]) (.cons p2 (.cons p1171 (.cons p4241 .nil))) (by decide +kernel)
private theorem p3893509817 : Nat.Prime 3893509817 :=
  certified_prime (a:=5) (f:=[(2, 3), (7, 2), (9932423, 1)]) (.cons p2 (.cons p7 (.cons p9932423 .nil))) (by decide +kernel)
private theorem p3359 : Nat.Prime 3359 :=
  certified_prime (a:=11) (f:=[(2, 1), (23, 1), (73, 1)]) (.cons p2 (.cons p23 (.cons p73 .nil))) (by decide +kernel)
private theorem p114515029 : Nat.Prime 114515029 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (947, 1), (3359, 1)]) (.cons p2 (.cons p3 (.cons p947 (.cons p3359 .nil)))) (by decide +kernel)
private theorem p3893510987 : Nat.Prime 3893510987 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (114515029, 1)]) (.cons p2 (.cons p17 (.cons p114515029 .nil))) (by decide +kernel)
private theorem row15598 : Covered 15598 15599 :=
  one (certified_pair (j:=15598) (d:=585) p3893509817 p3893510987 (by decide +kernel))
private theorem p43891 : Nat.Prime 43891 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (11, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p19 .nil)))))) (by decide +kernel)
private theorem p3894009521 : Nat.Prime 3894009521 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (1109, 1), (43891, 1)]) (.cons p2 (.cons p5 (.cons p1109 (.cons p43891 .nil)))) (by decide +kernel)
private theorem p15809 : Nat.Prime 15809 :=
  certified_prime (a:=3) (f:=[(2, 6), (13, 1), (19, 1)]) (.cons p2 (.cons p13 (.cons p19 .nil))) (by decide +kernel)
private theorem p102473939 : Nat.Prime 102473939 :=
  certified_prime (a:=6) (f:=[(2, 1), (7, 1), (463, 1), (15809, 1)]) (.cons p2 (.cons p7 (.cons p463 (.cons p15809 .nil)))) (by decide +kernel)
private theorem p3894009683 : Nat.Prime 3894009683 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (102473939, 1)]) (.cons p2 (.cons p19 (.cons p102473939 .nil))) (by decide +kernel)
private theorem row15599 : Covered 15599 15600 :=
  one (certified_pair (j:=15599) (d:=81) p3894009521 p3894009683 (by decide +kernel))
private theorem p8821 : Nat.Prime 8821 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (7, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p324542233 : Nat.Prime 324542233 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (7, 1), (73, 1), (8821, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p73 (.cons p8821 .nil))))) (by decide +kernel)
private theorem p3894506797 : Nat.Prime 3894506797 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (324542233, 1)]) (.cons p2 (.cons p3 (.cons p324542233 .nil))) (by decide +kernel)
private theorem p1055423 : Nat.Prime 1055423 :=
  certified_prime (a:=5) (f:=[(2, 1), (41, 1), (61, 1), (211, 1)]) (.cons p2 (.cons p41 (.cons p61 (.cons p211 .nil)))) (by decide +kernel)
private theorem p3894510871 : Nat.Prime 3894510871 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (41, 1), (1055423, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 (.cons p1055423 .nil))))) (by decide +kernel)
private theorem row15600 : Covered 15600 15601 :=
  one (certified_pair (j:=15600) (d:=2037) p3894506797 p3894510871 (by decide +kernel))
private theorem p2173553 : Nat.Prime 2173553 :=
  certified_prime (a:=3) (f:=[(2, 4), (17, 1), (61, 1), (131, 1)]) (.cons p2 (.cons p17 (.cons p61 (.cons p131 .nil)))) (by decide +kernel)
private theorem p69553697 : Nat.Prime 69553697 :=
  certified_prime (a:=3) (f:=[(2, 5), (2173553, 1)]) (.cons p2 (.cons p2173553 .nil)) (by decide +kernel)
private theorem p3895007033 : Nat.Prime 3895007033 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (69553697, 1)]) (.cons p2 (.cons p7 (.cons p69553697 .nil))) (by decide +kernel)
private theorem p11369 : Nat.Prime 11369 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 2), (29, 1)]) (.cons p2 (.cons p7 (.cons p29 .nil))) (by decide +kernel)
private theorem p22739 : Nat.Prime 22739 :=
  certified_prime (a:=2) (f:=[(2, 1), (11369, 1)]) (.cons p2 (.cons p11369 .nil)) (by decide +kernel)
private theorem p10414463 : Nat.Prime 10414463 :=
  certified_prime (a:=5) (f:=[(2, 1), (229, 1), (22739, 1)]) (.cons p2 (.cons p229 (.cons p22739 .nil))) (by decide +kernel)
private theorem p3895009163 : Nat.Prime 3895009163 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (17, 1), (10414463, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p10414463 .nil)))) (by decide +kernel)
private theorem row15601 : Covered 15601 15602 :=
  one (certified_pair (j:=15601) (d:=1065) p3895007033 p3895009163 (by decide +kernel))
private theorem p35279 : Nat.Prime 35279 :=
  certified_prime (a:=29) (f:=[(2, 1), (31, 1), (569, 1)]) (.cons p2 (.cons p31 (.cons p569 .nil))) (by decide +kernel)
private theorem p3895507181 : Nat.Prime 3895507181 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (5521, 1), (35279, 1)]) (.cons p2 (.cons p5 (.cons p5521 (.cons p35279 .nil)))) (by decide +kernel)
private theorem p30727 : Nat.Prime 30727 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (569, 1)]) (.cons p2 (.cons p3 (.cons p569 .nil))) (by decide +kernel)
private theorem p63389 : Nat.Prime 63389 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (23, 1), (53, 1)]) (.cons p2 (.cons p13 (.cons p23 (.cons p53 .nil)))) (by decide +kernel)
private theorem p3895507607 : Nat.Prime 3895507607 :=
  certified_prime (a:=5) (f:=[(2, 1), (30727, 1), (63389, 1)]) (.cons p2 (.cons p30727 (.cons p63389 .nil))) (by decide +kernel)
private theorem row15602 : Covered 15602 15603 :=
  one (certified_pair (j:=15602) (d:=213) p3895507181 p3895507607 (by decide +kernel))
private theorem p557 : Nat.Prime 557 :=
  certified_prime (a:=2) (f:=[(2, 2), (139, 1)]) (.cons p2 (.cons p139 .nil)) (by decide +kernel)
private theorem p3896006683 : Nat.Prime 3896006683 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (29, 1), (61, 1), (557, 1), (659, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p61 (.cons p557 (.cons p659 .nil)))))) (by decide +kernel)
private theorem p881 : Nat.Prime 881 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (11, 1)]) (.cons p2 (.cons p5 (.cons p11 .nil))) (by decide +kernel)
private theorem p292493 : Nat.Prime 292493 :=
  certified_prime (a:=3) (f:=[(2, 2), (83, 1), (881, 1)]) (.cons p2 (.cons p83 (.cons p881 .nil))) (by decide +kernel)
private theorem p3896006761 : Nat.Prime 3896006761 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (5, 1), (37, 1), (292493, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 (.cons p292493 .nil))))) (by decide +kernel)
private theorem row15603 : Covered 15603 15604 :=
  one (certified_pair (j:=15603) (d:=39) p3896006683 p3896006761 (by decide +kernel))
private theorem p173827 : Nat.Prime 173827 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (29, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p37 .nil)))) (by decide +kernel)
private theorem p974126509 : Nat.Prime 974126509 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (467, 1), (173827, 1)]) (.cons p2 (.cons p3 (.cons p467 (.cons p173827 .nil)))) (by decide +kernel)
private theorem p3896506037 : Nat.Prime 3896506037 :=
  certified_prime (a:=2) (f:=[(2, 2), (974126509, 1)]) (.cons p2 (.cons p974126509 .nil)) (by decide +kernel)
private theorem p577 : Nat.Prime 577 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 2)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p3463 : Nat.Prime 3463 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (577, 1)]) (.cons p2 (.cons p3 (.cons p577 .nil))) (by decide +kernel)
private theorem p180077 : Nat.Prime 180077 :=
  certified_prime (a:=3) (f:=[(2, 2), (13, 1), (3463, 1)]) (.cons p2 (.cons p13 (.cons p3463 .nil))) (by decide +kernel)
private theorem p3896506127 : Nat.Prime 3896506127 :=
  certified_prime (a:=5) (f:=[(2, 1), (31, 1), (349, 1), (180077, 1)]) (.cons p2 (.cons p31 (.cons p349 (.cons p180077 .nil)))) (by decide +kernel)
private theorem row15604 : Covered 15604 15605 :=
  one (certified_pair (j:=15604) (d:=45) p3896506037 p3896506127 (by decide +kernel))
private theorem p857 : Nat.Prime 857 :=
  certified_prime (a:=3) (f:=[(2, 3), (107, 1)]) (.cons p2 (.cons p107 .nil)) (by decide +kernel)
private theorem p3897005249 : Nat.Prime 3897005249 :=
  certified_prime (a:=3) (f:=[(2, 6), (227, 1), (313, 1), (857, 1)]) (.cons p2 (.cons p227 (.cons p313 (.cons p857 .nil)))) (by decide +kernel)
private theorem p3035051 : Nat.Prime 3035051 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 2), (101, 1), (601, 1)]) (.cons p2 (.cons p5 (.cons p101 (.cons p601 .nil)))) (by decide +kernel)
private theorem p18210307 : Nat.Prime 18210307 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (3035051, 1)]) (.cons p2 (.cons p3 (.cons p3035051 .nil))) (by decide +kernel)
private theorem p3897005699 : Nat.Prime 3897005699 :=
  certified_prime (a:=2) (f:=[(2, 1), (107, 1), (18210307, 1)]) (.cons p2 (.cons p107 (.cons p18210307 .nil))) (by decide +kernel)
private theorem row15605 : Covered 15605 15606 :=
  one (certified_pair (j:=15605) (d:=225) p3897005249 p3897005699 (by decide +kernel))
private theorem p3301 : Nat.Prime 3301 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p6628409 : Nat.Prime 6628409 :=
  certified_prime (a:=3) (f:=[(2, 3), (251, 1), (3301, 1)]) (.cons p2 (.cons p251 (.cons p3301 .nil))) (by decide +kernel)
private theorem p3897504493 : Nat.Prime 3897504493 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 2), (6628409, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p6628409 .nil)))) (by decide +kernel)
private theorem p34188643 : Nat.Prime 34188643 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 6), (131, 1), (179, 1)]) (.cons p2 (.cons p3 (.cons p131 (.cons p179 .nil)))) (by decide +kernel)
private theorem p3897505303 : Nat.Prime 3897505303 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (19, 1), (34188643, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p34188643 .nil)))) (by decide +kernel)
private theorem row15606 : Covered 15606 15607 :=
  one (certified_pair (j:=15606) (d:=405) p3897504493 p3897505303 (by decide +kernel))
private theorem p1879 : Nat.Prime 1879 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (313, 1)]) (.cons p2 (.cons p3 (.cons p313 .nil))) (by decide +kernel)
private theorem p6101 : Nat.Prime 6101 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (61, 1)]) (.cons p2 (.cons p5 (.cons p61 .nil))) (by decide +kernel)
private theorem p12203 : Nat.Prime 12203 :=
  certified_prime (a:=2) (f:=[(2, 1), (6101, 1)]) (.cons p2 (.cons p6101 .nil)) (by decide +kernel)
private theorem p3898004291 : Nat.Prime 3898004291 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (17, 1), (1879, 1), (12203, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p1879 (.cons p12203 .nil))))) (by decide +kernel)
private theorem p336499 : Nat.Prime 336499 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (3299, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p3299 .nil)))) (by decide +kernel)
private theorem p3898004417 : Nat.Prime 3898004417 :=
  certified_prime (a:=3) (f:=[(2, 6), (181, 1), (336499, 1)]) (.cons p2 (.cons p181 (.cons p336499 .nil))) (by decide +kernel)
private theorem row15607 : Covered 15607 15608 :=
  one (certified_pair (j:=15607) (d:=63) p3898004291 p3898004417 (by decide +kernel))
private theorem p3169 : Nat.Prime 3169 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p6151 : Nat.Prime 6151 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 .nil)))) (by decide +kernel)
private theorem p194925191 : Nat.Prime 194925191 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (3169, 1), (6151, 1)]) (.cons p2 (.cons p5 (.cons p3169 (.cons p6151 .nil)))) (by decide +kernel)
private theorem p3898503821 : Nat.Prime 3898503821 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (194925191, 1)]) (.cons p2 (.cons p5 (.cons p194925191 .nil))) (by decide +kernel)
private theorem p177204721 : Nat.Prime 177204721 :=
  certified_prime (a:=26) (f:=[(2, 4), (3, 1), (5, 1), (7, 1), (11, 1), (43, 1), (223, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p43 (.cons p223 .nil))))))) (by decide +kernel)
private theorem p3898503863 : Nat.Prime 3898503863 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (177204721, 1)]) (.cons p2 (.cons p11 (.cons p177204721 .nil))) (by decide +kernel)
private theorem row15608 : Covered 15608 15609 :=
  one (certified_pair (j:=15608) (d:=21) p3898503821 p3898503863 (by decide +kernel))
private theorem p11329 : Nat.Prime 11329 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p59 .nil))) (by decide +kernel)
private theorem p271897 : Nat.Prime 271897 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (11329, 1)]) (.cons p2 (.cons p3 (.cons p11329 .nil))) (by decide +kernel)
private theorem p3899002981 : Nat.Prime 3899002981 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (239, 1), (271897, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p239 (.cons p271897 .nil))))) (by decide +kernel)
private theorem p4993 : Nat.Prime 4993 :=
  certified_prime (a:=5) (f:=[(2, 7), (3, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p14461 : Nat.Prime 14461 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (241, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p241 .nil)))) (by decide +kernel)
private theorem p3899003743 : Nat.Prime 3899003743 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 3), (4993, 1), (14461, 1)]) (.cons p2 (.cons p3 (.cons p4993 (.cons p14461 .nil)))) (by decide +kernel)
private theorem row15609 : Covered 15609 15610 :=
  one (certified_pair (j:=15609) (d:=381) p3899002981 p3899003743 (by decide +kernel))
private theorem p141041 : Nat.Prime 141041 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (41, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p43 .nil)))) (by decide +kernel)
private theorem p6769969 : Nat.Prime 6769969 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (141041, 1)]) (.cons p2 (.cons p3 (.cons p141041 .nil))) (by decide +kernel)
private theorem p974875537 : Nat.Prime 974875537 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (6769969, 1)]) (.cons p2 (.cons p3 (.cons p6769969 .nil))) (by decide +kernel)
private theorem p3899502149 : Nat.Prime 3899502149 :=
  certified_prime (a:=2) (f:=[(2, 2), (974875537, 1)]) (.cons p2 (.cons p974875537 .nil)) (by decide +kernel)
private theorem p6329 : Nat.Prime 6329 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (113, 1)]) (.cons p2 (.cons p7 (.cons p113 .nil))) (by decide +kernel)
private theorem p12659 : Nat.Prime 12659 :=
  certified_prime (a:=2) (f:=[(2, 1), (6329, 1)]) (.cons p2 (.cons p6329 .nil)) (by decide +kernel)
private theorem p22003 : Nat.Prime 22003 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (19, 1), (193, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p193 .nil)))) (by decide +kernel)
private theorem p3899503679 : Nat.Prime 3899503679 :=
  certified_prime (a:=11) (f:=[(2, 1), (7, 1), (12659, 1), (22003, 1)]) (.cons p2 (.cons p7 (.cons p12659 (.cons p22003 .nil)))) (by decide +kernel)
private theorem row15610 : Covered 15610 15611 :=
  one (certified_pair (j:=15610) (d:=765) p3899502149 p3899503679 (by decide +kernel))
private theorem p177272839 : Nat.Prime 177272839 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (17, 1), (167, 1), (3469, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p167 (.cons p3469 .nil))))) (by decide +kernel)
private theorem p3900002459 : Nat.Prime 3900002459 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (177272839, 1)]) (.cons p2 (.cons p11 (.cons p177272839 .nil))) (by decide +kernel)
private theorem p9497 : Nat.Prime 9497 :=
  certified_prime (a:=3) (f:=[(2, 3), (1187, 1)]) (.cons p2 (.cons p1187 .nil)) (by decide +kernel)
private theorem p1557509 : Nat.Prime 1557509 :=
  certified_prime (a:=2) (f:=[(2, 2), (41, 1), (9497, 1)]) (.cons p2 (.cons p41 (.cons p9497 .nil))) (by decide +kernel)
private theorem p3900002537 : Nat.Prime 3900002537 :=
  certified_prime (a:=3) (f:=[(2, 3), (313, 1), (1557509, 1)]) (.cons p2 (.cons p313 (.cons p1557509 .nil))) (by decide +kernel)
private theorem row15611 : Covered 15611 15612 :=
  one (certified_pair (j:=15611) (d:=39) p3900002459 p3900002537 (by decide +kernel))
private theorem p524261 : Nat.Prime 524261 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (2383, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p2383 .nil)))) (by decide +kernel)
private theorem p3900501841 : Nat.Prime 3900501841 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 1), (31, 1), (524261, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 (.cons p524261 .nil))))) (by decide +kernel)
private theorem p1094417 : Nat.Prime 1094417 :=
  certified_prime (a:=3) (f:=[(2, 4), (73, 1), (937, 1)]) (.cons p2 (.cons p73 (.cons p937 .nil))) (by decide +kernel)
private theorem p19699507 : Nat.Prime 19699507 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (1094417, 1)]) (.cons p2 (.cons p3 (.cons p1094417 .nil))) (by decide +kernel)
private theorem p3900502387 : Nat.Prime 3900502387 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (11, 1), (19699507, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p19699507 .nil)))) (by decide +kernel)
private theorem row15612 : Covered 15612 15613 :=
  one (certified_pair (j:=15612) (d:=273) p3900501841 p3900502387 (by decide +kernel))
private theorem p1301 : Nat.Prime 1301 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p81270869 : Nat.Prime 81270869 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (23, 1), (97, 1), (1301, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p97 (.cons p1301 .nil))))) (by decide +kernel)
private theorem p975250429 : Nat.Prime 975250429 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (81270869, 1)]) (.cons p2 (.cons p3 (.cons p81270869 .nil))) (by decide +kernel)
private theorem p3901001717 : Nat.Prime 3901001717 :=
  certified_prime (a:=2) (f:=[(2, 2), (975250429, 1)]) (.cons p2 (.cons p975250429 .nil)) (by decide +kernel)
private theorem p150038531 : Nat.Prime 150038531 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (101, 1), (149, 1), (997, 1)]) (.cons p2 (.cons p5 (.cons p101 (.cons p149 (.cons p997 .nil))))) (by decide +kernel)
private theorem p3901001807 : Nat.Prime 3901001807 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (150038531, 1)]) (.cons p2 (.cons p13 (.cons p150038531 .nil))) (by decide +kernel)
private theorem row15613 : Covered 15613 15614 :=
  one (certified_pair (j:=15613) (d:=45) p3901001717 p3901001807 (by decide +kernel))
private theorem p17747 : Nat.Prime 17747 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (467, 1)]) (.cons p2 (.cons p19 (.cons p467 .nil))) (by decide +kernel)
private theorem p48768757 : Nat.Prime 48768757 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (229, 1), (17747, 1)]) (.cons p2 (.cons p3 (.cons p229 (.cons p17747 .nil)))) (by decide +kernel)
private theorem p1950750281 : Nat.Prime 1950750281 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (48768757, 1)]) (.cons p2 (.cons p5 (.cons p48768757 .nil))) (by decide +kernel)
private theorem p3901500563 : Nat.Prime 3901500563 :=
  certified_prime (a:=2) (f:=[(2, 1), (1950750281, 1)]) (.cons p2 (.cons p1950750281 .nil)) (by decide +kernel)
private theorem p840841 : Nat.Prime 840841 :=
  certified_prime (a:=41) (f:=[(2, 3), (3, 1), (5, 1), (7, 2), (11, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p13 .nil)))))) (by decide +kernel)
private theorem p48768779 : Nat.Prime 48768779 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (840841, 1)]) (.cons p2 (.cons p29 (.cons p840841 .nil))) (by decide +kernel)
private theorem p3901502321 : Nat.Prime 3901502321 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (48768779, 1)]) (.cons p2 (.cons p5 (.cons p48768779 .nil))) (by decide +kernel)
private theorem row15614 : Covered 15614 15615 :=
  one (certified_pair (j:=15614) (d:=879) p3901500563 p3901502321 (by decide +kernel))
private theorem p60077 : Nat.Prime 60077 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 1), (653, 1)]) (.cons p2 (.cons p23 (.cons p653 .nil))) (by decide +kernel)
private theorem p3902001151 : Nat.Prime 3902001151 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 2), (433, 1), (60077, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p433 (.cons p60077 .nil))))) (by decide +kernel)
private theorem p3902001157 : Nat.Prime 3902001157 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (29, 2), (359, 2)]) (.cons p2 (.cons p3 (.cons p29 (.cons p359 .nil)))) (by decide +kernel)
private theorem row15615 : Covered 15615 15616 :=
  one (certified_pair (j:=15615) (d:=3) p3902001151 p3902001157 (by decide +kernel))
private theorem p3902500247 : Nat.Prime 3902500247 :=
  certified_prime (a:=7) (f:=[(2, 1), (17, 1), (29, 1), (199, 1), (19889, 1)]) (.cons p2 (.cons p17 (.cons p29 (.cons p199 (.cons p19889 .nil))))) (by decide +kernel)
private theorem p787 : Nat.Prime 787 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p131 .nil))) (by decide +kernel)
private theorem p4723 : Nat.Prime 4723 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (787, 1)]) (.cons p2 (.cons p3 (.cons p787 .nil))) (by decide +kernel)
private theorem p3902501549 : Nat.Prime 3902501549 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (89, 1), (211, 1), (4723, 1)]) (.cons p2 (.cons p11 (.cons p89 (.cons p211 (.cons p4723 .nil))))) (by decide +kernel)
private theorem row15616 : Covered 15616 15617 :=
  one (certified_pair (j:=15616) (d:=651) p3902500247 p3902501549 (by decide +kernel))
private theorem p630737 : Nat.Prime 630737 :=
  certified_prime (a:=3) (f:=[(2, 4), (79, 1), (499, 1)]) (.cons p2 (.cons p79 (.cons p499 .nil))) (by decide +kernel)
private theorem p3903000557 : Nat.Prime 3903000557 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (13, 1), (17, 1), (630737, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p17 (.cons p630737 .nil))))) (by decide +kernel)
private theorem p5653 : Nat.Prime 5653 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (157, 1)]) (.cons p2 (.cons p3 (.cons p157 .nil))) (by decide +kernel)
private theorem p3903000791 : Nat.Prime 3903000791 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (13, 1), (47, 1), (113, 1), (5653, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p47 (.cons p113 (.cons p5653 .nil)))))) (by decide +kernel)
private theorem row15617 : Covered 15617 15618 :=
  one (certified_pair (j:=15617) (d:=117) p3903000557 p3903000791 (by decide +kernel))
private theorem p15139 : Nat.Prime 15139 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (29, 2)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p3903500317 : Nat.Prime 3903500317 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (15139, 1), (21487, 1)]) (.cons p2 (.cons p3 (.cons p15139 (.cons p21487 .nil)))) (by decide +kernel)
private theorem p63577 : Nat.Prime 63577 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (883, 1)]) (.cons p2 (.cons p3 (.cons p883 .nil))) (by decide +kernel)
private theorem p3903500647 : Nat.Prime 3903500647 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 4), (379, 1), (63577, 1)]) (.cons p2 (.cons p3 (.cons p379 (.cons p63577 .nil)))) (by decide +kernel)
private theorem row15618 : Covered 15618 15619 :=
  one (certified_pair (j:=15618) (d:=165) p3903500317 p3903500647 (by decide +kernel))
private theorem p15619 : Nat.Prime 15619 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (19, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p137 .nil)))) (by decide +kernel)
private theorem p244000019 : Nat.Prime 244000019 :=
  certified_prime (a:=2) (f:=[(2, 1), (73, 1), (107, 1), (15619, 1)]) (.cons p2 (.cons p73 (.cons p107 (.cons p15619 .nil)))) (by decide +kernel)
private theorem p1952000153 : Nat.Prime 1952000153 :=
  certified_prime (a:=3) (f:=[(2, 3), (244000019, 1)]) (.cons p2 (.cons p244000019 .nil)) (by decide +kernel)
private theorem p3904000307 : Nat.Prime 3904000307 :=
  certified_prime (a:=2) (f:=[(2, 1), (1952000153, 1)]) (.cons p2 (.cons p1952000153 .nil)) (by decide +kernel)
private theorem p7507 : Nat.Prime 7507 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (139, 1)]) (.cons p2 (.cons p3 (.cons p139 .nil))) (by decide +kernel)
private theorem p5417 : Nat.Prime 5417 :=
  certified_prime (a:=3) (f:=[(2, 3), (677, 1)]) (.cons p2 (.cons p677 .nil)) (by decide +kernel)
private theorem p32503 : Nat.Prime 32503 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5417, 1)]) (.cons p2 (.cons p3 (.cons p5417 .nil))) (by decide +kernel)
private theorem p3904000337 : Nat.Prime 3904000337 :=
  certified_prime (a:=3) (f:=[(2, 4), (7507, 1), (32503, 1)]) (.cons p2 (.cons p7507 (.cons p32503 .nil))) (by decide +kernel)
private theorem row15619 : Covered 15619 15620 :=
  one (certified_pair (j:=15619) (d:=15) p3904000307 p3904000337 (by decide +kernel))
private theorem p14321 : Nat.Prime 14321 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (179, 1)]) (.cons p2 (.cons p5 (.cons p179 .nil))) (by decide +kernel)
private theorem p28643 : Nat.Prime 28643 :=
  certified_prime (a:=2) (f:=[(2, 1), (14321, 1)]) (.cons p2 (.cons p14321 .nil)) (by decide +kernel)
private theorem p3904499189 : Nat.Prime 3904499189 :=
  certified_prime (a:=2) (f:=[(2, 2), (53, 1), (643, 1), (28643, 1)]) (.cons p2 (.cons p53 (.cons p643 (.cons p28643 .nil)))) (by decide +kernel)
private theorem p2767 : Nat.Prime 2767 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (461, 1)]) (.cons p2 (.cons p3 (.cons p461 .nil))) (by decide +kernel)
private theorem p11069 : Nat.Prime 11069 :=
  certified_prime (a:=2) (f:=[(2, 2), (2767, 1)]) (.cons p2 (.cons p2767 .nil)) (by decide +kernel)
private theorem p13567 : Nat.Prime 13567 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (17, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p19 .nil))))) (by decide +kernel)
private theorem p3904501199 : Nat.Prime 3904501199 :=
  certified_prime (a:=7) (f:=[(2, 1), (13, 1), (11069, 1), (13567, 1)]) (.cons p2 (.cons p13 (.cons p11069 (.cons p13567 .nil)))) (by decide +kernel)
private theorem row15620 : Covered 15620 15621 :=
  one (certified_pair (j:=15620) (d:=1005) p3904499189 p3904501199 (by decide +kernel))
private theorem p59166661 : Nat.Prime 59166661 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (179, 1), (787, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p179 (.cons p787 .nil)))))) (by decide +kernel)
private theorem p3904999627 : Nat.Prime 3904999627 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (59166661, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p59166661 .nil)))) (by decide +kernel)
private theorem p3905000569 : Nat.Prime 3905000569 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (7, 1), (29, 1), (53, 1), (71, 2)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 (.cons p53 (.cons p71 .nil)))))) (by decide +kernel)
private theorem row15621 : Covered 15621 15622 :=
  one (certified_pair (j:=15621) (d:=471) p3904999627 p3905000569 (by decide +kernel))
private theorem p243091 : Nat.Prime 243091 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (37, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 (.cons p73 .nil))))) (by decide +kernel)
private theorem p3905500007 : Nat.Prime 3905500007 :=
  certified_prime (a:=5) (f:=[(2, 1), (29, 1), (277, 1), (243091, 1)]) (.cons p2 (.cons p29 (.cons p277 (.cons p243091 .nil)))) (by decide +kernel)
private theorem p20959 : Nat.Prime 20959 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (7, 1), (499, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p499 .nil)))) (by decide +kernel)
private theorem p3905500061 : Nat.Prime 3905500061 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (11, 3), (20959, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p20959 .nil))))) (by decide +kernel)
private theorem row15622 : Covered 15622 15623 :=
  one (certified_pair (j:=15622) (d:=27) p3905500007 p3905500061 (by decide +kernel))
private theorem p4531321 : Nat.Prime 4531321 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 2), (5, 1), (41, 1), (307, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 (.cons p307 .nil))))) (by decide +kernel)
private theorem p3905998703 : Nat.Prime 3905998703 :=
  certified_prime (a:=5) (f:=[(2, 1), (431, 1), (4531321, 1)]) (.cons p2 (.cons p431 (.cons p4531321 .nil))) (by decide +kernel)
private theorem p1129 : Nat.Prime 1129 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p1193 : Nat.Prime 1193 :=
  certified_prime (a:=3) (f:=[(2, 3), (149, 1)]) (.cons p2 (.cons p149 .nil)) (by decide +kernel)
private theorem p3906001301 : Nat.Prime 3906001301 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 2), (29, 1), (1129, 1), (1193, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p1129 (.cons p1193 .nil))))) (by decide +kernel)
private theorem row15623 : Covered 15623 15624 :=
  one (certified_pair (j:=15623) (d:=1299) p3905998703 p3906001301 (by decide +kernel))
private theorem p3617 : Nat.Prime 3617 :=
  certified_prime (a:=3) (f:=[(2, 5), (113, 1)]) (.cons p2 (.cons p113 .nil)) (by decide +kernel)
private theorem p412339 : Nat.Prime 412339 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (19, 1), (3617, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p3617 .nil)))) (by decide +kernel)
private theorem p3906499687 : Nat.Prime 3906499687 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (1579, 1), (412339, 1)]) (.cons p2 (.cons p3 (.cons p1579 (.cons p412339 .nil)))) (by decide +kernel)
private theorem p4423 : Nat.Prime 4423 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p67 .nil)))) (by decide +kernel)
private theorem p6926419 : Nat.Prime 6926419 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (29, 1), (4423, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p4423 .nil)))) (by decide +kernel)
private theorem p3906500317 : Nat.Prime 3906500317 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (47, 1), (6926419, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p6926419 .nil)))) (by decide +kernel)
private theorem row15624 : Covered 15624 15625 :=
  one (certified_pair (j:=15624) (d:=315) p3906499687 p3906500317 (by decide +kernel))
private theorem p2351 : Nat.Prime 2351 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 2), (47, 1)]) (.cons p2 (.cons p5 (.cons p47 .nil))) (by decide +kernel)
private theorem p1753 : Nat.Prime 1753 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p73 .nil))) (by decide +kernel)
private theorem p830923 : Nat.Prime 830923 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (79, 1), (1753, 1)]) (.cons p2 (.cons p3 (.cons p79 (.cons p1753 .nil)))) (by decide +kernel)
private theorem p3906999947 : Nat.Prime 3906999947 :=
  certified_prime (a:=2) (f:=[(2, 1), (2351, 1), (830923, 1)]) (.cons p2 (.cons p2351 (.cons p830923 .nil))) (by decide +kernel)
private theorem p1439 : Nat.Prime 1439 :=
  certified_prime (a:=7) (f:=[(2, 1), (719, 1)]) (.cons p2 (.cons p719 .nil)) (by decide +kernel)
private theorem p3907000121 : Nat.Prime 3907000121 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (103, 1), (659, 1), (1439, 1)]) (.cons p2 (.cons p5 (.cons p103 (.cons p659 (.cons p1439 .nil))))) (by decide +kernel)
private theorem row15625 : Covered 15625 15626 :=
  one (certified_pair (j:=15625) (d:=87) p3906999947 p3907000121 (by decide +kernel))
private theorem p3907499909 : Nat.Prime 3907499909 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (59, 1), (73, 2), (239, 1)]) (.cons p2 (.cons p13 (.cons p59 (.cons p73 (.cons p239 .nil))))) (by decide +kernel)
private theorem p34763 : Nat.Prime 34763 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (13, 1), (191, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p191 .nil)))) (by decide +kernel)
private theorem p114926479 : Nat.Prime 114926479 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (19, 1), (29, 1), (34763, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p29 (.cons p34763 .nil))))) (by decide +kernel)
private theorem p3907500287 : Nat.Prime 3907500287 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (114926479, 1)]) (.cons p2 (.cons p17 (.cons p114926479 .nil))) (by decide +kernel)
private theorem row15626 : Covered 15626 15627 :=
  one (certified_pair (j:=15626) (d:=189) p3907499909 p3907500287 (by decide +kernel))
private theorem p114269 : Nat.Prime 114269 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (11, 1), (53, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p53 .nil)))) (by decide +kernel)
private theorem p17140351 : Nat.Prime 17140351 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (114269, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p114269 .nil)))) (by decide +kernel)
private theorem p3908000029 : Nat.Prime 3908000029 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (19, 1), (17140351, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p17140351 .nil)))) (by decide +kernel)
private theorem p473009 : Nat.Prime 473009 :=
  certified_prime (a:=3) (f:=[(2, 4), (17, 1), (37, 1), (47, 1)]) (.cons p2 (.cons p17 (.cons p37 (.cons p47 .nil)))) (by decide +kernel)
private theorem p3908000359 : Nat.Prime 3908000359 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 5), (17, 1), (473009, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p473009 .nil)))) (by decide +kernel)
private theorem row15627 : Covered 15627 15628 :=
  one (certified_pair (j:=15627) (d:=165) p3908000029 p3908000359 (by decide +kernel))
private theorem p4373 : Nat.Prime 4373 :=
  certified_prime (a:=2) (f:=[(2, 2), (1093, 1)]) (.cons p2 (.cons p1093 .nil)) (by decide +kernel)
private theorem p3908499941 : Nat.Prime 3908499941 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (23, 1), (29, 1), (67, 1), (4373, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p29 (.cons p67 (.cons p4373 .nil)))))) (by decide +kernel)
private theorem p1884523 : Nat.Prime 1884523 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (443, 1), (709, 1)]) (.cons p2 (.cons p3 (.cons p443 (.cons p709 .nil)))) (by decide +kernel)
private theorem p3908500703 : Nat.Prime 3908500703 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (61, 1), (1884523, 1)]) (.cons p2 (.cons p17 (.cons p61 (.cons p1884523 .nil)))) (by decide +kernel)
private theorem row15628 : Covered 15628 15629 :=
  one (certified_pair (j:=15628) (d:=381) p3908499941 p3908500703 (by decide +kernel))
private theorem p1699 : Nat.Prime 1699 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (283, 1)]) (.cons p2 (.cons p3 (.cons p283 .nil))) (by decide +kernel)
private theorem p428149 : Nat.Prime 428149 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (7, 1), (1699, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1699 .nil)))) (by decide +kernel)
private theorem p3909000371 : Nat.Prime 3909000371 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (83, 1), (428149, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p83 (.cons p428149 .nil))))) (by decide +kernel)
private theorem p22273 : Nat.Prime 22273 :=
  certified_prime (a:=5) (f:=[(2, 8), (3, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p3909000593 : Nat.Prime 3909000593 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (1567, 1), (22273, 1)]) (.cons p2 (.cons p7 (.cons p1567 (.cons p22273 .nil)))) (by decide +kernel)
private theorem row15629 : Covered 15629 15630 :=
  one (certified_pair (j:=15629) (d:=111) p3909000371 p3909000593 (by decide +kernel))
private theorem p20021 : Nat.Prime 20021 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (7, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p13 .nil))))) (by decide +kernel)
private theorem p3909500671 : Nat.Prime 3909500671 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (23, 1), (283, 1), (20021, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p283 (.cons p20021 .nil)))))) (by decide +kernel)
private theorem p613 : Nat.Prime 613 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p3909500677 : Nat.Prime 3909500677 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (17, 2), (613, 2)]) (.cons p2 (.cons p3 (.cons p17 (.cons p613 .nil)))) (by decide +kernel)
private theorem row15630 : Covered 15630 15631 :=
  one (certified_pair (j:=15630) (d:=3) p3909500671 p3909500677 (by decide +kernel))
private theorem p394153 : Nat.Prime 394153 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (11, 1), (1493, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p1493 .nil)))) (by decide +kernel)
private theorem p1576613 : Nat.Prime 1576613 :=
  certified_prime (a:=2) (f:=[(2, 2), (394153, 1)]) (.cons p2 (.cons p394153 .nil)) (by decide +kernel)
private theorem p31532261 : Nat.Prime 31532261 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (1576613, 1)]) (.cons p2 (.cons p5 (.cons p1576613 .nil))) (by decide +kernel)
private theorem p63064523 : Nat.Prime 63064523 :=
  certified_prime (a:=2) (f:=[(2, 1), (31532261, 1)]) (.cons p2 (.cons p31532261 .nil)) (by decide +kernel)
private theorem p3910000427 : Nat.Prime 3910000427 :=
  certified_prime (a:=2) (f:=[(2, 1), (31, 1), (63064523, 1)]) (.cons p2 (.cons p31 (.cons p63064523 .nil))) (by decide +kernel)
private theorem p5370881 : Nat.Prime 5370881 :=
  certified_prime (a:=3) (f:=[(2, 10), (5, 1), (1049, 1)]) (.cons p2 (.cons p5 (.cons p1049 .nil))) (by decide +kernel)
private theorem p3910001369 : Nat.Prime 3910001369 :=
  certified_prime (a:=6) (f:=[(2, 3), (7, 1), (13, 1), (5370881, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p5370881 .nil)))) (by decide +kernel)
private theorem row15631 : Covered 15631 15632 :=
  one (certified_pair (j:=15631) (d:=471) p3910000427 p3910001369 (by decide +kernel))
private theorem p1237 : Nat.Prime 1237 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p103 .nil))) (by decide +kernel)
private theorem p3910500887 : Nat.Prime 3910500887 :=
  certified_prime (a:=5) (f:=[(2, 1), (811, 1), (1237, 1), (1949, 1)]) (.cons p2 (.cons p811 (.cons p1237 (.cons p1949 .nil)))) (by decide +kernel)
private theorem p103837 : Nat.Prime 103837 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (17, 1), (509, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p509 .nil)))) (by decide +kernel)
private theorem p3910501421 : Nat.Prime 3910501421 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (269, 1), (103837, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p269 (.cons p103837 .nil))))) (by decide +kernel)
private theorem row15632 : Covered 15632 15633 :=
  one (certified_pair (j:=15632) (d:=267) p3910500887 p3910501421 (by decide +kernel))
private theorem p4663 : Nat.Prime 4663 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p37 .nil)))) (by decide +kernel)
private theorem p307759 : Nat.Prime 307759 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (4663, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p4663 .nil)))) (by decide +kernel)
private theorem p3911001373 : Nat.Prime 3911001373 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (353, 1), (307759, 1)]) (.cons p2 (.cons p3 (.cons p353 (.cons p307759 .nil)))) (by decide +kernel)
private theorem p10028209 : Nat.Prime 10028209 :=
  certified_prime (a:=17) (f:=[(2, 4), (3, 1), (401, 1), (521, 1)]) (.cons p2 (.cons p3 (.cons p401 (.cons p521 .nil)))) (by decide +kernel)
private theorem p3911001511 : Nat.Prime 3911001511 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (10028209, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p10028209 .nil))))) (by decide +kernel)
private theorem row15633 : Covered 15633 15634 :=
  one (certified_pair (j:=15633) (d:=69) p3911001373 p3911001511 (by decide +kernel))
private theorem p2887 : Nat.Prime 2887 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (13, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p37 .nil)))) (by decide +kernel)
private theorem p28871 : Nat.Prime 28871 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (2887, 1)]) (.cons p2 (.cons p5 (.cons p2887 .nil))) (by decide +kernel)
private theorem p67741 : Nat.Prime 67741 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (1129, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1129 .nil)))) (by decide +kernel)
private theorem p3911500823 : Nat.Prime 3911500823 :=
  certified_prime (a:=5) (f:=[(2, 1), (28871, 1), (67741, 1)]) (.cons p2 (.cons p28871 (.cons p67741 .nil))) (by decide +kernel)
private theorem p26111 : Nat.Prime 26111 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (373, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p373 .nil)))) (by decide +kernel)
private theorem p52223 : Nat.Prime 52223 :=
  certified_prime (a:=5) (f:=[(2, 1), (26111, 1)]) (.cons p2 (.cons p26111 .nil)) (by decide +kernel)
private theorem p3911502701 : Nat.Prime 3911502701 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (7, 1), (107, 1), (52223, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p107 (.cons p52223 .nil))))) (by decide +kernel)
private theorem row15634 : Covered 15634 15635 :=
  one (certified_pair (j:=15634) (d:=939) p3911500823 p3911502701 (by decide +kernel))
private theorem p1307 : Nat.Prime 1307 :=
  certified_prime (a:=2) (f:=[(2, 1), (653, 1)]) (.cons p2 (.cons p653 .nil)) (by decide +kernel)
private theorem p109789 : Nat.Prime 109789 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (7, 1), (1307, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1307 .nil)))) (by decide +kernel)
private theorem p3912001649 : Nat.Prime 3912001649 :=
  certified_prime (a:=3) (f:=[(2, 4), (17, 1), (131, 1), (109789, 1)]) (.cons p2 (.cons p17 (.cons p131 (.cons p109789 .nil)))) (by decide +kernel)
private theorem p4233769 : Nat.Prime 4233769 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (7, 1), (11, 1), (29, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p29 (.cons p79 .nil)))))) (by decide +kernel)
private theorem p177818299 : Nat.Prime 177818299 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (7, 1), (4233769, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p4233769 .nil)))) (by decide +kernel)
private theorem p3912002579 : Nat.Prime 3912002579 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (177818299, 1)]) (.cons p2 (.cons p11 (.cons p177818299 .nil))) (by decide +kernel)
private theorem row15635 : Covered 15635 15636 :=
  one (certified_pair (j:=15635) (d:=465) p3912001649 p3912002579 (by decide +kernel))
private theorem p47653 : Nat.Prime 47653 :=
  certified_prime (a:=13) (f:=[(2, 2), (3, 1), (11, 1), (19, 2)]) (.cons p2 (.cons p3 (.cons p11 (.cons p19 .nil)))) (by decide +kernel)
private theorem p3912501913 : Nat.Prime 3912501913 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (11, 1), (311, 1), (47653, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p311 (.cons p47653 .nil))))) (by decide +kernel)
private theorem p2687 : Nat.Prime 2687 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (79, 1)]) (.cons p2 (.cons p17 (.cons p79 .nil))) (by decide +kernel)
private theorem p6067 : Nat.Prime 6067 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (337, 1)]) (.cons p2 (.cons p3 (.cons p337 .nil))) (by decide +kernel)
private theorem p242681 : Nat.Prime 242681 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (6067, 1)]) (.cons p2 (.cons p5 (.cons p6067 .nil))) (by decide +kernel)
private theorem p3912503083 : Nat.Prime 3912503083 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (2687, 1), (242681, 1)]) (.cons p2 (.cons p3 (.cons p2687 (.cons p242681 .nil)))) (by decide +kernel)
private theorem row15636 : Covered 15636 15637 :=
  one (certified_pair (j:=15636) (d:=585) p3912501913 p3912503083 (by decide +kernel))
private theorem p391300291 : Nat.Prime 391300291 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (31, 1), (139, 1), (1009, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 (.cons p139 (.cons p1009 .nil)))))) (by decide +kernel)
private theorem p3913002911 : Nat.Prime 3913002911 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (391300291, 1)]) (.cons p2 (.cons p5 (.cons p391300291 .nil))) (by decide +kernel)
private theorem p31277 : Nat.Prime 31277 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (1117, 1)]) (.cons p2 (.cons p7 (.cons p1117 .nil))) (by decide +kernel)
private theorem p3913002917 : Nat.Prime 3913002917 :=
  certified_prime (a:=2) (f:=[(2, 2), (31277, 2)]) (.cons p2 (.cons p31277 .nil)) (by decide +kernel)
private theorem row15637 : Covered 15637 15638 :=
  one (certified_pair (j:=15637) (d:=3) p3913002911 p3913002917 (by decide +kernel))
private theorem p56701 : Nat.Prime 56701 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 4), (5, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p13494839 : Nat.Prime 13494839 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (17, 1), (56701, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p56701 .nil)))) (by decide +kernel)
private theorem p3913503311 : Nat.Prime 3913503311 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (29, 1), (13494839, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p13494839 .nil)))) (by decide +kernel)
private theorem p3913503413 : Nat.Prime 3913503413 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (13, 1), (97, 1), (271, 1), (409, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p97 (.cons p271 (.cons p409 .nil)))))) (by decide +kernel)
private theorem row15638 : Covered 15638 15639 :=
  one (certified_pair (j:=15638) (d:=51) p3913503311 p3913503413 (by decide +kernel))
private theorem p74357 : Nat.Prime 74357 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (641, 1)]) (.cons p2 (.cons p29 (.cons p641 .nil))) (by decide +kernel)
private theorem p3914003767 : Nat.Prime 3914003767 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (31, 1), (283, 1), (74357, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p283 (.cons p74357 .nil))))) (by decide +kernel)
private theorem p3914003917 : Nat.Prime 3914003917 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 10), (73, 1), (227, 1)]) (.cons p2 (.cons p3 (.cons p73 (.cons p227 .nil)))) (by decide +kernel)
private theorem row15639 : Covered 15639 15640 :=
  one (certified_pair (j:=15639) (d:=75) p3914003767 p3914003917 (by decide +kernel))
private theorem p7229 : Nat.Prime 7229 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (139, 1)]) (.cons p2 (.cons p13 (.cons p139 .nil))) (by decide +kernel)
private theorem p391450351 : Nat.Prime 391450351 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (19, 2), (7229, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p7229 .nil))))) (by decide +kernel)
private theorem p3914503511 : Nat.Prime 3914503511 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (391450351, 1)]) (.cons p2 (.cons p5 (.cons p391450351 .nil))) (by decide +kernel)
private theorem p5279 : Nat.Prime 5279 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (13, 1), (29, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p29 .nil)))) (by decide +kernel)
private theorem p3914505197 : Nat.Prime 3914505197 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (71, 1), (373, 1), (5279, 1)]) (.cons p2 (.cons p7 (.cons p71 (.cons p373 (.cons p5279 .nil))))) (by decide +kernel)
private theorem row15640 : Covered 15640 15641 :=
  one (certified_pair (j:=15640) (d:=843) p3914503511 p3914505197 (by decide +kernel))
private theorem p1459 : Nat.Prime 1459 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 6)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p1973 : Nat.Prime 1973 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (29, 1)]) (.cons p2 (.cons p17 (.cons p29 .nil))) (by decide +kernel)
private theorem p39461 : Nat.Prime 39461 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (1973, 1)]) (.cons p2 (.cons p5 (.cons p1973 .nil))) (by decide +kernel)
private theorem p3915004733 : Nat.Prime 3915004733 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (1459, 1), (39461, 1)]) (.cons p2 (.cons p17 (.cons p1459 (.cons p39461 .nil)))) (by decide +kernel)
private theorem p58207 : Nat.Prime 58207 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (89, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p89 (.cons p109 .nil)))) (by decide +kernel)
private theorem p1746211 : Nat.Prime 1746211 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (58207, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p58207 .nil)))) (by decide +kernel)
private theorem p3915005063 : Nat.Prime 3915005063 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (59, 1), (1746211, 1)]) (.cons p2 (.cons p19 (.cons p59 (.cons p1746211 .nil)))) (by decide +kernel)
private theorem row15641 : Covered 15641 15642 :=
  one (certified_pair (j:=15641) (d:=165) p3915004733 p3915005063 (by decide +kernel))
private theorem p22129 : Nat.Prime 22129 :=
  certified_prime (a:=19) (f:=[(2, 4), (3, 1), (461, 1)]) (.cons p2 (.cons p3 (.cons p461 .nil))) (by decide +kernel)
private theorem p3915505261 : Nat.Prime 3915505261 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (5, 1), (983, 1), (22129, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p983 (.cons p22129 .nil))))) (by decide +kernel)
private theorem p3915505687 : Nat.Prime 3915505687 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (37, 1), (97, 1), (349, 1), (521, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p97 (.cons p349 (.cons p521 .nil)))))) (by decide +kernel)
private theorem row15642 : Covered 15642 15643 :=
  one (certified_pair (j:=15642) (d:=213) p3915505261 p3915505687 (by decide +kernel))
private theorem p98057 : Nat.Prime 98057 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (17, 1), (103, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p103 .nil)))) (by decide +kernel)
private theorem p2353369 : Nat.Prime 2353369 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (98057, 1)]) (.cons p2 (.cons p3 (.cons p98057 .nil))) (by decide +kernel)
private theorem p150615617 : Nat.Prime 150615617 :=
  certified_prime (a:=3) (f:=[(2, 6), (2353369, 1)]) (.cons p2 (.cons p2353369 .nil)) (by decide +kernel)
private theorem p3916006043 : Nat.Prime 3916006043 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (150615617, 1)]) (.cons p2 (.cons p13 (.cons p150615617 .nil))) (by decide +kernel)
private theorem p7530781 : Nat.Prime 7530781 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (313, 1), (401, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p313 (.cons p401 .nil))))) (by decide +kernel)
private theorem p3916006121 : Nat.Prime 3916006121 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (13, 1), (7530781, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p7530781 .nil)))) (by decide +kernel)
private theorem row15643 : Covered 15643 15644 :=
  one (certified_pair (j:=15643) (d:=39) p3916006043 p3916006121 (by decide +kernel))
private theorem p35069 : Nat.Prime 35069 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (797, 1)]) (.cons p2 (.cons p11 (.cons p797 .nil))) (by decide +kernel)
private theorem p3916505921 : Nat.Prime 3916505921 :=
  certified_prime (a:=6) (f:=[(2, 6), (5, 1), (349, 1), (35069, 1)]) (.cons p2 (.cons p5 (.cons p349 (.cons p35069 .nil)))) (by decide +kernel)
private theorem p2195351 : Nat.Prime 2195351 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (23, 2), (83, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p83 .nil)))) (by decide +kernel)
private theorem p4390703 : Nat.Prime 4390703 :=
  certified_prime (a:=5) (f:=[(2, 1), (2195351, 1)]) (.cons p2 (.cons p2195351 .nil)) (by decide +kernel)
private theorem p8781407 : Nat.Prime 8781407 :=
  certified_prime (a:=5) (f:=[(2, 1), (4390703, 1)]) (.cons p2 (.cons p4390703 .nil)) (by decide +kernel)
private theorem p3916507523 : Nat.Prime 3916507523 :=
  certified_prime (a:=2) (f:=[(2, 1), (223, 1), (8781407, 1)]) (.cons p2 (.cons p223 (.cons p8781407 .nil))) (by decide +kernel)
private theorem row15644 : Covered 15644 15645 :=
  one (certified_pair (j:=15644) (d:=801) p3916505921 p3916507523 (by decide +kernel))
private theorem p3917007361 : Nat.Prime 3917007361 :=
  certified_prime (a:=17) (f:=[(2, 9), (3, 2), (5, 1), (7, 1), (149, 1), (163, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p149 (.cons p163 .nil)))))) (by decide +kernel)
private theorem p7109 : Nat.Prime 7109 :=
  certified_prime (a:=2) (f:=[(2, 2), (1777, 1)]) (.cons p2 (.cons p1777 .nil)) (by decide +kernel)
private theorem p739337 : Nat.Prime 739337 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (7109, 1)]) (.cons p2 (.cons p13 (.cons p7109 .nil))) (by decide +kernel)
private theorem p3917007427 : Nat.Prime 3917007427 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (883, 1), (739337, 1)]) (.cons p2 (.cons p3 (.cons p883 (.cons p739337 .nil)))) (by decide +kernel)
private theorem row15645 : Covered 15645 15646 :=
  one (certified_pair (j:=15645) (d:=33) p3917007361 p3917007427 (by decide +kernel))
private theorem p11941 : Nat.Prime 11941 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (199, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p199 .nil)))) (by decide +kernel)
private theorem p3917507753 : Nat.Prime 3917507753 :=
  certified_prime (a:=3) (f:=[(2, 3), (23, 1), (1783, 1), (11941, 1)]) (.cons p2 (.cons p23 (.cons p1783 (.cons p11941 .nil)))) (by decide +kernel)
private theorem p127681 : Nat.Prime 127681 :=
  certified_prime (a:=13) (f:=[(2, 6), (3, 1), (5, 1), (7, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p19 .nil))))) (by decide +kernel)
private theorem p3917508443 : Nat.Prime 3917508443 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 2), (29, 1), (127681, 1)]) (.cons p2 (.cons p23 (.cons p29 (.cons p127681 .nil)))) (by decide +kernel)
private theorem row15646 : Covered 15646 15647 :=
  one (certified_pair (j:=15646) (d:=345) p3917507753 p3917508443 (by decide +kernel))
private theorem p5107 : Nat.Prime 5107 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p37 .nil)))) (by decide +kernel)
private theorem p44522827 : Nat.Prime 44522827 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1453, 1), (5107, 1)]) (.cons p2 (.cons p3 (.cons p1453 (.cons p5107 .nil)))) (by decide +kernel)
private theorem p3918008777 : Nat.Prime 3918008777 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (44522827, 1)]) (.cons p2 (.cons p11 (.cons p44522827 .nil))) (by decide +kernel)
private theorem p1988837 : Nat.Prime 1988837 :=
  certified_prime (a:=2) (f:=[(2, 2), (31, 1), (43, 1), (373, 1)]) (.cons p2 (.cons p31 (.cons p43 (.cons p373 .nil)))) (by decide +kernel)
private theorem p3918008891 : Nat.Prime 3918008891 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (197, 1), (1988837, 1)]) (.cons p2 (.cons p5 (.cons p197 (.cons p1988837 .nil)))) (by decide +kernel)
private theorem row15647 : Covered 15647 15648 :=
  one (certified_pair (j:=15647) (d:=57) p3918008777 p3918008891 (by decide +kernel))
private theorem p22777 : Nat.Prime 22777 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (13, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p73 .nil)))) (by decide +kernel)
private theorem p3918509527 : Nat.Prime 3918509527 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (53, 1), (541, 1), (22777, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p541 (.cons p22777 .nil))))) (by decide +kernel)
private theorem p843779 : Nat.Prime 843779 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (17, 1), (23, 1), (83, 1)]) (.cons p2 (.cons p13 (.cons p17 (.cons p23 (.cons p83 .nil))))) (by decide +kernel)
private theorem p3918509677 : Nat.Prime 3918509677 :=
  certified_prime (a:=19) (f:=[(2, 2), (3, 3), (43, 1), (843779, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p843779 .nil)))) (by decide +kernel)
private theorem row15648 : Covered 15648 15649 :=
  one (certified_pair (j:=15648) (d:=75) p3918509527 p3918509677 (by decide +kernel))
private theorem p21193 : Nat.Prime 21193 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (883, 1)]) (.cons p2 (.cons p3 (.cons p883 .nil))) (by decide +kernel)
private theorem p5849269 : Nat.Prime 5849269 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (23, 1), (21193, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p21193 .nil)))) (by decide +kernel)
private theorem p3919010231 : Nat.Prime 3919010231 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (67, 1), (5849269, 1)]) (.cons p2 (.cons p5 (.cons p67 (.cons p5849269 .nil)))) (by decide +kernel)
private theorem p10169 : Nat.Prime 10169 :=
  certified_prime (a:=3) (f:=[(2, 3), (31, 1), (41, 1)]) (.cons p2 (.cons p31 (.cons p41 .nil))) (by decide +kernel)
private theorem p3919010573 : Nat.Prime 3919010573 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 1), (59, 1), (71, 1), (10169, 1)]) (.cons p2 (.cons p23 (.cons p59 (.cons p71 (.cons p10169 .nil))))) (by decide +kernel)
private theorem row15649 : Covered 15649 15650 :=
  one (certified_pair (j:=15649) (d:=171) p3919010231 p3919010573 (by decide +kernel))
private theorem p19699 : Nat.Prime 19699 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (7, 2), (67, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p67 .nil)))) (by decide +kernel)
private theorem p3919510031 : Nat.Prime 3919510031 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (101, 1), (197, 1), (19699, 1)]) (.cons p2 (.cons p5 (.cons p101 (.cons p197 (.cons p19699 .nil))))) (by decide +kernel)
private theorem p21559 : Nat.Prime 21559 :=
  certified_prime (a:=15) (f:=[(2, 1), (3, 1), (3593, 1)]) (.cons p2 (.cons p3 (.cons p3593 .nil))) (by decide +kernel)
private theorem p3919512437 : Nat.Prime 3919512437 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (43, 1), (151, 1), (21559, 1)]) (.cons p2 (.cons p7 (.cons p43 (.cons p151 (.cons p21559 .nil))))) (by decide +kernel)
private theorem row15650 : Covered 15650 15651 :=
  one (certified_pair (j:=15650) (d:=1203) p3919510031 p3919512437 (by decide +kernel))
private theorem p13399 : Nat.Prime 13399 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p29 .nil))))) (by decide +kernel)
private theorem p6163541 : Nat.Prime 6163541 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (23, 1), (13399, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p13399 .nil)))) (by decide +kernel)
private theorem p3920012077 : Nat.Prime 3920012077 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (53, 1), (6163541, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p6163541 .nil)))) (by decide +kernel)
private theorem p6599347 : Nat.Prime 6599347 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (13, 1), (19, 1), (61, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 (.cons p61 (.cons p73 .nil)))))) (by decide +kernel)
private theorem p3920012119 : Nat.Prime 3920012119 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (11, 1), (6599347, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p6599347 .nil)))) (by decide +kernel)
private theorem row15651 : Covered 15651 15652 :=
  one (certified_pair (j:=15651) (d:=21) p3920012077 p3920012119 (by decide +kernel))
private theorem p961853 : Nat.Prime 961853 :=
  certified_prime (a:=2) (f:=[(2, 2), (37, 1), (67, 1), (97, 1)]) (.cons p2 (.cons p37 (.cons p67 (.cons p97 .nil)))) (by decide +kernel)
private theorem p3920512829 : Nat.Prime 3920512829 :=
  certified_prime (a:=2) (f:=[(2, 2), (1019, 1), (961853, 1)]) (.cons p2 (.cons p1019 (.cons p961853 .nil))) (by decide +kernel)
private theorem p12323 : Nat.Prime 12323 :=
  certified_prime (a:=2) (f:=[(2, 1), (61, 1), (101, 1)]) (.cons p2 (.cons p61 (.cons p101 .nil))) (by decide +kernel)
private theorem p159073 : Nat.Prime 159073 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (1657, 1)]) (.cons p2 (.cons p3 (.cons p1657 .nil))) (by decide +kernel)
private theorem p3920513159 : Nat.Prime 3920513159 :=
  certified_prime (a:=19) (f:=[(2, 1), (12323, 1), (159073, 1)]) (.cons p2 (.cons p12323 (.cons p159073 .nil))) (by decide +kernel)
private theorem row15652 : Covered 15652 15653 :=
  one (certified_pair (j:=15652) (d:=165) p3920512829 p3920513159 (by decide +kernel))
private theorem p35809 : Nat.Prime 35809 :=
  certified_prime (a:=13) (f:=[(2, 5), (3, 1), (373, 1)]) (.cons p2 (.cons p3 (.cons p373 .nil))) (by decide +kernel)
private theorem p3921013883 : Nat.Prime 3921013883 :=
  certified_prime (a:=2) (f:=[(2, 1), (53, 1), (1033, 1), (35809, 1)]) (.cons p2 (.cons p53 (.cons p1033 (.cons p35809 .nil)))) (by decide +kernel)
private theorem p78989 : Nat.Prime 78989 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (13, 1), (31, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p31 .nil)))) (by decide +kernel)
private theorem p3921013961 : Nat.Prime 3921013961 :=
  certified_prime (a:=11) (f:=[(2, 3), (5, 1), (17, 1), (73, 1), (78989, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p73 (.cons p78989 .nil))))) (by decide +kernel)
private theorem row15653 : Covered 15653 15654 :=
  one (certified_pair (j:=15653) (d:=39) p3921013883 p3921013961 (by decide +kernel))
private theorem p56519 : Nat.Prime 56519 :=
  certified_prime (a:=13) (f:=[(2, 1), (7, 1), (11, 1), (367, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p367 .nil)))) (by decide +kernel)
private theorem p3921514297 : Nat.Prime 3921514297 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (7, 2), (59, 1), (56519, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p59 (.cons p56519 .nil))))) (by decide +kernel)
private theorem p1637 : Nat.Prime 1637 :=
  certified_prime (a:=2) (f:=[(2, 2), (409, 1)]) (.cons p2 (.cons p409 .nil)) (by decide +kernel)
private theorem p170249 : Nat.Prime 170249 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (1637, 1)]) (.cons p2 (.cons p13 (.cons p1637 .nil))) (by decide +kernel)
private theorem p3921515467 : Nat.Prime 3921515467 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (349, 1), (170249, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p349 (.cons p170249 .nil))))) (by decide +kernel)
private theorem row15654 : Covered 15654 15655 :=
  one (certified_pair (j:=15654) (d:=585) p3921514297 p3921515467 (by decide +kernel))
private theorem p4217 : Nat.Prime 4217 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (31, 1)]) (.cons p2 (.cons p17 (.cons p31 .nil))) (by decide +kernel)
private theorem p25303 : Nat.Prime 25303 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (4217, 1)]) (.cons p2 (.cons p3 (.cons p4217 .nil))) (by decide +kernel)
private theorem p3922015607 : Nat.Prime 3922015607 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (4079, 1), (25303, 1)]) (.cons p2 (.cons p19 (.cons p4079 (.cons p25303 .nil)))) (by decide +kernel)
private theorem p17509 : Nat.Prime 17509 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1459, 1)]) (.cons p2 (.cons p3 (.cons p1459 .nil))) (by decide +kernel)
private theorem p28014401 : Nat.Prime 28014401 :=
  certified_prime (a:=3) (f:=[(2, 6), (5, 2), (17509, 1)]) (.cons p2 (.cons p5 (.cons p17509 .nil))) (by decide +kernel)
private theorem p3922016141 : Nat.Prime 3922016141 :=
  certified_prime (a:=10) (f:=[(2, 2), (5, 1), (7, 1), (28014401, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p28014401 .nil)))) (by decide +kernel)
private theorem row15655 : Covered 15655 15656 :=
  one (certified_pair (j:=15655) (d:=267) p3922015607 p3922016141 (by decide +kernel))
private theorem p365089 : Nat.Prime 365089 :=
  certified_prime (a:=23) (f:=[(2, 5), (3, 1), (3803, 1)]) (.cons p2 (.cons p3 (.cons p3803 .nil))) (by decide +kernel)
private theorem p3922516217 : Nat.Prime 3922516217 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (79, 1), (365089, 1)]) (.cons p2 (.cons p17 (.cons p79 (.cons p365089 .nil)))) (by decide +kernel)
private theorem p452633 : Nat.Prime 452633 :=
  certified_prime (a:=3) (f:=[(2, 3), (29, 1), (1951, 1)]) (.cons p2 (.cons p29 (.cons p1951 .nil))) (by decide +kernel)
private theorem p3922517579 : Nat.Prime 3922517579 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (619, 1), (452633, 1)]) (.cons p2 (.cons p7 (.cons p619 (.cons p452633 .nil)))) (by decide +kernel)
private theorem row15656 : Covered 15656 15657 :=
  one (certified_pair (j:=15656) (d:=681) p3922516217 p3922517579 (by decide +kernel))
private theorem p3923017867 : Nat.Prime 3923017867 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (79, 1), (719, 1), (1279, 1)]) (.cons p2 (.cons p3 (.cons p79 (.cons p719 (.cons p1279 .nil))))) (by decide +kernel)
private theorem p1103 : Nat.Prime 1103 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (29, 1)]) (.cons p2 (.cons p19 (.cons p29 .nil))) (by decide +kernel)
private theorem p3923018041 : Nat.Prime 3923018041 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (5, 1), (107, 1), (277, 1), (1103, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p107 (.cons p277 (.cons p1103 .nil)))))) (by decide +kernel)
private theorem row15657 : Covered 15657 15658 :=
  one (certified_pair (j:=15657) (d:=87) p3923017867 p3923018041 (by decide +kernel))
private theorem p3018091 : Nat.Prime 3018091 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (5, 1), (37, 1), (2719, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 (.cons p2719 .nil))))) (by decide +kernel)
private theorem p3923518301 : Nat.Prime 3923518301 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (13, 1), (3018091, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p3018091 .nil)))) (by decide +kernel)
private theorem p3923519783 : Nat.Prime 3923519783 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (13, 1), (71, 1), (113, 1), (2687, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p71 (.cons p113 (.cons p2687 .nil)))))) (by decide +kernel)
private theorem row15658 : Covered 15658 15659 :=
  one (certified_pair (j:=15658) (d:=741) p3923518301 p3923519783 (by decide +kernel))
private theorem p17791 : Nat.Prime 17791 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (593, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p593 .nil)))) (by decide +kernel)
private theorem p106747 : Nat.Prime 106747 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (17791, 1)]) (.cons p2 (.cons p3 (.cons p17791 .nil))) (by decide +kernel)
private theorem p3924019721 : Nat.Prime 3924019721 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (919, 1), (106747, 1)]) (.cons p2 (.cons p5 (.cons p919 (.cons p106747 .nil)))) (by decide +kernel)
private theorem p1123 : Nat.Prime 1123 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 .nil)))) (by decide +kernel)
private theorem p1534019 : Nat.Prime 1534019 :=
  certified_prime (a:=2) (f:=[(2, 1), (683, 1), (1123, 1)]) (.cons p2 (.cons p683 (.cons p1123 .nil))) (by decide +kernel)
private theorem p3924020603 : Nat.Prime 3924020603 :=
  certified_prime (a:=2) (f:=[(2, 1), (1279, 1), (1534019, 1)]) (.cons p2 (.cons p1279 (.cons p1534019 .nil))) (by decide +kernel)
private theorem row15659 : Covered 15659 15660 :=
  one (certified_pair (j:=15659) (d:=441) p3924019721 p3924020603 (by decide +kernel))
private theorem p5051 : Nat.Prime 5051 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (101, 1)]) (.cons p2 (.cons p5 (.cons p101 .nil))) (by decide +kernel)
private theorem p30307 : Nat.Prime 30307 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5051, 1)]) (.cons p2 (.cons p3 (.cons p5051 .nil))) (by decide +kernel)
private theorem p545527 : Nat.Prime 545527 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 2), (30307, 1)]) (.cons p2 (.cons p3 (.cons p30307 .nil))) (by decide +kernel)
private theorem p3924521239 : Nat.Prime 3924521239 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (11, 1), (109, 1), (545527, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p109 (.cons p545527 .nil))))) (by decide +kernel)
private theorem p36338161 : Nat.Prime 36338161 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (5, 1), (23, 1), (29, 1), (227, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p29 (.cons p227 .nil)))))) (by decide +kernel)
private theorem p3924521389 : Nat.Prime 3924521389 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 3), (36338161, 1)]) (.cons p2 (.cons p3 (.cons p36338161 .nil))) (by decide +kernel)
private theorem row15660 : Covered 15660 15661 :=
  one (certified_pair (j:=15660) (d:=75) p3924521239 p3924521389 (by decide +kernel))
private theorem p474151 : Nat.Prime 474151 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (29, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p109 .nil))))) (by decide +kernel)
private theorem p3925021979 : Nat.Prime 3925021979 :=
  certified_prime (a:=2) (f:=[(2, 1), (4139, 1), (474151, 1)]) (.cons p2 (.cons p4139 (.cons p474151 .nil))) (by decide +kernel)
private theorem p4519 : Nat.Prime 4519 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (251, 1)]) (.cons p2 (.cons p3 (.cons p251 .nil))) (by decide +kernel)
private theorem p10438891 : Nat.Prime 10438891 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (11, 1), (4519, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p4519 .nil)))))) (by decide +kernel)
private theorem p3925023017 : Nat.Prime 3925023017 :=
  certified_prime (a:=3) (f:=[(2, 3), (47, 1), (10438891, 1)]) (.cons p2 (.cons p47 (.cons p10438891 .nil))) (by decide +kernel)
private theorem row15661 : Covered 15661 15662 :=
  one (certified_pair (j:=15661) (d:=519) p3925021979 p3925023017 (by decide +kernel))
private theorem p245345231 : Nat.Prime 245345231 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 1), (13, 1), (41, 1), (191, 1), (241, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p41 (.cons p191 (.cons p241 .nil)))))) (by decide +kernel)
private theorem p1962761849 : Nat.Prime 1962761849 :=
  certified_prime (a:=3) (f:=[(2, 3), (245345231, 1)]) (.cons p2 (.cons p245345231 .nil)) (by decide +kernel)
private theorem p3925523699 : Nat.Prime 3925523699 :=
  certified_prime (a:=2) (f:=[(2, 1), (1962761849, 1)]) (.cons p2 (.cons p1962761849 .nil)) (by decide +kernel)
private theorem p30241 : Nat.Prime 30241 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 3), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p3925523729 : Nat.Prime 3925523729 :=
  certified_prime (a:=6) (f:=[(2, 4), (7, 1), (19, 1), (61, 1), (30241, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p61 (.cons p30241 .nil))))) (by decide +kernel)
private theorem row15662 : Covered 15662 15663 :=
  one (certified_pair (j:=15662) (d:=15) p3925523699 p3925523729 (by decide +kernel))
private theorem p38677 : Nat.Prime 38677 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (11, 1), (293, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p293 .nil)))) (by decide +kernel)
private theorem p3926024917 : Nat.Prime 3926024917 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (769, 1), (38677, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p769 (.cons p38677 .nil))))) (by decide +kernel)
private theorem p2857369 : Nat.Prime 2857369 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (119057, 1)]) (.cons p2 (.cons p3 (.cons p119057 .nil))) (by decide +kernel)
private theorem p3926025007 : Nat.Prime 3926025007 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (229, 1), (2857369, 1)]) (.cons p2 (.cons p3 (.cons p229 (.cons p2857369 .nil)))) (by decide +kernel)
private theorem row15663 : Covered 15663 15664 :=
  one (certified_pair (j:=15663) (d:=45) p3926024917 p3926025007 (by decide +kernel))
private theorem p3926526077 : Nat.Prime 3926526077 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (47, 1), (149, 1), (12743, 1)]) (.cons p2 (.cons p11 (.cons p47 (.cons p149 (.cons p12743 .nil))))) (by decide +kernel)
private theorem p3001 : Nat.Prime 3001 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 1), (5, 3)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p59473 : Nat.Prime 59473 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 2), (7, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p59 .nil)))) (by decide +kernel)
private theorem p3926526407 : Nat.Prime 3926526407 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (3001, 1), (59473, 1)]) (.cons p2 (.cons p11 (.cons p3001 (.cons p59473 .nil)))) (by decide +kernel)
private theorem row15664 : Covered 15664 15665 :=
  one (certified_pair (j:=15664) (d:=165) p3926526077 p3926526407 (by decide +kernel))
private theorem p1669 : Nat.Prime 1669 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p139 .nil))) (by decide +kernel)
private theorem p3927026819 : Nat.Prime 3927026819 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (13, 1), (19, 1), (433, 1), (1669, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p19 (.cons p433 (.cons p1669 .nil)))))) (by decide +kernel)
private theorem p9001 : Nat.Prime 9001 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (5, 3)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p3927028289 : Nat.Prime 3927028289 :=
  certified_prime (a:=3) (f:=[(2, 6), (17, 1), (401, 1), (9001, 1)]) (.cons p2 (.cons p17 (.cons p401 (.cons p9001 .nil)))) (by decide +kernel)
private theorem row15665 : Covered 15665 15666 :=
  one (certified_pair (j:=15665) (d:=735) p3927026819 p3927028289 (by decide +kernel))
private theorem p1203287 : Nat.Prime 1203287 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (61, 1), (1409, 1)]) (.cons p2 (.cons p7 (.cons p61 (.cons p1409 .nil)))) (by decide +kernel)
private theorem p3927528769 : Nat.Prime 3927528769 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 1), (17, 1), (1203287, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p1203287 .nil)))) (by decide +kernel)
private theorem p3927529027 : Nat.Prime 3927529027 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (19, 1), (101, 1), (151, 1), (251, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p101 (.cons p151 (.cons p251 .nil)))))) (by decide +kernel)
private theorem row15666 : Covered 15666 15667 :=
  one (certified_pair (j:=15666) (d:=129) p3927528769 p3927529027 (by decide +kernel))
private theorem p2621 : Nat.Prime 2621 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (131, 1)]) (.cons p2 (.cons p5 (.cons p131 .nil))) (by decide +kernel)
private theorem p13381 : Nat.Prime 13381 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (223, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p223 .nil)))) (by decide +kernel)
private theorem p374669 : Nat.Prime 374669 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (13381, 1)]) (.cons p2 (.cons p7 (.cons p13381 .nil))) (by decide +kernel)
private theorem p3928029797 : Nat.Prime 3928029797 :=
  certified_prime (a:=2) (f:=[(2, 2), (2621, 1), (374669, 1)]) (.cons p2 (.cons p2621 (.cons p374669 .nil))) (by decide +kernel)
private theorem p187049 : Nat.Prime 187049 :=
  certified_prime (a:=3) (f:=[(2, 3), (103, 1), (227, 1)]) (.cons p2 (.cons p103 (.cons p227 .nil))) (by decide +kernel)
private theorem p2244589 : Nat.Prime 2244589 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (187049, 1)]) (.cons p2 (.cons p3 (.cons p187049 .nil))) (by decide +kernel)
private theorem p3928030751 : Nat.Prime 3928030751 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 3), (7, 1), (2244589, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p2244589 .nil)))) (by decide +kernel)
private theorem row15667 : Covered 15667 15668 :=
  one (certified_pair (j:=15667) (d:=477) p3928029797 p3928030751 (by decide +kernel))
private theorem p1417219 : Nat.Prime 1417219 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (109, 1), (197, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p109 (.cons p197 .nil))))) (by decide +kernel)
private theorem p25509943 : Nat.Prime 25509943 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (1417219, 1)]) (.cons p2 (.cons p3 (.cons p1417219 .nil))) (by decide +kernel)
private theorem p3928531223 : Nat.Prime 3928531223 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (11, 1), (25509943, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p25509943 .nil)))) (by decide +kernel)
private theorem p27127 : Nat.Prime 27127 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (11, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p137 .nil)))) (by decide +kernel)
private theorem p3928532141 : Nat.Prime 3928532141 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (13, 1), (557, 1), (27127, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p557 (.cons p27127 .nil))))) (by decide +kernel)
private theorem row15668 : Covered 15668 15669 :=
  one (certified_pair (j:=15668) (d:=459) p3928531223 p3928532141 (by decide +kernel))
private theorem p15971677 : Nat.Prime 15971677 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (107, 1), (1777, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p107 (.cons p1777 .nil))))) (by decide +kernel)
private theorem p3929032543 : Nat.Prime 3929032543 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (41, 1), (15971677, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p15971677 .nil)))) (by decide +kernel)
private theorem p2269 : Nat.Prime 2269 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 4), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p117989 : Nat.Prime 117989 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (2269, 1)]) (.cons p2 (.cons p13 (.cons p2269 .nil))) (by decide +kernel)
private theorem p3929033701 : Nat.Prime 3929033701 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 2), (5, 2), (37, 1), (117989, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 (.cons p117989 .nil))))) (by decide +kernel)
private theorem row15669 : Covered 15669 15670 :=
  one (certified_pair (j:=15669) (d:=579) p3929032543 p3929033701 (by decide +kernel))
private theorem p2239 : Nat.Prime 2239 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (373, 1)]) (.cons p2 (.cons p3 (.cons p373 .nil))) (by decide +kernel)
private theorem p3929534561 : Nat.Prime 3929534561 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (7, 1), (1567, 1), (2239, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p1567 (.cons p2239 .nil))))) (by decide +kernel)
private theorem p263621 : Nat.Prime 263621 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 2), (269, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p269 .nil)))) (by decide +kernel)
private theorem p3929534627 : Nat.Prime 3929534627 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (257, 1), (263621, 1)]) (.cons p2 (.cons p29 (.cons p257 (.cons p263621 .nil)))) (by decide +kernel)
private theorem row15670 : Covered 15670 15671 :=
  one (certified_pair (j:=15670) (d:=33) p3929534561 p3929534627 (by decide +kernel))
private theorem p3930035453 : Nat.Prime 3930035453 :=
  certified_prime (a:=5) (f:=[(2, 2), (7, 1), (17, 1), (71, 1), (103, 1), (1129, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p71 (.cons p103 (.cons p1129 .nil)))))) (by decide +kernel)
private theorem p2074993 : Nat.Prime 2074993 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (139, 1), (311, 1)]) (.cons p2 (.cons p3 (.cons p139 (.cons p311 .nil)))) (by decide +kernel)
private theorem p3930036743 : Nat.Prime 3930036743 :=
  certified_prime (a:=5) (f:=[(2, 1), (947, 1), (2074993, 1)]) (.cons p2 (.cons p947 (.cons p2074993 .nil))) (by decide +kernel)
private theorem row15671 : Covered 15671 15672 :=
  one (certified_pair (j:=15671) (d:=645) p3930035453 p3930036743 (by decide +kernel))
private theorem p655089601 : Nat.Prime 655089601 :=
  certified_prime (a:=21) (f:=[(2, 6), (3, 1), (5, 2), (11, 1), (19, 1), (653, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p19 (.cons p653 .nil)))))) (by decide +kernel)
private theorem p3930537607 : Nat.Prime 3930537607 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (655089601, 1)]) (.cons p2 (.cons p3 (.cons p655089601 .nil))) (by decide +kernel)
private theorem p29429 : Nat.Prime 29429 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (1051, 1)]) (.cons p2 (.cons p7 (.cons p1051 .nil))) (by decide +kernel)
private theorem p9358423 : Nat.Prime 9358423 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (53, 1), (29429, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p29429 .nil)))) (by decide +kernel)
private theorem p3930537661 : Nat.Prime 3930537661 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (9358423, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p9358423 .nil))))) (by decide +kernel)
private theorem row15672 : Covered 15672 15673 :=
  one (certified_pair (j:=15672) (d:=27) p3930537607 p3930537661 (by decide +kernel))
private theorem p3931039031 : Nat.Prime 3931039031 :=
  certified_prime (a:=37) (f:=[(2, 1), (5, 1), (17, 1), (29, 1), (719, 1), (1109, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p29 (.cons p719 (.cons p1109 .nil)))))) (by decide +kernel)
private theorem p24851 : Nat.Prime 24851 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (7, 1), (71, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p71 .nil)))) (by decide +kernel)
private theorem p447319 : Nat.Prime 447319 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (24851, 1)]) (.cons p2 (.cons p3 (.cons p24851 .nil))) (by decide +kernel)
private theorem p3931039373 : Nat.Prime 3931039373 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 3), (447319, 1)]) (.cons p2 (.cons p13 (.cons p447319 .nil))) (by decide +kernel)
private theorem row15673 : Covered 15673 15674 :=
  one (certified_pair (j:=15673) (d:=171) p3931039031 p3931039373 (by decide +kernel))
private theorem p5717 : Nat.Prime 5717 :=
  certified_prime (a:=2) (f:=[(2, 2), (1429, 1)]) (.cons p2 (.cons p1429 .nil)) (by decide +kernel)
private theorem p80039 : Nat.Prime 80039 :=
  certified_prime (a:=11) (f:=[(2, 1), (7, 1), (5717, 1)]) (.cons p2 (.cons p7 (.cons p5717 .nil))) (by decide +kernel)
private theorem p160079 : Nat.Prime 160079 :=
  certified_prime (a:=17) (f:=[(2, 1), (80039, 1)]) (.cons p2 (.cons p80039 .nil)) (by decide +kernel)
private theorem p982885061 : Nat.Prime 982885061 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (307, 1), (160079, 1)]) (.cons p2 (.cons p5 (.cons p307 (.cons p160079 .nil)))) (by decide +kernel)
private theorem p1965770123 : Nat.Prime 1965770123 :=
  certified_prime (a:=2) (f:=[(2, 1), (982885061, 1)]) (.cons p2 (.cons p982885061 .nil)) (by decide +kernel)
private theorem p3931540247 : Nat.Prime 3931540247 :=
  certified_prime (a:=5) (f:=[(2, 1), (1965770123, 1)]) (.cons p2 (.cons p1965770123 .nil)) (by decide +kernel)
private theorem p11503 : Nat.Prime 11503 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (71, 1)]) (.cons p2 (.cons p3 (.cons p71 .nil))) (by decide +kernel)
private theorem p982885339 : Nat.Prime 982885339 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (47, 1), (101, 1), (11503, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p101 (.cons p11503 .nil))))) (by decide +kernel)
private theorem p3931541357 : Nat.Prime 3931541357 :=
  certified_prime (a:=2) (f:=[(2, 2), (982885339, 1)]) (.cons p2 (.cons p982885339 .nil)) (by decide +kernel)
private theorem row15674 : Covered 15674 15675 :=
  one (certified_pair (j:=15674) (d:=555) p3931540247 p3931541357 (by decide +kernel))
private theorem p668033 : Nat.Prime 668033 :=
  certified_prime (a:=3) (f:=[(2, 7), (17, 1), (307, 1)]) (.cons p2 (.cons p17 (.cons p307 .nil))) (by decide +kernel)
private theorem p3932042239 : Nat.Prime 3932042239 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 3), (109, 1), (668033, 1)]) (.cons p2 (.cons p3 (.cons p109 (.cons p668033 .nil)))) (by decide +kernel)
private theorem p17245801 : Nat.Prime 17245801 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (5, 2), (11, 1), (13, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p13 (.cons p67 .nil)))))) (by decide +kernel)
private theorem p3932042629 : Nat.Prime 3932042629 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (19, 1), (17245801, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p17245801 .nil)))) (by decide +kernel)
private theorem row15675 : Covered 15675 15676 :=
  one (certified_pair (j:=15675) (d:=195) p3932042239 p3932042629 (by decide +kernel))
private theorem p2224289 : Nat.Prime 2224289 :=
  certified_prime (a:=3) (f:=[(2, 5), (11, 1), (71, 1), (89, 1)]) (.cons p2 (.cons p11 (.cons p71 (.cons p89 .nil)))) (by decide +kernel)
private theorem p4448579 : Nat.Prime 4448579 :=
  certified_prime (a:=2) (f:=[(2, 1), (2224289, 1)]) (.cons p2 (.cons p2224289 .nil)) (by decide +kernel)
private theorem p3932543837 : Nat.Prime 3932543837 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (17, 1), (4448579, 1)]) (.cons p2 (.cons p13 (.cons p17 (.cons p4448579 .nil)))) (by decide +kernel)
private theorem p442157 : Nat.Prime 442157 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (13, 1), (773, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p773 .nil)))) (by decide +kernel)
private theorem p3932544359 : Nat.Prime 3932544359 :=
  certified_prime (a:=7) (f:=[(2, 1), (4447, 1), (442157, 1)]) (.cons p2 (.cons p4447 (.cons p442157 .nil))) (by decide +kernel)
private theorem row15676 : Covered 15676 15677 :=
  one (certified_pair (j:=15676) (d:=261) p3932543837 p3932544359 (by decide +kernel))
private theorem p3101771 : Nat.Prime 3101771 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (73, 1), (607, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p73 (.cons p607 .nil))))) (by decide +kernel)
private theorem p3933045629 : Nat.Prime 3933045629 :=
  certified_prime (a:=2) (f:=[(2, 2), (317, 1), (3101771, 1)]) (.cons p2 (.cons p317 (.cons p3101771 .nil))) (by decide +kernel)
private theorem p20066561 : Nat.Prime 20066561 :=
  certified_prime (a:=3) (f:=[(2, 8), (5, 1), (61, 1), (257, 1)]) (.cons p2 (.cons p5 (.cons p61 (.cons p257 .nil)))) (by decide +kernel)
private theorem p1966522979 : Nat.Prime 1966522979 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (20066561, 1)]) (.cons p2 (.cons p7 (.cons p20066561 .nil))) (by decide +kernel)
private theorem p3933045959 : Nat.Prime 3933045959 :=
  certified_prime (a:=13) (f:=[(2, 1), (1966522979, 1)]) (.cons p2 (.cons p1966522979 .nil)) (by decide +kernel)
private theorem row15677 : Covered 15677 15678 :=
  one (certified_pair (j:=15677) (d:=165) p3933045629 p3933045959 (by decide +kernel))
private theorem p1681003 : Nat.Prime 1681003 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 2), (47, 1), (1987, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p1987 .nil)))) (by decide +kernel)
private theorem p10086019 : Nat.Prime 10086019 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1681003, 1)]) (.cons p2 (.cons p3 (.cons p1681003 .nil))) (by decide +kernel)
private theorem p3933547411 : Nat.Prime 3933547411 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (10086019, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p10086019 .nil))))) (by decide +kernel)
private theorem p3933547633 : Nat.Prime 3933547633 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (7, 1), (127, 1), (30727, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p127 (.cons p30727 .nil))))) (by decide +kernel)
private theorem row15678 : Covered 15678 15679 :=
  one (certified_pair (j:=15678) (d:=111) p3933547411 p3933547633 (by decide +kernel))
private theorem p140501759 : Nat.Prime 140501759 :=
  certified_prime (a:=17) (f:=[(2, 1), (71, 1), (971, 1), (1019, 1)]) (.cons p2 (.cons p71 (.cons p971 (.cons p1019 .nil)))) (by decide +kernel)
private theorem p281003519 : Nat.Prime 281003519 :=
  certified_prime (a:=11) (f:=[(2, 1), (140501759, 1)]) (.cons p2 (.cons p140501759 .nil)) (by decide +kernel)
private theorem p3934049267 : Nat.Prime 3934049267 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (281003519, 1)]) (.cons p2 (.cons p7 (.cons p281003519 .nil))) (by decide +kernel)
private theorem p32911 : Nat.Prime 32911 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (1097, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1097 .nil)))) (by decide +kernel)
private theorem p3934049297 : Nat.Prime 3934049297 :=
  certified_prime (a:=3) (f:=[(2, 4), (31, 1), (241, 1), (32911, 1)]) (.cons p2 (.cons p31 (.cons p241 (.cons p32911 .nil)))) (by decide +kernel)
private theorem row15679 : Covered 15679 15680 :=
  one (certified_pair (j:=15679) (d:=15) p3934049267 p3934049297 (by decide +kernel))
private theorem p11273 : Nat.Prime 11273 :=
  certified_prime (a:=3) (f:=[(2, 3), (1409, 1)]) (.cons p2 (.cons p1409 .nil)) (by decide +kernel)
private theorem p1172393 : Nat.Prime 1172393 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (11273, 1)]) (.cons p2 (.cons p13 (.cons p11273 .nil))) (by decide +kernel)
private theorem p3934550909 : Nat.Prime 3934550909 :=
  certified_prime (a:=2) (f:=[(2, 2), (839, 1), (1172393, 1)]) (.cons p2 (.cons p839 (.cons p1172393 .nil))) (by decide +kernel)
private theorem p39089 : Nat.Prime 39089 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (349, 1)]) (.cons p2 (.cons p7 (.cons p349 .nil))) (by decide +kernel)
private theorem p469069 : Nat.Prime 469069 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (39089, 1)]) (.cons p2 (.cons p3 (.cons p39089 .nil))) (by decide +kernel)
private theorem p8443243 : Nat.Prime 8443243 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (469069, 1)]) (.cons p2 (.cons p3 (.cons p469069 .nil))) (by decide +kernel)
private theorem p3934551239 : Nat.Prime 3934551239 :=
  certified_prime (a:=11) (f:=[(2, 1), (233, 1), (8443243, 1)]) (.cons p2 (.cons p233 (.cons p8443243 .nil))) (by decide +kernel)
private theorem row15680 : Covered 15680 15681 :=
  one (certified_pair (j:=15680) (d:=165) p3934550909 p3934551239 (by decide +kernel))
private theorem p7549 : Nat.Prime 7549 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (17, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p37 .nil)))) (by decide +kernel)
private theorem p655842023 : Nat.Prime 655842023 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 2), (359, 1), (7549, 1)]) (.cons p2 (.cons p11 (.cons p359 (.cons p7549 .nil)))) (by decide +kernel)
private theorem p3935052139 : Nat.Prime 3935052139 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (655842023, 1)]) (.cons p2 (.cons p3 (.cons p655842023 .nil))) (by decide +kernel)
private theorem p9901 : Nat.Prime 9901 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p18217841 : Nat.Prime 18217841 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (23, 1), (9901, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p9901 .nil)))) (by decide +kernel)
private theorem p3935053657 : Nat.Prime 3935053657 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (18217841, 1)]) (.cons p2 (.cons p3 (.cons p18217841 .nil))) (by decide +kernel)
private theorem row15681 : Covered 15681 15682 :=
  one (certified_pair (j:=15681) (d:=759) p3935052139 p3935053657 (by decide +kernel))
private theorem p20071 : Nat.Prime 20071 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (223, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p223 .nil)))) (by decide +kernel)
private theorem p120427 : Nat.Prime 120427 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (20071, 1)]) (.cons p2 (.cons p3 (.cons p20071 .nil))) (by decide +kernel)
private theorem p3935554361 : Nat.Prime 3935554361 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (19, 1), (43, 1), (120427, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p43 (.cons p120427 .nil))))) (by decide +kernel)
private theorem p1870511 : Nat.Prime 1870511 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (17, 1), (11003, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p11003 .nil)))) (by decide +kernel)
private theorem p1967777573 : Nat.Prime 1967777573 :=
  certified_prime (a:=2) (f:=[(2, 2), (263, 1), (1870511, 1)]) (.cons p2 (.cons p263 (.cons p1870511 .nil))) (by decide +kernel)
private theorem p3935555147 : Nat.Prime 3935555147 :=
  certified_prime (a:=2) (f:=[(2, 1), (1967777573, 1)]) (.cons p2 (.cons p1967777573 .nil)) (by decide +kernel)
private theorem row15682 : Covered 15682 15683 :=
  one (certified_pair (j:=15682) (d:=393) p3935554361 p3935555147 (by decide +kernel))
private theorem p2473 : Nat.Prime 2473 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p103 .nil))) (by decide +kernel)
private theorem p3936056477 : Nat.Prime 3936056477 :=
  certified_prime (a:=3) (f:=[(2, 2), (11, 1), (61, 1), (593, 1), (2473, 1)]) (.cons p2 (.cons p11 (.cons p61 (.cons p593 (.cons p2473 .nil))))) (by decide +kernel)
private theorem p15121 : Nat.Prime 15121 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 3), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p178911673 : Nat.Prime 178911673 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (17, 1), (29, 1), (15121, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p29 (.cons p15121 .nil))))) (by decide +kernel)
private theorem p3936056807 : Nat.Prime 3936056807 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (178911673, 1)]) (.cons p2 (.cons p11 (.cons p178911673 .nil))) (by decide +kernel)
private theorem row15683 : Covered 15683 15684 :=
  one (certified_pair (j:=15683) (d:=165) p3936056477 p3936056807 (by decide +kernel))
private theorem p5964481 : Nat.Prime 5964481 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 2), (5, 1), (19, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p109 .nil))))) (by decide +kernel)
private theorem p3936557461 : Nat.Prime 3936557461 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (11, 1), (5964481, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p5964481 .nil))))) (by decide +kernel)
private theorem p1157131 : Nat.Prime 1157131 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 2), (5, 1), (13, 1), (23, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p23 (.cons p43 .nil)))))) (by decide +kernel)
private theorem p3936559663 : Nat.Prime 3936559663 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 5), (7, 1), (1157131, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1157131 .nil)))) (by decide +kernel)
private theorem row15684 : Covered 15684 15685 :=
  one (certified_pair (j:=15684) (d:=1101) p3936557461 p3936559663 (by decide +kernel))
private theorem p5231 : Nat.Prime 5231 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (523, 1)]) (.cons p2 (.cons p5 (.cons p523 .nil))) (by decide +kernel)
private theorem p10043521 : Nat.Prime 10043521 :=
  certified_prime (a:=13) (f:=[(2, 7), (3, 1), (5, 1), (5231, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p5231 .nil)))) (by decide +kernel)
private theorem p281218589 : Nat.Prime 281218589 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (10043521, 1)]) (.cons p2 (.cons p7 (.cons p10043521 .nil))) (by decide +kernel)
private theorem p3937060247 : Nat.Prime 3937060247 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (281218589, 1)]) (.cons p2 (.cons p7 (.cons p281218589 .nil))) (by decide +kernel)
private theorem p1481 : Nat.Prime 1481 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (37, 1)]) (.cons p2 (.cons p5 (.cons p37 .nil))) (by decide +kernel)
private theorem p2179 : Nat.Prime 2179 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (11, 2)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p3937060781 : Nat.Prime 3937060781 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (61, 1), (1481, 1), (2179, 1)]) (.cons p2 (.cons p5 (.cons p61 (.cons p1481 (.cons p2179 .nil))))) (by decide +kernel)
private theorem row15685 : Covered 15685 15686 :=
  one (certified_pair (j:=15685) (d:=267) p3937060247 p3937060781 (by decide +kernel))
private theorem p19751 : Nat.Prime 19751 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 3), (79, 1)]) (.cons p2 (.cons p5 (.cons p79 .nil))) (by decide +kernel)
private theorem p1580081 : Nat.Prime 1580081 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (19751, 1)]) (.cons p2 (.cons p5 (.cons p19751 .nil))) (by decide +kernel)
private theorem p3937561853 : Nat.Prime 3937561853 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (89, 1), (1580081, 1)]) (.cons p2 (.cons p7 (.cons p89 (.cons p1580081 .nil)))) (by decide +kernel)
private theorem p179143 : Nat.Prime 179143 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (73, 1), (409, 1)]) (.cons p2 (.cons p3 (.cons p73 (.cons p409 .nil)))) (by decide +kernel)
private theorem p1968781571 : Nat.Prime 1968781571 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (157, 1), (179143, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p157 (.cons p179143 .nil))))) (by decide +kernel)
private theorem p3937563143 : Nat.Prime 3937563143 :=
  certified_prime (a:=5) (f:=[(2, 1), (1968781571, 1)]) (.cons p2 (.cons p1968781571 .nil)) (by decide +kernel)
private theorem row15686 : Covered 15686 15687 :=
  one (certified_pair (j:=15686) (d:=645) p3937561853 p3937563143 (by decide +kernel))
private theorem p2797 : Nat.Prime 2797 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (233, 1)]) (.cons p2 (.cons p3 (.cons p233 .nil))) (by decide +kernel)
private theorem p3911 : Nat.Prime 3911 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (17, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p23 .nil)))) (by decide +kernel)
private theorem p65634403 : Nat.Prime 65634403 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (2797, 1), (3911, 1)]) (.cons p2 (.cons p3 (.cons p2797 (.cons p3911 .nil)))) (by decide +kernel)
private theorem p3938064181 : Nat.Prime 3938064181 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (65634403, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p65634403 .nil)))) (by decide +kernel)
private theorem p656344141 : Nat.Prime 656344141 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (61, 1), (389, 1), (461, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p61 (.cons p389 (.cons p461 .nil)))))) (by decide +kernel)
private theorem p3938064847 : Nat.Prime 3938064847 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (656344141, 1)]) (.cons p2 (.cons p3 (.cons p656344141 .nil))) (by decide +kernel)
private theorem row15687 : Covered 15687 15688 :=
  one (certified_pair (j:=15687) (d:=333) p3938064181 p3938064847 (by decide +kernel))
private theorem p15823 : Nat.Prime 15823 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (293, 1)]) (.cons p2 (.cons p3 (.cons p293 .nil))) (by decide +kernel)
private theorem p3938566223 : Nat.Prime 3938566223 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (7321, 1), (15823, 1)]) (.cons p2 (.cons p17 (.cons p7321 (.cons p15823 .nil)))) (by decide +kernel)
private theorem p27581 : Nat.Prime 27581 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (197, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p197 .nil)))) (by decide +kernel)
private theorem p39385669 : Nat.Prime 39385669 :=
  certified_prime (a:=14) (f:=[(2, 2), (3, 1), (7, 1), (17, 1), (27581, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p27581 .nil))))) (by decide +kernel)
private theorem p3938566901 : Nat.Prime 3938566901 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (39385669, 1)]) (.cons p2 (.cons p5 (.cons p39385669 .nil))) (by decide +kernel)
private theorem row15688 : Covered 15688 15689 :=
  one (certified_pair (j:=15688) (d:=339) p3938566223 p3938566901 (by decide +kernel))
private theorem p17021 : Nat.Prime 17021 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (23, 1), (37, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p37 .nil)))) (by decide +kernel)
private theorem p7693493 : Nat.Prime 7693493 :=
  certified_prime (a:=2) (f:=[(2, 2), (113, 1), (17021, 1)]) (.cons p2 (.cons p113 (.cons p17021 .nil))) (by decide +kernel)
private theorem p3939068417 : Nat.Prime 3939068417 :=
  certified_prime (a:=3) (f:=[(2, 9), (7693493, 1)]) (.cons p2 (.cons p7693493 .nil)) (by decide +kernel)
private theorem p143573 : Nat.Prime 143573 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (13, 1), (251, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p251 .nil)))) (by decide +kernel)
private theorem p103659707 : Nat.Prime 103659707 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 2), (143573, 1)]) (.cons p2 (.cons p19 (.cons p143573 .nil))) (by decide +kernel)
private theorem p3939068867 : Nat.Prime 3939068867 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (103659707, 1)]) (.cons p2 (.cons p19 (.cons p103659707 .nil))) (by decide +kernel)
private theorem row15689 : Covered 15689 15690 :=
  one (certified_pair (j:=15689) (d:=225) p3939068417 p3939068867 (by decide +kernel))
private theorem p41389 : Nat.Prime 41389 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (3449, 1)]) (.cons p2 (.cons p3 (.cons p3449 .nil))) (by decide +kernel)
private theorem p328297549 : Nat.Prime 328297549 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (661, 1), (41389, 1)]) (.cons p2 (.cons p3 (.cons p661 (.cons p41389 .nil)))) (by decide +kernel)
private theorem p3939570589 : Nat.Prime 3939570589 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (328297549, 1)]) (.cons p2 (.cons p3 (.cons p328297549 .nil))) (by decide +kernel)
private theorem p3939570919 : Nat.Prime 3939570919 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 5), (2297, 1), (3529, 1)]) (.cons p2 (.cons p3 (.cons p2297 (.cons p3529 .nil)))) (by decide +kernel)
private theorem row15690 : Covered 15690 15691 :=
  one (certified_pair (j:=15690) (d:=165) p3939570589 p3939570919 (by decide +kernel))
private theorem p4759 : Nat.Prime 4759 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p61 .nil)))) (by decide +kernel)
private theorem p3759611 : Nat.Prime 3759611 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (79, 1), (4759, 1)]) (.cons p2 (.cons p5 (.cons p79 (.cons p4759 .nil)))) (by decide +kernel)
private theorem p7519223 : Nat.Prime 7519223 :=
  certified_prime (a:=5) (f:=[(2, 1), (3759611, 1)]) (.cons p2 (.cons p3759611 .nil)) (by decide +kernel)
private theorem p3940072853 : Nat.Prime 3940072853 :=
  certified_prime (a:=2) (f:=[(2, 2), (131, 1), (7519223, 1)]) (.cons p2 (.cons p131 (.cons p7519223 .nil))) (by decide +kernel)
private theorem p3940072943 : Nat.Prime 3940072943 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (157, 1), (929, 1), (1039, 1)]) (.cons p2 (.cons p13 (.cons p157 (.cons p929 (.cons p1039 .nil))))) (by decide +kernel)
private theorem row15691 : Covered 15691 15692 :=
  one (certified_pair (j:=15691) (d:=45) p3940072853 p3940072943 (by decide +kernel))
private theorem p2111 : Nat.Prime 2111 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (211, 1)]) (.cons p2 (.cons p5 (.cons p211 .nil))) (by decide +kernel)
private theorem p10487 : Nat.Prime 10487 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 2), (107, 1)]) (.cons p2 (.cons p7 (.cons p107 .nil))) (by decide +kernel)
private theorem p3940574147 : Nat.Prime 3940574147 :=
  certified_prime (a:=2) (f:=[(2, 1), (89, 1), (2111, 1), (10487, 1)]) (.cons p2 (.cons p89 (.cons p2111 (.cons p10487 .nil)))) (by decide +kernel)
private theorem p2677 : Nat.Prime 2677 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (223, 1)]) (.cons p2 (.cons p3 (.cons p223 .nil))) (by decide +kernel)
private theorem p123143 : Nat.Prime 123143 :=
  certified_prime (a:=5) (f:=[(2, 1), (23, 1), (2677, 1)]) (.cons p2 (.cons p23 (.cons p2677 .nil))) (by decide +kernel)
private theorem p3940576001 : Nat.Prime 3940576001 :=
  certified_prime (a:=6) (f:=[(2, 8), (5, 3), (123143, 1)]) (.cons p2 (.cons p5 (.cons p123143 .nil))) (by decide +kernel)
private theorem row15692 : Covered 15692 15693 :=
  one (certified_pair (j:=15692) (d:=927) p3940574147 p3940576001 (by decide +kernel))
private theorem p64403 : Nat.Prime 64403 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (2477, 1)]) (.cons p2 (.cons p13 (.cons p2477 .nil))) (by decide +kernel)
private theorem p3941077183 : Nat.Prime 3941077183 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (31, 1), (47, 1), (64403, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 (.cons p47 (.cons p64403 .nil)))))) (by decide +kernel)
private theorem p3941077381 : Nat.Prime 3941077381 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (29, 2), (83, 1), (941, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p83 (.cons p941 .nil)))))) (by decide +kernel)
private theorem row15693 : Covered 15693 15694 :=
  one (certified_pair (j:=15693) (d:=99) p3941077183 p3941077381 (by decide +kernel))
private theorem p10457 : Nat.Prime 10457 :=
  certified_prime (a:=3) (f:=[(2, 3), (1307, 1)]) (.cons p2 (.cons p1307 .nil)) (by decide +kernel)
private theorem p6336943 : Nat.Prime 6336943 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (101, 1), (10457, 1)]) (.cons p2 (.cons p3 (.cons p101 (.cons p10457 .nil)))) (by decide +kernel)
private theorem p3941578547 : Nat.Prime 3941578547 :=
  certified_prime (a:=2) (f:=[(2, 1), (311, 1), (6336943, 1)]) (.cons p2 (.cons p311 (.cons p6336943 .nil))) (by decide +kernel)
private theorem p37123 : Nat.Prime 37123 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (23, 1), (269, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p269 .nil)))) (by decide +kernel)
private theorem p445477 : Nat.Prime 445477 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (37123, 1)]) (.cons p2 (.cons p3 (.cons p37123 .nil))) (by decide +kernel)
private theorem p3941580497 : Nat.Prime 3941580497 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (79, 1), (445477, 1)]) (.cons p2 (.cons p7 (.cons p79 (.cons p445477 .nil)))) (by decide +kernel)
private theorem row15694 : Covered 15694 15695 :=
  one (certified_pair (j:=15694) (d:=975) p3941578547 p3941580497 (by decide +kernel))
private theorem p125929 : Nat.Prime 125929 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 3), (11, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p53 .nil)))) (by decide +kernel)
private theorem p21659789 : Nat.Prime 21659789 :=
  certified_prime (a:=2) (f:=[(2, 2), (43, 1), (125929, 1)]) (.cons p2 (.cons p43 (.cons p125929 .nil))) (by decide +kernel)
private theorem p3942081599 : Nat.Prime 3942081599 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (13, 1), (21659789, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p21659789 .nil)))) (by decide +kernel)
private theorem p3541 : Nat.Prime 3541 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (5, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p59 .nil)))) (by decide +kernel)
private theorem p3942081989 : Nat.Prime 3942081989 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (79, 1), (271, 1), (3541, 1)]) (.cons p2 (.cons p13 (.cons p79 (.cons p271 (.cons p3541 .nil))))) (by decide +kernel)
private theorem row15695 : Covered 15695 15696 :=
  one (certified_pair (j:=15695) (d:=195) p3942081599 p3942081989 (by decide +kernel))
private theorem p2371 : Nat.Prime 2371 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p79 .nil)))) (by decide +kernel)
private theorem p52163 : Nat.Prime 52163 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (2371, 1)]) (.cons p2 (.cons p11 (.cons p2371 .nil))) (by decide +kernel)
private theorem p3942583867 : Nat.Prime 3942583867 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (13, 1), (17, 1), (19, 1), (52163, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 (.cons p19 (.cons p52163 .nil)))))) (by decide +kernel)
private theorem p1979209 : Nat.Prime 1979209 :=
  certified_prime (a:=26) (f:=[(2, 3), (3, 3), (7, 2), (11, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p17 .nil))))) (by decide +kernel)
private theorem p3942584329 : Nat.Prime 3942584329 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (83, 1), (1979209, 1)]) (.cons p2 (.cons p3 (.cons p83 (.cons p1979209 .nil)))) (by decide +kernel)
private theorem row15696 : Covered 15696 15697 :=
  one (certified_pair (j:=15696) (d:=231) p3942583867 p3942584329 (by decide +kernel))
private theorem p3943086401 : Nat.Prime 3943086401 :=
  certified_prime (a:=12) (f:=[(2, 6), (5, 2), (11, 1), (157, 1), (1427, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p157 (.cons p1427 .nil))))) (by decide +kernel)
private theorem p3943086467 : Nat.Prime 3943086467 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (23, 1), (59, 1), (269, 1), (491, 1)]) (.cons p2 (.cons p11 (.cons p23 (.cons p59 (.cons p269 (.cons p491 .nil)))))) (by decide +kernel)
private theorem row15697 : Covered 15697 15698 :=
  one (certified_pair (j:=15697) (d:=33) p3943086401 p3943086467 (by decide +kernel))
private theorem p18959561 : Nat.Prime 18959561 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (43, 1), (73, 1), (151, 1)]) (.cons p2 (.cons p5 (.cons p43 (.cons p73 (.cons p151 .nil))))) (by decide +kernel)
private theorem p492948587 : Nat.Prime 492948587 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (18959561, 1)]) (.cons p2 (.cons p13 (.cons p18959561 .nil))) (by decide +kernel)
private theorem p3943588697 : Nat.Prime 3943588697 :=
  certified_prime (a:=3) (f:=[(2, 3), (492948587, 1)]) (.cons p2 (.cons p492948587 .nil)) (by decide +kernel)
private theorem p126211 : Nat.Prime 126211 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (601, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p601 .nil))))) (by decide +kernel)
private theorem p3943588907 : Nat.Prime 3943588907 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (919, 1), (126211, 1)]) (.cons p2 (.cons p17 (.cons p919 (.cons p126211 .nil)))) (by decide +kernel)
private theorem row15698 : Covered 15698 15699 :=
  one (certified_pair (j:=15698) (d:=105) p3943588697 p3943588907 (by decide +kernel))
private theorem p1997 : Nat.Prime 1997 :=
  certified_prime (a:=2) (f:=[(2, 2), (499, 1)]) (.cons p2 (.cons p499 .nil)) (by decide +kernel)
private theorem p3944090977 : Nat.Prime 3944090977 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (7, 1), (1997, 1), (2939, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1997 (.cons p2939 .nil))))) (by decide +kernel)
private theorem p3944091427 : Nat.Prime 3944091427 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (11, 1), (17, 1), (89, 1), (127, 1), (311, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 (.cons p89 (.cons p127 (.cons p311 .nil))))))) (by decide +kernel)
private theorem row15699 : Covered 15699 15700 :=
  one (certified_pair (j:=15699) (d:=225) p3944090977 p3944091427 (by decide +kernel))
private theorem p1597 : Nat.Prime 1597 :=
  certified_prime (a:=11) (f:=[(2, 2), (3, 1), (7, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 .nil)))) (by decide +kernel)
private theorem p6389 : Nat.Prime 6389 :=
  certified_prime (a:=2) (f:=[(2, 2), (1597, 1)]) (.cons p2 (.cons p1597 .nil)) (by decide +kernel)
private theorem p191671 : Nat.Prime 191671 :=
  certified_prime (a:=23) (f:=[(2, 1), (3, 1), (5, 1), (6389, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p6389 .nil)))) (by decide +kernel)
private theorem p1150027 : Nat.Prime 1150027 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (191671, 1)]) (.cons p2 (.cons p3 (.cons p191671 .nil))) (by decide +kernel)
private theorem p3944592611 : Nat.Prime 3944592611 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 3), (1150027, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p1150027 .nil)))) (by decide +kernel)
private theorem p123268583 : Nat.Prime 123268583 :=
  certified_prime (a:=5) (f:=[(2, 1), (59, 1), (311, 1), (3359, 1)]) (.cons p2 (.cons p59 (.cons p311 (.cons p3359 .nil)))) (by decide +kernel)
private theorem p3944594657 : Nat.Prime 3944594657 :=
  certified_prime (a:=3) (f:=[(2, 5), (123268583, 1)]) (.cons p2 (.cons p123268583 .nil)) (by decide +kernel)
private theorem row15700 : Covered 15700 15701 :=
  one (certified_pair (j:=15700) (d:=1023) p3944592611 p3944594657 (by decide +kernel))
private theorem p1266077 : Nat.Prime 1266077 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (103, 1), (439, 1)]) (.cons p2 (.cons p7 (.cons p103 (.cons p439 .nil)))) (by decide +kernel)
private theorem p3945095933 : Nat.Prime 3945095933 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (41, 1), (1266077, 1)]) (.cons p2 (.cons p19 (.cons p41 (.cons p1266077 .nil)))) (by decide +kernel)
private theorem p10067 : Nat.Prime 10067 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (719, 1)]) (.cons p2 (.cons p7 (.cons p719 .nil))) (by decide +kernel)
private theorem p116032243 : Nat.Prime 116032243 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (17, 1), (113, 1), (10067, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p113 (.cons p10067 .nil))))) (by decide +kernel)
private theorem p3945096263 : Nat.Prime 3945096263 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (116032243, 1)]) (.cons p2 (.cons p17 (.cons p116032243 .nil))) (by decide +kernel)
private theorem row15701 : Covered 15701 15702 :=
  one (certified_pair (j:=15701) (d:=165) p3945095933 p3945096263 (by decide +kernel))
private theorem p3221 : Nat.Prime 3221 :=
  certified_prime (a:=10) (f:=[(2, 2), (5, 1), (7, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p23 .nil)))) (by decide +kernel)
private theorem p2054999 : Nat.Prime 2054999 :=
  certified_prime (a:=7) (f:=[(2, 1), (11, 1), (29, 1), (3221, 1)]) (.cons p2 (.cons p11 (.cons p29 (.cons p3221 .nil)))) (by decide +kernel)
private theorem p3945598081 : Nat.Prime 3945598081 :=
  certified_prime (a:=7) (f:=[(2, 7), (3, 1), (5, 1), (2054999, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2054999 .nil)))) (by decide +kernel)
private theorem p4001 : Nat.Prime 4001 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 3)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p24007 : Nat.Prime 24007 :=
  certified_prime (a:=17) (f:=[(2, 1), (3, 1), (4001, 1)]) (.cons p2 (.cons p3 (.cons p4001 .nil))) (by decide +kernel)
private theorem p6145793 : Nat.Prime 6145793 :=
  certified_prime (a:=3) (f:=[(2, 8), (24007, 1)]) (.cons p2 (.cons p24007 .nil)) (by decide +kernel)
private theorem p3945599107 : Nat.Prime 3945599107 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (107, 1), (6145793, 1)]) (.cons p2 (.cons p3 (.cons p107 (.cons p6145793 .nil)))) (by decide +kernel)
private theorem row15702 : Covered 15702 15703 :=
  one (certified_pair (j:=15702) (d:=513) p3945598081 p3945599107 (by decide +kernel))
private theorem p4729 : Nat.Prime 4729 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 1), (197, 1)]) (.cons p2 (.cons p3 (.cons p197 .nil))) (by decide +kernel)
private theorem p18917 : Nat.Prime 18917 :=
  certified_prime (a:=2) (f:=[(2, 2), (4729, 1)]) (.cons p2 (.cons p4729 .nil)) (by decide +kernel)
private theorem p264839 : Nat.Prime 264839 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (18917, 1)]) (.cons p2 (.cons p7 (.cons p18917 .nil))) (by decide +kernel)
private theorem p3946101101 : Nat.Prime 3946101101 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (149, 1), (264839, 1)]) (.cons p2 (.cons p5 (.cons p149 (.cons p264839 .nil)))) (by decide +kernel)
private theorem p716951 : Nat.Prime 716951 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (13, 1), (1103, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p1103 .nil)))) (by decide +kernel)
private theorem p1433903 : Nat.Prime 1433903 :=
  certified_prime (a:=5) (f:=[(2, 1), (716951, 1)]) (.cons p2 (.cons p716951 .nil)) (by decide +kernel)
private theorem p45884897 : Nat.Prime 45884897 :=
  certified_prime (a:=3) (f:=[(2, 5), (1433903, 1)]) (.cons p2 (.cons p1433903 .nil)) (by decide +kernel)
private theorem p3946101143 : Nat.Prime 3946101143 :=
  certified_prime (a:=5) (f:=[(2, 1), (43, 1), (45884897, 1)]) (.cons p2 (.cons p43 (.cons p45884897 .nil))) (by decide +kernel)
private theorem row15703 : Covered 15703 15704 :=
  one (certified_pair (j:=15703) (d:=21) p3946101101 p3946101143 (by decide +kernel))
private theorem p26711 : Nat.Prime 26711 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (2671, 1)]) (.cons p2 (.cons p5 (.cons p2671 .nil))) (by decide +kernel)
private theorem p3946603673 : Nat.Prime 3946603673 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (23, 1), (73, 1), (26711, 1)]) (.cons p2 (.cons p11 (.cons p23 (.cons p73 (.cons p26711 .nil))))) (by decide +kernel)
private theorem p7853 : Nat.Prime 7853 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (151, 1)]) (.cons p2 (.cons p13 (.cons p151 .nil))) (by decide +kernel)
private theorem p394660369 : Nat.Prime 394660369 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 2), (349, 1), (7853, 1)]) (.cons p2 (.cons p3 (.cons p349 (.cons p7853 .nil)))) (by decide +kernel)
private theorem p3946603691 : Nat.Prime 3946603691 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (394660369, 1)]) (.cons p2 (.cons p5 (.cons p394660369 .nil))) (by decide +kernel)
private theorem row15704 : Covered 15704 15705 :=
  one (certified_pair (j:=15704) (d:=9) p3946603673 p3946603691 (by decide +kernel))
private theorem p21841 : Nat.Prime 21841 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (5, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 .nil))))) (by decide +kernel)
private theorem p32892547 : Nat.Prime 32892547 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (251, 1), (21841, 1)]) (.cons p2 (.cons p3 (.cons p251 (.cons p21841 .nil)))) (by decide +kernel)
private theorem p3947105641 : Nat.Prime 3947105641 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (32892547, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p32892547 .nil)))) (by decide +kernel)
private theorem p7789 : Nat.Prime 7789 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p59 .nil)))) (by decide +kernel)
private theorem p3947106907 : Nat.Prime 3947106907 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (47, 1), (599, 1), (7789, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p599 (.cons p7789 .nil))))) (by decide +kernel)
private theorem row15705 : Covered 15705 15706 :=
  one (certified_pair (j:=15705) (d:=633) p3947105641 p3947106907 (by decide +kernel))
private theorem p5879 : Nat.Prime 5879 :=
  certified_prime (a:=11) (f:=[(2, 1), (2939, 1)]) (.cons p2 (.cons p2939 .nil)) (by decide +kernel)
private theorem p4103543 : Nat.Prime 4103543 :=
  certified_prime (a:=5) (f:=[(2, 1), (349, 1), (5879, 1)]) (.cons p2 (.cons p349 (.cons p5879 .nil))) (by decide +kernel)
private theorem p3947608367 : Nat.Prime 3947608367 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (37, 1), (4103543, 1)]) (.cons p2 (.cons p13 (.cons p37 (.cons p4103543 .nil)))) (by decide +kernel)
private theorem p8623 : Nat.Prime 8623 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (479, 1)]) (.cons p2 (.cons p3 (.cons p479 .nil))) (by decide +kernel)
private theorem p140986051 : Nat.Prime 140986051 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 2), (109, 1), (8623, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p109 (.cons p8623 .nil))))) (by decide +kernel)
private theorem p3947609429 : Nat.Prime 3947609429 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (140986051, 1)]) (.cons p2 (.cons p7 (.cons p140986051 .nil))) (by decide +kernel)
private theorem row15706 : Covered 15706 15707 :=
  one (certified_pair (j:=15706) (d:=531) p3947608367 p3947609429 (by decide +kernel))
private theorem p3948111197 : Nat.Prime 3948111197 :=
  certified_prime (a:=2) (f:=[(2, 2), (37, 1), (173, 1), (271, 1), (569, 1)]) (.cons p2 (.cons p37 (.cons p173 (.cons p271 (.cons p569 .nil))))) (by decide +kernel)
private theorem p191749 : Nat.Prime 191749 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (19, 1), (29, 2)]) (.cons p2 (.cons p3 (.cons p19 (.cons p29 .nil)))) (by decide +kernel)
private theorem p3948111911 : Nat.Prime 3948111911 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (29, 1), (71, 1), (191749, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p71 (.cons p191749 .nil))))) (by decide +kernel)
private theorem row15707 : Covered 15707 15708 :=
  one (certified_pair (j:=15707) (d:=357) p3948111197 p3948111911 (by decide +kernel))
private theorem p671533 : Nat.Prime 671533 :=
  certified_prime (a:=13) (f:=[(2, 2), (3, 1), (107, 1), (523, 1)]) (.cons p2 (.cons p3 (.cons p107 (.cons p523 .nil)))) (by decide +kernel)
private theorem p131620469 : Nat.Prime 131620469 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (671533, 1)]) (.cons p2 (.cons p7 (.cons p671533 .nil))) (by decide +kernel)
private theorem p3948614071 : Nat.Prime 3948614071 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 1), (5, 1), (131620469, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p131620469 .nil)))) (by decide +kernel)
private theorem p9649 : Nat.Prime 9649 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 2), (67, 1)]) (.cons p2 (.cons p3 (.cons p67 .nil))) (by decide +kernel)
private theorem p328067 : Nat.Prime 328067 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (9649, 1)]) (.cons p2 (.cons p17 (.cons p9649 .nil))) (by decide +kernel)
private theorem p3948614413 : Nat.Prime 3948614413 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (17, 1), (59, 1), (328067, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p59 (.cons p328067 .nil))))) (by decide +kernel)
private theorem row15708 : Covered 15708 15709 :=
  one (certified_pair (j:=15708) (d:=171) p3948614071 p3948614413 (by decide +kernel))
private theorem p44876329 : Nat.Prime 44876329 :=
  certified_prime (a:=29) (f:=[(2, 3), (3, 1), (7, 1), (17, 1), (19, 1), (827, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p19 (.cons p827 .nil)))))) (by decide +kernel)
private theorem p3949116953 : Nat.Prime 3949116953 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (44876329, 1)]) (.cons p2 (.cons p11 (.cons p44876329 .nil))) (by decide +kernel)
private theorem p12739087 : Nat.Prime 12739087 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (17, 1), (13877, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p13877 .nil)))) (by decide +kernel)
private theorem p3949116971 : Nat.Prime 3949116971 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (31, 1), (12739087, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p12739087 .nil)))) (by decide +kernel)
private theorem row15709 : Covered 15709 15710 :=
  one (certified_pair (j:=15709) (d:=9) p3949116953 p3949116971 (by decide +kernel))
private theorem p98740489 : Nat.Prime 98740489 :=
  certified_prime (a:=37) (f:=[(2, 3), (3, 1), (7, 2), (11, 1), (17, 1), (449, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p17 (.cons p449 .nil)))))) (by decide +kernel)
private theorem p3949619561 : Nat.Prime 3949619561 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (98740489, 1)]) (.cons p2 (.cons p5 (.cons p98740489 .nil))) (by decide +kernel)
private theorem p9817 : Nat.Prime 9817 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (409, 1)]) (.cons p2 (.cons p3 (.cons p409 .nil))) (by decide +kernel)
private theorem p765727 : Nat.Prime 765727 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (13, 1), (9817, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p9817 .nil)))) (by decide +kernel)
private theorem p3949619867 : Nat.Prime 3949619867 :=
  certified_prime (a:=2) (f:=[(2, 1), (2579, 1), (765727, 1)]) (.cons p2 (.cons p2579 (.cons p765727 .nil))) (by decide +kernel)
private theorem row15710 : Covered 15710 15711 :=
  one (certified_pair (j:=15710) (d:=153) p3949619561 p3949619867 (by decide +kernel))
private theorem p3950122273 : Nat.Prime 3950122273 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (73, 1), (599, 1), (941, 1)]) (.cons p2 (.cons p3 (.cons p73 (.cons p599 (.cons p941 .nil))))) (by decide +kernel)
private theorem p5531 : Nat.Prime 5531 :=
  certified_prime (a:=10) (f:=[(2, 1), (5, 1), (7, 1), (79, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p79 .nil)))) (by decide +kernel)
private theorem p66373 : Nat.Prime 66373 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5531, 1)]) (.cons p2 (.cons p3 (.cons p5531 .nil))) (by decide +kernel)
private theorem p3950122723 : Nat.Prime 3950122723 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (13, 1), (109, 1), (66373, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p109 (.cons p66373 .nil)))))) (by decide +kernel)
private theorem row15711 : Covered 15711 15712 :=
  one (certified_pair (j:=15711) (d:=225) p3950122273 p3950122723 (by decide +kernel))
private theorem p1873 : Nat.Prime 1873 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p3950625251 : Nat.Prime 3950625251 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 3), (11, 1), (13, 1), (59, 1), (1873, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p13 (.cons p59 (.cons p1873 .nil)))))) (by decide +kernel)
private theorem p631 : Nat.Prime 631 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p3950625377 : Nat.Prime 3950625377 :=
  certified_prime (a:=3) (f:=[(2, 5), (17, 2), (631, 1), (677, 1)]) (.cons p2 (.cons p17 (.cons p631 (.cons p677 .nil)))) (by decide +kernel)
private theorem row15712 : Covered 15712 15713 :=
  one (certified_pair (j:=15712) (d:=63) p3950625251 p3950625377 (by decide +kernel))
private theorem p118681 : Nat.Prime 118681 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 1), (5, 1), (23, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p43 .nil))))) (by decide +kernel)
private theorem p3951127853 : Nat.Prime 3951127853 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (29, 1), (41, 1), (118681, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p41 (.cons p118681 .nil))))) (by decide +kernel)
private theorem p21821 : Nat.Prime 21821 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (1091, 1)]) (.cons p2 (.cons p5 (.cons p1091 .nil))) (by decide +kernel)
private theorem p3951128471 : Nat.Prime 3951128471 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (19, 1), (953, 1), (21821, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p953 (.cons p21821 .nil))))) (by decide +kernel)
private theorem row15713 : Covered 15713 15714 :=
  one (certified_pair (j:=15713) (d:=309) p3951127853 p3951128471 (by decide +kernel))
private theorem p3951630997 : Nat.Prime 3951630997 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (61, 1), (83, 1), (193, 1), (337, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p83 (.cons p193 (.cons p337 .nil)))))) (by decide +kernel)
private theorem p8293 : Nat.Prime 8293 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (691, 1)]) (.cons p2 (.cons p3 (.cons p691 .nil))) (by decide +kernel)
private theorem p3951631087 : Nat.Prime 3951631087 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (41, 1), (149, 1), (8293, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p41 (.cons p149 (.cons p8293 .nil)))))) (by decide +kernel)
private theorem row15714 : Covered 15714 15715 :=
  one (certified_pair (j:=15714) (d:=45) p3951630997 p3951631087 (by decide +kernel))
private theorem p10313 : Nat.Prime 10313 :=
  certified_prime (a:=3) (f:=[(2, 3), (1289, 1)]) (.cons p2 (.cons p1289 .nil)) (by decide +kernel)
private theorem p20627 : Nat.Prime 20627 :=
  certified_prime (a:=2) (f:=[(2, 1), (10313, 1)]) (.cons p2 (.cons p10313 .nil)) (by decide +kernel)
private theorem p3952133201 : Nat.Prime 3952133201 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 2), (479, 1), (20627, 1)]) (.cons p2 (.cons p5 (.cons p479 (.cons p20627 .nil)))) (by decide +kernel)
private theorem p17291 : Nat.Prime 17291 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (7, 1), (13, 1), (19, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p19 .nil))))) (by decide +kernel)
private theorem p3952134707 : Nat.Prime 3952134707 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (59, 1), (149, 1), (17291, 1)]) (.cons p2 (.cons p13 (.cons p59 (.cons p149 (.cons p17291 .nil))))) (by decide +kernel)
private theorem row15715 : Covered 15715 15716 :=
  one (certified_pair (j:=15715) (d:=753) p3952133201 p3952134707 (by decide +kernel))
private theorem p15739 : Nat.Prime 15739 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (43, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p61 .nil)))) (by decide +kernel)
private theorem p755473 : Nat.Prime 755473 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (15739, 1)]) (.cons p2 (.cons p3 (.cons p15739 .nil))) (by decide +kernel)
private theorem p9065677 : Nat.Prime 9065677 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (755473, 1)]) (.cons p2 (.cons p3 (.cons p755473 .nil))) (by decide +kernel)
private theorem p3952635173 : Nat.Prime 3952635173 :=
  certified_prime (a:=2) (f:=[(2, 2), (109, 1), (9065677, 1)]) (.cons p2 (.cons p109 (.cons p9065677 .nil))) (by decide +kernel)
private theorem p3847 : Nat.Prime 3847 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (641, 1)]) (.cons p2 (.cons p3 (.cons p641 .nil))) (by decide +kernel)
private theorem p1976319311 : Nat.Prime 1976319311 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (41, 1), (179, 1), (3847, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p41 (.cons p179 (.cons p3847 .nil)))))) (by decide +kernel)
private theorem p3952638623 : Nat.Prime 3952638623 :=
  certified_prime (a:=5) (f:=[(2, 1), (1976319311, 1)]) (.cons p2 (.cons p1976319311 .nil)) (by decide +kernel)
private theorem row15716 : Covered 15716 15717 :=
  one (certified_pair (j:=15716) (d:=1725) p3952635173 p3952638623 (by decide +kernel))
private theorem p3953139301 : Nat.Prime 3953139301 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 2), (11, 1), (419, 1), (953, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p419 (.cons p953 .nil)))))) (by decide +kernel)
private theorem p8235709 : Nat.Prime 8235709 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 2), (31, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p31 (.cons p131 .nil))))) (by decide +kernel)
private theorem p32942837 : Nat.Prime 32942837 :=
  certified_prime (a:=2) (f:=[(2, 2), (8235709, 1)]) (.cons p2 (.cons p8235709 .nil)) (by decide +kernel)
private theorem p658856741 : Nat.Prime 658856741 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (32942837, 1)]) (.cons p2 (.cons p5 (.cons p32942837 .nil))) (by decide +kernel)
private theorem p3953140447 : Nat.Prime 3953140447 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (658856741, 1)]) (.cons p2 (.cons p3 (.cons p658856741 .nil))) (by decide +kernel)
private theorem row15717 : Covered 15717 15718 :=
  one (certified_pair (j:=15717) (d:=573) p3953139301 p3953140447 (by decide +kernel))
private theorem p12959 : Nat.Prime 12959 :=
  certified_prime (a:=7) (f:=[(2, 1), (11, 1), (19, 1), (31, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p31 .nil)))) (by decide +kernel)
private theorem p544279 : Nat.Prime 544279 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (7, 1), (12959, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p12959 .nil)))) (by decide +kernel)
private theorem p3953642657 : Nat.Prime 3953642657 :=
  certified_prime (a:=3) (f:=[(2, 5), (227, 1), (544279, 1)]) (.cons p2 (.cons p227 (.cons p544279 .nil))) (by decide +kernel)
private theorem p15643 : Nat.Prime 15643 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (11, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p79 .nil)))) (by decide +kernel)
private theorem p3953643107 : Nat.Prime 3953643107 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 2), (2579, 1), (15643, 1)]) (.cons p2 (.cons p7 (.cons p2579 (.cons p15643 .nil)))) (by decide +kernel)
private theorem row15718 : Covered 15718 15719 :=
  one (certified_pair (j:=15718) (d:=225) p3953642657 p3953643107 (by decide +kernel))
private theorem p492299 : Nat.Prime 492299 :=
  certified_prime (a:=2) (f:=[(2, 1), (131, 1), (1879, 1)]) (.cons p2 (.cons p131 (.cons p1879 .nil))) (by decide +kernel)
private theorem p494268197 : Nat.Prime 494268197 :=
  certified_prime (a:=2) (f:=[(2, 2), (251, 1), (492299, 1)]) (.cons p2 (.cons p251 (.cons p492299 .nil))) (by decide +kernel)
private theorem p3954145577 : Nat.Prime 3954145577 :=
  certified_prime (a:=3) (f:=[(2, 3), (494268197, 1)]) (.cons p2 (.cons p494268197 .nil)) (by decide +kernel)
private theorem p71341 : Nat.Prime 71341 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (29, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p41 .nil))))) (by decide +kernel)
private theorem p3954146267 : Nat.Prime 3954146267 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (37, 1), (107, 1), (71341, 1)]) (.cons p2 (.cons p7 (.cons p37 (.cons p107 (.cons p71341 .nil))))) (by decide +kernel)
private theorem row15719 : Covered 15719 15720 :=
  one (certified_pair (j:=15719) (d:=345) p3954145577 p3954146267 (by decide +kernel))
private theorem p329554009 : Nat.Prime 329554009 :=
  certified_prime (a:=39) (f:=[(2, 3), (3, 4), (7, 2), (97, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p97 (.cons p107 .nil))))) (by decide +kernel)
private theorem p3954648109 : Nat.Prime 3954648109 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (329554009, 1)]) (.cons p2 (.cons p3 (.cons p329554009 .nil))) (by decide +kernel)
private theorem p2741 : Nat.Prime 2741 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (137, 1)]) (.cons p2 (.cons p5 (.cons p137 .nil))) (by decide +kernel)
private theorem p334403 : Nat.Prime 334403 :=
  certified_prime (a:=2) (f:=[(2, 1), (61, 1), (2741, 1)]) (.cons p2 (.cons p61 (.cons p2741 .nil))) (by decide +kernel)
private theorem p3954649879 : Nat.Prime 3954649879 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 4), (73, 1), (334403, 1)]) (.cons p2 (.cons p3 (.cons p73 (.cons p334403 .nil)))) (by decide +kernel)
private theorem row15720 : Covered 15720 15721 :=
  one (certified_pair (j:=15720) (d:=885) p3954648109 p3954649879 (by decide +kernel))
private theorem p1877 : Nat.Prime 1877 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (67, 1)]) (.cons p2 (.cons p7 (.cons p67 .nil))) (by decide +kernel)
private theorem p1053583 : Nat.Prime 1053583 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (89, 1), (1973, 1)]) (.cons p2 (.cons p3 (.cons p89 (.cons p1973 .nil)))) (by decide +kernel)
private theorem p3955150583 : Nat.Prime 3955150583 :=
  certified_prime (a:=5) (f:=[(2, 1), (1877, 1), (1053583, 1)]) (.cons p2 (.cons p1877 (.cons p1053583 .nil))) (by decide +kernel)
private theorem p988788403 : Nat.Prime 988788403 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (2467, 1), (3181, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p2467 (.cons p3181 .nil))))) (by decide +kernel)
private theorem p3955153613 : Nat.Prime 3955153613 :=
  certified_prime (a:=2) (f:=[(2, 2), (988788403, 1)]) (.cons p2 (.cons p988788403 .nil)) (by decide +kernel)
private theorem row15721 : Covered 15721 15722 :=
  one (certified_pair (j:=15721) (d:=1515) p3955150583 p3955153613 (by decide +kernel))
private theorem p810253 : Nat.Prime 810253 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (71, 1), (317, 1)]) (.cons p2 (.cons p3 (.cons p71 (.cons p317 .nil)))) (by decide +kernel)
private theorem p3955655147 : Nat.Prime 3955655147 :=
  certified_prime (a:=2) (f:=[(2, 1), (2441, 1), (810253, 1)]) (.cons p2 (.cons p2441 (.cons p810253 .nil))) (by decide +kernel)
private theorem p15727 : Nat.Prime 15727 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (2621, 1)]) (.cons p2 (.cons p3 (.cons p2621 .nil))) (by decide +kernel)
private theorem p16481897 : Nat.Prime 16481897 :=
  certified_prime (a:=3) (f:=[(2, 3), (131, 1), (15727, 1)]) (.cons p2 (.cons p131 (.cons p15727 .nil))) (by decide +kernel)
private theorem p98891383 : Nat.Prime 98891383 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (16481897, 1)]) (.cons p2 (.cons p3 (.cons p16481897 .nil))) (by decide +kernel)
private theorem p3955655321 : Nat.Prime 3955655321 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (98891383, 1)]) (.cons p2 (.cons p5 (.cons p98891383 .nil))) (by decide +kernel)
private theorem row15722 : Covered 15722 15723 :=
  one (certified_pair (j:=15722) (d:=87) p3955655147 p3955655321 (by decide +kernel))
private theorem p7529 : Nat.Prime 7529 :=
  certified_prime (a:=3) (f:=[(2, 3), (941, 1)]) (.cons p2 (.cons p941 .nil)) (by decide +kernel)
private theorem p219786569 : Nat.Prime 219786569 :=
  certified_prime (a:=3) (f:=[(2, 3), (41, 1), (89, 1), (7529, 1)]) (.cons p2 (.cons p41 (.cons p89 (.cons p7529 .nil)))) (by decide +kernel)
private theorem p3956158243 : Nat.Prime 3956158243 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (219786569, 1)]) (.cons p2 (.cons p3 (.cons p219786569 .nil))) (by decide +kernel)
private theorem p1327 : Nat.Prime 1327 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 .nil)))) (by decide +kernel)
private theorem p6211 : Nat.Prime 6211 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (5, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 .nil)))) (by decide +kernel)
private theorem p3956158561 : Nat.Prime 3956158561 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (5, 1), (1327, 1), (6211, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1327 (.cons p6211 .nil))))) (by decide +kernel)
private theorem row15723 : Covered 15723 15724 :=
  one (certified_pair (j:=15723) (d:=159) p3956158243 p3956158561 (by decide +kernel))
private theorem p35407 : Nat.Prime 35407 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (7, 1), (281, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p281 .nil)))) (by decide +kernel)
private theorem p3956661437 : Nat.Prime 3956661437 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (13, 1), (307, 1), (35407, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p307 (.cons p35407 .nil))))) (by decide +kernel)
private theorem p5003 : Nat.Prime 5003 :=
  certified_prime (a:=2) (f:=[(2, 1), (41, 1), (61, 1)]) (.cons p2 (.cons p41 (.cons p61 .nil))) (by decide +kernel)
private theorem p430259 : Nat.Prime 430259 :=
  certified_prime (a:=2) (f:=[(2, 1), (43, 1), (5003, 1)]) (.cons p2 (.cons p43 (.cons p5003 .nil))) (by decide +kernel)
private theorem p1978330883 : Nat.Prime 1978330883 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 2), (19, 1), (430259, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p430259 .nil)))) (by decide +kernel)
private theorem p3956661767 : Nat.Prime 3956661767 :=
  certified_prime (a:=5) (f:=[(2, 1), (1978330883, 1)]) (.cons p2 (.cons p1978330883 .nil)) (by decide +kernel)
private theorem row15724 : Covered 15724 15725 :=
  one (certified_pair (j:=15724) (d:=165) p3956661437 p3956661767 (by decide +kernel))
private theorem p4538033 : Nat.Prime 4538033 :=
  certified_prime (a:=3) (f:=[(2, 4), (181, 1), (1567, 1)]) (.cons p2 (.cons p181 (.cons p1567 .nil))) (by decide +kernel)
private theorem p3957164777 : Nat.Prime 3957164777 :=
  certified_prime (a:=3) (f:=[(2, 3), (109, 1), (4538033, 1)]) (.cons p2 (.cons p109 (.cons p4538033 .nil))) (by decide +kernel)
private theorem p1181 : Nat.Prime 1181 :=
  certified_prime (a:=7) (f:=[(2, 2), (5, 1), (59, 1)]) (.cons p2 (.cons p5 (.cons p59 .nil))) (by decide +kernel)
private theorem p3957164891 : Nat.Prime 3957164891 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (151, 1), (317, 1), (1181, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p151 (.cons p317 (.cons p1181 .nil)))))) (by decide +kernel)
private theorem row15725 : Covered 15725 15726 :=
  one (certified_pair (j:=15725) (d:=57) p3957164777 p3957164891 (by decide +kernel))
private theorem p3957667933 : Nat.Prime 3957667933 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (17, 1), (29, 1), (157, 1), (4261, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p29 (.cons p157 (.cons p4261 .nil)))))) (by decide +kernel)
private theorem p24430051 : Nat.Prime 24430051 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 2), (233, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p233 .nil)))) (by decide +kernel)
private theorem p3957668263 : Nat.Prime 3957668263 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (24430051, 1)]) (.cons p2 (.cons p3 (.cons p24430051 .nil))) (by decide +kernel)
private theorem row15726 : Covered 15726 15727 :=
  one (certified_pair (j:=15726) (d:=165) p3957667933 p3957668263 (by decide +kernel))
private theorem p494771327 : Nat.Prime 494771327 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 3), (37, 1), (101, 1), (193, 1)]) (.cons p2 (.cons p7 (.cons p37 (.cons p101 (.cons p193 .nil))))) (by decide +kernel)
private theorem p3958170617 : Nat.Prime 3958170617 :=
  certified_prime (a:=3) (f:=[(2, 3), (494771327, 1)]) (.cons p2 (.cons p494771327 .nil)) (by decide +kernel)
private theorem p103889 : Nat.Prime 103889 :=
  certified_prime (a:=3) (f:=[(2, 4), (43, 1), (151, 1)]) (.cons p2 (.cons p43 (.cons p151 .nil))) (by decide +kernel)
private theorem p3116671 : Nat.Prime 3116671 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (103889, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p103889 .nil)))) (by decide +kernel)
private theorem p3958172171 : Nat.Prime 3958172171 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (127, 1), (3116671, 1)]) (.cons p2 (.cons p5 (.cons p127 (.cons p3116671 .nil)))) (by decide +kernel)
private theorem row15727 : Covered 15727 15728 :=
  one (certified_pair (j:=15727) (d:=777) p3958170617 p3958172171 (by decide +kernel))
private theorem p3958673951 : Nat.Prime 3958673951 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (7, 1), (11, 1), (379, 1), (2713, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p379 (.cons p2713 .nil)))))) (by decide +kernel)
private theorem p15091 : Nat.Prime 15091 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (503, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p503 .nil)))) (by decide +kernel)
private theorem p905461 : Nat.Prime 905461 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (15091, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p15091 .nil)))) (by decide +kernel)
private theorem p3958675493 : Nat.Prime 3958675493 :=
  certified_prime (a:=2) (f:=[(2, 2), (1093, 1), (905461, 1)]) (.cons p2 (.cons p1093 (.cons p905461 .nil))) (by decide +kernel)
private theorem row15728 : Covered 15728 15729 :=
  one (certified_pair (j:=15728) (d:=771) p3958673951 p3958675493 (by decide +kernel))
private theorem p43990867 : Nat.Prime 43990867 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (17, 1), (233, 1), (617, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p233 (.cons p617 .nil))))) (by decide +kernel)
private theorem p3959178031 : Nat.Prime 3959178031 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (5, 1), (43990867, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43990867 .nil)))) (by decide +kernel)
private theorem p60427 : Nat.Prime 60427 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (373, 1)]) (.cons p2 (.cons p3 (.cons p373 .nil))) (by decide +kernel)
private theorem p3625621 : Nat.Prime 3625621 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (60427, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p60427 .nil)))) (by decide +kernel)
private theorem p3959178133 : Nat.Prime 3959178133 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (13, 1), (3625621, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p3625621 .nil))))) (by decide +kernel)
private theorem row15729 : Covered 15729 15730 :=
  one (certified_pair (j:=15729) (d:=51) p3959178031 p3959178133 (by decide +kernel))
private theorem p3539 : Nat.Prime 3539 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (61, 1)]) (.cons p2 (.cons p29 (.cons p61 .nil))) (by decide +kernel)
private theorem p3959680931 : Nat.Prime 3959680931 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (127, 1), (881, 1), (3539, 1)]) (.cons p2 (.cons p5 (.cons p127 (.cons p881 (.cons p3539 .nil))))) (by decide +kernel)
private theorem p3659 : Nat.Prime 3659 :=
  certified_prime (a:=2) (f:=[(2, 1), (31, 1), (59, 1)]) (.cons p2 (.cons p31 (.cons p59 .nil))) (by decide +kernel)
private theorem p123740063 : Nat.Prime 123740063 :=
  certified_prime (a:=5) (f:=[(2, 1), (37, 1), (457, 1), (3659, 1)]) (.cons p2 (.cons p37 (.cons p457 (.cons p3659 .nil)))) (by decide +kernel)
private theorem p3959682017 : Nat.Prime 3959682017 :=
  certified_prime (a:=3) (f:=[(2, 5), (123740063, 1)]) (.cons p2 (.cons p123740063 .nil)) (by decide +kernel)
private theorem row15730 : Covered 15730 15731 :=
  one (certified_pair (j:=15730) (d:=543) p3959680931 p3959682017 (by decide +kernel))
private theorem p2663 : Nat.Prime 2663 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 3)]) (.cons p2 (.cons p11 .nil)) (by decide +kernel)
private theorem p7219 : Nat.Prime 7219 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (401, 1)]) (.cons p2 (.cons p3 (.cons p401 .nil))) (by decide +kernel)
private theorem p3960184583 : Nat.Prime 3960184583 :=
  certified_prime (a:=5) (f:=[(2, 1), (103, 1), (2663, 1), (7219, 1)]) (.cons p2 (.cons p103 (.cons p2663 (.cons p7219 .nil)))) (by decide +kernel)
private theorem p1667 : Nat.Prime 1667 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (17, 1)]) (.cons p2 (.cons p7 (.cons p17 .nil))) (by decide +kernel)
private theorem p3433 : Nat.Prime 3433 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p3960185213 : Nat.Prime 3960185213 :=
  certified_prime (a:=2) (f:=[(2, 2), (173, 1), (1667, 1), (3433, 1)]) (.cons p2 (.cons p173 (.cons p1667 (.cons p3433 .nil)))) (by decide +kernel)
private theorem row15731 : Covered 15731 15732 :=
  one (certified_pair (j:=15731) (d:=315) p3960184583 p3960185213 (by decide +kernel))
private theorem p11001911 : Nat.Prime 11001911 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (907, 1), (1213, 1)]) (.cons p2 (.cons p5 (.cons p907 (.cons p1213 .nil)))) (by decide +kernel)
private theorem p660114661 : Nat.Prime 660114661 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (11001911, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11001911 .nil)))) (by decide +kernel)
private theorem p3960687967 : Nat.Prime 3960687967 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (660114661, 1)]) (.cons p2 (.cons p3 (.cons p660114661 .nil))) (by decide +kernel)
private theorem p653579 : Nat.Prime 653579 :=
  certified_prime (a:=2) (f:=[(2, 1), (139, 1), (2351, 1)]) (.cons p2 (.cons p139 (.cons p2351 .nil))) (by decide +kernel)
private theorem p3960688741 : Nat.Prime 3960688741 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (101, 1), (653579, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p101 (.cons p653579 .nil))))) (by decide +kernel)
private theorem row15732 : Covered 15732 15733 :=
  one (certified_pair (j:=15732) (d:=387) p3960687967 p3960688741 (by decide +kernel))
private theorem p4561 : Nat.Prime 4561 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (5, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p72977 : Nat.Prime 72977 :=
  certified_prime (a:=3) (f:=[(2, 4), (4561, 1)]) (.cons p2 (.cons p4561 .nil)) (by decide +kernel)
private theorem p17222573 : Nat.Prime 17222573 :=
  certified_prime (a:=2) (f:=[(2, 2), (59, 1), (72977, 1)]) (.cons p2 (.cons p59 (.cons p72977 .nil))) (by decide +kernel)
private theorem p3961191791 : Nat.Prime 3961191791 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (23, 1), (17222573, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p17222573 .nil)))) (by decide +kernel)
private theorem p2557 : Nat.Prime 2557 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (71, 1)]) (.cons p2 (.cons p3 (.cons p71 .nil))) (by decide +kernel)
private theorem p3961191893 : Nat.Prime 3961191893 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (61, 1), (907, 1), (2557, 1)]) (.cons p2 (.cons p7 (.cons p61 (.cons p907 (.cons p2557 .nil))))) (by decide +kernel)
private theorem row15733 : Covered 15733 15734 :=
  one (certified_pair (j:=15733) (d:=51) p3961191791 p3961191893 (by decide +kernel))
private theorem p152372897 : Nat.Prime 152372897 :=
  certified_prime (a:=3) (f:=[(2, 5), (13, 1), (157, 1), (2333, 1)]) (.cons p2 (.cons p13 (.cons p157 (.cons p2333 .nil)))) (by decide +kernel)
private theorem p3961695323 : Nat.Prime 3961695323 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (152372897, 1)]) (.cons p2 (.cons p13 (.cons p152372897 .nil))) (by decide +kernel)
private theorem p2609 : Nat.Prime 2609 :=
  certified_prime (a:=3) (f:=[(2, 4), (163, 1)]) (.cons p2 (.cons p163 .nil)) (by decide +kernel)
private theorem p20873 : Nat.Prime 20873 :=
  certified_prime (a:=3) (f:=[(2, 3), (2609, 1)]) (.cons p2 (.cons p2609 .nil)) (by decide +kernel)
private theorem p3961695401 : Nat.Prime 3961695401 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 2), (13, 1), (73, 1), (20873, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p73 (.cons p20873 .nil))))) (by decide +kernel)
private theorem row15734 : Covered 15734 15735 :=
  one (certified_pair (j:=15734) (d:=39) p3961695323 p3961695401 (by decide +kernel))
private theorem p2129 : Nat.Prime 2129 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (19, 1)]) (.cons p2 (.cons p7 (.cons p19 .nil))) (by decide +kernel)
private theorem p4259 : Nat.Prime 4259 :=
  certified_prime (a:=2) (f:=[(2, 1), (2129, 1)]) (.cons p2 (.cons p2129 .nil)) (by decide +kernel)
private theorem p3962198809 : Nat.Prime 3962198809 :=
  certified_prime (a:=19) (f:=[(2, 3), (3, 3), (59, 1), (73, 1), (4259, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p73 (.cons p4259 .nil))))) (by decide +kernel)
private theorem p3499 : Nat.Prime 3499 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p53 .nil)))) (by decide +kernel)
private theorem p2834191 : Nat.Prime 2834191 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 4), (5, 1), (3499, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p3499 .nil)))) (by decide +kernel)
private theorem p3962199019 : Nat.Prime 3962199019 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (233, 1), (2834191, 1)]) (.cons p2 (.cons p3 (.cons p233 (.cons p2834191 .nil)))) (by decide +kernel)
private theorem row15735 : Covered 15735 15736 :=
  one (certified_pair (j:=15735) (d:=105) p3962198809 p3962199019 (by decide +kernel))
private theorem p17321 : Nat.Prime 17321 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (433, 1)]) (.cons p2 (.cons p5 (.cons p433 .nil))) (by decide +kernel)
private theorem p1558891 : Nat.Prime 1558891 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 2), (5, 1), (17321, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17321 .nil)))) (by decide +kernel)
private theorem p3962700923 : Nat.Prime 3962700923 :=
  certified_prime (a:=2) (f:=[(2, 1), (31, 1), (41, 1), (1558891, 1)]) (.cons p2 (.cons p31 (.cons p41 (.cons p1558891 .nil)))) (by decide +kernel)
private theorem p25919 : Nat.Prime 25919 :=
  certified_prime (a:=11) (f:=[(2, 1), (12959, 1)]) (.cons p2 (.cons p12959 .nil)) (by decide +kernel)
private theorem p3962704073 : Nat.Prime 3962704073 :=
  certified_prime (a:=3) (f:=[(2, 3), (29, 1), (659, 1), (25919, 1)]) (.cons p2 (.cons p29 (.cons p659 (.cons p25919 .nil)))) (by decide +kernel)
private theorem row15736 : Covered 15736 15737 :=
  one (certified_pair (j:=15736) (d:=1575) p3962700923 p3962704073 (by decide +kernel))
private theorem p192053 : Nat.Prime 192053 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (19, 3)]) (.cons p2 (.cons p7 (.cons p19 .nil))) (by decide +kernel)
private theorem p3963205709 : Nat.Prime 3963205709 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (11, 1), (67, 1), (192053, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p67 (.cons p192053 .nil))))) (by decide +kernel)
private theorem p16889 : Nat.Prime 16889 :=
  certified_prime (a:=3) (f:=[(2, 3), (2111, 1)]) (.cons p2 (.cons p2111 .nil)) (by decide +kernel)
private theorem p117331 : Nat.Prime 117331 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (3911, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p3911 .nil)))) (by decide +kernel)
private theorem p3963206519 : Nat.Prime 3963206519 :=
  certified_prime (a:=31) (f:=[(2, 1), (16889, 1), (117331, 1)]) (.cons p2 (.cons p16889 (.cons p117331 .nil))) (by decide +kernel)
private theorem row15737 : Covered 15737 15738 :=
  one (certified_pair (j:=15737) (d:=405) p3963205709 p3963206519 (by decide +kernel))
private theorem p7283 : Nat.Prime 7283 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (331, 1)]) (.cons p2 (.cons p11 (.cons p331 .nil))) (by decide +kernel)
private theorem p101963 : Nat.Prime 101963 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (7283, 1)]) (.cons p2 (.cons p7 (.cons p7283 .nil))) (by decide +kernel)
private theorem p3963709663 : Nat.Prime 3963709663 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (11, 1), (19, 1), (31, 1), (101963, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p19 (.cons p31 (.cons p101963 .nil)))))) (by decide +kernel)
private theorem p3963709861 : Nat.Prime 3963709861 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (11, 1), (103, 1), (199, 1), (293, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p103 (.cons p199 (.cons p293 .nil))))))) (by decide +kernel)
private theorem row15738 : Covered 15738 15739 :=
  one (certified_pair (j:=15738) (d:=99) p3963709663 p3963709861 (by decide +kernel))
private theorem p413111 : Nat.Prime 413111 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (109, 1), (379, 1)]) (.cons p2 (.cons p5 (.cons p109 (.cons p379 .nil)))) (by decide +kernel)
private theorem p3964213157 : Nat.Prime 3964213157 :=
  certified_prime (a:=2) (f:=[(2, 2), (2399, 1), (413111, 1)]) (.cons p2 (.cons p2399 (.cons p413111 .nil))) (by decide +kernel)
private theorem p669857 : Nat.Prime 669857 :=
  certified_prime (a:=3) (f:=[(2, 5), (11, 2), (173, 1)]) (.cons p2 (.cons p11 (.cons p173 .nil))) (by decide +kernel)
private theorem p3964213727 : Nat.Prime 3964213727 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (269, 1), (669857, 1)]) (.cons p2 (.cons p11 (.cons p269 (.cons p669857 .nil)))) (by decide +kernel)
private theorem row15739 : Covered 15739 15740 :=
  one (certified_pair (j:=15739) (d:=285) p3964213157 p3964213727 (by decide +kernel))
private theorem p528911 : Nat.Prime 528911 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (227, 1), (233, 1)]) (.cons p2 (.cons p5 (.cons p227 (.cons p233 .nil)))) (by decide +kernel)
private theorem p3964716857 : Nat.Prime 3964716857 :=
  certified_prime (a:=3) (f:=[(2, 3), (937, 1), (528911, 1)]) (.cons p2 (.cons p937 (.cons p528911 .nil))) (by decide +kernel)
private theorem p6857 : Nat.Prime 6857 :=
  certified_prime (a:=3) (f:=[(2, 3), (857, 1)]) (.cons p2 (.cons p857 .nil)) (by decide +kernel)
private theorem p79294349 : Nat.Prime 79294349 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (59, 1), (6857, 1)]) (.cons p2 (.cons p7 (.cons p59 (.cons p6857 .nil)))) (by decide +kernel)
private theorem p3964717451 : Nat.Prime 3964717451 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (79294349, 1)]) (.cons p2 (.cons p5 (.cons p79294349 .nil))) (by decide +kernel)
private theorem row15740 : Covered 15740 15741 :=
  one (certified_pair (j:=15740) (d:=297) p3964716857 p3964717451 (by decide +kernel))
private theorem p4019 : Nat.Prime 4019 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (41, 1)]) (.cons p2 (.cons p7 (.cons p41 .nil))) (by decide +kernel)
private theorem p8039 : Nat.Prime 8039 :=
  certified_prime (a:=11) (f:=[(2, 1), (4019, 1)]) (.cons p2 (.cons p4019 .nil)) (by decide +kernel)
private theorem p3965220673 : Nat.Prime 3965220673 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1), (7, 1), (367, 1), (8039, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p367 (.cons p8039 .nil))))) (by decide +kernel)
private theorem p30497 : Nat.Prime 30497 :=
  certified_prime (a:=3) (f:=[(2, 5), (953, 1)]) (.cons p2 (.cons p953 .nil)) (by decide +kernel)
private theorem p3354671 : Nat.Prime 3354671 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (11, 1), (30497, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p30497 .nil)))) (by decide +kernel)
private theorem p3965221123 : Nat.Prime 3965221123 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (197, 1), (3354671, 1)]) (.cons p2 (.cons p3 (.cons p197 (.cons p3354671 .nil)))) (by decide +kernel)
private theorem row15741 : Covered 15741 15742 :=
  one (certified_pair (j:=15741) (d:=225) p3965220673 p3965221123 (by decide +kernel))
private theorem p1831 : Nat.Prime 1831 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p61 .nil)))) (by decide +kernel)
private theorem p18311 : Nat.Prime 18311 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (1831, 1)]) (.cons p2 (.cons p5 (.cons p1831 .nil))) (by decide +kernel)
private theorem p3515713 : Nat.Prime 3515713 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1), (18311, 1)]) (.cons p2 (.cons p3 (.cons p18311 .nil))) (by decide +kernel)
private theorem p42188557 : Nat.Prime 42188557 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (3515713, 1)]) (.cons p2 (.cons p3 (.cons p3515713 .nil))) (by decide +kernel)
private theorem p3965724359 : Nat.Prime 3965724359 :=
  certified_prime (a:=7) (f:=[(2, 1), (47, 1), (42188557, 1)]) (.cons p2 (.cons p47 (.cons p42188557 .nil))) (by decide +kernel)
private theorem p12710657 : Nat.Prime 12710657 :=
  certified_prime (a:=3) (f:=[(2, 8), (7, 1), (41, 1), (173, 1)]) (.cons p2 (.cons p7 (.cons p41 (.cons p173 .nil)))) (by decide +kernel)
private theorem p991431247 : Nat.Prime 991431247 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (13, 1), (12710657, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p12710657 .nil)))) (by decide +kernel)
private theorem p3965724989 : Nat.Prime 3965724989 :=
  certified_prime (a:=2) (f:=[(2, 2), (991431247, 1)]) (.cons p2 (.cons p991431247 .nil)) (by decide +kernel)
private theorem row15742 : Covered 15742 15743 :=
  one (certified_pair (j:=15742) (d:=315) p3965724359 p3965724989 (by decide +kernel))
private theorem p3023 : Nat.Prime 3023 :=
  certified_prime (a:=5) (f:=[(2, 1), (1511, 1)]) (.cons p2 (.cons p1511 .nil)) (by decide +kernel)
private theorem p6047 : Nat.Prime 6047 :=
  certified_prime (a:=5) (f:=[(2, 1), (3023, 1)]) (.cons p2 (.cons p3023 .nil)) (by decide +kernel)
private theorem p1983113651 : Nat.Prime 1983113651 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (7, 1), (937, 1), (6047, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p937 (.cons p6047 .nil))))) (by decide +kernel)
private theorem p3966227303 : Nat.Prime 3966227303 :=
  certified_prime (a:=5) (f:=[(2, 1), (1983113651, 1)]) (.cons p2 (.cons p1983113651 .nil)) (by decide +kernel)
private theorem p23339 : Nat.Prime 23339 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (1667, 1)]) (.cons p2 (.cons p7 (.cons p1667 .nil))) (by decide +kernel)
private theorem p3966229661 : Nat.Prime 3966229661 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (29, 1), (293, 1), (23339, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p293 (.cons p23339 .nil))))) (by decide +kernel)
private theorem row15743 : Covered 15743 15744 :=
  one (certified_pair (j:=15743) (d:=1179) p3966227303 p3966229661 (by decide +kernel))
private theorem p2963 : Nat.Prime 2963 :=
  certified_prime (a:=2) (f:=[(2, 1), (1481, 1)]) (.cons p2 (.cons p1481 .nil)) (by decide +kernel)
private theorem p5927 : Nat.Prime 5927 :=
  certified_prime (a:=5) (f:=[(2, 1), (2963, 1)]) (.cons p2 (.cons p2963 .nil)) (by decide +kernel)
private theorem p865343 : Nat.Prime 865343 :=
  certified_prime (a:=5) (f:=[(2, 1), (73, 1), (5927, 1)]) (.cons p2 (.cons p73 (.cons p5927 .nil))) (by decide +kernel)
private theorem p3966732313 : Nat.Prime 3966732313 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (191, 1), (865343, 1)]) (.cons p2 (.cons p3 (.cons p191 (.cons p865343 .nil)))) (by decide +kernel)
private theorem p1277 : Nat.Prime 1277 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (29, 1)]) (.cons p2 (.cons p11 (.cons p29 .nil))) (by decide +kernel)
private theorem p9413 : Nat.Prime 9413 :=
  certified_prime (a:=3) (f:=[(2, 2), (13, 1), (181, 1)]) (.cons p2 (.cons p13 (.cons p181 .nil))) (by decide +kernel)
private theorem p3966732331 : Nat.Prime 3966732331 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (1277, 1), (9413, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p1277 (.cons p9413 .nil)))))) (by decide +kernel)
private theorem row15744 : Covered 15744 15745 :=
  one (certified_pair (j:=15744) (d:=9) p3966732313 p3966732331 (by decide +kernel))
private theorem p3967236179 : Nat.Prime 3967236179 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (41, 1), (1049, 1), (2713, 1)]) (.cons p2 (.cons p17 (.cons p41 (.cons p1049 (.cons p2713 .nil))))) (by decide +kernel)
private theorem p70381 : Nat.Prime 70381 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 2), (5, 1), (17, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p23 .nil))))) (by decide +kernel)
private theorem p3967236209 : Nat.Prime 3967236209 :=
  certified_prime (a:=6) (f:=[(2, 4), (13, 1), (271, 1), (70381, 1)]) (.cons p2 (.cons p13 (.cons p271 (.cons p70381 .nil)))) (by decide +kernel)
private theorem row15745 : Covered 15745 15746 :=
  one (certified_pair (j:=15745) (d:=15) p3967236179 p3967236209 (by decide +kernel))
private theorem p3967739753 : Nat.Prime 3967739753 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (19, 1), (23, 1), (101, 1), (661, 1)]) (.cons p2 (.cons p17 (.cons p19 (.cons p23 (.cons p101 (.cons p661 .nil)))))) (by decide +kernel)
private theorem p1461953 : Nat.Prime 1461953 :=
  certified_prime (a:=3) (f:=[(2, 6), (53, 1), (431, 1)]) (.cons p2 (.cons p53 (.cons p431 .nil))) (by decide +kernel)
private theorem p3967740443 : Nat.Prime 3967740443 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (59, 1), (1461953, 1)]) (.cons p2 (.cons p23 (.cons p59 (.cons p1461953 .nil)))) (by decide +kernel)
private theorem row15746 : Covered 15746 15747 :=
  one (certified_pair (j:=15746) (d:=345) p3967739753 p3967740443 (by decide +kernel))
private theorem p2362049 : Nat.Prime 2362049 :=
  certified_prime (a:=3) (f:=[(2, 6), (13, 1), (17, 1), (167, 1)]) (.cons p2 (.cons p13 (.cons p17 (.cons p167 .nil)))) (by decide +kernel)
private theorem p4724099 : Nat.Prime 4724099 :=
  certified_prime (a:=2) (f:=[(2, 1), (2362049, 1)]) (.cons p2 (.cons p2362049 .nil)) (by decide +kernel)
private theorem p9448199 : Nat.Prime 9448199 :=
  certified_prime (a:=13) (f:=[(2, 1), (4724099, 1)]) (.cons p2 (.cons p4724099 .nil)) (by decide +kernel)
private theorem p18896399 : Nat.Prime 18896399 :=
  certified_prime (a:=7) (f:=[(2, 1), (9448199, 1)]) (.cons p2 (.cons p9448199 .nil)) (by decide +kernel)
private theorem p3968243791 : Nat.Prime 3968243791 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (18896399, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p18896399 .nil))))) (by decide +kernel)
private theorem p66403 : Nat.Prime 66403 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (17, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p31 .nil))))) (by decide +kernel)
private theorem p3984181 : Nat.Prime 3984181 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (66403, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p66403 .nil)))) (by decide +kernel)
private theorem p3968244277 : Nat.Prime 3968244277 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (83, 1), (3984181, 1)]) (.cons p2 (.cons p3 (.cons p83 (.cons p3984181 .nil)))) (by decide +kernel)
private theorem row15747 : Covered 15747 15748 :=
  one (certified_pair (j:=15747) (d:=243) p3968243791 p3968244277 (by decide +kernel))
private theorem p79147 : Nat.Prime 79147 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (4397, 1)]) (.cons p2 (.cons p3 (.cons p4397 .nil))) (by decide +kernel)
private theorem p496093397 : Nat.Prime 496093397 :=
  certified_prime (a:=2) (f:=[(2, 2), (1567, 1), (79147, 1)]) (.cons p2 (.cons p1567 (.cons p79147 .nil))) (by decide +kernel)
private theorem p3968747177 : Nat.Prime 3968747177 :=
  certified_prime (a:=3) (f:=[(2, 3), (496093397, 1)]) (.cons p2 (.cons p496093397 .nil)) (by decide +kernel)
private theorem p3968748827 : Nat.Prime 3968748827 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 2), (103, 1), (569, 1), (691, 1)]) (.cons p2 (.cons p7 (.cons p103 (.cons p569 (.cons p691 .nil))))) (by decide +kernel)
private theorem row15748 : Covered 15748 15749 :=
  one (certified_pair (j:=15748) (d:=825) p3968747177 p3968748827 (by decide +kernel))
private theorem p11243 : Nat.Prime 11243 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (11, 1), (73, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p73 .nil)))) (by decide +kernel)
private theorem p176521 : Nat.Prime 176521 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 1), (1471, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1471 .nil)))) (by decide +kernel)
private theorem p3969251207 : Nat.Prime 3969251207 :=
  certified_prime (a:=5) (f:=[(2, 1), (11243, 1), (176521, 1)]) (.cons p2 (.cons p11243 (.cons p176521 .nil))) (by decide +kernel)
private theorem p14347 : Nat.Prime 14347 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (797, 1)]) (.cons p2 (.cons p3 (.cons p797 .nil))) (by decide +kernel)
private theorem p57389 : Nat.Prime 57389 :=
  certified_prime (a:=2) (f:=[(2, 2), (14347, 1)]) (.cons p2 (.cons p14347 .nil)) (by decide +kernel)
private theorem p3969252797 : Nat.Prime 3969252797 :=
  certified_prime (a:=2) (f:=[(2, 2), (17291, 1), (57389, 1)]) (.cons p2 (.cons p17291 (.cons p57389 .nil))) (by decide +kernel)
private theorem row15749 : Covered 15749 15750 :=
  one (certified_pair (j:=15749) (d:=795) p3969251207 p3969252797 (by decide +kernel))
private theorem p27697 : Nat.Prime 27697 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (577, 1)]) (.cons p2 (.cons p3 (.cons p577 .nil))) (by decide +kernel)
private theorem p3969755617 : Nat.Prime 3969755617 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (1493, 1), (27697, 1)]) (.cons p2 (.cons p3 (.cons p1493 (.cons p27697 .nil)))) (by decide +kernel)
private theorem p3969756451 : Nat.Prime 3969756451 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 2), (11, 1), (19, 1), (42209, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p19 (.cons p42209 .nil)))))) (by decide +kernel)
private theorem row15750 : Covered 15750 15751 :=
  one (certified_pair (j:=15750) (d:=417) p3969755617 p3969756451 (by decide +kernel))
private theorem p6833 : Nat.Prime 6833 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (61, 1)]) (.cons p2 (.cons p7 (.cons p61 .nil))) (by decide +kernel)
private theorem p3970259987 : Nat.Prime 3970259987 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 4), (11, 2), (6833, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p6833 .nil)))) (by decide +kernel)
private theorem p4363 : Nat.Prime 4363 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (727, 1)]) (.cons p2 (.cons p3 (.cons p727 .nil))) (by decide +kernel)
private theorem p9479 : Nat.Prime 9479 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (677, 1)]) (.cons p2 (.cons p7 (.cons p677 .nil))) (by decide +kernel)
private theorem p248141263 : Nat.Prime 248141263 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (4363, 1), (9479, 1)]) (.cons p2 (.cons p3 (.cons p4363 (.cons p9479 .nil)))) (by decide +kernel)
private theorem p3970260209 : Nat.Prime 3970260209 :=
  certified_prime (a:=3) (f:=[(2, 4), (248141263, 1)]) (.cons p2 (.cons p248141263 .nil)) (by decide +kernel)
private theorem row15751 : Covered 15751 15752 :=
  one (certified_pair (j:=15751) (d:=111) p3970259987 p3970260209 (by decide +kernel))
private theorem p3233521 : Nat.Prime 3233521 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 4), (5, 1), (499, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p499 .nil)))) (by decide +kernel)
private theorem p3970763789 : Nat.Prime 3970763789 :=
  certified_prime (a:=2) (f:=[(2, 2), (307, 1), (3233521, 1)]) (.cons p2 (.cons p307 (.cons p3233521 .nil))) (by decide +kernel)
private theorem p211571 : Nat.Prime 211571 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (21157, 1)]) (.cons p2 (.cons p5 (.cons p21157 .nil))) (by decide +kernel)
private theorem p58393597 : Nat.Prime 58393597 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (23, 1), (211571, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p211571 .nil)))) (by decide +kernel)
private theorem p1985382299 : Nat.Prime 1985382299 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (58393597, 1)]) (.cons p2 (.cons p17 (.cons p58393597 .nil))) (by decide +kernel)
private theorem p3970764599 : Nat.Prime 3970764599 :=
  certified_prime (a:=7) (f:=[(2, 1), (1985382299, 1)]) (.cons p2 (.cons p1985382299 .nil)) (by decide +kernel)
private theorem row15752 : Covered 15752 15753 :=
  one (certified_pair (j:=15752) (d:=405) p3970763789 p3970764599 (by decide +kernel))
private theorem p203279 : Nat.Prime 203279 :=
  certified_prime (a:=13) (f:=[(2, 1), (37, 1), (41, 1), (67, 1)]) (.cons p2 (.cons p37 (.cons p41 (.cons p67 .nil)))) (by decide +kernel)
private theorem p406559 : Nat.Prime 406559 :=
  certified_prime (a:=19) (f:=[(2, 1), (203279, 1)]) (.cons p2 (.cons p203279 .nil)) (by decide +kernel)
private theorem p3971268313 : Nat.Prime 3971268313 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (11, 1), (37, 1), (406559, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p37 (.cons p406559 .nil))))) (by decide +kernel)
private theorem p9283 : Nat.Prime 9283 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (13, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p17 .nil))))) (by decide +kernel)
private theorem p4270181 : Nat.Prime 4270181 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (23, 1), (9283, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p9283 .nil)))) (by decide +kernel)
private theorem p3971268331 : Nat.Prime 3971268331 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (31, 1), (4270181, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 (.cons p4270181 .nil))))) (by decide +kernel)
private theorem row15753 : Covered 15753 15754 :=
  one (certified_pair (j:=15753) (d:=9) p3971268313 p3971268331 (by decide +kernel))
private theorem p114599 : Nat.Prime 114599 :=
  certified_prime (a:=7) (f:=[(2, 1), (11, 1), (5209, 1)]) (.cons p2 (.cons p11 (.cons p5209 .nil))) (by decide +kernel)
private theorem p3971772143 : Nat.Prime 3971772143 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (31, 1), (43, 1), (114599, 1)]) (.cons p2 (.cons p13 (.cons p31 (.cons p43 (.cons p114599 .nil))))) (by decide +kernel)
private theorem p3559 : Nat.Prime 3559 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (593, 1)]) (.cons p2 (.cons p3 (.cons p593 .nil))) (by decide +kernel)
private theorem p55799 : Nat.Prime 55799 :=
  certified_prime (a:=7) (f:=[(2, 1), (23, 1), (1213, 1)]) (.cons p2 (.cons p23 (.cons p1213 .nil))) (by decide +kernel)
private theorem p3971772821 : Nat.Prime 3971772821 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (3559, 1), (55799, 1)]) (.cons p2 (.cons p5 (.cons p3559 (.cons p55799 .nil)))) (by decide +kernel)
private theorem row15754 : Covered 15754 15755 :=
  one (certified_pair (j:=15754) (d:=339) p3971772143 p3971772821 (by decide +kernel))
private theorem p3947 : Nat.Prime 3947 :=
  certified_prime (a:=2) (f:=[(2, 1), (1973, 1)]) (.cons p2 (.cons p1973 .nil)) (by decide +kernel)
private theorem p292079 : Nat.Prime 292079 :=
  certified_prime (a:=7) (f:=[(2, 1), (37, 1), (3947, 1)]) (.cons p2 (.cons p37 (.cons p3947 .nil))) (by decide +kernel)
private theorem p5841581 : Nat.Prime 5841581 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (292079, 1)]) (.cons p2 (.cons p5 (.cons p292079 .nil))) (by decide +kernel)
private theorem p3972275081 : Nat.Prime 3972275081 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (17, 1), (5841581, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p5841581 .nil)))) (by decide +kernel)
private theorem p16414373 : Nat.Prime 16414373 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (479, 1), (659, 1)]) (.cons p2 (.cons p13 (.cons p479 (.cons p659 .nil)))) (by decide +kernel)
private theorem p3972278267 : Nat.Prime 3972278267 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 2), (16414373, 1)]) (.cons p2 (.cons p11 (.cons p16414373 .nil))) (by decide +kernel)
private theorem row15755 : Covered 15755 15756 :=
  one (certified_pair (j:=15755) (d:=1593) p3972275081 p3972278267 (by decide +kernel))
private theorem p33179 : Nat.Prime 33179 :=
  certified_prime (a:=2) (f:=[(2, 1), (53, 1), (313, 1)]) (.cons p2 (.cons p53 (.cons p313 .nil))) (by decide +kernel)
private theorem p66359 : Nat.Prime 66359 :=
  certified_prime (a:=13) (f:=[(2, 1), (33179, 1)]) (.cons p2 (.cons p33179 .nil)) (by decide +kernel)
private theorem p662130103 : Nat.Prime 662130103 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1663, 1), (66359, 1)]) (.cons p2 (.cons p3 (.cons p1663 (.cons p66359 .nil)))) (by decide +kernel)
private theorem p3972780619 : Nat.Prime 3972780619 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (662130103, 1)]) (.cons p2 (.cons p3 (.cons p662130103 .nil))) (by decide +kernel)
private theorem p3972781177 : Nat.Prime 3972781177 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (7, 1), (13, 1), (311, 1), (5849, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p311 (.cons p5849 .nil)))))) (by decide +kernel)
private theorem row15756 : Covered 15756 15757 :=
  one (certified_pair (j:=15756) (d:=279) p3972780619 p3972781177 (by decide +kernel))
private theorem p27541 : Nat.Prime 27541 :=
  certified_prime (a:=19) (f:=[(2, 2), (3, 4), (5, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p36067 : Nat.Prime 36067 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (6011, 1)]) (.cons p2 (.cons p3 (.cons p6011 .nil))) (by decide +kernel)
private theorem p3973284989 : Nat.Prime 3973284989 :=
  certified_prime (a:=2) (f:=[(2, 2), (27541, 1), (36067, 1)]) (.cons p2 (.cons p27541 (.cons p36067 .nil))) (by decide +kernel)
private theorem p663763 : Nat.Prime 663763 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (89, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p89 (.cons p113 .nil))))) (by decide +kernel)
private theorem p3973285319 : Nat.Prime 3973285319 :=
  certified_prime (a:=11) (f:=[(2, 1), (41, 1), (73, 1), (663763, 1)]) (.cons p2 (.cons p41 (.cons p73 (.cons p663763 .nil)))) (by decide +kernel)
private theorem row15757 : Covered 15757 15758 :=
  one (certified_pair (j:=15757) (d:=165) p3973284989 p3973285319 (by decide +kernel))
private theorem p180626791 : Nat.Prime 180626791 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (29, 1), (191, 1), (1087, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p191 (.cons p1087 .nil)))))) (by decide +kernel)
private theorem p3973789403 : Nat.Prime 3973789403 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (180626791, 1)]) (.cons p2 (.cons p11 (.cons p180626791 .nil))) (by decide +kernel)
private theorem p21061 : Nat.Prime 21061 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 4), (5, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p3973789481 : Nat.Prime 3973789481 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (53, 1), (89, 1), (21061, 1)]) (.cons p2 (.cons p5 (.cons p53 (.cons p89 (.cons p21061 .nil))))) (by decide +kernel)
private theorem row15758 : Covered 15758 15759 :=
  one (certified_pair (j:=15758) (d:=39) p3973789403 p3973789481 (by decide +kernel))
private theorem p3607 : Nat.Prime 3607 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (601, 1)]) (.cons p2 (.cons p3 (.cons p601 .nil))) (by decide +kernel)
private theorem p3974293597 : Nat.Prime 3974293597 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (13, 1), (1009, 1), (3607, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p1009 (.cons p3607 .nil)))))) (by decide +kernel)
private theorem p3742273 : Nat.Prime 3742273 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 2), (73, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p73 (.cons p89 .nil)))) (by decide +kernel)
private theorem p3974293927 : Nat.Prime 3974293927 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (59, 1), (3742273, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p3742273 .nil)))) (by decide +kernel)
private theorem row15759 : Covered 15759 15760 :=
  one (certified_pair (j:=15759) (d:=165) p3974293597 p3974293927 (by decide +kernel))
private theorem p3329 : Nat.Prime 3329 :=
  certified_prime (a:=3) (f:=[(2, 8), (13, 1)]) (.cons p2 (.cons p13 .nil)) (by decide +kernel)
private theorem p6659 : Nat.Prime 6659 :=
  certified_prime (a:=2) (f:=[(2, 1), (3329, 1)]) (.cons p2 (.cons p3329 .nil)) (by decide +kernel)
private theorem p279679 : Nat.Prime 279679 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (7, 1), (6659, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p6659 .nil)))) (by decide +kernel)
private theorem p3974797949 : Nat.Prime 3974797949 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (17, 1), (19, 1), (279679, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p19 (.cons p279679 .nil))))) (by decide +kernel)
private theorem p18169 : Nat.Prime 18169 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (757, 1)]) (.cons p2 (.cons p3 (.cons p757 .nil))) (by decide +kernel)
private theorem p1598873 : Nat.Prime 1598873 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (18169, 1)]) (.cons p2 (.cons p11 (.cons p18169 .nil))) (by decide +kernel)
private theorem p3974798279 : Nat.Prime 3974798279 :=
  certified_prime (a:=7) (f:=[(2, 1), (11, 1), (113, 1), (1598873, 1)]) (.cons p2 (.cons p11 (.cons p113 (.cons p1598873 .nil)))) (by decide +kernel)
private theorem row15760 : Covered 15760 15761 :=
  one (certified_pair (j:=15760) (d:=165) p3974797949 p3974798279 (by decide +kernel))
private theorem p7193 : Nat.Prime 7193 :=
  certified_prime (a:=3) (f:=[(2, 3), (29, 1), (31, 1)]) (.cons p2 (.cons p29 (.cons p31 .nil))) (by decide +kernel)
private theorem p14387 : Nat.Prime 14387 :=
  certified_prime (a:=2) (f:=[(2, 1), (7193, 1)]) (.cons p2 (.cons p7193 .nil)) (by decide +kernel)
private theorem p2503339 : Nat.Prime 2503339 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (29, 1), (14387, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p14387 .nil)))) (by decide +kernel)
private theorem p3975302333 : Nat.Prime 3975302333 :=
  certified_prime (a:=2) (f:=[(2, 2), (397, 1), (2503339, 1)]) (.cons p2 (.cons p397 (.cons p2503339 .nil))) (by decide +kernel)
private theorem p74887 : Nat.Prime 74887 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (1783, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1783 .nil)))) (by decide +kernel)
private theorem p3444803 : Nat.Prime 3444803 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (74887, 1)]) (.cons p2 (.cons p23 (.cons p74887 .nil))) (by decide +kernel)
private theorem p3975302663 : Nat.Prime 3975302663 :=
  certified_prime (a:=5) (f:=[(2, 1), (577, 1), (3444803, 1)]) (.cons p2 (.cons p577 (.cons p3444803 .nil))) (by decide +kernel)
private theorem row15761 : Covered 15761 15762 :=
  one (certified_pair (j:=15761) (d:=165) p3975302333 p3975302663 (by decide +kernel))
private theorem p3975806491 : Nat.Prime 3975806491 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 1), (5, 1), (17, 1), (41, 1), (107, 1), (1777, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p41 (.cons p107 (.cons p1777 .nil))))))) (by decide +kernel)
private theorem p2472517 : Nat.Prime 2472517 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (173, 1), (397, 1)]) (.cons p2 (.cons p3 (.cons p173 (.cons p397 .nil)))) (by decide +kernel)
private theorem p3975807337 : Nat.Prime 3975807337 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (67, 1), (2472517, 1)]) (.cons p2 (.cons p3 (.cons p67 (.cons p2472517 .nil)))) (by decide +kernel)
private theorem row15762 : Covered 15762 15763 :=
  one (certified_pair (j:=15762) (d:=423) p3975806491 p3975807337 (by decide +kernel))
private theorem p2459 : Nat.Prime 2459 :=
  certified_prime (a:=2) (f:=[(2, 1), (1229, 1)]) (.cons p2 (.cons p1229 .nil)) (by decide +kernel)
private theorem p3976311197 : Nat.Prime 3976311197 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 2), (13, 1), (257, 1), (2459, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p257 (.cons p2459 .nil))))) (by decide +kernel)
private theorem p5087 : Nat.Prime 5087 :=
  certified_prime (a:=5) (f:=[(2, 1), (2543, 1)]) (.cons p2 (.cons p2543 .nil)) (by decide +kernel)
private theorem p559571 : Nat.Prime 559571 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (5087, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p5087 .nil)))) (by decide +kernel)
private theorem p3976311527 : Nat.Prime 3976311527 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (17, 1), (19, 1), (559571, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p19 (.cons p559571 .nil))))) (by decide +kernel)
private theorem row15763 : Covered 15763 15764 :=
  one (certified_pair (j:=15763) (d:=165) p3976311197 p3976311527 (by decide +kernel))
private theorem p3259 : Nat.Prime 3259 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (181, 1)]) (.cons p2 (.cons p3 (.cons p181 .nil))) (by decide +kernel)
private theorem p2907029 : Nat.Prime 2907029 :=
  certified_prime (a:=2) (f:=[(2, 2), (223, 1), (3259, 1)]) (.cons p2 (.cons p223 (.cons p3259 .nil))) (by decide +kernel)
private theorem p994203919 : Nat.Prime 994203919 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (19, 1), (2907029, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p2907029 .nil)))) (by decide +kernel)
private theorem p3976815677 : Nat.Prime 3976815677 :=
  certified_prime (a:=2) (f:=[(2, 2), (994203919, 1)]) (.cons p2 (.cons p994203919 .nil)) (by decide +kernel)
private theorem p17596531 : Nat.Prime 17596531 :=
  certified_prime (a:=15) (f:=[(2, 1), (3, 2), (5, 1), (7, 1), (17, 1), (31, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p17 (.cons p31 (.cons p53 .nil))))))) (by decide +kernel)
private theorem p3976816007 : Nat.Prime 3976816007 :=
  certified_prime (a:=5) (f:=[(2, 1), (113, 1), (17596531, 1)]) (.cons p2 (.cons p113 (.cons p17596531 .nil))) (by decide +kernel)
private theorem row15764 : Covered 15764 15765 :=
  one (certified_pair (j:=15764) (d:=165) p3976815677 p3976816007 (by decide +kernel))
private theorem p24049 : Nat.Prime 24049 :=
  certified_prime (a:=19) (f:=[(2, 4), (3, 2), (167, 1)]) (.cons p2 (.cons p3 (.cons p167 .nil))) (by decide +kernel)
private theorem p3977319817 : Nat.Prime 3977319817 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (2297, 1), (24049, 1)]) (.cons p2 (.cons p3 (.cons p2297 (.cons p24049 .nil)))) (by decide +kernel)
private theorem p4909 : Nat.Prime 4909 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (409, 1)]) (.cons p2 (.cons p3 (.cons p409 .nil))) (by decide +kernel)
private theorem p3977320891 : Nat.Prime 3977320891 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (113, 1), (239, 1), (4909, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p113 (.cons p239 (.cons p4909 .nil)))))) (by decide +kernel)
private theorem row15765 : Covered 15765 15766 :=
  one (certified_pair (j:=15765) (d:=537) p3977319817 p3977320891 (by decide +kernel))
private theorem p3977824853 : Nat.Prime 3977824853 :=
  certified_prime (a:=2) (f:=[(2, 2), (431, 1), (1093, 1), (2111, 1)]) (.cons p2 (.cons p431 (.cons p1093 (.cons p2111 .nil)))) (by decide +kernel)
private theorem p33521 : Nat.Prime 33521 :=
  certified_prime (a:=6) (f:=[(2, 4), (5, 1), (419, 1)]) (.cons p2 (.cons p5 (.cons p419 .nil))) (by decide +kernel)
private theorem p67043 : Nat.Prime 67043 :=
  certified_prime (a:=2) (f:=[(2, 1), (33521, 1)]) (.cons p2 (.cons p33521 .nil)) (by decide +kernel)
private theorem p134087 : Nat.Prime 134087 :=
  certified_prime (a:=5) (f:=[(2, 1), (67043, 1)]) (.cons p2 (.cons p67043 .nil)) (by decide +kernel)
private theorem p3977824943 : Nat.Prime 3977824943 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (13, 1), (163, 1), (134087, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p163 (.cons p134087 .nil))))) (by decide +kernel)
private theorem row15766 : Covered 15766 15767 :=
  one (certified_pair (j:=15766) (d:=45) p3977824853 p3977824943 (by decide +kernel))
private theorem p157271 : Nat.Prime 157271 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (15727, 1)]) (.cons p2 (.cons p5 (.cons p15727 .nil))) (by decide +kernel)
private theorem p1887253 : Nat.Prime 1887253 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (157271, 1)]) (.cons p2 (.cons p3 (.cons p157271 .nil))) (by decide +kernel)
private theorem p64166603 : Nat.Prime 64166603 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (1887253, 1)]) (.cons p2 (.cons p17 (.cons p1887253 .nil))) (by decide +kernel)
private theorem p3978329387 : Nat.Prime 3978329387 :=
  certified_prime (a:=2) (f:=[(2, 1), (31, 1), (64166603, 1)]) (.cons p2 (.cons p31 (.cons p64166603 .nil))) (by decide +kernel)
private theorem p72019 : Nat.Prime 72019 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (4001, 1)]) (.cons p2 (.cons p3 (.cons p4001 .nil))) (by decide +kernel)
private theorem p3978329561 : Nat.Prime 3978329561 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (1381, 1), (72019, 1)]) (.cons p2 (.cons p5 (.cons p1381 (.cons p72019 .nil)))) (by decide +kernel)
private theorem row15767 : Covered 15767 15768 :=
  one (certified_pair (j:=15767) (d:=87) p3978329387 p3978329561 (by decide +kernel))
private theorem p14057 : Nat.Prime 14057 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (251, 1)]) (.cons p2 (.cons p7 (.cons p251 .nil))) (by decide +kernel)
private theorem p3978833851 : Nat.Prime 3978833851 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 2), (17, 1), (37, 1), (14057, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p37 (.cons p14057 .nil)))))) (by decide +kernel)
private theorem p10453 : Nat.Prime 10453 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (13, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p67 .nil)))) (by decide +kernel)
private theorem p1358891 : Nat.Prime 1358891 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (13, 1), (10453, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p10453 .nil)))) (by decide +kernel)
private theorem p2717783 : Nat.Prime 2717783 :=
  certified_prime (a:=5) (f:=[(2, 1), (1358891, 1)]) (.cons p2 (.cons p1358891 .nil)) (by decide +kernel)
private theorem p3978834313 : Nat.Prime 3978834313 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (61, 1), (2717783, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p2717783 .nil)))) (by decide +kernel)
private theorem row15768 : Covered 15768 15769 :=
  one (certified_pair (j:=15768) (d:=231) p3978833851 p3978834313 (by decide +kernel))
private theorem p182639 : Nat.Prime 182639 :=
  certified_prime (a:=7) (f:=[(2, 1), (53, 1), (1723, 1)]) (.cons p2 (.cons p53 (.cons p1723 .nil))) (by decide +kernel)
private theorem p3979338533 : Nat.Prime 3979338533 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (419, 1), (182639, 1)]) (.cons p2 (.cons p13 (.cons p419 (.cons p182639 .nil)))) (by decide +kernel)
private theorem p20943889 : Nat.Prime 20943889 :=
  certified_prime (a:=23) (f:=[(2, 4), (3, 1), (7, 1), (83, 1), (751, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p83 (.cons p751 .nil))))) (by decide +kernel)
private theorem p3979338911 : Nat.Prime 3979338911 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (19, 1), (20943889, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p20943889 .nil)))) (by decide +kernel)
private theorem row15769 : Covered 15769 15770 :=
  one (certified_pair (j:=15769) (d:=189) p3979338533 p3979338911 (by decide +kernel))
private theorem p2591 : Nat.Prime 2591 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (37, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p37 .nil)))) (by decide +kernel)
private theorem p768013 : Nat.Prime 768013 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (41, 1), (223, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p41 (.cons p223 .nil))))) (by decide +kernel)
private theorem p3979843367 : Nat.Prime 3979843367 :=
  certified_prime (a:=5) (f:=[(2, 1), (2591, 1), (768013, 1)]) (.cons p2 (.cons p2591 (.cons p768013 .nil))) (by decide +kernel)
private theorem p3979843421 : Nat.Prime 3979843421 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (29, 1), (367, 1), (2671, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p29 (.cons p367 (.cons p2671 .nil)))))) (by decide +kernel)
private theorem row15770 : Covered 15770 15771 :=
  one (certified_pair (j:=15770) (d:=27) p3979843367 p3979843421 (by decide +kernel))
private theorem p577867 : Nat.Prime 577867 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (19, 1), (37, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p37 (.cons p137 .nil))))) (by decide +kernel)
private theorem p3980347897 : Nat.Prime 3980347897 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (7, 1), (41, 1), (577867, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p41 (.cons p577867 .nil))))) (by decide +kernel)
private theorem p974143 : Nat.Prime 974143 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (13, 1), (23, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p23 (.cons p181 .nil))))) (by decide +kernel)
private theorem p3980348299 : Nat.Prime 3980348299 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (227, 1), (974143, 1)]) (.cons p2 (.cons p3 (.cons p227 (.cons p974143 .nil)))) (by decide +kernel)
private theorem row15771 : Covered 15771 15772 :=
  one (certified_pair (j:=15771) (d:=201) p3980347897 p3980348299 (by decide +kernel))
private theorem p3980852261 : Nat.Prime 3980852261 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (11, 1), (17, 1), (19, 1), (53, 1), (151, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p17 (.cons p19 (.cons p53 (.cons p151 .nil)))))))) (by decide +kernel)
private theorem p64207313 : Nat.Prime 64207313 :=
  certified_prime (a:=3) (f:=[(2, 4), (13, 1), (41, 1), (7529, 1)]) (.cons p2 (.cons p13 (.cons p41 (.cons p7529 .nil)))) (by decide +kernel)
private theorem p3980853407 : Nat.Prime 3980853407 :=
  certified_prime (a:=5) (f:=[(2, 1), (31, 1), (64207313, 1)]) (.cons p2 (.cons p31 (.cons p64207313 .nil))) (by decide +kernel)
private theorem row15772 : Covered 15772 15773 :=
  one (certified_pair (j:=15772) (d:=573) p3980852261 p3980853407 (by decide +kernel))
private theorem p619763 : Nat.Prime 619763 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 2), (13, 1), (197, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p197 .nil)))) (by decide +kernel)
private theorem p90485399 : Nat.Prime 90485399 :=
  certified_prime (a:=7) (f:=[(2, 1), (73, 1), (619763, 1)]) (.cons p2 (.cons p73 (.cons p619763 .nil))) (by decide +kernel)
private theorem p3981357557 : Nat.Prime 3981357557 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (90485399, 1)]) (.cons p2 (.cons p11 (.cons p90485399 .nil))) (by decide +kernel)
private theorem p10601 : Nat.Prime 10601 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (53, 1)]) (.cons p2 (.cons p5 (.cons p53 .nil))) (by decide +kernel)
private theorem p1081303 : Nat.Prime 1081303 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (10601, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p10601 .nil)))) (by decide +kernel)
private theorem p3981357647 : Nat.Prime 3981357647 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (263, 1), (1081303, 1)]) (.cons p2 (.cons p7 (.cons p263 (.cons p1081303 .nil)))) (by decide +kernel)
private theorem row15773 : Covered 15773 15774 :=
  one (certified_pair (j:=15773) (d:=45) p3981357557 p3981357647 (by decide +kernel))
private theorem p701 : Nat.Prime 701 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (7, 1)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p663643711 : Nat.Prime 663643711 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 2), (5, 1), (67, 1), (157, 1), (701, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p67 (.cons p157 (.cons p701 .nil)))))) (by decide +kernel)
private theorem p3981862267 : Nat.Prime 3981862267 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (663643711, 1)]) (.cons p2 (.cons p3 (.cons p663643711 .nil))) (by decide +kernel)
private theorem p4879733 : Nat.Prime 4879733 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (13, 1), (19, 1), (449, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p19 (.cons p449 .nil))))) (by decide +kernel)
private theorem p9759467 : Nat.Prime 9759467 :=
  certified_prime (a:=2) (f:=[(2, 1), (4879733, 1)]) (.cons p2 (.cons p4879733 .nil)) (by decide +kernel)
private theorem p3981862537 : Nat.Prime 3981862537 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (17, 1), (9759467, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p9759467 .nil)))) (by decide +kernel)
private theorem row15774 : Covered 15774 15775 :=
  one (certified_pair (j:=15774) (d:=135) p3981862267 p3981862537 (by decide +kernel))
private theorem p485063 : Nat.Prime 485063 :=
  certified_prime (a:=5) (f:=[(2, 1), (283, 1), (857, 1)]) (.cons p2 (.cons p283 (.cons p857 .nil))) (by decide +kernel)
private theorem p3982367231 : Nat.Prime 3982367231 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (821, 1), (485063, 1)]) (.cons p2 (.cons p5 (.cons p821 (.cons p485063 .nil)))) (by decide +kernel)
private theorem p3982367237 : Nat.Prime 3982367237 :=
  certified_prime (a:=2) (f:=[(2, 2), (139, 2), (227, 2)]) (.cons p2 (.cons p139 (.cons p227 .nil))) (by decide +kernel)
private theorem row15775 : Covered 15775 15776 :=
  one (certified_pair (j:=15775) (d:=3) p3982367231 p3982367237 (by decide +kernel))
private theorem p1541359 : Nat.Prime 1541359 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (7, 1), (13, 1), (941, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p941 .nil))))) (by decide +kernel)
private theorem p3982871657 : Nat.Prime 3982871657 :=
  certified_prime (a:=5) (f:=[(2, 3), (17, 1), (19, 1), (1541359, 1)]) (.cons p2 (.cons p17 (.cons p19 (.cons p1541359 .nil)))) (by decide +kernel)
private theorem p8772847 : Nat.Prime 8772847 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (67, 1), (139, 1), (157, 1)]) (.cons p2 (.cons p3 (.cons p67 (.cons p139 (.cons p157 .nil))))) (by decide +kernel)
private theorem p3982872539 : Nat.Prime 3982872539 :=
  certified_prime (a:=2) (f:=[(2, 1), (227, 1), (8772847, 1)]) (.cons p2 (.cons p227 (.cons p8772847 .nil))) (by decide +kernel)
private theorem row15776 : Covered 15776 15777 :=
  one (certified_pair (j:=15776) (d:=441) p3982871657 p3982872539 (by decide +kernel))
private theorem p3983376937 : Nat.Prime 3983376937 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (7, 1), (11, 1), (769, 1), (2803, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p769 (.cons p2803 .nil)))))) (by decide +kernel)
private theorem p2377 : Nat.Prime 2377 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p8851949 : Nat.Prime 8851949 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 2), (19, 1), (2377, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p2377 .nil)))) (by decide +kernel)
private theorem p3983377051 : Nat.Prime 3983377051 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 2), (8851949, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p8851949 .nil)))) (by decide +kernel)
private theorem row15777 : Covered 15777 15778 :=
  one (certified_pair (j:=15777) (d:=57) p3983376937 p3983377051 (by decide +kernel))
private theorem p101879 : Nat.Prime 101879 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (19, 1), (383, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p383 .nil)))) (by decide +kernel)
private theorem p815033 : Nat.Prime 815033 :=
  certified_prime (a:=3) (f:=[(2, 3), (101879, 1)]) (.cons p2 (.cons p101879 .nil)) (by decide +kernel)
private theorem p21190859 : Nat.Prime 21190859 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (815033, 1)]) (.cons p2 (.cons p13 (.cons p815033 .nil))) (by decide +kernel)
private theorem p3983881493 : Nat.Prime 3983881493 :=
  certified_prime (a:=2) (f:=[(2, 2), (47, 1), (21190859, 1)]) (.cons p2 (.cons p47 (.cons p21190859 .nil))) (by decide +kernel)
private theorem p11382521 : Nat.Prime 11382521 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (17, 1), (19, 1), (881, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p19 (.cons p881 .nil))))) (by decide +kernel)
private theorem p3983882351 : Nat.Prime 3983882351 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 2), (7, 1), (11382521, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11382521 .nil)))) (by decide +kernel)
private theorem row15778 : Covered 15778 15779 :=
  one (certified_pair (j:=15778) (d:=429) p3983881493 p3983882351 (by decide +kernel))
private theorem p15791 : Nat.Prime 15791 :=
  certified_prime (a:=29) (f:=[(2, 1), (5, 1), (1579, 1)]) (.cons p2 (.cons p5 (.cons p1579 .nil))) (by decide +kernel)
private theorem p996096281 : Nat.Prime 996096281 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (19, 1), (83, 1), (15791, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p83 (.cons p15791 .nil))))) (by decide +kernel)
private theorem p1992192563 : Nat.Prime 1992192563 :=
  certified_prime (a:=2) (f:=[(2, 1), (996096281, 1)]) (.cons p2 (.cons p996096281 .nil)) (by decide +kernel)
private theorem p3984385127 : Nat.Prime 3984385127 :=
  certified_prime (a:=5) (f:=[(2, 1), (1992192563, 1)]) (.cons p2 (.cons p1992192563 .nil)) (by decide +kernel)
private theorem p2870597 : Nat.Prime 2870597 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (107, 1), (353, 1)]) (.cons p2 (.cons p19 (.cons p107 (.cons p353 .nil)))) (by decide +kernel)
private theorem p3984388637 : Nat.Prime 3984388637 :=
  certified_prime (a:=2) (f:=[(2, 2), (347, 1), (2870597, 1)]) (.cons p2 (.cons p347 (.cons p2870597 .nil))) (by decide +kernel)
private theorem row15779 : Covered 15779 15780 :=
  one (certified_pair (j:=15779) (d:=1755) p3984385127 p3984388637 (by decide +kernel))
private theorem p3984891787 : Nat.Prime 3984891787 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (37, 1), (43, 1), (347, 1), (401, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p43 (.cons p347 (.cons p401 .nil)))))) (by decide +kernel)
private theorem p6691 : Nat.Prime 6691 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (223, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p223 .nil)))) (by decide +kernel)
private theorem p3984891961 : Nat.Prime 3984891961 :=
  certified_prime (a:=23) (f:=[(2, 3), (3, 1), (5, 1), (7, 1), (709, 1), (6691, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p709 (.cons p6691 .nil)))))) (by decide +kernel)
private theorem row15780 : Covered 15780 15781 :=
  one (certified_pair (j:=15780) (d:=87) p3984891787 p3984891961 (by decide +kernel))
private theorem p3985396769 : Nat.Prime 3985396769 :=
  certified_prime (a:=3) (f:=[(2, 5), (17, 1), (709, 1), (10333, 1)]) (.cons p2 (.cons p17 (.cons p709 (.cons p10333 .nil)))) (by decide +kernel)
private theorem p6661 : Nat.Prime 6661 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (5, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 .nil)))) (by decide +kernel)
private theorem p146543 : Nat.Prime 146543 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (6661, 1)]) (.cons p2 (.cons p11 (.cons p6661 .nil))) (by decide +kernel)
private theorem p293087 : Nat.Prime 293087 :=
  certified_prime (a:=5) (f:=[(2, 1), (146543, 1)]) (.cons p2 (.cons p146543 .nil)) (by decide +kernel)
private theorem p3985397027 : Nat.Prime 3985397027 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (523, 1), (293087, 1)]) (.cons p2 (.cons p13 (.cons p523 (.cons p293087 .nil)))) (by decide +kernel)
private theorem row15781 : Covered 15781 15782 :=
  one (certified_pair (j:=15781) (d:=129) p3985396769 p3985397027 (by decide +kernel))
private theorem p2156873 : Nat.Prime 2156873 :=
  certified_prime (a:=3) (f:=[(2, 3), (359, 1), (751, 1)]) (.cons p2 (.cons p359 (.cons p751 .nil))) (by decide +kernel)
private theorem p181177333 : Nat.Prime 181177333 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (2156873, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p2156873 .nil)))) (by decide +kernel)
private theorem p3985901327 : Nat.Prime 3985901327 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (181177333, 1)]) (.cons p2 (.cons p11 (.cons p181177333 .nil))) (by decide +kernel)
private theorem p65407 : Nat.Prime 65407 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (991, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p991 .nil)))) (by decide +kernel)
private theorem p3985902581 : Nat.Prime 3985902581 :=
  certified_prime (a:=10) (f:=[(2, 2), (5, 1), (11, 1), (277, 1), (65407, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p277 (.cons p65407 .nil))))) (by decide +kernel)
private theorem row15782 : Covered 15782 15783 :=
  one (certified_pair (j:=15782) (d:=627) p3985901327 p3985902581 (by decide +kernel))
private theorem p2857 : Nat.Prime 2857 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p8102453 : Nat.Prime 8102453 :=
  certified_prime (a:=2) (f:=[(2, 2), (709, 1), (2857, 1)]) (.cons p2 (.cons p709 (.cons p2857 .nil))) (by decide +kernel)
private theorem p3986406877 : Nat.Prime 3986406877 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (41, 1), (8102453, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p8102453 .nil)))) (by decide +kernel)
private theorem p1244197 : Nat.Prime 1244197 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 2), (17, 1), (19, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p19 (.cons p107 .nil))))) (by decide +kernel)
private theorem p221467067 : Nat.Prime 221467067 :=
  certified_prime (a:=2) (f:=[(2, 1), (89, 1), (1244197, 1)]) (.cons p2 (.cons p89 (.cons p1244197 .nil))) (by decide +kernel)
private theorem p3986407207 : Nat.Prime 3986407207 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (221467067, 1)]) (.cons p2 (.cons p3 (.cons p221467067 .nil))) (by decide +kernel)
private theorem row15783 : Covered 15783 15784 :=
  one (certified_pair (j:=15783) (d:=165) p3986406877 p3986407207 (by decide +kernel))
private theorem p43336001 : Nat.Prime 43336001 :=
  certified_prime (a:=6) (f:=[(2, 6), (5, 3), (5417, 1)]) (.cons p2 (.cons p5 (.cons p5417 .nil))) (by decide +kernel)
private theorem p3986912093 : Nat.Prime 3986912093 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 1), (43336001, 1)]) (.cons p2 (.cons p23 (.cons p43336001 .nil))) (by decide +kernel)
private theorem p10909 : Nat.Prime 10909 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (101, 1)]) (.cons p2 (.cons p3 (.cons p101 .nil))) (by decide +kernel)
private theorem p3986912231 : Nat.Prime 3986912231 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (23, 1), (227, 1), (10909, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p23 (.cons p227 (.cons p10909 .nil)))))) (by decide +kernel)
private theorem row15784 : Covered 15784 15785 :=
  one (certified_pair (j:=15784) (d:=69) p3986912093 p3986912231 (by decide +kernel))
private theorem p17609 : Nat.Prime 17609 :=
  certified_prime (a:=3) (f:=[(2, 3), (31, 1), (71, 1)]) (.cons p2 (.cons p31 (.cons p71 .nil))) (by decide +kernel)
private theorem p3987417179 : Nat.Prime 3987417179 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (59, 1), (101, 1), (17609, 1)]) (.cons p2 (.cons p19 (.cons p59 (.cons p101 (.cons p17609 .nil))))) (by decide +kernel)
private theorem p3095821 : Nat.Prime 3095821 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 5), (5, 1), (7, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 .nil))))) (by decide +kernel)
private theorem p3987417449 : Nat.Prime 3987417449 :=
  certified_prime (a:=6) (f:=[(2, 3), (7, 1), (23, 1), (3095821, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p3095821 .nil)))) (by decide +kernel)
private theorem row15785 : Covered 15785 15786 :=
  one (certified_pair (j:=15785) (d:=135) p3987417179 p3987417449 (by decide +kernel))
private theorem p1217 : Nat.Prime 1217 :=
  certified_prime (a:=3) (f:=[(2, 6), (19, 1)]) (.cons p2 (.cons p19 .nil)) (by decide +kernel)
private theorem p30341 : Nat.Prime 30341 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (37, 1), (41, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p41 .nil)))) (by decide +kernel)
private theorem p182047 : Nat.Prime 182047 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 1), (30341, 1)]) (.cons p2 (.cons p3 (.cons p30341 .nil))) (by decide +kernel)
private theorem p3987921583 : Nat.Prime 3987921583 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (1217, 1), (182047, 1)]) (.cons p2 (.cons p3 (.cons p1217 (.cons p182047 .nil)))) (by decide +kernel)
private theorem p1811 : Nat.Prime 1811 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (181, 1)]) (.cons p2 (.cons p5 (.cons p181 .nil))) (by decide +kernel)
private theorem p68819 : Nat.Prime 68819 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (1811, 1)]) (.cons p2 (.cons p19 (.cons p1811 .nil))) (by decide +kernel)
private theorem p3987923413 : Nat.Prime 3987923413 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (439, 1), (68819, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p439 (.cons p68819 .nil))))) (by decide +kernel)
private theorem row15786 : Covered 15786 15787 :=
  one (certified_pair (j:=15786) (d:=915) p3987921583 p3987923413 (by decide +kernel))
private theorem p3989 : Nat.Prime 3989 :=
  certified_prime (a:=2) (f:=[(2, 2), (997, 1)]) (.cons p2 (.cons p997 .nil)) (by decide +kernel)
private theorem p1970567 : Nat.Prime 1970567 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (19, 1), (3989, 1)]) (.cons p2 (.cons p13 (.cons p19 (.cons p3989 .nil)))) (by decide +kernel)
private theorem p3988427609 : Nat.Prime 3988427609 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (23, 1), (1970567, 1)]) (.cons p2 (.cons p11 (.cons p23 (.cons p1970567 .nil)))) (by decide +kernel)
private theorem p17183 : Nat.Prime 17183 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 2), (71, 1)]) (.cons p2 (.cons p11 (.cons p71 .nil))) (by decide +kernel)
private theorem p34367 : Nat.Prime 34367 :=
  certified_prime (a:=5) (f:=[(2, 1), (17183, 1)]) (.cons p2 (.cons p17183 .nil)) (by decide +kernel)
private theorem p58027 : Nat.Prime 58027 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (19, 1), (509, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p509 .nil)))) (by decide +kernel)
private theorem p3988427819 : Nat.Prime 3988427819 :=
  certified_prime (a:=2) (f:=[(2, 1), (34367, 1), (58027, 1)]) (.cons p2 (.cons p34367 (.cons p58027 .nil))) (by decide +kernel)
private theorem row15787 : Covered 15787 15788 :=
  one (certified_pair (j:=15787) (d:=105) p3988427609 p3988427819 (by decide +kernel))
private theorem p11396951 : Nat.Prime 11396951 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 2), (103, 1), (2213, 1)]) (.cons p2 (.cons p5 (.cons p103 (.cons p2213 .nil)))) (by decide +kernel)
private theorem p3988932851 : Nat.Prime 3988932851 :=
  certified_prime (a:=10) (f:=[(2, 1), (5, 2), (7, 1), (11396951, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11396951 .nil)))) (by decide +kernel)
private theorem p249308317 : Nat.Prime 249308317 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (23, 1), (211, 1), (1427, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p211 (.cons p1427 .nil))))) (by decide +kernel)
private theorem p3988933073 : Nat.Prime 3988933073 :=
  certified_prime (a:=3) (f:=[(2, 4), (249308317, 1)]) (.cons p2 (.cons p249308317 .nil)) (by decide +kernel)
private theorem row15788 : Covered 15788 15789 :=
  one (certified_pair (j:=15788) (d:=111) p3988932851 p3988933073 (by decide +kernel))
private theorem p6332441 : Nat.Prime 6332441 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (29, 1), (53, 1), (103, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p53 (.cons p103 .nil))))) (by decide +kernel)
private theorem p3989437831 : Nat.Prime 3989437831 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (7, 1), (6332441, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p6332441 .nil))))) (by decide +kernel)
private theorem p503717 : Nat.Prime 503717 :=
  certified_prime (a:=2) (f:=[(2, 2), (125929, 1)]) (.cons p2 (.cons p125929 .nil)) (by decide +kernel)
private theorem p332453221 : Nat.Prime 332453221 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (11, 1), (503717, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p503717 .nil))))) (by decide +kernel)
private theorem p3989438653 : Nat.Prime 3989438653 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (332453221, 1)]) (.cons p2 (.cons p3 (.cons p332453221 .nil))) (by decide +kernel)
private theorem row15789 : Covered 15789 15790 :=
  one (certified_pair (j:=15789) (d:=411) p3989437831 p3989438653 (by decide +kernel))
private theorem p8573 : Nat.Prime 8573 :=
  certified_prime (a:=2) (f:=[(2, 2), (2143, 1)]) (.cons p2 (.cons p2143 .nil)) (by decide +kernel)
private theorem p124685713 : Nat.Prime 124685713 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (101, 1), (8573, 1)]) (.cons p2 (.cons p3 (.cons p101 (.cons p8573 .nil)))) (by decide +kernel)
private theorem p1994971409 : Nat.Prime 1994971409 :=
  certified_prime (a:=3) (f:=[(2, 4), (124685713, 1)]) (.cons p2 (.cons p124685713 .nil)) (by decide +kernel)
private theorem p3989942819 : Nat.Prime 3989942819 :=
  certified_prime (a:=2) (f:=[(2, 1), (1994971409, 1)]) (.cons p2 (.cons p1994971409 .nil)) (by decide +kernel)
private theorem p11335069 : Nat.Prime 11335069 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (461, 1), (683, 1)]) (.cons p2 (.cons p3 (.cons p461 (.cons p683 .nil)))) (by decide +kernel)
private theorem p3989944289 : Nat.Prime 3989944289 :=
  certified_prime (a:=3) (f:=[(2, 5), (11, 1), (11335069, 1)]) (.cons p2 (.cons p11 (.cons p11335069 .nil))) (by decide +kernel)
private theorem row15790 : Covered 15790 15791 :=
  one (certified_pair (j:=15790) (d:=735) p3989942819 p3989944289 (by decide +kernel))
private theorem p31511 : Nat.Prime 31511 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (23, 1), (137, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p137 .nil)))) (by decide +kernel)
private theorem p189067 : Nat.Prime 189067 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (31511, 1)]) (.cons p2 (.cons p3 (.cons p31511 .nil))) (by decide +kernel)
private theorem p3990448103 : Nat.Prime 3990448103 :=
  certified_prime (a:=5) (f:=[(2, 1), (61, 1), (173, 1), (189067, 1)]) (.cons p2 (.cons p61 (.cons p173 (.cons p189067 .nil)))) (by decide +kernel)
private theorem p4375493 : Nat.Prime 4375493 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (277, 1), (359, 1)]) (.cons p2 (.cons p11 (.cons p277 (.cons p359 .nil)))) (by decide +kernel)
private theorem p52505917 : Nat.Prime 52505917 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (4375493, 1)]) (.cons p2 (.cons p3 (.cons p4375493 .nil))) (by decide +kernel)
private theorem p3990449693 : Nat.Prime 3990449693 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (52505917, 1)]) (.cons p2 (.cons p19 (.cons p52505917 .nil))) (by decide +kernel)
private theorem row15791 : Covered 15791 15792 :=
  one (certified_pair (j:=15791) (d:=795) p3990448103 p3990449693 (by decide +kernel))
private theorem p3389 : Nat.Prime 3389 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (11, 2)]) (.cons p2 (.cons p7 (.cons p11 .nil))) (by decide +kernel)
private theorem p133031807 : Nat.Prime 133031807 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (1033, 1), (3389, 1)]) (.cons p2 (.cons p19 (.cons p1033 (.cons p3389 .nil)))) (by decide +kernel)
private theorem p3990954211 : Nat.Prime 3990954211 :=
  certified_prime (a:=15) (f:=[(2, 1), (3, 1), (5, 1), (133031807, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p133031807 .nil)))) (by decide +kernel)
private theorem p41572441 : Nat.Prime 41572441 :=
  certified_prime (a:=46) (f:=[(2, 3), (3, 5), (5, 1), (7, 1), (13, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 (.cons p47 .nil)))))) (by decide +kernel)
private theorem p3990954337 : Nat.Prime 3990954337 :=
  certified_prime (a:=13) (f:=[(2, 5), (3, 1), (41572441, 1)]) (.cons p2 (.cons p3 (.cons p41572441 .nil))) (by decide +kernel)
private theorem row15792 : Covered 15792 15793 :=
  one (certified_pair (j:=15792) (d:=63) p3990954211 p3990954337 (by decide +kernel))
private theorem p2288681 : Nat.Prime 2288681 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (29, 1), (1973, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p1973 .nil)))) (by decide +kernel)
private theorem p498932459 : Nat.Prime 498932459 :=
  certified_prime (a:=2) (f:=[(2, 1), (109, 1), (2288681, 1)]) (.cons p2 (.cons p109 (.cons p2288681 .nil))) (by decide +kernel)
private theorem p3991459673 : Nat.Prime 3991459673 :=
  certified_prime (a:=3) (f:=[(2, 3), (498932459, 1)]) (.cons p2 (.cons p498932459 .nil)) (by decide +kernel)
private theorem p3797 : Nat.Prime 3797 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (73, 1)]) (.cons p2 (.cons p13 (.cons p73 .nil))) (by decide +kernel)
private theorem p75941 : Nat.Prime 75941 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (3797, 1)]) (.cons p2 (.cons p5 (.cons p3797 .nil))) (by decide +kernel)
private theorem p5467753 : Nat.Prime 5467753 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (75941, 1)]) (.cons p2 (.cons p3 (.cons p75941 .nil))) (by decide +kernel)
private theorem p3991459691 : Nat.Prime 3991459691 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (73, 1), (5467753, 1)]) (.cons p2 (.cons p5 (.cons p73 (.cons p5467753 .nil)))) (by decide +kernel)
private theorem row15793 : Covered 15793 15794 :=
  one (certified_pair (j:=15793) (d:=9) p3991459673 p3991459691 (by decide +kernel))
private theorem p41413 : Nat.Prime 41413 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (17, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p29 .nil))))) (by decide +kernel)
private theorem p48197 : Nat.Prime 48197 :=
  certified_prime (a:=2) (f:=[(2, 2), (12049, 1)]) (.cons p2 (.cons p12049 .nil)) (by decide +kernel)
private theorem p3991964723 : Nat.Prime 3991964723 :=
  certified_prime (a:=2) (f:=[(2, 1), (41413, 1), (48197, 1)]) (.cons p2 (.cons p41413 (.cons p48197 .nil))) (by decide +kernel)
private theorem p1348637 : Nat.Prime 1348637 :=
  certified_prime (a:=2) (f:=[(2, 2), (241, 1), (1399, 1)]) (.cons p2 (.cons p241 (.cons p1399 .nil))) (by decide +kernel)
private theorem p3991965521 : Nat.Prime 3991965521 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (37, 1), (1348637, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p1348637 .nil)))) (by decide +kernel)
private theorem row15794 : Covered 15794 15795 :=
  one (certified_pair (j:=15794) (d:=399) p3991964723 p3991965521 (by decide +kernel))
private theorem p51217 : Nat.Prime 51217 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (11, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p97 .nil)))) (by decide +kernel)
private theorem p1434077 : Nat.Prime 1434077 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (51217, 1)]) (.cons p2 (.cons p7 (.cons p51217 .nil))) (by decide +kernel)
private theorem p3992470369 : Nat.Prime 3992470369 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (29, 1), (1434077, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p1434077 .nil)))) (by decide +kernel)
private theorem p3371 : Nat.Prime 3371 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (337, 1)]) (.cons p2 (.cons p5 (.cons p337 .nil))) (by decide +kernel)
private theorem p3992470819 : Nat.Prime 3992470819 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (163, 1), (173, 1), (3371, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p163 (.cons p173 (.cons p3371 .nil)))))) (by decide +kernel)
private theorem row15795 : Covered 15795 15796 :=
  one (certified_pair (j:=15795) (d:=225) p3992470369 p3992470819 (by decide +kernel))
private theorem p13883 : Nat.Prime 13883 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (631, 1)]) (.cons p2 (.cons p11 (.cons p631 .nil))) (by decide +kernel)
private theorem p1332769 : Nat.Prime 1332769 :=
  certified_prime (a:=17) (f:=[(2, 5), (3, 1), (13883, 1)]) (.cons p2 (.cons p3 (.cons p13883 .nil))) (by decide +kernel)
private theorem p285212567 : Nat.Prime 285212567 :=
  certified_prime (a:=5) (f:=[(2, 1), (107, 1), (1332769, 1)]) (.cons p2 (.cons p107 (.cons p1332769 .nil))) (by decide +kernel)
private theorem p3992975939 : Nat.Prime 3992975939 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (285212567, 1)]) (.cons p2 (.cons p7 (.cons p285212567 .nil))) (by decide +kernel)
private theorem p32941 : Nat.Prime 32941 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (5, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p61 .nil)))) (by decide +kernel)
private theorem p3992976257 : Nat.Prime 3992976257 :=
  certified_prime (a:=3) (f:=[(2, 7), (947, 1), (32941, 1)]) (.cons p2 (.cons p947 (.cons p32941 .nil))) (by decide +kernel)
private theorem row15796 : Covered 15796 15797 :=
  one (certified_pair (j:=15796) (d:=159) p3992975939 p3992976257 (by decide +kernel))
private theorem p1747 : Nat.Prime 1747 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (97, 1)]) (.cons p2 (.cons p3 (.cons p97 .nil))) (by decide +kernel)
private theorem p7937 : Nat.Prime 7937 :=
  certified_prime (a:=3) (f:=[(2, 8), (31, 1)]) (.cons p2 (.cons p31 .nil)) (by decide +kernel)
private theorem p47623 : Nat.Prime 47623 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7937, 1)]) (.cons p2 (.cons p3 (.cons p7937 .nil))) (by decide +kernel)
private theorem p571477 : Nat.Prime 571477 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (47623, 1)]) (.cons p2 (.cons p3 (.cons p47623 .nil))) (by decide +kernel)
private theorem p3993481277 : Nat.Prime 3993481277 :=
  certified_prime (a:=2) (f:=[(2, 2), (1747, 1), (571477, 1)]) (.cons p2 (.cons p1747 (.cons p571477 .nil))) (by decide +kernel)
private theorem p58231 : Nat.Prime 58231 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (647, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p647 .nil)))) (by decide +kernel)
private theorem p399348199 : Nat.Prime 399348199 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (127, 1), (58231, 1)]) (.cons p2 (.cons p3 (.cons p127 (.cons p58231 .nil)))) (by decide +kernel)
private theorem p3993481991 : Nat.Prime 3993481991 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (399348199, 1)]) (.cons p2 (.cons p5 (.cons p399348199 .nil))) (by decide +kernel)
private theorem row15797 : Covered 15797 15798 :=
  one (certified_pair (j:=15797) (d:=357) p3993481277 p3993481991 (by decide +kernel))
private theorem p1979 : Nat.Prime 1979 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (43, 1)]) (.cons p2 (.cons p23 (.cons p43 .nil))) (by decide +kernel)
private theorem p16235717 : Nat.Prime 16235717 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (293, 1), (1979, 1)]) (.cons p2 (.cons p7 (.cons p293 (.cons p1979 .nil)))) (by decide +kernel)
private theorem p3993986383 : Nat.Prime 3993986383 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (41, 1), (16235717, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p16235717 .nil)))) (by decide +kernel)
private theorem p68767 : Nat.Prime 68767 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (73, 1), (157, 1)]) (.cons p2 (.cons p3 (.cons p73 (.cons p157 .nil)))) (by decide +kernel)
private theorem p6051497 : Nat.Prime 6051497 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (68767, 1)]) (.cons p2 (.cons p11 (.cons p68767 .nil))) (by decide +kernel)
private theorem p3993988021 : Nat.Prime 3993988021 :=
  certified_prime (a:=17) (f:=[(2, 2), (3, 1), (5, 1), (11, 1), (6051497, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p6051497 .nil))))) (by decide +kernel)
private theorem row15798 : Covered 15798 15799 :=
  one (certified_pair (j:=15798) (d:=819) p3993986383 p3993988021 (by decide +kernel))
private theorem p2459663 : Nat.Prime 2459663 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (73, 1), (991, 1)]) (.cons p2 (.cons p17 (.cons p73 (.cons p991 .nil)))) (by decide +kernel)
private theorem p285320909 : Nat.Prime 285320909 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (2459663, 1)]) (.cons p2 (.cons p29 (.cons p2459663 .nil))) (by decide +kernel)
private theorem p3994492727 : Nat.Prime 3994492727 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (285320909, 1)]) (.cons p2 (.cons p7 (.cons p285320909 .nil))) (by decide +kernel)
private theorem p169373 : Nat.Prime 169373 :=
  certified_prime (a:=5) (f:=[(2, 2), (7, 1), (23, 1), (263, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p263 .nil)))) (by decide +kernel)
private theorem p90783929 : Nat.Prime 90783929 :=
  certified_prime (a:=6) (f:=[(2, 3), (67, 1), (169373, 1)]) (.cons p2 (.cons p67 (.cons p169373 .nil))) (by decide +kernel)
private theorem p3994492877 : Nat.Prime 3994492877 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (90783929, 1)]) (.cons p2 (.cons p11 (.cons p90783929 .nil))) (by decide +kernel)
private theorem row15799 : Covered 15799 15800 :=
  one (certified_pair (j:=15799) (d:=75) p3994492727 p3994492877 (by decide +kernel))
private theorem p2633 : Nat.Prime 2633 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (47, 1)]) (.cons p2 (.cons p7 (.cons p47 .nil))) (by decide +kernel)
private theorem p249687391 : Nat.Prime 249687391 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (29, 1), (109, 1), (2633, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p109 (.cons p2633 .nil)))))) (by decide +kernel)
private theorem p3994998257 : Nat.Prime 3994998257 :=
  certified_prime (a:=3) (f:=[(2, 4), (249687391, 1)]) (.cons p2 (.cons p249687391 .nil)) (by decide +kernel)
private theorem p3535397 : Nat.Prime 3535397 :=
  certified_prime (a:=2) (f:=[(2, 2), (409, 1), (2161, 1)]) (.cons p2 (.cons p409 (.cons p2161 .nil))) (by decide +kernel)
private theorem p3994998611 : Nat.Prime 3994998611 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (113, 1), (3535397, 1)]) (.cons p2 (.cons p5 (.cons p113 (.cons p3535397 .nil)))) (by decide +kernel)
private theorem row15800 : Covered 15800 15801 :=
  one (certified_pair (j:=15800) (d:=177) p3994998257 p3994998611 (by decide +kernel))
private theorem p6449 : Nat.Prime 6449 :=
  certified_prime (a:=3) (f:=[(2, 4), (13, 1), (31, 1)]) (.cons p2 (.cons p13 (.cons p31 .nil))) (by decide +kernel)
private theorem p3995503747 : Nat.Prime 3995503747 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 3), (47, 1), (6449, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p47 (.cons p6449 .nil))))) (by decide +kernel)
private theorem p39043 : Nat.Prime 39043 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 4), (241, 1)]) (.cons p2 (.cons p3 (.cons p241 .nil))) (by decide +kernel)
private theorem p3995504449 : Nat.Prime 3995504449 :=
  certified_prime (a:=11) (f:=[(2, 6), (3, 1), (13, 1), (41, 1), (39043, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p41 (.cons p39043 .nil))))) (by decide +kernel)
private theorem row15801 : Covered 15801 15802 :=
  one (certified_pair (j:=15801) (d:=351) p3995503747 p3995504449 (by decide +kernel))
private theorem p66600161 : Nat.Prime 66600161 :=
  certified_prime (a:=6) (f:=[(2, 5), (5, 1), (11, 1), (79, 1), (479, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p79 (.cons p479 .nil))))) (by decide +kernel)
private theorem p399600967 : Nat.Prime 399600967 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (66600161, 1)]) (.cons p2 (.cons p3 (.cons p66600161 .nil))) (by decide +kernel)
private theorem p3996009671 : Nat.Prime 3996009671 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (399600967, 1)]) (.cons p2 (.cons p5 (.cons p399600967 .nil))) (by decide +kernel)
private theorem p1499 : Nat.Prime 1499 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (107, 1)]) (.cons p2 (.cons p7 (.cons p107 .nil))) (by decide +kernel)
private theorem p341773 : Nat.Prime 341773 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (19, 1), (1499, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p1499 .nil)))) (by decide +kernel)
private theorem p3996009917 : Nat.Prime 3996009917 :=
  certified_prime (a:=2) (f:=[(2, 2), (37, 1), (79, 1), (341773, 1)]) (.cons p2 (.cons p37 (.cons p79 (.cons p341773 .nil)))) (by decide +kernel)
private theorem row15802 : Covered 15802 15803 :=
  one (certified_pair (j:=15802) (d:=123) p3996009671 p3996009917 (by decide +kernel))
private theorem p8581 : Nat.Prime 8581 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p13 .nil))))) (by decide +kernel)
private theorem p13781087 : Nat.Prime 13781087 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (73, 1), (8581, 1)]) (.cons p2 (.cons p11 (.cons p73 (.cons p8581 .nil)))) (by decide +kernel)
private theorem p3996515231 : Nat.Prime 3996515231 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (29, 1), (13781087, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p13781087 .nil)))) (by decide +kernel)
private theorem p3996515813 : Nat.Prime 3996515813 :=
  certified_prime (a:=2) (f:=[(2, 2), (283, 1), (1009, 1), (3499, 1)]) (.cons p2 (.cons p283 (.cons p1009 (.cons p3499 .nil)))) (by decide +kernel)
private theorem row15803 : Covered 15803 15804 :=
  one (certified_pair (j:=15803) (d:=291) p3996515231 p3996515813 (by decide +kernel))
private theorem p443227 : Nat.Prime 443227 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (61, 1), (173, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p61 (.cons p173 .nil))))) (by decide +kernel)
private theorem p3997021087 : Nat.Prime 3997021087 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (167, 1), (443227, 1)]) (.cons p2 (.cons p3 (.cons p167 (.cons p443227 .nil)))) (by decide +kernel)
private theorem p305023 : Nat.Prime 305023 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (29, 1), (1753, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p1753 .nil)))) (by decide +kernel)
private theorem p47583589 : Nat.Prime 47583589 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (305023, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p305023 .nil)))) (by decide +kernel)
private theorem p3997021477 : Nat.Prime 3997021477 :=
  certified_prime (a:=13) (f:=[(2, 2), (3, 1), (7, 1), (47583589, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p47583589 .nil)))) (by decide +kernel)
private theorem row15804 : Covered 15804 15805 :=
  one (certified_pair (j:=15804) (d:=195) p3997021087 p3997021477 (by decide +kernel))
private theorem p14276881 : Nat.Prime 14276881 :=
  certified_prime (a:=14) (f:=[(2, 4), (3, 2), (5, 1), (79, 1), (251, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p79 (.cons p251 .nil))))) (by decide +kernel)
private theorem p3997526681 : Nat.Prime 3997526681 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (7, 1), (14276881, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p14276881 .nil)))) (by decide +kernel)
private theorem p242069 : Nat.Prime 242069 :=
  certified_prime (a:=2) (f:=[(2, 2), (73, 1), (829, 1)]) (.cons p2 (.cons p73 (.cons p829 .nil))) (by decide +kernel)
private theorem p3997527467 : Nat.Prime 3997527467 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (359, 1), (242069, 1)]) (.cons p2 (.cons p23 (.cons p359 (.cons p242069 .nil)))) (by decide +kernel)
private theorem row15805 : Covered 15805 15806 :=
  one (certified_pair (j:=15805) (d:=393) p3997526681 p3997527467 (by decide +kernel))
private theorem p4643 : Nat.Prime 4643 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (211, 1)]) (.cons p2 (.cons p11 (.cons p211 .nil))) (by decide +kernel)
private theorem p5274449 : Nat.Prime 5274449 :=
  certified_prime (a:=3) (f:=[(2, 4), (71, 1), (4643, 1)]) (.cons p2 (.cons p71 (.cons p4643 .nil))) (by decide +kernel)
private theorem p3998032343 : Nat.Prime 3998032343 :=
  certified_prime (a:=5) (f:=[(2, 1), (379, 1), (5274449, 1)]) (.cons p2 (.cons p379 (.cons p5274449 .nil))) (by decide +kernel)
private theorem p2340769 : Nat.Prime 2340769 :=
  certified_prime (a:=17) (f:=[(2, 5), (3, 1), (37, 1), (659, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p659 .nil)))) (by decide +kernel)
private theorem p3998033453 : Nat.Prime 3998033453 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (61, 1), (2340769, 1)]) (.cons p2 (.cons p7 (.cons p61 (.cons p2340769 .nil)))) (by decide +kernel)
private theorem row15806 : Covered 15806 15807 :=
  one (certified_pair (j:=15806) (d:=555) p3998032343 p3998033453 (by decide +kernel))
private theorem p2311 : Nat.Prime 2311 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 .nil))))) (by decide +kernel)
private theorem p28837 : Nat.Prime 28837 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 4), (89, 1)]) (.cons p2 (.cons p3 (.cons p89 .nil))) (by decide +kernel)
private theorem p3998538421 : Nat.Prime 3998538421 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (2311, 1), (28837, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2311 (.cons p28837 .nil))))) (by decide +kernel)
private theorem p305839 : Nat.Prime 305839 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (13, 1), (1307, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p1307 .nil)))) (by decide +kernel)
private theorem p3998539087 : Nat.Prime 3998539087 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (2179, 1), (305839, 1)]) (.cons p2 (.cons p3 (.cons p2179 (.cons p305839 .nil)))) (by decide +kernel)
private theorem row15807 : Covered 15807 15808 :=
  one (certified_pair (j:=15807) (d:=333) p3998538421 p3998539087 (by decide +kernel))
private theorem p3999044561 : Nat.Prime 3999044561 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (7, 1), (1381, 1), (5171, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p1381 (.cons p5171 .nil))))) (by decide +kernel)
private theorem p1985623 : Nat.Prime 1985623 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (199, 1), (1663, 1)]) (.cons p2 (.cons p3 (.cons p199 (.cons p1663 .nil)))) (by decide +kernel)
private theorem p3999044723 : Nat.Prime 3999044723 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (53, 1), (1985623, 1)]) (.cons p2 (.cons p19 (.cons p53 (.cons p1985623 .nil)))) (by decide +kernel)
private theorem row15808 : Covered 15808 15809 :=
  one (certified_pair (j:=15808) (d:=81) p3999044561 p3999044723 (by decide +kernel))
private theorem p7079 : Nat.Prime 7079 :=
  certified_prime (a:=7) (f:=[(2, 1), (3539, 1)]) (.cons p2 (.cons p3539 .nil)) (by decide +kernel)
private theorem p14159 : Nat.Prime 14159 :=
  certified_prime (a:=13) (f:=[(2, 1), (7079, 1)]) (.cons p2 (.cons p7079 .nil)) (by decide +kernel)
private theorem p28319 : Nat.Prime 28319 :=
  certified_prime (a:=7) (f:=[(2, 1), (14159, 1)]) (.cons p2 (.cons p14159 .nil)) (by decide +kernel)
private theorem p2945177 : Nat.Prime 2945177 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (28319, 1)]) (.cons p2 (.cons p13 (.cons p28319 .nil))) (by decide +kernel)
private theorem p3999550367 : Nat.Prime 3999550367 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (97, 1), (2945177, 1)]) (.cons p2 (.cons p7 (.cons p97 (.cons p2945177 .nil)))) (by decide +kernel)
private theorem p13887329 : Nat.Prime 13887329 :=
  certified_prime (a:=3) (f:=[(2, 5), (7, 1), (13, 1), (19, 1), (251, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p19 (.cons p251 .nil))))) (by decide +kernel)
private theorem p999887689 : Nat.Prime 999887689 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 2), (13887329, 1)]) (.cons p2 (.cons p3 (.cons p13887329 .nil))) (by decide +kernel)
private theorem p3999550757 : Nat.Prime 3999550757 :=
  certified_prime (a:=2) (f:=[(2, 2), (999887689, 1)]) (.cons p2 (.cons p999887689 .nil)) (by decide +kernel)
private theorem row15809 : Covered 15809 15810 :=
  one (certified_pair (j:=15809) (d:=195) p3999550367 p3999550757 (by decide +kernel))
private theorem p4000055671 : Nat.Prime 4000055671 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (5, 1), (13, 1), (523, 1), (2179, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p523 (.cons p2179 .nil)))))) (by decide +kernel)
private theorem p2347451 : Nat.Prime 2347451 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (7, 1), (19, 1), (353, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p19 (.cons p353 .nil))))) (by decide +kernel)
private theorem p4694903 : Nat.Prime 4694903 :=
  certified_prime (a:=5) (f:=[(2, 1), (2347451, 1)]) (.cons p2 (.cons p2347451 .nil)) (by decide +kernel)
private theorem p4000057357 : Nat.Prime 4000057357 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (71, 1), (4694903, 1)]) (.cons p2 (.cons p3 (.cons p71 (.cons p4694903 .nil)))) (by decide +kernel)
private theorem row15810 : Covered 15810 15811 :=
  one (certified_pair (j:=15810) (d:=843) p4000055671 p4000057357 (by decide +kernel))
private theorem p1373819 : Nat.Prime 1373819 :=
  certified_prime (a:=2) (f:=[(2, 1), (491, 1), (1399, 1)]) (.cons p2 (.cons p491 (.cons p1399 .nil))) (by decide +kernel)
private theorem p2747639 : Nat.Prime 2747639 :=
  certified_prime (a:=11) (f:=[(2, 1), (1373819, 1)]) (.cons p2 (.cons p1373819 .nil)) (by decide +kernel)
private theorem p500070299 : Nat.Prime 500070299 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (13, 1), (2747639, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p2747639 .nil)))) (by decide +kernel)
private theorem p4000562393 : Nat.Prime 4000562393 :=
  certified_prime (a:=3) (f:=[(2, 3), (500070299, 1)]) (.cons p2 (.cons p500070299 .nil)) (by decide +kernel)
private theorem p11801 : Nat.Prime 11801 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (59, 1)]) (.cons p2 (.cons p5 (.cons p59 .nil))) (by decide +kernel)
private theorem p169501 : Nat.Prime 169501 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 3), (113, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p113 .nil)))) (by decide +kernel)
private theorem p4000562603 : Nat.Prime 4000562603 :=
  certified_prime (a:=2) (f:=[(2, 1), (11801, 1), (169501, 1)]) (.cons p2 (.cons p11801 (.cons p169501 .nil))) (by decide +kernel)
private theorem row15811 : Covered 15811 15812 :=
  one (certified_pair (j:=15811) (d:=105) p4000562393 p4000562603 (by decide +kernel))
private theorem p2243 : Nat.Prime 2243 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (59, 1)]) (.cons p2 (.cons p19 (.cons p59 .nil))) (by decide +kernel)
private theorem p28771 : Nat.Prime 28771 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p137 .nil))))) (by decide +kernel)
private theorem p4001067887 : Nat.Prime 4001067887 :=
  certified_prime (a:=5) (f:=[(2, 1), (31, 1), (2243, 1), (28771, 1)]) (.cons p2 (.cons p31 (.cons p2243 (.cons p28771 .nil)))) (by decide +kernel)
private theorem p69463 : Nat.Prime 69463 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (17, 1), (227, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p227 .nil)))) (by decide +kernel)
private theorem p12503341 : Nat.Prime 12503341 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (69463, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p69463 .nil)))) (by decide +kernel)
private theorem p200053457 : Nat.Prime 200053457 :=
  certified_prime (a:=3) (f:=[(2, 4), (12503341, 1)]) (.cons p2 (.cons p12503341 .nil)) (by decide +kernel)
private theorem p4001069141 : Nat.Prime 4001069141 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (200053457, 1)]) (.cons p2 (.cons p5 (.cons p200053457 .nil))) (by decide +kernel)
private theorem row15812 : Covered 15812 15813 :=
  one (certified_pair (j:=15812) (d:=627) p4001067887 p4001069141 (by decide +kernel))
private theorem p4001574361 : Nat.Prime 4001574361 :=
  certified_prime (a:=41) (f:=[(2, 3), (3, 1), (5, 1), (7, 1), (47, 1), (79, 1), (1283, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p47 (.cons p79 (.cons p1283 .nil))))))) (by decide +kernel)
private theorem p11700511 : Nat.Prime 11700511 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (37, 1), (83, 1), (127, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 (.cons p83 (.cons p127 .nil)))))) (by decide +kernel)
private theorem p4001574763 : Nat.Prime 4001574763 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (19, 1), (11700511, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p11700511 .nil)))) (by decide +kernel)
private theorem row15813 : Covered 15813 15814 :=
  one (certified_pair (j:=15813) (d:=201) p4001574361 p4001574763 (by decide +kernel))
private theorem p280297 : Nat.Prime 280297 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (17, 1), (229, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p229 .nil)))) (by decide +kernel)
private theorem p4002080567 : Nat.Prime 4002080567 :=
  certified_prime (a:=7) (f:=[(2, 1), (11, 2), (59, 1), (280297, 1)]) (.cons p2 (.cons p11 (.cons p59 (.cons p280297 .nil)))) (by decide +kernel)
private theorem p109001 : Nat.Prime 109001 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 3), (109, 1)]) (.cons p2 (.cons p5 (.cons p109 .nil))) (by decide +kernel)
private theorem p4002080717 : Nat.Prime 4002080717 :=
  certified_prime (a:=2) (f:=[(2, 2), (67, 1), (137, 1), (109001, 1)]) (.cons p2 (.cons p67 (.cons p137 (.cons p109001 .nil)))) (by decide +kernel)
private theorem row15814 : Covered 15814 15815 :=
  one (certified_pair (j:=15814) (d:=75) p4002080567 p4002080717 (by decide +kernel))
private theorem p2753 : Nat.Prime 2753 :=
  certified_prime (a:=3) (f:=[(2, 6), (43, 1)]) (.cons p2 (.cons p43 .nil)) (by decide +kernel)
private theorem p16519 : Nat.Prime 16519 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (2753, 1)]) (.cons p2 (.cons p3 (.cons p2753 .nil))) (by decide +kernel)
private theorem p2423 : Nat.Prime 2423 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (173, 1)]) (.cons p2 (.cons p7 (.cons p173 .nil))) (by decide +kernel)
private theorem p121151 : Nat.Prime 121151 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (2423, 1)]) (.cons p2 (.cons p5 (.cons p2423 .nil))) (by decide +kernel)
private theorem p4002586739 : Nat.Prime 4002586739 :=
  certified_prime (a:=2) (f:=[(2, 1), (16519, 1), (121151, 1)]) (.cons p2 (.cons p16519 (.cons p121151 .nil))) (by decide +kernel)
private theorem p513679 : Nat.Prime 513679 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (11, 1), (43, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p43 (.cons p181 .nil))))) (by decide +kernel)
private theorem p4002586769 : Nat.Prime 4002586769 :=
  certified_prime (a:=3) (f:=[(2, 4), (487, 1), (513679, 1)]) (.cons p2 (.cons p487 (.cons p513679 .nil))) (by decide +kernel)
private theorem row15815 : Covered 15815 15816 :=
  one (certified_pair (j:=15815) (d:=15) p4002586739 p4002586769 (by decide +kernel))
private theorem p193723 : Nat.Prime 193723 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (83, 1), (389, 1)]) (.cons p2 (.cons p3 (.cons p83 (.cons p389 .nil)))) (by decide +kernel)
private theorem p4003092073 : Nat.Prime 4003092073 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (7, 1), (41, 1), (193723, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p41 (.cons p193723 .nil))))) (by decide +kernel)
private theorem p12391 : Nat.Prime 12391 :=
  certified_prime (a:=26) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p59 .nil))))) (by decide +kernel)
private theorem p520423 : Nat.Prime 520423 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (12391, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p12391 .nil)))) (by decide +kernel)
private theorem p667182287 : Nat.Prime 667182287 :=
  certified_prime (a:=5) (f:=[(2, 1), (641, 1), (520423, 1)]) (.cons p2 (.cons p641 (.cons p520423 .nil))) (by decide +kernel)
private theorem p4003093723 : Nat.Prime 4003093723 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (667182287, 1)]) (.cons p2 (.cons p3 (.cons p667182287 .nil))) (by decide +kernel)
private theorem row15816 : Covered 15816 15817 :=
  one (certified_pair (j:=15816) (d:=825) p4003092073 p4003093723 (by decide +kernel))
private theorem p791851 : Nat.Prime 791851 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 2), (5279, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p5279 .nil)))) (by decide +kernel)
private theorem p4003598657 : Nat.Prime 4003598657 :=
  certified_prime (a:=3) (f:=[(2, 6), (79, 1), (791851, 1)]) (.cons p2 (.cons p79 (.cons p791851 .nil))) (by decide +kernel)
private theorem p7159 : Nat.Prime 7159 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1193, 1)]) (.cons p2 (.cons p3 (.cons p1193 .nil))) (by decide +kernel)
private theorem p18198179 : Nat.Prime 18198179 :=
  certified_prime (a:=6) (f:=[(2, 1), (31, 1), (41, 1), (7159, 1)]) (.cons p2 (.cons p31 (.cons p41 (.cons p7159 .nil)))) (by decide +kernel)
private theorem p36396359 : Nat.Prime 36396359 :=
  certified_prime (a:=17) (f:=[(2, 1), (18198179, 1)]) (.cons p2 (.cons p18198179 .nil)) (by decide +kernel)
private theorem p4003599491 : Nat.Prime 4003599491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (36396359, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p36396359 .nil)))) (by decide +kernel)
private theorem row15817 : Covered 15817 15818 :=
  one (certified_pair (j:=15817) (d:=417) p4003598657 p4003599491 (by decide +kernel))
private theorem p809 : Nat.Prime 809 :=
  certified_prime (a:=3) (f:=[(2, 3), (101, 1)]) (.cons p2 (.cons p101 .nil)) (by decide +kernel)
private theorem p8999 : Nat.Prime 8999 :=
  certified_prime (a:=7) (f:=[(2, 1), (11, 1), (409, 1)]) (.cons p2 (.cons p11 (.cons p409 .nil))) (by decide +kernel)
private theorem p4004105051 : Nat.Prime 4004105051 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 2), (11, 1), (809, 1), (8999, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p809 (.cons p8999 .nil))))) (by decide +kernel)
private theorem p35327 : Nat.Prime 35327 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (1039, 1)]) (.cons p2 (.cons p17 (.cons p1039 .nil))) (by decide +kernel)
private theorem p1978313 : Nat.Prime 1978313 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (35327, 1)]) (.cons p2 (.cons p7 (.cons p35327 .nil))) (by decide +kernel)
private theorem p4004105513 : Nat.Prime 4004105513 :=
  certified_prime (a:=5) (f:=[(2, 3), (11, 1), (23, 1), (1978313, 1)]) (.cons p2 (.cons p11 (.cons p23 (.cons p1978313 .nil)))) (by decide +kernel)
private theorem row15818 : Covered 15818 15819 :=
  one (certified_pair (j:=15818) (d:=231) p4004105051 p4004105513 (by decide +kernel))
private theorem p6983 : Nat.Prime 6983 :=
  certified_prime (a:=5) (f:=[(2, 1), (3491, 1)]) (.cons p2 (.cons p3491 .nil)) (by decide +kernel)
private theorem p44495677 : Nat.Prime 44495677 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (59, 1), (6983, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p6983 .nil)))) (by decide +kernel)
private theorem p4004610931 : Nat.Prime 4004610931 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (44495677, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p44495677 .nil)))) (by decide +kernel)
private theorem p83429419 : Nat.Prime 83429419 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (19, 1), (23, 1), (47, 1), (677, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p23 (.cons p47 (.cons p677 .nil)))))) (by decide +kernel)
private theorem p4004612113 : Nat.Prime 4004612113 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (83429419, 1)]) (.cons p2 (.cons p3 (.cons p83429419 .nil))) (by decide +kernel)
private theorem row15819 : Covered 15819 15820 :=
  one (certified_pair (j:=15819) (d:=591) p4004610931 p4004612113 (by decide +kernel))
private theorem p6581 : Nat.Prime 6581 :=
  certified_prime (a:=14) (f:=[(2, 2), (5, 1), (7, 1), (47, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p47 .nil)))) (by decide +kernel)
private theorem p152147 : Nat.Prime 152147 :=
  certified_prime (a:=2) (f:=[(2, 1), (127, 1), (599, 1)]) (.cons p2 (.cons p127 (.cons p599 .nil))) (by decide +kernel)
private theorem p4005117629 : Nat.Prime 4005117629 :=
  certified_prime (a:=2) (f:=[(2, 2), (6581, 1), (152147, 1)]) (.cons p2 (.cons p6581 (.cons p152147 .nil))) (by decide +kernel)
private theorem p6199873 : Nat.Prime 6199873 :=
  certified_prime (a:=17) (f:=[(2, 6), (3, 1), (7, 2), (659, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p659 .nil)))) (by decide +kernel)
private theorem p4005117959 : Nat.Prime 4005117959 :=
  certified_prime (a:=13) (f:=[(2, 1), (17, 1), (19, 1), (6199873, 1)]) (.cons p2 (.cons p17 (.cons p19 (.cons p6199873 .nil)))) (by decide +kernel)
private theorem row15820 : Covered 15820 15821 :=
  one (certified_pair (j:=15820) (d:=165) p4005117629 p4005117959 (by decide +kernel))
private theorem p286115987 : Nat.Prime 286115987 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 2), (61, 1), (13877, 1)]) (.cons p2 (.cons p13 (.cons p61 (.cons p13877 .nil)))) (by decide +kernel)
private theorem p4005623819 : Nat.Prime 4005623819 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (286115987, 1)]) (.cons p2 (.cons p7 (.cons p286115987 .nil))) (by decide +kernel)
private theorem p19257809 : Nat.Prime 19257809 :=
  certified_prime (a:=6) (f:=[(2, 4), (23, 1), (43, 1), (1217, 1)]) (.cons p2 (.cons p23 (.cons p43 (.cons p1217 .nil)))) (by decide +kernel)
private theorem p38515619 : Nat.Prime 38515619 :=
  certified_prime (a:=2) (f:=[(2, 1), (19257809, 1)]) (.cons p2 (.cons p19257809 .nil)) (by decide +kernel)
private theorem p4005624377 : Nat.Prime 4005624377 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (38515619, 1)]) (.cons p2 (.cons p13 (.cons p38515619 .nil))) (by decide +kernel)
private theorem row15821 : Covered 15821 15822 :=
  one (certified_pair (j:=15821) (d:=279) p4005623819 p4005624377 (by decide +kernel))
private theorem p7028299 : Nat.Prime 7028299 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (37, 1), (61, 1), (173, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p61 (.cons p173 .nil))))) (by decide +kernel)
private theorem p4006130431 : Nat.Prime 4006130431 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (19, 1), (7028299, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p7028299 .nil))))) (by decide +kernel)
private theorem p4006130437 : Nat.Prime 4006130437 :=
  certified_prime (a:=22) (f:=[(2, 2), (3, 2), (7, 2), (11, 2), (137, 2)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p137 .nil))))) (by decide +kernel)
private theorem row15822 : Covered 15822 15823 :=
  one (certified_pair (j:=15822) (d:=3) p4006130431 p4006130437 (by decide +kernel))
private theorem p4483 : Nat.Prime 4483 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (83, 1)]) (.cons p2 (.cons p3 (.cons p83 .nil))) (by decide +kernel)
private theorem p11171 : Nat.Prime 11171 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (1117, 1)]) (.cons p2 (.cons p5 (.cons p1117 .nil))) (by decide +kernel)
private theorem p22343 : Nat.Prime 22343 :=
  certified_prime (a:=5) (f:=[(2, 1), (11171, 1)]) (.cons p2 (.cons p11171 .nil)) (by decide +kernel)
private theorem p44687 : Nat.Prime 44687 :=
  certified_prime (a:=5) (f:=[(2, 1), (22343, 1)]) (.cons p2 (.cons p22343 .nil)) (by decide +kernel)
private theorem p4006636421 : Nat.Prime 4006636421 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (4483, 1), (44687, 1)]) (.cons p2 (.cons p5 (.cons p4483 (.cons p44687 .nil)))) (by decide +kernel)
private theorem p5869 : Nat.Prime 5869 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (163, 1)]) (.cons p2 (.cons p3 (.cons p163 .nil))) (by decide +kernel)
private theorem p42667 : Nat.Prime 42667 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (13, 1), (547, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p547 .nil)))) (by decide +kernel)
private theorem p170669 : Nat.Prime 170669 :=
  certified_prime (a:=2) (f:=[(2, 2), (42667, 1)]) (.cons p2 (.cons p42667 .nil)) (by decide +kernel)
private theorem p341339 : Nat.Prime 341339 :=
  certified_prime (a:=2) (f:=[(2, 1), (170669, 1)]) (.cons p2 (.cons p170669 .nil)) (by decide +kernel)
private theorem p4006637183 : Nat.Prime 4006637183 :=
  certified_prime (a:=5) (f:=[(2, 1), (5869, 1), (341339, 1)]) (.cons p2 (.cons p5869 (.cons p341339 .nil))) (by decide +kernel)
private theorem row15823 : Covered 15823 15824 :=
  one (certified_pair (j:=15823) (d:=381) p4006636421 p4006637183 (by decide +kernel))
private theorem p36781 : Nat.Prime 36781 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (613, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p613 .nil)))) (by decide +kernel)
private theorem p4007142827 : Nat.Prime 4007142827 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (47, 1), (61, 1), (36781, 1)]) (.cons p2 (.cons p19 (.cons p47 (.cons p61 (.cons p36781 .nil))))) (by decide +kernel)
private theorem p950461 : Nat.Prime 950461 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (31, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p31 (.cons p73 .nil)))))) (by decide +kernel)
private theorem p4007143577 : Nat.Prime 4007143577 :=
  certified_prime (a:=5) (f:=[(2, 3), (17, 1), (31, 1), (950461, 1)]) (.cons p2 (.cons p17 (.cons p31 (.cons p950461 .nil)))) (by decide +kernel)
private theorem row15824 : Covered 15824 15825 :=
  one (certified_pair (j:=15824) (d:=375) p4007142827 p4007143577 (by decide +kernel))
private theorem p120047 : Nat.Prime 120047 :=
  certified_prime (a:=5) (f:=[(2, 1), (193, 1), (311, 1)]) (.cons p2 (.cons p193 (.cons p311 .nil))) (by decide +kernel)
private theorem p4007649049 : Nat.Prime 4007649049 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (13, 1), (107, 1), (120047, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p107 (.cons p120047 .nil))))) (by decide +kernel)
private theorem p4007650219 : Nat.Prime 4007650219 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (13, 1), (569, 1), (8209, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p569 (.cons p8209 .nil)))))) (by decide +kernel)
private theorem row15825 : Covered 15825 15826 :=
  one (certified_pair (j:=15825) (d:=585) p4007649049 p4007650219 (by decide +kernel))
private theorem p141671 : Nat.Prime 141671 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (31, 1), (457, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p457 .nil)))) (by decide +kernel)
private theorem p4008155933 : Nat.Prime 4008155933 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (643, 1), (141671, 1)]) (.cons p2 (.cons p11 (.cons p643 (.cons p141671 .nil)))) (by decide +kernel)
private theorem p32303 : Nat.Prime 32303 :=
  certified_prime (a:=5) (f:=[(2, 1), (31, 1), (521, 1)]) (.cons p2 (.cons p31 (.cons p521 .nil))) (by decide +kernel)
private theorem p182188921 : Nat.Prime 182188921 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (47, 1), (32303, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p47 (.cons p32303 .nil))))) (by decide +kernel)
private theorem p4008156263 : Nat.Prime 4008156263 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (182188921, 1)]) (.cons p2 (.cons p11 (.cons p182188921 .nil))) (by decide +kernel)
private theorem row15826 : Covered 15826 15827 :=
  one (certified_pair (j:=15826) (d:=165) p4008155933 p4008156263 (by decide +kernel))
private theorem p26297 : Nat.Prime 26297 :=
  certified_prime (a:=3) (f:=[(2, 3), (19, 1), (173, 1)]) (.cons p2 (.cons p19 (.cons p173 .nil))) (by decide +kernel)
private theorem p4008662087 : Nat.Prime 4008662087 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (13, 2), (41, 1), (26297, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p41 (.cons p26297 .nil))))) (by decide +kernel)
private theorem p4008663101 : Nat.Prime 4008663101 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (13, 2), (23, 1), (10313, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p23 (.cons p10313 .nil))))) (by decide +kernel)
private theorem row15827 : Covered 15827 15828 :=
  one (certified_pair (j:=15827) (d:=507) p4008662087 p4008663101 (by decide +kernel))
private theorem p7643 : Nat.Prime 7643 :=
  certified_prime (a:=2) (f:=[(2, 1), (3821, 1)]) (.cons p2 (.cons p3821 .nil)) (by decide +kernel)
private theorem p15287 : Nat.Prime 15287 :=
  certified_prime (a:=5) (f:=[(2, 1), (7643, 1)]) (.cons p2 (.cons p7643 .nil)) (by decide +kernel)
private theorem p4009168621 : Nat.Prime 4009168621 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (31, 1), (47, 1), (15287, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 (.cons p47 (.cons p15287 .nil)))))) (by decide +kernel)
private theorem p1523 : Nat.Prime 1523 :=
  certified_prime (a:=2) (f:=[(2, 1), (761, 1)]) (.cons p2 (.cons p761 .nil)) (by decide +kernel)
private theorem p83524367 : Nat.Prime 83524367 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (1523, 1), (1613, 1)]) (.cons p2 (.cons p17 (.cons p1523 (.cons p1613 .nil)))) (by decide +kernel)
private theorem p668194937 : Nat.Prime 668194937 :=
  certified_prime (a:=3) (f:=[(2, 3), (83524367, 1)]) (.cons p2 (.cons p83524367 .nil)) (by decide +kernel)
private theorem p4009169623 : Nat.Prime 4009169623 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (668194937, 1)]) (.cons p2 (.cons p3 (.cons p668194937 .nil))) (by decide +kernel)
private theorem row15828 : Covered 15828 15829 :=
  one (certified_pair (j:=15828) (d:=501) p4009168621 p4009169623 (by decide +kernel))
private theorem p2004837713 : Nat.Prime 2004837713 :=
  certified_prime (a:=5) (f:=[(2, 4), (61, 1), (307, 1), (6691, 1)]) (.cons p2 (.cons p61 (.cons p307 (.cons p6691 .nil)))) (by decide +kernel)
private theorem p4009675427 : Nat.Prime 4009675427 :=
  certified_prime (a:=2) (f:=[(2, 1), (2004837713, 1)]) (.cons p2 (.cons p2004837713 .nil)) (by decide +kernel)
private theorem p4159 : Nat.Prime 4159 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p8950169 : Nat.Prime 8950169 :=
  certified_prime (a:=3) (f:=[(2, 3), (269, 1), (4159, 1)]) (.cons p2 (.cons p269 (.cons p4159 .nil))) (by decide +kernel)
private theorem p17900339 : Nat.Prime 17900339 :=
  certified_prime (a:=2) (f:=[(2, 1), (8950169, 1)]) (.cons p2 (.cons p8950169 .nil)) (by decide +kernel)
private theorem p4009675937 : Nat.Prime 4009675937 :=
  certified_prime (a:=3) (f:=[(2, 5), (7, 1), (17900339, 1)]) (.cons p2 (.cons p7 (.cons p17900339 .nil))) (by decide +kernel)
private theorem row15829 : Covered 15829 15830 :=
  one (certified_pair (j:=15829) (d:=255) p4009675427 p4009675937 (by decide +kernel))
private theorem p203873 : Nat.Prime 203873 :=
  certified_prime (a:=3) (f:=[(2, 5), (23, 1), (277, 1)]) (.cons p2 (.cons p23 (.cons p277 .nil))) (by decide +kernel)
private theorem p4010181911 : Nat.Prime 4010181911 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (281, 1), (203873, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p281 (.cons p203873 .nil))))) (by decide +kernel)
private theorem p85381 : Nat.Prime 85381 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (1423, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1423 .nil)))) (by decide +kernel)
private theorem p512287 : Nat.Prime 512287 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (85381, 1)]) (.cons p2 (.cons p3 (.cons p85381 .nil))) (by decide +kernel)
private theorem p4010182637 : Nat.Prime 4010182637 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (103, 1), (512287, 1)]) (.cons p2 (.cons p19 (.cons p103 (.cons p512287 .nil)))) (by decide +kernel)
private theorem row15830 : Covered 15830 15831 :=
  one (certified_pair (j:=15830) (d:=363) p4010181911 p4010182637 (by decide +kernel))
private theorem p4010688727 : Nat.Prime 4010688727 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (149, 1), (313, 1), (1303, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p149 (.cons p313 (.cons p1303 .nil)))))) (by decide +kernel)
private theorem p379369 : Nat.Prime 379369 :=
  certified_prime (a:=23) (f:=[(2, 3), (3, 2), (11, 1), (479, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p479 .nil)))) (by decide +kernel)
private theorem p4010689069 : Nat.Prime 4010689069 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (881, 1), (379369, 1)]) (.cons p2 (.cons p3 (.cons p881 (.cons p379369 .nil)))) (by decide +kernel)
private theorem row15831 : Covered 15831 15832 :=
  one (certified_pair (j:=15831) (d:=171) p4010688727 p4010689069 (by decide +kernel))
private theorem p4011194981 : Nat.Prime 4011194981 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (13, 1), (79, 1), (401, 1), (487, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p79 (.cons p401 (.cons p487 .nil)))))) (by decide +kernel)
private theorem p39227 : Nat.Prime 39227 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (1783, 1)]) (.cons p2 (.cons p11 (.cons p1783 .nil))) (by decide +kernel)
private theorem p286514009 : Nat.Prime 286514009 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (83, 1), (39227, 1)]) (.cons p2 (.cons p11 (.cons p83 (.cons p39227 .nil)))) (by decide +kernel)
private theorem p4011196127 : Nat.Prime 4011196127 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (286514009, 1)]) (.cons p2 (.cons p7 (.cons p286514009 .nil))) (by decide +kernel)
private theorem row15832 : Covered 15832 15833 :=
  one (certified_pair (j:=15832) (d:=573) p4011194981 p4011196127 (by decide +kernel))
private theorem p45587519 : Nat.Prime 45587519 :=
  certified_prime (a:=23) (f:=[(2, 1), (23, 1), (683, 1), (1451, 1)]) (.cons p2 (.cons p23 (.cons p683 (.cons p1451 .nil)))) (by decide +kernel)
private theorem p91175039 : Nat.Prime 91175039 :=
  certified_prime (a:=7) (f:=[(2, 1), (45587519, 1)]) (.cons p2 (.cons p45587519 .nil)) (by decide +kernel)
private theorem p4011701717 : Nat.Prime 4011701717 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (91175039, 1)]) (.cons p2 (.cons p11 (.cons p91175039 .nil))) (by decide +kernel)
private theorem p1621 : Nat.Prime 1621 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 4), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p42677689 : Nat.Prime 42677689 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (1097, 1), (1621, 1)]) (.cons p2 (.cons p3 (.cons p1097 (.cons p1621 .nil)))) (by decide +kernel)
private theorem p4011702767 : Nat.Prime 4011702767 :=
  certified_prime (a:=5) (f:=[(2, 1), (47, 1), (42677689, 1)]) (.cons p2 (.cons p47 (.cons p42677689 .nil))) (by decide +kernel)
private theorem row15833 : Covered 15833 15834 :=
  one (certified_pair (j:=15833) (d:=525) p4011701717 p4011702767 (by decide +kernel))
private theorem p4012208581 : Nat.Prime 4012208581 :=
  certified_prime (a:=11) (f:=[(2, 2), (3, 1), (5, 1), (29, 1), (47, 1), (71, 1), (691, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p47 (.cons p71 (.cons p691 .nil))))))) (by decide +kernel)
private theorem p1727911 : Nat.Prime 1727911 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 2), (5, 1), (73, 1), (263, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p73 (.cons p263 .nil))))) (by decide +kernel)
private theorem p4012209343 : Nat.Prime 4012209343 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (43, 1), (1727911, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p1727911 .nil)))) (by decide +kernel)
private theorem row15834 : Covered 15834 15835 :=
  one (certified_pair (j:=15834) (d:=381) p4012208581 p4012209343 (by decide +kernel))
private theorem p54225887 : Nat.Prime 54225887 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (13, 1), (17, 1), (19, 1), (587, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p17 (.cons p19 (.cons p587 .nil)))))) (by decide +kernel)
private theorem p4012715639 : Nat.Prime 4012715639 :=
  certified_prime (a:=7) (f:=[(2, 1), (37, 1), (54225887, 1)]) (.cons p2 (.cons p37 (.cons p54225887 .nil))) (by decide +kernel)
private theorem p4012715789 : Nat.Prime 4012715789 :=
  certified_prime (a:=2) (f:=[(2, 2), (59, 2), (97, 1), (2971, 1)]) (.cons p2 (.cons p59 (.cons p97 (.cons p2971 .nil)))) (by decide +kernel)
private theorem row15835 : Covered 15835 15836 :=
  one (certified_pair (j:=15835) (d:=75) p4012715639 p4012715789 (by decide +kernel))
private theorem p738811 : Nat.Prime 738811 :=
  certified_prime (a:=14) (f:=[(2, 1), (3, 2), (5, 1), (8209, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p8209 .nil)))) (by decide +kernel)
private theorem p20686709 : Nat.Prime 20686709 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (738811, 1)]) (.cons p2 (.cons p7 (.cons p738811 .nil))) (by decide +kernel)
private theorem p4013221547 : Nat.Prime 4013221547 :=
  certified_prime (a:=2) (f:=[(2, 1), (97, 1), (20686709, 1)]) (.cons p2 (.cons p97 (.cons p20686709 .nil))) (by decide +kernel)
private theorem p8431 : Nat.Prime 8431 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (281, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p281 .nil)))) (by decide +kernel)
private theorem p4013223449 : Nat.Prime 4013223449 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (23, 1), (199, 1), (8431, 1)]) (.cons p2 (.cons p13 (.cons p23 (.cons p199 (.cons p8431 .nil))))) (by decide +kernel)
private theorem row15836 : Covered 15836 15837 :=
  one (certified_pair (j:=15836) (d:=951) p4013221547 p4013223449 (by decide +kernel))
private theorem p234721 : Nat.Prime 234721 :=
  certified_prime (a:=13) (f:=[(2, 5), (3, 2), (5, 1), (163, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p163 .nil)))) (by decide +kernel)
private theorem p44596991 : Nat.Prime 44596991 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (19, 1), (234721, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p234721 .nil)))) (by decide +kernel)
private theorem p4013729191 : Nat.Prime 4013729191 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (44596991, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p44596991 .nil)))) (by decide +kernel)
private theorem p15289 : Nat.Prime 15289 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (7, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p4013729437 : Nat.Prime 4013729437 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (131, 1), (167, 1), (15289, 1)]) (.cons p2 (.cons p3 (.cons p131 (.cons p167 (.cons p15289 .nil))))) (by decide +kernel)
private theorem row15837 : Covered 15837 15838 :=
  one (certified_pair (j:=15837) (d:=123) p4013729191 p4013729437 (by decide +kernel))
private theorem p15013 : Nat.Prime 15013 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (139, 1)]) (.cons p2 (.cons p3 (.cons p139 .nil))) (by decide +kernel)
private theorem p1003558999 : Nat.Prime 1003558999 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (857, 1), (15013, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p857 (.cons p15013 .nil))))) (by decide +kernel)
private theorem p4014235997 : Nat.Prime 4014235997 :=
  certified_prime (a:=2) (f:=[(2, 2), (1003558999, 1)]) (.cons p2 (.cons p1003558999 .nil)) (by decide +kernel)
private theorem p1483 : Nat.Prime 1483 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 .nil)))) (by decide +kernel)
private theorem p142369 : Nat.Prime 142369 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 1), (1483, 1)]) (.cons p2 (.cons p3 (.cons p1483 .nil))) (by decide +kernel)
private theorem p2007118163 : Nat.Prime 2007118163 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (19, 1), (53, 1), (142369, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p53 (.cons p142369 .nil))))) (by decide +kernel)
private theorem p4014236327 : Nat.Prime 4014236327 :=
  certified_prime (a:=5) (f:=[(2, 1), (2007118163, 1)]) (.cons p2 (.cons p2007118163 .nil)) (by decide +kernel)
private theorem row15838 : Covered 15838 15839 :=
  one (certified_pair (j:=15838) (d:=165) p4014235997 p4014236327 (by decide +kernel))
private theorem p87277 : Nat.Prime 87277 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (1039, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1039 .nil)))) (by decide +kernel)
private theorem p4014743 : Nat.Prime 4014743 :=
  certified_prime (a:=5) (f:=[(2, 1), (23, 1), (87277, 1)]) (.cons p2 (.cons p23 (.cons p87277 .nil))) (by decide +kernel)
private theorem p200737151 : Nat.Prime 200737151 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 2), (4014743, 1)]) (.cons p2 (.cons p5 (.cons p4014743 .nil))) (by decide +kernel)
private theorem p4014743021 : Nat.Prime 4014743021 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (200737151, 1)]) (.cons p2 (.cons p5 (.cons p200737151 .nil))) (by decide +kernel)
private theorem p310883 : Nat.Prime 310883 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (13, 1), (1087, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p1087 .nil)))) (by decide +kernel)
private theorem p4014743063 : Nat.Prime 4014743063 :=
  certified_prime (a:=7) (f:=[(2, 1), (11, 1), (587, 1), (310883, 1)]) (.cons p2 (.cons p11 (.cons p587 (.cons p310883 .nil)))) (by decide +kernel)
private theorem row15839 : Covered 15839 15840 :=
  one (certified_pair (j:=15839) (d:=21) p4014743021 p4014743063 (by decide +kernel))
private theorem p10559 : Nat.Prime 10559 :=
  certified_prime (a:=23) (f:=[(2, 1), (5279, 1)]) (.cons p2 (.cons p5279 .nil)) (by decide +kernel)
private theorem p31867063 : Nat.Prime 31867063 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (503, 1), (10559, 1)]) (.cons p2 (.cons p3 (.cons p503 (.cons p10559 .nil)))) (by decide +kernel)
private theorem p4015249939 : Nat.Prime 4015249939 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (31867063, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31867063 .nil)))) (by decide +kernel)
private theorem p4015249969 : Nat.Prime 4015249969 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (67, 1), (619, 1), (2017, 1)]) (.cons p2 (.cons p3 (.cons p67 (.cons p619 (.cons p2017 .nil))))) (by decide +kernel)
private theorem row15840 : Covered 15840 15841 :=
  one (certified_pair (j:=15840) (d:=15) p4015249939 p4015249969 (by decide +kernel))
private theorem p3510277 : Nat.Prime 3510277 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (11, 1), (29, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p29 (.cons p131 .nil)))))) (by decide +kernel)
private theorem p4015756889 : Nat.Prime 4015756889 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (13, 1), (3510277, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p3510277 .nil)))) (by decide +kernel)
private theorem p56509 : Nat.Prime 56509 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (17, 1), (277, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p277 .nil)))) (by decide +kernel)
private theorem p3051487 : Nat.Prime 3051487 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 3), (56509, 1)]) (.cons p2 (.cons p3 (.cons p56509 .nil))) (by decide +kernel)
private theorem p286839779 : Nat.Prime 286839779 :=
  certified_prime (a:=2) (f:=[(2, 1), (47, 1), (3051487, 1)]) (.cons p2 (.cons p47 (.cons p3051487 .nil))) (by decide +kernel)
private theorem p4015756907 : Nat.Prime 4015756907 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (286839779, 1)]) (.cons p2 (.cons p7 (.cons p286839779 .nil))) (by decide +kernel)
private theorem row15841 : Covered 15841 15842 :=
  one (certified_pair (j:=15841) (d:=9) p4015756889 p4015756907 (by decide +kernel))
private theorem p7489 : Nat.Prime 7489 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p74891 : Nat.Prime 74891 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7489, 1)]) (.cons p2 (.cons p5 (.cons p7489 .nil))) (by decide +kernel)
private theorem p449347 : Nat.Prime 449347 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (74891, 1)]) (.cons p2 (.cons p3 (.cons p74891 .nil))) (by decide +kernel)
private theorem p4016263487 : Nat.Prime 4016263487 :=
  certified_prime (a:=5) (f:=[(2, 1), (41, 1), (109, 1), (449347, 1)]) (.cons p2 (.cons p41 (.cons p109 (.cons p449347 .nil)))) (by decide +kernel)
private theorem p1447 : Nat.Prime 1447 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (241, 1)]) (.cons p2 (.cons p3 (.cons p241 .nil))) (by decide +kernel)
private theorem p4016264261 : Nat.Prime 4016264261 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (107, 1), (1297, 1), (1447, 1)]) (.cons p2 (.cons p5 (.cons p107 (.cons p1297 (.cons p1447 .nil))))) (by decide +kernel)
private theorem row15842 : Covered 15842 15843 :=
  one (certified_pair (j:=15842) (d:=387) p4016263487 p4016264261 (by decide +kernel))
private theorem p1328297 : Nat.Prime 1328297 :=
  certified_prime (a:=3) (f:=[(2, 3), (23, 1), (7219, 1)]) (.cons p2 (.cons p23 (.cons p7219 .nil))) (by decide +kernel)
private theorem p7969783 : Nat.Prime 7969783 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1328297, 1)]) (.cons p2 (.cons p3 (.cons p1328297 .nil))) (by decide +kernel)
private theorem p4016770633 : Nat.Prime 4016770633 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (7, 1), (7969783, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p7969783 .nil)))) (by decide +kernel)
private theorem p4016771131 : Nat.Prime 4016771131 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (211, 1), (487, 1), (1303, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p211 (.cons p487 (.cons p1303 .nil)))))) (by decide +kernel)
private theorem row15843 : Covered 15843 15844 :=
  one (certified_pair (j:=15843) (d:=249) p4016770633 p4016771131 (by decide +kernel))
private theorem p4414591 : Nat.Prime 4414591 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (181, 1), (271, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p181 (.cons p271 .nil))))) (by decide +kernel)
private theorem p4017277811 : Nat.Prime 4017277811 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (13, 1), (4414591, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p4414591 .nil))))) (by decide +kernel)
private theorem p4517 : Nat.Prime 4517 :=
  certified_prime (a:=2) (f:=[(2, 2), (1129, 1)]) (.cons p2 (.cons p1129 .nil)) (by decide +kernel)
private theorem p36137 : Nat.Prime 36137 :=
  certified_prime (a:=3) (f:=[(2, 3), (4517, 1)]) (.cons p2 (.cons p4517 .nil)) (by decide +kernel)
private theorem p251079877 : Nat.Prime 251079877 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (193, 1), (36137, 1)]) (.cons p2 (.cons p3 (.cons p193 (.cons p36137 .nil)))) (by decide +kernel)
private theorem p4017278033 : Nat.Prime 4017278033 :=
  certified_prime (a:=3) (f:=[(2, 4), (251079877, 1)]) (.cons p2 (.cons p251079877 .nil)) (by decide +kernel)
private theorem row15844 : Covered 15844 15845 :=
  one (certified_pair (j:=15844) (d:=111) p4017277811 p4017278033 (by decide +kernel))
private theorem p8659019 : Nat.Prime 8659019 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 2), (71, 1), (211, 1)]) (.cons p2 (.cons p17 (.cons p71 (.cons p211 .nil)))) (by decide +kernel)
private theorem p4017784817 : Nat.Prime 4017784817 :=
  certified_prime (a:=3) (f:=[(2, 4), (29, 1), (8659019, 1)]) (.cons p2 (.cons p29 (.cons p8659019 .nil))) (by decide +kernel)
private theorem p6991 : Nat.Prime 6991 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (233, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p233 .nil)))) (by decide +kernel)
private theorem p69911 : Nat.Prime 69911 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (6991, 1)]) (.cons p2 (.cons p5 (.cons p6991 .nil))) (by decide +kernel)
private theorem p4017785171 : Nat.Prime 4017785171 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (821, 1), (69911, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p821 (.cons p69911 .nil))))) (by decide +kernel)
private theorem row15845 : Covered 15845 15846 :=
  one (certified_pair (j:=15845) (d:=177) p4017784817 p4017785171 (by decide +kernel))
private theorem p334857671 : Nat.Prime 334857671 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (7, 2), (17, 1), (61, 1), (659, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 (.cons p61 (.cons p659 .nil)))))) (by decide +kernel)
private theorem p4018292053 : Nat.Prime 4018292053 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (334857671, 1)]) (.cons p2 (.cons p3 (.cons p334857671 .nil))) (by decide +kernel)
private theorem p2953 : Nat.Prime 2953 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 2), (41, 1)]) (.cons p2 (.cons p3 (.cons p41 .nil))) (by decide +kernel)
private theorem p29531 : Nat.Prime 29531 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (2953, 1)]) (.cons p2 (.cons p5 (.cons p2953 .nil))) (by decide +kernel)
private theorem p59063 : Nat.Prime 59063 :=
  certified_prime (a:=5) (f:=[(2, 1), (29531, 1)]) (.cons p2 (.cons p29531 .nil)) (by decide +kernel)
private theorem p4018292143 : Nat.Prime 4018292143 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (23, 1), (29, 1), (59063, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p23 (.cons p29 (.cons p59063 .nil)))))) (by decide +kernel)
private theorem row15846 : Covered 15846 15847 :=
  one (certified_pair (j:=15846) (d:=45) p4018292053 p4018292143 (by decide +kernel))
private theorem p12373 : Nat.Prime 12373 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1031, 1)]) (.cons p2 (.cons p3 (.cons p1031 .nil))) (by decide +kernel)
private theorem p123731 : Nat.Prime 123731 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (12373, 1)]) (.cons p2 (.cons p5 (.cons p12373 .nil))) (by decide +kernel)
private theorem p247463 : Nat.Prime 247463 :=
  certified_prime (a:=5) (f:=[(2, 1), (123731, 1)]) (.cons p2 (.cons p123731 .nil)) (by decide +kernel)
private theorem p502349891 : Nat.Prime 502349891 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (29, 1), (247463, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p29 (.cons p247463 .nil))))) (by decide +kernel)
private theorem p4018799129 : Nat.Prime 4018799129 :=
  certified_prime (a:=3) (f:=[(2, 3), (502349891, 1)]) (.cons p2 (.cons p502349891 .nil)) (by decide +kernel)
private theorem p126433 : Nat.Prime 126433 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 2), (439, 1)]) (.cons p2 (.cons p3 (.cons p439 .nil))) (by decide +kernel)
private theorem p4018799339 : Nat.Prime 4018799339 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (691, 1), (126433, 1)]) (.cons p2 (.cons p23 (.cons p691 (.cons p126433 .nil)))) (by decide +kernel)
private theorem row15847 : Covered 15847 15848 :=
  one (certified_pair (j:=15847) (d:=105) p4018799129 p4018799339 (by decide +kernel))
private theorem p32611 : Nat.Prime 32611 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (1087, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1087 .nil)))) (by decide +kernel)
private theorem p4019305751 : Nat.Prime 4019305751 :=
  certified_prime (a:=26) (f:=[(2, 1), (5, 3), (17, 1), (29, 1), (32611, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p29 (.cons p32611 .nil))))) (by decide +kernel)
private theorem p877 : Nat.Prime 877 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p73 .nil))) (by decide +kernel)
private theorem p15787 : Nat.Prime 15787 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (877, 1)]) (.cons p2 (.cons p3 (.cons p877 .nil))) (by decide +kernel)
private theorem p63649 : Nat.Prime 63649 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 2), (13, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 .nil)))) (by decide +kernel)
private theorem p4019307053 : Nat.Prime 4019307053 :=
  certified_prime (a:=2) (f:=[(2, 2), (15787, 1), (63649, 1)]) (.cons p2 (.cons p15787 (.cons p63649 .nil))) (by decide +kernel)
private theorem row15848 : Covered 15848 15849 :=
  one (certified_pair (j:=15848) (d:=651) p4019305751 p4019307053 (by decide +kernel))
private theorem p13297 : Nat.Prime 13297 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (277, 1)]) (.cons p2 (.cons p3 (.cons p277 .nil))) (by decide +kernel)
private theorem p53189 : Nat.Prime 53189 :=
  certified_prime (a:=2) (f:=[(2, 2), (13297, 1)]) (.cons p2 (.cons p13297 .nil)) (by decide +kernel)
private theorem p9999533 : Nat.Prime 9999533 :=
  certified_prime (a:=2) (f:=[(2, 2), (47, 1), (53189, 1)]) (.cons p2 (.cons p47 (.cons p53189 .nil))) (by decide +kernel)
private theorem p4019812267 : Nat.Prime 4019812267 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (67, 1), (9999533, 1)]) (.cons p2 (.cons p3 (.cons p67 (.cons p9999533 .nil)))) (by decide +kernel)
private theorem p168673 : Nat.Prime 168673 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (7, 1), (251, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p251 .nil)))) (by decide +kernel)
private theorem p4019814937 : Nat.Prime 4019814937 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (331, 1), (168673, 1)]) (.cons p2 (.cons p3 (.cons p331 (.cons p168673 .nil)))) (by decide +kernel)
private theorem row15849 : Covered 15849 15850 :=
  one (certified_pair (j:=15849) (d:=1335) p4019812267 p4019814937 (by decide +kernel))
private theorem p30851 : Nat.Prime 30851 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (617, 1)]) (.cons p2 (.cons p5 (.cons p617 .nil))) (by decide +kernel)
private theorem p61703 : Nat.Prime 61703 :=
  certified_prime (a:=5) (f:=[(2, 1), (30851, 1)]) (.cons p2 (.cons p30851 .nil)) (by decide +kernel)
private theorem p4020320669 : Nat.Prime 4020320669 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (13, 1), (179, 1), (61703, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p179 (.cons p61703 .nil))))) (by decide +kernel)
private theorem p4020320999 : Nat.Prime 4020320999 :=
  certified_prime (a:=7) (f:=[(2, 1), (19, 1), (163, 1), (433, 1), (1499, 1)]) (.cons p2 (.cons p19 (.cons p163 (.cons p433 (.cons p1499 .nil))))) (by decide +kernel)
private theorem row15850 : Covered 15850 15851 :=
  one (certified_pair (j:=15850) (d:=165) p4020320669 p4020320999 (by decide +kernel))
private theorem p15859 : Nat.Prime 15859 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (881, 1)]) (.cons p2 (.cons p3 (.cons p881 .nil))) (by decide +kernel)
private theorem p1005206857 : Nat.Prime 1005206857 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (19, 1), (139, 1), (15859, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p139 (.cons p15859 .nil))))) (by decide +kernel)
private theorem p4020827429 : Nat.Prime 4020827429 :=
  certified_prime (a:=2) (f:=[(2, 2), (1005206857, 1)]) (.cons p2 (.cons p1005206857 .nil)) (by decide +kernel)
private theorem p37243 : Nat.Prime 37243 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (2069, 1)]) (.cons p2 (.cons p3 (.cons p2069 .nil))) (by decide +kernel)
private theorem p4020828767 : Nat.Prime 4020828767 :=
  certified_prime (a:=5) (f:=[(2, 1), (23, 1), (2347, 1), (37243, 1)]) (.cons p2 (.cons p23 (.cons p2347 (.cons p37243 .nil)))) (by decide +kernel)
private theorem row15851 : Covered 15851 15852 :=
  one (certified_pair (j:=15851) (d:=669) p4020827429 p4020828767 (by decide +kernel))
private theorem p23893 : Nat.Prime 23893 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (11, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p181 .nil)))) (by decide +kernel)
private theorem p28051 : Nat.Prime 28051 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 2), (11, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p17 .nil))))) (by decide +kernel)
private theorem p4021335259 : Nat.Prime 4021335259 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23893, 1), (28051, 1)]) (.cons p2 (.cons p3 (.cons p23893 (.cons p28051 .nil)))) (by decide +kernel)
private theorem p92419 : Nat.Prime 92419 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (73, 1), (211, 1)]) (.cons p2 (.cons p3 (.cons p73 (.cons p211 .nil)))) (by decide +kernel)
private theorem p4021335529 : Nat.Prime 4021335529 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (7, 2), (37, 1), (92419, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p37 (.cons p92419 .nil))))) (by decide +kernel)
private theorem row15852 : Covered 15852 15853 :=
  one (certified_pair (j:=15852) (d:=135) p4021335259 p4021335529 (by decide +kernel))
private theorem p28283 : Nat.Prime 28283 :=
  certified_prime (a:=2) (f:=[(2, 1), (79, 1), (179, 1)]) (.cons p2 (.cons p79 (.cons p179 .nil))) (by decide +kernel)
private theorem p402184261 : Nat.Prime 402184261 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (5, 1), (79, 1), (28283, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p79 (.cons p28283 .nil))))) (by decide +kernel)
private theorem p4021842611 : Nat.Prime 4021842611 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (402184261, 1)]) (.cons p2 (.cons p5 (.cons p402184261 .nil))) (by decide +kernel)
private theorem p1321 : Nat.Prime 1321 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p7927 : Nat.Prime 7927 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1321, 1)]) (.cons p2 (.cons p3 (.cons p1321 .nil))) (by decide +kernel)
private theorem p35909311 : Nat.Prime 35909311 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (151, 1), (7927, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p151 (.cons p7927 .nil))))) (by decide +kernel)
private theorem p4021842833 : Nat.Prime 4021842833 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (35909311, 1)]) (.cons p2 (.cons p7 (.cons p35909311 .nil))) (by decide +kernel)
private theorem row15853 : Covered 15853 15854 :=
  one (certified_pair (j:=15853) (d:=111) p4021842611 p4021842833 (by decide +kernel))
private theorem p38459 : Nat.Prime 38459 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (41, 1), (67, 1)]) (.cons p2 (.cons p7 (.cons p41 (.cons p67 .nil)))) (by decide +kernel)
private theorem p4022349893 : Nat.Prime 4022349893 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (2377, 1), (38459, 1)]) (.cons p2 (.cons p11 (.cons p2377 (.cons p38459 .nil)))) (by decide +kernel)
private theorem p402235027 : Nat.Prime 402235027 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (113, 1), (383, 1), (1549, 1)]) (.cons p2 (.cons p3 (.cons p113 (.cons p383 (.cons p1549 .nil))))) (by decide +kernel)
private theorem p4022350271 : Nat.Prime 4022350271 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (402235027, 1)]) (.cons p2 (.cons p5 (.cons p402235027 .nil))) (by decide +kernel)
private theorem row15854 : Covered 15854 15855 :=
  one (certified_pair (j:=15854) (d:=189) p4022349893 p4022350271 (by decide +kernel))
private theorem p10567 : Nat.Prime 10567 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (587, 1)]) (.cons p2 (.cons p3 (.cons p587 .nil))) (by decide +kernel)
private theorem p14899471 : Nat.Prime 14899471 :=
  certified_prime (a:=15) (f:=[(2, 1), (3, 1), (5, 1), (47, 1), (10567, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p47 (.cons p10567 .nil))))) (by decide +kernel)
private theorem p4022857171 : Nat.Prime 4022857171 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (5, 1), (14899471, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p14899471 .nil)))) (by decide +kernel)
private theorem p23203 : Nat.Prime 23203 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (1289, 1)]) (.cons p2 (.cons p3 (.cons p1289 .nil))) (by decide +kernel)
private theorem p278437 : Nat.Prime 278437 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (23203, 1)]) (.cons p2 (.cons p3 (.cons p23203 .nil))) (by decide +kernel)
private theorem p4022857777 : Nat.Prime 4022857777 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (7, 1), (43, 1), (278437, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p43 (.cons p278437 .nil))))) (by decide +kernel)
private theorem row15855 : Covered 15855 15856 :=
  one (certified_pair (j:=15855) (d:=303) p4022857171 p4022857777 (by decide +kernel))
private theorem p20681 : Nat.Prime 20681 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (11, 1), (47, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p47 .nil)))) (by decide +kernel)
private theorem p1005841117 : Nat.Prime 1005841117 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (7, 1), (193, 1), (20681, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p193 (.cons p20681 .nil))))) (by decide +kernel)
private theorem p4023364469 : Nat.Prime 4023364469 :=
  certified_prime (a:=2) (f:=[(2, 2), (1005841117, 1)]) (.cons p2 (.cons p1005841117 .nil)) (by decide +kernel)
private theorem p25169 : Nat.Prime 25169 :=
  certified_prime (a:=3) (f:=[(2, 4), (11, 2), (13, 1)]) (.cons p2 (.cons p11 (.cons p13 .nil))) (by decide +kernel)
private theorem p4023365327 : Nat.Prime 4023365327 :=
  certified_prime (a:=5) (f:=[(2, 1), (257, 1), (311, 1), (25169, 1)]) (.cons p2 (.cons p257 (.cons p311 (.cons p25169 .nil)))) (by decide +kernel)
private theorem row15856 : Covered 15856 15857 :=
  one (certified_pair (j:=15856) (d:=429) p4023364469 p4023365327 (by decide +kernel))
private theorem p83639 : Nat.Prime 83639 :=
  certified_prime (a:=19) (f:=[(2, 1), (19, 1), (31, 1), (71, 1)]) (.cons p2 (.cons p19 (.cons p31 (.cons p71 .nil)))) (by decide +kernel)
private theorem p4023872291 : Nat.Prime 4023872291 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (17, 1), (283, 1), (83639, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p283 (.cons p83639 .nil))))) (by decide +kernel)
private theorem p11491 : Nat.Prime 11491 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (383, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p383 .nil)))) (by decide +kernel)
private theorem p4023872417 : Nat.Prime 4023872417 :=
  certified_prime (a:=3) (f:=[(2, 5), (31, 1), (353, 1), (11491, 1)]) (.cons p2 (.cons p31 (.cons p353 (.cons p11491 .nil)))) (by decide +kernel)
private theorem row15857 : Covered 15857 15858 :=
  one (certified_pair (j:=15857) (d:=63) p4023872291 p4023872417 (by decide +kernel))
private theorem p1360507 : Nat.Prime 1360507 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (29, 1), (1117, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 (.cons p1117 .nil))))) (by decide +kernel)
private theorem p4024379707 : Nat.Prime 4024379707 :=
  certified_prime (a:=18) (f:=[(2, 1), (3, 1), (17, 1), (29, 1), (1360507, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p29 (.cons p1360507 .nil))))) (by decide +kernel)
private theorem p22541 : Nat.Prime 22541 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (7, 2), (23, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p23 .nil)))) (by decide +kernel)
private theorem p4024379977 : Nat.Prime 4024379977 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (43, 1), (173, 1), (22541, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p173 (.cons p22541 .nil))))) (by decide +kernel)
private theorem row15858 : Covered 15858 15859 :=
  one (certified_pair (j:=15858) (d:=135) p4024379707 p4024379977 (by decide +kernel))
private theorem p1912969 : Nat.Prime 1912969 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 2), (163, 2)]) (.cons p2 (.cons p3 (.cons p163 .nil))) (by decide +kernel)
private theorem p4024886777 : Nat.Prime 4024886777 :=
  certified_prime (a:=3) (f:=[(2, 3), (263, 1), (1912969, 1)]) (.cons p2 (.cons p263 (.cons p1912969 .nil))) (by decide +kernel)
private theorem p61441 : Nat.Prime 61441 :=
  certified_prime (a:=17) (f:=[(2, 12), (3, 1), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p368647 : Nat.Prime 368647 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (61441, 1)]) (.cons p2 (.cons p3 (.cons p61441 .nil))) (by decide +kernel)
private theorem p4024887947 : Nat.Prime 4024887947 :=
  certified_prime (a:=2) (f:=[(2, 1), (53, 1), (103, 1), (368647, 1)]) (.cons p2 (.cons p53 (.cons p103 (.cons p368647 .nil)))) (by decide +kernel)
private theorem row15859 : Covered 15859 15860 :=
  one (certified_pair (j:=15859) (d:=585) p4024886777 p4024887947 (by decide +kernel))
private theorem p217307 : Nat.Prime 217307 :=
  certified_prime (a:=2) (f:=[(2, 1), (179, 1), (607, 1)]) (.cons p2 (.cons p179 (.cons p607 .nil))) (by decide +kernel)
private theorem p4025394869 : Nat.Prime 4025394869 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (421, 1), (217307, 1)]) (.cons p2 (.cons p11 (.cons p421 (.cons p217307 .nil)))) (by decide +kernel)
private theorem p685057 : Nat.Prime 685057 :=
  certified_prime (a:=10) (f:=[(2, 10), (3, 1), (223, 1)]) (.cons p2 (.cons p3 (.cons p223 .nil))) (by decide +kernel)
private theorem p154822883 : Nat.Prime 154822883 :=
  certified_prime (a:=2) (f:=[(2, 1), (113, 1), (685057, 1)]) (.cons p2 (.cons p113 (.cons p685057 .nil))) (by decide +kernel)
private theorem p4025394959 : Nat.Prime 4025394959 :=
  certified_prime (a:=11) (f:=[(2, 1), (13, 1), (154822883, 1)]) (.cons p2 (.cons p13 (.cons p154822883 .nil))) (by decide +kernel)
private theorem row15860 : Covered 15860 15861 :=
  one (certified_pair (j:=15860) (d:=45) p4025394869 p4025394959 (by decide +kernel))
private theorem p670983743 : Nat.Prime 670983743 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (13, 2), (251, 1), (719, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p251 (.cons p719 .nil))))) (by decide +kernel)
private theorem p4025902459 : Nat.Prime 4025902459 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (670983743, 1)]) (.cons p2 (.cons p3 (.cons p670983743 .nil))) (by decide +kernel)
private theorem p7349 : Nat.Prime 7349 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (167, 1)]) (.cons p2 (.cons p11 (.cons p167 .nil))) (by decide +kernel)
private theorem p14699 : Nat.Prime 14699 :=
  certified_prime (a:=2) (f:=[(2, 1), (7349, 1)]) (.cons p2 (.cons p7349 .nil)) (by decide +kernel)
private theorem p176389 : Nat.Prime 176389 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (14699, 1)]) (.cons p2 (.cons p3 (.cons p14699 .nil))) (by decide +kernel)
private theorem p4025902537 : Nat.Prime 4025902537 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (317, 1), (176389, 1)]) (.cons p2 (.cons p3 (.cons p317 (.cons p176389 .nil)))) (by decide +kernel)
private theorem row15861 : Covered 15861 15862 :=
  one (certified_pair (j:=15861) (d:=39) p4025902459 p4025902537 (by decide +kernel))
private theorem p4026410051 : Nat.Prime 4026410051 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (13, 1), (17, 1), (463, 1), (787, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p17 (.cons p463 (.cons p787 .nil)))))) (by decide +kernel)
private theorem p3557 : Nat.Prime 3557 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (127, 1)]) (.cons p2 (.cons p7 (.cons p127 .nil))) (by decide +kernel)
private theorem p4026410177 : Nat.Prime 4026410177 :=
  certified_prime (a:=3) (f:=[(2, 6), (23, 1), (769, 1), (3557, 1)]) (.cons p2 (.cons p23 (.cons p769 (.cons p3557 .nil)))) (by decide +kernel)
private theorem row15862 : Covered 15862 15863 :=
  one (certified_pair (j:=15862) (d:=63) p4026410051 p4026410177 (by decide +kernel))
private theorem p402691771 : Nat.Prime 402691771 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 3), (5, 1), (13, 1), (47, 1), (2441, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p47 (.cons p2441 .nil)))))) (by decide +kernel)
private theorem p4026917711 : Nat.Prime 4026917711 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (402691771, 1)]) (.cons p2 (.cons p5 (.cons p402691771 .nil))) (by decide +kernel)
private theorem p20807 : Nat.Prime 20807 :=
  certified_prime (a:=5) (f:=[(2, 1), (101, 1), (103, 1)]) (.cons p2 (.cons p101 (.cons p103 .nil))) (by decide +kernel)
private theorem p291299 : Nat.Prime 291299 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (20807, 1)]) (.cons p2 (.cons p7 (.cons p20807 .nil))) (by decide +kernel)
private theorem p9321569 : Nat.Prime 9321569 :=
  certified_prime (a:=3) (f:=[(2, 5), (291299, 1)]) (.cons p2 (.cons p291299 .nil)) (by decide +kernel)
private theorem p1006729453 : Nat.Prime 1006729453 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (9321569, 1)]) (.cons p2 (.cons p3 (.cons p9321569 .nil))) (by decide +kernel)
private theorem p4026917813 : Nat.Prime 4026917813 :=
  certified_prime (a:=2) (f:=[(2, 2), (1006729453, 1)]) (.cons p2 (.cons p1006729453 .nil)) (by decide +kernel)
private theorem row15863 : Covered 15863 15864 :=
  one (certified_pair (j:=15863) (d:=51) p4026917711 p4026917813 (by decide +kernel))
private theorem p4027425301 : Nat.Prime 4027425301 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 4), (5, 2), (47, 1), (71, 1), (149, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p47 (.cons p71 (.cons p149 .nil)))))) (by decide +kernel)
private theorem p14281651 : Nat.Prime 14281651 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (5, 2), (71, 1), (149, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p71 (.cons p149 .nil))))) (by decide +kernel)
private theorem p4027425583 : Nat.Prime 4027425583 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (47, 1), (14281651, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p14281651 .nil)))) (by decide +kernel)
private theorem row15864 : Covered 15864 15865 :=
  one (certified_pair (j:=15864) (d:=141) p4027425301 p4027425583 (by decide +kernel))
private theorem p8677 : Nat.Prime 8677 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (241, 1)]) (.cons p2 (.cons p3 (.cons p241 .nil))) (by decide +kernel)
private theorem p86771 : Nat.Prime 86771 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (8677, 1)]) (.cons p2 (.cons p5 (.cons p8677 .nil))) (by decide +kernel)
private theorem p173543 : Nat.Prime 173543 :=
  certified_prime (a:=5) (f:=[(2, 1), (86771, 1)]) (.cons p2 (.cons p86771 .nil)) (by decide +kernel)
private theorem p4027933031 : Nat.Prime 4027933031 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 1), (11, 1), (211, 1), (173543, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p211 (.cons p173543 .nil))))) (by decide +kernel)
private theorem p19181 : Nat.Prime 19181 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (137, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p137 .nil)))) (by decide +kernel)
private theorem p4027933277 : Nat.Prime 4027933277 :=
  certified_prime (a:=2) (f:=[(2, 2), (47, 1), (1117, 1), (19181, 1)]) (.cons p2 (.cons p47 (.cons p1117 (.cons p19181 .nil)))) (by decide +kernel)
private theorem row15865 : Covered 15865 15866 :=
  one (certified_pair (j:=15865) (d:=123) p4027933031 p4027933277 (by decide +kernel))
private theorem p4985693 : Nat.Prime 4985693 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (157, 1), (467, 1)]) (.cons p2 (.cons p17 (.cons p157 (.cons p467 .nil)))) (by decide +kernel)
private theorem p9971387 : Nat.Prime 9971387 :=
  certified_prime (a:=2) (f:=[(2, 1), (4985693, 1)]) (.cons p2 (.cons p4985693 .nil)) (by decide +kernel)
private theorem p4028440349 : Nat.Prime 4028440349 :=
  certified_prime (a:=2) (f:=[(2, 2), (101, 1), (9971387, 1)]) (.cons p2 (.cons p101 (.cons p9971387 .nil))) (by decide +kernel)
private theorem p35491 : Nat.Prime 35491 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (13, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 .nil))))) (by decide +kernel)
private theorem p4028441447 : Nat.Prime 4028441447 :=
  certified_prime (a:=7) (f:=[(2, 1), (19, 1), (29, 1), (103, 1), (35491, 1)]) (.cons p2 (.cons p19 (.cons p29 (.cons p103 (.cons p35491 .nil))))) (by decide +kernel)
private theorem row15866 : Covered 15866 15867 :=
  one (certified_pair (j:=15866) (d:=549) p4028440349 p4028441447 (by decide +kernel))
private theorem p1969183 : Nat.Prime 1969183 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (31, 1), (3529, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p3529 .nil)))) (by decide +kernel)
private theorem p4028948419 : Nat.Prime 4028948419 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (31, 1), (1969183, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p31 (.cons p1969183 .nil))))) (by decide +kernel)
private theorem p6994703 : Nat.Prime 6994703 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (13, 1), (37, 1), (661, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p37 (.cons p661 .nil))))) (by decide +kernel)
private theorem p4028948929 : Nat.Prime 4028948929 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 2), (6994703, 1)]) (.cons p2 (.cons p3 (.cons p6994703 .nil))) (by decide +kernel)
private theorem row15867 : Covered 15867 15868 :=
  one (certified_pair (j:=15867) (d:=255) p4028948419 p4028948929 (by decide +kernel))
private theorem p4029456017 : Nat.Prime 4029456017 :=
  certified_prime (a:=3) (f:=[(2, 4), (53, 1), (61, 2), (1277, 1)]) (.cons p2 (.cons p53 (.cons p61 (.cons p1277 .nil)))) (by decide +kernel)
private theorem p41737 : Nat.Prime 41737 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (37, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p47 .nil)))) (by decide +kernel)
private theorem p251841059 : Nat.Prime 251841059 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (431, 1), (41737, 1)]) (.cons p2 (.cons p7 (.cons p431 (.cons p41737 .nil)))) (by decide +kernel)
private theorem p2014728473 : Nat.Prime 2014728473 :=
  certified_prime (a:=3) (f:=[(2, 3), (251841059, 1)]) (.cons p2 (.cons p251841059 .nil)) (by decide +kernel)
private theorem p4029456947 : Nat.Prime 4029456947 :=
  certified_prime (a:=2) (f:=[(2, 1), (2014728473, 1)]) (.cons p2 (.cons p2014728473 .nil)) (by decide +kernel)
private theorem row15868 : Covered 15868 15869 :=
  one (certified_pair (j:=15868) (d:=465) p4029456017 p4029456947 (by decide +kernel))
private theorem p9221 : Nat.Prime 9221 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (461, 1)]) (.cons p2 (.cons p5 (.cons p461 .nil))) (by decide +kernel)
private theorem p218521 : Nat.Prime 218521 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 2), (5, 1), (607, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p607 .nil)))) (by decide +kernel)
private theorem p4029964283 : Nat.Prime 4029964283 :=
  certified_prime (a:=2) (f:=[(2, 1), (9221, 1), (218521, 1)]) (.cons p2 (.cons p9221 (.cons p218521 .nil))) (by decide +kernel)
private theorem p148817 : Nat.Prime 148817 :=
  certified_prime (a:=3) (f:=[(2, 4), (71, 1), (131, 1)]) (.cons p2 (.cons p71 (.cons p131 .nil))) (by decide +kernel)
private theorem p4029964361 : Nat.Prime 4029964361 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (677, 1), (148817, 1)]) (.cons p2 (.cons p5 (.cons p677 (.cons p148817 .nil)))) (by decide +kernel)
private theorem row15869 : Covered 15869 15870 :=
  one (certified_pair (j:=15869) (d:=39) p4029964283 p4029964361 (by decide +kernel))
private theorem p649657 : Nat.Prime 649657 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (7, 1), (1289, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1289 .nil)))) (by decide +kernel)
private theorem p4030472029 : Nat.Prime 4030472029 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (47, 1), (649657, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p47 (.cons p649657 .nil))))) (by decide +kernel)
private theorem p2683 : Nat.Prime 2683 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (149, 1)]) (.cons p2 (.cons p3 (.cons p149 .nil))) (by decide +kernel)
private theorem p4030472359 : Nat.Prime 4030472359 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 5), (11, 1), (281, 1), (2683, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p281 (.cons p2683 .nil))))) (by decide +kernel)
private theorem row15870 : Covered 15870 15871 :=
  one (certified_pair (j:=15870) (d:=165) p4030472029 p4030472359 (by decide +kernel))
private theorem p7669 : Nat.Prime 7669 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (71, 1)]) (.cons p2 (.cons p3 (.cons p71 .nil))) (by decide +kernel)
private theorem p2015489891 : Nat.Prime 2015489891 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (41, 1), (641, 1), (7669, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p641 (.cons p7669 .nil))))) (by decide +kernel)
private theorem p4030979783 : Nat.Prime 4030979783 :=
  certified_prime (a:=5) (f:=[(2, 1), (2015489891, 1)]) (.cons p2 (.cons p2015489891 .nil)) (by decide +kernel)
private theorem p14193593 : Nat.Prime 14193593 :=
  certified_prime (a:=5) (f:=[(2, 3), (7, 1), (191, 1), (1327, 1)]) (.cons p2 (.cons p7 (.cons p191 (.cons p1327 .nil)))) (by decide +kernel)
private theorem p4030980413 : Nat.Prime 4030980413 :=
  certified_prime (a:=2) (f:=[(2, 2), (71, 1), (14193593, 1)]) (.cons p2 (.cons p71 (.cons p14193593 .nil))) (by decide +kernel)
private theorem row15871 : Covered 15871 15872 :=
  one (certified_pair (j:=15871) (d:=315) p4030979783 p4030980413 (by decide +kernel))

theorem block15360 : Covered 15360 15872 :=
  (join (join (join (join (join (join (join (join (join row15360 row15361) (join row15362 row15363)) (join (join row15364 row15365) (join row15366 row15367))) (join (join (join row15368 row15369) (join row15370 row15371)) (join (join row15372 row15373) (join row15374 row15375)))) (join (join (join (join row15376 row15377) (join row15378 row15379)) (join (join row15380 row15381) (join row15382 row15383))) (join (join (join row15384 row15385) (join row15386 row15387)) (join (join row15388 row15389) (join row15390 row15391))))) (join (join (join (join (join row15392 row15393) (join row15394 row15395)) (join (join row15396 row15397) (join row15398 row15399))) (join (join (join row15400 row15401) (join row15402 row15403)) (join (join row15404 row15405) (join row15406 row15407)))) (join (join (join (join row15408 row15409) (join row15410 row15411)) (join (join row15412 row15413) (join row15414 row15415))) (join (join (join row15416 row15417) (join row15418 row15419)) (join (join row15420 row15421) (join row15422 row15423)))))) (join (join (join (join (join (join row15424 row15425) (join row15426 row15427)) (join (join row15428 row15429) (join row15430 row15431))) (join (join (join row15432 row15433) (join row15434 row15435)) (join (join row15436 row15437) (join row15438 row15439)))) (join (join (join (join row15440 row15441) (join row15442 row15443)) (join (join row15444 row15445) (join row15446 row15447))) (join (join (join row15448 row15449) (join row15450 row15451)) (join (join row15452 row15453) (join row15454 row15455))))) (join (join (join (join (join row15456 row15457) (join row15458 row15459)) (join (join row15460 row15461) (join row15462 row15463))) (join (join (join row15464 row15465) (join row15466 row15467)) (join (join row15468 row15469) (join row15470 row15471)))) (join (join (join (join row15472 row15473) (join row15474 row15475)) (join (join row15476 row15477) (join row15478 row15479))) (join (join (join row15480 row15481) (join row15482 row15483)) (join (join row15484 row15485) (join row15486 row15487))))))) (join (join (join (join (join (join (join row15488 row15489) (join row15490 row15491)) (join (join row15492 row15493) (join row15494 row15495))) (join (join (join row15496 row15497) (join row15498 row15499)) (join (join row15500 row15501) (join row15502 row15503)))) (join (join (join (join row15504 row15505) (join row15506 row15507)) (join (join row15508 row15509) (join row15510 row15511))) (join (join (join row15512 row15513) (join row15514 row15515)) (join (join row15516 row15517) (join row15518 row15519))))) (join (join (join (join (join row15520 row15521) (join row15522 row15523)) (join (join row15524 row15525) (join row15526 row15527))) (join (join (join row15528 row15529) (join row15530 row15531)) (join (join row15532 row15533) (join row15534 row15535)))) (join (join (join (join row15536 row15537) (join row15538 row15539)) (join (join row15540 row15541) (join row15542 row15543))) (join (join (join row15544 row15545) (join row15546 row15547)) (join (join row15548 row15549) (join row15550 row15551)))))) (join (join (join (join (join (join row15552 row15553) (join row15554 row15555)) (join (join row15556 row15557) (join row15558 row15559))) (join (join (join row15560 row15561) (join row15562 row15563)) (join (join row15564 row15565) (join row15566 row15567)))) (join (join (join (join row15568 row15569) (join row15570 row15571)) (join (join row15572 row15573) (join row15574 row15575))) (join (join (join row15576 row15577) (join row15578 row15579)) (join (join row15580 row15581) (join row15582 row15583))))) (join (join (join (join (join row15584 row15585) (join row15586 row15587)) (join (join row15588 row15589) (join row15590 row15591))) (join (join (join row15592 row15593) (join row15594 row15595)) (join (join row15596 row15597) (join row15598 row15599)))) (join (join (join (join row15600 row15601) (join row15602 row15603)) (join (join row15604 row15605) (join row15606 row15607))) (join (join (join row15608 row15609) (join row15610 row15611)) (join (join row15612 row15613) (join row15614 row15615)))))))) (join (join (join (join (join (join (join (join row15616 row15617) (join row15618 row15619)) (join (join row15620 row15621) (join row15622 row15623))) (join (join (join row15624 row15625) (join row15626 row15627)) (join (join row15628 row15629) (join row15630 row15631)))) (join (join (join (join row15632 row15633) (join row15634 row15635)) (join (join row15636 row15637) (join row15638 row15639))) (join (join (join row15640 row15641) (join row15642 row15643)) (join (join row15644 row15645) (join row15646 row15647))))) (join (join (join (join (join row15648 row15649) (join row15650 row15651)) (join (join row15652 row15653) (join row15654 row15655))) (join (join (join row15656 row15657) (join row15658 row15659)) (join (join row15660 row15661) (join row15662 row15663)))) (join (join (join (join row15664 row15665) (join row15666 row15667)) (join (join row15668 row15669) (join row15670 row15671))) (join (join (join row15672 row15673) (join row15674 row15675)) (join (join row15676 row15677) (join row15678 row15679)))))) (join (join (join (join (join (join row15680 row15681) (join row15682 row15683)) (join (join row15684 row15685) (join row15686 row15687))) (join (join (join row15688 row15689) (join row15690 row15691)) (join (join row15692 row15693) (join row15694 row15695)))) (join (join (join (join row15696 row15697) (join row15698 row15699)) (join (join row15700 row15701) (join row15702 row15703))) (join (join (join row15704 row15705) (join row15706 row15707)) (join (join row15708 row15709) (join row15710 row15711))))) (join (join (join (join (join row15712 row15713) (join row15714 row15715)) (join (join row15716 row15717) (join row15718 row15719))) (join (join (join row15720 row15721) (join row15722 row15723)) (join (join row15724 row15725) (join row15726 row15727)))) (join (join (join (join row15728 row15729) (join row15730 row15731)) (join (join row15732 row15733) (join row15734 row15735))) (join (join (join row15736 row15737) (join row15738 row15739)) (join (join row15740 row15741) (join row15742 row15743))))))) (join (join (join (join (join (join (join row15744 row15745) (join row15746 row15747)) (join (join row15748 row15749) (join row15750 row15751))) (join (join (join row15752 row15753) (join row15754 row15755)) (join (join row15756 row15757) (join row15758 row15759)))) (join (join (join (join row15760 row15761) (join row15762 row15763)) (join (join row15764 row15765) (join row15766 row15767))) (join (join (join row15768 row15769) (join row15770 row15771)) (join (join row15772 row15773) (join row15774 row15775))))) (join (join (join (join (join row15776 row15777) (join row15778 row15779)) (join (join row15780 row15781) (join row15782 row15783))) (join (join (join row15784 row15785) (join row15786 row15787)) (join (join row15788 row15789) (join row15790 row15791)))) (join (join (join (join row15792 row15793) (join row15794 row15795)) (join (join row15796 row15797) (join row15798 row15799))) (join (join (join row15800 row15801) (join row15802 row15803)) (join (join row15804 row15805) (join row15806 row15807)))))) (join (join (join (join (join (join row15808 row15809) (join row15810 row15811)) (join (join row15812 row15813) (join row15814 row15815))) (join (join (join row15816 row15817) (join row15818 row15819)) (join (join row15820 row15821) (join row15822 row15823)))) (join (join (join (join row15824 row15825) (join row15826 row15827)) (join (join row15828 row15829) (join row15830 row15831))) (join (join (join row15832 row15833) (join row15834 row15835)) (join (join row15836 row15837) (join row15838 row15839))))) (join (join (join (join (join row15840 row15841) (join row15842 row15843)) (join (join row15844 row15845) (join row15846 row15847))) (join (join (join row15848 row15849) (join row15850 row15851)) (join (join row15852 row15853) (join row15854 row15855)))) (join (join (join (join row15856 row15857) (join row15858 row15859)) (join (join row15860 row15861) (join row15862 row15863))) (join (join (join row15864 row15865) (join row15866 row15867)) (join (join row15868 row15869) (join row15870 row15871)))))))))

end Erdos470PrimePairs.Finite
