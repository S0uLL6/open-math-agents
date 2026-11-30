module
public import PairLucas

public section
namespace Erdos470PrimePairs.Finite

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

private theorem p2 : Nat.Prime 2 := by norm_num
private theorem p3 : Nat.Prime 3 := by norm_num
private theorem p11 : Nat.Prime 11 := by norm_num
private theorem p397 : Nat.Prime 397 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p2383 : Nat.Prime 2383 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (397, 1)]) (.cons p2 (.cons p3 (.cons p397 .nil))) (by decide +kernel)
private theorem p7 : Nat.Prime 7 := by norm_num
private theorem p71 : Nat.Prime 71 := by norm_num
private theorem p163 : Nat.Prime 163 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 4)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p972133 : Nat.Prime 972133 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (71, 1), (163, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p71 (.cons p163 .nil))))) (by decide +kernel)
private theorem p9266371757 : Nat.Prime 9266371757 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (2383, 1), (972133, 1)]) (.cons p2 (.cons p2383 (.cons p972133 .nil))) (by decide +kernel)
private theorem p17 : Nat.Prime 17 := by norm_num
private theorem p73 : Nat.Prime 73 := by norm_num
private theorem p877 : Nat.Prime 877 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p73 .nil))) (by decide +kernel)
private theorem p29819 : Nat.Prime 29819 :=
  certified_prime (a:=6) (f:=[(2, 1), (17, 1), (877, 1)]) (.cons p2 (.cons p17 (.cons p877 .nil))) (by decide +kernel)
private theorem p13 : Nat.Prime 13 := by norm_num
private theorem p83 : Nat.Prime 83 := by norm_num
private theorem p155377 : Nat.Prime 155377 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (13, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p83 .nil)))) (by decide +kernel)
private theorem p9266373527 : Nat.Prime 9266373527 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (29819, 1), (155377, 1)]) (.cons p2 (.cons p29819 (.cons p155377 .nil))) (by decide +kernel)
private theorem row24064 : Covered 24064 24065 :=
  one (certified_pair (j:=24064) (d:=885) p9266371757 p9266373527 (by decide +kernel))
private theorem p5 : Nat.Prime 5 := by norm_num
private theorem p131 : Nat.Prime 131 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p263 : Nat.Prime 263 :=
  certified_prime (a:=5) (f:=[(2, 1), (131, 1)]) (.cons p2 (.cons p131 .nil)) (by decide +kernel)
private theorem p1993 : Nat.Prime 1993 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p83 .nil))) (by decide +kernel)
private theorem p880907 : Nat.Prime 880907 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (17, 1), (1993, 1)]) (.cons p2 (.cons p13 (.cons p17 (.cons p1993 .nil)))) (by decide +kernel)
private theorem p9267141641 : Nat.Prime 9267141641 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 3), (5, 1), (263, 1), (880907, 1)]) (.cons p2 (.cons p5 (.cons p263 (.cons p880907 .nil)))) (by decide +kernel)
private theorem p19 : Nat.Prime 19 := by norm_num
private theorem p43 : Nat.Prime 43 := by norm_num
private theorem p15137 : Nat.Prime 15137 :=
  certified_prime (a:=3) (f:=[(2, 5), (11, 1), (43, 1)]) (.cons p2 (.cons p11 (.cons p43 .nil))) (by decide +kernel)
private theorem p89 : Nat.Prime 89 := by norm_num
private theorem p179 : Nat.Prime 179 :=
  certified_prime (a:=2) (f:=[(2, 1), (89, 1)]) (.cons p2 (.cons p89 .nil)) (by decide +kernel)
private theorem p16111 : Nat.Prime 16111 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (5, 1), (179, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p179 .nil)))) (by decide +kernel)
private theorem p9267143867 : Nat.Prime 9267143867 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (19, 1), (15137, 1), (16111, 1)]) (.cons p2 (.cons p19 (.cons p15137 (.cons p16111 .nil)))) (by decide +kernel)
private theorem row24065 : Covered 24065 24066 :=
  one (certified_pair (j:=24065) (d:=1113) p9267141641 p9267143867 (by decide +kernel))
private theorem p29 : Nat.Prime 29 := by norm_num
private theorem p23027 : Nat.Prime 23027 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (397, 1)]) (.cons p2 (.cons p29 (.cons p397 .nil))) (by decide +kernel)
private theorem p1796107 : Nat.Prime 1796107 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (23027, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p23027 .nil)))) (by decide +kernel)
private theorem p17961071 : Nat.Prime 17961071 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (1796107, 1)]) (.cons p2 (.cons p5 (.cons p1796107 .nil))) (by decide +kernel)
private theorem p9267912637 : Nat.Prime 9267912637 :=
  certified_prime_with_fuel (fuel:=34) (a:=17) (f:=[(2, 2), (3, 1), (43, 1), (17961071, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p17961071 .nil)))) (by decide +kernel)
private theorem p23 : Nat.Prime 23 := by norm_num
private theorem p53 : Nat.Prime 53 := by norm_num
private theorem p157 : Nat.Prime 157 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p1153 : Nat.Prime 1153 :=
  certified_prime (a:=5) (f:=[(2, 7), (3, 2)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p9267913159 : Nat.Prime 9267913159 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (23, 1), (53, 1), (157, 1), (1153, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 (.cons p53 (.cons p157 (.cons p1153 .nil))))))) (by decide +kernel)
private theorem row24066 : Covered 24066 24067 :=
  one (certified_pair (j:=24066) (d:=261) p9267912637 p9267913159 (by decide +kernel))
private theorem p67 : Nat.Prime 67 := by norm_num
private theorem p269 : Nat.Prime 269 :=
  certified_prime (a:=2) (f:=[(2, 2), (67, 1)]) (.cons p2 (.cons p67 .nil)) (by decide +kernel)
private theorem p103 : Nat.Prime 103 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p619 : Nat.Prime 619 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p103 .nil))) (by decide +kernel)
private theorem p13619 : Nat.Prime 13619 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (619, 1)]) (.cons p2 (.cons p11 (.cons p619 .nil))) (by decide +kernel)
private theorem p9268682831 : Nat.Prime 9268682831 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (11, 1), (23, 1), (269, 1), (13619, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p23 (.cons p269 (.cons p13619 .nil)))))) (by decide +kernel)
private theorem p47 : Nat.Prime 47 := by norm_num
private theorem p61 : Nat.Prime 61 := by norm_num
private theorem p1831 : Nat.Prime 1831 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p61 .nil)))) (by decide +kernel)
private theorem p127 : Nat.Prime 127 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p13463 : Nat.Prime 13463 :=
  certified_prime (a:=5) (f:=[(2, 1), (53, 1), (127, 1)]) (.cons p2 (.cons p53 (.cons p127 .nil))) (by decide +kernel)
private theorem p49301507 : Nat.Prime 49301507 :=
  certified_prime (a:=2) (f:=[(2, 1), (1831, 1), (13463, 1)]) (.cons p2 (.cons p1831 (.cons p13463 .nil))) (by decide +kernel)
private theorem p9268683317 : Nat.Prime 9268683317 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (47, 1), (49301507, 1)]) (.cons p2 (.cons p47 (.cons p49301507 .nil))) (by decide +kernel)
private theorem row24067 : Covered 24067 24068 :=
  one (certified_pair (j:=24067) (d:=243) p9268682831 p9268683317 (by decide +kernel))
private theorem p23297 : Nat.Prime 23297 :=
  certified_prime (a:=3) (f:=[(2, 8), (7, 1), (13, 1)]) (.cons p2 (.cons p7 (.cons p13 .nil))) (by decide +kernel)
private theorem p326159 : Nat.Prime 326159 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (23297, 1)]) (.cons p2 (.cons p7 (.cons p23297 .nil))) (by decide +kernel)
private theorem p652319 : Nat.Prime 652319 :=
  certified_prime (a:=13) (f:=[(2, 1), (326159, 1)]) (.cons p2 (.cons p326159 .nil)) (by decide +kernel)
private theorem p9269452991 : Nat.Prime 9269452991 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (7, 2), (29, 1), (652319, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p29 (.cons p652319 .nil))))) (by decide +kernel)
private theorem p101 : Nat.Prime 101 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p409 : Nat.Prime 409 :=
  certified_prime (a:=21) (f:=[(2, 3), (3, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p1637 : Nat.Prime 1637 :=
  certified_prime (a:=2) (f:=[(2, 2), (409, 1)]) (.cons p2 (.cons p409 .nil)) (by decide +kernel)
private theorem p2317363393 : Nat.Prime 2317363393 :=
  certified_prime (a:=10) (f:=[(2, 6), (3, 1), (73, 1), (101, 1), (1637, 1)]) (.cons p2 (.cons p3 (.cons p73 (.cons p101 (.cons p1637 .nil))))) (by decide +kernel)
private theorem p9269453573 : Nat.Prime 9269453573 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (2317363393, 1)]) (.cons p2 (.cons p2317363393 .nil)) (by decide +kernel)
private theorem row24068 : Covered 24068 24069 :=
  one (certified_pair (j:=24068) (d:=291) p9269452991 p9269453573 (by decide +kernel))
private theorem p941 : Nat.Prime 941 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (47, 1)]) (.cons p2 (.cons p5 (.cons p47 .nil))) (by decide +kernel)
private theorem p5647 : Nat.Prime 5647 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (941, 1)]) (.cons p2 (.cons p3 (.cons p941 .nil))) (by decide +kernel)
private theorem p90353 : Nat.Prime 90353 :=
  certified_prime (a:=3) (f:=[(2, 4), (5647, 1)]) (.cons p2 (.cons p5647 .nil)) (by decide +kernel)
private theorem p1807061 : Nat.Prime 1807061 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (90353, 1)]) (.cons p2 (.cons p5 (.cons p90353 .nil))) (by decide +kernel)
private theorem p9270222931 : Nat.Prime 9270222931 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 3), (5, 1), (19, 1), (1807061, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p1807061 .nil))))) (by decide +kernel)
private theorem p229 : Nat.Prime 229 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p19 .nil))) (by decide +kernel)
private theorem p251 : Nat.Prime 251 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 3)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p843361 : Nat.Prime 843361 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 1), (5, 1), (7, 1), (251, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p251 .nil))))) (by decide +kernel)
private theorem p9270224113 : Nat.Prime 9270224113 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 4), (3, 1), (229, 1), (843361, 1)]) (.cons p2 (.cons p3 (.cons p229 (.cons p843361 .nil)))) (by decide +kernel)
private theorem row24069 : Covered 24069 24070 :=
  one (certified_pair (j:=24069) (d:=591) p9270222931 p9270224113 (by decide +kernel))
private theorem p151 : Nat.Prime 151 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p31 : Nat.Prime 31 := by norm_num
private theorem p373 : Nat.Prime 373 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p3717319 : Nat.Prime 3717319 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (151, 1), (373, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p151 (.cons p373 .nil))))) (by decide +kernel)
private theorem p9270993587 : Nat.Prime 9270993587 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (29, 1), (43, 1), (3717319, 1)]) (.cons p2 (.cons p29 (.cons p43 (.cons p3717319 .nil)))) (by decide +kernel)
private theorem p683 : Nat.Prime 683 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (31, 1)]) (.cons p2 (.cons p11 (.cons p31 .nil))) (by decide +kernel)
private theorem p1367 : Nat.Prime 1367 :=
  certified_prime (a:=5) (f:=[(2, 1), (683, 1)]) (.cons p2 (.cons p683 .nil)) (by decide +kernel)
private theorem p113 : Nat.Prime 113 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p3391 : Nat.Prime 3391 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p113 .nil)))) (by decide +kernel)
private theorem p9270994001 : Nat.Prime 9270994001 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (5, 3), (1367, 1), (3391, 1)]) (.cons p2 (.cons p5 (.cons p1367 (.cons p3391 .nil)))) (by decide +kernel)
private theorem row24070 : Covered 24070 24071 :=
  one (certified_pair (j:=24070) (d:=207) p9270993587 p9270994001 (by decide +kernel))
private theorem p307 : Nat.Prime 307 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p191 : Nat.Prime 191 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 1), (19, 1)]) (.cons p2 (.cons p5 (.cons p19 .nil))) (by decide +kernel)
private theorem p3821 : Nat.Prime 3821 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (191, 1)]) (.cons p2 (.cons p5 (.cons p191 .nil))) (by decide +kernel)
private theorem p9271763489 : Nat.Prime 9271763489 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (13, 1), (19, 1), (307, 1), (3821, 1)]) (.cons p2 (.cons p13 (.cons p19 (.cons p307 (.cons p3821 .nil))))) (by decide +kernel)
private theorem p27329 : Nat.Prime 27329 :=
  certified_prime (a:=3) (f:=[(2, 6), (7, 1), (61, 1)]) (.cons p2 (.cons p7 (.cons p61 .nil))) (by decide +kernel)
private theorem p491923 : Nat.Prime 491923 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (27329, 1)]) (.cons p2 (.cons p3 (.cons p27329 .nil))) (by decide +kernel)
private theorem p4635882353 : Nat.Prime 4635882353 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (19, 1), (31, 1), (491923, 1)]) (.cons p2 (.cons p19 (.cons p31 (.cons p491923 .nil)))) (by decide +kernel)
private theorem p9271764707 : Nat.Prime 9271764707 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (4635882353, 1)]) (.cons p2 (.cons p4635882353 .nil)) (by decide +kernel)
private theorem row24071 : Covered 24071 24072 :=
  one (certified_pair (j:=24071) (d:=609) p9271763489 p9271764707 (by decide +kernel))
private theorem p677 : Nat.Prime 677 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 2)]) (.cons p2 (.cons p13 .nil)) (by decide +kernel)
private theorem p255907 : Nat.Prime 255907 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (7, 1), (677, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p677 .nil)))) (by decide +kernel)
private theorem p9272534239 : Nat.Prime 9272534239 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 3), (11, 1), (61, 1), (255907, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p61 (.cons p255907 .nil))))) (by decide +kernel)
private theorem p37 : Nat.Prime 37 := by norm_num
private theorem p401 : Nat.Prime 401 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 2)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p2983441 : Nat.Prime 2983441 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 1), (5, 1), (31, 1), (401, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 (.cons p401 .nil))))) (by decide +kernel)
private theorem p9272534629 : Nat.Prime 9272534629 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (37, 1), (2983441, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p37 (.cons p2983441 .nil))))) (by decide +kernel)
private theorem row24072 : Covered 24072 24073 :=
  one (certified_pair (j:=24072) (d:=195) p9272534239 p9272534629 (by decide +kernel))
private theorem p173 : Nat.Prime 173 :=
  certified_prime (a:=2) (f:=[(2, 2), (43, 1)]) (.cons p2 (.cons p43 .nil)) (by decide +kernel)
private theorem p347 : Nat.Prime 347 :=
  certified_prime (a:=2) (f:=[(2, 1), (173, 1)]) (.cons p2 (.cons p173 .nil)) (by decide +kernel)
private theorem p25679 : Nat.Prime 25679 :=
  certified_prime (a:=11) (f:=[(2, 1), (37, 1), (347, 1)]) (.cons p2 (.cons p37 (.cons p347 .nil))) (by decide +kernel)
private theorem p90281 : Nat.Prime 90281 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (37, 1), (61, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p61 .nil)))) (by decide +kernel)
private theorem p9273303197 : Nat.Prime 9273303197 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (25679, 1), (90281, 1)]) (.cons p2 (.cons p25679 (.cons p90281 .nil))) (by decide +kernel)
private theorem p11927 : Nat.Prime 11927 :=
  certified_prime (a:=5) (f:=[(2, 1), (67, 1), (89, 1)]) (.cons p2 (.cons p67 (.cons p89 .nil))) (by decide +kernel)
private theorem p572497 : Nat.Prime 572497 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (11927, 1)]) (.cons p2 (.cons p3 (.cons p11927 .nil))) (by decide +kernel)
private theorem p9273306407 : Nat.Prime 9273306407 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 1), (7, 1), (13, 1), (89, 1), (572497, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p89 (.cons p572497 .nil))))) (by decide +kernel)
private theorem row24073 : Covered 24073 24074 :=
  one (certified_pair (j:=24073) (d:=1605) p9273303197 p9273306407 (by decide +kernel))
private theorem p233 : Nat.Prime 233 :=
  certified_prime (a:=3) (f:=[(2, 3), (29, 1)]) (.cons p2 (.cons p29 .nil)) (by decide +kernel)
private theorem p2786681 : Nat.Prime 2786681 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (13, 1), (23, 1), (233, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p23 (.cons p233 .nil))))) (by decide +kernel)
private theorem p89173793 : Nat.Prime 89173793 :=
  certified_prime (a:=3) (f:=[(2, 5), (2786681, 1)]) (.cons p2 (.cons p2786681 .nil)) (by decide +kernel)
private theorem p9274074473 : Nat.Prime 9274074473 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (13, 1), (89173793, 1)]) (.cons p2 (.cons p13 (.cons p89173793 .nil))) (by decide +kernel)
private theorem p79 : Nat.Prime 79 := by norm_num
private theorem p647 : Nat.Prime 647 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (19, 1)]) (.cons p2 (.cons p17 (.cons p19 .nil))) (by decide +kernel)
private theorem p69877 : Nat.Prime 69877 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (647, 1)]) (.cons p2 (.cons p3 (.cons p647 .nil))) (by decide +kernel)
private theorem p22081133 : Nat.Prime 22081133 :=
  certified_prime (a:=2) (f:=[(2, 2), (79, 1), (69877, 1)]) (.cons p2 (.cons p79 (.cons p69877 .nil))) (by decide +kernel)
private theorem p132486799 : Nat.Prime 132486799 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (22081133, 1)]) (.cons p2 (.cons p3 (.cons p22081133 .nil))) (by decide +kernel)
private theorem p9274075931 : Nat.Prime 9274075931 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (132486799, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p132486799 .nil)))) (by decide +kernel)
private theorem row24074 : Covered 24074 24075 :=
  one (certified_pair (j:=24074) (d:=729) p9274074473 p9274075931 (by decide +kernel))
private theorem p41 : Nat.Prime 41 := by norm_num
private theorem p821 : Nat.Prime 821 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (41, 1)]) (.cons p2 (.cons p5 (.cons p41 .nil))) (by decide +kernel)
private theorem p1303 : Nat.Prime 1303 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (7, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 .nil)))) (by decide +kernel)
private theorem p9274845211 : Nat.Prime 9274845211 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (17, 2), (821, 1), (1303, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p821 (.cons p1303 .nil)))))) (by decide +kernel)
private theorem p167 : Nat.Prime 167 :=
  certified_prime (a:=5) (f:=[(2, 1), (83, 1)]) (.cons p2 (.cons p83 .nil)) (by decide +kernel)
private theorem p2339 : Nat.Prime 2339 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (167, 1)]) (.cons p2 (.cons p7 (.cons p167 .nil))) (by decide +kernel)
private theorem p59 : Nat.Prime 59 := by norm_num
private theorem p11801 : Nat.Prime 11801 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (59, 1)]) (.cons p2 (.cons p5 (.cons p59 .nil))) (by decide +kernel)
private theorem p23603 : Nat.Prime 23603 :=
  certified_prime (a:=2) (f:=[(2, 1), (11801, 1)]) (.cons p2 (.cons p11801 .nil)) (by decide +kernel)
private theorem p9274846057 : Nat.Prime 9274846057 :=
  certified_prime_with_fuel (fuel:=34) (a:=15) (f:=[(2, 3), (3, 1), (7, 1), (2339, 1), (23603, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p2339 (.cons p23603 .nil))))) (by decide +kernel)
private theorem row24075 : Covered 24075 24076 :=
  one (certified_pair (j:=24075) (d:=423) p9274845211 p9274846057 (by decide +kernel))
private theorem p1609 : Nat.Prime 1609 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p67 .nil))) (by decide +kernel)
private theorem p239 : Nat.Prime 239 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p7 (.cons p17 .nil))) (by decide +kernel)
private theorem p479 : Nat.Prime 479 :=
  certified_prime (a:=13) (f:=[(2, 1), (239, 1)]) (.cons p2 (.cons p239 .nil)) (by decide +kernel)
private theorem p3833 : Nat.Prime 3833 :=
  certified_prime (a:=3) (f:=[(2, 3), (479, 1)]) (.cons p2 (.cons p479 .nil)) (by decide +kernel)
private theorem p1159451837 : Nat.Prime 1159451837 :=
  certified_prime (a:=2) (f:=[(2, 2), (47, 1), (1609, 1), (3833, 1)]) (.cons p2 (.cons p47 (.cons p1609 (.cons p3833 .nil)))) (by decide +kernel)
private theorem p9275614697 : Nat.Prime 9275614697 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (1159451837, 1)]) (.cons p2 (.cons p1159451837 .nil)) (by decide +kernel)
private theorem p107 : Nat.Prime 107 :=
  certified_prime (a:=2) (f:=[(2, 1), (53, 1)]) (.cons p2 (.cons p53 .nil)) (by decide +kernel)
private theorem p491 : Nat.Prime 491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 2)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p97 : Nat.Prime 97 := by norm_num
private theorem p12611 : Nat.Prime 12611 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (13, 1), (97, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p97 .nil)))) (by decide +kernel)
private theorem p9275617499 : Nat.Prime 9275617499 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (107, 1), (491, 1), (12611, 1)]) (.cons p2 (.cons p7 (.cons p107 (.cons p491 (.cons p12611 .nil))))) (by decide +kernel)
private theorem row24076 : Covered 24076 24077 :=
  one (certified_pair (j:=24076) (d:=1401) p9275614697 p9275617499 (by decide +kernel))
private theorem p219041 : Nat.Prime 219041 :=
  certified_prime (a:=6) (f:=[(2, 5), (5, 1), (37, 2)]) (.cons p2 (.cons p5 (.cons p37 .nil))) (by decide +kernel)
private theorem p9276386351 : Nat.Prime 9276386351 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 2), (7, 1), (11, 2), (219041, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p219041 .nil))))) (by decide +kernel)
private theorem p181 : Nat.Prime 181 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p223 : Nat.Prime 223 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p37 .nil))) (by decide +kernel)
private theorem p12812689 : Nat.Prime 12812689 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 3), (7, 1), (19, 1), (223, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p223 .nil))))) (by decide +kernel)
private theorem p9276386837 : Nat.Prime 9276386837 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (181, 1), (12812689, 1)]) (.cons p2 (.cons p181 (.cons p12812689 .nil))) (by decide +kernel)
private theorem row24077 : Covered 24077 24078 :=
  one (certified_pair (j:=24077) (d:=243) p9276386351 p9276386837 (by decide +kernel))
private theorem p3319 : Nat.Prime 3319 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (7, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p79 .nil)))) (by decide +kernel)
private theorem p33191 : Nat.Prime 33191 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (3319, 1)]) (.cons p2 (.cons p5 (.cons p3319 .nil))) (by decide +kernel)
private theorem p66383 : Nat.Prime 66383 :=
  certified_prime (a:=5) (f:=[(2, 1), (33191, 1)]) (.cons p2 (.cons p33191 .nil)) (by decide +kernel)
private theorem p257698807 : Nat.Prime 257698807 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (647, 1), (66383, 1)]) (.cons p2 (.cons p3 (.cons p647 (.cons p66383 .nil)))) (by decide +kernel)
private theorem p9277157053 : Nat.Prime 9277157053 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 2), (257698807, 1)]) (.cons p2 (.cons p3 (.cons p257698807 .nil))) (by decide +kernel)
private theorem p2293 : Nat.Prime 2293 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (191, 1)]) (.cons p2 (.cons p3 (.cons p191 .nil))) (by decide +kernel)
private theorem p44176939 : Nat.Prime 44176939 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 2), (19, 1), (2293, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 (.cons p2293 .nil))))) (by decide +kernel)
private theorem p9277157191 : Nat.Prime 9277157191 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (44176939, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p44176939 .nil))))) (by decide +kernel)
private theorem row24078 : Covered 24078 24079 :=
  one (certified_pair (j:=24078) (d:=69) p9277157053 p9277157191 (by decide +kernel))
private theorem p12043 : Nat.Prime 12043 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (223, 1)]) (.cons p2 (.cons p3 (.cons p223 .nil))) (by decide +kernel)
private theorem p92779273 : Nat.Prime 92779273 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (107, 1), (12043, 1)]) (.cons p2 (.cons p3 (.cons p107 (.cons p12043 .nil)))) (by decide +kernel)
private theorem p9277927301 : Nat.Prime 9277927301 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 2), (92779273, 1)]) (.cons p2 (.cons p5 (.cons p92779273 .nil))) (by decide +kernel)
private theorem p3613 : Nat.Prime 3613 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p43 .nil)))) (by decide +kernel)
private theorem p195103 : Nat.Prime 195103 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 3), (3613, 1)]) (.cons p2 (.cons p3 (.cons p3613 .nil))) (by decide +kernel)
private theorem p9277928063 : Nat.Prime 9277928063 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (13, 1), (31, 1), (59, 1), (195103, 1)]) (.cons p2 (.cons p13 (.cons p31 (.cons p59 (.cons p195103 .nil))))) (by decide +kernel)
private theorem row24079 : Covered 24079 24080 :=
  one (certified_pair (j:=24079) (d:=381) p9277927301 p9277928063 (by decide +kernel))
private theorem p5407 : Nat.Prime 5407 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p53 .nil)))) (by decide +kernel)
private theorem p32443 : Nat.Prime 32443 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5407, 1)]) (.cons p2 (.cons p3 (.cons p5407 .nil))) (by decide +kernel)
private theorem p9278698001 : Nat.Prime 9278698001 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (5, 3), (11, 1), (13, 1), (32443, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p13 (.cons p32443 .nil))))) (by decide +kernel)
private theorem p787 : Nat.Prime 787 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p131 .nil))) (by decide +kernel)
private theorem p113329 : Nat.Prime 113329 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 2), (787, 1)]) (.cons p2 (.cons p3 (.cons p787 .nil))) (by decide +kernel)
private theorem p9278698547 : Nat.Prime 9278698547 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (13, 1), (47, 1), (67, 1), (113329, 1)]) (.cons p2 (.cons p13 (.cons p47 (.cons p67 (.cons p113329 .nil))))) (by decide +kernel)
private theorem row24080 : Covered 24080 24081 :=
  one (certified_pair (j:=24080) (d:=273) p9278698001 p9278698547 (by decide +kernel))
private theorem p8101 : Nat.Prime 8101 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 4), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p9279468673 : Nat.Prime 9279468673 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 7), (3, 1), (19, 1), (157, 1), (8101, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p157 (.cons p8101 .nil))))) (by decide +kernel)
private theorem p1777 : Nat.Prime 1777 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p37 .nil))) (by decide +kernel)
private theorem p9279469123 : Nat.Prime 9279469123 :=
  certified_prime_with_fuel (fuel:=34) (a:=20) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (89, 1), (127, 1), (1777, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p89 (.cons p127 (.cons p1777 .nil))))))) (by decide +kernel)
private theorem row24081 : Covered 24081 24082 :=
  one (certified_pair (j:=24081) (d:=225) p9279468673 p9279469123 (by decide +kernel))
private theorem p317 : Nat.Prime 317 :=
  certified_prime (a:=2) (f:=[(2, 2), (79, 1)]) (.cons p2 (.cons p79 .nil)) (by decide +kernel)
private theorem p11600299 : Nat.Prime 11600299 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (19, 1), (107, 1), (317, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p107 (.cons p317 .nil))))) (by decide +kernel)
private theorem p46401197 : Nat.Prime 46401197 :=
  certified_prime (a:=2) (f:=[(2, 2), (11600299, 1)]) (.cons p2 (.cons p11600299 .nil)) (by decide +kernel)
private theorem p9280239401 : Nat.Prime 9280239401 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 3), (5, 2), (46401197, 1)]) (.cons p2 (.cons p5 (.cons p46401197 .nil))) (by decide +kernel)
private theorem p26977441 : Nat.Prime 26977441 :=
  certified_prime (a:=41) (f:=[(2, 5), (3, 1), (5, 1), (7, 2), (31, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p31 (.cons p37 .nil)))))) (by decide +kernel)
private theorem p4640119853 : Nat.Prime 4640119853 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (43, 1), (26977441, 1)]) (.cons p2 (.cons p43 (.cons p26977441 .nil))) (by decide +kernel)
private theorem p9280239707 : Nat.Prime 9280239707 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (4640119853, 1)]) (.cons p2 (.cons p4640119853 .nil)) (by decide +kernel)
private theorem row24082 : Covered 24082 24083 :=
  one (certified_pair (j:=24082) (d:=153) p9280239401 p9280239707 (by decide +kernel))
private theorem p17923 : Nat.Prime 17923 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (29, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p103 .nil)))) (by decide +kernel)
private theorem p215077 : Nat.Prime 215077 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (17923, 1)]) (.cons p2 (.cons p3 (.cons p17923 .nil))) (by decide +kernel)
private theorem p1290463 : Nat.Prime 1290463 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (215077, 1)]) (.cons p2 (.cons p3 (.cons p215077 .nil))) (by decide +kernel)
private theorem p9281009897 : Nat.Prime 9281009897 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (29, 1), (31, 1), (1290463, 1)]) (.cons p2 (.cons p29 (.cons p31 (.cons p1290463 .nil)))) (by decide +kernel)
private theorem p193 : Nat.Prime 193 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p773 : Nat.Prime 773 :=
  certified_prime (a:=2) (f:=[(2, 2), (193, 1)]) (.cons p2 (.cons p193 .nil)) (by decide +kernel)
private theorem p2633 : Nat.Prime 2633 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (47, 1)]) (.cons p2 (.cons p7 (.cons p47 .nil))) (by decide +kernel)
private theorem p6003241 : Nat.Prime 6003241 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 1), (5, 1), (19, 1), (2633, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p2633 .nil))))) (by decide +kernel)
private theorem p9281010587 : Nat.Prime 9281010587 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (773, 1), (6003241, 1)]) (.cons p2 (.cons p773 (.cons p6003241 .nil))) (by decide +kernel)
private theorem row24083 : Covered 24083 24084 :=
  one (certified_pair (j:=24083) (d:=345) p9281009897 p9281010587 (by decide +kernel))
private theorem p271 : Nat.Prime 271 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p2287 : Nat.Prime 2287 :=
  certified_prime (a:=19) (f:=[(2, 1), (3, 2), (127, 1)]) (.cons p2 (.cons p3 (.cons p127 .nil))) (by decide +kernel)
private theorem p9281780353 : Nat.Prime 9281780353 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 7), (3, 2), (13, 1), (271, 1), (2287, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p271 (.cons p2287 .nil))))) (by decide +kernel)
private theorem p593 : Nat.Prime 593 :=
  certified_prime (a:=3) (f:=[(2, 4), (37, 1)]) (.cons p2 (.cons p37 .nil)) (by decide +kernel)
private theorem p1187 : Nat.Prime 1187 :=
  certified_prime (a:=2) (f:=[(2, 1), (593, 1)]) (.cons p2 (.cons p593 .nil)) (by decide +kernel)
private theorem p23741 : Nat.Prime 23741 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (1187, 1)]) (.cons p2 (.cons p5 (.cons p1187 .nil))) (by decide +kernel)
private theorem p51565453 : Nat.Prime 51565453 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (181, 1), (23741, 1)]) (.cons p2 (.cons p3 (.cons p181 (.cons p23741 .nil)))) (by decide +kernel)
private theorem p309392719 : Nat.Prime 309392719 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (51565453, 1)]) (.cons p2 (.cons p3 (.cons p51565453 .nil))) (by decide +kernel)
private theorem p9281781571 : Nat.Prime 9281781571 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (309392719, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p309392719 .nil)))) (by decide +kernel)
private theorem row24084 : Covered 24084 24085 :=
  one (certified_pair (j:=24084) (d:=609) p9281780353 p9281781571 (by decide +kernel))
private theorem p359 : Nat.Prime 359 :=
  certified_prime (a:=7) (f:=[(2, 1), (179, 1)]) (.cons p2 (.cons p179 .nil)) (by decide +kernel)
private theorem p547 : Nat.Prime 547 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p9282551711 : Nat.Prime 9282551711 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (5, 1), (29, 1), (163, 1), (359, 1), (547, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p163 (.cons p359 (.cons p547 .nil)))))) (by decide +kernel)
private theorem p719 : Nat.Prime 719 :=
  certified_prime (a:=11) (f:=[(2, 1), (359, 1)]) (.cons p2 (.cons p359 .nil)) (by decide +kernel)
private theorem p9282551717 : Nat.Prime 9282551717 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (67, 2), (719, 2)]) (.cons p2 (.cons p67 (.cons p719 .nil))) (by decide +kernel)
private theorem row24085 : Covered 24085 24086 :=
  one (certified_pair (j:=24085) (d:=3) p9282551711 p9282551717 (by decide +kernel))
private theorem p92833217 : Nat.Prime 92833217 :=
  certified_prime (a:=3) (f:=[(2, 6), (7, 1), (43, 1), (61, 1), (79, 1)]) (.cons p2 (.cons p7 (.cons p43 (.cons p61 (.cons p79 .nil))))) (by decide +kernel)
private theorem p4641660851 : Nat.Prime 4641660851 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 2), (92833217, 1)]) (.cons p2 (.cons p5 (.cons p92833217 .nil))) (by decide +kernel)
private theorem p9283321703 : Nat.Prime 9283321703 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (4641660851, 1)]) (.cons p2 (.cons p4641660851 .nil)) (by decide +kernel)
private theorem p109 : Nat.Prime 109 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 3)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p7529 : Nat.Prime 7529 :=
  certified_prime (a:=3) (f:=[(2, 3), (941, 1)]) (.cons p2 (.cons p941 .nil)) (by decide +kernel)
private theorem p1641323 : Nat.Prime 1641323 :=
  certified_prime (a:=2) (f:=[(2, 1), (109, 1), (7529, 1)]) (.cons p2 (.cons p109 (.cons p7529 .nil))) (by decide +kernel)
private theorem p22978523 : Nat.Prime 22978523 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (1641323, 1)]) (.cons p2 (.cons p7 (.cons p1641323 .nil))) (by decide +kernel)
private theorem p9283323293 : Nat.Prime 9283323293 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (101, 1), (22978523, 1)]) (.cons p2 (.cons p101 (.cons p22978523 .nil))) (by decide +kernel)
private theorem row24086 : Covered 24086 24087 :=
  one (certified_pair (j:=24086) (d:=795) p9283321703 p9283323293 (by decide +kernel))
private theorem p4298191 : Nat.Prime 4298191 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (103, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p103 (.cons p107 .nil)))))) (by decide +kernel)
private theorem p25789147 : Nat.Prime 25789147 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (4298191, 1)]) (.cons p2 (.cons p3 (.cons p4298191 .nil))) (by decide +kernel)
private theorem p154734883 : Nat.Prime 154734883 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (25789147, 1)]) (.cons p2 (.cons p3 (.cons p25789147 .nil))) (by decide +kernel)
private theorem p9284092981 : Nat.Prime 9284092981 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (154734883, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p154734883 .nil)))) (by decide +kernel)
private theorem p257 : Nat.Prime 257 :=
  certified_prime (a:=3) (f:=[(2, 8)]) (.cons p2 .nil) (by decide +kernel)
private theorem p443 : Nat.Prime 443 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (17, 1)]) (.cons p2 (.cons p13 (.cons p17 .nil))) (by decide +kernel)
private theorem p13591 : Nat.Prime 13591 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p151 .nil)))) (by decide +kernel)
private theorem p9284093647 : Nat.Prime 9284093647 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (257, 1), (443, 1), (13591, 1)]) (.cons p2 (.cons p3 (.cons p257 (.cons p443 (.cons p13591 .nil))))) (by decide +kernel)
private theorem row24087 : Covered 24087 24088 :=
  one (certified_pair (j:=24087) (d:=333) p9284092981 p9284093647 (by decide +kernel))
private theorem p887 : Nat.Prime 887 :=
  certified_prime (a:=5) (f:=[(2, 1), (443, 1)]) (.cons p2 (.cons p443 .nil)) (by decide +kernel)
private theorem p733 : Nat.Prime 733 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p61 .nil))) (by decide +kernel)
private theorem p21991 : Nat.Prime 21991 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (733, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p733 .nil)))) (by decide +kernel)
private theorem p9284864093 : Nat.Prime 9284864093 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (17, 1), (887, 1), (21991, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p887 (.cons p21991 .nil))))) (by decide +kernel)
private theorem p1013 : Nat.Prime 1013 :=
  certified_prime (a:=3) (f:=[(2, 2), (11, 1), (23, 1)]) (.cons p2 (.cons p11 (.cons p23 .nil))) (by decide +kernel)
private theorem p607 : Nat.Prime 607 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p101 .nil))) (by decide +kernel)
private theorem p916571 : Nat.Prime 916571 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (151, 1), (607, 1)]) (.cons p2 (.cons p5 (.cons p151 (.cons p607 .nil)))) (by decide +kernel)
private theorem p9284864231 : Nat.Prime 9284864231 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (5, 1), (1013, 1), (916571, 1)]) (.cons p2 (.cons p5 (.cons p1013 (.cons p916571 .nil)))) (by decide +kernel)
private theorem row24088 : Covered 24088 24089 :=
  one (certified_pair (j:=24088) (d:=69) p9284864093 p9284864231 (by decide +kernel))
private theorem p4817 : Nat.Prime 4817 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (43, 1)]) (.cons p2 (.cons p7 (.cons p43 .nil))) (by decide +kernel)
private theorem p116070433 : Nat.Prime 116070433 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (251, 1), (4817, 1)]) (.cons p2 (.cons p3 (.cons p251 (.cons p4817 .nil)))) (by decide +kernel)
private theorem p464281733 : Nat.Prime 464281733 :=
  certified_prime (a:=2) (f:=[(2, 2), (116070433, 1)]) (.cons p2 (.cons p116070433 .nil)) (by decide +kernel)
private theorem p9285634661 : Nat.Prime 9285634661 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (464281733, 1)]) (.cons p2 (.cons p5 (.cons p464281733 .nil))) (by decide +kernel)
private theorem p1801 : Nat.Prime 1801 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p137 : Nat.Prime 137 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1)]) (.cons p2 (.cons p17 .nil)) (by decide +kernel)
private theorem p23017 : Nat.Prime 23017 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (7, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p137 .nil)))) (by decide +kernel)
private theorem p368273 : Nat.Prime 368273 :=
  certified_prime (a:=3) (f:=[(2, 4), (23017, 1)]) (.cons p2 (.cons p23017 .nil)) (by decide +kernel)
private theorem p9285635423 : Nat.Prime 9285635423 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 1), (1801, 1), (368273, 1)]) (.cons p2 (.cons p7 (.cons p1801 (.cons p368273 .nil)))) (by decide +kernel)
private theorem row24089 : Covered 24089 24090 :=
  one (certified_pair (j:=24089) (d:=381) p9285634661 p9285635423 (by decide +kernel))
private theorem p8663 : Nat.Prime 8663 :=
  certified_prime (a:=5) (f:=[(2, 1), (61, 1), (71, 1)]) (.cons p2 (.cons p61 (.cons p71 .nil))) (by decide +kernel)
private theorem p17327 : Nat.Prime 17327 :=
  certified_prime (a:=5) (f:=[(2, 1), (8663, 1)]) (.cons p2 (.cons p8663 .nil)) (by decide +kernel)
private theorem p9286405651 : Nat.Prime 9286405651 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 3), (5, 2), (397, 1), (17327, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p397 (.cons p17327 .nil))))) (by decide +kernel)
private theorem p1697077 : Nat.Prime 1697077 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (17, 1), (47, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p47 (.cons p59 .nil))))) (by decide +kernel)
private theorem p10182463 : Nat.Prime 10182463 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1697077, 1)]) (.cons p2 (.cons p3 (.cons p1697077 .nil))) (by decide +kernel)
private theorem p9286406257 : Nat.Prime 9286406257 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 4), (3, 1), (19, 1), (10182463, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p10182463 .nil)))) (by decide +kernel)
private theorem row24090 : Covered 24090 24091 :=
  one (certified_pair (j:=24090) (d:=303) p9286405651 p9286406257 (by decide +kernel))
private theorem p211 : Nat.Prime 211 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p331 : Nat.Prime 331 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p277 : Nat.Prime 277 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p8311 : Nat.Prime 8311 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (277, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p277 .nil)))) (by decide +kernel)
private theorem p9287176817 : Nat.Prime 9287176817 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (211, 1), (331, 1), (8311, 1)]) (.cons p2 (.cons p211 (.cons p331 (.cons p8311 .nil)))) (by decide +kernel)
private theorem p9613 : Nat.Prime 9613 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (89, 1)]) (.cons p2 (.cons p3 (.cons p89 .nil))) (by decide +kernel)
private theorem p16657 : Nat.Prime 16657 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (347, 1)]) (.cons p2 (.cons p3 (.cons p347 .nil))) (by decide +kernel)
private theorem p9287176979 : Nat.Prime 9287176979 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (29, 1), (9613, 1), (16657, 1)]) (.cons p2 (.cons p29 (.cons p9613 (.cons p16657 .nil)))) (by decide +kernel)
private theorem row24091 : Covered 24091 24092 :=
  one (certified_pair (j:=24091) (d:=81) p9287176817 p9287176979 (by decide +kernel))
private theorem p9923021 : Nat.Prime 9923021 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (103, 1), (4817, 1)]) (.cons p2 (.cons p5 (.cons p103 (.cons p4817 .nil)))) (by decide +kernel)
private theorem p178614379 : Nat.Prime 178614379 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 2), (9923021, 1)]) (.cons p2 (.cons p3 (.cons p9923021 .nil))) (by decide +kernel)
private theorem p9287947709 : Nat.Prime 9287947709 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (13, 1), (178614379, 1)]) (.cons p2 (.cons p13 (.cons p178614379 .nil))) (by decide +kernel)
private theorem p3137 : Nat.Prime 3137 :=
  certified_prime (a:=3) (f:=[(2, 6), (7, 2)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p1289 : Nat.Prime 1289 :=
  certified_prime (a:=6) (f:=[(2, 3), (7, 1), (23, 1)]) (.cons p2 (.cons p7 (.cons p23 .nil))) (by decide +kernel)
private theorem p2579 : Nat.Prime 2579 :=
  certified_prime (a:=2) (f:=[(2, 1), (1289, 1)]) (.cons p2 (.cons p1289 .nil)) (by decide +kernel)
private theorem p36107 : Nat.Prime 36107 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (2579, 1)]) (.cons p2 (.cons p7 (.cons p2579 .nil))) (by decide +kernel)
private theorem p9287948039 : Nat.Prime 9287948039 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 1), (41, 1), (3137, 1), (36107, 1)]) (.cons p2 (.cons p41 (.cons p3137 (.cons p36107 .nil)))) (by decide +kernel)
private theorem row24092 : Covered 24092 24093 :=
  one (certified_pair (j:=24092) (d:=165) p9287947709 p9287948039 (by decide +kernel))
private theorem p1129 : Nat.Prime 1129 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p94837 : Nat.Prime 94837 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (1129, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1129 .nil)))) (by decide +kernel)
private theorem p2655437 : Nat.Prime 2655437 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (94837, 1)]) (.cons p2 (.cons p7 (.cons p94837 .nil))) (by decide +kernel)
private theorem p9288718627 : Nat.Prime 9288718627 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (53, 1), (2655437, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p53 (.cons p2655437 .nil))))) (by decide +kernel)
private theorem p2549 : Nat.Prime 2549 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (13, 1)]) (.cons p2 (.cons p7 (.cons p13 .nil))) (by decide +kernel)
private theorem p3163 : Nat.Prime 3163 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p31 .nil)))) (by decide +kernel)
private theorem p12653 : Nat.Prime 12653 :=
  certified_prime (a:=2) (f:=[(2, 2), (3163, 1)]) (.cons p2 (.cons p3163 .nil)) (by decide +kernel)
private theorem p9288719137 : Nat.Prime 9288719137 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 5), (3, 2), (2549, 1), (12653, 1)]) (.cons p2 (.cons p3 (.cons p2549 (.cons p12653 .nil)))) (by decide +kernel)
private theorem row24093 : Covered 24093 24094 :=
  one (certified_pair (j:=24093) (d:=255) p9288718627 p9288719137 (by decide +kernel))
private theorem p197 : Nat.Prime 197 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p1123 : Nat.Prime 1123 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 .nil)))) (by decide +kernel)
private theorem p9289489691 : Nat.Prime 9289489691 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 1), (5, 1), (13, 1), (17, 1), (19, 1), (197, 1), (1123, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p17 (.cons p19 (.cons p197 (.cons p1123 .nil))))))) (by decide +kernel)
private theorem p149 : Nat.Prime 149 :=
  certified_prime (a:=2) (f:=[(2, 2), (37, 1)]) (.cons p2 (.cons p37 .nil)) (by decide +kernel)
private theorem p1193 : Nat.Prime 1193 :=
  certified_prime (a:=3) (f:=[(2, 3), (149, 1)]) (.cons p2 (.cons p149 .nil)) (by decide +kernel)
private theorem p1423 : Nat.Prime 1423 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (79, 1)]) (.cons p2 (.cons p3 (.cons p79 .nil))) (by decide +kernel)
private theorem p973333 : Nat.Prime 973333 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (19, 1), (1423, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p1423 .nil)))) (by decide +kernel)
private theorem p9289490153 : Nat.Prime 9289490153 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (1193, 1), (973333, 1)]) (.cons p2 (.cons p1193 (.cons p973333 .nil))) (by decide +kernel)
private theorem row24094 : Covered 24094 24095 :=
  one (certified_pair (j:=24094) (d:=231) p9289489691 p9289490153 (by decide +kernel))
private theorem p809 : Nat.Prime 809 :=
  certified_prime (a:=3) (f:=[(2, 3), (101, 1)]) (.cons p2 (.cons p101 .nil)) (by decide +kernel)
private theorem p25889 : Nat.Prime 25889 :=
  certified_prime (a:=3) (f:=[(2, 5), (809, 1)]) (.cons p2 (.cons p809 .nil)) (by decide +kernel)
private theorem p207113 : Nat.Prime 207113 :=
  certified_prime (a:=3) (f:=[(2, 3), (25889, 1)]) (.cons p2 (.cons p25889 .nil)) (by decide +kernel)
private theorem p52192477 : Nat.Prime 52192477 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (7, 1), (207113, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p207113 .nil)))) (by decide +kernel)
private theorem p9290260907 : Nat.Prime 9290260907 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (89, 1), (52192477, 1)]) (.cons p2 (.cons p89 (.cons p52192477 .nil))) (by decide +kernel)
private theorem p389 : Nat.Prime 389 :=
  certified_prime (a:=2) (f:=[(2, 2), (97, 1)]) (.cons p2 (.cons p97 .nil)) (by decide +kernel)
private theorem p1248691 : Nat.Prime 1248691 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (5, 1), (107, 1), (389, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p107 (.cons p389 .nil))))) (by decide +kernel)
private theorem p232256527 : Nat.Prime 232256527 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (31, 1), (1248691, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p1248691 .nil)))) (by decide +kernel)
private theorem p9290261081 : Nat.Prime 9290261081 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 1), (232256527, 1)]) (.cons p2 (.cons p5 (.cons p232256527 .nil))) (by decide +kernel)
private theorem row24095 : Covered 24095 24096 :=
  one (certified_pair (j:=24095) (d:=87) p9290260907 p9290261081 (by decide +kernel))
private theorem p1481 : Nat.Prime 1481 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (37, 1)]) (.cons p2 (.cons p5 (.cons p37 .nil))) (by decide +kernel)
private theorem p2963 : Nat.Prime 2963 :=
  certified_prime (a:=2) (f:=[(2, 1), (1481, 1)]) (.cons p2 (.cons p1481 .nil)) (by decide +kernel)
private theorem p9291031693 : Nat.Prime 9291031693 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 2), (3, 1), (17, 1), (19, 1), (809, 1), (2963, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p19 (.cons p809 (.cons p2963 .nil)))))) (by decide +kernel)
private theorem p739 : Nat.Prime 739 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (41, 1)]) (.cons p2 (.cons p3 (.cons p41 .nil))) (by decide +kernel)
private theorem p47297 : Nat.Prime 47297 :=
  certified_prime (a:=3) (f:=[(2, 6), (739, 1)]) (.cons p2 (.cons p739 .nil)) (by decide +kernel)
private theorem p945941 : Nat.Prime 945941 :=
  certified_prime (a:=7) (f:=[(2, 2), (5, 1), (47297, 1)]) (.cons p2 (.cons p5 (.cons p47297 .nil))) (by decide +kernel)
private theorem p9291032503 : Nat.Prime 9291032503 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (1637, 1), (945941, 1)]) (.cons p2 (.cons p3 (.cons p1637 (.cons p945941 .nil)))) (by decide +kernel)
private theorem row24096 : Covered 24096 24097 :=
  one (certified_pair (j:=24096) (d:=405) p9291031693 p9291032503 (by decide +kernel))
private theorem p4649 : Nat.Prime 4649 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (83, 1)]) (.cons p2 (.cons p7 (.cons p83 .nil))) (by decide +kernel)
private theorem p204557 : Nat.Prime 204557 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (4649, 1)]) (.cons p2 (.cons p11 (.cons p4649 .nil))) (by decide +kernel)
private theorem p1636457 : Nat.Prime 1636457 :=
  certified_prime (a:=3) (f:=[(2, 3), (204557, 1)]) (.cons p2 (.cons p204557 .nil)) (by decide +kernel)
private theorem p9291802847 : Nat.Prime 9291802847 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (17, 1), (167, 1), (1636457, 1)]) (.cons p2 (.cons p17 (.cons p167 (.cons p1636457 .nil)))) (by decide +kernel)
private theorem p469283 : Nat.Prime 469283 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (83, 1), (257, 1)]) (.cons p2 (.cons p11 (.cons p83 (.cons p257 .nil)))) (by decide +kernel)
private theorem p42235471 : Nat.Prime 42235471 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (469283, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p469283 .nil)))) (by decide +kernel)
private theorem p9291803621 : Nat.Prime 9291803621 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (42235471, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p42235471 .nil)))) (by decide +kernel)
private theorem row24097 : Covered 24097 24098 :=
  one (certified_pair (j:=24097) (d:=387) p9291802847 p9291803621 (by decide +kernel))
private theorem p24091 : Nat.Prime 24091 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p73 .nil))))) (by decide +kernel)
private theorem p11852773 : Nat.Prime 11852773 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (41, 1), (24091, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p24091 .nil)))) (by decide +kernel)
private theorem p9292574033 : Nat.Prime 9292574033 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 4), (7, 2), (11852773, 1)]) (.cons p2 (.cons p7 (.cons p11852773 .nil))) (by decide +kernel)
private theorem p21851 : Nat.Prime 21851 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 2), (19, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p23 .nil)))) (by decide +kernel)
private theorem p9292574771 : Nat.Prime 9292574771 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (23, 1), (43, 2), (21851, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p43 (.cons p21851 .nil))))) (by decide +kernel)
private theorem row24098 : Covered 24098 24099 :=
  one (certified_pair (j:=24098) (d:=369) p9292574033 p9292574771 (by decide +kernel))
private theorem p16069 : Nat.Prime 16069 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p103 .nil)))) (by decide +kernel)
private theorem p91111231 : Nat.Prime 91111231 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (5, 1), (7, 1), (16069, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p16069 .nil))))) (by decide +kernel)
private theorem p9293345563 : Nat.Prime 9293345563 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (17, 1), (91111231, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p91111231 .nil)))) (by decide +kernel)
private theorem p1607 : Nat.Prime 1607 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (73, 1)]) (.cons p2 (.cons p11 (.cons p73 .nil))) (by decide +kernel)
private theorem p25814849 : Nat.Prime 25814849 :=
  certified_prime (a:=3) (f:=[(2, 6), (251, 1), (1607, 1)]) (.cons p2 (.cons p251 (.cons p1607 .nil))) (by decide +kernel)
private theorem p9293345641 : Nat.Prime 9293345641 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 3), (3, 2), (5, 1), (25814849, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p25814849 .nil)))) (by decide +kernel)
private theorem row24099 : Covered 24099 24100 :=
  one (certified_pair (j:=24099) (d:=39) p9293345563 p9293345641 (by decide +kernel))
private theorem p29411761 : Nat.Prime 29411761 :=
  certified_prime (a:=19) (f:=[(2, 4), (3, 1), (5, 1), (7, 2), (41, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p41 (.cons p61 .nil)))))) (by decide +kernel)
private theorem p9294116477 : Nat.Prime 9294116477 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (79, 1), (29411761, 1)]) (.cons p2 (.cons p79 (.cons p29411761 .nil))) (by decide +kernel)
private theorem p367 : Nat.Prime 367 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p61 .nil))) (by decide +kernel)
private theorem p1951 : Nat.Prime 1951 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p42923 : Nat.Prime 42923 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (1951, 1)]) (.cons p2 (.cons p11 (.cons p1951 .nil))) (by decide +kernel)
private theorem p9294117191 : Nat.Prime 9294117191 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (59, 1), (367, 1), (42923, 1)]) (.cons p2 (.cons p5 (.cons p59 (.cons p367 (.cons p42923 .nil))))) (by decide +kernel)
private theorem row24100 : Covered 24100 24101 :=
  one (certified_pair (j:=24100) (d:=357) p9294116477 p9294117191 (by decide +kernel))
private theorem p15377 : Nat.Prime 15377 :=
  certified_prime (a:=3) (f:=[(2, 4), (31, 2)]) (.cons p2 (.cons p31 .nil)) (by decide +kernel)
private theorem p215279 : Nat.Prime 215279 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (15377, 1)]) (.cons p2 (.cons p7 (.cons p15377 .nil))) (by decide +kernel)
private theorem p18083437 : Nat.Prime 18083437 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (215279, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p215279 .nil)))) (by decide +kernel)
private theorem p9294886619 : Nat.Prime 9294886619 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (257, 1), (18083437, 1)]) (.cons p2 (.cons p257 (.cons p18083437 .nil))) (by decide +kernel)
private theorem p613 : Nat.Prime 613 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p823 : Nat.Prime 823 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p137 .nil))) (by decide +kernel)
private theorem p9294889577 : Nat.Prime 9294889577 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 3), (7, 2), (47, 1), (613, 1), (823, 1)]) (.cons p2 (.cons p7 (.cons p47 (.cons p613 (.cons p823 .nil))))) (by decide +kernel)
private theorem row24101 : Covered 24101 24102 :=
  one (certified_pair (j:=24101) (d:=1479) p9294886619 p9294889577 (by decide +kernel))
private theorem p101293 : Nat.Prime 101293 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (23, 1), (367, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p367 .nil)))) (by decide +kernel)
private theorem p9295658611 : Nat.Prime 9295658611 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (19, 1), (23, 1), (101293, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p19 (.cons p23 (.cons p101293 .nil))))))) (by decide +kernel)
private theorem p733559 : Nat.Prime 733559 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (151, 1), (347, 1)]) (.cons p2 (.cons p7 (.cons p151 (.cons p347 .nil)))) (by decide +kernel)
private theorem p17605417 : Nat.Prime 17605417 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (733559, 1)]) (.cons p2 (.cons p3 (.cons p733559 .nil))) (by decide +kernel)
private theorem p9295660177 : Nat.Prime 9295660177 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 4), (3, 1), (11, 1), (17605417, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17605417 .nil)))) (by decide +kernel)
private theorem row24102 : Covered 24102 24103 :=
  one (certified_pair (j:=24102) (d:=783) p9295658611 p9295660177 (by decide +kernel))
private theorem p2699 : Nat.Prime 2699 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (71, 1)]) (.cons p2 (.cons p19 (.cons p71 .nil))) (by decide +kernel)
private theorem p15107 : Nat.Prime 15107 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (13, 1), (83, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p83 .nil)))) (by decide +kernel)
private theorem p1722199 : Nat.Prime 1722199 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (19, 1), (15107, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p15107 .nil)))) (by decide +kernel)
private theorem p9296430203 : Nat.Prime 9296430203 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (2699, 1), (1722199, 1)]) (.cons p2 (.cons p2699 (.cons p1722199 .nil))) (by decide +kernel)
private theorem p2132209 : Nat.Prime 2132209 :=
  certified_prime (a:=22) (f:=[(2, 4), (3, 2), (13, 1), (17, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 (.cons p67 .nil))))) (by decide +kernel)
private theorem p9296431241 : Nat.Prime 9296431241 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 1), (109, 1), (2132209, 1)]) (.cons p2 (.cons p5 (.cons p109 (.cons p2132209 .nil)))) (by decide +kernel)
private theorem row24103 : Covered 24103 24104 :=
  one (certified_pair (j:=24103) (d:=519) p9296430203 p9296431241 (by decide +kernel))
private theorem p461 : Nat.Prime 461 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p23 .nil))) (by decide +kernel)
private theorem p1493 : Nat.Prime 1493 :=
  certified_prime (a:=2) (f:=[(2, 2), (373, 1)]) (.cons p2 (.cons p373 .nil)) (by decide +kernel)
private theorem p916703 : Nat.Prime 916703 :=
  certified_prime (a:=5) (f:=[(2, 1), (307, 1), (1493, 1)]) (.cons p2 (.cons p307 (.cons p1493 .nil))) (by decide +kernel)
private theorem p9297201827 : Nat.Prime 9297201827 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (11, 1), (461, 1), (916703, 1)]) (.cons p2 (.cons p11 (.cons p461 (.cons p916703 .nil)))) (by decide +kernel)
private theorem p421 : Nat.Prime 421 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p449 : Nat.Prime 449 :=
  certified_prime (a:=3) (f:=[(2, 6), (7, 1)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p9297202337 : Nat.Prime 9297202337 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (29, 1), (53, 1), (421, 1), (449, 1)]) (.cons p2 (.cons p29 (.cons p53 (.cons p421 (.cons p449 .nil))))) (by decide +kernel)
private theorem row24104 : Covered 24104 24105 :=
  one (certified_pair (j:=24104) (d:=255) p9297201827 p9297202337 (by decide +kernel))
private theorem p169177 : Nat.Prime 169177 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (7, 1), (19, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p53 .nil))))) (by decide +kernel)
private theorem p1691771 : Nat.Prime 1691771 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (169177, 1)]) (.cons p2 (.cons p5 (.cons p169177 .nil))) (by decide +kernel)
private theorem p774831119 : Nat.Prime 774831119 :=
  certified_prime (a:=19) (f:=[(2, 1), (229, 1), (1691771, 1)]) (.cons p2 (.cons p229 (.cons p1691771 .nil))) (by decide +kernel)
private theorem p9297973429 : Nat.Prime 9297973429 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 2), (3, 1), (774831119, 1)]) (.cons p2 (.cons p3 (.cons p774831119 .nil))) (by decide +kernel)
private theorem p129138521 : Nat.Prime 129138521 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (7, 2), (41, 1), (1607, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p41 (.cons p1607 .nil))))) (by decide +kernel)
private theorem p1549662253 : Nat.Prime 1549662253 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (129138521, 1)]) (.cons p2 (.cons p3 (.cons p129138521 .nil))) (by decide +kernel)
private theorem p9297973519 : Nat.Prime 9297973519 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (1549662253, 1)]) (.cons p2 (.cons p3 (.cons p1549662253 .nil))) (by decide +kernel)
private theorem row24105 : Covered 24105 24106 :=
  one (certified_pair (j:=24105) (d:=45) p9297973429 p9297973519 (by decide +kernel))
private theorem p1277 : Nat.Prime 1277 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (29, 1)]) (.cons p2 (.cons p11 (.cons p29 .nil))) (by decide +kernel)
private theorem p48527 : Nat.Prime 48527 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (1277, 1)]) (.cons p2 (.cons p19 (.cons p1277 .nil))) (by decide +kernel)
private theorem p357643991 : Nat.Prime 357643991 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (11, 1), (67, 1), (48527, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p67 (.cons p48527 .nil))))) (by decide +kernel)
private theorem p9298743767 : Nat.Prime 9298743767 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (13, 1), (357643991, 1)]) (.cons p2 (.cons p13 (.cons p357643991 .nil))) (by decide +kernel)
private theorem p16256549 : Nat.Prime 16256549 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (11, 1), (47, 1), (1123, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p47 (.cons p1123 .nil))))) (by decide +kernel)
private theorem p9298746029 : Nat.Prime 9298746029 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (11, 1), (13, 1), (16256549, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p16256549 .nil)))) (by decide +kernel)
private theorem row24106 : Covered 24106 24107 :=
  one (certified_pair (j:=24106) (d:=1131) p9298743767 p9298746029 (by decide +kernel))
private theorem p1229 : Nat.Prime 1229 :=
  certified_prime (a:=2) (f:=[(2, 2), (307, 1)]) (.cons p2 (.cons p307 .nil)) (by decide +kernel)
private theorem p1987 : Nat.Prime 1987 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (331, 1)]) (.cons p2 (.cons p3 (.cons p331 .nil))) (by decide +kernel)
private theorem p31793 : Nat.Prime 31793 :=
  certified_prime (a:=3) (f:=[(2, 4), (1987, 1)]) (.cons p2 (.cons p1987 .nil)) (by decide +kernel)
private theorem p9299516087 : Nat.Prime 9299516087 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 1), (17, 1), (1229, 1), (31793, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p1229 (.cons p31793 .nil))))) (by decide +kernel)
private theorem p431 : Nat.Prime 431 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p43 .nil))) (by decide +kernel)
private theorem p863 : Nat.Prime 863 :=
  certified_prime (a:=5) (f:=[(2, 1), (431, 1)]) (.cons p2 (.cons p431 .nil)) (by decide +kernel)
private theorem p53507 : Nat.Prime 53507 :=
  certified_prime (a:=2) (f:=[(2, 1), (31, 1), (863, 1)]) (.cons p2 (.cons p31 (.cons p863 .nil))) (by decide +kernel)
private theorem p464975831 : Nat.Prime 464975831 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (11, 1), (79, 1), (53507, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p79 (.cons p53507 .nil))))) (by decide +kernel)
private theorem p9299516621 : Nat.Prime 9299516621 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (464975831, 1)]) (.cons p2 (.cons p5 (.cons p464975831 .nil))) (by decide +kernel)
private theorem row24107 : Covered 24107 24108 :=
  one (certified_pair (j:=24107) (d:=267) p9299516087 p9299516621 (by decide +kernel))
private theorem p311 : Nat.Prime 311 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (31, 1)]) (.cons p2 (.cons p5 (.cons p31 .nil))) (by decide +kernel)
private theorem p9300287683 : Nat.Prime 9300287683 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (17, 1), (23, 1), (311, 1), (607, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p23 (.cons p311 (.cons p607 .nil))))))) (by decide +kernel)
private theorem p9300288001 : Nat.Prime 9300288001 :=
  certified_prime_with_fuel (fuel:=34) (a:=19) (f:=[(2, 9), (3, 1), (5, 3), (59, 1), (821, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p59 (.cons p821 .nil))))) (by decide +kernel)
private theorem row24108 : Covered 24108 24109 :=
  one (certified_pair (j:=24108) (d:=159) p9300287683 p9300288001 (by decide +kernel))
private theorem p227 : Nat.Prime 227 :=
  certified_prime (a:=2) (f:=[(2, 1), (113, 1)]) (.cons p2 (.cons p113 .nil)) (by decide +kernel)
private theorem p4421 : Nat.Prime 4421 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (13, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p17 .nil)))) (by decide +kernel)
private theorem p9301058957 : Nat.Prime 9301058957 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (227, 1), (331, 1), (4421, 1)]) (.cons p2 (.cons p7 (.cons p227 (.cons p331 (.cons p4421 .nil))))) (by decide +kernel)
private theorem p463 : Nat.Prime 463 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p32401 : Nat.Prime 32401 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 4), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p324011 : Nat.Prime 324011 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (32401, 1)]) (.cons p2 (.cons p5 (.cons p32401 .nil))) (by decide +kernel)
private theorem p9301059767 : Nat.Prime 9301059767 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (31, 1), (463, 1), (324011, 1)]) (.cons p2 (.cons p31 (.cons p463 (.cons p324011 .nil)))) (by decide +kernel)
private theorem row24109 : Covered 24109 24110 :=
  one (certified_pair (j:=24109) (d:=405) p9301058957 p9301059767 (by decide +kernel))
private theorem p439 : Nat.Prime 439 :=
  certified_prime (a:=15) (f:=[(2, 1), (3, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p73 .nil))) (by decide +kernel)
private theorem p9301830521 : Nat.Prime 9301830521 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 3), (5, 1), (43, 1), (97, 1), (127, 1), (439, 1)]) (.cons p2 (.cons p5 (.cons p43 (.cons p97 (.cons p127 (.cons p439 .nil)))))) (by decide +kernel)
private theorem p1657 : Nat.Prime 1657 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p30509 : Nat.Prime 30509 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (263, 1)]) (.cons p2 (.cons p29 (.cons p263 .nil))) (by decide +kernel)
private theorem p2806829 : Nat.Prime 2806829 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 1), (30509, 1)]) (.cons p2 (.cons p23 (.cons p30509 .nil))) (by decide +kernel)
private theorem p9301831307 : Nat.Prime 9301831307 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (1657, 1), (2806829, 1)]) (.cons p2 (.cons p1657 (.cons p2806829 .nil))) (by decide +kernel)
private theorem row24110 : Covered 24110 24111 :=
  one (certified_pair (j:=24110) (d:=393) p9301830521 p9301831307 (by decide +kernel))
private theorem p4643 : Nat.Prime 4643 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (211, 1)]) (.cons p2 (.cons p11 (.cons p211 .nil))) (by decide +kernel)
private theorem p260009 : Nat.Prime 260009 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (4643, 1)]) (.cons p2 (.cons p7 (.cons p4643 .nil))) (by decide +kernel)
private theorem p9302602003 : Nat.Prime 9302602003 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (67, 1), (89, 1), (260009, 1)]) (.cons p2 (.cons p3 (.cons p67 (.cons p89 (.cons p260009 .nil))))) (by decide +kernel)
private theorem p1033 : Nat.Prime 1033 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p43 .nil))) (by decide +kernel)
private theorem p1151 : Nat.Prime 1151 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 2), (23, 1)]) (.cons p2 (.cons p5 (.cons p23 .nil))) (by decide +kernel)
private theorem p9302602993 : Nat.Prime 9302602993 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 4), (3, 1), (163, 1), (1033, 1), (1151, 1)]) (.cons p2 (.cons p3 (.cons p163 (.cons p1033 (.cons p1151 .nil))))) (by decide +kernel)
private theorem row24111 : Covered 24111 24112 :=
  one (certified_pair (j:=24111) (d:=495) p9302602003 p9302602993 (by decide +kernel))
private theorem p7129 : Nat.Prime 7129 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 4), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p326251 : Nat.Prime 326251 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 4), (29, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 .nil)))) (by decide +kernel)
private theorem p9303373517 : Nat.Prime 9303373517 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7129, 1), (326251, 1)]) (.cons p2 (.cons p7129 (.cons p326251 .nil))) (by decide +kernel)
private theorem p1381 : Nat.Prime 1381 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 .nil)))) (by decide +kernel)
private theorem p38669 : Nat.Prime 38669 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (1381, 1)]) (.cons p2 (.cons p7 (.cons p1381 .nil))) (by decide +kernel)
private theorem p9303374711 : Nat.Prime 9303374711 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (7, 2), (491, 1), (38669, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p491 (.cons p38669 .nil))))) (by decide +kernel)
private theorem row24112 : Covered 24112 24113 :=
  one (certified_pair (j:=24112) (d:=597) p9303373517 p9303374711 (by decide +kernel))
private theorem p199 : Nat.Prime 199 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p64612117 : Nat.Prime 64612117 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (29, 1), (199, 1), (311, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p199 (.cons p311 .nil))))) (by decide +kernel)
private theorem p2326036213 : Nat.Prime 2326036213 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (64612117, 1)]) (.cons p2 (.cons p3 (.cons p64612117 .nil))) (by decide +kernel)
private theorem p9304144853 : Nat.Prime 9304144853 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (2326036213, 1)]) (.cons p2 (.cons p2326036213 .nil)) (by decide +kernel)
private theorem p3449 : Nat.Prime 3449 :=
  certified_prime (a:=3) (f:=[(2, 3), (431, 1)]) (.cons p2 (.cons p431 .nil)) (by decide +kernel)
private theorem p6899 : Nat.Prime 6899 :=
  certified_prime (a:=2) (f:=[(2, 1), (3449, 1)]) (.cons p2 (.cons p3449 .nil)) (by decide +kernel)
private theorem p538123 : Nat.Prime 538123 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (6899, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p6899 .nil)))) (by decide +kernel)
private theorem p9304146671 : Nat.Prime 9304146671 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (13, 1), (19, 1), (538123, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p19 (.cons p538123 .nil)))))) (by decide +kernel)
private theorem row24113 : Covered 24113 24114 :=
  one (certified_pair (j:=24113) (d:=909) p9304144853 p9304146671 (by decide +kernel))
private theorem p12577 : Nat.Prime 12577 :=
  certified_prime (a:=10) (f:=[(2, 5), (3, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p131 .nil))) (by decide +kernel)
private theorem p20551 : Nat.Prime 20551 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (137, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p137 .nil)))) (by decide +kernel)
private theorem p9304917373 : Nat.Prime 9304917373 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 2), (12577, 1), (20551, 1)]) (.cons p2 (.cons p3 (.cons p12577 (.cons p20551 .nil)))) (by decide +kernel)
private theorem p643 : Nat.Prime 643 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p107 .nil))) (by decide +kernel)
private theorem p2297 : Nat.Prime 2297 :=
  certified_prime (a:=5) (f:=[(2, 3), (7, 1), (41, 1)]) (.cons p2 (.cons p7 (.cons p41 .nil))) (by decide +kernel)
private theorem p44309131 : Nat.Prime 44309131 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (643, 1), (2297, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p643 (.cons p2297 .nil))))) (by decide +kernel)
private theorem p9304917511 : Nat.Prime 9304917511 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (44309131, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p44309131 .nil))))) (by decide +kernel)
private theorem row24114 : Covered 24114 24115 :=
  one (certified_pair (j:=24114) (d:=69) p9304917373 p9304917511 (by decide +kernel))
private theorem p1069 : Nat.Prime 1069 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p89 .nil))) (by decide +kernel)
private theorem p12244327 : Nat.Prime 12244327 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (23, 1), (83, 1), (1069, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p83 (.cons p1069 .nil))))) (by decide +kernel)
private theorem p9305688521 : Nat.Prime 9305688521 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 1), (19, 1), (12244327, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p12244327 .nil)))) (by decide +kernel)
private theorem p4639 : Nat.Prime 4639 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (773, 1)]) (.cons p2 (.cons p3 (.cons p773 .nil))) (by decide +kernel)
private theorem p2198887 : Nat.Prime 2198887 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (79, 1), (4639, 1)]) (.cons p2 (.cons p3 (.cons p79 (.cons p4639 .nil)))) (by decide +kernel)
private theorem p4652844893 : Nat.Prime 4652844893 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (23, 2), (2198887, 1)]) (.cons p2 (.cons p23 (.cons p2198887 .nil))) (by decide +kernel)
private theorem p9305689787 : Nat.Prime 9305689787 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (4652844893, 1)]) (.cons p2 (.cons p4652844893 .nil)) (by decide +kernel)
private theorem row24115 : Covered 24115 24116 :=
  one (certified_pair (j:=24115) (d:=633) p9305688521 p9305689787 (by decide +kernel))
private theorem p139 : Nat.Prime 139 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p7351 : Nat.Prime 7351 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 2), (7, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p1455499 : Nat.Prime 1455499 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (11, 1), (7351, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p7351 .nil)))) (by decide +kernel)
private theorem p9306460607 : Nat.Prime 9306460607 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (23, 1), (139, 1), (1455499, 1)]) (.cons p2 (.cons p23 (.cons p139 (.cons p1455499 .nil)))) (by decide +kernel)
private theorem p353 : Nat.Prime 353 :=
  certified_prime (a:=3) (f:=[(2, 5), (11, 1)]) (.cons p2 (.cons p11 .nil)) (by decide +kernel)
private theorem p3029447 : Nat.Prime 3029447 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (353, 1), (613, 1)]) (.cons p2 (.cons p7 (.cons p353 (.cons p613 .nil)))) (by decide +kernel)
private theorem p2326615297 : Nat.Prime 2326615297 :=
  certified_prime (a:=5) (f:=[(2, 8), (3, 1), (3029447, 1)]) (.cons p2 (.cons p3 (.cons p3029447 .nil))) (by decide +kernel)
private theorem p9306461189 : Nat.Prime 9306461189 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (2326615297, 1)]) (.cons p2 (.cons p2326615297 .nil)) (by decide +kernel)
private theorem row24116 : Covered 24116 24117 :=
  one (certified_pair (j:=24116) (d:=291) p9306460607 p9306461189 (by decide +kernel))
private theorem p10331 : Nat.Prime 10331 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (1033, 1)]) (.cons p2 (.cons p5 (.cons p1033 .nil))) (by decide +kernel)
private theorem p268607 : Nat.Prime 268607 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (10331, 1)]) (.cons p2 (.cons p13 (.cons p10331 .nil))) (by decide +kernel)
private theorem p9307232551 : Nat.Prime 9307232551 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (3, 2), (5, 2), (7, 1), (11, 1), (268607, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p268607 .nil)))))) (by decide +kernel)
private theorem p221411 : Nat.Prime 221411 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (3163, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p3163 .nil)))) (by decide +kernel)
private theorem p9307232797 : Nat.Prime 9307232797 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (31, 1), (113, 1), (221411, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p113 (.cons p221411 .nil))))) (by decide +kernel)
private theorem row24117 : Covered 24117 24118 :=
  one (certified_pair (j:=24117) (d:=123) p9307232551 p9307232797 (by decide +kernel))
private theorem p1549 : Nat.Prime 1549 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (43, 1)]) (.cons p2 (.cons p3 (.cons p43 .nil))) (by decide +kernel)
private theorem p2423 : Nat.Prime 2423 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (173, 1)]) (.cons p2 (.cons p7 (.cons p173 .nil))) (by decide +kernel)
private theorem p9308002961 : Nat.Prime 9308002961 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (5, 1), (31, 1), (1549, 1), (2423, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p1549 (.cons p2423 .nil))))) (by decide +kernel)
private theorem p971 : Nat.Prime 971 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (97, 1)]) (.cons p2 (.cons p5 (.cons p97 .nil))) (by decide +kernel)
private theorem p599 : Nat.Prime 599 :=
  certified_prime (a:=7) (f:=[(2, 1), (13, 1), (23, 1)]) (.cons p2 (.cons p13 (.cons p23 .nil))) (by decide +kernel)
private theorem p4793 : Nat.Prime 4793 :=
  certified_prime (a:=3) (f:=[(2, 3), (599, 1)]) (.cons p2 (.cons p599 .nil)) (by decide +kernel)
private theorem p4654003001 : Nat.Prime 4654003001 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 3), (971, 1), (4793, 1)]) (.cons p2 (.cons p5 (.cons p971 (.cons p4793 .nil)))) (by decide +kernel)
private theorem p9308006003 : Nat.Prime 9308006003 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (4654003001, 1)]) (.cons p2 (.cons p4654003001 .nil)) (by decide +kernel)
private theorem row24118 : Covered 24118 24119 :=
  one (certified_pair (j:=24118) (d:=1521) p9308002961 p9308006003 (by decide +kernel))
private theorem p293 : Nat.Prime 293 :=
  certified_prime (a:=2) (f:=[(2, 2), (73, 1)]) (.cons p2 (.cons p73 .nil)) (by decide +kernel)
private theorem p1563449 : Nat.Prime 1563449 :=
  certified_prime (a:=3) (f:=[(2, 3), (23, 1), (29, 1), (293, 1)]) (.cons p2 (.cons p23 (.cons p29 (.cons p293 .nil)))) (by decide +kernel)
private theorem p9308775347 : Nat.Prime 9308775347 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (13, 1), (229, 1), (1563449, 1)]) (.cons p2 (.cons p13 (.cons p229 (.cons p1563449 .nil)))) (by decide +kernel)
private theorem p281 : Nat.Prime 281 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (7, 1)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p80929 : Nat.Prime 80929 :=
  certified_prime (a:=19) (f:=[(2, 5), (3, 2), (281, 1)]) (.cons p2 (.cons p3 (.cons p281 .nil))) (by decide +kernel)
private theorem p9308777297 : Nat.Prime 9308777297 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (7, 1), (13, 1), (79, 1), (80929, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p79 (.cons p80929 .nil))))) (by decide +kernel)
private theorem row24119 : Covered 24119 24120 :=
  one (certified_pair (j:=24119) (d:=975) p9308775347 p9308777297 (by decide +kernel))
private theorem p2141 : Nat.Prime 2141 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (107, 1)]) (.cons p2 (.cons p5 (.cons p107 .nil))) (by decide +kernel)
private theorem p7549 : Nat.Prime 7549 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (17, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p37 .nil)))) (by decide +kernel)
private theorem p387897817 : Nat.Prime 387897817 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (2141, 1), (7549, 1)]) (.cons p2 (.cons p3 (.cons p2141 (.cons p7549 .nil)))) (by decide +kernel)
private theorem p9309547609 : Nat.Prime 9309547609 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 3), (3, 1), (387897817, 1)]) (.cons p2 (.cons p3 (.cons p387897817 .nil))) (by decide +kernel)
private theorem p181303 : Nat.Prime 181303 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (41, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p41 (.cons p67 .nil))))) (by decide +kernel)
private theorem p3988667 : Nat.Prime 3988667 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (181303, 1)]) (.cons p2 (.cons p11 (.cons p181303 .nil))) (by decide +kernel)
private theorem p9309548779 : Nat.Prime 9309548779 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (389, 1), (3988667, 1)]) (.cons p2 (.cons p3 (.cons p389 (.cons p3988667 .nil)))) (by decide +kernel)
private theorem row24120 : Covered 24120 24121 :=
  one (certified_pair (j:=24120) (d:=585) p9309547609 p9309548779 (by decide +kernel))
private theorem p313 : Nat.Prime 313 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p337 : Nat.Prime 337 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p9437 : Nat.Prime 9437 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (337, 1)]) (.cons p2 (.cons p7 (.cons p337 .nil))) (by decide +kernel)
private theorem p5907563 : Nat.Prime 5907563 :=
  certified_prime (a:=2) (f:=[(2, 1), (313, 1), (9437, 1)]) (.cons p2 (.cons p313 (.cons p9437 .nil))) (by decide +kernel)
private theorem p11815127 : Nat.Prime 11815127 :=
  certified_prime (a:=5) (f:=[(2, 1), (5907563, 1)]) (.cons p2 (.cons p5907563 .nil)) (by decide +kernel)
private theorem p9310320077 : Nat.Prime 9310320077 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (197, 1), (11815127, 1)]) (.cons p2 (.cons p197 (.cons p11815127 .nil))) (by decide +kernel)
private theorem p1723 : Nat.Prime 1723 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p41 .nil)))) (by decide +kernel)
private theorem p423196369 : Nat.Prime 423196369 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 1), (7, 1), (17, 1), (43, 1), (1723, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p43 (.cons p1723 .nil)))))) (by decide +kernel)
private theorem p9310320119 : Nat.Prime 9310320119 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (11, 1), (423196369, 1)]) (.cons p2 (.cons p11 (.cons p423196369 .nil))) (by decide +kernel)
private theorem row24121 : Covered 24121 24122 :=
  one (certified_pair (j:=24121) (d:=21) p9310320077 p9310320119 (by decide +kernel))
private theorem p1499 : Nat.Prime 1499 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (107, 1)]) (.cons p2 (.cons p7 (.cons p107 .nil))) (by decide +kernel)
private theorem p2999 : Nat.Prime 2999 :=
  certified_prime (a:=17) (f:=[(2, 1), (1499, 1)]) (.cons p2 (.cons p1499 .nil)) (by decide +kernel)
private theorem p35281 : Nat.Prime 35281 :=
  certified_prime (a:=23) (f:=[(2, 4), (3, 2), (5, 1), (7, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p776183 : Nat.Prime 776183 :=
  certified_prime (a:=7) (f:=[(2, 1), (11, 1), (35281, 1)]) (.cons p2 (.cons p11 (.cons p35281 .nil))) (by decide +kernel)
private theorem p9311091269 : Nat.Prime 9311091269 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (2999, 1), (776183, 1)]) (.cons p2 (.cons p2999 (.cons p776183 .nil))) (by decide +kernel)
private theorem p467 : Nat.Prime 467 :=
  certified_prime (a:=2) (f:=[(2, 1), (233, 1)]) (.cons p2 (.cons p233 .nil)) (by decide +kernel)
private theorem p95011151 : Nat.Prime 95011151 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 2), (13, 1), (313, 1), (467, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p313 (.cons p467 .nil))))) (by decide +kernel)
private theorem p9311092799 : Nat.Prime 9311092799 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (7, 2), (95011151, 1)]) (.cons p2 (.cons p7 (.cons p95011151 .nil))) (by decide +kernel)
private theorem row24122 : Covered 24122 24123 :=
  one (certified_pair (j:=24122) (d:=765) p9311091269 p9311092799 (by decide +kernel))
private theorem p383 : Nat.Prime 383 :=
  certified_prime (a:=5) (f:=[(2, 1), (191, 1)]) (.cons p2 (.cons p191 .nil)) (by decide +kernel)
private theorem p38799433 : Nat.Prime 38799433 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (7, 1), (67, 1), (383, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p67 (.cons p383 .nil))))) (by decide +kernel)
private theorem p9311863921 : Nat.Prime 9311863921 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 4), (3, 1), (5, 1), (38799433, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p38799433 .nil)))) (by decide +kernel)
private theorem p55021 : Nat.Prime 55021 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p131 .nil))))) (by decide +kernel)
private theorem p9311864083 : Nat.Prime 9311864083 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (67, 1), (421, 1), (55021, 1)]) (.cons p2 (.cons p3 (.cons p67 (.cons p421 (.cons p55021 .nil))))) (by decide +kernel)
private theorem row24123 : Covered 24123 24124 :=
  one (certified_pair (j:=24123) (d:=81) p9311863921 p9311864083 (by decide +kernel))
private theorem p13831 : Nat.Prime 13831 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (461, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p461 .nil)))) (by decide +kernel)
private theorem p4785527 : Nat.Prime 4785527 :=
  certified_prime (a:=5) (f:=[(2, 1), (173, 1), (13831, 1)]) (.cons p2 (.cons p173 (.cons p13831 .nil))) (by decide +kernel)
private theorem p9312635543 : Nat.Prime 9312635543 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 1), (139, 1), (4785527, 1)]) (.cons p2 (.cons p7 (.cons p139 (.cons p4785527 .nil)))) (by decide +kernel)
private theorem p24121 : Nat.Prime 24121 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 2), (5, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p67 .nil)))) (by decide +kernel)
private theorem p12253469 : Nat.Prime 12253469 :=
  certified_prime (a:=2) (f:=[(2, 2), (127, 1), (24121, 1)]) (.cons p2 (.cons p127 (.cons p24121 .nil))) (by decide +kernel)
private theorem p465631823 : Nat.Prime 465631823 :=
  certified_prime (a:=10) (f:=[(2, 1), (19, 1), (12253469, 1)]) (.cons p2 (.cons p19 (.cons p12253469 .nil))) (by decide +kernel)
private theorem p9312636461 : Nat.Prime 9312636461 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (465631823, 1)]) (.cons p2 (.cons p5 (.cons p465631823 .nil))) (by decide +kernel)
private theorem row24124 : Covered 24124 24125 :=
  one (certified_pair (j:=24124) (d:=459) p9312635543 p9312636461 (by decide +kernel))
private theorem p2377 : Nat.Prime 2377 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p1155223 : Nat.Prime 1155223 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 5), (2377, 1)]) (.cons p2 (.cons p3 (.cons p2377 .nil))) (by decide +kernel)
private theorem p9313407827 : Nat.Prime 9313407827 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (29, 1), (139, 1), (1155223, 1)]) (.cons p2 (.cons p29 (.cons p139 (.cons p1155223 .nil)))) (by decide +kernel)
private theorem p4157771 : Nat.Prime 4157771 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (19, 1), (79, 1), (277, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p79 (.cons p277 .nil))))) (by decide +kernel)
private theorem p8315543 : Nat.Prime 8315543 :=
  certified_prime (a:=5) (f:=[(2, 1), (4157771, 1)]) (.cons p2 (.cons p4157771 .nil)) (by decide +kernel)
private theorem p116417603 : Nat.Prime 116417603 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (8315543, 1)]) (.cons p2 (.cons p7 (.cons p8315543 .nil))) (by decide +kernel)
private theorem p9313408241 : Nat.Prime 9313408241 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (5, 1), (116417603, 1)]) (.cons p2 (.cons p5 (.cons p116417603 .nil))) (by decide +kernel)
private theorem row24125 : Covered 24125 24126 :=
  one (certified_pair (j:=24125) (d:=207) p9313407827 p9313408241 (by decide +kernel))
private theorem p1559 : Nat.Prime 1559 :=
  certified_prime (a:=19) (f:=[(2, 1), (19, 1), (41, 1)]) (.cons p2 (.cons p19 (.cons p41 .nil))) (by decide +kernel)
private theorem p241 : Nat.Prime 241 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p2411 : Nat.Prime 2411 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (241, 1)]) (.cons p2 (.cons p5 (.cons p241 .nil))) (by decide +kernel)
private theorem p9314180023 : Nat.Prime 9314180023 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (59, 1), (1559, 1), (2411, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p59 (.cons p1559 (.cons p2411 .nil)))))) (by decide +kernel)
private theorem p617 : Nat.Prime 617 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (11, 1)]) (.cons p2 (.cons p7 (.cons p11 .nil))) (by decide +kernel)
private theorem p9314180173 : Nat.Prime 9314180173 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 2), (3, 3), (11, 1), (97, 1), (131, 1), (617, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p97 (.cons p131 (.cons p617 .nil)))))) (by decide +kernel)
private theorem row24126 : Covered 24126 24127 :=
  one (certified_pair (j:=24126) (d:=75) p9314180023 p9314180173 (by decide +kernel))
private theorem p601 : Nat.Prime 601 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p6011 : Nat.Prime 6011 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (601, 1)]) (.cons p2 (.cons p5 (.cons p601 .nil))) (by decide +kernel)
private theorem p36067 : Nat.Prime 36067 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (6011, 1)]) (.cons p2 (.cons p3 (.cons p6011 .nil))) (by decide +kernel)
private theorem p64567 : Nat.Prime 64567 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (17, 1), (211, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p211 .nil)))) (by decide +kernel)
private theorem p9314951957 : Nat.Prime 9314951957 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (36067, 1), (64567, 1)]) (.cons p2 (.cons p36067 (.cons p64567 .nil))) (by decide +kernel)
private theorem p883 : Nat.Prime 883 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 2)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p21529 : Nat.Prime 21529 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (13, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p23 .nil)))) (by decide +kernel)
private theorem p9314952431 : Nat.Prime 9314952431 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (5, 1), (7, 2), (883, 1), (21529, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p883 (.cons p21529 .nil))))) (by decide +kernel)
private theorem row24127 : Covered 24127 24128 :=
  one (certified_pair (j:=24127) (d:=237) p9314951957 p9314952431 (by decide +kernel))
private theorem p46507 : Nat.Prime 46507 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 1), (337, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p337 .nil)))) (by decide +kernel)
private theorem p50077 : Nat.Prime 50077 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (13, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p107 .nil)))) (by decide +kernel)
private theorem p9315724157 : Nat.Prime 9315724157 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (46507, 1), (50077, 1)]) (.cons p2 (.cons p46507 (.cons p50077 .nil))) (by decide +kernel)
private theorem p1003201 : Nat.Prime 1003201 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 1), (5, 2), (11, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p19 .nil))))) (by decide +kernel)
private theorem p9315724487 : Nat.Prime 9315724487 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (4643, 1), (1003201, 1)]) (.cons p2 (.cons p4643 (.cons p1003201 .nil))) (by decide +kernel)
private theorem row24128 : Covered 24128 24129 :=
  one (certified_pair (j:=24128) (d:=165) p9315724157 p9315724487 (by decide +kernel))
private theorem p1039 : Nat.Prime 1039 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (173, 1)]) (.cons p2 (.cons p3 (.cons p173 .nil))) (by decide +kernel)
private theorem p4157 : Nat.Prime 4157 :=
  certified_prime (a:=2) (f:=[(2, 2), (1039, 1)]) (.cons p2 (.cons p1039 .nil)) (by decide +kernel)
private theorem p58199 : Nat.Prime 58199 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (4157, 1)]) (.cons p2 (.cons p7 (.cons p4157 .nil))) (by decide +kernel)
private theorem p16877711 : Nat.Prime 16877711 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (29, 1), (58199, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p58199 .nil)))) (by decide +kernel)
private theorem p9316496473 : Nat.Prime 9316496473 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (3, 1), (23, 1), (16877711, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p16877711 .nil)))) (by decide +kernel)
private theorem p8887 : Nat.Prime 8887 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1481, 1)]) (.cons p2 (.cons p3 (.cons p1481 .nil))) (by decide +kernel)
private theorem p142193 : Nat.Prime 142193 :=
  certified_prime (a:=3) (f:=[(2, 4), (8887, 1)]) (.cons p2 (.cons p8887 .nil)) (by decide +kernel)
private theorem p853159 : Nat.Prime 853159 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (142193, 1)]) (.cons p2 (.cons p3 (.cons p142193 .nil))) (by decide +kernel)
private theorem p44364269 : Nat.Prime 44364269 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (853159, 1)]) (.cons p2 (.cons p13 (.cons p853159 .nil))) (by decide +kernel)
private theorem p9316496491 : Nat.Prime 9316496491 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (44364269, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p44364269 .nil))))) (by decide +kernel)
private theorem row24129 : Covered 24129 24130 :=
  one (certified_pair (j:=24129) (d:=9) p9316496473 p9316496491 (by decide +kernel))
private theorem p7109 : Nat.Prime 7109 :=
  certified_prime (a:=2) (f:=[(2, 2), (1777, 1)]) (.cons p2 (.cons p1777 .nil)) (by decide +kernel)
private theorem p131063 : Nat.Prime 131063 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (3449, 1)]) (.cons p2 (.cons p19 (.cons p3449 .nil))) (by decide +kernel)
private theorem p9317268671 : Nat.Prime 9317268671 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (7109, 1), (131063, 1)]) (.cons p2 (.cons p5 (.cons p7109 (.cons p131063 .nil)))) (by decide +kernel)
private theorem p9317268677 : Nat.Prime 9317268677 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (17, 4), (167, 2)]) (.cons p2 (.cons p17 (.cons p167 .nil))) (by decide +kernel)
private theorem row24130 : Covered 24130 24131 :=
  one (certified_pair (j:=24130) (d:=3) p9317268671 p9317268677 (by decide +kernel))
private theorem p2067001 : Nat.Prime 2067001 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 3), (13, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p53 .nil))))) (by decide +kernel)
private theorem p95082047 : Nat.Prime 95082047 :=
  certified_prime (a:=5) (f:=[(2, 1), (23, 1), (2067001, 1)]) (.cons p2 (.cons p23 (.cons p2067001 .nil))) (by decide +kernel)
private theorem p9318040607 : Nat.Prime 9318040607 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 2), (95082047, 1)]) (.cons p2 (.cons p7 (.cons p95082047 .nil))) (by decide +kernel)
private theorem p9511 : Nat.Prime 9511 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (317, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p317 .nil)))) (by decide +kernel)
private theorem p26174273 : Nat.Prime 26174273 :=
  certified_prime (a:=3) (f:=[(2, 6), (43, 1), (9511, 1)]) (.cons p2 (.cons p43 (.cons p9511 .nil))) (by decide +kernel)
private theorem p9318041189 : Nat.Prime 9318041189 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (89, 1), (26174273, 1)]) (.cons p2 (.cons p89 (.cons p26174273 .nil))) (by decide +kernel)
private theorem row24131 : Covered 24131 24132 :=
  one (certified_pair (j:=24131) (d:=291) p9318040607 p9318041189 (by decide +kernel))
private theorem p1759 : Nat.Prime 1759 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (293, 1)]) (.cons p2 (.cons p3 (.cons p293 .nil))) (by decide +kernel)
private theorem p9318812611 : Nat.Prime 9318812611 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 1), (3, 1), (5, 1), (137, 1), (1289, 1), (1759, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p137 (.cons p1289 (.cons p1759 .nil)))))) (by decide +kernel)
private theorem p42131 : Nat.Prime 42131 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (383, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p383 .nil)))) (by decide +kernel)
private theorem p84263 : Nat.Prime 84263 :=
  certified_prime (a:=5) (f:=[(2, 1), (42131, 1)]) (.cons p2 (.cons p42131 .nil)) (by decide +kernel)
private theorem p9318813697 : Nat.Prime 9318813697 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 12), (3, 3), (84263, 1)]) (.cons p2 (.cons p3 (.cons p84263 .nil))) (by decide +kernel)
private theorem row24132 : Covered 24132 24133 :=
  one (certified_pair (j:=24132) (d:=543) p9318812611 p9318813697 (by decide +kernel))
private theorem p12101 : Nat.Prime 12101 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 2), (11, 2)]) (.cons p2 (.cons p5 (.cons p11 .nil))) (by decide +kernel)
private theorem p9319585151 : Nat.Prime 9319585151 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 2), (73, 1), (211, 1), (12101, 1)]) (.cons p2 (.cons p5 (.cons p73 (.cons p211 (.cons p12101 .nil))))) (by decide +kernel)
private theorem p5347 : Nat.Prime 5347 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 5), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p3301 : Nat.Prime 3301 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p72623 : Nat.Prime 72623 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (3301, 1)]) (.cons p2 (.cons p11 (.cons p3301 .nil))) (by decide +kernel)
private theorem p435739 : Nat.Prime 435739 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (72623, 1)]) (.cons p2 (.cons p3 (.cons p72623 .nil))) (by decide +kernel)
private theorem p9319585733 : Nat.Prime 9319585733 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5347, 1), (435739, 1)]) (.cons p2 (.cons p5347 (.cons p435739 .nil))) (by decide +kernel)
private theorem row24133 : Covered 24133 24134 :=
  one (certified_pair (j:=24133) (d:=291) p9319585151 p9319585733 (by decide +kernel))
private theorem p60521803 : Nat.Prime 60521803 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (17, 2), (19, 1), (167, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 (.cons p19 (.cons p167 .nil)))))) (by decide +kernel)
private theorem p9320357663 : Nat.Prime 9320357663 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 1), (11, 1), (60521803, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p60521803 .nil)))) (by decide +kernel)
private theorem p4021 : Nat.Prime 4021 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p67 .nil)))) (by decide +kernel)
private theorem p7060877 : Nat.Prime 7060877 :=
  certified_prime (a:=2) (f:=[(2, 2), (439, 1), (4021, 1)]) (.cons p2 (.cons p439 (.cons p4021 .nil))) (by decide +kernel)
private theorem p42365263 : Nat.Prime 42365263 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7060877, 1)]) (.cons p2 (.cons p3 (.cons p7060877 .nil))) (by decide +kernel)
private theorem p9320357861 : Nat.Prime 9320357861 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (42365263, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p42365263 .nil)))) (by decide +kernel)
private theorem row24134 : Covered 24134 24135 :=
  one (certified_pair (j:=24134) (d:=99) p9320357663 p9320357861 (by decide +kernel))
private theorem p172021 : Nat.Prime 172021 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (47, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p47 (.cons p61 .nil))))) (by decide +kernel)
private theorem p9321129907 : Nat.Prime 9321129907 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (821, 1), (172021, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p821 (.cons p172021 .nil))))) (by decide +kernel)
private theorem p38838043 : Nat.Prime 38838043 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 4), (149, 1), (1609, 1)]) (.cons p2 (.cons p3 (.cons p149 (.cons p1609 .nil)))) (by decide +kernel)
private theorem p9321130321 : Nat.Prime 9321130321 :=
  certified_prime_with_fuel (fuel:=34) (a:=14) (f:=[(2, 4), (3, 1), (5, 1), (38838043, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p38838043 .nil)))) (by decide +kernel)
private theorem row24135 : Covered 24135 24136 :=
  one (certified_pair (j:=24135) (d:=207) p9321129907 p9321130321 (by decide +kernel))
private theorem p10141 : Nat.Prime 10141 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (13, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p101411 : Nat.Prime 101411 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (10141, 1)]) (.cons p2 (.cons p5 (.cons p10141 .nil))) (by decide +kernel)
private theorem p9321901943 : Nat.Prime 9321901943 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (19, 1), (41, 1), (59, 1), (101411, 1)]) (.cons p2 (.cons p19 (.cons p41 (.cons p59 (.cons p101411 .nil))))) (by decide +kernel)
private theorem p1361 : Nat.Prime 1361 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p17 .nil))) (by decide +kernel)
private theorem p11119 : Nat.Prime 11119 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p109 .nil)))) (by decide +kernel)
private theorem p30265919 : Nat.Prime 30265919 :=
  certified_prime (a:=13) (f:=[(2, 1), (1361, 1), (11119, 1)]) (.cons p2 (.cons p1361 (.cons p11119 .nil))) (by decide +kernel)
private theorem p9321903053 : Nat.Prime 9321903053 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (11, 1), (30265919, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p30265919 .nil)))) (by decide +kernel)
private theorem row24136 : Covered 24136 24137 :=
  one (certified_pair (j:=24136) (d:=555) p9321901943 p9321903053 (by decide +kernel))
private theorem p5059 : Nat.Prime 5059 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (281, 1)]) (.cons p2 (.cons p3 (.cons p281 .nil))) (by decide +kernel)
private theorem p349 : Nat.Prime 349 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p30713 : Nat.Prime 30713 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (349, 1)]) (.cons p2 (.cons p11 (.cons p349 .nil))) (by decide +kernel)
private theorem p184279 : Nat.Prime 184279 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (30713, 1)]) (.cons p2 (.cons p3 (.cons p30713 .nil))) (by decide +kernel)
private theorem p9322674611 : Nat.Prime 9322674611 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (5059, 1), (184279, 1)]) (.cons p2 (.cons p5 (.cons p5059 (.cons p184279 .nil)))) (by decide +kernel)
private theorem p4093 : Nat.Prime 4093 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p31 .nil)))) (by decide +kernel)
private theorem p659 : Nat.Prime 659 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (47, 1)]) (.cons p2 (.cons p7 (.cons p47 .nil))) (by decide +kernel)
private theorem p11863 : Nat.Prime 11863 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (659, 1)]) (.cons p2 (.cons p3 (.cons p659 .nil))) (by decide +kernel)
private theorem p142357 : Nat.Prime 142357 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (11863, 1)]) (.cons p2 (.cons p3 (.cons p11863 .nil))) (by decide +kernel)
private theorem p9322675217 : Nat.Prime 9322675217 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (4093, 1), (142357, 1)]) (.cons p2 (.cons p4093 (.cons p142357 .nil))) (by decide +kernel)
private theorem row24137 : Covered 24137 24138 :=
  one (certified_pair (j:=24137) (d:=303) p9322674611 p9322675217 (by decide +kernel))
private theorem p457 : Nat.Prime 457 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p19 .nil))) (by decide +kernel)
private theorem p110993419 : Nat.Prime 110993419 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (103, 1), (131, 1), (457, 1)]) (.cons p2 (.cons p3 (.cons p103 (.cons p131 (.cons p457 .nil))))) (by decide +kernel)
private theorem p9323447197 : Nat.Prime 9323447197 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (110993419, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p110993419 .nil)))) (by decide +kernel)
private theorem p487 : Nat.Prime 487 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 5)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p1231 : Nat.Prime 1231 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 .nil)))) (by decide +kernel)
private theorem p132949 : Nat.Prime 132949 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (1231, 1)]) (.cons p2 (.cons p3 (.cons p1231 .nil))) (by decide +kernel)
private theorem p258984653 : Nat.Prime 258984653 :=
  certified_prime (a:=2) (f:=[(2, 2), (487, 1), (132949, 1)]) (.cons p2 (.cons p487 (.cons p132949 .nil))) (by decide +kernel)
private theorem p517969307 : Nat.Prime 517969307 :=
  certified_prime (a:=2) (f:=[(2, 1), (258984653, 1)]) (.cons p2 (.cons p258984653 .nil)) (by decide +kernel)
private theorem p9323447527 : Nat.Prime 9323447527 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (3, 2), (517969307, 1)]) (.cons p2 (.cons p3 (.cons p517969307 .nil))) (by decide +kernel)
private theorem row24138 : Covered 24138 24139 :=
  one (certified_pair (j:=24138) (d:=165) p9323447197 p9323447527 (by decide +kernel))
private theorem p4283 : Nat.Prime 4283 :=
  certified_prime (a:=2) (f:=[(2, 1), (2141, 1)]) (.cons p2 (.cons p2141 .nil)) (by decide +kernel)
private theorem p7507 : Nat.Prime 7507 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (139, 1)]) (.cons p2 (.cons p3 (.cons p139 .nil))) (by decide +kernel)
private theorem p9324219491 : Nat.Prime 9324219491 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (5, 1), (29, 1), (4283, 1), (7507, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p4283 (.cons p7507 .nil))))) (by decide +kernel)
private theorem p18583 : Nat.Prime 18583 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (19, 1), (163, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p163 .nil)))) (by decide +kernel)
private theorem p743321 : Nat.Prime 743321 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (18583, 1)]) (.cons p2 (.cons p5 (.cons p18583 .nil))) (by decide +kernel)
private theorem p5946569 : Nat.Prime 5946569 :=
  certified_prime (a:=3) (f:=[(2, 3), (743321, 1)]) (.cons p2 (.cons p743321 .nil)) (by decide +kernel)
private theorem p9324220193 : Nat.Prime 9324220193 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 5), (7, 2), (5946569, 1)]) (.cons p2 (.cons p7 (.cons p5946569 .nil))) (by decide +kernel)
private theorem row24139 : Covered 24139 24140 :=
  one (certified_pair (j:=24139) (d:=351) p9324219491 p9324220193 (by decide +kernel))
private theorem p2153 : Nat.Prime 2153 :=
  certified_prime (a:=3) (f:=[(2, 3), (269, 1)]) (.cons p2 (.cons p269 .nil)) (by decide +kernel)
private theorem p19687 : Nat.Prime 19687 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (17, 1), (193, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p193 .nil)))) (by decide +kernel)
private theorem p196871 : Nat.Prime 196871 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (19687, 1)]) (.cons p2 (.cons p5 (.cons p19687 .nil))) (by decide +kernel)
private theorem p9324991787 : Nat.Prime 9324991787 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (11, 1), (2153, 1), (196871, 1)]) (.cons p2 (.cons p11 (.cons p2153 (.cons p196871 .nil)))) (by decide +kernel)
private theorem p9324992921 : Nat.Prime 9324992921 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 1), (29, 1), (139, 1), (151, 1), (383, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p139 (.cons p151 (.cons p383 .nil)))))) (by decide +kernel)
private theorem row24140 : Covered 24140 24141 :=
  one (certified_pair (j:=24140) (d:=567) p9324991787 p9324992921 (by decide +kernel))
private theorem p76303 : Nat.Prime 76303 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 5), (157, 1)]) (.cons p2 (.cons p3 (.cons p157 .nil))) (by decide +kernel)
private theorem p763031 : Nat.Prime 763031 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (76303, 1)]) (.cons p2 (.cons p5 (.cons p76303 .nil))) (by decide +kernel)
private theorem p9325764883 : Nat.Prime 9325764883 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (97, 1), (763031, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p97 (.cons p763031 .nil))))) (by decide +kernel)
private theorem p3185029 : Nat.Prime 3185029 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 3), (7, 1), (11, 1), (383, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p383 .nil))))) (by decide +kernel)
private theorem p9325764913 : Nat.Prime 9325764913 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 4), (3, 1), (61, 1), (3185029, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p3185029 .nil)))) (by decide +kernel)
private theorem row24141 : Covered 24141 24142 :=
  one (certified_pair (j:=24141) (d:=15) p9325764883 p9325764913 (by decide +kernel))
private theorem p701 : Nat.Prime 701 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (7, 1)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p9326537219 : Nat.Prime 9326537219 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (59, 1), (137, 1), (701, 1), (823, 1)]) (.cons p2 (.cons p59 (.cons p137 (.cons p701 (.cons p823 .nil))))) (by decide +kernel)
private theorem p85121 : Nat.Prime 85121 :=
  certified_prime (a:=6) (f:=[(2, 7), (5, 1), (7, 1), (19, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p19 .nil)))) (by decide +kernel)
private theorem p9326537729 : Nat.Prime 9326537729 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 10), (107, 1), (85121, 1)]) (.cons p2 (.cons p107 (.cons p85121 .nil))) (by decide +kernel)
private theorem row24142 : Covered 24142 24143 :=
  one (certified_pair (j:=24142) (d:=255) p9326537219 p9326537729 (by decide +kernel))
private theorem p1583 : Nat.Prime 1583 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (113, 1)]) (.cons p2 (.cons p7 (.cons p113 .nil))) (by decide +kernel)
private theorem p3167 : Nat.Prime 3167 :=
  certified_prime (a:=5) (f:=[(2, 1), (1583, 1)]) (.cons p2 (.cons p1583 .nil)) (by decide +kernel)
private theorem p709409 : Nat.Prime 709409 :=
  certified_prime (a:=3) (f:=[(2, 5), (7, 1), (3167, 1)]) (.cons p2 (.cons p7 (.cons p3167 .nil))) (by decide +kernel)
private theorem p9327309533 : Nat.Prime 9327309533 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (19, 1), (173, 1), (709409, 1)]) (.cons p2 (.cons p19 (.cons p173 (.cons p709409 .nil)))) (by decide +kernel)
private theorem p84793733 : Nat.Prime 84793733 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (23, 1), (179, 1), (271, 1)]) (.cons p2 (.cons p19 (.cons p23 (.cons p179 (.cons p271 .nil))))) (by decide +kernel)
private theorem p9327310631 : Nat.Prime 9327310631 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (5, 1), (11, 1), (84793733, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p84793733 .nil)))) (by decide +kernel)
private theorem row24143 : Covered 24143 24144 :=
  one (certified_pair (j:=24143) (d:=549) p9327309533 p9327310631 (by decide +kernel))
private theorem p59795401 : Nat.Prime 59795401 :=
  certified_prime (a:=29) (f:=[(2, 3), (3, 1), (5, 2), (7, 1), (23, 1), (619, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p23 (.cons p619 .nil)))))) (by decide +kernel)
private theorem p9328082557 : Nat.Prime 9328082557 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (59795401, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p59795401 .nil)))) (by decide +kernel)
private theorem p947 : Nat.Prime 947 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (43, 1)]) (.cons p2 (.cons p11 (.cons p43 .nil))) (by decide +kernel)
private theorem p30483931 : Nat.Prime 30483931 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (29, 1), (37, 1), (947, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p37 (.cons p947 .nil)))))) (by decide +kernel)
private theorem p9328082887 : Nat.Prime 9328082887 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (3, 2), (17, 1), (30483931, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p30483931 .nil)))) (by decide +kernel)
private theorem row24144 : Covered 24144 24145 :=
  one (certified_pair (j:=24144) (d:=165) p9328082557 p9328082887 (by decide +kernel))
private theorem p6053 : Nat.Prime 6053 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (89, 1)]) (.cons p2 (.cons p17 (.cons p89 .nil))) (by decide +kernel)
private theorem p12107 : Nat.Prime 12107 :=
  certified_prime (a:=2) (f:=[(2, 1), (6053, 1)]) (.cons p2 (.cons p6053 .nil)) (by decide +kernel)
private theorem p9173 : Nat.Prime 9173 :=
  certified_prime (a:=2) (f:=[(2, 2), (2293, 1)]) (.cons p2 (.cons p2293 .nil)) (by decide +kernel)
private theorem p385267 : Nat.Prime 385267 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (9173, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p9173 .nil)))) (by decide +kernel)
private theorem p9328855139 : Nat.Prime 9328855139 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (12107, 1), (385267, 1)]) (.cons p2 (.cons p12107 (.cons p385267 .nil))) (by decide +kernel)
private theorem p2281 : Nat.Prime 2281 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p232663 : Nat.Prime 232663 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (2281, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p2281 .nil)))) (by decide +kernel)
private theorem p9328855649 : Nat.Prime 9328855649 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 5), (7, 1), (179, 1), (232663, 1)]) (.cons p2 (.cons p7 (.cons p179 (.cons p232663 .nil)))) (by decide +kernel)
private theorem row24145 : Covered 24145 24146 :=
  one (certified_pair (j:=24145) (d:=255) p9328855139 p9328855649 (by decide +kernel))
private theorem p1409 : Nat.Prime 1409 :=
  certified_prime (a:=3) (f:=[(2, 7), (11, 1)]) (.cons p2 (.cons p11 .nil)) (by decide +kernel)
private theorem p2819 : Nat.Prime 2819 :=
  certified_prime (a:=2) (f:=[(2, 1), (1409, 1)]) (.cons p2 (.cons p1409 .nil)) (by decide +kernel)
private theorem p5639 : Nat.Prime 5639 :=
  certified_prime (a:=7) (f:=[(2, 1), (2819, 1)]) (.cons p2 (.cons p2819 .nil)) (by decide +kernel)
private theorem p11279 : Nat.Prime 11279 :=
  certified_prime (a:=7) (f:=[(2, 1), (5639, 1)]) (.cons p2 (.cons p5639 .nil)) (by decide +kernel)
private theorem p25849 : Nat.Prime 25849 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (359, 1)]) (.cons p2 (.cons p3 (.cons p359 .nil))) (by decide +kernel)
private theorem p9329627873 : Nat.Prime 9329627873 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (11279, 1), (25849, 1)]) (.cons p2 (.cons p11279 (.cons p25849 .nil))) (by decide +kernel)
private theorem p243479 : Nat.Prime 243479 :=
  certified_prime (a:=11) (f:=[(2, 1), (23, 1), (67, 1), (79, 1)]) (.cons p2 (.cons p23 (.cons p67 (.cons p79 .nil)))) (by decide +kernel)
private theorem p9329628323 : Nat.Prime 9329628323 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 2), (17, 1), (23, 1), (243479, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p23 (.cons p243479 .nil))))) (by decide +kernel)
private theorem row24146 : Covered 24146 24147 :=
  one (certified_pair (j:=24146) (d:=225) p9329627873 p9329628323 (by decide +kernel))
private theorem p38861 : Nat.Prime 38861 :=
  certified_prime (a:=14) (f:=[(2, 2), (5, 1), (29, 1), (67, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p67 .nil)))) (by decide +kernel)
private theorem p310889 : Nat.Prime 310889 :=
  certified_prime (a:=3) (f:=[(2, 3), (38861, 1)]) (.cons p2 (.cons p38861 .nil)) (by decide +kernel)
private theorem p9330400669 : Nat.Prime 9330400669 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (41, 1), (61, 1), (310889, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p61 (.cons p310889 .nil))))) (by decide +kernel)
private theorem p13907 : Nat.Prime 13907 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (409, 1)]) (.cons p2 (.cons p17 (.cons p409 .nil))) (by decide +kernel)
private theorem p1553 : Nat.Prime 1553 :=
  certified_prime (a:=3) (f:=[(2, 4), (97, 1)]) (.cons p2 (.cons p97 .nil)) (by decide +kernel)
private theorem p37273 : Nat.Prime 37273 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (1553, 1)]) (.cons p2 (.cons p3 (.cons p1553 .nil))) (by decide +kernel)
private theorem p9330400999 : Nat.Prime 9330400999 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (13907, 1), (37273, 1)]) (.cons p2 (.cons p3 (.cons p13907 (.cons p37273 .nil)))) (by decide +kernel)
private theorem row24147 : Covered 24147 24148 :=
  one (certified_pair (j:=24147) (d:=165) p9330400669 p9330400999 (by decide +kernel))
private theorem p36563 : Nat.Prime 36563 :=
  certified_prime (a:=2) (f:=[(2, 1), (101, 1), (181, 1)]) (.cons p2 (.cons p101 (.cons p181 .nil))) (by decide +kernel)
private theorem p5338199 : Nat.Prime 5338199 :=
  certified_prime (a:=11) (f:=[(2, 1), (73, 1), (36563, 1)]) (.cons p2 (.cons p73 (.cons p36563 .nil))) (by decide +kernel)
private theorem p9331171853 : Nat.Prime 9331171853 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (19, 1), (23, 1), (5338199, 1)]) (.cons p2 (.cons p19 (.cons p23 (.cons p5338199 .nil)))) (by decide +kernel)
private theorem p2551 : Nat.Prime 2551 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 2), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p9331175351 : Nat.Prime 9331175351 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 2), (7, 2), (1493, 1), (2551, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p1493 (.cons p2551 .nil))))) (by decide +kernel)
private theorem row24148 : Covered 24148 24149 :=
  one (certified_pair (j:=24148) (d:=1749) p9331171853 p9331175351 (by decide +kernel))
private theorem p3329 : Nat.Prime 3329 :=
  certified_prime (a:=3) (f:=[(2, 8), (13, 1)]) (.cons p2 (.cons p13 .nil)) (by decide +kernel)
private theorem p99871 : Nat.Prime 99871 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (3329, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p3329 .nil)))) (by decide +kernel)
private theorem p116649329 : Nat.Prime 116649329 :=
  certified_prime (a:=3) (f:=[(2, 4), (73, 1), (99871, 1)]) (.cons p2 (.cons p73 (.cons p99871 .nil))) (by decide +kernel)
private theorem p9331946321 : Nat.Prime 9331946321 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (5, 1), (116649329, 1)]) (.cons p2 (.cons p5 (.cons p116649329 .nil))) (by decide +kernel)
private theorem p6163 : Nat.Prime 6163 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p79 .nil)))) (by decide +kernel)
private theorem p36979 : Nat.Prime 36979 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (6163, 1)]) (.cons p2 (.cons p3 (.cons p6163 .nil))) (by decide +kernel)
private theorem p9331946483 : Nat.Prime 9331946483 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (19, 1), (29, 1), (229, 1), (36979, 1)]) (.cons p2 (.cons p19 (.cons p29 (.cons p229 (.cons p36979 .nil))))) (by decide +kernel)
private theorem row24149 : Covered 24149 24150 :=
  one (certified_pair (j:=24149) (d:=81) p9331946321 p9331946483 (by decide +kernel))
private theorem p727 : Nat.Prime 727 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (11, 2)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p4363 : Nat.Prime 4363 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (727, 1)]) (.cons p2 (.cons p3 (.cons p727 .nil))) (by decide +kernel)
private theorem p141404831 : Nat.Prime 141404831 :=
  certified_prime (a:=21) (f:=[(2, 1), (5, 1), (7, 1), (463, 1), (4363, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p463 (.cons p4363 .nil))))) (by decide +kernel)
private theorem p9332718847 : Nat.Prime 9332718847 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (3, 1), (11, 1), (141404831, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p141404831 .nil)))) (by decide +kernel)
private theorem p22220761 : Nat.Prime 22220761 :=
  certified_prime (a:=19) (f:=[(2, 3), (3, 1), (5, 1), (23, 1), (83, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p83 (.cons p97 .nil)))))) (by decide +kernel)
private theorem p9332719621 : Nat.Prime 9332719621 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (22220761, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p22220761 .nil))))) (by decide +kernel)
private theorem row24150 : Covered 24150 24151 :=
  one (certified_pair (j:=24150) (d:=387) p9332718847 p9332719621 (by decide +kernel))
private theorem p4666745621 : Nat.Prime 4666745621 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (37, 1), (47, 1), (109, 1), (1231, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p47 (.cons p109 (.cons p1231 .nil)))))) (by decide +kernel)
private theorem p9333491243 : Nat.Prime 9333491243 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (4666745621, 1)]) (.cons p2 (.cons p4666745621 .nil)) (by decide +kernel)
private theorem p58073 : Nat.Prime 58073 :=
  certified_prime (a:=5) (f:=[(2, 3), (7, 1), (17, 1), (61, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p61 .nil)))) (by decide +kernel)
private theorem p23809931 : Nat.Prime 23809931 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (41, 1), (58073, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p58073 .nil)))) (by decide +kernel)
private theorem p9333492953 : Nat.Prime 9333492953 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (7, 2), (23809931, 1)]) (.cons p2 (.cons p7 (.cons p23809931 .nil))) (by decide +kernel)
private theorem row24151 : Covered 24151 24152 :=
  one (certified_pair (j:=24151) (d:=855) p9333491243 p9333492953 (by decide +kernel))
private theorem p2683 : Nat.Prime 2683 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (149, 1)]) (.cons p2 (.cons p3 (.cons p149 .nil))) (by decide +kernel)
private theorem p233356609 : Nat.Prime 233356609 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 2), (151, 1), (2683, 1)]) (.cons p2 (.cons p3 (.cons p151 (.cons p2683 .nil)))) (by decide +kernel)
private theorem p9334264361 : Nat.Prime 9334264361 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 3), (5, 1), (233356609, 1)]) (.cons p2 (.cons p5 (.cons p233356609 .nil))) (by decide +kernel)
private theorem p9491 : Nat.Prime 9491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (13, 1), (73, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p73 .nil)))) (by decide +kernel)
private theorem p2927 : Nat.Prime 2927 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (11, 1), (19, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p19 .nil)))) (by decide +kernel)
private theorem p70249 : Nat.Prime 70249 :=
  certified_prime (a:=23) (f:=[(2, 3), (3, 1), (2927, 1)]) (.cons p2 (.cons p3 (.cons p2927 .nil))) (by decide +kernel)
private theorem p9334265627 : Nat.Prime 9334265627 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (9491, 1), (70249, 1)]) (.cons p2 (.cons p7 (.cons p9491 (.cons p70249 .nil)))) (by decide +kernel)
private theorem row24152 : Covered 24152 24153 :=
  one (certified_pair (j:=24152) (d:=633) p9334264361 p9334265627 (by decide +kernel))
private theorem p6553 : Nat.Prime 6553 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 2), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p9335036833 : Nat.Prime 9335036833 :=
  certified_prime_with_fuel (fuel:=34) (a:=15) (f:=[(2, 5), (3, 1), (11, 1), (19, 1), (71, 1), (6553, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p19 (.cons p71 (.cons p6553 .nil)))))) (by decide +kernel)
private theorem p577 : Nat.Prime 577 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 2)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p36929 : Nat.Prime 36929 :=
  certified_prime (a:=3) (f:=[(2, 6), (577, 1)]) (.cons p2 (.cons p577 .nil)) (by decide +kernel)
private theorem p73859 : Nat.Prime 73859 :=
  certified_prime (a:=2) (f:=[(2, 1), (36929, 1)]) (.cons p2 (.cons p36929 .nil)) (by decide +kernel)
private theorem p9335039011 : Nat.Prime 9335039011 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (383, 1), (73859, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p383 (.cons p73859 .nil)))))) (by decide +kernel)
private theorem row24153 : Covered 24153 24154 :=
  one (certified_pair (j:=24153) (d:=1089) p9335036833 p9335039011 (by decide +kernel))
private theorem p86111 : Nat.Prime 86111 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (79, 1), (109, 1)]) (.cons p2 (.cons p5 (.cons p79 (.cons p109 .nil)))) (by decide +kernel)
private theorem p20838863 : Nat.Prime 20838863 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 2), (86111, 1)]) (.cons p2 (.cons p11 (.cons p86111 .nil))) (by decide +kernel)
private theorem p1166976329 : Nat.Prime 1166976329 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (20838863, 1)]) (.cons p2 (.cons p7 (.cons p20838863 .nil))) (by decide +kernel)
private theorem p9335810633 : Nat.Prime 9335810633 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (1166976329, 1)]) (.cons p2 (.cons p1166976329 .nil)) (by decide +kernel)
private theorem p120431 : Nat.Prime 120431 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (12043, 1)]) (.cons p2 (.cons p5 (.cons p12043 .nil))) (by decide +kernel)
private theorem p933581113 : Nat.Prime 933581113 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (17, 1), (19, 1), (120431, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p19 (.cons p120431 .nil))))) (by decide +kernel)
private theorem p9335811131 : Nat.Prime 9335811131 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (933581113, 1)]) (.cons p2 (.cons p5 (.cons p933581113 .nil))) (by decide +kernel)
private theorem row24154 : Covered 24154 24155 :=
  one (certified_pair (j:=24154) (d:=249) p9335810633 p9335811131 (by decide +kernel))
private theorem p563 : Nat.Prime 563 :=
  certified_prime (a:=2) (f:=[(2, 1), (281, 1)]) (.cons p2 (.cons p281 .nil)) (by decide +kernel)
private theorem p8461 : Nat.Prime 8461 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (5, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p47 .nil)))) (by decide +kernel)
private theorem p236909 : Nat.Prime 236909 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (8461, 1)]) (.cons p2 (.cons p7 (.cons p8461 .nil))) (by decide +kernel)
private theorem p9336583691 : Nat.Prime 9336583691 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (563, 1), (236909, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p563 (.cons p236909 .nil))))) (by decide +kernel)
private theorem p123083 : Nat.Prime 123083 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (41, 1), (79, 1)]) (.cons p2 (.cons p19 (.cons p41 (.cons p79 .nil)))) (by decide +kernel)
private theorem p1167073007 : Nat.Prime 1167073007 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (431, 1), (123083, 1)]) (.cons p2 (.cons p11 (.cons p431 (.cons p123083 .nil)))) (by decide +kernel)
private theorem p9336584057 : Nat.Prime 9336584057 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (1167073007, 1)]) (.cons p2 (.cons p1167073007 .nil)) (by decide +kernel)
private theorem row24155 : Covered 24155 24156 :=
  one (certified_pair (j:=24155) (d:=183) p9336583691 p9336584057 (by decide +kernel))
private theorem p4871 : Nat.Prime 4871 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (487, 1)]) (.cons p2 (.cons p5 (.cons p487 .nil))) (by decide +kernel)
private theorem p119709697 : Nat.Prime 119709697 :=
  certified_prime (a:=5) (f:=[(2, 13), (3, 1), (4871, 1)]) (.cons p2 (.cons p3 (.cons p4871 .nil))) (by decide +kernel)
private theorem p9337356367 : Nat.Prime 9337356367 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (119709697, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p119709697 .nil)))) (by decide +kernel)
private theorem p587 : Nat.Prime 587 :=
  certified_prime (a:=2) (f:=[(2, 1), (293, 1)]) (.cons p2 (.cons p293 .nil)) (by decide +kernel)
private theorem p23671 : Nat.Prime 23671 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (263, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p263 .nil)))) (by decide +kernel)
private theorem p111159017 : Nat.Prime 111159017 :=
  certified_prime (a:=3) (f:=[(2, 3), (587, 1), (23671, 1)]) (.cons p2 (.cons p587 (.cons p23671 .nil))) (by decide +kernel)
private theorem p9337357429 : Nat.Prime 9337357429 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (111159017, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p111159017 .nil)))) (by decide +kernel)
private theorem row24156 : Covered 24156 24157 :=
  one (certified_pair (j:=24156) (d:=531) p9337356367 p9337357429 (by decide +kernel))
private theorem p178127 : Nat.Prime 178127 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 2), (17, 1), (31, 1)]) (.cons p2 (.cons p13 (.cons p17 (.cons p31 .nil)))) (by decide +kernel)
private theorem p9338129849 : Nat.Prime 9338129849 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (6553, 1), (178127, 1)]) (.cons p2 (.cons p6553 (.cons p178127 .nil))) (by decide +kernel)
private theorem p283 : Nat.Prime 283 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p23773 : Nat.Prime 23773 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (283, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p283 .nil)))) (by decide +kernel)
private theorem p16498463 : Nat.Prime 16498463 :=
  certified_prime (a:=5) (f:=[(2, 1), (347, 1), (23773, 1)]) (.cons p2 (.cons p347 (.cons p23773 .nil))) (by decide +kernel)
private theorem p9338130059 : Nat.Prime 9338130059 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (283, 1), (16498463, 1)]) (.cons p2 (.cons p283 (.cons p16498463 .nil))) (by decide +kernel)
private theorem row24157 : Covered 24157 24158 :=
  one (certified_pair (j:=24157) (d:=105) p9338129849 p9338130059 (by decide +kernel))
private theorem p14064613 : Nat.Prime 14064613 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (43, 1), (97, 1), (281, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p97 (.cons p281 .nil))))) (by decide +kernel)
private theorem p9338903033 : Nat.Prime 9338903033 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (83, 1), (14064613, 1)]) (.cons p2 (.cons p83 (.cons p14064613 .nil))) (by decide +kernel)
private theorem p83383 : Nat.Prime 83383 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (1069, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p1069 .nil)))) (by decide +kernel)
private theorem p1334129 : Nat.Prime 1334129 :=
  certified_prime (a:=3) (f:=[(2, 4), (83383, 1)]) (.cons p2 (.cons p83383 .nil)) (by decide +kernel)
private theorem p186778061 : Nat.Prime 186778061 :=
  certified_prime (a:=11) (f:=[(2, 2), (5, 1), (7, 1), (1334129, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p1334129 .nil)))) (by decide +kernel)
private theorem p9338903051 : Nat.Prime 9338903051 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 2), (186778061, 1)]) (.cons p2 (.cons p5 (.cons p186778061 .nil))) (by decide +kernel)
private theorem row24158 : Covered 24158 24159 :=
  one (certified_pair (j:=24158) (d:=9) p9338903033 p9338903051 (by decide +kernel))
private theorem p2389 : Nat.Prime 2389 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (199, 1)]) (.cons p2 (.cons p3 (.cons p199 .nil))) (by decide +kernel)
private theorem p9339676051 : Nat.Prime 9339676051 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (5, 2), (67, 1), (389, 1), (2389, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p67 (.cons p389 (.cons p2389 .nil)))))) (by decide +kernel)
private theorem p21619621 : Nat.Prime 21619621 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (11, 1), (61, 1), (179, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p61 (.cons p179 .nil)))))) (by decide +kernel)
private theorem p9339676273 : Nat.Prime 9339676273 :=
  certified_prime_with_fuel (fuel:=34) (a:=15) (f:=[(2, 4), (3, 3), (21619621, 1)]) (.cons p2 (.cons p3 (.cons p21619621 .nil))) (by decide +kernel)
private theorem row24159 : Covered 24159 24160 :=
  one (certified_pair (j:=24159) (d:=111) p9339676051 p9339676273 (by decide +kernel))
private theorem p3931 : Nat.Prime 3931 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p131 .nil)))) (by decide +kernel)
private theorem p23761 : Nat.Prime 23761 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 3), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p9340449101 : Nat.Prime 9340449101 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 2), (3931, 1), (23761, 1)]) (.cons p2 (.cons p5 (.cons p3931 (.cons p23761 .nil)))) (by decide +kernel)
private theorem p103141 : Nat.Prime 103141 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 3), (5, 1), (191, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p191 .nil)))) (by decide +kernel)
private theorem p16502561 : Nat.Prime 16502561 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (103141, 1)]) (.cons p2 (.cons p5 (.cons p103141 .nil))) (by decide +kernel)
private theorem p9340449527 : Nat.Prime 9340449527 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (283, 1), (16502561, 1)]) (.cons p2 (.cons p283 (.cons p16502561 .nil))) (by decide +kernel)
private theorem row24160 : Covered 24160 24161 :=
  one (certified_pair (j:=24160) (d:=213) p9340449101 p9340449527 (by decide +kernel))
private theorem p2113 : Nat.Prime 2113 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p5431 : Nat.Prime 5431 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p181 .nil)))) (by decide +kernel)
private theorem p9341222243 : Nat.Prime 9341222243 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (11, 1), (37, 1), (2113, 1), (5431, 1)]) (.cons p2 (.cons p11 (.cons p37 (.cons p2113 (.cons p5431 .nil))))) (by decide +kernel)
private theorem p14081 : Nat.Prime 14081 :=
  certified_prime (a:=3) (f:=[(2, 8), (5, 1), (11, 1)]) (.cons p2 (.cons p5 (.cons p11 .nil))) (by decide +kernel)
private theorem p691 : Nat.Prime 691 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 .nil)))) (by decide +kernel)
private theorem p20731 : Nat.Prime 20731 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (691, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p691 .nil)))) (by decide +kernel)
private theorem p9341222753 : Nat.Prime 9341222753 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (14081, 1), (20731, 1)]) (.cons p2 (.cons p14081 (.cons p20731 .nil))) (by decide +kernel)
private theorem row24161 : Covered 24161 24162 :=
  one (certified_pair (j:=24161) (d:=255) p9341222243 p9341222753 (by decide +kernel))
private theorem p100193 : Nat.Prime 100193 :=
  certified_prime (a:=3) (f:=[(2, 5), (31, 1), (101, 1)]) (.cons p2 (.cons p31 (.cons p101 .nil))) (by decide +kernel)
private theorem p9341995321 : Nat.Prime 9341995321 :=
  certified_prime_with_fuel (fuel:=34) (a:=23) (f:=[(2, 3), (3, 2), (5, 1), (7, 1), (37, 1), (100193, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p37 (.cons p100193 .nil)))))) (by decide +kernel)
private theorem p158071 : Nat.Prime 158071 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (479, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p479 .nil))))) (by decide +kernel)
private theorem p1556999351 : Nat.Prime 1556999351 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 2), (197, 1), (158071, 1)]) (.cons p2 (.cons p5 (.cons p197 (.cons p158071 .nil)))) (by decide +kernel)
private theorem p9341996107 : Nat.Prime 9341996107 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (3, 1), (1556999351, 1)]) (.cons p2 (.cons p3 (.cons p1556999351 .nil))) (by decide +kernel)
private theorem row24162 : Covered 24162 24163 :=
  one (certified_pair (j:=24162) (d:=393) p9341995321 p9341996107 (by decide +kernel))
private theorem p16927 : Nat.Prime 16927 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (7, 1), (13, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p31 .nil))))) (by decide +kernel)
private theorem p67709 : Nat.Prime 67709 :=
  certified_prime (a:=2) (f:=[(2, 2), (16927, 1)]) (.cons p2 (.cons p16927 .nil)) (by decide +kernel)
private theorem p947927 : Nat.Prime 947927 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (67709, 1)]) (.cons p2 (.cons p7 (.cons p67709 .nil))) (by decide +kernel)
private theorem p41708789 : Nat.Prime 41708789 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (947927, 1)]) (.cons p2 (.cons p11 (.cons p947927 .nil))) (by decide +kernel)
private theorem p9342768737 : Nat.Prime 9342768737 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 5), (7, 1), (41708789, 1)]) (.cons p2 (.cons p7 (.cons p41708789 .nil))) (by decide +kernel)
private theorem p1061 : Nat.Prime 1061 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (53, 1)]) (.cons p2 (.cons p5 (.cons p53 .nil))) (by decide +kernel)
private theorem p9342769187 : Nat.Prime 9342769187 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (17, 1), (19, 1), (43, 1), (317, 1), (1061, 1)]) (.cons p2 (.cons p17 (.cons p19 (.cons p43 (.cons p317 (.cons p1061 .nil)))))) (by decide +kernel)
private theorem row24163 : Covered 24163 24164 :=
  one (certified_pair (j:=24163) (d:=225) p9342768737 p9342769187 (by decide +kernel))
private theorem p1613 : Nat.Prime 1613 :=
  certified_prime (a:=3) (f:=[(2, 2), (13, 1), (31, 1)]) (.cons p2 (.cons p13 (.cons p31 .nil))) (by decide +kernel)
private theorem p677461 : Nat.Prime 677461 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (1613, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p1613 .nil))))) (by decide +kernel)
private theorem p9343542113 : Nat.Prime 9343542113 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (431, 1), (677461, 1)]) (.cons p2 (.cons p431 (.cons p677461 .nil))) (by decide +kernel)
private theorem p8689 : Nat.Prime 8689 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p181 .nil))) (by decide +kernel)
private theorem p9343542371 : Nat.Prime 9343542371 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (5, 1), (191, 1), (563, 1), (8689, 1)]) (.cons p2 (.cons p5 (.cons p191 (.cons p563 (.cons p8689 .nil))))) (by decide +kernel)
private theorem row24164 : Covered 24164 24165 :=
  one (certified_pair (j:=24164) (d:=129) p9343542113 p9343542371 (by decide +kernel))
private theorem p871021 : Nat.Prime 871021 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (5, 1), (1613, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1613 .nil)))) (by decide +kernel)
private theorem p5226127 : Nat.Prime 5226127 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (871021, 1)]) (.cons p2 (.cons p3 (.cons p871021 .nil))) (by decide +kernel)
private theorem p9344315077 : Nat.Prime 9344315077 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 2), (3, 1), (149, 1), (5226127, 1)]) (.cons p2 (.cons p3 (.cons p149 (.cons p5226127 .nil)))) (by decide +kernel)
private theorem p17749 : Nat.Prime 17749 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (17, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p29 .nil)))) (by decide +kernel)
private theorem p9344316031 : Nat.Prime 9344316031 :=
  certified_prime_with_fuel (fuel:=34) (a:=28) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (23, 1), (109, 1), (17749, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p23 (.cons p109 (.cons p17749 .nil))))))) (by decide +kernel)
private theorem row24165 : Covered 24165 24166 :=
  one (certified_pair (j:=24165) (d:=477) p9344315077 p9344316031 (by decide +kernel))
private theorem p1709 : Nat.Prime 1709 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (61, 1)]) (.cons p2 (.cons p7 (.cons p61 .nil))) (by decide +kernel)
private theorem p9345088859 : Nat.Prime 9345088859 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (19, 1), (61, 1), (337, 1), (1709, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p61 (.cons p337 (.cons p1709 .nil)))))) (by decide +kernel)
private theorem p12919 : Nat.Prime 12919 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (2153, 1)]) (.cons p2 (.cons p3 (.cons p2153 .nil))) (by decide +kernel)
private theorem p8526541 : Nat.Prime 8526541 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (11, 1), (12919, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p12919 .nil))))) (by decide +kernel)
private theorem p9345088937 : Nat.Prime 9345088937 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (137, 1), (8526541, 1)]) (.cons p2 (.cons p137 (.cons p8526541 .nil))) (by decide +kernel)
private theorem row24166 : Covered 24166 24167 :=
  one (certified_pair (j:=24166) (d:=39) p9345088859 p9345088937 (by decide +kernel))
private theorem p1320037 : Nat.Prime 1320037 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (41, 1), (2683, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p2683 .nil)))) (by decide +kernel)
private theorem p934586197 : Nat.Prime 934586197 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (59, 1), (1320037, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p1320037 .nil)))) (by decide +kernel)
private theorem p9345861971 : Nat.Prime 9345861971 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (934586197, 1)]) (.cons p2 (.cons p5 (.cons p934586197 .nil))) (by decide +kernel)
private theorem p1618051 : Nat.Prime 1618051 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 2), (7, 1), (23, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p23 (.cons p67 .nil)))))) (by decide +kernel)
private theorem p9345862577 : Nat.Prime 9345862577 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (19, 2), (1618051, 1)]) (.cons p2 (.cons p19 (.cons p1618051 .nil))) (by decide +kernel)
private theorem row24167 : Covered 24167 24168 :=
  one (certified_pair (j:=24167) (d:=303) p9345861971 p9345862577 (by decide +kernel))
private theorem p8242183 : Nat.Prime 8242183 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (13, 1), (59, 1), (199, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p59 (.cons p199 .nil))))) (by decide +kernel)
private theorem p9346635523 : Nat.Prime 9346635523 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 4), (7, 1), (8242183, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p8242183 .nil)))) (by decide +kernel)
private theorem p9736079 : Nat.Prime 9736079 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 1), (193, 1), (2293, 1)]) (.cons p2 (.cons p11 (.cons p193 (.cons p2293 .nil)))) (by decide +kernel)
private theorem p9346635841 : Nat.Prime 9346635841 :=
  certified_prime_with_fuel (fuel:=34) (a:=31) (f:=[(2, 6), (3, 1), (5, 1), (9736079, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p9736079 .nil)))) (by decide +kernel)
private theorem row24168 : Covered 24168 24169 :=
  one (certified_pair (j:=24168) (d:=159) p9346635523 p9346635841 (by decide +kernel))
private theorem p2029 : Nat.Prime 2029 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 2)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p8117 : Nat.Prime 8117 :=
  certified_prime (a:=2) (f:=[(2, 2), (2029, 1)]) (.cons p2 (.cons p2029 .nil)) (by decide +kernel)
private theorem p6298793 : Nat.Prime 6298793 :=
  certified_prime (a:=3) (f:=[(2, 3), (97, 1), (8117, 1)]) (.cons p2 (.cons p97 (.cons p8117 .nil))) (by decide +kernel)
private theorem p9347408813 : Nat.Prime 9347408813 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (53, 1), (6298793, 1)]) (.cons p2 (.cons p7 (.cons p53 (.cons p6298793 .nil)))) (by decide +kernel)
private theorem p13367 : Nat.Prime 13367 :=
  certified_prime (a:=5) (f:=[(2, 1), (41, 1), (163, 1)]) (.cons p2 (.cons p41 (.cons p163 .nil))) (by decide +kernel)
private theorem p8741 : Nat.Prime 8741 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (19, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p23 .nil)))) (by decide +kernel)
private theorem p69929 : Nat.Prime 69929 :=
  certified_prime (a:=3) (f:=[(2, 3), (8741, 1)]) (.cons p2 (.cons p8741 .nil)) (by decide +kernel)
private theorem p9347409431 : Nat.Prime 9347409431 :=
  certified_prime_with_fuel (fuel:=34) (a:=17) (f:=[(2, 1), (5, 1), (13367, 1), (69929, 1)]) (.cons p2 (.cons p5 (.cons p13367 (.cons p69929 .nil)))) (by decide +kernel)
private theorem row24169 : Covered 24169 24170 :=
  one (certified_pair (j:=24169) (d:=309) p9347408813 p9347409431 (by decide +kernel))
private theorem p9348182549 : Nat.Prime 9348182549 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (59, 1), (157, 2), (1607, 1)]) (.cons p2 (.cons p59 (.cons p157 (.cons p1607 .nil)))) (by decide +kernel)
private theorem p15061 : Nat.Prime 15061 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (251, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p251 .nil)))) (by decide +kernel)
private theorem p17440639 : Nat.Prime 17440639 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (193, 1), (15061, 1)]) (.cons p2 (.cons p3 (.cons p193 (.cons p15061 .nil)))) (by decide +kernel)
private theorem p69762557 : Nat.Prime 69762557 :=
  certified_prime (a:=2) (f:=[(2, 2), (17440639, 1)]) (.cons p2 (.cons p17440639 .nil)) (by decide +kernel)
private theorem p9348182639 : Nat.Prime 9348182639 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (67, 1), (69762557, 1)]) (.cons p2 (.cons p67 (.cons p69762557 .nil))) (by decide +kernel)
private theorem row24170 : Covered 24170 24171 :=
  one (certified_pair (j:=24170) (d:=45) p9348182549 p9348182639 (by decide +kernel))
private theorem p2477 : Nat.Prime 2477 :=
  certified_prime (a:=2) (f:=[(2, 2), (619, 1)]) (.cons p2 (.cons p619 .nil)) (by decide +kernel)
private theorem p881 : Nat.Prime 881 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (11, 1)]) (.cons p2 (.cons p5 (.cons p11 .nil))) (by decide +kernel)
private theorem p37003 : Nat.Prime 37003 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (881, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p881 .nil)))) (by decide +kernel)
private theorem p9348955963 : Nat.Prime 9348955963 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (17, 1), (2477, 1), (37003, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p2477 (.cons p37003 .nil))))) (by decide +kernel)
private theorem p13313 : Nat.Prime 13313 :=
  certified_prime (a:=3) (f:=[(2, 10), (13, 1)]) (.cons p2 (.cons p13 .nil)) (by decide +kernel)
private theorem p266261 : Nat.Prime 266261 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (13313, 1)]) (.cons p2 (.cons p5 (.cons p13313 .nil))) (by decide +kernel)
private theorem p9348956233 : Nat.Prime 9348956233 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (3, 1), (7, 1), (11, 1), (19, 1), (266261, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p19 (.cons p266261 .nil)))))) (by decide +kernel)
private theorem row24171 : Covered 24171 24172 :=
  one (certified_pair (j:=24171) (d:=135) p9348955963 p9348956233 (by decide +kernel))
private theorem p1018711 : Nat.Prime 1018711 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (5, 1), (7, 3), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 .nil))))) (by decide +kernel)
private theorem p9349729559 : Nat.Prime 9349729559 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (13, 1), (353, 1), (1018711, 1)]) (.cons p2 (.cons p13 (.cons p353 (.cons p1018711 .nil)))) (by decide +kernel)
private theorem p71983 : Nat.Prime 71983 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (31, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p43 .nil)))) (by decide +kernel)
private theorem p5182777 : Nat.Prime 5182777 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 2), (71983, 1)]) (.cons p2 (.cons p3 (.cons p71983 .nil))) (by decide +kernel)
private theorem p9349729709 : Nat.Prime 9349729709 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (11, 1), (41, 1), (5182777, 1)]) (.cons p2 (.cons p11 (.cons p41 (.cons p5182777 .nil)))) (by decide +kernel)
private theorem row24172 : Covered 24172 24173 :=
  one (certified_pair (j:=24172) (d:=75) p9349729559 p9349729709 (by decide +kernel))
private theorem p7499 : Nat.Prime 7499 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (163, 1)]) (.cons p2 (.cons p23 (.cons p163 .nil))) (by decide +kernel)
private theorem p4675251551 : Nat.Prime 4675251551 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (5, 2), (37, 1), (337, 1), (7499, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p337 (.cons p7499 .nil))))) (by decide +kernel)
private theorem p9350503103 : Nat.Prime 9350503103 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (4675251551, 1)]) (.cons p2 (.cons p4675251551 .nil)) (by decide +kernel)
private theorem p40993 : Nat.Prime 40993 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (7, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p61 .nil)))) (by decide +kernel)
private theorem p9350503301 : Nat.Prime 9350503301 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 2), (2281, 1), (40993, 1)]) (.cons p2 (.cons p5 (.cons p2281 (.cons p40993 .nil)))) (by decide +kernel)
private theorem row24173 : Covered 24173 24174 :=
  one (certified_pair (j:=24173) (d:=99) p9350503103 p9350503301 (by decide +kernel))
private theorem p1459 : Nat.Prime 1459 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 6)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p2027 : Nat.Prime 2027 :=
  certified_prime (a:=2) (f:=[(2, 1), (1013, 1)]) (.cons p2 (.cons p1013 .nil)) (by decide +kernel)
private theorem p9351276667 : Nat.Prime 9351276667 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (17, 1), (31, 1), (1459, 1), (2027, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p31 (.cons p1459 (.cons p2027 .nil)))))) (by decide +kernel)
private theorem p557 : Nat.Prime 557 :=
  certified_prime (a:=2) (f:=[(2, 2), (139, 1)]) (.cons p2 (.cons p139 .nil)) (by decide +kernel)
private theorem p3463 : Nat.Prime 3463 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (577, 1)]) (.cons p2 (.cons p3 (.cons p577 .nil))) (by decide +kernel)
private theorem p699527 : Nat.Prime 699527 :=
  certified_prime (a:=5) (f:=[(2, 1), (101, 1), (3463, 1)]) (.cons p2 (.cons p101 (.cons p3463 .nil))) (by decide +kernel)
private theorem p9351276937 : Nat.Prime 9351276937 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 3), (3, 1), (557, 1), (699527, 1)]) (.cons p2 (.cons p3 (.cons p557 (.cons p699527 .nil)))) (by decide +kernel)
private theorem row24174 : Covered 24174 24175 :=
  one (certified_pair (j:=24174) (d:=135) p9351276667 p9351276937 (by decide +kernel))
private theorem p2309 : Nat.Prime 2309 :=
  certified_prime (a:=2) (f:=[(2, 2), (577, 1)]) (.cons p2 (.cons p577 .nil)) (by decide +kernel)
private theorem p9352050341 : Nat.Prime 9352050341 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 2), (5, 1), (53, 1), (2309, 1), (3821, 1)]) (.cons p2 (.cons p5 (.cons p53 (.cons p2309 (.cons p3821 .nil))))) (by decide +kernel)
private theorem p10427 : Nat.Prime 10427 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (401, 1)]) (.cons p2 (.cons p13 (.cons p401 .nil))) (by decide +kernel)
private theorem p83417 : Nat.Prime 83417 :=
  certified_prime (a:=3) (f:=[(2, 3), (10427, 1)]) (.cons p2 (.cons p10427 .nil)) (by decide +kernel)
private theorem p3670349 : Nat.Prime 3670349 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (83417, 1)]) (.cons p2 (.cons p11 (.cons p83417 .nil))) (by decide +kernel)
private theorem p7340699 : Nat.Prime 7340699 :=
  certified_prime (a:=2) (f:=[(2, 1), (3670349, 1)]) (.cons p2 (.cons p3670349 .nil)) (by decide +kernel)
private theorem p9352050527 : Nat.Prime 9352050527 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 2), (13, 1), (7340699, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p7340699 .nil)))) (by decide +kernel)
private theorem row24175 : Covered 24175 24176 :=
  one (certified_pair (j:=24175) (d:=93) p9352050341 p9352050527 (by decide +kernel))
private theorem p2630153 : Nat.Prime 2630153 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (67, 1), (701, 1)]) (.cons p2 (.cons p7 (.cons p67 (.cons p701 .nil)))) (by decide +kernel)
private theorem p668058863 : Nat.Prime 668058863 :=
  certified_prime (a:=5) (f:=[(2, 1), (127, 1), (2630153, 1)]) (.cons p2 (.cons p127 (.cons p2630153 .nil))) (by decide +kernel)
private theorem p9352824083 : Nat.Prime 9352824083 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 1), (668058863, 1)]) (.cons p2 (.cons p7 (.cons p668058863 .nil))) (by decide +kernel)
private theorem p1597 : Nat.Prime 1597 :=
  certified_prime (a:=11) (f:=[(2, 2), (3, 1), (7, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 .nil)))) (by decide +kernel)
private theorem p366031 : Nat.Prime 366031 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (7, 2), (83, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p83 .nil))))) (by decide +kernel)
private theorem p9352824113 : Nat.Prime 9352824113 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (1597, 1), (366031, 1)]) (.cons p2 (.cons p1597 (.cons p366031 .nil))) (by decide +kernel)
private theorem row24176 : Covered 24176 24177 :=
  one (certified_pair (j:=24176) (d:=15) p9352824083 p9352824113 (by decide +kernel))
private theorem p54709 : Nat.Prime 54709 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (47, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p97 .nil)))) (by decide +kernel)
private theorem p9353597731 : Nat.Prime 9353597731 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (41, 1), (139, 1), (54709, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 (.cons p139 (.cons p54709 .nil)))))) (by decide +kernel)
private theorem p1181 : Nat.Prime 1181 :=
  certified_prime (a:=7) (f:=[(2, 2), (5, 1), (59, 1)]) (.cons p2 (.cons p5 (.cons p59 .nil))) (by decide +kernel)
private theorem p30707 : Nat.Prime 30707 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (1181, 1)]) (.cons p2 (.cons p13 (.cons p1181 .nil))) (by decide +kernel)
private theorem p9353597857 : Nat.Prime 9353597857 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 5), (3, 1), (19, 1), (167, 1), (30707, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p167 (.cons p30707 .nil))))) (by decide +kernel)
private theorem row24177 : Covered 24177 24178 :=
  one (certified_pair (j:=24177) (d:=63) p9353597731 p9353597857 (by decide +kernel))
private theorem p1783 : Nat.Prime 1783 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 4), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p60623 : Nat.Prime 60623 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (1783, 1)]) (.cons p2 (.cons p17 (.cons p1783 .nil))) (by decide +kernel)
private theorem p9354371393 : Nat.Prime 9354371393 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 6), (2411, 1), (60623, 1)]) (.cons p2 (.cons p2411 (.cons p60623 .nil))) (by decide +kernel)
private theorem p1117 : Nat.Prime 1117 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p6703 : Nat.Prime 6703 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (1117, 1)]) (.cons p2 (.cons p3 (.cons p1117 .nil))) (by decide +kernel)
private theorem p9354371651 : Nat.Prime 9354371651 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 2), (13, 1), (19, 1), (113, 1), (6703, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p19 (.cons p113 (.cons p6703 .nil)))))) (by decide +kernel)
private theorem row24178 : Covered 24178 24179 :=
  one (certified_pair (j:=24178) (d:=129) p9354371393 p9354371651 (by decide +kernel))
private theorem p853 : Nat.Prime 853 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p71 .nil))) (by decide +kernel)
private theorem p685459 : Nat.Prime 685459 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (113, 1), (337, 1)]) (.cons p2 (.cons p3 (.cons p113 (.cons p337 .nil)))) (by decide +kernel)
private theorem p9355144433 : Nat.Prime 9355144433 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (853, 1), (685459, 1)]) (.cons p2 (.cons p853 (.cons p685459 .nil))) (by decide +kernel)
private theorem p12743 : Nat.Prime 12743 :=
  certified_prime (a:=5) (f:=[(2, 1), (23, 1), (277, 1)]) (.cons p2 (.cons p23 (.cons p277 .nil))) (by decide +kernel)
private theorem p85046783 : Nat.Prime 85046783 :=
  certified_prime (a:=5) (f:=[(2, 1), (47, 1), (71, 1), (12743, 1)]) (.cons p2 (.cons p47 (.cons p71 (.cons p12743 .nil)))) (by decide +kernel)
private theorem p9355146131 : Nat.Prime 9355146131 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (11, 1), (85046783, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p85046783 .nil)))) (by decide +kernel)
private theorem row24179 : Covered 24179 24180 :=
  one (certified_pair (j:=24179) (d:=849) p9355144433 p9355146131 (by decide +kernel))
private theorem p370121 : Nat.Prime 370121 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (19, 1), (487, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p487 .nil)))) (by decide +kernel)
private theorem p9355918639 : Nat.Prime 9355918639 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (3, 1), (11, 1), (383, 1), (370121, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p383 (.cons p370121 .nil))))) (by decide +kernel)
private theorem p571 : Nat.Prime 571 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p9355919509 : Nat.Prime 9355919509 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 2), (3, 2), (13, 1), (157, 1), (223, 1), (571, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p157 (.cons p223 (.cons p571 .nil)))))) (by decide +kernel)
private theorem row24180 : Covered 24180 24181 :=
  one (certified_pair (j:=24180) (d:=435) p9355918639 p9355919509 (by decide +kernel))
private theorem p3923 : Nat.Prime 3923 :=
  certified_prime (a:=2) (f:=[(2, 1), (37, 1), (53, 1)]) (.cons p2 (.cons p37 (.cons p53 .nil))) (by decide +kernel)
private theorem p4517 : Nat.Prime 4517 :=
  certified_prime (a:=2) (f:=[(2, 2), (1129, 1)]) (.cons p2 (.cons p1129 .nil)) (by decide +kernel)
private theorem p27103 : Nat.Prime 27103 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (4517, 1)]) (.cons p2 (.cons p3 (.cons p4517 .nil))) (by decide +kernel)
private theorem p108413 : Nat.Prime 108413 :=
  certified_prime (a:=2) (f:=[(2, 2), (27103, 1)]) (.cons p2 (.cons p27103 .nil)) (by decide +kernel)
private theorem p9356692379 : Nat.Prime 9356692379 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (11, 1), (3923, 1), (108413, 1)]) (.cons p2 (.cons p11 (.cons p3923 (.cons p108413 .nil)))) (by decide +kernel)
private theorem p433 : Nat.Prime 433 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 3)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p25981 : Nat.Prime 25981 :=
  certified_prime (a:=11) (f:=[(2, 2), (3, 1), (5, 1), (433, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p433 .nil)))) (by decide +kernel)
private theorem p9356693417 : Nat.Prime 9356693417 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (7, 1), (59, 1), (109, 1), (25981, 1)]) (.cons p2 (.cons p7 (.cons p59 (.cons p109 (.cons p25981 .nil))))) (by decide +kernel)
private theorem row24181 : Covered 24181 24182 :=
  one (certified_pair (j:=24181) (d:=519) p9356692379 p9356693417 (by decide +kernel))
private theorem p1811 : Nat.Prime 1811 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (181, 1)]) (.cons p2 (.cons p5 (.cons p181 .nil))) (by decide +kernel)
private theorem p645877 : Nat.Prime 645877 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (7, 1), (11, 1), (233, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p233 .nil))))) (by decide +kernel)
private theorem p9357465977 : Nat.Prime 9357465977 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (1811, 1), (645877, 1)]) (.cons p2 (.cons p1811 (.cons p645877 .nil))) (by decide +kernel)
private theorem p1567 : Nat.Prime 1567 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p15671 : Nat.Prime 15671 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (1567, 1)]) (.cons p2 (.cons p5 (.cons p1567 .nil))) (by decide +kernel)
private theorem p935746753 : Nat.Prime 935746753 :=
  certified_prime (a:=10) (f:=[(2, 6), (3, 1), (311, 1), (15671, 1)]) (.cons p2 (.cons p3 (.cons p311 (.cons p15671 .nil)))) (by decide +kernel)
private theorem p9357467531 : Nat.Prime 9357467531 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (935746753, 1)]) (.cons p2 (.cons p5 (.cons p935746753 .nil))) (by decide +kernel)
private theorem row24182 : Covered 24182 24183 :=
  one (certified_pair (j:=24182) (d:=777) p9357465977 p9357467531 (by decide +kernel))
private theorem p37189 : Nat.Prime 37189 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (1033, 1)]) (.cons p2 (.cons p3 (.cons p1033 .nil))) (by decide +kernel)
private theorem p51990223 : Nat.Prime 51990223 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (233, 1), (37189, 1)]) (.cons p2 (.cons p3 (.cons p233 (.cons p37189 .nil)))) (by decide +kernel)
private theorem p9358240141 : Nat.Prime 9358240141 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 2), (3, 2), (5, 1), (51990223, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p51990223 .nil)))) (by decide +kernel)
private theorem p11351 : Nat.Prime 11351 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (227, 1)]) (.cons p2 (.cons p5 (.cons p227 .nil))) (by decide +kernel)
private theorem p9358241143 : Nat.Prime 9358241143 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (313, 1), (439, 1), (11351, 1)]) (.cons p2 (.cons p3 (.cons p313 (.cons p439 (.cons p11351 .nil))))) (by decide +kernel)
private theorem row24183 : Covered 24183 24184 :=
  one (certified_pair (j:=24183) (d:=501) p9358240141 p9358241143 (by decide +kernel))
private theorem p1205437 : Nat.Prime 1205437 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (17, 1), (19, 1), (311, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p19 (.cons p311 .nil))))) (by decide +kernel)
private theorem p7232623 : Nat.Prime 7232623 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 1), (1205437, 1)]) (.cons p2 (.cons p3 (.cons p1205437 .nil))) (by decide +kernel)
private theorem p9359014163 : Nat.Prime 9359014163 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (647, 1), (7232623, 1)]) (.cons p2 (.cons p647 (.cons p7232623 .nil))) (by decide +kernel)
private theorem p12601 : Nat.Prime 12601 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (5, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p58493843 : Nat.Prime 58493843 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (211, 1), (12601, 1)]) (.cons p2 (.cons p11 (.cons p211 (.cons p12601 .nil)))) (by decide +kernel)
private theorem p116987687 : Nat.Prime 116987687 :=
  certified_prime (a:=5) (f:=[(2, 1), (58493843, 1)]) (.cons p2 (.cons p58493843 .nil)) (by decide +kernel)
private theorem p9359014961 : Nat.Prime 9359014961 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (5, 1), (116987687, 1)]) (.cons p2 (.cons p5 (.cons p116987687 .nil))) (by decide +kernel)
private theorem row24184 : Covered 24184 24185 :=
  one (certified_pair (j:=24184) (d:=399) p9359014163 p9359014961 (by decide +kernel))
private theorem p4391 : Nat.Prime 4391 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (439, 1)]) (.cons p2 (.cons p5 (.cons p439 .nil))) (by decide +kernel)
private theorem p3214213 : Nat.Prime 3214213 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (61, 1), (4391, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p4391 .nil)))) (by decide +kernel)
private theorem p4679894129 : Nat.Prime 4679894129 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (7, 1), (13, 1), (3214213, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p3214213 .nil)))) (by decide +kernel)
private theorem p9359788259 : Nat.Prime 9359788259 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (4679894129, 1)]) (.cons p2 (.cons p4679894129 .nil)) (by decide +kernel)
private theorem p718657 : Nat.Prime 718657 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1), (19, 1), (197, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p197 .nil)))) (by decide +kernel)
private theorem p9359788769 : Nat.Prime 9359788769 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (11, 1), (37, 1), (718657, 1)]) (.cons p2 (.cons p11 (.cons p37 (.cons p718657 .nil)))) (by decide +kernel)
private theorem row24185 : Covered 24185 24186 :=
  one (certified_pair (j:=24185) (d:=255) p9359788259 p9359788769 (by decide +kernel))
private theorem p2311 : Nat.Prime 2311 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 .nil))))) (by decide +kernel)
private theorem p665569 : Nat.Prime 665569 :=
  certified_prime (a:=13) (f:=[(2, 5), (3, 2), (2311, 1)]) (.cons p2 (.cons p3 (.cons p2311 .nil))) (by decide +kernel)
private theorem p9360562417 : Nat.Prime 9360562417 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 4), (3, 1), (293, 1), (665569, 1)]) (.cons p2 (.cons p3 (.cons p293 (.cons p665569 .nil)))) (by decide +kernel)
private theorem p1031 : Nat.Prime 1031 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (103, 1)]) (.cons p2 (.cons p5 (.cons p103 .nil))) (by decide +kernel)
private theorem p2063 : Nat.Prime 2063 :=
  certified_prime (a:=5) (f:=[(2, 1), (1031, 1)]) (.cons p2 (.cons p1031 .nil)) (by decide +kernel)
private theorem p4127 : Nat.Prime 4127 :=
  certified_prime (a:=5) (f:=[(2, 1), (2063, 1)]) (.cons p2 (.cons p2063 .nil)) (by decide +kernel)
private theorem p24763 : Nat.Prime 24763 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (4127, 1)]) (.cons p2 (.cons p3 (.cons p4127 .nil))) (by decide +kernel)
private theorem p9360562579 : Nat.Prime 9360562579 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (251, 2), (24763, 1)]) (.cons p2 (.cons p3 (.cons p251 (.cons p24763 .nil)))) (by decide +kernel)
private theorem row24186 : Covered 24186 24187 :=
  one (certified_pair (j:=24186) (d:=81) p9360562417 p9360562579 (by decide +kernel))
private theorem p3889 : Nat.Prime 3889 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 5)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p9361336349 : Nat.Prime 9361336349 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (13, 1), (17, 1), (389, 1), (3889, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p17 (.cons p389 (.cons p3889 .nil)))))) (by decide +kernel)
private theorem p19001 : Nat.Prime 19001 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 3), (19, 1)]) (.cons p2 (.cons p5 (.cons p19 .nil))) (by decide +kernel)
private theorem p641 : Nat.Prime 641 :=
  certified_prime (a:=3) (f:=[(2, 7), (5, 1)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p1283 : Nat.Prime 1283 :=
  certified_prime (a:=2) (f:=[(2, 1), (641, 1)]) (.cons p2 (.cons p641 .nil)) (by decide +kernel)
private theorem p123169 : Nat.Prime 123169 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 1), (1283, 1)]) (.cons p2 (.cons p3 (.cons p1283 .nil))) (by decide +kernel)
private theorem p4680668339 : Nat.Prime 4680668339 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (19001, 1), (123169, 1)]) (.cons p2 (.cons p19001 (.cons p123169 .nil))) (by decide +kernel)
private theorem p9361336679 : Nat.Prime 9361336679 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (4680668339, 1)]) (.cons p2 (.cons p4680668339 .nil)) (by decide +kernel)
private theorem row24187 : Covered 24187 24188 :=
  one (certified_pair (j:=24187) (d:=165) p9361336349 p9361336679 (by decide +kernel))
private theorem p334361089 : Nat.Prime 334361089 :=
  certified_prime (a:=14) (f:=[(2, 9), (3, 3), (19, 2), (67, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p67 .nil)))) (by decide +kernel)
private theorem p9362110493 : Nat.Prime 9362110493 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (334361089, 1)]) (.cons p2 (.cons p7 (.cons p334361089 .nil))) (by decide +kernel)
private theorem p937 : Nat.Prime 937 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p1049 : Nat.Prime 1049 :=
  certified_prime (a:=3) (f:=[(2, 3), (131, 1)]) (.cons p2 (.cons p131 .nil)) (by decide +kernel)
private theorem p2099 : Nat.Prime 2099 :=
  certified_prime (a:=2) (f:=[(2, 1), (1049, 1)]) (.cons p2 (.cons p1049 .nil)) (by decide +kernel)
private theorem p29387 : Nat.Prime 29387 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (2099, 1)]) (.cons p2 (.cons p7 (.cons p2099 .nil))) (by decide +kernel)
private theorem p55071239 : Nat.Prime 55071239 :=
  certified_prime (a:=11) (f:=[(2, 1), (937, 1), (29387, 1)]) (.cons p2 (.cons p937 (.cons p29387 .nil))) (by decide +kernel)
private theorem p9362110631 : Nat.Prime 9362110631 :=
  certified_prime_with_fuel (fuel:=34) (a:=22) (f:=[(2, 1), (5, 1), (17, 1), (55071239, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p55071239 .nil)))) (by decide +kernel)
private theorem row24188 : Covered 24188 24189 :=
  one (certified_pair (j:=24188) (d:=69) p9362110493 p9362110631 (by decide +kernel))
private theorem p390413 : Nat.Prime 390413 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (19, 1), (467, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p467 .nil)))) (by decide +kernel)
private theorem p9362884567 : Nat.Prime 9362884567 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (571, 1), (390413, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p571 (.cons p390413 .nil))))) (by decide +kernel)
private theorem p653 : Nat.Prime 653 :=
  certified_prime (a:=2) (f:=[(2, 2), (163, 1)]) (.cons p2 (.cons p163 .nil)) (by decide +kernel)
private theorem p1307 : Nat.Prime 1307 :=
  certified_prime (a:=2) (f:=[(2, 1), (653, 1)]) (.cons p2 (.cons p653 .nil)) (by decide +kernel)
private theorem p1293931 : Nat.Prime 1293931 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (11, 1), (1307, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p1307 .nil))))) (by decide +kernel)
private theorem p9362884717 : Nat.Prime 9362884717 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 3), (67, 1), (1293931, 1)]) (.cons p2 (.cons p3 (.cons p67 (.cons p1293931 .nil)))) (by decide +kernel)
private theorem row24189 : Covered 24189 24190 :=
  one (certified_pair (j:=24189) (d:=75) p9362884567 p9362884717 (by decide +kernel))
private theorem p1624507 : Nat.Prime 1624507 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (59, 1), (353, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p59 (.cons p353 .nil))))) (by decide +kernel)
private theorem p9363658349 : Nat.Prime 9363658349 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (11, 1), (131, 1), (1624507, 1)]) (.cons p2 (.cons p11 (.cons p131 (.cons p1624507 .nil)))) (by decide +kernel)
private theorem p523 : Nat.Prime 523 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p58129 : Nat.Prime 58129 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 1), (7, 1), (173, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p173 .nil)))) (by decide +kernel)
private theorem p1278839 : Nat.Prime 1278839 :=
  certified_prime (a:=7) (f:=[(2, 1), (11, 1), (58129, 1)]) (.cons p2 (.cons p11 (.cons p58129 .nil))) (by decide +kernel)
private theorem p9363659159 : Nat.Prime 9363659159 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (7, 1), (523, 1), (1278839, 1)]) (.cons p2 (.cons p7 (.cons p523 (.cons p1278839 .nil)))) (by decide +kernel)
private theorem row24190 : Covered 24190 24191 :=
  one (certified_pair (j:=24190) (d:=405) p9363658349 p9363659159 (by decide +kernel))
private theorem p5741 : Nat.Prime 5741 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (41, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p41 .nil)))) (by decide +kernel)
private theorem p11483 : Nat.Prime 11483 :=
  certified_prime (a:=2) (f:=[(2, 1), (5741, 1)]) (.cons p2 (.cons p5741 .nil)) (by decide +kernel)
private theorem p50969 : Nat.Prime 50969 :=
  certified_prime (a:=3) (f:=[(2, 3), (23, 1), (277, 1)]) (.cons p2 (.cons p23 (.cons p277 .nil))) (by decide +kernel)
private theorem p9364432433 : Nat.Prime 9364432433 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (11483, 1), (50969, 1)]) (.cons p2 (.cons p11483 (.cons p50969 .nil))) (by decide +kernel)
private theorem p521 : Nat.Prime 521 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p1483 : Nat.Prime 1483 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 .nil)))) (by decide +kernel)
private theorem p46358581 : Nat.Prime 46358581 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (521, 1), (1483, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p521 (.cons p1483 .nil))))) (by decide +kernel)
private theorem p9364433363 : Nat.Prime 9364433363 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (101, 1), (46358581, 1)]) (.cons p2 (.cons p101 (.cons p46358581 .nil))) (by decide +kernel)
private theorem row24191 : Covered 24191 24192 :=
  one (certified_pair (j:=24191) (d:=465) p9364432433 p9364433363 (by decide +kernel))
private theorem p379 : Nat.Prime 379 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p15919 : Nat.Prime 15919 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (7, 1), (379, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p379 .nil)))) (by decide +kernel)
private theorem p159191 : Nat.Prime 159191 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (15919, 1)]) (.cons p2 (.cons p5 (.cons p15919 .nil))) (by decide +kernel)
private theorem p9365206531 : Nat.Prime 9365206531 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (37, 1), (53, 1), (159191, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 (.cons p53 (.cons p159191 .nil)))))) (by decide +kernel)
private theorem p855739 : Nat.Prime 855739 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (13, 1), (23, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p23 (.cons p53 .nil))))) (by decide +kernel)
private theorem p9365207617 : Nat.Prime 9365207617 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 6), (3, 2), (19, 1), (855739, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p855739 .nil)))) (by decide +kernel)
private theorem row24192 : Covered 24192 24193 :=
  one (certified_pair (j:=24192) (d:=543) p9365206531 p9365207617 (by decide +kernel))
private theorem p4682990621 : Nat.Prime 4682990621 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (11, 1), (131, 1), (139, 1), (167, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p131 (.cons p139 (.cons p167 .nil))))))) (by decide +kernel)
private theorem p9365981243 : Nat.Prime 9365981243 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (4682990621, 1)]) (.cons p2 (.cons p4682990621 .nil)) (by decide +kernel)
private theorem p12097 : Nat.Prime 12097 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 3), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p234149533 : Nat.Prime 234149533 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1613, 1), (12097, 1)]) (.cons p2 (.cons p3 (.cons p1613 (.cons p12097 .nil)))) (by decide +kernel)
private theorem p9365981321 : Nat.Prime 9365981321 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 1), (234149533, 1)]) (.cons p2 (.cons p5 (.cons p234149533 .nil))) (by decide +kernel)
private theorem row24193 : Covered 24193 24194 :=
  one (certified_pair (j:=24193) (d:=39) p9365981243 p9365981321 (by decide +kernel))
private theorem p6433211 : Nat.Prime 6433211 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (7, 2), (19, 1), (691, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p19 (.cons p691 .nil))))) (by decide +kernel)
private theorem p167263487 : Nat.Prime 167263487 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (6433211, 1)]) (.cons p2 (.cons p13 (.cons p6433211 .nil))) (by decide +kernel)
private theorem p9366755273 : Nat.Prime 9366755273 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (7, 1), (167263487, 1)]) (.cons p2 (.cons p7 (.cons p167263487 .nil))) (by decide +kernel)
private theorem p3517 : Nat.Prime 3517 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (293, 1)]) (.cons p2 (.cons p3 (.cons p293 .nil))) (by decide +kernel)
private theorem p936675577 : Nat.Prime 936675577 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 5), (137, 1), (3517, 1)]) (.cons p2 (.cons p3 (.cons p137 (.cons p3517 .nil)))) (by decide +kernel)
private theorem p9366755771 : Nat.Prime 9366755771 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (936675577, 1)]) (.cons p2 (.cons p5 (.cons p936675577 .nil))) (by decide +kernel)
private theorem row24194 : Covered 24194 24195 :=
  one (certified_pair (j:=24194) (d:=249) p9366755273 p9366755771 (by decide +kernel))
private theorem p5021 : Nat.Prime 5021 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (251, 1)]) (.cons p2 (.cons p5 (.cons p251 .nil))) (by decide +kernel)
private theorem p2221 : Nat.Prime 2221 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 .nil)))) (by decide +kernel)
private theorem p62189 : Nat.Prime 62189 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (2221, 1)]) (.cons p2 (.cons p7 (.cons p2221 .nil))) (by decide +kernel)
private theorem p9367529071 : Nat.Prime 9367529071 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (5021, 1), (62189, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p5021 (.cons p62189 .nil))))) (by decide +kernel)
private theorem p8893 : Nat.Prime 8893 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (13, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 .nil)))) (by decide +kernel)
private theorem p260209181 : Nat.Prime 260209181 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (7, 1), (11, 1), (19, 1), (8893, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p19 (.cons p8893 .nil)))))) (by decide +kernel)
private theorem p9367530517 : Nat.Prime 9367530517 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 2), (260209181, 1)]) (.cons p2 (.cons p3 (.cons p260209181 .nil))) (by decide +kernel)
private theorem row24195 : Covered 24195 24196 :=
  one (certified_pair (j:=24195) (d:=723) p9367529071 p9367530517 (by decide +kernel))
private theorem p2017 : Nat.Prime 2017 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p17221147 : Nat.Prime 17221147 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1423, 1), (2017, 1)]) (.cons p2 (.cons p3 (.cons p1423 (.cons p2017 .nil)))) (by decide +kernel)
private theorem p9368303969 : Nat.Prime 9368303969 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (17, 1), (17221147, 1)]) (.cons p2 (.cons p17 (.cons p17221147 .nil))) (by decide +kernel)
private theorem p21391 : Nat.Prime 21391 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (23, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p31 .nil))))) (by decide +kernel)
private theorem p128347 : Nat.Prime 128347 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (21391, 1)]) (.cons p2 (.cons p3 (.cons p21391 .nil))) (by decide +kernel)
private theorem p4684152113 : Nat.Prime 4684152113 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (2281, 1), (128347, 1)]) (.cons p2 (.cons p2281 (.cons p128347 .nil))) (by decide +kernel)
private theorem p9368304227 : Nat.Prime 9368304227 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (4684152113, 1)]) (.cons p2 (.cons p4684152113 .nil)) (by decide +kernel)
private theorem row24196 : Covered 24196 24197 :=
  one (certified_pair (j:=24196) (d:=129) p9368303969 p9368304227 (by decide +kernel))
private theorem p334609921 : Nat.Prime 334609921 :=
  certified_prime (a:=23) (f:=[(2, 9), (3, 3), (5, 1), (47, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p47 (.cons p103 .nil))))) (by decide +kernel)
private theorem p9369077789 : Nat.Prime 9369077789 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (334609921, 1)]) (.cons p2 (.cons p7 (.cons p334609921 .nil))) (by decide +kernel)
private theorem p8081 : Nat.Prime 8081 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (101, 1)]) (.cons p2 (.cons p5 (.cons p101 .nil))) (by decide +kernel)
private theorem p4684539539 : Nat.Prime 4684539539 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (47, 1), (881, 1), (8081, 1)]) (.cons p2 (.cons p7 (.cons p47 (.cons p881 (.cons p8081 .nil))))) (by decide +kernel)
private theorem p9369079079 : Nat.Prime 9369079079 :=
  certified_prime_with_fuel (fuel:=34) (a:=19) (f:=[(2, 1), (4684539539, 1)]) (.cons p2 (.cons p4684539539 .nil)) (by decide +kernel)
private theorem row24197 : Covered 24197 24198 :=
  one (certified_pair (j:=24197) (d:=645) p9369077789 p9369079079 (by decide +kernel))
private theorem p11717 : Nat.Prime 11717 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (101, 1)]) (.cons p2 (.cons p29 (.cons p101 .nil))) (by decide +kernel)
private theorem p13943231 : Nat.Prime 13943231 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (17, 1), (11717, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 (.cons p11717 .nil))))) (by decide +kernel)
private theorem p9369851233 : Nat.Prime 9369851233 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 5), (3, 1), (7, 1), (13943231, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13943231 .nil)))) (by decide +kernel)
private theorem p2089 : Nat.Prime 2089 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p9369854371 : Nat.Prime 9369854371 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (19, 1), (43, 1), (61, 1), (2089, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p43 (.cons p61 (.cons p2089 .nil))))))) (by decide +kernel)
private theorem row24198 : Covered 24198 24199 :=
  one (certified_pair (j:=24198) (d:=1569) p9369851233 p9369854371 (by decide +kernel))
private theorem p7193 : Nat.Prime 7193 :=
  certified_prime (a:=3) (f:=[(2, 3), (29, 1), (31, 1)]) (.cons p2 (.cons p29 (.cons p31 .nil))) (by decide +kernel)
private theorem p14387 : Nat.Prime 14387 :=
  certified_prime (a:=2) (f:=[(2, 1), (7193, 1)]) (.cons p2 (.cons p7193 .nil)) (by decide +kernel)
private theorem p9370627163 : Nat.Prime 9370627163 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (13, 2), (41, 1), (47, 1), (14387, 1)]) (.cons p2 (.cons p13 (.cons p41 (.cons p47 (.cons p14387 .nil))))) (by decide +kernel)
private theorem p295417 : Nat.Prime 295417 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (11, 1), (373, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p373 .nil)))) (by decide +kernel)
private theorem p9370627241 : Nat.Prime 9370627241 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 1), (13, 1), (61, 1), (295417, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p61 (.cons p295417 .nil))))) (by decide +kernel)
private theorem row24199 : Covered 24199 24200 :=
  one (certified_pair (j:=24199) (d:=39) p9370627163 p9370627241 (by decide +kernel))
private theorem p1297 : Nat.Prime 1297 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 4)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p15053 : Nat.Prime 15053 :=
  certified_prime (a:=2) (f:=[(2, 2), (53, 1), (71, 1)]) (.cons p2 (.cons p53 (.cons p71 .nil))) (by decide +kernel)
private theorem p1806361 : Nat.Prime 1806361 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 1), (15053, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p15053 .nil)))) (by decide +kernel)
private theorem p9371400869 : Nat.Prime 9371400869 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (1297, 1), (1806361, 1)]) (.cons p2 (.cons p1297 (.cons p1806361 .nil))) (by decide +kernel)
private theorem p953 : Nat.Prime 953 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (17, 1)]) (.cons p2 (.cons p7 (.cons p17 .nil))) (by decide +kernel)
private theorem p1907 : Nat.Prime 1907 :=
  certified_prime (a:=2) (f:=[(2, 1), (953, 1)]) (.cons p2 (.cons p953 .nil)) (by decide +kernel)
private theorem p26699 : Nat.Prime 26699 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (1907, 1)]) (.cons p2 (.cons p7 (.cons p1907 .nil))) (by decide +kernel)
private theorem p9371402399 : Nat.Prime 9371402399 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (223, 1), (787, 1), (26699, 1)]) (.cons p2 (.cons p223 (.cons p787 (.cons p26699 .nil)))) (by decide +kernel)
private theorem row24200 : Covered 24200 24201 :=
  one (certified_pair (j:=24200) (d:=765) p9371400869 p9371402399 (by decide +kernel))
private theorem p10333 : Nat.Prime 10333 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (7, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p41 .nil)))) (by decide +kernel)
private theorem p151169 : Nat.Prime 151169 :=
  certified_prime (a:=3) (f:=[(2, 7), (1181, 1)]) (.cons p2 (.cons p1181 .nil)) (by decide +kernel)
private theorem p9372175663 : Nat.Prime 9372175663 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (3, 1), (10333, 1), (151169, 1)]) (.cons p2 (.cons p3 (.cons p10333 (.cons p151169 .nil)))) (by decide +kernel)
private theorem p2689 : Nat.Prime 2689 :=
  certified_prime (a:=19) (f:=[(2, 7), (3, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p21694853 : Nat.Prime 21694853 :=
  certified_prime (a:=2) (f:=[(2, 2), (2017, 1), (2689, 1)]) (.cons p2 (.cons p2017 (.cons p2689 .nil))) (by decide +kernel)
private theorem p260338237 : Nat.Prime 260338237 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (21694853, 1)]) (.cons p2 (.cons p3 (.cons p21694853 .nil))) (by decide +kernel)
private theorem p9372176533 : Nat.Prime 9372176533 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 2), (260338237, 1)]) (.cons p2 (.cons p3 (.cons p260338237 .nil))) (by decide +kernel)
private theorem row24201 : Covered 24201 24202 :=
  one (certified_pair (j:=24201) (d:=435) p9372175663 p9372176533 (by decide +kernel))
private theorem p4969751 : Nat.Prime 4969751 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 3), (103, 1), (193, 1)]) (.cons p2 (.cons p5 (.cons p103 (.cons p193 .nil)))) (by decide +kernel)
private theorem p9372950387 : Nat.Prime 9372950387 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (23, 1), (41, 1), (4969751, 1)]) (.cons p2 (.cons p23 (.cons p41 (.cons p4969751 .nil)))) (by decide +kernel)
private theorem p9372950801 : Nat.Prime 9372950801 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (5, 2), (19, 1), (23, 1), (29, 1), (43, 2)]) (.cons p2 (.cons p5 (.cons p19 (.cons p23 (.cons p29 (.cons p43 .nil)))))) (by decide +kernel)
private theorem row24202 : Covered 24202 24203 :=
  one (certified_pair (j:=24202) (d:=207) p9372950387 p9372950801 (by decide +kernel))
private theorem p13931 : Nat.Prime 13931 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (199, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p199 .nil)))) (by decide +kernel)
private theorem p167173 : Nat.Prime 167173 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (13931, 1)]) (.cons p2 (.cons p3 (.cons p13931 .nil))) (by decide +kernel)
private theorem p28753757 : Nat.Prime 28753757 :=
  certified_prime (a:=2) (f:=[(2, 2), (43, 1), (167173, 1)]) (.cons p2 (.cons p43 (.cons p167173 .nil))) (by decide +kernel)
private theorem p9373724783 : Nat.Prime 9373724783 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (163, 1), (28753757, 1)]) (.cons p2 (.cons p163 (.cons p28753757 .nil))) (by decide +kernel)
private theorem p373753 : Nat.Prime 373753 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (29, 1), (179, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p179 .nil)))) (by decide +kernel)
private theorem p42607843 : Nat.Prime 42607843 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (19, 1), (373753, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p373753 .nil)))) (by decide +kernel)
private theorem p9373725461 : Nat.Prime 9373725461 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (42607843, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p42607843 .nil)))) (by decide +kernel)
private theorem row24203 : Covered 24203 24204 :=
  one (certified_pair (j:=24203) (d:=339) p9373724783 p9373725461 (by decide +kernel))
private theorem p3175643 : Nat.Prime 3175643 :=
  certified_prime (a:=2) (f:=[(2, 1), (79, 1), (101, 1), (199, 1)]) (.cons p2 (.cons p79 (.cons p101 (.cons p199 .nil)))) (by decide +kernel)
private theorem p6351287 : Nat.Prime 6351287 :=
  certified_prime (a:=5) (f:=[(2, 1), (3175643, 1)]) (.cons p2 (.cons p3175643 .nil)) (by decide +kernel)
private theorem p9374499613 : Nat.Prime 9374499613 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 2), (41, 1), (6351287, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p6351287 .nil)))) (by decide +kernel)
private theorem p9374499751 : Nat.Prime 9374499751 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (5, 3), (7, 1), (11, 1), (271, 1), (599, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p271 (.cons p599 .nil))))))) (by decide +kernel)
private theorem row24204 : Covered 24204 24205 :=
  one (certified_pair (j:=24204) (d:=69) p9374499613 p9374499751 (by decide +kernel))
private theorem p811 : Nat.Prime 811 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p107053 : Nat.Prime 107053 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (11, 1), (811, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p811 .nil)))) (by decide +kernel)
private theorem p52670077 : Nat.Prime 52670077 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (41, 1), (107053, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p107053 .nil)))) (by decide +kernel)
private theorem p9375273707 : Nat.Prime 9375273707 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (89, 1), (52670077, 1)]) (.cons p2 (.cons p89 (.cons p52670077 .nil))) (by decide +kernel)
private theorem p5716631 : Nat.Prime 5716631 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (41, 1), (73, 1), (191, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p73 (.cons p191 .nil))))) (by decide +kernel)
private theorem p9375274841 : Nat.Prime 9375274841 :=
  certified_prime_with_fuel (fuel:=34) (a:=15) (f:=[(2, 3), (5, 1), (41, 1), (5716631, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p5716631 .nil)))) (by decide +kernel)
private theorem row24205 : Covered 24205 24206 :=
  one (certified_pair (j:=24205) (d:=567) p9375273707 p9375274841 (by decide +kernel))
private theorem p85601 : Nat.Prime 85601 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 2), (107, 1)]) (.cons p2 (.cons p5 (.cons p107 .nil))) (by decide +kernel)
private theorem p9376048733 : Nat.Prime 9376048733 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (139, 1), (197, 1), (85601, 1)]) (.cons p2 (.cons p139 (.cons p197 (.cons p85601 .nil)))) (by decide +kernel)
private theorem p195253 : Nat.Prime 195253 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (53, 1), (307, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p307 .nil)))) (by decide +kernel)
private theorem p4688024531 : Nat.Prime 4688024531 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (7, 4), (195253, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p195253 .nil)))) (by decide +kernel)
private theorem p9376049063 : Nat.Prime 9376049063 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (4688024531, 1)]) (.cons p2 (.cons p4688024531 .nil)) (by decide +kernel)
private theorem row24206 : Covered 24206 24207 :=
  one (certified_pair (j:=24206) (d:=165) p9376048733 p9376049063 (by decide +kernel))
private theorem p13789 : Nat.Prime 13789 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 2), (383, 1)]) (.cons p2 (.cons p3 (.cons p383 .nil))) (by decide +kernel)
private theorem p9376823359 : Nat.Prime 9376823359 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 3), (7, 2), (257, 1), (13789, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p257 (.cons p13789 .nil))))) (by decide +kernel)
private theorem p781401979 : Nat.Prime 781401979 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 8), (7, 1), (47, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p47 (.cons p181 .nil))))) (by decide +kernel)
private theorem p9376823749 : Nat.Prime 9376823749 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (781401979, 1)]) (.cons p2 (.cons p3 (.cons p781401979 .nil))) (by decide +kernel)
private theorem row24207 : Covered 24207 24208 :=
  one (certified_pair (j:=24207) (d:=195) p9376823359 p9376823749 (by decide +kernel))
private theorem p29017 : Nat.Prime 29017 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (13, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p31 .nil)))) (by decide +kernel)
private theorem p9377597993 : Nat.Prime 9377597993 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (7, 1), (29, 1), (199, 1), (29017, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p199 (.cons p29017 .nil))))) (by decide +kernel)
private theorem p761 : Nat.Prime 761 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (19, 1)]) (.cons p2 (.cons p5 (.cons p19 .nil))) (by decide +kernel)
private theorem p1523 : Nat.Prime 1523 :=
  certified_prime (a:=2) (f:=[(2, 1), (761, 1)]) (.cons p2 (.cons p761 .nil)) (by decide +kernel)
private theorem p1973 : Nat.Prime 1973 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (29, 1)]) (.cons p2 (.cons p17 (.cons p29 .nil))) (by decide +kernel)
private theorem p3947 : Nat.Prime 3947 :=
  certified_prime (a:=2) (f:=[(2, 1), (1973, 1)]) (.cons p2 (.cons p1973 .nil)) (by decide +kernel)
private theorem p72135373 : Nat.Prime 72135373 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1523, 1), (3947, 1)]) (.cons p2 (.cons p3 (.cons p1523 (.cons p3947 .nil)))) (by decide +kernel)
private theorem p9377598491 : Nat.Prime 9377598491 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (13, 1), (72135373, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p72135373 .nil)))) (by decide +kernel)
private theorem row24208 : Covered 24208 24209 :=
  one (certified_pair (j:=24208) (d:=249) p9377597993 p9377598491 (by decide +kernel))
private theorem p4219 : Nat.Prime 4219 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (19, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p37 .nil)))) (by decide +kernel)
private theorem p222289 : Nat.Prime 222289 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 1), (11, 1), (421, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p421 .nil)))) (by decide +kernel)
private theorem p9378372911 : Nat.Prime 9378372911 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 1), (5, 1), (4219, 1), (222289, 1)]) (.cons p2 (.cons p5 (.cons p4219 (.cons p222289 .nil)))) (by decide +kernel)
private theorem p3257 : Nat.Prime 3257 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (37, 1)]) (.cons p2 (.cons p11 (.cons p37 .nil))) (by decide +kernel)
private theorem p19543 : Nat.Prime 19543 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (3257, 1)]) (.cons p2 (.cons p3 (.cons p3257 .nil))) (by decide +kernel)
private theorem p119971 : Nat.Prime 119971 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (31, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 (.cons p43 .nil))))) (by decide +kernel)
private theorem p9378373013 : Nat.Prime 9378373013 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (19543, 1), (119971, 1)]) (.cons p2 (.cons p19543 (.cons p119971 .nil))) (by decide +kernel)
private theorem row24209 : Covered 24209 24210 :=
  one (certified_pair (j:=24209) (d:=51) p9378372911 p9378373013 (by decide +kernel))
private theorem p129403 : Nat.Prime 129403 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (13, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p79 .nil))))) (by decide +kernel)
private theorem p517613 : Nat.Prime 517613 :=
  certified_prime (a:=2) (f:=[(2, 2), (129403, 1)]) (.cons p2 (.cons p129403 .nil)) (by decide +kernel)
private theorem p1563191261 : Nat.Prime 1563191261 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (151, 1), (517613, 1)]) (.cons p2 (.cons p5 (.cons p151 (.cons p517613 .nil)))) (by decide +kernel)
private theorem p9379147567 : Nat.Prime 9379147567 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (1563191261, 1)]) (.cons p2 (.cons p3 (.cons p1563191261 .nil))) (by decide +kernel)
private theorem p3065081 : Nat.Prime 3065081 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (19, 1), (37, 1), (109, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p37 (.cons p109 .nil))))) (by decide +kernel)
private theorem p9379147861 : Nat.Prime 9379147861 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 2), (3, 2), (5, 1), (17, 1), (3065081, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p3065081 .nil))))) (by decide +kernel)
private theorem row24210 : Covered 24210 24211 :=
  one (certified_pair (j:=24210) (d:=147) p9379147567 p9379147861 (by decide +kernel))
private theorem p2503 : Nat.Prime 2503 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (139, 1)]) (.cons p2 (.cons p3 (.cons p139 .nil))) (by decide +kernel)
private theorem p3253 : Nat.Prime 3253 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (271, 1)]) (.cons p2 (.cons p3 (.cons p271 .nil))) (by decide +kernel)
private theorem p234217 : Nat.Prime 234217 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (3253, 1)]) (.cons p2 (.cons p3 (.cons p3253 .nil))) (by decide +kernel)
private theorem p9379922417 : Nat.Prime 9379922417 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (2503, 1), (234217, 1)]) (.cons p2 (.cons p2503 (.cons p234217 .nil))) (by decide +kernel)
private theorem p13721 : Nat.Prime 13721 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (7, 3)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p26293 : Nat.Prime 26293 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (313, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p313 .nil)))) (by decide +kernel)
private theorem p9379922579 : Nat.Prime 9379922579 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (13, 1), (13721, 1), (26293, 1)]) (.cons p2 (.cons p13 (.cons p13721 (.cons p26293 .nil)))) (by decide +kernel)
private theorem row24211 : Covered 24211 24212 :=
  one (certified_pair (j:=24211) (d:=81) p9379922417 p9379922579 (by decide +kernel))
private theorem p977 : Nat.Prime 977 :=
  certified_prime (a:=3) (f:=[(2, 4), (61, 1)]) (.cons p2 (.cons p61 .nil)) (by decide +kernel)
private theorem p7817 : Nat.Prime 7817 :=
  certified_prime (a:=3) (f:=[(2, 3), (977, 1)]) (.cons p2 (.cons p977 .nil)) (by decide +kernel)
private theorem p2381 : Nat.Prime 2381 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p85717 : Nat.Prime 85717 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (2381, 1)]) (.cons p2 (.cons p3 (.cons p2381 .nil))) (by decide +kernel)
private theorem p9380697047 : Nat.Prime 9380697047 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 1), (7817, 1), (85717, 1)]) (.cons p2 (.cons p7 (.cons p7817 (.cons p85717 .nil)))) (by decide +kernel)
private theorem p22541 : Nat.Prime 22541 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (7, 2), (23, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p23 .nil)))) (by decide +kernel)
private theorem p270493 : Nat.Prime 270493 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (22541, 1)]) (.cons p2 (.cons p3 (.cons p22541 .nil))) (by decide +kernel)
private theorem p27590287 : Nat.Prime 27590287 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (270493, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p270493 .nil)))) (by decide +kernel)
private theorem p9380697581 : Nat.Prime 9380697581 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (17, 1), (27590287, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p27590287 .nil)))) (by decide +kernel)
private theorem row24212 : Covered 24212 24213 :=
  one (certified_pair (j:=24212) (d:=267) p9380697047 p9380697581 (by decide +kernel))
private theorem p9381472027 : Nat.Prime 9381472027 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (37, 1), (137, 1), (173, 1), (1783, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p137 (.cons p173 (.cons p1783 .nil)))))) (by decide +kernel)
private theorem p1433 : Nat.Prime 1433 :=
  certified_prime (a:=3) (f:=[(2, 3), (179, 1)]) (.cons p2 (.cons p179 .nil)) (by decide +kernel)
private theorem p8599 : Nat.Prime 8599 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1433, 1)]) (.cons p2 (.cons p3 (.cons p1433 .nil))) (by decide +kernel)
private theorem p292367 : Nat.Prime 292367 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (8599, 1)]) (.cons p2 (.cons p17 (.cons p8599 .nil))) (by decide +kernel)
private theorem p9381472297 : Nat.Prime 9381472297 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 3), (3, 1), (7, 1), (191, 1), (292367, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p191 (.cons p292367 .nil))))) (by decide +kernel)
private theorem row24213 : Covered 24213 24214 :=
  one (certified_pair (j:=24213) (d:=135) p9381472027 p9381472297 (by decide +kernel))
private theorem p1109 : Nat.Prime 1109 :=
  certified_prime (a:=2) (f:=[(2, 2), (277, 1)]) (.cons p2 (.cons p277 .nil)) (by decide +kernel)
private theorem p82067 : Nat.Prime 82067 :=
  certified_prime (a:=2) (f:=[(2, 1), (37, 1), (1109, 1)]) (.cons p2 (.cons p37 (.cons p1109 .nil))) (by decide +kernel)
private theorem p492403 : Nat.Prime 492403 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (82067, 1)]) (.cons p2 (.cons p3 (.cons p82067 .nil))) (by decide +kernel)
private theorem p9382246763 : Nat.Prime 9382246763 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (1361, 1), (492403, 1)]) (.cons p2 (.cons p7 (.cons p1361 (.cons p492403 .nil)))) (by decide +kernel)
private theorem p95581 : Nat.Prime 95581 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 4), (5, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p59 .nil)))) (by decide +kernel)
private theorem p573487 : Nat.Prime 573487 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (95581, 1)]) (.cons p2 (.cons p3 (.cons p95581 .nil))) (by decide +kernel)
private theorem p9382247321 : Nat.Prime 9382247321 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 1), (409, 1), (573487, 1)]) (.cons p2 (.cons p5 (.cons p409 (.cons p573487 .nil)))) (by decide +kernel)
private theorem row24214 : Covered 24214 24215 :=
  one (certified_pair (j:=24214) (d:=279) p9382246763 p9382247321 (by decide +kernel))
private theorem p5081 : Nat.Prime 5081 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (127, 1)]) (.cons p2 (.cons p5 (.cons p127 .nil))) (by decide +kernel)
private theorem p57709 : Nat.Prime 57709 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (7, 1), (229, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p229 .nil)))) (by decide +kernel)
private theorem p9383021729 : Nat.Prime 9383021729 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (5081, 1), (57709, 1)]) (.cons p2 (.cons p5081 (.cons p57709 .nil))) (by decide +kernel)
private theorem p9383022179 : Nat.Prime 9383022179 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (23, 2), (37, 1), (281, 1), (853, 1)]) (.cons p2 (.cons p23 (.cons p37 (.cons p281 (.cons p853 .nil))))) (by decide +kernel)
private theorem row24215 : Covered 24215 24216 :=
  one (certified_pair (j:=24215) (d:=225) p9383021729 p9383022179 (by decide +kernel))
private theorem p1009 : Nat.Prime 1009 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p390991537 : Nat.Prime 390991537 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 4), (13, 1), (23, 1), (1009, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p23 (.cons p1009 .nil))))) (by decide +kernel)
private theorem p9383796889 : Nat.Prime 9383796889 :=
  certified_prime_with_fuel (fuel:=34) (a:=14) (f:=[(2, 3), (3, 1), (390991537, 1)]) (.cons p2 (.cons p3 (.cons p390991537 .nil))) (by decide +kernel)
private theorem p4586411 : Nat.Prime 4586411 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (19, 1), (101, 1), (239, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p101 (.cons p239 .nil))))) (by decide +kernel)
private theorem p9383796907 : Nat.Prime 9383796907 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (31, 1), (4586411, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p31 (.cons p4586411 .nil))))) (by decide +kernel)
private theorem row24216 : Covered 24216 24217 :=
  one (certified_pair (j:=24216) (d:=9) p9383796889 p9383796907 (by decide +kernel))
private theorem p5981 : Nat.Prime 5981 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (13, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p23 .nil)))) (by decide +kernel)
private theorem p14009 : Nat.Prime 14009 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (103, 1)]) (.cons p2 (.cons p17 (.cons p103 .nil))) (by decide +kernel)
private theorem p28019 : Nat.Prime 28019 :=
  certified_prime (a:=2) (f:=[(2, 1), (14009, 1)]) (.cons p2 (.cons p14009 .nil)) (by decide +kernel)
private theorem p670326557 : Nat.Prime 670326557 :=
  certified_prime (a:=2) (f:=[(2, 2), (5981, 1), (28019, 1)]) (.cons p2 (.cons p5981 (.cons p28019 .nil))) (by decide +kernel)
private theorem p9384571799 : Nat.Prime 9384571799 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (7, 1), (670326557, 1)]) (.cons p2 (.cons p7 (.cons p670326557 .nil))) (by decide +kernel)
private theorem p13800841 : Nat.Prime 13800841 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (5, 1), (19, 1), (6053, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p6053 .nil))))) (by decide +kernel)
private theorem p138008411 : Nat.Prime 138008411 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (13800841, 1)]) (.cons p2 (.cons p5 (.cons p13800841 .nil))) (by decide +kernel)
private theorem p9384571949 : Nat.Prime 9384571949 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (17, 1), (138008411, 1)]) (.cons p2 (.cons p17 (.cons p138008411 .nil))) (by decide +kernel)
private theorem row24217 : Covered 24217 24218 :=
  one (certified_pair (j:=24217) (d:=75) p9384571799 p9384571949 (by decide +kernel))
private theorem p24223 : Nat.Prime 24223 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (367, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p367 .nil)))) (by decide +kernel)
private theorem p146646043 : Nat.Prime 146646043 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 1), (1009, 1), (24223, 1)]) (.cons p2 (.cons p3 (.cons p1009 (.cons p24223 .nil)))) (by decide +kernel)
private theorem p9385346753 : Nat.Prime 9385346753 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 6), (146646043, 1)]) (.cons p2 (.cons p146646043 .nil)) (by decide +kernel)
private theorem p18121 : Nat.Prime 18121 :=
  certified_prime (a:=23) (f:=[(2, 3), (3, 1), (5, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p151 .nil)))) (by decide +kernel)
private theorem p108727 : Nat.Prime 108727 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (18121, 1)]) (.cons p2 (.cons p3 (.cons p18121 .nil))) (by decide +kernel)
private theorem p434909 : Nat.Prime 434909 :=
  certified_prime (a:=2) (f:=[(2, 2), (108727, 1)]) (.cons p2 (.cons p108727 .nil)) (by decide +kernel)
private theorem p869819 : Nat.Prime 869819 :=
  certified_prime (a:=2) (f:=[(2, 1), (434909, 1)]) (.cons p2 (.cons p434909 .nil)) (by decide +kernel)
private theorem p9385347011 : Nat.Prime 9385347011 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (13, 1), (83, 1), (869819, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p83 (.cons p869819 .nil))))) (by decide +kernel)
private theorem row24218 : Covered 24218 24219 :=
  one (certified_pair (j:=24218) (d:=129) p9385346753 p9385347011 (by decide +kernel))
private theorem p6221 : Nat.Prime 6221 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (311, 1)]) (.cons p2 (.cons p5 (.cons p311 .nil))) (by decide +kernel)
private theorem p74653 : Nat.Prime 74653 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (6221, 1)]) (.cons p2 (.cons p3 (.cons p6221 .nil))) (by decide +kernel)
private theorem p9386121691 : Nat.Prime 9386121691 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (11, 1), (127, 1), (74653, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p127 (.cons p74653 .nil)))))) (by decide +kernel)
private theorem p907 : Nat.Prime 907 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p151 .nil))) (by decide +kernel)
private theorem p39199 : Nat.Prime 39199 :=
  certified_prime (a:=17) (f:=[(2, 1), (3, 1), (47, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p139 .nil)))) (by decide +kernel)
private theorem p9386122153 : Nat.Prime 9386122153 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (3, 1), (11, 1), (907, 1), (39199, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p907 (.cons p39199 .nil))))) (by decide +kernel)
private theorem row24219 : Covered 24219 24220 :=
  one (certified_pair (j:=24219) (d:=231) p9386121691 p9386122153 (by decide +kernel))
private theorem p2677 : Nat.Prime 2677 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (223, 1)]) (.cons p2 (.cons p3 (.cons p223 .nil))) (by decide +kernel)
private theorem p16063 : Nat.Prime 16063 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (2677, 1)]) (.cons p2 (.cons p3 (.cons p2677 .nil))) (by decide +kernel)
private theorem p9386895941 : Nat.Prime 9386895941 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (61, 1), (479, 1), (16063, 1)]) (.cons p2 (.cons p5 (.cons p61 (.cons p479 (.cons p16063 .nil))))) (by decide +kernel)
private theorem p204063001 : Nat.Prime 204063001 :=
  certified_prime (a:=19) (f:=[(2, 3), (3, 1), (5, 3), (251, 1), (271, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p251 (.cons p271 .nil))))) (by decide +kernel)
private theorem p9386898047 : Nat.Prime 9386898047 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (23, 1), (204063001, 1)]) (.cons p2 (.cons p23 (.cons p204063001 .nil))) (by decide +kernel)
private theorem row24220 : Covered 24220 24221 :=
  one (certified_pair (j:=24220) (d:=1053) p9386895941 p9386898047 (by decide +kernel))
private theorem p9387671129 : Nat.Prime 9387671129 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (11, 1), (61, 1), (1129, 1), (1549, 1)]) (.cons p2 (.cons p11 (.cons p61 (.cons p1129 (.cons p1549 .nil))))) (by decide +kernel)
private theorem p1327 : Nat.Prime 1327 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 .nil)))) (by decide +kernel)
private theorem p1249 : Nat.Prime 1249 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p442147 : Nat.Prime 442147 :=
  certified_prime (a:=17) (f:=[(2, 1), (3, 1), (59, 1), (1249, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p1249 .nil)))) (by decide +kernel)
private theorem p1768589 : Nat.Prime 1768589 :=
  certified_prime (a:=2) (f:=[(2, 2), (442147, 1)]) (.cons p2 (.cons p442147 .nil)) (by decide +kernel)
private theorem p3537179 : Nat.Prime 3537179 :=
  certified_prime (a:=2) (f:=[(2, 1), (1768589, 1)]) (.cons p2 (.cons p1768589 .nil)) (by decide +kernel)
private theorem p9387673067 : Nat.Prime 9387673067 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (1327, 1), (3537179, 1)]) (.cons p2 (.cons p1327 (.cons p3537179 .nil))) (by decide +kernel)
private theorem row24221 : Covered 24221 24222 :=
  one (certified_pair (j:=24221) (d:=969) p9387671129 p9387673067 (by decide +kernel))
private theorem p5281 : Nat.Prime 5281 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p781589 : Nat.Prime 781589 :=
  certified_prime (a:=2) (f:=[(2, 2), (37, 1), (5281, 1)]) (.cons p2 (.cons p37 (.cons p5281 .nil))) (by decide +kernel)
private theorem p9388447069 : Nat.Prime 9388447069 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (11, 1), (13, 1), (781589, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p13 (.cons p781589 .nil)))))) (by decide +kernel)
private theorem p1021 : Nat.Prime 1021 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p40841 : Nat.Prime 40841 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (1021, 1)]) (.cons p2 (.cons p5 (.cons p1021 .nil))) (by decide +kernel)
private theorem p9388447399 : Nat.Prime 9388447399 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (3, 5), (11, 1), (43, 1), (40841, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p43 (.cons p40841 .nil))))) (by decide +kernel)
private theorem row24222 : Covered 24222 24223 :=
  one (certified_pair (j:=24222) (d:=165) p9388447069 p9388447399 (by decide +kernel))
private theorem p25579 : Nat.Prime 25579 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 2), (29, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 .nil)))) (by decide +kernel)
private theorem p102317 : Nat.Prime 102317 :=
  certified_prime (a:=2) (f:=[(2, 2), (25579, 1)]) (.cons p2 (.cons p25579 .nil)) (by decide +kernel)
private theorem p9389221823 : Nat.Prime 9389221823 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (17, 1), (2699, 1), (102317, 1)]) (.cons p2 (.cons p17 (.cons p2699 (.cons p102317 .nil)))) (by decide +kernel)
private theorem p1206841 : Nat.Prime 1206841 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 1), (5, 1), (89, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p89 (.cons p113 .nil))))) (by decide +kernel)
private theorem p9389222981 : Nat.Prime 9389222981 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (389, 1), (1206841, 1)]) (.cons p2 (.cons p5 (.cons p389 (.cons p1206841 .nil)))) (by decide +kernel)
private theorem row24223 : Covered 24223 24224 :=
  one (certified_pair (j:=24223) (d:=579) p9389221823 p9389222981 (by decide +kernel))
private theorem p28409 : Nat.Prime 28409 :=
  certified_prime (a:=3) (f:=[(2, 3), (53, 1), (67, 1)]) (.cons p2 (.cons p53 (.cons p67 .nil))) (by decide +kernel)
private theorem p340909 : Nat.Prime 340909 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (28409, 1)]) (.cons p2 (.cons p3 (.cons p28409 .nil))) (by decide +kernel)
private theorem p9389997497 : Nat.Prime 9389997497 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (11, 1), (313, 1), (340909, 1)]) (.cons p2 (.cons p11 (.cons p313 (.cons p340909 .nil)))) (by decide +kernel)
private theorem p22146221 : Nat.Prime 22146221 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (457, 1), (2423, 1)]) (.cons p2 (.cons p5 (.cons p457 (.cons p2423 .nil)))) (by decide +kernel)
private theorem p4694998853 : Nat.Prime 4694998853 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (53, 1), (22146221, 1)]) (.cons p2 (.cons p53 (.cons p22146221 .nil))) (by decide +kernel)
private theorem p9389997707 : Nat.Prime 9389997707 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (4694998853, 1)]) (.cons p2 (.cons p4694998853 .nil)) (by decide +kernel)
private theorem row24224 : Covered 24224 24225 :=
  one (certified_pair (j:=24224) (d:=105) p9389997497 p9389997707 (by decide +kernel))
private theorem p10303 : Nat.Prime 10303 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p101 .nil)))) (by decide +kernel)
private theorem p313025747 : Nat.Prime 313025747 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (1381, 1), (10303, 1)]) (.cons p2 (.cons p11 (.cons p1381 (.cons p10303 .nil)))) (by decide +kernel)
private theorem p9390772411 : Nat.Prime 9390772411 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (313025747, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p313025747 .nil)))) (by decide +kernel)
private theorem p673 : Nat.Prime 673 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p20593801 : Nat.Prime 20593801 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (5, 2), (17, 1), (673, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p673 .nil))))) (by decide +kernel)
private theorem p9390773257 : Nat.Prime 9390773257 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 3), (3, 1), (19, 1), (20593801, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p20593801 .nil)))) (by decide +kernel)
private theorem row24225 : Covered 24225 24226 :=
  one (certified_pair (j:=24225) (d:=423) p9390772411 p9390773257 (by decide +kernel))
private theorem p33893 : Nat.Prime 33893 :=
  certified_prime (a:=2) (f:=[(2, 2), (37, 1), (229, 1)]) (.cons p2 (.cons p37 (.cons p229 .nil))) (by decide +kernel)
private theorem p138547 : Nat.Prime 138547 :=
  certified_prime (a:=14) (f:=[(2, 1), (3, 2), (43, 1), (179, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p179 .nil)))) (by decide +kernel)
private theorem p9391546943 : Nat.Prime 9391546943 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (33893, 1), (138547, 1)]) (.cons p2 (.cons p33893 (.cons p138547 .nil))) (by decide +kernel)
private theorem p1601 : Nat.Prime 1601 :=
  certified_prime (a:=3) (f:=[(2, 6), (5, 2)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p3209 : Nat.Prime 3209 :=
  certified_prime (a:=3) (f:=[(2, 3), (401, 1)]) (.cons p2 (.cons p401 .nil)) (by decide +kernel)
private theorem p9391549253 : Nat.Prime 9391549253 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (457, 1), (1601, 1), (3209, 1)]) (.cons p2 (.cons p457 (.cons p1601 (.cons p3209 .nil)))) (by decide +kernel)
private theorem row24226 : Covered 24226 24227 :=
  one (certified_pair (j:=24226) (d:=1155) p9391546943 p9391549253 (by decide +kernel))
private theorem p3307 : Nat.Prime 3307 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (19, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p29 .nil)))) (by decide +kernel)
private theorem p129097 : Nat.Prime 129097 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (11, 1), (163, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p163 .nil)))) (by decide +kernel)
private theorem p9392323139 : Nat.Prime 9392323139 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (11, 1), (3307, 1), (129097, 1)]) (.cons p2 (.cons p11 (.cons p3307 (.cons p129097 .nil)))) (by decide +kernel)
private theorem p4729 : Nat.Prime 4729 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 1), (197, 1)]) (.cons p2 (.cons p3 (.cons p197 .nil))) (by decide +kernel)
private theorem p31033 : Nat.Prime 31033 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 2), (431, 1)]) (.cons p2 (.cons p3 (.cons p431 .nil))) (by decide +kernel)
private theorem p9392323649 : Nat.Prime 9392323649 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 6), (4729, 1), (31033, 1)]) (.cons p2 (.cons p4729 (.cons p31033 .nil))) (by decide +kernel)
private theorem row24227 : Covered 24227 24228 :=
  one (certified_pair (j:=24227) (d:=255) p9392323139 p9392323649 (by decide +kernel))
private theorem p7247761 : Nat.Prime 7247761 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 1), (13, 1), (23, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p23 (.cons p101 .nil)))))) (by decide +kernel)
private theorem p260919397 : Nat.Prime 260919397 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (7247761, 1)]) (.cons p2 (.cons p3 (.cons p7247761 .nil))) (by decide +kernel)
private theorem p9393098293 : Nat.Prime 9393098293 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 2), (260919397, 1)]) (.cons p2 (.cons p3 (.cons p260919397 .nil))) (by decide +kernel)
private theorem p180463 : Nat.Prime 180463 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (19, 1), (1583, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p1583 .nil)))) (by decide +kernel)
private theorem p9393099151 : Nat.Prime 9393099151 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (347, 1), (180463, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p347 (.cons p180463 .nil))))) (by decide +kernel)
private theorem row24228 : Covered 24228 24229 :=
  one (certified_pair (j:=24228) (d:=429) p9393098293 p9393099151 (by decide +kernel))
private theorem p4673 : Nat.Prime 4673 :=
  certified_prime (a:=3) (f:=[(2, 6), (73, 1)]) (.cons p2 (.cons p73 .nil)) (by decide +kernel)
private theorem p420571 : Nat.Prime 420571 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (4673, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p4673 .nil)))) (by decide +kernel)
private theorem p9393873857 : Nat.Prime 9393873857 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 6), (349, 1), (420571, 1)]) (.cons p2 (.cons p349 (.cons p420571 .nil))) (by decide +kernel)
private theorem p24907 : Nat.Prime 24907 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (593, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p593 .nil)))) (by decide +kernel)
private theorem p7253 : Nat.Prime 7253 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (37, 1)]) (.cons p2 (.cons p7 (.cons p37 .nil))) (by decide +kernel)
private theorem p188579 : Nat.Prime 188579 :=
  certified_prime (a:=6) (f:=[(2, 1), (13, 1), (7253, 1)]) (.cons p2 (.cons p13 (.cons p7253 .nil))) (by decide +kernel)
private theorem p9393874307 : Nat.Prime 9393874307 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (24907, 1), (188579, 1)]) (.cons p2 (.cons p24907 (.cons p188579 .nil))) (by decide +kernel)
private theorem row24229 : Covered 24229 24230 :=
  one (certified_pair (j:=24229) (d:=225) p9393873857 p9393874307 (by decide +kernel))
private theorem p12119 : Nat.Prime 12119 :=
  certified_prime (a:=7) (f:=[(2, 1), (73, 1), (83, 1)]) (.cons p2 (.cons p73 (.cons p83 .nil))) (by decide +kernel)
private theorem p69078301 : Nat.Prime 69078301 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 2), (19, 1), (12119, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p12119 .nil))))) (by decide +kernel)
private theorem p9394648937 : Nat.Prime 9394648937 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (17, 1), (69078301, 1)]) (.cons p2 (.cons p17 (.cons p69078301 .nil))) (by decide +kernel)
private theorem p6959 : Nat.Prime 6959 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 2), (71, 1)]) (.cons p2 (.cons p7 (.cons p71 .nil))) (by decide +kernel)
private theorem p939465001 : Nat.Prime 939465001 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 3), (5, 4), (6959, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p6959 .nil)))) (by decide +kernel)
private theorem p9394650011 : Nat.Prime 9394650011 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (939465001, 1)]) (.cons p2 (.cons p5 (.cons p939465001 .nil))) (by decide +kernel)
private theorem row24230 : Covered 24230 24231 :=
  one (certified_pair (j:=24230) (d:=537) p9394648937 p9394650011 (by decide +kernel))
private theorem p4297 : Nat.Prime 4297 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (179, 1)]) (.cons p2 (.cons p3 (.cons p179 .nil))) (by decide +kernel)
private theorem p182209 : Nat.Prime 182209 :=
  certified_prime (a:=14) (f:=[(2, 6), (3, 1), (13, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p73 .nil)))) (by decide +kernel)
private theorem p9395424877 : Nat.Prime 9395424877 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 2), (3, 1), (4297, 1), (182209, 1)]) (.cons p2 (.cons p3 (.cons p4297 (.cons p182209 .nil)))) (by decide +kernel)
private theorem p1321 : Nat.Prime 1321 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p9395424919 : Nat.Prime 9395424919 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (11, 1), (17, 1), (1321, 1), (2113, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 (.cons p1321 (.cons p2113 .nil)))))) (by decide +kernel)
private theorem row24231 : Covered 24231 24232 :=
  one (certified_pair (j:=24231) (d:=21) p9395424877 p9395424919 (by decide +kernel))
private theorem p288227 : Nat.Prime 288227 :=
  certified_prime (a:=2) (f:=[(2, 1), (211, 1), (683, 1)]) (.cons p2 (.cons p211 (.cons p683 .nil))) (by decide +kernel)
private theorem p9396200201 : Nat.Prime 9396200201 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 2), (163, 1), (288227, 1)]) (.cons p2 (.cons p5 (.cons p163 (.cons p288227 .nil)))) (by decide +kernel)
private theorem p9396200507 : Nat.Prime 9396200507 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 2), (11, 1), (29, 1), (53, 2), (107, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p29 (.cons p53 (.cons p107 .nil)))))) (by decide +kernel)
private theorem row24232 : Covered 24232 24233 :=
  one (certified_pair (j:=24232) (d:=153) p9396200201 p9396200507 (by decide +kernel))
private theorem p8273 : Nat.Prime 8273 :=
  certified_prime (a:=3) (f:=[(2, 4), (11, 1), (47, 1)]) (.cons p2 (.cons p11 (.cons p47 .nil))) (by decide +kernel)
private theorem p16547 : Nat.Prime 16547 :=
  certified_prime (a:=2) (f:=[(2, 1), (8273, 1)]) (.cons p2 (.cons p8273 .nil)) (by decide +kernel)
private theorem p9396975113 : Nat.Prime 9396975113 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (7, 1), (10141, 1), (16547, 1)]) (.cons p2 (.cons p7 (.cons p10141 (.cons p16547 .nil)))) (by decide +kernel)
private theorem p743 : Nat.Prime 743 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (53, 1)]) (.cons p2 (.cons p7 (.cons p53 .nil))) (by decide +kernel)
private theorem p41609 : Nat.Prime 41609 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (743, 1)]) (.cons p2 (.cons p7 (.cons p743 .nil))) (by decide +kernel)
private theorem p939697657 : Nat.Prime 939697657 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (941, 1), (41609, 1)]) (.cons p2 (.cons p3 (.cons p941 (.cons p41609 .nil)))) (by decide +kernel)
private theorem p9396976571 : Nat.Prime 9396976571 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (939697657, 1)]) (.cons p2 (.cons p5 (.cons p939697657 .nil))) (by decide +kernel)
private theorem row24233 : Covered 24233 24234 :=
  one (certified_pair (j:=24233) (d:=729) p9396975113 p9396976571 (by decide +kernel))
private theorem p361313 : Nat.Prime 361313 :=
  certified_prime (a:=3) (f:=[(2, 5), (7, 1), (1613, 1)]) (.cons p2 (.cons p7 (.cons p1613 .nil))) (by decide +kernel)
private theorem p9397751131 : Nat.Prime 9397751131 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (17, 2), (361313, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p361313 .nil))))) (by decide +kernel)
private theorem p391572983 : Nat.Prime 391572983 :=
  certified_prime (a:=5) (f:=[(2, 1), (317, 1), (431, 1), (1433, 1)]) (.cons p2 (.cons p317 (.cons p431 (.cons p1433 .nil)))) (by decide +kernel)
private theorem p9397751593 : Nat.Prime 9397751593 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (3, 1), (391572983, 1)]) (.cons p2 (.cons p3 (.cons p391572983 .nil))) (by decide +kernel)
private theorem row24234 : Covered 24234 24235 :=
  one (certified_pair (j:=24234) (d:=231) p9397751131 p9397751593 (by decide +kernel))
private theorem p3511 : Nat.Prime 3511 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 3), (5, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p33461 : Nat.Prime 33461 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (7, 1), (239, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p239 .nil)))) (by decide +kernel)
private theorem p9398525681 : Nat.Prime 9398525681 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (5, 1), (3511, 1), (33461, 1)]) (.cons p2 (.cons p5 (.cons p3511 (.cons p33461 .nil)))) (by decide +kernel)
private theorem p911 : Nat.Prime 911 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p1823 : Nat.Prime 1823 :=
  certified_prime (a:=5) (f:=[(2, 1), (911, 1)]) (.cons p2 (.cons p911 .nil)) (by decide +kernel)
private theorem p15612173 : Nat.Prime 15612173 :=
  certified_prime (a:=2) (f:=[(2, 2), (1823, 1), (2141, 1)]) (.cons p2 (.cons p1823 (.cons p2141 .nil))) (by decide +kernel)
private theorem p9398528147 : Nat.Prime 9398528147 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 1), (43, 1), (15612173, 1)]) (.cons p2 (.cons p7 (.cons p43 (.cons p15612173 .nil)))) (by decide +kernel)
private theorem row24235 : Covered 24235 24236 :=
  one (certified_pair (j:=24235) (d:=1233) p9398525681 p9398528147 (by decide +kernel))
private theorem p2333 : Nat.Prime 2333 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (53, 1)]) (.cons p2 (.cons p11 (.cons p53 .nil))) (by decide +kernel)
private theorem p4751 : Nat.Prime 4751 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 3), (19, 1)]) (.cons p2 (.cons p5 (.cons p19 .nil))) (by decide +kernel)
private theorem p4699651193 : Nat.Prime 4699651193 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (53, 1), (2333, 1), (4751, 1)]) (.cons p2 (.cons p53 (.cons p2333 (.cons p4751 .nil)))) (by decide +kernel)
private theorem p9399302387 : Nat.Prime 9399302387 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (4699651193, 1)]) (.cons p2 (.cons p4699651193 .nil)) (by decide +kernel)
private theorem p1663 : Nat.Prime 1663 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (277, 1)]) (.cons p2 (.cons p3 (.cons p277 .nil))) (by decide +kernel)
private theorem p5791 : Nat.Prime 5791 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (193, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p193 .nil)))) (by decide +kernel)
private theorem p9399302609 : Nat.Prime 9399302609 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (61, 1), (1663, 1), (5791, 1)]) (.cons p2 (.cons p61 (.cons p1663 (.cons p5791 .nil)))) (by decide +kernel)
private theorem row24236 : Covered 24236 24237 :=
  one (certified_pair (j:=24236) (d:=111) p9399302387 p9399302609 (by decide +kernel))
private theorem p3793 : Nat.Prime 3793 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p79 .nil))) (by decide +kernel)
private theorem p1721 : Nat.Prime 1721 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p43 .nil))) (by decide +kernel)
private theorem p82609 : Nat.Prime 82609 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (1721, 1)]) (.cons p2 (.cons p3 (.cons p1721 .nil))) (by decide +kernel)
private theorem p9400078111 : Nat.Prime 9400078111 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (3793, 1), (82609, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p3793 (.cons p82609 .nil))))) (by decide +kernel)
private theorem p9400078117 : Nat.Prime 9400078117 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 2), (3, 2), (11, 2), (13, 2), (113, 2)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p113 .nil))))) (by decide +kernel)
private theorem row24237 : Covered 24237 24238 :=
  one (certified_pair (j:=24237) (d:=3) p9400078111 p9400078117 (by decide +kernel))
private theorem p32783 : Nat.Prime 32783 :=
  certified_prime (a:=7) (f:=[(2, 1), (37, 1), (443, 1)]) (.cons p2 (.cons p37 (.cons p443 .nil))) (by decide +kernel)
private theorem p9400853081 : Nat.Prime 9400853081 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 1), (67, 1), (107, 1), (32783, 1)]) (.cons p2 (.cons p5 (.cons p67 (.cons p107 (.cons p32783 .nil))))) (by decide +kernel)
private theorem p3881 : Nat.Prime 3881 :=
  certified_prime (a:=13) (f:=[(2, 3), (5, 1), (97, 1)]) (.cons p2 (.cons p5 (.cons p97 .nil))) (by decide +kernel)
private theorem p46573 : Nat.Prime 46573 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (3881, 1)]) (.cons p2 (.cons p3 (.cons p3881 .nil))) (by decide +kernel)
private theorem p7544827 : Nat.Prime 7544827 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 4), (46573, 1)]) (.cons p2 (.cons p3 (.cons p46573 .nil))) (by decide +kernel)
private theorem p9400854443 : Nat.Prime 9400854443 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 1), (89, 1), (7544827, 1)]) (.cons p2 (.cons p7 (.cons p89 (.cons p7544827 .nil)))) (by decide +kernel)
private theorem row24238 : Covered 24238 24239 :=
  one (certified_pair (j:=24238) (d:=681) p9400853081 p9400854443 (by decide +kernel))
private theorem p503 : Nat.Prime 503 :=
  certified_prime (a:=5) (f:=[(2, 1), (251, 1)]) (.cons p2 (.cons p251 .nil)) (by decide +kernel)
private theorem p19309 : Nat.Prime 19309 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (1609, 1)]) (.cons p2 (.cons p3 (.cons p1609 .nil))) (by decide +kernel)
private theorem p9401629337 : Nat.Prime 9401629337 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (11, 2), (503, 1), (19309, 1)]) (.cons p2 (.cons p11 (.cons p503 (.cons p19309 .nil)))) (by decide +kernel)
private theorem p968641 : Nat.Prime 968641 :=
  certified_prime (a:=19) (f:=[(2, 6), (3, 1), (5, 1), (1009, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1009 .nil)))) (by decide +kernel)
private theorem p9401629547 : Nat.Prime 9401629547 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (23, 1), (211, 1), (968641, 1)]) (.cons p2 (.cons p23 (.cons p211 (.cons p968641 .nil)))) (by decide +kernel)
private theorem row24239 : Covered 24239 24240 :=
  one (certified_pair (j:=24239) (d:=105) p9401629337 p9401629547 (by decide +kernel))
private theorem p13063 : Nat.Prime 13063 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (311, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p311 .nil)))) (by decide +kernel)
private theorem p52253 : Nat.Prime 52253 :=
  certified_prime (a:=2) (f:=[(2, 2), (13063, 1)]) (.cons p2 (.cons p13063 .nil)) (by decide +kernel)
private theorem p9402404821 : Nat.Prime 9402404821 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (2999, 1), (52253, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2999 (.cons p52253 .nil))))) (by decide +kernel)
private theorem p10377931 : Nat.Prime 10377931 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (53, 1), (61, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p53 (.cons p61 (.cons p107 .nil)))))) (by decide +kernel)
private theorem p9402405487 : Nat.Prime 9402405487 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (151, 1), (10377931, 1)]) (.cons p2 (.cons p3 (.cons p151 (.cons p10377931 .nil)))) (by decide +kernel)
private theorem row24240 : Covered 24240 24241 :=
  one (certified_pair (j:=24240) (d:=333) p9402404821 p9402405487 (by decide +kernel))
private theorem p59981 : Nat.Prime 59981 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (2999, 1)]) (.cons p2 (.cons p5 (.cons p2999 .nil))) (by decide +kernel)
private theorem p119963 : Nat.Prime 119963 :=
  certified_prime (a:=2) (f:=[(2, 1), (59981, 1)]) (.cons p2 (.cons p59981 .nil)) (by decide +kernel)
private theorem p51104239 : Nat.Prime 51104239 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (71, 1), (119963, 1)]) (.cons p2 (.cons p3 (.cons p71 (.cons p119963 .nil)))) (by decide +kernel)
private theorem p9403179977 : Nat.Prime 9403179977 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (23, 1), (51104239, 1)]) (.cons p2 (.cons p23 (.cons p51104239 .nil))) (by decide +kernel)
private theorem p3559 : Nat.Prime 3559 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (593, 1)]) (.cons p2 (.cons p3 (.cons p593 .nil))) (by decide +kernel)
private theorem p64063 : Nat.Prime 64063 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (3559, 1)]) (.cons p2 (.cons p3 (.cons p3559 .nil))) (by decide +kernel)
private theorem p640631 : Nat.Prime 640631 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (64063, 1)]) (.cons p2 (.cons p5 (.cons p64063 .nil))) (by decide +kernel)
private theorem p9403181819 : Nat.Prime 9403181819 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (41, 1), (179, 1), (640631, 1)]) (.cons p2 (.cons p41 (.cons p179 (.cons p640631 .nil)))) (by decide +kernel)
private theorem row24241 : Covered 24241 24242 :=
  one (certified_pair (j:=24241) (d:=921) p9403179977 p9403181819 (by decide +kernel))
private theorem p14419 : Nat.Prime 14419 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 4), (89, 1)]) (.cons p2 (.cons p3 (.cons p89 .nil))) (by decide +kernel)
private theorem p9403956449 : Nat.Prime 9403956449 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (89, 1), (229, 1), (14419, 1)]) (.cons p2 (.cons p89 (.cons p229 (.cons p14419 .nil)))) (by decide +kernel)
private theorem p2203 : Nat.Prime 2203 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (367, 1)]) (.cons p2 (.cons p3 (.cons p367 .nil))) (by decide +kernel)
private theorem p13219 : Nat.Prime 13219 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (2203, 1)]) (.cons p2 (.cons p3 (.cons p2203 .nil))) (by decide +kernel)
private theorem p713827 : Nat.Prime 713827 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (13219, 1)]) (.cons p2 (.cons p3 (.cons p13219 .nil))) (by decide +kernel)
private theorem p9403956899 : Nat.Prime 9403956899 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (7, 1), (941, 1), (713827, 1)]) (.cons p2 (.cons p7 (.cons p941 (.cons p713827 .nil)))) (by decide +kernel)
private theorem row24242 : Covered 24242 24243 :=
  one (certified_pair (j:=24242) (d:=225) p9403956449 p9403956899 (by decide +kernel))
private theorem p6781 : Nat.Prime 6781 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p113 .nil)))) (by decide +kernel)
private theorem p11785379 : Nat.Prime 11785379 :=
  certified_prime (a:=6) (f:=[(2, 1), (11, 1), (79, 1), (6781, 1)]) (.cons p2 (.cons p11 (.cons p79 (.cons p6781 .nil)))) (by decide +kernel)
private theorem p9404732443 : Nat.Prime 9404732443 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (19, 1), (11785379, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p11785379 .nil))))) (by decide +kernel)
private theorem p9404732521 : Nat.Prime 9404732521 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 3), (3, 2), (5, 1), (17, 1), (37, 1), (41, 1), (1013, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p37 (.cons p41 (.cons p1013 .nil))))))) (by decide +kernel)
private theorem row24243 : Covered 24243 24244 :=
  one (certified_pair (j:=24243) (d:=39) p9404732443 p9404732521 (by decide +kernel))
private theorem p111997 : Nat.Prime 111997 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (17, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p61 .nil)))) (by decide +kernel)
private theorem p9405508061 : Nat.Prime 9405508061 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (13, 1), (17, 1), (19, 1), (111997, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p17 (.cons p19 (.cons p111997 .nil)))))) (by decide +kernel)
private theorem p1373 : Nat.Prime 1373 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 3)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p35311 : Nat.Prime 35311 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p107 .nil))))) (by decide +kernel)
private theorem p9405508583 : Nat.Prime 9405508583 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (97, 1), (1373, 1), (35311, 1)]) (.cons p2 (.cons p97 (.cons p1373 (.cons p35311 .nil)))) (by decide +kernel)
private theorem row24244 : Covered 24244 24245 :=
  one (certified_pair (j:=24244) (d:=261) p9405508061 p9405508583 (by decide +kernel))
private theorem p1619 : Nat.Prime 1619 :=
  certified_prime (a:=2) (f:=[(2, 1), (809, 1)]) (.cons p2 (.cons p809 .nil)) (by decide +kernel)
private theorem p9406283147 : Nat.Prime 9406283147 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (13, 1), (19, 2), (619, 1), (1619, 1)]) (.cons p2 (.cons p13 (.cons p19 (.cons p619 (.cons p1619 .nil))))) (by decide +kernel)
private theorem p9406285241 : Nat.Prime 9406285241 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 1), (11, 1), (53, 1), (251, 1), (1607, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p53 (.cons p251 (.cons p1607 .nil)))))) (by decide +kernel)
private theorem row24245 : Covered 24245 24246 :=
  one (certified_pair (j:=24245) (d:=1047) p9406283147 p9406285241 (by decide +kernel))
private theorem p4884247 : Nat.Prime 4884247 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (151, 1), (599, 1)]) (.cons p2 (.cons p3 (.cons p151 (.cons p599 .nil)))) (by decide +kernel)
private theorem p9407059723 : Nat.Prime 9407059723 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 2), (107, 1), (4884247, 1)]) (.cons p2 (.cons p3 (.cons p107 (.cons p4884247 .nil)))) (by decide +kernel)
private theorem p5701 : Nat.Prime 5701 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 2), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p9407060473 : Nat.Prime 9407060473 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 3), (3, 1), (197, 1), (349, 1), (5701, 1)]) (.cons p2 (.cons p3 (.cons p197 (.cons p349 (.cons p5701 .nil))))) (by decide +kernel)
private theorem row24246 : Covered 24246 24247 :=
  one (certified_pair (j:=24246) (d:=375) p9407059723 p9407060473 (by decide +kernel))
private theorem p1931 : Nat.Prime 1931 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (193, 1)]) (.cons p2 (.cons p5 (.cons p193 .nil))) (by decide +kernel)
private theorem p2687953 : Nat.Prime 2687953 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (29, 1), (1931, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p1931 .nil)))) (by decide +kernel)
private theorem p188156711 : Nat.Prime 188156711 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (2687953, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p2687953 .nil)))) (by decide +kernel)
private theorem p9407835551 : Nat.Prime 9407835551 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 2), (188156711, 1)]) (.cons p2 (.cons p5 (.cons p188156711 .nil))) (by decide +kernel)
private theorem p991 : Nat.Prime 991 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p10739 : Nat.Prime 10739 :=
  certified_prime (a:=6) (f:=[(2, 1), (7, 1), (13, 1), (59, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p59 .nil)))) (by decide +kernel)
private theorem p9407836517 : Nat.Prime 9407836517 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (13, 1), (17, 1), (991, 1), (10739, 1)]) (.cons p2 (.cons p13 (.cons p17 (.cons p991 (.cons p10739 .nil))))) (by decide +kernel)
private theorem row24247 : Covered 24247 24248 :=
  one (certified_pair (j:=24247) (d:=483) p9407835551 p9407836517 (by decide +kernel))
private theorem p42766417 : Nat.Prime 42766417 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (7, 2), (11, 1), (19, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p19 (.cons p29 .nil)))))) (by decide +kernel)
private theorem p9408611741 : Nat.Prime 9408611741 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (42766417, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p42766417 .nil)))) (by decide +kernel)
private theorem p172673 : Nat.Prime 172673 :=
  certified_prime (a:=3) (f:=[(2, 7), (19, 1), (71, 1)]) (.cons p2 (.cons p19 (.cons p71 .nil))) (by decide +kernel)
private theorem p2417423 : Nat.Prime 2417423 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (172673, 1)]) (.cons p2 (.cons p7 (.cons p172673 .nil))) (by decide +kernel)
private theorem p4834847 : Nat.Prime 4834847 :=
  certified_prime (a:=5) (f:=[(2, 1), (2417423, 1)]) (.cons p2 (.cons p2417423 .nil)) (by decide +kernel)
private theorem p9408612263 : Nat.Prime 9408612263 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 1), (139, 1), (4834847, 1)]) (.cons p2 (.cons p7 (.cons p139 (.cons p4834847 .nil)))) (by decide +kernel)
private theorem row24248 : Covered 24248 24249 :=
  one (certified_pair (j:=24248) (d:=261) p9408611741 p9408612263 (by decide +kernel))
private theorem p4969 : Nat.Prime 4969 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 3), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p11689 : Nat.Prime 11689 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (487, 1)]) (.cons p2 (.cons p3 (.cons p487 .nil))) (by decide +kernel)
private theorem p9409387843 : Nat.Prime 9409387843 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 4), (4969, 1), (11689, 1)]) (.cons p2 (.cons p3 (.cons p4969 (.cons p11689 .nil)))) (by decide +kernel)
private theorem p35257 : Nat.Prime 35257 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (13, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p113 .nil)))) (by decide +kernel)
private theorem p9409388161 : Nat.Prime 9409388161 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 7), (3, 1), (5, 1), (139, 1), (35257, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p139 (.cons p35257 .nil))))) (by decide +kernel)
private theorem row24249 : Covered 24249 24250 :=
  one (certified_pair (j:=24249) (d:=159) p9409387843 p9409388161 (by decide +kernel))
private theorem p1306241 : Nat.Prime 1306241 :=
  certified_prime (a:=3) (f:=[(2, 7), (5, 1), (13, 1), (157, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p157 .nil)))) (by decide +kernel)
private theorem p2612483 : Nat.Prime 2612483 :=
  certified_prime (a:=2) (f:=[(2, 1), (1306241, 1)]) (.cons p2 (.cons p1306241 .nil)) (by decide +kernel)
private theorem p9410163767 : Nat.Prime 9410163767 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (1801, 1), (2612483, 1)]) (.cons p2 (.cons p1801 (.cons p2612483 .nil))) (by decide +kernel)
private theorem p2237 : Nat.Prime 2237 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (43, 1)]) (.cons p2 (.cons p13 (.cons p43 .nil))) (by decide +kernel)
private theorem p94101643 : Nat.Prime 94101643 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (19, 1), (41, 1), (2237, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p41 (.cons p2237 .nil))))) (by decide +kernel)
private theorem p9410164301 : Nat.Prime 9410164301 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 2), (94101643, 1)]) (.cons p2 (.cons p5 (.cons p94101643 .nil))) (by decide +kernel)
private theorem row24250 : Covered 24250 24251 :=
  one (certified_pair (j:=24250) (d:=267) p9410163767 p9410164301 (by decide +kernel))
private theorem p3917 : Nat.Prime 3917 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (89, 1)]) (.cons p2 (.cons p11 (.cons p89 .nil))) (by decide +kernel)
private theorem p31337 : Nat.Prime 31337 :=
  certified_prime (a:=3) (f:=[(2, 3), (3917, 1)]) (.cons p2 (.cons p3917 .nil)) (by decide +kernel)
private theorem p9410939819 : Nat.Prime 9410939819 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (19, 1), (1129, 1), (31337, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p1129 (.cons p31337 .nil))))) (by decide +kernel)
private theorem p2753 : Nat.Prime 2753 :=
  certified_prime (a:=3) (f:=[(2, 6), (43, 1)]) (.cons p2 (.cons p43 .nil)) (by decide +kernel)
private theorem p16519 : Nat.Prime 16519 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (2753, 1)]) (.cons p2 (.cons p3 (.cons p2753 .nil))) (by decide +kernel)
private theorem p9410940377 : Nat.Prime 9410940377 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 3), (17, 1), (59, 1), (71, 1), (16519, 1)]) (.cons p2 (.cons p17 (.cons p59 (.cons p71 (.cons p16519 .nil))))) (by decide +kernel)
private theorem row24251 : Covered 24251 24252 :=
  one (certified_pair (j:=24251) (d:=279) p9410939819 p9410940377 (by decide +kernel))
private theorem p9411716161 : Nat.Prime 9411716161 :=
  certified_prime_with_fuel (fuel:=34) (a:=19) (f:=[(2, 6), (3, 3), (5, 1), (7, 2), (11, 1), (43, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p43 (.cons p47 .nil))))))) (by decide +kernel)
private theorem p9411716227 : Nat.Prime 9411716227 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (59, 1), (743, 1), (3253, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p59 (.cons p743 (.cons p3253 .nil)))))) (by decide +kernel)
private theorem row24252 : Covered 24252 24253 :=
  one (certified_pair (j:=24252) (d:=33) p9411716161 p9411716227 (by decide +kernel))
private theorem p1571 : Nat.Prime 1571 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (157, 1)]) (.cons p2 (.cons p5 (.cons p157 .nil))) (by decide +kernel)
private theorem p3245687 : Nat.Prime 3245687 :=
  certified_prime (a:=5) (f:=[(2, 1), (1033, 1), (1571, 1)]) (.cons p2 (.cons p1033 (.cons p1571 .nil))) (by decide +kernel)
private theorem p9412492301 : Nat.Prime 9412492301 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 2), (29, 1), (3245687, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p3245687 .nil)))) (by decide +kernel)
private theorem p4027 : Nat.Prime 4027 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p61 .nil)))) (by decide +kernel)
private theorem p17707 : Nat.Prime 17707 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (227, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p227 .nil)))) (by decide +kernel)
private theorem p106243 : Nat.Prime 106243 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17707, 1)]) (.cons p2 (.cons p3 (.cons p17707 .nil))) (by decide +kernel)
private theorem p9412492343 : Nat.Prime 9412492343 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (11, 1), (4027, 1), (106243, 1)]) (.cons p2 (.cons p11 (.cons p4027 (.cons p106243 .nil)))) (by decide +kernel)
private theorem row24253 : Covered 24253 24254 :=
  one (certified_pair (j:=24253) (d:=21) p9412492301 p9412492343 (by decide +kernel))
private theorem p1733 : Nat.Prime 1733 :=
  certified_prime (a:=2) (f:=[(2, 2), (433, 1)]) (.cons p2 (.cons p433 .nil)) (by decide +kernel)
private theorem p34354993 : Nat.Prime 34354993 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (7, 1), (59, 1), (1733, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p59 (.cons p1733 .nil))))) (by decide +kernel)
private theorem p9413268083 : Nat.Prime 9413268083 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (137, 1), (34354993, 1)]) (.cons p2 (.cons p137 (.cons p34354993 .nil))) (by decide +kernel)
private theorem p2069 : Nat.Prime 2069 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (47, 1)]) (.cons p2 (.cons p11 (.cons p47 .nil))) (by decide +kernel)
private theorem p4139 : Nat.Prime 4139 :=
  certified_prime (a:=2) (f:=[(2, 1), (2069, 1)]) (.cons p2 (.cons p2069 .nil)) (by decide +kernel)
private theorem p49669 : Nat.Prime 49669 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (4139, 1)]) (.cons p2 (.cons p3 (.cons p4139 .nil))) (by decide +kernel)
private theorem p9413268881 : Nat.Prime 9413268881 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (5, 1), (23, 1), (103, 1), (49669, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p103 (.cons p49669 .nil))))) (by decide +kernel)
private theorem row24254 : Covered 24254 24255 :=
  one (certified_pair (j:=24254) (d:=399) p9413268083 p9413268881 (by decide +kernel))
private theorem p8111 : Nat.Prime 8111 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (811, 1)]) (.cons p2 (.cons p5 (.cons p811 .nil))) (by decide +kernel)
private theorem p16223 : Nat.Prime 16223 :=
  certified_prime (a:=5) (f:=[(2, 1), (8111, 1)]) (.cons p2 (.cons p8111 .nil)) (by decide +kernel)
private theorem p9414044671 : Nat.Prime 9414044671 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (23, 1), (29, 2), (16223, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p29 (.cons p16223 .nil)))))) (by decide +kernel)
private theorem p9414044677 : Nat.Prime 9414044677 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 2), (3, 2), (103, 2), (157, 2)]) (.cons p2 (.cons p3 (.cons p103 (.cons p157 .nil)))) (by decide +kernel)
private theorem row24255 : Covered 24255 24256 :=
  one (certified_pair (j:=24255) (d:=3) p9414044671 p9414044677 (by decide +kernel))
private theorem p4721 : Nat.Prime 4721 :=
  certified_prime (a:=6) (f:=[(2, 4), (5, 1), (59, 1)]) (.cons p2 (.cons p5 (.cons p59 .nil))) (by decide +kernel)
private theorem p717593 : Nat.Prime 717593 :=
  certified_prime (a:=3) (f:=[(2, 3), (19, 1), (4721, 1)]) (.cons p2 (.cons p19 (.cons p4721 .nil))) (by decide +kernel)
private theorem p14351861 : Nat.Prime 14351861 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (717593, 1)]) (.cons p2 (.cons p5 (.cons p717593 .nil))) (by decide +kernel)
private theorem p9414820817 : Nat.Prime 9414820817 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (41, 1), (14351861, 1)]) (.cons p2 (.cons p41 (.cons p14351861 .nil))) (by decide +kernel)
private theorem p1627 : Nat.Prime 1627 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (271, 1)]) (.cons p2 (.cons p3 (.cons p271 .nil))) (by decide +kernel)
private theorem p2893307 : Nat.Prime 2893307 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (257, 1), (433, 1)]) (.cons p2 (.cons p13 (.cons p257 (.cons p433 .nil)))) (by decide +kernel)
private theorem p9414820979 : Nat.Prime 9414820979 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (1627, 1), (2893307, 1)]) (.cons p2 (.cons p1627 (.cons p2893307 .nil))) (by decide +kernel)
private theorem row24256 : Covered 24256 24257 :=
  one (certified_pair (j:=24256) (d:=81) p9414820817 p9414820979 (by decide +kernel))
private theorem p134508529 : Nat.Prime 134508529 :=
  certified_prime (a:=17) (f:=[(2, 4), (3, 2), (7, 2), (11, 1), (1733, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p1733 .nil))))) (by decide +kernel)
private theorem p9415597031 : Nat.Prime 9415597031 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (134508529, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p134508529 .nil)))) (by decide +kernel)
private theorem p3907 : Nat.Prime 3907 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 .nil)))) (by decide +kernel)
private theorem p15629 : Nat.Prime 15629 :=
  certified_prime (a:=2) (f:=[(2, 2), (3907, 1)]) (.cons p2 (.cons p3907 .nil)) (by decide +kernel)
private theorem p150611 : Nat.Prime 150611 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (15061, 1)]) (.cons p2 (.cons p5 (.cons p15061 .nil))) (by decide +kernel)
private theorem p9415597277 : Nat.Prime 9415597277 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (15629, 1), (150611, 1)]) (.cons p2 (.cons p15629 (.cons p150611 .nil))) (by decide +kernel)
private theorem row24257 : Covered 24257 24258 :=
  one (certified_pair (j:=24257) (d:=123) p9415597031 p9415597277 (by decide +kernel))
private theorem p111653 : Nat.Prime 111653 :=
  certified_prime (a:=2) (f:=[(2, 2), (103, 1), (271, 1)]) (.cons p2 (.cons p103 (.cons p271 .nil))) (by decide +kernel)
private theorem p1563143 : Nat.Prime 1563143 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (111653, 1)]) (.cons p2 (.cons p7 (.cons p111653 .nil))) (by decide +kernel)
private theorem p9416373433 : Nat.Prime 9416373433 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (3, 1), (251, 1), (1563143, 1)]) (.cons p2 (.cons p3 (.cons p251 (.cons p1563143 .nil)))) (by decide +kernel)
private theorem p9416373451 : Nat.Prime 9416373451 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (5, 2), (11, 1), (59, 1), (197, 1), (491, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p59 (.cons p197 (.cons p491 .nil))))))) (by decide +kernel)
private theorem row24258 : Covered 24258 24259 :=
  one (certified_pair (j:=24258) (d:=9) p9416373433 p9416373451 (by decide +kernel))
private theorem p3467 : Nat.Prime 3467 :=
  certified_prime (a:=2) (f:=[(2, 1), (1733, 1)]) (.cons p2 (.cons p1733 .nil)) (by decide +kernel)
private theorem p14311777 : Nat.Prime 14311777 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (43, 1), (3467, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p3467 .nil)))) (by decide +kernel)
private theorem p9417149267 : Nat.Prime 9417149267 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (47, 1), (14311777, 1)]) (.cons p2 (.cons p7 (.cons p47 (.cons p14311777 .nil)))) (by decide +kernel)
private theorem p1399 : Nat.Prime 1399 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 1), (233, 1)]) (.cons p2 (.cons p3 (.cons p233 .nil))) (by decide +kernel)
private theorem p9417150257 : Nat.Prime 9417150257 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (257, 1), (1399, 1), (1637, 1)]) (.cons p2 (.cons p257 (.cons p1399 (.cons p1637 .nil)))) (by decide +kernel)
private theorem row24259 : Covered 24259 24260 :=
  one (certified_pair (j:=24259) (d:=495) p9417149267 p9417150257 (by decide +kernel))
private theorem p509 : Nat.Prime 509 :=
  certified_prime (a:=2) (f:=[(2, 2), (127, 1)]) (.cons p2 (.cons p127 .nil)) (by decide +kernel)
private theorem p4073 : Nat.Prime 4073 :=
  certified_prime (a:=3) (f:=[(2, 3), (509, 1)]) (.cons p2 (.cons p509 .nil)) (by decide +kernel)
private theorem p9417924587 : Nat.Prime 9417924587 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (23, 1), (43, 1), (167, 1), (4073, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p43 (.cons p167 (.cons p4073 .nil)))))) (by decide +kernel)
private theorem p16427 : Nat.Prime 16427 :=
  certified_prime (a:=2) (f:=[(2, 1), (43, 1), (191, 1)]) (.cons p2 (.cons p43 (.cons p191 .nil))) (by decide +kernel)
private theorem p9417927641 : Nat.Prime 9417927641 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 1), (11, 1), (1303, 1), (16427, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p1303 (.cons p16427 .nil))))) (by decide +kernel)
private theorem row24260 : Covered 24260 24261 :=
  one (certified_pair (j:=24260) (d:=1527) p9417924587 p9417927641 (by decide +kernel))
private theorem p111143 : Nat.Prime 111143 :=
  certified_prime (a:=5) (f:=[(2, 1), (61, 1), (911, 1)]) (.cons p2 (.cons p61 (.cons p911 .nil))) (by decide +kernel)
private theorem p9418702393 : Nat.Prime 9418702393 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (3, 2), (11, 1), (107, 1), (111143, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p107 (.cons p111143 .nil))))) (by decide +kernel)
private theorem p1019 : Nat.Prime 1019 :=
  certified_prime (a:=2) (f:=[(2, 1), (509, 1)]) (.cons p2 (.cons p509 .nil)) (by decide +kernel)
private theorem p24847 : Nat.Prime 24847 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (41, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p101 .nil)))) (by decide +kernel)
private theorem p1569783767 : Nat.Prime 1569783767 :=
  certified_prime (a:=5) (f:=[(2, 1), (31, 1), (1019, 1), (24847, 1)]) (.cons p2 (.cons p31 (.cons p1019 (.cons p24847 .nil)))) (by decide +kernel)
private theorem p9418702603 : Nat.Prime 9418702603 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (1569783767, 1)]) (.cons p2 (.cons p3 (.cons p1569783767 .nil))) (by decide +kernel)
private theorem row24261 : Covered 24261 24262 :=
  one (certified_pair (j:=24261) (d:=105) p9418702393 p9418702603 (by decide +kernel))
private theorem p23957 : Nat.Prime 23957 :=
  certified_prime (a:=2) (f:=[(2, 2), (53, 1), (113, 1)]) (.cons p2 (.cons p53 (.cons p113 .nil))) (by decide +kernel)
private theorem p143743 : Nat.Prime 143743 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (23957, 1)]) (.cons p2 (.cons p3 (.cons p23957 .nil))) (by decide +kernel)
private theorem p9419478791 : Nat.Prime 9419478791 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (6553, 1), (143743, 1)]) (.cons p2 (.cons p5 (.cons p6553 (.cons p143743 .nil)))) (by decide +kernel)
private theorem p827 : Nat.Prime 827 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (59, 1)]) (.cons p2 (.cons p7 (.cons p59 .nil))) (by decide +kernel)
private theorem p115781 : Nat.Prime 115781 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (7, 1), (827, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p827 .nil)))) (by decide +kernel)
private theorem p9419479037 : Nat.Prime 9419479037 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (11, 1), (43, 2), (115781, 1)]) (.cons p2 (.cons p11 (.cons p43 (.cons p115781 .nil)))) (by decide +kernel)
private theorem row24262 : Covered 24262 24263 :=
  one (certified_pair (j:=24262) (d:=123) p9419478791 p9419479037 (by decide +kernel))
private theorem p33885809 : Nat.Prime 33885809 :=
  certified_prime (a:=3) (f:=[(2, 4), (11, 2), (23, 1), (761, 1)]) (.cons p2 (.cons p11 (.cons p23 (.cons p761 .nil)))) (by decide +kernel)
private theorem p9420254903 : Nat.Prime 9420254903 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (139, 1), (33885809, 1)]) (.cons p2 (.cons p139 (.cons p33885809 .nil))) (by decide +kernel)
private theorem p2393 : Nat.Prime 2393 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (23, 1)]) (.cons p2 (.cons p13 (.cons p23 .nil))) (by decide +kernel)
private theorem p4787 : Nat.Prime 4787 :=
  certified_prime (a:=2) (f:=[(2, 1), (2393, 1)]) (.cons p2 (.cons p2393 .nil)) (by decide +kernel)
private theorem p660607 : Nat.Prime 660607 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (23, 1), (4787, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p4787 .nil)))) (by decide +kernel)
private theorem p9420255821 : Nat.Prime 9420255821 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (23, 1), (31, 1), (660607, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p31 (.cons p660607 .nil))))) (by decide +kernel)
private theorem row24263 : Covered 24263 24264 :=
  one (certified_pair (j:=24263) (d:=459) p9420254903 p9420255821 (by decide +kernel))
private theorem p4987 : Nat.Prime 4987 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (277, 1)]) (.cons p2 (.cons p3 (.cons p277 .nil))) (by decide +kernel)
private theorem p9421031467 : Nat.Prime 9421031467 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (3, 2), (7, 1), (11, 1), (29, 1), (47, 1), (4987, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p29 (.cons p47 (.cons p4987 .nil))))))) (by decide +kernel)
private theorem p20149 : Nat.Prime 20149 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (23, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p73 .nil)))) (by decide +kernel)
private theorem p2055199 : Nat.Prime 2055199 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (20149, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p20149 .nil)))) (by decide +kernel)
private theorem p9421032217 : Nat.Prime 9421032217 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (3, 1), (191, 1), (2055199, 1)]) (.cons p2 (.cons p3 (.cons p191 (.cons p2055199 .nil)))) (by decide +kernel)
private theorem row24264 : Covered 24264 24265 :=
  one (certified_pair (j:=24264) (d:=375) p9421031467 p9421032217 (by decide +kernel))
private theorem p11117 : Nat.Prime 11117 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (397, 1)]) (.cons p2 (.cons p7 (.cons p397 .nil))) (by decide +kernel)
private theorem p88937 : Nat.Prime 88937 :=
  certified_prime (a:=3) (f:=[(2, 3), (11117, 1)]) (.cons p2 (.cons p11117 .nil)) (by decide +kernel)
private theorem p9421807907 : Nat.Prime 9421807907 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 2), (23, 1), (47, 1), (88937, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p47 (.cons p88937 .nil))))) (by decide +kernel)
private theorem p11777261 : Nat.Prime 11777261 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (17, 1), (47, 1), (67, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p17 (.cons p47 (.cons p67 .nil)))))) (by decide +kernel)
private theorem p9421808801 : Nat.Prime 9421808801 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 5), (5, 2), (11777261, 1)]) (.cons p2 (.cons p5 (.cons p11777261 .nil))) (by decide +kernel)
private theorem row24265 : Covered 24265 24266 :=
  one (certified_pair (j:=24265) (d:=447) p9421807907 p9421808801 (by decide +kernel))
private theorem p1201 : Nat.Prime 1201 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p10433 : Nat.Prime 10433 :=
  certified_prime (a:=3) (f:=[(2, 6), (163, 1)]) (.cons p2 (.cons p163 .nil)) (by decide +kernel)
private theorem p9422584817 : Nat.Prime 9422584817 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (47, 1), (1201, 1), (10433, 1)]) (.cons p2 (.cons p47 (.cons p1201 (.cons p10433 .nil)))) (by decide +kernel)
private theorem p489943 : Nat.Prime 489943 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 3), (43, 1), (211, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p211 .nil)))) (by decide +kernel)
private theorem p7839089 : Nat.Prime 7839089 :=
  certified_prime (a:=3) (f:=[(2, 4), (489943, 1)]) (.cons p2 (.cons p489943 .nil)) (by decide +kernel)
private theorem p9422584979 : Nat.Prime 9422584979 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (601, 1), (7839089, 1)]) (.cons p2 (.cons p601 (.cons p7839089 .nil))) (by decide +kernel)
private theorem row24266 : Covered 24266 24267 :=
  one (certified_pair (j:=24266) (d:=81) p9422584817 p9422584979 (by decide +kernel))
private theorem p8089 : Nat.Prime 8089 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 1), (337, 1)]) (.cons p2 (.cons p3 (.cons p337 .nil))) (by decide +kernel)
private theorem p1570560241 : Nat.Prime 1570560241 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 1), (809, 1), (8089, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p809 (.cons p8089 .nil))))) (by decide +kernel)
private theorem p9423361447 : Nat.Prime 9423361447 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (1570560241, 1)]) (.cons p2 (.cons p3 (.cons p1570560241 .nil))) (by decide +kernel)
private theorem p9423361501 : Nat.Prime 9423361501 :=
  certified_prime_with_fuel (fuel:=34) (a:=14) (f:=[(2, 2), (3, 1), (5, 3), (7, 2), (29, 1), (4421, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p29 (.cons p4421 .nil)))))) (by decide +kernel)
private theorem row24267 : Covered 24267 24268 :=
  one (certified_pair (j:=24267) (d:=27) p9423361447 p9423361501 (by decide +kernel))
private theorem p1889 : Nat.Prime 1889 :=
  certified_prime (a:=3) (f:=[(2, 5), (59, 1)]) (.cons p2 (.cons p59 .nil)) (by decide +kernel)
private theorem p4712068943 : Nat.Prime 4712068943 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (17, 1), (47, 1), (223, 1), (1889, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p47 (.cons p223 (.cons p1889 .nil)))))) (by decide +kernel)
private theorem p9424137887 : Nat.Prime 9424137887 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (4712068943, 1)]) (.cons p2 (.cons p4712068943 .nil)) (by decide +kernel)
private theorem p26423 : Nat.Prime 26423 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (1201, 1)]) (.cons p2 (.cons p11 (.cons p1201 .nil))) (by decide +kernel)
private theorem p1743919 : Nat.Prime 1743919 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (26423, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p26423 .nil)))) (by decide +kernel)
private theorem p9424138277 : Nat.Prime 9424138277 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (193, 1), (1743919, 1)]) (.cons p2 (.cons p7 (.cons p193 (.cons p1743919 .nil)))) (by decide +kernel)
private theorem row24268 : Covered 24268 24269 :=
  one (certified_pair (j:=24268) (d:=195) p9424137887 p9424138277 (by decide +kernel))
private theorem p2235511 : Nat.Prime 2235511 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 2), (5, 1), (59, 1), (421, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p59 (.cons p421 .nil))))) (by decide +kernel)
private theorem p9424914377 : Nat.Prime 9424914377 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (17, 1), (31, 1), (2235511, 1)]) (.cons p2 (.cons p17 (.cons p31 (.cons p2235511 .nil)))) (by decide +kernel)
private theorem p9473 : Nat.Prime 9473 :=
  certified_prime (a:=3) (f:=[(2, 8), (37, 1)]) (.cons p2 (.cons p37 .nil)) (by decide +kernel)
private theorem p35533 : Nat.Prime 35533 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (7, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p47 .nil)))) (by decide +kernel)
private theorem p673208219 : Nat.Prime 673208219 :=
  certified_prime (a:=2) (f:=[(2, 1), (9473, 1), (35533, 1)]) (.cons p2 (.cons p9473 (.cons p35533 .nil))) (by decide +kernel)
private theorem p9424915067 : Nat.Prime 9424915067 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 1), (673208219, 1)]) (.cons p2 (.cons p7 (.cons p673208219 .nil))) (by decide +kernel)
private theorem row24269 : Covered 24269 24270 :=
  one (certified_pair (j:=24269) (d:=345) p9424914377 p9424915067 (by decide +kernel))
private theorem p13267 : Nat.Prime 13267 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (11, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p67 .nil)))) (by decide +kernel)
private theorem p53069 : Nat.Prime 53069 :=
  certified_prime (a:=2) (f:=[(2, 2), (13267, 1)]) (.cons p2 (.cons p13267 .nil)) (by decide +kernel)
private theorem p9425691229 : Nat.Prime 9425691229 :=
  certified_prime_with_fuel (fuel:=34) (a:=29) (f:=[(2, 2), (3, 1), (19, 2), (41, 1), (53069, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p41 (.cons p53069 .nil))))) (by decide +kernel)
private theorem p2657 : Nat.Prime 2657 :=
  certified_prime (a:=3) (f:=[(2, 5), (83, 1)]) (.cons p2 (.cons p83 .nil)) (by decide +kernel)
private theorem p10949 : Nat.Prime 10949 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (17, 1), (23, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p23 .nil)))) (by decide +kernel)
private theorem p197083 : Nat.Prime 197083 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (10949, 1)]) (.cons p2 (.cons p3 (.cons p10949 .nil))) (by decide +kernel)
private theorem p9425691559 : Nat.Prime 9425691559 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (2657, 1), (197083, 1)]) (.cons p2 (.cons p3 (.cons p2657 (.cons p197083 .nil)))) (by decide +kernel)
private theorem row24270 : Covered 24270 24271 :=
  one (certified_pair (j:=24270) (d:=165) p9425691229 p9425691559 (by decide +kernel))
private theorem p84164893 : Nat.Prime 84164893 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (17, 2), (3467, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p3467 .nil))))) (by decide +kernel)
private theorem p9426468017 : Nat.Prime 9426468017 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (7, 1), (84164893, 1)]) (.cons p2 (.cons p7 (.cons p84164893 .nil))) (by decide +kernel)
private theorem p1455151 : Nat.Prime 1455151 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 2), (89, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p89 (.cons p109 .nil))))) (by decide +kernel)
private theorem p9426468179 : Nat.Prime 9426468179 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (41, 1), (79, 1), (1455151, 1)]) (.cons p2 (.cons p41 (.cons p79 (.cons p1455151 .nil)))) (by decide +kernel)
private theorem row24271 : Covered 24271 24272 :=
  one (certified_pair (j:=24271) (d:=81) p9426468017 p9426468179 (by decide +kernel))
private theorem p7681 : Nat.Prime 7681 :=
  certified_prime (a:=17) (f:=[(2, 9), (3, 1), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p613673 : Nat.Prime 613673 :=
  certified_prime (a:=3) (f:=[(2, 3), (79, 1), (971, 1)]) (.cons p2 (.cons p79 (.cons p971 .nil))) (by decide +kernel)
private theorem p9427244627 : Nat.Prime 9427244627 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7681, 1), (613673, 1)]) (.cons p2 (.cons p7681 (.cons p613673 .nil))) (by decide +kernel)
private theorem p179089 : Nat.Prime 179089 :=
  certified_prime (a:=17) (f:=[(2, 4), (3, 1), (7, 1), (13, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p41 .nil))))) (by decide +kernel)
private theorem p117840563 : Nat.Prime 117840563 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (47, 1), (179089, 1)]) (.cons p2 (.cons p7 (.cons p47 (.cons p179089 .nil)))) (by decide +kernel)
private theorem p9427245041 : Nat.Prime 9427245041 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (5, 1), (117840563, 1)]) (.cons p2 (.cons p5 (.cons p117840563 .nil))) (by decide +kernel)
private theorem row24272 : Covered 24272 24273 :=
  one (certified_pair (j:=24272) (d:=207) p9427244627 p9427245041 (by decide +kernel))
private theorem p7841 : Nat.Prime 7841 :=
  certified_prime (a:=12) (f:=[(2, 5), (5, 1), (7, 2)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p5237789 : Nat.Prime 5237789 :=
  certified_prime (a:=2) (f:=[(2, 2), (167, 1), (7841, 1)]) (.cons p2 (.cons p167 (.cons p7841 .nil))) (by decide +kernel)
private theorem p10475579 : Nat.Prime 10475579 :=
  certified_prime (a:=2) (f:=[(2, 1), (5237789, 1)]) (.cons p2 (.cons p5237789 .nil)) (by decide +kernel)
private theorem p9428021101 : Nat.Prime 9428021101 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 2), (5, 2), (10475579, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p10475579 .nil)))) (by decide +kernel)
private theorem p372443 : Nat.Prime 372443 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (37, 1), (719, 1)]) (.cons p2 (.cons p7 (.cons p37 (.cons p719 .nil)))) (by decide +kernel)
private theorem p9428022103 : Nat.Prime 9428022103 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (4219, 1), (372443, 1)]) (.cons p2 (.cons p3 (.cons p4219 (.cons p372443 .nil)))) (by decide +kernel)
private theorem row24273 : Covered 24273 24274 :=
  one (certified_pair (j:=24273) (d:=501) p9428021101 p9428022103 (by decide +kernel))
private theorem p709 : Nat.Prime 709 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p59 .nil))) (by decide +kernel)
private theorem p2837 : Nat.Prime 2837 :=
  certified_prime (a:=2) (f:=[(2, 2), (709, 1)]) (.cons p2 (.cons p709 .nil)) (by decide +kernel)
private theorem p9428797871 : Nat.Prime 9428797871 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (5, 1), (31, 1), (71, 1), (151, 1), (2837, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p71 (.cons p151 (.cons p2837 .nil)))))) (by decide +kernel)
private theorem p222713 : Nat.Prime 222713 :=
  certified_prime (a:=5) (f:=[(2, 3), (7, 1), (41, 1), (97, 1)]) (.cons p2 (.cons p7 (.cons p41 (.cons p97 .nil)))) (by decide +kernel)
private theorem p445427 : Nat.Prime 445427 :=
  certified_prime (a:=2) (f:=[(2, 1), (222713, 1)]) (.cons p2 (.cons p222713 .nil)) (by decide +kernel)
private theorem p48106117 : Nat.Prime 48106117 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 3), (445427, 1)]) (.cons p2 (.cons p3 (.cons p445427 .nil))) (by decide +kernel)
private theorem p9428798933 : Nat.Prime 9428798933 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 2), (48106117, 1)]) (.cons p2 (.cons p7 (.cons p48106117 .nil))) (by decide +kernel)
private theorem row24274 : Covered 24274 24275 :=
  one (certified_pair (j:=24274) (d:=531) p9428797871 p9428798933 (by decide +kernel))
private theorem p377183 : Nat.Prime 377183 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (89, 1), (163, 1)]) (.cons p2 (.cons p13 (.cons p89 (.cons p163 .nil)))) (by decide +kernel)
private theorem p471478751 : Nat.Prime 471478751 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 4), (377183, 1)]) (.cons p2 (.cons p5 (.cons p377183 .nil))) (by decide +kernel)
private theorem p9429575021 : Nat.Prime 9429575021 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (471478751, 1)]) (.cons p2 (.cons p5 (.cons p471478751 .nil))) (by decide +kernel)
private theorem p1693 : Nat.Prime 1693 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p1676071 : Nat.Prime 1676071 :=
  certified_prime (a:=17) (f:=[(2, 1), (3, 2), (5, 1), (11, 1), (1693, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p1693 .nil))))) (by decide +kernel)
private theorem p9429575447 : Nat.Prime 9429575447 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (29, 1), (97, 1), (1676071, 1)]) (.cons p2 (.cons p29 (.cons p97 (.cons p1676071 .nil)))) (by decide +kernel)
private theorem row24275 : Covered 24275 24276 :=
  one (certified_pair (j:=24275) (d:=213) p9429575021 p9429575447 (by decide +kernel))
private theorem p8635853 : Nat.Prime 8635853 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (109, 1), (683, 1)]) (.cons p2 (.cons p29 (.cons p109 (.cons p683 .nil)))) (by decide +kernel)
private theorem p9430351477 : Nat.Prime 9430351477 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (13, 1), (8635853, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p8635853 .nil))))) (by decide +kernel)
private theorem p1190701 : Nat.Prime 1190701 :=
  certified_prime (a:=11) (f:=[(2, 2), (3, 5), (5, 2), (7, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p11907011 : Nat.Prime 11907011 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (1190701, 1)]) (.cons p2 (.cons p5 (.cons p1190701 .nil))) (by decide +kernel)
private theorem p1571725453 : Nat.Prime 1571725453 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (11907011, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p11907011 .nil)))) (by decide +kernel)
private theorem p9430352719 : Nat.Prime 9430352719 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (3, 1), (1571725453, 1)]) (.cons p2 (.cons p3 (.cons p1571725453 .nil))) (by decide +kernel)
private theorem row24276 : Covered 24276 24277 :=
  one (certified_pair (j:=24276) (d:=621) p9430351477 p9430352719 (by decide +kernel))
private theorem p34147 : Nat.Prime 34147 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (271, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p271 .nil)))) (by decide +kernel)
private theorem p196481839 : Nat.Prime 196481839 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (7, 1), (137, 1), (34147, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p137 (.cons p34147 .nil))))) (by decide +kernel)
private theorem p2357782069 : Nat.Prime 2357782069 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (196481839, 1)]) (.cons p2 (.cons p3 (.cons p196481839 .nil))) (by decide +kernel)
private theorem p9431128277 : Nat.Prime 9431128277 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (2357782069, 1)]) (.cons p2 (.cons p2357782069 .nil)) (by decide +kernel)
private theorem p12479 : Nat.Prime 12479 :=
  certified_prime (a:=23) (f:=[(2, 1), (17, 1), (367, 1)]) (.cons p2 (.cons p17 (.cons p367 .nil))) (by decide +kernel)
private theorem p14076313 : Nat.Prime 14076313 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (47, 1), (12479, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p12479 .nil)))) (by decide +kernel)
private theorem p9431129711 : Nat.Prime 9431129711 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (5, 1), (67, 1), (14076313, 1)]) (.cons p2 (.cons p5 (.cons p67 (.cons p14076313 .nil)))) (by decide +kernel)
private theorem row24277 : Covered 24277 24278 :=
  one (certified_pair (j:=24277) (d:=717) p9431128277 p9431129711 (by decide +kernel))
private theorem p5171 : Nat.Prime 5171 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (47, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p47 .nil)))) (by decide +kernel)
private theorem p10343 : Nat.Prime 10343 :=
  certified_prime (a:=5) (f:=[(2, 1), (5171, 1)]) (.cons p2 (.cons p5171 .nil)) (by decide +kernel)
private theorem p113989 : Nat.Prime 113989 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (23, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 (.cons p59 .nil))))) (by decide +kernel)
private theorem p9431905817 : Nat.Prime 9431905817 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (10343, 1), (113989, 1)]) (.cons p2 (.cons p10343 (.cons p113989 .nil))) (by decide +kernel)
private theorem p9431906027 : Nat.Prime 9431906027 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (59, 1), (83, 1), (461, 1), (2089, 1)]) (.cons p2 (.cons p59 (.cons p83 (.cons p461 (.cons p2089 .nil))))) (by decide +kernel)
private theorem row24278 : Covered 24278 24279 :=
  one (certified_pair (j:=24278) (d:=105) p9431905817 p9431906027 (by decide +kernel))
private theorem p661 : Nat.Prime 661 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p216217 : Nat.Prime 216217 :=
  certified_prime (a:=15) (f:=[(2, 3), (3, 3), (7, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p13 .nil))))) (by decide +kernel)
private theorem p9432682843 : Nat.Prime 9432682843 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (661, 1), (216217, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p661 (.cons p216217 .nil))))) (by decide +kernel)
private theorem p3181 : Nat.Prime 3181 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (5, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p53 .nil)))) (by decide +kernel)
private theorem p8237 : Nat.Prime 8237 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (71, 1)]) (.cons p2 (.cons p29 (.cons p71 .nil))) (by decide +kernel)
private theorem p9432682921 : Nat.Prime 9432682921 :=
  certified_prime_with_fuel (fuel:=34) (a:=23) (f:=[(2, 3), (3, 2), (5, 1), (3181, 1), (8237, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p3181 (.cons p8237 .nil))))) (by decide +kernel)
private theorem row24279 : Covered 24279 24280 :=
  one (certified_pair (j:=24279) (d:=39) p9432682843 p9432682921 (by decide +kernel))
private theorem p2068741 : Nat.Prime 2068741 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 4), (5, 1), (1277, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1277 .nil)))) (by decide +kernel)
private theorem p124124461 : Nat.Prime 124124461 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (2068741, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2068741 .nil)))) (by decide +kernel)
private theorem p9433459037 : Nat.Prime 9433459037 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (19, 1), (124124461, 1)]) (.cons p2 (.cons p19 (.cons p124124461 .nil))) (by decide +kernel)
private theorem p42979 : Nat.Prime 42979 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (19, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 (.cons p29 .nil))))) (by decide +kernel)
private theorem p9433460711 : Nat.Prime 9433460711 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (5, 1), (47, 1), (467, 1), (42979, 1)]) (.cons p2 (.cons p5 (.cons p47 (.cons p467 (.cons p42979 .nil))))) (by decide +kernel)
private theorem row24280 : Covered 24280 24281 :=
  one (certified_pair (j:=24280) (d:=837) p9433459037 p9433460711 (by decide +kernel))
private theorem p1999 : Nat.Prime 1999 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (37, 1)]) (.cons p2 (.cons p3 (.cons p37 .nil))) (by decide +kernel)
private theorem p17351 : Nat.Prime 17351 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 2), (347, 1)]) (.cons p2 (.cons p5 (.cons p347 .nil))) (by decide +kernel)
private theorem p1179869 : Nat.Prime 1179869 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (17351, 1)]) (.cons p2 (.cons p17 (.cons p17351 .nil))) (by decide +kernel)
private theorem p2359739 : Nat.Prime 2359739 :=
  certified_prime (a:=2) (f:=[(2, 1), (1179869, 1)]) (.cons p2 (.cons p1179869 .nil)) (by decide +kernel)
private theorem p9434236523 : Nat.Prime 9434236523 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (1999, 1), (2359739, 1)]) (.cons p2 (.cons p1999 (.cons p2359739 .nil))) (by decide +kernel)
private theorem p236993 : Nat.Prime 236993 :=
  certified_prime (a:=3) (f:=[(2, 6), (7, 1), (23, 2)]) (.cons p2 (.cons p7 (.cons p23 .nil))) (by decide +kernel)
private theorem p473987 : Nat.Prime 473987 :=
  certified_prime (a:=2) (f:=[(2, 1), (236993, 1)]) (.cons p2 (.cons p236993 .nil)) (by decide +kernel)
private theorem p589639829 : Nat.Prime 589639829 :=
  certified_prime (a:=2) (f:=[(2, 2), (311, 1), (473987, 1)]) (.cons p2 (.cons p311 (.cons p473987 .nil))) (by decide +kernel)
private theorem p1179279659 : Nat.Prime 1179279659 :=
  certified_prime (a:=2) (f:=[(2, 1), (589639829, 1)]) (.cons p2 (.cons p589639829 .nil)) (by decide +kernel)
private theorem p9434237273 : Nat.Prime 9434237273 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (1179279659, 1)]) (.cons p2 (.cons p1179279659 .nil)) (by decide +kernel)
private theorem row24281 : Covered 24281 24282 :=
  one (certified_pair (j:=24281) (d:=375) p9434236523 p9434237273 (by decide +kernel))
private theorem p23041 : Nat.Prime 23041 :=
  certified_prime (a:=11) (f:=[(2, 9), (3, 2), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p9435013009 : Nat.Prime 9435013009 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 4), (3, 1), (19, 1), (449, 1), (23041, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p449 (.cons p23041 .nil))))) (by decide +kernel)
private theorem p8017 : Nat.Prime 8017 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (167, 1)]) (.cons p2 (.cons p3 (.cons p167 .nil))) (by decide +kernel)
private theorem p1572502483 : Nat.Prime 1572502483 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (17, 1), (641, 1), (8017, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p641 (.cons p8017 .nil))))) (by decide +kernel)
private theorem p9435014899 : Nat.Prime 9435014899 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (1572502483, 1)]) (.cons p2 (.cons p3 (.cons p1572502483 .nil))) (by decide +kernel)
private theorem row24282 : Covered 24282 24283 :=
  one (certified_pair (j:=24282) (d:=945) p9435013009 p9435014899 (by decide +kernel))
private theorem p1429 : Nat.Prime 1429 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p34297 : Nat.Prime 34297 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (1429, 1)]) (.cons p2 (.cons p3 (.cons p1429 .nil))) (by decide +kernel)
private theorem p24831029 : Nat.Prime 24831029 :=
  certified_prime (a:=2) (f:=[(2, 2), (181, 1), (34297, 1)]) (.cons p2 (.cons p181 (.cons p34297 .nil))) (by decide +kernel)
private theorem p9435791021 : Nat.Prime 9435791021 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (19, 1), (24831029, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p24831029 .nil)))) (by decide +kernel)
private theorem p2897 : Nat.Prime 2897 :=
  certified_prime (a:=3) (f:=[(2, 4), (181, 1)]) (.cons p2 (.cons p181 .nil)) (by decide +kernel)
private theorem p52147 : Nat.Prime 52147 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (2897, 1)]) (.cons p2 (.cons p3 (.cons p2897 .nil))) (by decide +kernel)
private theorem p90473 : Nat.Prime 90473 :=
  certified_prime (a:=3) (f:=[(2, 3), (43, 1), (263, 1)]) (.cons p2 (.cons p43 (.cons p263 .nil))) (by decide +kernel)
private theorem p9435791063 : Nat.Prime 9435791063 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (52147, 1), (90473, 1)]) (.cons p2 (.cons p52147 (.cons p90473 .nil))) (by decide +kernel)
private theorem row24283 : Covered 24283 24284 :=
  one (certified_pair (j:=24283) (d:=21) p9435791021 p9435791063 (by decide +kernel))
private theorem p3469 : Nat.Prime 3469 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (17, 2)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p337020289 : Nat.Prime 337020289 :=
  certified_prime (a:=13) (f:=[(2, 7), (3, 1), (11, 1), (23, 1), (3469, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p23 (.cons p3469 .nil))))) (by decide +kernel)
private theorem p9436568093 : Nat.Prime 9436568093 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (337020289, 1)]) (.cons p2 (.cons p7 (.cons p337020289 .nil))) (by decide +kernel)
private theorem p2693 : Nat.Prime 2693 :=
  certified_prime (a:=2) (f:=[(2, 2), (673, 1)]) (.cons p2 (.cons p673 .nil)) (by decide +kernel)
private theorem p350411 : Nat.Prime 350411 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (67, 1), (523, 1)]) (.cons p2 (.cons p5 (.cons p67 (.cons p523 .nil)))) (by decide +kernel)
private theorem p9436568231 : Nat.Prime 9436568231 :=
  certified_prime_with_fuel (fuel:=34) (a:=19) (f:=[(2, 1), (5, 1), (2693, 1), (350411, 1)]) (.cons p2 (.cons p5 (.cons p2693 (.cons p350411 .nil)))) (by decide +kernel)
private theorem row24284 : Covered 24284 24285 :=
  one (certified_pair (j:=24284) (d:=69) p9436568093 p9436568231 (by decide +kernel))
private theorem p3539 : Nat.Prime 3539 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (61, 1)]) (.cons p2 (.cons p29 (.cons p61 .nil))) (by decide +kernel)
private theorem p9437345131 : Nat.Prime 9437345131 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (103, 1), (863, 1), (3539, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p103 (.cons p863 (.cons p3539 .nil)))))) (by decide +kernel)
private theorem p1680439 : Nat.Prime 1680439 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (47, 1), (59, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p59 (.cons p101 .nil))))) (by decide +kernel)
private theorem p131074243 : Nat.Prime 131074243 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (1680439, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p1680439 .nil)))) (by decide +kernel)
private theorem p9437345497 : Nat.Prime 9437345497 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 3), (3, 2), (131074243, 1)]) (.cons p2 (.cons p3 (.cons p131074243 .nil))) (by decide +kernel)
private theorem row24285 : Covered 24285 24286 :=
  one (certified_pair (j:=24285) (d:=183) p9437345131 p9437345497 (by decide +kernel))
private theorem p80651 : Nat.Prime 80651 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (1613, 1)]) (.cons p2 (.cons p5 (.cons p1613 .nil))) (by decide +kernel)
private theorem p483907 : Nat.Prime 483907 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (80651, 1)]) (.cons p2 (.cons p3 (.cons p80651 .nil))) (by decide +kernel)
private theorem p9438122129 : Nat.Prime 9438122129 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (23, 1), (53, 1), (483907, 1)]) (.cons p2 (.cons p23 (.cons p53 (.cons p483907 .nil)))) (by decide +kernel)
private theorem p86531 : Nat.Prime 86531 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (17, 1), (509, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p509 .nil)))) (by decide +kernel)
private theorem p692249 : Nat.Prime 692249 :=
  certified_prime (a:=3) (f:=[(2, 3), (86531, 1)]) (.cons p2 (.cons p86531 .nil)) (by decide +kernel)
private theorem p9438122867 : Nat.Prime 9438122867 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (17, 1), (401, 1), (692249, 1)]) (.cons p2 (.cons p17 (.cons p401 (.cons p692249 .nil)))) (by decide +kernel)
private theorem row24286 : Covered 24286 24287 :=
  one (certified_pair (j:=24286) (d:=369) p9438122129 p9438122867 (by decide +kernel))
private theorem p3697 : Nat.Prime 3697 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p91183 : Nat.Prime 91183 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (13, 1), (167, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p167 .nil))))) (by decide +kernel)
private theorem p9438899429 : Nat.Prime 9438899429 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (3697, 1), (91183, 1)]) (.cons p2 (.cons p7 (.cons p3697 (.cons p91183 .nil)))) (by decide +kernel)
private theorem p1867 : Nat.Prime 1867 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (311, 1)]) (.cons p2 (.cons p3 (.cons p311 .nil))) (by decide +kernel)
private theorem p18671 : Nat.Prime 18671 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (1867, 1)]) (.cons p2 (.cons p5 (.cons p1867 .nil))) (by decide +kernel)
private theorem p9438899999 : Nat.Prime 9438899999 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (11, 2), (2089, 1), (18671, 1)]) (.cons p2 (.cons p11 (.cons p2089 (.cons p18671 .nil)))) (by decide +kernel)
private theorem row24287 : Covered 24287 24288 :=
  one (certified_pair (j:=24287) (d:=285) p9438899429 p9438899999 (by decide +kernel))
private theorem p9439676923 : Nat.Prime 9439676923 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (61, 1), (1193, 1), (1663, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p61 (.cons p1193 (.cons p1663 .nil)))))) (by decide +kernel)
private theorem p80681 : Nat.Prime 80681 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (2017, 1)]) (.cons p2 (.cons p5 (.cons p2017 .nil))) (by decide +kernel)
private theorem p9439677001 : Nat.Prime 9439677001 :=
  certified_prime_with_fuel (fuel:=34) (a:=17) (f:=[(2, 3), (3, 2), (5, 3), (13, 1), (80681, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p80681 .nil))))) (by decide +kernel)
private theorem row24288 : Covered 24288 24289 :=
  one (certified_pair (j:=24288) (d:=39) p9439676923 p9439677001 (by decide +kernel))
private theorem p260959 : Nat.Prime 260959 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (23, 1), (31, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p31 (.cons p61 .nil))))) (by decide +kernel)
private theorem p7306853 : Nat.Prime 7306853 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (260959, 1)]) (.cons p2 (.cons p7 (.cons p260959 .nil))) (by decide +kernel)
private theorem p9440454077 : Nat.Prime 9440454077 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 2), (17, 1), (19, 1), (7306853, 1)]) (.cons p2 (.cons p17 (.cons p19 (.cons p7306853 .nil)))) (by decide +kernel)
private theorem p2213 : Nat.Prime 2213 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (79, 1)]) (.cons p2 (.cons p7 (.cons p79 .nil))) (by decide +kernel)
private theorem p2269 : Nat.Prime 2269 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 4), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p22691 : Nat.Prime 22691 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (2269, 1)]) (.cons p2 (.cons p5 (.cons p2269 .nil))) (by decide +kernel)
private theorem p4720227203 : Nat.Prime 4720227203 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (47, 1), (2213, 1), (22691, 1)]) (.cons p2 (.cons p47 (.cons p2213 (.cons p22691 .nil)))) (by decide +kernel)
private theorem p9440454407 : Nat.Prime 9440454407 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (4720227203, 1)]) (.cons p2 (.cons p4720227203 .nil)) (by decide +kernel)
private theorem row24289 : Covered 24289 24290 :=
  one (certified_pair (j:=24289) (d:=165) p9440454077 p9440454407 (by decide +kernel))
private theorem p2437 : Nat.Prime 2437 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 .nil)))) (by decide +kernel)
private theorem p4211 : Nat.Prime 4211 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (421, 1)]) (.cons p2 (.cons p5 (.cons p421 .nil))) (by decide +kernel)
private theorem p9441230441 : Nat.Prime 9441230441 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 1), (23, 1), (2437, 1), (4211, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p2437 (.cons p4211 .nil))))) (by decide +kernel)
private theorem p919 : Nat.Prime 919 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 3), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p77387153 : Nat.Prime 77387153 :=
  certified_prime (a:=3) (f:=[(2, 4), (19, 1), (277, 1), (919, 1)]) (.cons p2 (.cons p19 (.cons p277 (.cons p919 .nil)))) (by decide +kernel)
private theorem p9441232667 : Nat.Prime 9441232667 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (61, 1), (77387153, 1)]) (.cons p2 (.cons p61 (.cons p77387153 .nil))) (by decide +kernel)
private theorem row24290 : Covered 24290 24291 :=
  one (certified_pair (j:=24290) (d:=1113) p9441230441 p9441232667 (by decide +kernel))
private theorem p1487399 : Nat.Prime 1487399 :=
  certified_prime (a:=7) (f:=[(2, 1), (11, 1), (17, 1), (41, 1), (97, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p41 (.cons p97 .nil))))) (by decide +kernel)
private theorem p9442008853 : Nat.Prime 9442008853 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 2), (3, 1), (23, 2), (1487399, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p1487399 .nil)))) (by decide +kernel)
private theorem p2474321 : Nat.Prime 2474321 :=
  certified_prime (a:=6) (f:=[(2, 4), (5, 1), (157, 1), (197, 1)]) (.cons p2 (.cons p5 (.cons p157 (.cons p197 .nil)))) (by decide +kernel)
private theorem p1573668157 : Nat.Prime 1573668157 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (53, 1), (2474321, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p2474321 .nil)))) (by decide +kernel)
private theorem p9442008943 : Nat.Prime 9442008943 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (1573668157, 1)]) (.cons p2 (.cons p3 (.cons p1573668157 .nil))) (by decide +kernel)
private theorem row24291 : Covered 24291 24292 :=
  one (certified_pair (j:=24291) (d:=45) p9442008853 p9442008943 (by decide +kernel))
private theorem p39541 : Nat.Prime 39541 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (659, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p659 .nil)))) (by decide +kernel)
private theorem p9442786211 : Nat.Prime 9442786211 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (5, 1), (11, 1), (13, 1), (167, 1), (39541, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p13 (.cons p167 (.cons p39541 .nil)))))) (by decide +kernel)
private theorem p7853 : Nat.Prime 7853 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (151, 1)]) (.cons p2 (.cons p13 (.cons p151 .nil))) (by decide +kernel)
private theorem p109943 : Nat.Prime 109943 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (7853, 1)]) (.cons p2 (.cons p7 (.cons p7853 .nil))) (by decide +kernel)
private theorem p4837493 : Nat.Prime 4837493 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (109943, 1)]) (.cons p2 (.cons p11 (.cons p109943 .nil))) (by decide +kernel)
private theorem p9442786337 : Nat.Prime 9442786337 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (61, 1), (4837493, 1)]) (.cons p2 (.cons p61 (.cons p4837493 .nil))) (by decide +kernel)
private theorem row24292 : Covered 24292 24293 :=
  one (certified_pair (j:=24292) (d:=63) p9442786211 p9442786337 (by decide +kernel))
private theorem p2591 : Nat.Prime 2591 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (37, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p37 .nil)))) (by decide +kernel)
private theorem p19387 : Nat.Prime 19387 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (359, 1)]) (.cons p2 (.cons p3 (.cons p359 .nil))) (by decide +kernel)
private theorem p9443562797 : Nat.Prime 9443562797 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (47, 1), (2591, 1), (19387, 1)]) (.cons p2 (.cons p47 (.cons p2591 (.cons p19387 .nil)))) (by decide +kernel)
private theorem p859913 : Nat.Prime 859913 :=
  certified_prime (a:=3) (f:=[(2, 3), (47, 1), (2287, 1)]) (.cons p2 (.cons p47 (.cons p2287 .nil))) (by decide +kernel)
private theorem p9443564567 : Nat.Prime 9443564567 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (17, 2), (19, 1), (859913, 1)]) (.cons p2 (.cons p17 (.cons p19 (.cons p859913 .nil)))) (by decide +kernel)
private theorem row24293 : Covered 24293 24294 :=
  one (certified_pair (j:=24293) (d:=885) p9443562797 p9443564567 (by decide +kernel))
private theorem p103183 : Nat.Prime 103183 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (29, 1), (593, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p593 .nil)))) (by decide +kernel)
private theorem p9444339991 : Nat.Prime 9444339991 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (3, 4), (5, 1), (113, 1), (103183, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p113 (.cons p103183 .nil))))) (by decide +kernel)
private theorem p857 : Nat.Prime 857 :=
  certified_prime (a:=3) (f:=[(2, 3), (107, 1)]) (.cons p2 (.cons p107 .nil)) (by decide +kernel)
private theorem p797 : Nat.Prime 797 :=
  certified_prime (a:=2) (f:=[(2, 2), (199, 1)]) (.cons p2 (.cons p199 .nil)) (by decide +kernel)
private theorem p4783 : Nat.Prime 4783 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (797, 1)]) (.cons p2 (.cons p3 (.cons p797 .nil))) (by decide +kernel)
private theorem p57397 : Nat.Prime 57397 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (4783, 1)]) (.cons p2 (.cons p3 (.cons p4783 .nil))) (by decide +kernel)
private theorem p918353 : Nat.Prime 918353 :=
  certified_prime (a:=3) (f:=[(2, 4), (57397, 1)]) (.cons p2 (.cons p57397 .nil)) (by decide +kernel)
private theorem p9444342253 : Nat.Prime 9444342253 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (857, 1), (918353, 1)]) (.cons p2 (.cons p3 (.cons p857 (.cons p918353 .nil)))) (by decide +kernel)
private theorem row24294 : Covered 24294 24295 :=
  one (certified_pair (j:=24294) (d:=1131) p9444339991 p9444342253 (by decide +kernel))
private theorem p714673 : Nat.Prime 714673 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (7, 1), (709, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p709 .nil)))) (by decide +kernel)
private theorem p9445118369 : Nat.Prime 9445118369 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (7, 1), (59, 1), (714673, 1)]) (.cons p2 (.cons p7 (.cons p59 (.cons p714673 .nil)))) (by decide +kernel)
private theorem p166657 : Nat.Prime 166657 :=
  certified_prime (a:=10) (f:=[(2, 8), (3, 1), (7, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 .nil)))) (by decide +kernel)
private theorem p9445118819 : Nat.Prime 9445118819 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (43, 1), (659, 1), (166657, 1)]) (.cons p2 (.cons p43 (.cons p659 (.cons p166657 .nil)))) (by decide +kernel)
private theorem row24295 : Covered 24295 24296 :=
  one (certified_pair (j:=24295) (d:=225) p9445118369 p9445118819 (by decide +kernel))
private theorem p6607 : Nat.Prime 6607 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (367, 1)]) (.cons p2 (.cons p3 (.cons p367 .nil))) (by decide +kernel)
private theorem p63823621 : Nat.Prime 63823621 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (23, 1), (6607, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p23 (.cons p6607 .nil)))))) (by decide +kernel)
private theorem p9445895909 : Nat.Prime 9445895909 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (37, 1), (63823621, 1)]) (.cons p2 (.cons p37 (.cons p63823621 .nil))) (by decide +kernel)
private theorem p580001 : Nat.Prime 580001 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 4), (29, 1)]) (.cons p2 (.cons p5 (.cons p29 .nil))) (by decide +kernel)
private theorem p9445896287 : Nat.Prime 9445896287 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (17, 1), (479, 1), (580001, 1)]) (.cons p2 (.cons p17 (.cons p479 (.cons p580001 .nil)))) (by decide +kernel)
private theorem row24296 : Covered 24296 24297 :=
  one (certified_pair (j:=24296) (d:=189) p9445895909 p9445896287 (by decide +kernel))
private theorem p5333 : Nat.Prime 5333 :=
  certified_prime (a:=2) (f:=[(2, 2), (31, 1), (43, 1)]) (.cons p2 (.cons p31 (.cons p43 .nil))) (by decide +kernel)
private theorem p32803 : Nat.Prime 32803 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p71 .nil))))) (by decide +kernel)
private theorem p9446673547 : Nat.Prime 9446673547 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 3), (5333, 1), (32803, 1)]) (.cons p2 (.cons p3 (.cons p5333 (.cons p32803 .nil)))) (by decide +kernel)
private theorem p715657 : Nat.Prime 715657 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (29819, 1)]) (.cons p2 (.cons p3 (.cons p29819 .nil))) (by decide +kernel)
private theorem p7156571 : Nat.Prime 7156571 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (715657, 1)]) (.cons p2 (.cons p5 (.cons p715657 .nil))) (by decide +kernel)
private theorem p9446673721 : Nat.Prime 9446673721 :=
  certified_prime_with_fuel (fuel:=34) (a:=61) (f:=[(2, 3), (3, 1), (5, 1), (11, 1), (7156571, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p7156571 .nil))))) (by decide +kernel)
private theorem row24297 : Covered 24297 24298 :=
  one (certified_pair (j:=24297) (d:=87) p9446673547 p9446673721 (by decide +kernel))
private theorem p6329 : Nat.Prime 6329 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (113, 1)]) (.cons p2 (.cons p7 (.cons p113 .nil))) (by decide +kernel)
private theorem p373181 : Nat.Prime 373181 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (47, 1), (397, 1)]) (.cons p2 (.cons p5 (.cons p47 (.cons p397 .nil)))) (by decide +kernel)
private theorem p9447450197 : Nat.Prime 9447450197 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (6329, 1), (373181, 1)]) (.cons p2 (.cons p6329 (.cons p373181 .nil))) (by decide +kernel)
private theorem p27147851 : Nat.Prime 27147851 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (577, 1), (941, 1)]) (.cons p2 (.cons p5 (.cons p577 (.cons p941 .nil)))) (by decide +kernel)
private theorem p162887107 : Nat.Prime 162887107 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (27147851, 1)]) (.cons p2 (.cons p3 (.cons p27147851 .nil))) (by decide +kernel)
private theorem p9447452207 : Nat.Prime 9447452207 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (29, 1), (162887107, 1)]) (.cons p2 (.cons p29 (.cons p162887107 .nil))) (by decide +kernel)
private theorem row24298 : Covered 24298 24299 :=
  one (certified_pair (j:=24298) (d:=1005) p9447450197 p9447452207 (by decide +kernel))
private theorem p2617 : Nat.Prime 2617 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p109 .nil))) (by decide +kernel)
private theorem p7649 : Nat.Prime 7649 :=
  certified_prime (a:=3) (f:=[(2, 5), (239, 1)]) (.cons p2 (.cons p239 .nil)) (by decide +kernel)
private theorem p40034867 : Nat.Prime 40034867 :=
  certified_prime (a:=2) (f:=[(2, 1), (2617, 1), (7649, 1)]) (.cons p2 (.cons p2617 (.cons p7649 .nil))) (by decide +kernel)
private theorem p9448228613 : Nat.Prime 9448228613 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (59, 1), (40034867, 1)]) (.cons p2 (.cons p59 (.cons p40034867 .nil))) (by decide +kernel)
private theorem p1279 : Nat.Prime 1279 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (71, 1)]) (.cons p2 (.cons p3 (.cons p71 .nil))) (by decide +kernel)
private theorem p49727521 : Nat.Prime 49727521 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 5), (5, 1), (1279, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1279 .nil)))) (by decide +kernel)
private theorem p9448228991 : Nat.Prime 9448228991 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (5, 1), (19, 1), (49727521, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p49727521 .nil)))) (by decide +kernel)
private theorem row24299 : Covered 24299 24300 :=
  one (certified_pair (j:=24299) (d:=189) p9448228613 p9448228991 (by decide +kernel))
private theorem p16693 : Nat.Prime 16693 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p107 .nil)))) (by decide +kernel)
private theorem p9449005879 : Nat.Prime 9449005879 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (13, 1), (41, 1), (59, 1), (16693, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p41 (.cons p59 (.cons p16693 .nil)))))) (by decide +kernel)
private theorem p1091 : Nat.Prime 1091 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (109, 1)]) (.cons p2 (.cons p5 (.cons p109 .nil))) (by decide +kernel)
private theorem p90217 : Nat.Prime 90217 :=
  certified_prime (a:=22) (f:=[(2, 3), (3, 2), (7, 1), (179, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p179 .nil)))) (by decide +kernel)
private theorem p360869 : Nat.Prime 360869 :=
  certified_prime (a:=2) (f:=[(2, 2), (90217, 1)]) (.cons p2 (.cons p90217 .nil)) (by decide +kernel)
private theorem p721739 : Nat.Prime 721739 :=
  certified_prime (a:=2) (f:=[(2, 1), (360869, 1)]) (.cons p2 (.cons p360869 .nil)) (by decide +kernel)
private theorem p9449006989 : Nat.Prime 9449006989 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (1091, 1), (721739, 1)]) (.cons p2 (.cons p3 (.cons p1091 (.cons p721739 .nil)))) (by decide +kernel)
private theorem row24300 : Covered 24300 24301 :=
  one (certified_pair (j:=24300) (d:=555) p9449005879 p9449006989 (by decide +kernel))
private theorem p280909 : Nat.Prime 280909 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 5), (17, 2)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p2809091 : Nat.Prime 2809091 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (280909, 1)]) (.cons p2 (.cons p5 (.cons p280909 .nil))) (by decide +kernel)
private theorem p5618183 : Nat.Prime 5618183 :=
  certified_prime (a:=5) (f:=[(2, 1), (2809091, 1)]) (.cons p2 (.cons p2809091 .nil)) (by decide +kernel)
private theorem p9449783807 : Nat.Prime 9449783807 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (29, 2), (5618183, 1)]) (.cons p2 (.cons p29 (.cons p5618183 .nil))) (by decide +kernel)
private theorem p1017857 : Nat.Prime 1017857 :=
  certified_prime (a:=3) (f:=[(2, 11), (7, 1), (71, 1)]) (.cons p2 (.cons p7 (.cons p71 .nil))) (by decide +kernel)
private theorem p9449784389 : Nat.Prime 9449784389 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (11, 1), (211, 1), (1017857, 1)]) (.cons p2 (.cons p11 (.cons p211 (.cons p1017857 .nil)))) (by decide +kernel)
private theorem row24301 : Covered 24301 24302 :=
  one (certified_pair (j:=24301) (d:=291) p9449783807 p9449784389 (by decide +kernel))
private theorem p2459 : Nat.Prime 2459 :=
  certified_prime (a:=2) (f:=[(2, 1), (1229, 1)]) (.cons p2 (.cons p1229 .nil)) (by decide +kernel)
private theorem p9450561587 : Nat.Prime 9450561587 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (23, 1), (29, 1), (43, 1), (67, 1), (2459, 1)]) (.cons p2 (.cons p23 (.cons p29 (.cons p43 (.cons p67 (.cons p2459 .nil)))))) (by decide +kernel)
private theorem p983 : Nat.Prime 983 :=
  certified_prime (a:=5) (f:=[(2, 1), (491, 1)]) (.cons p2 (.cons p491 .nil)) (by decide +kernel)
private theorem p9450562001 : Nat.Prime 9450562001 :=
  certified_prime_with_fuel (fuel:=34) (a:=14) (f:=[(2, 4), (5, 3), (11, 1), (19, 1), (23, 1), (983, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p19 (.cons p23 (.cons p983 .nil)))))) (by decide +kernel)
private theorem row24302 : Covered 24302 24303 :=
  one (certified_pair (j:=24302) (d:=207) p9450561587 p9450562001 (by decide +kernel))
private theorem p11519 : Nat.Prime 11519 :=
  certified_prime (a:=7) (f:=[(2, 1), (13, 1), (443, 1)]) (.cons p2 (.cons p13 (.cons p443 .nil))) (by decide +kernel)
private theorem p9451339501 : Nat.Prime 9451339501 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (5, 3), (547, 1), (11519, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p547 (.cons p11519 .nil))))) (by decide +kernel)
private theorem p28201 : Nat.Prime 28201 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (5, 2), (47, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p47 .nil)))) (by decide +kernel)
private theorem p9451339543 : Nat.Prime 9451339543 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (43, 1), (433, 1), (28201, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p433 (.cons p28201 .nil))))) (by decide +kernel)
private theorem row24303 : Covered 24303 24304 :=
  one (certified_pair (j:=24303) (d:=21) p9451339501 p9451339543 (by decide +kernel))
private theorem p66071 : Nat.Prime 66071 :=
  certified_prime (a:=22) (f:=[(2, 1), (5, 1), (6607, 1)]) (.cons p2 (.cons p5 (.cons p6607 .nil))) (by decide +kernel)
private theorem p9452117261 : Nat.Prime 9452117261 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (23, 1), (311, 1), (66071, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p311 (.cons p66071 .nil))))) (by decide +kernel)
private theorem p4019 : Nat.Prime 4019 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (41, 1)]) (.cons p2 (.cons p7 (.cons p41 .nil))) (by decide +kernel)
private theorem p9452117303 : Nat.Prime 9452117303 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (19, 1), (59, 1), (1049, 1), (4019, 1)]) (.cons p2 (.cons p19 (.cons p59 (.cons p1049 (.cons p4019 .nil))))) (by decide +kernel)
private theorem row24304 : Covered 24304 24305 :=
  one (certified_pair (j:=24304) (d:=21) p9452117261 p9452117303 (by decide +kernel))
private theorem p466303 : Nat.Prime 466303 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (23, 1), (31, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p31 (.cons p109 .nil))))) (by decide +kernel)
private theorem p9452894417 : Nat.Prime 9452894417 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (7, 1), (181, 1), (466303, 1)]) (.cons p2 (.cons p7 (.cons p181 (.cons p466303 .nil)))) (by decide +kernel)
private theorem p669943 : Nat.Prime 669943 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (7, 1), (13, 1), (409, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p409 .nil))))) (by decide +kernel)
private theorem p9452895731 : Nat.Prime 9452895731 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (17, 1), (83, 1), (669943, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p83 (.cons p669943 .nil))))) (by decide +kernel)
private theorem row24305 : Covered 24305 24306 :=
  one (certified_pair (j:=24305) (d:=657) p9452894417 p9452895731 (by decide +kernel))
private theorem p1688759 : Nat.Prime 1688759 :=
  certified_prime (a:=7) (f:=[(2, 1), (19, 2), (2339, 1)]) (.cons p2 (.cons p19 (.cons p2339 .nil))) (by decide +kernel)
private theorem p9453672883 : Nat.Prime 9453672883 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (311, 1), (1688759, 1)]) (.cons p2 (.cons p3 (.cons p311 (.cons p1688759 .nil)))) (by decide +kernel)
private theorem p1489 : Nat.Prime 1489 :=
  certified_prime (a:=14) (f:=[(2, 4), (3, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p9453672913 : Nat.Prime 9453672913 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 4), (3, 1), (349, 1), (379, 1), (1489, 1)]) (.cons p2 (.cons p3 (.cons p349 (.cons p379 (.cons p1489 .nil))))) (by decide +kernel)
private theorem row24306 : Covered 24306 24307 :=
  one (certified_pair (j:=24306) (d:=15) p9453672883 p9453672913 (by decide +kernel))
private theorem p5681761 : Nat.Prime 5681761 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 1), (5, 1), (7, 1), (19, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p19 (.cons p89 .nil)))))) (by decide +kernel)
private theorem p90908177 : Nat.Prime 90908177 :=
  certified_prime (a:=3) (f:=[(2, 4), (5681761, 1)]) (.cons p2 (.cons p5681761 .nil)) (by decide +kernel)
private theorem p9454450409 : Nat.Prime 9454450409 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (13, 1), (90908177, 1)]) (.cons p2 (.cons p13 (.cons p90908177 .nil))) (by decide +kernel)
private theorem p2791 : Nat.Prime 2791 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 .nil)))) (by decide +kernel)
private theorem p36037 : Nat.Prime 36037 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (7, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p13 .nil))))) (by decide +kernel)
private theorem p9454451099 : Nat.Prime 9454451099 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (47, 1), (2791, 1), (36037, 1)]) (.cons p2 (.cons p47 (.cons p2791 (.cons p36037 .nil)))) (by decide +kernel)
private theorem row24307 : Covered 24307 24308 :=
  one (certified_pair (j:=24307) (d:=345) p9454450409 p9454451099 (by decide +kernel))
private theorem p113209 : Nat.Prime 113209 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (53, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p89 .nil)))) (by decide +kernel)
private theorem p1132091 : Nat.Prime 1132091 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (113209, 1)]) (.cons p2 (.cons p5 (.cons p113209 .nil))) (by decide +kernel)
private theorem p2264183 : Nat.Prime 2264183 :=
  certified_prime (a:=5) (f:=[(2, 1), (1132091, 1)]) (.cons p2 (.cons p1132091 .nil)) (by decide +kernel)
private theorem p2363807053 : Nat.Prime 2363807053 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (29, 1), (2264183, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p2264183 .nil)))) (by decide +kernel)
private theorem p9455228213 : Nat.Prime 9455228213 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (2363807053, 1)]) (.cons p2 (.cons p2363807053 .nil)) (by decide +kernel)
private theorem p73771 : Nat.Prime 73771 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (2459, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2459 .nil)))) (by decide +kernel)
private theorem p9455229071 : Nat.Prime 9455229071 :=
  certified_prime_with_fuel (fuel:=34) (a:=14) (f:=[(2, 1), (5, 1), (7, 1), (1831, 1), (73771, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p1831 (.cons p73771 .nil))))) (by decide +kernel)
private theorem row24308 : Covered 24308 24309 :=
  one (certified_pair (j:=24308) (d:=429) p9455228213 p9455229071 (by decide +kernel))
private theorem p9456005473 : Nat.Prime 9456005473 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 5), (3, 1), (17, 1), (43, 1), (127, 1), (1061, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p43 (.cons p127 (.cons p1061 .nil)))))) (by decide +kernel)
private theorem p106307 : Nat.Prime 106307 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (2311, 1)]) (.cons p2 (.cons p23 (.cons p2311 .nil))) (by decide +kernel)
private theorem p9456007651 : Nat.Prime 9456007651 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (593, 1), (106307, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p593 (.cons p106307 .nil))))) (by decide +kernel)
private theorem row24309 : Covered 24309 24310 :=
  one (certified_pair (j:=24309) (d:=1089) p9456005473 p9456007651 (by decide +kernel))
private theorem p68927 : Nat.Prime 68927 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (13, 1), (241, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p241 .nil)))) (by decide +kernel)
private theorem p1182098051 : Nat.Prime 1182098051 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (7, 3), (68927, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p68927 .nil)))) (by decide +kernel)
private theorem p9456784409 : Nat.Prime 9456784409 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (1182098051, 1)]) (.cons p2 (.cons p1182098051 .nil)) (by decide +kernel)
private theorem p14249 : Nat.Prime 14249 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (137, 1)]) (.cons p2 (.cons p13 (.cons p137 .nil))) (by decide +kernel)
private theorem p1139921 : Nat.Prime 1139921 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (14249, 1)]) (.cons p2 (.cons p5 (.cons p14249 .nil))) (by decide +kernel)
private theorem p4728392309 : Nat.Prime 4728392309 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (17, 1), (61, 1), (1139921, 1)]) (.cons p2 (.cons p17 (.cons p61 (.cons p1139921 .nil)))) (by decide +kernel)
private theorem p9456784619 : Nat.Prime 9456784619 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (4728392309, 1)]) (.cons p2 (.cons p4728392309 .nil)) (by decide +kernel)
private theorem row24310 : Covered 24310 24311 :=
  one (certified_pair (j:=24310) (d:=105) p9456784409 p9456784619 (by decide +kernel))
private theorem p136951 : Nat.Prime 136951 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (11, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p83 .nil))))) (by decide +kernel)
private theorem p9457562159 : Nat.Prime 9457562159 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (11, 1), (43, 1), (73, 1), (136951, 1)]) (.cons p2 (.cons p11 (.cons p43 (.cons p73 (.cons p136951 .nil))))) (by decide +kernel)
private theorem p23201 : Nat.Prime 23201 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 2), (29, 1)]) (.cons p2 (.cons p5 (.cons p29 .nil))) (by decide +kernel)
private theorem p9457562837 : Nat.Prime 9457562837 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (101, 1), (1009, 1), (23201, 1)]) (.cons p2 (.cons p101 (.cons p1009 (.cons p23201 .nil)))) (by decide +kernel)
private theorem row24311 : Covered 24311 24312 :=
  one (certified_pair (j:=24311) (d:=339) p9457562159 p9457562837 (by decide +kernel))
private theorem p167987 : Nat.Prime 167987 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (13, 2), (71, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p71 .nil)))) (by decide +kernel)
private theorem p23182207 : Nat.Prime 23182207 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (23, 1), (167987, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p167987 .nil)))) (by decide +kernel)
private theorem p9458340457 : Nat.Prime 9458340457 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (3, 1), (17, 1), (23182207, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p23182207 .nil)))) (by decide +kernel)
private theorem p1667 : Nat.Prime 1667 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (17, 1)]) (.cons p2 (.cons p7 (.cons p17 .nil))) (by decide +kernel)
private theorem p63347 : Nat.Prime 63347 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (1667, 1)]) (.cons p2 (.cons p19 (.cons p1667 .nil))) (by decide +kernel)
private theorem p9458340571 : Nat.Prime 9458340571 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 1), (3, 3), (5, 1), (7, 1), (79, 1), (63347, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p79 (.cons p63347 .nil)))))) (by decide +kernel)
private theorem row24312 : Covered 24312 24313 :=
  one (certified_pair (j:=24312) (d:=57) p9458340457 p9458340571 (by decide +kernel))
private theorem p359389 : Nat.Prime 359389 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (67, 1), (149, 1)]) (.cons p2 (.cons p3 (.cons p67 (.cons p149 .nil)))) (by decide +kernel)
private theorem p337825661 : Nat.Prime 337825661 :=
  certified_prime (a:=7) (f:=[(2, 2), (5, 1), (47, 1), (359389, 1)]) (.cons p2 (.cons p5 (.cons p47 (.cons p359389 .nil)))) (by decide +kernel)
private theorem p675651323 : Nat.Prime 675651323 :=
  certified_prime (a:=2) (f:=[(2, 1), (337825661, 1)]) (.cons p2 (.cons p337825661 .nil)) (by decide +kernel)
private theorem p9459118523 : Nat.Prime 9459118523 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (675651323, 1)]) (.cons p2 (.cons p7 (.cons p675651323 .nil))) (by decide +kernel)
private theorem p48409 : Nat.Prime 48409 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 1), (2017, 1)]) (.cons p2 (.cons p3 (.cons p2017 .nil))) (by decide +kernel)
private theorem p9459118601 : Nat.Prime 9459118601 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 2), (977, 1), (48409, 1)]) (.cons p2 (.cons p5 (.cons p977 (.cons p48409 .nil)))) (by decide +kernel)
private theorem row24313 : Covered 24313 24314 :=
  one (certified_pair (j:=24313) (d:=39) p9459118523 p9459118601 (by decide +kernel))
private theorem p1371397 : Nat.Prime 1371397 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (13, 1), (59, 1), (149, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p59 (.cons p149 .nil))))) (by decide +kernel)
private theorem p9459896507 : Nat.Prime 9459896507 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3449, 1), (1371397, 1)]) (.cons p2 (.cons p3449 (.cons p1371397 .nil))) (by decide +kernel)
private theorem p1217 : Nat.Prime 1217 :=
  certified_prime (a:=3) (f:=[(2, 6), (19, 1)]) (.cons p2 (.cons p19 .nil)) (by decide +kernel)
private theorem p9459896777 : Nat.Prime 9459896777 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (11, 1), (19, 1), (1217, 1), (4649, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p1217 (.cons p4649 .nil))))) (by decide +kernel)
private theorem row24314 : Covered 24314 24315 :=
  one (certified_pair (j:=24314) (d:=135) p9459896507 p9459896777 (by decide +kernel))
private theorem p175197679 : Nat.Prime 175197679 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (31, 1), (523, 1), (1801, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p523 (.cons p1801 .nil))))) (by decide +kernel)
private theorem p9460674667 : Nat.Prime 9460674667 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (3, 3), (175197679, 1)]) (.cons p2 (.cons p3 (.cons p175197679 .nil))) (by decide +kernel)
private theorem p1621 : Nat.Prime 1621 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 4), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p78838957 : Nat.Prime 78838957 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (7, 1), (193, 1), (1621, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p193 (.cons p1621 .nil))))) (by decide +kernel)
private theorem p9460674841 : Nat.Prime 9460674841 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 3), (3, 1), (5, 1), (78838957, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p78838957 .nil)))) (by decide +kernel)
private theorem row24315 : Covered 24315 24316 :=
  one (certified_pair (j:=24315) (d:=87) p9460674667 p9460674841 (by decide +kernel))
private theorem p631 : Nat.Prime 631 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p13681 : Nat.Prime 13681 :=
  certified_prime (a:=22) (f:=[(2, 4), (3, 2), (5, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p9461451257 : Nat.Prime 9461451257 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (137, 1), (631, 1), (13681, 1)]) (.cons p2 (.cons p137 (.cons p631 (.cons p13681 .nil)))) (by decide +kernel)
private theorem p18847519 : Nat.Prime 18847519 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (71, 1), (151, 1), (293, 1)]) (.cons p2 (.cons p3 (.cons p71 (.cons p151 (.cons p293 .nil))))) (by decide +kernel)
private theorem p9461454539 : Nat.Prime 9461454539 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (251, 1), (18847519, 1)]) (.cons p2 (.cons p251 (.cons p18847519 .nil))) (by decide +kernel)
private theorem row24316 : Covered 24316 24317 :=
  one (certified_pair (j:=24316) (d:=1641) p9461451257 p9461454539 (by decide +kernel))
private theorem p2439977 : Nat.Prime 2439977 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (11, 1), (17, 1), (233, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p17 (.cons p233 .nil))))) (by decide +kernel)
private theorem p9462230807 : Nat.Prime 9462230807 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 1), (277, 1), (2439977, 1)]) (.cons p2 (.cons p7 (.cons p277 (.cons p2439977 .nil)))) (by decide +kernel)
private theorem p17231 : Nat.Prime 17231 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (1723, 1)]) (.cons p2 (.cons p5 (.cons p1723 .nil))) (by decide +kernel)
private theorem p27457 : Nat.Prime 27457 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p9462231341 : Nat.Prime 9462231341 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (17231, 1), (27457, 1)]) (.cons p2 (.cons p5 (.cons p17231 (.cons p27457 .nil)))) (by decide +kernel)
private theorem row24317 : Covered 24317 24318 :=
  one (certified_pair (j:=24317) (d:=267) p9462230807 p9462231341 (by decide +kernel))
private theorem p202201 : Nat.Prime 202201 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 2), (337, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p337 .nil)))) (by decide +kernel)
private theorem p6066031 : Nat.Prime 6066031 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (202201, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p202201 .nil)))) (by decide +kernel)
private theorem p60660311 : Nat.Prime 60660311 :=
  certified_prime (a:=31) (f:=[(2, 1), (5, 1), (6066031, 1)]) (.cons p2 (.cons p5 (.cons p6066031 .nil))) (by decide +kernel)
private theorem p9463008517 : Nat.Prime 9463008517 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 2), (3, 1), (13, 1), (60660311, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p60660311 .nil)))) (by decide +kernel)
private theorem p751 : Nat.Prime 751 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 3)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p42859 : Nat.Prime 42859 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 2), (2381, 1)]) (.cons p2 (.cons p3 (.cons p2381 .nil))) (by decide +kernel)
private theorem p9463010047 : Nat.Prime 9463010047 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (7, 2), (751, 1), (42859, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p751 (.cons p42859 .nil))))) (by decide +kernel)
private theorem row24318 : Covered 24318 24319 :=
  one (certified_pair (j:=24318) (d:=765) p9463008517 p9463010047 (by decide +kernel))
private theorem p2751101 : Nat.Prime 2751101 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 2), (11, 1), (41, 1), (61, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p41 (.cons p61 .nil))))) (by decide +kernel)
private theorem p9463787441 : Nat.Prime 9463787441 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (5, 1), (43, 1), (2751101, 1)]) (.cons p2 (.cons p5 (.cons p43 (.cons p2751101 .nil)))) (by decide +kernel)
private theorem p6079 : Nat.Prime 6079 :=
  certified_prime (a:=17) (f:=[(2, 1), (3, 1), (1013, 1)]) (.cons p2 (.cons p3 (.cons p1013 .nil))) (by decide +kernel)
private theorem p23659469 : Nat.Prime 23659469 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (139, 1), (6079, 1)]) (.cons p2 (.cons p7 (.cons p139 (.cons p6079 .nil)))) (by decide +kernel)
private theorem p4731893801 : Nat.Prime 4731893801 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 2), (23659469, 1)]) (.cons p2 (.cons p5 (.cons p23659469 .nil))) (by decide +kernel)
private theorem p9463787603 : Nat.Prime 9463787603 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (4731893801, 1)]) (.cons p2 (.cons p4731893801 .nil)) (by decide +kernel)
private theorem row24319 : Covered 24319 24320 :=
  one (certified_pair (j:=24319) (d:=81) p9463787441 p9463787603 (by decide +kernel))
private theorem p735169 : Nat.Prime 735169 :=
  certified_prime (a:=11) (f:=[(2, 6), (3, 1), (7, 1), (547, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p547 .nil)))) (by decide +kernel)
private theorem p9464565707 : Nat.Prime 9464565707 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (41, 1), (157, 1), (735169, 1)]) (.cons p2 (.cons p41 (.cons p157 (.cons p735169 .nil)))) (by decide +kernel)
private theorem p2243 : Nat.Prime 2243 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (59, 1)]) (.cons p2 (.cons p19 (.cons p59 .nil))) (by decide +kernel)
private theorem p3072911 : Nat.Prime 3072911 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (137, 1), (2243, 1)]) (.cons p2 (.cons p5 (.cons p137 (.cons p2243 .nil)))) (by decide +kernel)
private theorem p9464565881 : Nat.Prime 9464565881 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 3), (5, 1), (7, 1), (11, 1), (3072911, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p3072911 .nil))))) (by decide +kernel)
private theorem row24320 : Covered 24320 24321 :=
  one (certified_pair (j:=24320) (d:=87) p9464565707 p9464565881 (by decide +kernel))
private theorem p10177 : Nat.Prime 10177 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p53 .nil))) (by decide +kernel)
private theorem p11031869 : Nat.Prime 11031869 :=
  certified_prime (a:=2) (f:=[(2, 2), (271, 1), (10177, 1)]) (.cons p2 (.cons p271 (.cons p10177 .nil))) (by decide +kernel)
private theorem p9465343603 : Nat.Prime 9465343603 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (13, 1), (11031869, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p11031869 .nil))))) (by decide +kernel)
private theorem p1054517 : Nat.Prime 1054517 :=
  certified_prime (a:=2) (f:=[(2, 2), (113, 1), (2333, 1)]) (.cons p2 (.cons p113 (.cons p2333 .nil))) (by decide +kernel)
private theorem p9465344593 : Nat.Prime 9465344593 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 4), (3, 1), (11, 1), (17, 1), (1054517, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 (.cons p1054517 .nil))))) (by decide +kernel)
private theorem row24321 : Covered 24321 24322 :=
  one (certified_pair (j:=24321) (d:=495) p9465343603 p9465344593 (by decide +kernel))
private theorem p31138559 : Nat.Prime 31138559 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 1), (251, 1), (5639, 1)]) (.cons p2 (.cons p11 (.cons p251 (.cons p5639 .nil)))) (by decide +kernel)
private theorem p62277119 : Nat.Prime 62277119 :=
  certified_prime (a:=7) (f:=[(2, 1), (31138559, 1)]) (.cons p2 (.cons p31138559 .nil)) (by decide +kernel)
private theorem p9466122089 : Nat.Prime 9466122089 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (19, 1), (62277119, 1)]) (.cons p2 (.cons p19 (.cons p62277119 .nil))) (by decide +kernel)
private theorem p13597 : Nat.Prime 13597 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (11, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p103 .nil)))) (by decide +kernel)
private theorem p84518953 : Nat.Prime 84518953 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (7, 1), (37, 1), (13597, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p37 (.cons p13597 .nil))))) (by decide +kernel)
private theorem p338075813 : Nat.Prime 338075813 :=
  certified_prime (a:=2) (f:=[(2, 2), (84518953, 1)]) (.cons p2 (.cons p84518953 .nil)) (by decide +kernel)
private theorem p676151627 : Nat.Prime 676151627 :=
  certified_prime (a:=2) (f:=[(2, 1), (338075813, 1)]) (.cons p2 (.cons p338075813 .nil)) (by decide +kernel)
private theorem p9466122779 : Nat.Prime 9466122779 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (7, 1), (676151627, 1)]) (.cons p2 (.cons p7 (.cons p676151627 .nil))) (by decide +kernel)
private theorem row24322 : Covered 24322 24323 :=
  one (certified_pair (j:=24322) (d:=345) p9466122089 p9466122779 (by decide +kernel))
private theorem p12161 : Nat.Prime 12161 :=
  certified_prime (a:=3) (f:=[(2, 7), (5, 1), (19, 1)]) (.cons p2 (.cons p5 (.cons p19 .nil))) (by decide +kernel)
private theorem p394454197 : Nat.Prime 394454197 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (17, 1), (53, 1), (12161, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p53 (.cons p12161 .nil))))) (by decide +kernel)
private theorem p2366725183 : Nat.Prime 2366725183 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (394454197, 1)]) (.cons p2 (.cons p3 (.cons p394454197 .nil))) (by decide +kernel)
private theorem p9466900733 : Nat.Prime 9466900733 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (2366725183, 1)]) (.cons p2 (.cons p2366725183 .nil)) (by decide +kernel)
private theorem p121949 : Nat.Prime 121949 :=
  certified_prime (a:=2) (f:=[(2, 2), (43, 1), (709, 1)]) (.cons p2 (.cons p43 (.cons p709 .nil))) (by decide +kernel)
private theorem p9466900871 : Nat.Prime 9466900871 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (1109, 1), (121949, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p1109 (.cons p121949 .nil))))) (by decide +kernel)
private theorem row24323 : Covered 24323 24324 :=
  one (certified_pair (j:=24323) (d:=69) p9466900733 p9466900871 (by decide +kernel))
private theorem p929 : Nat.Prime 929 :=
  certified_prime (a:=3) (f:=[(2, 5), (29, 1)]) (.cons p2 (.cons p29 .nil)) (by decide +kernel)
private theorem p9467678683 : Nat.Prime 9467678683 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 4), (7, 1), (11, 1), (19, 1), (43, 1), (929, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p19 (.cons p43 (.cons p929 .nil))))))) (by decide +kernel)
private theorem p1879 : Nat.Prime 1879 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (313, 1)]) (.cons p2 (.cons p3 (.cons p313 .nil))) (by decide +kernel)
private theorem p9467679721 : Nat.Prime 9467679721 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (199, 1), (211, 1), (1879, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p199 (.cons p211 (.cons p1879 .nil)))))) (by decide +kernel)
private theorem row24324 : Covered 24324 24325 :=
  one (certified_pair (j:=24324) (d:=519) p9467678683 p9467679721 (by decide +kernel))
private theorem p541 : Nat.Prime 541 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p12239 : Nat.Prime 12239 :=
  certified_prime (a:=13) (f:=[(2, 1), (29, 1), (211, 1)]) (.cons p2 (.cons p29 (.cons p211 .nil))) (by decide +kernel)
private theorem p9468457571 : Nat.Prime 9468457571 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 1), (5, 1), (11, 1), (13, 1), (541, 1), (12239, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p13 (.cons p541 (.cons p12239 .nil)))))) (by decide +kernel)
private theorem p6203 : Nat.Prime 6203 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (443, 1)]) (.cons p2 (.cons p7 (.cons p443 .nil))) (by decide +kernel)
private theorem p47701 : Nat.Prime 47701 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 2), (53, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p53 .nil)))) (by decide +kernel)
private theorem p9468457697 : Nat.Prime 9468457697 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (6203, 1), (47701, 1)]) (.cons p2 (.cons p6203 (.cons p47701 .nil))) (by decide +kernel)
private theorem row24325 : Covered 24325 24326 :=
  one (certified_pair (j:=24325) (d:=63) p9468457571 p9468457697 (by decide +kernel))
private theorem p17837 : Nat.Prime 17837 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 3), (13, 1)]) (.cons p2 (.cons p7 (.cons p13 .nil))) (by decide +kernel)
private theorem p9469235213 : Nat.Prime 9469235213 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (17, 1), (37, 1), (211, 1), (17837, 1)]) (.cons p2 (.cons p17 (.cons p37 (.cons p211 (.cons p17837 .nil))))) (by decide +kernel)
private theorem p2131 : Nat.Prime 2131 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p71 .nil)))) (by decide +kernel)
private theorem p4513459 : Nat.Prime 4513459 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (353, 1), (2131, 1)]) (.cons p2 (.cons p3 (.cons p353 (.cons p2131 .nil)))) (by decide +kernel)
private theorem p9469236983 : Nat.Prime 9469236983 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (1049, 1), (4513459, 1)]) (.cons p2 (.cons p1049 (.cons p4513459 .nil))) (by decide +kernel)
private theorem row24326 : Covered 24326 24327 :=
  one (certified_pair (j:=24326) (d:=885) p9469235213 p9469236983 (by decide +kernel))
private theorem p5503 : Nat.Prime 5503 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p131 .nil)))) (by decide +kernel)
private theorem p22013 : Nat.Prime 22013 :=
  certified_prime (a:=2) (f:=[(2, 2), (5503, 1)]) (.cons p2 (.cons p5503 .nil)) (by decide +kernel)
private theorem p440261 : Nat.Prime 440261 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (22013, 1)]) (.cons p2 (.cons p5 (.cons p22013 .nil))) (by decide +kernel)
private theorem p9470014111 : Nat.Prime 9470014111 :=
  certified_prime_with_fuel (fuel:=34) (a:=17) (f:=[(2, 1), (3, 2), (5, 1), (239, 1), (440261, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p239 (.cons p440261 .nil))))) (by decide +kernel)
private theorem p41737 : Nat.Prime 41737 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (37, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p47 .nil)))) (by decide +kernel)
private theorem p166949 : Nat.Prime 166949 :=
  certified_prime (a:=2) (f:=[(2, 2), (41737, 1)]) (.cons p2 (.cons p41737 .nil)) (by decide +kernel)
private theorem p9470015077 : Nat.Prime 9470015077 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (29, 1), (163, 1), (166949, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p163 (.cons p166949 .nil))))) (by decide +kernel)
private theorem row24327 : Covered 24327 24328 :=
  one (certified_pair (j:=24327) (d:=483) p9470014111 p9470015077 (by decide +kernel))
private theorem p859 : Nat.Prime 859 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p15313 : Nat.Prime 15313 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (11, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p29 .nil)))) (by decide +kernel)
private theorem p1102537 : Nat.Prime 1102537 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (15313, 1)]) (.cons p2 (.cons p3 (.cons p15313 .nil))) (by decide +kernel)
private theorem p9470792831 : Nat.Prime 9470792831 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (5, 1), (859, 1), (1102537, 1)]) (.cons p2 (.cons p5 (.cons p859 (.cons p1102537 .nil)))) (by decide +kernel)
private theorem p40123 : Nat.Prime 40123 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (743, 1)]) (.cons p2 (.cons p3 (.cons p743 .nil))) (by decide +kernel)
private theorem p59011 : Nat.Prime 59011 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (281, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p281 .nil))))) (by decide +kernel)
private theorem p9470793413 : Nat.Prime 9470793413 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (40123, 1), (59011, 1)]) (.cons p2 (.cons p40123 (.cons p59011 .nil))) (by decide +kernel)
private theorem row24328 : Covered 24328 24329 :=
  one (certified_pair (j:=24328) (d:=291) p9470792831 p9470793413 (by decide +kernel))
private theorem p12163 : Nat.Prime 12163 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (2027, 1)]) (.cons p2 (.cons p3 (.cons p2027 .nil))) (by decide +kernel)
private theorem p76383641 : Nat.Prime 76383641 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (157, 1), (12163, 1)]) (.cons p2 (.cons p5 (.cons p157 (.cons p12163 .nil)))) (by decide +kernel)
private theorem p152767283 : Nat.Prime 152767283 :=
  certified_prime (a:=2) (f:=[(2, 1), (76383641, 1)]) (.cons p2 (.cons p76383641 .nil)) (by decide +kernel)
private theorem p9471571547 : Nat.Prime 9471571547 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (31, 1), (152767283, 1)]) (.cons p2 (.cons p31 (.cons p152767283 .nil))) (by decide +kernel)
private theorem p80273 : Nat.Prime 80273 :=
  certified_prime (a:=3) (f:=[(2, 4), (29, 1), (173, 1)]) (.cons p2 (.cons p29 (.cons p173 .nil))) (by decide +kernel)
private theorem p9471571817 : Nat.Prime 9471571817 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (7, 3), (43, 1), (80273, 1)]) (.cons p2 (.cons p7 (.cons p43 (.cons p80273 .nil)))) (by decide +kernel)
private theorem row24329 : Covered 24329 24330 :=
  one (certified_pair (j:=24329) (d:=135) p9471571547 p9471571817 (by decide +kernel))
private theorem p79039 : Nat.Prime 79039 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (4391, 1)]) (.cons p2 (.cons p3 (.cons p4391 .nil))) (by decide +kernel)
private theorem p9472349917 : Nat.Prime 9472349917 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 2), (3329, 1), (79039, 1)]) (.cons p2 (.cons p3 (.cons p3329 (.cons p79039 .nil)))) (by decide +kernel)
private theorem p6323 : Nat.Prime 6323 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (109, 1)]) (.cons p2 (.cons p29 (.cons p109 .nil))) (by decide +kernel)
private theorem p12647 : Nat.Prime 12647 :=
  certified_prime (a:=5) (f:=[(2, 1), (6323, 1)]) (.cons p2 (.cons p6323 .nil)) (by decide +kernel)
private theorem p16618159 : Nat.Prime 16618159 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (73, 1), (12647, 1)]) (.cons p2 (.cons p3 (.cons p73 (.cons p12647 .nil)))) (by decide +kernel)
private theorem p9472350631 : Nat.Prime 9472350631 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (19, 1), (16618159, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p16618159 .nil))))) (by decide +kernel)
private theorem row24330 : Covered 24330 24331 :=
  one (certified_pair (j:=24330) (d:=357) p9472349917 p9472350631 (by decide +kernel))
private theorem p4357 : Nat.Prime 4357 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (11, 2)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p2368282207 : Nat.Prime 2368282207 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (17, 1), (73, 2), (4357, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p73 (.cons p4357 .nil))))) (by decide +kernel)
private theorem p9473128829 : Nat.Prime 9473128829 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (2368282207, 1)]) (.cons p2 (.cons p2368282207 .nil)) (by decide +kernel)
private theorem p1579 : Nat.Prime 1579 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (263, 1)]) (.cons p2 (.cons p3 (.cons p263 .nil))) (by decide +kernel)
private theorem p16503709 : Nat.Prime 16503709 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (67, 1), (1579, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p67 (.cons p1579 .nil))))) (by decide +kernel)
private theorem p9473128967 : Nat.Prime 9473128967 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 1), (41, 1), (16503709, 1)]) (.cons p2 (.cons p7 (.cons p41 (.cons p16503709 .nil)))) (by decide +kernel)
private theorem row24331 : Covered 24331 24332 :=
  one (certified_pair (j:=24331) (d:=69) p9473128829 p9473128967 (by decide +kernel))
private theorem p1427 : Nat.Prime 1427 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (31, 1)]) (.cons p2 (.cons p23 (.cons p31 .nil))) (by decide +kernel)
private theorem p9473907227 : Nat.Prime 9473907227 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (199, 1), (1427, 1), (2383, 1)]) (.cons p2 (.cons p7 (.cons p199 (.cons p1427 (.cons p2383 .nil))))) (by decide +kernel)
private theorem p10399 : Nat.Prime 10399 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (1733, 1)]) (.cons p2 (.cons p3 (.cons p1733 .nil))) (by decide +kernel)
private theorem p3244489 : Nat.Prime 3244489 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (13, 1), (10399, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p10399 .nil)))) (by decide +kernel)
private theorem p9473907881 : Nat.Prime 9473907881 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 1), (73, 1), (3244489, 1)]) (.cons p2 (.cons p5 (.cons p73 (.cons p3244489 .nil)))) (by decide +kernel)
private theorem row24332 : Covered 24332 24333 :=
  one (certified_pair (j:=24332) (d:=327) p9473907227 p9473907881 (by decide +kernel))
private theorem p9791 : Nat.Prime 9791 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (11, 1), (89, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p89 .nil)))) (by decide +kernel)
private theorem p19583 : Nat.Prime 19583 :=
  certified_prime (a:=5) (f:=[(2, 1), (9791, 1)]) (.cons p2 (.cons p9791 .nil)) (by decide +kernel)
private theorem p26879 : Nat.Prime 26879 :=
  certified_prime (a:=13) (f:=[(2, 1), (89, 1), (151, 1)]) (.cons p2 (.cons p89 (.cons p151 .nil))) (by decide +kernel)
private theorem p9474686227 : Nat.Prime 9474686227 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (19583, 1), (26879, 1)]) (.cons p2 (.cons p3 (.cons p19583 (.cons p26879 .nil)))) (by decide +kernel)
private theorem p10657 : Nat.Prime 10657 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 2), (37, 1)]) (.cons p2 (.cons p3 (.cons p37 .nil))) (by decide +kernel)
private theorem p575479 : Nat.Prime 575479 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (10657, 1)]) (.cons p2 (.cons p3 (.cons p10657 .nil))) (by decide +kernel)
private theorem p9474686257 : Nat.Prime 9474686257 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 4), (3, 1), (7, 3), (575479, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p575479 .nil)))) (by decide +kernel)
private theorem row24333 : Covered 24333 24334 :=
  one (certified_pair (j:=24333) (d:=15) p9474686227 p9474686257 (by decide +kernel))
private theorem p709879 : Nat.Prime 709879 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (19, 1), (479, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 (.cons p479 .nil))))) (by decide +kernel)
private theorem p9475464893 : Nat.Prime 9475464893 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (47, 1), (71, 1), (709879, 1)]) (.cons p2 (.cons p47 (.cons p71 (.cons p709879 .nil)))) (by decide +kernel)
private theorem p9931 : Nat.Prime 9931 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (5, 1), (331, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p331 .nil)))) (by decide +kernel)
private theorem p7951 : Nat.Prime 7951 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 2), (53, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p53 .nil)))) (by decide +kernel)
private theorem p95413 : Nat.Prime 95413 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7951, 1)]) (.cons p2 (.cons p3 (.cons p7951 .nil))) (by decide +kernel)
private theorem p9475465031 : Nat.Prime 9475465031 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (9931, 1), (95413, 1)]) (.cons p2 (.cons p5 (.cons p9931 (.cons p95413 .nil)))) (by decide +kernel)
private theorem row24334 : Covered 24334 24335 :=
  one (certified_pair (j:=24334) (d:=69) p9475464893 p9475465031 (by decide +kernel))
private theorem p18637 : Nat.Prime 18637 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1553, 1)]) (.cons p2 (.cons p3 (.cons p1553 .nil))) (by decide +kernel)
private theorem p107684587 : Nat.Prime 107684587 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (107, 1), (18637, 1)]) (.cons p2 (.cons p3 (.cons p107 (.cons p18637 .nil)))) (by decide +kernel)
private theorem p9476243657 : Nat.Prime 9476243657 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (11, 1), (107684587, 1)]) (.cons p2 (.cons p11 (.cons p107684587 .nil))) (by decide +kernel)
private theorem p19339273 : Nat.Prime 19339273 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 2), (113, 1), (2377, 1)]) (.cons p2 (.cons p3 (.cons p113 (.cons p2377 .nil)))) (by decide +kernel)
private theorem p9476243771 : Nat.Prime 9476243771 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (7, 2), (19339273, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p19339273 .nil)))) (by decide +kernel)
private theorem row24335 : Covered 24335 24336 :=
  one (certified_pair (j:=24335) (d:=57) p9476243657 p9476243771 (by decide +kernel))
private theorem p829 : Nat.Prime 829 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p9477021889 : Nat.Prime 9477021889 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 6), (3, 2), (89, 1), (223, 1), (829, 1)]) (.cons p2 (.cons p3 (.cons p89 (.cons p223 (.cons p829 .nil))))) (by decide +kernel)
private theorem p78031 : Nat.Prime 78031 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 3), (5, 1), (17, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p4525799 : Nat.Prime 4525799 :=
  certified_prime (a:=13) (f:=[(2, 1), (29, 1), (78031, 1)]) (.cons p2 (.cons p29 (.cons p78031 .nil))) (by decide +kernel)
private theorem p9477023107 : Nat.Prime 9477023107 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (349, 1), (4525799, 1)]) (.cons p2 (.cons p3 (.cons p349 (.cons p4525799 .nil)))) (by decide +kernel)
private theorem row24336 : Covered 24336 24337 :=
  one (certified_pair (j:=24336) (d:=609) p9477021889 p9477023107 (by decide +kernel))
private theorem p4051 : Nat.Prime 4051 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 4), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p64817 : Nat.Prime 64817 :=
  certified_prime (a:=3) (f:=[(2, 4), (4051, 1)]) (.cons p2 (.cons p4051 .nil)) (by decide +kernel)
private theorem p1184725127 : Nat.Prime 1184725127 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (19, 1), (37, 1), (64817, 1)]) (.cons p2 (.cons p13 (.cons p19 (.cons p37 (.cons p64817 .nil))))) (by decide +kernel)
private theorem p9477801017 : Nat.Prime 9477801017 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (1184725127, 1)]) (.cons p2 (.cons p1184725127 .nil)) (by decide +kernel)
private theorem p4175243 : Nat.Prime 4175243 :=
  certified_prime (a:=2) (f:=[(2, 1), (1009, 1), (2069, 1)]) (.cons p2 (.cons p1009 (.cons p2069 .nil))) (by decide +kernel)
private theorem p9477801611 : Nat.Prime 9477801611 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (5, 1), (227, 1), (4175243, 1)]) (.cons p2 (.cons p5 (.cons p227 (.cons p4175243 .nil)))) (by decide +kernel)
private theorem row24337 : Covered 24337 24338 :=
  one (certified_pair (j:=24337) (d:=297) p9477801017 p9477801611 (by decide +kernel))
private theorem p1459141 : Nat.Prime 1459141 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (83, 1), (293, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p83 (.cons p293 .nil))))) (by decide +kernel)
private theorem p9478579937 : Nat.Prime 9478579937 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (7, 1), (29, 1), (1459141, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p1459141 .nil)))) (by decide +kernel)
private theorem p14479 : Nat.Prime 14479 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (19, 1), (127, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p127 .nil)))) (by decide +kernel)
private theorem p57917 : Nat.Prime 57917 :=
  certified_prime (a:=2) (f:=[(2, 2), (14479, 1)]) (.cons p2 (.cons p14479 .nil)) (by decide +kernel)
private theorem p9478580387 : Nat.Prime 9478580387 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (11, 1), (43, 1), (173, 1), (57917, 1)]) (.cons p2 (.cons p11 (.cons p43 (.cons p173 (.cons p57917 .nil))))) (by decide +kernel)
private theorem row24338 : Covered 24338 24339 :=
  one (certified_pair (j:=24338) (d:=225) p9478579937 p9478580387 (by decide +kernel))
private theorem p4057 : Nat.Prime 4057 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (13, 2)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p16229 : Nat.Prime 16229 :=
  certified_prime (a:=2) (f:=[(2, 2), (4057, 1)]) (.cons p2 (.cons p4057 .nil)) (by decide +kernel)
private theorem p1579893151 : Nat.Prime 1579893151 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (11, 1), (59, 1), (16229, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p59 (.cons p16229 .nil)))))) (by decide +kernel)
private theorem p9479358907 : Nat.Prime 9479358907 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (1579893151, 1)]) (.cons p2 (.cons p3 (.cons p1579893151 .nil))) (by decide +kernel)
private theorem p17839 : Nat.Prime 17839 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (991, 1)]) (.cons p2 (.cons p3 (.cons p991 .nil))) (by decide +kernel)
private theorem p9479359177 : Nat.Prime 9479359177 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 3), (3, 1), (7, 1), (3163, 1), (17839, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p3163 (.cons p17839 .nil))))) (by decide +kernel)
private theorem row24339 : Covered 24339 24340 :=
  one (certified_pair (j:=24339) (d:=135) p9479358907 p9479359177 (by decide +kernel))
private theorem p1093 : Nat.Prime 1093 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p3593 : Nat.Prime 3593 :=
  certified_prime (a:=3) (f:=[(2, 3), (449, 1)]) (.cons p2 (.cons p449 .nil)) (by decide +kernel)
private theorem p9480137687 : Nat.Prime 9480137687 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (17, 1), (71, 1), (1093, 1), (3593, 1)]) (.cons p2 (.cons p17 (.cons p71 (.cons p1093 (.cons p3593 .nil))))) (by decide +kernel)
private theorem p92381 : Nat.Prime 92381 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (31, 1), (149, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p149 .nil)))) (by decide +kernel)
private theorem p9480138221 : Nat.Prime 9480138221 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (733, 1), (92381, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p733 (.cons p92381 .nil))))) (by decide +kernel)
private theorem row24340 : Covered 24340 24341 :=
  one (certified_pair (j:=24340) (d:=267) p9480137687 p9480138221 (by decide +kernel))
private theorem p15791 : Nat.Prime 15791 :=
  certified_prime (a:=29) (f:=[(2, 1), (5, 1), (1579, 1)]) (.cons p2 (.cons p5 (.cons p1579 .nil))) (by decide +kernel)
private theorem p47404583 : Nat.Prime 47404583 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (79, 1), (15791, 1)]) (.cons p2 (.cons p19 (.cons p79 (.cons p15791 .nil)))) (by decide +kernel)
private theorem p94809167 : Nat.Prime 94809167 :=
  certified_prime (a:=5) (f:=[(2, 1), (47404583, 1)]) (.cons p2 (.cons p47404583 .nil)) (by decide +kernel)
private theorem p4740458351 : Nat.Prime 4740458351 :=
  certified_prime_with_fuel (fuel:=33) (a:=29) (f:=[(2, 1), (5, 2), (94809167, 1)]) (.cons p2 (.cons p5 (.cons p94809167 .nil))) (by decide +kernel)
private theorem p9480916703 : Nat.Prime 9480916703 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (4740458351, 1)]) (.cons p2 (.cons p4740458351 .nil)) (by decide +kernel)
private theorem p102077 : Nat.Prime 102077 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 2), (151, 1)]) (.cons p2 (.cons p13 (.cons p151 .nil))) (by decide +kernel)
private theorem p1837387 : Nat.Prime 1837387 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (102077, 1)]) (.cons p2 (.cons p3 (.cons p102077 .nil))) (by decide +kernel)
private theorem p55121611 : Nat.Prime 55121611 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (1837387, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1837387 .nil)))) (by decide +kernel)
private theorem p9480917093 : Nat.Prime 9480917093 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (43, 1), (55121611, 1)]) (.cons p2 (.cons p43 (.cons p55121611 .nil))) (by decide +kernel)
private theorem row24341 : Covered 24341 24342 :=
  one (certified_pair (j:=24341) (d:=195) p9480916703 p9480917093 (by decide +kernel))
private theorem p2083 : Nat.Prime 2083 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (347, 1)]) (.cons p2 (.cons p3 (.cons p347 .nil))) (by decide +kernel)
private theorem p3109 : Nat.Prime 3109 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p37 .nil)))) (by decide +kernel)
private theorem p12437 : Nat.Prime 12437 :=
  certified_prime (a:=2) (f:=[(2, 2), (3109, 1)]) (.cons p2 (.cons p3109 .nil)) (by decide +kernel)
private theorem p9481695187 : Nat.Prime 9481695187 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (61, 1), (2083, 1), (12437, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p2083 (.cons p12437 .nil))))) (by decide +kernel)
private theorem p1881289 : Nat.Prime 1881289 :=
  certified_prime (a:=26) (f:=[(2, 3), (3, 2), (17, 1), (29, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p29 (.cons p53 .nil))))) (by decide +kernel)
private theorem p9481696561 : Nat.Prime 9481696561 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 4), (3, 2), (5, 1), (7, 1), (1881289, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p1881289 .nil))))) (by decide +kernel)
private theorem row24342 : Covered 24342 24343 :=
  one (certified_pair (j:=24342) (d:=687) p9481695187 p9481696561 (by decide +kernel))
private theorem p128141549 : Nat.Prime 128141549 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (43, 1), (113, 1), (347, 1)]) (.cons p2 (.cons p19 (.cons p43 (.cons p113 (.cons p347 .nil))))) (by decide +kernel)
private theorem p9482474627 : Nat.Prime 9482474627 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (37, 1), (128141549, 1)]) (.cons p2 (.cons p37 (.cons p128141549 .nil))) (by decide +kernel)
private theorem p1051 : Nat.Prime 1051 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p2711 : Nat.Prime 2711 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (271, 1)]) (.cons p2 (.cons p5 (.cons p271 .nil))) (by decide +kernel)
private theorem p70487 : Nat.Prime 70487 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (2711, 1)]) (.cons p2 (.cons p13 (.cons p2711 .nil))) (by decide +kernel)
private theorem p9482475137 : Nat.Prime 9482475137 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 7), (1051, 1), (70487, 1)]) (.cons p2 (.cons p1051 (.cons p70487 .nil))) (by decide +kernel)
private theorem row24343 : Covered 24343 24344 :=
  one (certified_pair (j:=24343) (d:=255) p9482474627 p9482475137 (by decide +kernel))
private theorem p3011 : Nat.Prime 3011 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p43 .nil)))) (by decide +kernel)
private theorem p17692637 : Nat.Prime 17692637 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (113, 1), (3011, 1)]) (.cons p2 (.cons p13 (.cons p113 (.cons p3011 .nil)))) (by decide +kernel)
private theorem p9483253433 : Nat.Prime 9483253433 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (67, 1), (17692637, 1)]) (.cons p2 (.cons p67 (.cons p17692637 .nil))) (by decide +kernel)
private theorem p1063 : Nat.Prime 1063 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (59, 1)]) (.cons p2 (.cons p3 (.cons p59 .nil))) (by decide +kernel)
private theorem p4253 : Nat.Prime 4253 :=
  certified_prime (a:=2) (f:=[(2, 2), (1063, 1)]) (.cons p2 (.cons p1063 .nil)) (by decide +kernel)
private theorem p5309 : Nat.Prime 5309 :=
  certified_prime (a:=2) (f:=[(2, 2), (1327, 1)]) (.cons p2 (.cons p1327 .nil)) (by decide +kernel)
private theorem p135475063 : Nat.Prime 135475063 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (4253, 1), (5309, 1)]) (.cons p2 (.cons p3 (.cons p4253 (.cons p5309 .nil)))) (by decide +kernel)
private theorem p9483254411 : Nat.Prime 9483254411 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 1), (5, 1), (7, 1), (135475063, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p135475063 .nil)))) (by decide +kernel)
private theorem row24344 : Covered 24344 24345 :=
  one (certified_pair (j:=24344) (d:=489) p9483253433 p9483254411 (by decide +kernel))
private theorem p5779 : Nat.Prime 5779 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (107, 1)]) (.cons p2 (.cons p3 (.cons p107 .nil))) (by decide +kernel)
private theorem p39516803 : Nat.Prime 39516803 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (263, 1), (5779, 1)]) (.cons p2 (.cons p13 (.cons p263 (.cons p5779 .nil)))) (by decide +kernel)
private theorem p79033607 : Nat.Prime 79033607 :=
  certified_prime (a:=5) (f:=[(2, 1), (39516803, 1)]) (.cons p2 (.cons p39516803 .nil)) (by decide +kernel)
private theorem p9484032841 : Nat.Prime 9484032841 :=
  certified_prime_with_fuel (fuel:=34) (a:=35) (f:=[(2, 3), (3, 1), (5, 1), (79033607, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p79033607 .nil)))) (by decide +kernel)
private theorem p103393 : Nat.Prime 103393 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 2), (359, 1)]) (.cons p2 (.cons p3 (.cons p359 .nil))) (by decide +kernel)
private theorem p225810313 : Nat.Prime 225810313 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (7, 1), (13, 1), (103393, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p103393 .nil))))) (by decide +kernel)
private theorem p9484033147 : Nat.Prime 9484033147 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (225810313, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p225810313 .nil)))) (by decide +kernel)
private theorem row24345 : Covered 24345 24346 :=
  one (certified_pair (j:=24345) (d:=153) p9484032841 p9484033147 (by decide +kernel))
private theorem p296400359 : Nat.Prime 296400359 :=
  certified_prime (a:=13) (f:=[(2, 1), (29, 2), (313, 1), (563, 1)]) (.cons p2 (.cons p29 (.cons p313 (.cons p563 .nil)))) (by decide +kernel)
private theorem p9484811489 : Nat.Prime 9484811489 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (296400359, 1)]) (.cons p2 (.cons p296400359 .nil)) (by decide +kernel)
private theorem p11003263 : Nat.Prime 11003263 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (113, 1), (16229, 1)]) (.cons p2 (.cons p3 (.cons p113 (.cons p16229 .nil)))) (by decide +kernel)
private theorem p9484812707 : Nat.Prime 9484812707 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (431, 1), (11003263, 1)]) (.cons p2 (.cons p431 (.cons p11003263 .nil))) (by decide +kernel)
private theorem row24346 : Covered 24346 24347 :=
  one (certified_pair (j:=24346) (d:=609) p9484811489 p9484812707 (by decide +kernel))
private theorem p7829 : Nat.Prime 7829 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (103, 1)]) (.cons p2 (.cons p19 (.cons p103 .nil))) (by decide +kernel)
private theorem p297503 : Nat.Prime 297503 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (7829, 1)]) (.cons p2 (.cons p19 (.cons p7829 .nil))) (by decide +kernel)
private theorem p1785019 : Nat.Prime 1785019 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (297503, 1)]) (.cons p2 (.cons p3 (.cons p297503 .nil))) (by decide +kernel)
private theorem p9485590967 : Nat.Prime 9485590967 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (2657, 1), (1785019, 1)]) (.cons p2 (.cons p2657 (.cons p1785019 .nil))) (by decide +kernel)
private theorem p9485591501 : Nat.Prime 9485591501 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 3), (7, 2), (11, 1), (61, 1), (577, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p61 (.cons p577 .nil)))))) (by decide +kernel)
private theorem row24347 : Covered 24347 24348 :=
  one (certified_pair (j:=24347) (d:=267) p9485590967 p9485591501 (by decide +kernel))
private theorem p298201 : Nat.Prime 298201 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (5, 2), (7, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p71 .nil))))) (by decide +kernel)
private theorem p9486370213 : Nat.Prime 9486370213 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 2), (3, 1), (11, 1), (241, 1), (298201, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p241 (.cons p298201 .nil))))) (by decide +kernel)
private theorem p3919 : Nat.Prime 3919 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (653, 1)]) (.cons p2 (.cons p3 (.cons p653 .nil))) (by decide +kernel)
private theorem p40343 : Nat.Prime 40343 :=
  certified_prime (a:=5) (f:=[(2, 1), (23, 1), (877, 1)]) (.cons p2 (.cons p23 (.cons p877 .nil))) (by decide +kernel)
private theorem p80687 : Nat.Prime 80687 :=
  certified_prime (a:=5) (f:=[(2, 1), (40343, 1)]) (.cons p2 (.cons p40343 .nil)) (by decide +kernel)
private theorem p9486370591 : Nat.Prime 9486370591 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (3, 1), (5, 1), (3919, 1), (80687, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p3919 (.cons p80687 .nil))))) (by decide +kernel)
private theorem row24348 : Covered 24348 24349 :=
  one (certified_pair (j:=24348) (d:=189) p9486370213 p9486370591 (by decide +kernel))
private theorem p338826769 : Nat.Prime 338826769 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (7, 2), (71, 1), (2029, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p71 (.cons p2029 .nil))))) (by decide +kernel)
private theorem p9487149533 : Nat.Prime 9487149533 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (338826769, 1)]) (.cons p2 (.cons p7 (.cons p338826769 .nil))) (by decide +kernel)
private theorem p1547659 : Nat.Prime 1547659 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (71, 1), (173, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p71 (.cons p173 .nil))))) (by decide +kernel)
private theorem p9487149671 : Nat.Prime 9487149671 :=
  certified_prime_with_fuel (fuel:=34) (a:=17) (f:=[(2, 1), (5, 1), (613, 1), (1547659, 1)]) (.cons p2 (.cons p5 (.cons p613 (.cons p1547659 .nil)))) (by decide +kernel)
private theorem row24349 : Covered 24349 24350 :=
  one (certified_pair (j:=24349) (d:=69) p9487149533 p9487149671 (by decide +kernel))
private theorem p9487928699 : Nat.Prime 9487928699 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (73, 1), (137, 1), (347, 1), (1367, 1)]) (.cons p2 (.cons p73 (.cons p137 (.cons p347 (.cons p1367 .nil))))) (by decide +kernel)
private theorem p9487928969 : Nat.Prime 9487928969 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (7, 1), (211, 1), (271, 1), (2963, 1)]) (.cons p2 (.cons p7 (.cons p211 (.cons p271 (.cons p2963 .nil))))) (by decide +kernel)
private theorem row24350 : Covered 24350 24351 :=
  one (certified_pair (j:=24350) (d:=135) p9487928699 p9487928969 (by decide +kernel))
private theorem p9488707147 : Nat.Prime 9488707147 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 3), (12479, 1), (14081, 1)]) (.cons p2 (.cons p3 (.cons p12479 (.cons p14081 .nil)))) (by decide +kernel)
private theorem p105967 : Nat.Prime 105967 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (29, 2)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 .nil)))) (by decide +kernel)
private theorem p9488709049 : Nat.Prime 9488709049 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 3), (3, 1), (7, 1), (13, 1), (41, 1), (105967, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p41 (.cons p105967 .nil)))))) (by decide +kernel)
private theorem row24351 : Covered 24351 24352 :=
  one (certified_pair (j:=24351) (d:=951) p9488707147 p9488709049 (by decide +kernel))
private theorem p8423 : Nat.Prime 8423 :=
  certified_prime (a:=5) (f:=[(2, 1), (4211, 1)]) (.cons p2 (.cons p4211 .nil)) (by decide +kernel)
private theorem p140827 : Nat.Prime 140827 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 2), (479, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p479 .nil)))) (by decide +kernel)
private theorem p9489486569 : Nat.Prime 9489486569 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (8423, 1), (140827, 1)]) (.cons p2 (.cons p8423 (.cons p140827 .nil))) (by decide +kernel)
private theorem p334561 : Nat.Prime 334561 :=
  certified_prime (a:=21) (f:=[(2, 5), (3, 1), (5, 1), (17, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p41 .nil))))) (by decide +kernel)
private theorem p677820587 : Nat.Prime 677820587 :=
  certified_prime (a:=2) (f:=[(2, 1), (1013, 1), (334561, 1)]) (.cons p2 (.cons p1013 (.cons p334561 .nil))) (by decide +kernel)
private theorem p9489488219 : Nat.Prime 9489488219 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (677820587, 1)]) (.cons p2 (.cons p7 (.cons p677820587 .nil))) (by decide +kernel)
private theorem row24352 : Covered 24352 24353 :=
  one (certified_pair (j:=24352) (d:=825) p9489486569 p9489488219 (by decide +kernel))
private theorem p55201 : Nat.Prime 55201 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (5, 2), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 .nil)))) (by decide +kernel)
private theorem p9490266323 : Nat.Prime 9490266323 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (67, 1), (1283, 1), (55201, 1)]) (.cons p2 (.cons p67 (.cons p1283 (.cons p55201 .nil)))) (by decide +kernel)
private theorem p16633 : Nat.Prime 16633 :=
  certified_prime (a:=15) (f:=[(2, 3), (3, 3), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p66533 : Nat.Prime 66533 :=
  certified_prime (a:=2) (f:=[(2, 2), (16633, 1)]) (.cons p2 (.cons p16633 .nil)) (by decide +kernel)
private theorem p9490267121 : Nat.Prime 9490267121 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (5, 1), (1783, 1), (66533, 1)]) (.cons p2 (.cons p5 (.cons p1783 (.cons p66533 .nil)))) (by decide +kernel)
private theorem row24353 : Covered 24353 24354 :=
  one (certified_pair (j:=24353) (d:=399) p9490266323 p9490267121 (by decide +kernel))
private theorem p3547 : Nat.Prime 3547 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (197, 1)]) (.cons p2 (.cons p3 (.cons p197 .nil))) (by decide +kernel)
private theorem p21283 : Nat.Prime 21283 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (3547, 1)]) (.cons p2 (.cons p3 (.cons p3547 .nil))) (by decide +kernel)
private theorem p723623 : Nat.Prime 723623 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (21283, 1)]) (.cons p2 (.cons p17 (.cons p21283 .nil))) (by decide +kernel)
private theorem p1447247 : Nat.Prime 1447247 :=
  certified_prime (a:=5) (f:=[(2, 1), (723623, 1)]) (.cons p2 (.cons p723623 .nil)) (by decide +kernel)
private theorem p9491045827 : Nat.Prime 9491045827 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (1093, 1), (1447247, 1)]) (.cons p2 (.cons p3 (.cons p1093 (.cons p1447247 .nil)))) (by decide +kernel)
private theorem p9491046337 : Nat.Prime 9491046337 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 6), (3, 2), (67, 1), (331, 1), (743, 1)]) (.cons p2 (.cons p3 (.cons p67 (.cons p331 (.cons p743 .nil))))) (by decide +kernel)
private theorem row24354 : Covered 24354 24355 :=
  one (certified_pair (j:=24354) (d:=255) p9491045827 p9491046337 (by decide +kernel))
private theorem p13901 : Nat.Prime 13901 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (139, 1)]) (.cons p2 (.cons p5 (.cons p139 .nil))) (by decide +kernel)
private theorem p296619539 : Nat.Prime 296619539 :=
  certified_prime (a:=2) (f:=[(2, 1), (47, 1), (227, 1), (13901, 1)]) (.cons p2 (.cons p47 (.cons p227 (.cons p13901 .nil)))) (by decide +kernel)
private theorem p9491825249 : Nat.Prime 9491825249 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (296619539, 1)]) (.cons p2 (.cons p296619539 .nil)) (by decide +kernel)
private theorem p11057 : Nat.Prime 11057 :=
  certified_prime (a:=3) (f:=[(2, 4), (691, 1)]) (.cons p2 (.cons p691 .nil)) (by decide +kernel)
private theorem p66343 : Nat.Prime 66343 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (11057, 1)]) (.cons p2 (.cons p3 (.cons p11057 .nil))) (by decide +kernel)
private theorem p4745912849 : Nat.Prime 4745912849 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 4), (17, 1), (263, 1), (66343, 1)]) (.cons p2 (.cons p17 (.cons p263 (.cons p66343 .nil)))) (by decide +kernel)
private theorem p9491825699 : Nat.Prime 9491825699 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (4745912849, 1)]) (.cons p2 (.cons p4745912849 .nil)) (by decide +kernel)
private theorem row24355 : Covered 24355 24356 :=
  one (certified_pair (j:=24355) (d:=225) p9491825249 p9491825699 (by decide +kernel))
private theorem p7477 : Nat.Prime 7477 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p89 .nil)))) (by decide +kernel)
private theorem p5119 : Nat.Prime 5119 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (853, 1)]) (.cons p2 (.cons p3 (.cons p853 .nil))) (by decide +kernel)
private theorem p20477 : Nat.Prime 20477 :=
  certified_prime (a:=2) (f:=[(2, 2), (5119, 1)]) (.cons p2 (.cons p5119 .nil)) (by decide +kernel)
private theorem p9492604799 : Nat.Prime 9492604799 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 1), (31, 1), (7477, 1), (20477, 1)]) (.cons p2 (.cons p31 (.cons p7477 (.cons p20477 .nil)))) (by decide +kernel)
private theorem p9029 : Nat.Prime 9029 :=
  certified_prime (a:=2) (f:=[(2, 2), (37, 1), (61, 1)]) (.cons p2 (.cons p37 (.cons p61 .nil))) (by decide +kernel)
private theorem p18059 : Nat.Prime 18059 :=
  certified_prime (a:=2) (f:=[(2, 1), (9029, 1)]) (.cons p2 (.cons p9029 .nil)) (by decide +kernel)
private theorem p18773 : Nat.Prime 18773 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (19, 2)]) (.cons p2 (.cons p13 (.cons p19 .nil))) (by decide +kernel)
private theorem p9492604997 : Nat.Prime 9492604997 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (18059, 1), (18773, 1)]) (.cons p2 (.cons p7 (.cons p18059 (.cons p18773 .nil)))) (by decide +kernel)
private theorem row24356 : Covered 24356 24357 :=
  one (certified_pair (j:=24356) (d:=99) p9492604799 p9492604997 (by decide +kernel))
private theorem p21096409 : Nat.Prime 21096409 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (887, 1), (991, 1)]) (.cons p2 (.cons p3 (.cons p887 (.cons p991 .nil)))) (by decide +kernel)
private theorem p9493384051 : Nat.Prime 9493384051 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 2), (5, 2), (21096409, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p21096409 .nil)))) (by decide +kernel)
private theorem p212437 : Nat.Prime 212437 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (7, 1), (281, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p281 .nil)))) (by decide +kernel)
private theorem p9493384657 : Nat.Prime 9493384657 :=
  certified_prime_with_fuel (fuel:=34) (a:=15) (f:=[(2, 4), (3, 1), (7, 2), (19, 1), (212437, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p212437 .nil))))) (by decide +kernel)
private theorem row24357 : Covered 24357 24358 :=
  one (certified_pair (j:=24357) (d:=303) p9493384051 p9493384657 (by decide +kernel))
private theorem p9494163551 : Nat.Prime 9494163551 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (5, 2), (29, 1), (2237, 1), (2927, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p2237 (.cons p2927 .nil))))) (by decide +kernel)
private theorem p26417 : Nat.Prime 26417 :=
  certified_prime (a:=3) (f:=[(2, 4), (13, 1), (127, 1)]) (.cons p2 (.cons p13 (.cons p127 .nil))) (by decide +kernel)
private theorem p89849 : Nat.Prime 89849 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (1021, 1)]) (.cons p2 (.cons p11 (.cons p1021 .nil))) (by decide +kernel)
private theorem p9494164133 : Nat.Prime 9494164133 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (26417, 1), (89849, 1)]) (.cons p2 (.cons p26417 (.cons p89849 .nil))) (by decide +kernel)
private theorem row24358 : Covered 24358 24359 :=
  one (certified_pair (j:=24358) (d:=291) p9494163551 p9494164133 (by decide +kernel))
private theorem p2417 : Nat.Prime 2417 :=
  certified_prime (a:=3) (f:=[(2, 4), (151, 1)]) (.cons p2 (.cons p151 .nil)) (by decide +kernel)
private theorem p9494942801 : Nat.Prime 9494942801 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 4), (5, 2), (7, 1), (23, 1), (61, 1), (2417, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p23 (.cons p61 (.cons p2417 .nil)))))) (by decide +kernel)
private theorem p4561 : Nat.Prime 4561 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (5, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p128310053 : Nat.Prime 128310053 :=
  certified_prime (a:=3) (f:=[(2, 2), (13, 1), (541, 1), (4561, 1)]) (.cons p2 (.cons p13 (.cons p541 (.cons p4561 .nil)))) (by decide +kernel)
private theorem p9494943923 : Nat.Prime 9494943923 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (37, 1), (128310053, 1)]) (.cons p2 (.cons p37 (.cons p128310053 .nil))) (by decide +kernel)
private theorem row24359 : Covered 24359 24360 :=
  one (certified_pair (j:=24359) (d:=561) p9494942801 p9494943923 (by decide +kernel))
private theorem p4534729 : Nat.Prime 4534729 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (11, 1), (89, 1), (193, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p89 (.cons p193 .nil))))) (by decide +kernel)
private theorem p9495722527 : Nat.Prime 9495722527 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (349, 1), (4534729, 1)]) (.cons p2 (.cons p3 (.cons p349 (.cons p4534729 .nil)))) (by decide +kernel)
private theorem p59497 : Nat.Prime 59497 :=
  certified_prime (a:=15) (f:=[(2, 3), (3, 1), (37, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p67 .nil)))) (by decide +kernel)
private theorem p4521773 : Nat.Prime 4521773 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (59497, 1)]) (.cons p2 (.cons p19 (.cons p59497 .nil))) (by decide +kernel)
private theorem p9495723301 : Nat.Prime 9495723301 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 2), (3, 1), (5, 2), (7, 1), (4521773, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p4521773 .nil))))) (by decide +kernel)
private theorem row24360 : Covered 24360 24361 :=
  one (certified_pair (j:=24360) (d:=387) p9495722527 p9495723301 (by decide +kernel))
private theorem p7001 : Nat.Prime 7001 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 3), (7, 1)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p1064153 : Nat.Prime 1064153 :=
  certified_prime (a:=3) (f:=[(2, 3), (19, 1), (7001, 1)]) (.cons p2 (.cons p19 (.cons p7001 .nil))) (by decide +kernel)
private theorem p9496501373 : Nat.Prime 9496501373 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (23, 1), (97, 1), (1064153, 1)]) (.cons p2 (.cons p23 (.cons p97 (.cons p1064153 .nil)))) (by decide +kernel)
private theorem p4748251811 : Nat.Prime 4748251811 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (17, 1), (19, 1), (37, 1), (67, 1), (593, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p19 (.cons p37 (.cons p67 (.cons p593 .nil))))))) (by decide +kernel)
private theorem p9496503623 : Nat.Prime 9496503623 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (4748251811, 1)]) (.cons p2 (.cons p4748251811 .nil)) (by decide +kernel)
private theorem row24361 : Covered 24361 24362 :=
  one (certified_pair (j:=24361) (d:=1125) p9496501373 p9496503623 (by decide +kernel))
private theorem p19753 : Nat.Prime 19753 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (823, 1)]) (.cons p2 (.cons p3 (.cons p823 .nil))) (by decide +kernel)
private theorem p9497281907 : Nat.Prime 9497281907 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 1), (61, 1), (563, 1), (19753, 1)]) (.cons p2 (.cons p7 (.cons p61 (.cons p563 (.cons p19753 .nil))))) (by decide +kernel)
private theorem p4339 : Nat.Prime 4339 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 2), (241, 1)]) (.cons p2 (.cons p3 (.cons p241 .nil))) (by decide +kernel)
private theorem p130171 : Nat.Prime 130171 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (4339, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p4339 .nil)))) (by decide +kernel)
private theorem p1562053 : Nat.Prime 1562053 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (130171, 1)]) (.cons p2 (.cons p3 (.cons p130171 .nil))) (by decide +kernel)
private theorem p118716029 : Nat.Prime 118716029 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (1562053, 1)]) (.cons p2 (.cons p19 (.cons p1562053 .nil))) (by decide +kernel)
private theorem p9497282321 : Nat.Prime 9497282321 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (5, 1), (118716029, 1)]) (.cons p2 (.cons p5 (.cons p118716029 .nil))) (by decide +kernel)
private theorem row24362 : Covered 24362 24363 :=
  one (certified_pair (j:=24362) (d:=207) p9497281907 p9497282321 (by decide +kernel))
private theorem p299983 : Nat.Prime 299983 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 2), (173, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p173 .nil)))) (by decide +kernel)
private theorem p9498061747 : Nat.Prime 9498061747 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (1759, 1), (299983, 1)]) (.cons p2 (.cons p3 (.cons p1759 (.cons p299983 .nil)))) (by decide +kernel)
private theorem p2161 : Nat.Prime 2161 :=
  certified_prime (a:=23) (f:=[(2, 4), (3, 3), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p9498061777 : Nat.Prime 9498061777 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 4), (3, 1), (7, 1), (103, 1), (127, 1), (2161, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p103 (.cons p127 (.cons p2161 .nil)))))) (by decide +kernel)
private theorem row24363 : Covered 24363 24364 :=
  one (certified_pair (j:=24363) (d:=15) p9498061747 p9498061777 (by decide +kernel))
private theorem p2939 : Nat.Prime 2939 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (113, 1)]) (.cons p2 (.cons p13 (.cons p113 .nil))) (by decide +kernel)
private theorem p5879 : Nat.Prime 5879 :=
  certified_prime (a:=11) (f:=[(2, 1), (2939, 1)]) (.cons p2 (.cons p2939 .nil)) (by decide +kernel)
private theorem p36721 : Nat.Prime 36721 :=
  certified_prime (a:=37) (f:=[(2, 4), (3, 3), (5, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p9498841397 : Nat.Prime 9498841397 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (11, 1), (5879, 1), (36721, 1)]) (.cons p2 (.cons p11 (.cons p5879 (.cons p36721 .nil)))) (by decide +kernel)
private theorem p309469 : Nat.Prime 309469 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (17, 1), (37, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p37 (.cons p41 .nil))))) (by decide +kernel)
private theorem p9498841487 : Nat.Prime 9498841487 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (103, 1), (149, 1), (309469, 1)]) (.cons p2 (.cons p103 (.cons p149 (.cons p309469 .nil)))) (by decide +kernel)
private theorem row24364 : Covered 24364 24365 :=
  one (certified_pair (j:=24364) (d:=45) p9498841397 p9498841487 (by decide +kernel))
private theorem p1787 : Nat.Prime 1787 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (47, 1)]) (.cons p2 (.cons p19 (.cons p47 .nil))) (by decide +kernel)
private theorem p10223 : Nat.Prime 10223 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (269, 1)]) (.cons p2 (.cons p19 (.cons p269 .nil))) (by decide +kernel)
private theorem p9499620521 : Nat.Prime 9499620521 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 1), (13, 1), (1787, 1), (10223, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p1787 (.cons p10223 .nil))))) (by decide +kernel)
private theorem p10529 : Nat.Prime 10529 :=
  certified_prime (a:=3) (f:=[(2, 5), (7, 1), (47, 1)]) (.cons p2 (.cons p7 (.cons p47 .nil))) (by decide +kernel)
private theorem p1319 : Nat.Prime 1319 :=
  certified_prime (a:=13) (f:=[(2, 1), (659, 1)]) (.cons p2 (.cons p659 .nil)) (by decide +kernel)
private theorem p23743 : Nat.Prime 23743 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (1319, 1)]) (.cons p2 (.cons p3 (.cons p1319 .nil))) (by decide +kernel)
private theorem p9499621787 : Nat.Prime 9499621787 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (19, 1), (10529, 1), (23743, 1)]) (.cons p2 (.cons p19 (.cons p10529 (.cons p23743 .nil)))) (by decide +kernel)
private theorem row24365 : Covered 24365 24366 :=
  one (certified_pair (j:=24365) (d:=633) p9499620521 p9499621787 (by decide +kernel))
private theorem p196769 : Nat.Prime 196769 :=
  certified_prime (a:=3) (f:=[(2, 5), (11, 1), (13, 1), (43, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p43 .nil)))) (by decide +kernel)
private theorem p9500400859 : Nat.Prime 9500400859 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (619, 1), (196769, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p619 (.cons p196769 .nil))))) (by decide +kernel)
private theorem p9500400937 : Nat.Prime 9500400937 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (3, 2), (13, 1), (41, 1), (281, 1), (881, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p41 (.cons p281 (.cons p881 .nil)))))) (by decide +kernel)
private theorem row24366 : Covered 24366 24367 :=
  one (certified_pair (j:=24366) (d:=39) p9500400859 p9500400937 (by decide +kernel))
private theorem p9501180497 : Nat.Prime 9501180497 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (461, 1), (541, 1), (2381, 1)]) (.cons p2 (.cons p461 (.cons p541 (.cons p2381 .nil)))) (by decide +kernel)
private theorem p204107 : Nat.Prime 204107 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (61, 1), (239, 1)]) (.cons p2 (.cons p7 (.cons p61 (.cons p239 .nil)))) (by decide +kernel)
private theorem p9501180851 : Nat.Prime 9501180851 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 1), (5, 2), (7, 2), (19, 1), (204107, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p19 (.cons p204107 .nil))))) (by decide +kernel)
private theorem row24367 : Covered 24367 24368 :=
  one (certified_pair (j:=24367) (d:=177) p9501180497 p9501180851 (by decide +kernel))
private theorem p1223 : Nat.Prime 1223 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (47, 1)]) (.cons p2 (.cons p13 (.cons p47 .nil))) (by decide +kernel)
private theorem p2447 : Nat.Prime 2447 :=
  certified_prime (a:=5) (f:=[(2, 1), (1223, 1)]) (.cons p2 (.cons p1223 .nil)) (by decide +kernel)
private theorem p9501960383 : Nat.Prime 9501960383 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (17, 1), (19, 1), (2447, 1), (6011, 1)]) (.cons p2 (.cons p17 (.cons p19 (.cons p2447 (.cons p6011 .nil))))) (by decide +kernel)
private theorem p2423969 : Nat.Prime 2423969 :=
  certified_prime (a:=3) (f:=[(2, 5), (211, 1), (359, 1)]) (.cons p2 (.cons p211 (.cons p359 .nil))) (by decide +kernel)
private theorem p4847939 : Nat.Prime 4847939 :=
  certified_prime (a:=2) (f:=[(2, 1), (2423969, 1)]) (.cons p2 (.cons p2423969 .nil)) (by decide +kernel)
private theorem p67871147 : Nat.Prime 67871147 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (4847939, 1)]) (.cons p2 (.cons p7 (.cons p4847939 .nil))) (by decide +kernel)
private theorem p9501960581 : Nat.Prime 9501960581 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (67871147, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p67871147 .nil)))) (by decide +kernel)
private theorem row24368 : Covered 24368 24369 :=
  one (certified_pair (j:=24368) (d:=99) p9501960383 p9501960581 (by decide +kernel))
private theorem p3557 : Nat.Prime 3557 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (127, 1)]) (.cons p2 (.cons p7 (.cons p127 .nil))) (by decide +kernel)
private theorem p19314511 : Nat.Prime 19314511 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (181, 1), (3557, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p181 (.cons p3557 .nil))))) (by decide +kernel)
private theorem p9502739413 : Nat.Prime 9502739413 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 2), (3, 1), (41, 1), (19314511, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p19314511 .nil)))) (by decide +kernel)
private theorem p7918951 : Nat.Prime 7918951 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 2), (13, 1), (31, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p31 (.cons p131 .nil)))))) (by decide +kernel)
private theorem p316758041 : Nat.Prime 316758041 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (7918951, 1)]) (.cons p2 (.cons p5 (.cons p7918951 .nil))) (by decide +kernel)
private theorem p9502741231 : Nat.Prime 9502741231 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (316758041, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p316758041 .nil)))) (by decide +kernel)
private theorem row24369 : Covered 24369 24370 :=
  one (certified_pair (j:=24369) (d:=909) p9502739413 p9502741231 (by decide +kernel))
private theorem p24373 : Nat.Prime 24373 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 2), (677, 1)]) (.cons p2 (.cons p3 (.cons p677 .nil))) (by decide +kernel)
private theorem p9503520161 : Nat.Prime 9503520161 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 5), (5, 1), (2437, 1), (24373, 1)]) (.cons p2 (.cons p5 (.cons p2437 (.cons p24373 .nil)))) (by decide +kernel)
private theorem p9503520227 : Nat.Prime 9503520227 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (29, 1), (37, 1), (47, 1), (59, 1), (1597, 1)]) (.cons p2 (.cons p29 (.cons p37 (.cons p47 (.cons p59 (.cons p1597 .nil)))))) (by decide +kernel)
private theorem row24370 : Covered 24370 24371 :=
  one (certified_pair (j:=24370) (d:=33) p9503520161 p9503520227 (by decide +kernel))
private theorem p64333 : Nat.Prime 64333 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (1787, 1)]) (.cons p2 (.cons p3 (.cons p1787 .nil))) (by decide +kernel)
private theorem p9504300089 : Nat.Prime 9504300089 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (59, 1), (313, 1), (64333, 1)]) (.cons p2 (.cons p59 (.cons p313 (.cons p64333 .nil)))) (by decide +kernel)
private theorem p27791 : Nat.Prime 27791 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (397, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p397 .nil)))) (by decide +kernel)
private theorem p21899309 : Nat.Prime 21899309 :=
  certified_prime (a:=2) (f:=[(2, 2), (197, 1), (27791, 1)]) (.cons p2 (.cons p197 (.cons p27791 .nil))) (by decide +kernel)
private theorem p9504300107 : Nat.Prime 9504300107 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 1), (31, 1), (21899309, 1)]) (.cons p2 (.cons p7 (.cons p31 (.cons p21899309 .nil)))) (by decide +kernel)
private theorem row24371 : Covered 24371 24372 :=
  one (certified_pair (j:=24371) (d:=9) p9504300089 p9504300107 (by decide +kernel))
private theorem p6199 : Nat.Prime 6199 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1033, 1)]) (.cons p2 (.cons p3 (.cons p1033 .nil))) (by decide +kernel)
private theorem p61991 : Nat.Prime 61991 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (6199, 1)]) (.cons p2 (.cons p5 (.cons p6199 .nil))) (by decide +kernel)
private theorem p9505080031 : Nat.Prime 9505080031 :=
  certified_prime_with_fuel (fuel:=34) (a:=15) (f:=[(2, 1), (3, 1), (5, 1), (19, 1), (269, 1), (61991, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p269 (.cons p61991 .nil)))))) (by decide +kernel)
private theorem p16249 : Nat.Prime 16249 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 1), (677, 1)]) (.cons p2 (.cons p3 (.cons p677 .nil))) (by decide +kernel)
private theorem p9505080037 : Nat.Prime 9505080037 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 2), (16249, 2)]) (.cons p2 (.cons p3 (.cons p16249 .nil))) (by decide +kernel)
private theorem row24372 : Covered 24372 24373 :=
  one (certified_pair (j:=24372) (d:=3) p9505080031 p9505080037 (by decide +kernel))
private theorem p2777 : Nat.Prime 2777 :=
  certified_prime (a:=3) (f:=[(2, 3), (347, 1)]) (.cons p2 (.cons p347 .nil)) (by decide +kernel)
private theorem p77797 : Nat.Prime 77797 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (2161, 1)]) (.cons p2 (.cons p3 (.cons p2161 .nil))) (by decide +kernel)
private theorem p9505859837 : Nat.Prime 9505859837 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (11, 1), (2777, 1), (77797, 1)]) (.cons p2 (.cons p11 (.cons p2777 (.cons p77797 .nil)))) (by decide +kernel)
private theorem p11113 : Nat.Prime 11113 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (463, 1)]) (.cons p2 (.cons p3 (.cons p463 .nil))) (by decide +kernel)
private theorem p9505860167 : Nat.Prime 9505860167 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (11, 1), (59, 1), (659, 1), (11113, 1)]) (.cons p2 (.cons p11 (.cons p59 (.cons p659 (.cons p11113 .nil))))) (by decide +kernel)
private theorem row24373 : Covered 24373 24374 :=
  one (certified_pair (j:=24373) (d:=165) p9505859837 p9505860167 (by decide +kernel))
private theorem p100493 : Nat.Prime 100493 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (37, 1), (97, 1)]) (.cons p2 (.cons p7 (.cons p37 (.cons p97 .nil)))) (by decide +kernel)
private theorem p4421693 : Nat.Prime 4421693 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (100493, 1)]) (.cons p2 (.cons p11 (.cons p100493 .nil))) (by decide +kernel)
private theorem p9506639951 : Nat.Prime 9506639951 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 2), (43, 1), (4421693, 1)]) (.cons p2 (.cons p5 (.cons p43 (.cons p4421693 .nil)))) (by decide +kernel)
private theorem p2009011 : Nat.Prime 2009011 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (167, 1), (401, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p167 (.cons p401 .nil))))) (by decide +kernel)
private theorem p9506640053 : Nat.Prime 9506640053 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (13, 2), (2009011, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p2009011 .nil)))) (by decide +kernel)
private theorem row24374 : Covered 24374 24375 :=
  one (certified_pair (j:=24374) (d:=51) p9506639951 p9506640053 (by decide +kernel))
private theorem p2129 : Nat.Prime 2129 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (19, 1)]) (.cons p2 (.cons p7 (.cons p19 .nil))) (by decide +kernel)
private theorem p9507419947 : Nat.Prime 9507419947 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (3, 2), (31, 1), (53, 1), (151, 1), (2129, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p53 (.cons p151 (.cons p2129 .nil)))))) (by decide +kernel)
private theorem p654781 : Nat.Prime 654781 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (1559, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p1559 .nil))))) (by decide +kernel)
private theorem p9507420121 : Nat.Prime 9507420121 :=
  certified_prime_with_fuel (fuel:=34) (a:=14) (f:=[(2, 3), (3, 1), (5, 1), (11, 2), (654781, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p654781 .nil))))) (by decide +kernel)
private theorem row24375 : Covered 24375 24376 :=
  one (certified_pair (j:=24375) (d:=87) p9507419947 p9507420121 (by decide +kernel))
private theorem p18131 : Nat.Prime 18131 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 2), (37, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p37 .nil)))) (by decide +kernel)
private theorem p1232909 : Nat.Prime 1232909 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (18131, 1)]) (.cons p2 (.cons p17 (.cons p18131 .nil))) (by decide +kernel)
private theorem p2465819 : Nat.Prime 2465819 :=
  certified_prime (a:=2) (f:=[(2, 1), (1232909, 1)]) (.cons p2 (.cons p1232909 .nil)) (by decide +kernel)
private theorem p4931639 : Nat.Prime 4931639 :=
  certified_prime (a:=11) (f:=[(2, 1), (2465819, 1)]) (.cons p2 (.cons p2465819 .nil)) (by decide +kernel)
private theorem p9508199993 : Nat.Prime 9508199993 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (241, 1), (4931639, 1)]) (.cons p2 (.cons p241 (.cons p4931639 .nil))) (by decide +kernel)
private theorem p139033 : Nat.Prime 139033 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (1931, 1)]) (.cons p2 (.cons p3 (.cons p1931 .nil))) (by decide +kernel)
private theorem p834199 : Nat.Prime 834199 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (139033, 1)]) (.cons p2 (.cons p3 (.cons p139033 .nil))) (by decide +kernel)
private theorem p9508200203 : Nat.Prime 9508200203 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (41, 1), (139, 1), (834199, 1)]) (.cons p2 (.cons p41 (.cons p139 (.cons p834199 .nil)))) (by decide +kernel)
private theorem row24376 : Covered 24376 24377 :=
  one (certified_pair (j:=24376) (d:=105) p9508199993 p9508200203 (by decide +kernel))
private theorem p177043 : Nat.Prime 177043 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (19, 1), (1553, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p1553 .nil)))) (by decide +kernel)
private theorem p9508979531 : Nat.Prime 9508979531 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (41, 1), (131, 1), (177043, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p131 (.cons p177043 .nil))))) (by decide +kernel)
private theorem p2371 : Nat.Prime 2371 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p79 .nil)))) (by decide +kernel)
private theorem p125329 : Nat.Prime 125329 :=
  certified_prime (a:=22) (f:=[(2, 4), (3, 1), (7, 1), (373, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p373 .nil)))) (by decide +kernel)
private theorem p501317 : Nat.Prime 501317 :=
  certified_prime (a:=2) (f:=[(2, 2), (125329, 1)]) (.cons p2 (.cons p125329 .nil)) (by decide +kernel)
private theorem p9508980857 : Nat.Prime 9508980857 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (2371, 1), (501317, 1)]) (.cons p2 (.cons p2371 (.cons p501317 .nil))) (by decide +kernel)
private theorem row24377 : Covered 24377 24378 :=
  one (certified_pair (j:=24377) (d:=663) p9508979531 p9508980857 (by decide +kernel))
private theorem p9509760193 : Nat.Prime 9509760193 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 6), (3, 1), (83, 1), (263, 1), (2269, 1)]) (.cons p2 (.cons p3 (.cons p83 (.cons p263 (.cons p2269 .nil))))) (by decide +kernel)
private theorem p2348089 : Nat.Prime 2348089 :=
  certified_prime (a:=19) (f:=[(2, 3), (3, 1), (227, 1), (431, 1)]) (.cons p2 (.cons p3 (.cons p227 (.cons p431 .nil)))) (by decide +kernel)
private theorem p9509760451 : Nat.Prime 9509760451 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 4), (5, 2), (2348089, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2348089 .nil)))) (by decide +kernel)
private theorem row24378 : Covered 24378 24379 :=
  one (certified_pair (j:=24378) (d:=129) p9509760193 p9509760451 (by decide +kernel))
private theorem p25704163 : Nat.Prime 25704163 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (11, 1), (109, 1), (397, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p109 (.cons p397 .nil))))) (by decide +kernel)
private theorem p9510540311 : Nat.Prime 9510540311 :=
  certified_prime_with_fuel (fuel:=34) (a:=17) (f:=[(2, 1), (5, 1), (37, 1), (25704163, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p25704163 .nil)))) (by decide +kernel)
private theorem p55293841 : Nat.Prime 55293841 :=
  certified_prime (a:=19) (f:=[(2, 4), (3, 4), (5, 1), (7, 1), (23, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p23 (.cons p53 .nil)))))) (by decide +kernel)
private theorem p9510540653 : Nat.Prime 9510540653 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (43, 1), (55293841, 1)]) (.cons p2 (.cons p43 (.cons p55293841 .nil))) (by decide +kernel)
private theorem row24379 : Covered 24379 24380 :=
  one (certified_pair (j:=24379) (d:=171) p9510540311 p9510540653 (by decide +kernel))
private theorem p4289 : Nat.Prime 4289 :=
  certified_prime (a:=3) (f:=[(2, 6), (67, 1)]) (.cons p2 (.cons p67 .nil)) (by decide +kernel)
private theorem p308809 : Nat.Prime 308809 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (4289, 1)]) (.cons p2 (.cons p3 (.cons p4289 .nil))) (by decide +kernel)
private theorem p3088091 : Nat.Prime 3088091 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (308809, 1)]) (.cons p2 (.cons p5 (.cons p308809 .nil))) (by decide +kernel)
private theorem p9511320281 : Nat.Prime 9511320281 :=
  certified_prime_with_fuel (fuel:=34) (a:=12) (f:=[(2, 3), (5, 1), (7, 1), (11, 1), (3088091, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p3088091 .nil))))) (by decide +kernel)
private theorem p4967 : Nat.Prime 4967 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (191, 1)]) (.cons p2 (.cons p13 (.cons p191 .nil))) (by decide +kernel)
private theorem p745051 : Nat.Prime 745051 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (4967, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p4967 .nil)))) (by decide +kernel)
private theorem p9511321067 : Nat.Prime 9511321067 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (13, 1), (491, 1), (745051, 1)]) (.cons p2 (.cons p13 (.cons p491 (.cons p745051 .nil)))) (by decide +kernel)
private theorem row24380 : Covered 24380 24381 :=
  one (certified_pair (j:=24380) (d:=393) p9511320281 p9511321067 (by decide +kernel))
private theorem p485113 : Nat.Prime 485113 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (17, 1), (29, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p29 (.cons p41 .nil))))) (by decide +kernel)
private theorem p1940453 : Nat.Prime 1940453 :=
  certified_prime (a:=2) (f:=[(2, 2), (485113, 1)]) (.cons p2 (.cons p485113 .nil)) (by decide +kernel)
private theorem p9512100607 : Nat.Prime 9512100607 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (19, 1), (43, 1), (1940453, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p43 (.cons p1940453 .nil))))) (by decide +kernel)
private theorem p9512101189 : Nat.Prime 9512101189 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 4), (17, 1), (41, 1), (73, 1), (577, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p41 (.cons p73 (.cons p577 .nil)))))) (by decide +kernel)
private theorem row24381 : Covered 24381 24382 :=
  one (certified_pair (j:=24381) (d:=291) p9512100607 p9512101189 (by decide +kernel))
private theorem p16301 : Nat.Prime 16301 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (163, 1)]) (.cons p2 (.cons p5 (.cons p163 .nil))) (by decide +kernel)
private theorem p1108469 : Nat.Prime 1108469 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (16301, 1)]) (.cons p2 (.cons p17 (.cons p16301 .nil))) (by decide +kernel)
private theorem p9512880959 : Nat.Prime 9512880959 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (7, 1), (613, 1), (1108469, 1)]) (.cons p2 (.cons p7 (.cons p613 (.cons p1108469 .nil)))) (by decide +kernel)
private theorem p2378220337 : Nat.Prime 2378220337 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 2), (101, 2), (1619, 1)]) (.cons p2 (.cons p3 (.cons p101 (.cons p1619 .nil)))) (by decide +kernel)
private theorem p9512881349 : Nat.Prime 9512881349 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (2378220337, 1)]) (.cons p2 (.cons p2378220337 .nil)) (by decide +kernel)
private theorem row24382 : Covered 24382 24383 :=
  one (certified_pair (j:=24382) (d:=195) p9512880959 p9512881349 (by decide +kernel))
private theorem p5717 : Nat.Prime 5717 :=
  certified_prime (a:=2) (f:=[(2, 2), (1429, 1)]) (.cons p2 (.cons p1429 .nil)) (by decide +kernel)
private theorem p388757 : Nat.Prime 388757 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (5717, 1)]) (.cons p2 (.cons p17 (.cons p5717 .nil))) (by decide +kernel)
private theorem p250359509 : Nat.Prime 250359509 :=
  certified_prime (a:=10) (f:=[(2, 2), (7, 1), (23, 1), (388757, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p388757 .nil)))) (by decide +kernel)
private theorem p9513661343 : Nat.Prime 9513661343 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (19, 1), (250359509, 1)]) (.cons p2 (.cons p19 (.cons p250359509 .nil))) (by decide +kernel)
private theorem p16033 : Nat.Prime 16033 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (167, 1)]) (.cons p2 (.cons p3 (.cons p167 .nil))) (by decide +kernel)
private theorem p7417 : Nat.Prime 7417 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (103, 1)]) (.cons p2 (.cons p3 (.cons p103 .nil))) (by decide +kernel)
private theorem p29669 : Nat.Prime 29669 :=
  certified_prime (a:=2) (f:=[(2, 2), (7417, 1)]) (.cons p2 (.cons p7417 .nil)) (by decide +kernel)
private theorem p9513661541 : Nat.Prime 9513661541 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (16033, 1), (29669, 1)]) (.cons p2 (.cons p5 (.cons p16033 (.cons p29669 .nil)))) (by decide +kernel)
private theorem row24383 : Covered 24383 24384 :=
  one (certified_pair (j:=24383) (d:=99) p9513661343 p9513661541 (by decide +kernel))
private theorem p249017 : Nat.Prime 249017 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (1831, 1)]) (.cons p2 (.cons p17 (.cons p1831 .nil))) (by decide +kernel)
private theorem p9514441537 : Nat.Prime 9514441537 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 6), (3, 1), (199, 1), (249017, 1)]) (.cons p2 (.cons p3 (.cons p199 (.cons p249017 .nil)))) (by decide +kernel)
private theorem p3389 : Nat.Prime 3389 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (11, 2)]) (.cons p2 (.cons p7 (.cons p11 .nil))) (by decide +kernel)
private theorem p13325549 : Nat.Prime 13325549 :=
  certified_prime (a:=2) (f:=[(2, 2), (983, 1), (3389, 1)]) (.cons p2 (.cons p983 (.cons p3389 .nil))) (by decide +kernel)
private theorem p9514441987 : Nat.Prime 9514441987 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (17, 1), (13325549, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p13325549 .nil))))) (by decide +kernel)
private theorem row24384 : Covered 24384 24385 :=
  one (certified_pair (j:=24384) (d:=225) p9514441537 p9514441987 (by decide +kernel))
private theorem p5231 : Nat.Prime 5231 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (523, 1)]) (.cons p2 (.cons p5 (.cons p523 .nil))) (by decide +kernel)
private theorem p10463 : Nat.Prime 10463 :=
  certified_prime (a:=5) (f:=[(2, 1), (5231, 1)]) (.cons p2 (.cons p5231 .nil)) (by decide +kernel)
private theorem p4038719 : Nat.Prime 4038719 :=
  certified_prime (a:=11) (f:=[(2, 1), (193, 1), (10463, 1)]) (.cons p2 (.cons p193 (.cons p10463 .nil))) (by decide +kernel)
private theorem p4757610983 : Nat.Prime 4757610983 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (19, 1), (31, 1), (4038719, 1)]) (.cons p2 (.cons p19 (.cons p31 (.cons p4038719 .nil)))) (by decide +kernel)
private theorem p9515221967 : Nat.Prime 9515221967 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (4757610983, 1)]) (.cons p2 (.cons p4757610983 .nil)) (by decide +kernel)
private theorem p281849 : Nat.Prime 281849 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 2), (719, 1)]) (.cons p2 (.cons p7 (.cons p719 .nil))) (by decide +kernel)
private theorem p475761113 : Nat.Prime 475761113 :=
  certified_prime (a:=3) (f:=[(2, 3), (211, 1), (281849, 1)]) (.cons p2 (.cons p211 (.cons p281849 .nil))) (by decide +kernel)
private theorem p9515222261 : Nat.Prime 9515222261 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 2), (5, 1), (475761113, 1)]) (.cons p2 (.cons p5 (.cons p475761113 .nil))) (by decide +kernel)
private theorem row24385 : Covered 24385 24386 :=
  one (certified_pair (j:=24385) (d:=147) p9515221967 p9515222261 (by decide +kernel))
private theorem p132299 : Nat.Prime 132299 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (2281, 1)]) (.cons p2 (.cons p29 (.cons p2281 .nil))) (by decide +kernel)
private theorem p2379000619 : Nat.Prime 2379000619 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 5), (37, 1), (132299, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p132299 .nil)))) (by decide +kernel)
private theorem p9516002477 : Nat.Prime 9516002477 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (2379000619, 1)]) (.cons p2 (.cons p2379000619 .nil)) (by decide +kernel)
private theorem p15073 : Nat.Prime 15073 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (157, 1)]) (.cons p2 (.cons p3 (.cons p157 .nil))) (by decide +kernel)
private theorem p60293 : Nat.Prime 60293 :=
  certified_prime (a:=2) (f:=[(2, 2), (15073, 1)]) (.cons p2 (.cons p15073 .nil)) (by decide +kernel)
private theorem p120587 : Nat.Prime 120587 :=
  certified_prime (a:=2) (f:=[(2, 1), (60293, 1)]) (.cons p2 (.cons p60293 .nil)) (by decide +kernel)
private theorem p9516002519 : Nat.Prime 9516002519 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (11, 1), (17, 1), (211, 1), (120587, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p211 (.cons p120587 .nil))))) (by decide +kernel)
private theorem row24386 : Covered 24386 24387 :=
  one (certified_pair (j:=24386) (d:=21) p9516002477 p9516002519 (by decide +kernel))
private theorem p41669 : Nat.Prime 41669 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (947, 1)]) (.cons p2 (.cons p11 (.cons p947 .nil))) (by decide +kernel)
private theorem p9516782911 : Nat.Prime 9516782911 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (23, 1), (331, 1), (41669, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p331 (.cons p41669 .nil)))))) (by decide +kernel)
private theorem p9516782917 : Nat.Prime 9516782917 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 2), (3, 2), (71, 2), (229, 2)]) (.cons p2 (.cons p3 (.cons p71 (.cons p229 .nil)))) (by decide +kernel)
private theorem row24387 : Covered 24387 24388 :=
  one (certified_pair (j:=24387) (d:=3) p9516782911 p9516782917 (by decide +kernel))
private theorem p5113 : Nat.Prime 5113 :=
  certified_prime (a:=19) (f:=[(2, 3), (3, 2), (71, 1)]) (.cons p2 (.cons p3 (.cons p71 .nil))) (by decide +kernel)
private theorem p35797 : Nat.Prime 35797 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (19, 1), (157, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p157 .nil)))) (by decide +kernel)
private theorem p9517563173 : Nat.Prime 9517563173 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (13, 1), (5113, 1), (35797, 1)]) (.cons p2 (.cons p13 (.cons p5113 (.cons p35797 .nil)))) (by decide +kernel)
private theorem p1573151 : Nat.Prime 1573151 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 2), (73, 1), (431, 1)]) (.cons p2 (.cons p5 (.cons p73 (.cons p431 .nil)))) (by decide +kernel)
private theorem p9517563551 : Nat.Prime 9517563551 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 1), (5, 2), (11, 2), (1573151, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p1573151 .nil)))) (by decide +kernel)
private theorem row24388 : Covered 24388 24389 :=
  one (certified_pair (j:=24388) (d:=189) p9517563173 p9517563551 (by decide +kernel))
private theorem p5323 : Nat.Prime 5323 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (887, 1)]) (.cons p2 (.cons p3 (.cons p887 .nil))) (by decide +kernel)
private theorem p14657 : Nat.Prime 14657 :=
  certified_prime (a:=3) (f:=[(2, 6), (229, 1)]) (.cons p2 (.cons p229 .nil)) (by decide +kernel)
private theorem p9518343743 : Nat.Prime 9518343743 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (61, 1), (5323, 1), (14657, 1)]) (.cons p2 (.cons p61 (.cons p5323 (.cons p14657 .nil)))) (by decide +kernel)
private theorem p6798817 : Nat.Prime 6798817 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 4), (43, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p61 .nil)))) (by decide +kernel)
private theorem p67988171 : Nat.Prime 67988171 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (6798817, 1)]) (.cons p2 (.cons p5 (.cons p6798817 .nil))) (by decide +kernel)
private theorem p9518343941 : Nat.Prime 9518343941 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 2), (5, 1), (7, 1), (67988171, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p67988171 .nil)))) (by decide +kernel)
private theorem row24389 : Covered 24389 24390 :=
  one (certified_pair (j:=24389) (d:=99) p9518343743 p9518343941 (by decide +kernel))
private theorem p1373611 : Nat.Prime 1373611 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (31, 1), (211, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p31 (.cons p211 .nil)))))) (by decide +kernel)
private theorem p9519124231 : Nat.Prime 9519124231 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 1), (3, 2), (5, 1), (7, 1), (11, 1), (1373611, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p1373611 .nil)))))) (by decide +kernel)
private theorem p66105031 : Nat.Prime 66105031 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (47, 1), (173, 1), (271, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p47 (.cons p173 (.cons p271 .nil)))))) (by decide +kernel)
private theorem p793260373 : Nat.Prime 793260373 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (66105031, 1)]) (.cons p2 (.cons p3 (.cons p66105031 .nil))) (by decide +kernel)
private theorem p9519124477 : Nat.Prime 9519124477 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 2), (3, 1), (793260373, 1)]) (.cons p2 (.cons p3 (.cons p793260373 .nil))) (by decide +kernel)
private theorem row24390 : Covered 24390 24391 :=
  one (certified_pair (j:=24390) (d:=123) p9519124231 p9519124477 (by decide +kernel))
private theorem p1156451 : Nat.Prime 1156451 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (101, 1), (229, 1)]) (.cons p2 (.cons p5 (.cons p101 (.cons p229 .nil)))) (by decide +kernel)
private theorem p48570943 : Nat.Prime 48570943 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (1156451, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1156451 .nil)))) (by decide +kernel)
private theorem p9519904829 : Nat.Prime 9519904829 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 2), (48570943, 1)]) (.cons p2 (.cons p7 (.cons p48570943 .nil))) (by decide +kernel)
private theorem p33286381 : Nat.Prime 33286381 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (233, 1), (2381, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p233 (.cons p2381 .nil))))) (by decide +kernel)
private theorem p9519904967 : Nat.Prime 9519904967 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (11, 1), (13, 1), (33286381, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p33286381 .nil)))) (by decide +kernel)
private theorem row24391 : Covered 24391 24392 :=
  one (certified_pair (j:=24391) (d:=69) p9519904829 p9519904967 (by decide +kernel))
private theorem p343583 : Nat.Prime 343583 :=
  certified_prime (a:=5) (f:=[(2, 1), (37, 1), (4643, 1)]) (.cons p2 (.cons p37 (.cons p4643 .nil))) (by decide +kernel)
private theorem p9520684931 : Nat.Prime 9520684931 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (5, 1), (17, 1), (163, 1), (343583, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p163 (.cons p343583 .nil))))) (by decide +kernel)
private theorem p1070221 : Nat.Prime 1070221 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (5, 1), (17837, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17837 .nil)))) (by decide +kernel)
private theorem p9520686017 : Nat.Prime 9520686017 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 6), (139, 1), (1070221, 1)]) (.cons p2 (.cons p139 (.cons p1070221 .nil))) (by decide +kernel)
private theorem row24392 : Covered 24392 24393 :=
  one (certified_pair (j:=24392) (d:=543) p9520684931 p9520686017 (by decide +kernel))
private theorem p1586911 : Nat.Prime 1586911 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (13, 2), (313, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p313 .nil))))) (by decide +kernel)
private theorem p158691101 : Nat.Prime 158691101 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (1586911, 1)]) (.cons p2 (.cons p5 (.cons p1586911 .nil))) (by decide +kernel)
private theorem p9521466061 : Nat.Prime 9521466061 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (158691101, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p158691101 .nil)))) (by decide +kernel)
private theorem p695099 : Nat.Prime 695099 :=
  certified_prime (a:=2) (f:=[(2, 1), (367, 1), (947, 1)]) (.cons p2 (.cons p367 (.cons p947 .nil))) (by decide +kernel)
private theorem p9521466103 : Nat.Prime 9521466103 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (3, 2), (761, 1), (695099, 1)]) (.cons p2 (.cons p3 (.cons p761 (.cons p695099 .nil)))) (by decide +kernel)
private theorem row24393 : Covered 24393 24394 :=
  one (certified_pair (j:=24393) (d:=21) p9521466061 p9521466103 (by decide +kernel))
private theorem p9413 : Nat.Prime 9413 :=
  certified_prime (a:=3) (f:=[(2, 2), (13, 1), (181, 1)]) (.cons p2 (.cons p13 (.cons p181 .nil))) (by decide +kernel)
private theorem p56479 : Nat.Prime 56479 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (9413, 1)]) (.cons p2 (.cons p3 (.cons p9413 .nil))) (by decide +kernel)
private theorem p84299 : Nat.Prime 84299 :=
  certified_prime (a:=2) (f:=[(2, 1), (113, 1), (373, 1)]) (.cons p2 (.cons p113 (.cons p373 .nil))) (by decide +kernel)
private theorem p9522246443 : Nat.Prime 9522246443 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (56479, 1), (84299, 1)]) (.cons p2 (.cons p56479 (.cons p84299 .nil))) (by decide +kernel)
private theorem p9522247001 : Nat.Prime 9522247001 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 3), (7, 1), (47, 1), (103, 1), (281, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p47 (.cons p103 (.cons p281 .nil)))))) (by decide +kernel)
private theorem row24394 : Covered 24394 24395 :=
  one (certified_pair (j:=24394) (d:=279) p9522246443 p9522247001 (by decide +kernel))
private theorem p22741 : Nat.Prime 22741 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (5, 1), (379, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p379 .nil)))) (by decide +kernel)
private theorem p1728317 : Nat.Prime 1728317 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (22741, 1)]) (.cons p2 (.cons p19 (.cons p22741 .nil))) (by decide +kernel)
private theorem p9523026671 : Nat.Prime 9523026671 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (19, 1), (29, 1), (1728317, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p29 (.cons p1728317 .nil))))) (by decide +kernel)
private theorem p5076241 : Nat.Prime 5076241 :=
  certified_prime (a:=17) (f:=[(2, 4), (3, 1), (5, 1), (13, 1), (1627, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p1627 .nil))))) (by decide +kernel)
private theorem p9523028117 : Nat.Prime 9523028117 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 2), (7, 1), (67, 1), (5076241, 1)]) (.cons p2 (.cons p7 (.cons p67 (.cons p5076241 .nil)))) (by decide +kernel)
private theorem row24395 : Covered 24395 24396 :=
  one (certified_pair (j:=24395) (d:=723) p9523026671 p9523028117 (by decide +kernel))
private theorem p272171 : Nat.Prime 272171 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (17, 1), (1601, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p1601 .nil)))) (by decide +kernel)
private theorem p132275107 : Nat.Prime 132275107 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 5), (272171, 1)]) (.cons p2 (.cons p3 (.cons p272171 .nil))) (by decide +kernel)
private theorem p793650643 : Nat.Prime 793650643 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (132275107, 1)]) (.cons p2 (.cons p3 (.cons p132275107 .nil))) (by decide +kernel)
private theorem p9523807717 : Nat.Prime 9523807717 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (793650643, 1)]) (.cons p2 (.cons p3 (.cons p793650643 .nil))) (by decide +kernel)
private theorem p20047 : Nat.Prime 20047 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (257, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p257 .nil)))) (by decide +kernel)
private theorem p3299 : Nat.Prime 3299 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (97, 1)]) (.cons p2 (.cons p17 (.cons p97 .nil))) (by decide +kernel)
private theorem p26393 : Nat.Prime 26393 :=
  certified_prime (a:=3) (f:=[(2, 3), (3299, 1)]) (.cons p2 (.cons p3299 .nil)) (by decide +kernel)
private theorem p9523808479 : Nat.Prime 9523808479 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (20047, 1), (26393, 1)]) (.cons p2 (.cons p3 (.cons p20047 (.cons p26393 .nil)))) (by decide +kernel)
private theorem row24396 : Covered 24396 24397 :=
  one (certified_pair (j:=24396) (d:=381) p9523807717 p9523808479 (by decide +kernel))
private theorem p6101 : Nat.Prime 6101 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (61, 1)]) (.cons p2 (.cons p5 (.cons p61 .nil))) (by decide +kernel)
private theorem p297643387 : Nat.Prime 297643387 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (47, 1), (173, 1), (6101, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p173 (.cons p6101 .nil))))) (by decide +kernel)
private theorem p4762294193 : Nat.Prime 4762294193 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (297643387, 1)]) (.cons p2 (.cons p297643387 .nil)) (by decide +kernel)
private theorem p9524588387 : Nat.Prime 9524588387 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (4762294193, 1)]) (.cons p2 (.cons p4762294193 .nil)) (by decide +kernel)
private theorem p31069 : Nat.Prime 31069 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (863, 1)]) (.cons p2 (.cons p3 (.cons p863 .nil))) (by decide +kernel)
private theorem p124277 : Nat.Prime 124277 :=
  certified_prime (a:=2) (f:=[(2, 2), (31069, 1)]) (.cons p2 (.cons p31069 .nil)) (by decide +kernel)
private theorem p9524589281 : Nat.Prime 9524589281 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 5), (5, 1), (479, 1), (124277, 1)]) (.cons p2 (.cons p5 (.cons p479 (.cons p124277 .nil)))) (by decide +kernel)
private theorem row24397 : Covered 24397 24398 :=
  one (certified_pair (j:=24397) (d:=447) p9524588387 p9524589281 (by decide +kernel))
private theorem p79801 : Nat.Prime 79801 :=
  certified_prime (a:=23) (f:=[(2, 3), (3, 1), (5, 2), (7, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p19 .nil))))) (by decide +kernel)
private theorem p3351643 : Nat.Prime 3351643 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (7, 1), (79801, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p79801 .nil)))) (by decide +kernel)
private theorem p9525369407 : Nat.Prime 9525369407 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 2), (29, 1), (3351643, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p3351643 .nil)))) (by decide +kernel)
private theorem p2053 : Nat.Prime 2053 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (19, 1)]) (.cons p2 (.cons p3 (.cons p19 .nil))) (by decide +kernel)
private theorem p4813 : Nat.Prime 4813 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (401, 1)]) (.cons p2 (.cons p3 (.cons p401 .nil))) (by decide +kernel)
private theorem p9525369797 : Nat.Prime 9525369797 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (241, 1), (2053, 1), (4813, 1)]) (.cons p2 (.cons p241 (.cons p2053 (.cons p4813 .nil)))) (by decide +kernel)
private theorem row24398 : Covered 24398 24399 :=
  one (certified_pair (j:=24398) (d:=195) p9525369407 p9525369797 (by decide +kernel))
private theorem p9526149811 : Nat.Prime 9526149811 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (97, 1), (541, 1), (2017, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p97 (.cons p541 (.cons p2017 .nil)))))) (by decide +kernel)
private theorem p10445341 : Nat.Prime 10445341 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (107, 1), (1627, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p107 (.cons p1627 .nil))))) (by decide +kernel)
private theorem p9526150993 : Nat.Prime 9526150993 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 4), (3, 1), (19, 1), (10445341, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p10445341 .nil)))) (by decide +kernel)
private theorem row24399 : Covered 24399 24400 :=
  one (certified_pair (j:=24399) (d:=591) p9526149811 p9526150993 (by decide +kernel))
private theorem p152989 : Nat.Prime 152989 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (11, 1), (19, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p19 (.cons p61 .nil))))) (by decide +kernel)
private theorem p9526931009 : Nat.Prime 9526931009 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 6), (7, 1), (139, 1), (152989, 1)]) (.cons p2 (.cons p7 (.cons p139 (.cons p152989 .nil)))) (by decide +kernel)
private theorem p11703847 : Nat.Prime 11703847 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 3), (11, 2), (47, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p47 .nil))))) (by decide +kernel)
private theorem p9526931459 : Nat.Prime 9526931459 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (11, 1), (37, 1), (11703847, 1)]) (.cons p2 (.cons p11 (.cons p37 (.cons p11703847 .nil)))) (by decide +kernel)
private theorem row24400 : Covered 24400 24401 :=
  one (certified_pair (j:=24400) (d:=225) p9526931009 p9526931459 (by decide +kernel))
private theorem p28188497 : Nat.Prime 28188497 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (389, 1), (647, 1)]) (.cons p2 (.cons p7 (.cons p389 (.cons p647 .nil)))) (by decide +kernel)
private theorem p9527711987 : Nat.Prime 9527711987 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (13, 2), (28188497, 1)]) (.cons p2 (.cons p13 (.cons p28188497 .nil))) (by decide +kernel)
private theorem p1076821 : Nat.Prime 1076821 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (131, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p131 (.cons p137 .nil))))) (by decide +kernel)
private theorem p9527712209 : Nat.Prime 9527712209 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (7, 1), (79, 1), (1076821, 1)]) (.cons p2 (.cons p7 (.cons p79 (.cons p1076821 .nil)))) (by decide +kernel)
private theorem row24401 : Covered 24401 24402 :=
  one (certified_pair (j:=24401) (d:=111) p9527711987 p9527712209 (by decide +kernel))
private theorem p3929 : Nat.Prime 3929 :=
  certified_prime (a:=3) (f:=[(2, 3), (491, 1)]) (.cons p2 (.cons p491 .nil)) (by decide +kernel)
private theorem p7349 : Nat.Prime 7349 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (167, 1)]) (.cons p2 (.cons p11 (.cons p167 .nil))) (by decide +kernel)
private theorem p9528492931 : Nat.Prime 9528492931 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (3929, 1), (7349, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p3929 (.cons p7349 .nil)))))) (by decide +kernel)
private theorem p9528493057 : Nat.Prime 9528493057 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 10), (3, 1), (1367, 1), (2269, 1)]) (.cons p2 (.cons p3 (.cons p1367 (.cons p2269 .nil)))) (by decide +kernel)
private theorem row24402 : Covered 24402 24403 :=
  one (certified_pair (j:=24402) (d:=63) p9528492931 p9528493057 (by decide +kernel))
private theorem p3001 : Nat.Prime 3001 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 1), (5, 3)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p9923 : Nat.Prime 9923 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 2), (41, 1)]) (.cons p2 (.cons p11 (.cons p41 .nil))) (by decide +kernel)
private theorem p793841 : Nat.Prime 793841 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (9923, 1)]) (.cons p2 (.cons p5 (.cons p9923 .nil))) (by decide +kernel)
private theorem p1587683 : Nat.Prime 1587683 :=
  certified_prime (a:=2) (f:=[(2, 1), (793841, 1)]) (.cons p2 (.cons p793841 .nil)) (by decide +kernel)
private theorem p9529273367 : Nat.Prime 9529273367 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (3001, 1), (1587683, 1)]) (.cons p2 (.cons p3001 (.cons p1587683 .nil))) (by decide +kernel)
private theorem p4519 : Nat.Prime 4519 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (251, 1)]) (.cons p2 (.cons p3 (.cons p251 .nil))) (by decide +kernel)
private theorem p234989 : Nat.Prime 234989 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (4519, 1)]) (.cons p2 (.cons p13 (.cons p4519 .nil))) (by decide +kernel)
private theorem p17389187 : Nat.Prime 17389187 :=
  certified_prime (a:=2) (f:=[(2, 1), (37, 1), (234989, 1)]) (.cons p2 (.cons p37 (.cons p234989 .nil))) (by decide +kernel)
private theorem p9529274477 : Nat.Prime 9529274477 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (137, 1), (17389187, 1)]) (.cons p2 (.cons p137 (.cons p17389187 .nil))) (by decide +kernel)
private theorem row24403 : Covered 24403 24404 :=
  one (certified_pair (j:=24403) (d:=555) p9529273367 p9529274477 (by decide +kernel))
private theorem p4049 : Nat.Prime 4049 :=
  certified_prime (a:=3) (f:=[(2, 4), (11, 1), (23, 1)]) (.cons p2 (.cons p11 (.cons p23 .nil))) (by decide +kernel)
private theorem p2550871 : Nat.Prime 2550871 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (7, 1), (4049, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p4049 .nil))))) (by decide +kernel)
private theorem p9530054057 : Nat.Prime 9530054057 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (467, 1), (2550871, 1)]) (.cons p2 (.cons p467 (.cons p2550871 .nil))) (by decide +kernel)
private theorem p2521 : Nat.Prime 2521 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 2), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p937813 : Nat.Prime 937813 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (31, 1), (2521, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p2521 .nil)))) (by decide +kernel)
private theorem p9530055707 : Nat.Prime 9530055707 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5081, 1), (937813, 1)]) (.cons p2 (.cons p5081 (.cons p937813 .nil))) (by decide +kernel)
private theorem row24404 : Covered 24404 24405 :=
  one (certified_pair (j:=24404) (d:=825) p9530054057 p9530055707 (by decide +kernel))
private theorem p55541 : Nat.Prime 55541 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (2777, 1)]) (.cons p2 (.cons p5 (.cons p2777 .nil))) (by decide +kernel)
private theorem p61095101 : Nat.Prime 61095101 :=
  certified_prime (a:=10) (f:=[(2, 2), (5, 2), (11, 1), (55541, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p55541 .nil)))) (by decide +kernel)
private theorem p9530835757 : Nat.Prime 9530835757 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (61095101, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p61095101 .nil)))) (by decide +kernel)
private theorem p24438041 : Nat.Prime 24438041 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (11, 1), (55541, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p55541 .nil)))) (by decide +kernel)
private theorem p9530835991 : Nat.Prime 9530835991 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (24438041, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p24438041 .nil))))) (by decide +kernel)
private theorem row24405 : Covered 24405 24406 :=
  one (certified_pair (j:=24405) (d:=117) p9530835757 p9530835991 (by decide +kernel))
private theorem p16741 : Nat.Prime 16741 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 3), (5, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 .nil)))) (by decide +kernel)
private theorem p100447 : Nat.Prime 100447 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (16741, 1)]) (.cons p2 (.cons p3 (.cons p16741 .nil))) (by decide +kernel)
private theorem p680829767 : Nat.Prime 680829767 :=
  certified_prime (a:=5) (f:=[(2, 1), (3389, 1), (100447, 1)]) (.cons p2 (.cons p3389 (.cons p100447 .nil))) (by decide +kernel)
private theorem p9531616739 : Nat.Prime 9531616739 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (680829767, 1)]) (.cons p2 (.cons p7 (.cons p680829767 .nil))) (by decide +kernel)
private theorem p1259 : Nat.Prime 1259 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (37, 1)]) (.cons p2 (.cons p17 (.cons p37 .nil))) (by decide +kernel)
private theorem p18199 : Nat.Prime 18199 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 3), (337, 1)]) (.cons p2 (.cons p3 (.cons p337 .nil))) (by decide +kernel)
private theorem p9531617057 : Nat.Prime 9531617057 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (13, 1), (1259, 1), (18199, 1)]) (.cons p2 (.cons p13 (.cons p1259 (.cons p18199 .nil)))) (by decide +kernel)
private theorem row24406 : Covered 24406 24407 :=
  one (certified_pair (j:=24406) (d:=159) p9531616739 p9531617057 (by decide +kernel))
private theorem p21011 : Nat.Prime 21011 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (191, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p191 .nil)))) (by decide +kernel)
private theorem p226843 : Nat.Prime 226843 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (491, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p491 .nil))))) (by decide +kernel)
private theorem p9532396547 : Nat.Prime 9532396547 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (21011, 1), (226843, 1)]) (.cons p2 (.cons p21011 (.cons p226843 .nil))) (by decide +kernel)
private theorem p30773 : Nat.Prime 30773 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 2), (157, 1)]) (.cons p2 (.cons p7 (.cons p157 .nil))) (by decide +kernel)
private theorem p61547 : Nat.Prime 61547 :=
  certified_prime (a:=2) (f:=[(2, 1), (30773, 1)]) (.cons p2 (.cons p30773 .nil)) (by decide +kernel)
private theorem p9532399361 : Nat.Prime 9532399361 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 8), (5, 1), (11, 2), (61547, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p61547 .nil)))) (by decide +kernel)
private theorem row24407 : Covered 24407 24408 :=
  one (certified_pair (j:=24407) (d:=1407) p9532396547 p9532399361 (by decide +kernel))
private theorem p7530157 : Nat.Prime 7530157 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (19, 1), (101, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p101 (.cons p109 .nil))))) (by decide +kernel)
private theorem p9533178763 : Nat.Prime 9533178763 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (211, 1), (7530157, 1)]) (.cons p2 (.cons p3 (.cons p211 (.cons p7530157 .nil)))) (by decide +kernel)
private theorem p85331 : Nat.Prime 85331 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (23, 1), (53, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p23 (.cons p53 .nil))))) (by decide +kernel)
private theorem p9533179321 : Nat.Prime 9533179321 :=
  certified_prime_with_fuel (fuel:=34) (a:=17) (f:=[(2, 3), (3, 1), (5, 1), (7, 2), (19, 1), (85331, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p19 (.cons p85331 .nil)))))) (by decide +kernel)
private theorem row24408 : Covered 24408 24409 :=
  one (certified_pair (j:=24408) (d:=279) p9533178763 p9533179321 (by decide +kernel))
private theorem p953395969 : Nat.Prime 953395969 :=
  certified_prime (a:=26) (f:=[(2, 8), (3, 1), (7, 1), (109, 1), (1627, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p109 (.cons p1627 .nil))))) (by decide +kernel)
private theorem p9533959691 : Nat.Prime 9533959691 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (953395969, 1)]) (.cons p2 (.cons p5 (.cons p953395969 .nil))) (by decide +kernel)
private theorem p84449 : Nat.Prime 84449 :=
  certified_prime (a:=3) (f:=[(2, 5), (7, 1), (13, 1), (29, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p29 .nil)))) (by decide +kernel)
private theorem p1520083 : Nat.Prime 1520083 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (84449, 1)]) (.cons p2 (.cons p3 (.cons p84449 .nil))) (by decide +kernel)
private theorem p170249297 : Nat.Prime 170249297 :=
  certified_prime (a:=5) (f:=[(2, 4), (7, 1), (1520083, 1)]) (.cons p2 (.cons p7 (.cons p1520083 .nil))) (by decide +kernel)
private theorem p9533960633 : Nat.Prime 9533960633 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (7, 1), (170249297, 1)]) (.cons p2 (.cons p7 (.cons p170249297 .nil))) (by decide +kernel)
private theorem row24409 : Covered 24409 24410 :=
  one (certified_pair (j:=24409) (d:=471) p9533959691 p9533960633 (by decide +kernel))
private theorem p21377 : Nat.Prime 21377 :=
  certified_prime (a:=3) (f:=[(2, 7), (167, 1)]) (.cons p2 (.cons p167 .nil)) (by decide +kernel)
private theorem p13980559 : Nat.Prime 13980559 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (109, 1), (21377, 1)]) (.cons p2 (.cons p3 (.cons p109 (.cons p21377 .nil)))) (by decide +kernel)
private theorem p9534741239 : Nat.Prime 9534741239 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (11, 1), (31, 1), (13980559, 1)]) (.cons p2 (.cons p11 (.cons p31 (.cons p13980559 .nil)))) (by decide +kernel)
private theorem p84137 : Nat.Prime 84137 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (809, 1)]) (.cons p2 (.cons p13 (.cons p809 .nil))) (by decide +kernel)
private theorem p9534741389 : Nat.Prime 9534741389 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (41, 1), (691, 1), (84137, 1)]) (.cons p2 (.cons p41 (.cons p691 (.cons p84137 .nil)))) (by decide +kernel)
private theorem row24410 : Covered 24410 24411 :=
  one (certified_pair (j:=24410) (d:=75) p9534741239 p9534741389 (by decide +kernel))
private theorem p2909 : Nat.Prime 2909 :=
  certified_prime (a:=2) (f:=[(2, 2), (727, 1)]) (.cons p2 (.cons p727 .nil)) (by decide +kernel)
private theorem p39023 : Nat.Prime 39023 :=
  certified_prime (a:=5) (f:=[(2, 1), (109, 1), (179, 1)]) (.cons p2 (.cons p109 (.cons p179 .nil))) (by decide +kernel)
private theorem p546323 : Nat.Prime 546323 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (39023, 1)]) (.cons p2 (.cons p7 (.cons p39023 .nil))) (by decide +kernel)
private theorem p9535521643 : Nat.Prime 9535521643 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (3, 1), (2909, 1), (546323, 1)]) (.cons p2 (.cons p3 (.cons p2909 (.cons p546323 .nil)))) (by decide +kernel)
private theorem p997 : Nat.Prime 997 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p83 .nil))) (by decide +kernel)
private theorem p3019 : Nat.Prime 3019 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (503, 1)]) (.cons p2 (.cons p3 (.cons p503 .nil))) (by decide +kernel)
private theorem p398509 : Nat.Prime 398509 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (3019, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p3019 .nil)))) (by decide +kernel)
private theorem p9535523353 : Nat.Prime 9535523353 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (3, 1), (997, 1), (398509, 1)]) (.cons p2 (.cons p3 (.cons p997 (.cons p398509 .nil)))) (by decide +kernel)
private theorem row24411 : Covered 24411 24412 :=
  one (certified_pair (j:=24411) (d:=855) p9535521643 p9535523353 (by decide +kernel))
private theorem p6763 : Nat.Prime 6763 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 2), (23, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 .nil)))) (by decide +kernel)
private theorem p9536303411 : Nat.Prime 9536303411 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (37, 2), (103, 1), (6763, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p103 (.cons p6763 .nil))))) (by decide +kernel)
private theorem p109141 : Nat.Prime 109141 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (17, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p107 .nil))))) (by decide +kernel)
private theorem p9536304017 : Nat.Prime 9536304017 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (43, 1), (127, 1), (109141, 1)]) (.cons p2 (.cons p43 (.cons p127 (.cons p109141 .nil)))) (by decide +kernel)
private theorem row24412 : Covered 24412 24413 :=
  one (certified_pair (j:=24412) (d:=303) p9536303411 p9536304017 (by decide +kernel))
private theorem p3271 : Nat.Prime 3271 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p109 .nil)))) (by decide +kernel)
private theorem p45557 : Nat.Prime 45557 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (1627, 1)]) (.cons p2 (.cons p7 (.cons p1627 .nil))) (by decide +kernel)
private theorem p1192135577 : Nat.Prime 1192135577 :=
  certified_prime (a:=3) (f:=[(2, 3), (3271, 1), (45557, 1)]) (.cons p2 (.cons p3271 (.cons p45557 .nil))) (by decide +kernel)
private theorem p9537084617 : Nat.Prime 9537084617 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (1192135577, 1)]) (.cons p2 (.cons p1192135577 .nil)) (by decide +kernel)
private theorem p10601 : Nat.Prime 10601 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (53, 1)]) (.cons p2 (.cons p5 (.cons p53 .nil))) (by decide +kernel)
private theorem p5724541 : Nat.Prime 5724541 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (5, 1), (10601, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p10601 .nil)))) (by decide +kernel)
private theorem p9537085307 : Nat.Prime 9537085307 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 2), (17, 1), (5724541, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p5724541 .nil)))) (by decide +kernel)
private theorem row24413 : Covered 24413 24414 :=
  one (certified_pair (j:=24413) (d:=345) p9537084617 p9537085307 (by decide +kernel))
private theorem p5669 : Nat.Prime 5669 :=
  certified_prime (a:=3) (f:=[(2, 2), (13, 1), (109, 1)]) (.cons p2 (.cons p13 (.cons p109 .nil))) (by decide +kernel)
private theorem p9537865741 : Nat.Prime 9537865741 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 2), (3, 2), (5, 1), (13, 1), (719, 1), (5669, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p719 (.cons p5669 .nil)))))) (by decide +kernel)
private theorem p3083 : Nat.Prime 3083 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (67, 1)]) (.cons p2 (.cons p23 (.cons p67 .nil))) (by decide +kernel)
private theorem p4846477 : Nat.Prime 4846477 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (131, 1), (3083, 1)]) (.cons p2 (.cons p3 (.cons p131 (.cons p3083 .nil)))) (by decide +kernel)
private theorem p1589644457 : Nat.Prime 1589644457 :=
  certified_prime (a:=3) (f:=[(2, 3), (41, 1), (4846477, 1)]) (.cons p2 (.cons p41 (.cons p4846477 .nil))) (by decide +kernel)
private theorem p9537866743 : Nat.Prime 9537866743 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (3, 1), (1589644457, 1)]) (.cons p2 (.cons p3 (.cons p1589644457 .nil))) (by decide +kernel)
private theorem row24414 : Covered 24414 24415 :=
  one (certified_pair (j:=24414) (d:=501) p9537865741 p9537866743 (by decide +kernel))
private theorem p2861 : Nat.Prime 2861 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p349043 : Nat.Prime 349043 :=
  certified_prime (a:=2) (f:=[(2, 1), (61, 1), (2861, 1)]) (.cons p2 (.cons p61 (.cons p2861 .nil))) (by decide +kernel)
private theorem p298082723 : Nat.Prime 298082723 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (61, 1), (349043, 1)]) (.cons p2 (.cons p7 (.cons p61 (.cons p349043 .nil)))) (by decide +kernel)
private theorem p9538647137 : Nat.Prime 9538647137 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (298082723, 1)]) (.cons p2 (.cons p298082723 .nil)) (by decide +kernel)
private theorem p321383 : Nat.Prime 321383 :=
  certified_prime (a:=5) (f:=[(2, 1), (37, 1), (43, 1), (101, 1)]) (.cons p2 (.cons p37 (.cons p43 (.cons p101 .nil)))) (by decide +kernel)
private theorem p17997449 : Nat.Prime 17997449 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (321383, 1)]) (.cons p2 (.cons p7 (.cons p321383 .nil))) (by decide +kernel)
private theorem p9538647971 : Nat.Prime 9538647971 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (53, 1), (17997449, 1)]) (.cons p2 (.cons p5 (.cons p53 (.cons p17997449 .nil)))) (by decide +kernel)
private theorem row24415 : Covered 24415 24416 :=
  one (certified_pair (j:=24415) (d:=417) p9538647137 p9538647971 (by decide +kernel))
private theorem p6917 : Nat.Prime 6917 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (13, 1), (19, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p19 .nil)))) (by decide +kernel)
private theorem p28733219 : Nat.Prime 28733219 :=
  certified_prime (a:=2) (f:=[(2, 1), (31, 1), (67, 1), (6917, 1)]) (.cons p2 (.cons p31 (.cons p67 (.cons p6917 .nil)))) (by decide +kernel)
private theorem p9539428709 : Nat.Prime 9539428709 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (83, 1), (28733219, 1)]) (.cons p2 (.cons p83 (.cons p28733219 .nil))) (by decide +kernel)
private theorem p363767 : Nat.Prime 363767 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (17, 1), (823, 1)]) (.cons p2 (.cons p13 (.cons p17 (.cons p823 .nil)))) (by decide +kernel)
private theorem p2910137 : Nat.Prime 2910137 :=
  certified_prime (a:=3) (f:=[(2, 3), (363767, 1)]) (.cons p2 (.cons p363767 .nil)) (by decide +kernel)
private theorem p9539429087 : Nat.Prime 9539429087 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (11, 1), (149, 1), (2910137, 1)]) (.cons p2 (.cons p11 (.cons p149 (.cons p2910137 .nil)))) (by decide +kernel)
private theorem row24416 : Covered 24416 24417 :=
  one (certified_pair (j:=24416) (d:=189) p9539428709 p9539429087 (by decide +kernel))
private theorem p16562863 : Nat.Prime 16562863 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (17, 1), (113, 1), (479, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p113 (.cons p479 .nil))))) (by decide +kernel)
private theorem p9540209089 : Nat.Prime 9540209089 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 6), (3, 2), (16562863, 1)]) (.cons p2 (.cons p3 (.cons p16562863 .nil))) (by decide +kernel)
private theorem p3877 : Nat.Prime 3877 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (17, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p19 .nil)))) (by decide +kernel)
private theorem p10253 : Nat.Prime 10253 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (233, 1)]) (.cons p2 (.cons p11 (.cons p233 .nil))) (by decide +kernel)
private theorem p795017621 : Nat.Prime 795017621 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (3877, 1), (10253, 1)]) (.cons p2 (.cons p5 (.cons p3877 (.cons p10253 .nil)))) (by decide +kernel)
private theorem p1590035243 : Nat.Prime 1590035243 :=
  certified_prime (a:=2) (f:=[(2, 1), (795017621, 1)]) (.cons p2 (.cons p795017621 .nil)) (by decide +kernel)
private theorem p9540211459 : Nat.Prime 9540211459 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (1590035243, 1)]) (.cons p2 (.cons p3 (.cons p1590035243 .nil))) (by decide +kernel)
private theorem row24417 : Covered 24417 24418 :=
  one (certified_pair (j:=24417) (d:=1185) p9540209089 p9540211459 (by decide +kernel))
private theorem p16931 : Nat.Prime 16931 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (1693, 1)]) (.cons p2 (.cons p5 (.cons p1693 .nil))) (by decide +kernel)
private theorem p281761 : Nat.Prime 281761 :=
  certified_prime (a:=17) (f:=[(2, 5), (3, 1), (5, 1), (587, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p587 .nil)))) (by decide +kernel)
private theorem p9540990983 : Nat.Prime 9540990983 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (16931, 1), (281761, 1)]) (.cons p2 (.cons p16931 (.cons p281761 .nil))) (by decide +kernel)
private theorem p13109 : Nat.Prime 13109 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (113, 1)]) (.cons p2 (.cons p29 (.cons p113 .nil))) (by decide +kernel)
private theorem p9540992381 : Nat.Prime 9540992381 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (151, 1), (241, 1), (13109, 1)]) (.cons p2 (.cons p5 (.cons p151 (.cons p241 (.cons p13109 .nil))))) (by decide +kernel)
private theorem row24418 : Covered 24418 24419 :=
  one (certified_pair (j:=24418) (d:=699) p9540990983 p9540992381 (by decide +kernel))
private theorem p34127 : Nat.Prime 34127 :=
  certified_prime (a:=5) (f:=[(2, 1), (113, 1), (151, 1)]) (.cons p2 (.cons p113 (.cons p151 .nil))) (by decide +kernel)
private theorem p8737 : Nat.Prime 8737 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p34949 : Nat.Prime 34949 :=
  certified_prime (a:=2) (f:=[(2, 2), (8737, 1)]) (.cons p2 (.cons p8737 .nil)) (by decide +kernel)
private theorem p69899 : Nat.Prime 69899 :=
  certified_prime (a:=2) (f:=[(2, 1), (34949, 1)]) (.cons p2 (.cons p34949 .nil)) (by decide +kernel)
private theorem p9541772693 : Nat.Prime 9541772693 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (34127, 1), (69899, 1)]) (.cons p2 (.cons p34127 (.cons p69899 .nil))) (by decide +kernel)
private theorem p25523 : Nat.Prime 25523 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (1823, 1)]) (.cons p2 (.cons p7 (.cons p1823 .nil))) (by decide +kernel)
private theorem p9541773551 : Nat.Prime 9541773551 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 1), (5, 2), (7477, 1), (25523, 1)]) (.cons p2 (.cons p5 (.cons p7477 (.cons p25523 .nil)))) (by decide +kernel)
private theorem row24419 : Covered 24419 24420 :=
  one (certified_pair (j:=24419) (d:=429) p9541772693 p9541773551 (by decide +kernel))
private theorem p9542554501 : Nat.Prime 9542554501 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (5, 3), (1051, 1), (6053, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1051 (.cons p6053 .nil))))) (by decide +kernel)
private theorem p4567 : Nat.Prime 4567 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (761, 1)]) (.cons p2 (.cons p3 (.cons p761 .nil))) (by decide +kernel)
private theorem p9542554687 : Nat.Prime 9542554687 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (3, 2), (7, 2), (23, 1), (103, 1), (4567, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 (.cons p103 (.cons p4567 .nil)))))) (by decide +kernel)
private theorem row24420 : Covered 24420 24421 :=
  one (certified_pair (j:=24420) (d:=93) p9542554501 p9542554687 (by decide +kernel))
private theorem p1901 : Nat.Prime 1901 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (19, 1)]) (.cons p2 (.cons p5 (.cons p19 .nil))) (by decide +kernel)
private theorem p2361043 : Nat.Prime 2361043 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (23, 1), (1901, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p1901 .nil)))) (by decide +kernel)
private theorem p9543335807 : Nat.Prime 9543335807 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (43, 1), (47, 1), (2361043, 1)]) (.cons p2 (.cons p43 (.cons p47 (.cons p2361043 .nil)))) (by decide +kernel)
private theorem p24683 : Nat.Prime 24683 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (41, 1), (43, 1)]) (.cons p2 (.cons p7 (.cons p41 (.cons p43 .nil)))) (by decide +kernel)
private theorem p9543336389 : Nat.Prime 9543336389 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (163, 1), (593, 1), (24683, 1)]) (.cons p2 (.cons p163 (.cons p593 (.cons p24683 .nil)))) (by decide +kernel)
private theorem row24421 : Covered 24421 24422 :=
  one (certified_pair (j:=24421) (d:=291) p9543335807 p9543336389 (by decide +kernel))
private theorem p673639 : Nat.Prime 673639 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (43, 1), (373, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p43 (.cons p373 .nil))))) (by decide +kernel)
private theorem p216911759 : Nat.Prime 216911759 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (23, 1), (673639, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p673639 .nil)))) (by decide +kernel)
private theorem p9544117397 : Nat.Prime 9544117397 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (11, 1), (216911759, 1)]) (.cons p2 (.cons p11 (.cons p216911759 .nil))) (by decide +kernel)
private theorem p48869 : Nat.Prime 48869 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (643, 1)]) (.cons p2 (.cons p19 (.cons p643 .nil))) (by decide +kernel)
private theorem p4398211 : Nat.Prime 4398211 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 2), (5, 1), (48869, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p48869 .nil)))) (by decide +kernel)
private theorem p9544117871 : Nat.Prime 9544117871 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (31, 1), (4398211, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p31 (.cons p4398211 .nil))))) (by decide +kernel)
private theorem row24422 : Covered 24422 24423 :=
  one (certified_pair (j:=24422) (d:=237) p9544117397 p9544117871 (by decide +kernel))
private theorem p270547 : Nat.Prime 270547 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (67, 1), (673, 1)]) (.cons p2 (.cons p3 (.cons p67 (.cons p673 .nil)))) (by decide +kernel)
private theorem p795408181 : Nat.Prime 795408181 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 2), (270547, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p270547 .nil))))) (by decide +kernel)
private theorem p9544898173 : Nat.Prime 9544898173 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (795408181, 1)]) (.cons p2 (.cons p3 (.cons p795408181 .nil))) (by decide +kernel)
private theorem p9544900231 : Nat.Prime 9544900231 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (19, 1), (59, 1), (89, 1), (1063, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p59 (.cons p89 (.cons p1063 .nil))))))) (by decide +kernel)
private theorem row24423 : Covered 24423 24424 :=
  one (certified_pair (j:=24423) (d:=1029) p9544898173 p9544900231 (by decide +kernel))
private theorem p27529 : Nat.Prime 27529 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (31, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p37 .nil)))) (by decide +kernel)
private theorem p9545680751 : Nat.Prime 9545680751 :=
  certified_prime_with_fuel (fuel:=34) (a:=17) (f:=[(2, 1), (5, 3), (19, 1), (73, 1), (27529, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p73 (.cons p27529 .nil))))) (by decide +kernel)
private theorem p10159 : Nat.Prime 10159 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1693, 1)]) (.cons p2 (.cons p3 (.cons p1693 .nil))) (by decide +kernel)
private theorem p234907 : Nat.Prime 234907 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (7, 2), (17, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p47 .nil))))) (by decide +kernel)
private theorem p9545680853 : Nat.Prime 9545680853 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (10159, 1), (234907, 1)]) (.cons p2 (.cons p10159 (.cons p234907 .nil))) (by decide +kernel)
private theorem row24424 : Covered 24424 24425 :=
  one (certified_pair (j:=24424) (d:=51) p9545680751 p9545680853 (by decide +kernel))
private theorem p6967 : Nat.Prime 6967 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 4), (43, 1)]) (.cons p2 (.cons p3 (.cons p43 .nil))) (by decide +kernel)
private theorem p119330777 : Nat.Prime 119330777 :=
  certified_prime (a:=3) (f:=[(2, 3), (2141, 1), (6967, 1)]) (.cons p2 (.cons p2141 (.cons p6967 .nil))) (by decide +kernel)
private theorem p9546462161 : Nat.Prime 9546462161 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 4), (5, 1), (119330777, 1)]) (.cons p2 (.cons p5 (.cons p119330777 .nil))) (by decide +kernel)
private theorem p17317 : Nat.Prime 17317 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (13, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p37 .nil)))) (by decide +kernel)
private theorem p588779 : Nat.Prime 588779 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (17317, 1)]) (.cons p2 (.cons p17 (.cons p17317 .nil))) (by decide +kernel)
private theorem p9546462707 : Nat.Prime 9546462707 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (11, 2), (67, 1), (588779, 1)]) (.cons p2 (.cons p11 (.cons p67 (.cons p588779 .nil)))) (by decide +kernel)
private theorem row24425 : Covered 24425 24426 :=
  one (certified_pair (j:=24425) (d:=273) p9546462161 p9546462707 (by decide +kernel))
private theorem p71329 : Nat.Prime 71329 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (743, 1)]) (.cons p2 (.cons p3 (.cons p743 .nil))) (by decide +kernel)
private theorem p1591207333 : Nat.Prime 1591207333 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (11, 1), (13, 2), (71329, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p71329 .nil))))) (by decide +kernel)
private theorem p9547243999 : Nat.Prime 9547243999 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (3, 1), (1591207333, 1)]) (.cons p2 (.cons p3 (.cons p1591207333 .nil))) (by decide +kernel)
private theorem p12457 : Nat.Prime 12457 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 2), (173, 1)]) (.cons p2 (.cons p3 (.cons p173 .nil))) (by decide +kernel)
private theorem p113657669 : Nat.Prime 113657669 :=
  certified_prime (a:=2) (f:=[(2, 2), (2281, 1), (12457, 1)]) (.cons p2 (.cons p2281 (.cons p12457 .nil))) (by decide +kernel)
private theorem p9547244197 : Nat.Prime 9547244197 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (113657669, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p113657669 .nil)))) (by decide +kernel)
private theorem row24426 : Covered 24426 24427 :=
  one (certified_pair (j:=24426) (d:=99) p9547243999 p9547244197 (by decide +kernel))
private theorem p2239 : Nat.Prime 2239 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (373, 1)]) (.cons p2 (.cons p3 (.cons p373 .nil))) (by decide +kernel)
private theorem p120907 : Nat.Prime 120907 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (2239, 1)]) (.cons p2 (.cons p3 (.cons p2239 .nil))) (by decide +kernel)
private theorem p9548025791 : Nat.Prime 9548025791 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 1), (5, 1), (53, 1), (149, 1), (120907, 1)]) (.cons p2 (.cons p5 (.cons p53 (.cons p149 (.cons p120907 .nil))))) (by decide +kernel)
private theorem p48857 : Nat.Prime 48857 :=
  certified_prime (a:=3) (f:=[(2, 3), (31, 1), (197, 1)]) (.cons p2 (.cons p31 (.cons p197 .nil))) (by decide +kernel)
private theorem p9548025797 : Nat.Prime 9548025797 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (48857, 2)]) (.cons p2 (.cons p48857 .nil)) (by decide +kernel)
private theorem row24427 : Covered 24427 24428 :=
  one (certified_pair (j:=24427) (d:=3) p9548025791 p9548025797 (by decide +kernel))
private theorem p5693 : Nat.Prime 5693 :=
  certified_prime (a:=2) (f:=[(2, 2), (1423, 1)]) (.cons p2 (.cons p1423 .nil)) (by decide +kernel)
private theorem p34159 : Nat.Prime 34159 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5693, 1)]) (.cons p2 (.cons p3 (.cons p5693 .nil))) (by decide +kernel)
private theorem p954880687 : Nat.Prime 954880687 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (1553, 1), (34159, 1)]) (.cons p2 (.cons p3 (.cons p1553 (.cons p34159 .nil)))) (by decide +kernel)
private theorem p9548806871 : Nat.Prime 9548806871 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (954880687, 1)]) (.cons p2 (.cons p5 (.cons p954880687 .nil))) (by decide +kernel)
private theorem p7577 : Nat.Prime 7577 :=
  certified_prime (a:=3) (f:=[(2, 3), (947, 1)]) (.cons p2 (.cons p947 .nil)) (by decide +kernel)
private theorem p8291 : Nat.Prime 8291 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (829, 1)]) (.cons p2 (.cons p5 (.cons p829 .nil))) (by decide +kernel)
private theorem p315059 : Nat.Prime 315059 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (8291, 1)]) (.cons p2 (.cons p19 (.cons p8291 .nil))) (by decide +kernel)
private theorem p9548808173 : Nat.Prime 9548808173 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7577, 1), (315059, 1)]) (.cons p2 (.cons p7577 (.cons p315059 .nil))) (by decide +kernel)
private theorem row24428 : Covered 24428 24429 :=
  one (certified_pair (j:=24428) (d:=651) p9548806871 p9548808173 (by decide +kernel))
private theorem p6247 : Nat.Prime 6247 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (347, 1)]) (.cons p2 (.cons p3 (.cons p347 .nil))) (by decide +kernel)
private theorem p42463 : Nat.Prime 42463 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (337, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p337 .nil)))) (by decide +kernel)
private theorem p1591598167 : Nat.Prime 1591598167 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (6247, 1), (42463, 1)]) (.cons p2 (.cons p3 (.cons p6247 (.cons p42463 .nil)))) (by decide +kernel)
private theorem p9549589003 : Nat.Prime 9549589003 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (1591598167, 1)]) (.cons p2 (.cons p3 (.cons p1591598167 .nil))) (by decide +kernel)
private theorem p30977 : Nat.Prime 30977 :=
  certified_prime (a:=3) (f:=[(2, 8), (11, 2)]) (.cons p2 (.cons p11 .nil)) (by decide +kernel)
private theorem p9549589561 : Nat.Prime 9549589561 :=
  certified_prime_with_fuel (fuel:=34) (a:=17) (f:=[(2, 3), (3, 1), (5, 1), (7, 1), (367, 1), (30977, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p367 (.cons p30977 .nil)))))) (by decide +kernel)
private theorem row24429 : Covered 24429 24430 :=
  one (certified_pair (j:=24429) (d:=279) p9549589003 p9549589561 (by decide +kernel))
private theorem p2663 : Nat.Prime 2663 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 3)]) (.cons p2 (.cons p11 .nil)) (by decide +kernel)
private theorem p14044663 : Nat.Prime 14044663 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (293, 1), (2663, 1)]) (.cons p2 (.cons p3 (.cons p293 (.cons p2663 .nil)))) (by decide +kernel)
private theorem p56178653 : Nat.Prime 56178653 :=
  certified_prime (a:=2) (f:=[(2, 2), (14044663, 1)]) (.cons p2 (.cons p14044663 .nil)) (by decide +kernel)
private theorem p9550371011 : Nat.Prime 9550371011 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (17, 1), (56178653, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p56178653 .nil)))) (by decide +kernel)
private theorem p6449 : Nat.Prime 6449 :=
  certified_prime (a:=3) (f:=[(2, 4), (13, 1), (31, 1)]) (.cons p2 (.cons p13 (.cons p31 .nil))) (by decide +kernel)
private theorem p12899 : Nat.Prime 12899 :=
  certified_prime (a:=2) (f:=[(2, 1), (6449, 1)]) (.cons p2 (.cons p6449 .nil)) (by decide +kernel)
private theorem p25799 : Nat.Prime 25799 :=
  certified_prime (a:=7) (f:=[(2, 1), (12899, 1)]) (.cons p2 (.cons p12899 .nil)) (by decide +kernel)
private theorem p51599 : Nat.Prime 51599 :=
  certified_prime (a:=7) (f:=[(2, 1), (25799, 1)]) (.cons p2 (.cons p25799 .nil)) (by decide +kernel)
private theorem p619189 : Nat.Prime 619189 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (51599, 1)]) (.cons p2 (.cons p3 (.cons p51599 .nil))) (by decide +kernel)
private theorem p9550371137 : Nat.Prime 9550371137 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 6), (241, 1), (619189, 1)]) (.cons p2 (.cons p241 (.cons p619189 .nil))) (by decide +kernel)
private theorem row24430 : Covered 24430 24431 :=
  one (certified_pair (j:=24430) (d:=63) p9550371011 p9550371137 (by decide +kernel))
private theorem p12872173 : Nat.Prime 12872173 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (29, 1), (47, 1), (787, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p47 (.cons p787 .nil))))) (by decide +kernel)
private theorem p9551152367 : Nat.Prime 9551152367 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 1), (53, 1), (12872173, 1)]) (.cons p2 (.cons p7 (.cons p53 (.cons p12872173 .nil)))) (by decide +kernel)
private theorem p198982363 : Nat.Prime 198982363 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (67, 1), (137, 1), (3613, 1)]) (.cons p2 (.cons p3 (.cons p67 (.cons p137 (.cons p3613 .nil))))) (by decide +kernel)
private theorem p2387788357 : Nat.Prime 2387788357 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (198982363, 1)]) (.cons p2 (.cons p3 (.cons p198982363 .nil))) (by decide +kernel)
private theorem p9551153429 : Nat.Prime 9551153429 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (2387788357, 1)]) (.cons p2 (.cons p2387788357 .nil)) (by decide +kernel)
private theorem row24431 : Covered 24431 24432 :=
  one (certified_pair (j:=24431) (d:=531) p9551152367 p9551153429 (by decide +kernel))
private theorem p11321 : Nat.Prime 11321 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (283, 1)]) (.cons p2 (.cons p5 (.cons p283 .nil))) (by decide +kernel)
private theorem p22643 : Nat.Prime 22643 :=
  certified_prime (a:=2) (f:=[(2, 1), (11321, 1)]) (.cons p2 (.cons p11321 .nil)) (by decide +kernel)
private theorem p317003 : Nat.Prime 317003 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (22643, 1)]) (.cons p2 (.cons p7 (.cons p22643 .nil))) (by decide +kernel)
private theorem p9551934397 : Nat.Prime 9551934397 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 2), (3, 5), (31, 1), (317003, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p317003 .nil)))) (by decide +kernel)
private theorem p961927 : Nat.Prime 961927 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (37, 1), (619, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p37 (.cons p619 .nil))))) (by decide +kernel)
private theorem p9551935111 : Nat.Prime 9551935111 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (331, 1), (961927, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p331 (.cons p961927 .nil))))) (by decide +kernel)
private theorem row24432 : Covered 24432 24433 :=
  one (certified_pair (j:=24432) (d:=357) p9551934397 p9551935111 (by decide +kernel))
private theorem p238817911 : Nat.Prime 238817911 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 1), (5, 1), (109, 1), (199, 1), (367, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p109 (.cons p199 (.cons p367 .nil)))))) (by decide +kernel)
private theorem p9552716441 : Nat.Prime 9552716441 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 1), (238817911, 1)]) (.cons p2 (.cons p5 (.cons p238817911 .nil))) (by decide +kernel)
private theorem p14669 : Nat.Prime 14669 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (193, 1)]) (.cons p2 (.cons p19 (.cons p193 .nil))) (by decide +kernel)
private theorem p9552716843 : Nat.Prime 9552716843 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (83, 1), (3923, 1), (14669, 1)]) (.cons p2 (.cons p83 (.cons p3923 (.cons p14669 .nil)))) (by decide +kernel)
private theorem row24433 : Covered 24433 24434 :=
  one (certified_pair (j:=24433) (d:=201) p9552716441 p9552716843 (by decide +kernel))
private theorem p1871 : Nat.Prime 1871 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (11, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p17 .nil)))) (by decide +kernel)
private theorem p55501 : Nat.Prime 55501 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 3), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 .nil)))) (by decide +kernel)
private theorem p9553498133 : Nat.Prime 9553498133 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (23, 1), (1871, 1), (55501, 1)]) (.cons p2 (.cons p23 (.cons p1871 (.cons p55501 .nil)))) (by decide +kernel)
private theorem p3413 : Nat.Prime 3413 :=
  certified_prime (a:=2) (f:=[(2, 2), (853, 1)]) (.cons p2 (.cons p853 .nil)) (by decide +kernel)
private theorem p6827 : Nat.Prime 6827 :=
  certified_prime (a:=2) (f:=[(2, 1), (3413, 1)]) (.cons p2 (.cons p3413 .nil)) (by decide +kernel)
private theorem p19991 : Nat.Prime 19991 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (1999, 1)]) (.cons p2 (.cons p5 (.cons p1999 .nil))) (by decide +kernel)
private theorem p9553498991 : Nat.Prime 9553498991 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (6827, 1), (19991, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p6827 (.cons p19991 .nil))))) (by decide +kernel)
private theorem row24434 : Covered 24434 24435 :=
  one (certified_pair (j:=24434) (d:=429) p9553498133 p9553498991 (by decide +kernel))
private theorem p2111 : Nat.Prime 2111 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (211, 1)]) (.cons p2 (.cons p5 (.cons p211 .nil))) (by decide +kernel)
private theorem p9554280451 : Nat.Prime 9554280451 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (5, 2), (11, 1), (13, 1), (211, 1), (2111, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p13 (.cons p211 (.cons p2111 .nil))))))) (by decide +kernel)
private theorem p75169 : Nat.Prime 75169 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 4), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p9554280577 : Nat.Prime 9554280577 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 7), (3, 1), (331, 1), (75169, 1)]) (.cons p2 (.cons p3 (.cons p331 (.cons p75169 .nil)))) (by decide +kernel)
private theorem row24435 : Covered 24435 24436 :=
  one (certified_pair (j:=24435) (d:=63) p9554280451 p9554280577 (by decide +kernel))
private theorem p1282903 : Nat.Prime 1282903 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (29, 1), (73, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p73 (.cons p101 .nil))))) (by decide +kernel)
private theorem p4777530773 : Nat.Prime 4777530773 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 2), (7, 2), (19, 1), (1282903, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p1282903 .nil)))) (by decide +kernel)
private theorem p9555061547 : Nat.Prime 9555061547 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (4777530773, 1)]) (.cons p2 (.cons p4777530773 .nil)) (by decide +kernel)
private theorem p9555063449 : Nat.Prime 9555063449 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (7, 1), (41, 1), (53, 1), (233, 1), (337, 1)]) (.cons p2 (.cons p7 (.cons p41 (.cons p53 (.cons p233 (.cons p337 .nil)))))) (by decide +kernel)
private theorem row24436 : Covered 24436 24437 :=
  one (certified_pair (j:=24436) (d:=951) p9555061547 p9555063449 (by decide +kernel))
private theorem p125927 : Nat.Prime 125927 :=
  certified_prime (a:=5) (f:=[(2, 1), (79, 1), (797, 1)]) (.cons p2 (.cons p79 (.cons p797 .nil))) (by decide +kernel)
private theorem p9555844469 : Nat.Prime 9555844469 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (61, 1), (311, 1), (125927, 1)]) (.cons p2 (.cons p61 (.cons p311 (.cons p125927 .nil)))) (by decide +kernel)
private theorem p3739 : Nat.Prime 3739 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (7, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p89 .nil)))) (by decide +kernel)
private theorem p98297 : Nat.Prime 98297 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (1117, 1)]) (.cons p2 (.cons p11 (.cons p1117 .nil))) (by decide +kernel)
private theorem p9555844559 : Nat.Prime 9555844559 :=
  certified_prime_with_fuel (fuel:=34) (a:=14) (f:=[(2, 1), (13, 1), (3739, 1), (98297, 1)]) (.cons p2 (.cons p13 (.cons p3739 (.cons p98297 .nil)))) (by decide +kernel)
private theorem row24437 : Covered 24437 24438 :=
  one (certified_pair (j:=24437) (d:=45) p9555844469 p9555844559 (by decide +kernel))
private theorem p419 : Nat.Prime 419 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (19, 1)]) (.cons p2 (.cons p11 (.cons p19 .nil))) (by decide +kernel)
private theorem p839 : Nat.Prime 839 :=
  certified_prime (a:=11) (f:=[(2, 1), (419, 1)]) (.cons p2 (.cons p419 .nil)) (by decide +kernel)
private theorem p9127 : Nat.Prime 9127 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (13, 2)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p199096379 : Nat.Prime 199096379 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (839, 1), (9127, 1)]) (.cons p2 (.cons p13 (.cons p839 (.cons p9127 .nil)))) (by decide +kernel)
private theorem p398192759 : Nat.Prime 398192759 :=
  certified_prime (a:=37) (f:=[(2, 1), (199096379, 1)]) (.cons p2 (.cons p199096379 .nil)) (by decide +kernel)
private theorem p9556626217 : Nat.Prime 9556626217 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (3, 1), (398192759, 1)]) (.cons p2 (.cons p3 (.cons p398192759 .nil))) (by decide +kernel)
private theorem p10169 : Nat.Prime 10169 :=
  certified_prime (a:=3) (f:=[(2, 3), (31, 1), (41, 1)]) (.cons p2 (.cons p31 (.cons p41 .nil))) (by decide +kernel)
private theorem p2338871 : Nat.Prime 2338871 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 1), (23, 1), (10169, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p10169 .nil)))) (by decide +kernel)
private theorem p9556626907 : Nat.Prime 9556626907 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (227, 1), (2338871, 1)]) (.cons p2 (.cons p3 (.cons p227 (.cons p2338871 .nil)))) (by decide +kernel)
private theorem row24438 : Covered 24438 24439 :=
  one (certified_pair (j:=24438) (d:=345) p9556626217 p9556626907 (by decide +kernel))
private theorem p2957 : Nat.Prime 2957 :=
  certified_prime (a:=2) (f:=[(2, 2), (739, 1)]) (.cons p2 (.cons p739 .nil)) (by decide +kernel)
private theorem p29383 : Nat.Prime 29383 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (59, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p83 .nil)))) (by decide +kernel)
private theorem p9557408411 : Nat.Prime 9557408411 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 1), (5, 1), (11, 1), (2957, 1), (29383, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p2957 (.cons p29383 .nil))))) (by decide +kernel)
private theorem p3503449 : Nat.Prime 3503449 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (13, 1), (19, 1), (197, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 (.cons p197 .nil))))) (by decide +kernel)
private theorem p9557408873 : Nat.Prime 9557408873 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (11, 1), (31, 1), (3503449, 1)]) (.cons p2 (.cons p11 (.cons p31 (.cons p3503449 .nil)))) (by decide +kernel)
private theorem row24439 : Covered 24439 24440 :=
  one (certified_pair (j:=24439) (d:=231) p9557408411 p9557408873 (by decide +kernel))
private theorem p967 : Nat.Prime 967 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 .nil)))) (by decide +kernel)
private theorem p20507 : Nat.Prime 20507 :=
  certified_prime (a:=2) (f:=[(2, 1), (10253, 1)]) (.cons p2 (.cons p10253 .nil)) (by decide +kernel)
private theorem p9558189659 : Nat.Prime 9558189659 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (241, 1), (967, 1), (20507, 1)]) (.cons p2 (.cons p241 (.cons p967 (.cons p20507 .nil)))) (by decide +kernel)
private theorem p4831 : Nat.Prime 4831 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p23 .nil))))) (by decide +kernel)
private theorem p25420723 : Nat.Prime 25420723 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (877, 1), (4831, 1)]) (.cons p2 (.cons p3 (.cons p877 (.cons p4831 .nil)))) (by decide +kernel)
private theorem p9558191849 : Nat.Prime 9558191849 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (47, 1), (25420723, 1)]) (.cons p2 (.cons p47 (.cons p25420723 .nil))) (by decide +kernel)
private theorem row24440 : Covered 24440 24441 :=
  one (certified_pair (j:=24440) (d:=1095) p9558189659 p9558191849 (by decide +kernel))
private theorem p80341 : Nat.Prime 80341 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (13, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p103 .nil))))) (by decide +kernel)
private theorem p1593162031 : Nat.Prime 1593162031 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (661, 1), (80341, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p661 (.cons p80341 .nil))))) (by decide +kernel)
private theorem p9558972187 : Nat.Prime 9558972187 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (1593162031, 1)]) (.cons p2 (.cons p3 (.cons p1593162031 .nil))) (by decide +kernel)
private theorem p4679 : Nat.Prime 4679 :=
  certified_prime (a:=11) (f:=[(2, 1), (2339, 1)]) (.cons p2 (.cons p2339 .nil)) (by decide +kernel)
private theorem p84223 : Nat.Prime 84223 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (4679, 1)]) (.cons p2 (.cons p3 (.cons p4679 .nil))) (by decide +kernel)
private theorem p9558973609 : Nat.Prime 9558973609 :=
  certified_prime_with_fuel (fuel:=34) (a:=14) (f:=[(2, 3), (3, 1), (4729, 1), (84223, 1)]) (.cons p2 (.cons p3 (.cons p4729 (.cons p84223 .nil)))) (by decide +kernel)
private theorem row24441 : Covered 24441 24442 :=
  one (certified_pair (j:=24441) (d:=711) p9558972187 p9558973609 (by decide +kernel))
private theorem p757 : Nat.Prime 757 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p23473 : Nat.Prime 23473 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (163, 1)]) (.cons p2 (.cons p3 (.cons p163 .nil))) (by decide +kernel)
private theorem p9559754819 : Nat.Prime 9559754819 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (269, 1), (757, 1), (23473, 1)]) (.cons p2 (.cons p269 (.cons p757 (.cons p23473 .nil)))) (by decide +kernel)
private theorem p51137 : Nat.Prime 51137 :=
  certified_prime (a:=3) (f:=[(2, 6), (17, 1), (47, 1)]) (.cons p2 (.cons p17 (.cons p47 .nil))) (by decide +kernel)
private theorem p9559755329 : Nat.Prime 9559755329 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 6), (23, 1), (127, 1), (51137, 1)]) (.cons p2 (.cons p23 (.cons p127 (.cons p51137 .nil)))) (by decide +kernel)
private theorem row24442 : Covered 24442 24443 :=
  one (certified_pair (j:=24442) (d:=255) p9559754819 p9559755329 (by decide +kernel))
private theorem p21001 : Nat.Prime 21001 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (5, 3), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p9560537243 : Nat.Prime 9560537243 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (29, 1), (47, 1), (167, 1), (21001, 1)]) (.cons p2 (.cons p29 (.cons p47 (.cons p167 (.cons p21001 .nil))))) (by decide +kernel)
private theorem p26297 : Nat.Prime 26297 :=
  certified_prime (a:=3) (f:=[(2, 3), (19, 1), (173, 1)]) (.cons p2 (.cons p19 (.cons p173 .nil))) (by decide +kernel)
private theorem p9560537321 : Nat.Prime 9560537321 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 1), (61, 1), (149, 1), (26297, 1)]) (.cons p2 (.cons p5 (.cons p61 (.cons p149 (.cons p26297 .nil))))) (by decide +kernel)
private theorem row24443 : Covered 24443 24444 :=
  one (certified_pair (j:=24443) (d:=39) p9560537243 p9560537321 (by decide +kernel))
private theorem p104147 : Nat.Prime 104147 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (43, 1), (173, 1)]) (.cons p2 (.cons p7 (.cons p43 (.cons p173 .nil)))) (by decide +kernel)
private theorem p9561319483 : Nat.Prime 9561319483 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (13, 1), (107, 1), (104147, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p107 (.cons p104147 .nil)))))) (by decide +kernel)
private theorem p2969 : Nat.Prime 2969 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (53, 1)]) (.cons p2 (.cons p7 (.cons p53 .nil))) (by decide +kernel)
private theorem p5939 : Nat.Prime 5939 :=
  certified_prime (a:=2) (f:=[(2, 1), (2969, 1)]) (.cons p2 (.cons p2969 .nil)) (by decide +kernel)
private theorem p2043017 : Nat.Prime 2043017 :=
  certified_prime (a:=3) (f:=[(2, 3), (43, 1), (5939, 1)]) (.cons p2 (.cons p43 (.cons p5939 .nil))) (by decide +kernel)
private theorem p9561319561 : Nat.Prime 9561319561 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 3), (3, 2), (5, 1), (13, 1), (2043017, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p2043017 .nil))))) (by decide +kernel)
private theorem row24444 : Covered 24444 24445 :=
  one (certified_pair (j:=24444) (d:=39) p9561319483 p9561319561 (by decide +kernel))
private theorem p15323881 : Nat.Prime 15323881 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (11, 1), (13, 1), (19, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p13 (.cons p19 (.cons p47 .nil))))))) (by decide +kernel)
private theorem p2390525437 : Nat.Prime 2390525437 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (13, 1), (15323881, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p15323881 .nil)))) (by decide +kernel)
private theorem p9562101749 : Nat.Prime 9562101749 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (2390525437, 1)]) (.cons p2 (.cons p2390525437 .nil)) (by decide +kernel)
private theorem p4975079 : Nat.Prime 4975079 :=
  certified_prime (a:=7) (f:=[(2, 1), (601, 1), (4139, 1)]) (.cons p2 (.cons p601 (.cons p4139 .nil))) (by decide +kernel)
private theorem p9562101839 : Nat.Prime 9562101839 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (31, 2), (4975079, 1)]) (.cons p2 (.cons p31 (.cons p4975079 .nil))) (by decide +kernel)
private theorem row24445 : Covered 24445 24446 :=
  one (certified_pair (j:=24445) (d:=45) p9562101749 p9562101839 (by decide +kernel))
private theorem p171673 : Nat.Prime 171673 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (23, 1), (311, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p311 .nil)))) (by decide +kernel)
private theorem p1030039 : Nat.Prime 1030039 :=
  certified_prime (a:=19) (f:=[(2, 1), (3, 1), (171673, 1)]) (.cons p2 (.cons p3 (.cons p171673 .nil))) (by decide +kernel)
private theorem p4781441039 : Nat.Prime 4781441039 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (11, 1), (211, 1), (1030039, 1)]) (.cons p2 (.cons p11 (.cons p211 (.cons p1030039 .nil)))) (by decide +kernel)
private theorem p9562882079 : Nat.Prime 9562882079 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (4781441039, 1)]) (.cons p2 (.cons p4781441039 .nil)) (by decide +kernel)
private theorem p334507 : Nat.Prime 334507 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (197, 1), (283, 1)]) (.cons p2 (.cons p3 (.cons p197 (.cons p283 .nil)))) (by decide +kernel)
private theorem p9562886117 : Nat.Prime 9562886117 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (1021, 1), (334507, 1)]) (.cons p2 (.cons p7 (.cons p1021 (.cons p334507 .nil)))) (by decide +kernel)
private theorem row24446 : Covered 24446 24447 :=
  one (certified_pair (j:=24446) (d:=2019) p9562882079 p9562886117 (by decide +kernel))
private theorem p264599 : Nat.Prime 264599 :=
  certified_prime (a:=11) (f:=[(2, 1), (132299, 1)]) (.cons p2 (.cons p132299 .nil)) (by decide +kernel)
private theorem p9563666257 : Nat.Prime 9563666257 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 4), (3, 2), (251, 1), (264599, 1)]) (.cons p2 (.cons p3 (.cons p251 (.cons p264599 .nil)))) (by decide +kernel)
private theorem p3203 : Nat.Prime 3203 :=
  certified_prime (a:=2) (f:=[(2, 1), (1601, 1)]) (.cons p2 (.cons p1601 .nil)) (by decide +kernel)
private theorem p44843 : Nat.Prime 44843 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (3203, 1)]) (.cons p2 (.cons p7 (.cons p3203 .nil))) (by decide +kernel)
private theorem p9563666611 : Nat.Prime 9563666611 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7109, 1), (44843, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7109 (.cons p44843 .nil))))) (by decide +kernel)
private theorem row24447 : Covered 24447 24448 :=
  one (certified_pair (j:=24447) (d:=177) p9563666257 p9563666611 (by decide +kernel))
private theorem p337537 : Nat.Prime 337537 :=
  certified_prime (a:=11) (f:=[(2, 7), (3, 2), (293, 1)]) (.cons p2 (.cons p3 (.cons p293 .nil))) (by decide +kernel)
private theorem p9564448433 : Nat.Prime 9564448433 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (7, 1), (11, 1), (23, 1), (337537, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p23 (.cons p337537 .nil))))) (by decide +kernel)
private theorem p14923 : Nat.Prime 14923 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (829, 1)]) (.cons p2 (.cons p3 (.cons p829 .nil))) (by decide +kernel)
private theorem p956444917 : Nat.Prime 956444917 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 2), (109, 1), (14923, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p109 (.cons p14923 .nil))))) (by decide +kernel)
private theorem p9564449171 : Nat.Prime 9564449171 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (956444917, 1)]) (.cons p2 (.cons p5 (.cons p956444917 .nil))) (by decide +kernel)
private theorem row24448 : Covered 24448 24449 :=
  one (certified_pair (j:=24448) (d:=369) p9564448433 p9564449171 (by decide +kernel))
private theorem p3079 : Nat.Prime 3079 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 4), (19, 1)]) (.cons p2 (.cons p3 (.cons p19 .nil))) (by decide +kernel)
private theorem p1508711 : Nat.Prime 1508711 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 2), (3079, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p3079 .nil)))) (by decide +kernel)
private theorem p3017423 : Nat.Prime 3017423 :=
  certified_prime (a:=5) (f:=[(2, 1), (1508711, 1)]) (.cons p2 (.cons p1508711 .nil)) (by decide +kernel)
private theorem p9565230911 : Nat.Prime 9565230911 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (5, 1), (317, 1), (3017423, 1)]) (.cons p2 (.cons p5 (.cons p317 (.cons p3017423 .nil)))) (by decide +kernel)
private theorem p13033 : Nat.Prime 13033 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (181, 1)]) (.cons p2 (.cons p3 (.cons p181 .nil))) (by decide +kernel)
private theorem p9565231493 : Nat.Prime 9565231493 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (17, 1), (43, 1), (251, 1), (13033, 1)]) (.cons p2 (.cons p17 (.cons p43 (.cons p251 (.cons p13033 .nil))))) (by decide +kernel)
private theorem row24449 : Covered 24449 24450 :=
  one (certified_pair (j:=24449) (d:=291) p9565230911 p9565231493 (by decide +kernel))
private theorem p87313 : Nat.Prime 87313 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (17, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p107 .nil)))) (by decide +kernel)
private theorem p318867077 : Nat.Prime 318867077 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (83, 1), (87313, 1)]) (.cons p2 (.cons p11 (.cons p83 (.cons p87313 .nil)))) (by decide +kernel)
private theorem p9566012311 : Nat.Prime 9566012311 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (318867077, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p318867077 .nil)))) (by decide +kernel)
private theorem p8431 : Nat.Prime 8431 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (281, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p281 .nil)))) (by decide +kernel)
private theorem p797167913 : Nat.Prime 797167913 :=
  certified_prime (a:=3) (f:=[(2, 3), (53, 1), (223, 1), (8431, 1)]) (.cons p2 (.cons p53 (.cons p223 (.cons p8431 .nil)))) (by decide +kernel)
private theorem p9566014957 : Nat.Prime 9566014957 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (797167913, 1)]) (.cons p2 (.cons p3 (.cons p797167913 .nil))) (by decide +kernel)
private theorem row24450 : Covered 24450 24451 :=
  one (certified_pair (j:=24450) (d:=1323) p9566012311 p9566014957 (by decide +kernel))
private theorem p4199647 : Nat.Prime 4199647 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (17, 1), (19, 1), (197, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 (.cons p19 (.cons p197 .nil)))))) (by decide +kernel)
private theorem p9566795867 : Nat.Prime 9566795867 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (17, 1), (67, 1), (4199647, 1)]) (.cons p2 (.cons p17 (.cons p67 (.cons p4199647 .nil)))) (by decide +kernel)
private theorem p276817 : Nat.Prime 276817 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (73, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p73 (.cons p79 .nil)))) (by decide +kernel)
private theorem p14948119 : Nat.Prime 14948119 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (276817, 1)]) (.cons p2 (.cons p3 (.cons p276817 .nil))) (by decide +kernel)
private theorem p59792477 : Nat.Prime 59792477 :=
  certified_prime (a:=2) (f:=[(2, 2), (14948119, 1)]) (.cons p2 (.cons p14948119 .nil)) (by decide +kernel)
private theorem p1195849541 : Nat.Prime 1195849541 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (59792477, 1)]) (.cons p2 (.cons p5 (.cons p59792477 .nil))) (by decide +kernel)
private theorem p9566796329 : Nat.Prime 9566796329 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (1195849541, 1)]) (.cons p2 (.cons p1195849541 .nil)) (by decide +kernel)
private theorem row24451 : Covered 24451 24452 :=
  one (certified_pair (j:=24451) (d:=231) p9566795867 p9566796329 (by decide +kernel))
private theorem p483211 : Nat.Prime 483211 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (5, 1), (7, 1), (13, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 (.cons p59 .nil)))))) (by decide +kernel)
private theorem p17395597 : Nat.Prime 17395597 :=
  certified_prime (a:=14) (f:=[(2, 2), (3, 2), (483211, 1)]) (.cons p2 (.cons p3 (.cons p483211 .nil))) (by decide +kernel)
private theorem p9567578351 : Nat.Prime 9567578351 :=
  certified_prime_with_fuel (fuel:=34) (a:=14) (f:=[(2, 1), (5, 2), (11, 1), (17395597, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p17395597 .nil)))) (by decide +kernel)
private theorem p10753 : Nat.Prime 10753 :=
  certified_prime (a:=11) (f:=[(2, 9), (3, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p43013 : Nat.Prime 43013 :=
  certified_prime (a:=2) (f:=[(2, 2), (10753, 1)]) (.cons p2 (.cons p10753 .nil)) (by decide +kernel)
private theorem p86027 : Nat.Prime 86027 :=
  certified_prime (a:=2) (f:=[(2, 1), (43013, 1)]) (.cons p2 (.cons p43013 .nil)) (by decide +kernel)
private theorem p2391894709 : Nat.Prime 2391894709 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (331, 1), (86027, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p331 (.cons p86027 .nil))))) (by decide +kernel)
private theorem p9567578837 : Nat.Prime 9567578837 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (2391894709, 1)]) (.cons p2 (.cons p2391894709 .nil)) (by decide +kernel)
private theorem row24452 : Covered 24452 24453 :=
  one (certified_pair (j:=24452) (d:=243) p9567578351 p9567578837 (by decide +kernel))
private theorem p20593 : Nat.Prime 20593 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (11, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p329489 : Nat.Prime 329489 :=
  certified_prime (a:=3) (f:=[(2, 4), (20593, 1)]) (.cons p2 (.cons p20593 .nil)) (by decide +kernel)
private theorem p79736339 : Nat.Prime 79736339 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 2), (329489, 1)]) (.cons p2 (.cons p11 (.cons p329489 .nil))) (by decide +kernel)
private theorem p159472679 : Nat.Prime 159472679 :=
  certified_prime (a:=7) (f:=[(2, 1), (79736339, 1)]) (.cons p2 (.cons p79736339 .nil)) (by decide +kernel)
private theorem p9568360741 : Nat.Prime 9568360741 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (159472679, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p159472679 .nil)))) (by decide +kernel)
private theorem p82903 : Nat.Prime 82903 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (41, 1), (337, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p337 .nil)))) (by decide +kernel)
private theorem p331613 : Nat.Prime 331613 :=
  certified_prime (a:=2) (f:=[(2, 2), (82903, 1)]) (.cons p2 (.cons p82903 .nil)) (by decide +kernel)
private theorem p9568361503 : Nat.Prime 9568361503 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (229, 1), (331613, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p229 (.cons p331613 .nil))))) (by decide +kernel)
private theorem row24453 : Covered 24453 24454 :=
  one (certified_pair (j:=24453) (d:=381) p9568360741 p9568361503 (by decide +kernel))
private theorem p68351 : Nat.Prime 68351 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 2), (1367, 1)]) (.cons p2 (.cons p5 (.cons p1367 .nil))) (by decide +kernel)
private theorem p3417551 : Nat.Prime 3417551 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 2), (68351, 1)]) (.cons p2 (.cons p5 (.cons p68351 .nil))) (by decide +kernel)
private theorem p27340409 : Nat.Prime 27340409 :=
  certified_prime (a:=3) (f:=[(2, 3), (3417551, 1)]) (.cons p2 (.cons p3417551 .nil)) (by decide +kernel)
private theorem p9569143151 : Nat.Prime 9569143151 :=
  certified_prime_with_fuel (fuel:=34) (a:=21) (f:=[(2, 1), (5, 2), (7, 1), (27340409, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p27340409 .nil)))) (by decide +kernel)
private theorem p4273 : Nat.Prime 4273 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p89 .nil))) (by decide +kernel)
private theorem p8233 : Nat.Prime 8233 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (7, 3)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p32933 : Nat.Prime 32933 :=
  certified_prime (a:=2) (f:=[(2, 2), (8233, 1)]) (.cons p2 (.cons p8233 .nil)) (by decide +kernel)
private theorem p9569144213 : Nat.Prime 9569144213 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (17, 1), (4273, 1), (32933, 1)]) (.cons p2 (.cons p17 (.cons p4273 (.cons p32933 .nil)))) (by decide +kernel)
private theorem row24454 : Covered 24454 24455 :=
  one (certified_pair (j:=24454) (d:=531) p9569143151 p9569144213 (by decide +kernel))
private theorem p50368033 : Nat.Prime 50368033 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 2), (11, 1), (13, 1), (1223, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p1223 .nil))))) (by decide +kernel)
private theorem p9569926271 : Nat.Prime 9569926271 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (5, 1), (19, 1), (50368033, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p50368033 .nil)))) (by decide +kernel)
private theorem p9569926277 : Nat.Prime 9569926277 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (41, 2), (1193, 2)]) (.cons p2 (.cons p41 (.cons p1193 .nil))) (by decide +kernel)
private theorem row24455 : Covered 24455 24456 :=
  one (certified_pair (j:=24455) (d:=3) p9569926271 p9569926277 (by decide +kernel))
private theorem p33938683 : Nat.Prime 33938683 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (347, 1), (16301, 1)]) (.cons p2 (.cons p3 (.cons p347 (.cons p16301 .nil)))) (by decide +kernel)
private theorem p9570708607 : Nat.Prime 9570708607 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (47, 1), (33938683, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p33938683 .nil)))) (by decide +kernel)
private theorem p4733 : Nat.Prime 4733 :=
  certified_prime (a:=5) (f:=[(2, 2), (7, 1), (13, 2)]) (.cons p2 (.cons p7 (.cons p13 .nil))) (by decide +kernel)
private theorem p9467 : Nat.Prime 9467 :=
  certified_prime (a:=2) (f:=[(2, 1), (4733, 1)]) (.cons p2 (.cons p4733 .nil)) (by decide +kernel)
private theorem p359747 : Nat.Prime 359747 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (9467, 1)]) (.cons p2 (.cons p19 (.cons p9467 .nil))) (by decide +kernel)
private theorem p9570709189 : Nat.Prime 9570709189 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 2), (739, 1), (359747, 1)]) (.cons p2 (.cons p3 (.cons p739 (.cons p359747 .nil)))) (by decide +kernel)
private theorem row24456 : Covered 24456 24457 :=
  one (certified_pair (j:=24456) (d:=291) p9570708607 p9570709189 (by decide +kernel))
private theorem p5897 : Nat.Prime 5897 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (67, 1)]) (.cons p2 (.cons p11 (.cons p67 .nil))) (by decide +kernel)
private theorem p3623 : Nat.Prime 3623 :=
  certified_prime (a:=5) (f:=[(2, 1), (1811, 1)]) (.cons p2 (.cons p1811 .nil)) (by decide +kernel)
private theorem p202889 : Nat.Prime 202889 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (3623, 1)]) (.cons p2 (.cons p7 (.cons p3623 .nil))) (by decide +kernel)
private theorem p4785745733 : Nat.Prime 4785745733 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5897, 1), (202889, 1)]) (.cons p2 (.cons p5897 (.cons p202889 .nil))) (by decide +kernel)
private theorem p9571491467 : Nat.Prime 9571491467 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (4785745733, 1)]) (.cons p2 (.cons p4785745733 .nil)) (by decide +kernel)
private theorem p23189 : Nat.Prime 23189 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (17, 1), (31, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p31 .nil)))) (by decide +kernel)
private theorem p9571491641 : Nat.Prime 9571491641 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 3), (5, 1), (17, 1), (607, 1), (23189, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p607 (.cons p23189 .nil))))) (by decide +kernel)
private theorem row24457 : Covered 24457 24458 :=
  one (certified_pair (j:=24457) (d:=87) p9571491467 p9571491641 (by decide +kernel))
private theorem p3067 : Nat.Prime 3067 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p73 .nil)))) (by decide +kernel)
private theorem p12269 : Nat.Prime 12269 :=
  certified_prime (a:=2) (f:=[(2, 2), (3067, 1)]) (.cons p2 (.cons p3067 .nil)) (by decide +kernel)
private theorem p9572273801 : Nat.Prime 9572273801 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 2), (47, 1), (83, 1), (12269, 1)]) (.cons p2 (.cons p5 (.cons p47 (.cons p83 (.cons p12269 .nil))))) (by decide +kernel)
private theorem p39749 : Nat.Prime 39749 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (523, 1)]) (.cons p2 (.cons p19 (.cons p523 .nil))) (by decide +kernel)
private theorem p9572274683 : Nat.Prime 9572274683 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (347, 2), (39749, 1)]) (.cons p2 (.cons p347 (.cons p39749 .nil))) (by decide +kernel)
private theorem row24458 : Covered 24458 24459 :=
  one (certified_pair (j:=24458) (d:=441) p9572273801 p9572274683 (by decide +kernel))
private theorem p30319 : Nat.Prime 30319 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (31, 1), (163, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p163 .nil)))) (by decide +kernel)
private theorem p667019 : Nat.Prime 667019 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (30319, 1)]) (.cons p2 (.cons p11 (.cons p30319 .nil))) (by decide +kernel)
private theorem p69369977 : Nat.Prime 69369977 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (667019, 1)]) (.cons p2 (.cons p13 (.cons p667019 .nil))) (by decide +kernel)
private theorem p9573056827 : Nat.Prime 9573056827 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (23, 1), (69369977, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p69369977 .nil)))) (by decide +kernel)
private theorem p66479563 : Nat.Prime 66479563 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 3), (31, 1), (151, 1), (263, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p151 (.cons p263 .nil))))) (by decide +kernel)
private theorem p398877379 : Nat.Prime 398877379 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (66479563, 1)]) (.cons p2 (.cons p3 (.cons p66479563 .nil))) (by decide +kernel)
private theorem p9573057097 : Nat.Prime 9573057097 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (3, 1), (398877379, 1)]) (.cons p2 (.cons p3 (.cons p398877379 .nil))) (by decide +kernel)
private theorem row24459 : Covered 24459 24460 :=
  one (certified_pair (j:=24459) (d:=135) p9573056827 p9573057097 (by decide +kernel))
private theorem p2971 : Nat.Prime 2971 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 3), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p322243 : Nat.Prime 322243 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (43, 1), (1249, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p1249 .nil)))) (by decide +kernel)
private theorem p9573839531 : Nat.Prime 9573839531 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (2971, 1), (322243, 1)]) (.cons p2 (.cons p5 (.cons p2971 (.cons p322243 .nil)))) (by decide +kernel)
private theorem p23971 : Nat.Prime 23971 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (5, 1), (17, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p47 .nil))))) (by decide +kernel)
private theorem p671189 : Nat.Prime 671189 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (23971, 1)]) (.cons p2 (.cons p7 (.cons p23971 .nil))) (by decide +kernel)
private theorem p9573839897 : Nat.Prime 9573839897 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (1783, 1), (671189, 1)]) (.cons p2 (.cons p1783 (.cons p671189 .nil))) (by decide +kernel)
private theorem row24460 : Covered 24460 24461 :=
  one (certified_pair (j:=24460) (d:=183) p9573839531 p9573839897 (by decide +kernel))
private theorem p10903 : Nat.Prime 10903 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (23, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p79 .nil)))) (by decide +kernel)
private theorem p9574622093 : Nat.Prime 9574622093 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (79, 1), (397, 1), (10903, 1)]) (.cons p2 (.cons p7 (.cons p79 (.cons p397 (.cons p10903 .nil))))) (by decide +kernel)
private theorem p19867 : Nat.Prime 19867 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p43 .nil))))) (by decide +kernel)
private theorem p26303909 : Nat.Prime 26303909 :=
  certified_prime (a:=2) (f:=[(2, 2), (331, 1), (19867, 1)]) (.cons p2 (.cons p331 (.cons p19867 .nil))) (by decide +kernel)
private theorem p368254727 : Nat.Prime 368254727 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (26303909, 1)]) (.cons p2 (.cons p7 (.cons p26303909 .nil))) (by decide +kernel)
private theorem p9574622903 : Nat.Prime 9574622903 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (13, 1), (368254727, 1)]) (.cons p2 (.cons p13 (.cons p368254727 .nil))) (by decide +kernel)
private theorem row24461 : Covered 24461 24462 :=
  one (certified_pair (j:=24461) (d:=405) p9574622093 p9574622903 (by decide +kernel))
private theorem p393079 : Nat.Prime 393079 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 1), (7, 3), (191, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p191 .nil)))) (by decide +kernel)
private theorem p9575404441 : Nat.Prime 9575404441 :=
  certified_prime_with_fuel (fuel:=34) (a:=23) (f:=[(2, 3), (3, 1), (5, 1), (7, 1), (29, 1), (393079, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p29 (.cons p393079 .nil)))))) (by decide +kernel)
private theorem p10568881 : Nat.Prime 10568881 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 4), (5, 1), (7, 1), (233, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p233 .nil))))) (by decide +kernel)
private theorem p9575406187 : Nat.Prime 9575406187 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (151, 1), (10568881, 1)]) (.cons p2 (.cons p3 (.cons p151 (.cons p10568881 .nil)))) (by decide +kernel)
private theorem row24462 : Covered 24462 24463 :=
  one (certified_pair (j:=24462) (d:=873) p9575404441 p9575406187 (by decide +kernel))
private theorem p4337 : Nat.Prime 4337 :=
  certified_prime (a:=3) (f:=[(2, 4), (271, 1)]) (.cons p2 (.cons p271 .nil)) (by decide +kernel)
private theorem p104089 : Nat.Prime 104089 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (4337, 1)]) (.cons p2 (.cons p3 (.cons p4337 .nil))) (by decide +kernel)
private theorem p104089001 : Nat.Prime 104089001 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 3), (104089, 1)]) (.cons p2 (.cons p5 (.cons p104089 .nil))) (by decide +kernel)
private theorem p9576188093 : Nat.Prime 9576188093 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (23, 1), (104089001, 1)]) (.cons p2 (.cons p23 (.cons p104089001 .nil))) (by decide +kernel)
private theorem p3607 : Nat.Prime 3607 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (601, 1)]) (.cons p2 (.cons p3 (.cons p601 .nil))) (by decide +kernel)
private theorem p9576188231 : Nat.Prime 9576188231 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (5, 1), (7, 1), (17, 1), (23, 1), (97, 1), (3607, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 (.cons p23 (.cons p97 (.cons p3607 .nil))))))) (by decide +kernel)
private theorem row24463 : Covered 24463 24464 :=
  one (certified_pair (j:=24463) (d:=69) p9576188093 p9576188231 (by decide +kernel))
private theorem p2081 : Nat.Prime 2081 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p16649 : Nat.Prime 16649 :=
  certified_prime (a:=3) (f:=[(2, 3), (2081, 1)]) (.cons p2 (.cons p2081 .nil)) (by decide +kernel)
private theorem p5531 : Nat.Prime 5531 :=
  certified_prime (a:=10) (f:=[(2, 1), (5, 1), (7, 1), (79, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p79 .nil)))) (by decide +kernel)
private theorem p143807 : Nat.Prime 143807 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (5531, 1)]) (.cons p2 (.cons p13 (.cons p5531 .nil))) (by decide +kernel)
private theorem p9576970973 : Nat.Prime 9576970973 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (16649, 1), (143807, 1)]) (.cons p2 (.cons p16649 (.cons p143807 .nil))) (by decide +kernel)
private theorem p12791 : Nat.Prime 12791 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (1279, 1)]) (.cons p2 (.cons p5 (.cons p1279 .nil))) (by decide +kernel)
private theorem p102329 : Nat.Prime 102329 :=
  certified_prime (a:=3) (f:=[(2, 3), (12791, 1)]) (.cons p2 (.cons p12791 .nil)) (by decide +kernel)
private theorem p9576971111 : Nat.Prime 9576971111 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (5, 1), (7, 2), (191, 1), (102329, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p191 (.cons p102329 .nil))))) (by decide +kernel)
private theorem row24464 : Covered 24464 24465 :=
  one (certified_pair (j:=24464) (d:=69) p9576970973 p9576971111 (by decide +kernel))
private theorem p69829 : Nat.Prime 69829 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (11, 1), (23, 2)]) (.cons p2 (.cons p3 (.cons p11 (.cons p23 .nil)))) (by decide +kernel)
private theorem p1256923 : Nat.Prime 1256923 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (69829, 1)]) (.cons p2 (.cons p3 (.cons p69829 .nil))) (by decide +kernel)
private theorem p9577753261 : Nat.Prime 9577753261 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (127, 1), (1256923, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p127 (.cons p1256923 .nil))))) (by decide +kernel)
private theorem p1163 : Nat.Prime 1163 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (83, 1)]) (.cons p2 (.cons p7 (.cons p83 .nil))) (by decide +kernel)
private theorem p309359 : Nat.Prime 309359 :=
  certified_prime (a:=13) (f:=[(2, 1), (7, 1), (19, 1), (1163, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p1163 .nil)))) (by decide +kernel)
private theorem p1596292441 : Nat.Prime 1596292441 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (5, 1), (43, 1), (309359, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43 (.cons p309359 .nil))))) (by decide +kernel)
private theorem p9577754647 : Nat.Prime 9577754647 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (1596292441, 1)]) (.cons p2 (.cons p3 (.cons p1596292441 .nil))) (by decide +kernel)
private theorem row24465 : Covered 24465 24466 :=
  one (certified_pair (j:=24465) (d:=693) p9577753261 p9577754647 (by decide +kernel))
private theorem p3650357 : Nat.Prime 3650357 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (43, 1), (1117, 1)]) (.cons p2 (.cons p19 (.cons p43 (.cons p1117 .nil)))) (by decide +kernel)
private theorem p9578536769 : Nat.Prime 9578536769 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 6), (41, 1), (3650357, 1)]) (.cons p2 (.cons p41 (.cons p3650357 .nil))) (by decide +kernel)
private theorem p2039 : Nat.Prime 2039 :=
  certified_prime (a:=7) (f:=[(2, 1), (1019, 1)]) (.cons p2 (.cons p1019 .nil)) (by decide +kernel)
private theorem p4079 : Nat.Prime 4079 :=
  certified_prime (a:=11) (f:=[(2, 1), (2039, 1)]) (.cons p2 (.cons p2039 .nil)) (by decide +kernel)
private theorem p11943313 : Nat.Prime 11943313 :=
  certified_prime (a:=29) (f:=[(2, 4), (3, 1), (61, 1), (4079, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p4079 .nil)))) (by decide +kernel)
private theorem p9578537027 : Nat.Prime 9578537027 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (401, 1), (11943313, 1)]) (.cons p2 (.cons p401 (.cons p11943313 .nil))) (by decide +kernel)
private theorem row24466 : Covered 24466 24467 :=
  one (certified_pair (j:=24466) (d:=129) p9578536769 p9578537027 (by decide +kernel))
private theorem p1699 : Nat.Prime 1699 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (283, 1)]) (.cons p2 (.cons p3 (.cons p283 .nil))) (by decide +kernel)
private theorem p37379 : Nat.Prime 37379 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (1699, 1)]) (.cons p2 (.cons p11 (.cons p1699 .nil))) (by decide +kernel)
private theorem p74759 : Nat.Prime 74759 :=
  certified_prime (a:=11) (f:=[(2, 1), (37379, 1)]) (.cons p2 (.cons p37379 .nil)) (by decide +kernel)
private theorem p2394829807 : Nat.Prime 2394829807 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (19, 1), (281, 1), (74759, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p281 (.cons p74759 .nil))))) (by decide +kernel)
private theorem p9579319229 : Nat.Prime 9579319229 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (2394829807, 1)]) (.cons p2 (.cons p2394829807 .nil)) (by decide +kernel)
private theorem p126043691 : Nat.Prime 126043691 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (61, 1), (127, 1), (1627, 1)]) (.cons p2 (.cons p5 (.cons p61 (.cons p127 (.cons p1627 .nil))))) (by decide +kernel)
private theorem p4789660259 : Nat.Prime 4789660259 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (19, 1), (126043691, 1)]) (.cons p2 (.cons p19 (.cons p126043691 .nil))) (by decide +kernel)
private theorem p9579320519 : Nat.Prime 9579320519 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 1), (4789660259, 1)]) (.cons p2 (.cons p4789660259 .nil)) (by decide +kernel)
private theorem row24467 : Covered 24467 24468 :=
  one (certified_pair (j:=24467) (d:=645) p9579319229 p9579320519 (by decide +kernel))
private theorem p254249 : Nat.Prime 254249 :=
  certified_prime (a:=3) (f:=[(2, 3), (61, 1), (521, 1)]) (.cons p2 (.cons p61 (.cons p521 .nil))) (by decide +kernel)
private theorem p9580102321 : Nat.Prime 9580102321 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 4), (3, 1), (5, 1), (157, 1), (254249, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p157 (.cons p254249 .nil))))) (by decide +kernel)
private theorem p27077 : Nat.Prime 27077 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (967, 1)]) (.cons p2 (.cons p7 (.cons p967 .nil))) (by decide +kernel)
private theorem p216617 : Nat.Prime 216617 :=
  certified_prime (a:=3) (f:=[(2, 3), (27077, 1)]) (.cons p2 (.cons p27077 .nil)) (by decide +kernel)
private theorem p9580103443 : Nat.Prime 9580103443 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 5), (7, 1), (13, 1), (216617, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p216617 .nil))))) (by decide +kernel)
private theorem row24468 : Covered 24468 24469 :=
  one (certified_pair (j:=24468) (d:=561) p9580102321 p9580103443 (by decide +kernel))
private theorem p40163 : Nat.Prime 40163 :=
  certified_prime (a:=2) (f:=[(2, 1), (43, 1), (467, 1)]) (.cons p2 (.cons p43 (.cons p467 .nil))) (by decide +kernel)
private theorem p9580883651 : Nat.Prime 9580883651 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 2), (13, 1), (367, 1), (40163, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p367 (.cons p40163 .nil))))) (by decide +kernel)
private theorem p53161 : Nat.Prime 53161 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 1), (5, 1), (443, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p443 .nil)))) (by decide +kernel)
private theorem p74850689 : Nat.Prime 74850689 :=
  certified_prime (a:=3) (f:=[(2, 7), (11, 1), (53161, 1)]) (.cons p2 (.cons p11 (.cons p53161 .nil))) (by decide +kernel)
private theorem p9580888193 : Nat.Prime 9580888193 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 7), (74850689, 1)]) (.cons p2 (.cons p74850689 .nil)) (by decide +kernel)
private theorem row24469 : Covered 24469 24470 :=
  one (certified_pair (j:=24469) (d:=2271) p9580883651 p9580888193 (by decide +kernel))
private theorem p160309 : Nat.Prime 160309 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (61, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p73 .nil)))) (by decide +kernel)
private theorem p9581668931 : Nat.Prime 9581668931 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (5, 1), (43, 1), (139, 1), (160309, 1)]) (.cons p2 (.cons p5 (.cons p43 (.cons p139 (.cons p160309 .nil))))) (by decide +kernel)
private theorem p11027 : Nat.Prime 11027 :=
  certified_prime (a:=2) (f:=[(2, 1), (37, 1), (149, 1)]) (.cons p2 (.cons p37 (.cons p149 .nil))) (by decide +kernel)
private theorem p1697 : Nat.Prime 1697 :=
  certified_prime (a:=3) (f:=[(2, 5), (53, 1)]) (.cons p2 (.cons p53 .nil)) (by decide +kernel)
private theorem p13577 : Nat.Prime 13577 :=
  certified_prime (a:=3) (f:=[(2, 3), (1697, 1)]) (.cons p2 (.cons p1697 .nil)) (by decide +kernel)
private theorem p9581669057 : Nat.Prime 9581669057 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 6), (11027, 1), (13577, 1)]) (.cons p2 (.cons p11027 (.cons p13577 .nil))) (by decide +kernel)
private theorem row24470 : Covered 24470 24471 :=
  one (certified_pair (j:=24470) (d:=63) p9581668931 p9581669057 (by decide +kernel))
private theorem p10791049 : Nat.Prime 10791049 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (23, 1), (113, 1), (173, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p113 (.cons p173 .nil))))) (by decide +kernel)
private theorem p9582451513 : Nat.Prime 9582451513 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (3, 1), (37, 1), (10791049, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p10791049 .nil)))) (by decide +kernel)
private theorem p2739409 : Nat.Prime 2739409 :=
  certified_prime (a:=17) (f:=[(2, 4), (3, 1), (7, 1), (31, 1), (263, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 (.cons p263 .nil))))) (by decide +kernel)
private theorem p9582452683 : Nat.Prime 9582452683 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (53, 1), (2739409, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p53 (.cons p2739409 .nil))))) (by decide +kernel)
private theorem row24471 : Covered 24471 24472 :=
  one (certified_pair (j:=24471) (d:=585) p9582451513 p9582452683 (by decide +kernel))
private theorem p1213 : Nat.Prime 1213 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p101 .nil))) (by decide +kernel)
private theorem p41243 : Nat.Prime 41243 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (1213, 1)]) (.cons p2 (.cons p17 (.cons p1213 .nil))) (by decide +kernel)
private theorem p824861 : Nat.Prime 824861 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (41243, 1)]) (.cons p2 (.cons p5 (.cons p41243 .nil))) (by decide +kernel)
private theorem p9583235099 : Nat.Prime 9583235099 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (37, 1), (157, 1), (824861, 1)]) (.cons p2 (.cons p37 (.cons p157 (.cons p824861 .nil)))) (by decide +kernel)
private theorem p9583235369 : Nat.Prime 9583235369 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (7, 2), (29, 2), (41, 1), (709, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p41 (.cons p709 .nil))))) (by decide +kernel)
private theorem row24472 : Covered 24472 24473 :=
  one (certified_pair (j:=24472) (d:=135) p9583235099 p9583235369 (by decide +kernel))
private theorem p96013 : Nat.Prime 96013 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (7, 1), (127, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p127 .nil)))) (by decide +kernel)
private theorem p9584017661 : Nat.Prime 9584017661 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (23, 1), (31, 1), (96013, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p23 (.cons p31 (.cons p96013 .nil)))))) (by decide +kernel)
private theorem p9584019143 : Nat.Prime 9584019143 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (79, 1), (139, 1), (181, 1), (2411, 1)]) (.cons p2 (.cons p79 (.cons p139 (.cons p181 (.cons p2411 .nil))))) (by decide +kernel)
private theorem row24473 : Covered 24473 24474 :=
  one (certified_pair (j:=24473) (d:=741) p9584017661 p9584019143 (by decide +kernel))
private theorem p3527 : Nat.Prime 3527 :=
  certified_prime (a:=5) (f:=[(2, 1), (41, 1), (43, 1)]) (.cons p2 (.cons p41 (.cons p43 .nil))) (by decide +kernel)
private theorem p91703 : Nat.Prime 91703 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (3527, 1)]) (.cons p2 (.cons p13 (.cons p3527 .nil))) (by decide +kernel)
private theorem p2384279 : Nat.Prime 2384279 :=
  certified_prime (a:=14) (f:=[(2, 1), (13, 1), (91703, 1)]) (.cons p2 (.cons p13 (.cons p91703 .nil))) (by decide +kernel)
private theorem p9584801581 : Nat.Prime 9584801581 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (67, 1), (2384279, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p67 (.cons p2384279 .nil))))) (by decide +kernel)
private theorem p48408089 : Nat.Prime 48408089 :=
  certified_prime (a:=3) (f:=[(2, 3), (101, 1), (181, 1), (331, 1)]) (.cons p2 (.cons p101 (.cons p181 (.cons p331 .nil)))) (by decide +kernel)
private theorem p9584801623 : Nat.Prime 9584801623 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (11, 1), (48408089, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p48408089 .nil)))) (by decide +kernel)
private theorem row24474 : Covered 24474 24475 :=
  one (certified_pair (j:=24474) (d:=21) p9584801581 p9584801623 (by decide +kernel))
private theorem p226631 : Nat.Prime 226631 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (131, 1), (173, 1)]) (.cons p2 (.cons p5 (.cons p131 (.cons p173 .nil)))) (by decide +kernel)
private theorem p9585584777 : Nat.Prime 9585584777 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (17, 1), (311, 1), (226631, 1)]) (.cons p2 (.cons p17 (.cons p311 (.cons p226631 .nil)))) (by decide +kernel)
private theorem p15331 : Nat.Prime 15331 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p73 .nil))))) (by decide +kernel)
private theorem p337283 : Nat.Prime 337283 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (15331, 1)]) (.cons p2 (.cons p11 (.cons p15331 .nil))) (by decide +kernel)
private theorem p4721963 : Nat.Prime 4721963 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (337283, 1)]) (.cons p2 (.cons p7 (.cons p337283 .nil))) (by decide +kernel)
private theorem p9585584891 : Nat.Prime 9585584891 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (5, 1), (7, 1), (29, 1), (4721963, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p29 (.cons p4721963 .nil))))) (by decide +kernel)
private theorem row24475 : Covered 24475 24476 :=
  one (certified_pair (j:=24475) (d:=57) p9585584777 p9585584891 (by decide +kernel))
private theorem p3438439 : Nat.Prime 3438439 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (197, 1), (2909, 1)]) (.cons p2 (.cons p3 (.cons p197 (.cons p2909 .nil)))) (by decide +kernel)
private theorem p9586367933 : Nat.Prime 9586367933 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (17, 1), (41, 1), (3438439, 1)]) (.cons p2 (.cons p17 (.cons p41 (.cons p3438439 .nil)))) (by decide +kernel)
private theorem p4275811 : Nat.Prime 4275811 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (7, 1), (11, 1), (617, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p617 .nil)))))) (by decide +kernel)
private theorem p9586368263 : Nat.Prime 9586368263 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (19, 1), (59, 1), (4275811, 1)]) (.cons p2 (.cons p19 (.cons p59 (.cons p4275811 .nil)))) (by decide +kernel)
private theorem row24476 : Covered 24476 24477 :=
  one (certified_pair (j:=24476) (d:=165) p9586367933 p9586368263 (by decide +kernel))
private theorem p1669 : Nat.Prime 1669 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p139 .nil))) (by decide +kernel)
private theorem p340477 : Nat.Prime 340477 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (17, 1), (1669, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p1669 .nil)))) (by decide +kernel)
private theorem p9587151367 : Nat.Prime 9587151367 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (19, 2), (340477, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 (.cons p340477 .nil))))) (by decide +kernel)
private theorem p1439 : Nat.Prime 1439 :=
  certified_prime (a:=7) (f:=[(2, 1), (719, 1)]) (.cons p2 (.cons p719 .nil)) (by decide +kernel)
private theorem p20147 : Nat.Prime 20147 :=
  certified_prime (a:=6) (f:=[(2, 1), (7, 1), (1439, 1)]) (.cons p2 (.cons p7 (.cons p1439 .nil))) (by decide +kernel)
private theorem p9587151421 : Nat.Prime 9587151421 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (11, 1), (103, 1), (20147, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p103 (.cons p20147 .nil))))))) (by decide +kernel)
private theorem row24477 : Covered 24477 24478 :=
  one (certified_pair (j:=24477) (d:=27) p9587151367 p9587151421 (by decide +kernel))
private theorem p3229 : Nat.Prime 3229 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (269, 1)]) (.cons p2 (.cons p3 (.cons p269 .nil))) (by decide +kernel)
private theorem p9587934281 : Nat.Prime 9587934281 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 1), (19, 1), (3229, 1), (3907, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p3229 (.cons p3907 .nil))))) (by decide +kernel)
private theorem p21692161 : Nat.Prime 21692161 :=
  certified_prime (a:=11) (f:=[(2, 8), (3, 2), (5, 1), (7, 1), (269, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p269 .nil))))) (by decide +kernel)
private theorem p9587935163 : Nat.Prime 9587935163 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (13, 1), (17, 1), (21692161, 1)]) (.cons p2 (.cons p13 (.cons p17 (.cons p21692161 .nil)))) (by decide +kernel)
private theorem row24478 : Covered 24478 24479 :=
  one (certified_pair (j:=24478) (d:=441) p9587934281 p9587935163 (by decide +kernel))
private theorem p10200763 : Nat.Prime 10200763 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (11, 1), (13, 1), (1321, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p1321 .nil))))) (by decide +kernel)
private theorem p9588717221 : Nat.Prime 9588717221 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (47, 1), (10200763, 1)]) (.cons p2 (.cons p5 (.cons p47 (.cons p10200763 .nil)))) (by decide +kernel)
private theorem p619987 : Nat.Prime 619987 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (191, 1), (541, 1)]) (.cons p2 (.cons p3 (.cons p191 (.cons p541 .nil)))) (by decide +kernel)
private theorem p9588718943 : Nat.Prime 9588718943 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (11, 1), (19, 1), (37, 1), (619987, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p37 (.cons p619987 .nil))))) (by decide +kernel)
private theorem row24479 : Covered 24479 24480 :=
  one (certified_pair (j:=24479) (d:=861) p9588717221 p9588718943 (by decide +kernel))
private theorem p3797 : Nat.Prime 3797 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (73, 1)]) (.cons p2 (.cons p13 (.cons p73 .nil))) (by decide +kernel)
private theorem p22783 : Nat.Prime 22783 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (3797, 1)]) (.cons p2 (.cons p3 (.cons p3797 .nil))) (by decide +kernel)
private theorem p9589501399 : Nat.Prime 9589501399 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (29, 1), (41, 1), (59, 1), (22783, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p41 (.cons p59 (.cons p22783 .nil)))))) (by decide +kernel)
private theorem p1789 : Nat.Prime 1789 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (149, 1)]) (.cons p2 (.cons p3 (.cons p149 .nil))) (by decide +kernel)
private theorem p2690657 : Nat.Prime 2690657 :=
  certified_prime (a:=5) (f:=[(2, 5), (47, 1), (1789, 1)]) (.cons p2 (.cons p47 (.cons p1789 .nil))) (by decide +kernel)
private theorem p9589501549 : Nat.Prime 9589501549 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 2), (3, 4), (11, 1), (2690657, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p2690657 .nil)))) (by decide +kernel)
private theorem row24480 : Covered 24480 24481 :=
  one (certified_pair (j:=24480) (d:=75) p9589501399 p9589501549 (by decide +kernel))
private theorem p46703 : Nat.Prime 46703 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (1229, 1)]) (.cons p2 (.cons p19 (.cons p1229 .nil))) (by decide +kernel)
private theorem p93407 : Nat.Prime 93407 :=
  certified_prime (a:=5) (f:=[(2, 1), (46703, 1)]) (.cons p2 (.cons p46703 .nil)) (by decide +kernel)
private theorem p12890167 : Nat.Prime 12890167 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (23, 1), (93407, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p93407 .nil)))) (by decide +kernel)
private theorem p77341003 : Nat.Prime 77341003 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (12890167, 1)]) (.cons p2 (.cons p3 (.cons p12890167 .nil))) (by decide +kernel)
private theorem p9590284373 : Nat.Prime 9590284373 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (31, 1), (77341003, 1)]) (.cons p2 (.cons p31 (.cons p77341003 .nil))) (by decide +kernel)
private theorem p5519 : Nat.Prime 5519 :=
  certified_prime (a:=13) (f:=[(2, 1), (31, 1), (89, 1)]) (.cons p2 (.cons p31 (.cons p89 .nil))) (by decide +kernel)
private theorem p1291447 : Nat.Prime 1291447 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (13, 1), (5519, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p5519 .nil)))) (by decide +kernel)
private theorem p9590285423 : Nat.Prime 9590285423 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (47, 1), (79, 1), (1291447, 1)]) (.cons p2 (.cons p47 (.cons p79 (.cons p1291447 .nil)))) (by decide +kernel)
private theorem row24481 : Covered 24481 24482 :=
  one (certified_pair (j:=24481) (d:=525) p9590284373 p9590285423 (by decide +kernel))
private theorem p72161 : Nat.Prime 72161 :=
  certified_prime (a:=6) (f:=[(2, 5), (5, 1), (11, 1), (41, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p41 .nil)))) (by decide +kernel)
private theorem p1876187 : Nat.Prime 1876187 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (72161, 1)]) (.cons p2 (.cons p13 (.cons p72161 .nil))) (by decide +kernel)
private theorem p67542733 : Nat.Prime 67542733 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (1876187, 1)]) (.cons p2 (.cons p3 (.cons p1876187 .nil))) (by decide +kernel)
private theorem p9591068087 : Nat.Prime 9591068087 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (71, 1), (67542733, 1)]) (.cons p2 (.cons p71 (.cons p67542733 .nil))) (by decide +kernel)
private theorem p6269 : Nat.Prime 6269 :=
  certified_prime (a:=2) (f:=[(2, 2), (1567, 1)]) (.cons p2 (.cons p1567 .nil)) (by decide +kernel)
private theorem p68507633 : Nat.Prime 68507633 :=
  certified_prime (a:=3) (f:=[(2, 4), (683, 1), (6269, 1)]) (.cons p2 (.cons p683 (.cons p6269 .nil))) (by decide +kernel)
private theorem p9591068621 : Nat.Prime 9591068621 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (68507633, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p68507633 .nil)))) (by decide +kernel)
private theorem row24482 : Covered 24482 24483 :=
  one (certified_pair (j:=24482) (d:=267) p9591068087 p9591068621 (by decide +kernel))
private theorem p206303 : Nat.Prime 206303 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (61, 1), (89, 1)]) (.cons p2 (.cons p19 (.cons p61 (.cons p89 .nil)))) (by decide +kernel)
private theorem p9591851683 : Nat.Prime 9591851683 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 4), (7, 1), (41, 1), (206303, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p41 (.cons p206303 .nil))))) (by decide +kernel)
private theorem p2087 : Nat.Prime 2087 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (149, 1)]) (.cons p2 (.cons p7 (.cons p149 .nil))) (by decide +kernel)
private theorem p9591852001 : Nat.Prime 9591852001 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 5), (3, 1), (5, 3), (383, 1), (2087, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p383 (.cons p2087 .nil))))) (by decide +kernel)
private theorem row24483 : Covered 24483 24484 :=
  one (certified_pair (j:=24483) (d:=159) p9591851683 p9591852001 (by decide +kernel))
private theorem p127453 : Nat.Prime 127453 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (19, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 (.cons p43 .nil))))) (by decide +kernel)
private theorem p764719 : Nat.Prime 764719 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (127453, 1)]) (.cons p2 (.cons p3 (.cons p127453 .nil))) (by decide +kernel)
private theorem p9592635137 : Nat.Prime 9592635137 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 8), (7, 2), (764719, 1)]) (.cons p2 (.cons p7 (.cons p764719 .nil))) (by decide +kernel)
private theorem p24473 : Nat.Prime 24473 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (19, 1), (23, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p23 .nil)))) (by decide +kernel)
private theorem p3524113 : Nat.Prime 3524113 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (24473, 1)]) (.cons p2 (.cons p3 (.cons p24473 .nil))) (by decide +kernel)
private theorem p9592635587 : Nat.Prime 9592635587 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (1361, 1), (3524113, 1)]) (.cons p2 (.cons p1361 (.cons p3524113 .nil))) (by decide +kernel)
private theorem row24484 : Covered 24484 24485 :=
  one (certified_pair (j:=24484) (d:=225) p9592635137 p9592635587 (by decide +kernel))
private theorem p244157 : Nat.Prime 244157 :=
  certified_prime (a:=3) (f:=[(2, 2), (11, 1), (31, 1), (179, 1)]) (.cons p2 (.cons p11 (.cons p31 (.cons p179 .nil)))) (by decide +kernel)
private theorem p9277967 : Nat.Prime 9277967 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (244157, 1)]) (.cons p2 (.cons p19 (.cons p244157 .nil))) (by decide +kernel)
private theorem p9593417879 : Nat.Prime 9593417879 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (11, 1), (47, 1), (9277967, 1)]) (.cons p2 (.cons p11 (.cons p47 (.cons p9277967 .nil)))) (by decide +kernel)
private theorem p13723 : Nat.Prime 13723 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (2287, 1)]) (.cons p2 (.cons p3 (.cons p2287 .nil))) (by decide +kernel)
private theorem p24967 : Nat.Prime 24967 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (19, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p73 .nil)))) (by decide +kernel)
private theorem p9593419949 : Nat.Prime 9593419949 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (13723, 1), (24967, 1)]) (.cons p2 (.cons p7 (.cons p13723 (.cons p24967 .nil)))) (by decide +kernel)
private theorem row24485 : Covered 24485 24486 :=
  one (certified_pair (j:=24485) (d:=1035) p9593417879 p9593419949 (by decide +kernel))
private theorem p93719 : Nat.Prime 93719 :=
  certified_prime (a:=13) (f:=[(2, 1), (47, 1), (997, 1)]) (.cons p2 (.cons p47 (.cons p997 .nil))) (by decide +kernel)
private theorem p9594201469 : Nat.Prime 9594201469 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 2), (3, 1), (19, 1), (449, 1), (93719, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p449 (.cons p93719 .nil))))) (by decide +kernel)
private theorem p4423 : Nat.Prime 4423 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p67 .nil)))) (by decide +kernel)
private theorem p9594203527 : Nat.Prime 9594203527 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (37, 1), (3257, 1), (4423, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p3257 (.cons p4423 .nil))))) (by decide +kernel)
private theorem row24486 : Covered 24486 24487 :=
  one (certified_pair (j:=24486) (d:=1029) p9594201469 p9594203527 (by decide +kernel))
private theorem p1511 : Nat.Prime 1511 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (151, 1)]) (.cons p2 (.cons p5 (.cons p151 .nil))) (by decide +kernel)
private theorem p3191 : Nat.Prime 3191 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (11, 1), (29, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p29 .nil)))) (by decide +kernel)
private theorem p9594985991 : Nat.Prime 9594985991 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 1), (5, 1), (199, 1), (1511, 1), (3191, 1)]) (.cons p2 (.cons p5 (.cons p199 (.cons p1511 (.cons p3191 .nil))))) (by decide +kernel)
private theorem p154439 : Nat.Prime 154439 :=
  certified_prime (a:=19) (f:=[(2, 1), (37, 1), (2087, 1)]) (.cons p2 (.cons p37 (.cons p2087 .nil))) (by decide +kernel)
private theorem p218067869 : Nat.Prime 218067869 :=
  certified_prime (a:=2) (f:=[(2, 2), (353, 1), (154439, 1)]) (.cons p2 (.cons p353 (.cons p154439 .nil))) (by decide +kernel)
private theorem p9594986237 : Nat.Prime 9594986237 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (11, 1), (218067869, 1)]) (.cons p2 (.cons p11 (.cons p218067869 .nil))) (by decide +kernel)
private theorem row24487 : Covered 24487 24488 :=
  one (certified_pair (j:=24487) (d:=123) p9594985991 p9594986237 (by decide +kernel))
private theorem p589783 : Nat.Prime 589783 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (98297, 1)]) (.cons p2 (.cons p3 (.cons p98297 .nil))) (by decide +kernel)
private theorem p9595769411 : Nat.Prime 9595769411 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (1627, 1), (589783, 1)]) (.cons p2 (.cons p5 (.cons p1627 (.cons p589783 .nil)))) (by decide +kernel)
private theorem p3123623 : Nat.Prime 3123623 :=
  certified_prime (a:=5) (f:=[(2, 1), (31, 1), (83, 1), (607, 1)]) (.cons p2 (.cons p31 (.cons p83 (.cons p607 .nil)))) (by decide +kernel)
private theorem p37483477 : Nat.Prime 37483477 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (3123623, 1)]) (.cons p2 (.cons p3 (.cons p3123623 .nil))) (by decide +kernel)
private theorem p9595770113 : Nat.Prime 9595770113 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 8), (37483477, 1)]) (.cons p2 (.cons p37483477 .nil)) (by decide +kernel)
private theorem row24488 : Covered 24488 24489 :=
  one (certified_pair (j:=24488) (d:=351) p9595769411 p9595770113 (by decide +kernel))
private theorem p5443 : Nat.Prime 5443 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (907, 1)]) (.cons p2 (.cons p3 (.cons p907 .nil))) (by decide +kernel)
private theorem p106628371 : Nat.Prime 106628371 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (653, 1), (5443, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p653 (.cons p5443 .nil))))) (by decide +kernel)
private theorem p9596553391 : Nat.Prime 9596553391 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (106628371, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p106628371 .nil)))) (by decide +kernel)
private theorem p905677 : Nat.Prime 905677 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (71, 1), (1063, 1)]) (.cons p2 (.cons p3 (.cons p71 (.cons p1063 .nil)))) (by decide +kernel)
private theorem p9596553493 : Nat.Prime 9596553493 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (883, 1), (905677, 1)]) (.cons p2 (.cons p3 (.cons p883 (.cons p905677 .nil)))) (by decide +kernel)
private theorem row24489 : Covered 24489 24490 :=
  one (certified_pair (j:=24489) (d:=51) p9596553391 p9596553493 (by decide +kernel))
private theorem p12253 : Nat.Prime 12253 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1021, 1)]) (.cons p2 (.cons p3 (.cons p1021 .nil))) (by decide +kernel)
private theorem p3014239 : Nat.Prime 3014239 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (41, 1), (12253, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p12253 .nil)))) (by decide +kernel)
private theorem p9597336977 : Nat.Prime 9597336977 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (199, 1), (3014239, 1)]) (.cons p2 (.cons p199 (.cons p3014239 .nil))) (by decide +kernel)
private theorem p2851 : Nat.Prime 2851 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 2), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p598711 : Nat.Prime 598711 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (2851, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p2851 .nil))))) (by decide +kernel)
private theorem p9597337331 : Nat.Prime 9597337331 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (5, 1), (7, 1), (229, 1), (598711, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p229 (.cons p598711 .nil))))) (by decide +kernel)
private theorem row24490 : Covered 24490 24491 :=
  one (certified_pair (j:=24490) (d:=177) p9597336977 p9597337331 (by decide +kernel))
private theorem p57131671 : Nat.Prime 57131671 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (5, 1), (19, 1), (113, 1), (887, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p113 (.cons p887 .nil)))))) (by decide +kernel)
private theorem p2399530183 : Nat.Prime 2399530183 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (7, 1), (57131671, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p57131671 .nil)))) (by decide +kernel)
private theorem p9598120733 : Nat.Prime 9598120733 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (2399530183, 1)]) (.cons p2 (.cons p2399530183 .nil)) (by decide +kernel)
private theorem p7757 : Nat.Prime 7757 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (277, 1)]) (.cons p2 (.cons p7 (.cons p277 .nil))) (by decide +kernel)
private theorem p760187 : Nat.Prime 760187 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (7757, 1)]) (.cons p2 (.cons p7 (.cons p7757 .nil))) (by decide +kernel)
private theorem p9598121063 : Nat.Prime 9598121063 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (59, 1), (107, 1), (760187, 1)]) (.cons p2 (.cons p59 (.cons p107 (.cons p760187 .nil)))) (by decide +kernel)
private theorem row24491 : Covered 24491 24492 :=
  one (certified_pair (j:=24491) (d:=165) p9598120733 p9598121063 (by decide +kernel))
private theorem p13241 : Nat.Prime 13241 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (331, 1)]) (.cons p2 (.cons p5 (.cons p331 .nil))) (by decide +kernel)
private theorem p120823 : Nat.Prime 120823 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (13, 1), (1549, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p1549 .nil)))) (by decide +kernel)
private theorem p9598904059 : Nat.Prime 9598904059 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (13241, 1), (120823, 1)]) (.cons p2 (.cons p3 (.cons p13241 (.cons p120823 .nil)))) (by decide +kernel)
private theorem p19045447 : Nat.Prime 19045447 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (547, 1), (829, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p547 (.cons p829 .nil))))) (by decide +kernel)
private theorem p9598905289 : Nat.Prime 9598905289 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 3), (3, 2), (7, 1), (19045447, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19045447 .nil)))) (by decide +kernel)
private theorem row24492 : Covered 24492 24493 :=
  one (certified_pair (j:=24492) (d:=615) p9598904059 p9598905289 (by decide +kernel))
private theorem p3061 : Nat.Prime 3061 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (5, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p8167 : Nat.Prime 8167 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1361, 1)]) (.cons p2 (.cons p3 (.cons p1361 .nil))) (by decide +kernel)
private theorem p149995123 : Nat.Prime 149995123 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (3061, 1), (8167, 1)]) (.cons p2 (.cons p3 (.cons p3061 (.cons p8167 .nil)))) (by decide +kernel)
private theorem p9599687873 : Nat.Prime 9599687873 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 6), (149995123, 1)]) (.cons p2 (.cons p149995123 .nil)) (by decide +kernel)
private theorem p469193 : Nat.Prime 469193 :=
  certified_prime (a:=3) (f:=[(2, 3), (223, 1), (263, 1)]) (.cons p2 (.cons p223 (.cons p263 .nil))) (by decide +kernel)
private theorem p30966739 : Nat.Prime 30966739 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (469193, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p469193 .nil)))) (by decide +kernel)
private theorem p9599689091 : Nat.Prime 9599689091 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (5, 1), (31, 1), (30966739, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p30966739 .nil)))) (by decide +kernel)
private theorem row24493 : Covered 24493 24494 :=
  one (certified_pair (j:=24493) (d:=609) p9599687873 p9599689091 (by decide +kernel))
private theorem p8329 : Nat.Prime 8329 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (347, 1)]) (.cons p2 (.cons p3 (.cons p347 .nil))) (by decide +kernel)
private theorem p19673099 : Nat.Prime 19673099 :=
  certified_prime (a:=2) (f:=[(2, 1), (1181, 1), (8329, 1)]) (.cons p2 (.cons p1181 (.cons p8329 .nil))) (by decide +kernel)
private theorem p9600472313 : Nat.Prime 9600472313 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (61, 1), (19673099, 1)]) (.cons p2 (.cons p61 (.cons p19673099 .nil))) (by decide +kernel)
private theorem p5501 : Nat.Prime 5501 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 3), (11, 1)]) (.cons p2 (.cons p5 (.cons p11 .nil))) (by decide +kernel)
private theorem p561103 : Nat.Prime 561103 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (5501, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p5501 .nil)))) (by decide +kernel)
private theorem p9600472331 : Nat.Prime 9600472331 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (5, 1), (29, 1), (59, 1), (561103, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p59 (.cons p561103 .nil))))) (by decide +kernel)
private theorem row24494 : Covered 24494 24495 :=
  one (certified_pair (j:=24494) (d:=9) p9600472313 p9600472331 (by decide +kernel))
private theorem p6400837 : Nat.Prime 6400837 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 3), (13, 1), (47, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p47 (.cons p97 .nil))))) (by decide +kernel)
private theorem p9601255501 : Nat.Prime 9601255501 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 2), (3, 1), (5, 3), (6400837, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p6400837 .nil)))) (by decide +kernel)
private theorem p93323 : Nat.Prime 93323 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (1609, 1)]) (.cons p2 (.cons p29 (.cons p1609 .nil))) (by decide +kernel)
private theorem p9601256887 : Nat.Prime 9601256887 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (3, 1), (13, 1), (1319, 1), (93323, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p1319 (.cons p93323 .nil))))) (by decide +kernel)
private theorem row24495 : Covered 24495 24496 :=
  one (certified_pair (j:=24495) (d:=693) p9601255501 p9601256887 (by decide +kernel))
private theorem p305369 : Nat.Prime 305369 :=
  certified_prime (a:=6) (f:=[(2, 3), (7, 2), (19, 1), (41, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p41 .nil)))) (by decide +kernel)
private theorem p610739 : Nat.Prime 610739 :=
  certified_prime (a:=2) (f:=[(2, 1), (305369, 1)]) (.cons p2 (.cons p305369 .nil)) (by decide +kernel)
private theorem p9602038559 : Nat.Prime 9602038559 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (7, 1), (1123, 1), (610739, 1)]) (.cons p2 (.cons p7 (.cons p1123 (.cons p610739 .nil)))) (by decide +kernel)
private theorem p62191 : Nat.Prime 62191 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (691, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p691 .nil)))) (by decide +kernel)
private theorem p9602041637 : Nat.Prime 9602041637 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 2), (11, 3), (29, 1), (62191, 1)]) (.cons p2 (.cons p11 (.cons p29 (.cons p62191 .nil)))) (by decide +kernel)
private theorem row24496 : Covered 24496 24497 :=
  one (certified_pair (j:=24496) (d:=1539) p9602038559 p9602041637 (by decide +kernel))
private theorem p9602823341 : Nat.Prime 9602823341 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 2), (5, 1), (11, 1), (139, 1), (241, 1), (1303, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p139 (.cons p241 (.cons p1303 .nil)))))) (by decide +kernel)
private theorem p12917 : Nat.Prime 12917 :=
  certified_prime (a:=2) (f:=[(2, 2), (3229, 1)]) (.cons p2 (.cons p3229 .nil)) (by decide +kernel)
private theorem p568349 : Nat.Prime 568349 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (12917, 1)]) (.cons p2 (.cons p11 (.cons p12917 .nil))) (by decide +kernel)
private theorem p436492033 : Nat.Prime 436492033 :=
  certified_prime (a:=5) (f:=[(2, 8), (3, 1), (568349, 1)]) (.cons p2 (.cons p3 (.cons p568349 .nil))) (by decide +kernel)
private theorem p9602824727 : Nat.Prime 9602824727 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (11, 1), (436492033, 1)]) (.cons p2 (.cons p11 (.cons p436492033 .nil))) (by decide +kernel)
private theorem row24497 : Covered 24497 24498 :=
  one (certified_pair (j:=24497) (d:=693) p9602823341 p9602824727 (by decide +kernel))
private theorem p258161 : Nat.Prime 258161 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (7, 1), (461, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p461 .nil)))) (by decide +kernel)
private theorem p516323 : Nat.Prime 516323 :=
  certified_prime (a:=2) (f:=[(2, 1), (258161, 1)]) (.cons p2 (.cons p258161 .nil)) (by decide +kernel)
private theorem p800300651 : Nat.Prime 800300651 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (31, 1), (516323, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p516323 .nil)))) (by decide +kernel)
private theorem p9603607813 : Nat.Prime 9603607813 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (800300651, 1)]) (.cons p2 (.cons p3 (.cons p800300651 .nil))) (by decide +kernel)
private theorem p3371 : Nat.Prime 3371 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (337, 1)]) (.cons p2 (.cons p5 (.cons p337 .nil))) (by decide +kernel)
private theorem p9603608191 : Nat.Prime 9603608191 :=
  certified_prime_with_fuel (fuel:=34) (a:=22) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (89, 1), (97, 1), (3371, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p89 (.cons p97 (.cons p3371 .nil))))))) (by decide +kernel)
private theorem row24498 : Covered 24498 24499 :=
  one (certified_pair (j:=24498) (d:=189) p9603607813 p9603608191 (by decide +kernel))
private theorem p33083 : Nat.Prime 33083 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (17, 1), (139, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p139 .nil)))) (by decide +kernel)
private theorem p9604391897 : Nat.Prime 9604391897 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (11, 1), (3299, 1), (33083, 1)]) (.cons p2 (.cons p11 (.cons p3299 (.cons p33083 .nil)))) (by decide +kernel)
private theorem p9604392107 : Nat.Prime 9604392107 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (41, 1), (211, 1), (389, 1), (1427, 1)]) (.cons p2 (.cons p41 (.cons p211 (.cons p389 (.cons p1427 .nil))))) (by decide +kernel)
private theorem row24499 : Covered 24499 24500 :=
  one (certified_pair (j:=24499) (d:=105) p9604391897 p9604392107 (by decide +kernel))
private theorem p280771 : Nat.Prime 280771 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 2), (191, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p191 .nil))))) (by decide +kernel)
private theorem p9605175911 : Nat.Prime 9605175911 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (11, 1), (311, 1), (280771, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p311 (.cons p280771 .nil))))) (by decide +kernel)
private theorem p10305983 : Nat.Prime 10305983 :=
  certified_prime (a:=5) (f:=[(2, 1), (43, 1), (293, 1), (409, 1)]) (.cons p2 (.cons p43 (.cons p293 (.cons p409 .nil)))) (by decide +kernel)
private theorem p9605176157 : Nat.Prime 9605176157 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (233, 1), (10305983, 1)]) (.cons p2 (.cons p233 (.cons p10305983 .nil))) (by decide +kernel)
private theorem row24500 : Covered 24500 24501 :=
  one (certified_pair (j:=24500) (d:=123) p9605175911 p9605176157 (by decide +kernel))
private theorem p3247451 : Nat.Prime 3247451 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (107, 1), (607, 1)]) (.cons p2 (.cons p5 (.cons p107 (.cons p607 .nil)))) (by decide +kernel)
private theorem p9605960059 : Nat.Prime 9605960059 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (17, 1), (29, 1), (3247451, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p29 (.cons p3247451 .nil))))) (by decide +kernel)
private theorem p11317 : Nat.Prime 11317 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (23, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p41 .nil)))) (by decide +kernel)
private theorem p11789 : Nat.Prime 11789 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (421, 1)]) (.cons p2 (.cons p7 (.cons p421 .nil))) (by decide +kernel)
private theorem p9605960137 : Nat.Prime 9605960137 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (3, 2), (11317, 1), (11789, 1)]) (.cons p2 (.cons p3 (.cons p11317 (.cons p11789 .nil)))) (by decide +kernel)
private theorem row24501 : Covered 24501 24502 :=
  one (certified_pair (j:=24501) (d:=39) p9605960059 p9605960137 (by decide +kernel))
private theorem p1303493 : Nat.Prime 1303493 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (29, 1), (661, 1)]) (.cons p2 (.cons p17 (.cons p29 (.cons p661 .nil)))) (by decide +kernel)
private theorem p9606743411 : Nat.Prime 9606743411 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (5, 1), (11, 1), (67, 1), (1303493, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p67 (.cons p1303493 .nil))))) (by decide +kernel)
private theorem p28657 : Nat.Prime 28657 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (199, 1)]) (.cons p2 (.cons p3 (.cons p199 .nil))) (by decide +kernel)
private theorem p6189913 : Nat.Prime 6189913 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (28657, 1)]) (.cons p2 (.cons p3 (.cons p28657 .nil))) (by decide +kernel)
private theorem p9606744977 : Nat.Prime 9606744977 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (97, 1), (6189913, 1)]) (.cons p2 (.cons p97 (.cons p6189913 .nil))) (by decide +kernel)
private theorem row24502 : Covered 24502 24503 :=
  one (certified_pair (j:=24502) (d:=783) p9606743411 p9606744977 (by decide +kernel))
private theorem p37529407 : Nat.Prime 37529407 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 5), (31, 1), (47, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p47 (.cons p53 .nil))))) (by decide +kernel)
private theorem p9607528193 : Nat.Prime 9607528193 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 8), (37529407, 1)]) (.cons p2 (.cons p37529407 .nil)) (by decide +kernel)
private theorem p17207 : Nat.Prime 17207 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (1229, 1)]) (.cons p2 (.cons p7 (.cons p1229 .nil))) (by decide +kernel)
private theorem p9607528451 : Nat.Prime 9607528451 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 2), (13, 1), (859, 1), (17207, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p859 (.cons p17207 .nil))))) (by decide +kernel)
private theorem row24503 : Covered 24503 24504 :=
  one (certified_pair (j:=24503) (d:=129) p9607528193 p9607528451 (by decide +kernel))
private theorem p16339 : Nat.Prime 16339 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (389, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p389 .nil)))) (by decide +kernel)
private theorem p106759027 : Nat.Prime 106759027 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (11, 2), (16339, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p16339 .nil)))) (by decide +kernel)
private theorem p9608312431 : Nat.Prime 9608312431 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (106759027, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p106759027 .nil)))) (by decide +kernel)
private theorem p8147 : Nat.Prime 8147 :=
  certified_prime (a:=2) (f:=[(2, 1), (4073, 1)]) (.cons p2 (.cons p4073 .nil)) (by decide +kernel)
private theorem p146647 : Nat.Prime 146647 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (8147, 1)]) (.cons p2 (.cons p3 (.cons p8147 .nil))) (by decide +kernel)
private theorem p8798821 : Nat.Prime 8798821 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (146647, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p146647 .nil)))) (by decide +kernel)
private theorem p9608312533 : Nat.Prime 9608312533 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 2), (3, 1), (7, 1), (13, 1), (8798821, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p8798821 .nil))))) (by decide +kernel)
private theorem row24504 : Covered 24504 24505 :=
  one (certified_pair (j:=24504) (d:=51) p9608312431 p9608312533 (by decide +kernel))
private theorem p15679 : Nat.Prime 15679 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 2), (13, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p67 .nil)))) (by decide +kernel)
private theorem p5362219 : Nat.Prime 5362219 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (19, 1), (15679, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p15679 .nil)))) (by decide +kernel)
private theorem p9609096449 : Nat.Prime 9609096449 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 8), (7, 1), (5362219, 1)]) (.cons p2 (.cons p7 (.cons p5362219 .nil))) (by decide +kernel)
private theorem p52561 : Nat.Prime 52561 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 2), (5, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p73 .nil)))) (by decide +kernel)
private theorem p9609096899 : Nat.Prime 9609096899 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (17, 1), (19, 1), (283, 1), (52561, 1)]) (.cons p2 (.cons p17 (.cons p19 (.cons p283 (.cons p52561 .nil))))) (by decide +kernel)
private theorem row24505 : Covered 24505 24506 :=
  one (certified_pair (j:=24505) (d:=225) p9609096449 p9609096899 (by decide +kernel))
private theorem p73387 : Nat.Prime 73387 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 5), (151, 1)]) (.cons p2 (.cons p3 (.cons p151 .nil))) (by decide +kernel)
private theorem p9609880877 : Nat.Prime 9609880877 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (19, 1), (1723, 1), (73387, 1)]) (.cons p2 (.cons p19 (.cons p1723 (.cons p73387 .nil)))) (by decide +kernel)
private theorem p436812769 : Nat.Prime 436812769 :=
  certified_prime (a:=19) (f:=[(2, 5), (3, 2), (7, 1), (389, 1), (557, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p389 (.cons p557 .nil))))) (by decide +kernel)
private theorem p9609880919 : Nat.Prime 9609880919 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (11, 1), (436812769, 1)]) (.cons p2 (.cons p11 (.cons p436812769 .nil))) (by decide +kernel)
private theorem row24506 : Covered 24506 24507 :=
  one (certified_pair (j:=24506) (d:=21) p9609880877 p9609880919 (by decide +kernel))
private theorem p515041 : Nat.Prime 515041 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 1), (5, 1), (29, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p37 .nil))))) (by decide +kernel)
private theorem p9610665061 : Nat.Prime 9610665061 :=
  certified_prime_with_fuel (fuel:=34) (a:=14) (f:=[(2, 2), (3, 1), (5, 1), (311, 1), (515041, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p311 (.cons p515041 .nil))))) (by decide +kernel)
private theorem p5867317 : Nat.Prime 5867317 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 4), (7, 1), (13, 1), (199, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p199 .nil))))) (by decide +kernel)
private theorem p9610665247 : Nat.Prime 9610665247 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (3, 2), (7, 1), (13, 1), (5867317, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p5867317 .nil))))) (by decide +kernel)
private theorem row24507 : Covered 24507 24508 :=
  one (certified_pair (j:=24507) (d:=93) p9610665061 p9610665247 (by decide +kernel))
private theorem p9611449301 : Nat.Prime 9611449301 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 2), (5, 2), (23, 1), (37, 1), (53, 1), (2131, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p37 (.cons p53 (.cons p2131 .nil)))))) (by decide +kernel)
private theorem p39043 : Nat.Prime 39043 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 4), (241, 1)]) (.cons p2 (.cons p3 (.cons p241 .nil))) (by decide +kernel)
private theorem p686532113 : Nat.Prime 686532113 :=
  certified_prime (a:=5) (f:=[(2, 4), (7, 1), (157, 1), (39043, 1)]) (.cons p2 (.cons p7 (.cons p157 (.cons p39043 .nil)))) (by decide +kernel)
private theorem p9611449583 : Nat.Prime 9611449583 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 1), (686532113, 1)]) (.cons p2 (.cons p7 (.cons p686532113 .nil))) (by decide +kernel)
private theorem row24508 : Covered 24508 24509 :=
  one (certified_pair (j:=24508) (d:=141) p9611449301 p9611449583 (by decide +kernel))
private theorem p45569 : Nat.Prime 45569 :=
  certified_prime (a:=3) (f:=[(2, 9), (89, 1)]) (.cons p2 (.cons p89 .nil)) (by decide +kernel)
private theorem p9612233723 : Nat.Prime 9612233723 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (13, 1), (19, 1), (61, 1), (45569, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p19 (.cons p61 (.cons p45569 .nil)))))) (by decide +kernel)
private theorem p3697013 : Nat.Prime 3697013 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (73, 1), (1151, 1)]) (.cons p2 (.cons p11 (.cons p73 (.cons p1151 .nil)))) (by decide +kernel)
private theorem p9612233801 : Nat.Prime 9612233801 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 2), (13, 1), (3697013, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p3697013 .nil)))) (by decide +kernel)
private theorem row24509 : Covered 24509 24510 :=
  one (certified_pair (j:=24509) (d:=39) p9612233723 p9612233801 (by decide +kernel))
private theorem p23021 : Nat.Prime 23021 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (1151, 1)]) (.cons p2 (.cons p5 (.cons p1151 .nil))) (by decide +kernel)
private theorem p12615509 : Nat.Prime 12615509 :=
  certified_prime (a:=2) (f:=[(2, 2), (137, 1), (23021, 1)]) (.cons p2 (.cons p137 (.cons p23021 .nil))) (by decide +kernel)
private theorem p9613017859 : Nat.Prime 9613017859 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (3, 1), (127, 1), (12615509, 1)]) (.cons p2 (.cons p3 (.cons p127 (.cons p12615509 .nil)))) (by decide +kernel)
private theorem p143873 : Nat.Prime 143873 :=
  certified_prime (a:=3) (f:=[(2, 9), (281, 1)]) (.cons p2 (.cons p281 .nil)) (by decide +kernel)
private theorem p9613018369 : Nat.Prime 9613018369 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 8), (3, 2), (29, 1), (143873, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p143873 .nil)))) (by decide +kernel)
private theorem row24510 : Covered 24510 24511 :=
  one (certified_pair (j:=24510) (d:=255) p9613017859 p9613018369 (by decide +kernel))
private theorem p1063709 : Nat.Prime 1063709 :=
  certified_prime (a:=2) (f:=[(2, 2), (431, 1), (617, 1)]) (.cons p2 (.cons p431 (.cons p617 .nil))) (by decide +kernel)
private theorem p9613801943 : Nat.Prime 9613801943 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (4519, 1), (1063709, 1)]) (.cons p2 (.cons p4519 (.cons p1063709 .nil))) (by decide +kernel)
private theorem p3150001 : Nat.Prime 3150001 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 2), (5, 5), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p9613803053 : Nat.Prime 9613803053 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (109, 1), (3150001, 1)]) (.cons p2 (.cons p7 (.cons p109 (.cons p3150001 .nil)))) (by decide +kernel)
private theorem row24511 : Covered 24511 24512 :=
  one (certified_pair (j:=24511) (d:=555) p9613801943 p9613803053 (by decide +kernel))
private theorem p6491 : Nat.Prime 6491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (59, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p59 .nil)))) (by decide +kernel)
private theorem p12983 : Nat.Prime 12983 :=
  certified_prime (a:=5) (f:=[(2, 1), (6491, 1)]) (.cons p2 (.cons p6491 .nil)) (by decide +kernel)
private theorem p92569 : Nat.Prime 92569 :=
  certified_prime (a:=31) (f:=[(2, 3), (3, 1), (7, 1), (19, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p29 .nil))))) (by decide +kernel)
private theorem p9614586617 : Nat.Prime 9614586617 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (12983, 1), (92569, 1)]) (.cons p2 (.cons p12983 (.cons p92569 .nil))) (by decide +kernel)
private theorem p33153749 : Nat.Prime 33153749 :=
  certified_prime (a:=2) (f:=[(2, 2), (41, 1), (113, 1), (1789, 1)]) (.cons p2 (.cons p41 (.cons p113 (.cons p1789 .nil)))) (by decide +kernel)
private theorem p9614587211 : Nat.Prime 9614587211 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (29, 1), (33153749, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p33153749 .nil)))) (by decide +kernel)
private theorem row24512 : Covered 24512 24513 :=
  one (certified_pair (j:=24512) (d:=297) p9614586617 p9614587211 (by decide +kernel))
private theorem p106837457 : Nat.Prime 106837457 :=
  certified_prime (a:=3) (f:=[(2, 4), (11, 1), (19, 1), (43, 1), (743, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p43 (.cons p743 .nil))))) (by decide +kernel)
private theorem p9615371131 : Nat.Prime 9615371131 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (106837457, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p106837457 .nil)))) (by decide +kernel)
private theorem p9615371593 : Nat.Prime 9615371593 :=
  certified_prime_with_fuel (fuel:=34) (a:=19) (f:=[(2, 3), (3, 1), (113, 1), (349, 1), (10159, 1)]) (.cons p2 (.cons p3 (.cons p113 (.cons p349 (.cons p10159 .nil))))) (by decide +kernel)
private theorem row24513 : Covered 24513 24514 :=
  one (certified_pair (j:=24513) (d:=231) p9615371131 p9615371593 (by decide +kernel))
private theorem p9616155257 : Nat.Prime 9616155257 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (37, 1), (47, 1), (167, 1), (4139, 1)]) (.cons p2 (.cons p37 (.cons p47 (.cons p167 (.cons p4139 .nil))))) (by decide +kernel)
private theorem p111409 : Nat.Prime 111409 :=
  certified_prime (a:=31) (f:=[(2, 4), (3, 1), (11, 1), (211, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p211 .nil)))) (by decide +kernel)
private theorem p9616156427 : Nat.Prime 9616156427 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (103, 1), (419, 1), (111409, 1)]) (.cons p2 (.cons p103 (.cons p419 (.cons p111409 .nil)))) (by decide +kernel)
private theorem row24514 : Covered 24514 24515 :=
  one (certified_pair (j:=24514) (d:=585) p9616155257 p9616156427 (by decide +kernel))
private theorem p9851 : Nat.Prime 9851 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (197, 1)]) (.cons p2 (.cons p5 (.cons p197 .nil))) (by decide +kernel)
private theorem p12203 : Nat.Prime 12203 :=
  certified_prime (a:=2) (f:=[(2, 1), (6101, 1)]) (.cons p2 (.cons p6101 .nil)) (by decide +kernel)
private theorem p480847013 : Nat.Prime 480847013 :=
  certified_prime (a:=2) (f:=[(2, 2), (9851, 1), (12203, 1)]) (.cons p2 (.cons p9851 (.cons p12203 .nil))) (by decide +kernel)
private theorem p9616940261 : Nat.Prime 9616940261 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (480847013, 1)]) (.cons p2 (.cons p5 (.cons p480847013 .nil))) (by decide +kernel)
private theorem p21121 : Nat.Prime 21121 :=
  certified_prime (a:=19) (f:=[(2, 7), (3, 1), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p227663 : Nat.Prime 227663 :=
  certified_prime (a:=5) (f:=[(2, 1), (89, 1), (1279, 1)]) (.cons p2 (.cons p89 (.cons p1279 .nil))) (by decide +kernel)
private theorem p9616940447 : Nat.Prime 9616940447 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (21121, 1), (227663, 1)]) (.cons p2 (.cons p21121 (.cons p227663 .nil))) (by decide +kernel)
private theorem row24515 : Covered 24515 24516 :=
  one (certified_pair (j:=24515) (d:=93) p9616940261 p9616940447 (by decide +kernel))
private theorem p2351 : Nat.Prime 2351 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 2), (47, 1)]) (.cons p2 (.cons p5 (.cons p47 .nil))) (by decide +kernel)
private theorem p9617724709 : Nat.Prime 9617724709 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (2351, 1), (340909, 1)]) (.cons p2 (.cons p3 (.cons p2351 (.cons p340909 .nil)))) (by decide +kernel)
private theorem p387187 : Nat.Prime 387187 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (47, 1), (1373, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p1373 .nil)))) (by decide +kernel)
private theorem p1602954181 : Nat.Prime 1602954181 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (23, 1), (387187, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p387187 .nil))))) (by decide +kernel)
private theorem p9617725087 : Nat.Prime 9617725087 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (1602954181, 1)]) (.cons p2 (.cons p3 (.cons p1602954181 .nil))) (by decide +kernel)
private theorem row24516 : Covered 24516 24517 :=
  one (certified_pair (j:=24516) (d:=189) p9617724709 p9617725087 (by decide +kernel))
private theorem p1291 : Nat.Prime 1291 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43 .nil)))) (by decide +kernel)
private theorem p5752697 : Nat.Prime 5752697 :=
  certified_prime (a:=3) (f:=[(2, 3), (557, 1), (1291, 1)]) (.cons p2 (.cons p557 (.cons p1291 .nil))) (by decide +kernel)
private theorem p218602487 : Nat.Prime 218602487 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (5752697, 1)]) (.cons p2 (.cons p19 (.cons p5752697 .nil))) (by decide +kernel)
private theorem p9618509429 : Nat.Prime 9618509429 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (11, 1), (218602487, 1)]) (.cons p2 (.cons p11 (.cons p218602487 .nil))) (by decide +kernel)
private theorem p6701 : Nat.Prime 6701 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (67, 1)]) (.cons p2 (.cons p5 (.cons p67 .nil))) (by decide +kernel)
private theorem p7210277 : Nat.Prime 7210277 :=
  certified_prime (a:=2) (f:=[(2, 2), (269, 1), (6701, 1)]) (.cons p2 (.cons p269 (.cons p6701 .nil))) (by decide +kernel)
private theorem p9618509519 : Nat.Prime 9618509519 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (23, 1), (29, 1), (7210277, 1)]) (.cons p2 (.cons p23 (.cons p29 (.cons p7210277 .nil)))) (by decide +kernel)
private theorem row24517 : Covered 24517 24518 :=
  one (certified_pair (j:=24517) (d:=45) p9618509429 p9618509519 (by decide +kernel))
private theorem p9629 : Nat.Prime 9629 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (83, 1)]) (.cons p2 (.cons p29 (.cons p83 .nil))) (by decide +kernel)
private theorem p1202411747 : Nat.Prime 1202411747 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (2153, 1), (9629, 1)]) (.cons p2 (.cons p29 (.cons p2153 (.cons p9629 .nil)))) (by decide +kernel)
private theorem p9619293977 : Nat.Prime 9619293977 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (1202411747, 1)]) (.cons p2 (.cons p1202411747 .nil)) (by decide +kernel)
private theorem p209115091 : Nat.Prime 209115091 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (563, 1), (4127, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p563 (.cons p4127 .nil))))) (by decide +kernel)
private theorem p9619294187 : Nat.Prime 9619294187 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (23, 1), (209115091, 1)]) (.cons p2 (.cons p23 (.cons p209115091 .nil))) (by decide +kernel)
private theorem row24518 : Covered 24518 24519 :=
  one (certified_pair (j:=24518) (d:=105) p9619293977 p9619294187 (by decide +kernel))
private theorem p46619 : Nat.Prime 46619 :=
  certified_prime (a:=6) (f:=[(2, 1), (11, 1), (13, 1), (163, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p163 .nil)))) (by decide +kernel)
private theorem p93239 : Nat.Prime 93239 :=
  certified_prime (a:=11) (f:=[(2, 1), (46619, 1)]) (.cons p2 (.cons p46619 .nil)) (by decide +kernel)
private theorem p186479 : Nat.Prime 186479 :=
  certified_prime (a:=13) (f:=[(2, 1), (93239, 1)]) (.cons p2 (.cons p93239 .nil)) (by decide +kernel)
private theorem p9620078653 : Nat.Prime 9620078653 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 2), (1433, 1), (186479, 1)]) (.cons p2 (.cons p3 (.cons p1433 (.cons p186479 .nil)))) (by decide +kernel)
private theorem p9620078791 : Nat.Prime 9620078791 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (97, 1), (347, 1), (1361, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p97 (.cons p347 (.cons p1361 .nil))))))) (by decide +kernel)
private theorem row24519 : Covered 24519 24520 :=
  one (certified_pair (j:=24519) (d:=69) p9620078653 p9620078791 (by decide +kernel))
private theorem p103619 : Nat.Prime 103619 :=
  certified_prime (a:=2) (f:=[(2, 1), (103, 1), (503, 1)]) (.cons p2 (.cons p103 (.cons p503 .nil))) (by decide +kernel)
private theorem p207239 : Nat.Prime 207239 :=
  certified_prime (a:=7) (f:=[(2, 1), (103619, 1)]) (.cons p2 (.cons p103619 .nil)) (by decide +kernel)
private theorem p9620863337 : Nat.Prime 9620863337 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (7, 1), (829, 1), (207239, 1)]) (.cons p2 (.cons p7 (.cons p829 (.cons p207239 .nil)))) (by decide +kernel)
private theorem p39937 : Nat.Prime 39937 :=
  certified_prime (a:=5) (f:=[(2, 10), (3, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p239623 : Nat.Prime 239623 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (39937, 1)]) (.cons p2 (.cons p3 (.cons p39937 .nil))) (by decide +kernel)
private theorem p9620863451 : Nat.Prime 9620863451 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 2), (11, 1), (73, 1), (239623, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p73 (.cons p239623 .nil))))) (by decide +kernel)
private theorem row24520 : Covered 24520 24521 :=
  one (certified_pair (j:=24520) (d:=57) p9620863337 p9620863451 (by decide +kernel))
private theorem p18013 : Nat.Prime 18013 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (19, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p79 .nil)))) (by decide +kernel)
private theorem p108079 : Nat.Prime 108079 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (18013, 1)]) (.cons p2 (.cons p3 (.cons p18013 .nil))) (by decide +kernel)
private theorem p432317 : Nat.Prime 432317 :=
  certified_prime (a:=2) (f:=[(2, 2), (108079, 1)]) (.cons p2 (.cons p108079 .nil)) (by decide +kernel)
private theorem p9621647153 : Nat.Prime 9621647153 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (13, 1), (107, 1), (432317, 1)]) (.cons p2 (.cons p13 (.cons p107 (.cons p432317 .nil)))) (by decide +kernel)
private theorem p189851 : Nat.Prime 189851 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (3797, 1)]) (.cons p2 (.cons p5 (.cons p3797 .nil))) (by decide +kernel)
private theorem p26579141 : Nat.Prime 26579141 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (189851, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p189851 .nil)))) (by decide +kernel)
private theorem p9621649043 : Nat.Prime 9621649043 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (181, 1), (26579141, 1)]) (.cons p2 (.cons p181 (.cons p26579141 .nil))) (by decide +kernel)
private theorem row24521 : Covered 24521 24522 :=
  one (certified_pair (j:=24521) (d:=945) p9621647153 p9621649043 (by decide +kernel))
private theorem p752929 : Nat.Prime 752929 :=
  certified_prime (a:=13) (f:=[(2, 5), (3, 1), (11, 1), (23, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p23 (.cons p31 .nil))))) (by decide +kernel)
private theorem p9622432621 : Nat.Prime 9622432621 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (71, 1), (752929, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p71 (.cons p752929 .nil))))) (by decide +kernel)
private theorem p9622433047 : Nat.Prime 9622433047 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (31, 1), (37, 1), (47, 1), (71, 1), (419, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p37 (.cons p47 (.cons p71 (.cons p419 .nil))))))) (by decide +kernel)
private theorem row24522 : Covered 24522 24523 :=
  one (certified_pair (j:=24522) (d:=213) p9622432621 p9622433047 (by decide +kernel))
private theorem p9623217161 : Nat.Prime 9623217161 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 1), (31, 1), (433, 1), (17923, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p433 (.cons p17923 .nil))))) (by decide +kernel)
private theorem p4811609021 : Nat.Prime 4811609021 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (5, 1), (19, 1), (47, 1), (67, 1), (4021, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p47 (.cons p67 (.cons p4021 .nil)))))) (by decide +kernel)
private theorem p9623218043 : Nat.Prime 9623218043 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (4811609021, 1)]) (.cons p2 (.cons p4811609021 .nil)) (by decide +kernel)
private theorem row24523 : Covered 24523 24524 :=
  one (certified_pair (j:=24523) (d:=441) p9623217161 p9623218043 (by decide +kernel))
private theorem p3343 : Nat.Prime 3343 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (557, 1)]) (.cons p2 (.cons p3 (.cons p557 .nil))) (by decide +kernel)
private theorem p719713 : Nat.Prime 719713 :=
  certified_prime (a:=13) (f:=[(2, 5), (3, 3), (7, 2), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p9624002237 : Nat.Prime 9624002237 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3343, 1), (719713, 1)]) (.cons p2 (.cons p3343 (.cons p719713 .nil))) (by decide +kernel)
private theorem p417491 : Nat.Prime 417491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (83, 1), (503, 1)]) (.cons p2 (.cons p5 (.cons p83 (.cons p503 .nil)))) (by decide +kernel)
private theorem p283058899 : Nat.Prime 283058899 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (113, 1), (417491, 1)]) (.cons p2 (.cons p3 (.cons p113 (.cons p417491 .nil)))) (by decide +kernel)
private theorem p9624002567 : Nat.Prime 9624002567 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (17, 1), (283058899, 1)]) (.cons p2 (.cons p17 (.cons p283058899 .nil))) (by decide +kernel)
private theorem row24524 : Covered 24524 24525 :=
  one (certified_pair (j:=24524) (d:=165) p9624002237 p9624002567 (by decide +kernel))
private theorem p236947 : Nat.Prime 236947 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (23, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p23 (.cons p101 .nil))))) (by decide +kernel)
private theorem p9624787141 : Nat.Prime 9624787141 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (677, 1), (236947, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p677 (.cons p236947 .nil))))) (by decide +kernel)
private theorem p365489 : Nat.Prime 365489 :=
  certified_prime (a:=3) (f:=[(2, 4), (53, 1), (431, 1)]) (.cons p2 (.cons p53 (.cons p431 .nil))) (by decide +kernel)
private theorem p9624787327 : Nat.Prime 9624787327 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (11, 1), (19, 1), (365489, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p19 (.cons p365489 .nil)))))) (by decide +kernel)
private theorem row24525 : Covered 24525 24526 :=
  one (certified_pair (j:=24525) (d:=93) p9624787141 p9624787327 (by decide +kernel))
private theorem p2139967 : Nat.Prime 2139967 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (23, 1), (1723, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p1723 .nil)))) (by decide +kernel)
private theorem p9625571567 : Nat.Prime 9625571567 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (13, 1), (173, 1), (2139967, 1)]) (.cons p2 (.cons p13 (.cons p173 (.cons p2139967 .nil)))) (by decide +kernel)
private theorem p9397 : Nat.Prime 9397 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 4), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p36583 : Nat.Prime 36583 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (7, 1), (13, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p67 .nil))))) (by decide +kernel)
private theorem p9625572629 : Nat.Prime 9625572629 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (9397, 1), (36583, 1)]) (.cons p2 (.cons p7 (.cons p9397 (.cons p36583 .nil)))) (by decide +kernel)
private theorem row24526 : Covered 24526 24527 :=
  one (certified_pair (j:=24526) (d:=531) p9625571567 p9625572629 (by decide +kernel))
private theorem p347773 : Nat.Prime 347773 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (73, 1), (397, 1)]) (.cons p2 (.cons p3 (.cons p73 (.cons p397 .nil)))) (by decide +kernel)
private theorem p120329459 : Nat.Prime 120329459 :=
  certified_prime (a:=2) (f:=[(2, 1), (173, 1), (347773, 1)]) (.cons p2 (.cons p173 (.cons p347773 .nil))) (by decide +kernel)
private theorem p9626356721 : Nat.Prime 9626356721 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (5, 1), (120329459, 1)]) (.cons p2 (.cons p5 (.cons p120329459 .nil))) (by decide +kernel)
private theorem p4485721 : Nat.Prime 4485721 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 1), (29, 1), (1289, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p1289 .nil))))) (by decide +kernel)
private theorem p9626357267 : Nat.Prime 9626357267 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (29, 1), (37, 1), (4485721, 1)]) (.cons p2 (.cons p29 (.cons p37 (.cons p4485721 .nil)))) (by decide +kernel)
private theorem row24527 : Covered 24527 24528 :=
  one (certified_pair (j:=24527) (d:=273) p9626356721 p9626357267 (by decide +kernel))
private theorem p9627141793 : Nat.Prime 9627141793 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 5), (3, 1), (131, 1), (239, 1), (3203, 1)]) (.cons p2 (.cons p3 (.cons p131 (.cons p239 (.cons p3203 .nil))))) (by decide +kernel)
private theorem p75329 : Nat.Prime 75329 :=
  certified_prime (a:=3) (f:=[(2, 6), (11, 1), (107, 1)]) (.cons p2 (.cons p11 (.cons p107 .nil))) (by decide +kernel)
private theorem p150659 : Nat.Prime 150659 :=
  certified_prime (a:=2) (f:=[(2, 1), (75329, 1)]) (.cons p2 (.cons p75329 .nil)) (by decide +kernel)
private theorem p301319 : Nat.Prime 301319 :=
  certified_prime (a:=7) (f:=[(2, 1), (150659, 1)]) (.cons p2 (.cons p150659 .nil)) (by decide +kernel)
private theorem p9627142051 : Nat.Prime 9627142051 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 2), (5, 2), (71, 1), (301319, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p71 (.cons p301319 .nil))))) (by decide +kernel)
private theorem row24528 : Covered 24528 24529 :=
  one (certified_pair (j:=24528) (d:=129) p9627141793 p9627142051 (by decide +kernel))
private theorem p1453 : Nat.Prime 1453 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 2)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p20707 : Nat.Prime 20707 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (17, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p29 .nil))))) (by decide +kernel)
private theorem p4813963361 : Nat.Prime 4813963361 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (5, 1), (1453, 1), (20707, 1)]) (.cons p2 (.cons p5 (.cons p1453 (.cons p20707 .nil)))) (by decide +kernel)
private theorem p9627926723 : Nat.Prime 9627926723 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (4813963361, 1)]) (.cons p2 (.cons p4813963361 .nil)) (by decide +kernel)
private theorem p9627927041 : Nat.Prime 9627927041 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 9), (5, 1), (43, 1), (149, 1), (587, 1)]) (.cons p2 (.cons p5 (.cons p43 (.cons p149 (.cons p587 .nil))))) (by decide +kernel)
private theorem row24529 : Covered 24529 24530 :=
  one (certified_pair (j:=24529) (d:=159) p9627926723 p9627927041 (by decide +kernel))
private theorem p45677 : Nat.Prime 45677 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (601, 1)]) (.cons p2 (.cons p19 (.cons p601 .nil))) (by decide +kernel)
private theorem p9628711601 : Nat.Prime 9628711601 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 4), (5, 2), (17, 1), (31, 1), (45677, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p31 (.cons p45677 .nil))))) (by decide +kernel)
private theorem p5689 : Nat.Prime 5689 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (79, 1)]) (.cons p2 (.cons p3 (.cons p79 .nil))) (by decide +kernel)
private theorem p7489 : Nat.Prime 7489 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p9628712147 : Nat.Prime 9628712147 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (113, 1), (5689, 1), (7489, 1)]) (.cons p2 (.cons p113 (.cons p5689 (.cons p7489 .nil)))) (by decide +kernel)
private theorem row24530 : Covered 24530 24531 :=
  one (certified_pair (j:=24530) (d:=273) p9628711601 p9628712147 (by decide +kernel))
private theorem p219731 : Nat.Prime 219731 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (43, 1), (73, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p43 (.cons p73 .nil))))) (by decide +kernel)
private theorem p1757849 : Nat.Prime 1757849 :=
  certified_prime (a:=3) (f:=[(2, 3), (219731, 1)]) (.cons p2 (.cons p219731 .nil)) (by decide +kernel)
private theorem p9629496823 : Nat.Prime 9629496823 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (3, 1), (11, 1), (83, 1), (1757849, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p83 (.cons p1757849 .nil))))) (by decide +kernel)
private theorem p39089 : Nat.Prime 39089 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (349, 1)]) (.cons p2 (.cons p7 (.cons p349 .nil))) (by decide +kernel)
private theorem p9629496973 : Nat.Prime 9629496973 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 3), (2281, 1), (39089, 1)]) (.cons p2 (.cons p3 (.cons p2281 (.cons p39089 .nil)))) (by decide +kernel)
private theorem row24531 : Covered 24531 24532 :=
  one (certified_pair (j:=24531) (d:=75) p9629496823 p9629496973 (by decide +kernel))
private theorem p9630280379 : Nat.Prime 9630280379 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (19, 1), (431, 1), (617, 1), (953, 1)]) (.cons p2 (.cons p19 (.cons p431 (.cons p617 (.cons p953 .nil))))) (by decide +kernel)
private theorem p22307 : Nat.Prime 22307 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (587, 1)]) (.cons p2 (.cons p19 (.cons p587 .nil))) (by decide +kernel)
private theorem p133843 : Nat.Prime 133843 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (22307, 1)]) (.cons p2 (.cons p3 (.cons p22307 .nil))) (by decide +kernel)
private theorem p803059 : Nat.Prime 803059 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (133843, 1)]) (.cons p2 (.cons p3 (.cons p133843 .nil))) (by decide +kernel)
private theorem p9630283529 : Nat.Prime 9630283529 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (1499, 1), (803059, 1)]) (.cons p2 (.cons p1499 (.cons p803059 .nil))) (by decide +kernel)
private theorem row24532 : Covered 24532 24533 :=
  one (certified_pair (j:=24532) (d:=1575) p9630280379 p9630283529 (by decide +kernel))
private theorem p1741 : Nat.Prime 1741 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 .nil)))) (by decide +kernel)
private theorem p438733 : Nat.Prime 438733 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (7, 1), (1741, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1741 .nil)))) (by decide +kernel)
private theorem p9631066817 : Nat.Prime 9631066817 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 6), (7, 3), (438733, 1)]) (.cons p2 (.cons p7 (.cons p438733 .nil))) (by decide +kernel)
private theorem p499 : Nat.Prime 499 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p83 .nil))) (by decide +kernel)
private theorem p4815533633 : Nat.Prime 4815533633 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 6), (7, 1), (13, 1), (499, 1), (1657, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p499 (.cons p1657 .nil))))) (by decide +kernel)
private theorem p9631067267 : Nat.Prime 9631067267 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (4815533633, 1)]) (.cons p2 (.cons p4815533633 .nil)) (by decide +kernel)
private theorem row24533 : Covered 24533 24534 :=
  one (certified_pair (j:=24533) (d:=225) p9631066817 p9631067267 (by decide +kernel))
private theorem p9901 : Nat.Prime 9901 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p9631851217 : Nat.Prime 9631851217 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 4), (3, 1), (13, 1), (1559, 1), (9901, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p1559 (.cons p9901 .nil))))) (by decide +kernel)
private theorem p22639 : Nat.Prime 22639 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (7, 3), (11, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p9631853107 : Nat.Prime 9631853107 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (23, 1), (3083, 1), (22639, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p3083 (.cons p22639 .nil))))) (by decide +kernel)
private theorem row24534 : Covered 24534 24535 :=
  one (certified_pair (j:=24534) (d:=945) p9631851217 p9631853107 (by decide +kernel))
private theorem p334699 : Nat.Prime 334699 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (13, 1), (613, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p613 .nil))))) (by decide +kernel)
private theorem p9632637221 : Nat.Prime 9632637221 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (1439, 1), (334699, 1)]) (.cons p2 (.cons p5 (.cons p1439 (.cons p334699 .nil)))) (by decide +kernel)
private theorem p207743 : Nat.Prime 207743 :=
  certified_prime (a:=5) (f:=[(2, 1), (241, 1), (431, 1)]) (.cons p2 (.cons p241 (.cons p431 .nil))) (by decide +kernel)
private theorem p1246459 : Nat.Prime 1246459 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (207743, 1)]) (.cons p2 (.cons p3 (.cons p207743 .nil))) (by decide +kernel)
private theorem p4985837 : Nat.Prime 4985837 :=
  certified_prime (a:=2) (f:=[(2, 2), (1246459, 1)]) (.cons p2 (.cons p1246459 .nil)) (by decide +kernel)
private theorem p29915023 : Nat.Prime 29915023 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (4985837, 1)]) (.cons p2 (.cons p3 (.cons p4985837 .nil))) (by decide +kernel)
private theorem p9632637407 : Nat.Prime 9632637407 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 1), (23, 1), (29915023, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p29915023 .nil)))) (by decide +kernel)
private theorem row24535 : Covered 24535 24536 :=
  one (certified_pair (j:=24535) (d:=93) p9632637221 p9632637407 (by decide +kernel))
private theorem p56008261 : Nat.Prime 56008261 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 4), (5, 1), (7, 1), (11, 1), (449, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p449 .nil)))))) (by decide +kernel)
private theorem p9633420893 : Nat.Prime 9633420893 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (43, 1), (56008261, 1)]) (.cons p2 (.cons p43 (.cons p56008261 .nil))) (by decide +kernel)
private theorem p2543 : Nat.Prime 2543 :=
  certified_prime (a:=5) (f:=[(2, 1), (31, 1), (41, 1)]) (.cons p2 (.cons p31 (.cons p41 .nil))) (by decide +kernel)
private theorem p9770207 : Nat.Prime 9770207 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (113, 1), (2543, 1)]) (.cons p2 (.cons p17 (.cons p113 (.cons p2543 .nil)))) (by decide +kernel)
private theorem p9633424103 : Nat.Prime 9633424103 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (17, 1), (29, 1), (9770207, 1)]) (.cons p2 (.cons p17 (.cons p29 (.cons p9770207 .nil)))) (by decide +kernel)
private theorem row24536 : Covered 24536 24537 :=
  one (certified_pair (j:=24536) (d:=1605) p9633420893 p9633424103 (by decide +kernel))
private theorem p4441 : Nat.Prime 4441 :=
  certified_prime (a:=21) (f:=[(2, 3), (3, 1), (5, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 .nil)))) (by decide +kernel)
private theorem p9634207699 : Nat.Prime 9634207699 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 2), (191, 1), (631, 1), (4441, 1)]) (.cons p2 (.cons p3 (.cons p191 (.cons p631 (.cons p4441 .nil))))) (by decide +kernel)
private theorem p86851 : Nat.Prime 86851 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 2), (193, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p193 .nil)))) (by decide +kernel)
private theorem p9634207729 : Nat.Prime 9634207729 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 4), (3, 1), (2311, 1), (86851, 1)]) (.cons p2 (.cons p3 (.cons p2311 (.cons p86851 .nil)))) (by decide +kernel)
private theorem row24537 : Covered 24537 24538 :=
  one (certified_pair (j:=24537) (d:=15) p9634207699 p9634207729 (by decide +kernel))
private theorem p1012079 : Nat.Prime 1012079 :=
  certified_prime (a:=29) (f:=[(2, 1), (17, 3), (103, 1)]) (.cons p2 (.cons p17 (.cons p103 .nil))) (by decide +kernel)
private theorem p20241581 : Nat.Prime 20241581 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (1012079, 1)]) (.cons p2 (.cons p5 (.cons p1012079 .nil))) (by decide +kernel)
private theorem p9634992557 : Nat.Prime 9634992557 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (17, 1), (20241581, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p20241581 .nil)))) (by decide +kernel)
private theorem p2473 : Nat.Prime 2473 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p103 .nil))) (by decide +kernel)
private theorem p356113 : Nat.Prime 356113 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (2473, 1)]) (.cons p2 (.cons p3 (.cons p2473 .nil))) (by decide +kernel)
private theorem p253552457 : Nat.Prime 253552457 :=
  certified_prime (a:=3) (f:=[(2, 3), (89, 1), (356113, 1)]) (.cons p2 (.cons p89 (.cons p356113 .nil))) (by decide +kernel)
private theorem p9634993367 : Nat.Prime 9634993367 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (19, 1), (253552457, 1)]) (.cons p2 (.cons p19 (.cons p253552457 .nil))) (by decide +kernel)
private theorem row24538 : Covered 24538 24539 :=
  one (certified_pair (j:=24538) (d:=405) p9634992557 p9634993367 (by decide +kernel))
private theorem p5437 : Nat.Prime 5437 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (151, 1)]) (.cons p2 (.cons p3 (.cons p151 .nil))) (by decide +kernel)
private theorem p12659 : Nat.Prime 12659 :=
  certified_prime (a:=2) (f:=[(2, 1), (6329, 1)]) (.cons p2 (.cons p6329 .nil)) (by decide +kernel)
private theorem p9635777621 : Nat.Prime 9635777621 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (5437, 1), (12659, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p5437 (.cons p12659 .nil))))) (by decide +kernel)
private theorem p1543 : Nat.Prime 1543 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (257, 1)]) (.cons p2 (.cons p3 (.cons p257 .nil))) (by decide +kernel)
private theorem p9635778863 : Nat.Prime 9635778863 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (1499, 1), (1543, 1), (2083, 1)]) (.cons p2 (.cons p1499 (.cons p1543 (.cons p2083 .nil)))) (by decide +kernel)
private theorem row24539 : Covered 24539 24540 :=
  one (certified_pair (j:=24539) (d:=621) p9635777621 p9635778863 (by decide +kernel))
private theorem p2676823 : Nat.Prime 2676823 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (109, 1), (4093, 1)]) (.cons p2 (.cons p3 (.cons p109 (.cons p4093 .nil)))) (by decide +kernel)
private theorem p16060939 : Nat.Prime 16060939 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (2676823, 1)]) (.cons p2 (.cons p3 (.cons p2676823 .nil))) (by decide +kernel)
private theorem p9636563401 : Nat.Prime 9636563401 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 3), (3, 1), (5, 2), (16060939, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p16060939 .nil)))) (by decide +kernel)
private theorem p28573 : Nat.Prime 28573 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (2381, 1)]) (.cons p2 (.cons p3 (.cons p2381 .nil))) (by decide +kernel)
private theorem p285731 : Nat.Prime 285731 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (28573, 1)]) (.cons p2 (.cons p5 (.cons p28573 .nil))) (by decide +kernel)
private theorem p9636563707 : Nat.Prime 9636563707 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (73, 1), (285731, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p73 (.cons p285731 .nil)))))) (by decide +kernel)
private theorem row24540 : Covered 24540 24541 :=
  one (certified_pair (j:=24540) (d:=153) p9636563401 p9636563707 (by decide +kernel))
private theorem p13477 : Nat.Prime 13477 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1123, 1)]) (.cons p2 (.cons p3 (.cons p1123 .nil))) (by decide +kernel)
private theorem p89387 : Nat.Prime 89387 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (17, 1), (239, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p239 .nil)))) (by decide +kernel)
private theorem p9637348793 : Nat.Prime 9637348793 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (13477, 1), (89387, 1)]) (.cons p2 (.cons p13477 (.cons p89387 .nil))) (by decide +kernel)
private theorem p288181 : Nat.Prime 288181 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 2), (5, 1), (1601, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1601 .nil)))) (by decide +kernel)
private theorem p9637349003 : Nat.Prime 9637349003 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (23, 1), (727, 1), (288181, 1)]) (.cons p2 (.cons p23 (.cons p727 (.cons p288181 .nil)))) (by decide +kernel)
private theorem row24541 : Covered 24541 24542 :=
  one (certified_pair (j:=24541) (d:=105) p9637348793 p9637349003 (by decide +kernel))
private theorem p256129 : Nat.Prime 256129 :=
  certified_prime (a:=7) (f:=[(2, 7), (3, 1), (23, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p29 .nil)))) (by decide +kernel)
private theorem p9638134271 : Nat.Prime 9638134271 :=
  certified_prime_with_fuel (fuel:=34) (a:=23) (f:=[(2, 1), (5, 1), (53, 1), (71, 1), (256129, 1)]) (.cons p2 (.cons p5 (.cons p53 (.cons p71 (.cons p256129 .nil))))) (by decide +kernel)
private theorem p9638134277 : Nat.Prime 9638134277 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (191, 2), (257, 2)]) (.cons p2 (.cons p191 (.cons p257 .nil))) (by decide +kernel)
private theorem row24542 : Covered 24542 24543 :=
  one (certified_pair (j:=24542) (d:=3) p9638134271 p9638134277 (by decide +kernel))
private theorem p29867 : Nat.Prime 29867 :=
  certified_prime (a:=2) (f:=[(2, 1), (109, 1), (137, 1)]) (.cons p2 (.cons p109 (.cons p137 .nil))) (by decide +kernel)
private theorem p9638917177 : Nat.Prime 9638917177 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (3, 1), (7, 1), (17, 1), (113, 1), (29867, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p113 (.cons p29867 .nil)))))) (by decide +kernel)
private theorem p48677 : Nat.Prime 48677 :=
  certified_prime (a:=2) (f:=[(2, 2), (43, 1), (283, 1)]) (.cons p2 (.cons p43 (.cons p283 .nil))) (by decide +kernel)
private theorem p9638922187 : Nat.Prime 9638922187 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (3, 3), (19, 1), (193, 1), (48677, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p193 (.cons p48677 .nil))))) (by decide +kernel)
private theorem row24543 : Covered 24543 24544 :=
  one (certified_pair (j:=24543) (d:=2505) p9638917177 p9638922187 (by decide +kernel))
private theorem p13513 : Nat.Prime 13513 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (563, 1)]) (.cons p2 (.cons p3 (.cons p563 .nil))) (by decide +kernel)
private theorem p135131 : Nat.Prime 135131 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (13513, 1)]) (.cons p2 (.cons p5 (.cons p13513 .nil))) (by decide +kernel)
private theorem p9639705017 : Nat.Prime 9639705017 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (37, 1), (241, 1), (135131, 1)]) (.cons p2 (.cons p37 (.cons p241 (.cons p135131 .nil)))) (by decide +kernel)
private theorem p3359 : Nat.Prime 3359 :=
  certified_prime (a:=11) (f:=[(2, 1), (23, 1), (73, 1)]) (.cons p2 (.cons p23 (.cons p73 .nil))) (by decide +kernel)
private theorem p7103 : Nat.Prime 7103 :=
  certified_prime (a:=5) (f:=[(2, 1), (53, 1), (67, 1)]) (.cons p2 (.cons p53 (.cons p67 .nil))) (by decide +kernel)
private theorem p14207 : Nat.Prime 14207 :=
  certified_prime (a:=5) (f:=[(2, 1), (7103, 1)]) (.cons p2 (.cons p7103 .nil)) (by decide +kernel)
private theorem p9639705227 : Nat.Prime 9639705227 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (101, 1), (3359, 1), (14207, 1)]) (.cons p2 (.cons p101 (.cons p3359 (.cons p14207 .nil)))) (by decide +kernel)
private theorem row24544 : Covered 24544 24545 :=
  one (certified_pair (j:=24544) (d:=105) p9639705017 p9639705227 (by decide +kernel))
private theorem p17623 : Nat.Prime 17623 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (11, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p89 .nil)))) (by decide +kernel)
private theorem p2290991 : Nat.Prime 2290991 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (13, 1), (17623, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p17623 .nil)))) (by decide +kernel)
private theorem p9640490129 : Nat.Prime 9640490129 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (263, 1), (2290991, 1)]) (.cons p2 (.cons p263 (.cons p2290991 .nil))) (by decide +kernel)
private theorem p47933 : Nat.Prime 47933 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 1), (521, 1)]) (.cons p2 (.cons p23 (.cons p521 .nil))) (by decide +kernel)
private theorem p671063 : Nat.Prime 671063 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (47933, 1)]) (.cons p2 (.cons p7 (.cons p47933 .nil))) (by decide +kernel)
private theorem p9640491059 : Nat.Prime 9640491059 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (11, 1), (653, 1), (671063, 1)]) (.cons p2 (.cons p11 (.cons p653 (.cons p671063 .nil)))) (by decide +kernel)
private theorem row24545 : Covered 24545 24546 :=
  one (certified_pair (j:=24545) (d:=465) p9640490129 p9640491059 (by decide +kernel))
private theorem p146079937 : Nat.Prime 146079937 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 6), (31, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p101 .nil)))) (by decide +kernel)
private theorem p9641275843 : Nat.Prime 9641275843 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (146079937, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p146079937 .nil)))) (by decide +kernel)
private theorem p59567 : Nat.Prime 59567 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (29, 1), (79, 1)]) (.cons p2 (.cons p13 (.cons p29 (.cons p79 .nil)))) (by decide +kernel)
private theorem p9641276353 : Nat.Prime 9641276353 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 6), (3, 2), (281, 1), (59567, 1)]) (.cons p2 (.cons p3 (.cons p281 (.cons p59567 .nil)))) (by decide +kernel)
private theorem row24546 : Covered 24546 24547 :=
  one (certified_pair (j:=24546) (d:=255) p9641275843 p9641276353 (by decide +kernel))
private theorem p9642059897 : Nat.Prime 9642059897 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (7, 1), (29, 1), (59, 1), (103, 1), (977, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p59 (.cons p103 (.cons p977 .nil)))))) (by decide +kernel)
private theorem p997111 : Nat.Prime 997111 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 4), (5, 1), (1231, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1231 .nil)))) (by decide +kernel)
private theorem p9642063371 : Nat.Prime 9642063371 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (967, 1), (997111, 1)]) (.cons p2 (.cons p5 (.cons p967 (.cons p997111 .nil)))) (by decide +kernel)
private theorem row24547 : Covered 24547 24548 :=
  one (certified_pair (j:=24547) (d:=1737) p9642059897 p9642063371 (by decide +kernel))
private theorem p9013 : Nat.Prime 9013 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (751, 1)]) (.cons p2 (.cons p3 (.cons p751 .nil))) (by decide +kernel)
private theorem p9642846467 : Nat.Prime 9642846467 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (11, 2), (4421, 1), (9013, 1)]) (.cons p2 (.cons p11 (.cons p4421 (.cons p9013 .nil)))) (by decide +kernel)
private theorem p150669499 : Nat.Prime 150669499 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 1), (7, 1), (47, 1), (127, 1), (601, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p47 (.cons p127 (.cons p601 .nil)))))) (by decide +kernel)
private theorem p9642847937 : Nat.Prime 9642847937 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 6), (150669499, 1)]) (.cons p2 (.cons p150669499 .nil)) (by decide +kernel)
private theorem row24548 : Covered 24548 24549 :=
  one (certified_pair (j:=24548) (d:=735) p9642846467 p9642847937 (by decide +kernel))
private theorem p7840351 : Nat.Prime 7840351 :=
  certified_prime (a:=15) (f:=[(2, 1), (3, 2), (5, 2), (7, 1), (19, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p19 (.cons p131 .nil)))))) (by decide +kernel)
private theorem p9643631731 : Nat.Prime 9643631731 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 1), (3, 1), (5, 1), (41, 1), (7840351, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 (.cons p7840351 .nil))))) (by decide +kernel)
private theorem p246817 : Nat.Prime 246817 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 2), (857, 1)]) (.cons p2 (.cons p3 (.cons p857 .nil))) (by decide +kernel)
private theorem p200909039 : Nat.Prime 200909039 :=
  certified_prime (a:=7) (f:=[(2, 1), (11, 1), (37, 1), (246817, 1)]) (.cons p2 (.cons p11 (.cons p37 (.cons p246817 .nil)))) (by decide +kernel)
private theorem p9643633873 : Nat.Prime 9643633873 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 4), (3, 1), (200909039, 1)]) (.cons p2 (.cons p3 (.cons p200909039 .nil))) (by decide +kernel)
private theorem row24549 : Covered 24549 24550 :=
  one (certified_pair (j:=24549) (d:=1071) p9643631731 p9643633873 (by decide +kernel))
private theorem p41621 : Nat.Prime 41621 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (2081, 1)]) (.cons p2 (.cons p5 (.cons p2081 .nil))) (by decide +kernel)
private theorem p964441813 : Nat.Prime 964441813 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1931, 1), (41621, 1)]) (.cons p2 (.cons p3 (.cons p1931 (.cons p41621 .nil)))) (by decide +kernel)
private theorem p9644418131 : Nat.Prime 9644418131 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (964441813, 1)]) (.cons p2 (.cons p5 (.cons p964441813 .nil))) (by decide +kernel)
private theorem p3769 : Nat.Prime 3769 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (157, 1)]) (.cons p2 (.cons p3 (.cons p157 .nil))) (by decide +kernel)
private theorem p602776171 : Nat.Prime 602776171 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (1777, 1), (3769, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1777 (.cons p3769 .nil))))) (by decide +kernel)
private theorem p9644418737 : Nat.Prime 9644418737 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (602776171, 1)]) (.cons p2 (.cons p602776171 .nil)) (by decide +kernel)
private theorem row24550 : Covered 24550 24551 :=
  one (certified_pair (j:=24550) (d:=303) p9644418131 p9644418737 (by decide +kernel))
private theorem p3691 : Nat.Prime 3691 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 .nil)))) (by decide +kernel)
private theorem p52419583 : Nat.Prime 52419583 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (263, 1), (3691, 1)]) (.cons p2 (.cons p3 (.cons p263 (.cons p3691 .nil)))) (by decide +kernel)
private theorem p9645203273 : Nat.Prime 9645203273 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (23, 1), (52419583, 1)]) (.cons p2 (.cons p23 (.cons p52419583 .nil))) (by decide +kernel)
private theorem p2443061 : Nat.Prime 2443061 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (23, 1), (47, 1), (113, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p47 (.cons p113 .nil))))) (by decide +kernel)
private theorem p102608563 : Nat.Prime 102608563 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (2443061, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p2443061 .nil)))) (by decide +kernel)
private theorem p9645204923 : Nat.Prime 9645204923 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (47, 1), (102608563, 1)]) (.cons p2 (.cons p47 (.cons p102608563 .nil))) (by decide +kernel)
private theorem row24551 : Covered 24551 24552 :=
  one (certified_pair (j:=24551) (d:=825) p9645203273 p9645204923 (by decide +kernel))
private theorem p8551409 : Nat.Prime 8551409 :=
  certified_prime (a:=3) (f:=[(2, 4), (17, 1), (149, 1), (211, 1)]) (.cons p2 (.cons p17 (.cons p149 (.cons p211 .nil)))) (by decide +kernel)
private theorem p1607664893 : Nat.Prime 1607664893 :=
  certified_prime (a:=2) (f:=[(2, 2), (47, 1), (8551409, 1)]) (.cons p2 (.cons p47 (.cons p8551409 .nil))) (by decide +kernel)
private theorem p9645989359 : Nat.Prime 9645989359 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (1607664893, 1)]) (.cons p2 (.cons p3 (.cons p1607664893 .nil))) (by decide +kernel)
private theorem p24443 : Nat.Prime 24443 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 2), (101, 1)]) (.cons p2 (.cons p11 (.cons p101 .nil))) (by decide +kernel)
private theorem p38277739 : Nat.Prime 38277739 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (29, 1), (24443, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p24443 .nil)))) (by decide +kernel)
private theorem p9645990229 : Nat.Prime 9645990229 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 2), (7, 1), (38277739, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p38277739 .nil)))) (by decide +kernel)
private theorem row24552 : Covered 24552 24553 :=
  one (certified_pair (j:=24552) (d:=435) p9645989359 p9645990229 (by decide +kernel))
private theorem p19709 : Nat.Prime 19709 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (379, 1)]) (.cons p2 (.cons p13 (.cons p379 .nil))) (by decide +kernel)
private theorem p39419 : Nat.Prime 39419 :=
  certified_prime (a:=2) (f:=[(2, 1), (19709, 1)]) (.cons p2 (.cons p19709 .nil)) (by decide +kernel)
private theorem p9646775357 : Nat.Prime 9646775357 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (193, 1), (317, 1), (39419, 1)]) (.cons p2 (.cons p193 (.cons p317 (.cons p39419 .nil)))) (by decide +kernel)
private theorem p7331 : Nat.Prime 7331 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (733, 1)]) (.cons p2 (.cons p5 (.cons p733 .nil))) (by decide +kernel)
private theorem p12726617 : Nat.Prime 12726617 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (31, 1), (7331, 1)]) (.cons p2 (.cons p7 (.cons p31 (.cons p7331 .nil)))) (by decide +kernel)
private theorem p9646775687 : Nat.Prime 9646775687 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (379, 1), (12726617, 1)]) (.cons p2 (.cons p379 (.cons p12726617 .nil))) (by decide +kernel)
private theorem row24553 : Covered 24553 24554 :=
  one (certified_pair (j:=24553) (d:=165) p9646775357 p9646775687 (by decide +kernel))
private theorem p237859 : Nat.Prime 237859 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 1), (29, 1), (1367, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p1367 .nil)))) (by decide +kernel)
private theorem p185530021 : Nat.Prime 185530021 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (13, 1), (237859, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p237859 .nil))))) (by decide +kernel)
private theorem p9647561093 : Nat.Prime 9647561093 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (13, 1), (185530021, 1)]) (.cons p2 (.cons p13 (.cons p185530021 .nil))) (by decide +kernel)
private theorem p37049 : Nat.Prime 37049 :=
  certified_prime (a:=6) (f:=[(2, 3), (11, 1), (421, 1)]) (.cons p2 (.cons p11 (.cons p421 .nil))) (by decide +kernel)
private theorem p5186861 : Nat.Prime 5186861 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (37049, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p37049 .nil)))) (by decide +kernel)
private theorem p964756147 : Nat.Prime 964756147 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (31, 1), (5186861, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p5186861 .nil)))) (by decide +kernel)
private theorem p9647561471 : Nat.Prime 9647561471 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (5, 1), (964756147, 1)]) (.cons p2 (.cons p5 (.cons p964756147 .nil))) (by decide +kernel)
private theorem row24554 : Covered 24554 24555 :=
  one (certified_pair (j:=24554) (d:=189) p9647561093 p9647561471 (by decide +kernel))
private theorem p93557 : Nat.Prime 93557 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (1231, 1)]) (.cons p2 (.cons p19 (.cons p1231 .nil))) (by decide +kernel)
private theorem p9648346297 : Nat.Prime 9648346297 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (3, 1), (4297, 1), (93557, 1)]) (.cons p2 (.cons p3 (.cons p4297 (.cons p93557 .nil)))) (by decide +kernel)
private theorem p739337 : Nat.Prime 739337 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (7109, 1)]) (.cons p2 (.cons p13 (.cons p7109 .nil))) (by decide +kernel)
private theorem p9648347851 : Nat.Prime 9648347851 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (5, 2), (29, 1), (739337, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p739337 .nil))))) (by decide +kernel)
private theorem row24555 : Covered 24555 24556 :=
  one (certified_pair (j:=24555) (d:=777) p9648346297 p9648347851 (by decide +kernel))
private theorem p9343 : Nat.Prime 9343 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 3), (173, 1)]) (.cons p2 (.cons p3 (.cons p173 .nil))) (by decide +kernel)
private theorem p9649132739 : Nat.Prime 9649132739 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (71, 1), (1039, 1), (9343, 1)]) (.cons p2 (.cons p7 (.cons p71 (.cons p1039 (.cons p9343 .nil))))) (by decide +kernel)
private theorem p554293 : Nat.Prime 554293 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (89, 1), (173, 1)]) (.cons p2 (.cons p3 (.cons p89 (.cons p173 .nil)))) (by decide +kernel)
private theorem p18845963 : Nat.Prime 18845963 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (554293, 1)]) (.cons p2 (.cons p17 (.cons p554293 .nil))) (by decide +kernel)
private theorem p9649133057 : Nat.Prime 9649133057 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 9), (18845963, 1)]) (.cons p2 (.cons p18845963 .nil)) (by decide +kernel)
private theorem row24556 : Covered 24556 24557 :=
  one (certified_pair (j:=24556) (d:=159) p9649132739 p9649133057 (by decide +kernel))
private theorem p2609 : Nat.Prime 2609 :=
  certified_prime (a:=3) (f:=[(2, 4), (163, 1)]) (.cons p2 (.cons p163 .nil)) (by decide +kernel)
private theorem p231169 : Nat.Prime 231169 :=
  certified_prime (a:=17) (f:=[(2, 8), (3, 1), (7, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p43 .nil)))) (by decide +kernel)
private theorem p4824959369 : Nat.Prime 4824959369 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (2609, 1), (231169, 1)]) (.cons p2 (.cons p2609 (.cons p231169 .nil))) (by decide +kernel)
private theorem p9649918739 : Nat.Prime 9649918739 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (4824959369, 1)]) (.cons p2 (.cons p4824959369 .nil)) (by decide +kernel)
private theorem p2729 : Nat.Prime 2729 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (31, 1)]) (.cons p2 (.cons p11 (.cons p31 .nil))) (by decide +kernel)
private theorem p86159989 : Nat.Prime 86159989 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (877, 1), (2729, 1)]) (.cons p2 (.cons p3 (.cons p877 (.cons p2729 .nil)))) (by decide +kernel)
private theorem p9649918769 : Nat.Prime 9649918769 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (7, 1), (86159989, 1)]) (.cons p2 (.cons p7 (.cons p86159989 .nil))) (by decide +kernel)
private theorem row24557 : Covered 24557 24558 :=
  one (certified_pair (j:=24557) (d:=15) p9649918739 p9649918769 (by decide +kernel))
private theorem p100528171 : Nat.Prime 100528171 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (23, 1), (89, 1), (1637, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p89 (.cons p1637 .nil)))))) (by decide +kernel)
private theorem p9650704417 : Nat.Prime 9650704417 :=
  certified_prime_with_fuel (fuel:=34) (a:=15) (f:=[(2, 5), (3, 1), (100528171, 1)]) (.cons p2 (.cons p3 (.cons p100528171 .nil))) (by decide +kernel)
private theorem p337697 : Nat.Prime 337697 :=
  certified_prime (a:=3) (f:=[(2, 5), (61, 1), (173, 1)]) (.cons p2 (.cons p61 (.cons p173 .nil))) (by decide +kernel)
private theorem p9650704867 : Nat.Prime 9650704867 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (433, 1), (337697, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p433 (.cons p337697 .nil))))) (by decide +kernel)
private theorem row24558 : Covered 24558 24559 :=
  one (certified_pair (j:=24558) (d:=225) p9650704417 p9650704867 (by decide +kernel))
private theorem p42451 : Nat.Prime 42451 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (283, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p283 .nil)))) (by decide +kernel)
private theorem p9651489557 : Nat.Prime 9651489557 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (113, 1), (503, 1), (42451, 1)]) (.cons p2 (.cons p113 (.cons p503 (.cons p42451 .nil)))) (by decide +kernel)
private theorem p1097 : Nat.Prime 1097 :=
  certified_prime (a:=3) (f:=[(2, 3), (137, 1)]) (.cons p2 (.cons p137 .nil)) (by decide +kernel)
private theorem p1487 : Nat.Prime 1487 :=
  certified_prime (a:=5) (f:=[(2, 1), (743, 1)]) (.cons p2 (.cons p743 .nil)) (by decide +kernel)
private theorem p8923 : Nat.Prime 8923 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1487, 1)]) (.cons p2 (.cons p3 (.cons p1487 .nil))) (by decide +kernel)
private theorem p9651491567 : Nat.Prime 9651491567 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (17, 1), (29, 1), (1097, 1), (8923, 1)]) (.cons p2 (.cons p17 (.cons p29 (.cons p1097 (.cons p8923 .nil))))) (by decide +kernel)
private theorem row24559 : Covered 24559 24560 :=
  one (certified_pair (j:=24559) (d:=1005) p9651489557 p9651491567 (by decide +kernel))
private theorem p91059211 : Nat.Prime 91059211 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 2), (5, 1), (11, 1), (19, 1), (47, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p19 (.cons p47 (.cons p103 .nil))))))) (by decide +kernel)
private theorem p9652276367 : Nat.Prime 9652276367 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (53, 1), (91059211, 1)]) (.cons p2 (.cons p53 (.cons p91059211 .nil))) (by decide +kernel)
private theorem p181981 : Nat.Prime 181981 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (5, 1), (337, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p337 .nil)))) (by decide +kernel)
private theorem p2183773 : Nat.Prime 2183773 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (181981, 1)]) (.cons p2 (.cons p3 (.cons p181981 .nil))) (by decide +kernel)
private theorem p9652276661 : Nat.Prime 9652276661 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (13, 1), (17, 1), (2183773, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p17 (.cons p2183773 .nil))))) (by decide +kernel)
private theorem row24560 : Covered 24560 24561 :=
  one (certified_pair (j:=24560) (d:=147) p9652276367 p9652276661 (by decide +kernel))
private theorem p5387 : Nat.Prime 5387 :=
  certified_prime (a:=2) (f:=[(2, 1), (2693, 1)]) (.cons p2 (.cons p2693 .nil)) (by decide +kernel)
private theorem p99551 : Nat.Prime 99551 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (11, 1), (181, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p181 .nil)))) (by decide +kernel)
private theorem p9653062267 : Nat.Prime 9653062267 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 2), (5387, 1), (99551, 1)]) (.cons p2 (.cons p3 (.cons p5387 (.cons p99551 .nil)))) (by decide +kernel)
private theorem p9653062729 : Nat.Prime 9653062729 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 3), (3, 1), (29, 1), (73, 1), (313, 1), (607, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p73 (.cons p313 (.cons p607 .nil)))))) (by decide +kernel)
private theorem row24561 : Covered 24561 24562 :=
  one (certified_pair (j:=24561) (d:=231) p9653062267 p9653062729 (by decide +kernel))
private theorem p150203 : Nat.Prime 150203 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (53, 1), (109, 1)]) (.cons p2 (.cons p13 (.cons p53 (.cons p109 .nil)))) (by decide +kernel)
private theorem p23431669 : Nat.Prime 23431669 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (150203, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p150203 .nil)))) (by decide +kernel)
private theorem p9653847629 : Nat.Prime 9653847629 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (103, 1), (23431669, 1)]) (.cons p2 (.cons p103 (.cons p23431669 .nil))) (by decide +kernel)
private theorem p9011 : Nat.Prime 9011 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (17, 1), (53, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p53 .nil)))) (by decide +kernel)
private theorem p2072531 : Nat.Prime 2072531 :=
  certified_prime (a:=10) (f:=[(2, 1), (5, 1), (23, 1), (9011, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p9011 .nil)))) (by decide +kernel)
private theorem p9653849399 : Nat.Prime 9653849399 :=
  certified_prime_with_fuel (fuel:=34) (a:=23) (f:=[(2, 1), (17, 1), (137, 1), (2072531, 1)]) (.cons p2 (.cons p17 (.cons p137 (.cons p2072531 .nil)))) (by decide +kernel)
private theorem row24562 : Covered 24562 24563 :=
  one (certified_pair (j:=24562) (d:=885) p9653847629 p9653849399 (by decide +kernel))
private theorem p9230051 : Nat.Prime 9230051 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (367, 1), (503, 1)]) (.cons p2 (.cons p5 (.cons p367 (.cons p503 .nil)))) (by decide +kernel)
private theorem p9654633347 : Nat.Prime 9654633347 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (523, 1), (9230051, 1)]) (.cons p2 (.cons p523 (.cons p9230051 .nil))) (by decide +kernel)
private theorem p6547 : Nat.Prime 6547 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1091, 1)]) (.cons p2 (.cons p3 (.cons p1091 .nil))) (by decide +kernel)
private theorem p26189 : Nat.Prime 26189 :=
  certified_prime (a:=2) (f:=[(2, 2), (6547, 1)]) (.cons p2 (.cons p6547 .nil)) (by decide +kernel)
private theorem p52379 : Nat.Prime 52379 :=
  certified_prime (a:=2) (f:=[(2, 1), (26189, 1)]) (.cons p2 (.cons p26189 .nil)) (by decide +kernel)
private theorem p104759 : Nat.Prime 104759 :=
  certified_prime (a:=7) (f:=[(2, 1), (52379, 1)]) (.cons p2 (.cons p52379 .nil)) (by decide +kernel)
private theorem p209519 : Nat.Prime 209519 :=
  certified_prime (a:=7) (f:=[(2, 1), (104759, 1)]) (.cons p2 (.cons p104759 .nil)) (by decide +kernel)
private theorem p37713421 : Nat.Prime 37713421 :=
  certified_prime (a:=14) (f:=[(2, 2), (3, 2), (5, 1), (209519, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p209519 .nil)))) (by decide +kernel)
private theorem p9654635777 : Nat.Prime 9654635777 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 8), (37713421, 1)]) (.cons p2 (.cons p37713421 .nil)) (by decide +kernel)
private theorem row24563 : Covered 24563 24564 :=
  one (certified_pair (j:=24563) (d:=1215) p9654633347 p9654635777 (by decide +kernel))
private theorem p5581 : Nat.Prime 5581 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (5, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 .nil)))) (by decide +kernel)
private theorem p9655420213 : Nat.Prime 9655420213 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 3), (83, 1), (193, 1), (5581, 1)]) (.cons p2 (.cons p3 (.cons p83 (.cons p193 (.cons p5581 .nil))))) (by decide +kernel)
private theorem p1034879 : Nat.Prime 1034879 :=
  certified_prime (a:=19) (f:=[(2, 1), (13, 1), (53, 1), (751, 1)]) (.cons p2 (.cons p13 (.cons p53 (.cons p751 .nil)))) (by decide +kernel)
private theorem p9655421071 : Nat.Prime 9655421071 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (311, 1), (1034879, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p311 (.cons p1034879 .nil))))) (by decide +kernel)
private theorem row24564 : Covered 24564 24565 :=
  one (certified_pair (j:=24564) (d:=429) p9655420213 p9655421071 (by decide +kernel))
private theorem p1604021 : Nat.Prime 1604021 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (23, 1), (317, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p23 (.cons p317 .nil))))) (by decide +kernel)
private theorem p9656206421 : Nat.Prime 9656206421 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (43, 1), (1604021, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p43 (.cons p1604021 .nil))))) (by decide +kernel)
private theorem p20857 : Nat.Prime 20857 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (11, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p79 .nil)))) (by decide +kernel)
private theorem p117758623 : Nat.Prime 117758623 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (941, 1), (20857, 1)]) (.cons p2 (.cons p3 (.cons p941 (.cons p20857 .nil)))) (by decide +kernel)
private theorem p9656207087 : Nat.Prime 9656207087 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (41, 1), (117758623, 1)]) (.cons p2 (.cons p41 (.cons p117758623 .nil))) (by decide +kernel)
private theorem row24565 : Covered 24565 24566 :=
  one (certified_pair (j:=24565) (d:=333) p9656206421 p9656207087 (by decide +kernel))
private theorem p1140949 : Nat.Prime 1140949 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (41, 1), (773, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p773 .nil)))) (by decide +kernel)
private theorem p9656992337 : Nat.Prime 9656992337 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (23, 2), (1140949, 1)]) (.cons p2 (.cons p23 (.cons p1140949 .nil))) (by decide +kernel)
private theorem p22251137 : Nat.Prime 22251137 :=
  certified_prime (a:=3) (f:=[(2, 7), (131, 1), (1327, 1)]) (.cons p2 (.cons p131 (.cons p1327 .nil))) (by decide +kernel)
private theorem p9656993459 : Nat.Prime 9656993459 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (7, 1), (31, 1), (22251137, 1)]) (.cons p2 (.cons p7 (.cons p31 (.cons p22251137 .nil)))) (by decide +kernel)
private theorem row24566 : Covered 24566 24567 :=
  one (certified_pair (j:=24566) (d:=561) p9656992337 p9656993459 (by decide +kernel))
private theorem p579629 : Nat.Prime 579629 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (127, 1), (163, 1)]) (.cons p2 (.cons p7 (.cons p127 (.cons p163 .nil)))) (by decide +kernel)
private theorem p9657778399 : Nat.Prime 9657778399 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (2777, 1), (579629, 1)]) (.cons p2 (.cons p3 (.cons p2777 (.cons p579629 .nil)))) (by decide +kernel)
private theorem p14503 : Nat.Prime 14503 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (2417, 1)]) (.cons p2 (.cons p3 (.cons p2417 .nil))) (by decide +kernel)
private theorem p9657779749 : Nat.Prime 9657779749 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 2), (3, 1), (211, 1), (263, 1), (14503, 1)]) (.cons p2 (.cons p3 (.cons p211 (.cons p263 (.cons p14503 .nil))))) (by decide +kernel)
private theorem row24567 : Covered 24567 24568 :=
  one (certified_pair (j:=24567) (d:=675) p9657778399 p9657779749 (by decide +kernel))
private theorem p46381 : Nat.Prime 46381 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (5, 1), (773, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p773 .nil)))) (by decide +kernel)
private theorem p4829282483 : Nat.Prime 4829282483 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (79, 1), (659, 1), (46381, 1)]) (.cons p2 (.cons p79 (.cons p659 (.cons p46381 .nil)))) (by decide +kernel)
private theorem p9658564967 : Nat.Prime 9658564967 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (4829282483, 1)]) (.cons p2 (.cons p4829282483 .nil)) (by decide +kernel)
private theorem p30565081 : Nat.Prime 30565081 :=
  certified_prime (a:=22) (f:=[(2, 3), (3, 3), (5, 1), (7, 1), (13, 1), (311, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 (.cons p311 .nil)))))) (by decide +kernel)
private theorem p9658565597 : Nat.Prime 9658565597 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (79, 1), (30565081, 1)]) (.cons p2 (.cons p79 (.cons p30565081 .nil))) (by decide +kernel)
private theorem row24568 : Covered 24568 24569 :=
  one (certified_pair (j:=24568) (d:=315) p9658564967 p9658565597 (by decide +kernel))
private theorem p31601 : Nat.Prime 31601 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 2), (79, 1)]) (.cons p2 (.cons p5 (.cons p79 .nil))) (by decide +kernel)
private theorem p152833 : Nat.Prime 152833 :=
  certified_prime (a:=5) (f:=[(2, 8), (3, 1), (199, 1)]) (.cons p2 (.cons p3 (.cons p199 .nil))) (by decide +kernel)
private theorem p9659351267 : Nat.Prime 9659351267 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (31601, 1), (152833, 1)]) (.cons p2 (.cons p31601 (.cons p152833 .nil))) (by decide +kernel)
private theorem p21221 : Nat.Prime 21221 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (1061, 1)]) (.cons p2 (.cons p5 (.cons p1061 .nil))) (by decide +kernel)
private theorem p42443 : Nat.Prime 42443 :=
  certified_prime (a:=2) (f:=[(2, 1), (21221, 1)]) (.cons p2 (.cons p21221 .nil)) (by decide +kernel)
private theorem p2376809 : Nat.Prime 2376809 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (42443, 1)]) (.cons p2 (.cons p7 (.cons p42443 .nil))) (by decide +kernel)
private theorem p9659351777 : Nat.Prime 9659351777 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (127, 1), (2376809, 1)]) (.cons p2 (.cons p127 (.cons p2376809 .nil))) (by decide +kernel)
private theorem row24569 : Covered 24569 24570 :=
  one (certified_pair (j:=24569) (d:=255) p9659351267 p9659351777 (by decide +kernel))
private theorem p19031 : Nat.Prime 19031 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (11, 1), (173, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p173 .nil)))) (by decide +kernel)
private theorem p5366743 : Nat.Prime 5366743 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (47, 1), (19031, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p19031 .nil)))) (by decide +kernel)
private theorem p53667431 : Nat.Prime 53667431 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (5366743, 1)]) (.cons p2 (.cons p5 (.cons p5366743 .nil))) (by decide +kernel)
private theorem p107334863 : Nat.Prime 107334863 :=
  certified_prime (a:=5) (f:=[(2, 1), (53667431, 1)]) (.cons p2 (.cons p53667431 .nil)) (by decide +kernel)
private theorem p9660137671 : Nat.Prime 9660137671 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (107334863, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p107334863 .nil)))) (by decide +kernel)
private theorem p32353 : Nat.Prime 32353 :=
  certified_prime (a:=15) (f:=[(2, 5), (3, 1), (337, 1)]) (.cons p2 (.cons p3 (.cons p337 .nil))) (by decide +kernel)
private theorem p194119 : Nat.Prime 194119 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (32353, 1)]) (.cons p2 (.cons p3 (.cons p32353 .nil))) (by decide +kernel)
private theorem p9660137917 : Nat.Prime 9660137917 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 2), (3, 1), (11, 1), (13, 1), (29, 1), (194119, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p29 (.cons p194119 .nil)))))) (by decide +kernel)
private theorem row24570 : Covered 24570 24571 :=
  one (certified_pair (j:=24570) (d:=123) p9660137671 p9660137917 (by decide +kernel))
private theorem p2137 : Nat.Prime 2137 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p89 .nil))) (by decide +kernel)
private theorem p49139 : Nat.Prime 49139 :=
  certified_prime (a:=2) (f:=[(2, 1), (79, 1), (311, 1)]) (.cons p2 (.cons p79 (.cons p311 .nil))) (by decide +kernel)
private theorem p9660923957 : Nat.Prime 9660923957 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (23, 1), (2137, 1), (49139, 1)]) (.cons p2 (.cons p23 (.cons p2137 (.cons p49139 .nil)))) (by decide +kernel)
private theorem p9660924239 : Nat.Prime 9660924239 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 1), (7, 1), (251, 1), (631, 1), (4357, 1)]) (.cons p2 (.cons p7 (.cons p251 (.cons p631 (.cons p4357 .nil))))) (by decide +kernel)
private theorem row24571 : Covered 24571 24572 :=
  one (certified_pair (j:=24571) (d:=141) p9660923957 p9660924239 (by decide +kernel))
private theorem p10459 : Nat.Prime 10459 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p83 .nil)))) (by decide +kernel)
private theorem p92377 : Nat.Prime 92377 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (1283, 1)]) (.cons p2 (.cons p3 (.cons p1283 .nil))) (by decide +kernel)
private theorem p9661710431 : Nat.Prime 9661710431 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (10459, 1), (92377, 1)]) (.cons p2 (.cons p5 (.cons p10459 (.cons p92377 .nil)))) (by decide +kernel)
private theorem p9661710437 : Nat.Prime 9661710437 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 4), (17, 2), (59, 2)]) (.cons p2 (.cons p7 (.cons p17 (.cons p59 .nil)))) (by decide +kernel)
private theorem row24572 : Covered 24572 24573 :=
  one (certified_pair (j:=24572) (d:=3) p9661710431 p9661710437 (by decide +kernel))
private theorem p41903 : Nat.Prime 41903 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (41, 1), (73, 1)]) (.cons p2 (.cons p7 (.cons p41 (.cons p73 .nil)))) (by decide +kernel)
private theorem p9662496577 : Nat.Prime 9662496577 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 6), (3, 1), (1201, 1), (41903, 1)]) (.cons p2 (.cons p3 (.cons p1201 (.cons p41903 .nil)))) (by decide +kernel)
private theorem p3089 : Nat.Prime 3089 :=
  certified_prime (a:=3) (f:=[(2, 4), (193, 1)]) (.cons p2 (.cons p193 .nil)) (by decide +kernel)
private theorem p9662497027 : Nat.Prime 9662497027 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (13, 1), (17, 1), (337, 1), (3089, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p17 (.cons p337 (.cons p3089 .nil))))))) (by decide +kernel)
private theorem row24573 : Covered 24573 24574 :=
  one (certified_pair (j:=24573) (d:=225) p9662496577 p9662497027 (by decide +kernel))
private theorem p9663282701 : Nat.Prime 9663282701 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 2), (67, 1), (947, 1), (1523, 1)]) (.cons p2 (.cons p5 (.cons p67 (.cons p947 (.cons p1523 .nil))))) (by decide +kernel)
private theorem p9682649 : Nat.Prime 9682649 :=
  certified_prime (a:=3) (f:=[(2, 3), (859, 1), (1409, 1)]) (.cons p2 (.cons p859 (.cons p1409 .nil))) (by decide +kernel)
private theorem p9663283703 : Nat.Prime 9663283703 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (499, 1), (9682649, 1)]) (.cons p2 (.cons p499 (.cons p9682649 .nil))) (by decide +kernel)
private theorem row24574 : Covered 24574 24575 :=
  one (certified_pair (j:=24574) (d:=501) p9663282701 p9663283703 (by decide +kernel))
private theorem p3803 : Nat.Prime 3803 :=
  certified_prime (a:=2) (f:=[(2, 1), (1901, 1)]) (.cons p2 (.cons p1901 .nil)) (by decide +kernel)
private theorem p9664069511 : Nat.Prime 9664069511 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 1), (5, 1), (163, 1), (1559, 1), (3803, 1)]) (.cons p2 (.cons p5 (.cons p163 (.cons p1559 (.cons p3803 .nil))))) (by decide +kernel)
private theorem p125651 : Nat.Prime 125651 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 2), (7, 1), (359, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p359 .nil)))) (by decide +kernel)
private theorem p219637949 : Nat.Prime 219637949 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (23, 1), (125651, 1)]) (.cons p2 (.cons p19 (.cons p23 (.cons p125651 .nil)))) (by decide +kernel)
private theorem p9664069757 : Nat.Prime 9664069757 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (11, 1), (219637949, 1)]) (.cons p2 (.cons p11 (.cons p219637949 .nil))) (by decide +kernel)
private theorem row24575 : Covered 24575 24576 :=
  one (certified_pair (j:=24575) (d:=123) p9664069511 p9664069757 (by decide +kernel))

theorem block24064 : Covered 24064 24576 :=
  (join (join (join (join (join (join (join (join (join row24064 row24065) (join row24066 row24067)) (join (join row24068 row24069) (join row24070 row24071))) (join (join (join row24072 row24073) (join row24074 row24075)) (join (join row24076 row24077) (join row24078 row24079)))) (join (join (join (join row24080 row24081) (join row24082 row24083)) (join (join row24084 row24085) (join row24086 row24087))) (join (join (join row24088 row24089) (join row24090 row24091)) (join (join row24092 row24093) (join row24094 row24095))))) (join (join (join (join (join row24096 row24097) (join row24098 row24099)) (join (join row24100 row24101) (join row24102 row24103))) (join (join (join row24104 row24105) (join row24106 row24107)) (join (join row24108 row24109) (join row24110 row24111)))) (join (join (join (join row24112 row24113) (join row24114 row24115)) (join (join row24116 row24117) (join row24118 row24119))) (join (join (join row24120 row24121) (join row24122 row24123)) (join (join row24124 row24125) (join row24126 row24127)))))) (join (join (join (join (join (join row24128 row24129) (join row24130 row24131)) (join (join row24132 row24133) (join row24134 row24135))) (join (join (join row24136 row24137) (join row24138 row24139)) (join (join row24140 row24141) (join row24142 row24143)))) (join (join (join (join row24144 row24145) (join row24146 row24147)) (join (join row24148 row24149) (join row24150 row24151))) (join (join (join row24152 row24153) (join row24154 row24155)) (join (join row24156 row24157) (join row24158 row24159))))) (join (join (join (join (join row24160 row24161) (join row24162 row24163)) (join (join row24164 row24165) (join row24166 row24167))) (join (join (join row24168 row24169) (join row24170 row24171)) (join (join row24172 row24173) (join row24174 row24175)))) (join (join (join (join row24176 row24177) (join row24178 row24179)) (join (join row24180 row24181) (join row24182 row24183))) (join (join (join row24184 row24185) (join row24186 row24187)) (join (join row24188 row24189) (join row24190 row24191))))))) (join (join (join (join (join (join (join row24192 row24193) (join row24194 row24195)) (join (join row24196 row24197) (join row24198 row24199))) (join (join (join row24200 row24201) (join row24202 row24203)) (join (join row24204 row24205) (join row24206 row24207)))) (join (join (join (join row24208 row24209) (join row24210 row24211)) (join (join row24212 row24213) (join row24214 row24215))) (join (join (join row24216 row24217) (join row24218 row24219)) (join (join row24220 row24221) (join row24222 row24223))))) (join (join (join (join (join row24224 row24225) (join row24226 row24227)) (join (join row24228 row24229) (join row24230 row24231))) (join (join (join row24232 row24233) (join row24234 row24235)) (join (join row24236 row24237) (join row24238 row24239)))) (join (join (join (join row24240 row24241) (join row24242 row24243)) (join (join row24244 row24245) (join row24246 row24247))) (join (join (join row24248 row24249) (join row24250 row24251)) (join (join row24252 row24253) (join row24254 row24255)))))) (join (join (join (join (join (join row24256 row24257) (join row24258 row24259)) (join (join row24260 row24261) (join row24262 row24263))) (join (join (join row24264 row24265) (join row24266 row24267)) (join (join row24268 row24269) (join row24270 row24271)))) (join (join (join (join row24272 row24273) (join row24274 row24275)) (join (join row24276 row24277) (join row24278 row24279))) (join (join (join row24280 row24281) (join row24282 row24283)) (join (join row24284 row24285) (join row24286 row24287))))) (join (join (join (join (join row24288 row24289) (join row24290 row24291)) (join (join row24292 row24293) (join row24294 row24295))) (join (join (join row24296 row24297) (join row24298 row24299)) (join (join row24300 row24301) (join row24302 row24303)))) (join (join (join (join row24304 row24305) (join row24306 row24307)) (join (join row24308 row24309) (join row24310 row24311))) (join (join (join row24312 row24313) (join row24314 row24315)) (join (join row24316 row24317) (join row24318 row24319)))))))) (join (join (join (join (join (join (join (join row24320 row24321) (join row24322 row24323)) (join (join row24324 row24325) (join row24326 row24327))) (join (join (join row24328 row24329) (join row24330 row24331)) (join (join row24332 row24333) (join row24334 row24335)))) (join (join (join (join row24336 row24337) (join row24338 row24339)) (join (join row24340 row24341) (join row24342 row24343))) (join (join (join row24344 row24345) (join row24346 row24347)) (join (join row24348 row24349) (join row24350 row24351))))) (join (join (join (join (join row24352 row24353) (join row24354 row24355)) (join (join row24356 row24357) (join row24358 row24359))) (join (join (join row24360 row24361) (join row24362 row24363)) (join (join row24364 row24365) (join row24366 row24367)))) (join (join (join (join row24368 row24369) (join row24370 row24371)) (join (join row24372 row24373) (join row24374 row24375))) (join (join (join row24376 row24377) (join row24378 row24379)) (join (join row24380 row24381) (join row24382 row24383)))))) (join (join (join (join (join (join row24384 row24385) (join row24386 row24387)) (join (join row24388 row24389) (join row24390 row24391))) (join (join (join row24392 row24393) (join row24394 row24395)) (join (join row24396 row24397) (join row24398 row24399)))) (join (join (join (join row24400 row24401) (join row24402 row24403)) (join (join row24404 row24405) (join row24406 row24407))) (join (join (join row24408 row24409) (join row24410 row24411)) (join (join row24412 row24413) (join row24414 row24415))))) (join (join (join (join (join row24416 row24417) (join row24418 row24419)) (join (join row24420 row24421) (join row24422 row24423))) (join (join (join row24424 row24425) (join row24426 row24427)) (join (join row24428 row24429) (join row24430 row24431)))) (join (join (join (join row24432 row24433) (join row24434 row24435)) (join (join row24436 row24437) (join row24438 row24439))) (join (join (join row24440 row24441) (join row24442 row24443)) (join (join row24444 row24445) (join row24446 row24447))))))) (join (join (join (join (join (join (join row24448 row24449) (join row24450 row24451)) (join (join row24452 row24453) (join row24454 row24455))) (join (join (join row24456 row24457) (join row24458 row24459)) (join (join row24460 row24461) (join row24462 row24463)))) (join (join (join (join row24464 row24465) (join row24466 row24467)) (join (join row24468 row24469) (join row24470 row24471))) (join (join (join row24472 row24473) (join row24474 row24475)) (join (join row24476 row24477) (join row24478 row24479))))) (join (join (join (join (join row24480 row24481) (join row24482 row24483)) (join (join row24484 row24485) (join row24486 row24487))) (join (join (join row24488 row24489) (join row24490 row24491)) (join (join row24492 row24493) (join row24494 row24495)))) (join (join (join (join row24496 row24497) (join row24498 row24499)) (join (join row24500 row24501) (join row24502 row24503))) (join (join (join row24504 row24505) (join row24506 row24507)) (join (join row24508 row24509) (join row24510 row24511)))))) (join (join (join (join (join (join row24512 row24513) (join row24514 row24515)) (join (join row24516 row24517) (join row24518 row24519))) (join (join (join row24520 row24521) (join row24522 row24523)) (join (join row24524 row24525) (join row24526 row24527)))) (join (join (join (join row24528 row24529) (join row24530 row24531)) (join (join row24532 row24533) (join row24534 row24535))) (join (join (join row24536 row24537) (join row24538 row24539)) (join (join row24540 row24541) (join row24542 row24543))))) (join (join (join (join (join row24544 row24545) (join row24546 row24547)) (join (join row24548 row24549) (join row24550 row24551))) (join (join (join row24552 row24553) (join row24554 row24555)) (join (join row24556 row24557) (join row24558 row24559)))) (join (join (join (join row24560 row24561) (join row24562 row24563)) (join (join row24564 row24565) (join row24566 row24567))) (join (join (join row24568 row24569) (join row24570 row24571)) (join (join row24572 row24573) (join row24574 row24575)))))))))

end Erdos470PrimePairs.Finite
