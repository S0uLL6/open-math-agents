module
public import PairLucas

public section
namespace Erdos470PrimePairs.Finite

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

private theorem p2 : Nat.Prime 2 := by norm_num
private theorem p5 : Nat.Prime 5 := by norm_num
private theorem p7 : Nat.Prime 7 := by norm_num
private theorem p53 : Nat.Prime 53 := by norm_num
private theorem p101 : Nat.Prime 101 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p599537 : Nat.Prime 599537 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (53, 1), (101, 1)]) (.cons p2 (.cons p7 (.cons p53 (.cons p101 .nil)))) (by decide +kernel)
private theorem p8393519 : Nat.Prime 8393519 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (599537, 1)]) (.cons p2 (.cons p7 (.cons p599537 .nil))) (by decide +kernel)
private theorem p419675951 : Nat.Prime 419675951 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (8393519, 1)]) (.cons p2 (.cons p5 (.cons p8393519 .nil))) (by decide +kernel)
private theorem p3 : Nat.Prime 3 := by norm_num
private theorem p241 : Nat.Prime 241 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p29 : Nat.Prime 29 := by norm_num
private theorem p23 : Nat.Prime 23 := by norm_num
private theorem p139 : Nat.Prime 139 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p435349 : Nat.Prime 435349 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (29, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p139 .nil)))) (by decide +kernel)
private theorem p419676437 : Nat.Prime 419676437 :=
  certified_prime (a:=2) (f:=[(2, 2), (241, 1), (435349, 1)]) (.cons p2 (.cons p241 (.cons p435349 .nil))) (by decide +kernel)
private theorem row5120 : Covered 5120 5121 :=
  one (certified_pair (j:=5120) (d:=243) p419675951 p419676437 (by decide +kernel))
private theorem p461 : Nat.Prime 461 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p23 .nil))) (by decide +kernel)
private theorem p109 : Nat.Prime 109 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 3)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p2617 : Nat.Prime 2617 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p109 .nil))) (by decide +kernel)
private theorem p419840077 : Nat.Prime 419840077 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (29, 1), (461, 1), (2617, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p461 (.cons p2617 .nil))))) (by decide +kernel)
private theorem p11 : Nat.Prime 11 := by norm_num
private theorem p617 : Nat.Prime 617 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (11, 1)]) (.cons p2 (.cons p7 (.cons p11 .nil))) (by decide +kernel)
private theorem p12601 : Nat.Prime 12601 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (5, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p419840119 : Nat.Prime 419840119 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (617, 1), (12601, 1)]) (.cons p2 (.cons p3 (.cons p617 (.cons p12601 .nil)))) (by decide +kernel)
private theorem row5121 : Covered 5121 5122 :=
  one (certified_pair (j:=5121) (d:=21) p419840077 p419840119 (by decide +kernel))
private theorem p17 : Nat.Prime 17 := by norm_num
private theorem p19 : Nat.Prime 19 := by norm_num
private theorem p1801 : Nat.Prime 1801 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p420004007 : Nat.Prime 420004007 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (19, 3), (1801, 1)]) (.cons p2 (.cons p17 (.cons p19 (.cons p1801 .nil)))) (by decide +kernel)
private theorem p127 : Nat.Prime 127 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p509 : Nat.Prime 509 :=
  certified_prime (a:=2) (f:=[(2, 2), (127, 1)]) (.cons p2 (.cons p127 .nil)) (by decide +kernel)
private theorem p1019 : Nat.Prime 1019 :=
  certified_prime (a:=2) (f:=[(2, 1), (509, 1)]) (.cons p2 (.cons p509 .nil)) (by decide +kernel)
private theorem p32609 : Nat.Prime 32609 :=
  certified_prime (a:=3) (f:=[(2, 5), (1019, 1)]) (.cons p2 (.cons p1019 .nil)) (by decide +kernel)
private theorem p3000029 : Nat.Prime 3000029 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 1), (32609, 1)]) (.cons p2 (.cons p23 (.cons p32609 .nil))) (by decide +kernel)
private theorem p420004061 : Nat.Prime 420004061 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (3000029, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p3000029 .nil)))) (by decide +kernel)
private theorem row5122 : Covered 5122 5123 :=
  one (certified_pair (j:=5122) (d:=27) p420004007 p420004061 (by decide +kernel))
private theorem p41 : Nat.Prime 41 := by norm_num
private theorem p73 : Nat.Prime 73 := by norm_num
private theorem p5987 : Nat.Prime 5987 :=
  certified_prime (a:=2) (f:=[(2, 1), (41, 1), (73, 1)]) (.cons p2 (.cons p41 (.cons p73 .nil))) (by decide +kernel)
private theorem p3819707 : Nat.Prime 3819707 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (29, 1), (5987, 1)]) (.cons p2 (.cons p11 (.cons p29 (.cons p5987 .nil)))) (by decide +kernel)
private theorem p420167771 : Nat.Prime 420167771 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (11, 1), (3819707, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p3819707 .nil)))) (by decide +kernel)
private theorem p337 : Nat.Prime 337 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p207593 : Nat.Prime 207593 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (11, 1), (337, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p337 .nil)))) (by decide +kernel)
private theorem p420168233 : Nat.Prime 420168233 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (23, 1), (207593, 1)]) (.cons p2 (.cons p11 (.cons p23 (.cons p207593 .nil)))) (by decide +kernel)
private theorem row5123 : Covered 5123 5124 :=
  one (certified_pair (j:=5123) (d:=231) p420167771 p420168233 (by decide +kernel))
private theorem p83 : Nat.Prime 83 := by norm_num
private theorem p211 : Nat.Prime 211 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p21101 : Nat.Prime 21101 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (211, 1)]) (.cons p2 (.cons p5 (.cons p211 .nil))) (by decide +kernel)
private theorem p420331921 : Nat.Prime 420331921 :=
  certified_prime (a:=23) (f:=[(2, 4), (3, 1), (5, 1), (83, 1), (21101, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p83 (.cons p21101 .nil))))) (by decide +kernel)
private theorem p103 : Nat.Prime 103 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p13 : Nat.Prime 13 := by norm_num
private theorem p313 : Nat.Prime 313 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p420332083 : Nat.Prime 420332083 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (41, 1), (53, 1), (103, 1), (313, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p53 (.cons p103 (.cons p313 .nil)))))) (by decide +kernel)
private theorem row5124 : Covered 5124 5125 :=
  one (certified_pair (j:=5124) (d:=81) p420331921 p420332083 (by decide +kernel))
private theorem p37 : Nat.Prime 37 := by norm_num
private theorem p593 : Nat.Prime 593 :=
  certified_prime (a:=3) (f:=[(2, 4), (37, 1)]) (.cons p2 (.cons p37 .nil)) (by decide +kernel)
private theorem p3559 : Nat.Prime 3559 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (593, 1)]) (.cons p2 (.cons p3 (.cons p593 .nil))) (by decide +kernel)
private theorem p420495851 : Nat.Prime 420495851 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 2), (17, 1), (139, 1), (3559, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p139 (.cons p3559 .nil))))) (by decide +kernel)
private theorem p47 : Nat.Prime 47 := by norm_num
private theorem p13313 : Nat.Prime 13313 :=
  certified_prime (a:=3) (f:=[(2, 10), (13, 1)]) (.cons p2 (.cons p13 .nil)) (by decide +kernel)
private theorem p26627 : Nat.Prime 26627 :=
  certified_prime (a:=2) (f:=[(2, 1), (13313, 1)]) (.cons p2 (.cons p13313 .nil)) (by decide +kernel)
private theorem p159763 : Nat.Prime 159763 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (26627, 1)]) (.cons p2 (.cons p3 (.cons p26627 .nil))) (by decide +kernel)
private theorem p420496217 : Nat.Prime 420496217 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (47, 1), (159763, 1)]) (.cons p2 (.cons p7 (.cons p47 (.cons p159763 .nil)))) (by decide +kernel)
private theorem row5125 : Covered 5125 5126 :=
  one (certified_pair (j:=5125) (d:=183) p420495851 p420496217 (by decide +kernel))
private theorem p5130001 : Nat.Prime 5130001 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 3), (5, 4), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p420660083 : Nat.Prime 420660083 :=
  certified_prime (a:=5) (f:=[(2, 1), (41, 1), (5130001, 1)]) (.cons p2 (.cons p41 (.cons p5130001 .nil))) (by decide +kernel)
private theorem p1723 : Nat.Prime 1723 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p41 .nil)))) (by decide +kernel)
private theorem p31 : Nat.Prime 31 := by norm_num
private theorem p2543 : Nat.Prime 2543 :=
  certified_prime (a:=5) (f:=[(2, 1), (31, 1), (41, 1)]) (.cons p2 (.cons p31 (.cons p41 .nil))) (by decide +kernel)
private theorem p15259 : Nat.Prime 15259 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (2543, 1)]) (.cons p2 (.cons p3 (.cons p2543 .nil))) (by decide +kernel)
private theorem p420660113 : Nat.Prime 420660113 :=
  certified_prime (a:=3) (f:=[(2, 4), (1723, 1), (15259, 1)]) (.cons p2 (.cons p1723 (.cons p15259 .nil))) (by decide +kernel)
private theorem row5126 : Covered 5126 5127 :=
  one (certified_pair (j:=5126) (d:=15) p420660083 p420660113 (by decide +kernel))
private theorem p61 : Nat.Prime 61 := by norm_num
private theorem p1709 : Nat.Prime 1709 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (61, 1)]) (.cons p2 (.cons p7 (.cons p61 .nil))) (by decide +kernel)
private theorem p420824161 : Nat.Prime 420824161 :=
  certified_prime (a:=31) (f:=[(2, 5), (3, 4), (5, 1), (19, 1), (1709, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p1709 .nil))))) (by decide +kernel)
private theorem p59 : Nat.Prime 59 := by norm_num
private theorem p1188769 : Nat.Prime 1188769 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 1), (7, 1), (29, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 (.cons p61 .nil))))) (by decide +kernel)
private theorem p420824227 : Nat.Prime 420824227 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (59, 1), (1188769, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p1188769 .nil)))) (by decide +kernel)
private theorem row5127 : Covered 5127 5128 :=
  one (certified_pair (j:=5127) (d:=33) p420824161 p420824227 (by decide +kernel))
private theorem p89 : Nat.Prime 89 := by norm_num
private theorem p179 : Nat.Prime 179 :=
  certified_prime (a:=2) (f:=[(2, 1), (89, 1)]) (.cons p2 (.cons p89 .nil)) (by decide +kernel)
private theorem p420987953 : Nat.Prime 420987953 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (11, 1), (23, 1), (83, 1), (179, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p23 (.cons p83 (.cons p179 .nil)))))) (by decide +kernel)
private theorem p67 : Nat.Prime 67 := by norm_num
private theorem p353 : Nat.Prime 353 :=
  certified_prime (a:=3) (f:=[(2, 5), (11, 1)]) (.cons p2 (.cons p11 .nil)) (by decide +kernel)
private theorem p473021 : Nat.Prime 473021 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (67, 1), (353, 1)]) (.cons p2 (.cons p5 (.cons p67 (.cons p353 .nil)))) (by decide +kernel)
private theorem p420988691 : Nat.Prime 420988691 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (89, 1), (473021, 1)]) (.cons p2 (.cons p5 (.cons p89 (.cons p473021 .nil)))) (by decide +kernel)
private theorem row5128 : Covered 5128 5129 :=
  one (certified_pair (j:=5128) (d:=369) p420987953 p420988691 (by decide +kernel))
private theorem p293 : Nat.Prime 293 :=
  certified_prime (a:=2) (f:=[(2, 2), (73, 1)]) (.cons p2 (.cons p73 .nil)) (by decide +kernel)
private theorem p10267 : Nat.Prime 10267 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (29, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p59 .nil)))) (by decide +kernel)
private theorem p421152341 : Nat.Prime 421152341 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (293, 1), (10267, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p293 (.cons p10267 .nil))))) (by decide +kernel)
private theorem p262237 : Nat.Prime 262237 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (13, 1), (41, 2)]) (.cons p2 (.cons p3 (.cons p13 (.cons p41 .nil)))) (by decide +kernel)
private theorem p421152623 : Nat.Prime 421152623 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (73, 1), (262237, 1)]) (.cons p2 (.cons p11 (.cons p73 (.cons p262237 .nil)))) (by decide +kernel)
private theorem row5129 : Covered 5129 5130 :=
  one (certified_pair (j:=5129) (d:=141) p421152341 p421152623 (by decide +kernel))
private theorem p33857 : Nat.Prime 33857 :=
  certified_prime (a:=3) (f:=[(2, 6), (23, 2)]) (.cons p2 (.cons p23 .nil)) (by decide +kernel)
private theorem p421316509 : Nat.Prime 421316509 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (17, 1), (61, 1), (33857, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p61 (.cons p33857 .nil))))) (by decide +kernel)
private theorem p43 : Nat.Prime 43 := by norm_num
private theorem p113 : Nat.Prime 113 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p6329 : Nat.Prime 6329 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (113, 1)]) (.cons p2 (.cons p7 (.cons p113 .nil))) (by decide +kernel)
private theorem p12659 : Nat.Prime 12659 :=
  certified_prime (a:=2) (f:=[(2, 1), (6329, 1)]) (.cons p2 (.cons p6329 .nil)) (by decide +kernel)
private theorem p421316839 : Nat.Prime 421316839 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (43, 2), (12659, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p12659 .nil)))) (by decide +kernel)
private theorem row5130 : Covered 5130 5131 :=
  one (certified_pair (j:=5130) (d:=165) p421316509 p421316839 (by decide +kernel))
private theorem p659 : Nat.Prime 659 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (47, 1)]) (.cons p2 (.cons p7 (.cons p47 .nil))) (by decide +kernel)
private theorem p4483837 : Nat.Prime 4483837 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 5), (7, 1), (659, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p659 .nil)))) (by decide +kernel)
private theorem p421480679 : Nat.Prime 421480679 :=
  certified_prime (a:=7) (f:=[(2, 1), (47, 1), (4483837, 1)]) (.cons p2 (.cons p47 (.cons p4483837 .nil))) (by decide +kernel)
private theorem p79 : Nat.Prime 79 := by norm_num
private theorem p2887 : Nat.Prime 2887 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (13, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p37 .nil)))) (by decide +kernel)
private theorem p190543 : Nat.Prime 190543 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (11, 1), (2887, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p2887 .nil)))) (by decide +kernel)
private theorem p421481117 : Nat.Prime 421481117 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (79, 1), (190543, 1)]) (.cons p2 (.cons p7 (.cons p79 (.cons p190543 .nil)))) (by decide +kernel)
private theorem row5131 : Covered 5131 5132 :=
  one (certified_pair (j:=5131) (d:=219) p421480679 p421481117 (by decide +kernel))
private theorem p1289 : Nat.Prime 1289 :=
  certified_prime (a:=6) (f:=[(2, 3), (7, 1), (23, 1)]) (.cons p2 (.cons p7 (.cons p23 .nil))) (by decide +kernel)
private theorem p23203 : Nat.Prime 23203 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (1289, 1)]) (.cons p2 (.cons p3 (.cons p1289 .nil))) (by decide +kernel)
private theorem p421644917 : Nat.Prime 421644917 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (11, 1), (59, 1), (23203, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p59 (.cons p23203 .nil))))) (by decide +kernel)
private theorem p1013 : Nat.Prime 1013 :=
  certified_prime (a:=3) (f:=[(2, 2), (11, 1), (23, 1)]) (.cons p2 (.cons p11 (.cons p23 .nil))) (by decide +kernel)
private theorem p6079 : Nat.Prime 6079 :=
  certified_prime (a:=17) (f:=[(2, 1), (3, 1), (1013, 1)]) (.cons p2 (.cons p3 (.cons p1013 .nil))) (by decide +kernel)
private theorem p72949 : Nat.Prime 72949 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (6079, 1)]) (.cons p2 (.cons p3 (.cons p6079 .nil))) (by decide +kernel)
private theorem p2480267 : Nat.Prime 2480267 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (72949, 1)]) (.cons p2 (.cons p17 (.cons p72949 .nil))) (by decide +kernel)
private theorem p421645391 : Nat.Prime 421645391 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (17, 1), (2480267, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p2480267 .nil)))) (by decide +kernel)
private theorem row5132 : Covered 5132 5133 :=
  one (certified_pair (j:=5132) (d:=237) p421644917 p421645391 (by decide +kernel))
private theorem p71 : Nat.Prime 71 := by norm_num
private theorem p569 : Nat.Prime 569 :=
  certified_prime (a:=3) (f:=[(2, 3), (71, 1)]) (.cons p2 (.cons p71 .nil)) (by decide +kernel)
private theorem p150217 : Nat.Prime 150217 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (11, 1), (569, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p569 .nil)))) (by decide +kernel)
private theorem p421809337 : Nat.Prime 421809337 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (13, 1), (150217, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p150217 .nil)))) (by decide +kernel)
private theorem p397 : Nat.Prime 397 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p2393 : Nat.Prime 2393 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (23, 1)]) (.cons p2 (.cons p13 (.cons p23 .nil))) (by decide +kernel)
private theorem p1900043 : Nat.Prime 1900043 :=
  certified_prime (a:=2) (f:=[(2, 1), (397, 1), (2393, 1)]) (.cons p2 (.cons p397 (.cons p2393 .nil))) (by decide +kernel)
private theorem p421809547 : Nat.Prime 421809547 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (37, 1), (1900043, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p1900043 .nil)))) (by decide +kernel)
private theorem row5133 : Covered 5133 5134 :=
  one (certified_pair (j:=5133) (d:=105) p421809337 p421809547 (by decide +kernel))
private theorem p181 : Nat.Prime 181 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p191 : Nat.Prime 191 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 1), (19, 1)]) (.cons p2 (.cons p5 (.cons p19 .nil))) (by decide +kernel)
private theorem p359 : Nat.Prime 359 :=
  certified_prime (a:=7) (f:=[(2, 1), (179, 1)]) (.cons p2 (.cons p179 .nil)) (by decide +kernel)
private theorem p421973627 : Nat.Prime 421973627 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (181, 1), (191, 1), (359, 1)]) (.cons p2 (.cons p17 (.cons p181 (.cons p191 (.cons p359 .nil))))) (by decide +kernel)
private theorem p1759 : Nat.Prime 1759 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (293, 1)]) (.cons p2 (.cons p3 (.cons p293 .nil))) (by decide +kernel)
private theorem p38699 : Nat.Prime 38699 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (1759, 1)]) (.cons p2 (.cons p11 (.cons p1759 .nil))) (by decide +kernel)
private theorem p421973897 : Nat.Prime 421973897 :=
  certified_prime (a:=3) (f:=[(2, 3), (29, 1), (47, 1), (38699, 1)]) (.cons p2 (.cons p29 (.cons p47 (.cons p38699 .nil)))) (by decide +kernel)
private theorem row5134 : Covered 5134 5135 :=
  one (certified_pair (j:=5134) (d:=135) p421973627 p421973897 (by decide +kernel))
private theorem p577 : Nat.Prime 577 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 2)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p419 : Nat.Prime 419 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (19, 1)]) (.cons p2 (.cons p11 (.cons p19 .nil))) (by decide +kernel)
private theorem p839 : Nat.Prime 839 :=
  certified_prime (a:=11) (f:=[(2, 1), (419, 1)]) (.cons p2 (.cons p419 .nil)) (by decide +kernel)
private theorem p422137817 : Nat.Prime 422137817 :=
  certified_prime (a:=3) (f:=[(2, 3), (109, 1), (577, 1), (839, 1)]) (.cons p2 (.cons p109 (.cons p577 (.cons p839 .nil)))) (by decide +kernel)
private theorem p175891 : Nat.Prime 175891 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (13, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p13 (.cons p41 .nil)))))) (by decide +kernel)
private theorem p42213841 : Nat.Prime 42213841 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 1), (175891, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p175891 .nil)))) (by decide +kernel)
private theorem p422138411 : Nat.Prime 422138411 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (42213841, 1)]) (.cons p2 (.cons p5 (.cons p42213841 .nil))) (by decide +kernel)
private theorem row5135 : Covered 5135 5136 :=
  one (certified_pair (j:=5135) (d:=297) p422137817 p422138411 (by decide +kernel))
private theorem p1153 : Nat.Prime 1153 :=
  certified_prime (a:=5) (f:=[(2, 7), (3, 2)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p5087 : Nat.Prime 5087 :=
  certified_prime (a:=5) (f:=[(2, 1), (2543, 1)]) (.cons p2 (.cons p2543 .nil)) (by decide +kernel)
private theorem p422302393 : Nat.Prime 422302393 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (1153, 1), (5087, 1)]) (.cons p2 (.cons p3 (.cons p1153 (.cons p5087 .nil)))) (by decide +kernel)
private theorem p4049 : Nat.Prime 4049 :=
  certified_prime (a:=3) (f:=[(2, 4), (11, 1), (23, 1)]) (.cons p2 (.cons p11 (.cons p23 .nil))) (by decide +kernel)
private theorem p2897 : Nat.Prime 2897 :=
  certified_prime (a:=3) (f:=[(2, 4), (181, 1)]) (.cons p2 (.cons p181 .nil)) (by decide +kernel)
private theorem p17383 : Nat.Prime 17383 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (2897, 1)]) (.cons p2 (.cons p3 (.cons p2897 .nil))) (by decide +kernel)
private theorem p422302603 : Nat.Prime 422302603 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (4049, 1), (17383, 1)]) (.cons p2 (.cons p3 (.cons p4049 (.cons p17383 .nil)))) (by decide +kernel)
private theorem row5136 : Covered 5136 5137 :=
  one (certified_pair (j:=5136) (d:=105) p422302393 p422302603 (by decide +kernel))
private theorem p235751 : Nat.Prime 235751 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 3), (23, 1), (41, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p41 .nil)))) (by decide +kernel)
private theorem p471503 : Nat.Prime 471503 :=
  certified_prime (a:=5) (f:=[(2, 1), (235751, 1)]) (.cons p2 (.cons p235751 .nil)) (by decide +kernel)
private theorem p422466689 : Nat.Prime 422466689 :=
  certified_prime (a:=3) (f:=[(2, 7), (7, 1), (471503, 1)]) (.cons p2 (.cons p7 (.cons p471503 .nil))) (by decide +kernel)
private theorem p409 : Nat.Prime 409 :=
  certified_prime (a:=21) (f:=[(2, 3), (3, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p1637 : Nat.Prime 1637 :=
  certified_prime (a:=2) (f:=[(2, 2), (409, 1)]) (.cons p2 (.cons p409 .nil)) (by decide +kernel)
private theorem p10753 : Nat.Prime 10753 :=
  certified_prime (a:=11) (f:=[(2, 9), (3, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p129037 : Nat.Prime 129037 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (10753, 1)]) (.cons p2 (.cons p3 (.cons p10753 .nil))) (by decide +kernel)
private theorem p422467139 : Nat.Prime 422467139 :=
  certified_prime (a:=2) (f:=[(2, 1), (1637, 1), (129037, 1)]) (.cons p2 (.cons p1637 (.cons p129037 .nil))) (by decide +kernel)
private theorem row5137 : Covered 5137 5138 :=
  one (certified_pair (j:=5137) (d:=225) p422466689 p422467139 (by decide +kernel))
private theorem p137 : Nat.Prime 137 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1)]) (.cons p2 (.cons p17 .nil)) (by decide +kernel)
private theorem p56171 : Nat.Prime 56171 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (41, 1), (137, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p137 .nil)))) (by decide +kernel)
private theorem p1011079 : Nat.Prime 1011079 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (56171, 1)]) (.cons p2 (.cons p3 (.cons p56171 .nil))) (by decide +kernel)
private theorem p422631023 : Nat.Prime 422631023 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (19, 1), (1011079, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p1011079 .nil)))) (by decide +kernel)
private theorem p12541 : Nat.Prime 12541 :=
  certified_prime (a:=14) (f:=[(2, 2), (3, 1), (5, 1), (11, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p19 .nil))))) (by decide +kernel)
private theorem p422631701 : Nat.Prime 422631701 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (337, 1), (12541, 1)]) (.cons p2 (.cons p5 (.cons p337 (.cons p12541 .nil)))) (by decide +kernel)
private theorem row5138 : Covered 5138 5139 :=
  one (certified_pair (j:=5138) (d:=339) p422631023 p422631701 (by decide +kernel))
private theorem p173 : Nat.Prime 173 :=
  certified_prime (a:=2) (f:=[(2, 2), (43, 1)]) (.cons p2 (.cons p43 .nil)) (by decide +kernel)
private theorem p3461 : Nat.Prime 3461 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (173, 1)]) (.cons p2 (.cons p5 (.cons p173 .nil))) (by decide +kernel)
private theorem p70465961 : Nat.Prime 70465961 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (509, 1), (3461, 1)]) (.cons p2 (.cons p5 (.cons p509 (.cons p3461 .nil)))) (by decide +kernel)
private theorem p422795767 : Nat.Prime 422795767 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (70465961, 1)]) (.cons p2 (.cons p3 (.cons p70465961 .nil))) (by decide +kernel)
private theorem p230281 : Nat.Prime 230281 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (5, 1), (19, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p101 .nil))))) (by decide +kernel)
private theorem p422795917 : Nat.Prime 422795917 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 3), (17, 1), (230281, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p230281 .nil)))) (by decide +kernel)
private theorem row5139 : Covered 5139 5140 :=
  one (certified_pair (j:=5139) (d:=75) p422795767 p422795917 (by decide +kernel))
private theorem p801061 : Nat.Prime 801061 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (13, 2), (79, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p79 .nil))))) (by decide +kernel)
private theorem p4806367 : Nat.Prime 4806367 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (801061, 1)]) (.cons p2 (.cons p3 (.cons p801061 .nil))) (by decide +kernel)
private theorem p422960297 : Nat.Prime 422960297 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (4806367, 1)]) (.cons p2 (.cons p11 (.cons p4806367 .nil))) (by decide +kernel)
private theorem p269 : Nat.Prime 269 :=
  certified_prime (a:=2) (f:=[(2, 2), (67, 1)]) (.cons p2 (.cons p67 .nil)) (by decide +kernel)
private theorem p24749 : Nat.Prime 24749 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 1), (269, 1)]) (.cons p2 (.cons p23 (.cons p269 .nil))) (by decide +kernel)
private theorem p422960411 : Nat.Prime 422960411 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (1709, 1), (24749, 1)]) (.cons p2 (.cons p5 (.cons p1709 (.cons p24749 .nil)))) (by decide +kernel)
private theorem row5140 : Covered 5140 5141 :=
  one (certified_pair (j:=5140) (d:=57) p422960297 p422960411 (by decide +kernel))
private theorem p107 : Nat.Prime 107 :=
  certified_prime (a:=2) (f:=[(2, 1), (53, 1)]) (.cons p2 (.cons p53 .nil)) (by decide +kernel)
private theorem p1039 : Nat.Prime 1039 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (173, 1)]) (.cons p2 (.cons p3 (.cons p173 .nil))) (by decide +kernel)
private theorem p423124439 : Nat.Prime 423124439 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 1), (107, 1), (173, 1), (1039, 1)]) (.cons p2 (.cons p11 (.cons p107 (.cons p173 (.cons p1039 .nil))))) (by decide +kernel)
private theorem p5081 : Nat.Prime 5081 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (127, 1)]) (.cons p2 (.cons p5 (.cons p127 .nil))) (by decide +kernel)
private theorem p423125357 : Nat.Prime 423125357 :=
  certified_prime (a:=2) (f:=[(2, 2), (109, 1), (191, 1), (5081, 1)]) (.cons p2 (.cons p109 (.cons p191 (.cons p5081 .nil)))) (by decide +kernel)
private theorem row5141 : Covered 5141 5142 :=
  one (certified_pair (j:=5141) (d:=459) p423124439 p423125357 (by decide +kernel))
private theorem p601 : Nat.Prime 601 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p175493 : Nat.Prime 175493 :=
  certified_prime (a:=2) (f:=[(2, 2), (73, 1), (601, 1)]) (.cons p2 (.cons p73 (.cons p601 .nil))) (by decide +kernel)
private theorem p423289117 : Nat.Prime 423289117 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (67, 1), (175493, 1)]) (.cons p2 (.cons p3 (.cons p67 (.cons p175493 .nil)))) (by decide +kernel)
private theorem p136987 : Nat.Prime 136987 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (17, 2), (79, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p79 .nil)))) (by decide +kernel)
private theorem p423289831 : Nat.Prime 423289831 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (103, 1), (136987, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p103 (.cons p136987 .nil))))) (by decide +kernel)
private theorem row5142 : Covered 5142 5143 :=
  one (certified_pair (j:=5142) (d:=357) p423289117 p423289831 (by decide +kernel))
private theorem p557 : Nat.Prime 557 :=
  certified_prime (a:=2) (f:=[(2, 2), (139, 1)]) (.cons p2 (.cons p139 .nil)) (by decide +kernel)
private theorem p211726841 : Nat.Prime 211726841 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (13, 1), (17, 1), (43, 1), (557, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p17 (.cons p43 (.cons p557 .nil)))))) (by decide +kernel)
private theorem p423453683 : Nat.Prime 423453683 :=
  certified_prime (a:=2) (f:=[(2, 1), (211726841, 1)]) (.cons p2 (.cons p211726841 .nil)) (by decide +kernel)
private theorem p132329 : Nat.Prime 132329 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (17, 1), (139, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p139 .nil)))) (by decide +kernel)
private theorem p264659 : Nat.Prime 264659 :=
  certified_prime (a:=2) (f:=[(2, 1), (132329, 1)]) (.cons p2 (.cons p132329 .nil)) (by decide +kernel)
private theorem p5293181 : Nat.Prime 5293181 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (264659, 1)]) (.cons p2 (.cons p5 (.cons p264659 .nil))) (by decide +kernel)
private theorem p423454481 : Nat.Prime 423454481 :=
  certified_prime (a:=6) (f:=[(2, 4), (5, 1), (5293181, 1)]) (.cons p2 (.cons p5 (.cons p5293181 .nil))) (by decide +kernel)
private theorem row5143 : Covered 5143 5144 :=
  one (certified_pair (j:=5143) (d:=399) p423453683 p423454481 (by decide +kernel))
private theorem p283 : Nat.Prime 283 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p1699 : Nat.Prime 1699 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (283, 1)]) (.cons p2 (.cons p3 (.cons p283 .nil))) (by decide +kernel)
private theorem p2113 : Nat.Prime 2113 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p423618467 : Nat.Prime 423618467 :=
  certified_prime (a:=2) (f:=[(2, 1), (59, 1), (1699, 1), (2113, 1)]) (.cons p2 (.cons p59 (.cons p1699 (.cons p2113 .nil)))) (by decide +kernel)
private theorem p1203463 : Nat.Prime 1203463 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (13, 1), (37, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p37 (.cons p139 .nil))))) (by decide +kernel)
private theorem p423618977 : Nat.Prime 423618977 :=
  certified_prime (a:=3) (f:=[(2, 5), (11, 1), (1203463, 1)]) (.cons p2 (.cons p11 (.cons p1203463 .nil))) (by decide +kernel)
private theorem row5144 : Covered 5144 5145 :=
  one (certified_pair (j:=5144) (d:=255) p423618467 p423618977 (by decide +kernel))
private theorem p455681 : Nat.Prime 455681 :=
  certified_prime (a:=3) (f:=[(2, 10), (5, 1), (89, 1)]) (.cons p2 (.cons p5 (.cons p89 .nil))) (by decide +kernel)
private theorem p423783331 : Nat.Prime 423783331 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (31, 1), (455681, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 (.cons p455681 .nil))))) (by decide +kernel)
private theorem p4414411 : Nat.Prime 4414411 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 2), (5, 1), (7, 3), (11, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p13 .nil)))))) (by decide +kernel)
private theorem p423783457 : Nat.Prime 423783457 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (4414411, 1)]) (.cons p2 (.cons p3 (.cons p4414411 .nil))) (by decide +kernel)
private theorem row5145 : Covered 5145 5146 :=
  one (certified_pair (j:=5145) (d:=63) p423783331 p423783457 (by decide +kernel))
private theorem p3821 : Nat.Prime 3821 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (191, 1)]) (.cons p2 (.cons p5 (.cons p191 .nil))) (by decide +kernel)
private theorem p9216253 : Nat.Prime 9216253 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (67, 1), (3821, 1)]) (.cons p2 (.cons p3 (.cons p67 (.cons p3821 .nil)))) (by decide +kernel)
private theorem p423947639 : Nat.Prime 423947639 :=
  certified_prime (a:=11) (f:=[(2, 1), (23, 1), (9216253, 1)]) (.cons p2 (.cons p23 (.cons p9216253 .nil))) (by decide +kernel)
private theorem p165089 : Nat.Prime 165089 :=
  certified_prime (a:=3) (f:=[(2, 5), (7, 1), (11, 1), (67, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p67 .nil)))) (by decide +kernel)
private theorem p105987139 : Nat.Prime 105987139 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (107, 1), (165089, 1)]) (.cons p2 (.cons p3 (.cons p107 (.cons p165089 .nil)))) (by decide +kernel)
private theorem p423948557 : Nat.Prime 423948557 :=
  certified_prime (a:=2) (f:=[(2, 2), (105987139, 1)]) (.cons p2 (.cons p105987139 .nil)) (by decide +kernel)
private theorem row5146 : Covered 5146 5147 :=
  one (certified_pair (j:=5146) (d:=459) p423947639 p423948557 (by decide +kernel))
private theorem p1447 : Nat.Prime 1447 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (241, 1)]) (.cons p2 (.cons p3 (.cons p241 .nil))) (by decide +kernel)
private theorem p1409 : Nat.Prime 1409 :=
  certified_prime (a:=3) (f:=[(2, 7), (11, 1)]) (.cons p2 (.cons p11 .nil)) (by decide +kernel)
private theorem p11273 : Nat.Prime 11273 :=
  certified_prime (a:=3) (f:=[(2, 3), (1409, 1)]) (.cons p2 (.cons p1409 .nil)) (by decide +kernel)
private theorem p424112807 : Nat.Prime 424112807 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (1447, 1), (11273, 1)]) (.cons p2 (.cons p13 (.cons p1447 (.cons p11273 .nil)))) (by decide +kernel)
private theorem p5897 : Nat.Prime 5897 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (67, 1)]) (.cons p2 (.cons p11 (.cons p67 .nil))) (by decide +kernel)
private theorem p684053 : Nat.Prime 684053 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (5897, 1)]) (.cons p2 (.cons p29 (.cons p5897 .nil))) (by decide +kernel)
private theorem p424112861 : Nat.Prime 424112861 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (31, 1), (684053, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p684053 .nil)))) (by decide +kernel)
private theorem row5147 : Covered 5147 5148 :=
  one (certified_pair (j:=5147) (d:=27) p424112807 p424112861 (by decide +kernel))
private theorem p383 : Nat.Prime 383 :=
  certified_prime (a:=5) (f:=[(2, 1), (191, 1)]) (.cons p2 (.cons p191 .nil)) (by decide +kernel)
private theorem p131 : Nat.Prime 131 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p263 : Nat.Prime 263 :=
  certified_prime (a:=5) (f:=[(2, 1), (131, 1)]) (.cons p2 (.cons p131 .nil)) (by decide +kernel)
private theorem p61543 : Nat.Prime 61543 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (13, 1), (263, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p263 .nil)))) (by decide +kernel)
private theorem p424277443 : Nat.Prime 424277443 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (383, 1), (61543, 1)]) (.cons p2 (.cons p3 (.cons p383 (.cons p61543 .nil)))) (by decide +kernel)
private theorem p424277761 : Nat.Prime 424277761 :=
  certified_prime (a:=7) (f:=[(2, 8), (3, 1), (5, 1), (313, 1), (353, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p313 (.cons p353 .nil))))) (by decide +kernel)
private theorem row5148 : Covered 5148 5149 :=
  one (certified_pair (j:=5148) (d:=159) p424277443 p424277761 (by decide +kernel))
private theorem p2137 : Nat.Prime 2137 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p89 .nil))) (by decide +kernel)
private theorem p424442393 : Nat.Prime 424442393 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (37, 1), (61, 1), (2137, 1)]) (.cons p2 (.cons p11 (.cons p37 (.cons p61 (.cons p2137 .nil))))) (by decide +kernel)
private theorem p197 : Nat.Prime 197 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p157 : Nat.Prime 157 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p4397 : Nat.Prime 4397 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (157, 1)]) (.cons p2 (.cons p7 (.cons p157 .nil))) (by decide +kernel)
private theorem p424442411 : Nat.Prime 424442411 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 2), (197, 1), (4397, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p197 (.cons p4397 .nil))))) (by decide +kernel)
private theorem row5149 : Covered 5149 5150 :=
  one (certified_pair (j:=5149) (d:=9) p424442393 p424442411 (by decide +kernel))
private theorem p1031 : Nat.Prime 1031 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (103, 1)]) (.cons p2 (.cons p5 (.cons p103 .nil))) (by decide +kernel)
private theorem p3266209 : Nat.Prime 3266209 :=
  certified_prime (a:=47) (f:=[(2, 5), (3, 2), (11, 1), (1031, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p1031 .nil)))) (by decide +kernel)
private theorem p424607171 : Nat.Prime 424607171 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (13, 1), (3266209, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p3266209 .nil)))) (by decide +kernel)
private theorem p27529 : Nat.Prime 27529 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (31, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p37 .nil)))) (by decide +kernel)
private theorem p424607297 : Nat.Prime 424607297 :=
  certified_prime (a:=3) (f:=[(2, 6), (241, 1), (27529, 1)]) (.cons p2 (.cons p241 (.cons p27529 .nil))) (by decide +kernel)
private theorem row5150 : Covered 5150 5151 :=
  one (certified_pair (j:=5150) (d:=63) p424607171 p424607297 (by decide +kernel))
private theorem p233 : Nat.Prime 233 :=
  certified_prime (a:=3) (f:=[(2, 3), (29, 1)]) (.cons p2 (.cons p29 .nil)) (by decide +kernel)
private theorem p467 : Nat.Prime 467 :=
  certified_prime (a:=2) (f:=[(2, 1), (233, 1)]) (.cons p2 (.cons p233 .nil)) (by decide +kernel)
private theorem p421 : Nat.Prime 421 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p4211 : Nat.Prime 4211 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (421, 1)]) (.cons p2 (.cons p5 (.cons p421 .nil))) (by decide +kernel)
private theorem p424771993 : Nat.Prime 424771993 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (467, 1), (4211, 1)]) (.cons p2 (.cons p3 (.cons p467 (.cons p4211 .nil)))) (by decide +kernel)
private theorem p223 : Nat.Prime 223 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p37 .nil))) (by decide +kernel)
private theorem p5669 : Nat.Prime 5669 :=
  certified_prime (a:=3) (f:=[(2, 2), (13, 1), (109, 1)]) (.cons p2 (.cons p13 (.cons p109 .nil))) (by decide +kernel)
private theorem p79367 : Nat.Prime 79367 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (5669, 1)]) (.cons p2 (.cons p7 (.cons p5669 .nil))) (by decide +kernel)
private theorem p35397683 : Nat.Prime 35397683 :=
  certified_prime (a:=5) (f:=[(2, 1), (223, 1), (79367, 1)]) (.cons p2 (.cons p223 (.cons p79367 .nil))) (by decide +kernel)
private theorem p70795367 : Nat.Prime 70795367 :=
  certified_prime (a:=5) (f:=[(2, 1), (35397683, 1)]) (.cons p2 (.cons p35397683 .nil)) (by decide +kernel)
private theorem p424772203 : Nat.Prime 424772203 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (70795367, 1)]) (.cons p2 (.cons p3 (.cons p70795367 .nil))) (by decide +kernel)
private theorem row5151 : Covered 5151 5152 :=
  one (certified_pair (j:=5151) (d:=105) p424771993 p424772203 (by decide +kernel))
private theorem p751 : Nat.Prime 751 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 3)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p424936829 : Nat.Prime 424936829 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (53, 1), (157, 1), (751, 1)]) (.cons p2 (.cons p17 (.cons p53 (.cons p157 (.cons p751 .nil))))) (by decide +kernel)
private theorem p6113 : Nat.Prime 6113 :=
  certified_prime (a:=3) (f:=[(2, 5), (191, 1)]) (.cons p2 (.cons p191 .nil)) (by decide +kernel)
private theorem p12227 : Nat.Prime 12227 :=
  certified_prime (a:=2) (f:=[(2, 1), (6113, 1)]) (.cons p2 (.cons p6113 .nil)) (by decide +kernel)
private theorem p17377 : Nat.Prime 17377 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p181 .nil))) (by decide +kernel)
private theorem p424937159 : Nat.Prime 424937159 :=
  certified_prime (a:=11) (f:=[(2, 1), (12227, 1), (17377, 1)]) (.cons p2 (.cons p12227 (.cons p17377 .nil))) (by decide +kernel)
private theorem row5152 : Covered 5152 5153 :=
  one (certified_pair (j:=5152) (d:=165) p424936829 p424937159 (by decide +kernel))
private theorem p587 : Nat.Prime 587 :=
  certified_prime (a:=2) (f:=[(2, 1), (293, 1)]) (.cons p2 (.cons p293 .nil)) (by decide +kernel)
private theorem p501299 : Nat.Prime 501299 :=
  certified_prime (a:=6) (f:=[(2, 1), (7, 1), (61, 1), (587, 1)]) (.cons p2 (.cons p7 (.cons p61 (.cons p587 .nil)))) (by decide +kernel)
private theorem p425101553 : Nat.Prime 425101553 :=
  certified_prime (a:=3) (f:=[(2, 4), (53, 1), (501299, 1)]) (.cons p2 (.cons p53 (.cons p501299 .nil))) (by decide +kernel)
private theorem p1613 : Nat.Prime 1613 :=
  certified_prime (a:=3) (f:=[(2, 2), (13, 1), (31, 1)]) (.cons p2 (.cons p13 (.cons p31 .nil))) (by decide +kernel)
private theorem p9679 : Nat.Prime 9679 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1613, 1)]) (.cons p2 (.cons p3 (.cons p1613 .nil))) (by decide +kernel)
private theorem p696889 : Nat.Prime 696889 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (9679, 1)]) (.cons p2 (.cons p3 (.cons p9679 .nil))) (by decide +kernel)
private theorem p425102291 : Nat.Prime 425102291 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (61, 1), (696889, 1)]) (.cons p2 (.cons p5 (.cons p61 (.cons p696889 .nil)))) (by decide +kernel)
private theorem row5153 : Covered 5153 5154 :=
  one (certified_pair (j:=5153) (d:=369) p425101553 p425102291 (by decide +kernel))
private theorem p10739 : Nat.Prime 10739 :=
  certified_prime (a:=6) (f:=[(2, 1), (7, 1), (13, 1), (59, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p59 .nil)))) (by decide +kernel)
private theorem p322171 : Nat.Prime 322171 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (10739, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p10739 .nil)))) (by decide +kernel)
private theorem p425265721 : Nat.Prime 425265721 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 1), (5, 1), (11, 1), (322171, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p322171 .nil))))) (by decide +kernel)
private theorem p787 : Nat.Prime 787 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p131 .nil))) (by decide +kernel)
private theorem p199 : Nat.Prime 199 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p797 : Nat.Prime 797 :=
  certified_prime (a:=2) (f:=[(2, 2), (199, 1)]) (.cons p2 (.cons p199 .nil)) (by decide +kernel)
private theorem p425268043 : Nat.Prime 425268043 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (113, 1), (787, 1), (797, 1)]) (.cons p2 (.cons p3 (.cons p113 (.cons p787 (.cons p797 .nil))))) (by decide +kernel)
private theorem row5154 : Covered 5154 5155 :=
  one (certified_pair (j:=5154) (d:=1161) p425265721 p425268043 (by decide +kernel))
private theorem p1847 : Nat.Prime 1847 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (71, 1)]) (.cons p2 (.cons p13 (.cons p71 .nil))) (by decide +kernel)
private theorem p435893 : Nat.Prime 435893 :=
  certified_prime (a:=2) (f:=[(2, 2), (59, 1), (1847, 1)]) (.cons p2 (.cons p59 (.cons p1847 .nil))) (by decide +kernel)
private theorem p53178947 : Nat.Prime 53178947 :=
  certified_prime (a:=2) (f:=[(2, 1), (61, 1), (435893, 1)]) (.cons p2 (.cons p61 (.cons p435893 .nil))) (by decide +kernel)
private theorem p425431577 : Nat.Prime 425431577 :=
  certified_prime (a:=3) (f:=[(2, 3), (53178947, 1)]) (.cons p2 (.cons p53178947 .nil)) (by decide +kernel)
private theorem p126241 : Nat.Prime 126241 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (5, 1), (263, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p263 .nil)))) (by decide +kernel)
private theorem p425432171 : Nat.Prime 425432171 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (337, 1), (126241, 1)]) (.cons p2 (.cons p5 (.cons p337 (.cons p126241 .nil)))) (by decide +kernel)
private theorem row5155 : Covered 5155 5156 :=
  one (certified_pair (j:=5155) (d:=297) p425431577 p425432171 (by decide +kernel))
private theorem p286019 : Nat.Prime 286019 :=
  certified_prime (a:=2) (f:=[(2, 1), (83, 1), (1723, 1)]) (.cons p2 (.cons p83 (.cons p1723 .nil))) (by decide +kernel)
private theorem p3432229 : Nat.Prime 3432229 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (286019, 1)]) (.cons p2 (.cons p3 (.cons p286019 .nil))) (by decide +kernel)
private theorem p425596397 : Nat.Prime 425596397 :=
  certified_prime (a:=2) (f:=[(2, 2), (31, 1), (3432229, 1)]) (.cons p2 (.cons p31 (.cons p3432229 .nil))) (by decide +kernel)
private theorem p3389 : Nat.Prime 3389 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (11, 2)]) (.cons p2 (.cons p7 (.cons p11 .nil))) (by decide +kernel)
private theorem p62791 : Nat.Prime 62791 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (13, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 (.cons p23 .nil)))))) (by decide +kernel)
private theorem p425597399 : Nat.Prime 425597399 :=
  certified_prime (a:=13) (f:=[(2, 1), (3389, 1), (62791, 1)]) (.cons p2 (.cons p3389 (.cons p62791 .nil))) (by decide +kernel)
private theorem row5156 : Covered 5156 5157 :=
  one (certified_pair (j:=5156) (d:=501) p425596397 p425597399 (by decide +kernel))
private theorem p193 : Nat.Prime 193 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p36767 : Nat.Prime 36767 :=
  certified_prime (a:=5) (f:=[(2, 1), (31, 1), (593, 1)]) (.cons p2 (.cons p31 (.cons p593 .nil))) (by decide +kernel)
private theorem p14192063 : Nat.Prime 14192063 :=
  certified_prime (a:=5) (f:=[(2, 1), (193, 1), (36767, 1)]) (.cons p2 (.cons p193 (.cons p36767 .nil))) (by decide +kernel)
private theorem p425761891 : Nat.Prime 425761891 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (14192063, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p14192063 .nil)))) (by decide +kernel)
private theorem p151 : Nat.Prime 151 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p1277 : Nat.Prime 1277 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (29, 1)]) (.cons p2 (.cons p11 (.cons p29 .nil))) (by decide +kernel)
private theorem p425762017 : Nat.Prime 425762017 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (23, 1), (151, 1), (1277, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p151 (.cons p1277 .nil))))) (by decide +kernel)
private theorem row5157 : Covered 5157 5158 :=
  one (certified_pair (j:=5157) (d:=63) p425761891 p425762017 (by decide +kernel))
private theorem p1783 : Nat.Prime 1783 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 4), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p425926607 : Nat.Prime 425926607 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (113, 1), (151, 1), (1783, 1)]) (.cons p2 (.cons p7 (.cons p113 (.cons p151 (.cons p1783 .nil))))) (by decide +kernel)
private theorem p163 : Nat.Prime 163 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 4)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p1621 : Nat.Prime 1621 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 4), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p425927477 : Nat.Prime 425927477 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (31, 1), (163, 1), (1621, 1)]) (.cons p2 (.cons p13 (.cons p31 (.cons p163 (.cons p1621 .nil))))) (by decide +kernel)
private theorem row5158 : Covered 5158 5159 :=
  one (certified_pair (j:=5158) (d:=435) p425926607 p425927477 (by decide +kernel))
private theorem p1427 : Nat.Prime 1427 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (31, 1)]) (.cons p2 (.cons p23 (.cons p31 .nil))) (by decide +kernel)
private theorem p353897 : Nat.Prime 353897 :=
  certified_prime (a:=3) (f:=[(2, 3), (31, 1), (1427, 1)]) (.cons p2 (.cons p31 (.cons p1427 .nil))) (by decide +kernel)
private theorem p30435143 : Nat.Prime 30435143 :=
  certified_prime (a:=5) (f:=[(2, 1), (43, 1), (353897, 1)]) (.cons p2 (.cons p43 (.cons p353897 .nil))) (by decide +kernel)
private theorem p426092003 : Nat.Prime 426092003 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (30435143, 1)]) (.cons p2 (.cons p7 (.cons p30435143 .nil))) (by decide +kernel)
private theorem p149 : Nat.Prime 149 :=
  certified_prime (a:=2) (f:=[(2, 2), (37, 1)]) (.cons p2 (.cons p37 .nil)) (by decide +kernel)
private theorem p426092321 : Nat.Prime 426092321 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (61, 1), (149, 1), (293, 1)]) (.cons p2 (.cons p5 (.cons p61 (.cons p149 (.cons p293 .nil))))) (by decide +kernel)
private theorem row5159 : Covered 5159 5160 :=
  one (certified_pair (j:=5159) (d:=159) p426092003 p426092321 (by decide +kernel))
private theorem p19571 : Nat.Prime 19571 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (19, 1), (103, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p103 .nil)))) (by decide +kernel)
private theorem p587131 : Nat.Prime 587131 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (19571, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19571 .nil)))) (by decide +kernel)
private theorem p426257107 : Nat.Prime 426257107 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 2), (587131, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p587131 .nil)))) (by decide +kernel)
private theorem p136621 : Nat.Prime 136621 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (5, 1), (11, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p23 .nil))))) (by decide +kernel)
private theorem p426257521 : Nat.Prime 426257521 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (5, 1), (13, 1), (136621, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p136621 .nil))))) (by decide +kernel)
private theorem row5160 : Covered 5160 5161 :=
  one (certified_pair (j:=5160) (d:=207) p426257107 p426257521 (by decide +kernel))
private theorem p443 : Nat.Prime 443 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (17, 1)]) (.cons p2 (.cons p13 (.cons p17 .nil))) (by decide +kernel)
private theorem p887 : Nat.Prime 887 :=
  certified_prime (a:=5) (f:=[(2, 1), (443, 1)]) (.cons p2 (.cons p443 .nil)) (by decide +kernel)
private theorem p373 : Nat.Prime 373 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p1493 : Nat.Prime 1493 :=
  certified_prime (a:=2) (f:=[(2, 2), (373, 1)]) (.cons p2 (.cons p373 .nil)) (by decide +kernel)
private theorem p426421703 : Nat.Prime 426421703 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (23, 1), (887, 1), (1493, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p887 (.cons p1493 .nil))))) (by decide +kernel)
private theorem p2268209 : Nat.Prime 2268209 :=
  certified_prime (a:=3) (f:=[(2, 4), (17, 1), (31, 1), (269, 1)]) (.cons p2 (.cons p17 (.cons p31 (.cons p269 .nil)))) (by decide +kernel)
private theorem p426423293 : Nat.Prime 426423293 :=
  certified_prime (a:=2) (f:=[(2, 2), (47, 1), (2268209, 1)]) (.cons p2 (.cons p47 (.cons p2268209 .nil))) (by decide +kernel)
private theorem row5161 : Covered 5161 5162 :=
  one (certified_pair (j:=5161) (d:=795) p426421703 p426423293 (by decide +kernel))
private theorem p5167 : Nat.Prime 5167 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (7, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p41 .nil)))) (by decide +kernel)
private theorem p26661721 : Nat.Prime 26661721 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 1), (43, 1), (5167, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43 (.cons p5167 .nil))))) (by decide +kernel)
private theorem p426587537 : Nat.Prime 426587537 :=
  certified_prime (a:=3) (f:=[(2, 4), (26661721, 1)]) (.cons p2 (.cons p26661721 .nil)) (by decide +kernel)
private theorem p4021 : Nat.Prime 4021 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p67 .nil)))) (by decide +kernel)
private theorem p426587891 : Nat.Prime 426587891 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (103, 2), (4021, 1)]) (.cons p2 (.cons p5 (.cons p103 (.cons p4021 .nil)))) (by decide +kernel)
private theorem row5162 : Covered 5162 5163 :=
  one (certified_pair (j:=5162) (d:=177) p426587537 p426587891 (by decide +kernel))
private theorem p58109 : Nat.Prime 58109 :=
  certified_prime (a:=2) (f:=[(2, 2), (73, 1), (199, 1)]) (.cons p2 (.cons p73 (.cons p199 .nil))) (by decide +kernel)
private theorem p1045963 : Nat.Prime 1045963 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (58109, 1)]) (.cons p2 (.cons p3 (.cons p58109 .nil))) (by decide +kernel)
private theorem p35562743 : Nat.Prime 35562743 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (1045963, 1)]) (.cons p2 (.cons p17 (.cons p1045963 .nil))) (by decide +kernel)
private theorem p426752917 : Nat.Prime 426752917 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (35562743, 1)]) (.cons p2 (.cons p3 (.cons p35562743 .nil))) (by decide +kernel)
private theorem p426753007 : Nat.Prime 426753007 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (17, 3), (31, 1), (467, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p31 (.cons p467 .nil))))) (by decide +kernel)
private theorem row5163 : Covered 5163 5164 :=
  one (certified_pair (j:=5163) (d:=45) p426752917 p426753007 (by decide +kernel))
private theorem p487 : Nat.Prime 487 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 5)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p3271 : Nat.Prime 3271 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p109 .nil)))) (by decide +kernel)
private theorem p426917837 : Nat.Prime 426917837 :=
  certified_prime (a:=2) (f:=[(2, 2), (67, 1), (487, 1), (3271, 1)]) (.cons p2 (.cons p67 (.cons p487 (.cons p3271 .nil)))) (by decide +kernel)
private theorem p2772199 : Nat.Prime 2772199 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (11, 1), (13, 1), (359, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p359 .nil))))) (by decide +kernel)
private theorem p426918647 : Nat.Prime 426918647 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (11, 1), (2772199, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p2772199 .nil)))) (by decide +kernel)
private theorem row5164 : Covered 5164 5165 :=
  one (certified_pair (j:=5164) (d:=405) p426917837 p426918647 (by decide +kernel))
private theorem p570967 : Nat.Prime 570967 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (11, 1), (41, 1), (211, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p41 (.cons p211 .nil))))) (by decide +kernel)
private theorem p427083317 : Nat.Prime 427083317 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (17, 1), (570967, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p570967 .nil)))) (by decide +kernel)
private theorem p449 : Nat.Prime 449 :=
  certified_prime (a:=3) (f:=[(2, 6), (7, 1)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p3593 : Nat.Prime 3593 :=
  certified_prime (a:=3) (f:=[(2, 3), (449, 1)]) (.cons p2 (.cons p449 .nil)) (by decide +kernel)
private theorem p21559 : Nat.Prime 21559 :=
  certified_prime (a:=15) (f:=[(2, 1), (3, 1), (3593, 1)]) (.cons p2 (.cons p3 (.cons p3593 .nil))) (by decide +kernel)
private theorem p427083791 : Nat.Prime 427083791 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (283, 1), (21559, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p283 (.cons p21559 .nil))))) (by decide +kernel)
private theorem row5165 : Covered 5165 5166 :=
  one (certified_pair (j:=5165) (d:=237) p427083317 p427083791 (by decide +kernel))
private theorem p661 : Nat.Prime 661 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p7933 : Nat.Prime 7933 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (661, 1)]) (.cons p2 (.cons p3 (.cons p661 .nil))) (by decide +kernel)
private theorem p47599 : Nat.Prime 47599 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7933, 1)]) (.cons p2 (.cons p3 (.cons p7933 .nil))) (by decide +kernel)
private theorem p1618367 : Nat.Prime 1618367 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (47599, 1)]) (.cons p2 (.cons p17 (.cons p47599 .nil))) (by decide +kernel)
private theorem p427248889 : Nat.Prime 427248889 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (11, 1), (1618367, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p1618367 .nil)))) (by decide +kernel)
private theorem p1951 : Nat.Prime 1951 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p128767 : Nat.Prime 128767 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (11, 1), (1951, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p1951 .nil)))) (by decide +kernel)
private theorem p427248907 : Nat.Prime 427248907 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (79, 1), (128767, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p79 (.cons p128767 .nil))))) (by decide +kernel)
private theorem row5166 : Covered 5166 5167 :=
  one (certified_pair (j:=5166) (d:=9) p427248889 p427248907 (by decide +kernel))
private theorem p641 : Nat.Prime 641 :=
  certified_prime (a:=3) (f:=[(2, 7), (5, 1)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p2180683 : Nat.Prime 2180683 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 5), (7, 1), (641, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p641 .nil)))) (by decide +kernel)
private theorem p427413869 : Nat.Prime 427413869 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (2180683, 1)]) (.cons p2 (.cons p7 (.cons p2180683 .nil))) (by decide +kernel)
private theorem p757 : Nat.Prime 757 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p1751699 : Nat.Prime 1751699 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (89, 1), (757, 1)]) (.cons p2 (.cons p13 (.cons p89 (.cons p757 .nil)))) (by decide +kernel)
private theorem p3503399 : Nat.Prime 3503399 :=
  certified_prime (a:=7) (f:=[(2, 1), (1751699, 1)]) (.cons p2 (.cons p1751699 .nil)) (by decide +kernel)
private theorem p427414679 : Nat.Prime 427414679 :=
  certified_prime (a:=31) (f:=[(2, 1), (61, 1), (3503399, 1)]) (.cons p2 (.cons p61 (.cons p3503399 .nil))) (by decide +kernel)
private theorem row5167 : Covered 5167 5168 :=
  one (certified_pair (j:=5167) (d:=405) p427413869 p427414679 (by decide +kernel))
private theorem p809 : Nat.Prime 809 :=
  certified_prime (a:=3) (f:=[(2, 3), (101, 1)]) (.cons p2 (.cons p101 .nil)) (by decide +kernel)
private theorem p1174669 : Nat.Prime 1174669 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 2), (809, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p809 .nil)))) (by decide +kernel)
private theorem p427579517 : Nat.Prime 427579517 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (13, 1), (1174669, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p1174669 .nil)))) (by decide +kernel)
private theorem p643 : Nat.Prime 643 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p107 .nil))) (by decide +kernel)
private theorem p1538057 : Nat.Prime 1538057 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (23, 1), (643, 1)]) (.cons p2 (.cons p13 (.cons p23 (.cons p643 .nil)))) (by decide +kernel)
private theorem p427579847 : Nat.Prime 427579847 :=
  certified_prime (a:=5) (f:=[(2, 1), (139, 1), (1538057, 1)]) (.cons p2 (.cons p139 (.cons p1538057 .nil))) (by decide +kernel)
private theorem row5168 : Covered 5168 5169 :=
  one (certified_pair (j:=5168) (d:=165) p427579517 p427579847 (by decide +kernel))
private theorem p19273 : Nat.Prime 19273 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (11, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p73 .nil)))) (by decide +kernel)
private theorem p427744963 : Nat.Prime 427744963 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (137, 1), (19273, 1)]) (.cons p2 (.cons p3 (.cons p137 (.cons p19273 .nil)))) (by decide +kernel)
private theorem p427745281 : Nat.Prime 427745281 :=
  certified_prime (a:=23) (f:=[(2, 13), (3, 1), (5, 1), (59, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p59 .nil)))) (by decide +kernel)
private theorem row5169 : Covered 5169 5170 :=
  one (certified_pair (j:=5169) (d:=159) p427744963 p427745281 (by decide +kernel))
private theorem p857 : Nat.Prime 857 :=
  certified_prime (a:=3) (f:=[(2, 3), (107, 1)]) (.cons p2 (.cons p107 .nil)) (by decide +kernel)
private theorem p709 : Nat.Prime 709 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p59 .nil))) (by decide +kernel)
private theorem p2837 : Nat.Prime 2837 :=
  certified_prime (a:=2) (f:=[(2, 2), (709, 1)]) (.cons p2 (.cons p709 .nil)) (by decide +kernel)
private theorem p213955193 : Nat.Prime 213955193 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (857, 1), (2837, 1)]) (.cons p2 (.cons p11 (.cons p857 (.cons p2837 .nil)))) (by decide +kernel)
private theorem p427910387 : Nat.Prime 427910387 :=
  certified_prime (a:=2) (f:=[(2, 1), (213955193, 1)]) (.cons p2 (.cons p213955193 .nil)) (by decide +kernel)
private theorem p1069777 : Nat.Prime 1069777 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (17, 1), (19, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p19 (.cons p23 .nil))))) (by decide +kernel)
private theorem p427910801 : Nat.Prime 427910801 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 2), (1069777, 1)]) (.cons p2 (.cons p5 (.cons p1069777 .nil))) (by decide +kernel)
private theorem row5170 : Covered 5170 5171 :=
  one (certified_pair (j:=5170) (d:=207) p427910387 p427910801 (by decide +kernel))
private theorem p10337 : Nat.Prime 10337 :=
  certified_prime (a:=3) (f:=[(2, 5), (17, 1), (19, 1)]) (.cons p2 (.cons p17 (.cons p19 .nil))) (by decide +kernel)
private theorem p1798639 : Nat.Prime 1798639 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (29, 1), (10337, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p10337 .nil)))) (by decide +kernel)
private theorem p428076083 : Nat.Prime 428076083 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (17, 1), (1798639, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p1798639 .nil)))) (by decide +kernel)
private theorem p229 : Nat.Prime 229 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p19 .nil))) (by decide +kernel)
private theorem p1217 : Nat.Prime 1217 :=
  certified_prime (a:=3) (f:=[(2, 6), (19, 1)]) (.cons p2 (.cons p19 .nil)) (by decide +kernel)
private theorem p116833 : Nat.Prime 116833 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (1217, 1)]) (.cons p2 (.cons p3 (.cons p1217 .nil))) (by decide +kernel)
private theorem p428076113 : Nat.Prime 428076113 :=
  certified_prime (a:=3) (f:=[(2, 4), (229, 1), (116833, 1)]) (.cons p2 (.cons p229 (.cons p116833 .nil))) (by decide +kernel)
private theorem row5171 : Covered 5171 5172 :=
  one (certified_pair (j:=5171) (d:=15) p428076083 p428076113 (by decide +kernel))
private theorem p7930399 : Nat.Prime 7930399 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (7, 1), (17, 1), (29, 1), (383, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p29 (.cons p383 .nil)))))) (by decide +kernel)
private theorem p428241547 : Nat.Prime 428241547 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (7930399, 1)]) (.cons p2 (.cons p3 (.cons p7930399 .nil))) (by decide +kernel)
private theorem p87041 : Nat.Prime 87041 :=
  certified_prime (a:=3) (f:=[(2, 10), (5, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p17 .nil))) (by decide +kernel)
private theorem p428241721 : Nat.Prime 428241721 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (41, 1), (87041, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 (.cons p87041 .nil))))) (by decide +kernel)
private theorem row5172 : Covered 5172 5173 :=
  one (certified_pair (j:=5172) (d:=87) p428241547 p428241721 (by decide +kernel))
private theorem p10710169 : Nat.Prime 10710169 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (7, 1), (37, 1), (1723, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p37 (.cons p1723 .nil))))) (by decide +kernel)
private theorem p428406761 : Nat.Prime 428406761 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (10710169, 1)]) (.cons p2 (.cons p5 (.cons p10710169 .nil))) (by decide +kernel)
private theorem p4327 : Nat.Prime 4327 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p103 .nil)))) (by decide +kernel)
private theorem p16477217 : Nat.Prime 16477217 :=
  certified_prime (a:=5) (f:=[(2, 5), (7, 1), (17, 1), (4327, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p4327 .nil)))) (by decide +kernel)
private theorem p428407643 : Nat.Prime 428407643 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (16477217, 1)]) (.cons p2 (.cons p13 (.cons p16477217 .nil))) (by decide +kernel)
private theorem row5173 : Covered 5173 5174 :=
  one (certified_pair (j:=5173) (d:=441) p428406761 p428407643 (by decide +kernel))
private theorem p9551 : Nat.Prime 9551 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 2), (191, 1)]) (.cons p2 (.cons p5 (.cons p191 .nil))) (by decide +kernel)
private theorem p1509059 : Nat.Prime 1509059 :=
  certified_prime (a:=2) (f:=[(2, 1), (79, 1), (9551, 1)]) (.cons p2 (.cons p79 (.cons p9551 .nil))) (by decide +kernel)
private theorem p428572757 : Nat.Prime 428572757 :=
  certified_prime (a:=2) (f:=[(2, 2), (71, 1), (1509059, 1)]) (.cons p2 (.cons p71 (.cons p1509059 .nil))) (by decide +kernel)
private theorem p1901 : Nat.Prime 1901 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (19, 1)]) (.cons p2 (.cons p5 (.cons p19 .nil))) (by decide +kernel)
private theorem p428572847 : Nat.Prime 428572847 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 2), (23, 1), (29, 1), (1901, 1)]) (.cons p2 (.cons p13 (.cons p23 (.cons p29 (.cons p1901 .nil))))) (by decide +kernel)
private theorem row5174 : Covered 5174 5175 :=
  one (certified_pair (j:=5174) (d:=45) p428572757 p428572847 (by decide +kernel))
private theorem p1009 : Nat.Prime 1009 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p428738227 : Nat.Prime 428738227 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (67, 1), (151, 1), (1009, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p67 (.cons p151 (.cons p1009 .nil)))))) (by decide +kernel)
private theorem p428738641 : Nat.Prime 428738641 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 1), (5, 1), (11, 1), (17, 1), (41, 1), (233, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p17 (.cons p41 (.cons p233 .nil))))))) (by decide +kernel)
private theorem row5175 : Covered 5175 5176 :=
  one (certified_pair (j:=5175) (d:=207) p428738227 p428738641 (by decide +kernel))
private theorem p15318001 : Nat.Prime 15318001 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 2), (5, 3), (23, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p37 .nil))))) (by decide +kernel)
private theorem p428904029 : Nat.Prime 428904029 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (15318001, 1)]) (.cons p2 (.cons p7 (.cons p15318001 .nil))) (by decide +kernel)
private theorem p761 : Nat.Prime 761 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (19, 1)]) (.cons p2 (.cons p5 (.cons p19 .nil))) (by decide +kernel)
private theorem p701 : Nat.Prime 701 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (7, 1)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p281803 : Nat.Prime 281803 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (67, 1), (701, 1)]) (.cons p2 (.cons p3 (.cons p67 (.cons p701 .nil)))) (by decide +kernel)
private theorem p428904167 : Nat.Prime 428904167 :=
  certified_prime (a:=5) (f:=[(2, 1), (761, 1), (281803, 1)]) (.cons p2 (.cons p761 (.cons p281803 .nil))) (by decide +kernel)
private theorem row5176 : Covered 5176 5177 :=
  one (certified_pair (j:=5176) (d:=69) p428904029 p428904167 (by decide +kernel))
private theorem p429069629 : Nat.Prime 429069629 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (19, 1), (659, 2)]) (.cons p2 (.cons p13 (.cons p19 (.cons p659 .nil)))) (by decide +kernel)
private theorem p571 : Nat.Prime 571 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p214534979 : Nat.Prime 214534979 :=
  certified_prime (a:=6) (f:=[(2, 1), (7, 1), (47, 1), (571, 2)]) (.cons p2 (.cons p7 (.cons p47 (.cons p571 .nil)))) (by decide +kernel)
private theorem p429069959 : Nat.Prime 429069959 :=
  certified_prime (a:=13) (f:=[(2, 1), (214534979, 1)]) (.cons p2 (.cons p214534979 .nil)) (by decide +kernel)
private theorem row5177 : Covered 5177 5178 :=
  one (certified_pair (j:=5177) (d:=165) p429069629 p429069959 (by decide +kernel))
private theorem p457 : Nat.Prime 457 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p19 .nil))) (by decide +kernel)
private theorem p429235423 : Nat.Prime 429235423 :=
  certified_prime (a:=20) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (19, 1), (107, 1), (457, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p19 (.cons p107 (.cons p457 .nil))))))) (by decide +kernel)
private theorem p429235621 : Nat.Prime 429235621 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (11, 1), (59, 1), (73, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p59 (.cons p73 (.cons p151 .nil))))))) (by decide +kernel)
private theorem row5178 : Covered 5178 5179 :=
  one (certified_pair (j:=5178) (d:=99) p429235423 p429235621 (by decide +kernel))
private theorem p7393 : Nat.Prime 7393 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p29573 : Nat.Prime 29573 :=
  certified_prime (a:=2) (f:=[(2, 2), (7393, 1)]) (.cons p2 (.cons p7393 .nil)) (by decide +kernel)
private theorem p354877 : Nat.Prime 354877 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (29573, 1)]) (.cons p2 (.cons p3 (.cons p29573 .nil))) (by decide +kernel)
private theorem p429401171 : Nat.Prime 429401171 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (11, 2), (354877, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p354877 .nil)))) (by decide +kernel)
private theorem p57223 : Nat.Prime 57223 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (11, 1), (17, 2)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 .nil)))) (by decide +kernel)
private theorem p429401393 : Nat.Prime 429401393 :=
  certified_prime (a:=5) (f:=[(2, 4), (7, 1), (67, 1), (57223, 1)]) (.cons p2 (.cons p7 (.cons p67 (.cons p57223 .nil)))) (by decide +kernel)
private theorem row5179 : Covered 5179 5180 :=
  one (certified_pair (j:=5179) (d:=111) p429401171 p429401393 (by decide +kernel))
private theorem p429567041 : Nat.Prime 429567041 :=
  certified_prime (a:=3) (f:=[(2, 6), (5, 1), (7, 1), (37, 1), (71, 1), (73, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p37 (.cons p71 (.cons p73 .nil)))))) (by decide +kernel)
private theorem p613 : Nat.Prime 613 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p17519 : Nat.Prime 17519 :=
  certified_prime (a:=13) (f:=[(2, 1), (19, 1), (461, 1)]) (.cons p2 (.cons p19 (.cons p461 .nil))) (by decide +kernel)
private theorem p350381 : Nat.Prime 350381 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (17519, 1)]) (.cons p2 (.cons p5 (.cons p17519 .nil))) (by decide +kernel)
private theorem p429567107 : Nat.Prime 429567107 :=
  certified_prime (a:=2) (f:=[(2, 1), (613, 1), (350381, 1)]) (.cons p2 (.cons p613 (.cons p350381 .nil))) (by decide +kernel)
private theorem row5180 : Covered 5180 5181 :=
  one (certified_pair (j:=5180) (d:=33) p429567041 p429567107 (by decide +kernel))
private theorem p431 : Nat.Prime 431 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p43 .nil))) (by decide +kernel)
private theorem p863 : Nat.Prime 863 :=
  certified_prime (a:=5) (f:=[(2, 1), (431, 1)]) (.cons p2 (.cons p431 .nil)) (by decide +kernel)
private theorem p1377349 : Nat.Prime 1377349 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (19, 1), (863, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p863 .nil))))) (by decide +kernel)
private theorem p429732889 : Nat.Prime 429732889 :=
  certified_prime (a:=23) (f:=[(2, 3), (3, 1), (13, 1), (1377349, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p1377349 .nil)))) (by decide +kernel)
private theorem p691 : Nat.Prime 691 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 .nil)))) (by decide +kernel)
private theorem p71622151 : Nat.Prime 71622151 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (691, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p691 .nil)))) (by decide +kernel)
private theorem p429732907 : Nat.Prime 429732907 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (71622151, 1)]) (.cons p2 (.cons p3 (.cons p71622151 .nil))) (by decide +kernel)
private theorem row5181 : Covered 5181 5182 :=
  one (certified_pair (j:=5181) (d:=9) p429732889 p429732907 (by decide +kernel))
private theorem p6141409 : Nat.Prime 6141409 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 1), (7, 1), (13, 1), (19, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p19 (.cons p37 .nil)))))) (by decide +kernel)
private theorem p429898631 : Nat.Prime 429898631 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (7, 1), (6141409, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p6141409 .nil)))) (by decide +kernel)
private theorem p71317 : Nat.Prime 71317 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (7, 1), (283, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p283 .nil)))) (by decide +kernel)
private theorem p429898877 : Nat.Prime 429898877 :=
  certified_prime (a:=3) (f:=[(2, 2), (11, 1), (137, 1), (71317, 1)]) (.cons p2 (.cons p11 (.cons p137 (.cons p71317 .nil)))) (by decide +kernel)
private theorem row5182 : Covered 5182 5183 :=
  one (certified_pair (j:=5182) (d:=123) p429898631 p429898877 (by decide +kernel))
private theorem p97 : Nat.Prime 97 := by norm_num
private theorem p554207 : Nat.Prime 554207 :=
  certified_prime (a:=5) (f:=[(2, 1), (487, 1), (569, 1)]) (.cons p2 (.cons p487 (.cons p569 .nil))) (by decide +kernel)
private theorem p430064633 : Nat.Prime 430064633 :=
  certified_prime (a:=3) (f:=[(2, 3), (97, 1), (554207, 1)]) (.cons p2 (.cons p97 (.cons p554207 .nil))) (by decide +kernel)
private theorem p307189 : Nat.Prime 307189 :=
  certified_prime (a:=14) (f:=[(2, 2), (3, 2), (7, 1), (23, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 (.cons p53 .nil))))) (by decide +kernel)
private theorem p8601293 : Nat.Prime 8601293 :=
  certified_prime (a:=5) (f:=[(2, 2), (7, 1), (307189, 1)]) (.cons p2 (.cons p7 (.cons p307189 .nil))) (by decide +kernel)
private theorem p430064651 : Nat.Prime 430064651 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (8601293, 1)]) (.cons p2 (.cons p5 (.cons p8601293 .nil))) (by decide +kernel)
private theorem row5183 : Covered 5183 5184 :=
  one (certified_pair (j:=5183) (d:=9) p430064633 p430064651 (by decide +kernel))
private theorem p2221 : Nat.Prime 2221 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 .nil)))) (by decide +kernel)
private theorem p430229911 : Nat.Prime 430229911 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (587, 1), (2221, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p587 (.cons p2221 .nil)))))) (by decide +kernel)
private theorem p628993 : Nat.Prime 628993 :=
  certified_prime (a:=11) (f:=[(2, 8), (3, 3), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p430231213 : Nat.Prime 430231213 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (19, 1), (628993, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p628993 .nil)))) (by decide +kernel)
private theorem row5184 : Covered 5184 5185 :=
  one (certified_pair (j:=5184) (d:=651) p430229911 p430231213 (by decide +kernel))
private theorem p526157 : Nat.Prime 526157 :=
  certified_prime (a:=2) (f:=[(2, 2), (199, 1), (661, 1)]) (.cons p2 (.cons p199 (.cons p661 .nil))) (by decide +kernel)
private theorem p430396427 : Nat.Prime 430396427 :=
  certified_prime (a:=2) (f:=[(2, 1), (409, 1), (526157, 1)]) (.cons p2 (.cons p409 (.cons p526157 .nil))) (by decide +kernel)
private theorem p4993 : Nat.Prime 4993 :=
  certified_prime (a:=5) (f:=[(2, 7), (3, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p430396601 : Nat.Prime 430396601 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (431, 1), (4993, 1)]) (.cons p2 (.cons p5 (.cons p431 (.cons p4993 .nil)))) (by decide +kernel)
private theorem row5185 : Covered 5185 5186 :=
  one (certified_pair (j:=5185) (d:=87) p430396427 p430396601 (by decide +kernel))
private theorem p347 : Nat.Prime 347 :=
  certified_prime (a:=2) (f:=[(2, 1), (173, 1)]) (.cons p2 (.cons p173 .nil)) (by decide +kernel)
private theorem p907 : Nat.Prime 907 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p151 .nil))) (by decide +kernel)
private theorem p32653 : Nat.Prime 32653 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (907, 1)]) (.cons p2 (.cons p3 (.cons p907 .nil))) (by decide +kernel)
private theorem p430562459 : Nat.Prime 430562459 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (347, 1), (32653, 1)]) (.cons p2 (.cons p19 (.cons p347 (.cons p32653 .nil)))) (by decide +kernel)
private theorem p379 : Nat.Prime 379 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p6823 : Nat.Prime 6823 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (379, 1)]) (.cons p2 (.cons p3 (.cons p379 .nil))) (by decide +kernel)
private theorem p109169 : Nat.Prime 109169 :=
  certified_prime (a:=3) (f:=[(2, 4), (6823, 1)]) (.cons p2 (.cons p6823 .nil)) (by decide +kernel)
private theorem p430562537 : Nat.Prime 430562537 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (29, 1), (109169, 1)]) (.cons p2 (.cons p17 (.cons p29 (.cons p109169 .nil)))) (by decide +kernel)
private theorem row5186 : Covered 5186 5187 :=
  one (certified_pair (j:=5186) (d:=39) p430562459 p430562537 (by decide +kernel))
private theorem p39509 : Nat.Prime 39509 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (17, 1), (83, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p83 .nil)))) (by decide +kernel)
private theorem p430727119 : Nat.Prime 430727119 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (23, 1), (79, 1), (39509, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p79 (.cons p39509 .nil))))) (by decide +kernel)
private theorem p6967 : Nat.Prime 6967 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 4), (43, 1)]) (.cons p2 (.cons p3 (.cons p43 .nil))) (by decide +kernel)
private theorem p320483 : Nat.Prime 320483 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (6967, 1)]) (.cons p2 (.cons p23 (.cons p6967 .nil))) (by decide +kernel)
private theorem p640967 : Nat.Prime 640967 :=
  certified_prime (a:=5) (f:=[(2, 1), (320483, 1)]) (.cons p2 (.cons p320483 .nil)) (by decide +kernel)
private theorem p5127737 : Nat.Prime 5127737 :=
  certified_prime (a:=3) (f:=[(2, 3), (640967, 1)]) (.cons p2 (.cons p640967 .nil)) (by decide +kernel)
private theorem p430729909 : Nat.Prime 430729909 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (5127737, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p5127737 .nil)))) (by decide +kernel)
private theorem row5187 : Covered 5187 5188 :=
  one (certified_pair (j:=5187) (d:=1395) p430727119 p430729909 (by decide +kernel))
private theorem p239 : Nat.Prime 239 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p7 (.cons p17 .nil))) (by decide +kernel)
private theorem p479 : Nat.Prime 479 :=
  certified_prime (a:=13) (f:=[(2, 1), (239, 1)]) (.cons p2 (.cons p239 .nil)) (by decide +kernel)
private theorem p430894031 : Nat.Prime 430894031 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (71, 1), (181, 1), (479, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p71 (.cons p181 (.cons p479 .nil)))))) (by decide +kernel)
private theorem p3259 : Nat.Prime 3259 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (181, 1)]) (.cons p2 (.cons p3 (.cons p181 .nil))) (by decide +kernel)
private theorem p136879 : Nat.Prime 136879 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (7, 1), (3259, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p3259 .nil)))) (by decide +kernel)
private theorem p430895093 : Nat.Prime 430895093 :=
  certified_prime (a:=2) (f:=[(2, 2), (787, 1), (136879, 1)]) (.cons p2 (.cons p787 (.cons p136879 .nil))) (by decide +kernel)
private theorem row5188 : Covered 5188 5189 :=
  one (certified_pair (j:=5188) (d:=531) p430894031 p430895093 (by decide +kernel))
private theorem p4973 : Nat.Prime 4973 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (113, 1)]) (.cons p2 (.cons p11 (.cons p113 .nil))) (by decide +kernel)
private theorem p21552983 : Nat.Prime 21552983 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (197, 1), (4973, 1)]) (.cons p2 (.cons p11 (.cons p197 (.cons p4973 .nil)))) (by decide +kernel)
private theorem p431059661 : Nat.Prime 431059661 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (21552983, 1)]) (.cons p2 (.cons p5 (.cons p21552983 .nil))) (by decide +kernel)
private theorem p99829 : Nat.Prime 99829 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (47, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p59 .nil)))) (by decide +kernel)
private theorem p431061623 : Nat.Prime 431061623 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (127, 1), (99829, 1)]) (.cons p2 (.cons p17 (.cons p127 (.cons p99829 .nil)))) (by decide +kernel)
private theorem row5189 : Covered 5189 5190 :=
  one (certified_pair (j:=5189) (d:=981) p431059661 p431061623 (by decide +kernel))
private theorem p104161 : Nat.Prime 104161 :=
  certified_prime (a:=19) (f:=[(2, 5), (3, 1), (5, 1), (7, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p31 .nil))))) (by decide +kernel)
private theorem p431226541 : Nat.Prime 431226541 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (23, 1), (104161, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p104161 .nil))))) (by decide +kernel)
private theorem p821 : Nat.Prime 821 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (41, 1)]) (.cons p2 (.cons p5 (.cons p41 .nil))) (by decide +kernel)
private theorem p1459 : Nat.Prime 1459 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 6)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p87541 : Nat.Prime 87541 :=
  certified_prime (a:=18) (f:=[(2, 2), (3, 1), (5, 1), (1459, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1459 .nil)))) (by decide +kernel)
private theorem p431226967 : Nat.Prime 431226967 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (821, 1), (87541, 1)]) (.cons p2 (.cons p3 (.cons p821 (.cons p87541 .nil)))) (by decide +kernel)
private theorem row5190 : Covered 5190 5191 :=
  one (certified_pair (j:=5190) (d:=213) p431226541 p431226967 (by decide +kernel))
private theorem p431392817 : Nat.Prime 431392817 :=
  certified_prime (a:=3) (f:=[(2, 4), (17, 1), (41, 1), (101, 1), (383, 1)]) (.cons p2 (.cons p17 (.cons p41 (.cons p101 (.cons p383 .nil))))) (by decide +kernel)
private theorem p1913 : Nat.Prime 1913 :=
  certified_prime (a:=3) (f:=[(2, 3), (239, 1)]) (.cons p2 (.cons p239 .nil)) (by decide +kernel)
private theorem p2399 : Nat.Prime 2399 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 1), (109, 1)]) (.cons p2 (.cons p11 (.cons p109 .nil))) (by decide +kernel)
private theorem p431392979 : Nat.Prime 431392979 :=
  certified_prime (a:=2) (f:=[(2, 1), (47, 1), (1913, 1), (2399, 1)]) (.cons p2 (.cons p47 (.cons p1913 (.cons p2399 .nil)))) (by decide +kernel)
private theorem row5191 : Covered 5191 5192 :=
  one (certified_pair (j:=5191) (d:=81) p431392817 p431392979 (by decide +kernel))
private theorem p1523 : Nat.Prime 1523 :=
  certified_prime (a:=2) (f:=[(2, 1), (761, 1)]) (.cons p2 (.cons p761 .nil)) (by decide +kernel)
private theorem p268049 : Nat.Prime 268049 :=
  certified_prime (a:=3) (f:=[(2, 4), (11, 1), (1523, 1)]) (.cons p2 (.cons p11 (.cons p1523 .nil))) (by decide +kernel)
private theorem p431558891 : Nat.Prime 431558891 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (23, 1), (268049, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p23 (.cons p268049 .nil))))) (by decide +kernel)
private theorem p389 : Nat.Prime 389 :=
  certified_prime (a:=2) (f:=[(2, 2), (97, 1)]) (.cons p2 (.cons p97 .nil)) (by decide +kernel)
private theorem p42013 : Nat.Prime 42013 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 3), (389, 1)]) (.cons p2 (.cons p3 (.cons p389 .nil))) (by decide +kernel)
private theorem p252079 : Nat.Prime 252079 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (42013, 1)]) (.cons p2 (.cons p3 (.cons p42013 .nil))) (by decide +kernel)
private theorem p53944907 : Nat.Prime 53944907 :=
  certified_prime (a:=2) (f:=[(2, 1), (107, 1), (252079, 1)]) (.cons p2 (.cons p107 (.cons p252079 .nil))) (by decide +kernel)
private theorem p431559257 : Nat.Prime 431559257 :=
  certified_prime (a:=3) (f:=[(2, 3), (53944907, 1)]) (.cons p2 (.cons p53944907 .nil)) (by decide +kernel)
private theorem row5192 : Covered 5192 5193 :=
  one (certified_pair (j:=5192) (d:=183) p431558891 p431559257 (by decide +kernel))
private theorem p3083 : Nat.Prime 3083 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (67, 1)]) (.cons p2 (.cons p23 (.cons p67 .nil))) (by decide +kernel)
private theorem p1667 : Nat.Prime 1667 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (17, 1)]) (.cons p2 (.cons p7 (.cons p17 .nil))) (by decide +kernel)
private theorem p23339 : Nat.Prime 23339 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (1667, 1)]) (.cons p2 (.cons p7 (.cons p1667 .nil))) (by decide +kernel)
private theorem p431724823 : Nat.Prime 431724823 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (3083, 1), (23339, 1)]) (.cons p2 (.cons p3 (.cons p3083 (.cons p23339 .nil)))) (by decide +kernel)
private theorem p16811 : Nat.Prime 16811 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (41, 2)]) (.cons p2 (.cons p5 (.cons p41 .nil))) (by decide +kernel)
private theorem p33623 : Nat.Prime 33623 :=
  certified_prime (a:=5) (f:=[(2, 1), (16811, 1)]) (.cons p2 (.cons p16811 .nil)) (by decide +kernel)
private theorem p67247 : Nat.Prime 67247 :=
  certified_prime (a:=5) (f:=[(2, 1), (33623, 1)]) (.cons p2 (.cons p33623 .nil)) (by decide +kernel)
private theorem p431725741 : Nat.Prime 431725741 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (107, 1), (67247, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p107 (.cons p67247 .nil))))) (by decide +kernel)
private theorem row5193 : Covered 5193 5194 :=
  one (certified_pair (j:=5193) (d:=459) p431724823 p431725741 (by decide +kernel))
private theorem p2753 : Nat.Prime 2753 :=
  certified_prime (a:=3) (f:=[(2, 6), (43, 1)]) (.cons p2 (.cons p43 .nil)) (by decide +kernel)
private theorem p1459091 : Nat.Prime 1459091 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (53, 1), (2753, 1)]) (.cons p2 (.cons p5 (.cons p53 (.cons p2753 .nil)))) (by decide +kernel)
private theorem p431890937 : Nat.Prime 431890937 :=
  certified_prime (a:=3) (f:=[(2, 3), (37, 1), (1459091, 1)]) (.cons p2 (.cons p37 (.cons p1459091 .nil))) (by decide +kernel)
private theorem p773 : Nat.Prime 773 :=
  certified_prime (a:=2) (f:=[(2, 2), (193, 1)]) (.cons p2 (.cons p193 .nil)) (by decide +kernel)
private theorem p16433 : Nat.Prime 16433 :=
  certified_prime (a:=3) (f:=[(2, 4), (13, 1), (79, 1)]) (.cons p2 (.cons p13 (.cons p79 .nil))) (by decide +kernel)
private theorem p431892107 : Nat.Prime 431892107 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (773, 1), (16433, 1)]) (.cons p2 (.cons p17 (.cons p773 (.cons p16433 .nil)))) (by decide +kernel)
private theorem row5194 : Covered 5194 5195 :=
  one (certified_pair (j:=5194) (d:=585) p431890937 p431892107 (by decide +kernel))
private theorem p257177 : Nat.Prime 257177 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (31, 1), (61, 1)]) (.cons p2 (.cons p17 (.cons p31 (.cons p61 .nil)))) (by decide +kernel)
private theorem p1543063 : Nat.Prime 1543063 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (257177, 1)]) (.cons p2 (.cons p3 (.cons p257177 .nil))) (by decide +kernel)
private theorem p432057641 : Nat.Prime 432057641 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (7, 1), (1543063, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p1543063 .nil)))) (by decide +kernel)
private theorem p2959301 : Nat.Prime 2959301 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (101, 1), (293, 1)]) (.cons p2 (.cons p5 (.cons p101 (.cons p293 .nil)))) (by decide +kernel)
private theorem p432057947 : Nat.Prime 432057947 :=
  certified_prime (a:=2) (f:=[(2, 1), (73, 1), (2959301, 1)]) (.cons p2 (.cons p73 (.cons p2959301 .nil))) (by decide +kernel)
private theorem row5195 : Covered 5195 5196 :=
  one (certified_pair (j:=5195) (d:=153) p432057641 p432057947 (by decide +kernel))
private theorem p1412497 : Nat.Prime 1412497 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (17, 1), (577, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p577 .nil)))) (by decide +kernel)
private theorem p432224083 : Nat.Prime 432224083 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (17, 1), (1412497, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p1412497 .nil)))) (by decide +kernel)
private theorem p433 : Nat.Prime 433 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 3)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p1733 : Nat.Prime 1733 :=
  certified_prime (a:=2) (f:=[(2, 2), (433, 1)]) (.cons p2 (.cons p433 .nil)) (by decide +kernel)
private theorem p9004669 : Nat.Prime 9004669 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (433, 1), (1733, 1)]) (.cons p2 (.cons p3 (.cons p433 (.cons p1733 .nil)))) (by decide +kernel)
private theorem p432224113 : Nat.Prime 432224113 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (9004669, 1)]) (.cons p2 (.cons p3 (.cons p9004669 .nil))) (by decide +kernel)
private theorem row5196 : Covered 5196 5197 :=
  one (certified_pair (j:=5196) (d:=15) p432224083 p432224113 (by decide +kernel))
private theorem p167 : Nat.Prime 167 :=
  certified_prime (a:=5) (f:=[(2, 1), (83, 1)]) (.cons p2 (.cons p83 .nil)) (by decide +kernel)
private theorem p8867 : Nat.Prime 8867 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (13, 1), (31, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p31 .nil)))) (by decide +kernel)
private theorem p432390389 : Nat.Prime 432390389 :=
  certified_prime (a:=2) (f:=[(2, 2), (73, 1), (167, 1), (8867, 1)]) (.cons p2 (.cons p73 (.cons p167 (.cons p8867 .nil)))) (by decide +kernel)
private theorem p42533 : Nat.Prime 42533 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 3), (31, 1)]) (.cons p2 (.cons p7 (.cons p31 .nil))) (by decide +kernel)
private theorem p432390479 : Nat.Prime 432390479 :=
  certified_prime (a:=11) (f:=[(2, 1), (13, 1), (17, 1), (23, 1), (42533, 1)]) (.cons p2 (.cons p13 (.cons p17 (.cons p23 (.cons p42533 .nil))))) (by decide +kernel)
private theorem row5197 : Covered 5197 5198 :=
  one (certified_pair (j:=5197) (d:=45) p432390389 p432390479 (by decide +kernel))
private theorem p439 : Nat.Prime 439 :=
  certified_prime (a:=15) (f:=[(2, 1), (3, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p73 .nil))) (by decide +kernel)
private theorem p54437 : Nat.Prime 54437 :=
  certified_prime (a:=2) (f:=[(2, 2), (31, 1), (439, 1)]) (.cons p2 (.cons p31 (.cons p439 .nil))) (by decide +kernel)
private theorem p432556403 : Nat.Prime 432556403 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (137, 1), (54437, 1)]) (.cons p2 (.cons p29 (.cons p137 (.cons p54437 .nil)))) (by decide +kernel)
private theorem p619 : Nat.Prime 619 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p103 .nil))) (by decide +kernel)
private theorem p1747 : Nat.Prime 1747 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (97, 1)]) (.cons p2 (.cons p3 (.cons p97 .nil))) (by decide +kernel)
private theorem p432557201 : Nat.Prime 432557201 :=
  certified_prime (a:=7) (f:=[(2, 4), (5, 2), (619, 1), (1747, 1)]) (.cons p2 (.cons p5 (.cons p619 (.cons p1747 .nil)))) (by decide +kernel)
private theorem row5198 : Covered 5198 5199 :=
  one (certified_pair (j:=5198) (d:=399) p432556403 p432557201 (by decide +kernel))
private theorem p101009 : Nat.Prime 101009 :=
  certified_prime (a:=3) (f:=[(2, 4), (59, 1), (107, 1)]) (.cons p2 (.cons p59 (.cons p107 .nil))) (by decide +kernel)
private theorem p432722557 : Nat.Prime 432722557 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (7, 1), (17, 1), (101009, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p101009 .nil))))) (by decide +kernel)
private theorem p72120641 : Nat.Prime 72120641 :=
  certified_prime (a:=3) (f:=[(2, 6), (5, 1), (23, 1), (41, 1), (239, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p41 (.cons p239 .nil))))) (by decide +kernel)
private theorem p432723847 : Nat.Prime 432723847 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (72120641, 1)]) (.cons p2 (.cons p3 (.cons p72120641 .nil))) (by decide +kernel)
private theorem row5199 : Covered 5199 5200 :=
  one (certified_pair (j:=5199) (d:=645) p432722557 p432723847 (by decide +kernel))
private theorem p4229 : Nat.Prime 4229 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (151, 1)]) (.cons p2 (.cons p7 (.cons p151 .nil))) (by decide +kernel)
private theorem p432888899 : Nat.Prime 432888899 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (31, 1), (127, 1), (4229, 1)]) (.cons p2 (.cons p13 (.cons p31 (.cons p127 (.cons p4229 .nil))))) (by decide +kernel)
private theorem p7549 : Nat.Prime 7549 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (17, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p37 .nil)))) (by decide +kernel)
private theorem p845489 : Nat.Prime 845489 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (7549, 1)]) (.cons p2 (.cons p7 (.cons p7549 .nil))) (by decide +kernel)
private theorem p432890369 : Nat.Prime 432890369 :=
  certified_prime (a:=3) (f:=[(2, 9), (845489, 1)]) (.cons p2 (.cons p845489 .nil)) (by decide +kernel)
private theorem row5200 : Covered 5200 5201 :=
  one (certified_pair (j:=5200) (d:=735) p432888899 p432890369 (by decide +kernel))
private theorem p823 : Nat.Prime 823 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p137 .nil))) (by decide +kernel)
private theorem p32887 : Nat.Prime 32887 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (7, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 .nil)))) (by decide +kernel)
private theorem p433056017 : Nat.Prime 433056017 :=
  certified_prime (a:=3) (f:=[(2, 4), (823, 1), (32887, 1)]) (.cons p2 (.cons p823 (.cons p32887 .nil))) (by decide +kernel)
private theorem p14771 : Nat.Prime 14771 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (211, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p211 .nil)))) (by decide +kernel)
private theorem p433056179 : Nat.Prime 433056179 :=
  certified_prime (a:=2) (f:=[(2, 1), (107, 1), (137, 1), (14771, 1)]) (.cons p2 (.cons p107 (.cons p137 (.cons p14771 .nil)))) (by decide +kernel)
private theorem row5201 : Covered 5201 5202 :=
  one (certified_pair (j:=5201) (d:=81) p433056017 p433056179 (by decide +kernel))
private theorem p62191 : Nat.Prime 62191 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (691, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p691 .nil)))) (by decide +kernel)
private theorem p433222507 : Nat.Prime 433222507 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (43, 1), (62191, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p62191 .nil)))) (by decide +kernel)
private theorem p3011 : Nat.Prime 3011 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p43 .nil)))) (by decide +kernel)
private theorem p433222681 : Nat.Prime 433222681 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 1), (11, 1), (109, 1), (3011, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p109 (.cons p3011 .nil)))))) (by decide +kernel)
private theorem row5202 : Covered 5202 5203 :=
  one (certified_pair (j:=5202) (d:=87) p433222507 p433222681 (by decide +kernel))
private theorem p55849 : Nat.Prime 55849 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 1), (13, 1), (179, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p179 .nil)))) (by decide +kernel)
private theorem p558491 : Nat.Prime 558491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (55849, 1)]) (.cons p2 (.cons p5 (.cons p55849 .nil))) (by decide +kernel)
private theorem p433389017 : Nat.Prime 433389017 :=
  certified_prime (a:=3) (f:=[(2, 3), (97, 1), (558491, 1)]) (.cons p2 (.cons p97 (.cons p558491 .nil))) (by decide +kernel)
private theorem p2699 : Nat.Prime 2699 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (71, 1)]) (.cons p2 (.cons p19 (.cons p71 .nil))) (by decide +kernel)
private theorem p13381 : Nat.Prime 13381 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (223, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p223 .nil)))) (by decide +kernel)
private theorem p80287 : Nat.Prime 80287 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13381, 1)]) (.cons p2 (.cons p3 (.cons p13381 .nil))) (by decide +kernel)
private theorem p433389227 : Nat.Prime 433389227 :=
  certified_prime (a:=2) (f:=[(2, 1), (2699, 1), (80287, 1)]) (.cons p2 (.cons p2699 (.cons p80287 .nil))) (by decide +kernel)
private theorem row5203 : Covered 5203 5204 :=
  one (certified_pair (j:=5203) (d:=105) p433389017 p433389227 (by decide +kernel))
private theorem p2791 : Nat.Prime 2791 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 .nil)))) (by decide +kernel)
private theorem p251191 : Nat.Prime 251191 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (2791, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2791 .nil)))) (by decide +kernel)
private theorem p433555667 : Nat.Prime 433555667 :=
  certified_prime (a:=2) (f:=[(2, 1), (863, 1), (251191, 1)]) (.cons p2 (.cons p863 (.cons p251191 .nil))) (by decide +kernel)
private theorem p1399 : Nat.Prime 1399 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 1), (233, 1)]) (.cons p2 (.cons p3 (.cons p233 .nil))) (by decide +kernel)
private theorem p2767 : Nat.Prime 2767 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (461, 1)]) (.cons p2 (.cons p3 (.cons p461 .nil))) (by decide +kernel)
private theorem p433555697 : Nat.Prime 433555697 :=
  certified_prime (a:=5) (f:=[(2, 4), (7, 1), (1399, 1), (2767, 1)]) (.cons p2 (.cons p7 (.cons p1399 (.cons p2767 .nil)))) (by decide +kernel)
private theorem row5204 : Covered 5204 5205 :=
  one (certified_pair (j:=5204) (d:=15) p433555667 p433555697 (by decide +kernel))
private theorem p3583 : Nat.Prime 3583 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (199, 1)]) (.cons p2 (.cons p3 (.cons p199 .nil))) (by decide +kernel)
private theorem p433722151 : Nat.Prime 433722151 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (5, 2), (269, 1), (3583, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p269 (.cons p3583 .nil))))) (by decide +kernel)
private theorem p971 : Nat.Prime 971 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (97, 1)]) (.cons p2 (.cons p5 (.cons p97 .nil))) (by decide +kernel)
private theorem p251 : Nat.Prime 251 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 3)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p503 : Nat.Prime 503 :=
  certified_prime (a:=5) (f:=[(2, 1), (251, 1)]) (.cons p2 (.cons p251 .nil)) (by decide +kernel)
private theorem p37223 : Nat.Prime 37223 :=
  certified_prime (a:=5) (f:=[(2, 1), (37, 1), (503, 1)]) (.cons p2 (.cons p37 (.cons p503 .nil))) (by decide +kernel)
private theorem p433722397 : Nat.Prime 433722397 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (971, 1), (37223, 1)]) (.cons p2 (.cons p3 (.cons p971 (.cons p37223 .nil)))) (by decide +kernel)
private theorem row5205 : Covered 5205 5206 :=
  one (certified_pair (j:=5205) (d:=123) p433722151 p433722397 (by decide +kernel))
private theorem p227 : Nat.Prime 227 :=
  certified_prime (a:=2) (f:=[(2, 1), (113, 1)]) (.cons p2 (.cons p113 .nil)) (by decide +kernel)
private theorem p43441 : Nat.Prime 43441 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (5, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p181 .nil)))) (by decide +kernel)
private theorem p433888709 : Nat.Prime 433888709 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (227, 1), (43441, 1)]) (.cons p2 (.cons p11 (.cons p227 (.cons p43441 .nil)))) (by decide +kernel)
private theorem p4027 : Nat.Prime 4027 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p61 .nil)))) (by decide +kernel)
private theorem p112757 : Nat.Prime 112757 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (4027, 1)]) (.cons p2 (.cons p7 (.cons p4027 .nil))) (by decide +kernel)
private theorem p2931683 : Nat.Prime 2931683 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (112757, 1)]) (.cons p2 (.cons p13 (.cons p112757 .nil))) (by decide +kernel)
private theorem p216944543 : Nat.Prime 216944543 :=
  certified_prime (a:=5) (f:=[(2, 1), (37, 1), (2931683, 1)]) (.cons p2 (.cons p37 (.cons p2931683 .nil))) (by decide +kernel)
private theorem p433889087 : Nat.Prime 433889087 :=
  certified_prime (a:=5) (f:=[(2, 1), (216944543, 1)]) (.cons p2 (.cons p216944543 .nil)) (by decide +kernel)
private theorem row5206 : Covered 5206 5207 :=
  one (certified_pair (j:=5206) (d:=189) p433888709 p433889087 (by decide +kernel))
private theorem p257 : Nat.Prime 257 :=
  certified_prime (a:=3) (f:=[(2, 8)]) (.cons p2 .nil) (by decide +kernel)
private theorem p1231 : Nat.Prime 1231 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 .nil)))) (by decide +kernel)
private theorem p31003967 : Nat.Prime 31003967 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 2), (257, 1), (1231, 1)]) (.cons p2 (.cons p7 (.cons p257 (.cons p1231 .nil)))) (by decide +kernel)
private theorem p434055539 : Nat.Prime 434055539 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (31003967, 1)]) (.cons p2 (.cons p7 (.cons p31003967 .nil))) (by decide +kernel)
private theorem p5209 : Nat.Prime 5209 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 1), (7, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 .nil)))) (by decide +kernel)
private theorem p27128473 : Nat.Prime 27128473 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (7, 1), (31, 1), (5209, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 (.cons p5209 .nil))))) (by decide +kernel)
private theorem p434055569 : Nat.Prime 434055569 :=
  certified_prime (a:=3) (f:=[(2, 4), (27128473, 1)]) (.cons p2 (.cons p27128473 .nil)) (by decide +kernel)
private theorem row5207 : Covered 5207 5208 :=
  one (certified_pair (j:=5207) (d:=15) p434055539 p434055569 (by decide +kernel))
private theorem p1644781 : Nat.Prime 1644781 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (79, 1), (347, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p79 (.cons p347 .nil))))) (by decide +kernel)
private theorem p36185183 : Nat.Prime 36185183 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (1644781, 1)]) (.cons p2 (.cons p11 (.cons p1644781 .nil))) (by decide +kernel)
private theorem p434222197 : Nat.Prime 434222197 :=
  certified_prime (a:=11) (f:=[(2, 2), (3, 1), (36185183, 1)]) (.cons p2 (.cons p3 (.cons p36185183 .nil))) (by decide +kernel)
private theorem p1206173 : Nat.Prime 1206173 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (79, 1), (347, 1)]) (.cons p2 (.cons p11 (.cons p79 (.cons p347 .nil)))) (by decide +kernel)
private theorem p72370381 : Nat.Prime 72370381 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (1206173, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1206173 .nil)))) (by decide +kernel)
private theorem p434222287 : Nat.Prime 434222287 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (72370381, 1)]) (.cons p2 (.cons p3 (.cons p72370381 .nil))) (by decide +kernel)
private theorem row5208 : Covered 5208 5209 :=
  one (certified_pair (j:=5208) (d:=45) p434222197 p434222287 (by decide +kernel))
private theorem p1049 : Nat.Prime 1049 :=
  certified_prime (a:=3) (f:=[(2, 3), (131, 1)]) (.cons p2 (.cons p131 .nil)) (by decide +kernel)
private theorem p6679 : Nat.Prime 6679 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (7, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p53 .nil)))) (by decide +kernel)
private theorem p434388803 : Nat.Prime 434388803 :=
  certified_prime (a:=2) (f:=[(2, 1), (31, 1), (1049, 1), (6679, 1)]) (.cons p2 (.cons p31 (.cons p1049 (.cons p6679 .nil)))) (by decide +kernel)
private theorem p30851 : Nat.Prime 30851 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (617, 1)]) (.cons p2 (.cons p5 (.cons p617 .nil))) (by decide +kernel)
private theorem p61703 : Nat.Prime 61703 :=
  certified_prime (a:=5) (f:=[(2, 1), (30851, 1)]) (.cons p2 (.cons p30851 .nil)) (by decide +kernel)
private theorem p434389121 : Nat.Prime 434389121 :=
  certified_prime (a:=3) (f:=[(2, 7), (5, 1), (11, 1), (61703, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p61703 .nil)))) (by decide +kernel)
private theorem row5209 : Covered 5209 5210 :=
  one (certified_pair (j:=5209) (d:=159) p434388803 p434389121 (by decide +kernel))
private theorem p401 : Nat.Prime 401 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 2)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p10427 : Nat.Prime 10427 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (401, 1)]) (.cons p2 (.cons p13 (.cons p401 .nil))) (by decide +kernel)
private theorem p9446863 : Nat.Prime 9446863 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (151, 1), (10427, 1)]) (.cons p2 (.cons p3 (.cons p151 (.cons p10427 .nil)))) (by decide +kernel)
private theorem p434555699 : Nat.Prime 434555699 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (9446863, 1)]) (.cons p2 (.cons p23 (.cons p9446863 .nil))) (by decide +kernel)
private theorem p1303 : Nat.Prime 1303 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (7, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 .nil)))) (by decide +kernel)
private theorem p27159733 : Nat.Prime 27159733 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (193, 1), (1303, 1)]) (.cons p2 (.cons p3 (.cons p193 (.cons p1303 .nil)))) (by decide +kernel)
private theorem p434555729 : Nat.Prime 434555729 :=
  certified_prime (a:=3) (f:=[(2, 4), (27159733, 1)]) (.cons p2 (.cons p27159733 .nil)) (by decide +kernel)
private theorem row5210 : Covered 5210 5211 :=
  one (certified_pair (j:=5210) (d:=15) p434555699 p434555729 (by decide +kernel))
private theorem p1725089 : Nat.Prime 1725089 :=
  certified_prime (a:=3) (f:=[(2, 5), (31, 1), (37, 1), (47, 1)]) (.cons p2 (.cons p31 (.cons p37 (.cons p47 .nil)))) (by decide +kernel)
private theorem p434722429 : Nat.Prime 434722429 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (7, 1), (1725089, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1725089 .nil)))) (by decide +kernel)
private theorem p113209 : Nat.Prime 113209 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (53, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p89 .nil)))) (by decide +kernel)
private theorem p72453761 : Nat.Prime 72453761 :=
  certified_prime (a:=3) (f:=[(2, 7), (5, 1), (113209, 1)]) (.cons p2 (.cons p5 (.cons p113209 .nil))) (by decide +kernel)
private theorem p434722567 : Nat.Prime 434722567 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (72453761, 1)]) (.cons p2 (.cons p3 (.cons p72453761 .nil))) (by decide +kernel)
private theorem row5211 : Covered 5211 5212 :=
  one (certified_pair (j:=5211) (d:=69) p434722429 p434722567 (by decide +kernel))
private theorem p856081 : Nat.Prime 856081 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 2), (5, 1), (29, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p41 .nil))))) (by decide +kernel)
private theorem p434889149 : Nat.Prime 434889149 :=
  certified_prime (a:=2) (f:=[(2, 2), (127, 1), (856081, 1)]) (.cons p2 (.cons p127 (.cons p856081 .nil))) (by decide +kernel)
private theorem p499 : Nat.Prime 499 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p83 .nil))) (by decide +kernel)
private theorem p25633 : Nat.Prime 25633 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 2), (89, 1)]) (.cons p2 (.cons p3 (.cons p89 .nil))) (by decide +kernel)
private theorem p434889479 : Nat.Prime 434889479 :=
  certified_prime (a:=13) (f:=[(2, 1), (17, 1), (499, 1), (25633, 1)]) (.cons p2 (.cons p17 (.cons p499 (.cons p25633 .nil)))) (by decide +kernel)
private theorem row5212 : Covered 5212 5213 :=
  one (certified_pair (j:=5212) (d:=165) p434889149 p434889479 (by decide +kernel))
private theorem p1875241 : Nat.Prime 1875241 :=
  certified_prime (a:=23) (f:=[(2, 3), (3, 2), (5, 1), (5209, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p5209 .nil)))) (by decide +kernel)
private theorem p435055913 : Nat.Prime 435055913 :=
  certified_prime (a:=3) (f:=[(2, 3), (29, 1), (1875241, 1)]) (.cons p2 (.cons p29 (.cons p1875241 .nil))) (by decide +kernel)
private theorem p1831 : Nat.Prime 1831 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p61 .nil)))) (by decide +kernel)
private theorem p40283 : Nat.Prime 40283 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (1831, 1)]) (.cons p2 (.cons p11 (.cons p1831 .nil))) (by decide +kernel)
private theorem p43505641 : Nat.Prime 43505641 :=
  certified_prime (a:=29) (f:=[(2, 3), (3, 3), (5, 1), (40283, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p40283 .nil)))) (by decide +kernel)
private theorem p435056411 : Nat.Prime 435056411 :=
  certified_prime (a:=10) (f:=[(2, 1), (5, 1), (43505641, 1)]) (.cons p2 (.cons p5 (.cons p43505641 .nil))) (by decide +kernel)
private theorem row5213 : Covered 5213 5214 :=
  one (certified_pair (j:=5213) (d:=249) p435055913 p435056411 (by decide +kernel))
private theorem p21347 : Nat.Prime 21347 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (821, 1)]) (.cons p2 (.cons p13 (.cons p821 .nil))) (by decide +kernel)
private theorem p435222637 : Nat.Prime 435222637 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1699, 1), (21347, 1)]) (.cons p2 (.cons p3 (.cons p1699 (.cons p21347 .nil)))) (by decide +kernel)
private theorem p435223447 : Nat.Prime 435223447 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (31, 2), (41, 1), (263, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 (.cons p41 (.cons p263 .nil)))))) (by decide +kernel)
private theorem row5214 : Covered 5214 5215 :=
  one (certified_pair (j:=5214) (d:=405) p435222637 p435223447 (by decide +kernel))
private theorem p683 : Nat.Prime 683 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (31, 1)]) (.cons p2 (.cons p11 (.cons p31 .nil))) (by decide +kernel)
private theorem p1367 : Nat.Prime 1367 :=
  certified_prime (a:=5) (f:=[(2, 1), (683, 1)]) (.cons p2 (.cons p683 .nil)) (by decide +kernel)
private theorem p435389501 : Nat.Prime 435389501 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 3), (7, 2), (13, 1), (1367, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p1367 .nil))))) (by decide +kernel)
private theorem p69931 : Nat.Prime 69931 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (5, 1), (7, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p37 .nil))))) (by decide +kernel)
private theorem p435390407 : Nat.Prime 435390407 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (283, 1), (69931, 1)]) (.cons p2 (.cons p11 (.cons p283 (.cons p69931 .nil)))) (by decide +kernel)
private theorem row5215 : Covered 5215 5216 :=
  one (certified_pair (j:=5215) (d:=453) p435389501 p435390407 (by decide +kernel))
private theorem p4649 : Nat.Prime 4649 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (83, 1)]) (.cons p2 (.cons p7 (.cons p83 .nil))) (by decide +kernel)
private theorem p455603 : Nat.Prime 455603 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (4649, 1)]) (.cons p2 (.cons p7 (.cons p4649 .nil))) (by decide +kernel)
private theorem p435556469 : Nat.Prime 435556469 :=
  certified_prime (a:=2) (f:=[(2, 2), (239, 1), (455603, 1)]) (.cons p2 (.cons p239 (.cons p455603 .nil))) (by decide +kernel)
private theorem p2687 : Nat.Prime 2687 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (79, 1)]) (.cons p2 (.cons p17 (.cons p79 .nil))) (by decide +kernel)
private theorem p307 : Nat.Prime 307 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p81049 : Nat.Prime 81049 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (11, 1), (307, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p307 .nil)))) (by decide +kernel)
private theorem p435557327 : Nat.Prime 435557327 :=
  certified_prime (a:=5) (f:=[(2, 1), (2687, 1), (81049, 1)]) (.cons p2 (.cons p2687 (.cons p81049 .nil))) (by decide +kernel)
private theorem row5216 : Covered 5216 5217 :=
  one (certified_pair (j:=5216) (d:=429) p435556469 p435557327 (by decide +kernel))
private theorem p166561 : Nat.Prime 166561 :=
  certified_prime (a:=14) (f:=[(2, 5), (3, 1), (5, 1), (347, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p347 .nil)))) (by decide +kernel)
private theorem p435723577 : Nat.Prime 435723577 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (109, 1), (166561, 1)]) (.cons p2 (.cons p3 (.cons p109 (.cons p166561 .nil)))) (by decide +kernel)
private theorem p947 : Nat.Prime 947 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (43, 1)]) (.cons p2 (.cons p11 (.cons p43 .nil))) (by decide +kernel)
private theorem p435724171 : Nat.Prime 435724171 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 1), (5, 1), (7, 2), (313, 1), (947, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p313 (.cons p947 .nil)))))) (by decide +kernel)
private theorem row5217 : Covered 5217 5218 :=
  one (certified_pair (j:=5217) (d:=297) p435723577 p435724171 (by decide +kernel))
private theorem p19973 : Nat.Prime 19973 :=
  certified_prime (a:=2) (f:=[(2, 2), (4993, 1)]) (.cons p2 (.cons p4993 .nil)) (by decide +kernel)
private theorem p435890753 : Nat.Prime 435890753 :=
  certified_prime (a:=3) (f:=[(2, 6), (11, 1), (31, 1), (19973, 1)]) (.cons p2 (.cons p11 (.cons p31 (.cons p19973 .nil)))) (by decide +kernel)
private theorem p1531 : Nat.Prime 1531 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p435891011 : Nat.Prime 435891011 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (71, 1), (401, 1), (1531, 1)]) (.cons p2 (.cons p5 (.cons p71 (.cons p401 (.cons p1531 .nil))))) (by decide +kernel)
private theorem row5218 : Covered 5218 5219 :=
  one (certified_pair (j:=5218) (d:=129) p435890753 p435891011 (by decide +kernel))
private theorem p6229393 : Nat.Prime 6229393 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (13, 1), (67, 1), (149, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p67 (.cons p149 .nil))))) (by decide +kernel)
private theorem p436057511 : Nat.Prime 436057511 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (6229393, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p6229393 .nil)))) (by decide +kernel)
private theorem p109014583 : Nat.Prime 109014583 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (103, 1), (419, 1), (421, 1)]) (.cons p2 (.cons p3 (.cons p103 (.cons p419 (.cons p421 .nil))))) (by decide +kernel)
private theorem p436058333 : Nat.Prime 436058333 :=
  certified_prime (a:=2) (f:=[(2, 2), (109014583, 1)]) (.cons p2 (.cons p109014583 .nil)) (by decide +kernel)
private theorem row5219 : Covered 5219 5220 :=
  one (certified_pair (j:=5219) (d:=411) p436057511 p436058333 (by decide +kernel))
private theorem p550789 : Nat.Prime 550789 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (79, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p79 (.cons p83 .nil))))) (by decide +kernel)
private theorem p436224889 : Nat.Prime 436224889 :=
  certified_prime (a:=37) (f:=[(2, 3), (3, 2), (11, 1), (550789, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p550789 .nil)))) (by decide +kernel)
private theorem p437977 : Nat.Prime 437977 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 2), (7, 1), (11, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p79 .nil))))) (by decide +kernel)
private theorem p72704183 : Nat.Prime 72704183 :=
  certified_prime (a:=5) (f:=[(2, 1), (83, 1), (437977, 1)]) (.cons p2 (.cons p83 (.cons p437977 .nil))) (by decide +kernel)
private theorem p436225099 : Nat.Prime 436225099 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (72704183, 1)]) (.cons p2 (.cons p3 (.cons p72704183 .nil))) (by decide +kernel)
private theorem row5220 : Covered 5220 5221 :=
  one (certified_pair (j:=5220) (d:=105) p436224889 p436225099 (by decide +kernel))
private theorem p21683 : Nat.Prime 21683 :=
  certified_prime (a:=2) (f:=[(2, 1), (37, 1), (293, 1)]) (.cons p2 (.cons p37 (.cons p293 .nil))) (by decide +kernel)
private theorem p436392059 : Nat.Prime 436392059 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (347, 1), (21683, 1)]) (.cons p2 (.cons p29 (.cons p347 (.cons p21683 .nil)))) (by decide +kernel)
private theorem p827 : Nat.Prime 827 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (59, 1)]) (.cons p2 (.cons p7 (.cons p59 .nil))) (by decide +kernel)
private theorem p562361 : Nat.Prime 562361 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (17, 1), (827, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p827 .nil)))) (by decide +kernel)
private theorem p436392137 : Nat.Prime 436392137 :=
  certified_prime (a:=3) (f:=[(2, 3), (97, 1), (562361, 1)]) (.cons p2 (.cons p97 (.cons p562361 .nil))) (by decide +kernel)
private theorem row5221 : Covered 5221 5222 :=
  one (certified_pair (j:=5221) (d:=39) p436392059 p436392137 (by decide +kernel))
private theorem p6551 : Nat.Prime 6551 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 2), (131, 1)]) (.cons p2 (.cons p5 (.cons p131 .nil))) (by decide +kernel)
private theorem p917141 : Nat.Prime 917141 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (6551, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p6551 .nil)))) (by decide +kernel)
private theorem p436559117 : Nat.Prime 436559117 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (17, 1), (917141, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p917141 .nil)))) (by decide +kernel)
private theorem p2269 : Nat.Prime 2269 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 4), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p117989 : Nat.Prime 117989 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (2269, 1)]) (.cons p2 (.cons p13 (.cons p2269 .nil))) (by decide +kernel)
private theorem p8731187 : Nat.Prime 8731187 :=
  certified_prime (a:=2) (f:=[(2, 1), (37, 1), (117989, 1)]) (.cons p2 (.cons p37 (.cons p117989 .nil))) (by decide +kernel)
private theorem p436559351 : Nat.Prime 436559351 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (8731187, 1)]) (.cons p2 (.cons p5 (.cons p8731187 .nil))) (by decide +kernel)
private theorem row5222 : Covered 5222 5223 :=
  one (certified_pair (j:=5222) (d:=117) p436559117 p436559351 (by decide +kernel))
private theorem p44087 : Nat.Prime 44087 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (47, 1), (67, 1)]) (.cons p2 (.cons p7 (.cons p47 (.cons p67 .nil)))) (by decide +kernel)
private theorem p436725823 : Nat.Prime 436725823 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (13, 1), (127, 1), (44087, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p127 (.cons p44087 .nil))))) (by decide +kernel)
private theorem p25013 : Nat.Prime 25013 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 2), (37, 1)]) (.cons p2 (.cons p13 (.cons p37 .nil))) (by decide +kernel)
private theorem p436726981 : Nat.Prime 436726981 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (97, 1), (25013, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p97 (.cons p25013 .nil))))) (by decide +kernel)
private theorem row5223 : Covered 5223 5224 :=
  one (certified_pair (j:=5223) (d:=579) p436725823 p436726981 (by decide +kernel))
private theorem p41593 : Nat.Prime 41593 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (1733, 1)]) (.cons p2 (.cons p3 (.cons p1733 .nil))) (by decide +kernel)
private theorem p436892873 : Nat.Prime 436892873 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (101, 1), (41593, 1)]) (.cons p2 (.cons p13 (.cons p101 (.cons p41593 .nil)))) (by decide +kernel)
private theorem p1321 : Nat.Prime 1321 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p33073 : Nat.Prime 33073 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (13, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p53 .nil)))) (by decide +kernel)
private theorem p436894331 : Nat.Prime 436894331 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (1321, 1), (33073, 1)]) (.cons p2 (.cons p5 (.cons p1321 (.cons p33073 .nil)))) (by decide +kernel)
private theorem row5224 : Covered 5224 5225 :=
  one (certified_pair (j:=5224) (d:=729) p436892873 p436894331 (by decide +kernel))
private theorem p9461 : Nat.Prime 9461 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (11, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p43 .nil)))) (by decide +kernel)
private theorem p11549 : Nat.Prime 11549 :=
  certified_prime (a:=2) (f:=[(2, 2), (2887, 1)]) (.cons p2 (.cons p2887 .nil)) (by decide +kernel)
private theorem p437060357 : Nat.Prime 437060357 :=
  certified_prime (a:=2) (f:=[(2, 2), (9461, 1), (11549, 1)]) (.cons p2 (.cons p9461 (.cons p11549 .nil))) (by decide +kernel)
private theorem p1657 : Nat.Prime 1657 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p39769 : Nat.Prime 39769 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (1657, 1)]) (.cons p2 (.cons p3 (.cons p1657 .nil))) (by decide +kernel)
private theorem p437061311 : Nat.Prime 437061311 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (7, 1), (157, 1), (39769, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p157 (.cons p39769 .nil))))) (by decide +kernel)
private theorem row5225 : Covered 5225 5226 :=
  one (certified_pair (j:=5225) (d:=477) p437060357 p437061311 (by decide +kernel))
private theorem p3449 : Nat.Prime 3449 :=
  certified_prime (a:=3) (f:=[(2, 3), (431, 1)]) (.cons p2 (.cons p431 .nil)) (by decide +kernel)
private theorem p131063 : Nat.Prime 131063 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (3449, 1)]) (.cons p2 (.cons p19 (.cons p3449 .nil))) (by decide +kernel)
private theorem p262127 : Nat.Prime 262127 :=
  certified_prime (a:=5) (f:=[(2, 1), (131063, 1)]) (.cons p2 (.cons p131063 .nil)) (by decide +kernel)
private theorem p437227837 : Nat.Prime 437227837 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (139, 1), (262127, 1)]) (.cons p2 (.cons p3 (.cons p139 (.cons p262127 .nil)))) (by decide +kernel)
private theorem p1087 : Nat.Prime 1087 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p181 .nil))) (by decide +kernel)
private theorem p437228359 : Nat.Prime 437228359 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (7, 1), (61, 1), (157, 1), (1087, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p61 (.cons p157 (.cons p1087 .nil)))))) (by decide +kernel)
private theorem row5226 : Covered 5226 5227 :=
  one (certified_pair (j:=5226) (d:=261) p437227837 p437228359 (by decide +kernel))
private theorem p2557 : Nat.Prime 2557 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (71, 1)]) (.cons p2 (.cons p3 (.cons p71 .nil))) (by decide +kernel)
private theorem p437395307 : Nat.Prime 437395307 :=
  certified_prime (a:=2) (f:=[(2, 1), (31, 2), (89, 1), (2557, 1)]) (.cons p2 (.cons p31 (.cons p89 (.cons p2557 .nil)))) (by decide +kernel)
private theorem p1822481 : Nat.Prime 1822481 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (11, 1), (19, 1), (109, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p19 (.cons p109 .nil))))) (by decide +kernel)
private theorem p10934887 : Nat.Prime 10934887 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (1822481, 1)]) (.cons p2 (.cons p3 (.cons p1822481 .nil))) (by decide +kernel)
private theorem p437395481 : Nat.Prime 437395481 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (10934887, 1)]) (.cons p2 (.cons p5 (.cons p10934887 .nil))) (by decide +kernel)
private theorem row5227 : Covered 5227 5228 :=
  one (certified_pair (j:=5227) (d:=87) p437395307 p437395481 (by decide +kernel))
private theorem p4621 : Nat.Prime 4621 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 .nil))))) (by decide +kernel)
private theorem p437562491 : Nat.Prime 437562491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (17, 1), (557, 1), (4621, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p557 (.cons p4621 .nil))))) (by decide +kernel)
private theorem p3793 : Nat.Prime 3793 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p79 .nil))) (by decide +kernel)
private theorem p265511 : Nat.Prime 265511 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (7, 1), (3793, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p3793 .nil)))) (by decide +kernel)
private theorem p531023 : Nat.Prime 531023 :=
  certified_prime (a:=5) (f:=[(2, 1), (265511, 1)]) (.cons p2 (.cons p265511 .nil)) (by decide +kernel)
private theorem p437562953 : Nat.Prime 437562953 :=
  certified_prime (a:=3) (f:=[(2, 3), (103, 1), (531023, 1)]) (.cons p2 (.cons p103 (.cons p531023 .nil))) (by decide +kernel)
private theorem row5228 : Covered 5228 5229 :=
  one (certified_pair (j:=5228) (d:=231) p437562491 p437562953 (by decide +kernel))
private theorem p86851 : Nat.Prime 86851 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 2), (193, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p193 .nil)))) (by decide +kernel)
private theorem p521107 : Nat.Prime 521107 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (86851, 1)]) (.cons p2 (.cons p3 (.cons p86851 .nil))) (by decide +kernel)
private theorem p437729881 : Nat.Prime 437729881 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (5, 1), (7, 1), (521107, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p521107 .nil))))) (by decide +kernel)
private theorem p12853 : Nat.Prime 12853 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 3), (7, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p51413 : Nat.Prime 51413 :=
  certified_prime (a:=2) (f:=[(2, 2), (12853, 1)]) (.cons p2 (.cons p12853 .nil)) (by decide +kernel)
private theorem p437730283 : Nat.Prime 437730283 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (11, 1), (43, 1), (51413, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p43 (.cons p51413 .nil))))) (by decide +kernel)
private theorem row5229 : Covered 5229 5230 :=
  one (certified_pair (j:=5229) (d:=201) p437729881 p437730283 (by decide +kernel))
private theorem p4519 : Nat.Prime 4519 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (251, 1)]) (.cons p2 (.cons p3 (.cons p251 .nil))) (by decide +kernel)
private theorem p18077 : Nat.Prime 18077 :=
  certified_prime (a:=2) (f:=[(2, 2), (4519, 1)]) (.cons p2 (.cons p4519 .nil)) (by decide +kernel)
private theorem p437897249 : Nat.Prime 437897249 :=
  certified_prime (a:=3) (f:=[(2, 5), (757, 1), (18077, 1)]) (.cons p2 (.cons p757 (.cons p18077 .nil))) (by decide +kernel)
private theorem p332749 : Nat.Prime 332749 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 4), (13, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p79 .nil)))) (by decide +kernel)
private theorem p31278407 : Nat.Prime 31278407 :=
  certified_prime (a:=5) (f:=[(2, 1), (47, 1), (332749, 1)]) (.cons p2 (.cons p47 (.cons p332749 .nil))) (by decide +kernel)
private theorem p437897699 : Nat.Prime 437897699 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (31278407, 1)]) (.cons p2 (.cons p7 (.cons p31278407 .nil))) (by decide +kernel)
private theorem row5230 : Covered 5230 5231 :=
  one (certified_pair (j:=5230) (d:=225) p437897249 p437897699 (by decide +kernel))
private theorem p653 : Nat.Prime 653 :=
  certified_prime (a:=2) (f:=[(2, 2), (163, 1)]) (.cons p2 (.cons p163 .nil)) (by decide +kernel)
private theorem p1307 : Nat.Prime 1307 :=
  certified_prime (a:=2) (f:=[(2, 1), (653, 1)]) (.cons p2 (.cons p653 .nil)) (by decide +kernel)
private theorem p5237 : Nat.Prime 5237 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (11, 1), (17, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p17 .nil)))) (by decide +kernel)
private theorem p438064577 : Nat.Prime 438064577 :=
  certified_prime (a:=3) (f:=[(2, 6), (1307, 1), (5237, 1)]) (.cons p2 (.cons p1307 (.cons p5237 .nil))) (by decide +kernel)
private theorem p908849 : Nat.Prime 908849 :=
  certified_prime (a:=3) (f:=[(2, 4), (43, 1), (1321, 1)]) (.cons p2 (.cons p43 (.cons p1321 .nil))) (by decide +kernel)
private theorem p438065219 : Nat.Prime 438065219 :=
  certified_prime (a:=2) (f:=[(2, 1), (241, 1), (908849, 1)]) (.cons p2 (.cons p241 (.cons p908849 .nil))) (by decide +kernel)
private theorem row5231 : Covered 5231 5232 :=
  one (certified_pair (j:=5231) (d:=321) p438064577 p438065219 (by decide +kernel))
private theorem p2357 : Nat.Prime 2357 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (31, 1)]) (.cons p2 (.cons p19 (.cons p31 .nil))) (by decide +kernel)
private theorem p438232297 : Nat.Prime 438232297 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (61, 1), (127, 1), (2357, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p127 (.cons p2357 .nil))))) (by decide +kernel)
private theorem p438232411 : Nat.Prime 438232411 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 3), (5, 1), (7, 1), (11, 1), (107, 1), (197, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p107 (.cons p197 .nil))))))) (by decide +kernel)
private theorem row5232 : Covered 5232 5233 :=
  one (certified_pair (j:=5232) (d:=57) p438232297 p438232411 (by decide +kernel))
private theorem p607 : Nat.Prime 607 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p101 .nil))) (by decide +kernel)
private theorem p13699991 : Nat.Prime 13699991 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (37, 1), (61, 1), (607, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p61 (.cons p607 .nil))))) (by decide +kernel)
private theorem p438399713 : Nat.Prime 438399713 :=
  certified_prime (a:=3) (f:=[(2, 5), (13699991, 1)]) (.cons p2 (.cons p13699991 .nil)) (by decide +kernel)
private theorem p733 : Nat.Prime 733 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p61 .nil))) (by decide +kernel)
private theorem p59809 : Nat.Prime 59809 :=
  certified_prime (a:=17) (f:=[(2, 5), (3, 1), (7, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p89 .nil)))) (by decide +kernel)
private theorem p438399971 : Nat.Prime 438399971 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (733, 1), (59809, 1)]) (.cons p2 (.cons p5 (.cons p733 (.cons p59809 .nil)))) (by decide +kernel)
private theorem row5233 : Covered 5233 5234 :=
  one (certified_pair (j:=5233) (d:=129) p438399713 p438399971 (by decide +kernel))
private theorem p466561 : Nat.Prime 466561 :=
  certified_prime (a:=11) (f:=[(2, 7), (3, 6), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p438567341 : Nat.Prime 438567341 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (47, 1), (466561, 1)]) (.cons p2 (.cons p5 (.cons p47 (.cons p466561 .nil)))) (by decide +kernel)
private theorem p33617 : Nat.Prime 33617 :=
  certified_prime (a:=3) (f:=[(2, 4), (11, 1), (191, 1)]) (.cons p2 (.cons p11 (.cons p191 .nil))) (by decide +kernel)
private theorem p438567383 : Nat.Prime 438567383 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (593, 1), (33617, 1)]) (.cons p2 (.cons p11 (.cons p593 (.cons p33617 .nil)))) (by decide +kernel)
private theorem row5234 : Covered 5234 5235 :=
  one (certified_pair (j:=5234) (d:=21) p438567341 p438567383 (by decide +kernel))
private theorem p16903 : Nat.Prime 16903 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (313, 1)]) (.cons p2 (.cons p3 (.cons p313 .nil))) (by decide +kernel)
private theorem p709927 : Nat.Prime 709927 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (16903, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p16903 .nil)))) (by decide +kernel)
private theorem p438734887 : Nat.Prime 438734887 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (103, 1), (709927, 1)]) (.cons p2 (.cons p3 (.cons p103 (.cons p709927 .nil)))) (by decide +kernel)
private theorem p438734941 : Nat.Prime 438734941 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (31, 2), (1087, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p31 (.cons p1087 .nil)))))) (by decide +kernel)
private theorem row5235 : Covered 5235 5236 :=
  one (certified_pair (j:=5235) (d:=27) p438734887 p438734941 (by decide +kernel))
private theorem p1069 : Nat.Prime 1069 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p89 .nil))) (by decide +kernel)
private theorem p2851 : Nat.Prime 2851 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 2), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p17107 : Nat.Prime 17107 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (2851, 1)]) (.cons p2 (.cons p3 (.cons p2851 .nil))) (by decide +kernel)
private theorem p102643 : Nat.Prime 102643 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (17107, 1)]) (.cons p2 (.cons p3 (.cons p17107 .nil))) (by decide +kernel)
private theorem p438901469 : Nat.Prime 438901469 :=
  certified_prime (a:=2) (f:=[(2, 2), (1069, 1), (102643, 1)]) (.cons p2 (.cons p1069 (.cons p102643 .nil))) (by decide +kernel)
private theorem p84437 : Nat.Prime 84437 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (19, 1), (101, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p101 .nil)))) (by decide +kernel)
private theorem p438903527 : Nat.Prime 438903527 :=
  certified_prime (a:=5) (f:=[(2, 1), (23, 1), (113, 1), (84437, 1)]) (.cons p2 (.cons p23 (.cons p113 (.cons p84437 .nil)))) (by decide +kernel)
private theorem row5236 : Covered 5236 5237 :=
  one (certified_pair (j:=5236) (d:=1029) p438901469 p438903527 (by decide +kernel))
private theorem p1361 : Nat.Prime 1361 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p17 .nil))) (by decide +kernel)
private theorem p4989427 : Nat.Prime 4989427 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (47, 1), (1361, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p47 (.cons p1361 .nil))))) (by decide +kernel)
private theorem p439069577 : Nat.Prime 439069577 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (4989427, 1)]) (.cons p2 (.cons p11 (.cons p4989427 .nil))) (by decide +kernel)
private theorem p941 : Nat.Prime 941 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (47, 1)]) (.cons p2 (.cons p5 (.cons p47 .nil))) (by decide +kernel)
private theorem p2333 : Nat.Prime 2333 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (53, 1)]) (.cons p2 (.cons p11 (.cons p53 .nil))) (by decide +kernel)
private theorem p8781413 : Nat.Prime 8781413 :=
  certified_prime (a:=2) (f:=[(2, 2), (941, 1), (2333, 1)]) (.cons p2 (.cons p941 (.cons p2333 .nil))) (by decide +kernel)
private theorem p439070651 : Nat.Prime 439070651 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (8781413, 1)]) (.cons p2 (.cons p5 (.cons p8781413 .nil))) (by decide +kernel)
private theorem row5237 : Covered 5237 5238 :=
  one (certified_pair (j:=5237) (d:=537) p439069577 p439070651 (by decide +kernel))
private theorem p439236337 : Nat.Prime 439236337 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 1), (7, 1), (11, 1), (23, 1), (5167, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p23 (.cons p5167 .nil)))))) (by decide +kernel)
private theorem p439239187 : Nat.Prime 439239187 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 4), (31, 1), (149, 1), (587, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p149 (.cons p587 .nil))))) (by decide +kernel)
private theorem row5238 : Covered 5238 5239 :=
  one (certified_pair (j:=5238) (d:=1425) p439236337 p439239187 (by decide +kernel))
private theorem p10487 : Nat.Prime 10487 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 2), (107, 1)]) (.cons p2 (.cons p7 (.cons p107 .nil))) (by decide +kernel)
private theorem p439405301 : Nat.Prime 439405301 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (419, 1), (10487, 1)]) (.cons p2 (.cons p5 (.cons p419 (.cons p10487 .nil)))) (by decide +kernel)
private theorem p5303 : Nat.Prime 5303 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (241, 1)]) (.cons p2 (.cons p11 (.cons p241 .nil))) (by decide +kernel)
private theorem p10607 : Nat.Prime 10607 :=
  certified_prime (a:=5) (f:=[(2, 1), (5303, 1)]) (.cons p2 (.cons p5303 .nil)) (by decide +kernel)
private theorem p439405583 : Nat.Prime 439405583 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (11, 1), (269, 1), (10607, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p269 (.cons p10607 .nil))))) (by decide +kernel)
private theorem row5239 : Covered 5239 5240 :=
  one (certified_pair (j:=5239) (d:=141) p439405301 p439405583 (by decide +kernel))
private theorem p27473311 : Nat.Prime 27473311 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (5, 1), (97, 1), (1049, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p97 (.cons p1049 .nil))))) (by decide +kernel)
private theorem p439572977 : Nat.Prime 439572977 :=
  certified_prime (a:=3) (f:=[(2, 4), (27473311, 1)]) (.cons p2 (.cons p27473311 .nil)) (by decide +kernel)
private theorem p1879 : Nat.Prime 1879 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (313, 1)]) (.cons p2 (.cons p3 (.cons p313 .nil))) (by decide +kernel)
private theorem p6279619 : Nat.Prime 6279619 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (557, 1), (1879, 1)]) (.cons p2 (.cons p3 (.cons p557 (.cons p1879 .nil)))) (by decide +kernel)
private theorem p439573331 : Nat.Prime 439573331 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (6279619, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p6279619 .nil)))) (by decide +kernel)
private theorem row5240 : Covered 5240 5241 :=
  one (certified_pair (j:=5240) (d:=177) p439572977 p439573331 (by decide +kernel))
private theorem p523 : Nat.Prime 523 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p70067 : Nat.Prime 70067 :=
  certified_prime (a:=2) (f:=[(2, 1), (53, 1), (661, 1)]) (.cons p2 (.cons p53 (.cons p661 .nil))) (by decide +kernel)
private theorem p439740493 : Nat.Prime 439740493 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (523, 1), (70067, 1)]) (.cons p2 (.cons p3 (.cons p523 (.cons p70067 .nil)))) (by decide +kernel)
private theorem p439741303 : Nat.Prime 439741303 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (13, 1), (211, 1), (347, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p13 (.cons p211 (.cons p347 .nil))))))) (by decide +kernel)
private theorem row5241 : Covered 5241 5242 :=
  one (certified_pair (j:=5241) (d:=405) p439740493 p439741303 (by decide +kernel))
private theorem p719 : Nat.Prime 719 :=
  certified_prime (a:=11) (f:=[(2, 1), (359, 1)]) (.cons p2 (.cons p359 .nil)) (by decide +kernel)
private theorem p305917 : Nat.Prime 305917 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (13, 1), (37, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p37 (.cons p53 .nil))))) (by decide +kernel)
private theorem p439908647 : Nat.Prime 439908647 :=
  certified_prime (a:=5) (f:=[(2, 1), (719, 1), (305917, 1)]) (.cons p2 (.cons p719 (.cons p305917 .nil))) (by decide +kernel)
private theorem p57131 : Nat.Prime 57131 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (29, 1), (197, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p197 .nil)))) (by decide +kernel)
private theorem p439908701 : Nat.Prime 439908701 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (7, 1), (11, 1), (57131, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p57131 .nil))))) (by decide +kernel)
private theorem row5242 : Covered 5242 5243 :=
  one (certified_pair (j:=5242) (d:=27) p439908647 p439908701 (by decide +kernel))
private theorem p2111 : Nat.Prime 2111 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (211, 1)]) (.cons p2 (.cons p5 (.cons p211 .nil))) (by decide +kernel)
private theorem p890843 : Nat.Prime 890843 :=
  certified_prime (a:=2) (f:=[(2, 1), (211, 1), (2111, 1)]) (.cons p2 (.cons p211 (.cons p2111 .nil))) (by decide +kernel)
private theorem p440076443 : Nat.Prime 440076443 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (19, 1), (890843, 1)]) (.cons p2 (.cons p13 (.cons p19 (.cons p890843 .nil)))) (by decide +kernel)
private theorem p440076521 : Nat.Prime 440076521 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (13, 1), (37, 1), (89, 1), (257, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p37 (.cons p89 (.cons p257 .nil)))))) (by decide +kernel)
private theorem row5243 : Covered 5243 5244 :=
  one (certified_pair (j:=5243) (d:=39) p440076443 p440076521 (by decide +kernel))
private theorem p4231 : Nat.Prime 4231 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p47 .nil)))) (by decide +kernel)
private theorem p2530139 : Nat.Prime 2530139 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (23, 1), (4231, 1)]) (.cons p2 (.cons p13 (.cons p23 (.cons p4231 .nil)))) (by decide +kernel)
private theorem p440244187 : Nat.Prime 440244187 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (29, 1), (2530139, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p2530139 .nil)))) (by decide +kernel)
private theorem p1279 : Nat.Prime 1279 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (71, 1)]) (.cons p2 (.cons p3 (.cons p71 .nil))) (by decide +kernel)
private theorem p181619 : Nat.Prime 181619 :=
  certified_prime (a:=2) (f:=[(2, 1), (71, 1), (1279, 1)]) (.cons p2 (.cons p71 (.cons p1279 .nil))) (by decide +kernel)
private theorem p440244457 : Nat.Prime 440244457 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (101, 1), (181619, 1)]) (.cons p2 (.cons p3 (.cons p101 (.cons p181619 .nil)))) (by decide +kernel)
private theorem row5244 : Covered 5244 5245 :=
  one (certified_pair (j:=5244) (d:=135) p440244187 p440244457 (by decide +kernel))
private theorem p106277 : Nat.Prime 106277 :=
  certified_prime (a:=2) (f:=[(2, 2), (163, 2)]) (.cons p2 (.cons p163 .nil)) (by decide +kernel)
private theorem p55051487 : Nat.Prime 55051487 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (37, 1), (106277, 1)]) (.cons p2 (.cons p7 (.cons p37 (.cons p106277 .nil)))) (by decide +kernel)
private theorem p440411897 : Nat.Prime 440411897 :=
  certified_prime (a:=3) (f:=[(2, 3), (55051487, 1)]) (.cons p2 (.cons p55051487 .nil)) (by decide +kernel)
private theorem p4657 : Nat.Prime 4657 :=
  certified_prime (a:=15) (f:=[(2, 4), (3, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p97 .nil))) (by decide +kernel)
private theorem p440412491 : Nat.Prime 440412491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 2), (193, 1), (4657, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p193 (.cons p4657 .nil))))) (by decide +kernel)
private theorem row5245 : Covered 5245 5246 :=
  one (certified_pair (j:=5245) (d:=297) p440411897 p440412491 (by decide +kernel))
private theorem p1753 : Nat.Prime 1753 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p73 .nil))) (by decide +kernel)
private theorem p357613 : Nat.Prime 357613 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (17, 1), (1753, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p1753 .nil)))) (by decide +kernel)
private theorem p220289609 : Nat.Prime 220289609 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (11, 1), (357613, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p357613 .nil)))) (by decide +kernel)
private theorem p440579219 : Nat.Prime 440579219 :=
  certified_prime (a:=2) (f:=[(2, 1), (220289609, 1)]) (.cons p2 (.cons p220289609 .nil)) (by decide +kernel)
private theorem p147253 : Nat.Prime 147253 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (1753, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1753 .nil)))) (by decide +kernel)
private theorem p440580977 : Nat.Prime 440580977 :=
  certified_prime (a:=3) (f:=[(2, 4), (11, 1), (17, 1), (147253, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p147253 .nil)))) (by decide +kernel)
private theorem row5246 : Covered 5246 5247 :=
  one (certified_pair (j:=5246) (d:=879) p440579219 p440580977 (by decide +kernel))
private theorem p3911 : Nat.Prime 3911 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (17, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p23 .nil)))) (by decide +kernel)
private theorem p7823 : Nat.Prime 7823 :=
  certified_prime (a:=5) (f:=[(2, 1), (3911, 1)]) (.cons p2 (.cons p3911 .nil)) (by decide +kernel)
private theorem p4897199 : Nat.Prime 4897199 :=
  certified_prime (a:=13) (f:=[(2, 1), (313, 1), (7823, 1)]) (.cons p2 (.cons p313 (.cons p7823 .nil))) (by decide +kernel)
private theorem p440747911 : Nat.Prime 440747911 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (5, 1), (4897199, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p4897199 .nil)))) (by decide +kernel)
private theorem p811 : Nat.Prime 811 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p82723 : Nat.Prime 82723 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (17, 1), (811, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p811 .nil)))) (by decide +kernel)
private theorem p36729013 : Nat.Prime 36729013 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (37, 1), (82723, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p82723 .nil)))) (by decide +kernel)
private theorem p440748157 : Nat.Prime 440748157 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (36729013, 1)]) (.cons p2 (.cons p3 (.cons p36729013 .nil))) (by decide +kernel)
private theorem row5247 : Covered 5247 5248 :=
  one (certified_pair (j:=5247) (d:=123) p440747911 p440748157 (by decide +kernel))
private theorem p4001 : Nat.Prime 4001 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 3)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p80021 : Nat.Prime 80021 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (4001, 1)]) (.cons p2 (.cons p5 (.cons p4001 .nil))) (by decide +kernel)
private theorem p440915711 : Nat.Prime 440915711 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (19, 1), (29, 1), (80021, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p29 (.cons p80021 .nil))))) (by decide +kernel)
private theorem p2179 : Nat.Prime 2179 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (11, 2)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p281 : Nat.Prime 281 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (7, 1)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p8431 : Nat.Prime 8431 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (281, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p281 .nil)))) (by decide +kernel)
private theorem p50587 : Nat.Prime 50587 :=
  certified_prime (a:=14) (f:=[(2, 1), (3, 1), (8431, 1)]) (.cons p2 (.cons p3 (.cons p8431 .nil))) (by decide +kernel)
private theorem p440916293 : Nat.Prime 440916293 :=
  certified_prime (a:=2) (f:=[(2, 2), (2179, 1), (50587, 1)]) (.cons p2 (.cons p2179 (.cons p50587 .nil))) (by decide +kernel)
private theorem row5248 : Covered 5248 5249 :=
  one (certified_pair (j:=5248) (d:=291) p440915711 p440916293 (by decide +kernel))
private theorem p271 : Nat.Prime 271 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p29269 : Nat.Prime 29269 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 3), (271, 1)]) (.cons p2 (.cons p3 (.cons p271 .nil))) (by decide +kernel)
private theorem p441083831 : Nat.Prime 441083831 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (11, 1), (137, 1), (29269, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p137 (.cons p29269 .nil))))) (by decide +kernel)
private theorem p14347 : Nat.Prime 14347 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (797, 1)]) (.cons p2 (.cons p3 (.cons p797 .nil))) (by decide +kernel)
private theorem p110271043 : Nat.Prime 110271043 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (61, 1), (14347, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p61 (.cons p14347 .nil))))) (by decide +kernel)
private theorem p441084173 : Nat.Prime 441084173 :=
  certified_prime (a:=2) (f:=[(2, 2), (110271043, 1)]) (.cons p2 (.cons p110271043 .nil)) (by decide +kernel)
private theorem row5249 : Covered 5249 5250 :=
  one (certified_pair (j:=5249) (d:=171) p441083831 p441084173 (by decide +kernel))
private theorem p2251 : Nat.Prime 2251 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (5, 3)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p40519 : Nat.Prime 40519 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (2251, 1)]) (.cons p2 (.cons p3 (.cons p2251 .nil))) (by decide +kernel)
private theorem p441251911 : Nat.Prime 441251911 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (11, 2), (40519, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p40519 .nil))))) (by decide +kernel)
private theorem p1021417 : Nat.Prime 1021417 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (11, 1), (53, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p53 (.cons p73 .nil))))) (by decide +kernel)
private theorem p36771013 : Nat.Prime 36771013 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (1021417, 1)]) (.cons p2 (.cons p3 (.cons p1021417 .nil))) (by decide +kernel)
private theorem p441252157 : Nat.Prime 441252157 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (36771013, 1)]) (.cons p2 (.cons p3 (.cons p36771013 .nil))) (by decide +kernel)
private theorem row5250 : Covered 5250 5251 :=
  one (certified_pair (j:=5250) (d:=123) p441251911 p441252157 (by decide +kernel))
private theorem p7309 : Nat.Prime 7309 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (7, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 .nil)))) (by decide +kernel)
private theorem p30197 : Nat.Prime 30197 :=
  certified_prime (a:=2) (f:=[(2, 2), (7549, 1)]) (.cons p2 (.cons p7549 .nil)) (by decide +kernel)
private theorem p441419747 : Nat.Prime 441419747 :=
  certified_prime (a:=2) (f:=[(2, 1), (7309, 1), (30197, 1)]) (.cons p2 (.cons p7309 (.cons p30197 .nil))) (by decide +kernel)
private theorem p70379 : Nat.Prime 70379 :=
  certified_prime (a:=6) (f:=[(2, 1), (7, 1), (11, 1), (457, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p457 .nil)))) (by decide +kernel)
private theorem p140759 : Nat.Prime 140759 :=
  certified_prime (a:=11) (f:=[(2, 1), (70379, 1)]) (.cons p2 (.cons p70379 .nil)) (by decide +kernel)
private theorem p1970627 : Nat.Prime 1970627 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (140759, 1)]) (.cons p2 (.cons p7 (.cons p140759 .nil))) (by decide +kernel)
private theorem p441420449 : Nat.Prime 441420449 :=
  certified_prime (a:=3) (f:=[(2, 5), (7, 1), (1970627, 1)]) (.cons p2 (.cons p7 (.cons p1970627 .nil))) (by decide +kernel)
private theorem row5251 : Covered 5251 5252 :=
  one (certified_pair (j:=5251) (d:=351) p441419747 p441420449 (by decide +kernel))
private theorem p7237 : Nat.Prime 7237 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (67, 1)]) (.cons p2 (.cons p3 (.cons p67 .nil))) (by decide +kernel)
private theorem p28949 : Nat.Prime 28949 :=
  certified_prime (a:=2) (f:=[(2, 2), (7237, 1)]) (.cons p2 (.cons p7237 .nil)) (by decide +kernel)
private theorem p441588047 : Nat.Prime 441588047 :=
  certified_prime (a:=5) (f:=[(2, 1), (29, 1), (263, 1), (28949, 1)]) (.cons p2 (.cons p29 (.cons p263 (.cons p28949 .nil)))) (by decide +kernel)
private theorem p7459 : Nat.Prime 7459 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p113 .nil)))) (by decide +kernel)
private theorem p29837 : Nat.Prime 29837 :=
  certified_prime (a:=2) (f:=[(2, 2), (7459, 1)]) (.cons p2 (.cons p7459 .nil)) (by decide +kernel)
private theorem p596741 : Nat.Prime 596741 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (29837, 1)]) (.cons p2 (.cons p5 (.cons p29837 .nil))) (by decide +kernel)
private theorem p441588341 : Nat.Prime 441588341 :=
  certified_prime (a:=10) (f:=[(2, 2), (5, 1), (37, 1), (596741, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p596741 .nil)))) (by decide +kernel)
private theorem row5252 : Covered 5252 5253 :=
  one (certified_pair (j:=5252) (d:=147) p441588047 p441588341 (by decide +kernel))
private theorem p1163 : Nat.Prime 1163 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (83, 1)]) (.cons p2 (.cons p7 (.cons p83 .nil))) (by decide +kernel)
private theorem p441756247 : Nat.Prime 441756247 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (29, 1), (37, 1), (59, 1), (1163, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p37 (.cons p59 (.cons p1163 .nil)))))) (by decide +kernel)
private theorem p3361 : Nat.Prime 3361 :=
  certified_prime (a:=22) (f:=[(2, 5), (3, 1), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p441756397 : Nat.Prime 441756397 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (1217, 1), (3361, 1)]) (.cons p2 (.cons p3 (.cons p1217 (.cons p3361 .nil)))) (by decide +kernel)
private theorem row5253 : Covered 5253 5254 :=
  one (certified_pair (j:=5253) (d:=75) p441756247 p441756397 (by decide +kernel))
private theorem p5021869 : Nat.Prime 5021869 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (17, 1), (103, 1), (239, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p103 (.cons p239 .nil))))) (by decide +kernel)
private theorem p441924473 : Nat.Prime 441924473 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (5021869, 1)]) (.cons p2 (.cons p11 (.cons p5021869 .nil))) (by decide +kernel)
private theorem p31253 : Nat.Prime 31253 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (601, 1)]) (.cons p2 (.cons p13 (.cons p601 .nil))) (by decide +kernel)
private theorem p62507 : Nat.Prime 62507 :=
  certified_prime (a:=2) (f:=[(2, 1), (31253, 1)]) (.cons p2 (.cons p31253 .nil)) (by decide +kernel)
private theorem p441924491 : Nat.Prime 441924491 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (7, 1), (101, 1), (62507, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p101 (.cons p62507 .nil))))) (by decide +kernel)
private theorem row5254 : Covered 5254 5255 :=
  one (certified_pair (j:=5254) (d:=9) p441924473 p441924491 (by decide +kernel))
private theorem p521 : Nat.Prime 521 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p491 : Nat.Prime 491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 2)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p8839 : Nat.Prime 8839 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (491, 1)]) (.cons p2 (.cons p3 (.cons p491 .nil))) (by decide +kernel)
private theorem p424273 : Nat.Prime 424273 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (8839, 1)]) (.cons p2 (.cons p3 (.cons p8839 .nil))) (by decide +kernel)
private theorem p442092467 : Nat.Prime 442092467 :=
  certified_prime (a:=2) (f:=[(2, 1), (521, 1), (424273, 1)]) (.cons p2 (.cons p521 (.cons p424273 .nil))) (by decide +kernel)
private theorem p5526161 : Nat.Prime 5526161 :=
  certified_prime (a:=6) (f:=[(2, 4), (5, 1), (67, 1), (1031, 1)]) (.cons p2 (.cons p5 (.cons p67 (.cons p1031 .nil)))) (by decide +kernel)
private theorem p442092881 : Nat.Prime 442092881 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (5526161, 1)]) (.cons p2 (.cons p5 (.cons p5526161 .nil))) (by decide +kernel)
private theorem row5255 : Covered 5255 5256 :=
  one (certified_pair (j:=5255) (d:=207) p442092467 p442092881 (by decide +kernel))
private theorem p442260883 : Nat.Prime 442260883 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (7, 1), (17, 1), (23, 1), (47, 1), (191, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p23 (.cons p47 (.cons p191 .nil))))))) (by decide +kernel)
private theorem p1129 : Nat.Prime 1129 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p8161 : Nat.Prime 8161 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (5, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p442260913 : Nat.Prime 442260913 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (1129, 1), (8161, 1)]) (.cons p2 (.cons p3 (.cons p1129 (.cons p8161 .nil)))) (by decide +kernel)
private theorem row5256 : Covered 5256 5257 :=
  one (certified_pair (j:=5256) (d:=15) p442260883 p442260913 (by decide +kernel))
private theorem p367 : Nat.Prime 367 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p61 .nil))) (by decide +kernel)
private theorem p3671 : Nat.Prime 3671 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (367, 1)]) (.cons p2 (.cons p5 (.cons p367 .nil))) (by decide +kernel)
private theorem p22121447 : Nat.Prime 22121447 :=
  certified_prime (a:=5) (f:=[(2, 1), (23, 1), (131, 1), (3671, 1)]) (.cons p2 (.cons p23 (.cons p131 (.cons p3671 .nil)))) (by decide +kernel)
private theorem p442428941 : Nat.Prime 442428941 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (22121447, 1)]) (.cons p2 (.cons p5 (.cons p22121447 .nil))) (by decide +kernel)
private theorem p9007 : Nat.Prime 9007 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (19, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p79 .nil)))) (by decide +kernel)
private theorem p90071 : Nat.Prime 90071 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (9007, 1)]) (.cons p2 (.cons p5 (.cons p9007 .nil))) (by decide +kernel)
private theorem p720569 : Nat.Prime 720569 :=
  certified_prime (a:=3) (f:=[(2, 3), (90071, 1)]) (.cons p2 (.cons p90071 .nil)) (by decide +kernel)
private theorem p442429367 : Nat.Prime 442429367 :=
  certified_prime (a:=5) (f:=[(2, 1), (307, 1), (720569, 1)]) (.cons p2 (.cons p307 (.cons p720569 .nil))) (by decide +kernel)
private theorem row5257 : Covered 5257 5258 :=
  one (certified_pair (j:=5257) (d:=213) p442428941 p442429367 (by decide +kernel))
private theorem p64033 : Nat.Prime 64033 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (23, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p29 .nil)))) (by decide +kernel)
private theorem p1536793 : Nat.Prime 1536793 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (64033, 1)]) (.cons p2 (.cons p3 (.cons p64033 .nil))) (by decide +kernel)
private theorem p9220759 : Nat.Prime 9220759 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1536793, 1)]) (.cons p2 (.cons p3 (.cons p1536793 .nil))) (by decide +kernel)
private theorem p110649109 : Nat.Prime 110649109 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (9220759, 1)]) (.cons p2 (.cons p3 (.cons p9220759 .nil))) (by decide +kernel)
private theorem p442596437 : Nat.Prime 442596437 :=
  certified_prime (a:=2) (f:=[(2, 2), (110649109, 1)]) (.cons p2 (.cons p110649109 .nil)) (by decide +kernel)
private theorem p6899 : Nat.Prime 6899 :=
  certified_prime (a:=2) (f:=[(2, 1), (3449, 1)]) (.cons p2 (.cons p3449 .nil)) (by decide +kernel)
private theorem p32077 : Nat.Prime 32077 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 6), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p442598447 : Nat.Prime 442598447 :=
  certified_prime (a:=5) (f:=[(2, 1), (6899, 1), (32077, 1)]) (.cons p2 (.cons p6899 (.cons p32077 .nil))) (by decide +kernel)
private theorem row5258 : Covered 5258 5259 :=
  one (certified_pair (j:=5258) (d:=1005) p442596437 p442598447 (by decide +kernel))
private theorem p716449 : Nat.Prime 716449 :=
  certified_prime (a:=13) (f:=[(2, 5), (3, 1), (17, 1), (439, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p439 .nil)))) (by decide +kernel)
private theorem p442765483 : Nat.Prime 442765483 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (103, 1), (716449, 1)]) (.cons p2 (.cons p3 (.cons p103 (.cons p716449 .nil)))) (by decide +kernel)
private theorem p2473 : Nat.Prime 2473 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p103 .nil))) (by decide +kernel)
private theorem p3689717 : Nat.Prime 3689717 :=
  certified_prime (a:=2) (f:=[(2, 2), (373, 1), (2473, 1)]) (.cons p2 (.cons p373 (.cons p2473 .nil))) (by decide +kernel)
private theorem p442766041 : Nat.Prime 442766041 :=
  certified_prime (a:=41) (f:=[(2, 3), (3, 1), (5, 1), (3689717, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p3689717 .nil)))) (by decide +kernel)
private theorem row5259 : Covered 5259 5260 :=
  one (certified_pair (j:=5259) (d:=279) p442765483 p442766041 (by decide +kernel))
private theorem p8171 : Nat.Prime 8171 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (19, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p43 .nil)))) (by decide +kernel)
private theorem p55366697 : Nat.Prime 55366697 :=
  certified_prime (a:=6) (f:=[(2, 3), (7, 1), (11, 2), (8171, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p8171 .nil)))) (by decide +kernel)
private theorem p442933577 : Nat.Prime 442933577 :=
  certified_prime (a:=3) (f:=[(2, 3), (55366697, 1)]) (.cons p2 (.cons p55366697 .nil)) (by decide +kernel)
private theorem p883 : Nat.Prime 883 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 2)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p21193 : Nat.Prime 21193 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (883, 1)]) (.cons p2 (.cons p3 (.cons p883 .nil))) (by decide +kernel)
private theorem p466247 : Nat.Prime 466247 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (21193, 1)]) (.cons p2 (.cons p11 (.cons p21193 .nil))) (by decide +kernel)
private theorem p442934651 : Nat.Prime 442934651 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (19, 1), (466247, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p466247 .nil)))) (by decide +kernel)
private theorem row5260 : Covered 5260 5261 :=
  one (certified_pair (j:=5260) (d:=537) p442933577 p442934651 (by decide +kernel))
private theorem p86951 : Nat.Prime 86951 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (37, 1), (47, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p47 .nil)))) (by decide +kernel)
private theorem p15825083 : Nat.Prime 15825083 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (13, 1), (86951, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p86951 .nil)))) (by decide +kernel)
private theorem p221551163 : Nat.Prime 221551163 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (15825083, 1)]) (.cons p2 (.cons p7 (.cons p15825083 .nil))) (by decide +kernel)
private theorem p443102327 : Nat.Prime 443102327 :=
  certified_prime (a:=5) (f:=[(2, 1), (221551163, 1)]) (.cons p2 (.cons p221551163 .nil)) (by decide +kernel)
private theorem p1846261 : Nat.Prime 1846261 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 3), (5, 1), (13, 1), (263, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p263 .nil))))) (by decide +kernel)
private theorem p18462611 : Nat.Prime 18462611 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (1846261, 1)]) (.cons p2 (.cons p5 (.cons p1846261 .nil))) (by decide +kernel)
private theorem p110775667 : Nat.Prime 110775667 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (18462611, 1)]) (.cons p2 (.cons p3 (.cons p18462611 .nil))) (by decide +kernel)
private theorem p443102669 : Nat.Prime 443102669 :=
  certified_prime (a:=2) (f:=[(2, 2), (110775667, 1)]) (.cons p2 (.cons p110775667 .nil)) (by decide +kernel)
private theorem row5261 : Covered 5261 5262 :=
  one (certified_pair (j:=5261) (d:=171) p443102327 p443102669 (by decide +kernel))
private theorem p25679 : Nat.Prime 25679 :=
  certified_prime (a:=11) (f:=[(2, 1), (37, 1), (347, 1)]) (.cons p2 (.cons p37 (.cons p347 .nil))) (by decide +kernel)
private theorem p443270899 : Nat.Prime 443270899 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (137, 1), (25679, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p137 (.cons p25679 .nil))))) (by decide +kernel)
private theorem p443270929 : Nat.Prime 443270929 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (67, 1), (337, 1), (409, 1)]) (.cons p2 (.cons p3 (.cons p67 (.cons p337 (.cons p409 .nil))))) (by decide +kernel)
private theorem row5262 : Covered 5262 5263 :=
  one (certified_pair (j:=5262) (d:=15) p443270899 p443270929 (by decide +kernel))
private theorem p21737 : Nat.Prime 21737 :=
  certified_prime (a:=6) (f:=[(2, 3), (11, 1), (13, 1), (19, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p19 .nil)))) (by decide +kernel)
private theorem p130423 : Nat.Prime 130423 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (21737, 1)]) (.cons p2 (.cons p3 (.cons p21737 .nil))) (by decide +kernel)
private theorem p1304231 : Nat.Prime 1304231 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (130423, 1)]) (.cons p2 (.cons p5 (.cons p130423 .nil))) (by decide +kernel)
private theorem p221719271 : Nat.Prime 221719271 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (17, 1), (1304231, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p1304231 .nil)))) (by decide +kernel)
private theorem p443438543 : Nat.Prime 443438543 :=
  certified_prime (a:=5) (f:=[(2, 1), (221719271, 1)]) (.cons p2 (.cons p221719271 .nil)) (by decide +kernel)
private theorem p96821 : Nat.Prime 96821 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (47, 1), (103, 1)]) (.cons p2 (.cons p5 (.cons p47 (.cons p103 .nil)))) (by decide +kernel)
private theorem p443440181 : Nat.Prime 443440181 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (229, 1), (96821, 1)]) (.cons p2 (.cons p5 (.cons p229 (.cons p96821 .nil)))) (by decide +kernel)
private theorem row5263 : Covered 5263 5264 :=
  one (certified_pair (j:=5263) (d:=819) p443438543 p443440181 (by decide +kernel))
private theorem p11783 : Nat.Prime 11783 :=
  certified_prime (a:=5) (f:=[(2, 1), (43, 1), (137, 1)]) (.cons p2 (.cons p43 (.cons p137 .nil))) (by decide +kernel)
private theorem p306359 : Nat.Prime 306359 :=
  certified_prime (a:=7) (f:=[(2, 1), (13, 1), (11783, 1)]) (.cons p2 (.cons p13 (.cons p11783 .nil))) (by decide +kernel)
private theorem p443607833 : Nat.Prime 443607833 :=
  certified_prime (a:=3) (f:=[(2, 3), (181, 1), (306359, 1)]) (.cons p2 (.cons p181 (.cons p306359 .nil))) (by decide +kernel)
private theorem p6337 : Nat.Prime 6337 :=
  certified_prime (a:=10) (f:=[(2, 6), (3, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p25349 : Nat.Prime 25349 :=
  certified_prime (a:=2) (f:=[(2, 2), (6337, 1)]) (.cons p2 (.cons p6337 .nil)) (by decide +kernel)
private theorem p1267451 : Nat.Prime 1267451 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (25349, 1)]) (.cons p2 (.cons p5 (.cons p25349 .nil))) (by decide +kernel)
private theorem p443607851 : Nat.Prime 443607851 :=
  certified_prime (a:=10) (f:=[(2, 1), (5, 2), (7, 1), (1267451, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p1267451 .nil)))) (by decide +kernel)
private theorem row5264 : Covered 5264 5265 :=
  one (certified_pair (j:=5264) (d:=9) p443607833 p443607851 (by decide +kernel))
private theorem p3539 : Nat.Prime 3539 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (61, 1)]) (.cons p2 (.cons p29 (.cons p61 .nil))) (by decide +kernel)
private theorem p7079 : Nat.Prime 7079 :=
  certified_prime (a:=7) (f:=[(2, 1), (3539, 1)]) (.cons p2 (.cons p3539 .nil)) (by decide +kernel)
private theorem p56633 : Nat.Prime 56633 :=
  certified_prime (a:=3) (f:=[(2, 3), (7079, 1)]) (.cons p2 (.cons p7079 .nil)) (by decide +kernel)
private theorem p443776189 : Nat.Prime 443776189 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (653, 1), (56633, 1)]) (.cons p2 (.cons p3 (.cons p653 (.cons p56633 .nil)))) (by decide +kernel)
private theorem p36097 : Nat.Prime 36097 :=
  certified_prime (a:=5) (f:=[(2, 8), (3, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p443776519 : Nat.Prime 443776519 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (683, 1), (36097, 1)]) (.cons p2 (.cons p3 (.cons p683 (.cons p36097 .nil)))) (by decide +kernel)
private theorem row5265 : Covered 5265 5266 :=
  one (certified_pair (j:=5265) (d:=165) p443776189 p443776519 (by decide +kernel))
private theorem p13417 : Nat.Prime 13417 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (13, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p43 .nil)))) (by decide +kernel)
private theorem p214673 : Nat.Prime 214673 :=
  certified_prime (a:=3) (f:=[(2, 4), (13417, 1)]) (.cons p2 (.cons p13417 .nil)) (by decide +kernel)
private theorem p429347 : Nat.Prime 429347 :=
  certified_prime (a:=2) (f:=[(2, 1), (214673, 1)]) (.cons p2 (.cons p214673 .nil)) (by decide +kernel)
private theorem p443944799 : Nat.Prime 443944799 :=
  certified_prime (a:=7) (f:=[(2, 1), (11, 1), (47, 1), (429347, 1)]) (.cons p2 (.cons p11 (.cons p47 (.cons p429347 .nil)))) (by decide +kernel)
private theorem p2633 : Nat.Prime 2633 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (47, 1)]) (.cons p2 (.cons p7 (.cons p47 .nil))) (by decide +kernel)
private theorem p5044829 : Nat.Prime 5044829 :=
  certified_prime (a:=2) (f:=[(2, 2), (479, 1), (2633, 1)]) (.cons p2 (.cons p479 (.cons p2633 .nil))) (by decide +kernel)
private theorem p10089659 : Nat.Prime 10089659 :=
  certified_prime (a:=2) (f:=[(2, 1), (5044829, 1)]) (.cons p2 (.cons p5044829 .nil)) (by decide +kernel)
private theorem p443944997 : Nat.Prime 443944997 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (10089659, 1)]) (.cons p2 (.cons p11 (.cons p10089659 .nil))) (by decide +kernel)
private theorem row5266 : Covered 5266 5267 :=
  one (certified_pair (j:=5266) (d:=99) p443944799 p443944997 (by decide +kernel))
private theorem p1193 : Nat.Prime 1193 :=
  certified_prime (a:=3) (f:=[(2, 3), (149, 1)]) (.cons p2 (.cons p149 .nil)) (by decide +kernel)
private theorem p10949 : Nat.Prime 10949 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (17, 1), (23, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p23 .nil)))) (by decide +kernel)
private theorem p444113339 : Nat.Prime 444113339 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (1193, 1), (10949, 1)]) (.cons p2 (.cons p17 (.cons p1193 (.cons p10949 .nil)))) (by decide +kernel)
private theorem p64327 : Nat.Prime 64327 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (71, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p71 (.cons p151 .nil)))) (by decide +kernel)
private theorem p444113609 : Nat.Prime 444113609 :=
  certified_prime (a:=3) (f:=[(2, 3), (863, 1), (64327, 1)]) (.cons p2 (.cons p863 (.cons p64327 .nil))) (by decide +kernel)
private theorem row5267 : Covered 5267 5268 :=
  one (certified_pair (j:=5267) (d:=135) p444113339 p444113609 (by decide +kernel))
private theorem p60103 : Nat.Prime 60103 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 4), (7, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p53 .nil)))) (by decide +kernel)
private theorem p6731537 : Nat.Prime 6731537 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (60103, 1)]) (.cons p2 (.cons p7 (.cons p60103 .nil))) (by decide +kernel)
private theorem p444281443 : Nat.Prime 444281443 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (6731537, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p6731537 .nil)))) (by decide +kernel)
private theorem p5749 : Nat.Prime 5749 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (479, 1)]) (.cons p2 (.cons p3 (.cons p479 .nil))) (by decide +kernel)
private theorem p444282721 : Nat.Prime 444282721 :=
  certified_prime (a:=17) (f:=[(2, 5), (3, 1), (5, 1), (7, 1), (23, 1), (5749, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p23 (.cons p5749 .nil)))))) (by decide +kernel)
private theorem row5268 : Covered 5268 5269 :=
  one (certified_pair (j:=5268) (d:=639) p444281443 p444282721 (by decide +kernel))
private theorem p2141 : Nat.Prime 2141 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (107, 1)]) (.cons p2 (.cons p5 (.cons p107 .nil))) (by decide +kernel)
private theorem p20759 : Nat.Prime 20759 :=
  certified_prime (a:=7) (f:=[(2, 1), (97, 1), (107, 1)]) (.cons p2 (.cons p97 (.cons p107 .nil))) (by decide +kernel)
private theorem p444450191 : Nat.Prime 444450191 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (2141, 1), (20759, 1)]) (.cons p2 (.cons p5 (.cons p2141 (.cons p20759 .nil)))) (by decide +kernel)
private theorem p563 : Nat.Prime 563 :=
  certified_prime (a:=2) (f:=[(2, 1), (281, 1)]) (.cons p2 (.cons p281 .nil)) (by decide +kernel)
private theorem p429007 : Nat.Prime 429007 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (127, 1), (563, 1)]) (.cons p2 (.cons p3 (.cons p127 (.cons p563 .nil)))) (by decide +kernel)
private theorem p444451253 : Nat.Prime 444451253 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (37, 1), (429007, 1)]) (.cons p2 (.cons p7 (.cons p37 (.cons p429007 .nil)))) (by decide +kernel)
private theorem row5269 : Covered 5269 5270 :=
  one (certified_pair (j:=5269) (d:=531) p444450191 p444451253 (by decide +kernel))
private theorem p22037 : Nat.Prime 22037 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (787, 1)]) (.cons p2 (.cons p7 (.cons p787 .nil))) (by decide +kernel)
private theorem p572963 : Nat.Prime 572963 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (22037, 1)]) (.cons p2 (.cons p13 (.cons p22037 .nil))) (by decide +kernel)
private theorem p444619289 : Nat.Prime 444619289 :=
  certified_prime (a:=3) (f:=[(2, 3), (97, 1), (572963, 1)]) (.cons p2 (.cons p97 (.cons p572963 .nil))) (by decide +kernel)
private theorem p15581 : Nat.Prime 15581 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (19, 1), (41, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p41 .nil)))) (by decide +kernel)
private theorem p5422189 : Nat.Prime 5422189 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (29, 1), (15581, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p15581 .nil)))) (by decide +kernel)
private theorem p444619499 : Nat.Prime 444619499 :=
  certified_prime (a:=2) (f:=[(2, 1), (41, 1), (5422189, 1)]) (.cons p2 (.cons p41 (.cons p5422189 .nil))) (by decide +kernel)
private theorem row5270 : Covered 5270 5271 :=
  one (certified_pair (j:=5270) (d:=105) p444619289 p444619499 (by decide +kernel))
private theorem p1213 : Nat.Prime 1213 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p101 .nil))) (by decide +kernel)
private theorem p7639 : Nat.Prime 7639 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (19, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p67 .nil)))) (by decide +kernel)
private theorem p30557 : Nat.Prime 30557 :=
  certified_prime (a:=2) (f:=[(2, 2), (7639, 1)]) (.cons p2 (.cons p7639 .nil)) (by decide +kernel)
private theorem p74131283 : Nat.Prime 74131283 :=
  certified_prime (a:=2) (f:=[(2, 1), (1213, 1), (30557, 1)]) (.cons p2 (.cons p1213 (.cons p30557 .nil))) (by decide +kernel)
private theorem p444787699 : Nat.Prime 444787699 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (74131283, 1)]) (.cons p2 (.cons p3 (.cons p74131283 .nil))) (by decide +kernel)
private theorem p11071 : Nat.Prime 11071 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (5, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 .nil)))) (by decide +kernel)
private theorem p444788497 : Nat.Prime 444788497 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 4), (31, 1), (11071, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p11071 .nil)))) (by decide +kernel)
private theorem row5271 : Covered 5271 5272 :=
  one (certified_pair (j:=5271) (d:=399) p444787699 p444788497 (by decide +kernel))
private theorem p1097 : Nat.Prime 1097 :=
  certified_prime (a:=3) (f:=[(2, 3), (137, 1)]) (.cons p2 (.cons p137 .nil)) (by decide +kernel)
private theorem p32911 : Nat.Prime 32911 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (1097, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1097 .nil)))) (by decide +kernel)
private theorem p22247837 : Nat.Prime 22247837 :=
  certified_prime (a:=3) (f:=[(2, 2), (13, 2), (32911, 1)]) (.cons p2 (.cons p13 (.cons p32911 .nil))) (by decide +kernel)
private theorem p444956741 : Nat.Prime 444956741 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (22247837, 1)]) (.cons p2 (.cons p5 (.cons p22247837 .nil))) (by decide +kernel)
private theorem p222478463 : Nat.Prime 222478463 :=
  certified_prime (a:=5) (f:=[(2, 1), (89, 1), (521, 1), (2399, 1)]) (.cons p2 (.cons p89 (.cons p521 (.cons p2399 .nil)))) (by decide +kernel)
private theorem p444956927 : Nat.Prime 444956927 :=
  certified_prime (a:=5) (f:=[(2, 1), (222478463, 1)]) (.cons p2 (.cons p222478463 .nil)) (by decide +kernel)
private theorem row5272 : Covered 5272 5273 :=
  one (certified_pair (j:=5272) (d:=93) p444956741 p444956927 (by decide +kernel))
private theorem p881 : Nat.Prime 881 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (11, 1)]) (.cons p2 (.cons p5 (.cons p11 .nil))) (by decide +kernel)
private theorem p445125251 : Nat.Prime 445125251 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 3), (43, 1), (47, 1), (881, 1)]) (.cons p2 (.cons p5 (.cons p43 (.cons p47 (.cons p881 .nil))))) (by decide +kernel)
private theorem p2683 : Nat.Prime 2683 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (149, 1)]) (.cons p2 (.cons p3 (.cons p149 .nil))) (by decide +kernel)
private theorem p10733 : Nat.Prime 10733 :=
  certified_prime (a:=2) (f:=[(2, 2), (2683, 1)]) (.cons p2 (.cons p2683 .nil)) (by decide +kernel)
private theorem p64399 : Nat.Prime 64399 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (10733, 1)]) (.cons p2 (.cons p3 (.cons p10733 .nil))) (by decide +kernel)
private theorem p6955093 : Nat.Prime 6955093 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (64399, 1)]) (.cons p2 (.cons p3 (.cons p64399 .nil))) (by decide +kernel)
private theorem p445125953 : Nat.Prime 445125953 :=
  certified_prime (a:=3) (f:=[(2, 6), (6955093, 1)]) (.cons p2 (.cons p6955093 .nil)) (by decide +kernel)
private theorem row5273 : Covered 5273 5274 :=
  one (certified_pair (j:=5273) (d:=351) p445125251 p445125953 (by decide +kernel))
private theorem p47881 : Nat.Prime 47881 :=
  certified_prime (a:=29) (f:=[(2, 3), (3, 2), (5, 1), (7, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p19 .nil))))) (by decide +kernel)
private theorem p478811 : Nat.Prime 478811 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (47881, 1)]) (.cons p2 (.cons p5 (.cons p47881 .nil))) (by decide +kernel)
private theorem p445294231 : Nat.Prime 445294231 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (31, 1), (478811, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 (.cons p478811 .nil))))) (by decide +kernel)
private theorem p11743 : Nat.Prime 11743 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (19, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p103 .nil)))) (by decide +kernel)
private theorem p37107881 : Nat.Prime 37107881 :=
  certified_prime (a:=7) (f:=[(2, 3), (5, 1), (79, 1), (11743, 1)]) (.cons p2 (.cons p5 (.cons p79 (.cons p11743 .nil)))) (by decide +kernel)
private theorem p445294573 : Nat.Prime 445294573 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (37107881, 1)]) (.cons p2 (.cons p3 (.cons p37107881 .nil))) (by decide +kernel)
private theorem row5274 : Covered 5274 5275 :=
  one (certified_pair (j:=5274) (d:=171) p445294231 p445294573 (by decide +kernel))
private theorem p133853 : Nat.Prime 133853 :=
  certified_prime (a:=2) (f:=[(2, 2), (109, 1), (307, 1)]) (.cons p2 (.cons p109 (.cons p307 .nil))) (by decide +kernel)
private theorem p13920713 : Nat.Prime 13920713 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (133853, 1)]) (.cons p2 (.cons p13 (.cons p133853 .nil))) (by decide +kernel)
private theorem p445462817 : Nat.Prime 445462817 :=
  certified_prime (a:=3) (f:=[(2, 5), (13920713, 1)]) (.cons p2 (.cons p13920713 .nil)) (by decide +kernel)
private theorem p10531 : Nat.Prime 10531 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (5, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p189559 : Nat.Prime 189559 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (10531, 1)]) (.cons p2 (.cons p3 (.cons p10531 .nil))) (by decide +kernel)
private theorem p445463651 : Nat.Prime 445463651 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (47, 1), (189559, 1)]) (.cons p2 (.cons p5 (.cons p47 (.cons p189559 .nil)))) (by decide +kernel)
private theorem row5275 : Covered 5275 5276 :=
  one (certified_pair (j:=5275) (d:=417) p445462817 p445463651 (by decide +kernel))
private theorem p102397 : Nat.Prime 102397 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (23, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 (.cons p53 .nil))))) (by decide +kernel)
private theorem p1638353 : Nat.Prime 1638353 :=
  certified_prime (a:=3) (f:=[(2, 4), (102397, 1)]) (.cons p2 (.cons p102397 .nil)) (by decide +kernel)
private theorem p445632017 : Nat.Prime 445632017 :=
  certified_prime (a:=3) (f:=[(2, 4), (17, 1), (1638353, 1)]) (.cons p2 (.cons p17 (.cons p1638353 .nil))) (by decide +kernel)
private theorem p1229 : Nat.Prime 1229 :=
  certified_prime (a:=2) (f:=[(2, 2), (307, 1)]) (.cons p2 (.cons p307 .nil)) (by decide +kernel)
private theorem p9833 : Nat.Prime 9833 :=
  certified_prime (a:=3) (f:=[(2, 3), (1229, 1)]) (.cons p2 (.cons p1229 .nil)) (by decide +kernel)
private theorem p1081631 : Nat.Prime 1081631 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (11, 1), (9833, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p9833 .nil)))) (by decide +kernel)
private theorem p2163263 : Nat.Prime 2163263 :=
  certified_prime (a:=5) (f:=[(2, 1), (1081631, 1)]) (.cons p2 (.cons p1081631 .nil)) (by decide +kernel)
private theorem p445632179 : Nat.Prime 445632179 :=
  certified_prime (a:=2) (f:=[(2, 1), (103, 1), (2163263, 1)]) (.cons p2 (.cons p103 (.cons p2163263 .nil))) (by decide +kernel)
private theorem row5276 : Covered 5276 5277 :=
  one (certified_pair (j:=5276) (d:=81) p445632017 p445632179 (by decide +kernel))
private theorem p4517 : Nat.Prime 4517 :=
  certified_prime (a:=2) (f:=[(2, 2), (1129, 1)]) (.cons p2 (.cons p1129 .nil)) (by decide +kernel)
private theorem p2741 : Nat.Prime 2741 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (137, 1)]) (.cons p2 (.cons p5 (.cons p137 .nil))) (by decide +kernel)
private theorem p5483 : Nat.Prime 5483 :=
  certified_prime (a:=2) (f:=[(2, 1), (2741, 1)]) (.cons p2 (.cons p2741 .nil)) (by decide +kernel)
private theorem p445800799 : Nat.Prime 445800799 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (4517, 1), (5483, 1)]) (.cons p2 (.cons p3 (.cons p4517 (.cons p5483 .nil)))) (by decide +kernel)
private theorem p7759 : Nat.Prime 7759 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (431, 1)]) (.cons p2 (.cons p3 (.cons p431 .nil))) (by decide +kernel)
private theorem p5307157 : Nat.Prime 5307157 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (19, 1), (7759, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p7759 .nil)))) (by decide +kernel)
private theorem p445801189 : Nat.Prime 445801189 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (5307157, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p5307157 .nil)))) (by decide +kernel)
private theorem row5277 : Covered 5277 5278 :=
  one (certified_pair (j:=5277) (d:=195) p445800799 p445801189 (by decide +kernel))
private theorem p3313 : Nat.Prime 3313 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 2), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p3054587 : Nat.Prime 3054587 :=
  certified_prime (a:=2) (f:=[(2, 1), (461, 1), (3313, 1)]) (.cons p2 (.cons p461 (.cons p3313 .nil))) (by decide +kernel)
private theorem p445969703 : Nat.Prime 445969703 :=
  certified_prime (a:=5) (f:=[(2, 1), (73, 1), (3054587, 1)]) (.cons p2 (.cons p73 (.cons p3054587 .nil))) (by decide +kernel)
private theorem p3967 : Nat.Prime 3967 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (661, 1)]) (.cons p2 (.cons p3 (.cons p661 .nil))) (by decide +kernel)
private theorem p445970141 : Nat.Prime 445970141 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (7, 1), (11, 1), (73, 1), (3967, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p73 (.cons p3967 .nil)))))) (by decide +kernel)
private theorem row5278 : Covered 5278 5279 :=
  one (certified_pair (j:=5278) (d:=219) p445969703 p445970141 (by decide +kernel))
private theorem p1319 : Nat.Prime 1319 :=
  certified_prime (a:=13) (f:=[(2, 1), (659, 1)]) (.cons p2 (.cons p659 .nil)) (by decide +kernel)
private theorem p3983381 : Nat.Prime 3983381 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (151, 1), (1319, 1)]) (.cons p2 (.cons p5 (.cons p151 (.cons p1319 .nil)))) (by decide +kernel)
private theorem p31867049 : Nat.Prime 31867049 :=
  certified_prime (a:=3) (f:=[(2, 3), (3983381, 1)]) (.cons p2 (.cons p3983381 .nil)) (by decide +kernel)
private theorem p446138687 : Nat.Prime 446138687 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (31867049, 1)]) (.cons p2 (.cons p7 (.cons p31867049 .nil))) (by decide +kernel)
private theorem p2609 : Nat.Prime 2609 :=
  certified_prime (a:=3) (f:=[(2, 4), (163, 1)]) (.cons p2 (.cons p163 .nil)) (by decide +kernel)
private theorem p5870251 : Nat.Prime 5870251 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 3), (2609, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2609 .nil)))) (by decide +kernel)
private theorem p446139077 : Nat.Prime 446139077 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (5870251, 1)]) (.cons p2 (.cons p19 (.cons p5870251 .nil))) (by decide +kernel)
private theorem row5279 : Covered 5279 5280 :=
  one (certified_pair (j:=5279) (d:=195) p446138687 p446139077 (by decide +kernel))
private theorem p3187 : Nat.Prime 3187 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (59, 1)]) (.cons p2 (.cons p3 (.cons p59 .nil))) (by decide +kernel)
private theorem p2479487 : Nat.Prime 2479487 :=
  certified_prime (a:=5) (f:=[(2, 1), (389, 1), (3187, 1)]) (.cons p2 (.cons p389 (.cons p3187 .nil))) (by decide +kernel)
private theorem p446307661 : Nat.Prime 446307661 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (5, 1), (2479487, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2479487 .nil)))) (by decide +kernel)
private theorem p6007 : Nat.Prime 6007 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p13 .nil))))) (by decide +kernel)
private theorem p446308087 : Nat.Prime 446308087 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (29, 1), (61, 1), (6007, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 (.cons p61 (.cons p6007 .nil)))))) (by decide +kernel)
private theorem row5280 : Covered 5280 5281 :=
  one (certified_pair (j:=5280) (d:=213) p446307661 p446308087 (by decide +kernel))
private theorem p229433 : Nat.Prime 229433 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (17, 1), (241, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p241 .nil)))) (by decide +kernel)
private theorem p446476619 : Nat.Prime 446476619 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (139, 1), (229433, 1)]) (.cons p2 (.cons p7 (.cons p139 (.cons p229433 .nil)))) (by decide +kernel)
private theorem p2213 : Nat.Prime 2213 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (79, 1)]) (.cons p2 (.cons p7 (.cons p79 .nil))) (by decide +kernel)
private theorem p25219 : Nat.Prime 25219 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (467, 1)]) (.cons p2 (.cons p3 (.cons p467 .nil))) (by decide +kernel)
private theorem p446477177 : Nat.Prime 446477177 :=
  certified_prime (a:=3) (f:=[(2, 3), (2213, 1), (25219, 1)]) (.cons p2 (.cons p2213 (.cons p25219 .nil))) (by decide +kernel)
private theorem row5281 : Covered 5281 5282 :=
  one (certified_pair (j:=5281) (d:=279) p446476619 p446477177 (by decide +kernel))
private theorem p223322909 : Nat.Prime 223322909 :=
  certified_prime (a:=2) (f:=[(2, 2), (43, 1), (691, 1), (1879, 1)]) (.cons p2 (.cons p43 (.cons p691 (.cons p1879 .nil)))) (by decide +kernel)
private theorem p446645819 : Nat.Prime 446645819 :=
  certified_prime (a:=2) (f:=[(2, 1), (223322909, 1)]) (.cons p2 (.cons p223322909 .nil)) (by decide +kernel)
private theorem p34231 : Nat.Prime 34231 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (163, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p163 .nil))))) (by decide +kernel)
private theorem p446646089 : Nat.Prime 446646089 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (233, 1), (34231, 1)]) (.cons p2 (.cons p7 (.cons p233 (.cons p34231 .nil)))) (by decide +kernel)
private theorem row5282 : Covered 5282 5283 :=
  one (certified_pair (j:=5282) (d:=135) p446645819 p446646089 (by decide +kernel))
private theorem p2969 : Nat.Prime 2969 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (53, 1)]) (.cons p2 (.cons p7 (.cons p53 .nil))) (by decide +kernel)
private theorem p5939 : Nat.Prime 5939 :=
  certified_prime (a:=2) (f:=[(2, 1), (2969, 1)]) (.cons p2 (.cons p2969 .nil)) (by decide +kernel)
private theorem p1567 : Nat.Prime 1567 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p6269 : Nat.Prime 6269 :=
  certified_prime (a:=2) (f:=[(2, 2), (1567, 1)]) (.cons p2 (.cons p1567 .nil)) (by decide +kernel)
private theorem p12539 : Nat.Prime 12539 :=
  certified_prime (a:=2) (f:=[(2, 1), (6269, 1)]) (.cons p2 (.cons p6269 .nil)) (by decide +kernel)
private theorem p446814727 : Nat.Prime 446814727 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5939, 1), (12539, 1)]) (.cons p2 (.cons p3 (.cons p5939 (.cons p12539 .nil)))) (by decide +kernel)
private theorem p14321 : Nat.Prime 14321 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (179, 1)]) (.cons p2 (.cons p5 (.cons p179 .nil))) (by decide +kernel)
private theorem p2864201 : Nat.Prime 2864201 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (14321, 1)]) (.cons p2 (.cons p5 (.cons p14321 .nil))) (by decide +kernel)
private theorem p446815357 : Nat.Prime 446815357 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (2864201, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p2864201 .nil)))) (by decide +kernel)
private theorem row5283 : Covered 5283 5284 :=
  one (certified_pair (j:=5283) (d:=315) p446814727 p446815357 (by decide +kernel))
private theorem p967 : Nat.Prime 967 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 .nil)))) (by decide +kernel)
private theorem p15473 : Nat.Prime 15473 :=
  certified_prime (a:=3) (f:=[(2, 4), (967, 1)]) (.cons p2 (.cons p967 .nil)) (by decide +kernel)
private theorem p4858523 : Nat.Prime 4858523 :=
  certified_prime (a:=2) (f:=[(2, 1), (157, 1), (15473, 1)]) (.cons p2 (.cons p157 (.cons p15473 .nil))) (by decide +kernel)
private theorem p446984117 : Nat.Prime 446984117 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 1), (4858523, 1)]) (.cons p2 (.cons p23 (.cons p4858523 .nil))) (by decide +kernel)
private theorem p1381 : Nat.Prime 1381 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 .nil)))) (by decide +kernel)
private theorem p8287 : Nat.Prime 8287 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1381, 1)]) (.cons p2 (.cons p3 (.cons p1381 .nil))) (by decide +kernel)
private theorem p446984207 : Nat.Prime 446984207 :=
  certified_prime (a:=5) (f:=[(2, 1), (149, 1), (181, 1), (8287, 1)]) (.cons p2 (.cons p149 (.cons p181 (.cons p8287 .nil)))) (by decide +kernel)
private theorem row5284 : Covered 5284 5285 :=
  one (certified_pair (j:=5284) (d:=45) p446984117 p446984207 (by decide +kernel))
private theorem p3299 : Nat.Prime 3299 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (97, 1)]) (.cons p2 (.cons p17 (.cons p97 .nil))) (by decide +kernel)
private theorem p6599 : Nat.Prime 6599 :=
  certified_prime (a:=13) (f:=[(2, 1), (3299, 1)]) (.cons p2 (.cons p3299 .nil)) (by decide +kernel)
private theorem p92387 : Nat.Prime 92387 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (6599, 1)]) (.cons p2 (.cons p7 (.cons p6599 .nil))) (by decide +kernel)
private theorem p4065029 : Nat.Prime 4065029 :=
  certified_prime (a:=7) (f:=[(2, 2), (11, 1), (92387, 1)]) (.cons p2 (.cons p11 (.cons p92387 .nil))) (by decide +kernel)
private theorem p447153191 : Nat.Prime 447153191 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (11, 1), (4065029, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p4065029 .nil)))) (by decide +kernel)
private theorem p2003 : Nat.Prime 2003 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p4007 : Nat.Prime 4007 :=
  certified_prime (a:=5) (f:=[(2, 1), (2003, 1)]) (.cons p2 (.cons p2003 .nil)) (by decide +kernel)
private theorem p104183 : Nat.Prime 104183 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (4007, 1)]) (.cons p2 (.cons p13 (.cons p4007 .nil))) (by decide +kernel)
private theorem p447153437 : Nat.Prime 447153437 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (37, 1), (104183, 1)]) (.cons p2 (.cons p29 (.cons p37 (.cons p104183 .nil)))) (by decide +kernel)
private theorem row5285 : Covered 5285 5286 :=
  one (certified_pair (j:=5285) (d:=123) p447153191 p447153437 (by decide +kernel))
private theorem p2027 : Nat.Prime 2027 :=
  certified_prime (a:=2) (f:=[(2, 1), (1013, 1)]) (.cons p2 (.cons p1013 .nil)) (by decide +kernel)
private theorem p121621 : Nat.Prime 121621 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (2027, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2027 .nil)))) (by decide +kernel)
private theorem p447322039 : Nat.Prime 447322039 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (613, 1), (121621, 1)]) (.cons p2 (.cons p3 (.cons p613 (.cons p121621 .nil)))) (by decide +kernel)
private theorem p7159 : Nat.Prime 7159 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1193, 1)]) (.cons p2 (.cons p3 (.cons p1193 .nil))) (by decide +kernel)
private theorem p447322957 : Nat.Prime 447322957 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (41, 1), (127, 1), (7159, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p127 (.cons p7159 .nil))))) (by decide +kernel)
private theorem row5286 : Covered 5286 5287 :=
  one (certified_pair (j:=5286) (d:=459) p447322039 p447322957 (by decide +kernel))
private theorem p1124351 : Nat.Prime 1124351 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (113, 1), (199, 1)]) (.cons p2 (.cons p5 (.cons p113 (.cons p199 .nil)))) (by decide +kernel)
private theorem p447491699 : Nat.Prime 447491699 :=
  certified_prime (a:=2) (f:=[(2, 1), (199, 1), (1124351, 1)]) (.cons p2 (.cons p199 (.cons p1124351 .nil))) (by decide +kernel)
private theorem p3613 : Nat.Prime 3613 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p43 .nil)))) (by decide +kernel)
private theorem p7741 : Nat.Prime 7741 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 2), (5, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43 .nil)))) (by decide +kernel)
private theorem p447491729 : Nat.Prime 447491729 :=
  certified_prime (a:=3) (f:=[(2, 4), (3613, 1), (7741, 1)]) (.cons p2 (.cons p3613 (.cons p7741 .nil))) (by decide +kernel)
private theorem row5287 : Covered 5287 5288 :=
  one (certified_pair (j:=5287) (d:=15) p447491699 p447491729 (by decide +kernel))
private theorem p44766091 : Nat.Prime 44766091 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (19, 1), (47, 1), (557, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p47 (.cons p557 .nil)))))) (by decide +kernel)
private theorem p447660911 : Nat.Prime 447660911 :=
  certified_prime (a:=22) (f:=[(2, 1), (5, 1), (44766091, 1)]) (.cons p2 (.cons p5 (.cons p44766091 .nil))) (by decide +kernel)
private theorem p110917 : Nat.Prime 110917 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 3), (13, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p79 .nil)))) (by decide +kernel)
private theorem p447661013 : Nat.Prime 447661013 :=
  certified_prime (a:=2) (f:=[(2, 2), (1009, 1), (110917, 1)]) (.cons p2 (.cons p1009 (.cons p110917 .nil))) (by decide +kernel)
private theorem row5288 : Covered 5288 5289 :=
  one (certified_pair (j:=5288) (d:=51) p447660911 p447661013 (by decide +kernel))
private theorem p3041 : Nat.Prime 3041 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (19, 1)]) (.cons p2 (.cons p5 (.cons p19 .nil))) (by decide +kernel)
private theorem p37319153 : Nat.Prime 37319153 :=
  certified_prime (a:=3) (f:=[(2, 4), (13, 1), (59, 1), (3041, 1)]) (.cons p2 (.cons p13 (.cons p59 (.cons p3041 .nil)))) (by decide +kernel)
private theorem p74638307 : Nat.Prime 74638307 :=
  certified_prime (a:=2) (f:=[(2, 1), (37319153, 1)]) (.cons p2 (.cons p37319153 .nil)) (by decide +kernel)
private theorem p447829843 : Nat.Prime 447829843 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (74638307, 1)]) (.cons p2 (.cons p3 (.cons p74638307 .nil))) (by decide +kernel)
private theorem p207329 : Nat.Prime 207329 :=
  certified_prime (a:=3) (f:=[(2, 5), (11, 1), (19, 1), (31, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p31 .nil)))) (by decide +kernel)
private theorem p447830641 : Nat.Prime 447830641 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 3), (5, 1), (207329, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p207329 .nil)))) (by decide +kernel)
private theorem row5289 : Covered 5289 5290 :=
  one (certified_pair (j:=5289) (d:=399) p447829843 p447830641 (by decide +kernel))
private theorem p17230751 : Nat.Prime 17230751 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 3), (157, 1), (439, 1)]) (.cons p2 (.cons p5 (.cons p157 (.cons p439 .nil)))) (by decide +kernel)
private theorem p447999527 : Nat.Prime 447999527 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (17230751, 1)]) (.cons p2 (.cons p13 (.cons p17230751 .nil))) (by decide +kernel)
private theorem p799999 : Nat.Prime 799999 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (151, 1), (883, 1)]) (.cons p2 (.cons p3 (.cons p151 (.cons p883 .nil)))) (by decide +kernel)
private theorem p3199997 : Nat.Prime 3199997 :=
  certified_prime (a:=2) (f:=[(2, 2), (799999, 1)]) (.cons p2 (.cons p799999 .nil)) (by decide +kernel)
private theorem p447999581 : Nat.Prime 447999581 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (3199997, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p3199997 .nil)))) (by decide +kernel)
private theorem row5290 : Covered 5290 5291 :=
  one (certified_pair (j:=5290) (d:=27) p447999527 p447999581 (by decide +kernel))
private theorem p448168757 : Nat.Prime 448168757 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (17, 1), (71, 1), (89, 1), (149, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p71 (.cons p89 (.cons p149 .nil)))))) (by decide +kernel)
private theorem p311 : Nat.Prime 311 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (31, 1)]) (.cons p2 (.cons p5 (.cons p31 .nil))) (by decide +kernel)
private theorem p2347 : Nat.Prime 2347 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p23 .nil)))) (by decide +kernel)
private theorem p448169039 : Nat.Prime 448169039 :=
  certified_prime (a:=13) (f:=[(2, 1), (307, 1), (311, 1), (2347, 1)]) (.cons p2 (.cons p307 (.cons p311 (.cons p2347 .nil)))) (by decide +kernel)
private theorem row5291 : Covered 5291 5292 :=
  one (certified_pair (j:=5291) (d:=141) p448168757 p448169039 (by decide +kernel))
private theorem p853 : Nat.Prime 853 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p71 .nil))) (by decide +kernel)
private theorem p511801 : Nat.Prime 511801 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 2), (853, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p853 .nil)))) (by decide +kernel)
private theorem p448337677 : Nat.Prime 448337677 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (73, 1), (511801, 1)]) (.cons p2 (.cons p3 (.cons p73 (.cons p511801 .nil)))) (by decide +kernel)
private theorem p711649 : Nat.Prime 711649 :=
  certified_prime (a:=17) (f:=[(2, 5), (3, 2), (7, 1), (353, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p353 .nil)))) (by decide +kernel)
private theorem p448338871 : Nat.Prime 448338871 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (7, 1), (711649, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p711649 .nil))))) (by decide +kernel)
private theorem row5292 : Covered 5292 5293 :=
  one (certified_pair (j:=5292) (d:=597) p448337677 p448338871 (by decide +kernel))
private theorem p44850721 : Nat.Prime 44850721 :=
  certified_prime (a:=21) (f:=[(2, 5), (3, 1), (5, 1), (41, 1), (43, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 (.cons p43 (.cons p53 .nil)))))) (by decide +kernel)
private theorem p448507211 : Nat.Prime 448507211 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (44850721, 1)]) (.cons p2 (.cons p5 (.cons p44850721 .nil))) (by decide +kernel)
private theorem p1619 : Nat.Prime 1619 :=
  certified_prime (a:=2) (f:=[(2, 1), (809, 1)]) (.cons p2 (.cons p809 .nil)) (by decide +kernel)
private theorem p71237 : Nat.Prime 71237 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (1619, 1)]) (.cons p2 (.cons p11 (.cons p1619 .nil))) (by decide +kernel)
private theorem p448508153 : Nat.Prime 448508153 :=
  certified_prime (a:=3) (f:=[(2, 3), (787, 1), (71237, 1)]) (.cons p2 (.cons p787 (.cons p71237 .nil))) (by decide +kernel)
private theorem row5293 : Covered 5293 5294 :=
  one (certified_pair (j:=5293) (d:=471) p448507211 p448508153 (by decide +kernel))
private theorem p1559 : Nat.Prime 1559 :=
  certified_prime (a:=19) (f:=[(2, 1), (19, 1), (41, 1)]) (.cons p2 (.cons p19 (.cons p41 .nil))) (by decide +kernel)
private theorem p448677083 : Nat.Prime 448677083 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (61, 1), (337, 1), (1559, 1)]) (.cons p2 (.cons p7 (.cons p61 (.cons p337 (.cons p1559 .nil))))) (by decide +kernel)
private theorem p331 : Nat.Prime 331 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p11216929 : Nat.Prime 11216929 :=
  certified_prime (a:=14) (f:=[(2, 5), (3, 1), (331, 1), (353, 1)]) (.cons p2 (.cons p3 (.cons p331 (.cons p353 .nil)))) (by decide +kernel)
private theorem p448677161 : Nat.Prime 448677161 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (11216929, 1)]) (.cons p2 (.cons p5 (.cons p11216929 .nil))) (by decide +kernel)
private theorem row5294 : Covered 5294 5295 :=
  one (certified_pair (j:=5294) (d:=39) p448677083 p448677161 (by decide +kernel))
private theorem p24935921 : Nat.Prime 24935921 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (353, 1), (883, 1)]) (.cons p2 (.cons p5 (.cons p353 (.cons p883 .nil)))) (by decide +kernel)
private theorem p448846579 : Nat.Prime 448846579 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (24935921, 1)]) (.cons p2 (.cons p3 (.cons p24935921 .nil))) (by decide +kernel)
private theorem p1335853 : Nat.Prime 1335853 :=
  certified_prime (a:=11) (f:=[(2, 2), (3, 4), (7, 1), (19, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p31 .nil))))) (by decide +kernel)
private theorem p448846609 : Nat.Prime 448846609 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (7, 1), (1335853, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1335853 .nil)))) (by decide +kernel)
private theorem row5295 : Covered 5295 5296 :=
  one (certified_pair (j:=5295) (d:=15) p448846579 p448846609 (by decide +kernel))
private theorem p16073 : Nat.Prime 16073 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 2), (41, 1)]) (.cons p2 (.cons p7 (.cons p41 .nil))) (by decide +kernel)
private theorem p1157257 : Nat.Prime 1157257 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (16073, 1)]) (.cons p2 (.cons p3 (.cons p16073 .nil))) (by decide +kernel)
private theorem p449015717 : Nat.Prime 449015717 :=
  certified_prime (a:=2) (f:=[(2, 2), (97, 1), (1157257, 1)]) (.cons p2 (.cons p97 (.cons p1157257 .nil))) (by decide +kernel)
private theorem p7193 : Nat.Prime 7193 :=
  certified_prime (a:=3) (f:=[(2, 3), (29, 1), (31, 1)]) (.cons p2 (.cons p29 (.cons p31 .nil))) (by decide +kernel)
private theorem p733687 : Nat.Prime 733687 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (7193, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p7193 .nil)))) (by decide +kernel)
private theorem p13206367 : Nat.Prime 13206367 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 2), (733687, 1)]) (.cons p2 (.cons p3 (.cons p733687 .nil))) (by decide +kernel)
private theorem p449016479 : Nat.Prime 449016479 :=
  certified_prime (a:=7) (f:=[(2, 1), (17, 1), (13206367, 1)]) (.cons p2 (.cons p17 (.cons p13206367 .nil))) (by decide +kernel)
private theorem row5296 : Covered 5296 5297 :=
  one (certified_pair (j:=5296) (d:=381) p449015717 p449016479 (by decide +kernel))
private theorem p8167 : Nat.Prime 8167 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1361, 1)]) (.cons p2 (.cons p3 (.cons p1361 .nil))) (by decide +kernel)
private theorem p449185001 : Nat.Prime 449185001 :=
  certified_prime (a:=7) (f:=[(2, 3), (5, 4), (11, 1), (8167, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p8167 .nil)))) (by decide +kernel)
private theorem p21839 : Nat.Prime 21839 :=
  certified_prime (a:=11) (f:=[(2, 1), (61, 1), (179, 1)]) (.cons p2 (.cons p61 (.cons p179 .nil))) (by decide +kernel)
private theorem p262069 : Nat.Prime 262069 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (21839, 1)]) (.cons p2 (.cons p3 (.cons p21839 .nil))) (by decide +kernel)
private theorem p449186267 : Nat.Prime 449186267 :=
  certified_prime (a:=2) (f:=[(2, 1), (857, 1), (262069, 1)]) (.cons p2 (.cons p857 (.cons p262069 .nil))) (by decide +kernel)
private theorem row5297 : Covered 5297 5298 :=
  one (certified_pair (j:=5297) (d:=633) p449185001 p449186267 (by decide +kernel))
private theorem p449354671 : Nat.Prime 449354671 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (41, 1), (53, 1), (61, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 (.cons p53 (.cons p61 (.cons p113 .nil))))))) (by decide +kernel)
private theorem p8093 : Nat.Prime 8093 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (17, 2)]) (.cons p2 (.cons p7 (.cons p17 .nil))) (by decide +kernel)
private theorem p449355733 : Nat.Prime 449355733 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (661, 1), (8093, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p661 (.cons p8093 .nil))))) (by decide +kernel)
private theorem row5298 : Covered 5298 5299 :=
  one (certified_pair (j:=5298) (d:=531) p449354671 p449355733 (by decide +kernel))
private theorem p588383 : Nat.Prime 588383 :=
  certified_prime (a:=5) (f:=[(2, 1), (109, 1), (2699, 1)]) (.cons p2 (.cons p109 (.cons p2699 .nil))) (by decide +kernel)
private theorem p449524613 : Nat.Prime 449524613 :=
  certified_prime (a:=2) (f:=[(2, 2), (191, 1), (588383, 1)]) (.cons p2 (.cons p191 (.cons p588383 .nil))) (by decide +kernel)
private theorem p2365921 : Nat.Prime 2365921 :=
  certified_prime (a:=14) (f:=[(2, 5), (3, 2), (5, 1), (31, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 (.cons p53 .nil))))) (by decide +kernel)
private theorem p449524991 : Nat.Prime 449524991 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (19, 1), (2365921, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p2365921 .nil)))) (by decide +kernel)
private theorem row5299 : Covered 5299 5300 :=
  one (certified_pair (j:=5299) (d:=189) p449524613 p449524991 (by decide +kernel))
private theorem p1123 : Nat.Prime 1123 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 .nil)))) (by decide +kernel)
private theorem p44969413 : Nat.Prime 44969413 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (47, 1), (71, 1), (1123, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p71 (.cons p1123 .nil))))) (by decide +kernel)
private theorem p449694131 : Nat.Prime 449694131 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (44969413, 1)]) (.cons p2 (.cons p5 (.cons p44969413 .nil))) (by decide +kernel)
private theorem p2437 : Nat.Prime 2437 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 .nil)))) (by decide +kernel)
private theorem p449694737 : Nat.Prime 449694737 :=
  certified_prime (a:=3) (f:=[(2, 4), (19, 1), (607, 1), (2437, 1)]) (.cons p2 (.cons p19 (.cons p607 (.cons p2437 .nil)))) (by decide +kernel)
private theorem row5300 : Covered 5300 5301 :=
  one (certified_pair (j:=5300) (d:=303) p449694131 p449694737 (by decide +kernel))
private theorem p70867 : Nat.Prime 70867 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (31, 1), (127, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p127 .nil)))) (by decide +kernel)
private theorem p449863717 : Nat.Prime 449863717 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (23, 2), (70867, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p70867 .nil)))) (by decide +kernel)
private theorem p3463 : Nat.Prime 3463 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (577, 1)]) (.cons p2 (.cons p3 (.cons p577 .nil))) (by decide +kernel)
private theorem p449864479 : Nat.Prime 449864479 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (1031, 1), (3463, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1031 (.cons p3463 .nil))))) (by decide +kernel)
private theorem row5301 : Covered 5301 5302 :=
  one (certified_pair (j:=5301) (d:=381) p449863717 p449864479 (by decide +kernel))
private theorem p71593 : Nat.Prime 71593 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (19, 1), (157, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p157 .nil)))) (by decide +kernel)
private theorem p450033599 : Nat.Prime 450033599 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (449, 1), (71593, 1)]) (.cons p2 (.cons p7 (.cons p449 (.cons p71593 .nil)))) (by decide +kernel)
private theorem p1973 : Nat.Prime 1973 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (29, 1)]) (.cons p2 (.cons p17 (.cons p29 .nil))) (by decide +kernel)
private theorem p781309 : Nat.Prime 781309 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (11, 1), (1973, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p1973 .nil)))) (by decide +kernel)
private theorem p112508497 : Nat.Prime 112508497 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 2), (781309, 1)]) (.cons p2 (.cons p3 (.cons p781309 .nil))) (by decide +kernel)
private theorem p450033989 : Nat.Prime 450033989 :=
  certified_prime (a:=2) (f:=[(2, 2), (112508497, 1)]) (.cons p2 (.cons p112508497 .nil)) (by decide +kernel)
private theorem row5302 : Covered 5302 5303 :=
  one (certified_pair (j:=5302) (d:=195) p450033599 p450033989 (by decide +kernel))
private theorem p911 : Nat.Prime 911 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p3209 : Nat.Prime 3209 :=
  certified_prime (a:=3) (f:=[(2, 3), (401, 1)]) (.cons p2 (.cons p401 .nil)) (by decide +kernel)
private theorem p450203447 : Nat.Prime 450203447 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (11, 1), (911, 1), (3209, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p911 (.cons p3209 .nil))))) (by decide +kernel)
private theorem p20441 : Nat.Prime 20441 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (7, 1), (73, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p73 .nil)))) (by decide +kernel)
private theorem p40883 : Nat.Prime 40883 :=
  certified_prime (a:=2) (f:=[(2, 1), (20441, 1)]) (.cons p2 (.cons p20441 .nil)) (by decide +kernel)
private theorem p450203597 : Nat.Prime 450203597 :=
  certified_prime (a:=2) (f:=[(2, 2), (2753, 1), (40883, 1)]) (.cons p2 (.cons p2753 (.cons p40883 .nil))) (by decide +kernel)
private theorem row5303 : Covered 5303 5304 :=
  one (certified_pair (j:=5303) (d:=75) p450203447 p450203597 (by decide +kernel))
private theorem p24097 : Nat.Prime 24097 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (251, 1)]) (.cons p2 (.cons p3 (.cons p251 .nil))) (by decide +kernel)
private theorem p450372931 : Nat.Prime 450372931 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (89, 1), (24097, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p89 (.cons p24097 .nil)))))) (by decide +kernel)
private theorem p73303 : Nat.Prime 73303 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (19, 1), (643, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p643 .nil)))) (by decide +kernel)
private theorem p450373633 : Nat.Prime 450373633 :=
  certified_prime (a:=5) (f:=[(2, 11), (3, 1), (73303, 1)]) (.cons p2 (.cons p3 (.cons p73303 .nil))) (by decide +kernel)
private theorem row5304 : Covered 5304 5305 :=
  one (certified_pair (j:=5304) (d:=351) p450372931 p450373633 (by decide +kernel))
private theorem p18397 : Nat.Prime 18397 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (7, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p73 .nil)))) (by decide +kernel)
private theorem p450542531 : Nat.Prime 450542531 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (31, 1), (79, 1), (18397, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p79 (.cons p18397 .nil))))) (by decide +kernel)
private theorem p450543617 : Nat.Prime 450543617 :=
  certified_prime (a:=3) (f:=[(2, 14), (107, 1), (257, 1)]) (.cons p2 (.cons p107 (.cons p257 .nil))) (by decide +kernel)
private theorem row5305 : Covered 5305 5306 :=
  one (certified_pair (j:=5305) (d:=543) p450542531 p450543617 (by decide +kernel))
private theorem p6883 : Nat.Prime 6883 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (31, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p37 .nil)))) (by decide +kernel)
private theorem p450712607 : Nat.Prime 450712607 :=
  certified_prime (a:=5) (f:=[(2, 1), (29, 1), (1129, 1), (6883, 1)]) (.cons p2 (.cons p29 (.cons p1129 (.cons p6883 .nil)))) (by decide +kernel)
private theorem p3499 : Nat.Prime 3499 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p53 .nil)))) (by decide +kernel)
private theorem p1789 : Nat.Prime 1789 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (149, 1)]) (.cons p2 (.cons p3 (.cons p149 .nil))) (by decide +kernel)
private theorem p32203 : Nat.Prime 32203 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (1789, 1)]) (.cons p2 (.cons p3 (.cons p1789 .nil))) (by decide +kernel)
private theorem p450713189 : Nat.Prime 450713189 :=
  certified_prime (a:=2) (f:=[(2, 2), (3499, 1), (32203, 1)]) (.cons p2 (.cons p3499 (.cons p32203 .nil))) (by decide +kernel)
private theorem row5306 : Covered 5306 5307 :=
  one (certified_pair (j:=5306) (d:=291) p450712607 p450713189 (by decide +kernel))
private theorem p17359 : Nat.Prime 17359 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (263, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p263 .nil)))) (by decide +kernel)
private theorem p450882667 : Nat.Prime 450882667 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (13, 1), (37, 1), (17359, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p37 (.cons p17359 .nil))))) (by decide +kernel)
private theorem p221021 : Nat.Prime 221021 :=
  certified_prime (a:=7) (f:=[(2, 2), (5, 1), (43, 1), (257, 1)]) (.cons p2 (.cons p5 (.cons p43 (.cons p257 .nil)))) (by decide +kernel)
private theorem p450882841 : Nat.Prime 450882841 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (5, 1), (17, 1), (221021, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p221021 .nil))))) (by decide +kernel)
private theorem row5307 : Covered 5307 5308 :=
  one (certified_pair (j:=5307) (d:=87) p450882667 p450882841 (by decide +kernel))
private theorem p2255263 : Nat.Prime 2255263 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (19, 1), (73, 1), (271, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p73 (.cons p271 .nil))))) (by decide +kernel)
private theorem p22552631 : Nat.Prime 22552631 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (2255263, 1)]) (.cons p2 (.cons p5 (.cons p2255263 .nil))) (by decide +kernel)
private theorem p451052621 : Nat.Prime 451052621 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (22552631, 1)]) (.cons p2 (.cons p5 (.cons p22552631 .nil))) (by decide +kernel)
private theorem p547 : Nat.Prime 547 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p538249 : Nat.Prime 538249 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (41, 1), (547, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p547 .nil)))) (by decide +kernel)
private theorem p451052663 : Nat.Prime 451052663 :=
  certified_prime (a:=5) (f:=[(2, 1), (419, 1), (538249, 1)]) (.cons p2 (.cons p419 (.cons p538249 .nil))) (by decide +kernel)
private theorem row5308 : Covered 5308 5309 :=
  one (certified_pair (j:=5308) (d:=21) p451052621 p451052663 (by decide +kernel))
private theorem p1061 : Nat.Prime 1061 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (53, 1)]) (.cons p2 (.cons p5 (.cons p53 .nil))) (by decide +kernel)
private theorem p4700231 : Nat.Prime 4700231 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (443, 1), (1061, 1)]) (.cons p2 (.cons p5 (.cons p443 (.cons p1061 .nil)))) (by decide +kernel)
private theorem p28201387 : Nat.Prime 28201387 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (4700231, 1)]) (.cons p2 (.cons p3 (.cons p4700231 .nil))) (by decide +kernel)
private theorem p451222193 : Nat.Prime 451222193 :=
  certified_prime (a:=3) (f:=[(2, 4), (28201387, 1)]) (.cons p2 (.cons p28201387 .nil)) (by decide +kernel)
private theorem p154001 : Nat.Prime 154001 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 3), (7, 1), (11, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p451222931 : Nat.Prime 451222931 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (293, 1), (154001, 1)]) (.cons p2 (.cons p5 (.cons p293 (.cons p154001 .nil)))) (by decide +kernel)
private theorem row5309 : Covered 5309 5310 :=
  one (certified_pair (j:=5309) (d:=369) p451222193 p451222931 (by decide +kernel))
private theorem p4817 : Nat.Prime 4817 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (43, 1)]) (.cons p2 (.cons p7 (.cons p43 .nil))) (by decide +kernel)
private theorem p549139 : Nat.Prime 549139 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (19, 1), (4817, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p4817 .nil)))) (by decide +kernel)
private theorem p451392259 : Nat.Prime 451392259 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (137, 1), (549139, 1)]) (.cons p2 (.cons p3 (.cons p137 (.cons p549139 .nil)))) (by decide +kernel)
private theorem p451392769 : Nat.Prime 451392769 :=
  certified_prime (a:=19) (f:=[(2, 8), (3, 2), (107, 1), (1831, 1)]) (.cons p2 (.cons p3 (.cons p107 (.cons p1831 .nil)))) (by decide +kernel)
private theorem row5310 : Covered 5310 5311 :=
  one (certified_pair (j:=5310) (d:=255) p451392259 p451392769 (by decide +kernel))
private theorem p451562327 : Nat.Prime 451562327 :=
  certified_prime (a:=5) (f:=[(2, 1), (89, 1), (1531, 1), (1657, 1)]) (.cons p2 (.cons p89 (.cons p1531 (.cons p1657 .nil)))) (by decide +kernel)
private theorem p127849 : Nat.Prime 127849 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (7, 1), (761, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p761 .nil)))) (by decide +kernel)
private theorem p451562669 : Nat.Prime 451562669 :=
  certified_prime (a:=2) (f:=[(2, 2), (883, 1), (127849, 1)]) (.cons p2 (.cons p883 (.cons p127849 .nil))) (by decide +kernel)
private theorem row5311 : Covered 5311 5312 :=
  one (certified_pair (j:=5311) (d:=171) p451562327 p451562669 (by decide +kernel))
private theorem p4153 : Nat.Prime 4153 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (173, 1)]) (.cons p2 (.cons p3 (.cons p173 .nil))) (by decide +kernel)
private theorem p24919 : Nat.Prime 24919 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (4153, 1)]) (.cons p2 (.cons p3 (.cons p4153 .nil))) (by decide +kernel)
private theorem p10266629 : Nat.Prime 10266629 :=
  certified_prime (a:=2) (f:=[(2, 2), (103, 1), (24919, 1)]) (.cons p2 (.cons p103 (.cons p24919 .nil))) (by decide +kernel)
private theorem p451731677 : Nat.Prime 451731677 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (10266629, 1)]) (.cons p2 (.cons p11 (.cons p10266629 .nil))) (by decide +kernel)
private theorem p451733351 : Nat.Prime 451733351 :=
  certified_prime (a:=29) (f:=[(2, 1), (5, 2), (17, 1), (179, 1), (2969, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p179 (.cons p2969 .nil))))) (by decide +kernel)
private theorem row5312 : Covered 5312 5313 :=
  one (certified_pair (j:=5312) (d:=837) p451731677 p451733351 (by decide +kernel))
private theorem p20149 : Nat.Prime 20149 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (23, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p73 .nil)))) (by decide +kernel)
private theorem p846259 : Nat.Prime 846259 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (20149, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p20149 .nil)))) (by decide +kernel)
private theorem p451902307 : Nat.Prime 451902307 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (89, 1), (846259, 1)]) (.cons p2 (.cons p3 (.cons p89 (.cons p846259 .nil)))) (by decide +kernel)
private theorem p463 : Nat.Prime 463 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p451902817 : Nat.Prime 451902817 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 2), (463, 1), (3389, 1)]) (.cons p2 (.cons p3 (.cons p463 (.cons p3389 .nil)))) (by decide +kernel)
private theorem row5313 : Covered 5313 5314 :=
  one (certified_pair (j:=5313) (d:=255) p451902307 p451902817 (by decide +kernel))
private theorem p452072321 : Nat.Prime 452072321 :=
  certified_prime (a:=11) (f:=[(2, 7), (5, 1), (7, 1), (19, 1), (47, 1), (113, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p19 (.cons p47 (.cons p113 .nil)))))) (by decide +kernel)
private theorem p349 : Nat.Prime 349 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p452072963 : Nat.Prime 452072963 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (97, 1), (349, 1), (607, 1)]) (.cons p2 (.cons p11 (.cons p97 (.cons p349 (.cons p607 .nil))))) (by decide +kernel)
private theorem row5314 : Covered 5314 5315 :=
  one (certified_pair (j:=5314) (d:=321) p452072321 p452072963 (by decide +kernel))
private theorem p5581 : Nat.Prime 5581 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (5, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 .nil)))) (by decide +kernel)
private theorem p156269 : Nat.Prime 156269 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (5581, 1)]) (.cons p2 (.cons p7 (.cons p5581 .nil))) (by decide +kernel)
private theorem p452242487 : Nat.Prime 452242487 :=
  certified_prime (a:=5) (f:=[(2, 1), (1447, 1), (156269, 1)]) (.cons p2 (.cons p1447 (.cons p156269 .nil))) (by decide +kernel)
private theorem p452243021 : Nat.Prime 452243021 :=
  certified_prime (a:=10) (f:=[(2, 2), (5, 1), (23, 1), (61, 1), (71, 1), (227, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p61 (.cons p71 (.cons p227 .nil)))))) (by decide +kernel)
private theorem row5315 : Covered 5315 5316 :=
  one (certified_pair (j:=5315) (d:=267) p452242487 p452243021 (by decide +kernel))
private theorem p9133 : Nat.Prime 9133 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (761, 1)]) (.cons p2 (.cons p3 (.cons p761 .nil))) (by decide +kernel)
private theorem p1753537 : Nat.Prime 1753537 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1), (9133, 1)]) (.cons p2 (.cons p3 (.cons p9133 .nil))) (by decide +kernel)
private theorem p452412547 : Nat.Prime 452412547 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 1), (43, 1), (1753537, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p1753537 .nil)))) (by decide +kernel)
private theorem p19801 : Nat.Prime 19801 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 2), (5, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p452413249 : Nat.Prime 452413249 :=
  certified_prime (a:=11) (f:=[(2, 6), (3, 1), (7, 1), (17, 1), (19801, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p19801 .nil))))) (by decide +kernel)
private theorem row5316 : Covered 5316 5317 :=
  one (certified_pair (j:=5316) (d:=351) p452412547 p452413249 (by decide +kernel))
private theorem p463711 : Nat.Prime 463711 :=
  certified_prime (a:=15) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (29, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p29 (.cons p41 .nil)))))) (by decide +kernel)
private theorem p452581937 : Nat.Prime 452581937 :=
  certified_prime (a:=3) (f:=[(2, 4), (61, 1), (463711, 1)]) (.cons p2 (.cons p61 (.cons p463711 .nil))) (by decide +kernel)
private theorem p3851 : Nat.Prime 3851 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (7, 1), (11, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p30809 : Nat.Prime 30809 :=
  certified_prime (a:=3) (f:=[(2, 3), (3851, 1)]) (.cons p2 (.cons p3851 .nil)) (by decide +kernel)
private theorem p452584211 : Nat.Prime 452584211 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (13, 1), (113, 1), (30809, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p113 (.cons p30809 .nil))))) (by decide +kernel)
private theorem row5317 : Covered 5317 5318 :=
  one (certified_pair (j:=5317) (d:=1137) p452581937 p452584211 (by decide +kernel))
private theorem p64679 : Nat.Prime 64679 :=
  certified_prime (a:=17) (f:=[(2, 1), (73, 1), (443, 1)]) (.cons p2 (.cons p73 (.cons p443 .nil))) (by decide +kernel)
private theorem p9055061 : Nat.Prime 9055061 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (64679, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p64679 .nil)))) (by decide +kernel)
private theorem p452753051 : Nat.Prime 452753051 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (9055061, 1)]) (.cons p2 (.cons p5 (.cons p9055061 .nil))) (by decide +kernel)
private theorem p5231 : Nat.Prime 5231 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (523, 1)]) (.cons p2 (.cons p5 (.cons p523 .nil))) (by decide +kernel)
private theorem p452753513 : Nat.Prime 452753513 :=
  certified_prime (a:=3) (f:=[(2, 3), (31, 1), (349, 1), (5231, 1)]) (.cons p2 (.cons p31 (.cons p349 (.cons p5231 .nil)))) (by decide +kernel)
private theorem row5318 : Covered 5318 5319 :=
  one (certified_pair (j:=5318) (d:=231) p452753051 p452753513 (by decide +kernel))
private theorem p3541 : Nat.Prime 3541 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (5, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p59 .nil)))) (by decide +kernel)
private theorem p361183 : Nat.Prime 361183 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (3541, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p3541 .nil)))) (by decide +kernel)
private theorem p452923483 : Nat.Prime 452923483 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (19, 1), (361183, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p19 (.cons p361183 .nil))))) (by decide +kernel)
private theorem p452923561 : Nat.Prime 452923561 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 2), (5, 1), (457, 1), (2753, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p457 (.cons p2753 .nil))))) (by decide +kernel)
private theorem row5319 : Covered 5319 5320 :=
  one (certified_pair (j:=5319) (d:=39) p452923483 p452923561 (by decide +kernel))
private theorem p1999 : Nat.Prime 1999 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (37, 1)]) (.cons p2 (.cons p3 (.cons p37 .nil))) (by decide +kernel)
private theorem p453093341 : Nat.Prime 453093341 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (1619, 1), (1999, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p1619 (.cons p1999 .nil))))) (by decide +kernel)
private theorem p7481 : Nat.Prime 7481 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (11, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p17 .nil)))) (by decide +kernel)
private theorem p453094247 : Nat.Prime 453094247 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (2753, 1), (7481, 1)]) (.cons p2 (.cons p11 (.cons p2753 (.cons p7481 .nil)))) (by decide +kernel)
private theorem row5320 : Covered 5320 5321 :=
  one (certified_pair (j:=5320) (d:=453) p453093341 p453094247 (by decide +kernel))
private theorem p453263669 : Nat.Prime 453263669 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (13, 1), (23, 1), (131, 1), (263, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p23 (.cons p131 (.cons p263 .nil)))))) (by decide +kernel)
private theorem p25981 : Nat.Prime 25981 :=
  certified_prime (a:=11) (f:=[(2, 2), (3, 1), (5, 1), (433, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p433 .nil)))) (by decide +kernel)
private theorem p453264527 : Nat.Prime 453264527 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (13, 1), (61, 1), (25981, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p61 (.cons p25981 .nil))))) (by decide +kernel)
private theorem row5321 : Covered 5321 5322 :=
  one (certified_pair (j:=5321) (d:=429) p453263669 p453264527 (by decide +kernel))
private theorem p27431 : Nat.Prime 27431 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (13, 1), (211, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p211 .nil)))) (by decide +kernel)
private theorem p453434431 : Nat.Prime 453434431 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (19, 1), (29, 1), (27431, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p29 (.cons p27431 .nil)))))) (by decide +kernel)
private theorem p453434437 : Nat.Prime 453434437 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 4), (7, 2), (13, 4)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem row5322 : Covered 5322 5323 :=
  one (certified_pair (j:=5322) (d:=3) p453434431 p453434437 (by decide +kernel))
private theorem p453604691 : Nat.Prime 453604691 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (11, 1), (251, 1), (2347, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p251 (.cons p2347 .nil)))))) (by decide +kernel)
private theorem p28350307 : Nat.Prime 28350307 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (23, 1), (31, 1), (47, 2)]) (.cons p2 (.cons p3 (.cons p23 (.cons p31 (.cons p47 .nil))))) (by decide +kernel)
private theorem p453604913 : Nat.Prime 453604913 :=
  certified_prime (a:=3) (f:=[(2, 4), (28350307, 1)]) (.cons p2 (.cons p28350307 .nil)) (by decide +kernel)
private theorem row5323 : Covered 5323 5324 :=
  one (certified_pair (j:=5323) (d:=111) p453604691 p453604913 (by decide +kernel))
private theorem p56721857 : Nat.Prime 56721857 :=
  certified_prime (a:=3) (f:=[(2, 6), (47, 1), (109, 1), (173, 1)]) (.cons p2 (.cons p47 (.cons p109 (.cons p173 .nil)))) (by decide +kernel)
private theorem p453774857 : Nat.Prime 453774857 :=
  certified_prime (a:=3) (f:=[(2, 3), (56721857, 1)]) (.cons p2 (.cons p56721857 .nil)) (by decide +kernel)
private theorem p110623 : Nat.Prime 110623 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (103, 1), (179, 1)]) (.cons p2 (.cons p3 (.cons p103 (.cons p179 .nil)))) (by decide +kernel)
private theorem p453775547 : Nat.Prime 453775547 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (293, 1), (110623, 1)]) (.cons p2 (.cons p7 (.cons p293 (.cons p110623 .nil)))) (by decide +kernel)
private theorem row5324 : Covered 5324 5325 :=
  one (certified_pair (j:=5324) (d:=345) p453774857 p453775547 (by decide +kernel))
private theorem p1607 : Nat.Prime 1607 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (73, 1)]) (.cons p2 (.cons p11 (.cons p73 .nil))) (by decide +kernel)
private theorem p453945361 : Nat.Prime 453945361 :=
  certified_prime (a:=17) (f:=[(2, 4), (3, 1), (5, 1), (11, 1), (107, 1), (1607, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p107 (.cons p1607 .nil)))))) (by decide +kernel)
private theorem p143291 : Nat.Prime 143291 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (23, 1), (89, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p23 (.cons p89 .nil))))) (by decide +kernel)
private theorem p25219217 : Nat.Prime 25219217 :=
  certified_prime (a:=3) (f:=[(2, 4), (11, 1), (143291, 1)]) (.cons p2 (.cons p11 (.cons p143291 .nil))) (by decide +kernel)
private theorem p453945907 : Nat.Prime 453945907 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (25219217, 1)]) (.cons p2 (.cons p3 (.cons p25219217 .nil))) (by decide +kernel)
private theorem row5325 : Covered 5325 5326 :=
  one (certified_pair (j:=5325) (d:=273) p453945361 p453945907 (by decide +kernel))
private theorem p1113029 : Nat.Prime 1113029 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (127, 1), (313, 1)]) (.cons p2 (.cons p7 (.cons p127 (.cons p313 .nil)))) (by decide +kernel)
private theorem p13356349 : Nat.Prime 13356349 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1113029, 1)]) (.cons p2 (.cons p3 (.cons p1113029 .nil))) (by decide +kernel)
private theorem p454115867 : Nat.Prime 454115867 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (13356349, 1)]) (.cons p2 (.cons p17 (.cons p13356349 .nil))) (by decide +kernel)
private theorem p1384501 : Nat.Prime 1384501 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 3), (13, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p71 .nil))))) (by decide +kernel)
private theorem p454116329 : Nat.Prime 454116329 :=
  certified_prime (a:=3) (f:=[(2, 3), (41, 1), (1384501, 1)]) (.cons p2 (.cons p41 (.cons p1384501 .nil))) (by decide +kernel)
private theorem row5326 : Covered 5326 5327 :=
  one (certified_pair (j:=5326) (d:=231) p454115867 p454116329 (by decide +kernel))
private theorem p1214669 : Nat.Prime 1214669 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (13, 1), (47, 1), (71, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p47 (.cons p71 .nil))))) (by decide +kernel)
private theorem p454286207 : Nat.Prime 454286207 :=
  certified_prime (a:=7) (f:=[(2, 1), (11, 1), (17, 1), (1214669, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p1214669 .nil)))) (by decide +kernel)
private theorem p231779 : Nat.Prime 231779 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 2), (401, 1)]) (.cons p2 (.cons p17 (.cons p401 .nil))) (by decide +kernel)
private theorem p3244907 : Nat.Prime 3244907 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (231779, 1)]) (.cons p2 (.cons p7 (.cons p231779 .nil))) (by decide +kernel)
private theorem p454286981 : Nat.Prime 454286981 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (7, 1), (3244907, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p3244907 .nil)))) (by decide +kernel)
private theorem row5327 : Covered 5327 5328 :=
  one (certified_pair (j:=5327) (d:=387) p454286207 p454286981 (by decide +kernel))
private theorem p454457077 : Nat.Prime 454457077 :=
  certified_prime (a:=11) (f:=[(2, 2), (3, 1), (61, 1), (383, 1), (1621, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p383 (.cons p1621 .nil))))) (by decide +kernel)
private theorem p7297 : Nat.Prime 7297 :=
  certified_prime (a:=5) (f:=[(2, 7), (3, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p19 .nil))) (by decide +kernel)
private theorem p75742861 : Nat.Prime 75742861 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (173, 1), (7297, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p173 (.cons p7297 .nil))))) (by decide +kernel)
private theorem p454457167 : Nat.Prime 454457167 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (75742861, 1)]) (.cons p2 (.cons p3 (.cons p75742861 .nil))) (by decide +kernel)
private theorem row5328 : Covered 5328 5329 :=
  one (certified_pair (j:=5328) (d:=45) p454457077 p454457167 (by decide +kernel))
private theorem p227313503 : Nat.Prime 227313503 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (53, 1), (293, 1), (563, 1)]) (.cons p2 (.cons p13 (.cons p53 (.cons p293 (.cons p563 .nil))))) (by decide +kernel)
private theorem p454627007 : Nat.Prime 454627007 :=
  certified_prime (a:=5) (f:=[(2, 1), (227313503, 1)]) (.cons p2 (.cons p227313503 .nil)) (by decide +kernel)
private theorem p1248979 : Nat.Prime 1248979 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (43, 1), (47, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p47 (.cons p103 .nil))))) (by decide +kernel)
private theorem p454628357 : Nat.Prime 454628357 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (13, 1), (1248979, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p1248979 .nil)))) (by decide +kernel)
private theorem row5329 : Covered 5329 5330 :=
  one (certified_pair (j:=5329) (d:=675) p454627007 p454628357 (by decide +kernel))
private theorem p3769 : Nat.Prime 3769 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (157, 1)]) (.cons p2 (.cons p3 (.cons p157 .nil))) (by decide +kernel)
private theorem p2344319 : Nat.Prime 2344319 :=
  certified_prime (a:=19) (f:=[(2, 1), (311, 1), (3769, 1)]) (.cons p2 (.cons p311 (.cons p3769 .nil))) (by decide +kernel)
private theorem p454797887 : Nat.Prime 454797887 :=
  certified_prime (a:=5) (f:=[(2, 1), (97, 1), (2344319, 1)]) (.cons p2 (.cons p97 (.cons p2344319 .nil))) (by decide +kernel)
private theorem p6359 : Nat.Prime 6359 :=
  certified_prime (a:=13) (f:=[(2, 1), (11, 1), (17, 2)]) (.cons p2 (.cons p11 (.cons p17 .nil))) (by decide +kernel)
private theorem p152617 : Nat.Prime 152617 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (6359, 1)]) (.cons p2 (.cons p3 (.cons p6359 .nil))) (by decide +kernel)
private theorem p454798661 : Nat.Prime 454798661 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (149, 1), (152617, 1)]) (.cons p2 (.cons p5 (.cons p149 (.cons p152617 .nil)))) (by decide +kernel)
private theorem row5330 : Covered 5330 5331 :=
  one (certified_pair (j:=5330) (d:=387) p454797887 p454798661 (by decide +kernel))
private theorem p454968769 : Nat.Prime 454968769 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 1), (331, 1), (7159, 1)]) (.cons p2 (.cons p3 (.cons p331 (.cons p7159 .nil)))) (by decide +kernel)
private theorem p8389 : Nat.Prime 8389 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (233, 1)]) (.cons p2 (.cons p3 (.cons p233 .nil))) (by decide +kernel)
private theorem p454969027 : Nat.Prime 454969027 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (23, 1), (131, 1), (8389, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p131 (.cons p8389 .nil))))) (by decide +kernel)
private theorem row5331 : Covered 5331 5332 :=
  one (certified_pair (j:=5331) (d:=129) p454968769 p454969027 (by decide +kernel))
private theorem p11383 : Nat.Prime 11383 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (271, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p271 .nil)))) (by decide +kernel)
private theorem p273193 : Nat.Prime 273193 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (11383, 1)]) (.cons p2 (.cons p3 (.cons p11383 .nil))) (by decide +kernel)
private theorem p455139539 : Nat.Prime 455139539 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (17, 1), (273193, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p273193 .nil)))) (by decide +kernel)
private theorem p2188171 : Nat.Prime 2188171 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (41, 1), (593, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 (.cons p593 .nil))))) (by decide +kernel)
private theorem p455139569 : Nat.Prime 455139569 :=
  certified_prime (a:=3) (f:=[(2, 4), (13, 1), (2188171, 1)]) (.cons p2 (.cons p13 (.cons p2188171 .nil))) (by decide +kernel)
private theorem row5332 : Covered 5332 5333 :=
  one (certified_pair (j:=5332) (d:=15) p455139539 p455139569 (by decide +kernel))
private theorem p455310221 : Nat.Prime 455310221 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (71, 1), (311, 1), (1031, 1)]) (.cons p2 (.cons p5 (.cons p71 (.cons p311 (.cons p1031 .nil))))) (by decide +kernel)
private theorem p1089259 : Nat.Prime 1089259 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (59, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p59 (.cons p181 .nil))))) (by decide +kernel)
private theorem p455310263 : Nat.Prime 455310263 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (19, 1), (1089259, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p1089259 .nil)))) (by decide +kernel)
private theorem row5333 : Covered 5333 5334 :=
  one (certified_pair (j:=5333) (d:=21) p455310221 p455310263 (by decide +kernel))
private theorem p455480731 : Nat.Prime 455480731 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (19, 1), (23, 1), (37, 1), (313, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p23 (.cons p37 (.cons p313 .nil))))))) (by decide +kernel)
private theorem p12119 : Nat.Prime 12119 :=
  certified_prime (a:=7) (f:=[(2, 1), (73, 1), (83, 1)]) (.cons p2 (.cons p73 (.cons p83 .nil))) (by decide +kernel)
private theorem p654427 : Nat.Prime 654427 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (12119, 1)]) (.cons p2 (.cons p3 (.cons p12119 .nil))) (by decide +kernel)
private theorem p455481193 : Nat.Prime 455481193 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (29, 1), (654427, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p654427 .nil)))) (by decide +kernel)
private theorem row5334 : Covered 5334 5335 :=
  one (certified_pair (j:=5334) (d:=231) p455480731 p455481193 (by decide +kernel))
private theorem p455651579 : Nat.Prime 455651579 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (19, 1), (31, 1), (61, 1), (373, 1)]) (.cons p2 (.cons p17 (.cons p19 (.cons p31 (.cons p61 (.cons p373 .nil)))))) (by decide +kernel)
private theorem p541 : Nat.Prime 541 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p56956481 : Nat.Prime 56956481 :=
  certified_prime (a:=3) (f:=[(2, 6), (5, 1), (7, 1), (47, 1), (541, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p47 (.cons p541 .nil))))) (by decide +kernel)
private theorem p455651849 : Nat.Prime 455651849 :=
  certified_prime (a:=3) (f:=[(2, 3), (56956481, 1)]) (.cons p2 (.cons p56956481 .nil)) (by decide +kernel)
private theorem row5335 : Covered 5335 5336 :=
  one (certified_pair (j:=5335) (d:=135) p455651579 p455651849 (by decide +kernel))
private theorem p6703271 : Nat.Prime 6703271 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (17, 1), (43, 1), (131, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 (.cons p43 (.cons p131 .nil)))))) (by decide +kernel)
private theorem p455822429 : Nat.Prime 455822429 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (6703271, 1)]) (.cons p2 (.cons p17 (.cons p6703271 .nil))) (by decide +kernel)
private theorem p673 : Nat.Prime 673 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p2693 : Nat.Prime 2693 :=
  certified_prime (a:=2) (f:=[(2, 2), (673, 1)]) (.cons p2 (.cons p673 .nil)) (by decide +kernel)
private theorem p84631 : Nat.Prime 84631 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (13, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 (.cons p31 .nil)))))) (by decide +kernel)
private theorem p455822567 : Nat.Prime 455822567 :=
  certified_prime (a:=5) (f:=[(2, 1), (2693, 1), (84631, 1)]) (.cons p2 (.cons p2693 (.cons p84631 .nil))) (by decide +kernel)
private theorem row5336 : Covered 5336 5337 :=
  one (certified_pair (j:=5336) (d:=69) p455822429 p455822567 (by decide +kernel))
private theorem p18999709 : Nat.Prime 18999709 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (13, 1), (127, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p127 (.cons p137 .nil)))))) (by decide +kernel)
private theorem p455993017 : Nat.Prime 455993017 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (18999709, 1)]) (.cons p2 (.cons p3 (.cons p18999709 .nil))) (by decide +kernel)
private theorem p15199787 : Nat.Prime 15199787 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (389, 1), (2791, 1)]) (.cons p2 (.cons p7 (.cons p389 (.cons p2791 .nil)))) (by decide +kernel)
private theorem p455993611 : Nat.Prime 455993611 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (15199787, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p15199787 .nil)))) (by decide +kernel)
private theorem row5337 : Covered 5337 5338 :=
  one (certified_pair (j:=5337) (d:=297) p455993017 p455993611 (by decide +kernel))
private theorem p76847 : Nat.Prime 76847 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (11, 1), (499, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p499 .nil)))) (by decide +kernel)
private theorem p456163793 : Nat.Prime 456163793 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (53, 1), (76847, 1)]) (.cons p2 (.cons p7 (.cons p53 (.cons p76847 .nil)))) (by decide +kernel)
private theorem p2351 : Nat.Prime 2351 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 2), (47, 1)]) (.cons p2 (.cons p5 (.cons p47 .nil))) (by decide +kernel)
private theorem p19403 : Nat.Prime 19403 :=
  certified_prime (a:=2) (f:=[(2, 1), (89, 1), (109, 1)]) (.cons p2 (.cons p89 (.cons p109 .nil))) (by decide +kernel)
private theorem p456164531 : Nat.Prime 456164531 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (2351, 1), (19403, 1)]) (.cons p2 (.cons p5 (.cons p2351 (.cons p19403 .nil)))) (by decide +kernel)
private theorem row5338 : Covered 5338 5339 :=
  one (certified_pair (j:=5338) (d:=369) p456163793 p456164531 (by decide +kernel))
private theorem p577639 : Nat.Prime 577639 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (19, 1), (563, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p563 .nil)))) (by decide +kernel)
private theorem p456334811 : Nat.Prime 456334811 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (79, 1), (577639, 1)]) (.cons p2 (.cons p5 (.cons p79 (.cons p577639 .nil)))) (by decide +kernel)
private theorem p2480083 : Nat.Prime 2480083 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (53, 1), (709, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p53 (.cons p709 .nil))))) (by decide +kernel)
private theorem p456335273 : Nat.Prime 456335273 :=
  certified_prime (a:=3) (f:=[(2, 3), (23, 1), (2480083, 1)]) (.cons p2 (.cons p23 (.cons p2480083 .nil))) (by decide +kernel)
private theorem row5339 : Covered 5339 5340 :=
  one (certified_pair (j:=5339) (d:=231) p456334811 p456335273 (by decide +kernel))
private theorem p983 : Nat.Prime 983 :=
  certified_prime (a:=5) (f:=[(2, 1), (491, 1)]) (.cons p2 (.cons p491 .nil)) (by decide +kernel)
private theorem p3804211 : Nat.Prime 3804211 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 2), (5, 1), (43, 1), (983, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43 (.cons p983 .nil))))) (by decide +kernel)
private theorem p38042111 : Nat.Prime 38042111 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (3804211, 1)]) (.cons p2 (.cons p5 (.cons p3804211 .nil))) (by decide +kernel)
private theorem p76084223 : Nat.Prime 76084223 :=
  certified_prime (a:=5) (f:=[(2, 1), (38042111, 1)]) (.cons p2 (.cons p38042111 .nil)) (by decide +kernel)
private theorem p456505339 : Nat.Prime 456505339 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (76084223, 1)]) (.cons p2 (.cons p3 (.cons p76084223 .nil))) (by decide +kernel)
private theorem p150961 : Nat.Prime 150961 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (5, 1), (17, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p37 .nil))))) (by decide +kernel)
private theorem p905767 : Nat.Prime 905767 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (150961, 1)]) (.cons p2 (.cons p3 (.cons p150961 .nil))) (by decide +kernel)
private theorem p456506569 : Nat.Prime 456506569 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (7, 1), (905767, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p905767 .nil)))) (by decide +kernel)
private theorem row5340 : Covered 5340 5341 :=
  one (certified_pair (j:=5340) (d:=615) p456505339 p456506569 (by decide +kernel))
private theorem p51151 : Nat.Prime 51151 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (11, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p31 .nil))))) (by decide +kernel)
private theorem p613813 : Nat.Prime 613813 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (51151, 1)]) (.cons p2 (.cons p3 (.cons p51151 .nil))) (by decide +kernel)
private theorem p114169219 : Nat.Prime 114169219 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (31, 1), (613813, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p613813 .nil)))) (by decide +kernel)
private theorem p456676877 : Nat.Prime 456676877 :=
  certified_prime (a:=2) (f:=[(2, 2), (114169219, 1)]) (.cons p2 (.cons p114169219 .nil)) (by decide +kernel)
private theorem p953 : Nat.Prime 953 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (17, 1)]) (.cons p2 (.cons p7 (.cons p17 .nil))) (by decide +kernel)
private theorem p1907 : Nat.Prime 1907 :=
  certified_prime (a:=2) (f:=[(2, 1), (953, 1)]) (.cons p2 (.cons p953 .nil)) (by decide +kernel)
private theorem p277 : Nat.Prime 277 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p1663 : Nat.Prime 1663 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (277, 1)]) (.cons p2 (.cons p3 (.cons p277 .nil))) (by decide +kernel)
private theorem p119737 : Nat.Prime 119737 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 2), (1663, 1)]) (.cons p2 (.cons p3 (.cons p1663 .nil))) (by decide +kernel)
private theorem p456676919 : Nat.Prime 456676919 :=
  certified_prime (a:=17) (f:=[(2, 1), (1907, 1), (119737, 1)]) (.cons p2 (.cons p1907 (.cons p119737 .nil))) (by decide +kernel)
private theorem row5341 : Covered 5341 5342 :=
  one (certified_pair (j:=5341) (d:=21) p456676877 p456676919 (by decide +kernel))
private theorem p22307 : Nat.Prime 22307 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (587, 1)]) (.cons p2 (.cons p19 (.cons p587 .nil))) (by decide +kernel)
private theorem p1784561 : Nat.Prime 1784561 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (22307, 1)]) (.cons p2 (.cons p5 (.cons p22307 .nil))) (by decide +kernel)
private theorem p228423809 : Nat.Prime 228423809 :=
  certified_prime (a:=3) (f:=[(2, 7), (1784561, 1)]) (.cons p2 (.cons p1784561 .nil)) (by decide +kernel)
private theorem p456847619 : Nat.Prime 456847619 :=
  certified_prime (a:=2) (f:=[(2, 1), (228423809, 1)]) (.cons p2 (.cons p228423809 .nil)) (by decide +kernel)
private theorem p3061 : Nat.Prime 3061 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (5, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p456848129 : Nat.Prime 456848129 :=
  certified_prime (a:=3) (f:=[(2, 8), (11, 1), (53, 1), (3061, 1)]) (.cons p2 (.cons p11 (.cons p53 (.cons p3061 .nil)))) (by decide +kernel)
private theorem row5342 : Covered 5342 5343 :=
  one (certified_pair (j:=5342) (d:=255) p456847619 p456848129 (by decide +kernel))
private theorem p1871 : Nat.Prime 1871 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (11, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p17 .nil)))) (by decide +kernel)
private theorem p56131 : Nat.Prime 56131 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (1871, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1871 .nil)))) (by decide +kernel)
private theorem p457018603 : Nat.Prime 457018603 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 1), (59, 1), (56131, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p59 (.cons p56131 .nil))))) (by decide +kernel)
private theorem p457019161 : Nat.Prime 457019161 :=
  certified_prime (a:=23) (f:=[(2, 3), (3, 1), (5, 1), (13, 1), (17, 1), (19, 1), (907, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p17 (.cons p19 (.cons p907 .nil))))))) (by decide +kernel)
private theorem row5343 : Covered 5343 5344 :=
  one (certified_pair (j:=5343) (d:=279) p457018603 p457019161 (by decide +kernel))
private theorem p5981 : Nat.Prime 5981 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (13, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p23 .nil)))) (by decide +kernel)
private theorem p251203 : Nat.Prime 251203 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (5981, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p5981 .nil)))) (by decide +kernel)
private theorem p228594731 : Nat.Prime 228594731 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (13, 1), (251203, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p251203 .nil))))) (by decide +kernel)
private theorem p457189463 : Nat.Prime 457189463 :=
  certified_prime (a:=5) (f:=[(2, 1), (228594731, 1)]) (.cons p2 (.cons p228594731 .nil)) (by decide +kernel)
private theorem p3617 : Nat.Prime 3617 :=
  certified_prime (a:=3) (f:=[(2, 5), (113, 1)]) (.cons p2 (.cons p113 .nil)) (by decide +kernel)
private theorem p289361 : Nat.Prime 289361 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (3617, 1)]) (.cons p2 (.cons p5 (.cons p3617 .nil))) (by decide +kernel)
private theorem p457190381 : Nat.Prime 457190381 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (79, 1), (289361, 1)]) (.cons p2 (.cons p5 (.cons p79 (.cons p289361 .nil)))) (by decide +kernel)
private theorem row5344 : Covered 5344 5345 :=
  one (certified_pair (j:=5344) (d:=459) p457189463 p457190381 (by decide +kernel))
private theorem p10691 : Nat.Prime 10691 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (1069, 1)]) (.cons p2 (.cons p5 (.cons p1069 .nil))) (by decide +kernel)
private theorem p45736099 : Nat.Prime 45736099 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 1), (31, 1), (10691, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p31 (.cons p10691 .nil))))) (by decide +kernel)
private theorem p457360991 : Nat.Prime 457360991 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (45736099, 1)]) (.cons p2 (.cons p5 (.cons p45736099 .nil))) (by decide +kernel)
private theorem p457360997 : Nat.Prime 457360997 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 4), (37, 2)]) (.cons p2 (.cons p17 (.cons p37 .nil))) (by decide +kernel)
private theorem row5345 : Covered 5345 5346 :=
  one (certified_pair (j:=5345) (d:=3) p457360991 p457360997 (by decide +kernel))
private theorem p631 : Nat.Prime 631 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p918737 : Nat.Prime 918737 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (13, 1), (631, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p631 .nil)))) (by decide +kernel)
private theorem p457531027 : Nat.Prime 457531027 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (83, 1), (918737, 1)]) (.cons p2 (.cons p3 (.cons p83 (.cons p918737 .nil)))) (by decide +kernel)
private theorem p457533169 : Nat.Prime 457533169 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 1), (109, 1), (157, 1), (557, 1)]) (.cons p2 (.cons p3 (.cons p109 (.cons p157 (.cons p557 .nil))))) (by decide +kernel)
private theorem row5346 : Covered 5346 5347 :=
  one (certified_pair (j:=5346) (d:=1071) p457531027 p457533169 (by decide +kernel))
private theorem p2335217 : Nat.Prime 2335217 :=
  certified_prime (a:=3) (f:=[(2, 4), (13, 1), (103, 1), (109, 1)]) (.cons p2 (.cons p13 (.cons p103 (.cons p109 .nil)))) (by decide +kernel)
private theorem p32693039 : Nat.Prime 32693039 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (2335217, 1)]) (.cons p2 (.cons p7 (.cons p2335217 .nil))) (by decide +kernel)
private theorem p457702547 : Nat.Prime 457702547 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (32693039, 1)]) (.cons p2 (.cons p7 (.cons p32693039 .nil))) (by decide +kernel)
private theorem p17713 : Nat.Prime 17713 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 3), (41, 1)]) (.cons p2 (.cons p3 (.cons p41 .nil))) (by decide +kernel)
private theorem p457703921 : Nat.Prime 457703921 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (17, 1), (19, 1), (17713, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p19 (.cons p17713 .nil))))) (by decide +kernel)
private theorem row5347 : Covered 5347 5348 :=
  one (certified_pair (j:=5347) (d:=687) p457702547 p457703921 (by decide +kernel))
private theorem p1021 : Nat.Prime 1021 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p53093 : Nat.Prime 53093 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (1021, 1)]) (.cons p2 (.cons p13 (.cons p1021 .nil))) (by decide +kernel)
private theorem p457874033 : Nat.Prime 457874033 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 2), (11, 1), (53093, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p53093 .nil)))) (by decide +kernel)
private theorem p134669 : Nat.Prime 134669 :=
  certified_prime (a:=2) (f:=[(2, 2), (131, 1), (257, 1)]) (.cons p2 (.cons p131 (.cons p257 .nil))) (by decide +kernel)
private theorem p2693381 : Nat.Prime 2693381 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (134669, 1)]) (.cons p2 (.cons p5 (.cons p134669 .nil))) (by decide +kernel)
private theorem p457874771 : Nat.Prime 457874771 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (17, 1), (2693381, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p2693381 .nil)))) (by decide +kernel)
private theorem row5348 : Covered 5348 5349 :=
  one (certified_pair (j:=5348) (d:=369) p457874033 p457874771 (by decide +kernel))
private theorem p458045251 : Nat.Prime 458045251 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 3), (13, 1), (109, 1), (431, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p109 (.cons p431 .nil)))))) (by decide +kernel)
private theorem p458045953 : Nat.Prime 458045953 :=
  certified_prime (a:=5) (f:=[(2, 9), (3, 1), (7, 1), (13, 1), (29, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p29 (.cons p113 .nil)))))) (by decide +kernel)
private theorem row5349 : Covered 5349 5350 :=
  one (certified_pair (j:=5349) (d:=351) p458045251 p458045953 (by decide +kernel))
private theorem p53281 : Nat.Prime 53281 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 2), (5, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 .nil)))) (by decide +kernel)
private theorem p5328101 : Nat.Prime 5328101 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 2), (53281, 1)]) (.cons p2 (.cons p5 (.cons p53281 .nil))) (by decide +kernel)
private theorem p458216687 : Nat.Prime 458216687 :=
  certified_prime (a:=10) (f:=[(2, 1), (43, 1), (5328101, 1)]) (.cons p2 (.cons p43 (.cons p5328101 .nil))) (by decide +kernel)
private theorem p103669 : Nat.Prime 103669 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (53, 1), (163, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p163 .nil)))) (by decide +kernel)
private theorem p458216981 : Nat.Prime 458216981 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (13, 1), (17, 1), (103669, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p17 (.cons p103669 .nil))))) (by decide +kernel)
private theorem row5350 : Covered 5350 5351 :=
  one (certified_pair (j:=5350) (d:=147) p458216687 p458216981 (by decide +kernel))
private theorem p2819 : Nat.Prime 2819 :=
  certified_prime (a:=2) (f:=[(2, 1), (1409, 1)]) (.cons p2 (.cons p1409 .nil)) (by decide +kernel)
private theorem p5639 : Nat.Prime 5639 :=
  certified_prime (a:=7) (f:=[(2, 1), (2819, 1)]) (.cons p2 (.cons p2819 .nil)) (by decide +kernel)
private theorem p101503 : Nat.Prime 101503 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (5639, 1)]) (.cons p2 (.cons p3 (.cons p5639 .nil))) (by decide +kernel)
private theorem p458387549 : Nat.Prime 458387549 :=
  certified_prime (a:=2) (f:=[(2, 2), (1129, 1), (101503, 1)]) (.cons p2 (.cons p1129 (.cons p101503 .nil))) (by decide +kernel)
private theorem p22697 : Nat.Prime 22697 :=
  certified_prime (a:=3) (f:=[(2, 3), (2837, 1)]) (.cons p2 (.cons p2837 .nil)) (by decide +kernel)
private theorem p13482019 : Nat.Prime 13482019 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (11, 1), (22697, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p22697 .nil)))) (by decide +kernel)
private theorem p458388647 : Nat.Prime 458388647 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (13482019, 1)]) (.cons p2 (.cons p17 (.cons p13482019 .nil))) (by decide +kernel)
private theorem row5351 : Covered 5351 5352 :=
  one (certified_pair (j:=5351) (d:=549) p458387549 p458388647 (by decide +kernel))
private theorem p3467 : Nat.Prime 3467 :=
  certified_prime (a:=2) (f:=[(2, 1), (1733, 1)]) (.cons p2 (.cons p1733 .nil)) (by decide +kernel)
private theorem p458559289 : Nat.Prime 458559289 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (11, 1), (167, 1), (3467, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p167 (.cons p3467 .nil))))) (by decide +kernel)
private theorem p3517 : Nat.Prime 3517 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (293, 1)]) (.cons p2 (.cons p3 (.cons p293 .nil))) (by decide +kernel)
private theorem p35171 : Nat.Prime 35171 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (3517, 1)]) (.cons p2 (.cons p5 (.cons p3517 .nil))) (by decide +kernel)
private theorem p458559499 : Nat.Prime 458559499 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (41, 1), (53, 1), (35171, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p53 (.cons p35171 .nil))))) (by decide +kernel)
private theorem row5352 : Covered 5352 5353 :=
  one (certified_pair (j:=5352) (d:=105) p458559289 p458559499 (by decide +kernel))
private theorem p2659 : Nat.Prime 2659 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (443, 1)]) (.cons p2 (.cons p3 (.cons p443 .nil))) (by decide +kernel)
private theorem p229365341 : Nat.Prime 229365341 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (19, 1), (227, 1), (2659, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p227 (.cons p2659 .nil))))) (by decide +kernel)
private theorem p458730683 : Nat.Prime 458730683 :=
  certified_prime (a:=2) (f:=[(2, 1), (229365341, 1)]) (.cons p2 (.cons p229365341 .nil)) (by decide +kernel)
private theorem p2677 : Nat.Prime 2677 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (223, 1)]) (.cons p2 (.cons p3 (.cons p223 .nil))) (by decide +kernel)
private theorem p11468269 : Nat.Prime 11468269 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (7, 1), (17, 1), (2677, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p2677 .nil))))) (by decide +kernel)
private theorem p458730761 : Nat.Prime 458730761 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (11468269, 1)]) (.cons p2 (.cons p5 (.cons p11468269 .nil))) (by decide +kernel)
private theorem row5353 : Covered 5353 5354 :=
  one (certified_pair (j:=5353) (d:=39) p458730683 p458730761 (by decide +kernel))
private theorem p7170343 : Nat.Prime 7170343 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (23, 1), (223, 1), (233, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p223 (.cons p233 .nil))))) (by decide +kernel)
private theorem p458901953 : Nat.Prime 458901953 :=
  certified_prime (a:=3) (f:=[(2, 6), (7170343, 1)]) (.cons p2 (.cons p7170343 .nil)) (by decide +kernel)
private theorem p6673 : Nat.Prime 6673 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p139 .nil))) (by decide +kernel)
private theorem p458902211 : Nat.Prime 458902211 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (13, 1), (23, 2), (6673, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p23 (.cons p6673 .nil))))) (by decide +kernel)
private theorem row5354 : Covered 5354 5355 :=
  one (certified_pair (j:=5354) (d:=129) p458901953 p458902211 (by decide +kernel))
private theorem p1721 : Nat.Prime 1721 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p43 .nil))) (by decide +kernel)
private theorem p5557 : Nat.Prime 5557 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (463, 1)]) (.cons p2 (.cons p3 (.cons p463 .nil))) (by decide +kernel)
private theorem p22229 : Nat.Prime 22229 :=
  certified_prime (a:=2) (f:=[(2, 2), (5557, 1)]) (.cons p2 (.cons p5557 .nil)) (by decide +kernel)
private theorem p459073309 : Nat.Prime 459073309 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (1721, 1), (22229, 1)]) (.cons p2 (.cons p3 (.cons p1721 (.cons p22229 .nil)))) (by decide +kernel)
private theorem p622051 : Nat.Prime 622051 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (5, 2), (11, 1), (13, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p13 (.cons p29 .nil)))))) (by decide +kernel)
private theorem p459073639 : Nat.Prime 459073639 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (41, 1), (622051, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p622051 .nil)))) (by decide +kernel)
private theorem row5355 : Covered 5355 5356 :=
  one (certified_pair (j:=5355) (d:=165) p459073309 p459073639 (by decide +kernel))
private theorem p2032057 : Nat.Prime 2032057 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (13, 2), (167, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p167 .nil)))) (by decide +kernel)
private theorem p459244883 : Nat.Prime 459244883 :=
  certified_prime (a:=2) (f:=[(2, 1), (113, 1), (2032057, 1)]) (.cons p2 (.cons p113 (.cons p2032057 .nil))) (by decide +kernel)
private theorem p459244913 : Nat.Prime 459244913 :=
  certified_prime (a:=5) (f:=[(2, 4), (7, 1), (31, 1), (349, 1), (379, 1)]) (.cons p2 (.cons p7 (.cons p31 (.cons p349 (.cons p379 .nil))))) (by decide +kernel)
private theorem row5356 : Covered 5356 5357 :=
  one (certified_pair (j:=5356) (d:=15) p459244883 p459244913 (by decide +kernel))
private theorem p7853 : Nat.Prime 7853 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (151, 1)]) (.cons p2 (.cons p13 (.cons p151 .nil))) (by decide +kernel)
private theorem p29251 : Nat.Prime 29251 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 3), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p459416207 : Nat.Prime 459416207 :=
  certified_prime (a:=5) (f:=[(2, 1), (7853, 1), (29251, 1)]) (.cons p2 (.cons p7853 (.cons p29251 .nil))) (by decide +kernel)
private theorem p54049 : Nat.Prime 54049 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 1), (563, 1)]) (.cons p2 (.cons p3 (.cons p563 .nil))) (by decide +kernel)
private theorem p459416501 : Nat.Prime 459416501 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 3), (17, 1), (54049, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p54049 .nil)))) (by decide +kernel)
private theorem row5357 : Covered 5357 5358 :=
  one (certified_pair (j:=5357) (d:=147) p459416207 p459416501 (by decide +kernel))
private theorem p41539 : Nat.Prime 41539 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (23, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 (.cons p43 .nil))))) (by decide +kernel)
private theorem p459587497 : Nat.Prime 459587497 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (461, 1), (41539, 1)]) (.cons p2 (.cons p3 (.cons p461 (.cons p41539 .nil)))) (by decide +kernel)
private theorem p1109 : Nat.Prime 1109 :=
  certified_prime (a:=2) (f:=[(2, 2), (277, 1)]) (.cons p2 (.cons p277 .nil)) (by decide +kernel)
private theorem p19963 : Nat.Prime 19963 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (1109, 1)]) (.cons p2 (.cons p3 (.cons p1109 .nil))) (by decide +kernel)
private theorem p459588187 : Nat.Prime 459588187 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (1279, 1), (19963, 1)]) (.cons p2 (.cons p3 (.cons p1279 (.cons p19963 .nil)))) (by decide +kernel)
private theorem row5358 : Covered 5358 5359 :=
  one (certified_pair (j:=5358) (d:=345) p459587497 p459588187 (by decide +kernel))
private theorem p3109 : Nat.Prime 3109 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p37 .nil)))) (by decide +kernel)
private theorem p3697 : Nat.Prime 3697 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p459758921 : Nat.Prime 459758921 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (3109, 1), (3697, 1)]) (.cons p2 (.cons p5 (.cons p3109 (.cons p3697 .nil)))) (by decide +kernel)
private theorem p6163 : Nat.Prime 6163 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p79 .nil)))) (by decide +kernel)
private theorem p229879901 : Nat.Prime 229879901 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 2), (373, 1), (6163, 1)]) (.cons p2 (.cons p5 (.cons p373 (.cons p6163 .nil)))) (by decide +kernel)
private theorem p459759803 : Nat.Prime 459759803 :=
  certified_prime (a:=2) (f:=[(2, 1), (229879901, 1)]) (.cons p2 (.cons p229879901 .nil)) (by decide +kernel)
private theorem row5359 : Covered 5359 5360 :=
  one (certified_pair (j:=5359) (d:=441) p459758921 p459759803 (by decide +kernel))
private theorem p21011 : Nat.Prime 21011 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (191, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p191 .nil)))) (by decide +kernel)
private theorem p459930791 : Nat.Prime 459930791 :=
  certified_prime (a:=22) (f:=[(2, 1), (5, 1), (11, 1), (199, 1), (21011, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p199 (.cons p21011 .nil))))) (by decide +kernel)
private theorem p10957 : Nat.Prime 10957 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (11, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p83 .nil)))) (by decide +kernel)
private theorem p114982759 : Nat.Prime 114982759 :=
  certified_prime (a:=15) (f:=[(2, 1), (3, 2), (11, 1), (53, 1), (10957, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p53 (.cons p10957 .nil))))) (by decide +kernel)
private theorem p459931037 : Nat.Prime 459931037 :=
  certified_prime (a:=2) (f:=[(2, 2), (114982759, 1)]) (.cons p2 (.cons p114982759 .nil)) (by decide +kernel)
private theorem row5360 : Covered 5360 5361 :=
  one (certified_pair (j:=5360) (d:=123) p459930791 p459931037 (by decide +kernel))
private theorem p563851 : Nat.Prime 563851 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 2), (7, 1), (179, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p179 .nil))))) (by decide +kernel)
private theorem p460102417 : Nat.Prime 460102417 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (17, 1), (563851, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p563851 .nil)))) (by decide +kernel)
private theorem p460102579 : Nat.Prime 460102579 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (71, 1), (251, 1), (331, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p71 (.cons p251 (.cons p331 .nil)))))) (by decide +kernel)
private theorem row5361 : Covered 5361 5362 :=
  one (certified_pair (j:=5361) (d:=81) p460102417 p460102579 (by decide +kernel))
private theorem p977 : Nat.Prime 977 :=
  certified_prime (a:=3) (f:=[(2, 4), (61, 1)]) (.cons p2 (.cons p61 .nil)) (by decide +kernel)
private theorem p20921479 : Nat.Prime 20921479 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (43, 1), (83, 1), (977, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p83 (.cons p977 .nil))))) (by decide +kernel)
private theorem p460272539 : Nat.Prime 460272539 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (20921479, 1)]) (.cons p2 (.cons p11 (.cons p20921479 .nil))) (by decide +kernel)
private theorem p558587 : Nat.Prime 558587 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (17, 1), (2347, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p2347 .nil)))) (by decide +kernel)
private theorem p460275689 : Nat.Prime 460275689 :=
  certified_prime (a:=3) (f:=[(2, 3), (103, 1), (558587, 1)]) (.cons p2 (.cons p103 (.cons p558587 .nil))) (by decide +kernel)
private theorem row5362 : Covered 5362 5363 :=
  one (certified_pair (j:=5362) (d:=1575) p460272539 p460275689 (by decide +kernel))
private theorem p16444489 : Nat.Prime 16444489 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (383, 1), (1789, 1)]) (.cons p2 (.cons p3 (.cons p383 (.cons p1789 .nil)))) (by decide +kernel)
private theorem p460445693 : Nat.Prime 460445693 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (16444489, 1)]) (.cons p2 (.cons p7 (.cons p16444489 .nil))) (by decide +kernel)
private theorem p1451 : Nat.Prime 1451 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (29, 1)]) (.cons p2 (.cons p5 (.cons p29 .nil))) (by decide +kernel)
private theorem p2441 : Nat.Prime 2441 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (61, 1)]) (.cons p2 (.cons p5 (.cons p61 .nil))) (by decide +kernel)
private theorem p460445831 : Nat.Prime 460445831 :=
  certified_prime (a:=43) (f:=[(2, 1), (5, 1), (13, 1), (1451, 1), (2441, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p1451 (.cons p2441 .nil))))) (by decide +kernel)
private theorem row5363 : Covered 5363 5364 :=
  one (certified_pair (j:=5363) (d:=69) p460445693 p460445831 (by decide +kernel))
private theorem p301057 : Nat.Prime 301057 :=
  certified_prime (a:=15) (f:=[(2, 11), (3, 1), (7, 2)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p460617211 : Nat.Prime 460617211 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (17, 1), (301057, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p301057 .nil))))) (by decide +kernel)
private theorem p14081 : Nat.Prime 14081 :=
  certified_prime (a:=3) (f:=[(2, 8), (5, 1), (11, 1)]) (.cons p2 (.cons p5 (.cons p11 .nil))) (by decide +kernel)
private theorem p460617673 : Nat.Prime 460617673 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (29, 1), (47, 1), (14081, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p47 (.cons p14081 .nil))))) (by decide +kernel)
private theorem row5364 : Covered 5364 5365 :=
  one (certified_pair (j:=5364) (d:=231) p460617211 p460617673 (by decide +kernel))
private theorem p1071601 : Nat.Prime 1071601 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 2), (19, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p47 .nil))))) (by decide +kernel)
private theorem p460788431 : Nat.Prime 460788431 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (43, 1), (1071601, 1)]) (.cons p2 (.cons p5 (.cons p43 (.cons p1071601 .nil)))) (by decide +kernel)
private theorem p997 : Nat.Prime 997 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p83 .nil))) (by decide +kernel)
private theorem p1140569 : Nat.Prime 1140569 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (13, 1), (997, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p997 .nil)))) (by decide +kernel)
private theorem p460789877 : Nat.Prime 460789877 :=
  certified_prime (a:=2) (f:=[(2, 2), (101, 1), (1140569, 1)]) (.cons p2 (.cons p101 (.cons p1140569 .nil))) (by decide +kernel)
private theorem row5365 : Covered 5365 5366 :=
  one (certified_pair (j:=5365) (d:=723) p460788431 p460789877 (by decide +kernel))
private theorem p7349 : Nat.Prime 7349 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (167, 1)]) (.cons p2 (.cons p11 (.cons p167 .nil))) (by decide +kernel)
private theorem p14699 : Nat.Prime 14699 :=
  certified_prime (a:=2) (f:=[(2, 1), (7349, 1)]) (.cons p2 (.cons p7349 .nil)) (by decide +kernel)
private theorem p4703681 : Nat.Prime 4703681 :=
  certified_prime (a:=3) (f:=[(2, 6), (5, 1), (14699, 1)]) (.cons p2 (.cons p5 (.cons p14699 .nil))) (by decide +kernel)
private theorem p460960739 : Nat.Prime 460960739 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (4703681, 1)]) (.cons p2 (.cons p7 (.cons p4703681 .nil))) (by decide +kernel)
private theorem p4751 : Nat.Prime 4751 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 3), (19, 1)]) (.cons p2 (.cons p5 (.cons p19 .nil))) (by decide +kernel)
private theorem p14405033 : Nat.Prime 14405033 :=
  certified_prime (a:=3) (f:=[(2, 3), (379, 1), (4751, 1)]) (.cons p2 (.cons p379 (.cons p4751 .nil))) (by decide +kernel)
private theorem p460961057 : Nat.Prime 460961057 :=
  certified_prime (a:=3) (f:=[(2, 5), (14405033, 1)]) (.cons p2 (.cons p14405033 .nil)) (by decide +kernel)
private theorem row5366 : Covered 5366 5367 :=
  one (certified_pair (j:=5366) (d:=159) p460960739 p460961057 (by decide +kernel))
private theorem p4549 : Nat.Prime 4549 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (379, 1)]) (.cons p2 (.cons p3 (.cons p379 .nil))) (by decide +kernel)
private theorem p461132131 : Nat.Prime 461132131 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (31, 1), (109, 1), (4549, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 (.cons p109 (.cons p4549 .nil)))))) (by decide +kernel)
private theorem p533719 : Nat.Prime 533719 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (149, 1), (199, 1)]) (.cons p2 (.cons p3 (.cons p149 (.cons p199 .nil)))) (by decide +kernel)
private theorem p461133217 : Nat.Prime 461133217 :=
  certified_prime (a:=10) (f:=[(2, 5), (3, 3), (533719, 1)]) (.cons p2 (.cons p3 (.cons p533719 .nil))) (by decide +kernel)
private theorem row5367 : Covered 5367 5368 :=
  one (certified_pair (j:=5367) (d:=543) p461132131 p461133217 (by decide +kernel))
private theorem p192853 : Nat.Prime 192853 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (11, 1), (487, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p487 .nil)))) (by decide +kernel)
private theorem p461304377 : Nat.Prime 461304377 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (23, 1), (192853, 1)]) (.cons p2 (.cons p13 (.cons p23 (.cons p192853 .nil)))) (by decide +kernel)
private theorem p1103 : Nat.Prime 1103 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (29, 1)]) (.cons p2 (.cons p19 (.cons p29 .nil))) (by decide +kernel)
private theorem p6619 : Nat.Prime 6619 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1103, 1)]) (.cons p2 (.cons p3 (.cons p1103 .nil))) (by decide +kernel)
private theorem p34847 : Nat.Prime 34847 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (19, 1), (131, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p131 .nil)))) (by decide +kernel)
private theorem p461304587 : Nat.Prime 461304587 :=
  certified_prime (a:=2) (f:=[(2, 1), (6619, 1), (34847, 1)]) (.cons p2 (.cons p6619 (.cons p34847 .nil))) (by decide +kernel)
private theorem row5368 : Covered 5368 5369 :=
  one (certified_pair (j:=5368) (d:=105) p461304377 p461304587 (by decide +kernel))
private theorem p682657 : Nat.Prime 682657 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (13, 1), (547, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p547 .nil)))) (by decide +kernel)
private theorem p461476133 : Nat.Prime 461476133 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 2), (682657, 1)]) (.cons p2 (.cons p13 (.cons p682657 .nil))) (by decide +kernel)
private theorem p461476511 : Nat.Prime 461476511 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (11, 1), (193, 1), (21737, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p193 (.cons p21737 .nil))))) (by decide +kernel)
private theorem row5369 : Covered 5369 5370 :=
  one (certified_pair (j:=5369) (d:=189) p461476133 p461476511 (by decide +kernel))
private theorem p647 : Nat.Prime 647 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (19, 1)]) (.cons p2 (.cons p17 (.cons p19 .nil))) (by decide +kernel)
private theorem p991 : Nat.Prime 991 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p15388249 : Nat.Prime 15388249 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (647, 1), (991, 1)]) (.cons p2 (.cons p3 (.cons p647 (.cons p991 .nil)))) (by decide +kernel)
private theorem p461647471 : Nat.Prime 461647471 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (15388249, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p15388249 .nil)))) (by decide +kernel)
private theorem p1787 : Nat.Prime 1787 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (47, 1)]) (.cons p2 (.cons p19 (.cons p47 .nil))) (by decide +kernel)
private theorem p185849 : Nat.Prime 185849 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (1787, 1)]) (.cons p2 (.cons p13 (.cons p1787 .nil))) (by decide +kernel)
private theorem p461648917 : Nat.Prime 461648917 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (23, 1), (185849, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p185849 .nil)))) (by decide +kernel)
private theorem row5370 : Covered 5370 5371 :=
  one (certified_pair (j:=5370) (d:=723) p461647471 p461648917 (by decide +kernel))
private theorem p317 : Nat.Prime 317 :=
  certified_prime (a:=2) (f:=[(2, 2), (79, 1)]) (.cons p2 (.cons p79 .nil)) (by decide +kernel)
private theorem p461819549 : Nat.Prime 461819549 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (29, 1), (317, 1), (661, 1)]) (.cons p2 (.cons p19 (.cons p29 (.cons p317 (.cons p661 .nil))))) (by decide +kernel)
private theorem p15173 : Nat.Prime 15173 :=
  certified_prime (a:=2) (f:=[(2, 2), (3793, 1)]) (.cons p2 (.cons p3793 .nil)) (by decide +kernel)
private theorem p30347 : Nat.Prime 30347 :=
  certified_prime (a:=2) (f:=[(2, 1), (15173, 1)]) (.cons p2 (.cons p15173 .nil)) (by decide +kernel)
private theorem p461820647 : Nat.Prime 461820647 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (1087, 1), (30347, 1)]) (.cons p2 (.cons p7 (.cons p1087 (.cons p30347 .nil)))) (by decide +kernel)
private theorem row5371 : Covered 5371 5372 :=
  one (certified_pair (j:=5371) (d:=549) p461819549 p461820647 (by decide +kernel))
private theorem p127481 : Nat.Prime 127481 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (3187, 1)]) (.cons p2 (.cons p5 (.cons p3187 .nil))) (by decide +kernel)
private theorem p764887 : Nat.Prime 764887 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (127481, 1)]) (.cons p2 (.cons p3 (.cons p127481 .nil))) (by decide +kernel)
private theorem p461991749 : Nat.Prime 461991749 :=
  certified_prime (a:=2) (f:=[(2, 2), (151, 1), (764887, 1)]) (.cons p2 (.cons p151 (.cons p764887 .nil))) (by decide +kernel)
private theorem p21169 : Nat.Prime 21169 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 3), (7, 2)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p7451489 : Nat.Prime 7451489 :=
  certified_prime (a:=3) (f:=[(2, 5), (11, 1), (21169, 1)]) (.cons p2 (.cons p11 (.cons p21169 .nil))) (by decide +kernel)
private theorem p461992319 : Nat.Prime 461992319 :=
  certified_prime (a:=19) (f:=[(2, 1), (31, 1), (7451489, 1)]) (.cons p2 (.cons p31 (.cons p7451489 .nil))) (by decide +kernel)
private theorem row5372 : Covered 5372 5373 :=
  one (certified_pair (j:=5372) (d:=285) p461991749 p461992319 (by decide +kernel))
private theorem p962839 : Nat.Prime 962839 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 2), (149, 1), (359, 1)]) (.cons p2 (.cons p3 (.cons p149 (.cons p359 .nil)))) (by decide +kernel)
private theorem p462162721 : Nat.Prime 462162721 :=
  certified_prime (a:=13) (f:=[(2, 5), (3, 1), (5, 1), (962839, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p962839 .nil)))) (by decide +kernel)
private theorem p82559 : Nat.Prime 82559 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (5897, 1)]) (.cons p2 (.cons p7 (.cons p5897 .nil))) (by decide +kernel)
private theorem p462165283 : Nat.Prime 462165283 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (311, 1), (82559, 1)]) (.cons p2 (.cons p3 (.cons p311 (.cons p82559 .nil)))) (by decide +kernel)
private theorem row5373 : Covered 5373 5374 :=
  one (certified_pair (j:=5373) (d:=1281) p462162721 p462165283 (by decide +kernel))
private theorem p797131 : Nat.Prime 797131 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (17, 1), (521, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p521 .nil))))) (by decide +kernel)
private theorem p462335981 : Nat.Prime 462335981 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (29, 1), (797131, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p797131 .nil)))) (by decide +kernel)
private theorem p23116801 : Nat.Prime 23116801 :=
  certified_prime (a:=17) (f:=[(2, 10), (3, 1), (5, 2), (7, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p43 .nil))))) (by decide +kernel)
private theorem p231168011 : Nat.Prime 231168011 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (23116801, 1)]) (.cons p2 (.cons p5 (.cons p23116801 .nil))) (by decide +kernel)
private theorem p462336023 : Nat.Prime 462336023 :=
  certified_prime (a:=5) (f:=[(2, 1), (231168011, 1)]) (.cons p2 (.cons p231168011 .nil)) (by decide +kernel)
private theorem row5374 : Covered 5374 5375 :=
  one (certified_pair (j:=5374) (d:=21) p462335981 p462336023 (by decide +kernel))
private theorem p1943311 : Nat.Prime 1943311 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (211, 1), (307, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p211 (.cons p307 .nil))))) (by decide +kernel)
private theorem p462508019 : Nat.Prime 462508019 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (17, 1), (1943311, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p1943311 .nil)))) (by decide +kernel)
private theorem p1579 : Nat.Prime 1579 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (263, 1)]) (.cons p2 (.cons p3 (.cons p263 .nil))) (by decide +kernel)
private theorem p18307 : Nat.Prime 18307 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 4), (113, 1)]) (.cons p2 (.cons p3 (.cons p113 .nil))) (by decide +kernel)
private theorem p462508049 : Nat.Prime 462508049 :=
  certified_prime (a:=3) (f:=[(2, 4), (1579, 1), (18307, 1)]) (.cons p2 (.cons p1579 (.cons p18307 .nil))) (by decide +kernel)
private theorem row5375 : Covered 5375 5376 :=
  one (certified_pair (j:=5375) (d:=15) p462508019 p462508049 (by decide +kernel))
private theorem p2142037 : Nat.Prime 2142037 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (13, 1), (23, 1), (199, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p23 (.cons p199 .nil))))) (by decide +kernel)
private theorem p8568149 : Nat.Prime 8568149 :=
  certified_prime (a:=2) (f:=[(2, 2), (2142037, 1)]) (.cons p2 (.cons p2142037 .nil)) (by decide +kernel)
private theorem p462680047 : Nat.Prime 462680047 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (8568149, 1)]) (.cons p2 (.cons p3 (.cons p8568149 .nil))) (by decide +kernel)
private theorem p7219 : Nat.Prime 7219 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (401, 1)]) (.cons p2 (.cons p3 (.cons p401 .nil))) (by decide +kernel)
private theorem p462680149 : Nat.Prime 462680149 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (7, 2), (109, 1), (7219, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p109 (.cons p7219 .nil))))) (by decide +kernel)
private theorem row5376 : Covered 5376 5377 :=
  one (certified_pair (j:=5376) (d:=51) p462680047 p462680149 (by decide +kernel))
private theorem p39901 : Nat.Prime 39901 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 2), (7, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p19 .nil))))) (by decide +kernel)
private theorem p2314259 : Nat.Prime 2314259 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (39901, 1)]) (.cons p2 (.cons p29 (.cons p39901 .nil))) (by decide +kernel)
private theorem p462851801 : Nat.Prime 462851801 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (2314259, 1)]) (.cons p2 (.cons p5 (.cons p2314259 .nil))) (by decide +kernel)
private theorem p10459 : Nat.Prime 10459 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p83 .nil)))) (by decide +kernel)
private theorem p462852587 : Nat.Prime 462852587 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (29, 1), (109, 1), (10459, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p109 (.cons p10459 .nil))))) (by decide +kernel)
private theorem row5377 : Covered 5377 5378 :=
  one (certified_pair (j:=5377) (d:=393) p462851801 p462852587 (by decide +kernel))
private theorem p463024073 : Nat.Prime 463024073 :=
  certified_prime (a:=5) (f:=[(2, 3), (7, 1), (19, 1), (47, 2), (197, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p47 (.cons p197 .nil))))) (by decide +kernel)
private theorem p3527 : Nat.Prime 3527 :=
  certified_prime (a:=5) (f:=[(2, 1), (41, 1), (43, 1)]) (.cons p2 (.cons p41 (.cons p43 .nil))) (by decide +kernel)
private theorem p46302457 : Nat.Prime 46302457 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (547, 1), (3527, 1)]) (.cons p2 (.cons p3 (.cons p547 (.cons p3527 .nil)))) (by decide +kernel)
private theorem p463024571 : Nat.Prime 463024571 :=
  certified_prime (a:=10) (f:=[(2, 1), (5, 1), (46302457, 1)]) (.cons p2 (.cons p5 (.cons p46302457 .nil))) (by decide +kernel)
private theorem row5378 : Covered 5378 5379 :=
  one (certified_pair (j:=5378) (d:=249) p463024073 p463024571 (by decide +kernel))
private theorem p4987 : Nat.Prime 4987 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (277, 1)]) (.cons p2 (.cons p3 (.cons p277 .nil))) (by decide +kernel)
private theorem p119689 : Nat.Prime 119689 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (4987, 1)]) (.cons p2 (.cons p3 (.cons p4987 .nil))) (by decide +kernel)
private theorem p463196431 : Nat.Prime 463196431 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (43, 1), (119689, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43 (.cons p119689 .nil))))) (by decide +kernel)
private theorem p1741 : Nat.Prime 1741 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 .nil)))) (by decide +kernel)
private theorem p739 : Nat.Prime 739 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (41, 1)]) (.cons p2 (.cons p3 (.cons p41 .nil))) (by decide +kernel)
private theorem p22171 : Nat.Prime 22171 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (739, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p739 .nil)))) (by decide +kernel)
private theorem p463196533 : Nat.Prime 463196533 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (1741, 1), (22171, 1)]) (.cons p2 (.cons p3 (.cons p1741 (.cons p22171 .nil)))) (by decide +kernel)
private theorem row5379 : Covered 5379 5380 :=
  one (certified_pair (j:=5379) (d:=51) p463196431 p463196533 (by decide +kernel))
private theorem p49739 : Nat.Prime 49739 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (1913, 1)]) (.cons p2 (.cons p13 (.cons p1913 .nil))) (by decide +kernel)
private theorem p231684263 : Nat.Prime 231684263 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (137, 1), (49739, 1)]) (.cons p2 (.cons p17 (.cons p137 (.cons p49739 .nil)))) (by decide +kernel)
private theorem p463368527 : Nat.Prime 463368527 :=
  certified_prime (a:=5) (f:=[(2, 1), (231684263, 1)]) (.cons p2 (.cons p231684263 .nil)) (by decide +kernel)
private theorem p23168441 : Nat.Prime 23168441 :=
  certified_prime (a:=11) (f:=[(2, 3), (5, 1), (653, 1), (887, 1)]) (.cons p2 (.cons p5 (.cons p653 (.cons p887 .nil)))) (by decide +kernel)
private theorem p463368821 : Nat.Prime 463368821 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (23168441, 1)]) (.cons p2 (.cons p5 (.cons p23168441 .nil))) (by decide +kernel)
private theorem row5380 : Covered 5380 5381 :=
  one (certified_pair (j:=5380) (d:=147) p463368527 p463368821 (by decide +kernel))
private theorem p463540673 : Nat.Prime 463540673 :=
  certified_prime (a:=3) (f:=[(2, 6), (7, 1), (853, 1), (1213, 1)]) (.cons p2 (.cons p7 (.cons p853 (.cons p1213 .nil)))) (by decide +kernel)
private theorem p1583 : Nat.Prime 1583 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (113, 1)]) (.cons p2 (.cons p7 (.cons p113 .nil))) (by decide +kernel)
private theorem p3167 : Nat.Prime 3167 :=
  certified_prime (a:=5) (f:=[(2, 1), (1583, 1)]) (.cons p2 (.cons p1583 .nil)) (by decide +kernel)
private theorem p6653 : Nat.Prime 6653 :=
  certified_prime (a:=2) (f:=[(2, 2), (1663, 1)]) (.cons p2 (.cons p1663 .nil)) (by decide +kernel)
private theorem p463541123 : Nat.Prime 463541123 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (3167, 1), (6653, 1)]) (.cons p2 (.cons p11 (.cons p3167 (.cons p6653 .nil)))) (by decide +kernel)
private theorem row5381 : Covered 5381 5382 :=
  one (certified_pair (j:=5381) (d:=225) p463540673 p463541123 (by decide +kernel))
private theorem p154571 : Nat.Prime 154571 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (13, 1), (29, 1), (41, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p29 (.cons p41 .nil))))) (by decide +kernel)
private theorem p463713001 : Nat.Prime 463713001 :=
  certified_prime (a:=19) (f:=[(2, 3), (3, 1), (5, 3), (154571, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p154571 .nil)))) (by decide +kernel)
private theorem p1201 : Nat.Prime 1201 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p463713307 : Nat.Prime 463713307 :=
  certified_prime (a:=17) (f:=[(2, 1), (3, 1), (7, 1), (29, 1), (317, 1), (1201, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 (.cons p317 (.cons p1201 .nil)))))) (by decide +kernel)
private theorem row5382 : Covered 5382 5383 :=
  one (certified_pair (j:=5382) (d:=153) p463713001 p463713307 (by decide +kernel))
private theorem p15527 : Nat.Prime 15527 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (1109, 1)]) (.cons p2 (.cons p7 (.cons p1109 .nil))) (by decide +kernel)
private theorem p463884653 : Nat.Prime 463884653 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (11, 1), (97, 1), (15527, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p97 (.cons p15527 .nil))))) (by decide +kernel)
private theorem p1104491 : Nat.Prime 1104491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (17, 1), (73, 1), (89, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p73 (.cons p89 .nil))))) (by decide +kernel)
private theorem p46388623 : Nat.Prime 46388623 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (1104491, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1104491 .nil)))) (by decide +kernel)
private theorem p463886231 : Nat.Prime 463886231 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (46388623, 1)]) (.cons p2 (.cons p5 (.cons p46388623 .nil))) (by decide +kernel)
private theorem row5383 : Covered 5383 5384 :=
  one (certified_pair (j:=5383) (d:=789) p463884653 p463886231 (by decide +kernel))
private theorem p2551 : Nat.Prime 2551 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 2), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p11369 : Nat.Prime 11369 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 2), (29, 1)]) (.cons p2 (.cons p7 (.cons p29 .nil))) (by decide +kernel)
private theorem p22739 : Nat.Prime 22739 :=
  certified_prime (a:=2) (f:=[(2, 1), (11369, 1)]) (.cons p2 (.cons p11369 .nil)) (by decide +kernel)
private theorem p464057513 : Nat.Prime 464057513 :=
  certified_prime (a:=3) (f:=[(2, 3), (2551, 1), (22739, 1)]) (.cons p2 (.cons p2551 (.cons p22739 .nil))) (by decide +kernel)
private theorem p464058011 : Nat.Prime 464058011 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (13, 1), (17, 1), (59, 1), (3559, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p17 (.cons p59 (.cons p3559 .nil)))))) (by decide +kernel)
private theorem row5384 : Covered 5384 5385 :=
  one (certified_pair (j:=5384) (d:=249) p464057513 p464058011 (by decide +kernel))
private theorem p171937 : Nat.Prime 171937 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 3), (199, 1)]) (.cons p2 (.cons p3 (.cons p199 .nil))) (by decide +kernel)
private theorem p25790551 : Nat.Prime 25790551 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (171937, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p171937 .nil)))) (by decide +kernel)
private theorem p464229919 : Nat.Prime 464229919 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (25790551, 1)]) (.cons p2 (.cons p3 (.cons p25790551 .nil))) (by decide +kernel)
private theorem p599 : Nat.Prime 599 :=
  certified_prime (a:=7) (f:=[(2, 1), (13, 1), (23, 1)]) (.cons p2 (.cons p13 (.cons p23 .nil))) (by decide +kernel)
private theorem p1074607 : Nat.Prime 1074607 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (13, 1), (23, 1), (599, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p23 (.cons p599 .nil))))) (by decide +kernel)
private theorem p6447643 : Nat.Prime 6447643 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1074607, 1)]) (.cons p2 (.cons p3 (.cons p1074607 .nil))) (by decide +kernel)
private theorem p38685859 : Nat.Prime 38685859 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (6447643, 1)]) (.cons p2 (.cons p3 (.cons p6447643 .nil))) (by decide +kernel)
private theorem p464230309 : Nat.Prime 464230309 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (38685859, 1)]) (.cons p2 (.cons p3 (.cons p38685859 .nil))) (by decide +kernel)
private theorem row5385 : Covered 5385 5386 :=
  one (certified_pair (j:=5385) (d:=195) p464229919 p464230309 (by decide +kernel))
private theorem p10781 : Nat.Prime 10781 :=
  certified_prime (a:=10) (f:=[(2, 2), (5, 1), (7, 2), (11, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p464402357 : Nat.Prime 464402357 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 2), (89, 1), (10781, 1)]) (.cons p2 (.cons p11 (.cons p89 (.cons p10781 .nil)))) (by decide +kernel)
private theorem p727 : Nat.Prime 727 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (11, 2)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p543797 : Nat.Prime 543797 :=
  certified_prime (a:=3) (f:=[(2, 2), (11, 1), (17, 1), (727, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p727 .nil)))) (by decide +kernel)
private theorem p464402639 : Nat.Prime 464402639 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (61, 1), (543797, 1)]) (.cons p2 (.cons p7 (.cons p61 (.cons p543797 .nil)))) (by decide +kernel)
private theorem row5386 : Covered 5386 5387 :=
  one (certified_pair (j:=5386) (d:=141) p464402357 p464402639 (by decide +kernel))
private theorem p149381 : Nat.Prime 149381 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (7, 1), (11, 1), (97, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p97 .nil))))) (by decide +kernel)
private theorem p464574911 : Nat.Prime 464574911 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (311, 1), (149381, 1)]) (.cons p2 (.cons p5 (.cons p311 (.cons p149381 .nil)))) (by decide +kernel)
private theorem p829 : Nat.Prime 829 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p464574917 : Nat.Prime 464574917 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 2), (829, 2)]) (.cons p2 (.cons p13 (.cons p829 .nil))) (by decide +kernel)
private theorem row5387 : Covered 5387 5388 :=
  one (certified_pair (j:=5387) (d:=3) p464574911 p464574917 (by decide +kernel))
private theorem p464747293 : Nat.Prime 464747293 :=
  certified_prime (a:=11) (f:=[(2, 2), (3, 2), (17, 1), (23, 1), (137, 1), (241, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p23 (.cons p137 (.cons p241 .nil)))))) (by decide +kernel)
private theorem p96221 : Nat.Prime 96221 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (17, 1), (283, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p283 .nil)))) (by decide +kernel)
private theorem p464747431 : Nat.Prime 464747431 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (23, 1), (96221, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p23 (.cons p96221 .nil)))))) (by decide +kernel)
private theorem row5388 : Covered 5388 5389 :=
  one (certified_pair (j:=5388) (d:=69) p464747293 p464747431 (by decide +kernel))
private theorem p62827 : Nat.Prime 62827 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (37, 1), (283, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p283 .nil)))) (by decide +kernel)
private theorem p23245991 : Nat.Prime 23245991 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (37, 1), (62827, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p62827 .nil)))) (by decide +kernel)
private theorem p464919821 : Nat.Prime 464919821 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (23245991, 1)]) (.cons p2 (.cons p5 (.cons p23245991 .nil))) (by decide +kernel)
private theorem p21132721 : Nat.Prime 21132721 :=
  certified_prime (a:=31) (f:=[(2, 4), (3, 2), (5, 1), (7, 2), (599, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p599 .nil))))) (by decide +kernel)
private theorem p464919863 : Nat.Prime 464919863 :=
  certified_prime (a:=7) (f:=[(2, 1), (11, 1), (21132721, 1)]) (.cons p2 (.cons p11 (.cons p21132721 .nil))) (by decide +kernel)
private theorem row5389 : Covered 5389 5390 :=
  one (certified_pair (j:=5389) (d:=21) p464919821 p464919863 (by decide +kernel))
private theorem p1237 : Nat.Prime 1237 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p103 .nil))) (by decide +kernel)
private theorem p58136527 : Nat.Prime 58136527 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (373, 1), (1237, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p373 (.cons p1237 .nil))))) (by decide +kernel)
private theorem p232546109 : Nat.Prime 232546109 :=
  certified_prime (a:=2) (f:=[(2, 2), (58136527, 1)]) (.cons p2 (.cons p58136527 .nil)) (by decide +kernel)
private theorem p465092219 : Nat.Prime 465092219 :=
  certified_prime (a:=2) (f:=[(2, 1), (232546109, 1)]) (.cons p2 (.cons p232546109 .nil)) (by decide +kernel)
private theorem p15073 : Nat.Prime 15073 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (157, 1)]) (.cons p2 (.cons p3 (.cons p157 .nil))) (by decide +kernel)
private theorem p465092489 : Nat.Prime 465092489 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (19, 1), (29, 1), (15073, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p29 (.cons p15073 .nil))))) (by decide +kernel)
private theorem row5390 : Covered 5390 5391 :=
  one (certified_pair (j:=5390) (d:=135) p465092219 p465092489 (by decide +kernel))
private theorem p6869 : Nat.Prime 6869 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (101, 1)]) (.cons p2 (.cons p17 (.cons p101 .nil))) (by decide +kernel)
private theorem p465264847 : Nat.Prime 465264847 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (53, 1), (71, 1), (6869, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p71 (.cons p6869 .nil))))) (by decide +kernel)
private theorem p102301 : Nat.Prime 102301 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (5, 2), (11, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p31 .nil))))) (by decide +kernel)
private theorem p465264949 : Nat.Prime 465264949 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (379, 1), (102301, 1)]) (.cons p2 (.cons p3 (.cons p379 (.cons p102301 .nil)))) (by decide +kernel)
private theorem row5391 : Covered 5391 5392 :=
  one (certified_pair (j:=5391) (d:=51) p465264847 p465264949 (by decide +kernel))
private theorem p20161 : Nat.Prime 20161 :=
  certified_prime (a:=13) (f:=[(2, 6), (3, 2), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p465436847 : Nat.Prime 465436847 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (17, 1), (97, 1), (20161, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p97 (.cons p20161 .nil))))) (by decide +kernel)
private theorem p77573 : Nat.Prime 77573 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (41, 1), (43, 1)]) (.cons p2 (.cons p11 (.cons p41 (.cons p43 .nil)))) (by decide +kernel)
private theorem p4654381 : Nat.Prime 4654381 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (77573, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p77573 .nil)))) (by decide +kernel)
private theorem p465438101 : Nat.Prime 465438101 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (4654381, 1)]) (.cons p2 (.cons p5 (.cons p4654381 .nil))) (by decide +kernel)
private theorem row5392 : Covered 5392 5393 :=
  one (certified_pair (j:=5392) (d:=627) p465436847 p465438101 (by decide +kernel))
private theorem p116402501 : Nat.Prime 116402501 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 4), (101, 1), (461, 1)]) (.cons p2 (.cons p5 (.cons p101 (.cons p461 .nil)))) (by decide +kernel)
private theorem p232805003 : Nat.Prime 232805003 :=
  certified_prime (a:=2) (f:=[(2, 1), (116402501, 1)]) (.cons p2 (.cons p116402501 .nil)) (by decide +kernel)
private theorem p465610007 : Nat.Prime 465610007 :=
  certified_prime (a:=5) (f:=[(2, 1), (232805003, 1)]) (.cons p2 (.cons p232805003 .nil)) (by decide +kernel)
private theorem p13463 : Nat.Prime 13463 :=
  certified_prime (a:=5) (f:=[(2, 1), (53, 1), (127, 1)]) (.cons p2 (.cons p53 (.cons p127 .nil))) (by decide +kernel)
private theorem p80779 : Nat.Prime 80779 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13463, 1)]) (.cons p2 (.cons p3 (.cons p13463 .nil))) (by decide +kernel)
private theorem p465610157 : Nat.Prime 465610157 :=
  certified_prime (a:=5) (f:=[(2, 2), (11, 1), (131, 1), (80779, 1)]) (.cons p2 (.cons p11 (.cons p131 (.cons p80779 .nil)))) (by decide +kernel)
private theorem row5393 : Covered 5393 5394 :=
  one (certified_pair (j:=5393) (d:=75) p465610007 p465610157 (by decide +kernel))
private theorem p1725121 : Nat.Prime 1725121 :=
  certified_prime (a:=21) (f:=[(2, 6), (3, 2), (5, 1), (599, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p599 .nil)))) (by decide +kernel)
private theorem p465782671 : Nat.Prime 465782671 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 3), (5, 1), (1725121, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1725121 .nil)))) (by decide +kernel)
private theorem p1777 : Nat.Prime 1777 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p37 .nil))) (by decide +kernel)
private theorem p7109 : Nat.Prime 7109 :=
  certified_prime (a:=2) (f:=[(2, 2), (1777, 1)]) (.cons p2 (.cons p1777 .nil)) (by decide +kernel)
private theorem p426541 : Nat.Prime 426541 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7109, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7109 .nil)))) (by decide +kernel)
private theorem p465782773 : Nat.Prime 465782773 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (13, 1), (426541, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p426541 .nil))))) (by decide +kernel)
private theorem row5394 : Covered 5394 5395 :=
  one (certified_pair (j:=5394) (d:=51) p465782671 p465782773 (by decide +kernel))
private theorem p11648869 : Nat.Prime 11648869 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 2), (11, 1), (1801, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p1801 .nil))))) (by decide +kernel)
private theorem p465954761 : Nat.Prime 465954761 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (11648869, 1)]) (.cons p2 (.cons p5 (.cons p11648869 .nil))) (by decide +kernel)
private theorem p465956027 : Nat.Prime 465956027 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (47, 1), (101, 1), (2887, 1)]) (.cons p2 (.cons p17 (.cons p47 (.cons p101 (.cons p2887 .nil))))) (by decide +kernel)
private theorem row5395 : Covered 5395 5396 :=
  one (certified_pair (j:=5395) (d:=633) p465954761 p465956027 (by decide +kernel))
private theorem p27091 : Nat.Prime 27091 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (7, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p43 .nil))))) (by decide +kernel)
private theorem p466127747 : Nat.Prime 466127747 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (1229, 1), (27091, 1)]) (.cons p2 (.cons p7 (.cons p1229 (.cons p27091 .nil)))) (by decide +kernel)
private theorem p303469 : Nat.Prime 303469 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 3), (19, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p19 .nil)))) (by decide +kernel)
private theorem p7283257 : Nat.Prime 7283257 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (303469, 1)]) (.cons p2 (.cons p3 (.cons p303469 .nil))) (by decide +kernel)
private theorem p466128449 : Nat.Prime 466128449 :=
  certified_prime (a:=3) (f:=[(2, 6), (7283257, 1)]) (.cons p2 (.cons p7283257 .nil)) (by decide +kernel)
private theorem row5396 : Covered 5396 5397 :=
  one (certified_pair (j:=5396) (d:=351) p466127747 p466128449 (by decide +kernel))
private theorem p466300759 : Nat.Prime 466300759 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 2), (11, 1), (23, 1), (6269, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p23 (.cons p6269 .nil)))))) (by decide +kernel)
private theorem p4317601 : Nat.Prime 4317601 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 1), (5, 2), (7, 1), (257, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p257 .nil))))) (by decide +kernel)
private theorem p466300909 : Nat.Prime 466300909 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 3), (4317601, 1)]) (.cons p2 (.cons p3 (.cons p4317601 .nil))) (by decide +kernel)
private theorem row5397 : Covered 5397 5398 :=
  one (certified_pair (j:=5397) (d:=75) p466300759 p466300909 (by decide +kernel))
private theorem p3319 : Nat.Prime 3319 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (7, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p79 .nil)))) (by decide +kernel)
private theorem p59743 : Nat.Prime 59743 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (3319, 1)]) (.cons p2 (.cons p3 (.cons p3319 .nil))) (by decide +kernel)
private theorem p233236673 : Nat.Prime 233236673 :=
  certified_prime (a:=3) (f:=[(2, 6), (61, 1), (59743, 1)]) (.cons p2 (.cons p61 (.cons p59743 .nil))) (by decide +kernel)
private theorem p466473347 : Nat.Prime 466473347 :=
  certified_prime (a:=2) (f:=[(2, 1), (233236673, 1)]) (.cons p2 (.cons p233236673 .nil)) (by decide +kernel)
private theorem p3301 : Nat.Prime 3301 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p158449 : Nat.Prime 158449 :=
  certified_prime (a:=19) (f:=[(2, 4), (3, 1), (3301, 1)]) (.cons p2 (.cons p3 (.cons p3301 .nil))) (by decide +kernel)
private theorem p466473857 : Nat.Prime 466473857 :=
  certified_prime (a:=3) (f:=[(2, 7), (23, 1), (158449, 1)]) (.cons p2 (.cons p23 (.cons p158449 .nil))) (by decide +kernel)
private theorem row5398 : Covered 5398 5399 :=
  one (certified_pair (j:=5398) (d:=255) p466473347 p466473857 (by decide +kernel))
private theorem p12280157 : Nat.Prime 12280157 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (19, 1), (41, 1), (563, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p41 (.cons p563 .nil))))) (by decide +kernel)
private theorem p466645967 : Nat.Prime 466645967 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (12280157, 1)]) (.cons p2 (.cons p19 (.cons p12280157 .nil))) (by decide +kernel)
private theorem p5437 : Nat.Prime 5437 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (151, 1)]) (.cons p2 (.cons p3 (.cons p151 .nil))) (by decide +kernel)
private theorem p466646837 : Nat.Prime 466646837 :=
  certified_prime (a:=2) (f:=[(2, 2), (43, 1), (499, 1), (5437, 1)]) (.cons p2 (.cons p43 (.cons p499 (.cons p5437 .nil)))) (by decide +kernel)
private theorem row5399 : Covered 5399 5400 :=
  one (certified_pair (j:=5399) (d:=435) p466645967 p466646837 (by decide +kernel))
private theorem p466819231 : Nat.Prime 466819231 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (53, 1), (331, 1), (887, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p53 (.cons p331 (.cons p887 .nil)))))) (by decide +kernel)
private theorem p466819237 : Nat.Prime 466819237 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (13, 2), (277, 2)]) (.cons p2 (.cons p3 (.cons p13 (.cons p277 .nil)))) (by decide +kernel)
private theorem row5400 : Covered 5400 5401 :=
  one (certified_pair (j:=5400) (d:=3) p466819231 p466819237 (by decide +kernel))
private theorem p219451 : Nat.Prime 219451 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 2), (7, 1), (11, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p19 .nil)))))) (by decide +kernel)
private theorem p466991729 : Nat.Prime 466991729 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (19, 1), (219451, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p219451 .nil)))) (by decide +kernel)
private theorem p6310709 : Nat.Prime 6310709 :=
  certified_prime (a:=2) (f:=[(2, 2), (163, 1), (9679, 1)]) (.cons p2 (.cons p163 (.cons p9679 .nil))) (by decide +kernel)
private theorem p466992467 : Nat.Prime 466992467 :=
  certified_prime (a:=2) (f:=[(2, 1), (37, 1), (6310709, 1)]) (.cons p2 (.cons p37 (.cons p6310709 .nil))) (by decide +kernel)
private theorem row5401 : Covered 5401 5402 :=
  one (certified_pair (j:=5401) (d:=369) p466991729 p466992467 (by decide +kernel))
private theorem p467164559 : Nat.Prime 467164559 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (3109, 1), (10733, 1)]) (.cons p2 (.cons p7 (.cons p3109 (.cons p10733 .nil)))) (by decide +kernel)
private theorem p2143 : Nat.Prime 2143 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p54499 : Nat.Prime 54499 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (31, 1), (293, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p293 .nil)))) (by decide +kernel)
private theorem p467165429 : Nat.Prime 467165429 :=
  certified_prime (a:=2) (f:=[(2, 2), (2143, 1), (54499, 1)]) (.cons p2 (.cons p2143 (.cons p54499 .nil))) (by decide +kernel)
private theorem row5402 : Covered 5402 5403 :=
  one (certified_pair (j:=5402) (d:=435) p467164559 p467165429 (by decide +kernel))
private theorem p786763 : Nat.Prime 786763 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (109, 1), (401, 1)]) (.cons p2 (.cons p3 (.cons p109 (.cons p401 .nil)))) (by decide +kernel)
private theorem p467337223 : Nat.Prime 467337223 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (11, 1), (786763, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p786763 .nil)))) (by decide +kernel)
private theorem p467338621 : Nat.Prime 467338621 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (43, 1), (113, 1), (229, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p43 (.cons p113 (.cons p229 .nil))))))) (by decide +kernel)
private theorem row5403 : Covered 5403 5404 :=
  one (certified_pair (j:=5403) (d:=699) p467337223 p467338621 (by decide +kernel))
private theorem p677 : Nat.Prime 677 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 2)]) (.cons p2 (.cons p13 .nil)) (by decide +kernel)
private theorem p5417 : Nat.Prime 5417 :=
  certified_prime (a:=3) (f:=[(2, 3), (677, 1)]) (.cons p2 (.cons p677 .nil)) (by decide +kernel)
private theorem p260017 : Nat.Prime 260017 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (5417, 1)]) (.cons p2 (.cons p3 (.cons p5417 .nil))) (by decide +kernel)
private theorem p467510567 : Nat.Prime 467510567 :=
  certified_prime (a:=5) (f:=[(2, 1), (29, 1), (31, 1), (260017, 1)]) (.cons p2 (.cons p29 (.cons p31 (.cons p260017 .nil)))) (by decide +kernel)
private theorem p5279 : Nat.Prime 5279 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (13, 1), (29, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p29 .nil)))) (by decide +kernel)
private theorem p158371 : Nat.Prime 158371 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (5279, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p5279 .nil)))) (by decide +kernel)
private theorem p116877799 : Nat.Prime 116877799 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (41, 1), (158371, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p158371 .nil)))) (by decide +kernel)
private theorem p467511197 : Nat.Prime 467511197 :=
  certified_prime (a:=2) (f:=[(2, 2), (116877799, 1)]) (.cons p2 (.cons p116877799 .nil)) (by decide +kernel)
private theorem row5404 : Covered 5404 5405 :=
  one (certified_pair (j:=5404) (d:=315) p467510567 p467511197 (by decide +kernel))
private theorem p26597 : Nat.Prime 26597 :=
  certified_prime (a:=2) (f:=[(2, 2), (61, 1), (109, 1)]) (.cons p2 (.cons p61 (.cons p109 .nil))) (by decide +kernel)
private theorem p212777 : Nat.Prime 212777 :=
  certified_prime (a:=3) (f:=[(2, 3), (26597, 1)]) (.cons p2 (.cons p26597 .nil)) (by decide +kernel)
private theorem p467683847 : Nat.Prime 467683847 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (157, 1), (212777, 1)]) (.cons p2 (.cons p7 (.cons p157 (.cons p212777 .nil)))) (by decide +kernel)
private theorem p2539 : Nat.Prime 2539 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p4676839 : Nat.Prime 4676839 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 1), (307, 1), (2539, 1)]) (.cons p2 (.cons p3 (.cons p307 (.cons p2539 .nil)))) (by decide +kernel)
private theorem p467683901 : Nat.Prime 467683901 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (4676839, 1)]) (.cons p2 (.cons p5 (.cons p4676839 .nil))) (by decide +kernel)
private theorem row5405 : Covered 5405 5406 :=
  one (certified_pair (j:=5405) (d:=27) p467683847 p467683901 (by decide +kernel))
private theorem p49477 : Nat.Prime 49477 :=
  certified_prime (a:=11) (f:=[(2, 2), (3, 1), (7, 1), (19, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p31 .nil))))) (by decide +kernel)
private theorem p197909 : Nat.Prime 197909 :=
  certified_prime (a:=2) (f:=[(2, 2), (49477, 1)]) (.cons p2 (.cons p49477 .nil)) (by decide +kernel)
private theorem p467856877 : Nat.Prime 467856877 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (197, 1), (197909, 1)]) (.cons p2 (.cons p3 (.cons p197 (.cons p197909 .nil)))) (by decide +kernel)
private theorem p63241 : Nat.Prime 63241 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (17, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p31 .nil))))) (by decide +kernel)
private theorem p467856919 : Nat.Prime 467856919 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (137, 1), (63241, 1)]) (.cons p2 (.cons p3 (.cons p137 (.cons p63241 .nil)))) (by decide +kernel)
private theorem row5406 : Covered 5406 5407 :=
  one (certified_pair (j:=5406) (d:=21) p467856877 p467856919 (by decide +kernel))
private theorem p468029651 : Nat.Prime 468029651 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (11, 1), (37, 1), (109, 1), (211, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p37 (.cons p109 (.cons p211 .nil)))))) (by decide +kernel)
private theorem p325021 : Nat.Prime 325021 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (5417, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p5417 .nil)))) (by decide +kernel)
private theorem p29251891 : Nat.Prime 29251891 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (325021, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p325021 .nil)))) (by decide +kernel)
private theorem p468030257 : Nat.Prime 468030257 :=
  certified_prime (a:=3) (f:=[(2, 4), (29251891, 1)]) (.cons p2 (.cons p29251891 .nil)) (by decide +kernel)
private theorem row5407 : Covered 5407 5408 :=
  one (certified_pair (j:=5407) (d:=303) p468029651 p468030257 (by decide +kernel))
private theorem p4703 : Nat.Prime 4703 :=
  certified_prime (a:=5) (f:=[(2, 1), (2351, 1)]) (.cons p2 (.cons p2351 .nil)) (by decide +kernel)
private theorem p468202463 : Nat.Prime 468202463 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (13, 1), (547, 1), (4703, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p547 (.cons p4703 .nil))))) (by decide +kernel)
private theorem p28549 : Nat.Prime 28549 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (13, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p61 .nil)))) (by decide +kernel)
private theorem p23410181 : Nat.Prime 23410181 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (41, 1), (28549, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p28549 .nil)))) (by decide +kernel)
private theorem p468203621 : Nat.Prime 468203621 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (23410181, 1)]) (.cons p2 (.cons p5 (.cons p23410181 .nil))) (by decide +kernel)
private theorem row5408 : Covered 5408 5409 :=
  one (certified_pair (j:=5408) (d:=579) p468202463 p468203621 (by decide +kernel))
private theorem p2647 : Nat.Prime 2647 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (7, 2)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p468376063 : Nat.Prime 468376063 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (383, 1), (2647, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p383 (.cons p2647 .nil)))))) (by decide +kernel)
private theorem p919 : Nat.Prime 919 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 3), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p3677 : Nat.Prime 3677 :=
  certified_prime (a:=2) (f:=[(2, 2), (919, 1)]) (.cons p2 (.cons p919 .nil)) (by decide +kernel)
private theorem p468376261 : Nat.Prime 468376261 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (11, 1), (193, 1), (3677, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p193 (.cons p3677 .nil)))))) (by decide +kernel)
private theorem row5409 : Covered 5409 5410 :=
  one (certified_pair (j:=5409) (d:=99) p468376063 p468376261 (by decide +kernel))
private theorem p7927 : Nat.Prime 7927 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1321, 1)]) (.cons p2 (.cons p3 (.cons p1321 .nil))) (by decide +kernel)
private theorem p234274559 : Nat.Prime 234274559 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (2111, 1), (7927, 1)]) (.cons p2 (.cons p7 (.cons p2111 (.cons p7927 .nil)))) (by decide +kernel)
private theorem p468549119 : Nat.Prime 468549119 :=
  certified_prime (a:=11) (f:=[(2, 1), (234274559, 1)]) (.cons p2 (.cons p234274559 .nil)) (by decide +kernel)
private theorem p2803 : Nat.Prime 2803 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (467, 1)]) (.cons p2 (.cons p3 (.cons p467 .nil))) (by decide +kernel)
private theorem p16733911 : Nat.Prime 16733911 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (199, 1), (2803, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p199 (.cons p2803 .nil))))) (by decide +kernel)
private theorem p468549509 : Nat.Prime 468549509 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (16733911, 1)]) (.cons p2 (.cons p7 (.cons p16733911 .nil))) (by decide +kernel)
private theorem row5410 : Covered 5410 5411 :=
  one (certified_pair (j:=5410) (d:=195) p468549119 p468549509 (by decide +kernel))
private theorem p234361 : Nat.Prime 234361 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 3), (5, 1), (7, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p31 .nil))))) (by decide +kernel)
private theorem p2343611 : Nat.Prime 2343611 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (234361, 1)]) (.cons p2 (.cons p5 (.cons p234361 .nil))) (by decide +kernel)
private theorem p117180551 : Nat.Prime 117180551 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 2), (2343611, 1)]) (.cons p2 (.cons p5 (.cons p2343611 .nil))) (by decide +kernel)
private theorem p234361103 : Nat.Prime 234361103 :=
  certified_prime (a:=5) (f:=[(2, 1), (117180551, 1)]) (.cons p2 (.cons p117180551 .nil)) (by decide +kernel)
private theorem p468722207 : Nat.Prime 468722207 :=
  certified_prime (a:=5) (f:=[(2, 1), (234361103, 1)]) (.cons p2 (.cons p234361103 .nil)) (by decide +kernel)
private theorem p1423 : Nat.Prime 1423 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (79, 1)]) (.cons p2 (.cons p3 (.cons p79 .nil))) (by decide +kernel)
private theorem p8539 : Nat.Prime 8539 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1423, 1)]) (.cons p2 (.cons p3 (.cons p1423 .nil))) (by decide +kernel)
private theorem p2287 : Nat.Prime 2287 :=
  certified_prime (a:=19) (f:=[(2, 1), (3, 2), (127, 1)]) (.cons p2 (.cons p3 (.cons p127 .nil))) (by decide +kernel)
private theorem p13723 : Nat.Prime 13723 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (2287, 1)]) (.cons p2 (.cons p3 (.cons p2287 .nil))) (by decide +kernel)
private theorem p468722789 : Nat.Prime 468722789 :=
  certified_prime (a:=2) (f:=[(2, 2), (8539, 1), (13723, 1)]) (.cons p2 (.cons p8539 (.cons p13723 .nil))) (by decide +kernel)
private theorem row5411 : Covered 5411 5412 :=
  one (certified_pair (j:=5411) (d:=291) p468722207 p468722789 (by decide +kernel))
private theorem p3607 : Nat.Prime 3607 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (601, 1)]) (.cons p2 (.cons p3 (.cons p601 .nil))) (by decide +kernel)
private theorem p78149263 : Nat.Prime 78149263 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (23, 1), (157, 1), (3607, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p157 (.cons p3607 .nil))))) (by decide +kernel)
private theorem p468895579 : Nat.Prime 468895579 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (78149263, 1)]) (.cons p2 (.cons p3 (.cons p78149263 .nil))) (by decide +kernel)
private theorem p5701 : Nat.Prime 5701 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 2), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p468895849 : Nat.Prime 468895849 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (23, 1), (149, 1), (5701, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p149 (.cons p5701 .nil))))) (by decide +kernel)
private theorem row5412 : Covered 5412 5413 :=
  one (certified_pair (j:=5412) (d:=135) p468895579 p468895849 (by decide +kernel))
private theorem p113083 : Nat.Prime 113083 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (47, 1), (401, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p401 .nil)))) (by decide +kernel)
private theorem p234534143 : Nat.Prime 234534143 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (61, 1), (113083, 1)]) (.cons p2 (.cons p17 (.cons p61 (.cons p113083 .nil)))) (by decide +kernel)
private theorem p469068287 : Nat.Prime 469068287 :=
  certified_prime (a:=5) (f:=[(2, 1), (234534143, 1)]) (.cons p2 (.cons p234534143 .nil)) (by decide +kernel)
private theorem p45523 : Nat.Prime 45523 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 4), (281, 1)]) (.cons p2 (.cons p3 (.cons p281 .nil))) (by decide +kernel)
private theorem p728369 : Nat.Prime 728369 :=
  certified_prime (a:=3) (f:=[(2, 4), (45523, 1)]) (.cons p2 (.cons p45523 .nil)) (by decide +kernel)
private theorem p469069637 : Nat.Prime 469069637 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (23, 1), (728369, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p728369 .nil)))) (by decide +kernel)
private theorem row5413 : Covered 5413 5414 :=
  one (certified_pair (j:=5413) (d:=675) p469068287 p469069637 (by decide +kernel))
private theorem p35809 : Nat.Prime 35809 :=
  certified_prime (a:=13) (f:=[(2, 5), (3, 1), (373, 1)]) (.cons p2 (.cons p3 (.cons p373 .nil))) (by decide +kernel)
private theorem p644563 : Nat.Prime 644563 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (35809, 1)]) (.cons p2 (.cons p3 (.cons p35809 .nil))) (by decide +kernel)
private theorem p2578253 : Nat.Prime 2578253 :=
  certified_prime (a:=2) (f:=[(2, 2), (644563, 1)]) (.cons p2 (.cons p644563 .nil)) (by decide +kernel)
private theorem p469242047 : Nat.Prime 469242047 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (13, 1), (2578253, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p2578253 .nil)))) (by decide +kernel)
private theorem p243889 : Nat.Prime 243889 :=
  certified_prime (a:=17) (f:=[(2, 4), (3, 1), (5081, 1)]) (.cons p2 (.cons p3 (.cons p5081 .nil))) (by decide +kernel)
private theorem p469242437 : Nat.Prime 469242437 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (37, 1), (243889, 1)]) (.cons p2 (.cons p13 (.cons p37 (.cons p243889 .nil)))) (by decide +kernel)
private theorem row5414 : Covered 5414 5415 :=
  one (certified_pair (j:=5414) (d:=195) p469242047 p469242437 (by decide +kernel))
private theorem p1291 : Nat.Prime 1291 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43 .nil)))) (by decide +kernel)
private theorem p60601 : Nat.Prime 60601 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (5, 2), (101, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p101 .nil)))) (by decide +kernel)
private theorem p469415347 : Nat.Prime 469415347 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1291, 1), (60601, 1)]) (.cons p2 (.cons p3 (.cons p1291 (.cons p60601 .nil)))) (by decide +kernel)
private theorem p469415761 : Nat.Prime 469415761 :=
  certified_prime (a:=14) (f:=[(2, 4), (3, 1), (5, 1), (11, 1), (269, 1), (661, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p269 (.cons p661 .nil)))))) (by decide +kernel)
private theorem row5415 : Covered 5415 5416 :=
  one (certified_pair (j:=5415) (d:=207) p469415347 p469415761 (by decide +kernel))
private theorem p541001 : Nat.Prime 541001 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 3), (541, 1)]) (.cons p2 (.cons p5 (.cons p541 .nil))) (by decide +kernel)
private theorem p33542063 : Nat.Prime 33542063 :=
  certified_prime (a:=5) (f:=[(2, 1), (31, 1), (541001, 1)]) (.cons p2 (.cons p31 (.cons p541001 .nil))) (by decide +kernel)
private theorem p469588883 : Nat.Prime 469588883 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (33542063, 1)]) (.cons p2 (.cons p7 (.cons p33542063 .nil))) (by decide +kernel)
private theorem p2707 : Nat.Prime 2707 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p41 .nil)))) (by decide +kernel)
private theorem p2257639 : Nat.Prime 2257639 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (139, 1), (2707, 1)]) (.cons p2 (.cons p3 (.cons p139 (.cons p2707 .nil)))) (by decide +kernel)
private theorem p469588913 : Nat.Prime 469588913 :=
  certified_prime (a:=3) (f:=[(2, 4), (13, 1), (2257639, 1)]) (.cons p2 (.cons p13 (.cons p2257639 .nil))) (by decide +kernel)
private theorem row5416 : Covered 5416 5417 :=
  one (certified_pair (j:=5416) (d:=15) p469588883 p469588913 (by decide +kernel))
private theorem p108943 : Nat.Prime 108943 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (67, 1), (271, 1)]) (.cons p2 (.cons p3 (.cons p67 (.cons p271 .nil)))) (by decide +kernel)
private theorem p469762217 : Nat.Prime 469762217 :=
  certified_prime (a:=5) (f:=[(2, 3), (7, 2), (11, 1), (108943, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p108943 .nil)))) (by decide +kernel)
private theorem p36931 : Nat.Prime 36931 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (1231, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1231 .nil)))) (by decide +kernel)
private theorem p46976233 : Nat.Prime 46976233 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (53, 1), (36931, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p36931 .nil)))) (by decide +kernel)
private theorem p469762331 : Nat.Prime 469762331 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (46976233, 1)]) (.cons p2 (.cons p5 (.cons p46976233 .nil))) (by decide +kernel)
private theorem row5417 : Covered 5417 5418 :=
  one (certified_pair (j:=5417) (d:=57) p469762217 p469762331 (by decide +kernel))
private theorem p78322537 : Nat.Prime 78322537 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 2), (17, 1), (61, 1), (1049, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p61 (.cons p1049 .nil))))) (by decide +kernel)
private theorem p469935223 : Nat.Prime 469935223 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (78322537, 1)]) (.cons p2 (.cons p3 (.cons p78322537 .nil))) (by decide +kernel)
private theorem p32771 : Nat.Prime 32771 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (29, 1), (113, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p113 .nil)))) (by decide +kernel)
private theorem p469936141 : Nat.Prime 469936141 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (5, 1), (239, 1), (32771, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p239 (.cons p32771 .nil))))) (by decide +kernel)
private theorem row5418 : Covered 5418 5419 :=
  one (certified_pair (j:=5418) (d:=459) p469935223 p469936141 (by decide +kernel))
private theorem p27673 : Nat.Prime 27673 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (1153, 1)]) (.cons p2 (.cons p3 (.cons p1153 .nil))) (by decide +kernel)
private theorem p7582403 : Nat.Prime 7582403 :=
  certified_prime (a:=2) (f:=[(2, 1), (137, 1), (27673, 1)]) (.cons p2 (.cons p137 (.cons p27673 .nil))) (by decide +kernel)
private theorem p470108987 : Nat.Prime 470108987 :=
  certified_prime (a:=2) (f:=[(2, 1), (31, 1), (7582403, 1)]) (.cons p2 (.cons p31 (.cons p7582403 .nil))) (by decide +kernel)
private theorem p2026333 : Nat.Prime 2026333 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (7, 1), (11, 1), (17, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p17 (.cons p43 .nil)))))) (by decide +kernel)
private theorem p470109257 : Nat.Prime 470109257 :=
  certified_prime (a:=3) (f:=[(2, 3), (29, 1), (2026333, 1)]) (.cons p2 (.cons p29 (.cons p2026333 .nil))) (by decide +kernel)
private theorem row5419 : Covered 5419 5420 :=
  one (certified_pair (j:=5419) (d:=135) p470108987 p470109257 (by decide +kernel))
private theorem p2503 : Nat.Prime 2503 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (139, 1)]) (.cons p2 (.cons p3 (.cons p139 .nil))) (by decide +kernel)
private theorem p25031 : Nat.Prime 25031 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (2503, 1)]) (.cons p2 (.cons p5 (.cons p2503 .nil))) (by decide +kernel)
private theorem p470282429 : Nat.Prime 470282429 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (11, 1), (61, 1), (25031, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p61 (.cons p25031 .nil))))) (by decide +kernel)
private theorem p83177 : Nat.Prime 83177 :=
  certified_prime (a:=3) (f:=[(2, 3), (37, 1), (281, 1)]) (.cons p2 (.cons p37 (.cons p281 .nil))) (by decide +kernel)
private theorem p470282759 : Nat.Prime 470282759 :=
  certified_prime (a:=7) (f:=[(2, 1), (11, 1), (257, 1), (83177, 1)]) (.cons p2 (.cons p11 (.cons p257 (.cons p83177 .nil)))) (by decide +kernel)
private theorem row5420 : Covered 5420 5421 :=
  one (certified_pair (j:=5420) (d:=165) p470282429 p470282759 (by decide +kernel))
private theorem p1811 : Nat.Prime 1811 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (181, 1)]) (.cons p2 (.cons p5 (.cons p181 .nil))) (by decide +kernel)
private theorem p445507 : Nat.Prime 445507 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (41, 1), (1811, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p1811 .nil)))) (by decide +kernel)
private theorem p470455393 : Nat.Prime 470455393 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (11, 1), (445507, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p445507 .nil)))) (by decide +kernel)
private theorem p929 : Nat.Prime 929 :=
  certified_prime (a:=3) (f:=[(2, 5), (29, 1)]) (.cons p2 (.cons p29 .nil)) (by decide +kernel)
private theorem p8712163 : Nat.Prime 8712163 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (521, 1), (929, 1)]) (.cons p2 (.cons p3 (.cons p521 (.cons p929 .nil)))) (by decide +kernel)
private theorem p470456803 : Nat.Prime 470456803 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (8712163, 1)]) (.cons p2 (.cons p3 (.cons p8712163 .nil))) (by decide +kernel)
private theorem row5421 : Covered 5421 5422 :=
  one (certified_pair (j:=5421) (d:=705) p470455393 p470456803 (by decide +kernel))
private theorem p88001 : Nat.Prime 88001 :=
  certified_prime (a:=6) (f:=[(2, 6), (5, 3), (11, 1)]) (.cons p2 (.cons p5 (.cons p11 .nil))) (by decide +kernel)
private theorem p470629349 : Nat.Prime 470629349 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (191, 1), (88001, 1)]) (.cons p2 (.cons p7 (.cons p191 (.cons p88001 .nil)))) (by decide +kernel)
private theorem p40903 : Nat.Prime 40903 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (401, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p401 .nil)))) (by decide +kernel)
private theorem p470629919 : Nat.Prime 470629919 :=
  certified_prime (a:=7) (f:=[(2, 1), (11, 1), (523, 1), (40903, 1)]) (.cons p2 (.cons p11 (.cons p523 (.cons p40903 .nil)))) (by decide +kernel)
private theorem row5422 : Covered 5422 5423 :=
  one (certified_pair (j:=5422) (d:=285) p470629349 p470629919 (by decide +kernel))
private theorem p10453 : Nat.Prime 10453 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (13, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p67 .nil)))) (by decide +kernel)
private theorem p470803121 : Nat.Prime 470803121 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (563, 1), (10453, 1)]) (.cons p2 (.cons p5 (.cons p563 (.cons p10453 .nil)))) (by decide +kernel)
private theorem p5867 : Nat.Prime 5867 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (419, 1)]) (.cons p2 (.cons p7 (.cons p419 .nil))) (by decide +kernel)
private theorem p743 : Nat.Prime 743 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (53, 1)]) (.cons p2 (.cons p7 (.cons p53 .nil))) (by decide +kernel)
private theorem p40123 : Nat.Prime 40123 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (743, 1)]) (.cons p2 (.cons p3 (.cons p743 .nil))) (by decide +kernel)
private theorem p470803283 : Nat.Prime 470803283 :=
  certified_prime (a:=2) (f:=[(2, 1), (5867, 1), (40123, 1)]) (.cons p2 (.cons p5867 (.cons p40123 .nil))) (by decide +kernel)
private theorem row5423 : Covered 5423 5424 :=
  one (certified_pair (j:=5423) (d:=81) p470803121 p470803283 (by decide +kernel))
private theorem p470976637 : Nat.Prime 470976637 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 2), (17, 1), (19, 1), (719, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 (.cons p19 (.cons p719 .nil)))))) (by decide +kernel)
private theorem p1006361 : Nat.Prime 1006361 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (139, 1), (181, 1)]) (.cons p2 (.cons p5 (.cons p139 (.cons p181 .nil)))) (by decide +kernel)
private theorem p26165387 : Nat.Prime 26165387 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (1006361, 1)]) (.cons p2 (.cons p13 (.cons p1006361 .nil))) (by decide +kernel)
private theorem p470976967 : Nat.Prime 470976967 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (26165387, 1)]) (.cons p2 (.cons p3 (.cons p26165387 .nil))) (by decide +kernel)
private theorem row5424 : Covered 5424 5425 :=
  one (certified_pair (j:=5424) (d:=165) p470976637 p470976967 (by decide +kernel))
private theorem p15313 : Nat.Prime 15313 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (11, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p29 .nil)))) (by decide +kernel)
private theorem p117787597 : Nat.Prime 117787597 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (641, 1), (15313, 1)]) (.cons p2 (.cons p3 (.cons p641 (.cons p15313 .nil)))) (by decide +kernel)
private theorem p471150389 : Nat.Prime 471150389 :=
  certified_prime (a:=2) (f:=[(2, 2), (117787597, 1)]) (.cons p2 (.cons p117787597 .nil)) (by decide +kernel)
private theorem p11257 : Nat.Prime 11257 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (7, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p67 .nil)))) (by decide +kernel)
private theorem p471150479 : Nat.Prime 471150479 :=
  certified_prime (a:=13) (f:=[(2, 1), (17, 1), (1231, 1), (11257, 1)]) (.cons p2 (.cons p17 (.cons p1231 (.cons p11257 .nil)))) (by decide +kernel)
private theorem row5425 : Covered 5425 5426 :=
  one (certified_pair (j:=5425) (d:=45) p471150389 p471150479 (by decide +kernel))
private theorem p146011 : Nat.Prime 146011 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (31, 1), (157, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 (.cons p157 .nil))))) (by decide +kernel)
private theorem p876067 : Nat.Prime 876067 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (146011, 1)]) (.cons p2 (.cons p3 (.cons p146011 .nil))) (by decide +kernel)
private theorem p471324047 : Nat.Prime 471324047 :=
  certified_prime (a:=5) (f:=[(2, 1), (269, 1), (876067, 1)]) (.cons p2 (.cons p269 (.cons p876067 .nil))) (by decide +kernel)
private theorem p15271 : Nat.Prime 15271 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (5, 1), (509, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p509 .nil)))) (by decide +kernel)
private theorem p117831037 : Nat.Prime 117831037 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (643, 1), (15271, 1)]) (.cons p2 (.cons p3 (.cons p643 (.cons p15271 .nil)))) (by decide +kernel)
private theorem p471324149 : Nat.Prime 471324149 :=
  certified_prime (a:=2) (f:=[(2, 2), (117831037, 1)]) (.cons p2 (.cons p117831037 .nil)) (by decide +kernel)
private theorem row5426 : Covered 5426 5427 :=
  one (certified_pair (j:=5426) (d:=51) p471324047 p471324149 (by decide +kernel))
private theorem p14813 : Nat.Prime 14813 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (23, 2)]) (.cons p2 (.cons p7 (.cons p23 .nil))) (by decide +kernel)
private theorem p471497791 : Nat.Prime 471497791 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (1061, 1), (14813, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1061 (.cons p14813 .nil))))) (by decide +kernel)
private theorem p471497797 : Nat.Prime 471497797 :=
  certified_prime (a:=18) (f:=[(2, 2), (3, 2), (7, 2), (11, 2), (47, 2)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p47 .nil))))) (by decide +kernel)
private theorem row5427 : Covered 5427 5428 :=
  one (certified_pair (j:=5427) (d:=3) p471497791 p471497797 (by decide +kernel))
private theorem p36541 : Nat.Prime 36541 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 2), (5, 1), (7, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p29 .nil))))) (by decide +kernel)
private theorem p33690803 : Nat.Prime 33690803 :=
  certified_prime (a:=2) (f:=[(2, 1), (461, 1), (36541, 1)]) (.cons p2 (.cons p461 (.cons p36541 .nil))) (by decide +kernel)
private theorem p471671243 : Nat.Prime 471671243 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (33690803, 1)]) (.cons p2 (.cons p7 (.cons p33690803 .nil))) (by decide +kernel)
private theorem p138727 : Nat.Prime 138727 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (7, 1), (367, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p367 .nil)))) (by decide +kernel)
private theorem p471671801 : Nat.Prime 471671801 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (17, 1), (138727, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p138727 .nil)))) (by decide +kernel)
private theorem row5428 : Covered 5428 5429 :=
  one (certified_pair (j:=5428) (d:=279) p471671243 p471671801 (by decide +kernel))
private theorem p1117 : Nat.Prime 1117 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p31277 : Nat.Prime 31277 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (1117, 1)]) (.cons p2 (.cons p7 (.cons p1117 .nil))) (by decide +kernel)
private theorem p471844823 : Nat.Prime 471844823 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (397, 1), (31277, 1)]) (.cons p2 (.cons p19 (.cons p397 (.cons p31277 .nil)))) (by decide +kernel)
private theorem p471845741 : Nat.Prime 471845741 :=
  certified_prime (a:=7) (f:=[(2, 2), (5, 1), (101, 1), (109, 1), (2143, 1)]) (.cons p2 (.cons p5 (.cons p101 (.cons p109 (.cons p2143 .nil))))) (by decide +kernel)
private theorem row5429 : Covered 5429 5430 :=
  one (certified_pair (j:=5429) (d:=459) p471844823 p471845741 (by decide +kernel))
private theorem p2809637 : Nat.Prime 2809637 :=
  certified_prime (a:=3) (f:=[(2, 2), (29, 1), (53, 1), (457, 1)]) (.cons p2 (.cons p29 (.cons p53 (.cons p457 .nil)))) (by decide +kernel)
private theorem p472019017 : Nat.Prime 472019017 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (7, 1), (2809637, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p2809637 .nil)))) (by decide +kernel)
private theorem p1543 : Nat.Prime 1543 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (257, 1)]) (.cons p2 (.cons p3 (.cons p257 .nil))) (by decide +kernel)
private theorem p472019131 : Nat.Prime 472019131 :=
  certified_prime (a:=31) (f:=[(2, 1), (3, 3), (5, 1), (11, 1), (103, 1), (1543, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p103 (.cons p1543 .nil)))))) (by decide +kernel)
private theorem row5430 : Covered 5430 5431 :=
  one (certified_pair (j:=5430) (d:=57) p472019017 p472019131 (by decide +kernel))
private theorem p20897 : Nat.Prime 20897 :=
  certified_prime (a:=3) (f:=[(2, 5), (653, 1)]) (.cons p2 (.cons p653 .nil)) (by decide +kernel)
private theorem p125383 : Nat.Prime 125383 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (20897, 1)]) (.cons p2 (.cons p3 (.cons p20897 .nil))) (by decide +kernel)
private theorem p472192379 : Nat.Prime 472192379 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (269, 1), (125383, 1)]) (.cons p2 (.cons p7 (.cons p269 (.cons p125383 .nil)))) (by decide +kernel)
private theorem p472193417 : Nat.Prime 472193417 :=
  certified_prime (a:=3) (f:=[(2, 3), (89, 1), (683, 1), (971, 1)]) (.cons p2 (.cons p89 (.cons p683 (.cons p971 .nil)))) (by decide +kernel)
private theorem row5431 : Covered 5431 5432 :=
  one (certified_pair (j:=5431) (d:=519) p472192379 p472193417 (by decide +kernel))
private theorem p472366577 : Nat.Prime 472366577 :=
  certified_prime (a:=3) (f:=[(2, 4), (11, 3), (41, 1), (541, 1)]) (.cons p2 (.cons p11 (.cons p41 (.cons p541 .nil)))) (by decide +kernel)
private theorem p18043 : Nat.Prime 18043 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (31, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p97 .nil)))) (by decide +kernel)
private theorem p396947 : Nat.Prime 396947 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (18043, 1)]) (.cons p2 (.cons p11 (.cons p18043 .nil))) (by decide +kernel)
private theorem p472366931 : Nat.Prime 472366931 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (17, 1), (396947, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 (.cons p396947 .nil))))) (by decide +kernel)
private theorem row5432 : Covered 5432 5433 :=
  one (certified_pair (j:=5432) (d:=177) p472366577 p472366931 (by decide +kernel))
private theorem p5250451 : Nat.Prime 5250451 :=
  certified_prime (a:=14) (f:=[(2, 1), (3, 1), (5, 2), (17, 1), (29, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p29 (.cons p71 .nil)))))) (by decide +kernel)
private theorem p472540591 : Nat.Prime 472540591 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (5250451, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p5250451 .nil)))) (by decide +kernel)
private theorem p472540693 : Nat.Prime 472540693 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (1129, 1), (2683, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p1129 (.cons p2683 .nil))))) (by decide +kernel)
private theorem row5433 : Covered 5433 5434 :=
  one (certified_pair (j:=5433) (d:=51) p472540591 p472540693 (by decide +kernel))
private theorem p381221 : Nat.Prime 381221 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 2), (389, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p389 .nil)))) (by decide +kernel)
private theorem p236357021 : Nat.Prime 236357021 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (31, 1), (381221, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p381221 .nil)))) (by decide +kernel)
private theorem p472714043 : Nat.Prime 472714043 :=
  certified_prime (a:=2) (f:=[(2, 1), (236357021, 1)]) (.cons p2 (.cons p236357021 .nil)) (by decide +kernel)
private theorem p1151 : Nat.Prime 1151 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 2), (23, 1)]) (.cons p2 (.cons p5 (.cons p23 .nil))) (by decide +kernel)
private theorem p6907 : Nat.Prime 6907 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1151, 1)]) (.cons p2 (.cons p3 (.cons p1151 .nil))) (by decide +kernel)
private theorem p472715081 : Nat.Prime 472715081 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (29, 1), (59, 1), (6907, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p59 (.cons p6907 .nil))))) (by decide +kernel)
private theorem row5434 : Covered 5434 5435 :=
  one (certified_pair (j:=5434) (d:=519) p472714043 p472715081 (by decide +kernel))
private theorem p16651 : Nat.Prime 16651 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 2), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 .nil)))) (by decide +kernel)
private theorem p23644421 : Nat.Prime 23644421 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (71, 1), (16651, 1)]) (.cons p2 (.cons p5 (.cons p71 (.cons p16651 .nil)))) (by decide +kernel)
private theorem p472888421 : Nat.Prime 472888421 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (23644421, 1)]) (.cons p2 (.cons p5 (.cons p23644421 .nil))) (by decide +kernel)
private theorem p8123 : Nat.Prime 8123 :=
  certified_prime (a:=2) (f:=[(2, 1), (31, 1), (131, 1)]) (.cons p2 (.cons p31 (.cons p131 .nil))) (by decide +kernel)
private theorem p12444437 : Nat.Prime 12444437 :=
  certified_prime (a:=2) (f:=[(2, 2), (383, 1), (8123, 1)]) (.cons p2 (.cons p383 (.cons p8123 .nil))) (by decide +kernel)
private theorem p472888607 : Nat.Prime 472888607 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (12444437, 1)]) (.cons p2 (.cons p19 (.cons p12444437 .nil))) (by decide +kernel)
private theorem row5435 : Covered 5435 5436 :=
  one (certified_pair (j:=5435) (d:=93) p472888421 p472888607 (by decide +kernel))
private theorem p1249 : Nat.Prime 1249 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p12491 : Nat.Prime 12491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (1249, 1)]) (.cons p2 (.cons p5 (.cons p1249 .nil))) (by decide +kernel)
private theorem p149893 : Nat.Prime 149893 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (12491, 1)]) (.cons p2 (.cons p3 (.cons p12491 .nil))) (by decide +kernel)
private theorem p473062309 : Nat.Prime 473062309 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (263, 1), (149893, 1)]) (.cons p2 (.cons p3 (.cons p263 (.cons p149893 .nil)))) (by decide +kernel)
private theorem p473062687 : Nat.Prime 473062687 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (37, 1), (61, 1), (181, 1), (193, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p61 (.cons p181 (.cons p193 .nil)))))) (by decide +kernel)
private theorem row5436 : Covered 5436 5437 :=
  one (certified_pair (j:=5436) (d:=189) p473062309 p473062687 (by decide +kernel))
private theorem p14153 : Nat.Prime 14153 :=
  certified_prime (a:=3) (f:=[(2, 3), (29, 1), (61, 1)]) (.cons p2 (.cons p29 (.cons p61 .nil))) (by decide +kernel)
private theorem p28307 : Nat.Prime 28307 :=
  certified_prime (a:=2) (f:=[(2, 1), (14153, 1)]) (.cons p2 (.cons p14153 .nil)) (by decide +kernel)
private theorem p473236427 : Nat.Prime 473236427 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (643, 1), (28307, 1)]) (.cons p2 (.cons p13 (.cons p643 (.cons p28307 .nil)))) (by decide +kernel)
private theorem p13001 : Nat.Prime 13001 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 3), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p2366183 : Nat.Prime 2366183 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (13, 1), (13001, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p13001 .nil)))) (by decide +kernel)
private theorem p473236601 : Nat.Prime 473236601 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 2), (2366183, 1)]) (.cons p2 (.cons p5 (.cons p2366183 .nil))) (by decide +kernel)
private theorem row5437 : Covered 5437 5438 :=
  one (certified_pair (j:=5437) (d:=87) p473236427 p473236601 (by decide +kernel))
private theorem p65011 : Nat.Prime 65011 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (197, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p197 .nil))))) (by decide +kernel)
private theorem p473410103 : Nat.Prime 473410103 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (331, 1), (65011, 1)]) (.cons p2 (.cons p11 (.cons p331 (.cons p65011 .nil)))) (by decide +kernel)
private theorem p6763 : Nat.Prime 6763 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 2), (23, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 .nil)))) (by decide +kernel)
private theorem p473411 : Nat.Prime 473411 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (6763, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p6763 .nil)))) (by decide +kernel)
private theorem p23670551 : Nat.Prime 23670551 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (473411, 1)]) (.cons p2 (.cons p5 (.cons p473411 .nil))) (by decide +kernel)
private theorem p473411021 : Nat.Prime 473411021 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (23670551, 1)]) (.cons p2 (.cons p5 (.cons p23670551 .nil))) (by decide +kernel)
private theorem row5438 : Covered 5438 5439 :=
  one (certified_pair (j:=5438) (d:=459) p473410103 p473411021 (by decide +kernel))
private theorem p1499 : Nat.Prime 1499 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (107, 1)]) (.cons p2 (.cons p7 (.cons p107 .nil))) (by decide +kernel)
private theorem p2999 : Nat.Prime 2999 :=
  certified_prime (a:=17) (f:=[(2, 1), (1499, 1)]) (.cons p2 (.cons p1499 .nil)) (by decide +kernel)
private theorem p473584087 : Nat.Prime 473584087 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (31, 1), (283, 1), (2999, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p283 (.cons p2999 .nil))))) (by decide +kernel)
private theorem p27773 : Nat.Prime 27773 :=
  certified_prime (a:=2) (f:=[(2, 2), (53, 1), (131, 1)]) (.cons p2 (.cons p53 (.cons p131 .nil))) (by decide +kernel)
private theorem p473585197 : Nat.Prime 473585197 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 2), (29, 1), (27773, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 (.cons p27773 .nil))))) (by decide +kernel)
private theorem row5439 : Covered 5439 5440 :=
  one (certified_pair (j:=5439) (d:=555) p473584087 p473585197 (by decide +kernel))
private theorem p21379 : Nat.Prime 21379 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (509, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p509 .nil)))) (by decide +kernel)
private theorem p23687933 : Nat.Prime 23687933 :=
  certified_prime (a:=2) (f:=[(2, 2), (277, 1), (21379, 1)]) (.cons p2 (.cons p277 (.cons p21379 .nil))) (by decide +kernel)
private theorem p473758661 : Nat.Prime 473758661 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (23687933, 1)]) (.cons p2 (.cons p5 (.cons p23687933 .nil))) (by decide +kernel)
private theorem p10333 : Nat.Prime 10333 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (7, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p41 .nil)))) (by decide +kernel)
private theorem p41333 : Nat.Prime 41333 :=
  certified_prime (a:=2) (f:=[(2, 2), (10333, 1)]) (.cons p2 (.cons p10333 .nil)) (by decide +kernel)
private theorem p473758847 : Nat.Prime 473758847 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (521, 1), (41333, 1)]) (.cons p2 (.cons p11 (.cons p521 (.cons p41333 .nil)))) (by decide +kernel)
private theorem row5440 : Covered 5440 5441 :=
  one (certified_pair (j:=5440) (d:=93) p473758661 p473758847 (by decide +kernel))
private theorem p7207 : Nat.Prime 7207 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1201, 1)]) (.cons p2 (.cons p3 (.cons p1201 .nil))) (by decide +kernel)
private theorem p29620771 : Nat.Prime 29620771 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (137, 1), (7207, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p137 (.cons p7207 .nil))))) (by decide +kernel)
private theorem p473932337 : Nat.Prime 473932337 :=
  certified_prime (a:=3) (f:=[(2, 4), (29620771, 1)]) (.cons p2 (.cons p29620771 .nil)) (by decide +kernel)
private theorem p4289 : Nat.Prime 4289 :=
  certified_prime (a:=3) (f:=[(2, 6), (67, 1)]) (.cons p2 (.cons p67 .nil)) (by decide +kernel)
private theorem p34313 : Nat.Prime 34313 :=
  certified_prime (a:=3) (f:=[(2, 3), (4289, 1)]) (.cons p2 (.cons p4289 .nil)) (by decide +kernel)
private theorem p205879 : Nat.Prime 205879 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (34313, 1)]) (.cons p2 (.cons p3 (.cons p34313 .nil))) (by decide +kernel)
private theorem p473933459 : Nat.Prime 473933459 :=
  certified_prime (a:=2) (f:=[(2, 1), (1151, 1), (205879, 1)]) (.cons p2 (.cons p1151 (.cons p205879 .nil))) (by decide +kernel)
private theorem row5441 : Covered 5441 5442 :=
  one (certified_pair (j:=5441) (d:=561) p473932337 p473933459 (by decide +kernel))
private theorem p138143 : Nat.Prime 138143 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 2), (239, 1)]) (.cons p2 (.cons p17 (.cons p239 .nil))) (by decide +kernel)
private theorem p3591719 : Nat.Prime 3591719 :=
  certified_prime (a:=17) (f:=[(2, 1), (13, 1), (138143, 1)]) (.cons p2 (.cons p13 (.cons p138143 .nil))) (by decide +kernel)
private theorem p474106909 : Nat.Prime 474106909 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (3591719, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p3591719 .nil)))) (by decide +kernel)
private theorem p2394481 : Nat.Prime 2394481 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 1), (11, 1), (907, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p907 .nil))))) (by decide +kernel)
private theorem p474107239 : Nat.Prime 474107239 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (11, 1), (2394481, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p2394481 .nil)))) (by decide +kernel)
private theorem row5442 : Covered 5442 5443 :=
  one (certified_pair (j:=5442) (d:=165) p474106909 p474107239 (by decide +kernel))
private theorem p835001 : Nat.Prime 835001 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 4), (167, 1)]) (.cons p2 (.cons p5 (.cons p167 .nil))) (by decide +kernel)
private theorem p1670003 : Nat.Prime 1670003 :=
  certified_prime (a:=2) (f:=[(2, 1), (835001, 1)]) (.cons p2 (.cons p835001 .nil)) (by decide +kernel)
private theorem p474280853 : Nat.Prime 474280853 :=
  certified_prime (a:=2) (f:=[(2, 2), (71, 1), (1670003, 1)]) (.cons p2 (.cons p71 (.cons p1670003 .nil))) (by decide +kernel)
private theorem p474281711 : Nat.Prime 474281711 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (31, 1), (61, 1), (3583, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p31 (.cons p61 (.cons p3583 .nil)))))) (by decide +kernel)
private theorem row5443 : Covered 5443 5444 :=
  one (certified_pair (j:=5443) (d:=429) p474280853 p474281711 (by decide +kernel))
private theorem p1297 : Nat.Prime 1297 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 4)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p20753 : Nat.Prime 20753 :=
  certified_prime (a:=3) (f:=[(2, 4), (1297, 1)]) (.cons p2 (.cons p1297 .nil)) (by decide +kernel)
private theorem p474455087 : Nat.Prime 474455087 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (23, 1), (71, 1), (20753, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p71 (.cons p20753 .nil))))) (by decide +kernel)
private theorem p3691 : Nat.Prime 3691 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 .nil)))) (by decide +kernel)
private theorem p9124153 : Nat.Prime 9124153 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (103, 1), (3691, 1)]) (.cons p2 (.cons p3 (.cons p103 (.cons p3691 .nil)))) (by decide +kernel)
private theorem p474455957 : Nat.Prime 474455957 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (9124153, 1)]) (.cons p2 (.cons p13 (.cons p9124153 .nil))) (by decide +kernel)
private theorem row5444 : Covered 5444 5445 :=
  one (certified_pair (j:=5444) (d:=435) p474455087 p474455957 (by decide +kernel))
private theorem p19417 : Nat.Prime 19417 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (809, 1)]) (.cons p2 (.cons p3 (.cons p809 .nil))) (by decide +kernel)
private theorem p474629149 : Nat.Prime 474629149 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (7, 1), (97, 1), (19417, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p97 (.cons p19417 .nil))))) (by decide +kernel)
private theorem p474630439 : Nat.Prime 474630439 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (23, 2), (229, 1), (653, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p229 (.cons p653 .nil))))) (by decide +kernel)
private theorem row5445 : Covered 5445 5446 :=
  one (certified_pair (j:=5445) (d:=645) p474629149 p474630439 (by decide +kernel))
private theorem p10243 : Nat.Prime 10243 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (569, 1)]) (.cons p2 (.cons p3 (.cons p569 .nil))) (by decide +kernel)
private theorem p474804023 : Nat.Prime 474804023 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 2), (11, 1), (43, 1), (10243, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p43 (.cons p10243 .nil))))) (by decide +kernel)
private theorem p3019 : Nat.Prime 3019 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (503, 1)]) (.cons p2 (.cons p3 (.cons p503 .nil))) (by decide +kernel)
private theorem p6553 : Nat.Prime 6553 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 2), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p118701043 : Nat.Prime 118701043 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (3019, 1), (6553, 1)]) (.cons p2 (.cons p3 (.cons p3019 (.cons p6553 .nil)))) (by decide +kernel)
private theorem p474804173 : Nat.Prime 474804173 :=
  certified_prime (a:=2) (f:=[(2, 2), (118701043, 1)]) (.cons p2 (.cons p118701043 .nil)) (by decide +kernel)
private theorem row5446 : Covered 5446 5447 :=
  one (certified_pair (j:=5446) (d:=75) p474804023 p474804173 (by decide +kernel))
private theorem p1481 : Nat.Prime 1481 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (37, 1)]) (.cons p2 (.cons p5 (.cons p37 .nil))) (by decide +kernel)
private theorem p2963 : Nat.Prime 2963 :=
  certified_prime (a:=2) (f:=[(2, 1), (1481, 1)]) (.cons p2 (.cons p1481 .nil)) (by decide +kernel)
private theorem p5927 : Nat.Prime 5927 :=
  certified_prime (a:=5) (f:=[(2, 1), (2963, 1)]) (.cons p2 (.cons p2963 .nil)) (by decide +kernel)
private theorem p474977927 : Nat.Prime 474977927 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (2357, 1), (5927, 1)]) (.cons p2 (.cons p17 (.cons p2357 (.cons p5927 .nil)))) (by decide +kernel)
private theorem p474978941 : Nat.Prime 474978941 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (61, 1), (617, 1), (631, 1)]) (.cons p2 (.cons p5 (.cons p61 (.cons p617 (.cons p631 .nil))))) (by decide +kernel)
private theorem row5447 : Covered 5447 5448 :=
  one (certified_pair (j:=5447) (d:=507) p474977927 p474978941 (by decide +kernel))
private theorem p21649 : Nat.Prime 21649 :=
  certified_prime (a:=14) (f:=[(2, 4), (3, 1), (11, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p41 .nil)))) (by decide +kernel)
private theorem p475152253 : Nat.Prime 475152253 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (31, 1), (59, 1), (21649, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p59 (.cons p21649 .nil))))) (by decide +kernel)
private theorem p1033 : Nat.Prime 1033 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p43 .nil))) (by decide +kernel)
private theorem p6199 : Nat.Prime 6199 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1033, 1)]) (.cons p2 (.cons p3 (.cons p1033 .nil))) (by decide +kernel)
private theorem p475153351 : Nat.Prime 475153351 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 1), (5, 2), (7, 1), (73, 1), (6199, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p73 (.cons p6199 .nil)))))) (by decide +kernel)
private theorem row5448 : Covered 5448 5449 :=
  one (certified_pair (j:=5448) (d:=549) p475152253 p475153351 (by decide +kernel))
private theorem p3257 : Nat.Prime 3257 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (37, 1)]) (.cons p2 (.cons p11 (.cons p37 .nil))) (by decide +kernel)
private theorem p475326581 : Nat.Prime 475326581 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (3257, 1), (7297, 1)]) (.cons p2 (.cons p5 (.cons p3257 (.cons p7297 .nil)))) (by decide +kernel)
private theorem p237663911 : Nat.Prime 237663911 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (11, 1), (17, 1), (73, 1), (1741, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p17 (.cons p73 (.cons p1741 .nil)))))) (by decide +kernel)
private theorem p475327823 : Nat.Prime 475327823 :=
  certified_prime (a:=5) (f:=[(2, 1), (237663911, 1)]) (.cons p2 (.cons p237663911 .nil)) (by decide +kernel)
private theorem row5449 : Covered 5449 5450 :=
  one (certified_pair (j:=5449) (d:=621) p475326581 p475327823 (by decide +kernel))
private theorem p17957 : Nat.Prime 17957 :=
  certified_prime (a:=2) (f:=[(2, 2), (67, 2)]) (.cons p2 (.cons p67 .nil)) (by decide +kernel)
private theorem p475501361 : Nat.Prime 475501361 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (331, 1), (17957, 1)]) (.cons p2 (.cons p5 (.cons p331 (.cons p17957 .nil)))) (by decide +kernel)
private theorem p6323 : Nat.Prime 6323 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (109, 1)]) (.cons p2 (.cons p29 (.cons p109 .nil))) (by decide +kernel)
private theorem p12647 : Nat.Prime 12647 :=
  certified_prime (a:=5) (f:=[(2, 1), (6323, 1)]) (.cons p2 (.cons p6323 .nil)) (by decide +kernel)
private theorem p475501907 : Nat.Prime 475501907 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (1709, 1), (12647, 1)]) (.cons p2 (.cons p11 (.cons p1709 (.cons p12647 .nil)))) (by decide +kernel)
private theorem row5450 : Covered 5450 5451 :=
  one (certified_pair (j:=5450) (d:=273) p475501361 p475501907 (by decide +kernel))
private theorem p3469 : Nat.Prime 3469 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (17, 2)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p13877 : Nat.Prime 13877 :=
  certified_prime (a:=2) (f:=[(2, 2), (3469, 1)]) (.cons p2 (.cons p3469 .nil)) (by decide +kernel)
private theorem p475675807 : Nat.Prime 475675807 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (29, 1), (197, 1), (13877, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p197 (.cons p13877 .nil))))) (by decide +kernel)
private theorem p475676389 : Nat.Prime 475676389 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 5), (11, 1), (17, 1), (2617, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 (.cons p2617 .nil))))) (by decide +kernel)
private theorem row5451 : Covered 5451 5452 :=
  one (certified_pair (j:=5451) (d:=291) p475675807 p475676389 (by decide +kernel))
private theorem p2901527 : Nat.Prime 2901527 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (61, 1), (1399, 1)]) (.cons p2 (.cons p17 (.cons p61 (.cons p1399 .nil)))) (by decide +kernel)
private theorem p475850429 : Nat.Prime 475850429 :=
  certified_prime (a:=2) (f:=[(2, 2), (41, 1), (2901527, 1)]) (.cons p2 (.cons p41 (.cons p2901527 .nil))) (by decide +kernel)
private theorem p567841 : Nat.Prime 567841 :=
  certified_prime (a:=17) (f:=[(2, 5), (3, 1), (5, 1), (7, 1), (13, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 .nil))))) (by decide +kernel)
private theorem p475850759 : Nat.Prime 475850759 :=
  certified_prime (a:=13) (f:=[(2, 1), (419, 1), (567841, 1)]) (.cons p2 (.cons p419 (.cons p567841 .nil))) (by decide +kernel)
private theorem row5452 : Covered 5452 5453 :=
  one (certified_pair (j:=5452) (d:=165) p475850429 p475850759 (by decide +kernel))
private theorem p20483 : Nat.Prime 20483 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 2), (11, 1), (19, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p19 .nil)))) (by decide +kernel)
private theorem p17000891 : Nat.Prime 17000891 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (83, 1), (20483, 1)]) (.cons p2 (.cons p5 (.cons p83 (.cons p20483 .nil)))) (by decide +kernel)
private theorem p34001783 : Nat.Prime 34001783 :=
  certified_prime (a:=5) (f:=[(2, 1), (17000891, 1)]) (.cons p2 (.cons p17000891 .nil)) (by decide +kernel)
private theorem p476024963 : Nat.Prime 476024963 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (34001783, 1)]) (.cons p2 (.cons p7 (.cons p34001783 .nil))) (by decide +kernel)
private theorem p5351 : Nat.Prime 5351 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 2), (107, 1)]) (.cons p2 (.cons p5 (.cons p107 .nil))) (by decide +kernel)
private theorem p1487579 : Nat.Prime 1487579 :=
  certified_prime (a:=2) (f:=[(2, 1), (139, 1), (5351, 1)]) (.cons p2 (.cons p139 (.cons p5351 .nil))) (by decide +kernel)
private theorem p476025281 : Nat.Prime 476025281 :=
  certified_prime (a:=6) (f:=[(2, 6), (5, 1), (1487579, 1)]) (.cons p2 (.cons p5 (.cons p1487579 .nil))) (by decide +kernel)
private theorem row5453 : Covered 5453 5454 :=
  one (certified_pair (j:=5453) (d:=159) p476024963 p476025281 (by decide +kernel))
private theorem p17497 : Nat.Prime 17497 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 7)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p419929 : Nat.Prime 419929 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (17497, 1)]) (.cons p2 (.cons p3 (.cons p17497 .nil))) (by decide +kernel)
private theorem p476199487 : Nat.Prime 476199487 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 4), (7, 1), (419929, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p419929 .nil)))) (by decide +kernel)
private theorem p6701 : Nat.Prime 6701 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (67, 1)]) (.cons p2 (.cons p5 (.cons p67 .nil))) (by decide +kernel)
private theorem p39683323 : Nat.Prime 39683323 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (47, 1), (6701, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p47 (.cons p6701 .nil))))) (by decide +kernel)
private theorem p476199877 : Nat.Prime 476199877 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (39683323, 1)]) (.cons p2 (.cons p3 (.cons p39683323 .nil))) (by decide +kernel)
private theorem row5454 : Covered 5454 5455 :=
  one (certified_pair (j:=5454) (d:=195) p476199487 p476199877 (by decide +kernel))
private theorem p2731 : Nat.Prime 2731 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 .nil))))) (by decide +kernel)
private theorem p29773363 : Nat.Prime 29773363 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 1), (79, 1), (2731, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p79 (.cons p2731 .nil))))) (by decide +kernel)
private theorem p476373809 : Nat.Prime 476373809 :=
  certified_prime (a:=3) (f:=[(2, 4), (29773363, 1)]) (.cons p2 (.cons p29773363 .nil)) (by decide +kernel)
private theorem p21673 : Nat.Prime 21673 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 2), (7, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p43 .nil)))) (by decide +kernel)
private theorem p216731 : Nat.Prime 216731 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (21673, 1)]) (.cons p2 (.cons p5 (.cons p21673 .nil))) (by decide +kernel)
private theorem p476374739 : Nat.Prime 476374739 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (157, 1), (216731, 1)]) (.cons p2 (.cons p7 (.cons p157 (.cons p216731 .nil)))) (by decide +kernel)
private theorem row5455 : Covered 5455 5456 :=
  one (certified_pair (j:=5455) (d:=465) p476373809 p476374739 (by decide +kernel))
private theorem p10151 : Nat.Prime 10151 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (7, 1), (29, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p29 .nil)))) (by decide +kernel)
private theorem p23473 : Nat.Prime 23473 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (163, 1)]) (.cons p2 (.cons p3 (.cons p163 .nil))) (by decide +kernel)
private theorem p476548847 : Nat.Prime 476548847 :=
  certified_prime (a:=5) (f:=[(2, 1), (10151, 1), (23473, 1)]) (.cons p2 (.cons p10151 (.cons p23473 .nil))) (by decide +kernel)
private theorem p5857 : Nat.Prime 5857 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p61 .nil))) (by decide +kernel)
private theorem p20341 : Nat.Prime 20341 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p113 .nil)))) (by decide +kernel)
private theorem p476548949 : Nat.Prime 476548949 :=
  certified_prime (a:=2) (f:=[(2, 2), (5857, 1), (20341, 1)]) (.cons p2 (.cons p5857 (.cons p20341 .nil))) (by decide +kernel)
private theorem row5456 : Covered 5456 5457 :=
  one (certified_pair (j:=5456) (d:=51) p476548847 p476548949 (by decide +kernel))
private theorem p3739 : Nat.Prime 3739 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (7, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p89 .nil)))) (by decide +kernel)
private theorem p476722501 : Nat.Prime 476722501 :=
  certified_prime (a:=11) (f:=[(2, 2), (3, 1), (5, 4), (17, 1), (3739, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p3739 .nil))))) (by decide +kernel)
private theorem p2083 : Nat.Prime 2083 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (347, 1)]) (.cons p2 (.cons p3 (.cons p347 .nil))) (by decide +kernel)
private theorem p533249 : Nat.Prime 533249 :=
  certified_prime (a:=3) (f:=[(2, 8), (2083, 1)]) (.cons p2 (.cons p2083 .nil)) (by decide +kernel)
private theorem p476724607 : Nat.Prime 476724607 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (149, 1), (533249, 1)]) (.cons p2 (.cons p3 (.cons p149 (.cons p533249 .nil)))) (by decide +kernel)
private theorem row5457 : Covered 5457 5458 :=
  one (certified_pair (j:=5457) (d:=1053) p476722501 p476724607 (by decide +kernel))
private theorem p4217 : Nat.Prime 4217 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (31, 1)]) (.cons p2 (.cons p17 (.cons p31 .nil))) (by decide +kernel)
private theorem p101209 : Nat.Prime 101209 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (4217, 1)]) (.cons p2 (.cons p3 (.cons p4217 .nil))) (by decide +kernel)
private theorem p404837 : Nat.Prime 404837 :=
  certified_prime (a:=2) (f:=[(2, 2), (101209, 1)]) (.cons p2 (.cons p101209 .nil)) (by decide +kernel)
private theorem p476897987 : Nat.Prime 476897987 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (31, 1), (404837, 1)]) (.cons p2 (.cons p19 (.cons p31 (.cons p404837 .nil)))) (by decide +kernel)
private theorem p111217 : Nat.Prime 111217 :=
  certified_prime (a:=15) (f:=[(2, 4), (3, 1), (7, 1), (331, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p331 .nil)))) (by decide +kernel)
private theorem p476898497 : Nat.Prime 476898497 :=
  certified_prime (a:=3) (f:=[(2, 6), (67, 1), (111217, 1)]) (.cons p2 (.cons p67 (.cons p111217 .nil))) (by decide +kernel)
private theorem row5458 : Covered 5458 5459 :=
  one (certified_pair (j:=5458) (d:=255) p476897987 p476898497 (by decide +kernel))
private theorem p477072737 : Nat.Prime 477072737 :=
  certified_prime (a:=3) (f:=[(2, 5), (7, 1), (29, 1), (271, 2)]) (.cons p2 (.cons p7 (.cons p29 (.cons p271 .nil)))) (by decide +kernel)
private theorem p2129791 : Nat.Prime 2129791 :=
  certified_prime (a:=15) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (43, 1), (127, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p43 (.cons p127 .nil)))))) (by decide +kernel)
private theorem p238536593 : Nat.Prime 238536593 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (2129791, 1)]) (.cons p2 (.cons p7 (.cons p2129791 .nil))) (by decide +kernel)
private theorem p477073187 : Nat.Prime 477073187 :=
  certified_prime (a:=2) (f:=[(2, 1), (238536593, 1)]) (.cons p2 (.cons p238536593 .nil)) (by decide +kernel)
private theorem row5459 : Covered 5459 5460 :=
  one (certified_pair (j:=5459) (d:=225) p477072737 p477073187 (by decide +kernel))
private theorem p8893 : Nat.Prime 8893 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (13, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 .nil)))) (by decide +kernel)
private theorem p35573 : Nat.Prime 35573 :=
  certified_prime (a:=2) (f:=[(2, 2), (8893, 1)]) (.cons p2 (.cons p8893 .nil)) (by decide +kernel)
private theorem p477247369 : Nat.Prime 477247369 :=
  certified_prime (a:=23) (f:=[(2, 3), (3, 1), (13, 1), (43, 1), (35573, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p43 (.cons p35573 .nil))))) (by decide +kernel)
private theorem p26863 : Nat.Prime 26863 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (11, 2), (37, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p37 .nil)))) (by decide +kernel)
private theorem p477248059 : Nat.Prime 477248059 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 3), (7, 1), (47, 1), (26863, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p47 (.cons p26863 .nil))))) (by decide +kernel)
private theorem row5460 : Covered 5460 5461 :=
  one (certified_pair (j:=5460) (d:=345) p477247369 p477248059 (by decide +kernel))
private theorem p443701 : Nat.Prime 443701 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 2), (5, 2), (17, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p29 .nil))))) (by decide +kernel)
private theorem p238711139 : Nat.Prime 238711139 :=
  certified_prime (a:=2) (f:=[(2, 1), (269, 1), (443701, 1)]) (.cons p2 (.cons p269 (.cons p443701 .nil))) (by decide +kernel)
private theorem p477422279 : Nat.Prime 477422279 :=
  certified_prime (a:=11) (f:=[(2, 1), (238711139, 1)]) (.cons p2 (.cons p238711139 .nil)) (by decide +kernel)
private theorem p477422717 : Nat.Prime 477422717 :=
  certified_prime (a:=2) (f:=[(2, 2), (103, 1), (751, 1), (1543, 1)]) (.cons p2 (.cons p103 (.cons p751 (.cons p1543 .nil)))) (by decide +kernel)
private theorem row5461 : Covered 5461 5462 :=
  one (certified_pair (j:=5461) (d:=219) p477422279 p477422717 (by decide +kernel))
private theorem p3491 : Nat.Prime 3491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (349, 1)]) (.cons p2 (.cons p5 (.cons p349 .nil))) (by decide +kernel)
private theorem p477596729 : Nat.Prime 477596729 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 2), (349, 1), (3491, 1)]) (.cons p2 (.cons p7 (.cons p349 (.cons p3491 .nil)))) (by decide +kernel)
private theorem p305369 : Nat.Prime 305369 :=
  certified_prime (a:=6) (f:=[(2, 3), (7, 2), (19, 1), (41, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p41 .nil)))) (by decide +kernel)
private theorem p610739 : Nat.Prime 610739 :=
  certified_prime (a:=2) (f:=[(2, 1), (305369, 1)]) (.cons p2 (.cons p305369 .nil)) (by decide +kernel)
private theorem p477597899 : Nat.Prime 477597899 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (23, 1), (610739, 1)]) (.cons p2 (.cons p17 (.cons p23 (.cons p610739 .nil)))) (by decide +kernel)
private theorem row5462 : Covered 5462 5463 :=
  one (certified_pair (j:=5462) (d:=585) p477596729 p477597899 (by decide +kernel))
private theorem p477771937 : Nat.Prime 477771937 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (89, 1), (199, 1), (281, 1)]) (.cons p2 (.cons p3 (.cons p89 (.cons p199 (.cons p281 .nil))))) (by decide +kernel)
private theorem p3217 : Nat.Prime 3217 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p67 .nil))) (by decide +kernel)
private theorem p51473 : Nat.Prime 51473 :=
  certified_prime (a:=3) (f:=[(2, 4), (3217, 1)]) (.cons p2 (.cons p3217 .nil)) (by decide +kernel)
private theorem p477772387 : Nat.Prime 477772387 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (13, 1), (17, 1), (51473, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p17 (.cons p51473 .nil)))))) (by decide +kernel)
private theorem row5463 : Covered 5463 5464 :=
  one (certified_pair (j:=5463) (d:=225) p477771937 p477772387 (by decide +kernel))
private theorem p1682911 : Nat.Prime 1682911 :=
  certified_prime (a:=15) (f:=[(2, 1), (3, 3), (5, 1), (23, 1), (271, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p271 .nil))))) (by decide +kernel)
private theorem p238973363 : Nat.Prime 238973363 :=
  certified_prime (a:=2) (f:=[(2, 1), (71, 1), (1682911, 1)]) (.cons p2 (.cons p71 (.cons p1682911 .nil))) (by decide +kernel)
private theorem p477946727 : Nat.Prime 477946727 :=
  certified_prime (a:=5) (f:=[(2, 1), (238973363, 1)]) (.cons p2 (.cons p238973363 .nil)) (by decide +kernel)
private theorem p6288781 : Nat.Prime 6288781 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (281, 1), (373, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p281 (.cons p373 .nil))))) (by decide +kernel)
private theorem p477947357 : Nat.Prime 477947357 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (6288781, 1)]) (.cons p2 (.cons p19 (.cons p6288781 .nil))) (by decide +kernel)
private theorem row5464 : Covered 5464 5465 :=
  one (certified_pair (j:=5464) (d:=315) p477946727 p477947357 (by decide +kernel))
private theorem p3659 : Nat.Prime 3659 :=
  certified_prime (a:=2) (f:=[(2, 1), (31, 1), (59, 1)]) (.cons p2 (.cons p31 (.cons p59 .nil))) (by decide +kernel)
private theorem p478121531 : Nat.Prime 478121531 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (73, 1), (179, 1), (3659, 1)]) (.cons p2 (.cons p5 (.cons p73 (.cons p179 (.cons p3659 .nil))))) (by decide +kernel)
private theorem p3907 : Nat.Prime 3907 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 .nil)))) (by decide +kernel)
private theorem p15629 : Nat.Prime 15629 :=
  certified_prime (a:=2) (f:=[(2, 2), (3907, 1)]) (.cons p2 (.cons p3907 .nil)) (by decide +kernel)
private theorem p59765297 : Nat.Prime 59765297 :=
  certified_prime (a:=3) (f:=[(2, 4), (239, 1), (15629, 1)]) (.cons p2 (.cons p239 (.cons p15629 .nil))) (by decide +kernel)
private theorem p478122377 : Nat.Prime 478122377 :=
  certified_prime (a:=3) (f:=[(2, 3), (59765297, 1)]) (.cons p2 (.cons p59765297 .nil)) (by decide +kernel)
private theorem row5465 : Covered 5465 5466 :=
  one (certified_pair (j:=5465) (d:=423) p478121531 p478122377 (by decide +kernel))
private theorem p149561 : Nat.Prime 149561 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (3739, 1)]) (.cons p2 (.cons p5 (.cons p3739 .nil))) (by decide +kernel)
private theorem p478296079 : Nat.Prime 478296079 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (13, 1), (41, 1), (149561, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p41 (.cons p149561 .nil))))) (by decide +kernel)
private theorem p12413 : Nat.Prime 12413 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (107, 1)]) (.cons p2 (.cons p29 (.cons p107 .nil))) (by decide +kernel)
private theorem p478297717 : Nat.Prime 478297717 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (13, 2), (19, 1), (12413, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 (.cons p12413 .nil))))) (by decide +kernel)
private theorem row5466 : Covered 5466 5467 :=
  one (certified_pair (j:=5466) (d:=819) p478296079 p478297717 (by decide +kernel))
private theorem p902777 : Nat.Prime 902777 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 4), (47, 1)]) (.cons p2 (.cons p7 (.cons p47 .nil))) (by decide +kernel)
private theorem p478471811 : Nat.Prime 478471811 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (53, 1), (902777, 1)]) (.cons p2 (.cons p5 (.cons p53 (.cons p902777 .nil)))) (by decide +kernel)
private theorem p109943 : Nat.Prime 109943 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (7853, 1)]) (.cons p2 (.cons p7 (.cons p7853 .nil))) (by decide +kernel)
private theorem p478471937 : Nat.Prime 478471937 :=
  certified_prime (a:=3) (f:=[(2, 8), (17, 1), (109943, 1)]) (.cons p2 (.cons p17 (.cons p109943 .nil))) (by decide +kernel)
private theorem row5467 : Covered 5467 5468 :=
  one (certified_pair (j:=5467) (d:=63) p478471811 p478471937 (by decide +kernel))
private theorem p4451 : Nat.Prime 4451 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (89, 1)]) (.cons p2 (.cons p5 (.cons p89 .nil))) (by decide +kernel)
private theorem p115727 : Nat.Prime 115727 :=
  certified_prime (a:=10) (f:=[(2, 1), (13, 1), (4451, 1)]) (.cons p2 (.cons p13 (.cons p4451 .nil))) (by decide +kernel)
private theorem p478646873 : Nat.Prime 478646873 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (47, 1), (115727, 1)]) (.cons p2 (.cons p11 (.cons p47 (.cons p115727 .nil)))) (by decide +kernel)
private theorem p7793 : Nat.Prime 7793 :=
  certified_prime (a:=3) (f:=[(2, 4), (487, 1)]) (.cons p2 (.cons p487 .nil)) (by decide +kernel)
private theorem p576683 : Nat.Prime 576683 :=
  certified_prime (a:=2) (f:=[(2, 1), (37, 1), (7793, 1)]) (.cons p2 (.cons p37 (.cons p7793 .nil))) (by decide +kernel)
private theorem p478646891 : Nat.Prime 478646891 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (83, 1), (576683, 1)]) (.cons p2 (.cons p5 (.cons p83 (.cons p576683 .nil)))) (by decide +kernel)
private theorem row5468 : Covered 5468 5469 :=
  one (certified_pair (j:=5468) (d:=9) p478646873 p478646891 (by decide +kernel))
private theorem p86743 : Nat.Prime 86743 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (61, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p79 .nil)))) (by decide +kernel)
private theorem p478821361 : Nat.Prime 478821361 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (5, 1), (23, 1), (86743, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p86743 .nil))))) (by decide +kernel)
private theorem p11471 : Nat.Prime 11471 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (31, 1), (37, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p37 .nil)))) (by decide +kernel)
private theorem p478822483 : Nat.Prime 478822483 :=
  certified_prime (a:=14) (f:=[(2, 1), (3, 3), (773, 1), (11471, 1)]) (.cons p2 (.cons p3 (.cons p773 (.cons p11471 .nil)))) (by decide +kernel)
private theorem row5469 : Covered 5469 5470 :=
  one (certified_pair (j:=5469) (d:=561) p478821361 p478822483 (by decide +kernel))
private theorem p2749 : Nat.Prime 2749 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (229, 1)]) (.cons p2 (.cons p3 (.cons p229 .nil))) (by decide +kernel)
private theorem p478996757 : Nat.Prime 478996757 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 3), (127, 1), (2749, 1)]) (.cons p2 (.cons p7 (.cons p127 (.cons p2749 .nil)))) (by decide +kernel)
private theorem p478997231 : Nat.Prime 478997231 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (109, 1), (467, 1), (941, 1)]) (.cons p2 (.cons p5 (.cons p109 (.cons p467 (.cons p941 .nil))))) (by decide +kernel)
private theorem row5470 : Covered 5470 5471 :=
  one (certified_pair (j:=5470) (d:=237) p478996757 p478997231 (by decide +kernel))
private theorem p340321 : Nat.Prime 340321 :=
  certified_prime (a:=13) (f:=[(2, 5), (3, 1), (5, 1), (709, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p709 .nil)))) (by decide +kernel)
private theorem p479171969 : Nat.Prime 479171969 :=
  certified_prime (a:=3) (f:=[(2, 7), (11, 1), (340321, 1)]) (.cons p2 (.cons p11 (.cons p340321 .nil))) (by decide +kernel)
private theorem p122051 : Nat.Prime 122051 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (2441, 1)]) (.cons p2 (.cons p5 (.cons p2441 .nil))) (by decide +kernel)
private theorem p479172227 : Nat.Prime 479172227 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (151, 1), (122051, 1)]) (.cons p2 (.cons p13 (.cons p151 (.cons p122051 .nil)))) (by decide +kernel)
private theorem row5471 : Covered 5471 5472 :=
  one (certified_pair (j:=5471) (d:=129) p479171969 p479172227 (by decide +kernel))
private theorem p479346871 : Nat.Prime 479346871 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (1229, 1), (13001, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1229 (.cons p13001 .nil))))) (by decide +kernel)
private theorem p20903 : Nat.Prime 20903 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (1493, 1)]) (.cons p2 (.cons p7 (.cons p1493 .nil))) (by decide +kernel)
private theorem p479347597 : Nat.Prime 479347597 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (7, 2), (13, 1), (20903, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p20903 .nil))))) (by decide +kernel)
private theorem row5472 : Covered 5472 5473 :=
  one (certified_pair (j:=5472) (d:=363) p479346871 p479347597 (by decide +kernel))
private theorem p479522333 : Nat.Prime 479522333 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (1871, 1), (3769, 1)]) (.cons p2 (.cons p17 (.cons p1871 (.cons p3769 .nil)))) (by decide +kernel)
private theorem p4177 : Nat.Prime 4177 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p167081 : Nat.Prime 167081 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (4177, 1)]) (.cons p2 (.cons p5 (.cons p4177 .nil))) (by decide +kernel)
private theorem p479522471 : Nat.Prime 479522471 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (41, 1), (167081, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p41 (.cons p167081 .nil))))) (by decide +kernel)
private theorem row5473 : Covered 5473 5474 :=
  one (certified_pair (j:=5473) (d:=69) p479522333 p479522471 (by decide +kernel))
private theorem p9539 : Nat.Prime 9539 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (251, 1)]) (.cons p2 (.cons p19 (.cons p251 .nil))) (by decide +kernel)
private theorem p479697233 : Nat.Prime 479697233 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (449, 1), (9539, 1)]) (.cons p2 (.cons p7 (.cons p449 (.cons p9539 .nil)))) (by decide +kernel)
private theorem p1296481 : Nat.Prime 1296481 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 1), (5, 1), (37, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 (.cons p73 .nil))))) (by decide +kernel)
private theorem p479697971 : Nat.Prime 479697971 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (37, 1), (1296481, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p1296481 .nil)))) (by decide +kernel)
private theorem row5474 : Covered 5474 5475 :=
  one (certified_pair (j:=5474) (d:=369) p479697233 p479697971 (by decide +kernel))
private theorem p3808513 : Nat.Prime 3808513 :=
  certified_prime (a:=13) (f:=[(2, 8), (3, 3), (19, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p29 .nil)))) (by decide +kernel)
private theorem p479872639 : Nat.Prime 479872639 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 2), (7, 1), (3808513, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p3808513 .nil)))) (by decide +kernel)
private theorem p596857 : Nat.Prime 596857 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (13, 1), (1913, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p1913 .nil)))) (by decide +kernel)
private theorem p479873029 : Nat.Prime 479873029 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (67, 1), (596857, 1)]) (.cons p2 (.cons p3 (.cons p67 (.cons p596857 .nil)))) (by decide +kernel)
private theorem row5475 : Covered 5475 5476 :=
  one (certified_pair (j:=5475) (d:=195) p479872639 p479873029 (by decide +kernel))
private theorem p326119 : Nat.Prime 326119 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (37, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p37 (.cons p113 .nil))))) (by decide +kernel)
private theorem p1304477 : Nat.Prime 1304477 :=
  certified_prime (a:=2) (f:=[(2, 2), (326119, 1)]) (.cons p2 (.cons p326119 .nil)) (by decide +kernel)
private theorem p480047537 : Nat.Prime 480047537 :=
  certified_prime (a:=3) (f:=[(2, 4), (23, 1), (1304477, 1)]) (.cons p2 (.cons p23 (.cons p1304477 .nil))) (by decide +kernel)
private theorem p8276701 : Nat.Prime 8276701 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 2), (47, 1), (587, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p47 (.cons p587 .nil))))) (by decide +kernel)
private theorem p480048659 : Nat.Prime 480048659 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (8276701, 1)]) (.cons p2 (.cons p29 (.cons p8276701 .nil))) (by decide +kernel)
private theorem row5476 : Covered 5476 5477 :=
  one (certified_pair (j:=5476) (d:=561) p480047537 p480048659 (by decide +kernel))
private theorem p48022339 : Nat.Prime 48022339 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (13, 1), (281, 1), (313, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p281 (.cons p313 .nil)))))) (by decide +kernel)
private theorem p480223391 : Nat.Prime 480223391 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (48022339, 1)]) (.cons p2 (.cons p5 (.cons p48022339 .nil))) (by decide +kernel)
private theorem p480223397 : Nat.Prime 480223397 :=
  certified_prime (a:=2) (f:=[(2, 2), (10957, 2)]) (.cons p2 (.cons p10957 .nil)) (by decide +kernel)
private theorem row5477 : Covered 5477 5478 :=
  one (certified_pair (j:=5477) (d:=3) p480223391 p480223397 (by decide +kernel))
private theorem p330853 : Nat.Prime 330853 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (79, 1), (349, 1)]) (.cons p2 (.cons p3 (.cons p79 (.cons p349 .nil)))) (by decide +kernel)
private theorem p480398557 : Nat.Prime 480398557 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (11, 2), (330853, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p330853 .nil)))) (by decide +kernel)
private theorem p480398887 : Nat.Prime 480398887 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (11, 1), (17, 1), (41, 1), (59, 2)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 (.cons p41 (.cons p59 .nil)))))) (by decide +kernel)
private theorem row5478 : Covered 5478 5479 :=
  one (certified_pair (j:=5478) (d:=165) p480398557 p480398887 (by decide +kernel))
private theorem p52259 : Nat.Prime 52259 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (29, 1), (53, 1)]) (.cons p2 (.cons p17 (.cons p29 (.cons p53 .nil)))) (by decide +kernel)
private theorem p12646679 : Nat.Prime 12646679 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 2), (52259, 1)]) (.cons p2 (.cons p11 (.cons p52259 .nil))) (by decide +kernel)
private theorem p480573803 : Nat.Prime 480573803 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (12646679, 1)]) (.cons p2 (.cons p19 (.cons p12646679 .nil))) (by decide +kernel)
private theorem p7211 : Nat.Prime 7211 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (103, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p103 .nil)))) (by decide +kernel)
private theorem p14423 : Nat.Prime 14423 :=
  certified_prime (a:=5) (f:=[(2, 1), (7211, 1)]) (.cons p2 (.cons p7211 .nil)) (by decide +kernel)
private theorem p480574361 : Nat.Prime 480574361 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (7, 2), (17, 1), (14423, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 (.cons p14423 .nil))))) (by decide +kernel)
private theorem row5479 : Covered 5479 5480 :=
  one (certified_pair (j:=5479) (d:=279) p480573803 p480574361 (by decide +kernel))
private theorem p19301 : Nat.Prime 19301 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (193, 1)]) (.cons p2 (.cons p5 (.cons p193 .nil))) (by decide +kernel)
private theorem p480749309 : Nat.Prime 480749309 :=
  certified_prime (a:=3) (f:=[(2, 2), (13, 1), (479, 1), (19301, 1)]) (.cons p2 (.cons p13 (.cons p479 (.cons p19301 .nil)))) (by decide +kernel)
private theorem p94117 : Nat.Prime 94117 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (23, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p23 (.cons p31 .nil))))) (by decide +kernel)
private theorem p240374819 : Nat.Prime 240374819 :=
  certified_prime (a:=2) (f:=[(2, 1), (1277, 1), (94117, 1)]) (.cons p2 (.cons p1277 (.cons p94117 .nil))) (by decide +kernel)
private theorem p480749639 : Nat.Prime 480749639 :=
  certified_prime (a:=13) (f:=[(2, 1), (240374819, 1)]) (.cons p2 (.cons p240374819 .nil)) (by decide +kernel)
private theorem row5480 : Covered 5480 5481 :=
  one (certified_pair (j:=5480) (d:=165) p480749309 p480749639 (by decide +kernel))
private theorem p190843 : Nat.Prime 190843 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (17, 1), (1871, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p1871 .nil)))) (by decide +kernel)
private theorem p13359011 : Nat.Prime 13359011 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (190843, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p190843 .nil)))) (by decide +kernel)
private theorem p480924397 : Nat.Prime 480924397 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (13359011, 1)]) (.cons p2 (.cons p3 (.cons p13359011 .nil))) (by decide +kernel)
private theorem p189043 : Nat.Prime 189043 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 2), (643, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p643 .nil)))) (by decide +kernel)
private theorem p80154233 : Nat.Prime 80154233 :=
  certified_prime (a:=3) (f:=[(2, 3), (53, 1), (189043, 1)]) (.cons p2 (.cons p53 (.cons p189043 .nil))) (by decide +kernel)
private theorem p480925399 : Nat.Prime 480925399 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (80154233, 1)]) (.cons p2 (.cons p3 (.cons p80154233 .nil))) (by decide +kernel)
private theorem row5481 : Covered 5481 5482 :=
  one (certified_pair (j:=5481) (d:=501) p480924397 p480925399 (by decide +kernel))
private theorem p1093409 : Nat.Prime 1093409 :=
  certified_prime (a:=3) (f:=[(2, 5), (47, 1), (727, 1)]) (.cons p2 (.cons p47 (.cons p727 .nil))) (by decide +kernel)
private theorem p481099961 : Nat.Prime 481099961 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (11, 1), (1093409, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p1093409 .nil)))) (by decide +kernel)
private theorem p89959 : Nat.Prime 89959 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (29, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p29 (.cons p47 .nil))))) (by decide +kernel)
private theorem p34364339 : Nat.Prime 34364339 :=
  certified_prime (a:=2) (f:=[(2, 1), (191, 1), (89959, 1)]) (.cons p2 (.cons p191 (.cons p89959 .nil))) (by decide +kernel)
private theorem p481100747 : Nat.Prime 481100747 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (34364339, 1)]) (.cons p2 (.cons p7 (.cons p34364339 .nil))) (by decide +kernel)
private theorem row5482 : Covered 5482 5483 :=
  one (certified_pair (j:=5482) (d:=393) p481099961 p481100747 (by decide +kernel))
private theorem p2074463 : Nat.Prime 2074463 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (23, 1), (3469, 1)]) (.cons p2 (.cons p13 (.cons p23 (.cons p3469 .nil)))) (by decide +kernel)
private theorem p4148927 : Nat.Prime 4148927 :=
  certified_prime (a:=5) (f:=[(2, 1), (2074463, 1)]) (.cons p2 (.cons p2074463 .nil)) (by decide +kernel)
private theorem p481275533 : Nat.Prime 481275533 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (4148927, 1)]) (.cons p2 (.cons p29 (.cons p4148927 .nil))) (by decide +kernel)
private theorem p481276151 : Nat.Prime 481276151 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 2), (23, 1), (431, 1), (971, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p431 (.cons p971 .nil))))) (by decide +kernel)
private theorem row5483 : Covered 5483 5484 :=
  one (certified_pair (j:=5483) (d:=309) p481275533 p481276151 (by decide +kernel))
private theorem p18341 : Nat.Prime 18341 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (7, 1), (131, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p131 .nil)))) (by decide +kernel)
private theorem p481451251 : Nat.Prime 481451251 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 4), (7, 1), (18341, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p18341 .nil))))) (by decide +kernel)
private theorem p1114471 : Nat.Prime 1114471 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (7, 1), (29, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p29 (.cons p61 .nil)))))) (by decide +kernel)
private theorem p481451473 : Nat.Prime 481451473 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 3), (1114471, 1)]) (.cons p2 (.cons p3 (.cons p1114471 .nil))) (by decide +kernel)
private theorem row5484 : Covered 5484 5485 :=
  one (certified_pair (j:=5484) (d:=111) p481451251 p481451473 (by decide +kernel))
private theorem p2689 : Nat.Prime 2689 :=
  certified_prime (a:=19) (f:=[(2, 7), (3, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p17911 : Nat.Prime 17911 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (199, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p199 .nil)))) (by decide +kernel)
private theorem p481626791 : Nat.Prime 481626791 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (2689, 1), (17911, 1)]) (.cons p2 (.cons p5 (.cons p2689 (.cons p17911 .nil)))) (by decide +kernel)
private theorem p176549 : Nat.Prime 176549 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (23, 1), (101, 1)]) (.cons p2 (.cons p19 (.cons p23 (.cons p101 .nil)))) (by decide +kernel)
private theorem p353099 : Nat.Prime 353099 :=
  certified_prime (a:=2) (f:=[(2, 1), (176549, 1)]) (.cons p2 (.cons p176549 .nil)) (by decide +kernel)
private theorem p481627037 : Nat.Prime 481627037 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (31, 1), (353099, 1)]) (.cons p2 (.cons p11 (.cons p31 (.cons p353099 .nil)))) (by decide +kernel)
private theorem row5485 : Covered 5485 5486 :=
  one (certified_pair (j:=5485) (d:=123) p481626791 p481627037 (by decide +kernel))
private theorem p30112651 : Nat.Prime 30112651 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 2), (61, 1), (1097, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p61 (.cons p1097 .nil))))) (by decide +kernel)
private theorem p481802417 : Nat.Prime 481802417 :=
  certified_prime (a:=3) (f:=[(2, 4), (30112651, 1)]) (.cons p2 (.cons p30112651 .nil)) (by decide +kernel)
private theorem p3001 : Nat.Prime 3001 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 1), (5, 3)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p48017 : Nat.Prime 48017 :=
  certified_prime (a:=3) (f:=[(2, 4), (3001, 1)]) (.cons p2 (.cons p3001 .nil)) (by decide +kernel)
private theorem p481802579 : Nat.Prime 481802579 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (173, 1), (48017, 1)]) (.cons p2 (.cons p29 (.cons p173 (.cons p48017 .nil)))) (by decide +kernel)
private theorem row5486 : Covered 5486 5487 :=
  one (certified_pair (j:=5486) (d:=81) p481802417 p481802579 (by decide +kernel))
private theorem p25453 : Nat.Prime 25453 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (7, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p101 .nil)))) (by decide +kernel)
private theorem p481978009 : Nat.Prime 481978009 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 2), (263, 1), (25453, 1)]) (.cons p2 (.cons p3 (.cons p263 (.cons p25453 .nil)))) (by decide +kernel)
private theorem p24239 : Nat.Prime 24239 :=
  certified_prime (a:=13) (f:=[(2, 1), (12119, 1)]) (.cons p2 (.cons p12119 .nil)) (by decide +kernel)
private theorem p48479 : Nat.Prime 48479 :=
  certified_prime (a:=7) (f:=[(2, 1), (24239, 1)]) (.cons p2 (.cons p24239 .nil)) (by decide +kernel)
private theorem p481978219 : Nat.Prime 481978219 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1657, 1), (48479, 1)]) (.cons p2 (.cons p3 (.cons p1657 (.cons p48479 .nil)))) (by decide +kernel)
private theorem row5487 : Covered 5487 5488 :=
  one (certified_pair (j:=5487) (d:=105) p481978009 p481978219 (by decide +kernel))
private theorem p482153417 : Nat.Prime 482153417 :=
  certified_prime (a:=3) (f:=[(2, 3), (23, 1), (31, 1), (137, 1), (617, 1)]) (.cons p2 (.cons p23 (.cons p31 (.cons p137 (.cons p617 .nil))))) (by decide +kernel)
private theorem p937 : Nat.Prime 937 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p31859 : Nat.Prime 31859 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (937, 1)]) (.cons p2 (.cons p17 (.cons p937 .nil))) (by decide +kernel)
private theorem p482154107 : Nat.Prime 482154107 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (23, 1), (47, 1), (31859, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p47 (.cons p31859 .nil))))) (by decide +kernel)
private theorem row5488 : Covered 5488 5489 :=
  one (certified_pair (j:=5488) (d:=345) p482153417 p482154107 (by decide +kernel))
private theorem p2318891 : Nat.Prime 2318891 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (7, 1), (157, 1), (211, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p157 (.cons p211 .nil))))) (by decide +kernel)
private theorem p4637783 : Nat.Prime 4637783 :=
  certified_prime (a:=5) (f:=[(2, 1), (2318891, 1)]) (.cons p2 (.cons p2318891 .nil)) (by decide +kernel)
private theorem p482329433 : Nat.Prime 482329433 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (4637783, 1)]) (.cons p2 (.cons p13 (.cons p4637783 .nil))) (by decide +kernel)
private theorem p332641 : Nat.Prime 332641 :=
  certified_prime (a:=19) (f:=[(2, 5), (3, 3), (5, 1), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 .nil))))) (by decide +kernel)
private theorem p482329451 : Nat.Prime 482329451 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (29, 1), (332641, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p332641 .nil)))) (by decide +kernel)
private theorem row5489 : Covered 5489 5490 :=
  one (certified_pair (j:=5489) (d:=9) p482329433 p482329451 (by decide +kernel))
private theorem p1517311 : Nat.Prime 1517311 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (23, 1), (733, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p733 .nil))))) (by decide +kernel)
private theorem p482504899 : Nat.Prime 482504899 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (53, 1), (1517311, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p1517311 .nil)))) (by decide +kernel)
private theorem p482505409 : Nat.Prime 482505409 :=
  certified_prime (a:=38) (f:=[(2, 6), (3, 2), (7, 1), (11, 2), (23, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p23 (.cons p43 .nil)))))) (by decide +kernel)
private theorem row5490 : Covered 5490 5491 :=
  one (certified_pair (j:=5490) (d:=255) p482504899 p482505409 (by decide +kernel))
private theorem p16141 : Nat.Prime 16141 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (269, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p269 .nil)))) (by decide +kernel)
private theorem p120670117 : Nat.Prime 120670117 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (89, 1), (16141, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p89 (.cons p16141 .nil))))) (by decide +kernel)
private theorem p482680469 : Nat.Prime 482680469 :=
  certified_prime (a:=2) (f:=[(2, 2), (120670117, 1)]) (.cons p2 (.cons p120670117 .nil)) (by decide +kernel)
private theorem p7591 : Nat.Prime 7591 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p23 .nil))))) (by decide +kernel)
private theorem p1987 : Nat.Prime 1987 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (331, 1)]) (.cons p2 (.cons p3 (.cons p331 .nil))) (by decide +kernel)
private theorem p31793 : Nat.Prime 31793 :=
  certified_prime (a:=3) (f:=[(2, 4), (1987, 1)]) (.cons p2 (.cons p1987 .nil)) (by decide +kernel)
private theorem p482681327 : Nat.Prime 482681327 :=
  certified_prime (a:=5) (f:=[(2, 1), (7591, 1), (31793, 1)]) (.cons p2 (.cons p7591 (.cons p31793 .nil))) (by decide +kernel)
private theorem row5491 : Covered 5491 5492 :=
  one (certified_pair (j:=5491) (d:=429) p482680469 p482681327 (by decide +kernel))
private theorem p22123 : Nat.Prime 22123 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (1229, 1)]) (.cons p2 (.cons p3 (.cons p1229 .nil))) (by decide +kernel)
private theorem p482856599 : Nat.Prime 482856599 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (1559, 1), (22123, 1)]) (.cons p2 (.cons p7 (.cons p1559 (.cons p22123 .nil)))) (by decide +kernel)
private theorem p150329 : Nat.Prime 150329 :=
  certified_prime (a:=3) (f:=[(2, 3), (19, 1), (23, 1), (43, 1)]) (.cons p2 (.cons p19 (.cons p23 (.cons p43 .nil)))) (by decide +kernel)
private theorem p482856749 : Nat.Prime 482856749 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (73, 1), (150329, 1)]) (.cons p2 (.cons p11 (.cons p73 (.cons p150329 .nil)))) (by decide +kernel)
private theorem row5492 : Covered 5492 5493 :=
  one (certified_pair (j:=5492) (d:=75) p482856599 p482856749 (by decide +kernel))
private theorem p151897 : Nat.Prime 151897 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (6329, 1)]) (.cons p2 (.cons p3 (.cons p6329 .nil))) (by decide +kernel)
private theorem p483032461 : Nat.Prime 483032461 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (53, 1), (151897, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p53 (.cons p151897 .nil))))) (by decide +kernel)
private theorem p483032503 : Nat.Prime 483032503 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (43, 1), (659, 1), (947, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p659 (.cons p947 .nil))))) (by decide +kernel)
private theorem row5493 : Covered 5493 5494 :=
  one (certified_pair (j:=5493) (d:=21) p483032461 p483032503 (by decide +kernel))
private theorem p2081 : Nat.Prime 2081 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p48320821 : Nat.Prime 48320821 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 3), (5, 1), (43, 1), (2081, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43 (.cons p2081 .nil))))) (by decide +kernel)
private theorem p483208211 : Nat.Prime 483208211 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (48320821, 1)]) (.cons p2 (.cons p5 (.cons p48320821 .nil))) (by decide +kernel)
private theorem p41887 : Nat.Prime 41887 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (13, 1), (179, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p179 .nil)))) (by decide +kernel)
private theorem p483208433 : Nat.Prime 483208433 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (103, 1), (41887, 1)]) (.cons p2 (.cons p7 (.cons p103 (.cons p41887 .nil)))) (by decide +kernel)
private theorem row5494 : Covered 5494 5495 :=
  one (certified_pair (j:=5494) (d:=111) p483208211 p483208433 (by decide +kernel))
private theorem p5493001 : Nat.Prime 5493001 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (5, 3), (1831, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1831 .nil)))) (by decide +kernel)
private theorem p483384089 : Nat.Prime 483384089 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (5493001, 1)]) (.cons p2 (.cons p11 (.cons p5493001 .nil))) (by decide +kernel)
private theorem p65111 : Nat.Prime 65111 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (17, 1), (383, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p383 .nil)))) (by decide +kernel)
private theorem p2083553 : Nat.Prime 2083553 :=
  certified_prime (a:=3) (f:=[(2, 5), (65111, 1)]) (.cons p2 (.cons p65111 .nil)) (by decide +kernel)
private theorem p241692149 : Nat.Prime 241692149 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (2083553, 1)]) (.cons p2 (.cons p29 (.cons p2083553 .nil))) (by decide +kernel)
private theorem p483384299 : Nat.Prime 483384299 :=
  certified_prime (a:=2) (f:=[(2, 1), (241692149, 1)]) (.cons p2 (.cons p241692149 .nil)) (by decide +kernel)
private theorem row5495 : Covered 5495 5496 :=
  one (certified_pair (j:=5495) (d:=105) p483384089 p483384299 (by decide +kernel))
private theorem p660601 : Nat.Prime 660601 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 2), (5, 2), (367, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p367 .nil)))) (by decide +kernel)
private theorem p483559933 : Nat.Prime 483559933 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (61, 1), (660601, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p660601 .nil)))) (by decide +kernel)
private theorem p3358057 : Nat.Prime 3358057 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (13, 1), (47, 1), (229, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p47 (.cons p229 .nil))))) (by decide +kernel)
private theorem p13432229 : Nat.Prime 13432229 :=
  certified_prime (a:=2) (f:=[(2, 2), (3358057, 1)]) (.cons p2 (.cons p3358057 .nil)) (by decide +kernel)
private theorem p26864459 : Nat.Prime 26864459 :=
  certified_prime (a:=2) (f:=[(2, 1), (13432229, 1)]) (.cons p2 (.cons p13432229 .nil)) (by decide +kernel)
private theorem p483560263 : Nat.Prime 483560263 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (26864459, 1)]) (.cons p2 (.cons p3 (.cons p26864459 .nil))) (by decide +kernel)
private theorem row5496 : Covered 5496 5497 :=
  one (certified_pair (j:=5496) (d:=165) p483559933 p483560263 (by decide +kernel))
private theorem p32027 : Nat.Prime 32027 :=
  certified_prime (a:=2) (f:=[(2, 1), (67, 1), (239, 1)]) (.cons p2 (.cons p67 (.cons p239 .nil))) (by decide +kernel)
private theorem p483735809 : Nat.Prime 483735809 :=
  certified_prime (a:=3) (f:=[(2, 8), (59, 1), (32027, 1)]) (.cons p2 (.cons p59 (.cons p32027 .nil))) (by decide +kernel)
private theorem p72221 : Nat.Prime 72221 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (23, 1), (157, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p157 .nil)))) (by decide +kernel)
private theorem p483736259 : Nat.Prime 483736259 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (197, 1), (72221, 1)]) (.cons p2 (.cons p17 (.cons p197 (.cons p72221 .nil)))) (by decide +kernel)
private theorem row5497 : Covered 5497 5498 :=
  one (certified_pair (j:=5497) (d:=225) p483735809 p483736259 (by decide +kernel))
private theorem p6029 : Nat.Prime 6029 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (137, 1)]) (.cons p2 (.cons p11 (.cons p137 .nil))) (by decide +kernel)
private theorem p483911657 : Nat.Prime 483911657 :=
  certified_prime (a:=3) (f:=[(2, 3), (79, 1), (127, 1), (6029, 1)]) (.cons p2 (.cons p79 (.cons p127 (.cons p6029 .nil)))) (by decide +kernel)
private theorem p298343 : Nat.Prime 298343 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (71, 1), (191, 1)]) (.cons p2 (.cons p11 (.cons p71 (.cons p191 .nil)))) (by decide +kernel)
private theorem p483912347 : Nat.Prime 483912347 :=
  certified_prime (a:=2) (f:=[(2, 1), (811, 1), (298343, 1)]) (.cons p2 (.cons p811 (.cons p298343 .nil))) (by decide +kernel)
private theorem row5498 : Covered 5498 5499 :=
  one (certified_pair (j:=5498) (d:=345) p483911657 p483912347 (by decide +kernel))
private theorem p10651 : Nat.Prime 10651 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 2), (71, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p71 .nil)))) (by decide +kernel)
private theorem p484087951 : Nat.Prime 484087951 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 2), (101, 1), (10651, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p101 (.cons p10651 .nil))))) (by decide +kernel)
private theorem p7993 : Nat.Prime 7993 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (37, 1)]) (.cons p2 (.cons p3 (.cons p37 .nil))) (by decide +kernel)
private theorem p484088053 : Nat.Prime 484088053 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 2), (103, 1), (7993, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p103 (.cons p7993 .nil))))) (by decide +kernel)
private theorem row5499 : Covered 5499 5500 :=
  one (certified_pair (j:=5499) (d:=51) p484087951 p484088053 (by decide +kernel))
private theorem p3727 : Nat.Prime 3727 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p9281 : Nat.Prime 9281 :=
  certified_prime (a:=3) (f:=[(2, 6), (5, 1), (29, 1)]) (.cons p2 (.cons p5 (.cons p29 .nil))) (by decide +kernel)
private theorem p484264019 : Nat.Prime 484264019 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (3727, 1), (9281, 1)]) (.cons p2 (.cons p7 (.cons p3727 (.cons p9281 .nil)))) (by decide +kernel)
private theorem p5501 : Nat.Prime 5501 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 3), (11, 1)]) (.cons p2 (.cons p5 (.cons p11 .nil))) (by decide +kernel)
private theorem p30266503 : Nat.Prime 30266503 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (131, 1), (5501, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p131 (.cons p5501 .nil))))) (by decide +kernel)
private theorem p484264049 : Nat.Prime 484264049 :=
  certified_prime (a:=3) (f:=[(2, 4), (30266503, 1)]) (.cons p2 (.cons p30266503 .nil)) (by decide +kernel)
private theorem row5500 : Covered 5500 5501 :=
  one (certified_pair (j:=5500) (d:=15) p484264019 p484264049 (by decide +kernel))
private theorem p1131869 : Nat.Prime 1131869 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (53, 1), (281, 1)]) (.cons p2 (.cons p19 (.cons p53 (.cons p281 .nil)))) (by decide +kernel)
private theorem p484439933 : Nat.Prime 484439933 :=
  certified_prime (a:=2) (f:=[(2, 2), (107, 1), (1131869, 1)]) (.cons p2 (.cons p107 (.cons p1131869 .nil))) (by decide +kernel)
private theorem p791569 : Nat.Prime 791569 :=
  certified_prime (a:=29) (f:=[(2, 4), (3, 2), (23, 1), (239, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p239 .nil)))) (by decide +kernel)
private theorem p14248243 : Nat.Prime 14248243 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (791569, 1)]) (.cons p2 (.cons p3 (.cons p791569 .nil))) (by decide +kernel)
private theorem p484440263 : Nat.Prime 484440263 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (14248243, 1)]) (.cons p2 (.cons p17 (.cons p14248243 .nil))) (by decide +kernel)
private theorem row5501 : Covered 5501 5502 :=
  one (certified_pair (j:=5501) (d:=165) p484439933 p484440263 (by decide +kernel))
private theorem p1051 : Nat.Prime 1051 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p484616101 : Nat.Prime 484616101 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 2), (29, 1), (53, 1), (1051, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p53 (.cons p1051 .nil)))))) (by decide +kernel)
private theorem p484616287 : Nat.Prime 484616287 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (7, 1), (11, 1), (317, 1), (1103, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p317 (.cons p1103 .nil)))))) (by decide +kernel)
private theorem row5502 : Covered 5502 5503 :=
  one (certified_pair (j:=5502) (d:=93) p484616101 p484616287 (by decide +kernel))
private theorem p5531 : Nat.Prime 5531 :=
  certified_prime (a:=10) (f:=[(2, 1), (5, 1), (7, 1), (79, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p79 .nil)))) (by decide +kernel)
private theorem p484792151 : Nat.Prime 484792151 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (1753, 1), (5531, 1)]) (.cons p2 (.cons p5 (.cons p1753 (.cons p5531 .nil)))) (by decide +kernel)
private theorem p2818561 : Nat.Prime 2818561 :=
  certified_prime (a:=34) (f:=[(2, 9), (3, 1), (5, 1), (367, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p367 .nil)))) (by decide +kernel)
private theorem p484792493 : Nat.Prime 484792493 :=
  certified_prime (a:=2) (f:=[(2, 2), (43, 1), (2818561, 1)]) (.cons p2 (.cons p43 (.cons p2818561 .nil))) (by decide +kernel)
private theorem row5503 : Covered 5503 5504 :=
  one (certified_pair (j:=5503) (d:=171) p484792151 p484792493 (by decide +kernel))
private theorem p3919 : Nat.Prime 3919 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (653, 1)]) (.cons p2 (.cons p3 (.cons p653 .nil))) (by decide +kernel)
private theorem p30937 : Nat.Prime 30937 :=
  certified_prime (a:=15) (f:=[(2, 3), (3, 1), (1289, 1)]) (.cons p2 (.cons p3 (.cons p1289 .nil))) (by decide +kernel)
private theorem p484968413 : Nat.Prime 484968413 :=
  certified_prime (a:=2) (f:=[(2, 2), (3919, 1), (30937, 1)]) (.cons p2 (.cons p3919 (.cons p30937 .nil))) (by decide +kernel)
private theorem p484968551 : Nat.Prime 484968551 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 2), (11, 1), (53, 1), (127, 1), (131, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p53 (.cons p127 (.cons p131 .nil)))))) (by decide +kernel)
private theorem row5504 : Covered 5504 5505 :=
  one (certified_pair (j:=5504) (d:=69) p484968413 p484968551 (by decide +kernel))
private theorem p11299 : Nat.Prime 11299 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (269, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p269 .nil)))) (by decide +kernel)
private theorem p45197 : Nat.Prime 45197 :=
  certified_prime (a:=2) (f:=[(2, 2), (11299, 1)]) (.cons p2 (.cons p11299 .nil)) (by decide +kernel)
private theorem p485144599 : Nat.Prime 485144599 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1789, 1), (45197, 1)]) (.cons p2 (.cons p3 (.cons p1789 (.cons p45197 .nil)))) (by decide +kernel)
private theorem p1187 : Nat.Prime 1187 :=
  certified_prime (a:=2) (f:=[(2, 1), (593, 1)]) (.cons p2 (.cons p593 .nil)) (by decide +kernel)
private theorem p9497 : Nat.Prime 9497 :=
  certified_prime (a:=3) (f:=[(2, 3), (1187, 1)]) (.cons p2 (.cons p1187 .nil)) (by decide +kernel)
private theorem p485144749 : Nat.Prime 485144749 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 3), (11, 1), (43, 1), (9497, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p43 (.cons p9497 .nil))))) (by decide +kernel)
private theorem row5505 : Covered 5505 5506 :=
  one (certified_pair (j:=5505) (d:=75) p485144599 p485144749 (by decide +kernel))
private theorem p79613 : Nat.Prime 79613 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (1531, 1)]) (.cons p2 (.cons p13 (.cons p1531 .nil))) (by decide +kernel)
private theorem p121330213 : Nat.Prime 121330213 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (127, 1), (79613, 1)]) (.cons p2 (.cons p3 (.cons p127 (.cons p79613 .nil)))) (by decide +kernel)
private theorem p485320853 : Nat.Prime 485320853 :=
  certified_prime (a:=2) (f:=[(2, 2), (121330213, 1)]) (.cons p2 (.cons p121330213 .nil)) (by decide +kernel)
private theorem p14249 : Nat.Prime 14249 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (137, 1)]) (.cons p2 (.cons p13 (.cons p137 .nil))) (by decide +kernel)
private theorem p242660471 : Nat.Prime 242660471 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (13, 1), (131, 1), (14249, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p131 (.cons p14249 .nil))))) (by decide +kernel)
private theorem p485320943 : Nat.Prime 485320943 :=
  certified_prime (a:=5) (f:=[(2, 1), (242660471, 1)]) (.cons p2 (.cons p242660471 .nil)) (by decide +kernel)
private theorem row5506 : Covered 5506 5507 :=
  one (certified_pair (j:=5506) (d:=45) p485320853 p485320943 (by decide +kernel))
private theorem p1063 : Nat.Prime 1063 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (59, 1)]) (.cons p2 (.cons p3 (.cons p59 .nil))) (by decide +kernel)
private theorem p140317 : Nat.Prime 140317 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (1063, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p1063 .nil)))) (by decide +kernel)
private theorem p485496821 : Nat.Prime 485496821 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (173, 1), (140317, 1)]) (.cons p2 (.cons p5 (.cons p173 (.cons p140317 .nil)))) (by decide +kernel)
private theorem p1093 : Nat.Prime 1093 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p242748743 : Nat.Prime 242748743 :=
  certified_prime (a:=5) (f:=[(2, 1), (293, 1), (379, 1), (1093, 1)]) (.cons p2 (.cons p293 (.cons p379 (.cons p1093 .nil)))) (by decide +kernel)
private theorem p485497487 : Nat.Prime 485497487 :=
  certified_prime (a:=5) (f:=[(2, 1), (242748743, 1)]) (.cons p2 (.cons p242748743 .nil)) (by decide +kernel)
private theorem row5507 : Covered 5507 5508 :=
  one (certified_pair (j:=5507) (d:=333) p485496821 p485497487 (by decide +kernel))
private theorem p3391 : Nat.Prime 3391 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p113 .nil)))) (by decide +kernel)
private theorem p33911 : Nat.Prime 33911 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (3391, 1)]) (.cons p2 (.cons p5 (.cons p3391 .nil))) (by decide +kernel)
private theorem p485673343 : Nat.Prime 485673343 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (31, 1), (33911, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p31 (.cons p33911 .nil)))))) (by decide +kernel)
private theorem p4111 : Nat.Prime 4111 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 1), (5, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p137 .nil)))) (by decide +kernel)
private theorem p485673541 : Nat.Prime 485673541 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (11, 1), (179, 1), (4111, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p179 (.cons p4111 .nil)))))) (by decide +kernel)
private theorem row5508 : Covered 5508 5509 :=
  one (certified_pair (j:=5508) (d:=99) p485673343 p485673541 (by decide +kernel))
private theorem p485849717 : Nat.Prime 485849717 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (47, 1), (239, 1), (983, 1)]) (.cons p2 (.cons p11 (.cons p47 (.cons p239 (.cons p983 .nil))))) (by decide +kernel)
private theorem p1373 : Nat.Prime 1373 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 3)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p18686531 : Nat.Prime 18686531 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (1361, 1), (1373, 1)]) (.cons p2 (.cons p5 (.cons p1361 (.cons p1373 .nil)))) (by decide +kernel)
private theorem p485849807 : Nat.Prime 485849807 :=
  certified_prime (a:=7) (f:=[(2, 1), (13, 1), (18686531, 1)]) (.cons p2 (.cons p13 (.cons p18686531 .nil))) (by decide +kernel)
private theorem row5509 : Covered 5509 5510 :=
  one (certified_pair (j:=5509) (d:=45) p485849717 p485849807 (by decide +kernel))
private theorem p486026081 : Nat.Prime 486026081 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (19, 1), (29, 1), (37, 1), (149, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p29 (.cons p37 (.cons p149 .nil)))))) (by decide +kernel)
private theorem p31511 : Nat.Prime 31511 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (23, 1), (137, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p137 .nil)))) (by decide +kernel)
private theorem p1008353 : Nat.Prime 1008353 :=
  certified_prime (a:=3) (f:=[(2, 5), (31511, 1)]) (.cons p2 (.cons p31511 .nil)) (by decide +kernel)
private theorem p486026147 : Nat.Prime 486026147 :=
  certified_prime (a:=2) (f:=[(2, 1), (241, 1), (1008353, 1)]) (.cons p2 (.cons p241 (.cons p1008353 .nil))) (by decide +kernel)
private theorem row5510 : Covered 5510 5511 :=
  one (certified_pair (j:=5510) (d:=33) p486026081 p486026147 (by decide +kernel))
private theorem p11131 : Nat.Prime 11131 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p53 .nil))))) (by decide +kernel)
private theorem p1447031 : Nat.Prime 1447031 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (13, 1), (11131, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p11131 .nil)))) (by decide +kernel)
private theorem p486202417 : Nat.Prime 486202417 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (7, 1), (1447031, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1447031 .nil)))) (by decide +kernel)
private theorem p16249 : Nat.Prime 16249 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 1), (677, 1)]) (.cons p2 (.cons p3 (.cons p677 .nil))) (by decide +kernel)
private theorem p486202579 : Nat.Prime 486202579 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (4987, 1), (16249, 1)]) (.cons p2 (.cons p3 (.cons p4987 (.cons p16249 .nil)))) (by decide +kernel)
private theorem row5511 : Covered 5511 5512 :=
  one (certified_pair (j:=5511) (d:=81) p486202417 p486202579 (by decide +kernel))
private theorem p9829 : Nat.Prime 9829 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 3), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p243189119 : Nat.Prime 243189119 :=
  certified_prime (a:=17) (f:=[(2, 1), (89, 1), (139, 1), (9829, 1)]) (.cons p2 (.cons p89 (.cons p139 (.cons p9829 .nil)))) (by decide +kernel)
private theorem p486378239 : Nat.Prime 486378239 :=
  certified_prime (a:=7) (f:=[(2, 1), (243189119, 1)]) (.cons p2 (.cons p243189119 .nil)) (by decide +kernel)
private theorem p7152641 : Nat.Prime 7152641 :=
  certified_prime (a:=3) (f:=[(2, 10), (5, 1), (11, 1), (127, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p127 .nil)))) (by decide +kernel)
private theorem p486379589 : Nat.Prime 486379589 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (7152641, 1)]) (.cons p2 (.cons p17 (.cons p7152641 .nil))) (by decide +kernel)
private theorem row5512 : Covered 5512 5513 :=
  one (certified_pair (j:=5512) (d:=675) p486378239 p486379589 (by decide +kernel))
private theorem p1131523 : Nat.Prime 1131523 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (7, 1), (29, 1), (929, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 (.cons p929 .nil))))) (by decide +kernel)
private theorem p486554891 : Nat.Prime 486554891 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (43, 1), (1131523, 1)]) (.cons p2 (.cons p5 (.cons p43 (.cons p1131523 .nil)))) (by decide +kernel)
private theorem p8688497 : Nat.Prime 8688497 :=
  certified_prime (a:=3) (f:=[(2, 4), (17, 2), (1879, 1)]) (.cons p2 (.cons p17 (.cons p1879 .nil))) (by decide +kernel)
private theorem p486555833 : Nat.Prime 486555833 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (8688497, 1)]) (.cons p2 (.cons p7 (.cons p8688497 .nil))) (by decide +kernel)
private theorem row5513 : Covered 5513 5514 :=
  one (certified_pair (j:=5513) (d:=471) p486554891 p486555833 (by decide +kernel))
private theorem p486731257 : Nat.Prime 486731257 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (11, 1), (83, 1), (97, 1), (229, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p83 (.cons p97 (.cons p229 .nil)))))) (by decide +kernel)
private theorem p3119 : Nat.Prime 3119 :=
  certified_prime (a:=7) (f:=[(2, 1), (1559, 1)]) (.cons p2 (.cons p1559 .nil)) (by decide +kernel)
private theorem p486732427 : Nat.Prime 486732427 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (31, 1), (839, 1), (3119, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p839 (.cons p3119 .nil))))) (by decide +kernel)
private theorem row5514 : Covered 5514 5515 :=
  one (certified_pair (j:=5514) (d:=585) p486731257 p486732427 (by decide +kernel))
private theorem p501967 : Nat.Prime 501967 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (79, 1), (353, 1)]) (.cons p2 (.cons p3 (.cons p79 (.cons p353 .nil)))) (by decide +kernel)
private theorem p486907991 : Nat.Prime 486907991 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (97, 1), (501967, 1)]) (.cons p2 (.cons p5 (.cons p97 (.cons p501967 .nil)))) (by decide +kernel)
private theorem p1823 : Nat.Prime 1823 :=
  certified_prime (a:=5) (f:=[(2, 1), (911, 1)]) (.cons p2 (.cons p911 .nil)) (by decide +kernel)
private theorem p486908717 : Nat.Prime 486908717 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (1823, 1), (9539, 1)]) (.cons p2 (.cons p7 (.cons p1823 (.cons p9539 .nil)))) (by decide +kernel)
private theorem row5515 : Covered 5515 5516 :=
  one (certified_pair (j:=5515) (d:=363) p486907991 p486908717 (by decide +kernel))
private theorem p1873 : Nat.Prime 1873 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p16253 : Nat.Prime 16253 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (239, 1)]) (.cons p2 (.cons p17 (.cons p239 .nil))) (by decide +kernel)
private theorem p32507 : Nat.Prime 32507 :=
  certified_prime (a:=2) (f:=[(2, 1), (16253, 1)]) (.cons p2 (.cons p16253 .nil)) (by decide +kernel)
private theorem p487084889 : Nat.Prime 487084889 :=
  certified_prime (a:=3) (f:=[(2, 3), (1873, 1), (32507, 1)]) (.cons p2 (.cons p1873 (.cons p32507 .nil))) (by decide +kernel)
private theorem p1627 : Nat.Prime 1627 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (271, 1)]) (.cons p2 (.cons p3 (.cons p271 .nil))) (by decide +kernel)
private theorem p3162889 : Nat.Prime 3162889 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 5), (1627, 1)]) (.cons p2 (.cons p3 (.cons p1627 .nil))) (by decide +kernel)
private theorem p487084907 : Nat.Prime 487084907 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (11, 1), (3162889, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p3162889 .nil)))) (by decide +kernel)
private theorem row5516 : Covered 5516 5517 :=
  one (certified_pair (j:=5516) (d:=9) p487084889 p487084907 (by decide +kernel))
private theorem p487261309 : Nat.Prime 487261309 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (19, 1), (107, 1), (19973, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p107 (.cons p19973 .nil))))) (by decide +kernel)
private theorem p629537 : Nat.Prime 629537 :=
  certified_prime (a:=3) (f:=[(2, 5), (103, 1), (191, 1)]) (.cons p2 (.cons p103 (.cons p191 .nil))) (by decide +kernel)
private theorem p487261639 : Nat.Prime 487261639 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (43, 1), (629537, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p629537 .nil)))) (by decide +kernel)
private theorem row5517 : Covered 5517 5518 :=
  one (certified_pair (j:=5517) (d:=165) p487261309 p487261639 (by decide +kernel))
private theorem p423859 : Nat.Prime 423859 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (41, 1), (1723, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p1723 .nil)))) (by decide +kernel)
private theorem p487437851 : Nat.Prime 487437851 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (23, 1), (423859, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p423859 .nil)))) (by decide +kernel)
private theorem p52571 : Nat.Prime 52571 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (751, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p751 .nil)))) (by decide +kernel)
private theorem p487438313 : Nat.Prime 487438313 :=
  certified_prime (a:=3) (f:=[(2, 3), (19, 1), (61, 1), (52571, 1)]) (.cons p2 (.cons p19 (.cons p61 (.cons p52571 .nil)))) (by decide +kernel)
private theorem row5518 : Covered 5518 5519 :=
  one (certified_pair (j:=5518) (d:=231) p487437851 p487438313 (by decide +kernel))
private theorem p152857 : Nat.Prime 152857 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (11, 1), (193, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p193 .nil)))) (by decide +kernel)
private theorem p487613831 : Nat.Prime 487613831 :=
  certified_prime (a:=23) (f:=[(2, 1), (5, 1), (11, 1), (29, 1), (152857, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p29 (.cons p152857 .nil))))) (by decide +kernel)
private theorem p74377 : Nat.Prime 74377 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (1033, 1)]) (.cons p2 (.cons p3 (.cons p1033 .nil))) (by decide +kernel)
private theorem p487615613 : Nat.Prime 487615613 :=
  certified_prime (a:=3) (f:=[(2, 2), (11, 1), (149, 1), (74377, 1)]) (.cons p2 (.cons p11 (.cons p149 (.cons p74377 .nil)))) (by decide +kernel)
private theorem row5519 : Covered 5519 5520 :=
  one (certified_pair (j:=5519) (d:=891) p487613831 p487615613 (by decide +kernel))
private theorem p37021 : Nat.Prime 37021 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (617, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p617 .nil)))) (by decide +kernel)
private theorem p222127 : Nat.Prime 222127 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (37021, 1)]) (.cons p2 (.cons p3 (.cons p37021 .nil))) (by decide +kernel)
private theorem p1332763 : Nat.Prime 1332763 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (222127, 1)]) (.cons p2 (.cons p3 (.cons p222127 .nil))) (by decide +kernel)
private theorem p487791259 : Nat.Prime 487791259 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (61, 1), (1332763, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p1332763 .nil)))) (by decide +kernel)
private theorem p2903521 : Nat.Prime 2903521 :=
  certified_prime (a:=14) (f:=[(2, 5), (3, 1), (5, 1), (23, 1), (263, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p263 .nil))))) (by decide +kernel)
private theorem p487791529 : Nat.Prime 487791529 :=
  certified_prime (a:=41) (f:=[(2, 3), (3, 1), (7, 1), (2903521, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p2903521 .nil)))) (by decide +kernel)
private theorem row5520 : Covered 5520 5521 :=
  one (certified_pair (j:=5520) (d:=135) p487791259 p487791529 (by decide +kernel))
private theorem p22853 : Nat.Prime 22853 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (197, 1)]) (.cons p2 (.cons p29 (.cons p197 .nil))) (by decide +kernel)
private theorem p45707 : Nat.Prime 45707 :=
  certified_prime (a:=2) (f:=[(2, 1), (22853, 1)]) (.cons p2 (.cons p22853 .nil)) (by decide +kernel)
private theorem p487967933 : Nat.Prime 487967933 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (157, 1), (45707, 1)]) (.cons p2 (.cons p17 (.cons p157 (.cons p45707 .nil)))) (by decide +kernel)
private theorem p7489 : Nat.Prime 7489 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p32579 : Nat.Prime 32579 :=
  certified_prime (a:=6) (f:=[(2, 1), (7, 1), (13, 1), (179, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p179 .nil)))) (by decide +kernel)
private theorem p487968263 : Nat.Prime 487968263 :=
  certified_prime (a:=5) (f:=[(2, 1), (7489, 1), (32579, 1)]) (.cons p2 (.cons p7489 (.cons p32579 .nil))) (by decide +kernel)
private theorem row5521 : Covered 5521 5522 :=
  one (certified_pair (j:=5521) (d:=165) p487967933 p487968263 (by decide +kernel))
private theorem p488144399 : Nat.Prime 488144399 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (103, 1), (503, 1), (673, 1)]) (.cons p2 (.cons p7 (.cons p103 (.cons p503 (.cons p673 .nil))))) (by decide +kernel)
private theorem p877 : Nat.Prime 877 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p73 .nil))) (by decide +kernel)
private theorem p9387409 : Nat.Prime 9387409 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (223, 1), (877, 1)]) (.cons p2 (.cons p3 (.cons p223 (.cons p877 .nil)))) (by decide +kernel)
private theorem p488145269 : Nat.Prime 488145269 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (9387409, 1)]) (.cons p2 (.cons p13 (.cons p9387409 .nil))) (by decide +kernel)
private theorem row5522 : Covered 5522 5523 :=
  one (certified_pair (j:=5522) (d:=435) p488144399 p488145269 (by decide +kernel))
private theorem p65371 : Nat.Prime 65371 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (2179, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2179 .nil)))) (by decide +kernel)
private theorem p488321371 : Nat.Prime 488321371 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (83, 1), (65371, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p83 (.cons p65371 .nil))))) (by decide +kernel)
private theorem p488321833 : Nat.Prime 488321833 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (23, 1), (223, 1), (3967, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p223 (.cons p3967 .nil))))) (by decide +kernel)
private theorem row5523 : Covered 5523 5524 :=
  one (certified_pair (j:=5523) (d:=231) p488321371 p488321833 (by decide +kernel))
private theorem p2775559 : Nat.Prime 2775559 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (19, 1), (97, 1), (251, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p97 (.cons p251 .nil))))) (by decide +kernel)
private theorem p61062299 : Nat.Prime 61062299 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (2775559, 1)]) (.cons p2 (.cons p11 (.cons p2775559 .nil))) (by decide +kernel)
private theorem p488498393 : Nat.Prime 488498393 :=
  certified_prime (a:=3) (f:=[(2, 3), (61062299, 1)]) (.cons p2 (.cons p61062299 .nil)) (by decide +kernel)
private theorem p47939 : Nat.Prime 47939 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (2179, 1)]) (.cons p2 (.cons p11 (.cons p2179 .nil))) (by decide +kernel)
private theorem p488498411 : Nat.Prime 488498411 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (1019, 1), (47939, 1)]) (.cons p2 (.cons p5 (.cons p1019 (.cons p47939 .nil)))) (by decide +kernel)
private theorem row5524 : Covered 5524 5525 :=
  one (certified_pair (j:=5524) (d:=9) p488498393 p488498411 (by decide +kernel))
private theorem p61717 : Nat.Prime 61717 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (37, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p139 .nil)))) (by decide +kernel)
private theorem p488675207 : Nat.Prime 488675207 :=
  certified_prime (a:=5) (f:=[(2, 1), (37, 1), (107, 1), (61717, 1)]) (.cons p2 (.cons p37 (.cons p107 (.cons p61717 .nil)))) (by decide +kernel)
private theorem p1571 : Nat.Prime 1571 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (157, 1)]) (.cons p2 (.cons p5 (.cons p157 .nil))) (by decide +kernel)
private theorem p488675261 : Nat.Prime 488675261 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (103, 1), (151, 1), (1571, 1)]) (.cons p2 (.cons p5 (.cons p103 (.cons p151 (.cons p1571 .nil))))) (by decide +kernel)
private theorem row5525 : Covered 5525 5526 :=
  one (certified_pair (j:=5525) (d:=27) p488675207 p488675261 (by decide +kernel))
private theorem p6917 : Nat.Prime 6917 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (13, 1), (19, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p19 .nil)))) (by decide +kernel)
private theorem p11779 : Nat.Prime 11779 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p151 .nil)))) (by decide +kernel)
private theorem p488852059 : Nat.Prime 488852059 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (6917, 1), (11779, 1)]) (.cons p2 (.cons p3 (.cons p6917 (.cons p11779 .nil)))) (by decide +kernel)
private theorem p399389 : Nat.Prime 399389 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (29, 1), (313, 1)]) (.cons p2 (.cons p11 (.cons p29 (.cons p313 .nil)))) (by decide +kernel)
private theorem p488852137 : Nat.Prime 488852137 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (17, 1), (399389, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p399389 .nil)))) (by decide +kernel)
private theorem row5526 : Covered 5526 5527 :=
  one (certified_pair (j:=5526) (d:=39) p488852059 p488852137 (by decide +kernel))
private theorem p912367 : Nat.Prime 912367 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (13, 1), (557, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p557 .nil))))) (by decide +kernel)
private theorem p3649469 : Nat.Prime 3649469 :=
  certified_prime (a:=2) (f:=[(2, 2), (912367, 1)]) (.cons p2 (.cons p912367 .nil)) (by decide +kernel)
private theorem p489028847 : Nat.Prime 489028847 :=
  certified_prime (a:=5) (f:=[(2, 1), (67, 1), (3649469, 1)]) (.cons p2 (.cons p67 (.cons p3649469 .nil))) (by decide +kernel)
private theorem p35081 : Nat.Prime 35081 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (877, 1)]) (.cons p2 (.cons p5 (.cons p877 .nil))) (by decide +kernel)
private theorem p489029141 : Nat.Prime 489029141 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (17, 1), (41, 1), (35081, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p41 (.cons p35081 .nil))))) (by decide +kernel)
private theorem row5527 : Covered 5527 5528 :=
  one (certified_pair (j:=5527) (d:=147) p489028847 p489029141 (by decide +kernel))
private theorem p333701 : Nat.Prime 333701 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (47, 1), (71, 1)]) (.cons p2 (.cons p5 (.cons p47 (.cons p71 .nil)))) (by decide +kernel)
private theorem p489205667 : Nat.Prime 489205667 :=
  certified_prime (a:=2) (f:=[(2, 1), (733, 1), (333701, 1)]) (.cons p2 (.cons p733 (.cons p333701 .nil))) (by decide +kernel)
private theorem p489206177 : Nat.Prime 489206177 :=
  certified_prime (a:=3) (f:=[(2, 5), (137, 1), (151, 1), (739, 1)]) (.cons p2 (.cons p137 (.cons p151 (.cons p739 .nil)))) (by decide +kernel)
private theorem row5528 : Covered 5528 5529 :=
  one (certified_pair (j:=5528) (d:=255) p489205667 p489206177 (by decide +kernel))
private theorem p81401 : Nat.Prime 81401 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (11, 1), (37, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p37 .nil)))) (by decide +kernel)
private theorem p489382813 : Nat.Prime 489382813 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (167, 1), (81401, 1)]) (.cons p2 (.cons p3 (.cons p167 (.cons p81401 .nil)))) (by decide +kernel)
private theorem p466079 : Nat.Prime 466079 :=
  certified_prime (a:=11) (f:=[(2, 1), (397, 1), (587, 1)]) (.cons p2 (.cons p397 (.cons p587 .nil))) (by decide +kernel)
private theorem p489382951 : Nat.Prime 489382951 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (7, 1), (466079, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p466079 .nil))))) (by decide +kernel)
private theorem row5529 : Covered 5529 5530 :=
  one (certified_pair (j:=5529) (d:=69) p489382813 p489382951 (by decide +kernel))
private theorem p489559841 : Nat.Prime 489559841 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (7, 1), (11, 1), (79, 1), (503, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p79 (.cons p503 .nil)))))) (by decide +kernel)
private theorem p6011 : Nat.Prime 6011 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (601, 1)]) (.cons p2 (.cons p5 (.cons p601 .nil))) (by decide +kernel)
private theorem p22252723 : Nat.Prime 22252723 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (617, 1), (6011, 1)]) (.cons p2 (.cons p3 (.cons p617 (.cons p6011 .nil)))) (by decide +kernel)
private theorem p489559907 : Nat.Prime 489559907 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (22252723, 1)]) (.cons p2 (.cons p11 (.cons p22252723 .nil))) (by decide +kernel)
private theorem row5530 : Covered 5530 5531 :=
  one (certified_pair (j:=5530) (d:=33) p489559841 p489559907 (by decide +kernel))
private theorem p489736739 : Nat.Prime 489736739 :=
  certified_prime (a:=2) (f:=[(2, 1), (383, 1), (457, 1), (1399, 1)]) (.cons p2 (.cons p383 (.cons p457 (.cons p1399 .nil)))) (by decide +kernel)
private theorem p489737057 : Nat.Prime 489737057 :=
  certified_prime (a:=3) (f:=[(2, 5), (1873, 1), (8171, 1)]) (.cons p2 (.cons p1873 (.cons p8171 .nil))) (by decide +kernel)
private theorem row5531 : Covered 5531 5532 :=
  one (certified_pair (j:=5531) (d:=159) p489736739 p489737057 (by decide +kernel))
private theorem p489913381 : Nat.Prime 489913381 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 3), (5, 1), (11, 1), (67, 1), (1231, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p67 (.cons p1231 .nil)))))) (by decide +kernel)
private theorem p769 : Nat.Prime 769 :=
  certified_prime (a:=11) (f:=[(2, 8), (3, 1)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p1327 : Nat.Prime 1327 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 .nil)))) (by decide +kernel)
private theorem p5309 : Nat.Prime 5309 :=
  certified_prime (a:=2) (f:=[(2, 2), (1327, 1)]) (.cons p2 (.cons p1327 .nil)) (by decide +kernel)
private theorem p81652421 : Nat.Prime 81652421 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (769, 1), (5309, 1)]) (.cons p2 (.cons p5 (.cons p769 (.cons p5309 .nil)))) (by decide +kernel)
private theorem p489914527 : Nat.Prime 489914527 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (81652421, 1)]) (.cons p2 (.cons p3 (.cons p81652421 .nil))) (by decide +kernel)
private theorem row5532 : Covered 5532 5533 :=
  one (certified_pair (j:=5532) (d:=573) p489913381 p489914527 (by decide +kernel))
private theorem p18731 : Nat.Prime 18731 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (1873, 1)]) (.cons p2 (.cons p5 (.cons p1873 .nil))) (by decide +kernel)
private theorem p37463 : Nat.Prime 37463 :=
  certified_prime (a:=5) (f:=[(2, 1), (18731, 1)]) (.cons p2 (.cons p18731 .nil)) (by decide +kernel)
private theorem p490090967 : Nat.Prime 490090967 :=
  certified_prime (a:=5) (f:=[(2, 1), (31, 1), (211, 1), (37463, 1)]) (.cons p2 (.cons p31 (.cons p211 (.cons p37463 .nil)))) (by decide +kernel)
private theorem p399097 : Nat.Prime 399097 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (23, 1), (241, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p241 .nil)))) (by decide +kernel)
private theorem p490091117 : Nat.Prime 490091117 :=
  certified_prime (a:=2) (f:=[(2, 2), (307, 1), (399097, 1)]) (.cons p2 (.cons p307 (.cons p399097 .nil))) (by decide +kernel)
private theorem row5533 : Covered 5533 5534 :=
  one (certified_pair (j:=5533) (d:=75) p490090967 p490091117 (by decide +kernel))
private theorem p6128351 : Nat.Prime 6128351 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 2), (23, 1), (73, 2)]) (.cons p2 (.cons p5 (.cons p23 (.cons p73 .nil)))) (by decide +kernel)
private theorem p490268081 : Nat.Prime 490268081 :=
  certified_prime (a:=11) (f:=[(2, 4), (5, 1), (6128351, 1)]) (.cons p2 (.cons p5 (.cons p6128351 .nil))) (by decide +kernel)
private theorem p2153 : Nat.Prime 2153 :=
  certified_prime (a:=3) (f:=[(2, 3), (269, 1)]) (.cons p2 (.cons p269 .nil)) (by decide +kernel)
private theorem p2777 : Nat.Prime 2777 :=
  certified_prime (a:=3) (f:=[(2, 3), (347, 1)]) (.cons p2 (.cons p347 .nil)) (by decide +kernel)
private theorem p490268243 : Nat.Prime 490268243 :=
  certified_prime (a:=2) (f:=[(2, 1), (41, 1), (2153, 1), (2777, 1)]) (.cons p2 (.cons p41 (.cons p2153 (.cons p2777 .nil)))) (by decide +kernel)
private theorem row5534 : Covered 5534 5535 :=
  one (certified_pair (j:=5534) (d:=81) p490268081 p490268243 (by decide +kernel))
private theorem p5399 : Nat.Prime 5399 :=
  certified_prime (a:=7) (f:=[(2, 1), (2699, 1)]) (.cons p2 (.cons p2699 .nil)) (by decide +kernel)
private theorem p490445161 : Nat.Prime 490445161 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (757, 1), (5399, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p757 (.cons p5399 .nil))))) (by decide +kernel)
private theorem p3323 : Nat.Prime 3323 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (151, 1)]) (.cons p2 (.cons p11 (.cons p151 .nil))) (by decide +kernel)
private theorem p46523 : Nat.Prime 46523 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (3323, 1)]) (.cons p2 (.cons p7 (.cons p3323 .nil))) (by decide +kernel)
private theorem p490445467 : Nat.Prime 490445467 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (251, 1), (46523, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p251 (.cons p46523 .nil))))) (by decide +kernel)
private theorem row5535 : Covered 5535 5536 :=
  one (certified_pair (j:=5535) (d:=153) p490445161 p490445467 (by decide +kernel))
private theorem p22301011 : Nat.Prime 22301011 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 2), (5, 1), (37, 2), (181, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 (.cons p181 .nil))))) (by decide +kernel)
private theorem p490622243 : Nat.Prime 490622243 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (22301011, 1)]) (.cons p2 (.cons p11 (.cons p22301011 .nil))) (by decide +kernel)
private theorem p666607 : Nat.Prime 666607 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (241, 1), (461, 1)]) (.cons p2 (.cons p3 (.cons p241 (.cons p461 .nil)))) (by decide +kernel)
private theorem p490622753 : Nat.Prime 490622753 :=
  certified_prime (a:=3) (f:=[(2, 5), (23, 1), (666607, 1)]) (.cons p2 (.cons p23 (.cons p666607 .nil))) (by decide +kernel)
private theorem row5536 : Covered 5536 5537 :=
  one (certified_pair (j:=5536) (d:=255) p490622243 p490622753 (by decide +kernel))
private theorem p604433 : Nat.Prime 604433 :=
  certified_prime (a:=3) (f:=[(2, 4), (37, 1), (1021, 1)]) (.cons p2 (.cons p37 (.cons p1021 .nil))) (by decide +kernel)
private theorem p490799597 : Nat.Prime 490799597 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (29, 1), (604433, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p604433 .nil)))) (by decide +kernel)
private theorem p490799831 : Nat.Prime 490799831 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (19, 1), (151, 1), (17107, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p151 (.cons p17107 .nil))))) (by decide +kernel)
private theorem row5537 : Covered 5537 5538 :=
  one (certified_pair (j:=5537) (d:=117) p490799597 p490799831 (by decide +kernel))
private theorem p1995841 : Nat.Prime 1995841 :=
  certified_prime (a:=37) (f:=[(2, 6), (3, 4), (5, 1), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 .nil))))) (by decide +kernel)
private theorem p490976887 : Nat.Prime 490976887 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (41, 1), (1995841, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p1995841 .nil)))) (by decide +kernel)
private theorem p2713 : Nat.Prime 2713 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p113 .nil))) (by decide +kernel)
private theorem p490977037 : Nat.Prime 490977037 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (11, 1), (457, 1), (2713, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p457 (.cons p2713 .nil))))) (by decide +kernel)
private theorem row5538 : Covered 5538 5539 :=
  one (certified_pair (j:=5538) (d:=75) p490976887 p490977037 (by decide +kernel))
private theorem p72271 : Nat.Prime 72271 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (11, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p73 .nil))))) (by decide +kernel)
private theorem p491153717 : Nat.Prime 491153717 :=
  certified_prime (a:=2) (f:=[(2, 2), (1699, 1), (72271, 1)]) (.cons p2 (.cons p1699 (.cons p72271 .nil))) (by decide +kernel)
private theorem p10099 : Nat.Prime 10099 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (11, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 .nil)))) (by decide +kernel)
private theorem p24317 : Nat.Prime 24317 :=
  certified_prime (a:=2) (f:=[(2, 2), (6079, 1)]) (.cons p2 (.cons p6079 .nil)) (by decide +kernel)
private theorem p491154767 : Nat.Prime 491154767 :=
  certified_prime (a:=5) (f:=[(2, 1), (10099, 1), (24317, 1)]) (.cons p2 (.cons p10099 (.cons p24317 .nil))) (by decide +kernel)
private theorem row5539 : Covered 5539 5540 :=
  one (certified_pair (j:=5539) (d:=525) p491153717 p491154767 (by decide +kernel))
private theorem p3221 : Nat.Prime 3221 :=
  certified_prime (a:=10) (f:=[(2, 2), (5, 1), (7, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p23 .nil)))) (by decide +kernel)
private theorem p491331341 : Nat.Prime 491331341 :=
  certified_prime (a:=11) (f:=[(2, 2), (5, 1), (29, 1), (263, 1), (3221, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p263 (.cons p3221 .nil))))) (by decide +kernel)
private theorem p742193 : Nat.Prime 742193 :=
  certified_prime (a:=3) (f:=[(2, 4), (11, 1), (4217, 1)]) (.cons p2 (.cons p11 (.cons p4217 .nil))) (by decide +kernel)
private theorem p491331767 : Nat.Prime 491331767 :=
  certified_prime (a:=5) (f:=[(2, 1), (331, 1), (742193, 1)]) (.cons p2 (.cons p331 (.cons p742193 .nil))) (by decide +kernel)
private theorem row5540 : Covered 5540 5541 :=
  one (certified_pair (j:=5540) (d:=213) p491331341 p491331767 (by decide +kernel))
private theorem p3359 : Nat.Prime 3359 :=
  certified_prime (a:=11) (f:=[(2, 1), (23, 1), (73, 1)]) (.cons p2 (.cons p23 (.cons p73 .nil))) (by decide +kernel)
private theorem p6719 : Nat.Prime 6719 :=
  certified_prime (a:=11) (f:=[(2, 1), (3359, 1)]) (.cons p2 (.cons p3359 .nil)) (by decide +kernel)
private theorem p491508289 : Nat.Prime 491508289 :=
  certified_prime (a:=11) (f:=[(2, 6), (3, 2), (127, 1), (6719, 1)]) (.cons p2 (.cons p3 (.cons p127 (.cons p6719 .nil)))) (by decide +kernel)
private theorem p327673 : Nat.Prime 327673 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (37, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p41 .nil)))) (by decide +kernel)
private theorem p81918251 : Nat.Prime 81918251 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 3), (327673, 1)]) (.cons p2 (.cons p5 (.cons p327673 .nil))) (by decide +kernel)
private theorem p491509507 : Nat.Prime 491509507 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (81918251, 1)]) (.cons p2 (.cons p3 (.cons p81918251 .nil))) (by decide +kernel)
private theorem row5541 : Covered 5541 5542 :=
  one (certified_pair (j:=5541) (d:=609) p491508289 p491509507 (by decide +kernel))
private theorem p9833717 : Nat.Prime 9833717 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (47, 1), (2753, 1)]) (.cons p2 (.cons p19 (.cons p47 (.cons p2753 .nil)))) (by decide +kernel)
private theorem p491685851 : Nat.Prime 491685851 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (9833717, 1)]) (.cons p2 (.cons p5 (.cons p9833717 .nil))) (by decide +kernel)
private theorem p1889 : Nat.Prime 1889 :=
  certified_prime (a:=3) (f:=[(2, 5), (59, 1)]) (.cons p2 (.cons p59 .nil)) (by decide +kernel)
private theorem p185123 : Nat.Prime 185123 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (1889, 1)]) (.cons p2 (.cons p7 (.cons p1889 .nil))) (by decide +kernel)
private theorem p61460837 : Nat.Prime 61460837 :=
  certified_prime (a:=2) (f:=[(2, 2), (83, 1), (185123, 1)]) (.cons p2 (.cons p83 (.cons p185123 .nil))) (by decide +kernel)
private theorem p491686697 : Nat.Prime 491686697 :=
  certified_prime (a:=3) (f:=[(2, 3), (61460837, 1)]) (.cons p2 (.cons p61460837 .nil)) (by decide +kernel)
private theorem row5542 : Covered 5542 5543 :=
  one (certified_pair (j:=5542) (d:=423) p491685851 p491686697 (by decide +kernel))
private theorem p11069 : Nat.Prime 11069 :=
  certified_prime (a:=2) (f:=[(2, 2), (2767, 1)]) (.cons p2 (.cons p2767 .nil)) (by decide +kernel)
private theorem p1527523 : Nat.Prime 1527523 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 1), (11069, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p11069 .nil)))) (by decide +kernel)
private theorem p491862407 : Nat.Prime 491862407 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (23, 1), (1527523, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p1527523 .nil)))) (by decide +kernel)
private theorem p83423 : Nat.Prime 83423 :=
  certified_prime (a:=5) (f:=[(2, 1), (53, 1), (787, 1)]) (.cons p2 (.cons p53 (.cons p787 .nil))) (by decide +kernel)
private theorem p166847 : Nat.Prime 166847 :=
  certified_prime (a:=5) (f:=[(2, 1), (83423, 1)]) (.cons p2 (.cons p83423 .nil)) (by decide +kernel)
private theorem p491864957 : Nat.Prime 491864957 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (67, 1), (166847, 1)]) (.cons p2 (.cons p11 (.cons p67 (.cons p166847 .nil)))) (by decide +kernel)
private theorem row5543 : Covered 5543 5544 :=
  one (certified_pair (j:=5543) (d:=1275) p491862407 p491864957 (by decide +kernel))
private theorem p1931 : Nat.Prime 1931 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (193, 1)]) (.cons p2 (.cons p5 (.cons p193 .nil))) (by decide +kernel)
private theorem p3863 : Nat.Prime 3863 :=
  certified_prime (a:=5) (f:=[(2, 1), (1931, 1)]) (.cons p2 (.cons p1931 .nil)) (by decide +kernel)
private theorem p7727 : Nat.Prime 7727 :=
  certified_prime (a:=5) (f:=[(2, 1), (3863, 1)]) (.cons p2 (.cons p3863 .nil)) (by decide +kernel)
private theorem p10613 : Nat.Prime 10613 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (379, 1)]) (.cons p2 (.cons p7 (.cons p379 .nil))) (by decide +kernel)
private theorem p492039907 : Nat.Prime 492039907 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7727, 1), (10613, 1)]) (.cons p2 (.cons p3 (.cons p7727 (.cons p10613 .nil)))) (by decide +kernel)
private theorem p64879 : Nat.Prime 64879 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (11, 1), (983, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p983 .nil)))) (by decide +kernel)
private theorem p492042337 : Nat.Prime 492042337 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (79, 1), (64879, 1)]) (.cons p2 (.cons p3 (.cons p79 (.cons p64879 .nil)))) (by decide +kernel)
private theorem row5544 : Covered 5544 5545 :=
  one (certified_pair (j:=5544) (d:=1215) p492039907 p492042337 (by decide +kernel))
private theorem p55807 : Nat.Prime 55807 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (71, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p71 (.cons p131 .nil)))) (by decide +kernel)
private theorem p1004527 : Nat.Prime 1004527 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (55807, 1)]) (.cons p2 (.cons p3 (.cons p55807 .nil))) (by decide +kernel)
private theorem p492218231 : Nat.Prime 492218231 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 2), (1004527, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p1004527 .nil)))) (by decide +kernel)
private theorem p52453 : Nat.Prime 52453 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (31, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p47 .nil)))) (by decide +kernel)
private theorem p123054739 : Nat.Prime 123054739 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (17, 1), (23, 1), (52453, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p23 (.cons p52453 .nil))))) (by decide +kernel)
private theorem p492218957 : Nat.Prime 492218957 :=
  certified_prime (a:=2) (f:=[(2, 2), (123054739, 1)]) (.cons p2 (.cons p123054739 .nil)) (by decide +kernel)
private theorem row5545 : Covered 5545 5546 :=
  one (certified_pair (j:=5545) (d:=363) p492218231 p492218957 (by decide +kernel))
private theorem p492396059 : Nat.Prime 492396059 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (11, 1), (17, 1), (19, 2), (521, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p17 (.cons p19 (.cons p521 .nil)))))) (by decide +kernel)
private theorem p14753 : Nat.Prime 14753 :=
  certified_prime (a:=3) (f:=[(2, 5), (461, 1)]) (.cons p2 (.cons p461 .nil)) (by decide +kernel)
private theorem p61549517 : Nat.Prime 61549517 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (149, 1), (14753, 1)]) (.cons p2 (.cons p7 (.cons p149 (.cons p14753 .nil)))) (by decide +kernel)
private theorem p492396137 : Nat.Prime 492396137 :=
  certified_prime (a:=3) (f:=[(2, 3), (61549517, 1)]) (.cons p2 (.cons p61549517 .nil)) (by decide +kernel)
private theorem row5546 : Covered 5546 5547 :=
  one (certified_pair (j:=5546) (d:=39) p492396059 p492396137 (by decide +kernel))
private theorem p49277 : Nat.Prime 49277 :=
  certified_prime (a:=2) (f:=[(2, 2), (97, 1), (127, 1)]) (.cons p2 (.cons p97 (.cons p127 .nil))) (by decide +kernel)
private theorem p689879 : Nat.Prime 689879 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (49277, 1)]) (.cons p2 (.cons p7 (.cons p49277 .nil))) (by decide +kernel)
private theorem p492573607 : Nat.Prime 492573607 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (17, 1), (689879, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p689879 .nil))))) (by decide +kernel)
private theorem p8209561 : Nat.Prime 8209561 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 1), (5, 1), (37, 1), (43, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 (.cons p43 .nil))))) (by decide +kernel)
private theorem p492573661 : Nat.Prime 492573661 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (8209561, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p8209561 .nil)))) (by decide +kernel)
private theorem row5547 : Covered 5547 5548 :=
  one (certified_pair (j:=5547) (d:=27) p492573607 p492573661 (by decide +kernel))
private theorem p35267 : Nat.Prime 35267 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (11, 1), (229, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p229 .nil)))) (by decide +kernel)
private theorem p246375263 : Nat.Prime 246375263 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (499, 1), (35267, 1)]) (.cons p2 (.cons p7 (.cons p499 (.cons p35267 .nil)))) (by decide +kernel)
private theorem p492750527 : Nat.Prime 492750527 :=
  certified_prime (a:=5) (f:=[(2, 1), (246375263, 1)]) (.cons p2 (.cons p246375263 .nil)) (by decide +kernel)
private theorem p5843 : Nat.Prime 5843 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (127, 1)]) (.cons p2 (.cons p23 (.cons p127 .nil))) (by decide +kernel)
private theorem p492751877 : Nat.Prime 492751877 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (727, 1), (5843, 1)]) (.cons p2 (.cons p29 (.cons p727 (.cons p5843 .nil)))) (by decide +kernel)
private theorem row5548 : Covered 5548 5549 :=
  one (certified_pair (j:=5548) (d:=675) p492750527 p492751877 (by decide +kernel))
private theorem p11393 : Nat.Prime 11393 :=
  certified_prime (a:=3) (f:=[(2, 7), (89, 1)]) (.cons p2 (.cons p89 .nil)) (by decide +kernel)
private theorem p22787 : Nat.Prime 22787 :=
  certified_prime (a:=2) (f:=[(2, 1), (11393, 1)]) (.cons p2 (.cons p11393 .nil)) (by decide +kernel)
private theorem p2369849 : Nat.Prime 2369849 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (22787, 1)]) (.cons p2 (.cons p13 (.cons p22787 .nil))) (by decide +kernel)
private theorem p4739699 : Nat.Prime 4739699 :=
  certified_prime (a:=2) (f:=[(2, 1), (2369849, 1)]) (.cons p2 (.cons p2369849 .nil)) (by decide +kernel)
private theorem p492928697 : Nat.Prime 492928697 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (4739699, 1)]) (.cons p2 (.cons p13 (.cons p4739699 .nil))) (by decide +kernel)
private theorem p2381 : Nat.Prime 2381 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p6089 : Nat.Prime 6089 :=
  certified_prime (a:=3) (f:=[(2, 3), (761, 1)]) (.cons p2 (.cons p761 .nil)) (by decide +kernel)
private theorem p492928907 : Nat.Prime 492928907 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (2381, 1), (6089, 1)]) (.cons p2 (.cons p17 (.cons p2381 (.cons p6089 .nil)))) (by decide +kernel)
private theorem row5549 : Covered 5549 5550 :=
  one (certified_pair (j:=5549) (d:=105) p492928697 p492928907 (by decide +kernel))
private theorem p2297 : Nat.Prime 2297 :=
  certified_prime (a:=5) (f:=[(2, 3), (7, 1), (41, 1)]) (.cons p2 (.cons p7 (.cons p41 .nil))) (by decide +kernel)
private theorem p493106179 : Nat.Prime 493106179 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (37, 1), (967, 1), (2297, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p967 (.cons p2297 .nil))))) (by decide +kernel)
private theorem p493106689 : Nat.Prime 493106689 :=
  certified_prime (a:=17) (f:=[(2, 9), (3, 2), (113, 1), (947, 1)]) (.cons p2 (.cons p3 (.cons p113 (.cons p947 .nil)))) (by decide +kernel)
private theorem row5550 : Covered 5550 5551 :=
  one (certified_pair (j:=5550) (d:=255) p493106179 p493106689 (by decide +kernel))
private theorem p2089 : Nat.Prime 2089 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p3191 : Nat.Prime 3191 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (11, 1), (29, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p29 .nil)))) (by decide +kernel)
private theorem p493283927 : Nat.Prime 493283927 :=
  certified_prime (a:=5) (f:=[(2, 1), (37, 1), (2089, 1), (3191, 1)]) (.cons p2 (.cons p37 (.cons p2089 (.cons p3191 .nil)))) (by decide +kernel)
private theorem p1868501 : Nat.Prime 1868501 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 3), (37, 1), (101, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p101 .nil)))) (by decide +kernel)
private theorem p123321067 : Nat.Prime 123321067 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (1868501, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p1868501 .nil)))) (by decide +kernel)
private theorem p493284269 : Nat.Prime 493284269 :=
  certified_prime (a:=2) (f:=[(2, 2), (123321067, 1)]) (.cons p2 (.cons p123321067 .nil)) (by decide +kernel)
private theorem row5551 : Covered 5551 5552 :=
  one (certified_pair (j:=5551) (d:=171) p493283927 p493284269 (by decide +kernel))
private theorem p130201 : Nat.Prime 130201 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 2), (7, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p31 .nil))))) (by decide +kernel)
private theorem p493461791 : Nat.Prime 493461791 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (379, 1), (130201, 1)]) (.cons p2 (.cons p5 (.cons p379 (.cons p130201 .nil)))) (by decide +kernel)
private theorem p493461797 : Nat.Prime 493461797 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 2), (383, 2)]) (.cons p2 (.cons p29 (.cons p383 .nil))) (by decide +kernel)
private theorem row5552 : Covered 5552 5553 :=
  one (certified_pair (j:=5552) (d:=3) p493461791 p493461797 (by decide +kernel))
private theorem p335809 : Nat.Prime 335809 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 2), (11, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p53 .nil)))) (by decide +kernel)
private theorem p493639231 : Nat.Prime 493639231 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 1), (5, 1), (7, 2), (335809, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p335809 .nil))))) (by decide +kernel)
private theorem p859 : Nat.Prime 859 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p493639813 : Nat.Prime 493639813 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (17, 1), (313, 1), (859, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p313 (.cons p859 .nil))))) (by decide +kernel)
private theorem row5553 : Covered 5553 5554 :=
  one (certified_pair (j:=5553) (d:=291) p493639231 p493639813 (by decide +kernel))
private theorem p7715891 : Nat.Prime 7715891 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (7, 1), (13, 1), (61, 1), (139, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p61 (.cons p139 .nil)))))) (by decide +kernel)
private theorem p61727129 : Nat.Prime 61727129 :=
  certified_prime (a:=3) (f:=[(2, 3), (7715891, 1)]) (.cons p2 (.cons p7715891 .nil)) (by decide +kernel)
private theorem p493817033 : Nat.Prime 493817033 :=
  certified_prime (a:=3) (f:=[(2, 3), (61727129, 1)]) (.cons p2 (.cons p61727129 .nil)) (by decide +kernel)
private theorem p70849 : Nat.Prime 70849 :=
  certified_prime (a:=17) (f:=[(2, 6), (3, 3), (41, 1)]) (.cons p2 (.cons p3 (.cons p41 .nil))) (by decide +kernel)
private theorem p493817531 : Nat.Prime 493817531 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (17, 1), (41, 1), (70849, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p41 (.cons p70849 .nil))))) (by decide +kernel)
private theorem row5554 : Covered 5554 5555 :=
  one (certified_pair (j:=5554) (d:=249) p493817033 p493817531 (by decide +kernel))
private theorem p464281 : Nat.Prime 464281 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (53, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p53 (.cons p73 .nil))))) (by decide +kernel)
private theorem p35285357 : Nat.Prime 35285357 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (464281, 1)]) (.cons p2 (.cons p19 (.cons p464281 .nil))) (by decide +kernel)
private theorem p493994999 : Nat.Prime 493994999 :=
  certified_prime (a:=11) (f:=[(2, 1), (7, 1), (35285357, 1)]) (.cons p2 (.cons p7 (.cons p35285357 .nil))) (by decide +kernel)
private theorem p901451 : Nat.Prime 901451 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (11, 2), (149, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p149 .nil)))) (by decide +kernel)
private theorem p493995149 : Nat.Prime 493995149 :=
  certified_prime (a:=2) (f:=[(2, 2), (137, 1), (901451, 1)]) (.cons p2 (.cons p137 (.cons p901451 .nil))) (by decide +kernel)
private theorem row5555 : Covered 5555 5556 :=
  one (certified_pair (j:=5555) (d:=75) p493994999 p493995149 (by decide +kernel))
private theorem p340339 : Nat.Prime 340339 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (131, 1), (433, 1)]) (.cons p2 (.cons p3 (.cons p131 (.cons p433 .nil)))) (by decide +kernel)
private theorem p494172229 : Nat.Prime 494172229 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 2), (340339, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p340339 .nil)))) (by decide +kernel)
private theorem p75011 : Nat.Prime 75011 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (13, 1), (577, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p577 .nil)))) (by decide +kernel)
private theorem p450067 : Nat.Prime 450067 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (75011, 1)]) (.cons p2 (.cons p3 (.cons p75011 .nil))) (by decide +kernel)
private theorem p494173567 : Nat.Prime 494173567 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (61, 1), (450067, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p450067 .nil)))) (by decide +kernel)
private theorem row5556 : Covered 5556 5557 :=
  one (certified_pair (j:=5556) (d:=669) p494172229 p494173567 (by decide +kernel))
private theorem p4567 : Nat.Prime 4567 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (761, 1)]) (.cons p2 (.cons p3 (.cons p761 .nil))) (by decide +kernel)
private theorem p27061 : Nat.Prime 27061 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (11, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p41 .nil))))) (by decide +kernel)
private theorem p494350349 : Nat.Prime 494350349 :=
  certified_prime (a:=2) (f:=[(2, 2), (4567, 1), (27061, 1)]) (.cons p2 (.cons p4567 (.cons p27061 .nil))) (by decide +kernel)
private theorem p494351159 : Nat.Prime 494351159 :=
  certified_prime (a:=11) (f:=[(2, 1), (7, 1), (19, 1), (563, 1), (3301, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p563 (.cons p3301 .nil))))) (by decide +kernel)
private theorem row5557 : Covered 5557 5558 :=
  one (certified_pair (j:=5557) (d:=405) p494350349 p494351159 (by decide +kernel))
private theorem p10302679 : Nat.Prime 10302679 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (103, 1), (5557, 1)]) (.cons p2 (.cons p3 (.cons p103 (.cons p5557 .nil)))) (by decide +kernel)
private theorem p123632149 : Nat.Prime 123632149 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (10302679, 1)]) (.cons p2 (.cons p3 (.cons p10302679 .nil))) (by decide +kernel)
private theorem p494528597 : Nat.Prime 494528597 :=
  certified_prime (a:=2) (f:=[(2, 2), (123632149, 1)]) (.cons p2 (.cons p123632149 .nil)) (by decide +kernel)
private theorem p1693 : Nat.Prime 1693 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p146051 : Nat.Prime 146051 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 2), (23, 1), (127, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p127 .nil)))) (by decide +kernel)
private theorem p494528687 : Nat.Prime 494528687 :=
  certified_prime (a:=5) (f:=[(2, 1), (1693, 1), (146051, 1)]) (.cons p2 (.cons p1693 (.cons p146051 .nil))) (by decide +kernel)
private theorem row5558 : Covered 5558 5559 :=
  one (certified_pair (j:=5558) (d:=45) p494528597 p494528687 (by decide +kernel))
private theorem p494706403 : Nat.Prime 494706403 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (23, 1), (97, 2), (127, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p97 (.cons p127 .nil))))) (by decide +kernel)
private theorem p1030639 : Nat.Prime 1030639 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (7, 1), (53, 1), (463, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p53 (.cons p463 .nil))))) (by decide +kernel)
private theorem p494706721 : Nat.Prime 494706721 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (5, 1), (1030639, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1030639 .nil)))) (by decide +kernel)
private theorem row5559 : Covered 5559 5560 :=
  one (certified_pair (j:=5559) (d:=159) p494706403 p494706721 (by decide +kernel))
private theorem p3121 : Nat.Prime 3121 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p79283 : Nat.Prime 79283 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (809, 1)]) (.cons p2 (.cons p7 (.cons p809 .nil))) (by decide +kernel)
private theorem p494884487 : Nat.Prime 494884487 :=
  certified_prime (a:=5) (f:=[(2, 1), (3121, 1), (79283, 1)]) (.cons p2 (.cons p3121 (.cons p79283 .nil))) (by decide +kernel)
private theorem p13037 : Nat.Prime 13037 :=
  certified_prime (a:=2) (f:=[(2, 2), (3259, 1)]) (.cons p2 (.cons p3259 .nil)) (by decide +kernel)
private theorem p24744227 : Nat.Prime 24744227 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (73, 1), (13037, 1)]) (.cons p2 (.cons p13 (.cons p73 (.cons p13037 .nil)))) (by decide +kernel)
private theorem p494884541 : Nat.Prime 494884541 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (24744227, 1)]) (.cons p2 (.cons p5 (.cons p24744227 .nil))) (by decide +kernel)
private theorem row5560 : Covered 5560 5561 :=
  one (certified_pair (j:=5560) (d:=27) p494884487 p494884541 (by decide +kernel))
private theorem p1483 : Nat.Prime 1483 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 .nil)))) (by decide +kernel)
private theorem p379649 : Nat.Prime 379649 :=
  certified_prime (a:=3) (f:=[(2, 8), (1483, 1)]) (.cons p2 (.cons p1483 .nil)) (by decide +kernel)
private theorem p495062297 : Nat.Prime 495062297 :=
  certified_prime (a:=3) (f:=[(2, 3), (163, 1), (379649, 1)]) (.cons p2 (.cons p163 (.cons p379649 .nil))) (by decide +kernel)
private theorem p495062699 : Nat.Prime 495062699 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (43, 1), (257, 1), (1723, 1)]) (.cons p2 (.cons p13 (.cons p43 (.cons p257 (.cons p1723 .nil))))) (by decide +kernel)
private theorem row5561 : Covered 5561 5562 :=
  one (certified_pair (j:=5561) (d:=201) p495062297 p495062699 (by decide +kernel))
private theorem p23773 : Nat.Prime 23773 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (283, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p283 .nil)))) (by decide +kernel)
private theorem p495239137 : Nat.Prime 495239137 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (7, 1), (31, 1), (23773, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 (.cons p23773 .nil))))) (by decide +kernel)
private theorem p495241891 : Nat.Prime 495241891 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (13, 1), (67, 1), (1723, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p13 (.cons p67 (.cons p1723 .nil))))))) (by decide +kernel)
private theorem row5562 : Covered 5562 5563 :=
  one (certified_pair (j:=5562) (d:=1377) p495239137 p495241891 (by decide +kernel))
private theorem p123854593 : Nat.Prime 123854593 :=
  certified_prime (a:=5) (f:=[(2, 8), (3, 1), (29, 1), (67, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p67 (.cons p83 .nil))))) (by decide +kernel)
private theorem p495418373 : Nat.Prime 495418373 :=
  certified_prime (a:=2) (f:=[(2, 2), (123854593, 1)]) (.cons p2 (.cons p123854593 .nil)) (by decide +kernel)
private theorem p495418751 : Nat.Prime 495418751 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 5), (31, 1), (2557, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p2557 .nil)))) (by decide +kernel)
private theorem row5563 : Covered 5563 5564 :=
  one (certified_pair (j:=5563) (d:=189) p495418373 p495418751 (by decide +kernel))
private theorem p3067 : Nat.Prime 3067 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p73 .nil)))) (by decide +kernel)
private theorem p495596531 : Nat.Prime 495596531 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (13, 1), (113, 1), (3067, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p13 (.cons p113 (.cons p3067 .nil)))))) (by decide +kernel)
private theorem p495596753 : Nat.Prime 495596753 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (31, 1), (349, 1), (409, 1)]) (.cons p2 (.cons p7 (.cons p31 (.cons p349 (.cons p409 .nil))))) (by decide +kernel)
private theorem row5564 : Covered 5564 5565 :=
  one (certified_pair (j:=5564) (d:=111) p495596531 p495596753 (by decide +kernel))
private theorem p612067 : Nat.Prime 612067 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (13, 1), (19, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p19 (.cons p59 .nil)))))) (by decide +kernel)
private theorem p495774271 : Nat.Prime 495774271 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (5, 1), (612067, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p612067 .nil)))) (by decide +kernel)
private theorem p341443 : Nat.Prime 341443 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (6323, 1)]) (.cons p2 (.cons p3 (.cons p6323 .nil))) (by decide +kernel)
private theorem p495775237 : Nat.Prime 495775237 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 2), (341443, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p341443 .nil)))) (by decide +kernel)
private theorem row5565 : Covered 5565 5566 :=
  one (certified_pair (j:=5565) (d:=483) p495774271 p495775237 (by decide +kernel))
private theorem p495952829 : Nat.Prime 495952829 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (103, 1), (383, 1), (449, 1)]) (.cons p2 (.cons p7 (.cons p103 (.cons p383 (.cons p449 .nil))))) (by decide +kernel)
private theorem p290711 : Nat.Prime 290711 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (4153, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p4153 .nil)))) (by decide +kernel)
private theorem p495952967 : Nat.Prime 495952967 :=
  certified_prime (a:=5) (f:=[(2, 1), (853, 1), (290711, 1)]) (.cons p2 (.cons p853 (.cons p290711 .nil))) (by decide +kernel)
private theorem row5566 : Covered 5566 5567 :=
  one (certified_pair (j:=5566) (d:=69) p495952829 p495952967 (by decide +kernel))
private theorem p7752047 : Nat.Prime 7752047 :=
  certified_prime (a:=5) (f:=[(2, 1), (31, 1), (97, 1), (1289, 1)]) (.cons p2 (.cons p31 (.cons p97 (.cons p1289 .nil)))) (by decide +kernel)
private theorem p62016377 : Nat.Prime 62016377 :=
  certified_prime (a:=3) (f:=[(2, 3), (7752047, 1)]) (.cons p2 (.cons p7752047 .nil)) (by decide +kernel)
private theorem p496131017 : Nat.Prime 496131017 :=
  certified_prime (a:=3) (f:=[(2, 3), (62016377, 1)]) (.cons p2 (.cons p62016377 .nil)) (by decide +kernel)
private theorem p496131131 : Nat.Prime 496131131 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (29, 2), (31, 1), (173, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p29 (.cons p31 (.cons p173 .nil)))))) (by decide +kernel)
private theorem row5567 : Covered 5567 5568 :=
  one (certified_pair (j:=5567) (d:=57) p496131017 p496131131 (by decide +kernel))
private theorem p8271817 : Nat.Prime 8271817 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (7, 1), (53, 1), (929, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p53 (.cons p929 .nil))))) (by decide +kernel)
private theorem p82718171 : Nat.Prime 82718171 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (8271817, 1)]) (.cons p2 (.cons p5 (.cons p8271817 .nil))) (by decide +kernel)
private theorem p496309027 : Nat.Prime 496309027 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (82718171, 1)]) (.cons p2 (.cons p3 (.cons p82718171 .nil))) (by decide +kernel)
private theorem p8929 : Nat.Prime 8929 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 2), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p496309537 : Nat.Prime 496309537 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 2), (193, 1), (8929, 1)]) (.cons p2 (.cons p3 (.cons p193 (.cons p8929 .nil)))) (by decide +kernel)
private theorem row5568 : Covered 5568 5569 :=
  one (certified_pair (j:=5568) (d:=255) p496309027 p496309537 (by decide +kernel))
private theorem p17581 : Nat.Prime 17581 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (293, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p293 .nil)))) (by decide +kernel)
private theorem p496487441 : Nat.Prime 496487441 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (353, 1), (17581, 1)]) (.cons p2 (.cons p5 (.cons p353 (.cons p17581 .nil)))) (by decide +kernel)
private theorem p496487603 : Nat.Prime 496487603 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (47, 1), (541, 1), (751, 1)]) (.cons p2 (.cons p13 (.cons p47 (.cons p541 (.cons p751 .nil))))) (by decide +kernel)
private theorem row5569 : Covered 5569 5570 :=
  one (certified_pair (j:=5569) (d:=81) p496487441 p496487603 (by decide +kernel))
private theorem p496665569 : Nat.Prime 496665569 :=
  certified_prime (a:=6) (f:=[(2, 5), (7, 2), (89, 1), (3559, 1)]) (.cons p2 (.cons p7 (.cons p89 (.cons p3559 .nil)))) (by decide +kernel)
private theorem p61667 : Nat.Prime 61667 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (2803, 1)]) (.cons p2 (.cons p11 (.cons p2803 .nil))) (by decide +kernel)
private theorem p496666019 : Nat.Prime 496666019 :=
  certified_prime (a:=2) (f:=[(2, 1), (4027, 1), (61667, 1)]) (.cons p2 (.cons p4027 (.cons p61667 .nil))) (by decide +kernel)
private theorem row5570 : Covered 5570 5571 :=
  one (certified_pair (j:=5570) (d:=225) p496665569 p496666019 (by decide +kernel))
private theorem p496844077 : Nat.Prime 496844077 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (149, 1), (269, 1), (1033, 1)]) (.cons p2 (.cons p3 (.cons p149 (.cons p269 (.cons p1033 .nil))))) (by decide +kernel)
private theorem p496844119 : Nat.Prime 496844119 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 6), (433, 1), (787, 1)]) (.cons p2 (.cons p3 (.cons p433 (.cons p787 .nil)))) (by decide +kernel)
private theorem row5571 : Covered 5571 5572 :=
  one (certified_pair (j:=5571) (d:=21) p496844077 p496844119 (by decide +kernel))
private theorem p81001 : Nat.Prime 81001 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 4), (5, 3)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p497022137 : Nat.Prime 497022137 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (59, 1), (81001, 1)]) (.cons p2 (.cons p13 (.cons p59 (.cons p81001 .nil)))) (by decide +kernel)
private theorem p35527 : Nat.Prime 35527 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (31, 1), (191, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p191 .nil)))) (by decide +kernel)
private theorem p497022731 : Nat.Prime 497022731 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (1399, 1), (35527, 1)]) (.cons p2 (.cons p5 (.cons p1399 (.cons p35527 .nil)))) (by decide +kernel)
private theorem row5572 : Covered 5572 5573 :=
  one (certified_pair (j:=5572) (d:=297) p497022137 p497022731 (by decide +kernel))
private theorem p2909 : Nat.Prime 2909 :=
  certified_prime (a:=2) (f:=[(2, 2), (727, 1)]) (.cons p2 (.cons p727 .nil)) (by decide +kernel)
private theorem p497200463 : Nat.Prime 497200463 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (17, 1), (457, 1), (2909, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p457 (.cons p2909 .nil))))) (by decide +kernel)
private theorem p138883 : Nat.Prime 138883 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (79, 1), (293, 1)]) (.cons p2 (.cons p3 (.cons p79 (.cons p293 .nil)))) (by decide +kernel)
private theorem p497201141 : Nat.Prime 497201141 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (179, 1), (138883, 1)]) (.cons p2 (.cons p5 (.cons p179 (.cons p138883 .nil)))) (by decide +kernel)
private theorem row5573 : Covered 5573 5574 :=
  one (certified_pair (j:=5573) (d:=339) p497200463 p497201141 (by decide +kernel))
private theorem p6073 : Nat.Prime 6073 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (11, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p23 .nil)))) (by decide +kernel)
private theorem p497378701 : Nat.Prime 497378701 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 2), (7, 1), (13, 1), (6073, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 (.cons p6073 .nil)))))) (by decide +kernel)
private theorem p2953 : Nat.Prime 2953 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 2), (41, 1)]) (.cons p2 (.cons p3 (.cons p41 .nil))) (by decide +kernel)
private theorem p82896617 : Nat.Prime 82896617 :=
  certified_prime (a:=5) (f:=[(2, 3), (11, 2), (29, 1), (2953, 1)]) (.cons p2 (.cons p11 (.cons p29 (.cons p2953 .nil)))) (by decide +kernel)
private theorem p497379703 : Nat.Prime 497379703 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (82896617, 1)]) (.cons p2 (.cons p3 (.cons p82896617 .nil))) (by decide +kernel)
private theorem row5574 : Covered 5574 5575 :=
  one (certified_pair (j:=5574) (d:=501) p497378701 p497379703 (by decide +kernel))
private theorem p5507 : Nat.Prime 5507 :=
  certified_prime (a:=2) (f:=[(2, 1), (2753, 1)]) (.cons p2 (.cons p2753 .nil)) (by decide +kernel)
private theorem p497557451 : Nat.Prime 497557451 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 2), (13, 1), (139, 1), (5507, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p139 (.cons p5507 .nil))))) (by decide +kernel)
private theorem p14759 : Nat.Prime 14759 :=
  certified_prime (a:=17) (f:=[(2, 1), (47, 1), (157, 1)]) (.cons p2 (.cons p47 (.cons p157 .nil))) (by decide +kernel)
private theorem p206627 : Nat.Prime 206627 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (14759, 1)]) (.cons p2 (.cons p7 (.cons p14759 .nil))) (by decide +kernel)
private theorem p497557817 : Nat.Prime 497557817 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (43, 1), (206627, 1)]) (.cons p2 (.cons p7 (.cons p43 (.cons p206627 .nil)))) (by decide +kernel)
private theorem row5575 : Covered 5575 5576 :=
  one (certified_pair (j:=5575) (d:=183) p497557451 p497557817 (by decide +kernel))
private theorem p9613 : Nat.Prime 9613 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (89, 1)]) (.cons p2 (.cons p3 (.cons p89 .nil))) (by decide +kernel)
private theorem p38453 : Nat.Prime 38453 :=
  certified_prime (a:=2) (f:=[(2, 2), (9613, 1)]) (.cons p2 (.cons p9613 .nil)) (by decide +kernel)
private theorem p497735633 : Nat.Prime 497735633 :=
  certified_prime (a:=3) (f:=[(2, 4), (809, 1), (38453, 1)]) (.cons p2 (.cons p809 (.cons p38453 .nil))) (by decide +kernel)
private theorem p9661 : Nat.Prime 9661 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p23 .nil))))) (by decide +kernel)
private theorem p270509 : Nat.Prime 270509 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (9661, 1)]) (.cons p2 (.cons p7 (.cons p9661 .nil))) (by decide +kernel)
private theorem p248868281 : Nat.Prime 248868281 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (23, 1), (270509, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p270509 .nil)))) (by decide +kernel)
private theorem p497736563 : Nat.Prime 497736563 :=
  certified_prime (a:=2) (f:=[(2, 1), (248868281, 1)]) (.cons p2 (.cons p248868281 .nil)) (by decide +kernel)
private theorem row5576 : Covered 5576 5577 :=
  one (certified_pair (j:=5576) (d:=465) p497735633 p497736563 (by decide +kernel))
private theorem p497914201 : Nat.Prime 497914201 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 2), (5, 2), (7, 1), (43, 1), (919, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p43 (.cons p919 .nil)))))) (by decide +kernel)
private theorem p8298583 : Nat.Prime 8298583 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (29, 1), (37, 1), (1289, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p37 (.cons p1289 .nil))))) (by decide +kernel)
private theorem p82985831 : Nat.Prime 82985831 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (8298583, 1)]) (.cons p2 (.cons p5 (.cons p8298583 .nil))) (by decide +kernel)
private theorem p497914987 : Nat.Prime 497914987 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (82985831, 1)]) (.cons p2 (.cons p3 (.cons p82985831 .nil))) (by decide +kernel)
private theorem row5577 : Covered 5577 5578 :=
  one (certified_pair (j:=5577) (d:=393) p497914201 p497914987 (by decide +kernel))
private theorem p64453 : Nat.Prime 64453 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (41, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p131 .nil)))) (by decide +kernel)
private theorem p1546873 : Nat.Prime 1546873 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (64453, 1)]) (.cons p2 (.cons p3 (.cons p64453 .nil))) (by decide +kernel)
private theorem p498093107 : Nat.Prime 498093107 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (23, 1), (1546873, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p1546873 .nil)))) (by decide +kernel)
private theorem p17881 : Nat.Prime 17881 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (149, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p149 .nil)))) (by decide +kernel)
private theorem p498093137 : Nat.Prime 498093137 :=
  certified_prime (a:=3) (f:=[(2, 4), (1741, 1), (17881, 1)]) (.cons p2 (.cons p1741 (.cons p17881 .nil))) (by decide +kernel)
private theorem row5578 : Covered 5578 5579 :=
  one (certified_pair (j:=5578) (d:=15) p498093107 p498093137 (by decide +kernel))
private theorem p6781 : Nat.Prime 6781 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p113 .nil)))) (by decide +kernel)
private theorem p149183 : Nat.Prime 149183 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (6781, 1)]) (.cons p2 (.cons p11 (.cons p6781 .nil))) (by decide +kernel)
private theorem p249135611 : Nat.Prime 249135611 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (167, 1), (149183, 1)]) (.cons p2 (.cons p5 (.cons p167 (.cons p149183 .nil)))) (by decide +kernel)
private theorem p498271223 : Nat.Prime 498271223 :=
  certified_prime (a:=5) (f:=[(2, 1), (249135611, 1)]) (.cons p2 (.cons p249135611 .nil)) (by decide +kernel)
private theorem p15649 : Nat.Prime 15649 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 1), (163, 1)]) (.cons p2 (.cons p3 (.cons p163 .nil))) (by decide +kernel)
private theorem p62597 : Nat.Prime 62597 :=
  certified_prime (a:=2) (f:=[(2, 2), (15649, 1)]) (.cons p2 (.cons p15649 .nil)) (by decide +kernel)
private theorem p24913607 : Nat.Prime 24913607 :=
  certified_prime (a:=5) (f:=[(2, 1), (199, 1), (62597, 1)]) (.cons p2 (.cons p199 (.cons p62597 .nil))) (by decide +kernel)
private theorem p498272141 : Nat.Prime 498272141 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (24913607, 1)]) (.cons p2 (.cons p5 (.cons p24913607 .nil))) (by decide +kernel)
private theorem row5579 : Covered 5579 5580 :=
  one (certified_pair (j:=5579) (d:=459) p498271223 p498272141 (by decide +kernel))
private theorem p3461459 : Nat.Prime 3461459 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (11, 1), (13, 2), (19, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p13 (.cons p19 .nil))))) (by decide +kernel)
private theorem p498450097 : Nat.Prime 498450097 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 2), (3461459, 1)]) (.cons p2 (.cons p3 (.cons p3461459 .nil))) (by decide +kernel)
private theorem p6131 : Nat.Prime 6131 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (613, 1)]) (.cons p2 (.cons p5 (.cons p613 .nil))) (by decide +kernel)
private theorem p3323003 : Nat.Prime 3323003 :=
  certified_prime (a:=2) (f:=[(2, 1), (271, 1), (6131, 1)]) (.cons p2 (.cons p271 (.cons p6131 .nil))) (by decide +kernel)
private theorem p498450451 : Nat.Prime 498450451 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 2), (3323003, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p3323003 .nil)))) (by decide +kernel)
private theorem row5580 : Covered 5580 5581 :=
  one (certified_pair (j:=5580) (d:=177) p498450097 p498450451 (by decide +kernel))
private theorem p2352023 : Nat.Prime 2352023 :=
  certified_prime (a:=5) (f:=[(2, 1), (461, 1), (2551, 1)]) (.cons p2 (.cons p461 (.cons p2551 .nil))) (by decide +kernel)
private theorem p498628877 : Nat.Prime 498628877 :=
  certified_prime (a:=2) (f:=[(2, 2), (53, 1), (2352023, 1)]) (.cons p2 (.cons p53 (.cons p2352023 .nil))) (by decide +kernel)
private theorem p1453 : Nat.Prime 1453 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 2)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p85793 : Nat.Prime 85793 :=
  certified_prime (a:=3) (f:=[(2, 5), (7, 1), (383, 1)]) (.cons p2 (.cons p7 (.cons p383 .nil))) (by decide +kernel)
private theorem p249314459 : Nat.Prime 249314459 :=
  certified_prime (a:=2) (f:=[(2, 1), (1453, 1), (85793, 1)]) (.cons p2 (.cons p1453 (.cons p85793 .nil))) (by decide +kernel)
private theorem p498628919 : Nat.Prime 498628919 :=
  certified_prime (a:=19) (f:=[(2, 1), (249314459, 1)]) (.cons p2 (.cons p249314459 .nil)) (by decide +kernel)
private theorem row5581 : Covered 5581 5582 :=
  one (certified_pair (j:=5581) (d:=21) p498628877 p498628919 (by decide +kernel))
private theorem p113779 : Nat.Prime 113779 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (7, 2), (43, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p43 .nil)))) (by decide +kernel)
private theorem p498807137 : Nat.Prime 498807137 :=
  certified_prime (a:=3) (f:=[(2, 5), (137, 1), (113779, 1)]) (.cons p2 (.cons p137 (.cons p113779 .nil))) (by decide +kernel)
private theorem p53693 : Nat.Prime 53693 :=
  certified_prime (a:=2) (f:=[(2, 2), (31, 1), (433, 1)]) (.cons p2 (.cons p31 (.cons p433 .nil))) (by decide +kernel)
private theorem p498807971 : Nat.Prime 498807971 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (929, 1), (53693, 1)]) (.cons p2 (.cons p5 (.cons p929 (.cons p53693 .nil)))) (by decide +kernel)
private theorem row5582 : Covered 5582 5583 :=
  one (certified_pair (j:=5582) (d:=417) p498807137 p498807971 (by decide +kernel))
private theorem p1867 : Nat.Prime 1867 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (311, 1)]) (.cons p2 (.cons p3 (.cons p311 .nil))) (by decide +kernel)
private theorem p119489 : Nat.Prime 119489 :=
  certified_prime (a:=3) (f:=[(2, 6), (1867, 1)]) (.cons p2 (.cons p1867 .nil)) (by decide +kernel)
private theorem p41582173 : Nat.Prime 41582173 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (29, 1), (119489, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p119489 .nil)))) (by decide +kernel)
private theorem p498986077 : Nat.Prime 498986077 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (41582173, 1)]) (.cons p2 (.cons p3 (.cons p41582173 .nil))) (by decide +kernel)
private theorem p4523 : Nat.Prime 4523 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (17, 1), (19, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p19 .nil)))) (by decide +kernel)
private theorem p498986407 : Nat.Prime 498986407 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 5), (227, 1), (4523, 1)]) (.cons p2 (.cons p3 (.cons p227 (.cons p4523 .nil)))) (by decide +kernel)
private theorem row5583 : Covered 5583 5584 :=
  one (certified_pair (j:=5583) (d:=165) p498986077 p498986407 (by decide +kernel))
private theorem p35654639 : Nat.Prime 35654639 :=
  certified_prime (a:=11) (f:=[(2, 1), (71, 1), (257, 1), (977, 1)]) (.cons p2 (.cons p71 (.cons p257 (.cons p977 .nil)))) (by decide +kernel)
private theorem p499164947 : Nat.Prime 499164947 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (35654639, 1)]) (.cons p2 (.cons p7 (.cons p35654639 .nil))) (by decide +kernel)
private theorem p12739 : Nat.Prime 12739 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (193, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p193 .nil)))) (by decide +kernel)
private theorem p499164977 : Nat.Prime 499164977 :=
  certified_prime (a:=3) (f:=[(2, 4), (31, 1), (79, 1), (12739, 1)]) (.cons p2 (.cons p31 (.cons p79 (.cons p12739 .nil)))) (by decide +kernel)
private theorem row5584 : Covered 5584 5585 :=
  one (certified_pair (j:=5584) (d:=15) p499164947 p499164977 (by decide +kernel))
private theorem p8609371 : Nat.Prime 8609371 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (11, 1), (3727, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p3727 .nil)))))) (by decide +kernel)
private theorem p499343519 : Nat.Prime 499343519 :=
  certified_prime (a:=11) (f:=[(2, 1), (29, 1), (8609371, 1)]) (.cons p2 (.cons p29 (.cons p8609371 .nil))) (by decide +kernel)
private theorem p13697 : Nat.Prime 13697 :=
  certified_prime (a:=3) (f:=[(2, 7), (107, 1)]) (.cons p2 (.cons p107 .nil)) (by decide +kernel)
private theorem p82183 : Nat.Prime 82183 :=
  certified_prime (a:=21) (f:=[(2, 1), (3, 1), (13697, 1)]) (.cons p2 (.cons p3 (.cons p13697 .nil))) (by decide +kernel)
private theorem p499343909 : Nat.Prime 499343909 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 2), (31, 1), (82183, 1)]) (.cons p2 (.cons p7 (.cons p31 (.cons p82183 .nil)))) (by decide +kernel)
private theorem row5585 : Covered 5585 5586 :=
  one (certified_pair (j:=5585) (d:=195) p499343519 p499343909 (by decide +kernel))
private theorem p83253727 : Nat.Prime 83253727 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (17, 1), (73, 1), (3727, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p73 (.cons p3727 .nil))))) (by decide +kernel)
private theorem p499522363 : Nat.Prime 499522363 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (83253727, 1)]) (.cons p2 (.cons p3 (.cons p83253727 .nil))) (by decide +kernel)
private theorem p21391 : Nat.Prime 21391 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (23, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p31 .nil))))) (by decide +kernel)
private theorem p499522633 : Nat.Prime 499522633 :=
  certified_prime (a:=15) (f:=[(2, 3), (3, 1), (7, 1), (139, 1), (21391, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p139 (.cons p21391 .nil))))) (by decide +kernel)
private theorem row5586 : Covered 5586 5587 :=
  one (certified_pair (j:=5586) (d:=135) p499522363 p499522633 (by decide +kernel))
private theorem p25309 : Nat.Prime 25309 :=
  certified_prime (a:=13) (f:=[(2, 2), (3, 2), (19, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p37 .nil)))) (by decide +kernel)
private theorem p499700897 : Nat.Prime 499700897 :=
  certified_prime (a:=3) (f:=[(2, 5), (617, 1), (25309, 1)]) (.cons p2 (.cons p617 (.cons p25309 .nil))) (by decide +kernel)
private theorem p5839 : Nat.Prime 5839 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (7, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p139 .nil)))) (by decide +kernel)
private theorem p4542743 : Nat.Prime 4542743 :=
  certified_prime (a:=5) (f:=[(2, 1), (389, 1), (5839, 1)]) (.cons p2 (.cons p389 (.cons p5839 .nil))) (by decide +kernel)
private theorem p499701731 : Nat.Prime 499701731 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (11, 1), (4542743, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p4542743 .nil)))) (by decide +kernel)
private theorem row5587 : Covered 5587 5588 :=
  one (certified_pair (j:=5587) (d:=417) p499700897 p499701731 (by decide +kernel))
private theorem p193153 : Nat.Prime 193153 :=
  certified_prime (a:=5) (f:=[(2, 7), (3, 1), (503, 1)]) (.cons p2 (.cons p3 (.cons p503 .nil))) (by decide +kernel)
private theorem p249939983 : Nat.Prime 249939983 :=
  certified_prime (a:=5) (f:=[(2, 1), (647, 1), (193153, 1)]) (.cons p2 (.cons p647 (.cons p193153 .nil))) (by decide +kernel)
private theorem p499879967 : Nat.Prime 499879967 :=
  certified_prime (a:=5) (f:=[(2, 1), (249939983, 1)]) (.cons p2 (.cons p249939983 .nil)) (by decide +kernel)
private theorem p5741 : Nat.Prime 5741 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (41, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p41 .nil)))) (by decide +kernel)
private theorem p124970089 : Nat.Prime 124970089 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (907, 1), (5741, 1)]) (.cons p2 (.cons p3 (.cons p907 (.cons p5741 .nil)))) (by decide +kernel)
private theorem p499880357 : Nat.Prime 499880357 :=
  certified_prime (a:=2) (f:=[(2, 2), (124970089, 1)]) (.cons p2 (.cons p124970089 .nil)) (by decide +kernel)
private theorem row5588 : Covered 5588 5589 :=
  one (certified_pair (j:=5588) (d:=195) p499879967 p499880357 (by decide +kernel))
private theorem p4933 : Nat.Prime 4933 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (137, 1)]) (.cons p2 (.cons p3 (.cons p137 .nil))) (by decide +kernel)
private theorem p500058211 : Nat.Prime 500058211 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (31, 1), (109, 1), (4933, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 (.cons p109 (.cons p4933 .nil)))))) (by decide +kernel)
private theorem p500059873 : Nat.Prime 500059873 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 3), (13, 1), (211, 2)]) (.cons p2 (.cons p3 (.cons p13 (.cons p211 .nil)))) (by decide +kernel)
private theorem row5589 : Covered 5589 5590 :=
  one (certified_pair (j:=5589) (d:=831) p500058211 p500059873 (by decide +kernel))
private theorem p500237921 : Nat.Prime 500237921 :=
  certified_prime (a:=6) (f:=[(2, 5), (5, 1), (7, 1), (13, 1), (17, 1), (43, 1), (47, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p17 (.cons p43 (.cons p47 .nil))))))) (by decide +kernel)
private theorem p15493 : Nat.Prime 15493 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (1291, 1)]) (.cons p2 (.cons p3 (.cons p1291 .nil))) (by decide +kernel)
private theorem p250118993 : Nat.Prime 250118993 :=
  certified_prime (a:=3) (f:=[(2, 4), (1009, 1), (15493, 1)]) (.cons p2 (.cons p1009 (.cons p15493 .nil))) (by decide +kernel)
private theorem p500237987 : Nat.Prime 500237987 :=
  certified_prime (a:=2) (f:=[(2, 1), (250118993, 1)]) (.cons p2 (.cons p250118993 .nil)) (by decide +kernel)
private theorem row5590 : Covered 5590 5591 :=
  one (certified_pair (j:=5590) (d:=33) p500237921 p500237987 (by decide +kernel))
private theorem p500416643 : Nat.Prime 500416643 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (19, 1), (59, 1), (103, 1), (197, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p59 (.cons p103 (.cons p197 .nil)))))) (by decide +kernel)
private theorem p9677 : Nat.Prime 9677 :=
  certified_prime (a:=2) (f:=[(2, 2), (41, 1), (59, 1)]) (.cons p2 (.cons p41 (.cons p59 .nil))) (by decide +kernel)
private theorem p3909509 : Nat.Prime 3909509 :=
  certified_prime (a:=2) (f:=[(2, 2), (101, 1), (9677, 1)]) (.cons p2 (.cons p101 (.cons p9677 .nil))) (by decide +kernel)
private theorem p500417153 : Nat.Prime 500417153 :=
  certified_prime (a:=3) (f:=[(2, 7), (3909509, 1)]) (.cons p2 (.cons p3909509 .nil)) (by decide +kernel)
private theorem row5591 : Covered 5591 5592 :=
  one (certified_pair (j:=5591) (d:=255) p500416643 p500417153 (by decide +kernel))
private theorem p32693 : Nat.Prime 32693 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (743, 1)]) (.cons p2 (.cons p11 (.cons p743 .nil))) (by decide +kernel)
private theorem p500595217 : Nat.Prime 500595217 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (11, 1), (29, 1), (32693, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p29 (.cons p32693 .nil))))) (by decide +kernel)
private theorem p500596531 : Nat.Prime 500596531 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (47, 1), (67, 1), (757, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p47 (.cons p67 (.cons p757 .nil))))))) (by decide +kernel)
private theorem row5592 : Covered 5592 5593 :=
  one (certified_pair (j:=5592) (d:=657) p500595217 p500596531 (by decide +kernel))
private theorem p63647 : Nat.Prime 63647 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 2), (263, 1)]) (.cons p2 (.cons p11 (.cons p263 .nil))) (by decide +kernel)
private theorem p500774597 : Nat.Prime 500774597 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (281, 1), (63647, 1)]) (.cons p2 (.cons p7 (.cons p281 (.cons p63647 .nil)))) (by decide +kernel)
private theorem p5407 : Nat.Prime 5407 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p53 .nil)))) (by decide +kernel)
private theorem p1103029 : Nat.Prime 1103029 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (17, 1), (5407, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p5407 .nil)))) (by decide +kernel)
private theorem p500775167 : Nat.Prime 500775167 :=
  certified_prime (a:=5) (f:=[(2, 1), (227, 1), (1103029, 1)]) (.cons p2 (.cons p227 (.cons p1103029 .nil))) (by decide +kernel)
private theorem row5593 : Covered 5593 5594 :=
  one (certified_pair (j:=5593) (d:=285) p500774597 p500775167 (by decide +kernel))
private theorem p176641 : Nat.Prime 176641 :=
  certified_prime (a:=14) (f:=[(2, 9), (3, 1), (5, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 .nil)))) (by decide +kernel)
private theorem p500953877 : Nat.Prime 500953877 :=
  certified_prime (a:=2) (f:=[(2, 2), (709, 1), (176641, 1)]) (.cons p2 (.cons p709 (.cons p176641 .nil))) (by decide +kernel)
private theorem p13513 : Nat.Prime 13513 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (563, 1)]) (.cons p2 (.cons p3 (.cons p563 .nil))) (by decide +kernel)
private theorem p17891213 : Nat.Prime 17891213 :=
  certified_prime (a:=2) (f:=[(2, 2), (331, 1), (13513, 1)]) (.cons p2 (.cons p331 (.cons p13513 .nil))) (by decide +kernel)
private theorem p250476983 : Nat.Prime 250476983 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (17891213, 1)]) (.cons p2 (.cons p7 (.cons p17891213 .nil))) (by decide +kernel)
private theorem p500953967 : Nat.Prime 500953967 :=
  certified_prime (a:=5) (f:=[(2, 1), (250476983, 1)]) (.cons p2 (.cons p250476983 .nil)) (by decide +kernel)
private theorem row5594 : Covered 5594 5595 :=
  one (certified_pair (j:=5594) (d:=45) p500953877 p500953967 (by decide +kernel))
private theorem p4793 : Nat.Prime 4793 :=
  certified_prime (a:=3) (f:=[(2, 3), (599, 1)]) (.cons p2 (.cons p599 .nil)) (by decide +kernel)
private theorem p9587 : Nat.Prime 9587 :=
  certified_prime (a:=2) (f:=[(2, 1), (4793, 1)]) (.cons p2 (.cons p4793 .nil)) (by decide +kernel)
private theorem p632743 : Nat.Prime 632743 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (9587, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p9587 .nil)))) (by decide +kernel)
private theorem p41761039 : Nat.Prime 41761039 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (11, 1), (632743, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p632743 .nil)))) (by decide +kernel)
private theorem p501132469 : Nat.Prime 501132469 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (41761039, 1)]) (.cons p2 (.cons p3 (.cons p41761039 .nil))) (by decide +kernel)
private theorem p275651 : Nat.Prime 275651 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (37, 1), (149, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p149 .nil)))) (by decide +kernel)
private theorem p501133519 : Nat.Prime 501133519 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (101, 1), (275651, 1)]) (.cons p2 (.cons p3 (.cons p101 (.cons p275651 .nil)))) (by decide +kernel)
private theorem row5595 : Covered 5595 5596 :=
  one (certified_pair (j:=5595) (d:=525) p501132469 p501133519 (by decide +kernel))
private theorem p12239 : Nat.Prime 12239 :=
  certified_prime (a:=13) (f:=[(2, 1), (29, 1), (211, 1)]) (.cons p2 (.cons p29 (.cons p211 .nil))) (by decide +kernel)
private theorem p244781 : Nat.Prime 244781 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (12239, 1)]) (.cons p2 (.cons p5 (.cons p12239 .nil))) (by decide +kernel)
private theorem p1958249 : Nat.Prime 1958249 :=
  certified_prime (a:=3) (f:=[(2, 3), (244781, 1)]) (.cons p2 (.cons p244781 .nil)) (by decide +kernel)
private theorem p3916499 : Nat.Prime 3916499 :=
  certified_prime (a:=2) (f:=[(2, 1), (1958249, 1)]) (.cons p2 (.cons p1958249 .nil)) (by decide +kernel)
private theorem p501311873 : Nat.Prime 501311873 :=
  certified_prime (a:=3) (f:=[(2, 7), (3916499, 1)]) (.cons p2 (.cons p3916499 .nil)) (by decide +kernel)
private theorem p18787 : Nat.Prime 18787 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (31, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p101 .nil)))) (by decide +kernel)
private theorem p35808023 : Nat.Prime 35808023 :=
  certified_prime (a:=5) (f:=[(2, 1), (953, 1), (18787, 1)]) (.cons p2 (.cons p953 (.cons p18787 .nil))) (by decide +kernel)
private theorem p501312323 : Nat.Prime 501312323 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (35808023, 1)]) (.cons p2 (.cons p7 (.cons p35808023 .nil))) (by decide +kernel)
private theorem row5596 : Covered 5596 5597 :=
  one (certified_pair (j:=5596) (d:=225) p501311873 p501312323 (by decide +kernel))
private theorem p62686387 : Nat.Prime 62686387 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 4), (7, 2), (53, 1), (149, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p53 (.cons p149 .nil))))) (by decide +kernel)
private theorem p250745549 : Nat.Prime 250745549 :=
  certified_prime (a:=2) (f:=[(2, 2), (62686387, 1)]) (.cons p2 (.cons p62686387 .nil)) (by decide +kernel)
private theorem p501491099 : Nat.Prime 501491099 :=
  certified_prime (a:=2) (f:=[(2, 1), (250745549, 1)]) (.cons p2 (.cons p250745549 .nil)) (by decide +kernel)
private theorem p113357 : Nat.Prime 113357 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (1667, 1)]) (.cons p2 (.cons p17 (.cons p1667 .nil))) (by decide +kernel)
private theorem p501491369 : Nat.Prime 501491369 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (79, 1), (113357, 1)]) (.cons p2 (.cons p7 (.cons p79 (.cons p113357 .nil)))) (by decide +kernel)
private theorem row5597 : Covered 5597 5598 :=
  one (certified_pair (j:=5597) (d:=135) p501491099 p501491369 (by decide +kernel))
private theorem p501670003 : Nat.Prime 501670003 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (131, 1), (787, 1), (811, 1)]) (.cons p2 (.cons p3 (.cons p131 (.cons p787 (.cons p811 .nil))))) (by decide +kernel)
private theorem p46451 : Nat.Prime 46451 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 2), (929, 1)]) (.cons p2 (.cons p5 (.cons p929 .nil))) (by decide +kernel)
private theorem p501670801 : Nat.Prime 501670801 :=
  certified_prime (a:=26) (f:=[(2, 4), (3, 3), (5, 2), (46451, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p46451 .nil)))) (by decide +kernel)
private theorem row5598 : Covered 5598 5599 :=
  one (certified_pair (j:=5598) (d:=399) p501670003 p501670801 (by decide +kernel))
private theorem p3637 : Nat.Prime 3637 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (101, 1)]) (.cons p2 (.cons p3 (.cons p101 .nil))) (by decide +kernel)
private theorem p320057 : Nat.Prime 320057 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (3637, 1)]) (.cons p2 (.cons p11 (.cons p3637 .nil))) (by decide +kernel)
private theorem p2560457 : Nat.Prime 2560457 :=
  certified_prime (a:=3) (f:=[(2, 3), (320057, 1)]) (.cons p2 (.cons p320057 .nil)) (by decide +kernel)
private theorem p35846399 : Nat.Prime 35846399 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (2560457, 1)]) (.cons p2 (.cons p7 (.cons p2560457 .nil))) (by decide +kernel)
private theorem p501849587 : Nat.Prime 501849587 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (35846399, 1)]) (.cons p2 (.cons p7 (.cons p35846399 .nil))) (by decide +kernel)
private theorem p501849617 : Nat.Prime 501849617 :=
  certified_prime (a:=3) (f:=[(2, 4), (163, 1), (337, 1), (571, 1)]) (.cons p2 (.cons p163 (.cons p337 (.cons p571 .nil)))) (by decide +kernel)
private theorem row5599 : Covered 5599 5600 :=
  one (certified_pair (j:=5599) (d:=15) p501849587 p501849617 (by decide +kernel))
private theorem p5023 : Nat.Prime 5023 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p502028759 : Nat.Prime 502028759 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (11, 2), (59, 1), (5023, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p59 (.cons p5023 .nil))))) (by decide +kernel)
private theorem p94651 : Nat.Prime 94651 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 2), (631, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p631 .nil)))) (by decide +kernel)
private theorem p125507227 : Nat.Prime 125507227 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (17, 1), (94651, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 (.cons p94651 .nil))))) (by decide +kernel)
private theorem p502028909 : Nat.Prime 502028909 :=
  certified_prime (a:=2) (f:=[(2, 2), (125507227, 1)]) (.cons p2 (.cons p125507227 .nil)) (by decide +kernel)
private theorem row5600 : Covered 5600 5601 :=
  one (certified_pair (j:=5600) (d:=75) p502028759 p502028909 (by decide +kernel))
private theorem p20925337 : Nat.Prime 20925337 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (467, 1), (1867, 1)]) (.cons p2 (.cons p3 (.cons p467 (.cons p1867 .nil)))) (by decide +kernel)
private theorem p502208089 : Nat.Prime 502208089 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (20925337, 1)]) (.cons p2 (.cons p3 (.cons p20925337 .nil))) (by decide +kernel)
private theorem p8059 : Nat.Prime 8059 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p79 .nil)))) (by decide +kernel)
private theorem p145063 : Nat.Prime 145063 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (8059, 1)]) (.cons p2 (.cons p3 (.cons p8059 .nil))) (by decide +kernel)
private theorem p502208107 : Nat.Prime 502208107 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (577, 1), (145063, 1)]) (.cons p2 (.cons p3 (.cons p577 (.cons p145063 .nil)))) (by decide +kernel)
private theorem row5601 : Covered 5601 5602 :=
  one (certified_pair (j:=5601) (d:=9) p502208089 p502208107 (by decide +kernel))
private theorem p125596729 : Nat.Prime 125596729 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 2), (71, 1), (79, 1), (311, 1)]) (.cons p2 (.cons p3 (.cons p71 (.cons p79 (.cons p311 .nil))))) (by decide +kernel)
private theorem p502386917 : Nat.Prime 502386917 :=
  certified_prime (a:=2) (f:=[(2, 2), (125596729, 1)]) (.cons p2 (.cons p125596729 .nil)) (by decide +kernel)
private theorem p395581 : Nat.Prime 395581 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (19, 1), (347, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p347 .nil))))) (by decide +kernel)
private theorem p502387871 : Nat.Prime 502387871 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (127, 1), (395581, 1)]) (.cons p2 (.cons p5 (.cons p127 (.cons p395581 .nil)))) (by decide +kernel)
private theorem row5602 : Covered 5602 5603 :=
  one (certified_pair (j:=5602) (d:=477) p502386917 p502387871 (by decide +kernel))
private theorem p33811 : Nat.Prime 33811 :=
  certified_prime (a:=15) (f:=[(2, 1), (3, 1), (5, 1), (7, 2), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p23 .nil))))) (by decide +kernel)
private theorem p251283353 : Nat.Prime 251283353 :=
  certified_prime (a:=3) (f:=[(2, 3), (929, 1), (33811, 1)]) (.cons p2 (.cons p929 (.cons p33811 .nil))) (by decide +kernel)
private theorem p502566707 : Nat.Prime 502566707 :=
  certified_prime (a:=2) (f:=[(2, 1), (251283353, 1)]) (.cons p2 (.cons p251283353 .nil)) (by decide +kernel)
private theorem p5881 : Nat.Prime 5881 :=
  certified_prime (a:=31) (f:=[(2, 3), (3, 1), (5, 1), (7, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p502566737 : Nat.Prime 502566737 :=
  certified_prime (a:=6) (f:=[(2, 4), (7, 2), (109, 1), (5881, 1)]) (.cons p2 (.cons p7 (.cons p109 (.cons p5881 .nil)))) (by decide +kernel)
private theorem row5603 : Covered 5603 5604 :=
  one (certified_pair (j:=5603) (d:=15) p502566707 p502566737 (by decide +kernel))
private theorem p502746031 : Nat.Prime 502746031 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 2), (5, 1), (29, 1), (71, 1), (2713, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p71 (.cons p2713 .nil)))))) (by decide +kernel)
private theorem p5985073 : Nat.Prime 5985073 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (89, 1), (467, 1)]) (.cons p2 (.cons p3 (.cons p89 (.cons p467 .nil)))) (by decide +kernel)
private theorem p502746133 : Nat.Prime 502746133 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (5985073, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p5985073 .nil)))) (by decide +kernel)
private theorem row5604 : Covered 5604 5605 :=
  one (certified_pair (j:=5604) (d:=51) p502746031 p502746133 (by decide +kernel))
private theorem p502924871 : Nat.Prime 502924871 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (7, 1), (19, 1), (61, 1), (6199, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p19 (.cons p61 (.cons p6199 .nil)))))) (by decide +kernel)
private theorem p1905023 : Nat.Prime 1905023 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 3), (2777, 1)]) (.cons p2 (.cons p7 (.cons p2777 .nil))) (by decide +kernel)
private theorem p125731519 : Nat.Prime 125731519 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (11, 1), (1905023, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p1905023 .nil)))) (by decide +kernel)
private theorem p502926077 : Nat.Prime 502926077 :=
  certified_prime (a:=2) (f:=[(2, 2), (125731519, 1)]) (.cons p2 (.cons p125731519 .nil)) (by decide +kernel)
private theorem row5605 : Covered 5605 5606 :=
  one (certified_pair (j:=5605) (d:=603) p502924871 p502926077 (by decide +kernel))
private theorem p806257 : Nat.Prime 806257 :=
  certified_prime (a:=15) (f:=[(2, 4), (3, 2), (11, 1), (509, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p509 .nil)))) (by decide +kernel)
private theorem p125776093 : Nat.Prime 125776093 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (806257, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p806257 .nil)))) (by decide +kernel)
private theorem p503104373 : Nat.Prime 503104373 :=
  certified_prime (a:=2) (f:=[(2, 2), (125776093, 1)]) (.cons p2 (.cons p125776093 .nil)) (by decide +kernel)
private theorem p198073 : Nat.Prime 198073 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 3), (7, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p131 .nil)))) (by decide +kernel)
private theorem p251552711 : Nat.Prime 251552711 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (127, 1), (198073, 1)]) (.cons p2 (.cons p5 (.cons p127 (.cons p198073 .nil)))) (by decide +kernel)
private theorem p503105423 : Nat.Prime 503105423 :=
  certified_prime (a:=5) (f:=[(2, 1), (251552711, 1)]) (.cons p2 (.cons p251552711 .nil)) (by decide +kernel)
private theorem row5606 : Covered 5606 5607 :=
  one (certified_pair (j:=5606) (d:=525) p503104373 p503105423 (by decide +kernel))
private theorem p1433 : Nat.Prime 1433 :=
  certified_prime (a:=3) (f:=[(2, 3), (179, 1)]) (.cons p2 (.cons p179 .nil)) (by decide +kernel)
private theorem p503283931 : Nat.Prime 503283931 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (5, 1), (23, 1), (509, 1), (1433, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p509 (.cons p1433 .nil)))))) (by decide +kernel)
private theorem p503284777 : Nat.Prime 503284777 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (73, 1), (83, 1), (3461, 1)]) (.cons p2 (.cons p3 (.cons p73 (.cons p83 (.cons p3461 .nil))))) (by decide +kernel)
private theorem row5607 : Covered 5607 5608 :=
  one (certified_pair (j:=5607) (d:=423) p503283931 p503284777 (by decide +kernel))
private theorem p393331 : Nat.Prime 393331 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (1873, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p1873 .nil))))) (by decide +kernel)
private theorem p15733241 : Nat.Prime 15733241 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (393331, 1)]) (.cons p2 (.cons p5 (.cons p393331 .nil))) (by decide +kernel)
private theorem p503463713 : Nat.Prime 503463713 :=
  certified_prime (a:=3) (f:=[(2, 5), (15733241, 1)]) (.cons p2 (.cons p15733241 .nil)) (by decide +kernel)
private theorem p26387 : Nat.Prime 26387 :=
  certified_prime (a:=2) (f:=[(2, 1), (79, 1), (167, 1)]) (.cons p2 (.cons p79 (.cons p167 .nil))) (by decide +kernel)
private theorem p50346397 : Nat.Prime 50346397 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (53, 1), (26387, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p26387 .nil)))) (by decide +kernel)
private theorem p503463971 : Nat.Prime 503463971 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (50346397, 1)]) (.cons p2 (.cons p5 (.cons p50346397 .nil))) (by decide +kernel)
private theorem row5608 : Covered 5608 5609 :=
  one (certified_pair (j:=5608) (d:=129) p503463713 p503463971 (by decide +kernel))
private theorem p7577 : Nat.Prime 7577 :=
  certified_prime (a:=3) (f:=[(2, 3), (947, 1)]) (.cons p2 (.cons p947 .nil)) (by decide +kernel)
private theorem p503643191 : Nat.Prime 503643191 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (17, 2), (23, 1), (7577, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p23 (.cons p7577 .nil))))) (by decide +kernel)
private theorem p115303 : Nat.Prime 115303 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (1747, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p1747 .nil)))) (by decide +kernel)
private theorem p17987269 : Nat.Prime 17987269 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (13, 1), (115303, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p115303 .nil)))) (by decide +kernel)
private theorem p503643533 : Nat.Prime 503643533 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (17987269, 1)]) (.cons p2 (.cons p7 (.cons p17987269 .nil))) (by decide +kernel)
private theorem row5609 : Covered 5609 5610 :=
  one (certified_pair (j:=5609) (d:=171) p503643191 p503643533 (by decide +kernel))
private theorem p503822269 : Nat.Prime 503822269 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 4), (17, 1), (23, 1), (41, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p23 (.cons p41 (.cons p97 .nil)))))) (by decide +kernel)
private theorem p41081 : Nat.Prime 41081 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (13, 1), (79, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p79 .nil)))) (by decide +kernel)
private theorem p82163 : Nat.Prime 82163 :=
  certified_prime (a:=2) (f:=[(2, 1), (41081, 1)]) (.cons p2 (.cons p41081 .nil)) (by decide +kernel)
private theorem p11995799 : Nat.Prime 11995799 :=
  certified_prime (a:=7) (f:=[(2, 1), (73, 1), (82163, 1)]) (.cons p2 (.cons p73 (.cons p82163 .nil))) (by decide +kernel)
private theorem p503823559 : Nat.Prime 503823559 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (11995799, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11995799 .nil)))) (by decide +kernel)
private theorem row5610 : Covered 5610 5611 :=
  one (certified_pair (j:=5610) (d:=645) p503822269 p503823559 (by decide +kernel))
private theorem p5727301 : Nat.Prime 5727301 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 2), (17, 1), (1123, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p1123 .nil))))) (by decide +kernel)
private theorem p504002489 : Nat.Prime 504002489 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (5727301, 1)]) (.cons p2 (.cons p11 (.cons p5727301 .nil))) (by decide +kernel)
private theorem p18000089 : Nat.Prime 18000089 :=
  certified_prime (a:=3) (f:=[(2, 3), (31, 1), (181, 1), (401, 1)]) (.cons p2 (.cons p31 (.cons p181 (.cons p401 .nil)))) (by decide +kernel)
private theorem p36000179 : Nat.Prime 36000179 :=
  certified_prime (a:=2) (f:=[(2, 1), (18000089, 1)]) (.cons p2 (.cons p18000089 .nil)) (by decide +kernel)
private theorem p504002507 : Nat.Prime 504002507 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (36000179, 1)]) (.cons p2 (.cons p7 (.cons p36000179 .nil))) (by decide +kernel)
private theorem row5611 : Covered 5611 5612 :=
  one (certified_pair (j:=5611) (d:=9) p504002489 p504002507 (by decide +kernel))
private theorem p40193 : Nat.Prime 40193 :=
  certified_prime (a:=3) (f:=[(2, 8), (157, 1)]) (.cons p2 (.cons p157 .nil)) (by decide +kernel)
private theorem p562703 : Nat.Prime 562703 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (40193, 1)]) (.cons p2 (.cons p7 (.cons p40193 .nil))) (by decide +kernel)
private theorem p504181889 : Nat.Prime 504181889 :=
  certified_prime (a:=6) (f:=[(2, 7), (7, 1), (562703, 1)]) (.cons p2 (.cons p7 (.cons p562703 .nil))) (by decide +kernel)
private theorem p17257 : Nat.Prime 17257 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (719, 1)]) (.cons p2 (.cons p3 (.cons p719 .nil))) (by decide +kernel)
private theorem p276113 : Nat.Prime 276113 :=
  certified_prime (a:=3) (f:=[(2, 4), (17257, 1)]) (.cons p2 (.cons p17257 .nil)) (by decide +kernel)
private theorem p504182339 : Nat.Prime 504182339 :=
  certified_prime (a:=10) (f:=[(2, 1), (11, 1), (83, 1), (276113, 1)]) (.cons p2 (.cons p11 (.cons p83 (.cons p276113 .nil)))) (by decide +kernel)
private theorem row5612 : Covered 5612 5613 :=
  one (certified_pair (j:=5612) (d:=225) p504181889 p504182339 (by decide +kernel))
private theorem p42030143 : Nat.Prime 42030143 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 2), (11, 1), (127, 1), (307, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p127 (.cons p307 .nil))))) (by decide +kernel)
private theorem p504361717 : Nat.Prime 504361717 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (42030143, 1)]) (.cons p2 (.cons p3 (.cons p42030143 .nil))) (by decide +kernel)
private theorem p6466177 : Nat.Prime 6466177 :=
  certified_prime (a:=5) (f:=[(2, 7), (3, 3), (1871, 1)]) (.cons p2 (.cons p3 (.cons p1871 .nil))) (by decide +kernel)
private theorem p504361807 : Nat.Prime 504361807 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (13, 1), (6466177, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p6466177 .nil)))) (by decide +kernel)
private theorem row5613 : Covered 5613 5614 :=
  one (certified_pair (j:=5613) (d:=45) p504361717 p504361807 (by decide +kernel))
private theorem p38603 : Nat.Prime 38603 :=
  certified_prime (a:=2) (f:=[(2, 1), (19301, 1)]) (.cons p2 (.cons p19301 .nil)) (by decide +kernel)
private theorem p504541211 : Nat.Prime 504541211 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (1307, 1), (38603, 1)]) (.cons p2 (.cons p5 (.cons p1307 (.cons p38603 .nil)))) (by decide +kernel)
private theorem p1223 : Nat.Prime 1223 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (47, 1)]) (.cons p2 (.cons p13 (.cons p47 .nil))) (by decide +kernel)
private theorem p1433357 : Nat.Prime 1433357 :=
  certified_prime (a:=2) (f:=[(2, 2), (293, 1), (1223, 1)]) (.cons p2 (.cons p293 (.cons p1223 .nil))) (by decide +kernel)
private theorem p63067709 : Nat.Prime 63067709 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (1433357, 1)]) (.cons p2 (.cons p11 (.cons p1433357 .nil))) (by decide +kernel)
private theorem p504541673 : Nat.Prime 504541673 :=
  certified_prime (a:=3) (f:=[(2, 3), (63067709, 1)]) (.cons p2 (.cons p63067709 .nil)) (by decide +kernel)
private theorem row5614 : Covered 5614 5615 :=
  one (certified_pair (j:=5614) (d:=231) p504541211 p504541673 (by decide +kernel))
private theorem p37003 : Nat.Prime 37003 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (881, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p881 .nil)))) (by decide +kernel)
private theorem p4588373 : Nat.Prime 4588373 :=
  certified_prime (a:=2) (f:=[(2, 2), (31, 1), (37003, 1)]) (.cons p2 (.cons p31 (.cons p37003 .nil))) (by decide +kernel)
private theorem p504721031 : Nat.Prime 504721031 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (11, 1), (4588373, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p4588373 .nil)))) (by decide +kernel)
private theorem p504721277 : Nat.Prime 504721277 :=
  certified_prime (a:=2) (f:=[(2, 2), (389, 1), (547, 1), (593, 1)]) (.cons p2 (.cons p389 (.cons p547 (.cons p593 .nil)))) (by decide +kernel)
private theorem row5615 : Covered 5615 5616 :=
  one (certified_pair (j:=5615) (d:=123) p504721031 p504721277 (by decide +kernel))
private theorem p1650001 : Nat.Prime 1650001 :=
  certified_prime (a:=14) (f:=[(2, 4), (3, 1), (5, 5), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p504900307 : Nat.Prime 504900307 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (17, 1), (1650001, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p1650001 .nil)))) (by decide +kernel)
private theorem p504901489 : Nat.Prime 504901489 :=
  certified_prime (a:=23) (f:=[(2, 4), (3, 1), (7, 4), (13, 1), (337, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p337 .nil))))) (by decide +kernel)
private theorem row5616 : Covered 5616 5617 :=
  one (certified_pair (j:=5616) (d:=591) p504900307 p504901489 (by decide +kernel))
private theorem p508129 : Nat.Prime 508129 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (67, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p67 (.cons p79 .nil)))) (by decide +kernel)
private theorem p505080227 : Nat.Prime 505080227 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (71, 1), (508129, 1)]) (.cons p2 (.cons p7 (.cons p71 (.cons p508129 .nil)))) (by decide +kernel)
private theorem p505081121 : Nat.Prime 505081121 :=
  certified_prime (a:=6) (f:=[(2, 5), (5, 1), (1069, 1), (2953, 1)]) (.cons p2 (.cons p5 (.cons p1069 (.cons p2953 .nil)))) (by decide +kernel)
private theorem row5617 : Covered 5617 5618 :=
  one (certified_pair (j:=5617) (d:=447) p505080227 p505081121 (by decide +kernel))
private theorem p1662041 : Nat.Prime 1662041 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (37, 1), (1123, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p1123 .nil)))) (by decide +kernel)
private theorem p63157559 : Nat.Prime 63157559 :=
  certified_prime (a:=11) (f:=[(2, 1), (19, 1), (1662041, 1)]) (.cons p2 (.cons p19 (.cons p1662041 .nil))) (by decide +kernel)
private theorem p505260473 : Nat.Prime 505260473 :=
  certified_prime (a:=3) (f:=[(2, 3), (63157559, 1)]) (.cons p2 (.cons p63157559 .nil)) (by decide +kernel)
private theorem p505260491 : Nat.Prime 505260491 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (7, 1), (149, 1), (193, 1), (251, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p149 (.cons p193 (.cons p251 .nil)))))) (by decide +kernel)
private theorem row5618 : Covered 5618 5619 :=
  one (certified_pair (j:=5618) (d:=9) p505260473 p505260491 (by decide +kernel))
private theorem p4680001 : Nat.Prime 4680001 :=
  certified_prime (a:=11) (f:=[(2, 6), (3, 2), (5, 4), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p28080007 : Nat.Prime 28080007 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (4680001, 1)]) (.cons p2 (.cons p3 (.cons p4680001 .nil))) (by decide +kernel)
private theorem p505440127 : Nat.Prime 505440127 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (28080007, 1)]) (.cons p2 (.cons p3 (.cons p28080007 .nil))) (by decide +kernel)
private theorem p6017149 : Nat.Prime 6017149 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (19, 2), (463, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p463 .nil)))) (by decide +kernel)
private theorem p505440517 : Nat.Prime 505440517 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (6017149, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p6017149 .nil)))) (by decide +kernel)
private theorem row5619 : Covered 5619 5620 :=
  one (certified_pair (j:=5619) (d:=195) p505440127 p505440517 (by decide +kernel))
private theorem p505619801 : Nat.Prime 505619801 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (7, 1), (37, 1), (43, 1), (227, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p37 (.cons p43 (.cons p227 .nil)))))) (by decide +kernel)
private theorem p50441 : Nat.Prime 50441 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (13, 1), (97, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p97 .nil)))) (by decide +kernel)
private theorem p252810293 : Nat.Prime 252810293 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (179, 1), (50441, 1)]) (.cons p2 (.cons p7 (.cons p179 (.cons p50441 .nil)))) (by decide +kernel)
private theorem p505620587 : Nat.Prime 505620587 :=
  certified_prime (a:=2) (f:=[(2, 1), (252810293, 1)]) (.cons p2 (.cons p252810293 .nil)) (by decide +kernel)
private theorem row5620 : Covered 5620 5621 :=
  one (certified_pair (j:=5620) (d:=393) p505619801 p505620587 (by decide +kernel))
private theorem p482633 : Nat.Prime 482633 :=
  certified_prime (a:=6) (f:=[(2, 3), (23, 1), (43, 1), (61, 1)]) (.cons p2 (.cons p23 (.cons p43 (.cons p61 .nil)))) (by decide +kernel)
private theorem p965267 : Nat.Prime 965267 :=
  certified_prime (a:=2) (f:=[(2, 1), (482633, 1)]) (.cons p2 (.cons p482633 .nil)) (by decide +kernel)
private theorem p505799909 : Nat.Prime 505799909 :=
  certified_prime (a:=2) (f:=[(2, 2), (131, 1), (965267, 1)]) (.cons p2 (.cons p131 (.cons p965267 .nil))) (by decide +kernel)
private theorem p505800287 : Nat.Prime 505800287 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 2), (37, 1), (67, 1), (353, 1)]) (.cons p2 (.cons p17 (.cons p37 (.cons p67 (.cons p353 .nil))))) (by decide +kernel)
private theorem row5621 : Covered 5621 5622 :=
  one (certified_pair (j:=5621) (d:=189) p505799909 p505800287 (by decide +kernel))
private theorem p16866001 : Nat.Prime 16866001 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 2), (5, 3), (937, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p937 .nil)))) (by decide +kernel)
private theorem p505980031 : Nat.Prime 505980031 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (16866001, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p16866001 .nil)))) (by decide +kernel)
private theorem p505980037 : Nat.Prime 505980037 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (23, 2), (163, 2)]) (.cons p2 (.cons p3 (.cons p23 (.cons p163 .nil)))) (by decide +kernel)
private theorem row5622 : Covered 5622 5623 :=
  one (certified_pair (j:=5622) (d:=3) p505980031 p505980037 (by decide +kernel))
private theorem p506159807 : Nat.Prime 506159807 :=
  certified_prime (a:=5) (f:=[(2, 1), (263, 1), (379, 1), (2539, 1)]) (.cons p2 (.cons p263 (.cons p379 (.cons p2539 .nil)))) (by decide +kernel)
private theorem p2636251 : Nat.Prime 2636251 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 4), (19, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p37 .nil))))) (by decide +kernel)
private theorem p126540049 : Nat.Prime 126540049 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (2636251, 1)]) (.cons p2 (.cons p3 (.cons p2636251 .nil))) (by decide +kernel)
private theorem p506160197 : Nat.Prime 506160197 :=
  certified_prime (a:=2) (f:=[(2, 2), (126540049, 1)]) (.cons p2 (.cons p126540049 .nil)) (by decide +kernel)
private theorem row5623 : Covered 5623 5624 :=
  one (certified_pair (j:=5623) (d:=195) p506159807 p506160197 (by decide +kernel))
private theorem p6791 : Nat.Prime 6791 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (97, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p97 .nil)))) (by decide +kernel)
private theorem p217313 : Nat.Prime 217313 :=
  certified_prime (a:=3) (f:=[(2, 5), (6791, 1)]) (.cons p2 (.cons p6791 .nil)) (by decide +kernel)
private theorem p506339291 : Nat.Prime 506339291 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (233, 1), (217313, 1)]) (.cons p2 (.cons p5 (.cons p233 (.cons p217313 .nil)))) (by decide +kernel)
private theorem p90289 : Nat.Prime 90289 :=
  certified_prime (a:=23) (f:=[(2, 4), (3, 3), (11, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p19 .nil)))) (by decide +kernel)
private theorem p506340713 : Nat.Prime 506340713 :=
  certified_prime (a:=3) (f:=[(2, 3), (701, 1), (90289, 1)]) (.cons p2 (.cons p701 (.cons p90289 .nil))) (by decide +kernel)
private theorem row5624 : Covered 5624 5625 :=
  one (certified_pair (j:=5624) (d:=711) p506339291 p506340713 (by decide +kernel))
private theorem p7034999 : Nat.Prime 7034999 :=
  certified_prime (a:=11) (f:=[(2, 1), (379, 1), (9281, 1)]) (.cons p2 (.cons p379 (.cons p9281 .nil))) (by decide +kernel)
private theorem p506519929 : Nat.Prime 506519929 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (7034999, 1)]) (.cons p2 (.cons p3 (.cons p7034999 .nil))) (by decide +kernel)
private theorem p2063 : Nat.Prime 2063 :=
  certified_prime (a:=5) (f:=[(2, 1), (1031, 1)]) (.cons p2 (.cons p1031 .nil)) (by decide +kernel)
private theorem p506520139 : Nat.Prime 506520139 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (151, 1), (271, 1), (2063, 1)]) (.cons p2 (.cons p3 (.cons p151 (.cons p271 (.cons p2063 .nil))))) (by decide +kernel)
private theorem row5625 : Covered 5625 5626 :=
  one (certified_pair (j:=5625) (d:=105) p506519929 p506520139 (by decide +kernel))
private theorem p17977 : Nat.Prime 17977 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (7, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p107 .nil)))) (by decide +kernel)
private theorem p506699723 : Nat.Prime 506699723 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (829, 1), (17977, 1)]) (.cons p2 (.cons p17 (.cons p829 (.cons p17977 .nil)))) (by decide +kernel)
private theorem p150089 : Nat.Prime 150089 :=
  certified_prime (a:=3) (f:=[(2, 3), (73, 1), (257, 1)]) (.cons p2 (.cons p73 (.cons p257 .nil))) (by decide +kernel)
private theorem p63337559 : Nat.Prime 63337559 :=
  certified_prime (a:=31) (f:=[(2, 1), (211, 1), (150089, 1)]) (.cons p2 (.cons p211 (.cons p150089 .nil))) (by decide +kernel)
private theorem p506700473 : Nat.Prime 506700473 :=
  certified_prime (a:=3) (f:=[(2, 3), (63337559, 1)]) (.cons p2 (.cons p63337559 .nil)) (by decide +kernel)
private theorem row5626 : Covered 5626 5627 :=
  one (certified_pair (j:=5626) (d:=375) p506699723 p506700473 (by decide +kernel))
private theorem p176983 : Nat.Prime 176983 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (2269, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p2269 .nil)))) (by decide +kernel)
private theorem p707933 : Nat.Prime 707933 :=
  certified_prime (a:=2) (f:=[(2, 2), (176983, 1)]) (.cons p2 (.cons p176983 .nil)) (by decide +kernel)
private theorem p506880029 : Nat.Prime 506880029 :=
  certified_prime (a:=2) (f:=[(2, 2), (179, 1), (707933, 1)]) (.cons p2 (.cons p179 (.cons p707933 .nil))) (by decide +kernel)
private theorem p525809 : Nat.Prime 525809 :=
  certified_prime (a:=3) (f:=[(2, 4), (59, 1), (557, 1)]) (.cons p2 (.cons p59 (.cons p557 .nil))) (by decide +kernel)
private theorem p1051619 : Nat.Prime 1051619 :=
  certified_prime (a:=2) (f:=[(2, 1), (525809, 1)]) (.cons p2 (.cons p525809 .nil)) (by decide +kernel)
private theorem p506880359 : Nat.Prime 506880359 :=
  certified_prime (a:=13) (f:=[(2, 1), (241, 1), (1051619, 1)]) (.cons p2 (.cons p241 (.cons p1051619 .nil))) (by decide +kernel)
private theorem row5627 : Covered 5627 5628 :=
  one (certified_pair (j:=5627) (d:=165) p506880029 p506880359 (by decide +kernel))
private theorem p15227 : Nat.Prime 15227 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (331, 1)]) (.cons p2 (.cons p23 (.cons p331 .nil))) (by decide +kernel)
private theorem p761351 : Nat.Prime 761351 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 2), (15227, 1)]) (.cons p2 (.cons p5 (.cons p15227 .nil))) (by decide +kernel)
private theorem p507059767 : Nat.Prime 507059767 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (37, 1), (761351, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p761351 .nil)))) (by decide +kernel)
private theorem p2719 : Nat.Prime 2719 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (151, 1)]) (.cons p2 (.cons p3 (.cons p151 .nil))) (by decide +kernel)
private theorem p27191 : Nat.Prime 27191 :=
  certified_prime (a:=26) (f:=[(2, 1), (5, 1), (2719, 1)]) (.cons p2 (.cons p5 (.cons p2719 .nil))) (by decide +kernel)
private theorem p163147 : Nat.Prime 163147 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (27191, 1)]) (.cons p2 (.cons p3 (.cons p27191 .nil))) (by decide +kernel)
private theorem p507060877 : Nat.Prime 507060877 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (37, 1), (163147, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p37 (.cons p163147 .nil))))) (by decide +kernel)
private theorem row5628 : Covered 5628 5629 :=
  one (certified_pair (j:=5628) (d:=555) p507059767 p507060877 (by decide +kernel))
private theorem p507239951 : Nat.Prime 507239951 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 2), (7, 1), (811, 1), (1787, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p811 (.cons p1787 .nil))))) (by decide +kernel)
private theorem p507241013 : Nat.Prime 507241013 :=
  certified_prime (a:=2) (f:=[(2, 2), (41, 1), (151, 1), (20483, 1)]) (.cons p2 (.cons p41 (.cons p151 (.cons p20483 .nil)))) (by decide +kernel)
private theorem row5629 : Covered 5629 5630 :=
  one (certified_pair (j:=5629) (d:=531) p507239951 p507241013 (by decide +kernel))
private theorem p2087 : Nat.Prime 2087 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (149, 1)]) (.cons p2 (.cons p7 (.cons p149 .nil))) (by decide +kernel)
private theorem p7151 : Nat.Prime 7151 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (11, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p507420659 : Nat.Prime 507420659 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (2087, 1), (7151, 1)]) (.cons p2 (.cons p17 (.cons p2087 (.cons p7151 .nil)))) (by decide +kernel)
private theorem p278191 : Nat.Prime 278191 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (11, 1), (281, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p281 .nil))))) (by decide +kernel)
private theorem p1669147 : Nat.Prime 1669147 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (278191, 1)]) (.cons p2 (.cons p3 (.cons p278191 .nil))) (by decide +kernel)
private theorem p507420689 : Nat.Prime 507420689 :=
  certified_prime (a:=3) (f:=[(2, 4), (19, 1), (1669147, 1)]) (.cons p2 (.cons p19 (.cons p1669147 .nil))) (by decide +kernel)
private theorem row5630 : Covered 5630 5631 :=
  one (certified_pair (j:=5630) (d:=15) p507420659 p507420689 (by decide +kernel))
private theorem p7001 : Nat.Prime 7001 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 3), (7, 1)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p2226319 : Nat.Prime 2226319 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (53, 1), (7001, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p7001 .nil)))) (by decide +kernel)
private theorem p507600733 : Nat.Prime 507600733 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (19, 1), (2226319, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p2226319 .nil)))) (by decide +kernel)
private theorem p1658827 : Nat.Prime 1658827 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (13, 1), (17, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 (.cons p139 .nil))))) (by decide +kernel)
private theorem p507601063 : Nat.Prime 507601063 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (17, 1), (1658827, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p1658827 .nil)))) (by decide +kernel)
private theorem row5631 : Covered 5631 5632 :=
  one (certified_pair (j:=5631) (d:=165) p507600733 p507601063 (by decide +kernel))

theorem block5120 : Covered 5120 5632 :=
  (join (join (join (join (join (join (join (join (join row5120 row5121) (join row5122 row5123)) (join (join row5124 row5125) (join row5126 row5127))) (join (join (join row5128 row5129) (join row5130 row5131)) (join (join row5132 row5133) (join row5134 row5135)))) (join (join (join (join row5136 row5137) (join row5138 row5139)) (join (join row5140 row5141) (join row5142 row5143))) (join (join (join row5144 row5145) (join row5146 row5147)) (join (join row5148 row5149) (join row5150 row5151))))) (join (join (join (join (join row5152 row5153) (join row5154 row5155)) (join (join row5156 row5157) (join row5158 row5159))) (join (join (join row5160 row5161) (join row5162 row5163)) (join (join row5164 row5165) (join row5166 row5167)))) (join (join (join (join row5168 row5169) (join row5170 row5171)) (join (join row5172 row5173) (join row5174 row5175))) (join (join (join row5176 row5177) (join row5178 row5179)) (join (join row5180 row5181) (join row5182 row5183)))))) (join (join (join (join (join (join row5184 row5185) (join row5186 row5187)) (join (join row5188 row5189) (join row5190 row5191))) (join (join (join row5192 row5193) (join row5194 row5195)) (join (join row5196 row5197) (join row5198 row5199)))) (join (join (join (join row5200 row5201) (join row5202 row5203)) (join (join row5204 row5205) (join row5206 row5207))) (join (join (join row5208 row5209) (join row5210 row5211)) (join (join row5212 row5213) (join row5214 row5215))))) (join (join (join (join (join row5216 row5217) (join row5218 row5219)) (join (join row5220 row5221) (join row5222 row5223))) (join (join (join row5224 row5225) (join row5226 row5227)) (join (join row5228 row5229) (join row5230 row5231)))) (join (join (join (join row5232 row5233) (join row5234 row5235)) (join (join row5236 row5237) (join row5238 row5239))) (join (join (join row5240 row5241) (join row5242 row5243)) (join (join row5244 row5245) (join row5246 row5247))))))) (join (join (join (join (join (join (join row5248 row5249) (join row5250 row5251)) (join (join row5252 row5253) (join row5254 row5255))) (join (join (join row5256 row5257) (join row5258 row5259)) (join (join row5260 row5261) (join row5262 row5263)))) (join (join (join (join row5264 row5265) (join row5266 row5267)) (join (join row5268 row5269) (join row5270 row5271))) (join (join (join row5272 row5273) (join row5274 row5275)) (join (join row5276 row5277) (join row5278 row5279))))) (join (join (join (join (join row5280 row5281) (join row5282 row5283)) (join (join row5284 row5285) (join row5286 row5287))) (join (join (join row5288 row5289) (join row5290 row5291)) (join (join row5292 row5293) (join row5294 row5295)))) (join (join (join (join row5296 row5297) (join row5298 row5299)) (join (join row5300 row5301) (join row5302 row5303))) (join (join (join row5304 row5305) (join row5306 row5307)) (join (join row5308 row5309) (join row5310 row5311)))))) (join (join (join (join (join (join row5312 row5313) (join row5314 row5315)) (join (join row5316 row5317) (join row5318 row5319))) (join (join (join row5320 row5321) (join row5322 row5323)) (join (join row5324 row5325) (join row5326 row5327)))) (join (join (join (join row5328 row5329) (join row5330 row5331)) (join (join row5332 row5333) (join row5334 row5335))) (join (join (join row5336 row5337) (join row5338 row5339)) (join (join row5340 row5341) (join row5342 row5343))))) (join (join (join (join (join row5344 row5345) (join row5346 row5347)) (join (join row5348 row5349) (join row5350 row5351))) (join (join (join row5352 row5353) (join row5354 row5355)) (join (join row5356 row5357) (join row5358 row5359)))) (join (join (join (join row5360 row5361) (join row5362 row5363)) (join (join row5364 row5365) (join row5366 row5367))) (join (join (join row5368 row5369) (join row5370 row5371)) (join (join row5372 row5373) (join row5374 row5375)))))))) (join (join (join (join (join (join (join (join row5376 row5377) (join row5378 row5379)) (join (join row5380 row5381) (join row5382 row5383))) (join (join (join row5384 row5385) (join row5386 row5387)) (join (join row5388 row5389) (join row5390 row5391)))) (join (join (join (join row5392 row5393) (join row5394 row5395)) (join (join row5396 row5397) (join row5398 row5399))) (join (join (join row5400 row5401) (join row5402 row5403)) (join (join row5404 row5405) (join row5406 row5407))))) (join (join (join (join (join row5408 row5409) (join row5410 row5411)) (join (join row5412 row5413) (join row5414 row5415))) (join (join (join row5416 row5417) (join row5418 row5419)) (join (join row5420 row5421) (join row5422 row5423)))) (join (join (join (join row5424 row5425) (join row5426 row5427)) (join (join row5428 row5429) (join row5430 row5431))) (join (join (join row5432 row5433) (join row5434 row5435)) (join (join row5436 row5437) (join row5438 row5439)))))) (join (join (join (join (join (join row5440 row5441) (join row5442 row5443)) (join (join row5444 row5445) (join row5446 row5447))) (join (join (join row5448 row5449) (join row5450 row5451)) (join (join row5452 row5453) (join row5454 row5455)))) (join (join (join (join row5456 row5457) (join row5458 row5459)) (join (join row5460 row5461) (join row5462 row5463))) (join (join (join row5464 row5465) (join row5466 row5467)) (join (join row5468 row5469) (join row5470 row5471))))) (join (join (join (join (join row5472 row5473) (join row5474 row5475)) (join (join row5476 row5477) (join row5478 row5479))) (join (join (join row5480 row5481) (join row5482 row5483)) (join (join row5484 row5485) (join row5486 row5487)))) (join (join (join (join row5488 row5489) (join row5490 row5491)) (join (join row5492 row5493) (join row5494 row5495))) (join (join (join row5496 row5497) (join row5498 row5499)) (join (join row5500 row5501) (join row5502 row5503))))))) (join (join (join (join (join (join (join row5504 row5505) (join row5506 row5507)) (join (join row5508 row5509) (join row5510 row5511))) (join (join (join row5512 row5513) (join row5514 row5515)) (join (join row5516 row5517) (join row5518 row5519)))) (join (join (join (join row5520 row5521) (join row5522 row5523)) (join (join row5524 row5525) (join row5526 row5527))) (join (join (join row5528 row5529) (join row5530 row5531)) (join (join row5532 row5533) (join row5534 row5535))))) (join (join (join (join (join row5536 row5537) (join row5538 row5539)) (join (join row5540 row5541) (join row5542 row5543))) (join (join (join row5544 row5545) (join row5546 row5547)) (join (join row5548 row5549) (join row5550 row5551)))) (join (join (join (join row5552 row5553) (join row5554 row5555)) (join (join row5556 row5557) (join row5558 row5559))) (join (join (join row5560 row5561) (join row5562 row5563)) (join (join row5564 row5565) (join row5566 row5567)))))) (join (join (join (join (join (join row5568 row5569) (join row5570 row5571)) (join (join row5572 row5573) (join row5574 row5575))) (join (join (join row5576 row5577) (join row5578 row5579)) (join (join row5580 row5581) (join row5582 row5583)))) (join (join (join (join row5584 row5585) (join row5586 row5587)) (join (join row5588 row5589) (join row5590 row5591))) (join (join (join row5592 row5593) (join row5594 row5595)) (join (join row5596 row5597) (join row5598 row5599))))) (join (join (join (join (join row5600 row5601) (join row5602 row5603)) (join (join row5604 row5605) (join row5606 row5607))) (join (join (join row5608 row5609) (join row5610 row5611)) (join (join row5612 row5613) (join row5614 row5615)))) (join (join (join (join row5616 row5617) (join row5618 row5619)) (join (join row5620 row5621) (join row5622 row5623))) (join (join (join row5624 row5625) (join row5626 row5627)) (join (join row5628 row5629) (join row5630 row5631)))))))))

end Erdos470PrimePairs.Finite
