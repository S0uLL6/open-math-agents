module
public import PairLucas

public section
namespace Erdos470PrimePairs.Finite

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

private theorem p2 : Nat.Prime 2 := by norm_num
private theorem p3 : Nat.Prime 3 := by norm_num
private theorem p5 : Nat.Prime 5 := by norm_num
private theorem p13 : Nat.Prime 13 := by norm_num
private theorem p131 : Nat.Prime 131 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p401 : Nat.Prime 401 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 2)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p3151861 : Nat.Prime 3151861 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (131, 1), (401, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p131 (.cons p401 .nil))))) (by decide +kernel)
private theorem p37822333 : Nat.Prime 37822333 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (3151861, 1)]) (.cons p2 (.cons p3 (.cons p3151861 .nil))) (by decide +kernel)
private theorem p43 : Nat.Prime 43 := by norm_num
private theorem p173 : Nat.Prime 173 :=
  certified_prime (a:=2) (f:=[(2, 2), (43, 1)]) (.cons p2 (.cons p43 .nil)) (by decide +kernel)
private theorem p11 : Nat.Prime 11 := by norm_num
private theorem p23 : Nat.Prime 23 := by norm_num
private theorem p6073 : Nat.Prime 6073 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (11, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p23 .nil)))) (by decide +kernel)
private theorem p2101259 : Nat.Prime 2101259 :=
  certified_prime (a:=2) (f:=[(2, 1), (173, 1), (6073, 1)]) (.cons p2 (.cons p173 (.cons p6073 .nil))) (by decide +kernel)
private theorem p37822663 : Nat.Prime 37822663 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (2101259, 1)]) (.cons p2 (.cons p3 (.cons p2101259 .nil))) (by decide +kernel)
private theorem row1536 : Covered 1536 1537 :=
  one (certified_pair (j:=1536) (d:=165) p37822333 p37822663 (by decide +kernel))
private theorem p61 : Nat.Prime 61 := by norm_num
private theorem p97 : Nat.Prime 97 := by norm_num
private theorem p23669 : Nat.Prime 23669 :=
  certified_prime (a:=2) (f:=[(2, 2), (61, 1), (97, 1)]) (.cons p2 (.cons p61 (.cons p97 .nil))) (by decide +kernel)
private theorem p47339 : Nat.Prime 47339 :=
  certified_prime (a:=2) (f:=[(2, 1), (23669, 1)]) (.cons p2 (.cons p23669 .nil)) (by decide +kernel)
private theorem p37871201 : Nat.Prime 37871201 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 2), (47339, 1)]) (.cons p2 (.cons p5 (.cons p47339 .nil))) (by decide +kernel)
private theorem p7 : Nat.Prime 7 := by norm_num
private theorem p17 : Nat.Prime 17 := by norm_num
private theorem p113 : Nat.Prime 113 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p227 : Nat.Prime 227 :=
  certified_prime (a:=2) (f:=[(2, 1), (113, 1)]) (.cons p2 (.cons p113 .nil)) (by decide +kernel)
private theorem p701 : Nat.Prime 701 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (7, 1)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p37872227 : Nat.Prime 37872227 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (17, 1), (227, 1), (701, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p227 (.cons p701 .nil))))) (by decide +kernel)
private theorem row1537 : Covered 1537 1538 :=
  one (certified_pair (j:=1537) (d:=513) p37871201 p37872227 (by decide +kernel))
private theorem p19 : Nat.Prime 19 := by norm_num
private theorem p761 : Nat.Prime 761 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (19, 1)]) (.cons p2 (.cons p5 (.cons p19 .nil))) (by decide +kernel)
private theorem p9133 : Nat.Prime 9133 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (761, 1)]) (.cons p2 (.cons p3 (.cons p761 .nil))) (by decide +kernel)
private theorem p109597 : Nat.Prime 109597 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (9133, 1)]) (.cons p2 (.cons p3 (.cons p9133 .nil))) (by decide +kernel)
private theorem p37920563 : Nat.Prime 37920563 :=
  certified_prime (a:=2) (f:=[(2, 1), (173, 1), (109597, 1)]) (.cons p2 (.cons p173 (.cons p109597 .nil))) (by decide +kernel)
private theorem p14813 : Nat.Prime 14813 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (23, 2)]) (.cons p2 (.cons p7 (.cons p23 .nil))) (by decide +kernel)
private theorem p474017 : Nat.Prime 474017 :=
  certified_prime (a:=3) (f:=[(2, 5), (14813, 1)]) (.cons p2 (.cons p14813 .nil)) (by decide +kernel)
private theorem p37921361 : Nat.Prime 37921361 :=
  certified_prime (a:=6) (f:=[(2, 4), (5, 1), (474017, 1)]) (.cons p2 (.cons p5 (.cons p474017 .nil))) (by decide +kernel)
private theorem row1538 : Covered 1538 1539 :=
  one (certified_pair (j:=1538) (d:=399) p37920563 p37921361 (by decide +kernel))
private theorem p157 : Nat.Prime 157 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p73 : Nat.Prime 73 := by norm_num
private theorem p3359 : Nat.Prime 3359 :=
  certified_prime (a:=11) (f:=[(2, 1), (23, 1), (73, 1)]) (.cons p2 (.cons p23 (.cons p73 .nil))) (by decide +kernel)
private theorem p37970137 : Nat.Prime 37970137 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (157, 1), (3359, 1)]) (.cons p2 (.cons p3 (.cons p157 (.cons p3359 .nil)))) (by decide +kernel)
private theorem p41 : Nat.Prime 41 := by norm_num
private theorem p154351 : Nat.Prime 154351 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 2), (7, 3)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p37970347 : Nat.Prime 37970347 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (41, 1), (154351, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p154351 .nil)))) (by decide +kernel)
private theorem row1539 : Covered 1539 1540 :=
  one (certified_pair (j:=1539) (d:=105) p37970137 p37970347 (by decide +kernel))
private theorem p83 : Nat.Prime 83 := by norm_num
private theorem p32719 : Nat.Prime 32719 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (19, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p41 .nil))))) (by decide +kernel)
private theorem p38019479 : Nat.Prime 38019479 :=
  certified_prime (a:=14) (f:=[(2, 1), (7, 1), (83, 1), (32719, 1)]) (.cons p2 (.cons p7 (.cons p83 (.cons p32719 .nil)))) (by decide +kernel)
private theorem p29 : Nat.Prime 29 := by norm_num
private theorem p571 : Nat.Prime 571 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p231827 : Nat.Prime 231827 :=
  certified_prime (a:=6) (f:=[(2, 1), (7, 1), (29, 1), (571, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p571 .nil)))) (by decide +kernel)
private theorem p38019629 : Nat.Prime 38019629 :=
  certified_prime (a:=2) (f:=[(2, 2), (41, 1), (231827, 1)]) (.cons p2 (.cons p41 (.cons p231827 .nil))) (by decide +kernel)
private theorem row1540 : Covered 1540 1541 :=
  one (certified_pair (j:=1540) (d:=75) p38019479 p38019629 (by decide +kernel))
private theorem p13001 : Nat.Prime 13001 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 3), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p26003 : Nat.Prime 26003 :=
  certified_prime (a:=2) (f:=[(2, 1), (13001, 1)]) (.cons p2 (.cons p13001 .nil)) (by decide +kernel)
private theorem p9517099 : Nat.Prime 9517099 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (61, 1), (26003, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p26003 .nil)))) (by decide +kernel)
private theorem p38068397 : Nat.Prime 38068397 :=
  certified_prime (a:=2) (f:=[(2, 2), (9517099, 1)]) (.cons p2 (.cons p9517099 .nil)) (by decide +kernel)
private theorem p59 : Nat.Prime 59 := by norm_num
private theorem p277 : Nat.Prime 277 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p1663 : Nat.Prime 1663 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (277, 1)]) (.cons p2 (.cons p3 (.cons p277 .nil))) (by decide +kernel)
private theorem p19034699 : Nat.Prime 19034699 :=
  certified_prime (a:=2) (f:=[(2, 1), (59, 1), (97, 1), (1663, 1)]) (.cons p2 (.cons p59 (.cons p97 (.cons p1663 .nil)))) (by decide +kernel)
private theorem p38069399 : Nat.Prime 38069399 :=
  certified_prime (a:=7) (f:=[(2, 1), (19034699, 1)]) (.cons p2 (.cons p19034699 .nil)) (by decide +kernel)
private theorem row1541 : Covered 1541 1542 :=
  one (certified_pair (j:=1541) (d:=501) p38068397 p38069399 (by decide +kernel))
private theorem p233 : Nat.Prime 233 :=
  certified_prime (a:=3) (f:=[(2, 3), (29, 1)]) (.cons p2 (.cons p29 .nil)) (by decide +kernel)
private theorem p71 : Nat.Prime 71 := by norm_num
private theorem p13633 : Nat.Prime 13633 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p71 .nil))) (by decide +kernel)
private theorem p38117869 : Nat.Prime 38117869 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (233, 1), (13633, 1)]) (.cons p2 (.cons p3 (.cons p233 (.cons p13633 .nil)))) (by decide +kernel)
private theorem p181 : Nat.Prime 181 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p488701 : Nat.Prime 488701 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 3), (5, 2), (181, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p181 .nil)))) (by decide +kernel)
private theorem p38118679 : Nat.Prime 38118679 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (488701, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p488701 .nil)))) (by decide +kernel)
private theorem row1542 : Covered 1542 1543 :=
  one (certified_pair (j:=1542) (d:=405) p38117869 p38118679 (by decide +kernel))
private theorem p47 : Nat.Prime 47 := by norm_num
private theorem p151 : Nat.Prime 151 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p2689 : Nat.Prime 2689 :=
  certified_prime (a:=19) (f:=[(2, 7), (3, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p38167667 : Nat.Prime 38167667 :=
  certified_prime (a:=2) (f:=[(2, 1), (47, 1), (151, 1), (2689, 1)]) (.cons p2 (.cons p47 (.cons p151 (.cons p2689 .nil)))) (by decide +kernel)
private theorem p31 : Nat.Prime 31 := by norm_num
private theorem p229 : Nat.Prime 229 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p19 .nil))) (by decide +kernel)
private theorem p10993 : Nat.Prime 10993 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (229, 1)]) (.cons p2 (.cons p3 (.cons p229 .nil))) (by decide +kernel)
private theorem p38167697 : Nat.Prime 38167697 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (31, 1), (10993, 1)]) (.cons p2 (.cons p7 (.cons p31 (.cons p10993 .nil)))) (by decide +kernel)
private theorem row1543 : Covered 1543 1544 :=
  one (certified_pair (j:=1543) (d:=15) p38167667 p38167697 (by decide +kernel))
private theorem p79 : Nat.Prime 79 := by norm_num
private theorem p127 : Nat.Prime 127 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p3557 : Nat.Prime 3557 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (127, 1)]) (.cons p2 (.cons p7 (.cons p127 .nil))) (by decide +kernel)
private theorem p241877 : Nat.Prime 241877 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (3557, 1)]) (.cons p2 (.cons p17 (.cons p3557 .nil))) (by decide +kernel)
private theorem p38216567 : Nat.Prime 38216567 :=
  certified_prime (a:=5) (f:=[(2, 1), (79, 1), (241877, 1)]) (.cons p2 (.cons p79 (.cons p241877 .nil))) (by decide +kernel)
private theorem p677 : Nat.Prime 677 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 2)]) (.cons p2 (.cons p13 .nil)) (by decide +kernel)
private theorem p16249 : Nat.Prime 16249 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 1), (677, 1)]) (.cons p2 (.cons p3 (.cons p677 .nil))) (by decide +kernel)
private theorem p1364917 : Nat.Prime 1364917 :=
  certified_prime (a:=13) (f:=[(2, 2), (3, 1), (7, 1), (16249, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p16249 .nil)))) (by decide +kernel)
private theorem p38217677 : Nat.Prime 38217677 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (1364917, 1)]) (.cons p2 (.cons p7 (.cons p1364917 .nil))) (by decide +kernel)
private theorem row1544 : Covered 1544 1545 :=
  one (certified_pair (j:=1544) (d:=555) p38216567 p38217677 (by decide +kernel))
private theorem p293 : Nat.Prime 293 :=
  certified_prime (a:=2) (f:=[(2, 2), (73, 1)]) (.cons p2 (.cons p73 .nil)) (by decide +kernel)
private theorem p5441 : Nat.Prime 5441 :=
  certified_prime (a:=3) (f:=[(2, 6), (5, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p17 .nil))) (by decide +kernel)
private theorem p10883 : Nat.Prime 10883 :=
  certified_prime (a:=2) (f:=[(2, 1), (5441, 1)]) (.cons p2 (.cons p5441 .nil)) (by decide +kernel)
private theorem p21767 : Nat.Prime 21767 :=
  certified_prime (a:=5) (f:=[(2, 1), (10883, 1)]) (.cons p2 (.cons p10883 .nil)) (by decide +kernel)
private theorem p38266387 : Nat.Prime 38266387 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (293, 1), (21767, 1)]) (.cons p2 (.cons p3 (.cons p293 (.cons p21767 .nil)))) (by decide +kernel)
private theorem p37 : Nat.Prime 37 := by norm_num
private theorem p223 : Nat.Prime 223 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p37 .nil))) (by decide +kernel)
private theorem p38266801 : Nat.Prime 38266801 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 2), (11, 1), (13, 1), (223, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p13 (.cons p223 .nil)))))) (by decide +kernel)
private theorem row1545 : Covered 1545 1546 :=
  one (certified_pair (j:=1545) (d:=207) p38266387 p38266801 (by decide +kernel))
private theorem p119737 : Nat.Prime 119737 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 2), (1663, 1)]) (.cons p2 (.cons p3 (.cons p1663 .nil))) (by decide +kernel)
private theorem p19157921 : Nat.Prime 19157921 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (119737, 1)]) (.cons p2 (.cons p5 (.cons p119737 .nil))) (by decide +kernel)
private theorem p38315843 : Nat.Prime 38315843 :=
  certified_prime (a:=2) (f:=[(2, 1), (19157921, 1)]) (.cons p2 (.cons p19157921 .nil)) (by decide +kernel)
private theorem p373 : Nat.Prime 373 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p1493 : Nat.Prime 1493 :=
  certified_prime (a:=2) (f:=[(2, 2), (373, 1)]) (.cons p2 (.cons p373 .nil)) (by decide +kernel)
private theorem p38316353 : Nat.Prime 38316353 :=
  certified_prime (a:=3) (f:=[(2, 6), (401, 1), (1493, 1)]) (.cons p2 (.cons p401 (.cons p1493 .nil))) (by decide +kernel)
private theorem row1546 : Covered 1546 1547 :=
  one (certified_pair (j:=1546) (d:=255) p38315843 p38316353 (by decide +kernel))
private theorem p349 : Nat.Prime 349 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p38365571 : Nat.Prime 38365571 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (349, 1), (10993, 1)]) (.cons p2 (.cons p5 (.cons p349 (.cons p10993 .nil)))) (by decide +kernel)
private theorem p74933 : Nat.Prime 74933 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (13, 1), (131, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p131 .nil)))) (by decide +kernel)
private theorem p38365697 : Nat.Prime 38365697 :=
  certified_prime (a:=3) (f:=[(2, 9), (74933, 1)]) (.cons p2 (.cons p74933 .nil)) (by decide +kernel)
private theorem row1547 : Covered 1547 1548 :=
  one (certified_pair (j:=1547) (d:=63) p38365571 p38365697 (by decide +kernel))
private theorem p197 : Nat.Prime 197 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p246251 : Nat.Prime 246251 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 4), (197, 1)]) (.cons p2 (.cons p5 (.cons p197 .nil))) (by decide +kernel)
private theorem p6402527 : Nat.Prime 6402527 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (246251, 1)]) (.cons p2 (.cons p13 (.cons p246251 .nil))) (by decide +kernel)
private theorem p38415163 : Nat.Prime 38415163 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (6402527, 1)]) (.cons p2 (.cons p3 (.cons p6402527 .nil))) (by decide +kernel)
private theorem p523 : Nat.Prime 523 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p6277 : Nat.Prime 6277 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (523, 1)]) (.cons p2 (.cons p3 (.cons p523 .nil))) (by decide +kernel)
private theorem p38415241 : Nat.Prime 38415241 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (5, 1), (17, 1), (6277, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p6277 .nil))))) (by decide +kernel)
private theorem row1548 : Covered 1548 1549 :=
  one (certified_pair (j:=1548) (d:=39) p38415163 p38415241 (by decide +kernel))
private theorem p317 : Nat.Prime 317 :=
  certified_prime (a:=2) (f:=[(2, 2), (79, 1)]) (.cons p2 (.cons p79 .nil)) (by decide +kernel)
private theorem p337 : Nat.Prime 337 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p6067 : Nat.Prime 6067 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (337, 1)]) (.cons p2 (.cons p3 (.cons p337 .nil))) (by decide +kernel)
private theorem p38464781 : Nat.Prime 38464781 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (317, 1), (6067, 1)]) (.cons p2 (.cons p5 (.cons p317 (.cons p6067 .nil)))) (by decide +kernel)
private theorem p1748401 : Nat.Prime 1748401 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (5, 2), (31, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 (.cons p47 .nil))))) (by decide +kernel)
private theorem p38464823 : Nat.Prime 38464823 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (1748401, 1)]) (.cons p2 (.cons p11 (.cons p1748401 .nil))) (by decide +kernel)
private theorem row1549 : Covered 1549 1550 :=
  one (certified_pair (j:=1549) (d:=21) p38464781 p38464823 (by decide +kernel))
private theorem p89 : Nat.Prime 89 := by norm_num
private theorem p740659 : Nat.Prime 740659 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (19, 1), (73, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p73 (.cons p89 .nil))))) (by decide +kernel)
private theorem p38514269 : Nat.Prime 38514269 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (740659, 1)]) (.cons p2 (.cons p13 (.cons p740659 .nil))) (by decide +kernel)
private theorem p659 : Nat.Prime 659 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (47, 1)]) (.cons p2 (.cons p7 (.cons p47 .nil))) (by decide +kernel)
private theorem p769 : Nat.Prime 769 :=
  certified_prime (a:=11) (f:=[(2, 8), (3, 1)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p19257299 : Nat.Prime 19257299 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (659, 1), (769, 1)]) (.cons p2 (.cons p19 (.cons p659 (.cons p769 .nil)))) (by decide +kernel)
private theorem p38514599 : Nat.Prime 38514599 :=
  certified_prime (a:=7) (f:=[(2, 1), (19257299, 1)]) (.cons p2 (.cons p19257299 .nil)) (by decide +kernel)
private theorem row1550 : Covered 1550 1551 :=
  one (certified_pair (j:=1550) (d:=165) p38514269 p38514599 (by decide +kernel))
private theorem p1483 : Nat.Prime 1483 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 .nil)))) (by decide +kernel)
private theorem p38563933 : Nat.Prime 38563933 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (197, 1), (1483, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p197 (.cons p1483 .nil))))) (by decide +kernel)
private theorem p67 : Nat.Prime 67 := by norm_num
private theorem p38564263 : Nat.Prime 38564263 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (11, 1), (17, 1), (19, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 (.cons p19 (.cons p67 .nil)))))) (by decide +kernel)
private theorem row1551 : Covered 1551 1552 :=
  one (certified_pair (j:=1551) (d:=165) p38563933 p38564263 (by decide +kernel))
private theorem p1567 : Nat.Prime 1567 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p25073 : Nat.Prime 25073 :=
  certified_prime (a:=3) (f:=[(2, 4), (1567, 1)]) (.cons p2 (.cons p1567 .nil)) (by decide +kernel)
private theorem p50147 : Nat.Prime 50147 :=
  certified_prime (a:=2) (f:=[(2, 1), (25073, 1)]) (.cons p2 (.cons p25073 .nil)) (by decide +kernel)
private theorem p38613191 : Nat.Prime 38613191 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (11, 1), (50147, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p50147 .nil))))) (by decide +kernel)
private theorem p101 : Nat.Prime 101 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p536311 : Nat.Prime 536311 :=
  certified_prime (a:=33) (f:=[(2, 1), (3, 2), (5, 1), (59, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p59 (.cons p101 .nil))))) (by decide +kernel)
private theorem p9653599 : Nat.Prime 9653599 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (536311, 1)]) (.cons p2 (.cons p3 (.cons p536311 .nil))) (by decide +kernel)
private theorem p38614397 : Nat.Prime 38614397 :=
  certified_prime (a:=2) (f:=[(2, 2), (9653599, 1)]) (.cons p2 (.cons p9653599 .nil)) (by decide +kernel)
private theorem row1552 : Covered 1552 1553 :=
  one (certified_pair (j:=1552) (d:=603) p38613191 p38614397 (by decide +kernel))
private theorem p53 : Nat.Prime 53 := by norm_num
private theorem p107 : Nat.Prime 107 :=
  certified_prime (a:=2) (f:=[(2, 1), (53, 1)]) (.cons p2 (.cons p53 .nil)) (by decide +kernel)
private theorem p38663381 : Nat.Prime 38663381 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (7, 1), (29, 1), (89, 1), (107, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p29 (.cons p89 (.cons p107 .nil)))))) (by decide +kernel)
private theorem p997 : Nat.Prime 997 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p83 .nil))) (by decide +kernel)
private theorem p19331831 : Nat.Prime 19331831 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (277, 1), (997, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p277 (.cons p997 .nil))))) (by decide +kernel)
private theorem p38663663 : Nat.Prime 38663663 :=
  certified_prime (a:=5) (f:=[(2, 1), (19331831, 1)]) (.cons p2 (.cons p19331831 .nil)) (by decide +kernel)
private theorem row1553 : Covered 1553 1554 :=
  one (certified_pair (j:=1553) (d:=141) p38663381 p38663663 (by decide +kernel))
private theorem p631 : Nat.Prime 631 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p7573 : Nat.Prime 7573 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (631, 1)]) (.cons p2 (.cons p3 (.cons p631 .nil))) (by decide +kernel)
private theorem p38713177 : Nat.Prime 38713177 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (71, 1), (7573, 1)]) (.cons p2 (.cons p3 (.cons p71 (.cons p7573 .nil)))) (by decide +kernel)
private theorem p491 : Nat.Prime 491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 2)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p193 : Nat.Prime 193 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p773 : Nat.Prime 773 :=
  certified_prime (a:=2) (f:=[(2, 2), (193, 1)]) (.cons p2 (.cons p193 .nil)) (by decide +kernel)
private theorem p38713387 : Nat.Prime 38713387 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (491, 1), (773, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p491 (.cons p773 .nil))))) (by decide +kernel)
private theorem row1554 : Covered 1554 1555 :=
  one (certified_pair (j:=1554) (d:=105) p38713177 p38713387 (by decide +kernel))
private theorem p509 : Nat.Prime 509 :=
  certified_prime (a:=2) (f:=[(2, 2), (127, 1)]) (.cons p2 (.cons p127 .nil)) (by decide +kernel)
private theorem p38762387 : Nat.Prime 38762387 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (29, 1), (101, 1), (509, 1)]) (.cons p2 (.cons p13 (.cons p29 (.cons p101 (.cons p509 .nil))))) (by decide +kernel)
private theorem p3461 : Nat.Prime 3461 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (173, 1)]) (.cons p2 (.cons p5 (.cons p173 .nil))) (by decide +kernel)
private theorem p69221 : Nat.Prime 69221 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (3461, 1)]) (.cons p2 (.cons p5 (.cons p3461 .nil))) (by decide +kernel)
private theorem p38763761 : Nat.Prime 38763761 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (7, 1), (69221, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p69221 .nil)))) (by decide +kernel)
private theorem row1555 : Covered 1555 1556 :=
  one (certified_pair (j:=1555) (d:=687) p38762387 p38763761 (by decide +kernel))
private theorem p457 : Nat.Prime 457 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p19 .nil))) (by decide +kernel)
private theorem p1327 : Nat.Prime 1327 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 .nil)))) (by decide +kernel)
private theorem p38812097 : Nat.Prime 38812097 :=
  certified_prime (a:=3) (f:=[(2, 6), (457, 1), (1327, 1)]) (.cons p2 (.cons p457 (.cons p1327 .nil))) (by decide +kernel)
private theorem p7001 : Nat.Prime 7001 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 3), (7, 1)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p252037 : Nat.Prime 252037 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (7001, 1)]) (.cons p2 (.cons p3 (.cons p7001 .nil))) (by decide +kernel)
private theorem p38813699 : Nat.Prime 38813699 :=
  certified_prime (a:=6) (f:=[(2, 1), (7, 1), (11, 1), (252037, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p252037 .nil)))) (by decide +kernel)
private theorem row1556 : Covered 1556 1557 :=
  one (certified_pair (j:=1556) (d:=801) p38812097 p38813699 (by decide +kernel))
private theorem p487 : Nat.Prime 487 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 5)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p38862601 : Nat.Prime 38862601 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (5, 2), (7, 1), (19, 1), (487, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p19 (.cons p487 .nil)))))) (by decide +kernel)
private theorem p1489 : Nat.Prime 1489 :=
  certified_prime (a:=14) (f:=[(2, 4), (3, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p6477151 : Nat.Prime 6477151 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (29, 1), (1489, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p1489 .nil))))) (by decide +kernel)
private theorem p38862907 : Nat.Prime 38862907 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (6477151, 1)]) (.cons p2 (.cons p3 (.cons p6477151 .nil))) (by decide +kernel)
private theorem row1557 : Covered 1557 1558 :=
  one (certified_pair (j:=1557) (d:=153) p38862601 p38862907 (by decide +kernel))
private theorem p379 : Nat.Prime 379 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p4549 : Nat.Prime 4549 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (379, 1)]) (.cons p2 (.cons p3 (.cons p379 .nil))) (by decide +kernel)
private theorem p38912147 : Nat.Prime 38912147 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (13, 1), (47, 1), (4549, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p47 (.cons p4549 .nil))))) (by decide +kernel)
private theorem p307 : Nat.Prime 307 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p143063 : Nat.Prime 143063 :=
  certified_prime (a:=5) (f:=[(2, 1), (233, 1), (307, 1)]) (.cons p2 (.cons p233 (.cons p307 .nil))) (by decide +kernel)
private theorem p38913137 : Nat.Prime 38913137 :=
  certified_prime (a:=3) (f:=[(2, 4), (17, 1), (143063, 1)]) (.cons p2 (.cons p17 (.cons p143063 .nil))) (by decide +kernel)
private theorem row1558 : Covered 1558 1559 :=
  one (certified_pair (j:=1558) (d:=495) p38912147 p38913137 (by decide +kernel))
private theorem p1303 : Nat.Prime 1303 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (7, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 .nil)))) (by decide +kernel)
private theorem p14951 : Nat.Prime 14951 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 2), (13, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p23 .nil)))) (by decide +kernel)
private theorem p38962307 : Nat.Prime 38962307 :=
  certified_prime (a:=2) (f:=[(2, 1), (1303, 1), (14951, 1)]) (.cons p2 (.cons p1303 (.cons p14951 .nil))) (by decide +kernel)
private theorem p3539 : Nat.Prime 3539 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (61, 1)]) (.cons p2 (.cons p29 (.cons p61 .nil))) (by decide +kernel)
private theorem p7079 : Nat.Prime 7079 :=
  certified_prime (a:=7) (f:=[(2, 1), (3539, 1)]) (.cons p2 (.cons p3539 .nil)) (by decide +kernel)
private theorem p38962817 : Nat.Prime 38962817 :=
  certified_prime (a:=3) (f:=[(2, 7), (43, 1), (7079, 1)]) (.cons p2 (.cons p43 (.cons p7079 .nil))) (by decide +kernel)
private theorem row1559 : Covered 1559 1560 :=
  one (certified_pair (j:=1559) (d:=255) p38962307 p38962817 (by decide +kernel))
private theorem p109 : Nat.Prime 109 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 3)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p1657 : Nat.Prime 1657 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p39012409 : Nat.Prime 39012409 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 3), (109, 1), (1657, 1)]) (.cons p2 (.cons p3 (.cons p109 (.cons p1657 .nil)))) (by decide +kernel)
private theorem p271 : Nat.Prime 271 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p1499 : Nat.Prime 1499 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (107, 1)]) (.cons p2 (.cons p7 (.cons p107 .nil))) (by decide +kernel)
private theorem p2999 : Nat.Prime 2999 :=
  certified_prime (a:=17) (f:=[(2, 1), (1499, 1)]) (.cons p2 (.cons p1499 .nil)) (by decide +kernel)
private theorem p23993 : Nat.Prime 23993 :=
  certified_prime (a:=3) (f:=[(2, 3), (2999, 1)]) (.cons p2 (.cons p2999 .nil)) (by decide +kernel)
private theorem p39012619 : Nat.Prime 39012619 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (271, 1), (23993, 1)]) (.cons p2 (.cons p3 (.cons p271 (.cons p23993 .nil)))) (by decide +kernel)
private theorem row1560 : Covered 1560 1561 :=
  one (certified_pair (j:=1560) (d:=105) p39012409 p39012619 (by decide +kernel))
private theorem p13921 : Nat.Prime 13921 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (5, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 .nil)))) (by decide +kernel)
private theorem p39062327 : Nat.Prime 39062327 :=
  certified_prime (a:=5) (f:=[(2, 1), (23, 1), (61, 1), (13921, 1)]) (.cons p2 (.cons p23 (.cons p61 (.cons p13921 .nil)))) (by decide +kernel)
private theorem p467 : Nat.Prime 467 :=
  certified_prime (a:=2) (f:=[(2, 1), (233, 1)]) (.cons p2 (.cons p233 .nil)) (by decide +kernel)
private theorem p14011 : Nat.Prime 14011 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (467, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p467 .nil)))) (by decide +kernel)
private theorem p39062669 : Nat.Prime 39062669 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (41, 1), (14011, 1)]) (.cons p2 (.cons p17 (.cons p41 (.cons p14011 .nil)))) (by decide +kernel)
private theorem row1561 : Covered 1561 1562 :=
  one (certified_pair (j:=1561) (d:=171) p39062327 p39062669 (by decide +kernel))
private theorem p149 : Nat.Prime 149 :=
  certified_prime (a:=2) (f:=[(2, 2), (37, 1)]) (.cons p2 (.cons p37 .nil)) (by decide +kernel)
private theorem p3911251 : Nat.Prime 3911251 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 4), (7, 1), (149, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p149 .nil))))) (by decide +kernel)
private theorem p39112511 : Nat.Prime 39112511 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 1), (3911251, 1)]) (.cons p2 (.cons p5 (.cons p3911251 .nil))) (by decide +kernel)
private theorem p39112517 : Nat.Prime 39112517 :=
  certified_prime (a:=2) (f:=[(2, 2), (53, 2), (59, 2)]) (.cons p2 (.cons p53 (.cons p59 .nil))) (by decide +kernel)
private theorem row1562 : Covered 1562 1563 :=
  one (certified_pair (j:=1562) (d:=3) p39112511 p39112517 (by decide +kernel))
private theorem p397 : Nat.Prime 397 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p39162463 : Nat.Prime 39162463 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (41, 1), (397, 1), (401, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p397 (.cons p401 .nil))))) (by decide +kernel)
private theorem p103 : Nat.Prime 103 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p6337 : Nat.Prime 6337 :=
  certified_prime (a:=10) (f:=[(2, 6), (3, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p39162661 : Nat.Prime 39162661 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (103, 1), (6337, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p103 (.cons p6337 .nil))))) (by decide +kernel)
private theorem row1563 : Covered 1563 1564 :=
  one (certified_pair (j:=1563) (d:=99) p39162463 p39162661 (by decide +kernel))
private theorem p1571 : Nat.Prime 1571 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (157, 1)]) (.cons p2 (.cons p5 (.cons p157 .nil))) (by decide +kernel)
private theorem p754081 : Nat.Prime 754081 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (5, 1), (1571, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1571 .nil)))) (by decide +kernel)
private theorem p39212213 : Nat.Prime 39212213 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (754081, 1)]) (.cons p2 (.cons p13 (.cons p754081 .nil))) (by decide +kernel)
private theorem p1289 : Nat.Prime 1289 :=
  certified_prime (a:=6) (f:=[(2, 3), (7, 1), (23, 1)]) (.cons p2 (.cons p7 (.cons p23 .nil))) (by decide +kernel)
private theorem p23203 : Nat.Prime 23203 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (1289, 1)]) (.cons p2 (.cons p3 (.cons p1289 .nil))) (by decide +kernel)
private theorem p39213071 : Nat.Prime 39213071 :=
  certified_prime (a:=23) (f:=[(2, 1), (5, 1), (13, 2), (23203, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p23203 .nil)))) (by decide +kernel)
private theorem row1564 : Covered 1564 1565 :=
  one (certified_pair (j:=1564) (d:=429) p39212213 p39213071 (by decide +kernel))
private theorem p251 : Nat.Prime 251 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 3)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p503 : Nat.Prime 503 :=
  certified_prime (a:=5) (f:=[(2, 1), (251, 1)]) (.cons p2 (.cons p251 .nil)) (by decide +kernel)
private theorem p443 : Nat.Prime 443 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (17, 1)]) (.cons p2 (.cons p13 (.cons p17 .nil))) (by decide +kernel)
private theorem p887 : Nat.Prime 887 :=
  certified_prime (a:=5) (f:=[(2, 1), (443, 1)]) (.cons p2 (.cons p443 .nil)) (by decide +kernel)
private theorem p39262169 : Nat.Prime 39262169 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (503, 1), (887, 1)]) (.cons p2 (.cons p11 (.cons p503 (.cons p887 .nil)))) (by decide +kernel)
private theorem p1213 : Nat.Prime 1213 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p101 .nil))) (by decide +kernel)
private theorem p41243 : Nat.Prime 41243 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (1213, 1)]) (.cons p2 (.cons p17 (.cons p1213 .nil))) (by decide +kernel)
private theorem p19631669 : Nat.Prime 19631669 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (17, 1), (41243, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p41243 .nil)))) (by decide +kernel)
private theorem p39263339 : Nat.Prime 39263339 :=
  certified_prime (a:=2) (f:=[(2, 1), (19631669, 1)]) (.cons p2 (.cons p19631669 .nil)) (by decide +kernel)
private theorem row1565 : Covered 1565 1566 :=
  one (certified_pair (j:=1565) (d:=585) p39262169 p39263339 (by decide +kernel))
private theorem p819017 : Nat.Prime 819017 :=
  certified_prime (a:=5) (f:=[(2, 3), (11, 1), (41, 1), (227, 1)]) (.cons p2 (.cons p11 (.cons p41 (.cons p227 .nil)))) (by decide +kernel)
private theorem p39312817 : Nat.Prime 39312817 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (819017, 1)]) (.cons p2 (.cons p3 (.cons p819017 .nil))) (by decide +kernel)
private theorem p137 : Nat.Prime 137 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1)]) (.cons p2 (.cons p17 .nil)) (by decide +kernel)
private theorem p2657 : Nat.Prime 2657 :=
  certified_prime (a:=3) (f:=[(2, 5), (83, 1)]) (.cons p2 (.cons p83 .nil)) (by decide +kernel)
private theorem p6552163 : Nat.Prime 6552163 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (137, 1), (2657, 1)]) (.cons p2 (.cons p3 (.cons p137 (.cons p2657 .nil)))) (by decide +kernel)
private theorem p39312979 : Nat.Prime 39312979 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (6552163, 1)]) (.cons p2 (.cons p3 (.cons p6552163 .nil))) (by decide +kernel)
private theorem row1566 : Covered 1566 1567 :=
  one (certified_pair (j:=1566) (d:=81) p39312817 p39312979 (by decide +kernel))
private theorem p213929 : Nat.Prime 213929 :=
  certified_prime (a:=6) (f:=[(2, 3), (11, 2), (13, 1), (17, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p17 .nil)))) (by decide +kernel)
private theorem p427859 : Nat.Prime 427859 :=
  certified_prime (a:=2) (f:=[(2, 1), (213929, 1)]) (.cons p2 (.cons p213929 .nil)) (by decide +kernel)
private theorem p39363029 : Nat.Prime 39363029 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 1), (427859, 1)]) (.cons p2 (.cons p23 (.cons p427859 .nil))) (by decide +kernel)
private theorem p4261 : Nat.Prime 4261 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p71 .nil)))) (by decide +kernel)
private theorem p39363119 : Nat.Prime 39363119 :=
  certified_prime (a:=11) (f:=[(2, 1), (31, 1), (149, 1), (4261, 1)]) (.cons p2 (.cons p31 (.cons p149 (.cons p4261 .nil)))) (by decide +kernel)
private theorem row1567 : Covered 1567 1568 :=
  one (certified_pair (j:=1567) (d:=45) p39363029 p39363119 (by decide +kernel))
private theorem p911 : Nat.Prime 911 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p1823 : Nat.Prime 1823 :=
  certified_prime (a:=5) (f:=[(2, 1), (911, 1)]) (.cons p2 (.cons p911 .nil)) (by decide +kernel)
private theorem p39413261 : Nat.Prime 39413261 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (23, 1), (47, 1), (1823, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p47 (.cons p1823 .nil))))) (by decide +kernel)
private theorem p2687 : Nat.Prime 2687 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (79, 1)]) (.cons p2 (.cons p17 (.cons p79 .nil))) (by decide +kernel)
private theorem p102107 : Nat.Prime 102107 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (2687, 1)]) (.cons p2 (.cons p19 (.cons p2687 .nil))) (by decide +kernel)
private theorem p39413303 : Nat.Prime 39413303 :=
  certified_prime (a:=5) (f:=[(2, 1), (193, 1), (102107, 1)]) (.cons p2 (.cons p193 (.cons p102107 .nil))) (by decide +kernel)
private theorem row1568 : Covered 1568 1569 :=
  one (certified_pair (j:=1568) (d:=21) p39413261 p39413303 (by decide +kernel))
private theorem p156601 : Nat.Prime 156601 :=
  certified_prime (a:=41) (f:=[(2, 3), (3, 3), (5, 2), (29, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 .nil)))) (by decide +kernel)
private theorem p39463453 : Nat.Prime 39463453 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (7, 1), (156601, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p156601 .nil)))) (by decide +kernel)
private theorem p109621 : Nat.Prime 109621 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 3), (5, 1), (7, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p29 .nil))))) (by decide +kernel)
private theorem p1315453 : Nat.Prime 1315453 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (109621, 1)]) (.cons p2 (.cons p3 (.cons p109621 .nil))) (by decide +kernel)
private theorem p39463591 : Nat.Prime 39463591 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (1315453, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1315453 .nil)))) (by decide +kernel)
private theorem row1569 : Covered 1569 1570 :=
  one (certified_pair (j:=1569) (d:=69) p39463453 p39463591 (by decide +kernel))
private theorem p3889 : Nat.Prime 3889 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 5)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p38891 : Nat.Prime 38891 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (3889, 1)]) (.cons p2 (.cons p5 (.cons p3889 .nil))) (by decide +kernel)
private theorem p77783 : Nat.Prime 77783 :=
  certified_prime (a:=5) (f:=[(2, 1), (38891, 1)]) (.cons p2 (.cons p38891 .nil)) (by decide +kernel)
private theorem p19756883 : Nat.Prime 19756883 :=
  certified_prime (a:=2) (f:=[(2, 1), (127, 1), (77783, 1)]) (.cons p2 (.cons p127 (.cons p77783 .nil))) (by decide +kernel)
private theorem p39513767 : Nat.Prime 39513767 :=
  certified_prime (a:=5) (f:=[(2, 1), (19756883, 1)]) (.cons p2 (.cons p19756883 .nil)) (by decide +kernel)
private theorem p197569 : Nat.Prime 197569 :=
  certified_prime (a:=13) (f:=[(2, 6), (3, 2), (7, 3)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p1975691 : Nat.Prime 1975691 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (197569, 1)]) (.cons p2 (.cons p5 (.cons p197569 .nil))) (by decide +kernel)
private theorem p39513821 : Nat.Prime 39513821 :=
  certified_prime (a:=14) (f:=[(2, 2), (5, 1), (1975691, 1)]) (.cons p2 (.cons p5 (.cons p1975691 .nil))) (by decide +kernel)
private theorem row1570 : Covered 1570 1571 :=
  one (certified_pair (j:=1570) (d:=27) p39513767 p39513821 (by decide +kernel))
private theorem p44959 : Nat.Prime 44959 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (59, 1), (127, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p127 .nil)))) (by decide +kernel)
private theorem p449591 : Nat.Prime 449591 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (44959, 1)]) (.cons p2 (.cons p5 (.cons p44959 .nil))) (by decide +kernel)
private theorem p899183 : Nat.Prime 899183 :=
  certified_prime (a:=5) (f:=[(2, 1), (449591, 1)]) (.cons p2 (.cons p449591 .nil)) (by decide +kernel)
private theorem p39564053 : Nat.Prime 39564053 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (899183, 1)]) (.cons p2 (.cons p11 (.cons p899183 .nil))) (by decide +kernel)
private theorem p263 : Nat.Prime 263 :=
  certified_prime (a:=5) (f:=[(2, 1), (131, 1)]) (.cons p2 (.cons p131 .nil)) (by decide +kernel)
private theorem p75217 : Nat.Prime 75217 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (1567, 1)]) (.cons p2 (.cons p3 (.cons p1567 .nil))) (by decide +kernel)
private theorem p39564143 : Nat.Prime 39564143 :=
  certified_prime (a:=5) (f:=[(2, 1), (263, 1), (75217, 1)]) (.cons p2 (.cons p263 (.cons p75217 .nil))) (by decide +kernel)
private theorem row1571 : Covered 1571 1572 :=
  one (certified_pair (j:=1571) (d:=45) p39564053 p39564143 (by decide +kernel))
private theorem p641 : Nat.Prime 641 :=
  certified_prime (a:=3) (f:=[(2, 7), (5, 1)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p1283 : Nat.Prime 1283 :=
  certified_prime (a:=2) (f:=[(2, 1), (641, 1)]) (.cons p2 (.cons p641 .nil)) (by decide +kernel)
private theorem p39613909 : Nat.Prime 39613909 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (31, 1), (83, 1), (1283, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p83 (.cons p1283 .nil))))) (by decide +kernel)
private theorem p73361 : Nat.Prime 73361 :=
  certified_prime (a:=11) (f:=[(2, 4), (5, 1), (7, 1), (131, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p131 .nil)))) (by decide +kernel)
private theorem p2200831 : Nat.Prime 2200831 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (73361, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p73361 .nil)))) (by decide +kernel)
private theorem p39614959 : Nat.Prime 39614959 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (2200831, 1)]) (.cons p2 (.cons p3 (.cons p2200831 .nil))) (by decide +kernel)
private theorem row1572 : Covered 1572 1573 :=
  one (certified_pair (j:=1572) (d:=525) p39613909 p39614959 (by decide +kernel))
private theorem p449 : Nat.Prime 449 :=
  certified_prime (a:=3) (f:=[(2, 6), (7, 1)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p39664661 : Nat.Prime 39664661 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (449, 1), (631, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p449 (.cons p631 .nil))))) (by decide +kernel)
private theorem p10427 : Nat.Prime 10427 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (401, 1)]) (.cons p2 (.cons p13 (.cons p401 .nil))) (by decide +kernel)
private theorem p62563 : Nat.Prime 62563 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (10427, 1)]) (.cons p2 (.cons p3 (.cons p10427 .nil))) (by decide +kernel)
private theorem p39664943 : Nat.Prime 39664943 :=
  certified_prime (a:=5) (f:=[(2, 1), (317, 1), (62563, 1)]) (.cons p2 (.cons p317 (.cons p62563 .nil))) (by decide +kernel)
private theorem row1573 : Covered 1573 1574 :=
  one (certified_pair (j:=1573) (d:=141) p39664661 p39664943 (by decide +kernel))
private theorem p727 : Nat.Prime 727 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (11, 2)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p1951 : Nat.Prime 1951 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p39714557 : Nat.Prime 39714557 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (727, 1), (1951, 1)]) (.cons p2 (.cons p7 (.cons p727 (.cons p1951 .nil)))) (by decide +kernel)
private theorem p941 : Nat.Prime 941 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (47, 1)]) (.cons p2 (.cons p5 (.cons p47 .nil))) (by decide +kernel)
private theorem p39715847 : Nat.Prime 39715847 :=
  certified_prime (a:=5) (f:=[(2, 1), (47, 1), (449, 1), (941, 1)]) (.cons p2 (.cons p47 (.cons p449 (.cons p941 .nil)))) (by decide +kernel)
private theorem row1574 : Covered 1574 1575 :=
  one (certified_pair (j:=1574) (d:=645) p39714557 p39715847 (by decide +kernel))
private theorem p1325521 : Nat.Prime 1325521 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 2), (5, 1), (7, 1), (263, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p263 .nil))))) (by decide +kernel)
private theorem p39765631 : Nat.Prime 39765631 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (1325521, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1325521 .nil)))) (by decide +kernel)
private theorem p1051 : Nat.Prime 1051 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p39765637 : Nat.Prime 39765637 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (1051, 2)]) (.cons p2 (.cons p3 (.cons p1051 .nil))) (by decide +kernel)
private theorem row1575 : Covered 1575 1576 :=
  one (certified_pair (j:=1575) (d:=3) p39765631 p39765637 (by decide +kernel))
private theorem p433 : Nat.Prime 433 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 3)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p1999 : Nat.Prime 1999 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (37, 1)]) (.cons p2 (.cons p3 (.cons p37 .nil))) (by decide +kernel)
private theorem p39816083 : Nat.Prime 39816083 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (433, 1), (1999, 1)]) (.cons p2 (.cons p23 (.cons p433 (.cons p1999 .nil)))) (by decide +kernel)
private theorem p355501 : Nat.Prime 355501 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (5, 3), (79, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p79 .nil)))) (by decide +kernel)
private theorem p39816113 : Nat.Prime 39816113 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (355501, 1)]) (.cons p2 (.cons p7 (.cons p355501 .nil))) (by decide +kernel)
private theorem row1576 : Covered 1576 1577 :=
  one (certified_pair (j:=1576) (d:=15) p39816083 p39816113 (by decide +kernel))
private theorem p21319 : Nat.Prime 21319 :=
  certified_prime (a:=14) (f:=[(2, 1), (3, 1), (11, 1), (17, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 (.cons p19 .nil))))) (by decide +kernel)
private theorem p39866531 : Nat.Prime 39866531 :=
  certified_prime (a:=10) (f:=[(2, 1), (5, 1), (11, 1), (17, 1), (21319, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p17 (.cons p21319 .nil))))) (by decide +kernel)
private theorem p22247 : Nat.Prime 22247 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 2), (227, 1)]) (.cons p2 (.cons p7 (.cons p227 .nil))) (by decide +kernel)
private theorem p1245833 : Nat.Prime 1245833 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (22247, 1)]) (.cons p2 (.cons p7 (.cons p22247 .nil))) (by decide +kernel)
private theorem p39866657 : Nat.Prime 39866657 :=
  certified_prime (a:=3) (f:=[(2, 5), (1245833, 1)]) (.cons p2 (.cons p1245833 .nil)) (by decide +kernel)
private theorem row1577 : Covered 1577 1578 :=
  one (certified_pair (j:=1577) (d:=63) p39866531 p39866657 (by decide +kernel))
private theorem p18793 : Nat.Prime 18793 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 4), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p112759 : Nat.Prime 112759 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (18793, 1)]) (.cons p2 (.cons p3 (.cons p18793 .nil))) (by decide +kernel)
private theorem p39916687 : Nat.Prime 39916687 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (59, 1), (112759, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p112759 .nil)))) (by decide +kernel)
private theorem p39917557 : Nat.Prime 39917557 :=
  certified_prime (a:=14) (f:=[(2, 2), (3, 3), (7, 2), (19, 1), (397, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p397 .nil))))) (by decide +kernel)
private theorem row1578 : Covered 1578 1579 :=
  one (certified_pair (j:=1578) (d:=435) p39916687 p39917557 (by decide +kernel))
private theorem p577 : Nat.Prime 577 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 2)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p17317 : Nat.Prime 17317 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (13, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p37 .nil)))) (by decide +kernel)
private theorem p39967637 : Nat.Prime 39967637 :=
  certified_prime (a:=2) (f:=[(2, 2), (577, 1), (17317, 1)]) (.cons p2 (.cons p577 (.cons p17317 .nil))) (by decide +kernel)
private theorem p1223 : Nat.Prime 1223 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (47, 1)]) (.cons p2 (.cons p13 (.cons p47 .nil))) (by decide +kernel)
private theorem p464741 : Nat.Prime 464741 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (19, 1), (1223, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p1223 .nil)))) (by decide +kernel)
private theorem p39967727 : Nat.Prime 39967727 :=
  certified_prime (a:=7) (f:=[(2, 1), (43, 1), (464741, 1)]) (.cons p2 (.cons p43 (.cons p464741 .nil))) (by decide +kernel)
private theorem row1579 : Covered 1579 1580 :=
  one (certified_pair (j:=1579) (d:=45) p39967637 p39967727 (by decide +kernel))
private theorem p2729 : Nat.Prime 2729 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (31, 1)]) (.cons p2 (.cons p11 (.cons p31 .nil))) (by decide +kernel)
private theorem p769579 : Nat.Prime 769579 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (47, 1), (2729, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p2729 .nil)))) (by decide +kernel)
private theorem p40018109 : Nat.Prime 40018109 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (769579, 1)]) (.cons p2 (.cons p13 (.cons p769579 .nil))) (by decide +kernel)
private theorem p2273 : Nat.Prime 2273 :=
  certified_prime (a:=3) (f:=[(2, 5), (71, 1)]) (.cons p2 (.cons p71 .nil)) (by decide +kernel)
private theorem p163 : Nat.Prime 163 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 4)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p8803 : Nat.Prime 8803 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (163, 1)]) (.cons p2 (.cons p3 (.cons p163 .nil))) (by decide +kernel)
private theorem p40018439 : Nat.Prime 40018439 :=
  certified_prime (a:=13) (f:=[(2, 1), (2273, 1), (8803, 1)]) (.cons p2 (.cons p2273 (.cons p8803 .nil))) (by decide +kernel)
private theorem row1580 : Covered 1580 1581 :=
  one (certified_pair (j:=1580) (d:=165) p40018109 p40018439 (by decide +kernel))
private theorem p318007 : Nat.Prime 318007 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (13, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p151 .nil)))) (by decide +kernel)
private theorem p40068883 : Nat.Prime 40068883 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (318007, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p318007 .nil)))) (by decide +kernel)
private theorem p409 : Nat.Prime 409 :=
  certified_prime (a:=21) (f:=[(2, 3), (3, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p40068913 : Nat.Prime 40068913 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (13, 1), (157, 1), (409, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p157 (.cons p409 .nil))))) (by decide +kernel)
private theorem row1581 : Covered 1581 1582 :=
  one (certified_pair (j:=1581) (d:=15) p40068883 p40068913 (by decide +kernel))
private theorem p239 : Nat.Prime 239 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p7 (.cons p17 .nil))) (by decide +kernel)
private theorem p1913 : Nat.Prime 1913 :=
  certified_prime (a:=3) (f:=[(2, 3), (239, 1)]) (.cons p2 (.cons p239 .nil)) (by decide +kernel)
private theorem p40119437 : Nat.Prime 40119437 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (107, 1), (1913, 1)]) (.cons p2 (.cons p7 (.cons p107 (.cons p1913 .nil)))) (by decide +kernel)
private theorem p85361 : Nat.Prime 85361 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (11, 1), (97, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p97 .nil)))) (by decide +kernel)
private theorem p40119671 : Nat.Prime 40119671 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (47, 1), (85361, 1)]) (.cons p2 (.cons p5 (.cons p47 (.cons p85361 .nil)))) (by decide +kernel)
private theorem row1582 : Covered 1582 1583 :=
  one (certified_pair (j:=1582) (d:=117) p40119437 p40119671 (by decide +kernel))
private theorem p573847 : Nat.Prime 573847 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (13, 1), (1051, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p1051 .nil))))) (by decide +kernel)
private theorem p40169291 : Nat.Prime 40169291 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (7, 1), (573847, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p573847 .nil)))) (by decide +kernel)
private theorem p51767 : Nat.Prime 51767 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (13, 1), (181, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p181 .nil)))) (by decide +kernel)
private theorem p40171193 : Nat.Prime 40171193 :=
  certified_prime (a:=3) (f:=[(2, 3), (97, 1), (51767, 1)]) (.cons p2 (.cons p97 (.cons p51767 .nil))) (by decide +kernel)
private theorem row1583 : Covered 1583 1584 :=
  one (certified_pair (j:=1583) (d:=951) p40169291 p40171193 (by decide +kernel))
private theorem p269 : Nat.Prime 269 :=
  certified_prime (a:=2) (f:=[(2, 2), (67, 1)]) (.cons p2 (.cons p67 .nil)) (by decide +kernel)
private theorem p957641 : Nat.Prime 957641 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (89, 1), (269, 1)]) (.cons p2 (.cons p5 (.cons p89 (.cons p269 .nil)))) (by decide +kernel)
private theorem p40220923 : Nat.Prime 40220923 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (957641, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p957641 .nil)))) (by decide +kernel)
private theorem p40221001 : Nat.Prime 40221001 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 2), (5, 3), (41, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 (.cons p109 .nil))))) (by decide +kernel)
private theorem row1584 : Covered 1584 1585 :=
  one (certified_pair (j:=1584) (d:=39) p40220923 p40221001 (by decide +kernel))
private theorem p17021 : Nat.Prime 17021 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (23, 1), (37, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p37 .nil)))) (by decide +kernel)
private theorem p40271687 : Nat.Prime 40271687 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (13, 2), (17021, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p17021 .nil)))) (by decide +kernel)
private theorem p463 : Nat.Prime 463 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p1087 : Nat.Prime 1087 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p181 .nil))) (by decide +kernel)
private theorem p4349 : Nat.Prime 4349 :=
  certified_prime (a:=2) (f:=[(2, 2), (1087, 1)]) (.cons p2 (.cons p1087 .nil)) (by decide +kernel)
private theorem p40271741 : Nat.Prime 40271741 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (463, 1), (4349, 1)]) (.cons p2 (.cons p5 (.cons p463 (.cons p4349 .nil)))) (by decide +kernel)
private theorem row1585 : Covered 1585 1586 :=
  one (certified_pair (j:=1585) (d:=27) p40271687 p40271741 (by decide +kernel))
private theorem p1811 : Nat.Prime 1811 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (181, 1)]) (.cons p2 (.cons p5 (.cons p181 .nil))) (by decide +kernel)
private theorem p3623 : Nat.Prime 3623 :=
  certified_prime (a:=5) (f:=[(2, 1), (1811, 1)]) (.cons p2 (.cons p1811 .nil)) (by decide +kernel)
private theorem p7247 : Nat.Prime 7247 :=
  certified_prime (a:=5) (f:=[(2, 1), (3623, 1)]) (.cons p2 (.cons p3623 .nil)) (by decide +kernel)
private theorem p40322309 : Nat.Prime 40322309 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (107, 1), (7247, 1)]) (.cons p2 (.cons p13 (.cons p107 (.cons p7247 .nil)))) (by decide +kernel)
private theorem p1069 : Nat.Prime 1069 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p89 .nil))) (by decide +kernel)
private theorem p10080671 : Nat.Prime 10080671 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (23, 1), (41, 1), (1069, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p41 (.cons p1069 .nil))))) (by decide +kernel)
private theorem p20161343 : Nat.Prime 20161343 :=
  certified_prime (a:=5) (f:=[(2, 1), (10080671, 1)]) (.cons p2 (.cons p10080671 .nil)) (by decide +kernel)
private theorem p40322687 : Nat.Prime 40322687 :=
  certified_prime (a:=5) (f:=[(2, 1), (20161343, 1)]) (.cons p2 (.cons p20161343 .nil)) (by decide +kernel)
private theorem row1586 : Covered 1586 1587 :=
  one (certified_pair (j:=1586) (d:=189) p40322309 p40322687 (by decide +kernel))
private theorem p787 : Nat.Prime 787 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p131 .nil))) (by decide +kernel)
private theorem p40373101 : Nat.Prime 40373101 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 3), (5, 2), (19, 1), (787, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p787 .nil))))) (by decide +kernel)
private theorem p823 : Nat.Prime 823 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p137 .nil))) (by decide +kernel)
private theorem p92177 : Nat.Prime 92177 :=
  certified_prime (a:=6) (f:=[(2, 4), (7, 1), (823, 1)]) (.cons p2 (.cons p7 (.cons p823 .nil))) (by decide +kernel)
private theorem p40373527 : Nat.Prime 40373527 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (73, 1), (92177, 1)]) (.cons p2 (.cons p3 (.cons p73 (.cons p92177 .nil)))) (by decide +kernel)
private theorem row1587 : Covered 1587 1588 :=
  one (certified_pair (j:=1587) (d:=213) p40373101 p40373527 (by decide +kernel))
private theorem p2069 : Nat.Prime 2069 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (47, 1)]) (.cons p2 (.cons p11 (.cons p47 .nil))) (by decide +kernel)
private theorem p9769 : Nat.Prime 9769 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (11, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p37 .nil)))) (by decide +kernel)
private theorem p40424123 : Nat.Prime 40424123 :=
  certified_prime (a:=2) (f:=[(2, 1), (2069, 1), (9769, 1)]) (.cons p2 (.cons p2069 (.cons p9769 .nil))) (by decide +kernel)
private theorem p202121 : Nat.Prime 202121 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (31, 1), (163, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p163 .nil)))) (by decide +kernel)
private theorem p40424201 : Nat.Prime 40424201 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (202121, 1)]) (.cons p2 (.cons p5 (.cons p202121 .nil))) (by decide +kernel)
private theorem row1588 : Covered 1588 1589 :=
  one (certified_pair (j:=1588) (d:=39) p40424123 p40424201 (by decide +kernel))
private theorem p11243 : Nat.Prime 11243 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (11, 1), (73, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p73 .nil)))) (by decide +kernel)
private theorem p2023741 : Nat.Prime 2023741 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (5, 1), (11243, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11243 .nil)))) (by decide +kernel)
private theorem p20237411 : Nat.Prime 20237411 :=
  certified_prime (a:=10) (f:=[(2, 1), (5, 1), (2023741, 1)]) (.cons p2 (.cons p5 (.cons p2023741 .nil))) (by decide +kernel)
private theorem p40474823 : Nat.Prime 40474823 :=
  certified_prime (a:=5) (f:=[(2, 1), (20237411, 1)]) (.cons p2 (.cons p20237411 .nil)) (by decide +kernel)
private theorem p72277 : Nat.Prime 72277 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (19, 1), (317, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p317 .nil)))) (by decide +kernel)
private theorem p289109 : Nat.Prime 289109 :=
  certified_prime (a:=2) (f:=[(2, 2), (72277, 1)]) (.cons p2 (.cons p72277 .nil)) (by decide +kernel)
private theorem p40475261 : Nat.Prime 40475261 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (289109, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p289109 .nil)))) (by decide +kernel)
private theorem row1589 : Covered 1589 1590 :=
  one (certified_pair (j:=1589) (d:=219) p40474823 p40475261 (by decide +kernel))
private theorem p139 : Nat.Prime 139 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p3037 : Nat.Prime 3037 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p23 .nil)))) (by decide +kernel)
private theorem p40525729 : Nat.Prime 40525729 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (139, 1), (3037, 1)]) (.cons p2 (.cons p3 (.cons p139 (.cons p3037 .nil)))) (by decide +kernel)
private theorem p179 : Nat.Prime 179 :=
  certified_prime (a:=2) (f:=[(2, 1), (89, 1)]) (.cons p2 (.cons p89 .nil)) (by decide +kernel)
private theorem p359 : Nat.Prime 359 :=
  certified_prime (a:=7) (f:=[(2, 1), (179, 1)]) (.cons p2 (.cons p179 .nil)) (by decide +kernel)
private theorem p719 : Nat.Prime 719 :=
  certified_prime (a:=11) (f:=[(2, 1), (359, 1)]) (.cons p2 (.cons p359 .nil)) (by decide +kernel)
private theorem p87719 : Nat.Prime 87719 :=
  certified_prime (a:=7) (f:=[(2, 1), (61, 1), (719, 1)]) (.cons p2 (.cons p61 (.cons p719 .nil))) (by decide +kernel)
private theorem p40526179 : Nat.Prime 40526179 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (87719, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p87719 .nil))))) (by decide +kernel)
private theorem row1590 : Covered 1590 1591 :=
  one (certified_pair (j:=1590) (d:=225) p40525729 p40526179 (by decide +kernel))
private theorem p673 : Nat.Prime 673 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p15073 : Nat.Prime 15073 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (157, 1)]) (.cons p2 (.cons p3 (.cons p157 .nil))) (by decide +kernel)
private theorem p40576517 : Nat.Prime 40576517 :=
  certified_prime (a:=2) (f:=[(2, 2), (673, 1), (15073, 1)]) (.cons p2 (.cons p673 (.cons p15073 .nil))) (by decide +kernel)
private theorem p18461 : Nat.Prime 18461 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (13, 1), (71, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p71 .nil)))) (by decide +kernel)
private theorem p40577279 : Nat.Prime 40577279 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (157, 1), (18461, 1)]) (.cons p2 (.cons p7 (.cons p157 (.cons p18461 .nil)))) (by decide +kernel)
private theorem row1591 : Covered 1591 1592 :=
  one (certified_pair (j:=1591) (d:=381) p40576517 p40577279 (by decide +kernel))
private theorem p16369 : Nat.Prime 16369 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (11, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p31 .nil)))) (by decide +kernel)
private theorem p40627859 : Nat.Prime 40627859 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (73, 1), (16369, 1)]) (.cons p2 (.cons p17 (.cons p73 (.cons p16369 .nil)))) (by decide +kernel)
private theorem p362749 : Nat.Prime 362749 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (19, 1), (37, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p37 (.cons p43 .nil))))) (by decide +kernel)
private theorem p40627889 : Nat.Prime 40627889 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (362749, 1)]) (.cons p2 (.cons p7 (.cons p362749 .nil))) (by decide +kernel)
private theorem row1592 : Covered 1592 1593 :=
  one (certified_pair (j:=1592) (d:=15) p40627859 p40627889 (by decide +kernel))
private theorem p347 : Nat.Prime 347 :=
  certified_prime (a:=2) (f:=[(2, 1), (173, 1)]) (.cons p2 (.cons p173 .nil)) (by decide +kernel)
private theorem p8329 : Nat.Prime 8329 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (347, 1)]) (.cons p2 (.cons p3 (.cons p347 .nil))) (by decide +kernel)
private theorem p6779807 : Nat.Prime 6779807 :=
  certified_prime (a:=10) (f:=[(2, 1), (11, 1), (37, 1), (8329, 1)]) (.cons p2 (.cons p11 (.cons p37 (.cons p8329 .nil)))) (by decide +kernel)
private theorem p40678843 : Nat.Prime 40678843 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (6779807, 1)]) (.cons p2 (.cons p3 (.cons p6779807 .nil))) (by decide +kernel)
private theorem p112997 : Nat.Prime 112997 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (41, 1), (53, 1)]) (.cons p2 (.cons p13 (.cons p41 (.cons p53 .nil)))) (by decide +kernel)
private theorem p40678921 : Nat.Prime 40678921 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 2), (5, 1), (112997, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p112997 .nil)))) (by decide +kernel)
private theorem row1593 : Covered 1593 1594 :=
  one (certified_pair (j:=1593) (d:=39) p40678843 p40678921 (by decide +kernel))
private theorem p2087 : Nat.Prime 2087 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (149, 1)]) (.cons p2 (.cons p7 (.cons p149 .nil))) (by decide +kernel)
private theorem p2909279 : Nat.Prime 2909279 :=
  certified_prime (a:=7) (f:=[(2, 1), (17, 1), (41, 1), (2087, 1)]) (.cons p2 (.cons p17 (.cons p41 (.cons p2087 .nil)))) (by decide +kernel)
private theorem p40729907 : Nat.Prime 40729907 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (2909279, 1)]) (.cons p2 (.cons p7 (.cons p2909279 .nil))) (by decide +kernel)
private theorem p199 : Nat.Prime 199 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p195817 : Nat.Prime 195817 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (41, 1), (199, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p199 .nil)))) (by decide +kernel)
private theorem p40729937 : Nat.Prime 40729937 :=
  certified_prime (a:=3) (f:=[(2, 4), (13, 1), (195817, 1)]) (.cons p2 (.cons p13 (.cons p195817 .nil))) (by decide +kernel)
private theorem row1594 : Covered 1594 1595 :=
  one (certified_pair (j:=1594) (d:=15) p40729907 p40729937 (by decide +kernel))
private theorem p4057 : Nat.Prime 4057 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (13, 2)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p20390483 : Nat.Prime 20390483 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (359, 1), (4057, 1)]) (.cons p2 (.cons p7 (.cons p359 (.cons p4057 .nil)))) (by decide +kernel)
private theorem p40780967 : Nat.Prime 40780967 :=
  certified_prime (a:=5) (f:=[(2, 1), (20390483, 1)]) (.cons p2 (.cons p20390483 .nil)) (by decide +kernel)
private theorem p72823 : Nat.Prime 72823 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (53, 1), (229, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p229 .nil)))) (by decide +kernel)
private theorem p291293 : Nat.Prime 291293 :=
  certified_prime (a:=2) (f:=[(2, 2), (72823, 1)]) (.cons p2 (.cons p72823 .nil)) (by decide +kernel)
private theorem p40781021 : Nat.Prime 40781021 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (291293, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p291293 .nil)))) (by decide +kernel)
private theorem row1595 : Covered 1595 1596 :=
  one (certified_pair (j:=1595) (d:=27) p40780967 p40781021 (by decide +kernel))
private theorem p3847 : Nat.Prime 3847 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (641, 1)]) (.cons p2 (.cons p3 (.cons p641 .nil))) (by decide +kernel)
private theorem p40832059 : Nat.Prime 40832059 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (29, 1), (61, 1), (3847, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p61 (.cons p3847 .nil))))) (by decide +kernel)
private theorem p1789 : Nat.Prime 1789 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (149, 1)]) (.cons p2 (.cons p3 (.cons p149 .nil))) (by decide +kernel)
private theorem p40832137 : Nat.Prime 40832137 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (317, 1), (1789, 1)]) (.cons p2 (.cons p3 (.cons p317 (.cons p1789 .nil)))) (by decide +kernel)
private theorem row1596 : Covered 1596 1597 :=
  one (certified_pair (j:=1596) (d:=39) p40832059 p40832137 (by decide +kernel))
private theorem p3067 : Nat.Prime 3067 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p73 .nil)))) (by decide +kernel)
private theorem p40883111 : Nat.Prime 40883111 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (31, 1), (43, 1), (3067, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p43 (.cons p3067 .nil))))) (by decide +kernel)
private theorem p51361 : Nat.Prime 51361 :=
  certified_prime (a:=37) (f:=[(2, 5), (3, 1), (5, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p107 .nil)))) (by decide +kernel)
private theorem p40883357 : Nat.Prime 40883357 :=
  certified_prime (a:=2) (f:=[(2, 2), (199, 1), (51361, 1)]) (.cons p2 (.cons p199 (.cons p51361 .nil))) (by decide +kernel)
private theorem row1597 : Covered 1597 1598 :=
  one (certified_pair (j:=1597) (d:=123) p40883111 p40883357 (by decide +kernel))
private theorem p40934297 : Nat.Prime 40934297 :=
  certified_prime (a:=6) (f:=[(2, 3), (13, 1), (23, 1), (109, 1), (157, 1)]) (.cons p2 (.cons p13 (.cons p23 (.cons p109 (.cons p157 .nil))))) (by decide +kernel)
private theorem p499 : Nat.Prime 499 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p83 .nil))) (by decide +kernel)
private theorem p1997 : Nat.Prime 1997 :=
  certified_prime (a:=2) (f:=[(2, 2), (499, 1)]) (.cons p2 (.cons p499 .nil)) (by decide +kernel)
private theorem p40934507 : Nat.Prime 40934507 :=
  certified_prime (a:=2) (f:=[(2, 1), (37, 1), (277, 1), (1997, 1)]) (.cons p2 (.cons p37 (.cons p277 (.cons p1997 .nil)))) (by decide +kernel)
private theorem row1598 : Covered 1598 1599 :=
  one (certified_pair (j:=1598) (d:=105) p40934297 p40934507 (by decide +kernel))
private theorem p24749 : Nat.Prime 24749 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 1), (269, 1)]) (.cons p2 (.cons p23 (.cons p269 .nil))) (by decide +kernel)
private theorem p49499 : Nat.Prime 49499 :=
  certified_prime (a:=2) (f:=[(2, 1), (24749, 1)]) (.cons p2 (.cons p24749 .nil)) (by decide +kernel)
private theorem p98999 : Nat.Prime 98999 :=
  certified_prime (a:=19) (f:=[(2, 1), (49499, 1)]) (.cons p2 (.cons p49499 .nil)) (by decide +kernel)
private theorem p40985587 : Nat.Prime 40985587 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (23, 1), (98999, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p98999 .nil)))) (by decide +kernel)
private theorem p547 : Nat.Prime 547 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p40985617 : Nat.Prime 40985617 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (7, 1), (223, 1), (547, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p223 (.cons p547 .nil))))) (by decide +kernel)
private theorem row1599 : Covered 1599 1600 :=
  one (certified_pair (j:=1599) (d:=15) p40985587 p40985617 (by decide +kernel))
private theorem p1319 : Nat.Prime 1319 :=
  certified_prime (a:=13) (f:=[(2, 1), (659, 1)]) (.cons p2 (.cons p659 .nil)) (by decide +kernel)
private theorem p41036729 : Nat.Prime 41036729 :=
  certified_prime (a:=3) (f:=[(2, 3), (1319, 1), (3889, 1)]) (.cons p2 (.cons p1319 (.cons p3889 .nil))) (by decide +kernel)
private theorem p4013 : Nat.Prime 4013 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (59, 1)]) (.cons p2 (.cons p17 (.cons p59 .nil))) (by decide +kernel)
private theorem p5113 : Nat.Prime 5113 :=
  certified_prime (a:=19) (f:=[(2, 3), (3, 2), (71, 1)]) (.cons p2 (.cons p3 (.cons p71 .nil))) (by decide +kernel)
private theorem p41036939 : Nat.Prime 41036939 :=
  certified_prime (a:=2) (f:=[(2, 1), (4013, 1), (5113, 1)]) (.cons p2 (.cons p4013 (.cons p5113 .nil))) (by decide +kernel)
private theorem row1600 : Covered 1600 1601 :=
  one (certified_pair (j:=1600) (d:=105) p41036729 p41036939 (by decide +kernel))
private theorem p191 : Nat.Prime 191 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 1), (19, 1)]) (.cons p2 (.cons p5 (.cons p19 .nil))) (by decide +kernel)
private theorem p383 : Nat.Prime 383 :=
  certified_prime (a:=5) (f:=[(2, 1), (191, 1)]) (.cons p2 (.cons p191 .nil)) (by decide +kernel)
private theorem p4597 : Nat.Prime 4597 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (383, 1)]) (.cons p2 (.cons p3 (.cons p383 .nil))) (by decide +kernel)
private theorem p41087987 : Nat.Prime 41087987 :=
  certified_prime (a:=2) (f:=[(2, 1), (41, 1), (109, 1), (4597, 1)]) (.cons p2 (.cons p41 (.cons p109 (.cons p4597 .nil)))) (by decide +kernel)
private theorem p366859 : Nat.Prime 366859 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (89, 1), (229, 1)]) (.cons p2 (.cons p3 (.cons p89 (.cons p229 .nil)))) (by decide +kernel)
private theorem p41088209 : Nat.Prime 41088209 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (366859, 1)]) (.cons p2 (.cons p7 (.cons p366859 .nil))) (by decide +kernel)
private theorem row1601 : Covered 1601 1602 :=
  one (certified_pair (j:=1601) (d:=111) p41087987 p41088209 (by decide +kernel))
private theorem p326503 : Nat.Prime 326503 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (11, 1), (17, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 (.cons p97 .nil))))) (by decide +kernel)
private theorem p41139379 : Nat.Prime 41139379 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (326503, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p326503 .nil)))) (by decide +kernel)
private theorem p41139409 : Nat.Prime 41139409 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (19, 1), (79, 1), (571, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p79 (.cons p571 .nil))))) (by decide +kernel)
private theorem row1602 : Covered 1602 1603 :=
  one (certified_pair (j:=1602) (d:=15) p41139379 p41139409 (by decide +kernel))
private theorem p167 : Nat.Prime 167 :=
  certified_prime (a:=5) (f:=[(2, 1), (83, 1)]) (.cons p2 (.cons p83 .nil)) (by decide +kernel)
private theorem p4933 : Nat.Prime 4933 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (137, 1)]) (.cons p2 (.cons p3 (.cons p137 .nil))) (by decide +kernel)
private theorem p41190551 : Nat.Prime 41190551 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 2), (167, 1), (4933, 1)]) (.cons p2 (.cons p5 (.cons p167 (.cons p4933 .nil)))) (by decide +kernel)
private theorem p2609 : Nat.Prime 2609 :=
  certified_prime (a:=3) (f:=[(2, 4), (163, 1)]) (.cons p2 (.cons p163 .nil)) (by decide +kernel)
private theorem p1973 : Nat.Prime 1973 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (29, 1)]) (.cons p2 (.cons p17 (.cons p29 .nil))) (by decide +kernel)
private theorem p3947 : Nat.Prime 3947 :=
  certified_prime (a:=2) (f:=[(2, 1), (1973, 1)]) (.cons p2 (.cons p1973 .nil)) (by decide +kernel)
private theorem p41190893 : Nat.Prime 41190893 :=
  certified_prime (a:=2) (f:=[(2, 2), (2609, 1), (3947, 1)]) (.cons p2 (.cons p2609 (.cons p3947 .nil))) (by decide +kernel)
private theorem row1603 : Covered 1603 1604 :=
  one (certified_pair (j:=1603) (d:=171) p41190551 p41190893 (by decide +kernel))
private theorem p1693 : Nat.Prime 1693 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p101581 : Nat.Prime 101581 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (1693, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1693 .nil)))) (by decide +kernel)
private theorem p41241887 : Nat.Prime 41241887 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (29, 1), (101581, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p101581 .nil)))) (by decide +kernel)
private theorem p10729 : Nat.Prime 10729 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (149, 1)]) (.cons p2 (.cons p3 (.cons p149 .nil))) (by decide +kernel)
private theorem p41242277 : Nat.Prime 41242277 :=
  certified_prime (a:=2) (f:=[(2, 2), (31, 2), (10729, 1)]) (.cons p2 (.cons p31 (.cons p10729 .nil))) (by decide +kernel)
private theorem row1604 : Covered 1604 1605 :=
  one (certified_pair (j:=1604) (d:=195) p41241887 p41242277 (by decide +kernel))
private theorem p431 : Nat.Prime 431 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p43 .nil))) (by decide +kernel)
private theorem p41293249 : Nat.Prime 41293249 :=
  certified_prime (a:=11) (f:=[(2, 6), (3, 1), (431, 1), (499, 1)]) (.cons p2 (.cons p3 (.cons p431 (.cons p499 .nil)))) (by decide +kernel)
private theorem p41293699 : Nat.Prime 41293699 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1789, 1), (3847, 1)]) (.cons p2 (.cons p3 (.cons p1789 (.cons p3847 .nil)))) (by decide +kernel)
private theorem row1605 : Covered 1605 1606 :=
  one (certified_pair (j:=1605) (d:=225) p41293249 p41293699 (by decide +kernel))
private theorem p64601 : Nat.Prime 64601 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (17, 1), (19, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p19 .nil)))) (by decide +kernel)
private theorem p20672321 : Nat.Prime 20672321 :=
  certified_prime (a:=3) (f:=[(2, 6), (5, 1), (64601, 1)]) (.cons p2 (.cons p5 (.cons p64601 .nil))) (by decide +kernel)
private theorem p41344643 : Nat.Prime 41344643 :=
  certified_prime (a:=2) (f:=[(2, 1), (20672321, 1)]) (.cons p2 (.cons p20672321 .nil)) (by decide +kernel)
private theorem p323009 : Nat.Prime 323009 :=
  certified_prime (a:=3) (f:=[(2, 6), (7, 2), (103, 1)]) (.cons p2 (.cons p7 (.cons p103 .nil))) (by decide +kernel)
private theorem p41345153 : Nat.Prime 41345153 :=
  certified_prime (a:=3) (f:=[(2, 7), (323009, 1)]) (.cons p2 (.cons p323009 .nil)) (by decide +kernel)
private theorem row1606 : Covered 1606 1607 :=
  one (certified_pair (j:=1606) (d:=255) p41344643 p41345153 (by decide +kernel))
private theorem p37633 : Nat.Prime 37633 :=
  certified_prime (a:=5) (f:=[(2, 8), (3, 1), (7, 2)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p827927 : Nat.Prime 827927 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (37633, 1)]) (.cons p2 (.cons p11 (.cons p37633 .nil))) (by decide +kernel)
private theorem p41396351 : Nat.Prime 41396351 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 2), (827927, 1)]) (.cons p2 (.cons p5 (.cons p827927 .nil))) (by decide +kernel)
private theorem p3217 : Nat.Prime 3217 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p67 .nil))) (by decide +kernel)
private theorem p41396357 : Nat.Prime 41396357 :=
  certified_prime (a:=2) (f:=[(2, 2), (3217, 2)]) (.cons p2 (.cons p3217 .nil)) (by decide +kernel)
private theorem row1607 : Covered 1607 1608 :=
  one (certified_pair (j:=1607) (d:=3) p41396351 p41396357 (by decide +kernel))
private theorem p311 : Nat.Prime 311 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (31, 1)]) (.cons p2 (.cons p5 (.cons p31 .nil))) (by decide +kernel)
private theorem p1867 : Nat.Prime 1867 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (311, 1)]) (.cons p2 (.cons p3 (.cons p311 .nil))) (by decide +kernel)
private theorem p41447401 : Nat.Prime 41447401 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (5, 2), (37, 1), (1867, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 (.cons p1867 .nil))))) (by decide +kernel)
private theorem p6361 : Nat.Prime 6361 :=
  certified_prime (a:=19) (f:=[(2, 3), (3, 1), (5, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p53 .nil)))) (by decide +kernel)
private theorem p6908047 : Nat.Prime 6908047 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (181, 1), (6361, 1)]) (.cons p2 (.cons p3 (.cons p181 (.cons p6361 .nil)))) (by decide +kernel)
private theorem p41448283 : Nat.Prime 41448283 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (6908047, 1)]) (.cons p2 (.cons p3 (.cons p6908047 .nil))) (by decide +kernel)
private theorem row1608 : Covered 1608 1609 :=
  one (certified_pair (j:=1608) (d:=441) p41447401 p41448283 (by decide +kernel))
private theorem p2971 : Nat.Prime 2971 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 3), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p106957 : Nat.Prime 106957 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (2971, 1)]) (.cons p2 (.cons p3 (.cons p2971 .nil))) (by decide +kernel)
private theorem p41499317 : Nat.Prime 41499317 :=
  certified_prime (a:=2) (f:=[(2, 2), (97, 1), (106957, 1)]) (.cons p2 (.cons p97 (.cons p106957 .nil))) (by decide +kernel)
private theorem p2393 : Nat.Prime 2393 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (23, 1)]) (.cons p2 (.cons p13 (.cons p23 .nil))) (by decide +kernel)
private theorem p41499407 : Nat.Prime 41499407 :=
  certified_prime (a:=10) (f:=[(2, 1), (13, 1), (23, 1), (29, 1), (2393, 1)]) (.cons p2 (.cons p13 (.cons p23 (.cons p29 (.cons p2393 .nil))))) (by decide +kernel)
private theorem row1609 : Covered 1609 1610 :=
  one (certified_pair (j:=1609) (d:=45) p41499317 p41499407 (by decide +kernel))
private theorem p1873 : Nat.Prime 1873 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p176063 : Nat.Prime 176063 :=
  certified_prime (a:=5) (f:=[(2, 1), (47, 1), (1873, 1)]) (.cons p2 (.cons p47 (.cons p1873 .nil))) (by decide +kernel)
private theorem p41550869 : Nat.Prime 41550869 :=
  certified_prime (a:=2) (f:=[(2, 2), (59, 1), (176063, 1)]) (.cons p2 (.cons p59 (.cons p176063 .nil))) (by decide +kernel)
private theorem p41550959 : Nat.Prime 41550959 :=
  certified_prime (a:=7) (f:=[(2, 1), (17, 1), (41, 2), (727, 1)]) (.cons p2 (.cons p17 (.cons p41 (.cons p727 .nil)))) (by decide +kernel)
private theorem row1610 : Covered 1610 1611 :=
  one (certified_pair (j:=1610) (d:=45) p41550869 p41550959 (by decide +kernel))
private theorem p1733 : Nat.Prime 1733 :=
  certified_prime (a:=2) (f:=[(2, 2), (433, 1)]) (.cons p2 (.cons p433 .nil)) (by decide +kernel)
private theorem p4001 : Nat.Prime 4001 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 3)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p41602399 : Nat.Prime 41602399 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1733, 1), (4001, 1)]) (.cons p2 (.cons p3 (.cons p1733 (.cons p4001 .nil)))) (by decide +kernel)
private theorem p123817 : Nat.Prime 123817 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (7, 1), (11, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p67 .nil))))) (by decide +kernel)
private theorem p495269 : Nat.Prime 495269 :=
  certified_prime (a:=2) (f:=[(2, 2), (123817, 1)]) (.cons p2 (.cons p123817 .nil)) (by decide +kernel)
private theorem p41602597 : Nat.Prime 41602597 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (495269, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p495269 .nil)))) (by decide +kernel)
private theorem row1611 : Covered 1611 1612 :=
  one (certified_pair (j:=1611) (d:=99) p41602399 p41602597 (by decide +kernel))
private theorem p1487641 : Nat.Prime 1487641 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 1), (5, 1), (7, 2), (11, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p23 .nil)))))) (by decide +kernel)
private theorem p41653949 : Nat.Prime 41653949 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (1487641, 1)]) (.cons p2 (.cons p7 (.cons p1487641 .nil))) (by decide +kernel)
private theorem p507979 : Nat.Prime 507979 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (23, 1), (409, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p409 .nil)))) (by decide +kernel)
private theorem p41654279 : Nat.Prime 41654279 :=
  certified_prime (a:=7) (f:=[(2, 1), (41, 1), (507979, 1)]) (.cons p2 (.cons p41 (.cons p507979 .nil))) (by decide +kernel)
private theorem row1612 : Covered 1612 1613 :=
  one (certified_pair (j:=1612) (d:=165) p41653949 p41654279 (by decide +kernel))
private theorem p3299 : Nat.Prime 3299 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (97, 1)]) (.cons p2 (.cons p17 (.cons p97 .nil))) (by decide +kernel)
private theorem p6599 : Nat.Prime 6599 :=
  certified_prime (a:=13) (f:=[(2, 1), (3299, 1)]) (.cons p2 (.cons p3299 .nil)) (by decide +kernel)
private theorem p41705681 : Nat.Prime 41705681 :=
  certified_prime (a:=6) (f:=[(2, 4), (5, 1), (79, 1), (6599, 1)]) (.cons p2 (.cons p5 (.cons p79 (.cons p6599 .nil)))) (by decide +kernel)
private theorem p20852921 : Nat.Prime 20852921 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (11, 1), (83, 1), (571, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p83 (.cons p571 .nil))))) (by decide +kernel)
private theorem p41705843 : Nat.Prime 41705843 :=
  certified_prime (a:=2) (f:=[(2, 1), (20852921, 1)]) (.cons p2 (.cons p20852921 .nil)) (by decide +kernel)
private theorem row1613 : Covered 1613 1614 :=
  one (certified_pair (j:=1613) (d:=81) p41705681 p41705843 (by decide +kernel))
private theorem p41757271 : Nat.Prime 41757271 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (17, 1), (41, 1), (1997, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p41 (.cons p1997 .nil)))))) (by decide +kernel)
private theorem p587 : Nat.Prime 587 :=
  certified_prime (a:=2) (f:=[(2, 1), (293, 1)]) (.cons p2 (.cons p293 .nil)) (by decide +kernel)
private theorem p66919 : Nat.Prime 66919 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (19, 1), (587, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p587 .nil)))) (by decide +kernel)
private theorem p267677 : Nat.Prime 267677 :=
  certified_prime (a:=2) (f:=[(2, 2), (66919, 1)]) (.cons p2 (.cons p66919 .nil)) (by decide +kernel)
private theorem p41757613 : Nat.Prime 41757613 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (267677, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p267677 .nil)))) (by decide +kernel)
private theorem row1614 : Covered 1614 1615 :=
  one (certified_pair (j:=1614) (d:=171) p41757271 p41757613 (by decide +kernel))
private theorem p3457 : Nat.Prime 3457 :=
  certified_prime (a:=7) (f:=[(2, 7), (3, 3)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p1511 : Nat.Prime 1511 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (151, 1)]) (.cons p2 (.cons p5 (.cons p151 .nil))) (by decide +kernel)
private theorem p3023 : Nat.Prime 3023 :=
  certified_prime (a:=5) (f:=[(2, 1), (1511, 1)]) (.cons p2 (.cons p1511 .nil)) (by decide +kernel)
private theorem p6047 : Nat.Prime 6047 :=
  certified_prime (a:=5) (f:=[(2, 1), (3023, 1)]) (.cons p2 (.cons p3023 .nil)) (by decide +kernel)
private theorem p41808959 : Nat.Prime 41808959 :=
  certified_prime (a:=11) (f:=[(2, 1), (3457, 1), (6047, 1)]) (.cons p2 (.cons p3457 (.cons p6047 .nil))) (by decide +kernel)
private theorem p41809349 : Nat.Prime 41809349 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (19, 1), (103, 1), (109, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p103 (.cons p109 .nil))))) (by decide +kernel)
private theorem row1615 : Covered 1615 1616 :=
  one (certified_pair (j:=1615) (d:=195) p41808959 p41809349 (by decide +kernel))
private theorem p9929 : Nat.Prime 9929 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (73, 1)]) (.cons p2 (.cons p17 (.cons p73 .nil))) (by decide +kernel)
private theorem p615599 : Nat.Prime 615599 :=
  certified_prime (a:=17) (f:=[(2, 1), (31, 1), (9929, 1)]) (.cons p2 (.cons p31 (.cons p9929 .nil))) (by decide +kernel)
private theorem p41860733 : Nat.Prime 41860733 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (615599, 1)]) (.cons p2 (.cons p17 (.cons p615599 .nil))) (by decide +kernel)
private theorem p1129 : Nat.Prime 1129 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p18539 : Nat.Prime 18539 :=
  certified_prime (a:=6) (f:=[(2, 1), (13, 1), (23, 1), (31, 1)]) (.cons p2 (.cons p13 (.cons p23 (.cons p31 .nil)))) (by decide +kernel)
private theorem p41861063 : Nat.Prime 41861063 :=
  certified_prime (a:=5) (f:=[(2, 1), (1129, 1), (18539, 1)]) (.cons p2 (.cons p1129 (.cons p18539 .nil))) (by decide +kernel)
private theorem row1616 : Covered 1616 1617 :=
  one (certified_pair (j:=1616) (d:=165) p41860733 p41861063 (by decide +kernel))
private theorem p859 : Nat.Prime 859 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p41912329 : Nat.Prime 41912329 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (19, 1), (107, 1), (859, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p107 (.cons p859 .nil))))) (by decide +kernel)
private theorem p110881 : Nat.Prime 110881 :=
  certified_prime (a:=69) (f:=[(2, 5), (3, 2), (5, 1), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 .nil))))) (by decide +kernel)
private theorem p41913019 : Nat.Prime 41913019 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (7, 1), (110881, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p110881 .nil)))) (by decide +kernel)
private theorem row1617 : Covered 1617 1618 :=
  one (certified_pair (j:=1617) (d:=345) p41912329 p41913019 (by decide +kernel))
private theorem p461 : Nat.Prime 461 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p23 .nil))) (by decide +kernel)
private theorem p2767 : Nat.Prime 2767 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (461, 1)]) (.cons p2 (.cons p3 (.cons p461 .nil))) (by decide +kernel)
private theorem p7583 : Nat.Prime 7583 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (223, 1)]) (.cons p2 (.cons p17 (.cons p223 .nil))) (by decide +kernel)
private theorem p41964323 : Nat.Prime 41964323 :=
  certified_prime (a:=2) (f:=[(2, 1), (2767, 1), (7583, 1)]) (.cons p2 (.cons p2767 (.cons p7583 .nil))) (by decide +kernel)
private theorem p353 : Nat.Prime 353 :=
  certified_prime (a:=3) (f:=[(2, 5), (11, 1)]) (.cons p2 (.cons p11 .nil)) (by decide +kernel)
private theorem p743 : Nat.Prime 743 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (53, 1)]) (.cons p2 (.cons p7 (.cons p53 .nil))) (by decide +kernel)
private theorem p41964641 : Nat.Prime 41964641 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (353, 1), (743, 1)]) (.cons p2 (.cons p5 (.cons p353 (.cons p743 .nil)))) (by decide +kernel)
private theorem row1618 : Covered 1618 1619 :=
  one (certified_pair (j:=1618) (d:=159) p41964323 p41964641 (by decide +kernel))
private theorem p4201621 : Nat.Prime 4201621 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (239, 1), (293, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p239 (.cons p293 .nil))))) (by decide +kernel)
private theorem p42016211 : Nat.Prime 42016211 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (4201621, 1)]) (.cons p2 (.cons p5 (.cons p4201621 .nil))) (by decide +kernel)
private theorem p257 : Nat.Prime 257 :=
  certified_prime (a:=3) (f:=[(2, 8)]) (.cons p2 .nil) (by decide +kernel)
private theorem p2626027 : Nat.Prime 2626027 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (131, 1), (257, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p131 (.cons p257 .nil))))) (by decide +kernel)
private theorem p42016433 : Nat.Prime 42016433 :=
  certified_prime (a:=3) (f:=[(2, 4), (2626027, 1)]) (.cons p2 (.cons p2626027 .nil)) (by decide +kernel)
private theorem row1619 : Covered 1619 1620 :=
  one (certified_pair (j:=1619) (d:=111) p42016211 p42016433 (by decide +kernel))
private theorem p1117 : Nat.Prime 1117 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p6703 : Nat.Prime 6703 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (1117, 1)]) (.cons p2 (.cons p3 (.cons p1117 .nil))) (by decide +kernel)
private theorem p42068029 : Nat.Prime 42068029 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (523, 1), (6703, 1)]) (.cons p2 (.cons p3 (.cons p523 (.cons p6703 .nil)))) (by decide +kernel)
private theorem p1153 : Nat.Prime 1153 :=
  certified_prime (a:=5) (f:=[(2, 7), (3, 2)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p1013 : Nat.Prime 1013 :=
  certified_prime (a:=3) (f:=[(2, 2), (11, 1), (23, 1)]) (.cons p2 (.cons p11 (.cons p23 .nil))) (by decide +kernel)
private theorem p2027 : Nat.Prime 2027 :=
  certified_prime (a:=2) (f:=[(2, 1), (1013, 1)]) (.cons p2 (.cons p1013 .nil)) (by decide +kernel)
private theorem p42068359 : Nat.Prime 42068359 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (1153, 1), (2027, 1)]) (.cons p2 (.cons p3 (.cons p1153 (.cons p2027 .nil)))) (by decide +kernel)
private theorem row1620 : Covered 1620 1621 :=
  one (certified_pair (j:=1620) (d:=165) p42068029 p42068359 (by decide +kernel))
private theorem p5503 : Nat.Prime 5503 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p131 .nil)))) (by decide +kernel)
private theorem p42119963 : Nat.Prime 42119963 :=
  certified_prime (a:=2) (f:=[(2, 1), (43, 1), (89, 1), (5503, 1)]) (.cons p2 (.cons p43 (.cons p89 (.cons p5503 .nil)))) (by decide +kernel)
private theorem p42120233 : Nat.Prime 42120233 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (11, 1), (101, 1), (677, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p101 (.cons p677 .nil))))) (by decide +kernel)
private theorem row1621 : Covered 1621 1622 :=
  one (certified_pair (j:=1621) (d:=135) p42119963 p42120233 (by decide +kernel))
private theorem p75307 : Nat.Prime 75307 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (163, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p163 .nil))))) (by decide +kernel)
private theorem p5271491 : Nat.Prime 5271491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (75307, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p75307 .nil)))) (by decide +kernel)
private theorem p42171929 : Nat.Prime 42171929 :=
  certified_prime (a:=3) (f:=[(2, 3), (5271491, 1)]) (.cons p2 (.cons p5271491 .nil)) (by decide +kernel)
private theorem p21023 : Nat.Prime 21023 :=
  certified_prime (a:=5) (f:=[(2, 1), (23, 1), (457, 1)]) (.cons p2 (.cons p23 (.cons p457 .nil))) (by decide +kernel)
private theorem p42172139 : Nat.Prime 42172139 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (59, 1), (21023, 1)]) (.cons p2 (.cons p17 (.cons p59 (.cons p21023 .nil)))) (by decide +kernel)
private theorem row1622 : Covered 1622 1623 :=
  one (certified_pair (j:=1622) (d:=105) p42171929 p42172139 (by decide +kernel))
private theorem p1559 : Nat.Prime 1559 :=
  certified_prime (a:=19) (f:=[(2, 1), (19, 1), (41, 1)]) (.cons p2 (.cons p19 (.cons p41 .nil))) (by decide +kernel)
private theorem p42223957 : Nat.Prime 42223957 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (37, 1), (61, 1), (1559, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p61 (.cons p1559 .nil))))) (by decide +kernel)
private theorem p227011 : Nat.Prime 227011 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (23, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p23 (.cons p47 .nil)))))) (by decide +kernel)
private theorem p42224047 : Nat.Prime 42224047 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 1), (31, 1), (227011, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p227011 .nil)))) (by decide +kernel)
private theorem row1623 : Covered 1623 1624 :=
  one (certified_pair (j:=1623) (d:=45) p42223957 p42224047 (by decide +kernel))
private theorem p12703 : Nat.Prime 12703 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (29, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p73 .nil)))) (by decide +kernel)
private theorem p203249 : Nat.Prime 203249 :=
  certified_prime (a:=3) (f:=[(2, 4), (12703, 1)]) (.cons p2 (.cons p12703 .nil)) (by decide +kernel)
private theorem p406499 : Nat.Prime 406499 :=
  certified_prime (a:=2) (f:=[(2, 1), (203249, 1)]) (.cons p2 (.cons p203249 .nil)) (by decide +kernel)
private theorem p42275897 : Nat.Prime 42275897 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (406499, 1)]) (.cons p2 (.cons p13 (.cons p406499 .nil))) (by decide +kernel)
private theorem p406501 : Nat.Prime 406501 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 3), (271, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p271 .nil)))) (by decide +kernel)
private theorem p21138053 : Nat.Prime 21138053 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (406501, 1)]) (.cons p2 (.cons p13 (.cons p406501 .nil))) (by decide +kernel)
private theorem p42276107 : Nat.Prime 42276107 :=
  certified_prime (a:=2) (f:=[(2, 1), (21138053, 1)]) (.cons p2 (.cons p21138053 .nil)) (by decide +kernel)
private theorem row1624 : Covered 1624 1625 :=
  one (certified_pair (j:=1624) (d:=105) p42275897 p42276107 (by decide +kernel))
private theorem p947 : Nat.Prime 947 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (43, 1)]) (.cons p2 (.cons p11 (.cons p43 .nil))) (by decide +kernel)
private theorem p70079 : Nat.Prime 70079 :=
  certified_prime (a:=7) (f:=[(2, 1), (37, 1), (947, 1)]) (.cons p2 (.cons p37 (.cons p947 .nil))) (by decide +kernel)
private theorem p140159 : Nat.Prime 140159 :=
  certified_prime (a:=13) (f:=[(2, 1), (70079, 1)]) (.cons p2 (.cons p70079 .nil)) (by decide +kernel)
private theorem p42328019 : Nat.Prime 42328019 :=
  certified_prime (a:=2) (f:=[(2, 1), (151, 1), (140159, 1)]) (.cons p2 (.cons p151 (.cons p140159 .nil))) (by decide +kernel)
private theorem p19891 : Nat.Prime 19891 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (13, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p17 .nil))))) (by decide +kernel)
private theorem p42328049 : Nat.Prime 42328049 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (19, 1), (19891, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p19891 .nil)))) (by decide +kernel)
private theorem row1625 : Covered 1625 1626 :=
  one (certified_pair (j:=1625) (d:=15) p42328019 p42328049 (by decide +kernel))
private theorem p2617 : Nat.Prime 2617 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p109 .nil))) (by decide +kernel)
private theorem p2699 : Nat.Prime 2699 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (71, 1)]) (.cons p2 (.cons p19 (.cons p71 .nil))) (by decide +kernel)
private theorem p42379699 : Nat.Prime 42379699 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (2617, 1), (2699, 1)]) (.cons p2 (.cons p3 (.cons p2617 (.cons p2699 .nil)))) (by decide +kernel)
private theorem p617 : Nat.Prime 617 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (11, 1)]) (.cons p2 (.cons p7 (.cons p11 .nil))) (by decide +kernel)
private theorem p42380497 : Nat.Prime 42380497 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 4), (53, 1), (617, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p617 .nil)))) (by decide +kernel)
private theorem row1626 : Covered 1626 1627 :=
  one (certified_pair (j:=1626) (d:=399) p42379699 p42380497 (by decide +kernel))
private theorem p21649 : Nat.Prime 21649 :=
  certified_prime (a:=14) (f:=[(2, 4), (3, 1), (11, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p41 .nil)))) (by decide +kernel)
private theorem p42432041 : Nat.Prime 42432041 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (7, 2), (21649, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p21649 .nil)))) (by decide +kernel)
private theorem p521 : Nat.Prime 521 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p1928743 : Nat.Prime 1928743 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (521, 1), (617, 1)]) (.cons p2 (.cons p3 (.cons p521 (.cons p617 .nil)))) (by decide +kernel)
private theorem p42432347 : Nat.Prime 42432347 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (1928743, 1)]) (.cons p2 (.cons p11 (.cons p1928743 .nil))) (by decide +kernel)
private theorem row1627 : Covered 1627 1628 :=
  one (certified_pair (j:=1627) (d:=153) p42432041 p42432347 (by decide +kernel))
private theorem p17761 : Nat.Prime 17761 :=
  certified_prime (a:=19) (f:=[(2, 5), (3, 1), (5, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 .nil)))) (by decide +kernel)
private theorem p42484313 : Nat.Prime 42484313 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (23, 1), (17761, 1)]) (.cons p2 (.cons p13 (.cons p23 (.cons p17761 .nil)))) (by decide +kernel)
private theorem p606919 : Nat.Prime 606919 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (13, 1), (31, 1), (251, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p31 (.cons p251 .nil))))) (by decide +kernel)
private theorem p42484331 : Nat.Prime 42484331 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (606919, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p606919 .nil)))) (by decide +kernel)
private theorem row1628 : Covered 1628 1629 :=
  one (certified_pair (j:=1628) (d:=9) p42484313 p42484331 (by decide +kernel))
private theorem p42536293 : Nat.Prime 42536293 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (23, 1), (229, 1), (673, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p229 (.cons p673 .nil))))) (by decide +kernel)
private theorem p1553 : Nat.Prime 1553 :=
  certified_prime (a:=3) (f:=[(2, 4), (97, 1)]) (.cons p2 (.cons p97 .nil)) (by decide +kernel)
private theorem p42536671 : Nat.Prime 42536671 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (83, 1), (1553, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p83 (.cons p1553 .nil)))))) (by decide +kernel)
private theorem row1629 : Covered 1629 1630 :=
  one (certified_pair (j:=1629) (d:=189) p42536293 p42536671 (by decide +kernel))
private theorem p1471 : Nat.Prime 1471 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (7, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p967919 : Nat.Prime 967919 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (47, 1), (1471, 1)]) (.cons p2 (.cons p7 (.cons p47 (.cons p1471 .nil)))) (by decide +kernel)
private theorem p42588437 : Nat.Prime 42588437 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (967919, 1)]) (.cons p2 (.cons p11 (.cons p967919 .nil))) (by decide +kernel)
private theorem p2753 : Nat.Prime 2753 :=
  certified_prime (a:=3) (f:=[(2, 6), (43, 1)]) (.cons p2 (.cons p43 .nil)) (by decide +kernel)
private theorem p42588911 : Nat.Prime 42588911 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (13, 1), (17, 1), (2753, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p17 (.cons p2753 .nil)))))) (by decide +kernel)
private theorem row1630 : Covered 1630 1631 :=
  one (certified_pair (j:=1630) (d:=237) p42588437 p42588911 (by decide +kernel))
private theorem p967 : Nat.Prime 967 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 .nil)))) (by decide +kernel)
private theorem p1640033 : Nat.Prime 1640033 :=
  certified_prime (a:=3) (f:=[(2, 5), (53, 1), (967, 1)]) (.cons p2 (.cons p53 (.cons p967 .nil))) (by decide +kernel)
private theorem p42640859 : Nat.Prime 42640859 :=
  certified_prime (a:=6) (f:=[(2, 1), (13, 1), (1640033, 1)]) (.cons p2 (.cons p13 (.cons p1640033 .nil))) (by decide +kernel)
private theorem p410009 : Nat.Prime 410009 :=
  certified_prime (a:=3) (f:=[(2, 3), (53, 1), (967, 1)]) (.cons p2 (.cons p53 (.cons p967 .nil))) (by decide +kernel)
private theorem p42640937 : Nat.Prime 42640937 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (410009, 1)]) (.cons p2 (.cons p13 (.cons p410009 .nil))) (by decide +kernel)
private theorem row1631 : Covered 1631 1632 :=
  one (certified_pair (j:=1631) (d:=39) p42640859 p42640937 (by decide +kernel))
private theorem p42693121 : Nat.Prime 42693121 :=
  certified_prime (a:=29) (f:=[(2, 9), (3, 2), (5, 1), (17, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p109 .nil))))) (by decide +kernel)
private theorem p1747 : Nat.Prime 1747 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (97, 1)]) (.cons p2 (.cons p3 (.cons p97 .nil))) (by decide +kernel)
private theorem p4073 : Nat.Prime 4073 :=
  certified_prime (a:=3) (f:=[(2, 3), (509, 1)]) (.cons p2 (.cons p509 .nil)) (by decide +kernel)
private theorem p42693187 : Nat.Prime 42693187 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1747, 1), (4073, 1)]) (.cons p2 (.cons p3 (.cons p1747 (.cons p4073 .nil)))) (by decide +kernel)
private theorem row1632 : Covered 1632 1633 :=
  one (certified_pair (j:=1632) (d:=33) p42693121 p42693187 (by decide +kernel))
private theorem p689441 : Nat.Prime 689441 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (31, 1), (139, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p139 .nil)))) (by decide +kernel)
private theorem p42745343 : Nat.Prime 42745343 :=
  certified_prime (a:=5) (f:=[(2, 1), (31, 1), (689441, 1)]) (.cons p2 (.cons p31 (.cons p689441 .nil))) (by decide +kernel)
private theorem p1033 : Nat.Prime 1033 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p43 .nil))) (by decide +kernel)
private theorem p42745541 : Nat.Prime 42745541 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (1033, 1), (2069, 1)]) (.cons p2 (.cons p5 (.cons p1033 (.cons p2069 .nil)))) (by decide +kernel)
private theorem row1633 : Covered 1633 1634 :=
  one (certified_pair (j:=1633) (d:=99) p42745343 p42745541 (by decide +kernel))
private theorem p6841 : Nat.Prime 6841 :=
  certified_prime (a:=22) (f:=[(2, 3), (3, 2), (5, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p42797297 : Nat.Prime 42797297 :=
  certified_prime (a:=3) (f:=[(2, 4), (17, 1), (23, 1), (6841, 1)]) (.cons p2 (.cons p17 (.cons p23 (.cons p6841 .nil)))) (by decide +kernel)
private theorem p241 : Nat.Prime 241 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p1009 : Nat.Prime 1009 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p88793 : Nat.Prime 88793 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (1009, 1)]) (.cons p2 (.cons p11 (.cons p1009 .nil))) (by decide +kernel)
private theorem p42798227 : Nat.Prime 42798227 :=
  certified_prime (a:=2) (f:=[(2, 1), (241, 1), (88793, 1)]) (.cons p2 (.cons p241 (.cons p88793 .nil))) (by decide +kernel)
private theorem row1634 : Covered 1634 1635 :=
  one (certified_pair (j:=1634) (d:=465) p42797297 p42798227 (by decide +kernel))
private theorem p5659 : Nat.Prime 5659 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p41 .nil)))) (by decide +kernel)
private theorem p42849949 : Nat.Prime 42849949 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (631, 1), (5659, 1)]) (.cons p2 (.cons p3 (.cons p631 (.cons p5659 .nil)))) (by decide +kernel)
private theorem p3511 : Nat.Prime 3511 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 3), (5, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p21067 : Nat.Prime 21067 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (3511, 1)]) (.cons p2 (.cons p3 (.cons p3511 .nil))) (by decide +kernel)
private theorem p42850279 : Nat.Prime 42850279 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (113, 1), (21067, 1)]) (.cons p2 (.cons p3 (.cons p113 (.cons p21067 .nil)))) (by decide +kernel)
private theorem row1635 : Covered 1635 1636 :=
  one (certified_pair (j:=1635) (d:=165) p42849949 p42850279 (by decide +kernel))
private theorem p5651 : Nat.Prime 5651 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (113, 1)]) (.cons p2 (.cons p5 (.cons p113 .nil))) (by decide +kernel)
private theorem p42902393 : Nat.Prime 42902393 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (73, 1), (5651, 1)]) (.cons p2 (.cons p13 (.cons p73 (.cons p5651 .nil)))) (by decide +kernel)
private theorem p42902603 : Nat.Prime 42902603 :=
  certified_prime (a:=2) (f:=[(2, 1), (71, 1), (431, 1), (701, 1)]) (.cons p2 (.cons p71 (.cons p431 (.cons p701 .nil)))) (by decide +kernel)
private theorem row1636 : Covered 1636 1637 :=
  one (certified_pair (j:=1636) (d:=105) p42902393 p42902603 (by decide +kernel))
private theorem p22073 : Nat.Prime 22073 :=
  certified_prime (a:=3) (f:=[(2, 3), (31, 1), (89, 1)]) (.cons p2 (.cons p31 (.cons p89 .nil))) (by decide +kernel)
private theorem p42954059 : Nat.Prime 42954059 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (139, 1), (22073, 1)]) (.cons p2 (.cons p7 (.cons p139 (.cons p22073 .nil)))) (by decide +kernel)
private theorem p89491 : Nat.Prime 89491 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (19, 1), (157, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p157 .nil))))) (by decide +kernel)
private theorem p536947 : Nat.Prime 536947 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (89491, 1)]) (.cons p2 (.cons p3 (.cons p89491 .nil))) (by decide +kernel)
private theorem p5369471 : Nat.Prime 5369471 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (536947, 1)]) (.cons p2 (.cons p5 (.cons p536947 .nil))) (by decide +kernel)
private theorem p42955769 : Nat.Prime 42955769 :=
  certified_prime (a:=3) (f:=[(2, 3), (5369471, 1)]) (.cons p2 (.cons p5369471 .nil)) (by decide +kernel)
private theorem row1637 : Covered 1637 1638 :=
  one (certified_pair (j:=1637) (d:=855) p42954059 p42955769 (by decide +kernel))
private theorem p51199 : Nat.Prime 51199 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 1), (7, 1), (23, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 (.cons p53 .nil))))) (by decide +kernel)
private theorem p1433573 : Nat.Prime 1433573 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (51199, 1)]) (.cons p2 (.cons p7 (.cons p51199 .nil))) (by decide +kernel)
private theorem p43007191 : Nat.Prime 43007191 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (1433573, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1433573 .nil)))) (by decide +kernel)
private theorem p971 : Nat.Prime 971 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (97, 1)]) (.cons p2 (.cons p5 (.cons p97 .nil))) (by decide +kernel)
private theorem p3691 : Nat.Prime 3691 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 .nil)))) (by decide +kernel)
private theorem p43007533 : Nat.Prime 43007533 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (971, 1), (3691, 1)]) (.cons p2 (.cons p3 (.cons p971 (.cons p3691 .nil)))) (by decide +kernel)
private theorem row1638 : Covered 1638 1639 :=
  one (certified_pair (j:=1638) (d:=171) p43007191 p43007533 (by decide +kernel))
private theorem p694511 : Nat.Prime 694511 :=
  certified_prime (a:=22) (f:=[(2, 1), (5, 1), (199, 1), (349, 1)]) (.cons p2 (.cons p5 (.cons p199 (.cons p349 .nil)))) (by decide +kernel)
private theorem p43059683 : Nat.Prime 43059683 :=
  certified_prime (a:=2) (f:=[(2, 1), (31, 1), (694511, 1)]) (.cons p2 (.cons p31 (.cons p694511 .nil))) (by decide +kernel)
private theorem p2153 : Nat.Prime 2153 :=
  certified_prime (a:=3) (f:=[(2, 3), (269, 1)]) (.cons p2 (.cons p269 .nil)) (by decide +kernel)
private theorem p43060001 : Nat.Prime 43060001 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 4), (2153, 1)]) (.cons p2 (.cons p5 (.cons p2153 .nil))) (by decide +kernel)
private theorem row1639 : Covered 1639 1640 :=
  one (certified_pair (j:=1639) (d:=159) p43059683 p43060001 (by decide +kernel))
private theorem p5779 : Nat.Prime 5779 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (107, 1)]) (.cons p2 (.cons p3 (.cons p107 .nil))) (by decide +kernel)
private theorem p57791 : Nat.Prime 57791 :=
  certified_prime (a:=26) (f:=[(2, 1), (5, 1), (5779, 1)]) (.cons p2 (.cons p5 (.cons p5779 .nil))) (by decide +kernel)
private theorem p43112087 : Nat.Prime 43112087 :=
  certified_prime (a:=5) (f:=[(2, 1), (373, 1), (57791, 1)]) (.cons p2 (.cons p373 (.cons p57791 .nil))) (by decide +kernel)
private theorem p313 : Nat.Prime 313 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p43112621 : Nat.Prime 43112621 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (71, 1), (97, 1), (313, 1)]) (.cons p2 (.cons p5 (.cons p71 (.cons p97 (.cons p313 .nil))))) (by decide +kernel)
private theorem row1640 : Covered 1640 1641 :=
  one (certified_pair (j:=1640) (d:=267) p43112087 p43112621 (by decide +kernel))
private theorem p109001 : Nat.Prime 109001 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 3), (109, 1)]) (.cons p2 (.cons p5 (.cons p109 .nil))) (by decide +kernel)
private theorem p7194067 : Nat.Prime 7194067 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (109001, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p109001 .nil)))) (by decide +kernel)
private theorem p43164403 : Nat.Prime 43164403 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7194067, 1)]) (.cons p2 (.cons p3 (.cons p7194067 .nil))) (by decide +kernel)
private theorem p29009 : Nat.Prime 29009 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 2), (37, 1)]) (.cons p2 (.cons p7 (.cons p37 .nil))) (by decide +kernel)
private theorem p43165393 : Nat.Prime 43165393 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (31, 1), (29009, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p29009 .nil)))) (by decide +kernel)
private theorem row1641 : Covered 1641 1642 :=
  one (certified_pair (j:=1641) (d:=495) p43164403 p43165393 (by decide +kernel))
private theorem p40771 : Nat.Prime 40771 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 3), (5, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p151 .nil)))) (by decide +kernel)
private theorem p43217261 : Nat.Prime 43217261 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (53, 1), (40771, 1)]) (.cons p2 (.cons p5 (.cons p53 (.cons p40771 .nil)))) (by decide +kernel)
private theorem p164953 : Nat.Prime 164953 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (29, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p79 .nil)))) (by decide +kernel)
private theorem p43217687 : Nat.Prime 43217687 :=
  certified_prime (a:=5) (f:=[(2, 1), (131, 1), (164953, 1)]) (.cons p2 (.cons p131 (.cons p164953 .nil))) (by decide +kernel)
private theorem row1642 : Covered 1642 1643 :=
  one (certified_pair (j:=1642) (d:=213) p43217261 p43217687 (by decide +kernel))
private theorem p3191 : Nat.Prime 3191 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (11, 1), (29, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p29 .nil)))) (by decide +kernel)
private theorem p4326997 : Nat.Prime 4326997 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (113, 1), (3191, 1)]) (.cons p2 (.cons p3 (.cons p113 (.cons p3191 .nil)))) (by decide +kernel)
private theorem p43269971 : Nat.Prime 43269971 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (4326997, 1)]) (.cons p2 (.cons p5 (.cons p4326997 .nil))) (by decide +kernel)
private theorem p211 : Nat.Prime 211 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p1831 : Nat.Prime 1831 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p61 .nil)))) (by decide +kernel)
private theorem p43270193 : Nat.Prime 43270193 :=
  certified_prime (a:=5) (f:=[(2, 4), (7, 1), (211, 1), (1831, 1)]) (.cons p2 (.cons p7 (.cons p211 (.cons p1831 .nil)))) (by decide +kernel)
private theorem row1643 : Covered 1643 1644 :=
  one (certified_pair (j:=1643) (d:=111) p43269971 p43270193 (by decide +kernel))
private theorem p144409 : Nat.Prime 144409 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (11, 1), (547, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p547 .nil)))) (by decide +kernel)
private theorem p43322701 : Nat.Prime 43322701 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 2), (144409, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p144409 .nil)))) (by decide +kernel)
private theorem p43322743 : Nat.Prime 43322743 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (443, 1), (1811, 1)]) (.cons p2 (.cons p3 (.cons p443 (.cons p1811 .nil)))) (by decide +kernel)
private theorem row1644 : Covered 1644 1645 :=
  one (certified_pair (j:=1644) (d:=21) p43322701 p43322743 (by decide +kernel))
private theorem p3739 : Nat.Prime 3739 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (7, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p89 .nil)))) (by decide +kernel)
private theorem p14957 : Nat.Prime 14957 :=
  certified_prime (a:=2) (f:=[(2, 2), (3739, 1)]) (.cons p2 (.cons p3739 .nil)) (by decide +kernel)
private theorem p43375301 : Nat.Prime 43375301 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (29, 1), (14957, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p14957 .nil)))) (by decide +kernel)
private theorem p479 : Nat.Prime 479 :=
  certified_prime (a:=13) (f:=[(2, 1), (239, 1)]) (.cons p2 (.cons p239 .nil)) (by decide +kernel)
private theorem p40237 : Nat.Prime 40237 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (479, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p479 .nil)))) (by decide +kernel)
private theorem p43375487 : Nat.Prime 43375487 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 2), (11, 1), (40237, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p40237 .nil)))) (by decide +kernel)
private theorem row1645 : Covered 1645 1646 :=
  one (certified_pair (j:=1645) (d:=93) p43375301 p43375487 (by decide +kernel))
private theorem p18719 : Nat.Prime 18719 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 2), (191, 1)]) (.cons p2 (.cons p7 (.cons p191 .nil))) (by decide +kernel)
private theorem p21714041 : Nat.Prime 21714041 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (29, 1), (18719, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p18719 .nil)))) (by decide +kernel)
private theorem p43428083 : Nat.Prime 43428083 :=
  certified_prime (a:=2) (f:=[(2, 1), (21714041, 1)]) (.cons p2 (.cons p21714041 .nil)) (by decide +kernel)
private theorem p43428113 : Nat.Prime 43428113 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 2), (13, 1), (4261, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p4261 .nil)))) (by decide +kernel)
private theorem row1646 : Covered 1646 1647 :=
  one (certified_pair (j:=1646) (d:=15) p43428083 p43428113 (by decide +kernel))
private theorem p15551 : Nat.Prime 15551 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (311, 1)]) (.cons p2 (.cons p5 (.cons p311 .nil))) (by decide +kernel)
private theorem p43480597 : Nat.Prime 43480597 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (233, 1), (15551, 1)]) (.cons p2 (.cons p3 (.cons p233 (.cons p15551 .nil)))) (by decide +kernel)
private theorem p9473 : Nat.Prime 9473 :=
  certified_prime (a:=3) (f:=[(2, 8), (37, 1)]) (.cons p2 (.cons p37 .nil)) (by decide +kernel)
private theorem p43481071 : Nat.Prime 43481071 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 3), (5, 1), (17, 1), (9473, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p9473 .nil))))) (by decide +kernel)
private theorem row1647 : Covered 1647 1648 :=
  one (certified_pair (j:=1647) (d:=237) p43480597 p43481071 (by decide +kernel))
private theorem p102673 : Nat.Prime 102673 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (23, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p31 .nil)))) (by decide +kernel)
private theorem p43533353 : Nat.Prime 43533353 :=
  certified_prime (a:=3) (f:=[(2, 3), (53, 1), (102673, 1)]) (.cons p2 (.cons p53 (.cons p102673 .nil))) (by decide +kernel)
private theorem p607 : Nat.Prime 607 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p101 .nil))) (by decide +kernel)
private theorem p3643 : Nat.Prime 3643 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (607, 1)]) (.cons p2 (.cons p3 (.cons p607 .nil))) (by decide +kernel)
private theorem p43533851 : Nat.Prime 43533851 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (239, 1), (3643, 1)]) (.cons p2 (.cons p5 (.cons p239 (.cons p3643 .nil)))) (by decide +kernel)
private theorem row1648 : Covered 1648 1649 :=
  one (certified_pair (j:=1648) (d:=249) p43533353 p43533851 (by decide +kernel))
private theorem p18787 : Nat.Prime 18787 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (31, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p101 .nil)))) (by decide +kernel)
private theorem p10896461 : Nat.Prime 10896461 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (29, 1), (18787, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p18787 .nil)))) (by decide +kernel)
private theorem p21792923 : Nat.Prime 21792923 :=
  certified_prime (a:=2) (f:=[(2, 1), (10896461, 1)]) (.cons p2 (.cons p10896461 .nil)) (by decide +kernel)
private theorem p43585847 : Nat.Prime 43585847 :=
  certified_prime (a:=5) (f:=[(2, 1), (21792923, 1)]) (.cons p2 (.cons p21792923 .nil)) (by decide +kernel)
private theorem p2467 : Nat.Prime 2467 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (137, 1)]) (.cons p2 (.cons p3 (.cons p137 .nil))) (by decide +kernel)
private theorem p43586957 : Nat.Prime 43586957 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (631, 1), (2467, 1)]) (.cons p2 (.cons p7 (.cons p631 (.cons p2467 .nil)))) (by decide +kernel)
private theorem row1649 : Covered 1649 1650 :=
  one (certified_pair (j:=1649) (d:=555) p43585847 p43586957 (by decide +kernel))
private theorem p43638961 : Nat.Prime 43638961 :=
  certified_prime (a:=17) (f:=[(2, 4), (3, 1), (5, 1), (349, 1), (521, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p349 (.cons p521 .nil))))) (by decide +kernel)
private theorem p43639507 : Nat.Prime 43639507 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (31, 1), (131, 1), (199, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p131 (.cons p199 .nil))))) (by decide +kernel)
private theorem row1650 : Covered 1650 1651 :=
  one (certified_pair (j:=1650) (d:=273) p43638961 p43639507 (by decide +kernel))
private theorem p43691957 : Nat.Prime 43691957 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (11, 1), (43, 1), (3299, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p43 (.cons p3299 .nil))))) (by decide +kernel)
private theorem p281 : Nat.Prime 281 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (7, 1)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p35407 : Nat.Prime 35407 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (7, 1), (281, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p281 .nil)))) (by decide +kernel)
private theorem p43692239 : Nat.Prime 43692239 :=
  certified_prime (a:=13) (f:=[(2, 1), (617, 1), (35407, 1)]) (.cons p2 (.cons p617 (.cons p35407 .nil))) (by decide +kernel)
private theorem row1651 : Covered 1651 1652 :=
  one (certified_pair (j:=1651) (d:=141) p43691957 p43692239 (by decide +kernel))
private theorem p857 : Nat.Prime 857 :=
  certified_prime (a:=3) (f:=[(2, 3), (107, 1)]) (.cons p2 (.cons p107 .nil)) (by decide +kernel)
private theorem p43744709 : Nat.Prime 43744709 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (857, 1), (1823, 1)]) (.cons p2 (.cons p7 (.cons p857 (.cons p1823 .nil)))) (by decide +kernel)
private theorem p17209 : Nat.Prime 17209 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 2), (239, 1)]) (.cons p2 (.cons p3 (.cons p239 .nil))) (by decide +kernel)
private theorem p43745279 : Nat.Prime 43745279 :=
  certified_prime (a:=7) (f:=[(2, 1), (31, 1), (41, 1), (17209, 1)]) (.cons p2 (.cons p31 (.cons p41 (.cons p17209 .nil)))) (by decide +kernel)
private theorem row1652 : Covered 1652 1653 :=
  one (certified_pair (j:=1652) (d:=285) p43744709 p43745279 (by decide +kernel))
private theorem p4831 : Nat.Prime 4831 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p23 .nil))))) (by decide +kernel)
private theorem p43797847 : Nat.Prime 43797847 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (1511, 1), (4831, 1)]) (.cons p2 (.cons p3 (.cons p1511 (.cons p4831 .nil)))) (by decide +kernel)
private theorem p12289 : Nat.Prime 12289 :=
  certified_prime (a:=11) (f:=[(2, 12), (3, 1)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p43797997 : Nat.Prime 43797997 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 4), (11, 1), (12289, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p12289 .nil)))) (by decide +kernel)
private theorem row1653 : Covered 1653 1654 :=
  one (certified_pair (j:=1653) (d:=75) p43797847 p43797997 (by decide +kernel))
private theorem p108007 : Nat.Prime 108007 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (47, 1), (383, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p383 .nil)))) (by decide +kernel)
private theorem p43850843 : Nat.Prime 43850843 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (29, 1), (108007, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p108007 .nil)))) (by decide +kernel)
private theorem p29629 : Nat.Prime 29629 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 2), (823, 1)]) (.cons p2 (.cons p3 (.cons p823 .nil))) (by decide +kernel)
private theorem p43850921 : Nat.Prime 43850921 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (37, 1), (29629, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p29629 .nil)))) (by decide +kernel)
private theorem row1654 : Covered 1654 1655 :=
  one (certified_pair (j:=1654) (d:=39) p43850843 p43850921 (by decide +kernel))
private theorem p43903751 : Nat.Prime 43903751 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 4), (11, 1), (31, 1), (103, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p31 (.cons p103 .nil))))) (by decide +kernel)
private theorem p6091 : Nat.Prime 6091 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p29 .nil))))) (by decide +kernel)
private theorem p645647 : Nat.Prime 645647 :=
  certified_prime (a:=5) (f:=[(2, 1), (53, 1), (6091, 1)]) (.cons p2 (.cons p53 (.cons p6091 .nil))) (by decide +kernel)
private theorem p43903997 : Nat.Prime 43903997 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (645647, 1)]) (.cons p2 (.cons p17 (.cons p645647 .nil))) (by decide +kernel)
private theorem row1655 : Covered 1655 1656 :=
  one (certified_pair (j:=1655) (d:=123) p43903751 p43903997 (by decide +kernel))
private theorem p1019 : Nat.Prime 1019 :=
  certified_prime (a:=2) (f:=[(2, 1), (509, 1)]) (.cons p2 (.cons p509 .nil)) (by decide +kernel)
private theorem p2039 : Nat.Prime 2039 :=
  certified_prime (a:=7) (f:=[(2, 1), (1019, 1)]) (.cons p2 (.cons p1019 .nil)) (by decide +kernel)
private theorem p3593 : Nat.Prime 3593 :=
  certified_prime (a:=3) (f:=[(2, 3), (449, 1)]) (.cons p2 (.cons p449 .nil)) (by decide +kernel)
private theorem p43956763 : Nat.Prime 43956763 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (2039, 1), (3593, 1)]) (.cons p2 (.cons p3 (.cons p2039 (.cons p3593 .nil)))) (by decide +kernel)
private theorem p43957033 : Nat.Prime 43957033 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (7, 1), (19, 1), (47, 1), (293, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p47 (.cons p293 .nil)))))) (by decide +kernel)
private theorem row1656 : Covered 1656 1657 :=
  one (certified_pair (j:=1656) (d:=135) p43956763 p43957033 (by decide +kernel))
private theorem p207593 : Nat.Prime 207593 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (11, 1), (337, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p337 .nil)))) (by decide +kernel)
private theorem p44009717 : Nat.Prime 44009717 :=
  certified_prime (a:=2) (f:=[(2, 2), (53, 1), (207593, 1)]) (.cons p2 (.cons p53 (.cons p207593 .nil))) (by decide +kernel)
private theorem p1291 : Nat.Prime 1291 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43 .nil)))) (by decide +kernel)
private theorem p44010191 : Nat.Prime 44010191 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (7, 1), (487, 1), (1291, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p487 (.cons p1291 .nil))))) (by decide +kernel)
private theorem row1657 : Covered 1657 1658 :=
  one (certified_pair (j:=1657) (d:=237) p44009717 p44010191 (by decide +kernel))
private theorem p44063027 : Nat.Prime 44063027 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (71, 1), (97, 1), (457, 1)]) (.cons p2 (.cons p7 (.cons p71 (.cons p97 (.cons p457 .nil))))) (by decide +kernel)
private theorem p2753941 : Nat.Prime 2753941 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (79, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p79 (.cons p83 .nil)))))) (by decide +kernel)
private theorem p44063057 : Nat.Prime 44063057 :=
  certified_prime (a:=3) (f:=[(2, 4), (2753941, 1)]) (.cons p2 (.cons p2753941 .nil)) (by decide +kernel)
private theorem row1658 : Covered 1658 1659 :=
  one (certified_pair (j:=1658) (d:=15) p44063027 p44063057 (by decide +kernel))
private theorem p10909 : Nat.Prime 10909 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (101, 1)]) (.cons p2 (.cons p3 (.cons p101 .nil))) (by decide +kernel)
private theorem p44115997 : Nat.Prime 44115997 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (337, 1), (10909, 1)]) (.cons p2 (.cons p3 (.cons p337 (.cons p10909 .nil)))) (by decide +kernel)
private theorem p44116327 : Nat.Prime 44116327 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 4), (17, 1), (83, 1), (193, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p83 (.cons p193 .nil))))) (by decide +kernel)
private theorem row1659 : Covered 1659 1660 :=
  one (certified_pair (j:=1659) (d:=165) p44115997 p44116327 (by decide +kernel))
private theorem p557 : Nat.Prime 557 :=
  certified_prime (a:=2) (f:=[(2, 2), (139, 1)]) (.cons p2 (.cons p139 .nil)) (by decide +kernel)
private theorem p1279 : Nat.Prime 1279 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (71, 1)]) (.cons p2 (.cons p3 (.cons p71 .nil))) (by decide +kernel)
private theorem p44168987 : Nat.Prime 44168987 :=
  certified_prime (a:=2) (f:=[(2, 1), (31, 1), (557, 1), (1279, 1)]) (.cons p2 (.cons p31 (.cons p557 (.cons p1279 .nil)))) (by decide +kernel)
private theorem p1104241 : Nat.Prime 1104241 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 1), (43, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43 (.cons p107 .nil))))) (by decide +kernel)
private theorem p44169641 : Nat.Prime 44169641 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (1104241, 1)]) (.cons p2 (.cons p5 (.cons p1104241 .nil))) (by decide +kernel)
private theorem row1660 : Covered 1660 1661 :=
  one (certified_pair (j:=1660) (d:=327) p44168987 p44169641 (by decide +kernel))
private theorem p5171 : Nat.Prime 5171 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (47, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p47 .nil)))) (by decide +kernel)
private theorem p44222393 : Nat.Prime 44222393 :=
  certified_prime (a:=3) (f:=[(2, 3), (1069, 1), (5171, 1)]) (.cons p2 (.cons p1069 (.cons p5171 .nil))) (by decide +kernel)
private theorem p22067 : Nat.Prime 22067 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (17, 1), (59, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p59 .nil)))) (by decide +kernel)
private theorem p132403 : Nat.Prime 132403 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (22067, 1)]) (.cons p2 (.cons p3 (.cons p22067 .nil))) (by decide +kernel)
private theorem p44222603 : Nat.Prime 44222603 :=
  certified_prime (a:=2) (f:=[(2, 1), (167, 1), (132403, 1)]) (.cons p2 (.cons p167 (.cons p132403 .nil))) (by decide +kernel)
private theorem row1661 : Covered 1661 1662 :=
  one (certified_pair (j:=1661) (d:=105) p44222393 p44222603 (by decide +kernel))
private theorem p7379263 : Nat.Prime 7379263 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 4), (11, 1), (41, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p41 (.cons p101 .nil))))) (by decide +kernel)
private theorem p44275579 : Nat.Prime 44275579 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7379263, 1)]) (.cons p2 (.cons p3 (.cons p7379263 .nil))) (by decide +kernel)
private theorem p307471 : Nat.Prime 307471 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (37, 1), (277, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 (.cons p277 .nil))))) (by decide +kernel)
private theorem p1844827 : Nat.Prime 1844827 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (307471, 1)]) (.cons p2 (.cons p3 (.cons p307471 .nil))) (by decide +kernel)
private theorem p44275849 : Nat.Prime 44275849 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (1844827, 1)]) (.cons p2 (.cons p3 (.cons p1844827 .nil))) (by decide +kernel)
private theorem row1662 : Covered 1662 1663 :=
  one (certified_pair (j:=1662) (d:=135) p44275579 p44275849 (by decide +kernel))
private theorem p11251 : Nat.Prime 11251 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 2), (5, 4)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p44328941 : Nat.Prime 44328941 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (197, 1), (11251, 1)]) (.cons p2 (.cons p5 (.cons p197 (.cons p11251 .nil)))) (by decide +kernel)
private theorem p5987 : Nat.Prime 5987 :=
  certified_prime (a:=2) (f:=[(2, 1), (41, 1), (73, 1)]) (.cons p2 (.cons p41 (.cons p73 .nil))) (by decide +kernel)
private theorem p35923 : Nat.Prime 35923 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5987, 1)]) (.cons p2 (.cons p3 (.cons p5987 .nil))) (by decide +kernel)
private theorem p44328983 : Nat.Prime 44328983 :=
  certified_prime (a:=5) (f:=[(2, 1), (617, 1), (35923, 1)]) (.cons p2 (.cons p617 (.cons p35923 .nil))) (by decide +kernel)
private theorem row1663 : Covered 1663 1664 :=
  one (certified_pair (j:=1663) (d:=21) p44328941 p44328983 (by decide +kernel))
private theorem p2411 : Nat.Prime 2411 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (241, 1)]) (.cons p2 (.cons p5 (.cons p241 .nil))) (by decide +kernel)
private theorem p11095423 : Nat.Prime 11095423 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (13, 1), (59, 1), (2411, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p59 (.cons p2411 .nil))))) (by decide +kernel)
private theorem p44381693 : Nat.Prime 44381693 :=
  certified_prime (a:=2) (f:=[(2, 2), (11095423, 1)]) (.cons p2 (.cons p11095423 .nil)) (by decide +kernel)
private theorem p1459 : Nat.Prime 1459 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 6)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p4438279 : Nat.Prime 4438279 :=
  certified_prime (a:=31) (f:=[(2, 1), (3, 2), (13, 2), (1459, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p1459 .nil)))) (by decide +kernel)
private theorem p44382791 : Nat.Prime 44382791 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (4438279, 1)]) (.cons p2 (.cons p5 (.cons p4438279 .nil))) (by decide +kernel)
private theorem row1664 : Covered 1664 1665 :=
  one (certified_pair (j:=1664) (d:=549) p44381693 p44382791 (by decide +kernel))
private theorem p2389 : Nat.Prime 2389 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (199, 1)]) (.cons p2 (.cons p3 (.cons p199 .nil))) (by decide +kernel)
private theorem p44435401 : Nat.Prime 44435401 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 2), (31, 1), (2389, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 (.cons p2389 .nil))))) (by decide +kernel)
private theorem p3391 : Nat.Prime 3391 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p113 .nil)))) (by decide +kernel)
private theorem p1057993 : Nat.Prime 1057993 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (13, 1), (3391, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p3391 .nil)))) (by decide +kernel)
private theorem p44435707 : Nat.Prime 44435707 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (1057993, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1057993 .nil)))) (by decide +kernel)
private theorem row1665 : Covered 1665 1666 :=
  one (certified_pair (j:=1665) (d:=153) p44435401 p44435707 (by decide +kernel))
private theorem p22244333 : Nat.Prime 22244333 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (83, 1), (6091, 1)]) (.cons p2 (.cons p11 (.cons p83 (.cons p6091 .nil)))) (by decide +kernel)
private theorem p44488667 : Nat.Prime 44488667 :=
  certified_prime (a:=2) (f:=[(2, 1), (22244333, 1)]) (.cons p2 (.cons p22244333 .nil)) (by decide +kernel)
private theorem p5561141 : Nat.Prime 5561141 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (13, 1), (73, 1), (293, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p73 (.cons p293 .nil))))) (by decide +kernel)
private theorem p44489129 : Nat.Prime 44489129 :=
  certified_prime (a:=3) (f:=[(2, 3), (5561141, 1)]) (.cons p2 (.cons p5561141 .nil)) (by decide +kernel)
private theorem row1666 : Covered 1666 1667 :=
  one (certified_pair (j:=1666) (d:=231) p44488667 p44489129 (by decide +kernel))
private theorem p19249 : Nat.Prime 19249 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (401, 1)]) (.cons p2 (.cons p3 (.cons p401 .nil))) (by decide +kernel)
private theorem p44542187 : Nat.Prime 44542187 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (89, 1), (19249, 1)]) (.cons p2 (.cons p13 (.cons p89 (.cons p19249 .nil)))) (by decide +kernel)
private theorem p6221 : Nat.Prime 6221 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (311, 1)]) (.cons p2 (.cons p5 (.cons p311 .nil))) (by decide +kernel)
private theorem p44542361 : Nat.Prime 44542361 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (179, 1), (6221, 1)]) (.cons p2 (.cons p5 (.cons p179 (.cons p6221 .nil)))) (by decide +kernel)
private theorem row1667 : Covered 1667 1668 :=
  one (certified_pair (j:=1667) (d:=87) p44542187 p44542361 (by decide +kernel))
private theorem p206461 : Nat.Prime 206461 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (31, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 (.cons p37 .nil))))) (by decide +kernel)
private theorem p1238767 : Nat.Prime 1238767 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (206461, 1)]) (.cons p2 (.cons p3 (.cons p206461 .nil))) (by decide +kernel)
private theorem p44595613 : Nat.Prime 44595613 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (1238767, 1)]) (.cons p2 (.cons p3 (.cons p1238767 .nil))) (by decide +kernel)
private theorem p613 : Nat.Prime 613 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p44595751 : Nat.Prime 44595751 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 3), (97, 1), (613, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p97 (.cons p613 .nil))))) (by decide +kernel)
private theorem row1668 : Covered 1668 1669 :=
  one (certified_pair (j:=1668) (d:=69) p44595613 p44595751 (by decide +kernel))
private theorem p44207 : Nat.Prime 44207 :=
  certified_prime (a:=5) (f:=[(2, 1), (23, 1), (31, 2)]) (.cons p2 (.cons p23 (.cons p31 .nil))) (by decide +kernel)
private theorem p44649071 : Nat.Prime 44649071 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (101, 1), (44207, 1)]) (.cons p2 (.cons p5 (.cons p101 (.cons p44207 .nil)))) (by decide +kernel)
private theorem p930191 : Nat.Prime 930191 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (167, 1), (557, 1)]) (.cons p2 (.cons p5 (.cons p167 (.cons p557 .nil)))) (by decide +kernel)
private theorem p11162293 : Nat.Prime 11162293 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (930191, 1)]) (.cons p2 (.cons p3 (.cons p930191 .nil))) (by decide +kernel)
private theorem p44649173 : Nat.Prime 44649173 :=
  certified_prime (a:=2) (f:=[(2, 2), (11162293, 1)]) (.cons p2 (.cons p11162293 .nil)) (by decide +kernel)
private theorem row1669 : Covered 1669 1670 :=
  one (certified_pair (j:=1669) (d:=51) p44649071 p44649173 (by decide +kernel))
private theorem p881 : Nat.Prime 881 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (11, 1)]) (.cons p2 (.cons p5 (.cons p11 .nil))) (by decide +kernel)
private theorem p75767 : Nat.Prime 75767 :=
  certified_prime (a:=5) (f:=[(2, 1), (43, 1), (881, 1)]) (.cons p2 (.cons p43 (.cons p881 .nil))) (by decide +kernel)
private theorem p44702531 : Nat.Prime 44702531 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (59, 1), (75767, 1)]) (.cons p2 (.cons p5 (.cons p59 (.cons p75767 .nil)))) (by decide +kernel)
private theorem p44702657 : Nat.Prime 44702657 :=
  certified_prime (a:=3) (f:=[(2, 6), (17, 1), (181, 1), (227, 1)]) (.cons p2 (.cons p17 (.cons p181 (.cons p227 .nil)))) (by decide +kernel)
private theorem row1670 : Covered 1670 1671 :=
  one (certified_pair (j:=1670) (d:=63) p44702531 p44702657 (by decide +kernel))
private theorem p593 : Nat.Prime 593 :=
  certified_prime (a:=3) (f:=[(2, 4), (37, 1)]) (.cons p2 (.cons p37 .nil)) (by decide +kernel)
private theorem p599 : Nat.Prime 599 :=
  certified_prime (a:=7) (f:=[(2, 1), (13, 1), (23, 1)]) (.cons p2 (.cons p13 (.cons p23 .nil))) (by decide +kernel)
private theorem p44756083 : Nat.Prime 44756083 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (593, 1), (599, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p593 (.cons p599 .nil))))) (by decide +kernel)
private theorem p932419 : Nat.Prime 932419 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 3), (31, 1), (557, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p557 .nil)))) (by decide +kernel)
private theorem p44756113 : Nat.Prime 44756113 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (932419, 1)]) (.cons p2 (.cons p3 (.cons p932419 .nil))) (by decide +kernel)
private theorem row1671 : Covered 1671 1672 :=
  one (certified_pair (j:=1671) (d:=15) p44756083 p44756113 (by decide +kernel))
private theorem p11119 : Nat.Prime 11119 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p109 .nil)))) (by decide +kernel)
private theorem p44809571 : Nat.Prime 44809571 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (13, 1), (31, 1), (11119, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p31 (.cons p11119 .nil))))) (by decide +kernel)
private theorem p1400303 : Nat.Prime 1400303 :=
  certified_prime (a:=5) (f:=[(2, 1), (37, 1), (127, 1), (149, 1)]) (.cons p2 (.cons p37 (.cons p127 (.cons p149 .nil)))) (by decide +kernel)
private theorem p44809697 : Nat.Prime 44809697 :=
  certified_prime (a:=3) (f:=[(2, 5), (1400303, 1)]) (.cons p2 (.cons p1400303 .nil)) (by decide +kernel)
private theorem row1672 : Covered 1672 1673 :=
  one (certified_pair (j:=1672) (d:=63) p44809571 p44809697 (by decide +kernel))
private theorem p10847 : Nat.Prime 10847 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (17, 1), (29, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p29 .nil)))) (by decide +kernel)
private theorem p44863193 : Nat.Prime 44863193 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (47, 1), (10847, 1)]) (.cons p2 (.cons p11 (.cons p47 (.cons p10847 .nil)))) (by decide +kernel)
private theorem p44863211 : Nat.Prime 44863211 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (409, 1), (1567, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p409 (.cons p1567 .nil))))) (by decide +kernel)
private theorem row1673 : Covered 1673 1674 :=
  one (certified_pair (j:=1673) (d:=9) p44863193 p44863211 (by decide +kernel))
private theorem p4093 : Nat.Prime 4093 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p31 .nil)))) (by decide +kernel)
private theorem p44916583 : Nat.Prime 44916583 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (31, 1), (59, 1), (4093, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p59 (.cons p4093 .nil))))) (by decide +kernel)
private theorem p124769 : Nat.Prime 124769 :=
  certified_prime (a:=3) (f:=[(2, 5), (7, 1), (557, 1)]) (.cons p2 (.cons p7 (.cons p557 .nil))) (by decide +kernel)
private theorem p249539 : Nat.Prime 249539 :=
  certified_prime (a:=2) (f:=[(2, 1), (124769, 1)]) (.cons p2 (.cons p124769 .nil)) (by decide +kernel)
private theorem p44917021 : Nat.Prime 44917021 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (249539, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p249539 .nil)))) (by decide +kernel)
private theorem row1674 : Covered 1674 1675 :=
  one (certified_pair (j:=1674) (d:=219) p44916583 p44917021 (by decide +kernel))
private theorem p1606081 : Nat.Prime 1606081 :=
  certified_prime (a:=29) (f:=[(2, 6), (3, 1), (5, 1), (7, 1), (239, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p239 .nil))))) (by decide +kernel)
private theorem p44970269 : Nat.Prime 44970269 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (1606081, 1)]) (.cons p2 (.cons p7 (.cons p1606081 .nil))) (by decide +kernel)
private theorem p1022059 : Nat.Prime 1022059 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 6), (701, 1)]) (.cons p2 (.cons p3 (.cons p701 .nil))) (by decide +kernel)
private theorem p22485299 : Nat.Prime 22485299 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (1022059, 1)]) (.cons p2 (.cons p11 (.cons p1022059 .nil))) (by decide +kernel)
private theorem p44970599 : Nat.Prime 44970599 :=
  certified_prime (a:=7) (f:=[(2, 1), (22485299, 1)]) (.cons p2 (.cons p22485299 .nil)) (by decide +kernel)
private theorem row1675 : Covered 1675 1676 :=
  one (certified_pair (j:=1675) (d:=165) p44970269 p44970599 (by decide +kernel))
private theorem p7499 : Nat.Prime 7499 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (163, 1)]) (.cons p2 (.cons p23 (.cons p163 .nil))) (by decide +kernel)
private theorem p22511999 : Nat.Prime 22511999 :=
  certified_prime (a:=11) (f:=[(2, 1), (19, 1), (79, 1), (7499, 1)]) (.cons p2 (.cons p19 (.cons p79 (.cons p7499 .nil)))) (by decide +kernel)
private theorem p45023999 : Nat.Prime 45023999 :=
  certified_prime (a:=11) (f:=[(2, 1), (22511999, 1)]) (.cons p2 (.cons p22511999 .nil)) (by decide +kernel)
private theorem p283 : Nat.Prime 283 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p1608007 : Nat.Prime 1608007 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (283, 1), (947, 1)]) (.cons p2 (.cons p3 (.cons p283 (.cons p947 .nil)))) (by decide +kernel)
private theorem p45024197 : Nat.Prime 45024197 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (1608007, 1)]) (.cons p2 (.cons p7 (.cons p1608007 .nil))) (by decide +kernel)
private theorem row1676 : Covered 1676 1677 :=
  one (certified_pair (j:=1676) (d:=99) p45023999 p45024197 (by decide +kernel))
private theorem p1061 : Nat.Prime 1061 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (53, 1)]) (.cons p2 (.cons p5 (.cons p53 .nil))) (by decide +kernel)
private theorem p45077647 : Nat.Prime 45077647 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (73, 1), (97, 1), (1061, 1)]) (.cons p2 (.cons p3 (.cons p73 (.cons p97 (.cons p1061 .nil))))) (by decide +kernel)
private theorem p250433 : Nat.Prime 250433 :=
  certified_prime (a:=3) (f:=[(2, 6), (7, 1), (13, 1), (43, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p43 .nil)))) (by decide +kernel)
private theorem p45077941 : Nat.Prime 45077941 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 2), (5, 1), (250433, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p250433 .nil)))) (by decide +kernel)
private theorem row1677 : Covered 1677 1678 :=
  one (certified_pair (j:=1677) (d:=147) p45077647 p45077941 (by decide +kernel))
private theorem p3709 : Nat.Prime 3709 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (103, 1)]) (.cons p2 (.cons p3 (.cons p103 .nil))) (by decide +kernel)
private theorem p11282779 : Nat.Prime 11282779 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (13, 2), (3709, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p3709 .nil)))) (by decide +kernel)
private theorem p45131117 : Nat.Prime 45131117 :=
  certified_prime (a:=2) (f:=[(2, 2), (11282779, 1)]) (.cons p2 (.cons p11282779 .nil)) (by decide +kernel)
private theorem p4091 : Nat.Prime 4091 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (409, 1)]) (.cons p2 (.cons p5 (.cons p409 .nil))) (by decide +kernel)
private theorem p3223709 : Nat.Prime 3223709 :=
  certified_prime (a:=2) (f:=[(2, 2), (197, 1), (4091, 1)]) (.cons p2 (.cons p197 (.cons p4091 .nil))) (by decide +kernel)
private theorem p45131927 : Nat.Prime 45131927 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (3223709, 1)]) (.cons p2 (.cons p7 (.cons p3223709 .nil))) (by decide +kernel)
private theorem row1678 : Covered 1678 1679 :=
  one (certified_pair (j:=1678) (d:=405) p45131117 p45131927 (by decide +kernel))
private theorem p1801 : Nat.Prime 1801 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p28817 : Nat.Prime 28817 :=
  certified_prime (a:=3) (f:=[(2, 4), (1801, 1)]) (.cons p2 (.cons p1801 .nil)) (by decide +kernel)
private theorem p403439 : Nat.Prime 403439 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (28817, 1)]) (.cons p2 (.cons p7 (.cons p28817 .nil))) (by decide +kernel)
private theorem p3227513 : Nat.Prime 3227513 :=
  certified_prime (a:=3) (f:=[(2, 3), (403439, 1)]) (.cons p2 (.cons p403439 .nil)) (by decide +kernel)
private theorem p45185183 : Nat.Prime 45185183 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (3227513, 1)]) (.cons p2 (.cons p7 (.cons p3227513 .nil))) (by decide +kernel)
private theorem p22369 : Nat.Prime 22369 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 1), (233, 1)]) (.cons p2 (.cons p3 (.cons p233 .nil))) (by decide +kernel)
private theorem p45185381 : Nat.Prime 45185381 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (101, 1), (22369, 1)]) (.cons p2 (.cons p5 (.cons p101 (.cons p22369 .nil)))) (by decide +kernel)
private theorem row1679 : Covered 1679 1680 :=
  one (certified_pair (j:=1679) (d:=99) p45185183 p45185381 (by decide +kernel))
private theorem p301591 : Nat.Prime 301591 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (5, 1), (1117, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1117 .nil)))) (by decide +kernel)
private theorem p45238651 : Nat.Prime 45238651 :=
  certified_prime (a:=22) (f:=[(2, 1), (3, 1), (5, 2), (301591, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p301591 .nil)))) (by decide +kernel)
private theorem p45239497 : Nat.Prime 45239497 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (71, 1), (139, 1), (191, 1)]) (.cons p2 (.cons p3 (.cons p71 (.cons p139 (.cons p191 .nil))))) (by decide +kernel)
private theorem row1680 : Covered 1680 1681 :=
  one (certified_pair (j:=1680) (d:=423) p45238651 p45239497 (by decide +kernel))
private theorem p135607 : Nat.Prime 135607 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (97, 1), (233, 1)]) (.cons p2 (.cons p3 (.cons p97 (.cons p233 .nil)))) (by decide +kernel)
private theorem p45292739 : Nat.Prime 45292739 :=
  certified_prime (a:=2) (f:=[(2, 1), (167, 1), (135607, 1)]) (.cons p2 (.cons p167 (.cons p135607 .nil))) (by decide +kernel)
private theorem p4021 : Nat.Prime 4021 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p67 .nil)))) (by decide +kernel)
private theorem p88463 : Nat.Prime 88463 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (4021, 1)]) (.cons p2 (.cons p11 (.cons p4021 .nil))) (by decide +kernel)
private theorem p45293057 : Nat.Prime 45293057 :=
  certified_prime (a:=3) (f:=[(2, 9), (88463, 1)]) (.cons p2 (.cons p88463 .nil)) (by decide +kernel)
private theorem row1681 : Covered 1681 1682 :=
  one (certified_pair (j:=1681) (d:=159) p45292739 p45293057 (by decide +kernel))
private theorem p44809 : Nat.Prime 44809 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (1867, 1)]) (.cons p2 (.cons p3 (.cons p1867 .nil))) (by decide +kernel)
private theorem p45346709 : Nat.Prime 45346709 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (23, 1), (44809, 1)]) (.cons p2 (.cons p11 (.cons p23 (.cons p44809 .nil)))) (by decide +kernel)
private theorem p6217 : Nat.Prime 6217 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (7, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p37 .nil)))) (by decide +kernel)
private theorem p45346799 : Nat.Prime 45346799 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (521, 1), (6217, 1)]) (.cons p2 (.cons p7 (.cons p521 (.cons p6217 .nil)))) (by decide +kernel)
private theorem row1682 : Covered 1682 1683 :=
  one (certified_pair (j:=1682) (d:=45) p45346709 p45346799 (by decide +kernel))
private theorem p2522257 : Nat.Prime 2522257 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (11, 1), (17, 1), (281, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 (.cons p281 .nil))))) (by decide +kernel)
private theorem p45400627 : Nat.Prime 45400627 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (2522257, 1)]) (.cons p2 (.cons p3 (.cons p2522257 .nil))) (by decide +kernel)
private theorem p45400657 : Nat.Prime 45400657 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (7, 2), (97, 1), (199, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p97 (.cons p199 .nil))))) (by decide +kernel)
private theorem row1683 : Covered 1683 1684 :=
  one (certified_pair (j:=1683) (d:=15) p45400627 p45400657 (by decide +kernel))
private theorem p45454391 : Nat.Prime 45454391 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (53, 1), (139, 1), (617, 1)]) (.cons p2 (.cons p5 (.cons p53 (.cons p139 (.cons p617 .nil))))) (by decide +kernel)
private theorem p138581 : Nat.Prime 138581 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (13, 2), (41, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p41 .nil)))) (by decide +kernel)
private theorem p277163 : Nat.Prime 277163 :=
  certified_prime (a:=2) (f:=[(2, 1), (138581, 1)]) (.cons p2 (.cons p138581 .nil)) (by decide +kernel)
private theorem p45454733 : Nat.Prime 45454733 :=
  certified_prime (a:=2) (f:=[(2, 2), (41, 1), (277163, 1)]) (.cons p2 (.cons p41 (.cons p277163 .nil))) (by decide +kernel)
private theorem row1684 : Covered 1684 1685 :=
  one (certified_pair (j:=1684) (d:=171) p45454391 p45454733 (by decide +kernel))
private theorem p37987 : Nat.Prime 37987 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (13, 1), (487, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p487 .nil)))) (by decide +kernel)
private theorem p45508427 : Nat.Prime 45508427 :=
  certified_prime (a:=2) (f:=[(2, 1), (599, 1), (37987, 1)]) (.cons p2 (.cons p599 (.cons p37987 .nil))) (by decide +kernel)
private theorem p1637 : Nat.Prime 1637 :=
  certified_prime (a:=2) (f:=[(2, 2), (409, 1)]) (.cons p2 (.cons p409 .nil)) (by decide +kernel)
private theorem p45508601 : Nat.Prime 45508601 :=
  certified_prime (a:=7) (f:=[(2, 3), (5, 2), (139, 1), (1637, 1)]) (.cons p2 (.cons p5 (.cons p139 (.cons p1637 .nil)))) (by decide +kernel)
private theorem row1685 : Covered 1685 1686 :=
  one (certified_pair (j:=1685) (d:=87) p45508427 p45508601 (by decide +kernel))
private theorem p161569 : Nat.Prime 161569 :=
  certified_prime (a:=13) (f:=[(2, 5), (3, 3), (11, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 .nil)))) (by decide +kernel)
private theorem p45562459 : Nat.Prime 45562459 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (47, 1), (161569, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p161569 .nil)))) (by decide +kernel)
private theorem p563 : Nat.Prime 563 :=
  certified_prime (a:=2) (f:=[(2, 1), (281, 1)]) (.cons p2 (.cons p281 .nil)) (by decide +kernel)
private theorem p632813 : Nat.Prime 632813 :=
  certified_prime (a:=2) (f:=[(2, 2), (281, 1), (563, 1)]) (.cons p2 (.cons p281 (.cons p563 .nil))) (by decide +kernel)
private theorem p45562537 : Nat.Prime 45562537 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 2), (632813, 1)]) (.cons p2 (.cons p3 (.cons p632813 .nil))) (by decide +kernel)
private theorem row1686 : Covered 1686 1687 :=
  one (certified_pair (j:=1686) (d:=39) p45562459 p45562537 (by decide +kernel))
private theorem p28439 : Nat.Prime 28439 :=
  certified_prime (a:=11) (f:=[(2, 1), (59, 1), (241, 1)]) (.cons p2 (.cons p59 (.cons p241 .nil))) (by decide +kernel)
private theorem p45616157 : Nat.Prime 45616157 :=
  certified_prime (a:=2) (f:=[(2, 2), (401, 1), (28439, 1)]) (.cons p2 (.cons p401 (.cons p28439 .nil))) (by decide +kernel)
private theorem p350899 : Nat.Prime 350899 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (233, 1), (251, 1)]) (.cons p2 (.cons p3 (.cons p233 (.cons p251 .nil)))) (by decide +kernel)
private theorem p45616871 : Nat.Prime 45616871 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (13, 1), (350899, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p350899 .nil)))) (by decide +kernel)
private theorem row1687 : Covered 1687 1688 :=
  one (certified_pair (j:=1687) (d:=357) p45616157 p45616871 (by decide +kernel))
private theorem p45670283 : Nat.Prime 45670283 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (67, 1), (181, 1), (269, 1)]) (.cons p2 (.cons p7 (.cons p67 (.cons p181 (.cons p269 .nil))))) (by decide +kernel)
private theorem p1429 : Nat.Prime 1429 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p45670841 : Nat.Prime 45670841 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (17, 1), (47, 1), (1429, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p47 (.cons p1429 .nil))))) (by decide +kernel)
private theorem row1688 : Covered 1688 1689 :=
  one (certified_pair (j:=1688) (d:=279) p45670283 p45670841 (by decide +kernel))
private theorem p11617 : Nat.Prime 11617 :=
  certified_prime (a:=10) (f:=[(2, 5), (3, 1), (11, 2)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p45724513 : Nat.Prime 45724513 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (41, 1), (11617, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p11617 .nil)))) (by decide +kernel)
private theorem p1861 : Nat.Prime 1861 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 .nil)))) (by decide +kernel)
private theorem p45724771 : Nat.Prime 45724771 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (5, 1), (7, 1), (13, 1), (1861, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 (.cons p1861 .nil)))))) (by decide +kernel)
private theorem row1689 : Covered 1689 1690 :=
  one (certified_pair (j:=1689) (d:=129) p45724513 p45724771 (by decide +kernel))
private theorem p1031 : Nat.Prime 1031 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (103, 1)]) (.cons p2 (.cons p5 (.cons p103 .nil))) (by decide +kernel)
private theorem p30931 : Nat.Prime 30931 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (1031, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1031 .nil)))) (by decide +kernel)
private theorem p45777881 : Nat.Prime 45777881 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (37, 1), (30931, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p30931 .nil)))) (by decide +kernel)
private theorem p17981 : Nat.Prime 17981 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (29, 1), (31, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p31 .nil)))) (by decide +kernel)
private theorem p45779627 : Nat.Prime 45779627 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (67, 1), (17981, 1)]) (.cons p2 (.cons p19 (.cons p67 (.cons p17981 .nil)))) (by decide +kernel)
private theorem row1690 : Covered 1690 1691 :=
  one (certified_pair (j:=1690) (d:=873) p45777881 p45779627 (by decide +kernel))
private theorem p467681 : Nat.Prime 467681 :=
  certified_prime (a:=6) (f:=[(2, 5), (5, 1), (37, 1), (79, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p79 .nil)))) (by decide +kernel)
private theorem p45832739 : Nat.Prime 45832739 :=
  certified_prime (a:=6) (f:=[(2, 1), (7, 2), (467681, 1)]) (.cons p2 (.cons p7 (.cons p467681 .nil))) (by decide +kernel)
private theorem p20173 : Nat.Prime 20173 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (41, 2)]) (.cons p2 (.cons p3 (.cons p41 .nil))) (by decide +kernel)
private theorem p45833057 : Nat.Prime 45833057 :=
  certified_prime (a:=3) (f:=[(2, 5), (71, 1), (20173, 1)]) (.cons p2 (.cons p71 (.cons p20173 .nil))) (by decide +kernel)
private theorem row1691 : Covered 1691 1692 :=
  one (certified_pair (j:=1691) (d:=159) p45832739 p45833057 (by decide +kernel))
private theorem p389 : Nat.Prime 389 :=
  certified_prime (a:=2) (f:=[(2, 2), (97, 1)]) (.cons p2 (.cons p97 .nil)) (by decide +kernel)
private theorem p983 : Nat.Prime 983 :=
  certified_prime (a:=5) (f:=[(2, 1), (491, 1)]) (.cons p2 (.cons p491 .nil)) (by decide +kernel)
private theorem p3823871 : Nat.Prime 3823871 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (389, 1), (983, 1)]) (.cons p2 (.cons p5 (.cons p389 (.cons p983 .nil)))) (by decide +kernel)
private theorem p7647743 : Nat.Prime 7647743 :=
  certified_prime (a:=5) (f:=[(2, 1), (3823871, 1)]) (.cons p2 (.cons p3823871 .nil)) (by decide +kernel)
private theorem p45886459 : Nat.Prime 45886459 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (7647743, 1)]) (.cons p2 (.cons p3 (.cons p7647743 .nil))) (by decide +kernel)
private theorem p45887689 : Nat.Prime 45887689 :=
  certified_prime (a:=19) (f:=[(2, 3), (3, 3), (7, 1), (11, 1), (31, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p31 (.cons p89 .nil)))))) (by decide +kernel)
private theorem row1692 : Covered 1692 1693 :=
  one (certified_pair (j:=1692) (d:=615) p45886459 p45887689 (by decide +kernel))
private theorem p3121 : Nat.Prime 3121 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p499361 : Nat.Prime 499361 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (3121, 1)]) (.cons p2 (.cons p5 (.cons p3121 .nil))) (by decide +kernel)
private theorem p45941213 : Nat.Prime 45941213 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 1), (499361, 1)]) (.cons p2 (.cons p23 (.cons p499361 .nil))) (by decide +kernel)
private theorem p439 : Nat.Prime 439 :=
  certified_prime (a:=15) (f:=[(2, 1), (3, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p73 .nil))) (by decide +kernel)
private theorem p45941351 : Nat.Prime 45941351 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 2), (7, 1), (13, 1), (23, 1), (439, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p23 (.cons p439 .nil)))))) (by decide +kernel)
private theorem row1693 : Covered 1693 1694 :=
  one (certified_pair (j:=1693) (d:=69) p45941213 p45941351 (by decide +kernel))
private theorem p45995441 : Nat.Prime 45995441 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (37, 1), (41, 1), (379, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p41 (.cons p379 .nil))))) (by decide +kernel)
private theorem p2089 : Nat.Prime 2089 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p45995603 : Nat.Prime 45995603 :=
  certified_prime (a:=2) (f:=[(2, 1), (101, 1), (109, 1), (2089, 1)]) (.cons p2 (.cons p101 (.cons p109 (.cons p2089 .nil)))) (by decide +kernel)
private theorem row1694 : Covered 1694 1695 :=
  one (certified_pair (j:=1694) (d:=81) p45995441 p45995603 (by decide +kernel))
private theorem p46049737 : Nat.Prime 46049737 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (17, 1), (59, 1), (1913, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p59 (.cons p1913 .nil))))) (by decide +kernel)
private theorem p46049851 : Nat.Prime 46049851 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 3), (5, 2), (7, 1), (11, 1), (443, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p443 .nil)))))) (by decide +kernel)
private theorem row1695 : Covered 1695 1696 :=
  one (certified_pair (j:=1695) (d:=57) p46049737 p46049851 (by decide +kernel))
private theorem p1543 : Nat.Prime 1543 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (257, 1)]) (.cons p2 (.cons p3 (.cons p257 .nil))) (by decide +kernel)
private theorem p6173 : Nat.Prime 6173 :=
  certified_prime (a:=2) (f:=[(2, 2), (1543, 1)]) (.cons p2 (.cons p1543 .nil)) (by decide +kernel)
private theorem p12347 : Nat.Prime 12347 :=
  certified_prime (a:=2) (f:=[(2, 1), (6173, 1)]) (.cons p2 (.cons p6173 .nil)) (by decide +kernel)
private theorem p46103699 : Nat.Prime 46103699 :=
  certified_prime (a:=2) (f:=[(2, 1), (1867, 1), (12347, 1)]) (.cons p2 (.cons p1867 (.cons p12347 .nil))) (by decide +kernel)
private theorem p2881531 : Nat.Prime 2881531 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (101, 1), (317, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p101 (.cons p317 .nil))))) (by decide +kernel)
private theorem p46104497 : Nat.Prime 46104497 :=
  certified_prime (a:=3) (f:=[(2, 4), (2881531, 1)]) (.cons p2 (.cons p2881531 .nil)) (by decide +kernel)
private theorem row1696 : Covered 1696 1697 :=
  one (certified_pair (j:=1696) (d:=399) p46103699 p46104497 (by decide +kernel))
private theorem p721219 : Nat.Prime 721219 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (71, 1), (1693, 1)]) (.cons p2 (.cons p3 (.cons p71 (.cons p1693 .nil)))) (by decide +kernel)
private theorem p46158017 : Nat.Prime 46158017 :=
  certified_prime (a:=3) (f:=[(2, 6), (721219, 1)]) (.cons p2 (.cons p721219 .nil)) (by decide +kernel)
private theorem p691 : Nat.Prime 691 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 .nil)))) (by decide +kernel)
private theorem p923177 : Nat.Prime 923177 :=
  certified_prime (a:=3) (f:=[(2, 3), (167, 1), (691, 1)]) (.cons p2 (.cons p167 (.cons p691 .nil))) (by decide +kernel)
private theorem p46158851 : Nat.Prime 46158851 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (923177, 1)]) (.cons p2 (.cons p5 (.cons p923177 .nil))) (by decide +kernel)
private theorem row1697 : Covered 1697 1698 :=
  one (certified_pair (j:=1697) (d:=417) p46158017 p46158851 (by decide +kernel))
private theorem p192553 : Nat.Prime 192553 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (71, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p71 (.cons p113 .nil)))) (by decide +kernel)
private theorem p1925531 : Nat.Prime 1925531 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (192553, 1)]) (.cons p2 (.cons p5 (.cons p192553 .nil))) (by decide +kernel)
private theorem p3851063 : Nat.Prime 3851063 :=
  certified_prime (a:=5) (f:=[(2, 1), (1925531, 1)]) (.cons p2 (.cons p1925531 .nil)) (by decide +kernel)
private theorem p7702127 : Nat.Prime 7702127 :=
  certified_prime (a:=5) (f:=[(2, 1), (3851063, 1)]) (.cons p2 (.cons p3851063 .nil)) (by decide +kernel)
private theorem p46212763 : Nat.Prime 46212763 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7702127, 1)]) (.cons p2 (.cons p3 (.cons p7702127 .nil))) (by decide +kernel)
private theorem p937 : Nat.Prime 937 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p46212841 : Nat.Prime 46212841 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (5, 1), (137, 1), (937, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p137 (.cons p937 .nil))))) (by decide +kernel)
private theorem row1698 : Covered 1698 1699 :=
  one (certified_pair (j:=1698) (d:=39) p46212763 p46212841 (by decide +kernel))
private theorem p3943 : Nat.Prime 3943 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (73, 1)]) (.cons p2 (.cons p3 (.cons p73 .nil))) (by decide +kernel)
private theorem p419 : Nat.Prime 419 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (19, 1)]) (.cons p2 (.cons p11 (.cons p19 .nil))) (by decide +kernel)
private theorem p5867 : Nat.Prime 5867 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (419, 1)]) (.cons p2 (.cons p7 (.cons p419 .nil))) (by decide +kernel)
private theorem p46267163 : Nat.Prime 46267163 :=
  certified_prime (a:=2) (f:=[(2, 1), (3943, 1), (5867, 1)]) (.cons p2 (.cons p3943 (.cons p5867 .nil))) (by decide +kernel)
private theorem p1156681 : Nat.Prime 1156681 :=
  certified_prime (a:=26) (f:=[(2, 3), (3, 5), (5, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p17 .nil))))) (by decide +kernel)
private theorem p46267241 : Nat.Prime 46267241 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (1156681, 1)]) (.cons p2 (.cons p5 (.cons p1156681 .nil))) (by decide +kernel)
private theorem row1699 : Covered 1699 1700 :=
  one (certified_pair (j:=1699) (d:=39) p46267163 p46267241 (by decide +kernel))
private theorem p421 : Nat.Prime 421 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p46320947 : Nat.Prime 46320947 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (29, 1), (271, 1), (421, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p271 (.cons p421 .nil))))) (by decide +kernel)
private theorem p52639 : Nat.Prime 52639 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (31, 1), (283, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p283 .nil)))) (by decide +kernel)
private theorem p46322321 : Nat.Prime 46322321 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (11, 1), (52639, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p52639 .nil)))) (by decide +kernel)
private theorem row1700 : Covered 1700 1701 :=
  one (certified_pair (j:=1700) (d:=687) p46320947 p46322321 (by decide +kernel))
private theorem p2713 : Nat.Prime 2713 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p113 .nil))) (by decide +kernel)
private theorem p46376023 : Nat.Prime 46376023 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (37, 1), (2713, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p37 (.cons p2713 .nil)))))) (by decide +kernel)
private theorem p429409 : Nat.Prime 429409 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 3), (7, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p71 .nil)))) (by decide +kernel)
private theorem p46376173 : Nat.Prime 46376173 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (429409, 1)]) (.cons p2 (.cons p3 (.cons p429409 .nil))) (by decide +kernel)
private theorem row1701 : Covered 1701 1702 :=
  one (certified_pair (j:=1701) (d:=75) p46376023 p46376173 (by decide +kernel))
private theorem p72547 : Nat.Prime 72547 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (107, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p107 (.cons p113 .nil)))) (by decide +kernel)
private theorem p290189 : Nat.Prime 290189 :=
  certified_prime (a:=2) (f:=[(2, 2), (72547, 1)]) (.cons p2 (.cons p72547 .nil)) (by decide +kernel)
private theorem p5803781 : Nat.Prime 5803781 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (290189, 1)]) (.cons p2 (.cons p5 (.cons p290189 .nil))) (by decide +kernel)
private theorem p46430249 : Nat.Prime 46430249 :=
  certified_prime (a:=3) (f:=[(2, 3), (5803781, 1)]) (.cons p2 (.cons p5803781 .nil)) (by decide +kernel)
private theorem p36161 : Nat.Prime 36161 :=
  certified_prime (a:=3) (f:=[(2, 6), (5, 1), (113, 1)]) (.cons p2 (.cons p5 (.cons p113 .nil))) (by decide +kernel)
private theorem p216967 : Nat.Prime 216967 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (36161, 1)]) (.cons p2 (.cons p3 (.cons p36161 .nil))) (by decide +kernel)
private theorem p46430939 : Nat.Prime 46430939 :=
  certified_prime (a:=2) (f:=[(2, 1), (107, 1), (216967, 1)]) (.cons p2 (.cons p107 (.cons p216967 .nil))) (by decide +kernel)
private theorem row1702 : Covered 1702 1703 :=
  one (certified_pair (j:=1702) (d:=345) p46430249 p46430939 (by decide +kernel))
private theorem p46484993 : Nat.Prime 46484993 :=
  certified_prime (a:=3) (f:=[(2, 9), (163, 1), (557, 1)]) (.cons p2 (.cons p163 (.cons p557 .nil))) (by decide +kernel)
private theorem p46485251 : Nat.Prime 46485251 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 3), (7, 1), (101, 1), (263, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p101 (.cons p263 .nil))))) (by decide +kernel)
private theorem row1703 : Covered 1703 1704 :=
  one (certified_pair (j:=1703) (d:=129) p46484993 p46485251 (by decide +kernel))
private theorem p7756591 : Nat.Prime 7756591 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 1), (5, 1), (17, 1), (67, 1), (227, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p67 (.cons p227 .nil)))))) (by decide +kernel)
private theorem p46539547 : Nat.Prime 46539547 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7756591, 1)]) (.cons p2 (.cons p3 (.cons p7756591 .nil))) (by decide +kernel)
private theorem p102061 : Nat.Prime 102061 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 6), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p46539817 : Nat.Prime 46539817 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (19, 1), (102061, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p102061 .nil)))) (by decide +kernel)
private theorem row1704 : Covered 1704 1705 :=
  one (certified_pair (j:=1704) (d:=135) p46539547 p46539817 (by decide +kernel))
private theorem p1439 : Nat.Prime 1439 :=
  certified_prime (a:=7) (f:=[(2, 1), (719, 1)]) (.cons p2 (.cons p719 .nil)) (by decide +kernel)
private theorem p2879 : Nat.Prime 2879 :=
  certified_prime (a:=7) (f:=[(2, 1), (1439, 1)]) (.cons p2 (.cons p1439 .nil)) (by decide +kernel)
private theorem p46593737 : Nat.Prime 46593737 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (17, 2), (2879, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p2879 .nil)))) (by decide +kernel)
private theorem p4659481 : Nat.Prime 4659481 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (5, 1), (7, 1), (43, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p43 .nil))))) (by decide +kernel)
private theorem p46594811 : Nat.Prime 46594811 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (4659481, 1)]) (.cons p2 (.cons p5 (.cons p4659481 .nil))) (by decide +kernel)
private theorem row1705 : Covered 1705 1706 :=
  one (certified_pair (j:=1705) (d:=537) p46593737 p46594811 (by decide +kernel))
private theorem p11662177 : Nat.Prime 11662177 :=
  certified_prime (a:=10) (f:=[(2, 5), (3, 1), (29, 1), (59, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p59 (.cons p71 .nil))))) (by decide +kernel)
private theorem p46648709 : Nat.Prime 46648709 :=
  certified_prime (a:=2) (f:=[(2, 2), (11662177, 1)]) (.cons p2 (.cons p11662177 .nil)) (by decide +kernel)
private theorem p6689 : Nat.Prime 6689 :=
  certified_prime (a:=3) (f:=[(2, 5), (11, 1), (19, 1)]) (.cons p2 (.cons p11 (.cons p19 .nil))) (by decide +kernel)
private theorem p46649087 : Nat.Prime 46649087 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (317, 1), (6689, 1)]) (.cons p2 (.cons p11 (.cons p317 (.cons p6689 .nil)))) (by decide +kernel)
private theorem row1706 : Covered 1706 1707 :=
  one (certified_pair (j:=1706) (d:=189) p46648709 p46649087 (by decide +kernel))
private theorem p108109 : Nat.Prime 108109 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (7, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p13 .nil))))) (by decide +kernel)
private theorem p46703089 : Nat.Prime 46703089 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 3), (108109, 1)]) (.cons p2 (.cons p3 (.cons p108109 .nil))) (by decide +kernel)
private theorem p22051 : Nat.Prime 22051 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 2), (7, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p46704019 : Nat.Prime 46704019 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (353, 1), (22051, 1)]) (.cons p2 (.cons p3 (.cons p353 (.cons p22051 .nil)))) (by decide +kernel)
private theorem row1707 : Covered 1707 1708 :=
  one (certified_pair (j:=1707) (d:=465) p46703089 p46704019 (by decide +kernel))
private theorem p44111 : Nat.Prime 44111 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (11, 1), (401, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p401 .nil)))) (by decide +kernel)
private theorem p88223 : Nat.Prime 88223 :=
  certified_prime (a:=5) (f:=[(2, 1), (44111, 1)]) (.cons p2 (.cons p44111 .nil)) (by decide +kernel)
private theorem p46758191 : Nat.Prime 46758191 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (53, 1), (88223, 1)]) (.cons p2 (.cons p5 (.cons p53 (.cons p88223 .nil)))) (by decide +kernel)
private theorem p46758293 : Nat.Prime 46758293 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (31, 1), (103, 1), (523, 1)]) (.cons p2 (.cons p7 (.cons p31 (.cons p103 (.cons p523 .nil))))) (by decide +kernel)
private theorem row1708 : Covered 1708 1709 :=
  one (certified_pair (j:=1708) (d:=51) p46758191 p46758293 (by decide +kernel))
private theorem p2297 : Nat.Prime 2297 :=
  certified_prime (a:=5) (f:=[(2, 3), (7, 1), (41, 1)]) (.cons p2 (.cons p7 (.cons p41 .nil))) (by decide +kernel)
private theorem p23406431 : Nat.Prime 23406431 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (1019, 1), (2297, 1)]) (.cons p2 (.cons p5 (.cons p1019 (.cons p2297 .nil)))) (by decide +kernel)
private theorem p46812863 : Nat.Prime 46812863 :=
  certified_prime (a:=5) (f:=[(2, 1), (23406431, 1)]) (.cons p2 (.cons p23406431 .nil)) (by decide +kernel)
private theorem p15199 : Nat.Prime 15199 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (17, 1), (149, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p149 .nil)))) (by decide +kernel)
private theorem p334379 : Nat.Prime 334379 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (15199, 1)]) (.cons p2 (.cons p11 (.cons p15199 .nil))) (by decide +kernel)
private theorem p46813061 : Nat.Prime 46813061 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (334379, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p334379 .nil)))) (by decide +kernel)
private theorem row1709 : Covered 1709 1710 :=
  one (certified_pair (j:=1709) (d:=99) p46812863 p46813061 (by decide +kernel))
private theorem p1487 : Nat.Prime 1487 :=
  certified_prime (a:=5) (f:=[(2, 1), (743, 1)]) (.cons p2 (.cons p743 .nil)) (by decide +kernel)
private theorem p46867267 : Nat.Prime 46867267 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (17, 1), (103, 1), (1487, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p103 (.cons p1487 .nil))))) (by decide +kernel)
private theorem p2441 : Nat.Prime 2441 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (61, 1)]) (.cons p2 (.cons p5 (.cons p61 .nil))) (by decide +kernel)
private theorem p48821 : Nat.Prime 48821 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (2441, 1)]) (.cons p2 (.cons p5 (.cons p2441 .nil))) (by decide +kernel)
private theorem p46868161 : Nat.Prime 46868161 :=
  certified_prime (a:=11) (f:=[(2, 6), (3, 1), (5, 1), (48821, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p48821 .nil)))) (by decide +kernel)
private theorem row1710 : Covered 1710 1711 :=
  one (certified_pair (j:=1710) (d:=447) p46867267 p46868161 (by decide +kernel))
private theorem p1163 : Nat.Prime 1163 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (83, 1)]) (.cons p2 (.cons p7 (.cons p83 .nil))) (by decide +kernel)
private theorem p46922399 : Nat.Prime 46922399 :=
  certified_prime (a:=37) (f:=[(2, 1), (1163, 1), (20173, 1)]) (.cons p2 (.cons p1163 (.cons p20173 .nil))) (by decide +kernel)
private theorem p4517 : Nat.Prime 4517 :=
  certified_prime (a:=2) (f:=[(2, 2), (1129, 1)]) (.cons p2 (.cons p1129 .nil)) (by decide +kernel)
private theorem p46922597 : Nat.Prime 46922597 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 2), (53, 1), (4517, 1)]) (.cons p2 (.cons p7 (.cons p53 (.cons p4517 .nil)))) (by decide +kernel)
private theorem row1711 : Covered 1711 1712 :=
  one (certified_pair (j:=1711) (d:=99) p46922399 p46922597 (by decide +kernel))
private theorem p29251 : Nat.Prime 29251 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 3), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p46977107 : Nat.Prime 46977107 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (73, 1), (29251, 1)]) (.cons p2 (.cons p11 (.cons p73 (.cons p29251 .nil)))) (by decide +kernel)
private theorem p6247 : Nat.Prime 6247 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (347, 1)]) (.cons p2 (.cons p3 (.cons p347 .nil))) (by decide +kernel)
private theorem p587219 : Nat.Prime 587219 :=
  certified_prime (a:=2) (f:=[(2, 1), (47, 1), (6247, 1)]) (.cons p2 (.cons p47 (.cons p6247 .nil))) (by decide +kernel)
private theorem p46977521 : Nat.Prime 46977521 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (587219, 1)]) (.cons p2 (.cons p5 (.cons p587219 .nil))) (by decide +kernel)
private theorem row1712 : Covered 1712 1713 :=
  one (certified_pair (j:=1712) (d:=207) p46977107 p46977521 (by decide +kernel))
private theorem p2969 : Nat.Prime 2969 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (53, 1)]) (.cons p2 (.cons p7 (.cons p53 .nil))) (by decide +kernel)
private theorem p23753 : Nat.Prime 23753 :=
  certified_prime (a:=3) (f:=[(2, 3), (2969, 1)]) (.cons p2 (.cons p2969 .nil)) (by decide +kernel)
private theorem p47507 : Nat.Prime 47507 :=
  certified_prime (a:=2) (f:=[(2, 1), (23753, 1)]) (.cons p2 (.cons p23753 .nil)) (by decide +kernel)
private theorem p47031931 : Nat.Prime 47031931 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (11, 1), (47507, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p47507 .nil))))) (by decide +kernel)
private theorem p2659 : Nat.Prime 2659 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (443, 1)]) (.cons p2 (.cons p3 (.cons p443 .nil))) (by decide +kernel)
private theorem p47032393 : Nat.Prime 47032393 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (11, 1), (67, 1), (2659, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p67 (.cons p2659 .nil))))) (by decide +kernel)
private theorem row1713 : Covered 1713 1714 :=
  one (certified_pair (j:=1713) (d:=231) p47031931 p47032393 (by decide +kernel))
private theorem p192979 : Nat.Prime 192979 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (71, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p71 (.cons p151 .nil)))) (by decide +kernel)
private theorem p47086877 : Nat.Prime 47086877 :=
  certified_prime (a:=2) (f:=[(2, 2), (61, 1), (192979, 1)]) (.cons p2 (.cons p61 (.cons p192979 .nil))) (by decide +kernel)
private theorem p3571 : Nat.Prime 3571 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p17 .nil))))) (by decide +kernel)
private theorem p47087207 : Nat.Prime 47087207 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (347, 1), (3571, 1)]) (.cons p2 (.cons p19 (.cons p347 (.cons p3571 .nil)))) (by decide +kernel)
private theorem row1714 : Covered 1714 1715 :=
  one (certified_pair (j:=1714) (d:=165) p47086877 p47087207 (by decide +kernel))
private theorem p40993 : Nat.Prime 40993 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (7, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p61 .nil)))) (by decide +kernel)
private theorem p47141951 : Nat.Prime 47141951 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 2), (23, 1), (40993, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p40993 .nil)))) (by decide +kernel)
private theorem p3433 : Nat.Prime 3433 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p47141957 : Nat.Prime 47141957 :=
  certified_prime (a:=2) (f:=[(2, 2), (3433, 2)]) (.cons p2 (.cons p3433 .nil)) (by decide +kernel)
private theorem row1715 : Covered 1715 1716 :=
  one (certified_pair (j:=1715) (d:=3) p47141951 p47141957 (by decide +kernel))
private theorem p8431 : Nat.Prime 8431 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (281, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p281 .nil)))) (by decide +kernel)
private theorem p47196739 : Nat.Prime 47196739 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (311, 1), (8431, 1)]) (.cons p2 (.cons p3 (.cons p311 (.cons p8431 .nil)))) (by decide +kernel)
private theorem p1381 : Nat.Prime 1381 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 .nil)))) (by decide +kernel)
private theorem p47197057 : Nat.Prime 47197057 :=
  certified_prime (a:=10) (f:=[(2, 7), (3, 1), (89, 1), (1381, 1)]) (.cons p2 (.cons p3 (.cons p89 (.cons p1381 .nil)))) (by decide +kernel)
private theorem row1716 : Covered 1716 1717 :=
  one (certified_pair (j:=1716) (d:=159) p47196739 p47197057 (by decide +kernel))
private theorem p306829 : Nat.Prime 306829 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 4), (947, 1)]) (.cons p2 (.cons p3 (.cons p947 .nil))) (by decide +kernel)
private theorem p47251667 : Nat.Prime 47251667 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (11, 1), (306829, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p306829 .nil)))) (by decide +kernel)
private theorem p5227 : Nat.Prime 5227 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p67 .nil)))) (by decide +kernel)
private theorem p47252081 : Nat.Prime 47252081 :=
  certified_prime (a:=6) (f:=[(2, 4), (5, 1), (113, 1), (5227, 1)]) (.cons p2 (.cons p5 (.cons p113 (.cons p5227 .nil)))) (by decide +kernel)
private theorem row1717 : Covered 1717 1718 :=
  one (certified_pair (j:=1717) (d:=207) p47251667 p47252081 (by decide +kernel))
private theorem p3697 : Nat.Prime 3697 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p47306813 : Nat.Prime 47306813 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (457, 1), (3697, 1)]) (.cons p2 (.cons p7 (.cons p457 (.cons p3697 .nil)))) (by decide +kernel)
private theorem p2711 : Nat.Prime 2711 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (271, 1)]) (.cons p2 (.cons p5 (.cons p271 .nil))) (by decide +kernel)
private theorem p47306951 : Nat.Prime 47306951 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 2), (349, 1), (2711, 1)]) (.cons p2 (.cons p5 (.cons p349 (.cons p2711 .nil)))) (by decide +kernel)
private theorem row1718 : Covered 1718 1719 :=
  one (certified_pair (j:=1718) (d:=69) p47306813 p47306951 (by decide +kernel))
private theorem p2707 : Nat.Prime 2707 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p41 .nil)))) (by decide +kernel)
private theorem p47361673 : Nat.Prime 47361673 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 7), (2707, 1)]) (.cons p2 (.cons p3 (.cons p2707 .nil))) (by decide +kernel)
private theorem p92867 : Nat.Prime 92867 :=
  certified_prime (a:=2) (f:=[(2, 1), (59, 1), (787, 1)]) (.cons p2 (.cons p59 (.cons p787 .nil))) (by decide +kernel)
private theorem p47362171 : Nat.Prime 47362171 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (17, 1), (92867, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p92867 .nil))))) (by decide +kernel)
private theorem row1719 : Covered 1719 1720 :=
  one (certified_pair (j:=1719) (d:=249) p47361673 p47362171 (by decide +kernel))
private theorem p1193 : Nat.Prime 1193 :=
  certified_prime (a:=3) (f:=[(2, 3), (149, 1)]) (.cons p2 (.cons p149 .nil)) (by decide +kernel)
private theorem p47416979 : Nat.Prime 47416979 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (17, 1), (167, 1), (1193, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p167 (.cons p1193 .nil))))) (by decide +kernel)
private theorem p2557 : Nat.Prime 2557 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (71, 1)]) (.cons p2 (.cons p3 (.cons p71 .nil))) (by decide +kernel)
private theorem p47417009 : Nat.Prime 47417009 :=
  certified_prime (a:=3) (f:=[(2, 4), (19, 1), (61, 1), (2557, 1)]) (.cons p2 (.cons p19 (.cons p61 (.cons p2557 .nil)))) (by decide +kernel)
private theorem row1720 : Covered 1720 1721 :=
  one (certified_pair (j:=1720) (d:=15) p47416979 p47417009 (by decide +kernel))
private theorem p64499 : Nat.Prime 64499 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (17, 1), (271, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p271 .nil)))) (by decide +kernel)
private theorem p515993 : Nat.Prime 515993 :=
  certified_prime (a:=3) (f:=[(2, 3), (64499, 1)]) (.cons p2 (.cons p64499 .nil)) (by decide +kernel)
private theorem p47471357 : Nat.Prime 47471357 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 1), (515993, 1)]) (.cons p2 (.cons p23 (.cons p515993 .nil))) (by decide +kernel)
private theorem p42923 : Nat.Prime 42923 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (1951, 1)]) (.cons p2 (.cons p11 (.cons p1951 .nil))) (by decide +kernel)
private theorem p47472839 : Nat.Prime 47472839 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (79, 1), (42923, 1)]) (.cons p2 (.cons p7 (.cons p79 (.cons p42923 .nil)))) (by decide +kernel)
private theorem row1721 : Covered 1721 1722 :=
  one (certified_pair (j:=1721) (d:=741) p47471357 p47472839 (by decide +kernel))
private theorem p22003 : Nat.Prime 22003 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (19, 1), (193, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p193 .nil)))) (by decide +kernel)
private theorem p2640361 : Nat.Prime 2640361 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (22003, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p22003 .nil)))) (by decide +kernel)
private theorem p47526499 : Nat.Prime 47526499 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (2640361, 1)]) (.cons p2 (.cons p3 (.cons p2640361 .nil))) (by decide +kernel)
private theorem p367 : Nat.Prime 367 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p61 .nil))) (by decide +kernel)
private theorem p47527969 : Nat.Prime 47527969 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (19, 1), (71, 1), (367, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p71 (.cons p367 .nil))))) (by decide +kernel)
private theorem row1722 : Covered 1722 1723 :=
  one (certified_pair (j:=1722) (d:=735) p47526499 p47527969 (by decide +kernel))
private theorem p827 : Nat.Prime 827 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (59, 1)]) (.cons p2 (.cons p7 (.cons p59 .nil))) (by decide +kernel)
private theorem p47582273 : Nat.Prime 47582273 :=
  certified_prime (a:=3) (f:=[(2, 6), (29, 1), (31, 1), (827, 1)]) (.cons p2 (.cons p29 (.cons p31 (.cons p827 .nil)))) (by decide +kernel)
private theorem p619 : Nat.Prime 619 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p103 .nil))) (by decide +kernel)
private theorem p7687 : Nat.Prime 7687 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (7, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p61 .nil)))) (by decide +kernel)
private theorem p47582531 : Nat.Prime 47582531 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (619, 1), (7687, 1)]) (.cons p2 (.cons p5 (.cons p619 (.cons p7687 .nil)))) (by decide +kernel)
private theorem row1723 : Covered 1723 1724 :=
  one (certified_pair (j:=1723) (d:=129) p47582273 p47582531 (by decide +kernel))
private theorem p164267 : Nat.Prime 164267 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (3571, 1)]) (.cons p2 (.cons p23 (.cons p3571 .nil))) (by decide +kernel)
private theorem p47637431 : Nat.Prime 47637431 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (29, 1), (164267, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p164267 .nil)))) (by decide +kernel)
private theorem p130873 : Nat.Prime 130873 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (7, 1), (19, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p41 .nil))))) (by decide +kernel)
private theorem p47637773 : Nat.Prime 47637773 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (13, 1), (130873, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p130873 .nil)))) (by decide +kernel)
private theorem row1724 : Covered 1724 1725 :=
  one (certified_pair (j:=1724) (d:=171) p47637431 p47637773 (by decide +kernel))
private theorem p11621 : Nat.Prime 11621 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (83, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p83 .nil)))) (by decide +kernel)
private theorem p418357 : Nat.Prime 418357 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (11621, 1)]) (.cons p2 (.cons p3 (.cons p11621 .nil))) (by decide +kernel)
private theorem p47692699 : Nat.Prime 47692699 :=
  certified_prime (a:=14) (f:=[(2, 1), (3, 1), (19, 1), (418357, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p418357 .nil)))) (by decide +kernel)
private theorem p42281 : Nat.Prime 42281 :=
  certified_prime (a:=11) (f:=[(2, 3), (5, 1), (7, 1), (151, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p151 .nil)))) (by decide +kernel)
private theorem p47692969 : Nat.Prime 47692969 :=
  certified_prime (a:=41) (f:=[(2, 3), (3, 1), (47, 1), (42281, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p42281 .nil)))) (by decide +kernel)
private theorem row1725 : Covered 1725 1726 :=
  one (certified_pair (j:=1725) (d:=135) p47692699 p47692969 (by decide +kernel))
private theorem p101161 : Nat.Prime 101161 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 2), (5, 1), (281, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p281 .nil)))) (by decide +kernel)
private theorem p47747993 : Nat.Prime 47747993 :=
  certified_prime (a:=3) (f:=[(2, 3), (59, 1), (101161, 1)]) (.cons p2 (.cons p59 (.cons p101161 .nil))) (by decide +kernel)
private theorem p1237 : Nat.Prime 1237 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p103 .nil))) (by decide +kernel)
private theorem p23874101 : Nat.Prime 23874101 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 2), (193, 1), (1237, 1)]) (.cons p2 (.cons p5 (.cons p193 (.cons p1237 .nil)))) (by decide +kernel)
private theorem p47748203 : Nat.Prime 47748203 :=
  certified_prime (a:=2) (f:=[(2, 1), (23874101, 1)]) (.cons p2 (.cons p23874101 .nil)) (by decide +kernel)
private theorem row1726 : Covered 1726 1727 :=
  one (certified_pair (j:=1726) (d:=105) p47747993 p47748203 (by decide +kernel))
private theorem p1721 : Nat.Prime 1721 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p43 .nil))) (by decide +kernel)
private theorem p106703 : Nat.Prime 106703 :=
  certified_prime (a:=7) (f:=[(2, 1), (31, 1), (1721, 1)]) (.cons p2 (.cons p31 (.cons p1721 .nil))) (by decide +kernel)
private theorem p213407 : Nat.Prime 213407 :=
  certified_prime (a:=5) (f:=[(2, 1), (106703, 1)]) (.cons p2 (.cons p106703 .nil)) (by decide +kernel)
private theorem p47803169 : Nat.Prime 47803169 :=
  certified_prime (a:=3) (f:=[(2, 5), (7, 1), (213407, 1)]) (.cons p2 (.cons p7 (.cons p213407 .nil))) (by decide +kernel)
private theorem p53591 : Nat.Prime 53591 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (23, 1), (233, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p233 .nil)))) (by decide +kernel)
private theorem p107183 : Nat.Prime 107183 :=
  certified_prime (a:=5) (f:=[(2, 1), (53591, 1)]) (.cons p2 (.cons p53591 .nil)) (by decide +kernel)
private theorem p47803619 : Nat.Prime 47803619 :=
  certified_prime (a:=2) (f:=[(2, 1), (223, 1), (107183, 1)]) (.cons p2 (.cons p223 (.cons p107183 .nil))) (by decide +kernel)
private theorem row1727 : Covered 1727 1728 :=
  one (certified_pair (j:=1727) (d:=225) p47803169 p47803619 (by decide +kernel))
private theorem p1049 : Nat.Prime 1049 :=
  certified_prime (a:=3) (f:=[(2, 3), (131, 1)]) (.cons p2 (.cons p131 .nil)) (by decide +kernel)
private theorem p2099 : Nat.Prime 2099 :=
  certified_prime (a:=2) (f:=[(2, 1), (1049, 1)]) (.cons p2 (.cons p1049 .nil)) (by decide +kernel)
private theorem p41981 : Nat.Prime 41981 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (2099, 1)]) (.cons p2 (.cons p5 (.cons p2099 .nil))) (by decide +kernel)
private theorem p47858341 : Nat.Prime 47858341 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (19, 1), (41981, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p41981 .nil))))) (by decide +kernel)
private theorem p47859103 : Nat.Prime 47859103 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (31, 1), (199, 1), (431, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p199 (.cons p431 .nil))))) (by decide +kernel)
private theorem row1728 : Covered 1728 1729 :=
  one (certified_pair (j:=1728) (d:=381) p47858341 p47859103 (by decide +kernel))
private theorem p544477 : Nat.Prime 544477 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (17, 2), (157, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p157 .nil)))) (by decide +kernel)
private theorem p47913977 : Nat.Prime 47913977 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (544477, 1)]) (.cons p2 (.cons p11 (.cons p544477 .nil))) (by decide +kernel)
private theorem p647489 : Nat.Prime 647489 :=
  certified_prime (a:=3) (f:=[(2, 6), (67, 1), (151, 1)]) (.cons p2 (.cons p67 (.cons p151 .nil))) (by decide +kernel)
private theorem p47914187 : Nat.Prime 47914187 :=
  certified_prime (a:=2) (f:=[(2, 1), (37, 1), (647489, 1)]) (.cons p2 (.cons p37 (.cons p647489 .nil))) (by decide +kernel)
private theorem row1729 : Covered 1729 1730 :=
  one (certified_pair (j:=1729) (d:=105) p47913977 p47914187 (by decide +kernel))
private theorem p82139 : Nat.Prime 82139 :=
  certified_prime (a:=6) (f:=[(2, 1), (7, 1), (5867, 1)]) (.cons p2 (.cons p7 (.cons p5867 .nil))) (by decide +kernel)
private theorem p47969177 : Nat.Prime 47969177 :=
  certified_prime (a:=3) (f:=[(2, 3), (73, 1), (82139, 1)]) (.cons p2 (.cons p73 (.cons p82139 .nil))) (by decide +kernel)
private theorem p47969771 : Nat.Prime 47969771 :=
  certified_prime (a:=10) (f:=[(2, 1), (5, 1), (29, 1), (53, 1), (3121, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p53 (.cons p3121 .nil))))) (by decide +kernel)
private theorem row1730 : Covered 1730 1731 :=
  one (certified_pair (j:=1730) (d:=297) p47969177 p47969771 (by decide +kernel))
private theorem p53719 : Nat.Prime 53719 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (7, 1), (1279, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1279 .nil)))) (by decide +kernel)
private theorem p48024787 : Nat.Prime 48024787 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (149, 1), (53719, 1)]) (.cons p2 (.cons p3 (.cons p149 (.cons p53719 .nil)))) (by decide +kernel)
private theorem p5851 : Nat.Prime 5851 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p48025009 : Nat.Prime 48025009 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 3), (19, 1), (5851, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p5851 .nil)))) (by decide +kernel)
private theorem row1731 : Covered 1731 1732 :=
  one (certified_pair (j:=1731) (d:=111) p48024787 p48025009 (by decide +kernel))
private theorem p3169 : Nat.Prime 3169 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p3793 : Nat.Prime 3793 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p79 .nil))) (by decide +kernel)
private theorem p48080069 : Nat.Prime 48080069 :=
  certified_prime (a:=2) (f:=[(2, 2), (3169, 1), (3793, 1)]) (.cons p2 (.cons p3169 (.cons p3793 .nil))) (by decide +kernel)
private theorem p24040319 : Nat.Prime 24040319 :=
  certified_prime (a:=7) (f:=[(2, 1), (167, 2), (431, 1)]) (.cons p2 (.cons p167 (.cons p431 .nil))) (by decide +kernel)
private theorem p48080639 : Nat.Prime 48080639 :=
  certified_prime (a:=23) (f:=[(2, 1), (24040319, 1)]) (.cons p2 (.cons p24040319 .nil)) (by decide +kernel)
private theorem row1732 : Covered 1732 1733 :=
  one (certified_pair (j:=1732) (d:=285) p48080069 p48080639 (by decide +kernel))
private theorem p48135587 : Nat.Prime 48135587 :=
  certified_prime (a:=2) (f:=[(2, 1), (71, 1), (257, 1), (1319, 1)]) (.cons p2 (.cons p71 (.cons p257 (.cons p1319 .nil)))) (by decide +kernel)
private theorem p751 : Nat.Prime 751 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 3)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p2003 : Nat.Prime 2003 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p48136097 : Nat.Prime 48136097 :=
  certified_prime (a:=3) (f:=[(2, 5), (751, 1), (2003, 1)]) (.cons p2 (.cons p751 (.cons p2003 .nil))) (by decide +kernel)
private theorem row1733 : Covered 1733 1734 :=
  one (certified_pair (j:=1733) (d:=255) p48135587 p48136097 (by decide +kernel))
private theorem p48191041 : Nat.Prime 48191041 :=
  certified_prime (a:=11) (f:=[(2, 6), (3, 2), (5, 1), (29, 1), (577, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p577 .nil))))) (by decide +kernel)
private theorem p104311 : Nat.Prime 104311 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (19, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p61 .nil))))) (by decide +kernel)
private theorem p48191683 : Nat.Prime 48191683 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (104311, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p104311 .nil))))) (by decide +kernel)
private theorem row1734 : Covered 1734 1735 :=
  one (certified_pair (j:=1734) (d:=321) p48191041 p48191683 (by decide +kernel))
private theorem p5849 : Nat.Prime 5849 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (43, 1)]) (.cons p2 (.cons p17 (.cons p43 .nil))) (by decide +kernel)
private theorem p11699 : Nat.Prime 11699 :=
  certified_prime (a:=2) (f:=[(2, 1), (5849, 1)]) (.cons p2 (.cons p5849 .nil)) (by decide +kernel)
private theorem p48246677 : Nat.Prime 48246677 :=
  certified_prime (a:=2) (f:=[(2, 2), (1031, 1), (11699, 1)]) (.cons p2 (.cons p1031 (.cons p11699 .nil))) (by decide +kernel)
private theorem p1723 : Nat.Prime 1723 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p41 .nil)))) (by decide +kernel)
private theorem p17231 : Nat.Prime 17231 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (1723, 1)]) (.cons p2 (.cons p5 (.cons p1723 .nil))) (by decide +kernel)
private theorem p137849 : Nat.Prime 137849 :=
  certified_prime (a:=3) (f:=[(2, 3), (17231, 1)]) (.cons p2 (.cons p17231 .nil)) (by decide +kernel)
private theorem p48247151 : Nat.Prime 48247151 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (7, 1), (137849, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p137849 .nil)))) (by decide +kernel)
private theorem row1735 : Covered 1735 1736 :=
  one (certified_pair (j:=1735) (d:=237) p48246677 p48247151 (by decide +kernel))
private theorem p239119 : Nat.Prime 239119 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (3623, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p3623 .nil)))) (by decide +kernel)
private theorem p48302039 : Nat.Prime 48302039 :=
  certified_prime (a:=7) (f:=[(2, 1), (101, 1), (239119, 1)]) (.cons p2 (.cons p101 (.cons p239119 .nil))) (by decide +kernel)
private theorem p11909 : Nat.Prime 11909 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (229, 1)]) (.cons p2 (.cons p13 (.cons p229 .nil))) (by decide +kernel)
private theorem p928903 : Nat.Prime 928903 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (11909, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p11909 .nil)))) (by decide +kernel)
private theorem p48302957 : Nat.Prime 48302957 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (928903, 1)]) (.cons p2 (.cons p13 (.cons p928903 .nil))) (by decide +kernel)
private theorem row1736 : Covered 1736 1737 :=
  one (certified_pair (j:=1736) (d:=459) p48302039 p48302957 (by decide +kernel))
private theorem p30529 : Nat.Prime 30529 :=
  certified_prime (a:=13) (f:=[(2, 6), (3, 2), (53, 1)]) (.cons p2 (.cons p3 (.cons p53 .nil))) (by decide +kernel)
private theorem p4029829 : Nat.Prime 4029829 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (30529, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p30529 .nil)))) (by decide +kernel)
private theorem p48357949 : Nat.Prime 48357949 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (4029829, 1)]) (.cons p2 (.cons p3 (.cons p4029829 .nil))) (by decide +kernel)
private theorem p2081 : Nat.Prime 2081 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p48358279 : Nat.Prime 48358279 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (1291, 1), (2081, 1)]) (.cons p2 (.cons p3 (.cons p1291 (.cons p2081 .nil)))) (by decide +kernel)
private theorem row1737 : Covered 1737 1738 :=
  one (certified_pair (j:=1737) (d:=165) p48357949 p48358279 (by decide +kernel))
private theorem p48413747 : Nat.Prime 48413747 :=
  certified_prime (a:=2) (f:=[(2, 1), (73, 1), (223, 1), (1487, 1)]) (.cons p2 (.cons p73 (.cons p223 (.cons p1487 .nil)))) (by decide +kernel)
private theorem p19273 : Nat.Prime 19273 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (11, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p73 .nil)))) (by decide +kernel)
private theorem p48413777 : Nat.Prime 48413777 :=
  certified_prime (a:=3) (f:=[(2, 4), (157, 1), (19273, 1)]) (.cons p2 (.cons p157 (.cons p19273 .nil))) (by decide +kernel)
private theorem row1738 : Covered 1738 1739 :=
  one (certified_pair (j:=1738) (d:=15) p48413747 p48413777 (by decide +kernel))
private theorem p550789 : Nat.Prime 550789 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (79, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p79 (.cons p83 .nil))))) (by decide +kernel)
private theorem p48469433 : Nat.Prime 48469433 :=
  certified_prime (a:=5) (f:=[(2, 3), (11, 1), (550789, 1)]) (.cons p2 (.cons p11 (.cons p550789 .nil))) (by decide +kernel)
private theorem p48469451 : Nat.Prime 48469451 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (659, 1), (1471, 1)]) (.cons p2 (.cons p5 (.cons p659 (.cons p1471 .nil)))) (by decide +kernel)
private theorem row1739 : Covered 1739 1740 :=
  one (certified_pair (j:=1739) (d:=9) p48469433 p48469451 (by decide +kernel))
private theorem p48525079 : Nat.Prime 48525079 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (23, 1), (191, 1), (263, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 (.cons p191 (.cons p263 .nil)))))) (by decide +kernel)
private theorem p48525229 : Nat.Prime 48525229 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 2), (419, 1), (3217, 1)]) (.cons p2 (.cons p3 (.cons p419 (.cons p3217 .nil)))) (by decide +kernel)
private theorem row1740 : Covered 1740 1741 :=
  one (certified_pair (j:=1740) (d:=75) p48525079 p48525229 (by decide +kernel))
private theorem p647 : Nat.Prime 647 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (19, 1)]) (.cons p2 (.cons p17 (.cons p19 .nil))) (by decide +kernel)
private theorem p853 : Nat.Prime 853 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p71 .nil))) (by decide +kernel)
private theorem p3413 : Nat.Prime 3413 :=
  certified_prime (a:=2) (f:=[(2, 2), (853, 1)]) (.cons p2 (.cons p853 .nil)) (by decide +kernel)
private theorem p48580643 : Nat.Prime 48580643 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (647, 1), (3413, 1)]) (.cons p2 (.cons p11 (.cons p647 (.cons p3413 .nil)))) (by decide +kernel)
private theorem p48581153 : Nat.Prime 48581153 :=
  certified_prime (a:=3) (f:=[(2, 5), (23, 1), (149, 1), (443, 1)]) (.cons p2 (.cons p23 (.cons p149 (.cons p443 .nil)))) (by decide +kernel)
private theorem row1741 : Covered 1741 1742 :=
  one (certified_pair (j:=1741) (d:=255) p48580643 p48581153 (by decide +kernel))
private theorem p3474047 : Nat.Prime 3474047 :=
  certified_prime (a:=5) (f:=[(2, 1), (31, 1), (137, 1), (409, 1)]) (.cons p2 (.cons p31 (.cons p137 (.cons p409 .nil)))) (by decide +kernel)
private theorem p48636659 : Nat.Prime 48636659 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (3474047, 1)]) (.cons p2 (.cons p7 (.cons p3474047 .nil))) (by decide +kernel)
private theorem p41641 : Nat.Prime 41641 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 1), (347, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p347 .nil)))) (by decide +kernel)
private theorem p48636689 : Nat.Prime 48636689 :=
  certified_prime (a:=3) (f:=[(2, 4), (73, 1), (41641, 1)]) (.cons p2 (.cons p73 (.cons p41641 .nil))) (by decide +kernel)
private theorem row1742 : Covered 1742 1743 :=
  one (certified_pair (j:=1742) (d:=15) p48636659 p48636689 (by decide +kernel))
private theorem p48692197 : Nat.Prime 48692197 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (7, 1), (23, 1), (31, 1), (271, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 (.cons p31 (.cons p271 .nil)))))) (by decide +kernel)
private theorem p30169 : Nat.Prime 30169 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (419, 1)]) (.cons p2 (.cons p3 (.cons p419 .nil))) (by decide +kernel)
private theorem p48692767 : Nat.Prime 48692767 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (269, 1), (30169, 1)]) (.cons p2 (.cons p3 (.cons p269 (.cons p30169 .nil)))) (by decide +kernel)
private theorem row1743 : Covered 1743 1744 :=
  one (certified_pair (j:=1743) (d:=285) p48692197 p48692767 (by decide +kernel))
private theorem p1741 : Nat.Prime 1741 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 .nil)))) (by decide +kernel)
private theorem p48748001 : Nat.Prime 48748001 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 3), (7, 1), (1741, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p1741 .nil)))) (by decide +kernel)
private theorem p48748643 : Nat.Prime 48748643 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (347, 1), (3697, 1)]) (.cons p2 (.cons p19 (.cons p347 (.cons p3697 .nil)))) (by decide +kernel)
private theorem row1744 : Covered 1744 1745 :=
  one (certified_pair (j:=1744) (d:=321) p48748001 p48748643 (by decide +kernel))
private theorem p2347 : Nat.Prime 2347 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p23 .nil)))) (by decide +kernel)
private theorem p48803519 : Nat.Prime 48803519 :=
  certified_prime (a:=7) (f:=[(2, 1), (37, 1), (281, 1), (2347, 1)]) (.cons p2 (.cons p37 (.cons p281 (.cons p2347 .nil)))) (by decide +kernel)
private theorem p1743031 : Nat.Prime 1743031 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (107, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p107 (.cons p181 .nil))))) (by decide +kernel)
private theorem p48804869 : Nat.Prime 48804869 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (1743031, 1)]) (.cons p2 (.cons p7 (.cons p1743031 .nil))) (by decide +kernel)
private theorem row1745 : Covered 1745 1746 :=
  one (certified_pair (j:=1745) (d:=675) p48803519 p48804869 (by decide +kernel))
private theorem p48859537 : Nat.Prime 48859537 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (11, 1), (37, 1), (41, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p37 (.cons p41 (.cons p61 .nil)))))) (by decide +kernel)
private theorem p3917 : Nat.Prime 3917 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (89, 1)]) (.cons p2 (.cons p11 (.cons p89 .nil))) (by decide +kernel)
private theorem p48860659 : Nat.Prime 48860659 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 4), (7, 1), (11, 1), (3917, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p3917 .nil))))) (by decide +kernel)
private theorem row1746 : Covered 1746 1747 :=
  one (certified_pair (j:=1746) (d:=561) p48859537 p48860659 (by decide +kernel))
private theorem p4943 : Nat.Prime 4943 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (353, 1)]) (.cons p2 (.cons p7 (.cons p353 .nil))) (by decide +kernel)
private theorem p48915929 : Nat.Prime 48915929 :=
  certified_prime (a:=3) (f:=[(2, 3), (1237, 1), (4943, 1)]) (.cons p2 (.cons p1237 (.cons p4943 .nil))) (by decide +kernel)
private theorem p541 : Nat.Prime 541 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p48916139 : Nat.Prime 48916139 :=
  certified_prime (a:=2) (f:=[(2, 1), (53, 1), (541, 1), (853, 1)]) (.cons p2 (.cons p53 (.cons p541 (.cons p853 .nil)))) (by decide +kernel)
private theorem row1747 : Covered 1747 1748 :=
  one (certified_pair (j:=1747) (d:=105) p48915929 p48916139 (by decide +kernel))
private theorem p877 : Nat.Prime 877 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p73 .nil))) (by decide +kernel)
private theorem p12242921 : Nat.Prime 12242921 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (349, 1), (877, 1)]) (.cons p2 (.cons p5 (.cons p349 (.cons p877 .nil)))) (by decide +kernel)
private theorem p24485843 : Nat.Prime 24485843 :=
  certified_prime (a:=2) (f:=[(2, 1), (12242921, 1)]) (.cons p2 (.cons p12242921 .nil)) (by decide +kernel)
private theorem p48971687 : Nat.Prime 48971687 :=
  certified_prime (a:=5) (f:=[(2, 1), (24485843, 1)]) (.cons p2 (.cons p24485843 .nil)) (by decide +kernel)
private theorem p12243079 : Nat.Prime 12243079 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (31, 1), (37, 1), (593, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p37 (.cons p593 .nil))))) (by decide +kernel)
private theorem p48972317 : Nat.Prime 48972317 :=
  certified_prime (a:=2) (f:=[(2, 2), (12243079, 1)]) (.cons p2 (.cons p12243079 .nil)) (by decide +kernel)
private theorem row1748 : Covered 1748 1749 :=
  one (certified_pair (j:=1748) (d:=315) p48971687 p48972317 (by decide +kernel))
private theorem p1979 : Nat.Prime 1979 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (43, 1)]) (.cons p2 (.cons p23 (.cons p43 .nil))) (by decide +kernel)
private theorem p4129 : Nat.Prime 4129 :=
  certified_prime (a:=13) (f:=[(2, 5), (3, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p43 .nil))) (by decide +kernel)
private theorem p49027747 : Nat.Prime 49027747 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1979, 1), (4129, 1)]) (.cons p2 (.cons p3 (.cons p1979 (.cons p4129 .nil)))) (by decide +kernel)
private theorem p49028257 : Nat.Prime 49028257 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 2), (37, 1), (43, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p43 (.cons p107 .nil))))) (by decide +kernel)
private theorem row1749 : Covered 1749 1750 :=
  one (certified_pair (j:=1749) (d:=255) p49027747 p49028257 (by decide +kernel))
private theorem p2531 : Nat.Prime 2531 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p23 .nil)))) (by decide +kernel)
private theorem p20249 : Nat.Prime 20249 :=
  certified_prime (a:=3) (f:=[(2, 3), (2531, 1)]) (.cons p2 (.cons p2531 .nil)) (by decide +kernel)
private theorem p242989 : Nat.Prime 242989 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (20249, 1)]) (.cons p2 (.cons p3 (.cons p20249 .nil))) (by decide +kernel)
private theorem p49083779 : Nat.Prime 49083779 :=
  certified_prime (a:=2) (f:=[(2, 1), (101, 1), (242989, 1)]) (.cons p2 (.cons p101 (.cons p242989 .nil))) (by decide +kernel)
private theorem p49084289 : Nat.Prime 49084289 :=
  certified_prime (a:=6) (f:=[(2, 7), (11, 1), (71, 1), (491, 1)]) (.cons p2 (.cons p11 (.cons p71 (.cons p491 .nil)))) (by decide +kernel)
private theorem row1750 : Covered 1750 1751 :=
  one (certified_pair (j:=1750) (d:=255) p49083779 p49084289 (by decide +kernel))
private theorem p191953 : Nat.Prime 191953 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 2), (31, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p43 .nil)))) (by decide +kernel)
private theorem p49139969 : Nat.Prime 49139969 :=
  certified_prime (a:=3) (f:=[(2, 8), (191953, 1)]) (.cons p2 (.cons p191953 .nil)) (by decide +kernel)
private theorem p16703 : Nat.Prime 16703 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (1193, 1)]) (.cons p2 (.cons p7 (.cons p1193 .nil))) (by decide +kernel)
private theorem p49140227 : Nat.Prime 49140227 :=
  certified_prime (a:=2) (f:=[(2, 1), (1471, 1), (16703, 1)]) (.cons p2 (.cons p1471 (.cons p16703 .nil))) (by decide +kernel)
private theorem row1751 : Covered 1751 1752 :=
  one (certified_pair (j:=1751) (d:=129) p49139969 p49140227 (by decide +kernel))
private theorem p126143 : Nat.Prime 126143 :=
  certified_prime (a:=5) (f:=[(2, 1), (59, 1), (1069, 1)]) (.cons p2 (.cons p59 (.cons p1069 .nil))) (by decide +kernel)
private theorem p49195771 : Nat.Prime 49195771 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (126143, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p126143 .nil))))) (by decide +kernel)
private theorem p292837 : Nat.Prime 292837 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (23, 1), (1061, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p1061 .nil)))) (by decide +kernel)
private theorem p49196617 : Nat.Prime 49196617 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (7, 1), (292837, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p292837 .nil)))) (by decide +kernel)
private theorem row1752 : Covered 1752 1753 :=
  one (certified_pair (j:=1752) (d:=423) p49195771 p49196617 (by decide +kernel))
private theorem p1448593 : Nat.Prime 1448593 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (103, 1), (293, 1)]) (.cons p2 (.cons p3 (.cons p103 (.cons p293 .nil)))) (by decide +kernel)
private theorem p49252163 : Nat.Prime 49252163 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (1448593, 1)]) (.cons p2 (.cons p17 (.cons p1448593 .nil))) (by decide +kernel)
private theorem p1877 : Nat.Prime 1877 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (67, 1)]) (.cons p2 (.cons p7 (.cons p67 .nil))) (by decide +kernel)
private theorem p49252481 : Nat.Prime 49252481 :=
  certified_prime (a:=3) (f:=[(2, 7), (5, 1), (41, 1), (1877, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p1877 .nil)))) (by decide +kernel)
private theorem row1753 : Covered 1753 1754 :=
  one (certified_pair (j:=1753) (d:=159) p49252163 p49252481 (by decide +kernel))
private theorem p2647 : Nat.Prime 2647 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (7, 2)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p4657 : Nat.Prime 4657 :=
  certified_prime (a:=15) (f:=[(2, 4), (3, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p97 .nil))) (by decide +kernel)
private theorem p49308317 : Nat.Prime 49308317 :=
  certified_prime (a:=2) (f:=[(2, 2), (2647, 1), (4657, 1)]) (.cons p2 (.cons p2647 (.cons p4657 .nil))) (by decide +kernel)
private theorem p4447 : Nat.Prime 4447 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (13, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 .nil)))) (by decide +kernel)
private theorem p160093 : Nat.Prime 160093 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (4447, 1)]) (.cons p2 (.cons p3 (.cons p4447 .nil))) (by decide +kernel)
private theorem p24654323 : Nat.Prime 24654323 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (11, 1), (160093, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p160093 .nil)))) (by decide +kernel)
private theorem p49308647 : Nat.Prime 49308647 :=
  certified_prime (a:=5) (f:=[(2, 1), (24654323, 1)]) (.cons p2 (.cons p24654323 .nil)) (by decide +kernel)
private theorem row1754 : Covered 1754 1755 :=
  one (certified_pair (j:=1754) (d:=165) p49308317 p49308647 (by decide +kernel))
private theorem p411371 : Nat.Prime 411371 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (31, 1), (1327, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p1327 .nil)))) (by decide +kernel)
private theorem p822743 : Nat.Prime 822743 :=
  certified_prime (a:=5) (f:=[(2, 1), (411371, 1)]) (.cons p2 (.cons p411371 .nil)) (by decide +kernel)
private theorem p1645487 : Nat.Prime 1645487 :=
  certified_prime (a:=5) (f:=[(2, 1), (822743, 1)]) (.cons p2 (.cons p822743 .nil)) (by decide +kernel)
private theorem p49364611 : Nat.Prime 49364611 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (1645487, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1645487 .nil)))) (by decide +kernel)
private theorem p49364737 : Nat.Prime 49364737 :=
  certified_prime (a:=10) (f:=[(2, 8), (3, 1), (17, 1), (19, 1), (199, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p19 (.cons p199 .nil))))) (by decide +kernel)
private theorem row1755 : Covered 1755 1756 :=
  one (certified_pair (j:=1755) (d:=63) p49364611 p49364737 (by decide +kernel))
private theorem p863 : Nat.Prime 863 :=
  certified_prime (a:=5) (f:=[(2, 1), (431, 1)]) (.cons p2 (.cons p431 .nil)) (by decide +kernel)
private theorem p49420559 : Nat.Prime 49420559 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 1), (19, 1), (137, 1), (863, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p137 (.cons p863 .nil))))) (by decide +kernel)
private theorem p75337 : Nat.Prime 75337 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (43, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p73 .nil)))) (by decide +kernel)
private theorem p301349 : Nat.Prime 301349 :=
  certified_prime (a:=2) (f:=[(2, 2), (75337, 1)]) (.cons p2 (.cons p75337 .nil)) (by decide +kernel)
private theorem p49421237 : Nat.Prime 49421237 :=
  certified_prime (a:=2) (f:=[(2, 2), (41, 1), (301349, 1)]) (.cons p2 (.cons p41 (.cons p301349 .nil))) (by decide +kernel)
private theorem row1756 : Covered 1756 1757 :=
  one (certified_pair (j:=1756) (d:=339) p49420559 p49421237 (by decide +kernel))
private theorem p1889 : Nat.Prime 1889 :=
  certified_prime (a:=3) (f:=[(2, 5), (59, 1)]) (.cons p2 (.cons p59 .nil)) (by decide +kernel)
private theorem p49476689 : Nat.Prime 49476689 :=
  certified_prime (a:=3) (f:=[(2, 4), (1637, 1), (1889, 1)]) (.cons p2 (.cons p1637 (.cons p1889 .nil))) (by decide +kernel)
private theorem p2111 : Nat.Prime 2111 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (211, 1)]) (.cons p2 (.cons p5 (.cons p211 .nil))) (by decide +kernel)
private theorem p11719 : Nat.Prime 11719 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (7, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 .nil)))) (by decide +kernel)
private theorem p49477619 : Nat.Prime 49477619 :=
  certified_prime (a:=2) (f:=[(2, 1), (2111, 1), (11719, 1)]) (.cons p2 (.cons p2111 (.cons p11719 .nil))) (by decide +kernel)
private theorem row1757 : Covered 1757 1758 :=
  one (certified_pair (j:=1757) (d:=465) p49476689 p49477619 (by decide +kernel))
private theorem p196561 : Nat.Prime 196561 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 3), (5, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 .nil))))) (by decide +kernel)
private theorem p49533373 : Nat.Prime 49533373 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (7, 1), (196561, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p196561 .nil)))) (by decide +kernel)
private theorem p1187 : Nat.Prime 1187 :=
  certified_prime (a:=2) (f:=[(2, 1), (593, 1)]) (.cons p2 (.cons p593 .nil)) (by decide +kernel)
private theorem p49533511 : Nat.Prime 49533511 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (107, 1), (1187, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p107 (.cons p1187 .nil)))))) (by decide +kernel)
private theorem row1758 : Covered 1758 1759 :=
  one (certified_pair (j:=1758) (d:=69) p49533373 p49533511 (by decide +kernel))
private theorem p48239 : Nat.Prime 48239 :=
  certified_prime (a:=7) (f:=[(2, 1), (89, 1), (271, 1)]) (.cons p2 (.cons p89 (.cons p271 .nil))) (by decide +kernel)
private theorem p49589693 : Nat.Prime 49589693 :=
  certified_prime (a:=2) (f:=[(2, 2), (257, 1), (48239, 1)]) (.cons p2 (.cons p257 (.cons p48239 .nil))) (by decide +kernel)
private theorem p1093 : Nat.Prime 1093 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p4373 : Nat.Prime 4373 :=
  certified_prime (a:=2) (f:=[(2, 2), (1093, 1)]) (.cons p2 (.cons p1093 .nil)) (by decide +kernel)
private theorem p4958983 : Nat.Prime 4958983 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (7, 1), (4373, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p4373 .nil)))) (by decide +kernel)
private theorem p49589831 : Nat.Prime 49589831 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (4958983, 1)]) (.cons p2 (.cons p5 (.cons p4958983 .nil))) (by decide +kernel)
private theorem row1759 : Covered 1759 1760 :=
  one (certified_pair (j:=1759) (d:=69) p49589693 p49589831 (by decide +kernel))
private theorem p49645781 : Nat.Prime 49645781 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (17, 1), (151, 1), (967, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p151 (.cons p967 .nil))))) (by decide +kernel)
private theorem p157109 : Nat.Prime 157109 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (31, 1), (181, 1)]) (.cons p2 (.cons p7 (.cons p31 (.cons p181 .nil)))) (by decide +kernel)
private theorem p24823223 : Nat.Prime 24823223 :=
  certified_prime (a:=5) (f:=[(2, 1), (79, 1), (157109, 1)]) (.cons p2 (.cons p79 (.cons p157109 .nil))) (by decide +kernel)
private theorem p49646447 : Nat.Prime 49646447 :=
  certified_prime (a:=5) (f:=[(2, 1), (24823223, 1)]) (.cons p2 (.cons p24823223 .nil)) (by decide +kernel)
private theorem row1760 : Covered 1760 1761 :=
  one (certified_pair (j:=1760) (d:=333) p49645781 p49646447 (by decide +kernel))
private theorem p267217 : Nat.Prime 267217 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (19, 1), (293, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p293 .nil)))) (by decide +kernel)
private theorem p49702363 : Nat.Prime 49702363 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (31, 1), (267217, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p267217 .nil)))) (by decide +kernel)
private theorem p49702633 : Nat.Prime 49702633 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (7, 1), (19, 1), (23, 1), (677, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p23 (.cons p677 .nil)))))) (by decide +kernel)
private theorem row1761 : Covered 1761 1762 :=
  one (certified_pair (j:=1761) (d:=135) p49702363 p49702633 (by decide +kernel))
private theorem p2803 : Nat.Prime 2803 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (467, 1)]) (.cons p2 (.cons p3 (.cons p467 .nil))) (by decide +kernel)
private theorem p49758857 : Nat.Prime 49758857 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (317, 1), (2803, 1)]) (.cons p2 (.cons p7 (.cons p317 (.cons p2803 .nil)))) (by decide +kernel)
private theorem p207329 : Nat.Prime 207329 :=
  certified_prime (a:=3) (f:=[(2, 5), (11, 1), (19, 1), (31, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p31 .nil)))) (by decide +kernel)
private theorem p4975897 : Nat.Prime 4975897 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (207329, 1)]) (.cons p2 (.cons p3 (.cons p207329 .nil))) (by decide +kernel)
private theorem p49758971 : Nat.Prime 49758971 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (4975897, 1)]) (.cons p2 (.cons p5 (.cons p4975897 .nil))) (by decide +kernel)
private theorem row1762 : Covered 1762 1763 :=
  one (certified_pair (j:=1762) (d:=57) p49758857 p49758971 (by decide +kernel))
private theorem p49815341 : Nat.Prime 49815341 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (19, 1), (337, 1), (389, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p337 (.cons p389 .nil))))) (by decide +kernel)
private theorem p30449 : Nat.Prime 30449 :=
  certified_prime (a:=3) (f:=[(2, 4), (11, 1), (173, 1)]) (.cons p2 (.cons p11 (.cons p173 .nil))) (by decide +kernel)
private theorem p60899 : Nat.Prime 60899 :=
  certified_prime (a:=2) (f:=[(2, 1), (30449, 1)]) (.cons p2 (.cons p30449 .nil)) (by decide +kernel)
private theorem p49815383 : Nat.Prime 49815383 :=
  certified_prime (a:=5) (f:=[(2, 1), (409, 1), (60899, 1)]) (.cons p2 (.cons p409 (.cons p60899 .nil))) (by decide +kernel)
private theorem row1763 : Covered 1763 1764 :=
  one (certified_pair (j:=1763) (d:=21) p49815341 p49815383 (by decide +kernel))
private theorem p1933 : Nat.Prime 1933 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 .nil)))) (by decide +kernel)
private theorem p332477 : Nat.Prime 332477 :=
  certified_prime (a:=2) (f:=[(2, 2), (43, 1), (1933, 1)]) (.cons p2 (.cons p43 (.cons p1933 .nil))) (by decide +kernel)
private theorem p49871551 : Nat.Prime 49871551 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (332477, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p332477 .nil)))) (by decide +kernel)
private theorem p2833 : Nat.Prime 2833 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p59 .nil))) (by decide +kernel)
private theorem p49872133 : Nat.Prime 49872133 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (163, 1), (2833, 1)]) (.cons p2 (.cons p3 (.cons p163 (.cons p2833 .nil)))) (by decide +kernel)
private theorem row1764 : Covered 1764 1765 :=
  one (certified_pair (j:=1764) (d:=291) p49871551 p49872133 (by decide +kernel))
private theorem p891577 : Nat.Prime 891577 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 2), (7, 1), (29, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 (.cons p61 .nil))))) (by decide +kernel)
private theorem p3566309 : Nat.Prime 3566309 :=
  certified_prime (a:=2) (f:=[(2, 2), (891577, 1)]) (.cons p2 (.cons p891577 .nil)) (by decide +kernel)
private theorem p49928327 : Nat.Prime 49928327 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (3566309, 1)]) (.cons p2 (.cons p7 (.cons p3566309 .nil))) (by decide +kernel)
private theorem p653 : Nat.Prime 653 :=
  certified_prime (a:=2) (f:=[(2, 2), (163, 1)]) (.cons p2 (.cons p163 .nil)) (by decide +kernel)
private theorem p3823 : Nat.Prime 3823 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p49928381 : Nat.Prime 49928381 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (653, 1), (3823, 1)]) (.cons p2 (.cons p5 (.cons p653 (.cons p3823 .nil)))) (by decide +kernel)
private theorem row1765 : Covered 1765 1766 :=
  one (certified_pair (j:=1765) (d:=27) p49928327 p49928381 (by decide +kernel))
private theorem p68099 : Nat.Prime 68099 :=
  certified_prime (a:=2) (f:=[(2, 1), (79, 1), (431, 1)]) (.cons p2 (.cons p79 (.cons p431 .nil))) (by decide +kernel)
private theorem p49984667 : Nat.Prime 49984667 :=
  certified_prime (a:=2) (f:=[(2, 1), (367, 1), (68099, 1)]) (.cons p2 (.cons p367 (.cons p68099 .nil))) (by decide +kernel)
private theorem p2113 : Nat.Prime 2113 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p739 : Nat.Prime 739 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (41, 1)]) (.cons p2 (.cons p3 (.cons p41 .nil))) (by decide +kernel)
private theorem p2957 : Nat.Prime 2957 :=
  certified_prime (a:=2) (f:=[(2, 2), (739, 1)]) (.cons p2 (.cons p739 .nil)) (by decide +kernel)
private theorem p49985129 : Nat.Prime 49985129 :=
  certified_prime (a:=3) (f:=[(2, 3), (2113, 1), (2957, 1)]) (.cons p2 (.cons p2113 (.cons p2957 .nil))) (by decide +kernel)
private theorem row1766 : Covered 1766 1767 :=
  one (certified_pair (j:=1766) (d:=231) p49984667 p49985129 (by decide +kernel))
private theorem p50041441 : Nat.Prime 50041441 :=
  certified_prime (a:=13) (f:=[(2, 5), (3, 2), (5, 1), (19, 1), (31, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p31 (.cons p59 .nil)))))) (by decide +kernel)
private theorem p28859 : Nat.Prime 28859 :=
  certified_prime (a:=2) (f:=[(2, 1), (47, 1), (307, 1)]) (.cons p2 (.cons p47 (.cons p307 .nil))) (by decide +kernel)
private theorem p50041507 : Nat.Prime 50041507 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 2), (28859, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p28859 .nil)))) (by decide +kernel)
private theorem row1767 : Covered 1767 1768 :=
  one (certified_pair (j:=1767) (d:=33) p50041441 p50041507 (by decide +kernel))
private theorem p1138589 : Nat.Prime 1138589 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (113, 1), (229, 1)]) (.cons p2 (.cons p11 (.cons p113 (.cons p229 .nil)))) (by decide +kernel)
private theorem p50097917 : Nat.Prime 50097917 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (1138589, 1)]) (.cons p2 (.cons p11 (.cons p1138589 .nil))) (by decide +kernel)
private theorem p2017 : Nat.Prime 2017 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p50098247 : Nat.Prime 50098247 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (1129, 1), (2017, 1)]) (.cons p2 (.cons p11 (.cons p1129 (.cons p2017 .nil)))) (by decide +kernel)
private theorem row1768 : Covered 1768 1769 :=
  one (certified_pair (j:=1768) (d:=165) p50097917 p50098247 (by decide +kernel))
private theorem p4111 : Nat.Prime 4111 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 1), (5, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p137 .nil)))) (by decide +kernel)
private theorem p411101 : Nat.Prime 411101 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 2), (4111, 1)]) (.cons p2 (.cons p5 (.cons p4111 .nil))) (by decide +kernel)
private theorem p50154323 : Nat.Prime 50154323 :=
  certified_prime (a:=2) (f:=[(2, 1), (61, 1), (411101, 1)]) (.cons p2 (.cons p61 (.cons p411101 .nil))) (by decide +kernel)
private theorem p50155121 : Nat.Prime 50155121 :=
  certified_prime (a:=6) (f:=[(2, 4), (5, 1), (313, 1), (2003, 1)]) (.cons p2 (.cons p5 (.cons p313 (.cons p2003 .nil)))) (by decide +kernel)
private theorem row1769 : Covered 1769 1770 :=
  one (certified_pair (j:=1769) (d:=399) p50154323 p50155121 (by decide +kernel))
private theorem p56929 : Nat.Prime 56929 :=
  certified_prime (a:=14) (f:=[(2, 5), (3, 1), (593, 1)]) (.cons p2 (.cons p3 (.cons p593 .nil))) (by decide +kernel)
private theorem p50211379 : Nat.Prime 50211379 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 2), (56929, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p56929 .nil)))) (by decide +kernel)
private theorem p1201 : Nat.Prime 1201 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p50211409 : Nat.Prime 50211409 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (13, 1), (67, 1), (1201, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p67 (.cons p1201 .nil))))) (by decide +kernel)
private theorem row1770 : Covered 1770 1771 :=
  one (certified_pair (j:=1770) (d:=15) p50211379 p50211409 (by decide +kernel))
private theorem p29023 : Nat.Prime 29023 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (691, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p691 .nil)))) (by decide +kernel)
private theorem p50267837 : Nat.Prime 50267837 :=
  certified_prime (a:=2) (f:=[(2, 2), (433, 1), (29023, 1)]) (.cons p2 (.cons p433 (.cons p29023 .nil))) (by decide +kernel)
private theorem p50268359 : Nat.Prime 50268359 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (67, 1), (53591, 1)]) (.cons p2 (.cons p7 (.cons p67 (.cons p53591 .nil)))) (by decide +kernel)
private theorem row1771 : Covered 1771 1772 :=
  one (certified_pair (j:=1771) (d:=261) p50267837 p50268359 (by decide +kernel))
private theorem p2789 : Nat.Prime 2789 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (41, 1)]) (.cons p2 (.cons p17 (.cons p41 .nil))) (by decide +kernel)
private theorem p50324717 : Nat.Prime 50324717 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (347, 1), (2789, 1)]) (.cons p2 (.cons p13 (.cons p347 (.cons p2789 .nil)))) (by decide +kernel)
private theorem p50324951 : Nat.Prime 50324951 :=
  certified_prime (a:=23) (f:=[(2, 1), (5, 2), (13, 1), (139, 1), (557, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p139 (.cons p557 .nil))))) (by decide +kernel)
private theorem row1772 : Covered 1772 1773 :=
  one (certified_pair (j:=1772) (d:=117) p50324717 p50324951 (by decide +kernel))
private theorem p90289 : Nat.Prime 90289 :=
  certified_prime (a:=23) (f:=[(2, 4), (3, 3), (11, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p19 .nil)))) (by decide +kernel)
private theorem p50381263 : Nat.Prime 50381263 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (31, 1), (90289, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p90289 .nil)))) (by decide +kernel)
private theorem p50381941 : Nat.Prime 50381941 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (139, 1), (863, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p139 (.cons p863 .nil)))))) (by decide +kernel)
private theorem row1773 : Covered 1773 1774 :=
  one (certified_pair (j:=1773) (d:=339) p50381263 p50381941 (by decide +kernel))
private theorem p4003 : Nat.Prime 4003 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p29 .nil)))) (by decide +kernel)
private theorem p504379 : Nat.Prime 504379 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (4003, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p4003 .nil)))) (by decide +kernel)
private theorem p50437901 : Nat.Prime 50437901 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (504379, 1)]) (.cons p2 (.cons p5 (.cons p504379 .nil))) (by decide +kernel)
private theorem p126097 : Nat.Prime 126097 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (37, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p71 .nil)))) (by decide +kernel)
private theorem p504389 : Nat.Prime 504389 :=
  certified_prime (a:=2) (f:=[(2, 2), (126097, 1)]) (.cons p2 (.cons p126097 .nil)) (by decide +kernel)
private theorem p25219451 : Nat.Prime 25219451 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (504389, 1)]) (.cons p2 (.cons p5 (.cons p504389 .nil))) (by decide +kernel)
private theorem p50438903 : Nat.Prime 50438903 :=
  certified_prime (a:=5) (f:=[(2, 1), (25219451, 1)]) (.cons p2 (.cons p25219451 .nil)) (by decide +kernel)
private theorem row1774 : Covered 1774 1775 :=
  one (certified_pair (j:=1774) (d:=501) p50437901 p50438903 (by decide +kernel))
private theorem p10099 : Nat.Prime 10099 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (11, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 .nil)))) (by decide +kernel)
private theorem p2524751 : Nat.Prime 2524751 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 3), (10099, 1)]) (.cons p2 (.cons p5 (.cons p10099 .nil))) (by decide +kernel)
private theorem p50495021 : Nat.Prime 50495021 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (2524751, 1)]) (.cons p2 (.cons p5 (.cons p2524751 .nil))) (by decide +kernel)
private theorem p1481 : Nat.Prime 1481 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (37, 1)]) (.cons p2 (.cons p5 (.cons p37 .nil))) (by decide +kernel)
private theorem p2963 : Nat.Prime 2963 :=
  certified_prime (a:=2) (f:=[(2, 1), (1481, 1)]) (.cons p2 (.cons p1481 .nil)) (by decide +kernel)
private theorem p8521 : Nat.Prime 8521 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p71 .nil)))) (by decide +kernel)
private theorem p50495447 : Nat.Prime 50495447 :=
  certified_prime (a:=5) (f:=[(2, 1), (2963, 1), (8521, 1)]) (.cons p2 (.cons p2963 (.cons p8521 .nil))) (by decide +kernel)
private theorem row1775 : Covered 1775 1776 :=
  one (certified_pair (j:=1775) (d:=213) p50495021 p50495447 (by decide +kernel))
private theorem p50552083 : Nat.Prime 50552083 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (151, 1), (2657, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p151 (.cons p2657 .nil))))) (by decide +kernel)
private theorem p81013 : Nat.Prime 81013 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (43, 1), (157, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p157 .nil)))) (by decide +kernel)
private theorem p50552113 : Nat.Prime 50552113 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (13, 1), (81013, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p81013 .nil)))) (by decide +kernel)
private theorem row1776 : Covered 1776 1777 :=
  one (certified_pair (j:=1776) (d:=15) p50552083 p50552113 (by decide +kernel))
private theorem p1597 : Nat.Prime 1597 :=
  certified_prime (a:=11) (f:=[(2, 2), (3, 1), (7, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 .nil)))) (by decide +kernel)
private theorem p50608931 : Nat.Prime 50608931 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (1597, 1), (3169, 1)]) (.cons p2 (.cons p5 (.cons p1597 (.cons p3169 .nil)))) (by decide +kernel)
private theorem p395383 : Nat.Prime 395383 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (13, 1), (37, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p37 (.cons p137 .nil))))) (by decide +kernel)
private theorem p1581533 : Nat.Prime 1581533 :=
  certified_prime (a:=2) (f:=[(2, 2), (395383, 1)]) (.cons p2 (.cons p395383 .nil)) (by decide +kernel)
private theorem p50609057 : Nat.Prime 50609057 :=
  certified_prime (a:=3) (f:=[(2, 5), (1581533, 1)]) (.cons p2 (.cons p1581533 .nil)) (by decide +kernel)
private theorem row1777 : Covered 1777 1778 :=
  one (certified_pair (j:=1777) (d:=63) p50608931 p50609057 (by decide +kernel))
private theorem p3499 : Nat.Prime 3499 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p53 .nil)))) (by decide +kernel)
private theorem p2533277 : Nat.Prime 2533277 :=
  certified_prime (a:=2) (f:=[(2, 2), (181, 1), (3499, 1)]) (.cons p2 (.cons p181 (.cons p3499 .nil))) (by decide +kernel)
private theorem p50665541 : Nat.Prime 50665541 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (2533277, 1)]) (.cons p2 (.cons p5 (.cons p2533277 .nil))) (by decide +kernel)
private theorem p506663 : Nat.Prime 506663 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 2), (1499, 1)]) (.cons p2 (.cons p13 (.cons p1499 .nil))) (by decide +kernel)
private theorem p25333151 : Nat.Prime 25333151 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (506663, 1)]) (.cons p2 (.cons p5 (.cons p506663 .nil))) (by decide +kernel)
private theorem p50666303 : Nat.Prime 50666303 :=
  certified_prime (a:=5) (f:=[(2, 1), (25333151, 1)]) (.cons p2 (.cons p25333151 .nil)) (by decide +kernel)
private theorem row1778 : Covered 1778 1779 :=
  one (certified_pair (j:=1778) (d:=381) p50665541 p50666303 (by decide +kernel))
private theorem p50722801 : Nat.Prime 50722801 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 2), (43, 1), (983, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43 (.cons p983 .nil))))) (by decide +kernel)
private theorem p24223 : Nat.Prime 24223 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (367, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p367 .nil)))) (by decide +kernel)
private theorem p50722963 : Nat.Prime 50722963 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (349, 1), (24223, 1)]) (.cons p2 (.cons p3 (.cons p349 (.cons p24223 .nil)))) (by decide +kernel)
private theorem row1779 : Covered 1779 1780 :=
  one (certified_pair (j:=1779) (d:=81) p50722801 p50722963 (by decide +kernel))
private theorem p50779307 : Nat.Prime 50779307 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (89, 1), (97, 1), (173, 1)]) (.cons p2 (.cons p17 (.cons p89 (.cons p97 (.cons p173 .nil))))) (by decide +kernel)
private theorem p50780441 : Nat.Prime 50780441 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (701, 1), (1811, 1)]) (.cons p2 (.cons p5 (.cons p701 (.cons p1811 .nil)))) (by decide +kernel)
private theorem row1780 : Covered 1780 1781 :=
  one (certified_pair (j:=1780) (d:=567) p50779307 p50780441 (by decide +kernel))
private theorem p3463 : Nat.Prime 3463 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (577, 1)]) (.cons p2 (.cons p3 (.cons p577 .nil))) (by decide +kernel)
private theorem p12709211 : Nat.Prime 12709211 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (367, 1), (3463, 1)]) (.cons p2 (.cons p5 (.cons p367 (.cons p3463 .nil)))) (by decide +kernel)
private theorem p25418423 : Nat.Prime 25418423 :=
  certified_prime (a:=5) (f:=[(2, 1), (12709211, 1)]) (.cons p2 (.cons p12709211 .nil)) (by decide +kernel)
private theorem p50836847 : Nat.Prime 50836847 :=
  certified_prime (a:=5) (f:=[(2, 1), (25418423, 1)]) (.cons p2 (.cons p25418423 .nil)) (by decide +kernel)
private theorem p1783 : Nat.Prime 1783 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 4), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p1059103 : Nat.Prime 1059103 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (11, 1), (1783, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p1783 .nil)))) (by decide +kernel)
private theorem p12709237 : Nat.Prime 12709237 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1059103, 1)]) (.cons p2 (.cons p3 (.cons p1059103 .nil))) (by decide +kernel)
private theorem p50836949 : Nat.Prime 50836949 :=
  certified_prime (a:=2) (f:=[(2, 2), (12709237, 1)]) (.cons p2 (.cons p12709237 .nil)) (by decide +kernel)
private theorem row1781 : Covered 1781 1782 :=
  one (certified_pair (j:=1781) (d:=51) p50836847 p50836949 (by decide +kernel))
private theorem p4441 : Nat.Prime 4441 :=
  certified_prime (a:=21) (f:=[(2, 3), (3, 1), (5, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 .nil)))) (by decide +kernel)
private theorem p50893861 : Nat.Prime 50893861 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (191, 1), (4441, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p191 (.cons p4441 .nil))))) (by decide +kernel)
private theorem p50894047 : Nat.Prime 50894047 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 2), (19, 1), (3037, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p3037 .nil))))) (by decide +kernel)
private theorem row1782 : Covered 1782 1783 :=
  one (certified_pair (j:=1782) (d:=93) p50893861 p50894047 (by decide +kernel))
private theorem p100297 : Nat.Prime 100297 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 2), (7, 1), (199, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p199 .nil)))) (by decide +kernel)
private theorem p50950877 : Nat.Prime 50950877 :=
  certified_prime (a:=2) (f:=[(2, 2), (127, 1), (100297, 1)]) (.cons p2 (.cons p127 (.cons p100297 .nil))) (by decide +kernel)
private theorem p3259 : Nat.Prime 3259 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (181, 1)]) (.cons p2 (.cons p3 (.cons p181 .nil))) (by decide +kernel)
private theorem p977 : Nat.Prime 977 :=
  certified_prime (a:=3) (f:=[(2, 4), (61, 1)]) (.cons p2 (.cons p61 .nil)) (by decide +kernel)
private theorem p7817 : Nat.Prime 7817 :=
  certified_prime (a:=3) (f:=[(2, 3), (977, 1)]) (.cons p2 (.cons p977 .nil)) (by decide +kernel)
private theorem p50951207 : Nat.Prime 50951207 :=
  certified_prime (a:=5) (f:=[(2, 1), (3259, 1), (7817, 1)]) (.cons p2 (.cons p3259 (.cons p7817 .nil))) (by decide +kernel)
private theorem row1783 : Covered 1783 1784 :=
  one (certified_pair (j:=1783) (d:=165) p50950877 p50951207 (by decide +kernel))
private theorem p3221 : Nat.Prime 3221 :=
  certified_prime (a:=10) (f:=[(2, 2), (5, 1), (7, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p23 .nil)))) (by decide +kernel)
private theorem p51007757 : Nat.Prime 51007757 :=
  certified_prime (a:=2) (f:=[(2, 2), (37, 1), (107, 1), (3221, 1)]) (.cons p2 (.cons p37 (.cons p107 (.cons p3221 .nil)))) (by decide +kernel)
private theorem p3733 : Nat.Prime 3733 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (311, 1)]) (.cons p2 (.cons p3 (.cons p311 .nil))) (by decide +kernel)
private theorem p59729 : Nat.Prime 59729 :=
  certified_prime (a:=3) (f:=[(2, 4), (3733, 1)]) (.cons p2 (.cons p3733 .nil)) (by decide +kernel)
private theorem p51008567 : Nat.Prime 51008567 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (61, 1), (59729, 1)]) (.cons p2 (.cons p7 (.cons p61 (.cons p59729 .nil)))) (by decide +kernel)
private theorem row1784 : Covered 1784 1785 :=
  one (certified_pair (j:=1784) (d:=405) p51007757 p51008567 (by decide +kernel))
private theorem p51065281 : Nat.Prime 51065281 :=
  certified_prime (a:=13) (f:=[(2, 6), (3, 2), (5, 1), (7, 1), (17, 1), (149, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p17 (.cons p149 .nil)))))) (by decide +kernel)
private theorem p1091 : Nat.Prime 1091 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (109, 1)]) (.cons p2 (.cons p5 (.cons p109 .nil))) (by decide +kernel)
private theorem p51065347 : Nat.Prime 51065347 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (29, 1), (269, 1), (1091, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p269 (.cons p1091 .nil))))) (by decide +kernel)
private theorem row1785 : Covered 1785 1786 :=
  one (certified_pair (j:=1785) (d:=33) p51065281 p51065347 (by decide +kernel))
private theorem p253081 : Nat.Prime 253081 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (5, 1), (19, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p37 .nil))))) (by decide +kernel)
private theorem p51122363 : Nat.Prime 51122363 :=
  certified_prime (a:=2) (f:=[(2, 1), (101, 1), (253081, 1)]) (.cons p2 (.cons p101 (.cons p253081 .nil))) (by decide +kernel)
private theorem p96823 : Nat.Prime 96823 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 3), (11, 1), (163, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p163 .nil)))) (by decide +kernel)
private theorem p580939 : Nat.Prime 580939 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (96823, 1)]) (.cons p2 (.cons p3 (.cons p96823 .nil))) (by decide +kernel)
private theorem p51122633 : Nat.Prime 51122633 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (580939, 1)]) (.cons p2 (.cons p11 (.cons p580939 .nil))) (by decide +kernel)
private theorem row1786 : Covered 1786 1787 :=
  one (certified_pair (j:=1786) (d:=135) p51122363 p51122633 (by decide +kernel))
private theorem p34211 : Nat.Prime 34211 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (311, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p311 .nil)))) (by decide +kernel)
private theorem p51179657 : Nat.Prime 51179657 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (17, 1), (34211, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p34211 .nil)))) (by decide +kernel)
private theorem p2293 : Nat.Prime 2293 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (191, 1)]) (.cons p2 (.cons p3 (.cons p191 .nil))) (by decide +kernel)
private theorem p5117977 : Nat.Prime 5117977 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (31, 1), (2293, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p2293 .nil)))) (by decide +kernel)
private theorem p51179771 : Nat.Prime 51179771 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (5117977, 1)]) (.cons p2 (.cons p5 (.cons p5117977 .nil))) (by decide +kernel)
private theorem row1787 : Covered 1787 1788 :=
  one (certified_pair (j:=1787) (d:=57) p51179657 p51179771 (by decide +kernel))
private theorem p1707889 : Nat.Prime 1707889 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (7, 1), (13, 1), (17, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p17 (.cons p23 .nil)))))) (by decide +kernel)
private theorem p51236671 : Nat.Prime 51236671 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 1), (5, 1), (1707889, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1707889 .nil)))) (by decide +kernel)
private theorem p51237253 : Nat.Prime 51237253 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 3), (11, 1), (17, 1), (43, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 (.cons p43 (.cons p59 .nil)))))) (by decide +kernel)
private theorem row1788 : Covered 1788 1789 :=
  one (certified_pair (j:=1788) (d:=291) p51236671 p51237253 (by decide +kernel))
private theorem p12823453 : Nat.Prime 12823453 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (29, 1), (71, 1), (173, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p71 (.cons p173 .nil))))) (by decide +kernel)
private theorem p51293813 : Nat.Prime 51293813 :=
  certified_prime (a:=2) (f:=[(2, 2), (12823453, 1)]) (.cons p2 (.cons p12823453 .nil)) (by decide +kernel)
private theorem p104683 : Nat.Prime 104683 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (73, 1), (239, 1)]) (.cons p2 (.cons p3 (.cons p73 (.cons p239 .nil)))) (by decide +kernel)
private theorem p51294671 : Nat.Prime 51294671 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 2), (104683, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p104683 .nil)))) (by decide +kernel)
private theorem row1789 : Covered 1789 1790 :=
  one (certified_pair (j:=1789) (d:=429) p51293813 p51294671 (by decide +kernel))
private theorem p2139611 : Nat.Prime 2139611 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (53, 1), (367, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p53 (.cons p367 .nil))))) (by decide +kernel)
private theorem p12837667 : Nat.Prime 12837667 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (2139611, 1)]) (.cons p2 (.cons p3 (.cons p2139611 .nil))) (by decide +kernel)
private theorem p51350669 : Nat.Prime 51350669 :=
  certified_prime (a:=2) (f:=[(2, 2), (12837667, 1)]) (.cons p2 (.cons p12837667 .nil)) (by decide +kernel)
private theorem p2309 : Nat.Prime 2309 :=
  certified_prime (a:=2) (f:=[(2, 2), (577, 1)]) (.cons p2 (.cons p577 .nil)) (by decide +kernel)
private theorem p184721 : Nat.Prime 184721 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (2309, 1)]) (.cons p2 (.cons p5 (.cons p2309 .nil))) (by decide +kernel)
private theorem p51352439 : Nat.Prime 51352439 :=
  certified_prime (a:=13) (f:=[(2, 1), (139, 1), (184721, 1)]) (.cons p2 (.cons p139 (.cons p184721 .nil))) (by decide +kernel)
private theorem row1790 : Covered 1790 1791 :=
  one (certified_pair (j:=1790) (d:=885) p51350669 p51352439 (by decide +kernel))
private theorem p8568097 : Nat.Prime 8568097 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (149, 1), (599, 1)]) (.cons p2 (.cons p3 (.cons p149 (.cons p599 .nil)))) (by decide +kernel)
private theorem p51408583 : Nat.Prime 51408583 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (8568097, 1)]) (.cons p2 (.cons p3 (.cons p8568097 .nil))) (by decide +kernel)
private theorem p225479 : Nat.Prime 225479 :=
  certified_prime (a:=7) (f:=[(2, 1), (11, 1), (37, 1), (277, 1)]) (.cons p2 (.cons p11 (.cons p37 (.cons p277 .nil)))) (by decide +kernel)
private theorem p51409213 : Nat.Prime 51409213 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (19, 1), (225479, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p225479 .nil)))) (by decide +kernel)
private theorem row1791 : Covered 1791 1792 :=
  one (certified_pair (j:=1791) (d:=315) p51408583 p51409213 (by decide +kernel))
private theorem p1231 : Nat.Prime 1231 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 .nil)))) (by decide +kernel)
private theorem p192037 : Nat.Prime 192037 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (1231, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p1231 .nil)))) (by decide +kernel)
private theorem p51465917 : Nat.Prime 51465917 :=
  certified_prime (a:=2) (f:=[(2, 2), (67, 1), (192037, 1)]) (.cons p2 (.cons p67 (.cons p192037 .nil))) (by decide +kernel)
private theorem p7321 : Nat.Prime 7321 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p61 .nil)))) (by decide +kernel)
private theorem p51466631 : Nat.Prime 51466631 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (19, 1), (37, 1), (7321, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p37 (.cons p7321 .nil))))) (by decide +kernel)
private theorem row1792 : Covered 1792 1793 :=
  one (certified_pair (j:=1792) (d:=357) p51465917 p51466631 (by decide +kernel))
private theorem p51523403 : Nat.Prime 51523403 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 3), (19, 1), (59, 1), (67, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p59 (.cons p67 .nil))))) (by decide +kernel)
private theorem p10223 : Nat.Prime 10223 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (269, 1)]) (.cons p2 (.cons p19 (.cons p269 .nil))) (by decide +kernel)
private theorem p1288099 : Nat.Prime 1288099 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (10223, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p10223 .nil)))) (by decide +kernel)
private theorem p51523961 : Nat.Prime 51523961 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (1288099, 1)]) (.cons p2 (.cons p5 (.cons p1288099 .nil))) (by decide +kernel)
private theorem row1793 : Covered 1793 1794 :=
  one (certified_pair (j:=1793) (d:=279) p51523403 p51523961 (by decide +kernel))
private theorem p28279 : Nat.Prime 28279 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (1571, 1)]) (.cons p2 (.cons p3 (.cons p1571 .nil))) (by decide +kernel)
private theorem p51580897 : Nat.Prime 51580897 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (19, 1), (28279, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p28279 .nil)))) (by decide +kernel)
private theorem p103577 : Nat.Prime 103577 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 2), (107, 1)]) (.cons p2 (.cons p11 (.cons p107 .nil))) (by decide +kernel)
private theorem p51581347 : Nat.Prime 51581347 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (83, 1), (103577, 1)]) (.cons p2 (.cons p3 (.cons p83 (.cons p103577 .nil)))) (by decide +kernel)
private theorem row1794 : Covered 1794 1795 :=
  one (certified_pair (j:=1794) (d:=225) p51580897 p51581347 (by decide +kernel))
private theorem p4391 : Nat.Prime 4391 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (439, 1)]) (.cons p2 (.cons p5 (.cons p439 .nil))) (by decide +kernel)
private theorem p131731 : Nat.Prime 131731 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (5, 1), (4391, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p4391 .nil)))) (by decide +kernel)
private theorem p3688469 : Nat.Prime 3688469 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (131731, 1)]) (.cons p2 (.cons p7 (.cons p131731 .nil))) (by decide +kernel)
private theorem p51638567 : Nat.Prime 51638567 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (3688469, 1)]) (.cons p2 (.cons p7 (.cons p3688469 .nil))) (by decide +kernel)
private theorem p234721 : Nat.Prime 234721 :=
  certified_prime (a:=13) (f:=[(2, 5), (3, 2), (5, 1), (163, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p163 .nil)))) (by decide +kernel)
private theorem p51638621 : Nat.Prime 51638621 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (234721, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p234721 .nil)))) (by decide +kernel)
private theorem row1795 : Covered 1795 1796 :=
  one (certified_pair (j:=1795) (d:=27) p51638567 p51638621 (by decide +kernel))
private theorem p2539 : Nat.Prime 2539 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p25391 : Nat.Prime 25391 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (2539, 1)]) (.cons p2 (.cons p5 (.cons p2539 .nil))) (by decide +kernel)
private theorem p51696077 : Nat.Prime 51696077 :=
  certified_prime (a:=2) (f:=[(2, 2), (509, 1), (25391, 1)]) (.cons p2 (.cons p509 (.cons p25391 .nil))) (by decide +kernel)
private theorem p883 : Nat.Prime 883 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 2)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p51696119 : Nat.Prime 51696119 :=
  certified_prime (a:=13) (f:=[(2, 1), (73, 1), (401, 1), (883, 1)]) (.cons p2 (.cons p73 (.cons p401 (.cons p883 .nil)))) (by decide +kernel)
private theorem row1796 : Covered 1796 1797 :=
  one (certified_pair (j:=1796) (d:=21) p51696077 p51696119 (by decide +kernel))
private theorem p953 : Nat.Prime 953 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (17, 1)]) (.cons p2 (.cons p7 (.cons p17 .nil))) (by decide +kernel)
private theorem p51753619 : Nat.Prime 51753619 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (431, 1), (953, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p431 (.cons p953 .nil))))) (by decide +kernel)
private theorem p51753649 : Nat.Prime 51753649 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (739, 1), (1459, 1)]) (.cons p2 (.cons p3 (.cons p739 (.cons p1459 .nil)))) (by decide +kernel)
private theorem row1797 : Covered 1797 1798 :=
  one (certified_pair (j:=1797) (d:=15) p51753619 p51753649 (by decide +kernel))
private theorem p761927 : Nat.Prime 761927 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (59, 1), (587, 1)]) (.cons p2 (.cons p11 (.cons p59 (.cons p587 .nil)))) (by decide +kernel)
private theorem p51811037 : Nat.Prime 51811037 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (761927, 1)]) (.cons p2 (.cons p17 (.cons p761927 .nil))) (by decide +kernel)
private theorem p51811367 : Nat.Prime 51811367 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (521, 1), (2617, 1)]) (.cons p2 (.cons p19 (.cons p521 (.cons p2617 .nil)))) (by decide +kernel)
private theorem row1798 : Covered 1798 1799 :=
  one (certified_pair (j:=1798) (d:=165) p51811037 p51811367 (by decide +kernel))
private theorem p51868667 : Nat.Prime 51868667 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (61, 1), (89, 1), (281, 1)]) (.cons p2 (.cons p17 (.cons p61 (.cons p89 (.cons p281 .nil))))) (by decide +kernel)
private theorem p51868937 : Nat.Prime 51868937 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (19, 1), (29, 1), (41, 2)]) (.cons p2 (.cons p7 (.cons p19 (.cons p29 (.cons p41 .nil))))) (by decide +kernel)
private theorem row1799 : Covered 1799 1800 :=
  one (certified_pair (j:=1799) (d:=135) p51868667 p51868937 (by decide +kernel))
private theorem p786763 : Nat.Prime 786763 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (109, 1), (401, 1)]) (.cons p2 (.cons p3 (.cons p109 (.cons p401 .nil)))) (by decide +kernel)
private theorem p51926359 : Nat.Prime 51926359 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (786763, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p786763 .nil)))) (by decide +kernel)
private theorem p51926509 : Nat.Prime 51926509 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 4), (139, 1), (1153, 1)]) (.cons p2 (.cons p3 (.cons p139 (.cons p1153 .nil)))) (by decide +kernel)
private theorem row1800 : Covered 1800 1801 :=
  one (certified_pair (j:=1800) (d:=75) p51926359 p51926509 (by decide +kernel))
private theorem p764471 : Nat.Prime 764471 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (67, 1), (163, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p67 (.cons p163 .nil))))) (by decide +kernel)
private theorem p51984029 : Nat.Prime 51984029 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (764471, 1)]) (.cons p2 (.cons p17 (.cons p764471 .nil))) (by decide +kernel)
private theorem p331 : Nat.Prime 331 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p13241 : Nat.Prime 13241 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (331, 1)]) (.cons p2 (.cons p5 (.cons p331 .nil))) (by decide +kernel)
private theorem p51984167 : Nat.Prime 51984167 :=
  certified_prime (a:=7) (f:=[(2, 1), (13, 1), (151, 1), (13241, 1)]) (.cons p2 (.cons p13 (.cons p151 (.cons p13241 .nil)))) (by decide +kernel)
private theorem row1801 : Covered 1801 1802 :=
  one (certified_pair (j:=1801) (d:=69) p51984029 p51984167 (by decide +kernel))
private theorem p809 : Nat.Prime 809 :=
  certified_prime (a:=3) (f:=[(2, 3), (101, 1)]) (.cons p2 (.cons p101 .nil)) (by decide +kernel)
private theorem p1619 : Nat.Prime 1619 :=
  certified_prime (a:=2) (f:=[(2, 1), (809, 1)]) (.cons p2 (.cons p809 .nil)) (by decide +kernel)
private theorem p158663 : Nat.Prime 158663 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 2), (1619, 1)]) (.cons p2 (.cons p7 (.cons p1619 .nil))) (by decide +kernel)
private theorem p317327 : Nat.Prime 317327 :=
  certified_prime (a:=5) (f:=[(2, 1), (158663, 1)]) (.cons p2 (.cons p158663 .nil)) (by decide +kernel)
private theorem p52041629 : Nat.Prime 52041629 :=
  certified_prime (a:=2) (f:=[(2, 2), (41, 1), (317327, 1)]) (.cons p2 (.cons p41 (.cons p317327 .nil))) (by decide +kernel)
private theorem p1423 : Nat.Prime 1423 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (79, 1)]) (.cons p2 (.cons p3 (.cons p79 .nil))) (by decide +kernel)
private theorem p26020979 : Nat.Prime 26020979 :=
  certified_prime (a:=2) (f:=[(2, 1), (41, 1), (223, 1), (1423, 1)]) (.cons p2 (.cons p41 (.cons p223 (.cons p1423 .nil)))) (by decide +kernel)
private theorem p52041959 : Nat.Prime 52041959 :=
  certified_prime (a:=7) (f:=[(2, 1), (26020979, 1)]) (.cons p2 (.cons p26020979 .nil)) (by decide +kernel)
private theorem row1802 : Covered 1802 1803 :=
  one (certified_pair (j:=1802) (d:=165) p52041629 p52041959 (by decide +kernel))
private theorem p52099147 : Nat.Prime 52099147 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (11, 1), (139, 1), (631, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p139 (.cons p631 .nil))))) (by decide +kernel)
private theorem p2170829 : Nat.Prime 2170829 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (103, 1), (479, 1)]) (.cons p2 (.cons p11 (.cons p103 (.cons p479 .nil)))) (by decide +kernel)
private theorem p52099897 : Nat.Prime 52099897 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (2170829, 1)]) (.cons p2 (.cons p3 (.cons p2170829 .nil))) (by decide +kernel)
private theorem row1803 : Covered 1803 1804 :=
  one (certified_pair (j:=1803) (d:=375) p52099147 p52099897 (by decide +kernel))
private theorem p5821 : Nat.Prime 5821 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p97 .nil)))) (by decide +kernel)
private theorem p58211 : Nat.Prime 58211 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (5821, 1)]) (.cons p2 (.cons p5 (.cons p5821 .nil))) (by decide +kernel)
private theorem p52157057 : Nat.Prime 52157057 :=
  certified_prime (a:=3) (f:=[(2, 7), (7, 1), (58211, 1)]) (.cons p2 (.cons p7 (.cons p58211 .nil))) (by decide +kernel)
private theorem p116423 : Nat.Prime 116423 :=
  certified_prime (a:=5) (f:=[(2, 1), (58211, 1)]) (.cons p2 (.cons p58211 .nil)) (by decide +kernel)
private theorem p26078753 : Nat.Prime 26078753 :=
  certified_prime (a:=3) (f:=[(2, 5), (7, 1), (116423, 1)]) (.cons p2 (.cons p7 (.cons p116423 .nil))) (by decide +kernel)
private theorem p52157507 : Nat.Prime 52157507 :=
  certified_prime (a:=2) (f:=[(2, 1), (26078753, 1)]) (.cons p2 (.cons p26078753 .nil)) (by decide +kernel)
private theorem row1804 : Covered 1804 1805 :=
  one (certified_pair (j:=1804) (d:=225) p52157057 p52157507 (by decide +kernel))
private theorem p71527 : Nat.Prime 71527 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (13, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p131 .nil))))) (by decide +kernel)
private theorem p52214711 : Nat.Prime 52214711 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (73, 1), (71527, 1)]) (.cons p2 (.cons p5 (.cons p73 (.cons p71527 .nil)))) (by decide +kernel)
private theorem p3877 : Nat.Prime 3877 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (17, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p19 .nil)))) (by decide +kernel)
private theorem p52215437 : Nat.Prime 52215437 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (13, 1), (37, 1), (3877, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p37 (.cons p3877 .nil))))) (by decide +kernel)
private theorem row1805 : Covered 1805 1806 :=
  one (certified_pair (j:=1805) (d:=363) p52214711 p52215437 (by decide +kernel))
private theorem p4967 : Nat.Prime 4967 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (191, 1)]) (.cons p2 (.cons p13 (.cons p191 .nil))) (by decide +kernel)
private theorem p52272709 : Nat.Prime 52272709 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (877, 1), (4967, 1)]) (.cons p2 (.cons p3 (.cons p877 (.cons p4967 .nil)))) (by decide +kernel)
private theorem p1669 : Nat.Prime 1669 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p139 .nil))) (by decide +kernel)
private theorem p8712181 : Nat.Prime 8712181 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (29, 1), (1669, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p1669 .nil))))) (by decide +kernel)
private theorem p52273087 : Nat.Prime 52273087 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (8712181, 1)]) (.cons p2 (.cons p3 (.cons p8712181 .nil))) (by decide +kernel)
private theorem row1806 : Covered 1806 1807 :=
  one (certified_pair (j:=1806) (d:=189) p52272709 p52273087 (by decide +kernel))
private theorem p3323 : Nat.Prime 3323 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (151, 1)]) (.cons p2 (.cons p11 (.cons p151 .nil))) (by decide +kernel)
private theorem p844043 : Nat.Prime 844043 :=
  certified_prime (a:=2) (f:=[(2, 1), (127, 1), (3323, 1)]) (.cons p2 (.cons p127 (.cons p3323 .nil))) (by decide +kernel)
private theorem p52330667 : Nat.Prime 52330667 :=
  certified_prime (a:=2) (f:=[(2, 1), (31, 1), (844043, 1)]) (.cons p2 (.cons p31 (.cons p844043 .nil))) (by decide +kernel)
private theorem p4723 : Nat.Prime 4723 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (787, 1)]) (.cons p2 (.cons p3 (.cons p787 .nil))) (by decide +kernel)
private theorem p52330841 : Nat.Prime 52330841 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (277, 1), (4723, 1)]) (.cons p2 (.cons p5 (.cons p277 (.cons p4723 .nil)))) (by decide +kernel)
private theorem row1807 : Covered 1807 1808 :=
  one (certified_pair (j:=1807) (d:=87) p52330667 p52330841 (by decide +kernel))
private theorem p1871017 : Nat.Prime 1871017 :=
  certified_prime (a:=34) (f:=[(2, 3), (3, 1), (7, 2), (37, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p37 (.cons p43 .nil))))) (by decide +kernel)
private theorem p52388477 : Nat.Prime 52388477 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (1871017, 1)]) (.cons p2 (.cons p7 (.cons p1871017 .nil))) (by decide +kernel)
private theorem p19009 : Nat.Prime 19009 :=
  certified_prime (a:=23) (f:=[(2, 6), (3, 3), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p26194403 : Nat.Prime 26194403 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (53, 1), (19009, 1)]) (.cons p2 (.cons p13 (.cons p53 (.cons p19009 .nil)))) (by decide +kernel)
private theorem p52388807 : Nat.Prime 52388807 :=
  certified_prime (a:=5) (f:=[(2, 1), (26194403, 1)]) (.cons p2 (.cons p26194403 .nil)) (by decide +kernel)
private theorem row1808 : Covered 1808 1809 :=
  one (certified_pair (j:=1808) (d:=165) p52388477 p52388807 (by decide +kernel))
private theorem p8093 : Nat.Prime 8093 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (17, 2)]) (.cons p2 (.cons p7 (.cons p17 .nil))) (by decide +kernel)
private theorem p16187 : Nat.Prime 16187 :=
  certified_prime (a:=2) (f:=[(2, 1), (8093, 1)]) (.cons p2 (.cons p8093 .nil)) (by decide +kernel)
private theorem p52445881 : Nat.Prime 52445881 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 4), (5, 1), (16187, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p16187 .nil)))) (by decide +kernel)
private theorem p14593 : Nat.Prime 14593 :=
  certified_prime (a:=5) (f:=[(2, 8), (3, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p19 .nil))) (by decide +kernel)
private theorem p52447243 : Nat.Prime 52447243 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (599, 1), (14593, 1)]) (.cons p2 (.cons p3 (.cons p599 (.cons p14593 .nil)))) (by decide +kernel)
private theorem row1809 : Covered 1809 1810 :=
  one (certified_pair (j:=1809) (d:=681) p52445881 p52447243 (by decide +kernel))
private theorem p10303 : Nat.Prime 10303 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p101 .nil)))) (by decide +kernel)
private theorem p535757 : Nat.Prime 535757 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (10303, 1)]) (.cons p2 (.cons p13 (.cons p10303 .nil))) (by decide +kernel)
private theorem p52504187 : Nat.Prime 52504187 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (535757, 1)]) (.cons p2 (.cons p7 (.cons p535757 .nil))) (by decide +kernel)
private theorem p77213 : Nat.Prime 77213 :=
  certified_prime (a:=2) (f:=[(2, 2), (97, 1), (199, 1)]) (.cons p2 (.cons p97 (.cons p199 .nil))) (by decide +kernel)
private theorem p52504841 : Nat.Prime 52504841 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (17, 1), (77213, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p77213 .nil)))) (by decide +kernel)
private theorem row1810 : Covered 1810 1811 :=
  one (certified_pair (j:=1810) (d:=327) p52504187 p52504841 (by decide +kernel))
private theorem p5717 : Nat.Prime 5717 :=
  certified_prime (a:=2) (f:=[(2, 2), (1429, 1)]) (.cons p2 (.cons p1429 .nil)) (by decide +kernel)
private theorem p52562099 : Nat.Prime 52562099 :=
  certified_prime (a:=2) (f:=[(2, 1), (4597, 1), (5717, 1)]) (.cons p2 (.cons p4597 (.cons p5717 .nil))) (by decide +kernel)
private theorem p18251 : Nat.Prime 18251 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 3), (73, 1)]) (.cons p2 (.cons p5 (.cons p73 .nil))) (by decide +kernel)
private theorem p3285181 : Nat.Prime 3285181 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (18251, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p18251 .nil)))) (by decide +kernel)
private theorem p52562897 : Nat.Prime 52562897 :=
  certified_prime (a:=3) (f:=[(2, 4), (3285181, 1)]) (.cons p2 (.cons p3285181 .nil)) (by decide +kernel)
private theorem row1811 : Covered 1811 1812 :=
  one (certified_pair (j:=1811) (d:=399) p52562099 p52562897 (by decide +kernel))
private theorem p134923 : Nat.Prime 134923 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (113, 1), (199, 1)]) (.cons p2 (.cons p3 (.cons p113 (.cons p199 .nil)))) (by decide +kernel)
private theorem p52619971 : Nat.Prime 52619971 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (134923, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p134923 .nil))))) (by decide +kernel)
private theorem p52621057 : Nat.Prime 52621057 :=
  certified_prime (a:=7) (f:=[(2, 8), (3, 3), (23, 1), (331, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p331 .nil)))) (by decide +kernel)
private theorem row1812 : Covered 1812 1813 :=
  one (certified_pair (j:=1812) (d:=543) p52619971 p52621057 (by decide +kernel))
private theorem p1097 : Nat.Prime 1097 :=
  certified_prime (a:=3) (f:=[(2, 3), (137, 1)]) (.cons p2 (.cons p137 .nil)) (by decide +kernel)
private theorem p52677941 : Nat.Prime 52677941 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 4), (1097, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p1097 .nil)))) (by decide +kernel)
private theorem p7177 : Nat.Prime 7177 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (13, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p23 .nil)))) (by decide +kernel)
private theorem p26339591 : Nat.Prime 26339591 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (367, 1), (7177, 1)]) (.cons p2 (.cons p5 (.cons p367 (.cons p7177 .nil)))) (by decide +kernel)
private theorem p52679183 : Nat.Prime 52679183 :=
  certified_prime (a:=5) (f:=[(2, 1), (26339591, 1)]) (.cons p2 (.cons p26339591 .nil)) (by decide +kernel)
private theorem row1813 : Covered 1813 1814 :=
  one (certified_pair (j:=1813) (d:=621) p52677941 p52679183 (by decide +kernel))
private theorem p2221 : Nat.Prime 2221 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 .nil)))) (by decide +kernel)
private theorem p62189 : Nat.Prime 62189 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (2221, 1)]) (.cons p2 (.cons p7 (.cons p2221 .nil))) (by decide +kernel)
private theorem p52736273 : Nat.Prime 52736273 :=
  certified_prime (a:=3) (f:=[(2, 4), (53, 1), (62189, 1)]) (.cons p2 (.cons p53 (.cons p62189 .nil))) (by decide +kernel)
private theorem p27611 : Nat.Prime 27611 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (251, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p251 .nil)))) (by decide +kernel)
private theorem p52737011 : Nat.Prime 52737011 :=
  certified_prime (a:=10) (f:=[(2, 1), (5, 1), (191, 1), (27611, 1)]) (.cons p2 (.cons p5 (.cons p191 (.cons p27611 .nil)))) (by decide +kernel)
private theorem row1814 : Covered 1814 1815 :=
  one (certified_pair (j:=1814) (d:=369) p52736273 p52737011 (by decide +kernel))
private theorem p52794697 : Nat.Prime 52794697 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (487, 1), (4517, 1)]) (.cons p2 (.cons p3 (.cons p487 (.cons p4517 .nil)))) (by decide +kernel)
private theorem p586609 : Nat.Prime 586609 :=
  certified_prime (a:=17) (f:=[(2, 4), (3, 1), (11, 2), (101, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p101 .nil)))) (by decide +kernel)
private theorem p52794811 : Nat.Prime 52794811 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (586609, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p586609 .nil)))) (by decide +kernel)
private theorem row1815 : Covered 1815 1816 :=
  one (certified_pair (j:=1815) (d:=57) p52794697 p52794811 (by decide +kernel))
private theorem p52852577 : Nat.Prime 52852577 :=
  certified_prime (a:=3) (f:=[(2, 5), (7, 2), (37, 1), (911, 1)]) (.cons p2 (.cons p7 (.cons p37 (.cons p911 .nil)))) (by decide +kernel)
private theorem p52853219 : Nat.Prime 52853219 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (23, 1), (67, 1), (1559, 1)]) (.cons p2 (.cons p11 (.cons p23 (.cons p67 (.cons p1559 .nil))))) (by decide +kernel)
private theorem row1816 : Covered 1816 1817 :=
  one (certified_pair (j:=1816) (d:=321) p52852577 p52853219 (by decide +kernel))
private theorem p5323 : Nat.Prime 5323 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (887, 1)]) (.cons p2 (.cons p3 (.cons p887 .nil))) (by decide +kernel)
private theorem p52910621 : Nat.Prime 52910621 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (7, 1), (71, 1), (5323, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p71 (.cons p5323 .nil))))) (by decide +kernel)
private theorem p1531 : Nat.Prime 1531 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p330697 : Nat.Prime 330697 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (1531, 1)]) (.cons p2 (.cons p3 (.cons p1531 .nil))) (by decide +kernel)
private theorem p13227881 : Nat.Prime 13227881 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (330697, 1)]) (.cons p2 (.cons p5 (.cons p330697 .nil))) (by decide +kernel)
private theorem p26455763 : Nat.Prime 26455763 :=
  certified_prime (a:=2) (f:=[(2, 1), (13227881, 1)]) (.cons p2 (.cons p13227881 .nil)) (by decide +kernel)
private theorem p52911527 : Nat.Prime 52911527 :=
  certified_prime (a:=5) (f:=[(2, 1), (26455763, 1)]) (.cons p2 (.cons p26455763 .nil)) (by decide +kernel)
private theorem row1817 : Covered 1817 1818 :=
  one (certified_pair (j:=1817) (d:=453) p52910621 p52911527 (by decide +kernel))
private theorem p52969201 : Nat.Prime 52969201 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 2), (37, 1), (1193, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 (.cons p1193 .nil))))) (by decide +kernel)
private theorem p2477 : Nat.Prime 2477 :=
  certified_prime (a:=2) (f:=[(2, 2), (619, 1)]) (.cons p2 (.cons p619 .nil)) (by decide +kernel)
private theorem p44587 : Nat.Prime 44587 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (2477, 1)]) (.cons p2 (.cons p3 (.cons p2477 .nil))) (by decide +kernel)
private theorem p8828227 : Nat.Prime 8828227 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (11, 1), (44587, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p44587 .nil)))) (by decide +kernel)
private theorem p52969363 : Nat.Prime 52969363 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (8828227, 1)]) (.cons p2 (.cons p3 (.cons p8828227 .nil))) (by decide +kernel)
private theorem row1818 : Covered 1818 1819 :=
  one (certified_pair (j:=1818) (d:=81) p52969201 p52969363 (by decide +kernel))
private theorem p48649 : Nat.Prime 48649 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (2027, 1)]) (.cons p2 (.cons p3 (.cons p2027 .nil))) (by decide +kernel)
private theorem p53027411 : Nat.Prime 53027411 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (109, 1), (48649, 1)]) (.cons p2 (.cons p5 (.cons p109 (.cons p48649 .nil)))) (by decide +kernel)
private theorem p4153 : Nat.Prime 4153 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (173, 1)]) (.cons p2 (.cons p3 (.cons p173 .nil))) (by decide +kernel)
private theorem p24919 : Nat.Prime 24919 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (4153, 1)]) (.cons p2 (.cons p3 (.cons p4153 .nil))) (by decide +kernel)
private theorem p53027633 : Nat.Prime 53027633 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (19, 1), (24919, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p24919 .nil)))) (by decide +kernel)
private theorem row1819 : Covered 1819 1820 :=
  one (certified_pair (j:=1819) (d:=111) p53027411 p53027633 (by decide +kernel))
private theorem p2897 : Nat.Prime 2897 :=
  certified_prime (a:=3) (f:=[(2, 4), (181, 1)]) (.cons p2 (.cons p181 .nil)) (by decide +kernel)
private theorem p52147 : Nat.Prime 52147 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (2897, 1)]) (.cons p2 (.cons p3 (.cons p2897 .nil))) (by decide +kernel)
private theorem p53085647 : Nat.Prime 53085647 :=
  certified_prime (a:=5) (f:=[(2, 1), (509, 1), (52147, 1)]) (.cons p2 (.cons p509 (.cons p52147 .nil))) (by decide +kernel)
private theorem p2654297 : Nat.Prime 2654297 :=
  certified_prime (a:=3) (f:=[(2, 3), (257, 1), (1291, 1)]) (.cons p2 (.cons p257 (.cons p1291 .nil))) (by decide +kernel)
private theorem p53085941 : Nat.Prime 53085941 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (2654297, 1)]) (.cons p2 (.cons p5 (.cons p2654297 .nil))) (by decide +kernel)
private theorem row1820 : Covered 1820 1821 :=
  one (certified_pair (j:=1820) (d:=147) p53085647 p53085941 (by decide +kernel))
private theorem p167119 : Nat.Prime 167119 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (23, 1), (173, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 (.cons p173 .nil))))) (by decide +kernel)
private theorem p53143843 : Nat.Prime 53143843 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (53, 1), (167119, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p167119 .nil)))) (by decide +kernel)
private theorem p53144353 : Nat.Prime 53144353 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 2), (23, 1), (71, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p71 (.cons p113 .nil))))) (by decide +kernel)
private theorem row1821 : Covered 1821 1822 :=
  one (certified_pair (j:=1821) (d:=255) p53143843 p53144353 (by decide +kernel))
private theorem p6709 : Nat.Prime 6709 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p43 .nil)))) (by decide +kernel)
private theorem p53202371 : Nat.Prime 53202371 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (13, 1), (61, 1), (6709, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p61 (.cons p6709 .nil))))) (by decide +kernel)
private theorem p53202497 : Nat.Prime 53202497 :=
  certified_prime (a:=3) (f:=[(2, 6), (23, 1), (47, 1), (769, 1)]) (.cons p2 (.cons p23 (.cons p47 (.cons p769 .nil)))) (by decide +kernel)
private theorem row1822 : Covered 1822 1823 :=
  one (certified_pair (j:=1822) (d:=63) p53202371 p53202497 (by decide +kernel))
private theorem p93113 : Nat.Prime 93113 :=
  certified_prime (a:=3) (f:=[(2, 3), (103, 1), (113, 1)]) (.cons p2 (.cons p103 (.cons p113 .nil))) (by decide +kernel)
private theorem p53260637 : Nat.Prime 53260637 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (13, 1), (93113, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p93113 .nil)))) (by decide +kernel)
private theorem p8377 : Nat.Prime 8377 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (349, 1)]) (.cons p2 (.cons p3 (.cons p349 .nil))) (by decide +kernel)
private theorem p53260967 : Nat.Prime 53260967 :=
  certified_prime (a:=7) (f:=[(2, 1), (11, 1), (17, 2), (8377, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p8377 .nil)))) (by decide +kernel)
private theorem row1823 : Covered 1823 1824 :=
  one (certified_pair (j:=1823) (d:=165) p53260637 p53260967 (by decide +kernel))
private theorem p17597 : Nat.Prime 17597 :=
  certified_prime (a:=2) (f:=[(2, 2), (53, 1), (83, 1)]) (.cons p2 (.cons p53 (.cons p83 .nil))) (by decide +kernel)
private theorem p53318911 : Nat.Prime 53318911 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (101, 1), (17597, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p101 (.cons p17597 .nil))))) (by decide +kernel)
private theorem p6763 : Nat.Prime 6763 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 2), (23, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 .nil)))) (by decide +kernel)
private theorem p53319493 : Nat.Prime 53319493 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 3), (73, 1), (6763, 1)]) (.cons p2 (.cons p3 (.cons p73 (.cons p6763 .nil)))) (by decide +kernel)
private theorem row1824 : Covered 1824 1825 :=
  one (certified_pair (j:=1824) (d:=291) p53318911 p53319493 (by decide +kernel))
private theorem p53377589 : Nat.Prime 53377589 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (613, 1), (1979, 1)]) (.cons p2 (.cons p11 (.cons p613 (.cons p1979 .nil)))) (by decide +kernel)
private theorem p503563 : Nat.Prime 503563 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (23, 1), (41, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p41 (.cons p89 .nil))))) (by decide +kernel)
private theorem p53377679 : Nat.Prime 53377679 :=
  certified_prime (a:=11) (f:=[(2, 1), (53, 1), (503563, 1)]) (.cons p2 (.cons p53 (.cons p503563 .nil))) (by decide +kernel)
private theorem row1825 : Covered 1825 1826 :=
  one (certified_pair (j:=1825) (d:=45) p53377589 p53377679 (by decide +kernel))
private theorem p3339751 : Nat.Prime 3339751 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 3), (61, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p61 (.cons p73 .nil))))) (by decide +kernel)
private theorem p53436017 : Nat.Prime 53436017 :=
  certified_prime (a:=3) (f:=[(2, 4), (3339751, 1)]) (.cons p2 (.cons p3339751 .nil)) (by decide +kernel)
private theorem p145207 : Nat.Prime 145207 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (2689, 1)]) (.cons p2 (.cons p3 (.cons p2689 .nil))) (by decide +kernel)
private theorem p26718089 : Nat.Prime 26718089 :=
  certified_prime (a:=3) (f:=[(2, 3), (23, 1), (145207, 1)]) (.cons p2 (.cons p23 (.cons p145207 .nil))) (by decide +kernel)
private theorem p53436179 : Nat.Prime 53436179 :=
  certified_prime (a:=2) (f:=[(2, 1), (26718089, 1)]) (.cons p2 (.cons p26718089 .nil)) (by decide +kernel)
private theorem row1826 : Covered 1826 1827 :=
  one (certified_pair (j:=1826) (d:=81) p53436017 p53436179 (by decide +kernel))
private theorem p387641 : Nat.Prime 387641 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (11, 1), (881, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p881 .nil)))) (by decide +kernel)
private theorem p53494459 : Nat.Prime 53494459 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 1), (387641, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p387641 .nil)))) (by decide +kernel)
private theorem p16759 : Nat.Prime 16759 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 2), (19, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 .nil)))) (by decide +kernel)
private theorem p53494729 : Nat.Prime 53494729 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (7, 1), (19, 1), (16759, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p16759 .nil))))) (by decide +kernel)
private theorem row1827 : Covered 1827 1828 :=
  one (certified_pair (j:=1827) (d:=135) p53494459 p53494729 (by decide +kernel))
private theorem p97369 : Nat.Prime 97369 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (4057, 1)]) (.cons p2 (.cons p3 (.cons p4057 .nil))) (by decide +kernel)
private theorem p53552951 : Nat.Prime 53552951 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (11, 1), (97369, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p97369 .nil)))) (by decide +kernel)
private theorem p44777 : Nat.Prime 44777 :=
  certified_prime (a:=3) (f:=[(2, 3), (29, 1), (193, 1)]) (.cons p2 (.cons p29 (.cons p193 .nil))) (by decide +kernel)
private theorem p53553293 : Nat.Prime 53553293 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (23, 1), (44777, 1)]) (.cons p2 (.cons p13 (.cons p23 (.cons p44777 .nil)))) (by decide +kernel)
private theorem row1828 : Covered 1828 1829 :=
  one (certified_pair (j:=1828) (d:=171) p53552951 p53553293 (by decide +kernel))
private theorem p53611391 : Nat.Prime 53611391 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 2), (23, 1), (67, 1), (71, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p23 (.cons p67 (.cons p71 .nil)))))) (by decide +kernel)
private theorem p13402993 : Nat.Prime 13402993 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (293, 1), (953, 1)]) (.cons p2 (.cons p3 (.cons p293 (.cons p953 .nil)))) (by decide +kernel)
private theorem p53611973 : Nat.Prime 53611973 :=
  certified_prime (a:=2) (f:=[(2, 2), (13402993, 1)]) (.cons p2 (.cons p13402993 .nil)) (by decide +kernel)
private theorem row1829 : Covered 1829 1830 :=
  one (certified_pair (j:=1829) (d:=291) p53611391 p53611973 (by decide +kernel))
private theorem p248473 : Nat.Prime 248473 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (7, 1), (17, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p29 .nil))))) (by decide +kernel)
private theorem p2981677 : Nat.Prime 2981677 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (248473, 1)]) (.cons p2 (.cons p3 (.cons p248473 .nil))) (by decide +kernel)
private theorem p53670187 : Nat.Prime 53670187 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (2981677, 1)]) (.cons p2 (.cons p3 (.cons p2981677 .nil))) (by decide +kernel)
private theorem p6577 : Nat.Prime 6577 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p137 .nil))) (by decide +kernel)
private theorem p26309 : Nat.Prime 26309 :=
  certified_prime (a:=2) (f:=[(2, 2), (6577, 1)]) (.cons p2 (.cons p6577 .nil)) (by decide +kernel)
private theorem p53670361 : Nat.Prime 53670361 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (17, 1), (26309, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p26309 .nil))))) (by decide +kernel)
private theorem row1830 : Covered 1830 1831 :=
  one (certified_pair (j:=1830) (d:=87) p53670187 p53670361 (by decide +kernel))
private theorem p80917 : Nat.Prime 80917 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (11, 1), (613, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p613 .nil)))) (by decide +kernel)
private theorem p53728889 : Nat.Prime 53728889 :=
  certified_prime (a:=3) (f:=[(2, 3), (83, 1), (80917, 1)]) (.cons p2 (.cons p83 (.cons p80917 .nil))) (by decide +kernel)
private theorem p14537 : Nat.Prime 14537 :=
  certified_prime (a:=3) (f:=[(2, 3), (23, 1), (79, 1)]) (.cons p2 (.cons p23 (.cons p79 .nil))) (by decide +kernel)
private theorem p348889 : Nat.Prime 348889 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (14537, 1)]) (.cons p2 (.cons p3 (.cons p14537 .nil))) (by decide +kernel)
private theorem p53728907 : Nat.Prime 53728907 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (11, 1), (348889, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p348889 .nil)))) (by decide +kernel)
private theorem row1831 : Covered 1831 1832 :=
  one (certified_pair (j:=1831) (d:=9) p53728889 p53728907 (by decide +kernel))
private theorem p927361 : Nat.Prime 927361 :=
  certified_prime (a:=22) (f:=[(2, 7), (3, 2), (5, 1), (7, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p23 .nil))))) (by decide +kernel)
private theorem p53786939 : Nat.Prime 53786939 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (927361, 1)]) (.cons p2 (.cons p29 (.cons p927361 .nil))) (by decide +kernel)
private theorem p41761 : Nat.Prime 41761 :=
  certified_prime (a:=19) (f:=[(2, 5), (3, 2), (5, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 .nil)))) (by decide +kernel)
private theorem p53788169 : Nat.Prime 53788169 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (23, 1), (41761, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p41761 .nil)))) (by decide +kernel)
private theorem row1832 : Covered 1832 1833 :=
  one (certified_pair (j:=1832) (d:=615) p53786939 p53788169 (by decide +kernel))
private theorem p218887 : Nat.Prime 218887 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (191, 2)]) (.cons p2 (.cons p3 (.cons p191 .nil))) (by decide +kernel)
private theorem p53846203 : Nat.Prime 53846203 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (41, 1), (218887, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p218887 .nil)))) (by decide +kernel)
private theorem p53846281 : Nat.Prime 53846281 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (5, 1), (373, 1), (401, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p373 (.cons p401 .nil))))) (by decide +kernel)
private theorem row1833 : Covered 1833 1834 :=
  one (certified_pair (j:=1833) (d:=39) p53846203 p53846281 (by decide +kernel))
private theorem p18211 : Nat.Prime 18211 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (607, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p607 .nil)))) (by decide +kernel)
private theorem p182111 : Nat.Prime 182111 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (18211, 1)]) (.cons p2 (.cons p5 (.cons p18211 .nil))) (by decide +kernel)
private theorem p53904857 : Nat.Prime 53904857 :=
  certified_prime (a:=3) (f:=[(2, 3), (37, 1), (182111, 1)]) (.cons p2 (.cons p37 (.cons p182111 .nil))) (by decide +kernel)
private theorem p6738133 : Nat.Prime 6738133 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (487, 1), (1153, 1)]) (.cons p2 (.cons p3 (.cons p487 (.cons p1153 .nil)))) (by decide +kernel)
private theorem p26952533 : Nat.Prime 26952533 :=
  certified_prime (a:=2) (f:=[(2, 2), (6738133, 1)]) (.cons p2 (.cons p6738133 .nil)) (by decide +kernel)
private theorem p53905067 : Nat.Prime 53905067 :=
  certified_prime (a:=2) (f:=[(2, 1), (26952533, 1)]) (.cons p2 (.cons p26952533 .nil)) (by decide +kernel)
private theorem row1834 : Covered 1834 1835 :=
  one (certified_pair (j:=1834) (d:=105) p53904857 p53905067 (by decide +kernel))
private theorem p53963537 : Nat.Prime 53963537 :=
  certified_prime (a:=6) (f:=[(2, 4), (11, 1), (379, 1), (809, 1)]) (.cons p2 (.cons p11 (.cons p379 (.cons p809 .nil)))) (by decide +kernel)
private theorem p31193 : Nat.Prime 31193 :=
  certified_prime (a:=5) (f:=[(2, 3), (7, 1), (557, 1)]) (.cons p2 (.cons p7 (.cons p557 .nil))) (by decide +kernel)
private theorem p53963891 : Nat.Prime 53963891 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (173, 1), (31193, 1)]) (.cons p2 (.cons p5 (.cons p173 (.cons p31193 .nil)))) (by decide +kernel)
private theorem row1835 : Covered 1835 1836 :=
  one (certified_pair (j:=1835) (d:=177) p53963537 p53963891 (by decide +kernel))
private theorem p12101 : Nat.Prime 12101 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 2), (11, 2)]) (.cons p2 (.cons p5 (.cons p11 .nil))) (by decide +kernel)
private theorem p24203 : Nat.Prime 24203 :=
  certified_prime (a:=2) (f:=[(2, 1), (12101, 1)]) (.cons p2 (.cons p12101 .nil)) (by decide +kernel)
private theorem p48407 : Nat.Prime 48407 :=
  certified_prime (a:=5) (f:=[(2, 1), (24203, 1)]) (.cons p2 (.cons p24203 .nil)) (by decide +kernel)
private theorem p290443 : Nat.Prime 290443 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (48407, 1)]) (.cons p2 (.cons p3 (.cons p48407 .nil))) (by decide +kernel)
private theorem p54022399 : Nat.Prime 54022399 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (31, 1), (290443, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p290443 .nil)))) (by decide +kernel)
private theorem p1613 : Nat.Prime 1613 :=
  certified_prime (a:=3) (f:=[(2, 2), (13, 1), (31, 1)]) (.cons p2 (.cons p13 (.cons p31 .nil))) (by decide +kernel)
private theorem p2791 : Nat.Prime 2791 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 .nil)))) (by decide +kernel)
private theorem p54022597 : Nat.Prime 54022597 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (1613, 1), (2791, 1)]) (.cons p2 (.cons p3 (.cons p1613 (.cons p2791 .nil)))) (by decide +kernel)
private theorem row1836 : Covered 1836 1837 :=
  one (certified_pair (j:=1836) (d:=99) p54022399 p54022597 (by decide +kernel))
private theorem p6469 : Nat.Prime 6469 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p142319 : Nat.Prime 142319 :=
  certified_prime (a:=7) (f:=[(2, 1), (11, 1), (6469, 1)]) (.cons p2 (.cons p11 (.cons p6469 .nil))) (by decide +kernel)
private theorem p54081221 : Nat.Prime 54081221 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (19, 1), (142319, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p142319 .nil)))) (by decide +kernel)
private theorem p458317 : Nat.Prime 458317 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (29, 1), (439, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p439 .nil)))) (by decide +kernel)
private theorem p54081407 : Nat.Prime 54081407 :=
  certified_prime (a:=5) (f:=[(2, 1), (59, 1), (458317, 1)]) (.cons p2 (.cons p59 (.cons p458317 .nil))) (by decide +kernel)
private theorem row1837 : Covered 1837 1838 :=
  one (certified_pair (j:=1837) (d:=93) p54081221 p54081407 (by decide +kernel))
private theorem p95317 : Nat.Prime 95317 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (13, 2), (47, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p47 .nil)))) (by decide +kernel)
private theorem p54140057 : Nat.Prime 54140057 :=
  certified_prime (a:=3) (f:=[(2, 3), (71, 1), (95317, 1)]) (.cons p2 (.cons p71 (.cons p95317 .nil))) (by decide +kernel)
private theorem p6353 : Nat.Prime 6353 :=
  certified_prime (a:=3) (f:=[(2, 4), (397, 1)]) (.cons p2 (.cons p397 .nil)) (by decide +kernel)
private theorem p54140267 : Nat.Prime 54140267 :=
  certified_prime (a:=2) (f:=[(2, 1), (4261, 1), (6353, 1)]) (.cons p2 (.cons p4261 (.cons p6353 .nil))) (by decide +kernel)
private theorem row1838 : Covered 1838 1839 :=
  one (certified_pair (j:=1838) (d:=105) p54140057 p54140267 (by decide +kernel))
private theorem p7057 : Nat.Prime 7057 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (7, 2)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p70571 : Nat.Prime 70571 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7057, 1)]) (.cons p2 (.cons p5 (.cons p7057 .nil))) (by decide +kernel)
private theorem p2258273 : Nat.Prime 2258273 :=
  certified_prime (a:=3) (f:=[(2, 5), (70571, 1)]) (.cons p2 (.cons p70571 .nil)) (by decide +kernel)
private theorem p54198553 : Nat.Prime 54198553 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (2258273, 1)]) (.cons p2 (.cons p3 (.cons p2258273 .nil))) (by decide +kernel)
private theorem p54199531 : Nat.Prime 54199531 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 4), (5, 1), (7, 1), (11, 2), (79, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p79 .nil)))))) (by decide +kernel)
private theorem row1839 : Covered 1839 1840 :=
  one (certified_pair (j:=1839) (d:=489) p54198553 p54199531 (by decide +kernel))
private theorem p2086841 : Nat.Prime 2086841 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (7, 1), (29, 1), (257, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p29 (.cons p257 .nil))))) (by decide +kernel)
private theorem p54257867 : Nat.Prime 54257867 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (2086841, 1)]) (.cons p2 (.cons p13 (.cons p2086841 .nil))) (by decide +kernel)
private theorem p9043 : Nat.Prime 9043 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p137 .nil)))) (by decide +kernel)
private theorem p1356451 : Nat.Prime 1356451 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 1), (5, 2), (9043, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p9043 .nil)))) (by decide +kernel)
private theorem p54258041 : Nat.Prime 54258041 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (1356451, 1)]) (.cons p2 (.cons p5 (.cons p1356451 .nil))) (by decide +kernel)
private theorem row1840 : Covered 1840 1841 :=
  one (certified_pair (j:=1840) (d:=87) p54257867 p54258041 (by decide +kernel))
private theorem p43177 : Nat.Prime 43177 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (7, 1), (257, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p257 .nil)))) (by decide +kernel)
private theorem p54316667 : Nat.Prime 54316667 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (37, 1), (43177, 1)]) (.cons p2 (.cons p17 (.cons p37 (.cons p43177 .nil)))) (by decide +kernel)
private theorem p165601 : Nat.Prime 165601 :=
  certified_prime (a:=22) (f:=[(2, 5), (3, 2), (5, 2), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 .nil)))) (by decide +kernel)
private theorem p54317129 : Nat.Prime 54317129 :=
  certified_prime (a:=3) (f:=[(2, 3), (41, 1), (165601, 1)]) (.cons p2 (.cons p41 (.cons p165601 .nil))) (by decide +kernel)
private theorem row1841 : Covered 1841 1842 :=
  one (certified_pair (j:=1841) (d:=231) p54316667 p54317129 (by decide +kernel))
private theorem p1931 : Nat.Prime 1931 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (193, 1)]) (.cons p2 (.cons p5 (.cons p193 .nil))) (by decide +kernel)
private theorem p3863 : Nat.Prime 3863 :=
  certified_prime (a:=5) (f:=[(2, 1), (1931, 1)]) (.cons p2 (.cons p1931 .nil)) (by decide +kernel)
private theorem p54375589 : Nat.Prime 54375589 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 2), (17, 1), (23, 1), (3863, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p23 (.cons p3863 .nil))))) (by decide +kernel)
private theorem p15439 : Nat.Prime 15439 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (31, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p83 .nil)))) (by decide +kernel)
private theorem p54376159 : Nat.Prime 54376159 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (587, 1), (15439, 1)]) (.cons p2 (.cons p3 (.cons p587 (.cons p15439 .nil)))) (by decide +kernel)
private theorem row1842 : Covered 1842 1843 :=
  one (certified_pair (j:=1842) (d:=285) p54375589 p54376159 (by decide +kernel))
private theorem p54434741 : Nat.Prime 54434741 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (29, 1), (127, 1), (739, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p127 (.cons p739 .nil))))) (by decide +kernel)
private theorem p6961 : Nat.Prime 6961 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 1), (5, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 .nil)))) (by decide +kernel)
private theorem p27217511 : Nat.Prime 27217511 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 1), (17, 1), (23, 1), (6961, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p23 (.cons p6961 .nil))))) (by decide +kernel)
private theorem p54435023 : Nat.Prime 54435023 :=
  certified_prime (a:=5) (f:=[(2, 1), (27217511, 1)]) (.cons p2 (.cons p27217511 .nil)) (by decide +kernel)
private theorem row1843 : Covered 1843 1844 :=
  one (certified_pair (j:=1843) (d:=141) p54434741 p54435023 (by decide +kernel))
private theorem p2591 : Nat.Prime 2591 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (37, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p37 .nil)))) (by decide +kernel)
private theorem p54493913 : Nat.Prime 54493913 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (239, 1), (2591, 1)]) (.cons p2 (.cons p11 (.cons p239 (.cons p2591 .nil)))) (by decide +kernel)
private theorem p5449393 : Nat.Prime 5449393 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 2), (13, 1), (41, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p41 (.cons p71 .nil))))) (by decide +kernel)
private theorem p54493931 : Nat.Prime 54493931 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (5449393, 1)]) (.cons p2 (.cons p5 (.cons p5449393 .nil))) (by decide +kernel)
private theorem row1844 : Covered 1844 1845 :=
  one (certified_pair (j:=1844) (d:=9) p54493913 p54493931 (by decide +kernel))
private theorem p8191 : Nat.Prime 8191 :=
  certified_prime (a:=17) (f:=[(2, 1), (3, 2), (5, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 .nil))))) (by decide +kernel)
private theorem p54552061 : Nat.Prime 54552061 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (37, 1), (8191, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 (.cons p8191 .nil))))) (by decide +kernel)
private theorem p4793 : Nat.Prime 4793 :=
  certified_prime (a:=3) (f:=[(2, 3), (599, 1)]) (.cons p2 (.cons p599 .nil)) (by decide +kernel)
private theorem p54553927 : Nat.Prime 54553927 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (271, 1), (4793, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p271 (.cons p4793 .nil))))) (by decide +kernel)
private theorem row1845 : Covered 1845 1846 :=
  one (certified_pair (j:=1845) (d:=933) p54552061 p54553927 (by decide +kernel))
private theorem p16529 : Nat.Prime 16529 :=
  certified_prime (a:=3) (f:=[(2, 4), (1033, 1)]) (.cons p2 (.cons p1033 .nil)) (by decide +kernel)
private theorem p27305909 : Nat.Prime 27305909 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (59, 1), (16529, 1)]) (.cons p2 (.cons p7 (.cons p59 (.cons p16529 .nil)))) (by decide +kernel)
private theorem p54611819 : Nat.Prime 54611819 :=
  certified_prime (a:=2) (f:=[(2, 1), (27305909, 1)]) (.cons p2 (.cons p27305909 .nil)) (by decide +kernel)
private theorem p9377 : Nat.Prime 9377 :=
  certified_prime (a:=3) (f:=[(2, 5), (293, 1)]) (.cons p2 (.cons p293 .nil)) (by decide +kernel)
private theorem p75017 : Nat.Prime 75017 :=
  certified_prime (a:=3) (f:=[(2, 3), (9377, 1)]) (.cons p2 (.cons p9377 .nil)) (by decide +kernel)
private theorem p54612377 : Nat.Prime 54612377 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (13, 1), (75017, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p75017 .nil)))) (by decide +kernel)
private theorem row1846 : Covered 1846 1847 :=
  one (certified_pair (j:=1846) (d:=279) p54611819 p54612377 (by decide +kernel))
private theorem p839 : Nat.Prime 839 :=
  certified_prime (a:=11) (f:=[(2, 1), (419, 1)]) (.cons p2 (.cons p419 .nil)) (by decide +kernel)
private theorem p54670919 : Nat.Prime 54670919 :=
  certified_prime (a:=7) (f:=[(2, 1), (31, 1), (839, 1), (1051, 1)]) (.cons p2 (.cons p31 (.cons p839 (.cons p1051 .nil)))) (by decide +kernel)
private theorem p39163 : Nat.Prime 39163 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (61, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p107 .nil)))) (by decide +kernel)
private theorem p54671549 : Nat.Prime 54671549 :=
  certified_prime (a:=2) (f:=[(2, 2), (349, 1), (39163, 1)]) (.cons p2 (.cons p349 (.cons p39163 .nil))) (by decide +kernel)
private theorem row1847 : Covered 1847 1848 :=
  one (certified_pair (j:=1847) (d:=315) p54670919 p54671549 (by decide +kernel))
private theorem p797 : Nat.Prime 797 :=
  certified_prime (a:=2) (f:=[(2, 2), (199, 1)]) (.cons p2 (.cons p199 .nil)) (by decide +kernel)
private theorem p54729991 : Nat.Prime 54729991 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (7, 1), (109, 1), (797, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p109 (.cons p797 .nil)))))) (by decide +kernel)
private theorem p661 : Nat.Prime 661 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p4560901 : Nat.Prime 4560901 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 2), (23, 1), (661, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p661 .nil))))) (by decide +kernel)
private theorem p54730813 : Nat.Prime 54730813 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (4560901, 1)]) (.cons p2 (.cons p3 (.cons p4560901 .nil))) (by decide +kernel)
private theorem row1848 : Covered 1848 1849 :=
  one (certified_pair (j:=1848) (d:=411) p54729991 p54730813 (by decide +kernel))
private theorem p54789461 : Nat.Prime 54789461 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (337, 1), (739, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p337 (.cons p739 .nil))))) (by decide +kernel)
private theorem p32887 : Nat.Prime 32887 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (7, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 .nil)))) (by decide +kernel)
private theorem p54789743 : Nat.Prime 54789743 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 2), (17, 1), (32887, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p32887 .nil)))) (by decide +kernel)
private theorem row1849 : Covered 1849 1850 :=
  one (certified_pair (j:=1849) (d:=141) p54789461 p54789743 (by decide +kernel))
private theorem p17183 : Nat.Prime 17183 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 2), (71, 1)]) (.cons p2 (.cons p11 (.cons p71 .nil))) (by decide +kernel)
private theorem p103099 : Nat.Prime 103099 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (17183, 1)]) (.cons p2 (.cons p3 (.cons p17183 .nil))) (by decide +kernel)
private theorem p54848669 : Nat.Prime 54848669 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (19, 1), (103099, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p103099 .nil)))) (by decide +kernel)
private theorem p683 : Nat.Prime 683 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (31, 1)]) (.cons p2 (.cons p11 (.cons p31 .nil))) (by decide +kernel)
private theorem p40153 : Nat.Prime 40153 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (7, 1), (239, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p239 .nil)))) (by decide +kernel)
private theorem p54848999 : Nat.Prime 54848999 :=
  certified_prime (a:=7) (f:=[(2, 1), (683, 1), (40153, 1)]) (.cons p2 (.cons p683 (.cons p40153 .nil))) (by decide +kernel)
private theorem row1850 : Covered 1850 1851 :=
  one (certified_pair (j:=1850) (d:=165) p54848669 p54848999 (by decide +kernel))
private theorem p8237 : Nat.Prime 8237 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (71, 1)]) (.cons p2 (.cons p29 (.cons p71 .nil))) (by decide +kernel)
private theorem p54907843 : Nat.Prime 54907843 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (11, 1), (101, 1), (8237, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p101 (.cons p8237 .nil))))) (by decide +kernel)
private theorem p95327 : Nat.Prime 95327 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (11, 1), (619, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p619 .nil)))) (by decide +kernel)
private theorem p54908353 : Nat.Prime 54908353 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 2), (95327, 1)]) (.cons p2 (.cons p3 (.cons p95327 .nil))) (by decide +kernel)
private theorem row1851 : Covered 1851 1852 :=
  one (certified_pair (j:=1851) (d:=255) p54907843 p54908353 (by decide +kernel))
private theorem p1549 : Nat.Prime 1549 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (43, 1)]) (.cons p2 (.cons p3 (.cons p43 .nil))) (by decide +kernel)
private theorem p6197 : Nat.Prime 6197 :=
  certified_prime (a:=2) (f:=[(2, 2), (1549, 1)]) (.cons p2 (.cons p1549 .nil)) (by decide +kernel)
private theorem p54967391 : Nat.Prime 54967391 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (887, 1), (6197, 1)]) (.cons p2 (.cons p5 (.cons p887 (.cons p6197 .nil)))) (by decide +kernel)
private theorem p54967397 : Nat.Prime 54967397 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 2), (337, 2)]) (.cons p2 (.cons p11 (.cons p337 .nil))) (by decide +kernel)
private theorem row1852 : Covered 1852 1853 :=
  one (certified_pair (j:=1852) (d:=3) p54967391 p54967397 (by decide +kernel))
private theorem p82129 : Nat.Prime 82129 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 1), (29, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p59 .nil)))) (by decide +kernel)
private theorem p55026431 : Nat.Prime 55026431 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (67, 1), (82129, 1)]) (.cons p2 (.cons p5 (.cons p67 (.cons p82129 .nil)))) (by decide +kernel)
private theorem p1151 : Nat.Prime 1151 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 2), (23, 1)]) (.cons p2 (.cons p5 (.cons p23 .nil))) (by decide +kernel)
private theorem p13756753 : Nat.Prime 13756753 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (83, 1), (1151, 1)]) (.cons p2 (.cons p3 (.cons p83 (.cons p1151 .nil)))) (by decide +kernel)
private theorem p55027013 : Nat.Prime 55027013 :=
  certified_prime (a:=2) (f:=[(2, 2), (13756753, 1)]) (.cons p2 (.cons p13756753 .nil)) (by decide +kernel)
private theorem row1853 : Covered 1853 1854 :=
  one (certified_pair (j:=1853) (d:=291) p55026431 p55027013 (by decide +kernel))
private theorem p1871 : Nat.Prime 1871 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (11, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p17 .nil)))) (by decide +kernel)
private theorem p55085983 : Nat.Prime 55085983 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (701, 1), (1871, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p701 (.cons p1871 .nil))))) (by decide +kernel)
private theorem p9001 : Nat.Prime 9001 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (5, 3)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p918103 : Nat.Prime 918103 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (9001, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p9001 .nil)))) (by decide +kernel)
private theorem p55086181 : Nat.Prime 55086181 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (918103, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p918103 .nil)))) (by decide +kernel)
private theorem row1854 : Covered 1854 1855 :=
  one (certified_pair (j:=1854) (d:=99) p55085983 p55086181 (by decide +kernel))
private theorem p55145411 : Nat.Prime 55145411 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (19, 1), (41, 1), (7079, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p41 (.cons p7079 .nil))))) (by decide +kernel)
private theorem p18731 : Nat.Prime 18731 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (1873, 1)]) (.cons p2 (.cons p5 (.cons p1873 .nil))) (by decide +kernel)
private theorem p37463 : Nat.Prime 37463 :=
  certified_prime (a:=5) (f:=[(2, 1), (18731, 1)]) (.cons p2 (.cons p18731 .nil)) (by decide +kernel)
private theorem p55145537 : Nat.Prime 55145537 :=
  certified_prime (a:=3) (f:=[(2, 6), (23, 1), (37463, 1)]) (.cons p2 (.cons p23 (.cons p37463 .nil))) (by decide +kernel)
private theorem row1855 : Covered 1855 1856 :=
  one (certified_pair (j:=1855) (d:=63) p55145411 p55145537 (by decide +kernel))
private theorem p3581 : Nat.Prime 3581 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (179, 1)]) (.cons p2 (.cons p5 (.cons p179 .nil))) (by decide +kernel)
private theorem p55204697 : Nat.Prime 55204697 :=
  certified_prime (a:=3) (f:=[(2, 3), (41, 1), (47, 1), (3581, 1)]) (.cons p2 (.cons p41 (.cons p47 (.cons p3581 .nil)))) (by decide +kernel)
private theorem p23857 : Nat.Prime 23857 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (7, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p71 .nil)))) (by decide +kernel)
private theorem p55205099 : Nat.Prime 55205099 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (89, 1), (23857, 1)]) (.cons p2 (.cons p13 (.cons p89 (.cons p23857 .nil)))) (by decide +kernel)
private theorem row1856 : Covered 1856 1857 :=
  one (certified_pair (j:=1856) (d:=201) p55204697 p55205099 (by decide +kernel))
private theorem p19681 : Nat.Prime 19681 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 1), (5, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 .nil)))) (by decide +kernel)
private theorem p708517 : Nat.Prime 708517 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (19681, 1)]) (.cons p2 (.cons p3 (.cons p19681 .nil))) (by decide +kernel)
private theorem p55264327 : Nat.Prime 55264327 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (708517, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p708517 .nil)))) (by decide +kernel)
private theorem p921073 : Nat.Prime 921073 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (31, 1), (619, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p619 .nil)))) (by decide +kernel)
private theorem p55264381 : Nat.Prime 55264381 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (921073, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p921073 .nil)))) (by decide +kernel)
private theorem row1857 : Covered 1857 1858 :=
  one (certified_pair (j:=1857) (d:=27) p55264327 p55264381 (by decide +kernel))
private theorem p19183 : Nat.Prime 19183 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (23, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p139 .nil)))) (by decide +kernel)
private theorem p55323773 : Nat.Prime 55323773 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (103, 1), (19183, 1)]) (.cons p2 (.cons p7 (.cons p103 (.cons p19183 .nil)))) (by decide +kernel)
private theorem p55323911 : Nat.Prime 55323911 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (67, 1), (71, 1), (1163, 1)]) (.cons p2 (.cons p5 (.cons p67 (.cons p71 (.cons p1163 .nil))))) (by decide +kernel)
private theorem row1858 : Covered 1858 1859 :=
  one (certified_pair (j:=1858) (d:=69) p55323773 p55323911 (by decide +kernel))
private theorem p601 : Nat.Prime 601 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p11519 : Nat.Prime 11519 :=
  certified_prime (a:=7) (f:=[(2, 1), (13, 1), (443, 1)]) (.cons p2 (.cons p13 (.cons p443 .nil))) (by decide +kernel)
private theorem p55383353 : Nat.Prime 55383353 :=
  certified_prime (a:=3) (f:=[(2, 3), (601, 1), (11519, 1)]) (.cons p2 (.cons p601 (.cons p11519 .nil))) (by decide +kernel)
private theorem p791191 : Nat.Prime 791191 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (59, 1), (149, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p59 (.cons p149 .nil))))) (by decide +kernel)
private theorem p55383371 : Nat.Prime 55383371 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (791191, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p791191 .nil)))) (by decide +kernel)
private theorem row1859 : Covered 1859 1860 :=
  one (certified_pair (j:=1859) (d:=9) p55383353 p55383371 (by decide +kernel))
private theorem p4620229 : Nat.Prime 4620229 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (521, 1), (739, 1)]) (.cons p2 (.cons p3 (.cons p521 (.cons p739 .nil)))) (by decide +kernel)
private theorem p55442749 : Nat.Prime 55442749 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (4620229, 1)]) (.cons p2 (.cons p3 (.cons p4620229 .nil))) (by decide +kernel)
private theorem p1249 : Nat.Prime 1249 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p22483 : Nat.Prime 22483 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (1249, 1)]) (.cons p2 (.cons p3 (.cons p1249 .nil))) (by decide +kernel)
private theorem p55443079 : Nat.Prime 55443079 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (137, 1), (22483, 1)]) (.cons p2 (.cons p3 (.cons p137 (.cons p22483 .nil)))) (by decide +kernel)
private theorem row1860 : Covered 1860 1861 :=
  one (certified_pair (j:=1860) (d:=165) p55442749 p55443079 (by decide +kernel))
private theorem p3719 : Nat.Prime 3719 :=
  certified_prime (a:=7) (f:=[(2, 1), (11, 1), (13, 2)]) (.cons p2 (.cons p11 (.cons p13 .nil))) (by decide +kernel)
private theorem p55502357 : Nat.Prime 55502357 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (13, 1), (41, 1), (3719, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p41 (.cons p3719 .nil))))) (by decide +kernel)
private theorem p2357 : Nat.Prime 2357 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (31, 1)]) (.cons p2 (.cons p19 (.cons p31 .nil))) (by decide +kernel)
private theorem p27751319 : Nat.Prime 27751319 :=
  certified_prime (a:=13) (f:=[(2, 1), (7, 1), (29, 2), (2357, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p2357 .nil)))) (by decide +kernel)
private theorem p55502639 : Nat.Prime 55502639 :=
  certified_prime (a:=11) (f:=[(2, 1), (27751319, 1)]) (.cons p2 (.cons p27751319 .nil)) (by decide +kernel)
private theorem row1861 : Covered 1861 1862 :=
  one (certified_pair (j:=1861) (d:=141) p55502357 p55502639 (by decide +kernel))
private theorem p694523 : Nat.Prime 694523 :=
  certified_prime (a:=2) (f:=[(2, 1), (67, 1), (71, 1), (73, 1)]) (.cons p2 (.cons p67 (.cons p71 (.cons p73 .nil)))) (by decide +kernel)
private theorem p55561841 : Nat.Prime 55561841 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (694523, 1)]) (.cons p2 (.cons p5 (.cons p694523 .nil))) (by decide +kernel)
private theorem p5021 : Nat.Prime 5021 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (251, 1)]) (.cons p2 (.cons p5 (.cons p251 .nil))) (by decide +kernel)
private theorem p55562387 : Nat.Prime 55562387 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (503, 1), (5021, 1)]) (.cons p2 (.cons p11 (.cons p503 (.cons p5021 .nil)))) (by decide +kernel)
private theorem row1862 : Covered 1862 1863 :=
  one (certified_pair (j:=1862) (d:=273) p55561841 p55562387 (by decide +kernel))
private theorem p51217 : Nat.Prime 51217 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (11, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p97 .nil)))) (by decide +kernel)
private theorem p55621663 : Nat.Prime 55621663 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (181, 1), (51217, 1)]) (.cons p2 (.cons p3 (.cons p181 (.cons p51217 .nil)))) (by decide +kernel)
private theorem p18919 : Nat.Prime 18919 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (1051, 1)]) (.cons p2 (.cons p3 (.cons p1051 .nil))) (by decide +kernel)
private theorem p55621861 : Nat.Prime 55621861 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (7, 2), (18919, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p18919 .nil))))) (by decide +kernel)
private theorem row1863 : Covered 1863 1864 :=
  one (certified_pair (j:=1863) (d:=99) p55621663 p55621861 (by decide +kernel))
private theorem p99431 : Nat.Prime 99431 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (61, 1), (163, 1)]) (.cons p2 (.cons p5 (.cons p61 (.cons p163 .nil)))) (by decide +kernel)
private theorem p55681361 : Nat.Prime 55681361 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (7, 1), (99431, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p99431 .nil)))) (by decide +kernel)
private theorem p1447 : Nat.Prime 1447 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (241, 1)]) (.cons p2 (.cons p3 (.cons p241 .nil))) (by decide +kernel)
private theorem p57881 : Nat.Prime 57881 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (1447, 1)]) (.cons p2 (.cons p5 (.cons p1447 .nil))) (by decide +kernel)
private theorem p55681523 : Nat.Prime 55681523 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (37, 1), (57881, 1)]) (.cons p2 (.cons p13 (.cons p37 (.cons p57881 .nil)))) (by decide +kernel)
private theorem row1864 : Covered 1864 1865 :=
  one (certified_pair (j:=1864) (d:=81) p55681361 p55681523 (by decide +kernel))
private theorem p55741151 : Nat.Prime 55741151 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 2), (197, 1), (5659, 1)]) (.cons p2 (.cons p5 (.cons p197 (.cons p5659 .nil)))) (by decide +kernel)
private theorem p55741157 : Nat.Prime 55741157 :=
  certified_prime (a:=2) (f:=[(2, 2), (3733, 2)]) (.cons p2 (.cons p3733 .nil)) (by decide +kernel)
private theorem row1865 : Covered 1865 1866 :=
  one (certified_pair (j:=1865) (d:=3) p55741151 p55741157 (by decide +kernel))
private theorem p55800769 : Nat.Prime 55800769 :=
  certified_prime (a:=11) (f:=[(2, 6), (3, 1), (163, 1), (1783, 1)]) (.cons p2 (.cons p3 (.cons p163 (.cons p1783 .nil)))) (by decide +kernel)
private theorem p129169 : Nat.Prime 129169 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 3), (13, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p23 .nil)))) (by decide +kernel)
private theorem p3100057 : Nat.Prime 3100057 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (129169, 1)]) (.cons p2 (.cons p3 (.cons p129169 .nil))) (by decide +kernel)
private theorem p55801027 : Nat.Prime 55801027 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (3100057, 1)]) (.cons p2 (.cons p3 (.cons p3100057 .nil))) (by decide +kernel)
private theorem row1866 : Covered 1866 1867 :=
  one (certified_pair (j:=1866) (d:=129) p55800769 p55801027 (by decide +kernel))
private theorem p1229 : Nat.Prime 1229 :=
  certified_prime (a:=2) (f:=[(2, 2), (307, 1)]) (.cons p2 (.cons p307 .nil)) (by decide +kernel)
private theorem p55860509 : Nat.Prime 55860509 :=
  certified_prime (a:=3) (f:=[(2, 2), (11, 1), (1033, 1), (1229, 1)]) (.cons p2 (.cons p11 (.cons p1033 (.cons p1229 .nil)))) (by decide +kernel)
private theorem p7193 : Nat.Prime 7193 :=
  certified_prime (a:=3) (f:=[(2, 3), (29, 1), (31, 1)]) (.cons p2 (.cons p29 (.cons p31 .nil))) (by decide +kernel)
private theorem p55860839 : Nat.Prime 55860839 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 1), (353, 1), (7193, 1)]) (.cons p2 (.cons p11 (.cons p353 (.cons p7193 .nil)))) (by decide +kernel)
private theorem row1867 : Covered 1867 1868 :=
  one (certified_pair (j:=1867) (d:=165) p55860509 p55860839 (by decide +kernel))
private theorem p55920257 : Nat.Prime 55920257 :=
  certified_prime (a:=3) (f:=[(2, 7), (7, 1), (139, 1), (449, 1)]) (.cons p2 (.cons p7 (.cons p139 (.cons p449 .nil)))) (by decide +kernel)
private theorem p256517 : Nat.Prime 256517 :=
  certified_prime (a:=3) (f:=[(2, 2), (13, 1), (4933, 1)]) (.cons p2 (.cons p13 (.cons p4933 .nil))) (by decide +kernel)
private theorem p55920707 : Nat.Prime 55920707 :=
  certified_prime (a:=2) (f:=[(2, 1), (109, 1), (256517, 1)]) (.cons p2 (.cons p109 (.cons p256517 .nil))) (by decide +kernel)
private theorem row1868 : Covered 1868 1869 :=
  one (certified_pair (j:=1868) (d:=225) p55920257 p55920707 (by decide +kernel))
private theorem p245527 : Nat.Prime 245527 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (151, 1), (271, 1)]) (.cons p2 (.cons p3 (.cons p151 (.cons p271 .nil)))) (by decide +kernel)
private theorem p55980157 : Nat.Prime 55980157 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (19, 1), (245527, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p245527 .nil)))) (by decide +kernel)
private theorem p6373 : Nat.Prime 6373 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (59, 1)]) (.cons p2 (.cons p3 (.cons p59 .nil))) (by decide +kernel)
private theorem p1555013 : Nat.Prime 1555013 :=
  certified_prime (a:=2) (f:=[(2, 2), (61, 1), (6373, 1)]) (.cons p2 (.cons p61 (.cons p6373 .nil))) (by decide +kernel)
private theorem p3110027 : Nat.Prime 3110027 :=
  certified_prime (a:=2) (f:=[(2, 1), (1555013, 1)]) (.cons p2 (.cons p1555013 .nil)) (by decide +kernel)
private theorem p55980487 : Nat.Prime 55980487 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (3110027, 1)]) (.cons p2 (.cons p3 (.cons p3110027 .nil))) (by decide +kernel)
private theorem row1869 : Covered 1869 1870 :=
  one (certified_pair (j:=1869) (d:=165) p55980157 p55980487 (by decide +kernel))
private theorem p56040161 : Nat.Prime 56040161 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (11, 1), (17, 1), (1873, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p17 (.cons p1873 .nil))))) (by decide +kernel)
private theorem p56040227 : Nat.Prime 56040227 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (283, 1), (9001, 1)]) (.cons p2 (.cons p11 (.cons p283 (.cons p9001 .nil)))) (by decide +kernel)
private theorem row1870 : Covered 1870 1871 :=
  one (certified_pair (j:=1870) (d:=33) p56040161 p56040227 (by decide +kernel))
private theorem p14024977 : Nat.Prime 14024977 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (7, 2), (67, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p67 (.cons p89 .nil))))) (by decide +kernel)
private theorem p56099909 : Nat.Prime 56099909 :=
  certified_prime (a:=2) (f:=[(2, 2), (14024977, 1)]) (.cons p2 (.cons p14024977 .nil)) (by decide +kernel)
private theorem p212501 : Nat.Prime 212501 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 5), (17, 1)]) (.cons p2 (.cons p5 (.cons p17 .nil))) (by decide +kernel)
private theorem p2550013 : Nat.Prime 2550013 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (212501, 1)]) (.cons p2 (.cons p3 (.cons p212501 .nil))) (by decide +kernel)
private theorem p56100287 : Nat.Prime 56100287 :=
  certified_prime (a:=10) (f:=[(2, 1), (11, 1), (2550013, 1)]) (.cons p2 (.cons p11 (.cons p2550013 .nil))) (by decide +kernel)
private theorem row1871 : Covered 1871 1872 :=
  one (certified_pair (j:=1871) (d:=189) p56099909 p56100287 (by decide +kernel))
private theorem p56159809 : Nat.Prime 56159809 :=
  certified_prime (a:=21) (f:=[(2, 6), (3, 1), (367, 1), (797, 1)]) (.cons p2 (.cons p3 (.cons p367 (.cons p797 .nil)))) (by decide +kernel)
private theorem p30389 : Nat.Prime 30389 :=
  certified_prime (a:=2) (f:=[(2, 2), (71, 1), (107, 1)]) (.cons p2 (.cons p71 (.cons p107 .nil))) (by decide +kernel)
private theorem p60779 : Nat.Prime 60779 :=
  certified_prime (a:=2) (f:=[(2, 1), (30389, 1)]) (.cons p2 (.cons p30389 .nil)) (by decide +kernel)
private theorem p121559 : Nat.Prime 121559 :=
  certified_prime (a:=7) (f:=[(2, 1), (60779, 1)]) (.cons p2 (.cons p60779 .nil)) (by decide +kernel)
private theorem p56160259 : Nat.Prime 56160259 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (121559, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p121559 .nil))))) (by decide +kernel)
private theorem row1872 : Covered 1872 1873 :=
  one (certified_pair (j:=1872) (d:=225) p56159809 p56160259 (by decide +kernel))
private theorem p129539 : Nat.Prime 129539 :=
  certified_prime (a:=2) (f:=[(2, 1), (239, 1), (271, 1)]) (.cons p2 (.cons p239 (.cons p271 .nil))) (by decide +kernel)
private theorem p56219927 : Nat.Prime 56219927 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (31, 1), (129539, 1)]) (.cons p2 (.cons p7 (.cons p31 (.cons p129539 .nil)))) (by decide +kernel)
private theorem p39929 : Nat.Prime 39929 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (23, 1), (31, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p31 .nil)))) (by decide +kernel)
private theorem p1277729 : Nat.Prime 1277729 :=
  certified_prime (a:=3) (f:=[(2, 5), (39929, 1)]) (.cons p2 (.cons p39929 .nil)) (by decide +kernel)
private theorem p56220077 : Nat.Prime 56220077 :=
  certified_prime (a:=3) (f:=[(2, 2), (11, 1), (1277729, 1)]) (.cons p2 (.cons p11 (.cons p1277729 .nil))) (by decide +kernel)
private theorem row1873 : Covered 1873 1874 :=
  one (certified_pair (j:=1873) (d:=75) p56219927 p56220077 (by decide +kernel))
private theorem p20201 : Nat.Prime 20201 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 2), (101, 1)]) (.cons p2 (.cons p5 (.cons p101 .nil))) (by decide +kernel)
private theorem p56279987 : Nat.Prime 56279987 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (199, 1), (20201, 1)]) (.cons p2 (.cons p7 (.cons p199 (.cons p20201 .nil)))) (by decide +kernel)
private theorem p1879 : Nat.Prime 1879 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (313, 1)]) (.cons p2 (.cons p3 (.cons p313 .nil))) (by decide +kernel)
private theorem p270577 : Nat.Prime 270577 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 2), (1879, 1)]) (.cons p2 (.cons p3 (.cons p1879 .nil))) (by decide +kernel)
private theorem p56280017 : Nat.Prime 56280017 :=
  certified_prime (a:=3) (f:=[(2, 4), (13, 1), (270577, 1)]) (.cons p2 (.cons p13 (.cons p270577 .nil))) (by decide +kernel)
private theorem row1874 : Covered 1874 1875 :=
  one (certified_pair (j:=1874) (d:=15) p56279987 p56280017 (by decide +kernel))
private theorem p56909 : Nat.Prime 56909 :=
  certified_prime (a:=2) (f:=[(2, 2), (41, 1), (347, 1)]) (.cons p2 (.cons p41 (.cons p347 .nil))) (by decide +kernel)
private theorem p56339911 : Nat.Prime 56339911 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (11, 1), (56909, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p56909 .nil))))) (by decide +kernel)
private theorem p7039 : Nat.Prime 7039 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (17, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p23 .nil)))) (by decide +kernel)
private theorem p56340157 : Nat.Prime 56340157 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (23, 1), (29, 1), (7039, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p29 (.cons p7039 .nil))))) (by decide +kernel)
private theorem row1875 : Covered 1875 1876 :=
  one (certified_pair (j:=1875) (d:=123) p56339911 p56340157 (by decide +kernel))
private theorem p8443 : Nat.Prime 8443 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p67 .nil)))) (by decide +kernel)
private theorem p84431 : Nat.Prime 84431 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (8443, 1)]) (.cons p2 (.cons p5 (.cons p8443 .nil))) (by decide +kernel)
private theorem p56399909 : Nat.Prime 56399909 :=
  certified_prime (a:=2) (f:=[(2, 2), (167, 1), (84431, 1)]) (.cons p2 (.cons p167 (.cons p84431 .nil))) (by decide +kernel)
private theorem p28200143 : Nat.Prime 28200143 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (31, 1), (37, 1), (647, 1)]) (.cons p2 (.cons p19 (.cons p31 (.cons p37 (.cons p647 .nil))))) (by decide +kernel)
private theorem p56400287 : Nat.Prime 56400287 :=
  certified_prime (a:=5) (f:=[(2, 1), (28200143, 1)]) (.cons p2 (.cons p28200143 .nil)) (by decide +kernel)
private theorem row1876 : Covered 1876 1877 :=
  one (certified_pair (j:=1876) (d:=189) p56399909 p56400287 (by decide +kernel))
private theorem p56460137 : Nat.Prime 56460137 :=
  certified_prime (a:=3) (f:=[(2, 3), (61, 1), (127, 1), (911, 1)]) (.cons p2 (.cons p61 (.cons p127 (.cons p911 .nil)))) (by decide +kernel)
private theorem p56460251 : Nat.Prime 56460251 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 3), (7, 2), (11, 1), (419, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p419 .nil))))) (by decide +kernel)
private theorem row1877 : Covered 1877 1878 :=
  one (certified_pair (j:=1877) (d:=57) p56460137 p56460251 (by decide +kernel))
private theorem p56520241 : Nat.Prime 56520241 :=
  certified_prime (a:=38) (f:=[(2, 4), (3, 1), (5, 1), (7, 1), (17, 1), (1979, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p17 (.cons p1979 .nil)))))) (by decide +kernel)
private theorem p3491 : Nat.Prime 3491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (349, 1)]) (.cons p2 (.cons p5 (.cons p349 .nil))) (by decide +kernel)
private theorem p6983 : Nat.Prime 6983 :=
  certified_prime (a:=5) (f:=[(2, 1), (3491, 1)]) (.cons p2 (.cons p3491 .nil)) (by decide +kernel)
private theorem p56520403 : Nat.Prime 56520403 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (19, 1), (71, 1), (6983, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p71 (.cons p6983 .nil))))) (by decide +kernel)
private theorem row1878 : Covered 1878 1879 :=
  one (certified_pair (j:=1878) (d:=81) p56520241 p56520403 (by decide +kernel))
private theorem p118369 : Nat.Prime 118369 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 3), (137, 1)]) (.cons p2 (.cons p3 (.cons p137 .nil))) (by decide +kernel)
private theorem p56580383 : Nat.Prime 56580383 :=
  certified_prime (a:=5) (f:=[(2, 1), (239, 1), (118369, 1)]) (.cons p2 (.cons p239 (.cons p118369 .nil))) (by decide +kernel)
private theorem p13037 : Nat.Prime 13037 :=
  certified_prime (a:=2) (f:=[(2, 2), (3259, 1)]) (.cons p2 (.cons p3259 .nil)) (by decide +kernel)
private theorem p56580581 : Nat.Prime 56580581 :=
  certified_prime (a:=10) (f:=[(2, 2), (5, 1), (7, 1), (31, 1), (13037, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p31 (.cons p13037 .nil))))) (by decide +kernel)
private theorem row1879 : Covered 1879 1880 :=
  one (certified_pair (j:=1879) (d:=99) p56580383 p56580581 (by decide +kernel))
private theorem p4327 : Nat.Prime 4327 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p103 .nil)))) (by decide +kernel)
private theorem p56640431 : Nat.Prime 56640431 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (7, 1), (11, 1), (17, 1), (4327, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p17 (.cons p4327 .nil)))))) (by decide +kernel)
private theorem p4133 : Nat.Prime 4133 :=
  certified_prime (a:=2) (f:=[(2, 2), (1033, 1)]) (.cons p2 (.cons p1033 .nil)) (by decide +kernel)
private theorem p24799 : Nat.Prime 24799 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (4133, 1)]) (.cons p2 (.cons p3 (.cons p4133 .nil))) (by decide +kernel)
private theorem p56640917 : Nat.Prime 56640917 :=
  certified_prime (a:=2) (f:=[(2, 2), (571, 1), (24799, 1)]) (.cons p2 (.cons p571 (.cons p24799 .nil))) (by decide +kernel)
private theorem row1880 : Covered 1880 1881 :=
  one (certified_pair (j:=1880) (d:=243) p56640431 p56640917 (by decide +kernel))
private theorem p6089 : Nat.Prime 6089 :=
  certified_prime (a:=3) (f:=[(2, 3), (761, 1)]) (.cons p2 (.cons p761 .nil)) (by decide +kernel)
private theorem p1181267 : Nat.Prime 1181267 :=
  certified_prime (a:=2) (f:=[(2, 1), (97, 1), (6089, 1)]) (.cons p2 (.cons p97 (.cons p6089 .nil))) (by decide +kernel)
private theorem p56700817 : Nat.Prime 56700817 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (1181267, 1)]) (.cons p2 (.cons p3 (.cons p1181267 .nil))) (by decide +kernel)
private theorem p1409 : Nat.Prime 1409 :=
  certified_prime (a:=3) (f:=[(2, 7), (11, 1)]) (.cons p2 (.cons p11 .nil)) (by decide +kernel)
private theorem p56700979 : Nat.Prime 56700979 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (19, 1), (353, 1), (1409, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p353 (.cons p1409 .nil))))) (by decide +kernel)
private theorem row1881 : Covered 1881 1882 :=
  one (certified_pair (j:=1881) (d:=81) p56700817 p56700979 (by decide +kernel))
private theorem p2027177 : Nat.Prime 2027177 :=
  certified_prime (a:=3) (f:=[(2, 3), (139, 1), (1823, 1)]) (.cons p2 (.cons p139 (.cons p1823 .nil))) (by decide +kernel)
private theorem p28380479 : Nat.Prime 28380479 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (2027177, 1)]) (.cons p2 (.cons p7 (.cons p2027177 .nil))) (by decide +kernel)
private theorem p56760959 : Nat.Prime 56760959 :=
  certified_prime (a:=13) (f:=[(2, 1), (28380479, 1)]) (.cons p2 (.cons p28380479 .nil)) (by decide +kernel)
private theorem p3307 : Nat.Prime 3307 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (19, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p29 .nil)))) (by decide +kernel)
private theorem p56761349 : Nat.Prime 56761349 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (613, 1), (3307, 1)]) (.cons p2 (.cons p7 (.cons p613 (.cons p3307 .nil)))) (by decide +kernel)
private theorem row1882 : Covered 1882 1883 :=
  one (certified_pair (j:=1882) (d:=195) p56760959 p56761349 (by decide +kernel))
private theorem p4139 : Nat.Prime 4139 :=
  certified_prime (a:=2) (f:=[(2, 1), (2069, 1)]) (.cons p2 (.cons p2069 .nil)) (by decide +kernel)
private theorem p49669 : Nat.Prime 49669 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (4139, 1)]) (.cons p2 (.cons p3 (.cons p4139 .nil))) (by decide +kernel)
private theorem p56821337 : Nat.Prime 56821337 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (13, 1), (49669, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p49669 .nil)))) (by decide +kernel)
private theorem p1235251 : Nat.Prime 1235251 :=
  certified_prime (a:=15) (f:=[(2, 1), (3, 4), (5, 3), (61, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p61 .nil)))) (by decide +kernel)
private theorem p56821547 : Nat.Prime 56821547 :=
  certified_prime (a:=5) (f:=[(2, 1), (23, 1), (1235251, 1)]) (.cons p2 (.cons p23 (.cons p1235251 .nil))) (by decide +kernel)
private theorem row1883 : Covered 1883 1884 :=
  one (certified_pair (j:=1883) (d:=105) p56821337 p56821547 (by decide +kernel))
private theorem p2370073 : Nat.Prime 2370073 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (17, 1), (37, 1), (157, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p37 (.cons p157 .nil))))) (by decide +kernel)
private theorem p56881753 : Nat.Prime 56881753 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (2370073, 1)]) (.cons p2 (.cons p3 (.cons p2370073 .nil))) (by decide +kernel)
private theorem p1777 : Nat.Prime 1777 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p37 .nil))) (by decide +kernel)
private theorem p56881771 : Nat.Prime 56881771 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (97, 1), (1777, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p97 (.cons p1777 .nil)))))) (by decide +kernel)
private theorem row1884 : Covered 1884 1885 :=
  one (certified_pair (j:=1884) (d:=9) p56881753 p56881771 (by decide +kernel))
private theorem p3541 : Nat.Prime 3541 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (5, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p59 .nil)))) (by decide +kernel)
private theorem p21247 : Nat.Prime 21247 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (3541, 1)]) (.cons p2 (.cons p3 (.cons p3541 .nil))) (by decide +kernel)
private theorem p56941961 : Nat.Prime 56941961 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (67, 1), (21247, 1)]) (.cons p2 (.cons p5 (.cons p67 (.cons p21247 .nil)))) (by decide +kernel)
private theorem p28471133 : Nat.Prime 28471133 :=
  certified_prime (a:=2) (f:=[(2, 2), (2647, 1), (2689, 1)]) (.cons p2 (.cons p2647 (.cons p2689 .nil))) (by decide +kernel)
private theorem p56942267 : Nat.Prime 56942267 :=
  certified_prime (a:=2) (f:=[(2, 1), (28471133, 1)]) (.cons p2 (.cons p28471133 .nil)) (by decide +kernel)
private theorem row1885 : Covered 1885 1886 :=
  one (certified_pair (j:=1885) (d:=153) p56941961 p56942267 (by decide +kernel))
private theorem p187507 : Nat.Prime 187507 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (11, 1), (947, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p947 .nil)))) (by decide +kernel)
private theorem p57002129 : Nat.Prime 57002129 :=
  certified_prime (a:=3) (f:=[(2, 4), (19, 1), (187507, 1)]) (.cons p2 (.cons p19 (.cons p187507 .nil))) (by decide +kernel)
private theorem p770309 : Nat.Prime 770309 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (11, 1), (41, 1), (61, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p41 (.cons p61 .nil))))) (by decide +kernel)
private theorem p57002867 : Nat.Prime 57002867 :=
  certified_prime (a:=2) (f:=[(2, 1), (37, 1), (770309, 1)]) (.cons p2 (.cons p37 (.cons p770309 .nil))) (by decide +kernel)
private theorem row1886 : Covered 1886 1887 :=
  one (certified_pair (j:=1886) (d:=369) p57002129 p57002867 (by decide +kernel))
private theorem p158507 : Nat.Prime 158507 :=
  certified_prime (a:=2) (f:=[(2, 1), (41, 1), (1933, 1)]) (.cons p2 (.cons p41 (.cons p1933 .nil))) (by decide +kernel)
private theorem p9510421 : Nat.Prime 9510421 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (158507, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p158507 .nil)))) (by decide +kernel)
private theorem p57062527 : Nat.Prime 57062527 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (9510421, 1)]) (.cons p2 (.cons p3 (.cons p9510421 .nil))) (by decide +kernel)
private theorem p57063301 : Nat.Prime 57063301 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (5, 2), (7, 1), (29, 1), (937, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p29 (.cons p937 .nil)))))) (by decide +kernel)
private theorem row1887 : Covered 1887 1888 :=
  one (certified_pair (j:=1887) (d:=387) p57062527 p57063301 (by decide +kernel))
private theorem p191689 : Nat.Prime 191689 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 1), (7, 2), (163, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p163 .nil)))) (by decide +kernel)
private theorem p57123323 : Nat.Prime 57123323 :=
  certified_prime (a:=2) (f:=[(2, 1), (149, 1), (191689, 1)]) (.cons p2 (.cons p149 (.cons p191689 .nil))) (by decide +kernel)
private theorem p57123401 : Nat.Prime 57123401 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 2), (17, 1), (53, 1), (317, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p53 (.cons p317 .nil))))) (by decide +kernel)
private theorem row1888 : Covered 1888 1889 :=
  one (certified_pair (j:=1888) (d:=39) p57123323 p57123401 (by decide +kernel))
private theorem p714797 : Nat.Prime 714797 :=
  certified_prime (a:=2) (f:=[(2, 2), (83, 1), (2153, 1)]) (.cons p2 (.cons p83 (.cons p2153 .nil))) (by decide +kernel)
private theorem p57183761 : Nat.Prime 57183761 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (714797, 1)]) (.cons p2 (.cons p5 (.cons p714797 .nil))) (by decide +kernel)
private theorem p2213 : Nat.Prime 2213 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (79, 1)]) (.cons p2 (.cons p7 (.cons p79 .nil))) (by decide +kernel)
private theorem p28591961 : Nat.Prime 28591961 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (17, 1), (19, 1), (2213, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p19 (.cons p2213 .nil))))) (by decide +kernel)
private theorem p57183923 : Nat.Prime 57183923 :=
  certified_prime (a:=2) (f:=[(2, 1), (28591961, 1)]) (.cons p2 (.cons p28591961 .nil)) (by decide +kernel)
private theorem row1889 : Covered 1889 1890 :=
  one (certified_pair (j:=1889) (d:=81) p57183761 p57183923 (by decide +kernel))
private theorem p57244267 : Nat.Prime 57244267 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (43, 1), (89, 1), (277, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p89 (.cons p277 .nil))))) (by decide +kernel)
private theorem p2551 : Nat.Prime 2551 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 2), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p57244441 : Nat.Prime 57244441 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 1), (11, 1), (17, 1), (2551, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p17 (.cons p2551 .nil)))))) (by decide +kernel)
private theorem row1890 : Covered 1890 1891 :=
  one (certified_pair (j:=1890) (d:=87) p57244267 p57244441 (by decide +kernel))
private theorem p57304829 : Nat.Prime 57304829 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (337, 1), (6073, 1)]) (.cons p2 (.cons p7 (.cons p337 (.cons p6073 .nil)))) (by decide +kernel)
private theorem p2239 : Nat.Prime 2239 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (373, 1)]) (.cons p2 (.cons p3 (.cons p373 .nil))) (by decide +kernel)
private theorem p57304967 : Nat.Prime 57304967 :=
  certified_prime (a:=5) (f:=[(2, 1), (67, 1), (191, 1), (2239, 1)]) (.cons p2 (.cons p67 (.cons p191 (.cons p2239 .nil)))) (by decide +kernel)
private theorem row1891 : Covered 1891 1892 :=
  one (certified_pair (j:=1891) (d:=69) p57304829 p57304967 (by decide +kernel))
private theorem p8297 : Nat.Prime 8297 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (61, 1)]) (.cons p2 (.cons p17 (.cons p61 .nil))) (by decide +kernel)
private theorem p57365459 : Nat.Prime 57365459 :=
  certified_prime (a:=2) (f:=[(2, 1), (3457, 1), (8297, 1)]) (.cons p2 (.cons p3457 (.cons p8297 .nil))) (by decide +kernel)
private theorem p10639 : Nat.Prime 10639 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (197, 1)]) (.cons p2 (.cons p3 (.cons p197 .nil))) (by decide +kernel)
private theorem p57365489 : Nat.Prime 57365489 :=
  certified_prime (a:=3) (f:=[(2, 4), (337, 1), (10639, 1)]) (.cons p2 (.cons p337 (.cons p10639 .nil))) (by decide +kernel)
private theorem row1892 : Covered 1892 1893 :=
  one (certified_pair (j:=1892) (d:=15) p57365459 p57365489 (by decide +kernel))
private theorem p57425761 : Nat.Prime 57425761 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 5), (5, 1), (7, 1), (211, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p211 .nil))))) (by decide +kernel)
private theorem p18127 : Nat.Prime 18127 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (19, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p53 .nil)))) (by decide +kernel)
private theorem p870097 : Nat.Prime 870097 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (18127, 1)]) (.cons p2 (.cons p3 (.cons p18127 .nil))) (by decide +kernel)
private theorem p57426403 : Nat.Prime 57426403 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (870097, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p870097 .nil)))) (by decide +kernel)
private theorem row1893 : Covered 1893 1894 :=
  one (certified_pair (j:=1893) (d:=321) p57425761 p57426403 (by decide +kernel))
private theorem p28743233 : Nat.Prime 28743233 :=
  certified_prime (a:=3) (f:=[(2, 6), (7, 1), (83, 1), (773, 1)]) (.cons p2 (.cons p7 (.cons p83 (.cons p773 .nil)))) (by decide +kernel)
private theorem p57486467 : Nat.Prime 57486467 :=
  certified_prime (a:=2) (f:=[(2, 1), (28743233, 1)]) (.cons p2 (.cons p28743233 .nil)) (by decide +kernel)
private theorem p2339 : Nat.Prime 2339 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (167, 1)]) (.cons p2 (.cons p7 (.cons p167 .nil))) (by decide +kernel)
private theorem p18713 : Nat.Prime 18713 :=
  certified_prime (a:=3) (f:=[(2, 3), (2339, 1)]) (.cons p2 (.cons p2339 .nil)) (by decide +kernel)
private theorem p112279 : Nat.Prime 112279 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (18713, 1)]) (.cons p2 (.cons p3 (.cons p18713 .nil))) (by decide +kernel)
private theorem p449117 : Nat.Prime 449117 :=
  certified_prime (a:=2) (f:=[(2, 2), (112279, 1)]) (.cons p2 (.cons p112279 .nil)) (by decide +kernel)
private theorem p57486977 : Nat.Prime 57486977 :=
  certified_prime (a:=3) (f:=[(2, 7), (449117, 1)]) (.cons p2 (.cons p449117 .nil)) (by decide +kernel)
private theorem row1894 : Covered 1894 1895 :=
  one (certified_pair (j:=1894) (d:=255) p57486467 p57486977 (by decide +kernel))
private theorem p1307 : Nat.Prime 1307 :=
  certified_prime (a:=2) (f:=[(2, 1), (653, 1)]) (.cons p2 (.cons p653 .nil)) (by decide +kernel)
private theorem p57547211 : Nat.Prime 57547211 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (7, 1), (17, 1), (37, 1), (1307, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 (.cons p37 (.cons p1307 .nil)))))) (by decide +kernel)
private theorem p13807 : Nat.Prime 13807 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (13, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p59 .nil)))) (by decide +kernel)
private theorem p57547577 : Nat.Prime 57547577 :=
  certified_prime (a:=3) (f:=[(2, 3), (521, 1), (13807, 1)]) (.cons p2 (.cons p521 (.cons p13807 .nil))) (by decide +kernel)
private theorem row1895 : Covered 1895 1896 :=
  one (certified_pair (j:=1895) (d:=183) p57547211 p57547577 (by decide +kernel))
private theorem p3209 : Nat.Prime 3209 :=
  certified_prime (a:=3) (f:=[(2, 3), (401, 1)]) (.cons p2 (.cons p401 .nil)) (by decide +kernel)
private theorem p57607969 : Nat.Prime 57607969 :=
  certified_prime (a:=35) (f:=[(2, 5), (3, 1), (11, 1), (17, 1), (3209, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 (.cons p3209 .nil))))) (by decide +kernel)
private theorem p57608227 : Nat.Prime 57608227 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (13, 1), (137, 1), (599, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p137 (.cons p599 .nil))))) (by decide +kernel)
private theorem row1896 : Covered 1896 1897 :=
  one (certified_pair (j:=1896) (d:=129) p57607969 p57608227 (by decide +kernel))
private theorem p1373 : Nat.Prime 1373 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 3)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p21001 : Nat.Prime 21001 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (5, 3), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p57668747 : Nat.Prime 57668747 :=
  certified_prime (a:=2) (f:=[(2, 1), (1373, 1), (21001, 1)]) (.cons p2 (.cons p1373 (.cons p21001 .nil))) (by decide +kernel)
private theorem p240287 : Nat.Prime 240287 :=
  certified_prime (a:=5) (f:=[(2, 1), (317, 1), (379, 1)]) (.cons p2 (.cons p317 (.cons p379 .nil))) (by decide +kernel)
private theorem p1441723 : Nat.Prime 1441723 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (240287, 1)]) (.cons p2 (.cons p3 (.cons p240287 .nil))) (by decide +kernel)
private theorem p57668921 : Nat.Prime 57668921 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (1441723, 1)]) (.cons p2 (.cons p5 (.cons p1441723 .nil))) (by decide +kernel)
private theorem row1897 : Covered 1897 1898 :=
  one (certified_pair (j:=1897) (d:=87) p57668747 p57668921 (by decide +kernel))
private theorem p821 : Nat.Prime 821 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (41, 1)]) (.cons p2 (.cons p5 (.cons p41 .nil))) (by decide +kernel)
private theorem p17579 : Nat.Prime 17579 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (17, 1), (47, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p47 .nil)))) (by decide +kernel)
private theorem p57729437 : Nat.Prime 57729437 :=
  certified_prime (a:=2) (f:=[(2, 2), (821, 1), (17579, 1)]) (.cons p2 (.cons p821 (.cons p17579 .nil))) (by decide +kernel)
private theorem p3049 : Nat.Prime 3049 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (127, 1)]) (.cons p2 (.cons p3 (.cons p127 .nil))) (by decide +kernel)
private theorem p4733 : Nat.Prime 4733 :=
  certified_prime (a:=5) (f:=[(2, 2), (7, 1), (13, 2)]) (.cons p2 (.cons p7 (.cons p13 .nil))) (by decide +kernel)
private theorem p9467 : Nat.Prime 9467 :=
  certified_prime (a:=2) (f:=[(2, 1), (4733, 1)]) (.cons p2 (.cons p4733 .nil)) (by decide +kernel)
private theorem p57729767 : Nat.Prime 57729767 :=
  certified_prime (a:=5) (f:=[(2, 1), (3049, 1), (9467, 1)]) (.cons p2 (.cons p3049 (.cons p9467 .nil))) (by decide +kernel)
private theorem row1898 : Covered 1898 1899 :=
  one (certified_pair (j:=1898) (d:=165) p57729437 p57729767 (by decide +kernel))
private theorem p9173 : Nat.Prime 9173 :=
  certified_prime (a:=2) (f:=[(2, 2), (2293, 1)]) (.cons p2 (.cons p2293 .nil)) (by decide +kernel)
private theorem p1375951 : Nat.Prime 1375951 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (9173, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p9173 .nil)))) (by decide +kernel)
private theorem p57789943 : Nat.Prime 57789943 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (1375951, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1375951 .nil)))) (by decide +kernel)
private theorem p5351 : Nat.Prime 5351 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 2), (107, 1)]) (.cons p2 (.cons p5 (.cons p107 .nil))) (by decide +kernel)
private theorem p963181 : Nat.Prime 963181 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 2), (5, 1), (5351, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p5351 .nil)))) (by decide +kernel)
private theorem p57790861 : Nat.Prime 57790861 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (963181, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p963181 .nil)))) (by decide +kernel)
private theorem row1899 : Covered 1899 1900 :=
  one (certified_pair (j:=1899) (d:=459) p57789943 p57790861 (by decide +kernel))
private theorem p57851069 : Nat.Prime 57851069 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 2), (17, 1), (79, 1), (89, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p79 (.cons p89 .nil))))) (by decide +kernel)
private theorem p57851399 : Nat.Prime 57851399 :=
  certified_prime (a:=7) (f:=[(2, 1), (11, 1), (433, 1), (6073, 1)]) (.cons p2 (.cons p11 (.cons p433 (.cons p6073 .nil)))) (by decide +kernel)
private theorem row1900 : Covered 1900 1901 :=
  one (certified_pair (j:=1900) (d:=165) p57851069 p57851399 (by decide +kernel))
private theorem p57911933 : Nat.Prime 57911933 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (311, 1), (3581, 1)]) (.cons p2 (.cons p13 (.cons p311 (.cons p3581 .nil)))) (by decide +kernel)
private theorem p28956131 : Nat.Prime 28956131 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (167, 1), (2477, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p167 (.cons p2477 .nil))))) (by decide +kernel)
private theorem p57912263 : Nat.Prime 57912263 :=
  certified_prime (a:=5) (f:=[(2, 1), (28956131, 1)]) (.cons p2 (.cons p28956131 .nil)) (by decide +kernel)
private theorem row1901 : Covered 1901 1902 :=
  one (certified_pair (j:=1901) (d:=165) p57911933 p57912263 (by decide +kernel))
private theorem p57972727 : Nat.Prime 57972727 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (7, 1), (103, 1), (1489, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p103 (.cons p1489 .nil))))) (by decide +kernel)
private theorem p48311 : Nat.Prime 48311 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (4831, 1)]) (.cons p2 (.cons p5 (.cons p4831 .nil))) (by decide +kernel)
private theorem p966221 : Nat.Prime 966221 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (48311, 1)]) (.cons p2 (.cons p5 (.cons p48311 .nil))) (by decide +kernel)
private theorem p57973261 : Nat.Prime 57973261 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (966221, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p966221 .nil)))) (by decide +kernel)
private theorem row1902 : Covered 1902 1903 :=
  one (certified_pair (j:=1902) (d:=267) p57972727 p57973261 (by decide +kernel))
private theorem p58033823 : Nat.Prime 58033823 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (11, 1), (191, 1), (1973, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p191 (.cons p1973 .nil))))) (by decide +kernel)
private theorem p23981 : Nat.Prime 23981 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (11, 1), (109, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p109 .nil)))) (by decide +kernel)
private theorem p58034021 : Nat.Prime 58034021 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (11, 2), (23981, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p23981 .nil)))) (by decide +kernel)
private theorem row1903 : Covered 1903 1904 :=
  one (certified_pair (j:=1903) (d:=99) p58033823 p58034021 (by decide +kernel))
private theorem p28703 : Nat.Prime 28703 :=
  certified_prime (a:=5) (f:=[(2, 1), (113, 1), (127, 1)]) (.cons p2 (.cons p113 (.cons p127 .nil))) (by decide +kernel)
private theorem p58094873 : Nat.Prime 58094873 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (23, 1), (28703, 1)]) (.cons p2 (.cons p11 (.cons p23 (.cons p28703 .nil)))) (by decide +kernel)
private theorem p2237 : Nat.Prime 2237 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (43, 1)]) (.cons p2 (.cons p13 (.cons p43 .nil))) (by decide +kernel)
private theorem p58094891 : Nat.Prime 58094891 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 2), (53, 1), (2237, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p53 (.cons p2237 .nil))))) (by decide +kernel)
private theorem row1904 : Covered 1904 1905 :=
  one (certified_pair (j:=1904) (d:=9) p58094873 p58094891 (by decide +kernel))
private theorem p1609 : Nat.Prime 1609 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p67 .nil))) (by decide +kernel)
private theorem p58155697 : Nat.Prime 58155697 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (251, 1), (1609, 1)]) (.cons p2 (.cons p3 (.cons p251 (.cons p1609 .nil)))) (by decide +kernel)
private theorem p17623 : Nat.Prime 17623 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (11, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p89 .nil)))) (by decide +kernel)
private theorem p387707 : Nat.Prime 387707 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (17623, 1)]) (.cons p2 (.cons p11 (.cons p17623 .nil))) (by decide +kernel)
private theorem p58156051 : Nat.Prime 58156051 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 2), (387707, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p387707 .nil)))) (by decide +kernel)
private theorem row1905 : Covered 1905 1906 :=
  one (certified_pair (j:=1905) (d:=177) p58155697 p58156051 (by decide +kernel))
private theorem p46723 : Nat.Prime 46723 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (599, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p599 .nil)))) (by decide +kernel)
private theorem p58216859 : Nat.Prime 58216859 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (89, 1), (46723, 1)]) (.cons p2 (.cons p7 (.cons p89 (.cons p46723 .nil)))) (by decide +kernel)
private theorem p119297 : Nat.Prime 119297 :=
  certified_prime (a:=3) (f:=[(2, 9), (233, 1)]) (.cons p2 (.cons p233 .nil)) (by decide +kernel)
private theorem p58216937 : Nat.Prime 58216937 :=
  certified_prime (a:=3) (f:=[(2, 3), (61, 1), (119297, 1)]) (.cons p2 (.cons p61 (.cons p119297 .nil))) (by decide +kernel)
private theorem row1906 : Covered 1906 1907 :=
  one (certified_pair (j:=1906) (d:=39) p58216859 p58216937 (by decide +kernel))
private theorem p11903 : Nat.Prime 11903 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (541, 1)]) (.cons p2 (.cons p11 (.cons p541 .nil))) (by decide +kernel)
private theorem p71419 : Nat.Prime 71419 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11903, 1)]) (.cons p2 (.cons p3 (.cons p11903 .nil))) (by decide +kernel)
private theorem p1714057 : Nat.Prime 1714057 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (71419, 1)]) (.cons p2 (.cons p3 (.cons p71419 .nil))) (by decide +kernel)
private theorem p58277939 : Nat.Prime 58277939 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (1714057, 1)]) (.cons p2 (.cons p17 (.cons p1714057 .nil))) (by decide +kernel)
private theorem p520339 : Nat.Prime 520339 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (13, 1), (953, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p953 .nil))))) (by decide +kernel)
private theorem p58277969 : Nat.Prime 58277969 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (520339, 1)]) (.cons p2 (.cons p7 (.cons p520339 .nil))) (by decide +kernel)
private theorem row1907 : Covered 1907 1908 :=
  one (certified_pair (j:=1907) (d:=15) p58277939 p58277969 (by decide +kernel))
private theorem p648211 : Nat.Prime 648211 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (17, 1), (31, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p31 (.cons p41 .nil)))))) (by decide +kernel)
private theorem p58338991 : Nat.Prime 58338991 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (648211, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p648211 .nil)))) (by decide +kernel)
private theorem p694513 : Nat.Prime 694513 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (7, 1), (13, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p53 .nil))))) (by decide +kernel)
private theorem p58339093 : Nat.Prime 58339093 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (694513, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p694513 .nil)))) (by decide +kernel)
private theorem row1908 : Covered 1908 1909 :=
  one (certified_pair (j:=1908) (d:=51) p58338991 p58339093 (by decide +kernel))
private theorem p58400141 : Nat.Prime 58400141 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (1559, 1), (1873, 1)]) (.cons p2 (.cons p5 (.cons p1559 (.cons p1873 .nil)))) (by decide +kernel)
private theorem p163129 : Nat.Prime 163129 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (7, 1), (971, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p971 .nil)))) (by decide +kernel)
private theorem p58400183 : Nat.Prime 58400183 :=
  certified_prime (a:=5) (f:=[(2, 1), (179, 1), (163129, 1)]) (.cons p2 (.cons p179 (.cons p163129 .nil))) (by decide +kernel)
private theorem row1909 : Covered 1909 1910 :=
  one (certified_pair (j:=1909) (d:=21) p58400141 p58400183 (by decide +kernel))
private theorem p733 : Nat.Prime 733 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p61 .nil))) (by decide +kernel)
private theorem p58461149 : Nat.Prime 58461149 :=
  certified_prime (a:=2) (f:=[(2, 2), (127, 1), (157, 1), (733, 1)]) (.cons p2 (.cons p127 (.cons p157 (.cons p733 .nil)))) (by decide +kernel)
private theorem p2083 : Nat.Prime 2083 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (347, 1)]) (.cons p2 (.cons p3 (.cons p347 .nil))) (by decide +kernel)
private theorem p14033 : Nat.Prime 14033 :=
  certified_prime (a:=3) (f:=[(2, 4), (877, 1)]) (.cons p2 (.cons p877 .nil)) (by decide +kernel)
private theorem p58461479 : Nat.Prime 58461479 :=
  certified_prime (a:=13) (f:=[(2, 1), (2083, 1), (14033, 1)]) (.cons p2 (.cons p2083 (.cons p14033 .nil))) (by decide +kernel)
private theorem row1910 : Covered 1910 1911 :=
  one (certified_pair (j:=1910) (d:=165) p58461149 p58461479 (by decide +kernel))
private theorem p9433 : Nat.Prime 9433 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (131, 1)]) (.cons p2 (.cons p3 (.cons p131 .nil))) (by decide +kernel)
private theorem p58522333 : Nat.Prime 58522333 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (47, 1), (9433, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p47 (.cons p9433 .nil))))) (by decide +kernel)
private theorem p58522663 : Nat.Prime 58522663 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 6), (11, 1), (41, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p41 (.cons p89 .nil))))) (by decide +kernel)
private theorem row1911 : Covered 1911 1912 :=
  one (certified_pair (j:=1911) (d:=165) p58522333 p58522663 (by decide +kernel))
private theorem p27791 : Nat.Prime 27791 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (397, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p397 .nil)))) (by decide +kernel)
private theorem p58583429 : Nat.Prime 58583429 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (31, 1), (27791, 1)]) (.cons p2 (.cons p17 (.cons p31 (.cons p27791 .nil)))) (by decide +kernel)
private theorem p58583999 : Nat.Prime 58583999 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 1), (41, 1), (107, 1), (607, 1)]) (.cons p2 (.cons p11 (.cons p41 (.cons p107 (.cons p607 .nil))))) (by decide +kernel)
private theorem row1912 : Covered 1912 1913 :=
  one (certified_pair (j:=1912) (d:=285) p58583429 p58583999 (by decide +kernel))
private theorem p58644347 : Nat.Prime 58644347 :=
  certified_prime (a:=2) (f:=[(2, 1), (43, 1), (107, 1), (6373, 1)]) (.cons p2 (.cons p43 (.cons p107 (.cons p6373 .nil)))) (by decide +kernel)
private theorem p666427 : Nat.Prime 666427 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (109, 1), (1019, 1)]) (.cons p2 (.cons p3 (.cons p109 (.cons p1019 .nil)))) (by decide +kernel)
private theorem p58645577 : Nat.Prime 58645577 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (666427, 1)]) (.cons p2 (.cons p11 (.cons p666427 .nil))) (by decide +kernel)
private theorem row1913 : Covered 1913 1914 :=
  one (certified_pair (j:=1913) (d:=615) p58644347 p58645577 (by decide +kernel))
private theorem p14431 : Nat.Prime 14431 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p37 .nil))))) (by decide +kernel)
private theorem p86587 : Nat.Prime 86587 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (14431, 1)]) (.cons p2 (.cons p3 (.cons p14431 .nil))) (by decide +kernel)
private theorem p58705987 : Nat.Prime 58705987 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (113, 1), (86587, 1)]) (.cons p2 (.cons p3 (.cons p113 (.cons p86587 .nil)))) (by decide +kernel)
private theorem p101921 : Nat.Prime 101921 :=
  certified_prime (a:=11) (f:=[(2, 5), (5, 1), (7, 2), (13, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p58706497 : Nat.Prime 58706497 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 2), (101921, 1)]) (.cons p2 (.cons p3 (.cons p101921 .nil))) (by decide +kernel)
private theorem row1914 : Covered 1914 1915 :=
  one (certified_pair (j:=1914) (d:=255) p58705987 p58706497 (by decide +kernel))
private theorem p73459 : Nat.Prime 73459 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (11, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p53 .nil))))) (by decide +kernel)
private theorem p2938361 : Nat.Prime 2938361 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (73459, 1)]) (.cons p2 (.cons p5 (.cons p73459 .nil))) (by decide +kernel)
private theorem p58767221 : Nat.Prime 58767221 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (2938361, 1)]) (.cons p2 (.cons p5 (.cons p2938361 .nil))) (by decide +kernel)
private theorem p285281 : Nat.Prime 285281 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (1783, 1)]) (.cons p2 (.cons p5 (.cons p1783 .nil))) (by decide +kernel)
private theorem p58767887 : Nat.Prime 58767887 :=
  certified_prime (a:=5) (f:=[(2, 1), (103, 1), (285281, 1)]) (.cons p2 (.cons p103 (.cons p285281 .nil))) (by decide +kernel)
private theorem row1915 : Covered 1915 1916 :=
  one (certified_pair (j:=1915) (d:=333) p58767221 p58767887 (by decide +kernel))
private theorem p4099 : Nat.Prime 4099 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (683, 1)]) (.cons p2 (.cons p3 (.cons p683 .nil))) (by decide +kernel)
private theorem p2451203 : Nat.Prime 2451203 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (23, 1), (4099, 1)]) (.cons p2 (.cons p13 (.cons p23 (.cons p4099 .nil)))) (by decide +kernel)
private theorem p14707219 : Nat.Prime 14707219 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (2451203, 1)]) (.cons p2 (.cons p3 (.cons p2451203 .nil))) (by decide +kernel)
private theorem p58828877 : Nat.Prime 58828877 :=
  certified_prime (a:=2) (f:=[(2, 2), (14707219, 1)]) (.cons p2 (.cons p14707219 .nil)) (by decide +kernel)
private theorem p3011 : Nat.Prime 3011 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p43 .nil)))) (by decide +kernel)
private theorem p58828919 : Nat.Prime 58828919 :=
  certified_prime (a:=7) (f:=[(2, 1), (3011, 1), (9769, 1)]) (.cons p2 (.cons p3011 (.cons p9769 .nil))) (by decide +kernel)
private theorem row1916 : Covered 1916 1917 :=
  one (certified_pair (j:=1916) (d:=21) p58828877 p58828919 (by decide +kernel))
private theorem p1123 : Nat.Prime 1123 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 .nil)))) (by decide +kernel)
private theorem p58890121 : Nat.Prime 58890121 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (19, 1), (23, 1), (1123, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p23 (.cons p1123 .nil)))))) (by decide +kernel)
private theorem p1579 : Nat.Prime 1579 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (263, 1)]) (.cons p2 (.cons p3 (.cons p263 .nil))) (by decide +kernel)
private theorem p1402153 : Nat.Prime 1402153 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (37, 1), (1579, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p1579 .nil)))) (by decide +kernel)
private theorem p58890427 : Nat.Prime 58890427 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (1402153, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1402153 .nil)))) (by decide +kernel)
private theorem row1917 : Covered 1917 1918 :=
  one (certified_pair (j:=1917) (d:=153) p58890121 p58890427 (by decide +kernel))
private theorem p2267 : Nat.Prime 2267 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (103, 1)]) (.cons p2 (.cons p11 (.cons p103 .nil))) (by decide +kernel)
private theorem p149623 : Nat.Prime 149623 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (2267, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p2267 .nil)))) (by decide +kernel)
private theorem p58951463 : Nat.Prime 58951463 :=
  certified_prime (a:=5) (f:=[(2, 1), (197, 1), (149623, 1)]) (.cons p2 (.cons p197 (.cons p149623 .nil))) (by decide +kernel)
private theorem p58951901 : Nat.Prime 58951901 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 2), (7, 2), (53, 1), (227, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p53 (.cons p227 .nil))))) (by decide +kernel)
private theorem row1918 : Covered 1918 1919 :=
  one (certified_pair (j:=1918) (d:=219) p58951463 p58951901 (by decide +kernel))
private theorem p1361 : Nat.Prime 1361 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p17 .nil))) (by decide +kernel)
private theorem p737663 : Nat.Prime 737663 :=
  certified_prime (a:=5) (f:=[(2, 1), (271, 1), (1361, 1)]) (.cons p2 (.cons p271 (.cons p1361 .nil))) (by decide +kernel)
private theorem p59013041 : Nat.Prime 59013041 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (737663, 1)]) (.cons p2 (.cons p5 (.cons p737663 .nil))) (by decide +kernel)
private theorem p53551 : Nat.Prime 53551 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 2), (7, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p17 .nil))))) (by decide +kernel)
private theorem p59013203 : Nat.Prime 59013203 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (29, 1), (53551, 1)]) (.cons p2 (.cons p19 (.cons p29 (.cons p53551 .nil)))) (by decide +kernel)
private theorem row1919 : Covered 1919 1920 :=
  one (certified_pair (j:=1919) (d:=81) p59013041 p59013203 (by decide +kernel))
private theorem p703267 : Nat.Prime 703267 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (19, 1), (31, 1), (199, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p31 (.cons p199 .nil))))) (by decide +kernel)
private theorem p59074429 : Nat.Prime 59074429 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (703267, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p703267 .nil)))) (by decide +kernel)
private theorem p121553 : Nat.Prime 121553 :=
  certified_prime (a:=3) (f:=[(2, 4), (71, 1), (107, 1)]) (.cons p2 (.cons p71 (.cons p107 .nil))) (by decide +kernel)
private theorem p59074759 : Nat.Prime 59074759 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 5), (121553, 1)]) (.cons p2 (.cons p3 (.cons p121553 .nil))) (by decide +kernel)
private theorem row1920 : Covered 1920 1921 :=
  one (certified_pair (j:=1920) (d:=165) p59074429 p59074759 (by decide +kernel))
private theorem p144941 : Nat.Prime 144941 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7247, 1)]) (.cons p2 (.cons p5 (.cons p7247 .nil))) (by decide +kernel)
private theorem p14783983 : Nat.Prime 14783983 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (144941, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p144941 .nil)))) (by decide +kernel)
private theorem p59135933 : Nat.Prime 59135933 :=
  certified_prime (a:=2) (f:=[(2, 2), (14783983, 1)]) (.cons p2 (.cons p14783983 .nil)) (by decide +kernel)
private theorem p3119 : Nat.Prime 3119 :=
  certified_prime (a:=7) (f:=[(2, 1), (1559, 1)]) (.cons p2 (.cons p1559 .nil)) (by decide +kernel)
private theorem p2956813 : Nat.Prime 2956813 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (79, 1), (3119, 1)]) (.cons p2 (.cons p3 (.cons p79 (.cons p3119 .nil)))) (by decide +kernel)
private theorem p29568131 : Nat.Prime 29568131 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (2956813, 1)]) (.cons p2 (.cons p5 (.cons p2956813 .nil))) (by decide +kernel)
private theorem p59136263 : Nat.Prime 59136263 :=
  certified_prime (a:=5) (f:=[(2, 1), (29568131, 1)]) (.cons p2 (.cons p29568131 .nil)) (by decide +kernel)
private theorem row1921 : Covered 1921 1922 :=
  one (certified_pair (j:=1921) (d:=165) p59135933 p59136263 (by decide +kernel))
private theorem p1063 : Nat.Prime 1063 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (59, 1)]) (.cons p2 (.cons p3 (.cons p59 .nil))) (by decide +kernel)
private theorem p6379 : Nat.Prime 6379 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1063, 1)]) (.cons p2 (.cons p3 (.cons p1063 .nil))) (by decide +kernel)
private theorem p369983 : Nat.Prime 369983 :=
  certified_prime (a:=5) (f:=[(2, 1), (29, 1), (6379, 1)]) (.cons p2 (.cons p29 (.cons p6379 .nil))) (by decide +kernel)
private theorem p739967 : Nat.Prime 739967 :=
  certified_prime (a:=5) (f:=[(2, 1), (369983, 1)]) (.cons p2 (.cons p369983 .nil)) (by decide +kernel)
private theorem p59197361 : Nat.Prime 59197361 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (739967, 1)]) (.cons p2 (.cons p5 (.cons p739967 .nil))) (by decide +kernel)
private theorem p2621 : Nat.Prime 2621 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (131, 1)]) (.cons p2 (.cons p5 (.cons p131 .nil))) (by decide +kernel)
private theorem p59197907 : Nat.Prime 59197907 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (491, 1), (2621, 1)]) (.cons p2 (.cons p23 (.cons p491 (.cons p2621 .nil)))) (by decide +kernel)
private theorem row1922 : Covered 1922 1923 :=
  one (certified_pair (j:=1922) (d:=273) p59197361 p59197907 (by decide +kernel))
private theorem p59259007 : Nat.Prime 59259007 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (29, 1), (79, 1), (479, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p79 (.cons p479 .nil))))) (by decide +kernel)
private theorem p59259397 : Nat.Prime 59259397 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (397, 1), (1777, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p397 (.cons p1777 .nil))))) (by decide +kernel)
private theorem row1923 : Covered 1923 1924 :=
  one (certified_pair (j:=1923) (d:=195) p59259007 p59259397 (by decide +kernel))
private theorem p166631 : Nat.Prime 166631 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (19, 1), (877, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p877 .nil)))) (by decide +kernel)
private theorem p59320637 : Nat.Prime 59320637 :=
  certified_prime (a:=2) (f:=[(2, 2), (89, 1), (166631, 1)]) (.cons p2 (.cons p89 (.cons p166631 .nil))) (by decide +kernel)
private theorem p8969 : Nat.Prime 8969 :=
  certified_prime (a:=3) (f:=[(2, 3), (19, 1), (59, 1)]) (.cons p2 (.cons p19 (.cons p59 .nil))) (by decide +kernel)
private theorem p59320967 : Nat.Prime 59320967 :=
  certified_prime (a:=5) (f:=[(2, 1), (3307, 1), (8969, 1)]) (.cons p2 (.cons p3307 (.cons p8969 .nil))) (by decide +kernel)
private theorem row1924 : Covered 1924 1925 :=
  one (certified_pair (j:=1924) (d:=165) p59320637 p59320967 (by decide +kernel))
private theorem p10499 : Nat.Prime 10499 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (181, 1)]) (.cons p2 (.cons p29 (.cons p181 .nil))) (by decide +kernel)
private theorem p4241597 : Nat.Prime 4241597 :=
  certified_prime (a:=2) (f:=[(2, 2), (101, 1), (10499, 1)]) (.cons p2 (.cons p101 (.cons p10499 .nil))) (by decide +kernel)
private theorem p59382359 : Nat.Prime 59382359 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (4241597, 1)]) (.cons p2 (.cons p7 (.cons p4241597 .nil))) (by decide +kernel)
private theorem p11953 : Nat.Prime 11953 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (83, 1)]) (.cons p2 (.cons p3 (.cons p83 .nil))) (by decide +kernel)
private theorem p14845627 : Nat.Prime 14845627 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (23, 1), (11953, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p11953 .nil)))) (by decide +kernel)
private theorem p59382509 : Nat.Prime 59382509 :=
  certified_prime (a:=2) (f:=[(2, 2), (14845627, 1)]) (.cons p2 (.cons p14845627 .nil)) (by decide +kernel)
private theorem row1925 : Covered 1925 1926 :=
  one (certified_pair (j:=1925) (d:=75) p59382359 p59382509 (by decide +kernel))
private theorem p319591 : Nat.Prime 319591 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (53, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p53 (.cons p67 .nil))))) (by decide +kernel)
private theorem p59443927 : Nat.Prime 59443927 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (31, 1), (319591, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p319591 .nil)))) (by decide +kernel)
private theorem p4591 : Nat.Prime 4591 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 3), (5, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p59444269 : Nat.Prime 59444269 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (13, 1), (83, 1), (4591, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p83 (.cons p4591 .nil))))) (by decide +kernel)
private theorem row1926 : Covered 1926 1927 :=
  one (certified_pair (j:=1926) (d:=171) p59443927 p59444269 (by decide +kernel))
private theorem p163477 : Nat.Prime 163477 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (19, 1), (239, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p239 .nil)))) (by decide +kernel)
private theorem p59505629 : Nat.Prime 59505629 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (13, 1), (163477, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p163477 .nil)))) (by decide +kernel)
private theorem p35977 : Nat.Prime 35977 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (1499, 1)]) (.cons p2 (.cons p3 (.cons p1499 .nil))) (by decide +kernel)
private theorem p59505959 : Nat.Prime 59505959 :=
  certified_prime (a:=7) (f:=[(2, 1), (827, 1), (35977, 1)]) (.cons p2 (.cons p827 (.cons p35977 .nil))) (by decide +kernel)
private theorem row1927 : Covered 1927 1928 :=
  one (certified_pair (j:=1927) (d:=165) p59505629 p59505959 (by decide +kernel))
private theorem p59567411 : Nat.Prime 59567411 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (37, 1), (109, 1), (211, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p37 (.cons p109 (.cons p211 .nil)))))) (by decide +kernel)
private theorem p100621 : Nat.Prime 100621 :=
  certified_prime (a:=18) (f:=[(2, 2), (3, 2), (5, 1), (13, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p43 .nil))))) (by decide +kernel)
private theorem p59567633 : Nat.Prime 59567633 :=
  certified_prime (a:=3) (f:=[(2, 4), (37, 1), (100621, 1)]) (.cons p2 (.cons p37 (.cons p100621 .nil))) (by decide +kernel)
private theorem row1928 : Covered 1928 1929 :=
  one (certified_pair (j:=1928) (d:=111) p59567411 p59567633 (by decide +kernel))
private theorem p59629231 : Nat.Prime 59629231 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (5, 1), (269, 1), (821, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p269 (.cons p821 .nil))))) (by decide +kernel)
private theorem p5107 : Nat.Prime 5107 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p37 .nil)))) (by decide +kernel)
private theorem p59629333 : Nat.Prime 59629333 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (139, 1), (5107, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p139 (.cons p5107 .nil))))) (by decide +kernel)
private theorem row1929 : Covered 1929 1930 :=
  one (certified_pair (j:=1929) (d:=51) p59629231 p59629333 (by decide +kernel))
private theorem p59690651 : Nat.Prime 59690651 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 2), (577, 1), (2069, 1)]) (.cons p2 (.cons p5 (.cons p577 (.cons p2069 .nil)))) (by decide +kernel)
private theorem p4271 : Nat.Prime 4271 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (61, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p61 .nil)))) (by decide +kernel)
private theorem p59691497 : Nat.Prime 59691497 :=
  certified_prime (a:=3) (f:=[(2, 3), (1747, 1), (4271, 1)]) (.cons p2 (.cons p1747 (.cons p4271 .nil))) (by decide +kernel)
private theorem row1930 : Covered 1930 1931 :=
  one (certified_pair (j:=1930) (d:=423) p59690651 p59691497 (by decide +kernel))
private theorem p3821 : Nat.Prime 3821 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (191, 1)]) (.cons p2 (.cons p5 (.cons p191 .nil))) (by decide +kernel)
private theorem p59752799 : Nat.Prime 59752799 :=
  certified_prime (a:=13) (f:=[(2, 1), (7, 1), (1117, 1), (3821, 1)]) (.cons p2 (.cons p7 (.cons p1117 (.cons p3821 .nil)))) (by decide +kernel)
private theorem p481879 : Nat.Prime 481879 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 2), (19, 1), (1409, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p1409 .nil)))) (by decide +kernel)
private theorem p59752997 : Nat.Prime 59752997 :=
  certified_prime (a:=2) (f:=[(2, 2), (31, 1), (481879, 1)]) (.cons p2 (.cons p31 (.cons p481879 .nil))) (by decide +kernel)
private theorem row1931 : Covered 1931 1932 :=
  one (certified_pair (j:=1931) (d:=99) p59752799 p59752997 (by decide +kernel))
private theorem p59814751 : Nat.Prime 59814751 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 3), (173, 1), (461, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p173 (.cons p461 .nil))))) (by decide +kernel)
private theorem p59814757 : Nat.Prime 59814757 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (1289, 2)]) (.cons p2 (.cons p3 (.cons p1289 .nil))) (by decide +kernel)
private theorem row1932 : Covered 1932 1933 :=
  one (certified_pair (j:=1932) (d:=3) p59814751 p59814757 (by decide +kernel))
private theorem p7484579 : Nat.Prime 7484579 :=
  certified_prime (a:=2) (f:=[(2, 1), (31, 1), (61, 1), (1979, 1)]) (.cons p2 (.cons p31 (.cons p61 (.cons p1979 .nil)))) (by decide +kernel)
private theorem p59876633 : Nat.Prime 59876633 :=
  certified_prime (a:=3) (f:=[(2, 3), (7484579, 1)]) (.cons p2 (.cons p7484579 .nil)) (by decide +kernel)
private theorem p2459 : Nat.Prime 2459 :=
  certified_prime (a:=2) (f:=[(2, 1), (1229, 1)]) (.cons p2 (.cons p1229 .nil)) (by decide +kernel)
private theorem p59876651 : Nat.Prime 59876651 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 2), (487, 1), (2459, 1)]) (.cons p2 (.cons p5 (.cons p487 (.cons p2459 .nil)))) (by decide +kernel)
private theorem row1933 : Covered 1933 1934 :=
  one (certified_pair (j:=1933) (d:=9) p59876633 p59876651 (by decide +kernel))
private theorem p68111 : Nat.Prime 68111 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 2), (139, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p139 .nil)))) (by decide +kernel)
private theorem p136223 : Nat.Prime 136223 :=
  certified_prime (a:=5) (f:=[(2, 1), (68111, 1)]) (.cons p2 (.cons p68111 .nil)) (by decide +kernel)
private theorem p59938121 : Nat.Prime 59938121 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (11, 1), (136223, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p136223 .nil)))) (by decide +kernel)
private theorem p26687 : Nat.Prime 26687 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (1213, 1)]) (.cons p2 (.cons p11 (.cons p1213 .nil))) (by decide +kernel)
private theorem p59939003 : Nat.Prime 59939003 :=
  certified_prime (a:=2) (f:=[(2, 1), (1123, 1), (26687, 1)]) (.cons p2 (.cons p1123 (.cons p26687 .nil))) (by decide +kernel)
private theorem row1934 : Covered 1934 1935 :=
  one (certified_pair (j:=1934) (d:=441) p59938121 p59939003 (by decide +kernel))
private theorem p10267 : Nat.Prime 10267 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (29, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p59 .nil)))) (by decide +kernel)
private theorem p60000349 : Nat.Prime 60000349 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (487, 1), (10267, 1)]) (.cons p2 (.cons p3 (.cons p487 (.cons p10267 .nil)))) (by decide +kernel)
private theorem p31153 : Nat.Prime 31153 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 1), (11, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p59 .nil)))) (by decide +kernel)
private theorem p60000679 : Nat.Prime 60000679 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (107, 1), (31153, 1)]) (.cons p2 (.cons p3 (.cons p107 (.cons p31153 .nil)))) (by decide +kernel)
private theorem row1935 : Covered 1935 1936 :=
  one (certified_pair (j:=1935) (d:=165) p60000349 p60000679 (by decide +kernel))
private theorem p147937 : Nat.Prime 147937 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (23, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p67 .nil)))) (by decide +kernel)
private theorem p60062423 : Nat.Prime 60062423 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (29, 1), (147937, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p147937 .nil)))) (by decide +kernel)
private theorem p1021 : Nat.Prime 1021 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p18379 : Nat.Prime 18379 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (1021, 1)]) (.cons p2 (.cons p3 (.cons p1021 .nil))) (by decide +kernel)
private theorem p60062573 : Nat.Prime 60062573 :=
  certified_prime (a:=3) (f:=[(2, 2), (19, 1), (43, 1), (18379, 1)]) (.cons p2 (.cons p19 (.cons p43 (.cons p18379 .nil)))) (by decide +kernel)
private theorem row1936 : Covered 1936 1937 :=
  one (certified_pair (j:=1936) (d:=75) p60062423 p60062573 (by decide +kernel))
private theorem p357883 : Nat.Prime 357883 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (8521, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p8521 .nil)))) (by decide +kernel)
private theorem p15031087 : Nat.Prime 15031087 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (7, 1), (357883, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p357883 .nil)))) (by decide +kernel)
private theorem p60124349 : Nat.Prime 60124349 :=
  certified_prime (a:=2) (f:=[(2, 2), (15031087, 1)]) (.cons p2 (.cons p15031087 .nil)) (by decide +kernel)
private theorem p13963 : Nat.Prime 13963 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (179, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p179 .nil)))) (by decide +kernel)
private theorem p60124679 : Nat.Prime 60124679 :=
  certified_prime (a:=17) (f:=[(2, 1), (2153, 1), (13963, 1)]) (.cons p2 (.cons p2153 (.cons p13963 .nil))) (by decide +kernel)
private theorem row1937 : Covered 1937 1938 :=
  one (certified_pair (j:=1937) (d:=165) p60124349 p60124679 (by decide +kernel))
private theorem p58661 : Nat.Prime 58661 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (419, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p419 .nil)))) (by decide +kernel)
private theorem p60186187 : Nat.Prime 60186187 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (19, 1), (58661, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p58661 .nil)))) (by decide +kernel)
private theorem p147517 : Nat.Prime 147517 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (19, 1), (647, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p647 .nil)))) (by decide +kernel)
private theorem p60186937 : Nat.Prime 60186937 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (17, 1), (147517, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p147517 .nil)))) (by decide +kernel)
private theorem row1938 : Covered 1938 1939 :=
  one (certified_pair (j:=1938) (d:=375) p60186187 p60186937 (by decide +kernel))
private theorem p60248387 : Nat.Prime 60248387 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (53, 1), (163, 1), (317, 1)]) (.cons p2 (.cons p11 (.cons p53 (.cons p163 (.cons p317 .nil))))) (by decide +kernel)
private theorem p13259 : Nat.Prime 13259 :=
  certified_prime (a:=6) (f:=[(2, 1), (7, 1), (947, 1)]) (.cons p2 (.cons p7 (.cons p947 .nil))) (by decide +kernel)
private theorem p60248897 : Nat.Prime 60248897 :=
  certified_prime (a:=3) (f:=[(2, 6), (71, 1), (13259, 1)]) (.cons p2 (.cons p71 (.cons p13259 .nil))) (by decide +kernel)
private theorem row1939 : Covered 1939 1940 :=
  one (certified_pair (j:=1939) (d:=255) p60248387 p60248897 (by decide +kernel))
private theorem p4889 : Nat.Prime 4889 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (47, 1)]) (.cons p2 (.cons p13 (.cons p47 .nil))) (by decide +kernel)
private theorem p15077677 : Nat.Prime 15077677 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (257, 1), (4889, 1)]) (.cons p2 (.cons p3 (.cons p257 (.cons p4889 .nil)))) (by decide +kernel)
private theorem p60310709 : Nat.Prime 60310709 :=
  certified_prime (a:=2) (f:=[(2, 2), (15077677, 1)]) (.cons p2 (.cons p15077677 .nil)) (by decide +kernel)
private theorem p1773847 : Nat.Prime 1773847 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (107, 1), (307, 1)]) (.cons p2 (.cons p3 (.cons p107 (.cons p307 .nil)))) (by decide +kernel)
private theorem p60310799 : Nat.Prime 60310799 :=
  certified_prime (a:=19) (f:=[(2, 1), (17, 1), (1773847, 1)]) (.cons p2 (.cons p17 (.cons p1773847 .nil))) (by decide +kernel)
private theorem row1940 : Covered 1940 1941 :=
  one (certified_pair (j:=1940) (d:=45) p60310709 p60310799 (by decide +kernel))
private theorem p14929 : Nat.Prime 14929 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (311, 1)]) (.cons p2 (.cons p3 (.cons p311 .nil))) (by decide +kernel)
private theorem p60372877 : Nat.Prime 60372877 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (337, 1), (14929, 1)]) (.cons p2 (.cons p3 (.cons p337 (.cons p14929 .nil)))) (by decide +kernel)
private theorem p60372919 : Nat.Prime 60372919 :=
  certified_prime (a:=15) (f:=[(2, 1), (3, 3), (19, 3), (163, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p163 .nil)))) (by decide +kernel)
private theorem row1941 : Covered 1941 1942 :=
  one (certified_pair (j:=1941) (d:=21) p60372877 p60372919 (by decide +kernel))
private theorem p1367 : Nat.Prime 1367 :=
  certified_prime (a:=5) (f:=[(2, 1), (683, 1)]) (.cons p2 (.cons p683 .nil)) (by decide +kernel)
private theorem p4421 : Nat.Prime 4421 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (13, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p17 .nil)))) (by decide +kernel)
private theorem p60435071 : Nat.Prime 60435071 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (1367, 1), (4421, 1)]) (.cons p2 (.cons p5 (.cons p1367 (.cons p4421 .nil)))) (by decide +kernel)
private theorem p60435077 : Nat.Prime 60435077 :=
  certified_prime (a:=3) (f:=[(2, 2), (13, 4), (23, 2)]) (.cons p2 (.cons p13 (.cons p23 .nil))) (by decide +kernel)
private theorem row1942 : Covered 1942 1943 :=
  one (certified_pair (j:=1942) (d:=3) p60435071 p60435077 (by decide +kernel))
private theorem p60497207 : Nat.Prime 60497207 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (11, 1), (83, 1), (4733, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p83 (.cons p4733 .nil))))) (by decide +kernel)
private theorem p811 : Nat.Prime 811 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p60497357 : Nat.Prime 60497357 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (811, 1), (1097, 1)]) (.cons p2 (.cons p17 (.cons p811 (.cons p1097 .nil)))) (by decide +kernel)
private theorem row1943 : Covered 1943 1944 :=
  one (certified_pair (j:=1943) (d:=75) p60497207 p60497357 (by decide +kernel))
private theorem p20897 : Nat.Prime 20897 :=
  certified_prime (a:=3) (f:=[(2, 5), (653, 1)]) (.cons p2 (.cons p653 .nil)) (by decide +kernel)
private theorem p60559507 : Nat.Prime 60559507 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (7, 1), (23, 1), (20897, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 (.cons p20897 .nil))))) (by decide +kernel)
private theorem p66403 : Nat.Prime 66403 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (17, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p31 .nil))))) (by decide +kernel)
private theorem p60559537 : Nat.Prime 60559537 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (19, 1), (66403, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p66403 .nil)))) (by decide +kernel)
private theorem row1944 : Covered 1944 1945 :=
  one (certified_pair (j:=1944) (d:=15) p60559507 p60559537 (by decide +kernel))
private theorem p270631 : Nat.Prime 270631 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (31, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 (.cons p97 .nil))))) (by decide +kernel)
private theorem p4330097 : Nat.Prime 4330097 :=
  certified_prime (a:=3) (f:=[(2, 4), (270631, 1)]) (.cons p2 (.cons p270631 .nil)) (by decide +kernel)
private theorem p60621359 : Nat.Prime 60621359 :=
  certified_prime (a:=13) (f:=[(2, 1), (7, 1), (4330097, 1)]) (.cons p2 (.cons p7 (.cons p4330097 .nil))) (by decide +kernel)
private theorem p97151 : Nat.Prime 97151 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 2), (29, 1), (67, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p67 .nil)))) (by decide +kernel)
private theorem p15155557 : Nat.Prime 15155557 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (13, 1), (97151, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p97151 .nil)))) (by decide +kernel)
private theorem p60622229 : Nat.Prime 60622229 :=
  certified_prime (a:=2) (f:=[(2, 2), (15155557, 1)]) (.cons p2 (.cons p15155557 .nil)) (by decide +kernel)
private theorem row1945 : Covered 1945 1946 :=
  one (certified_pair (j:=1945) (d:=435) p60621359 p60622229 (by decide +kernel))
private theorem p60683939 : Nat.Prime 60683939 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (89, 1), (113, 1), (431, 1)]) (.cons p2 (.cons p7 (.cons p89 (.cons p113 (.cons p431 .nil))))) (by decide +kernel)
private theorem p6701 : Nat.Prime 6701 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (67, 1)]) (.cons p2 (.cons p5 (.cons p67 .nil))) (by decide +kernel)
private theorem p60684257 : Nat.Prime 60684257 :=
  certified_prime (a:=3) (f:=[(2, 5), (283, 1), (6701, 1)]) (.cons p2 (.cons p283 (.cons p6701 .nil))) (by decide +kernel)
private theorem row1946 : Covered 1946 1947 :=
  one (certified_pair (j:=1946) (d:=159) p60683939 p60684257 (by decide +kernel))
private theorem p60746359 : Nat.Prime 60746359 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (23, 1), (29, 1), (43, 1), (353, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p29 (.cons p43 (.cons p353 .nil)))))) (by decide +kernel)
private theorem p99259 : Nat.Prime 99259 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (71, 1), (233, 1)]) (.cons p2 (.cons p3 (.cons p71 (.cons p233 .nil)))) (by decide +kernel)
private theorem p60746509 : Nat.Prime 60746509 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (17, 1), (99259, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p99259 .nil)))) (by decide +kernel)
private theorem row1947 : Covered 1947 1948 :=
  one (certified_pair (j:=1947) (d:=75) p60746359 p60746509 (by decide +kernel))
private theorem p60808613 : Nat.Prime 60808613 :=
  certified_prime (a:=3) (f:=[(2, 2), (37, 1), (157, 1), (2617, 1)]) (.cons p2 (.cons p37 (.cons p157 (.cons p2617 .nil)))) (by decide +kernel)
private theorem p1607 : Nat.Prime 1607 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (73, 1)]) (.cons p2 (.cons p11 (.cons p73 .nil))) (by decide +kernel)
private theorem p552809 : Nat.Prime 552809 :=
  certified_prime (a:=3) (f:=[(2, 3), (43, 1), (1607, 1)]) (.cons p2 (.cons p43 (.cons p1607 .nil))) (by decide +kernel)
private theorem p60808991 : Nat.Prime 60808991 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (11, 1), (552809, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p552809 .nil)))) (by decide +kernel)
private theorem row1948 : Covered 1948 1949 :=
  one (certified_pair (j:=1948) (d:=189) p60808613 p60808991 (by decide +kernel))
private theorem p1709 : Nat.Prime 1709 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (61, 1)]) (.cons p2 (.cons p7 (.cons p61 .nil))) (by decide +kernel)
private theorem p60871163 : Nat.Prime 60871163 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (1619, 1), (1709, 1)]) (.cons p2 (.cons p11 (.cons p1619 (.cons p1709 .nil)))) (by decide +kernel)
private theorem p1521781 : Nat.Prime 1521781 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (13, 1), (1951, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p1951 .nil))))) (by decide +kernel)
private theorem p60871241 : Nat.Prime 60871241 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (1521781, 1)]) (.cons p2 (.cons p5 (.cons p1521781 .nil))) (by decide +kernel)
private theorem row1949 : Covered 1949 1950 :=
  one (certified_pair (j:=1949) (d:=39) p60871163 p60871241 (by decide +kernel))
private theorem p564197 : Nat.Prime 564197 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (8297, 1)]) (.cons p2 (.cons p17 (.cons p8297 .nil))) (by decide +kernel)
private theorem p60933277 : Nat.Prime 60933277 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 3), (564197, 1)]) (.cons p2 (.cons p3 (.cons p564197 .nil))) (by decide +kernel)
private theorem p156241 : Nat.Prime 156241 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 2), (5, 1), (7, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p31 .nil))))) (by decide +kernel)
private theorem p60933991 : Nat.Prime 60933991 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (156241, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p156241 .nil))))) (by decide +kernel)
private theorem row1950 : Covered 1950 1951 :=
  one (certified_pair (j:=1950) (d:=357) p60933277 p60933991 (by decide +kernel))
private theorem p5233 : Nat.Prime 5233 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p109 .nil))) (by decide +kernel)
private theorem p60995849 : Nat.Prime 60995849 :=
  certified_prime (a:=3) (f:=[(2, 3), (31, 1), (47, 1), (5233, 1)]) (.cons p2 (.cons p31 (.cons p47 (.cons p5233 .nil)))) (by decide +kernel)
private theorem p2371 : Nat.Prime 2371 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p79 .nil)))) (by decide +kernel)
private theorem p60996347 : Nat.Prime 60996347 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (677, 1), (2371, 1)]) (.cons p2 (.cons p19 (.cons p677 (.cons p2371 .nil)))) (by decide +kernel)
private theorem row1951 : Covered 1951 1952 :=
  one (certified_pair (j:=1951) (d:=249) p60995849 p60996347 (by decide +kernel))
private theorem p872257 : Nat.Prime 872257 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1), (7, 1), (11, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p59 .nil))))) (by decide +kernel)
private theorem p61057991 : Nat.Prime 61057991 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (7, 1), (872257, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p872257 .nil)))) (by decide +kernel)
private theorem p61059197 : Nat.Prime 61059197 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (601, 1), (2309, 1)]) (.cons p2 (.cons p11 (.cons p601 (.cons p2309 .nil)))) (by decide +kernel)
private theorem row1952 : Covered 1952 1953 :=
  one (certified_pair (j:=1952) (d:=603) p61057991 p61059197 (by decide +kernel))
private theorem p6869 : Nat.Prime 6869 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (101, 1)]) (.cons p2 (.cons p17 (.cons p101 .nil))) (by decide +kernel)
private theorem p61120363 : Nat.Prime 61120363 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (1483, 1), (6869, 1)]) (.cons p2 (.cons p3 (.cons p1483 (.cons p6869 .nil)))) (by decide +kernel)
private theorem p28297 : Nat.Prime 28297 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (131, 1)]) (.cons p2 (.cons p3 (.cons p131 .nil))) (by decide +kernel)
private theorem p169783 : Nat.Prime 169783 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (28297, 1)]) (.cons p2 (.cons p3 (.cons p28297 .nil))) (by decide +kernel)
private theorem p61121881 : Nat.Prime 61121881 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (5, 1), (169783, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p169783 .nil)))) (by decide +kernel)
private theorem row1953 : Covered 1953 1954 :=
  one (certified_pair (j:=1953) (d:=759) p61120363 p61121881 (by decide +kernel))
private theorem p152959 : Nat.Prime 152959 :=
  certified_prime (a:=15) (f:=[(2, 1), (3, 1), (13, 1), (37, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p37 (.cons p53 .nil))))) (by decide +kernel)
private theorem p61183601 : Nat.Prime 61183601 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 2), (152959, 1)]) (.cons p2 (.cons p5 (.cons p152959 .nil))) (by decide +kernel)
private theorem p61183763 : Nat.Prime 61183763 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (79, 1), (89, 1), (229, 1)]) (.cons p2 (.cons p19 (.cons p79 (.cons p89 (.cons p229 .nil))))) (by decide +kernel)
private theorem row1954 : Covered 1954 1955 :=
  one (certified_pair (j:=1954) (d:=81) p61183601 p61183763 (by decide +kernel))
private theorem p493919 : Nat.Prime 493919 :=
  certified_prime (a:=37) (f:=[(2, 1), (17, 1), (73, 1), (199, 1)]) (.cons p2 (.cons p17 (.cons p73 (.cons p199 .nil)))) (by decide +kernel)
private theorem p30622979 : Nat.Prime 30622979 :=
  certified_prime (a:=2) (f:=[(2, 1), (31, 1), (493919, 1)]) (.cons p2 (.cons p31 (.cons p493919 .nil))) (by decide +kernel)
private theorem p61245959 : Nat.Prime 61245959 :=
  certified_prime (a:=11) (f:=[(2, 1), (30622979, 1)]) (.cons p2 (.cons p30622979 .nil)) (by decide +kernel)
private theorem p61246589 : Nat.Prime 61246589 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (53, 1), (71, 1), (313, 1)]) (.cons p2 (.cons p13 (.cons p53 (.cons p71 (.cons p313 .nil))))) (by decide +kernel)
private theorem row1955 : Covered 1955 1956 :=
  one (certified_pair (j:=1955) (d:=315) p61245959 p61246589 (by decide +kernel))
private theorem p3406049 : Nat.Prime 3406049 :=
  certified_prime (a:=3) (f:=[(2, 5), (163, 1), (653, 1)]) (.cons p2 (.cons p163 (.cons p653 .nil))) (by decide +kernel)
private theorem p61308883 : Nat.Prime 61308883 :=
  certified_prime (a:=14) (f:=[(2, 1), (3, 2), (3406049, 1)]) (.cons p2 (.cons p3 (.cons p3406049 .nil))) (by decide +kernel)
private theorem p182467 : Nat.Prime 182467 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (31, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p109 .nil)))) (by decide +kernel)
private theorem p61308913 : Nat.Prime 61308913 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (7, 1), (182467, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p182467 .nil)))) (by decide +kernel)
private theorem row1956 : Covered 1956 1957 :=
  one (certified_pair (j:=1956) (d:=15) p61308883 p61308913 (by decide +kernel))
private theorem p15131 : Nat.Prime 15131 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (17, 1), (89, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p89 .nil)))) (by decide +kernel)
private theorem p1180219 : Nat.Prime 1180219 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (15131, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p15131 .nil)))) (by decide +kernel)
private theorem p61371389 : Nat.Prime 61371389 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (1180219, 1)]) (.cons p2 (.cons p13 (.cons p1180219 .nil))) (by decide +kernel)
private theorem p30685859 : Nat.Prime 30685859 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (521, 1), (601, 1)]) (.cons p2 (.cons p7 (.cons p521 (.cons p601 .nil)))) (by decide +kernel)
private theorem p61371719 : Nat.Prime 61371719 :=
  certified_prime (a:=13) (f:=[(2, 1), (30685859, 1)]) (.cons p2 (.cons p30685859 .nil)) (by decide +kernel)
private theorem row1957 : Covered 1957 1958 :=
  one (certified_pair (j:=1957) (d:=165) p61371389 p61371719 (by decide +kernel))
private theorem p14071 : Nat.Prime 14071 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p67 .nil))))) (by decide +kernel)
private theorem p61433987 : Nat.Prime 61433987 :=
  certified_prime (a:=2) (f:=[(2, 1), (37, 1), (59, 1), (14071, 1)]) (.cons p2 (.cons p37 (.cons p59 (.cons p14071 .nil)))) (by decide +kernel)
private theorem p479957 : Nat.Prime 479957 :=
  certified_prime (a:=2) (f:=[(2, 2), (97, 1), (1237, 1)]) (.cons p2 (.cons p97 (.cons p1237 .nil))) (by decide +kernel)
private theorem p61434497 : Nat.Prime 61434497 :=
  certified_prime (a:=3) (f:=[(2, 7), (479957, 1)]) (.cons p2 (.cons p479957 .nil)) (by decide +kernel)
private theorem row1958 : Covered 1958 1959 :=
  one (certified_pair (j:=1958) (d:=255) p61433987 p61434497 (by decide +kernel))
private theorem p15817 : Nat.Prime 15817 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (659, 1)]) (.cons p2 (.cons p3 (.cons p659 .nil))) (by decide +kernel)
private theorem p284707 : Nat.Prime 284707 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (15817, 1)]) (.cons p2 (.cons p3 (.cons p15817 .nil))) (by decide +kernel)
private theorem p1138829 : Nat.Prime 1138829 :=
  certified_prime (a:=2) (f:=[(2, 2), (284707, 1)]) (.cons p2 (.cons p284707 .nil)) (by decide +kernel)
private theorem p61496767 : Nat.Prime 61496767 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (1138829, 1)]) (.cons p2 (.cons p3 (.cons p1138829 .nil))) (by decide +kernel)
private theorem p61497157 : Nat.Prime 61497157 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 3), (67, 1), (223, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p67 (.cons p223 .nil))))) (by decide +kernel)
private theorem row1959 : Covered 1959 1960 :=
  one (certified_pair (j:=1959) (d:=195) p61496767 p61497157 (by decide +kernel))
private theorem p72937 : Nat.Prime 72937 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (1013, 1)]) (.cons p2 (.cons p3 (.cons p1013 .nil))) (by decide +kernel)
private theorem p61558829 : Nat.Prime 61558829 :=
  certified_prime (a:=2) (f:=[(2, 2), (211, 1), (72937, 1)]) (.cons p2 (.cons p211 (.cons p72937 .nil))) (by decide +kernel)
private theorem p61560599 : Nat.Prime 61560599 :=
  certified_prime (a:=7) (f:=[(2, 1), (11, 1), (41, 1), (139, 1), (491, 1)]) (.cons p2 (.cons p11 (.cons p41 (.cons p139 (.cons p491 .nil))))) (by decide +kernel)
private theorem row1960 : Covered 1960 1961 :=
  one (certified_pair (j:=1960) (d:=885) p61558829 p61560599 (by decide +kernel))
private theorem p81727 : Nat.Prime 81727 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (53, 1), (257, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p257 .nil)))) (by decide +kernel)
private theorem p61622159 : Nat.Prime 61622159 :=
  certified_prime (a:=7) (f:=[(2, 1), (13, 1), (29, 1), (81727, 1)]) (.cons p2 (.cons p13 (.cons p29 (.cons p81727 .nil)))) (by decide +kernel)
private theorem p5693 : Nat.Prime 5693 :=
  certified_prime (a:=2) (f:=[(2, 2), (1423, 1)]) (.cons p2 (.cons p1423 .nil)) (by decide +kernel)
private theorem p34159 : Nat.Prime 34159 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5693, 1)]) (.cons p2 (.cons p3 (.cons p5693 .nil))) (by decide +kernel)
private theorem p61622837 : Nat.Prime 61622837 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (41, 1), (34159, 1)]) (.cons p2 (.cons p11 (.cons p41 (.cons p34159 .nil)))) (by decide +kernel)
private theorem row1961 : Covered 1961 1962 :=
  one (certified_pair (j:=1961) (d:=339) p61622159 p61622837 (by decide +kernel))
private theorem p22157 : Nat.Prime 22157 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (191, 1)]) (.cons p2 (.cons p29 (.cons p191 .nil))) (by decide +kernel)
private theorem p61685089 : Nat.Prime 61685089 :=
  certified_prime (a:=19) (f:=[(2, 5), (3, 1), (29, 1), (22157, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p22157 .nil)))) (by decide +kernel)
private theorem p2351 : Nat.Prime 2351 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 2), (47, 1)]) (.cons p2 (.cons p5 (.cons p47 .nil))) (by decide +kernel)
private theorem p61685539 : Nat.Prime 61685539 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (2351, 1), (4373, 1)]) (.cons p2 (.cons p3 (.cons p2351 (.cons p4373 .nil)))) (by decide +kernel)
private theorem row1962 : Covered 1962 1963 :=
  one (certified_pair (j:=1962) (d:=225) p61685089 p61685539 (by decide +kernel))
private theorem p3163 : Nat.Prime 3163 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p31 .nil)))) (by decide +kernel)
private theorem p61748087 : Nat.Prime 61748087 :=
  certified_prime (a:=5) (f:=[(2, 1), (43, 1), (227, 1), (3163, 1)]) (.cons p2 (.cons p43 (.cons p227 (.cons p3163 .nil)))) (by decide +kernel)
private theorem p127579 : Nat.Prime 127579 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (1933, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p1933 .nil)))) (by decide +kernel)
private theorem p61748237 : Nat.Prime 61748237 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 2), (127579, 1)]) (.cons p2 (.cons p11 (.cons p127579 .nil))) (by decide +kernel)
private theorem row1963 : Covered 1963 1964 :=
  one (certified_pair (j:=1963) (d:=75) p61748087 p61748237 (by decide +kernel))
private theorem p61810811 : Nat.Prime 61810811 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (17, 1), (599, 1), (607, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p599 (.cons p607 .nil))))) (by decide +kernel)
private theorem p6079 : Nat.Prime 6079 :=
  certified_prime (a:=17) (f:=[(2, 1), (3, 1), (1013, 1)]) (.cons p2 (.cons p3 (.cons p1013 .nil))) (by decide +kernel)
private theorem p61811273 : Nat.Prime 61811273 :=
  certified_prime (a:=5) (f:=[(2, 3), (31, 1), (41, 1), (6079, 1)]) (.cons p2 (.cons p31 (.cons p41 (.cons p6079 .nil)))) (by decide +kernel)
private theorem row1964 : Covered 1964 1965 :=
  one (certified_pair (j:=1964) (d:=231) p61810811 p61811273 (by decide +kernel))
private theorem p515611 : Nat.Prime 515611 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 2), (5, 1), (17, 1), (337, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p337 .nil))))) (by decide +kernel)
private theorem p61873321 : Nat.Prime 61873321 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 1), (5, 1), (515611, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p515611 .nil)))) (by decide +kernel)
private theorem p3437477 : Nat.Prime 3437477 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (293, 1), (419, 1)]) (.cons p2 (.cons p7 (.cons p293 (.cons p419 .nil)))) (by decide +kernel)
private theorem p61874587 : Nat.Prime 61874587 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (3437477, 1)]) (.cons p2 (.cons p3 (.cons p3437477 .nil))) (by decide +kernel)
private theorem row1965 : Covered 1965 1966 :=
  one (certified_pair (j:=1965) (d:=633) p61873321 p61874587 (by decide +kernel))
private theorem p218087 : Nat.Prime 218087 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (23, 1), (431, 1)]) (.cons p2 (.cons p11 (.cons p23 (.cons p431 .nil)))) (by decide +kernel)
private theorem p61936709 : Nat.Prime 61936709 :=
  certified_prime (a:=2) (f:=[(2, 2), (71, 1), (218087, 1)]) (.cons p2 (.cons p71 (.cons p218087 .nil))) (by decide +kernel)
private theorem p25301 : Nat.Prime 25301 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 2), (11, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p23 .nil)))) (by decide +kernel)
private theorem p303613 : Nat.Prime 303613 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (25301, 1)]) (.cons p2 (.cons p3 (.cons p25301 .nil))) (by decide +kernel)
private theorem p1821679 : Nat.Prime 1821679 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (303613, 1)]) (.cons p2 (.cons p3 (.cons p303613 .nil))) (by decide +kernel)
private theorem p61937087 : Nat.Prime 61937087 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (1821679, 1)]) (.cons p2 (.cons p17 (.cons p1821679 .nil))) (by decide +kernel)
private theorem row1966 : Covered 1966 1967 :=
  one (certified_pair (j:=1966) (d:=189) p61936709 p61937087 (by decide +kernel))
private theorem p1103 : Nat.Prime 1103 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (29, 1)]) (.cons p2 (.cons p19 (.cons p29 .nil))) (by decide +kernel)
private theorem p61999631 : Nat.Prime 61999631 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (7, 1), (11, 1), (73, 1), (1103, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p73 (.cons p1103 .nil)))))) (by decide +kernel)
private theorem p5869 : Nat.Prime 5869 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (163, 1)]) (.cons p2 (.cons p3 (.cons p163 .nil))) (by decide +kernel)
private theorem p62000117 : Nat.Prime 62000117 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (139, 1), (5869, 1)]) (.cons p2 (.cons p19 (.cons p139 (.cons p5869 .nil)))) (by decide +kernel)
private theorem row1967 : Covered 1967 1968 :=
  one (certified_pair (j:=1967) (d:=243) p61999631 p62000117 (by decide +kernel))
private theorem p2423 : Nat.Prime 2423 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (173, 1)]) (.cons p2 (.cons p7 (.cons p173 .nil))) (by decide +kernel)
private theorem p62062723 : Nat.Prime 62062723 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (1423, 1), (2423, 1)]) (.cons p2 (.cons p3 (.cons p1423 (.cons p2423 .nil)))) (by decide +kernel)
private theorem p4973 : Nat.Prime 4973 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (113, 1)]) (.cons p2 (.cons p11 (.cons p113 .nil))) (by decide +kernel)
private theorem p62063041 : Nat.Prime 62063041 :=
  certified_prime (a:=14) (f:=[(2, 6), (3, 1), (5, 1), (13, 1), (4973, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p4973 .nil))))) (by decide +kernel)
private theorem row1968 : Covered 1968 1969 :=
  one (certified_pair (j:=1968) (d:=159) p62062723 p62063041 (by decide +kernel))
private theorem p62125883 : Nat.Prime 62125883 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (13, 1), (353, 1), (967, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p353 (.cons p967 .nil))))) (by decide +kernel)
private theorem p3229 : Nat.Prime 3229 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (269, 1)]) (.cons p2 (.cons p3 (.cons p269 .nil))) (by decide +kernel)
private theorem p62125961 : Nat.Prime 62125961 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (13, 1), (37, 1), (3229, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p37 (.cons p3229 .nil))))) (by decide +kernel)
private theorem row1969 : Covered 1969 1970 :=
  one (certified_pair (j:=1969) (d:=39) p62125883 p62125961 (by decide +kernel))
private theorem p2741 : Nat.Prime 2741 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (137, 1)]) (.cons p2 (.cons p5 (.cons p137 .nil))) (by decide +kernel)
private theorem p5483 : Nat.Prime 5483 :=
  certified_prime (a:=2) (f:=[(2, 1), (2741, 1)]) (.cons p2 (.cons p2741 .nil)) (by decide +kernel)
private theorem p62188187 : Nat.Prime 62188187 :=
  certified_prime (a:=2) (f:=[(2, 1), (53, 1), (107, 1), (5483, 1)]) (.cons p2 (.cons p53 (.cons p107 (.cons p5483 .nil)))) (by decide +kernel)
private theorem p310949 : Nat.Prime 310949 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (37, 1), (191, 1)]) (.cons p2 (.cons p11 (.cons p37 (.cons p191 .nil)))) (by decide +kernel)
private theorem p62189801 : Nat.Prime 62189801 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (310949, 1)]) (.cons p2 (.cons p5 (.cons p310949 .nil))) (by decide +kernel)
private theorem row1970 : Covered 1970 1971 :=
  one (certified_pair (j:=1970) (d:=807) p62188187 p62189801 (by decide +kernel))
private theorem p62252077 : Nat.Prime 62252077 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (23, 1), (283, 1), (797, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p283 (.cons p797 .nil))))) (by decide +kernel)
private theorem p12953 : Nat.Prime 12953 :=
  certified_prime (a:=3) (f:=[(2, 3), (1619, 1)]) (.cons p2 (.cons p1619 .nil)) (by decide +kernel)
private theorem p62252119 : Nat.Prime 62252119 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (89, 1), (12953, 1)]) (.cons p2 (.cons p3 (.cons p89 (.cons p12953 .nil)))) (by decide +kernel)
private theorem row1971 : Covered 1971 1972 :=
  one (certified_pair (j:=1971) (d:=21) p62252077 p62252119 (by decide +kernel))
private theorem p15578707 : Nat.Prime 15578707 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (13, 1), (67, 1), (271, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p67 (.cons p271 .nil)))))) (by decide +kernel)
private theorem p62314829 : Nat.Prime 62314829 :=
  certified_prime (a:=2) (f:=[(2, 2), (15578707, 1)]) (.cons p2 (.cons p15578707 .nil)) (by decide +kernel)
private theorem p62315639 : Nat.Prime 62315639 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (11, 1), (173, 1), (2339, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p173 (.cons p2339 .nil))))) (by decide +kernel)
private theorem row1972 : Covered 1972 1973 :=
  one (certified_pair (j:=1972) (d:=405) p62314829 p62315639 (by decide +kernel))
private theorem p62378207 : Nat.Prime 62378207 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (67, 1), (101, 1), (419, 1)]) (.cons p2 (.cons p11 (.cons p67 (.cons p101 (.cons p419 .nil))))) (by decide +kernel)
private theorem p62378597 : Nat.Prime 62378597 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (19, 1), (37, 1), (3169, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p37 (.cons p3169 .nil))))) (by decide +kernel)
private theorem row1973 : Covered 1973 1974 :=
  one (certified_pair (j:=1973) (d:=195) p62378207 p62378597 (by decide +kernel))
private theorem p5119 : Nat.Prime 5119 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (853, 1)]) (.cons p2 (.cons p3 (.cons p853 .nil))) (by decide +kernel)
private theorem p62441563 : Nat.Prime 62441563 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (19, 1), (107, 1), (5119, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p107 (.cons p5119 .nil))))) (by decide +kernel)
private theorem p5981 : Nat.Prime 5981 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (13, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p23 .nil)))) (by decide +kernel)
private theorem p62441641 : Nat.Prime 62441641 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (5, 1), (29, 1), (5981, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p5981 .nil))))) (by decide +kernel)
private theorem row1974 : Covered 1974 1975 :=
  one (certified_pair (j:=1974) (d:=39) p62441563 p62441641 (by decide +kernel))
private theorem p6250459 : Nat.Prime 6250459 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (233, 1), (263, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p233 (.cons p263 .nil))))) (by decide +kernel)
private theorem p62504591 : Nat.Prime 62504591 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (6250459, 1)]) (.cons p2 (.cons p5 (.cons p6250459 .nil))) (by decide +kernel)
private theorem p679403 : Nat.Prime 679403 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 2), (941, 1)]) (.cons p2 (.cons p19 (.cons p941 .nil))) (by decide +kernel)
private theorem p62505077 : Nat.Prime 62505077 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 1), (679403, 1)]) (.cons p2 (.cons p23 (.cons p679403 .nil))) (by decide +kernel)
private theorem row1975 : Covered 1975 1976 :=
  one (certified_pair (j:=1975) (d:=243) p62504591 p62505077 (by decide +kernel))
private theorem p4567 : Nat.Prime 4567 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (761, 1)]) (.cons p2 (.cons p3 (.cons p761 .nil))) (by decide +kernel)
private theorem p31283951 : Nat.Prime 31283951 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 2), (137, 1), (4567, 1)]) (.cons p2 (.cons p5 (.cons p137 (.cons p4567 .nil)))) (by decide +kernel)
private theorem p62567903 : Nat.Prime 62567903 :=
  certified_prime (a:=5) (f:=[(2, 1), (31283951, 1)]) (.cons p2 (.cons p31283951 .nil)) (by decide +kernel)
private theorem p26557 : Nat.Prime 26557 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (2213, 1)]) (.cons p2 (.cons p3 (.cons p2213 .nil))) (by decide +kernel)
private theorem p62568293 : Nat.Prime 62568293 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (31, 1), (26557, 1)]) (.cons p2 (.cons p19 (.cons p31 (.cons p26557 .nil)))) (by decide +kernel)
private theorem row1976 : Covered 1976 1977 :=
  one (certified_pair (j:=1976) (d:=195) p62567903 p62568293 (by decide +kernel))
private theorem p9857 : Nat.Prime 9857 :=
  certified_prime (a:=5) (f:=[(2, 7), (7, 1), (11, 1)]) (.cons p2 (.cons p7 (.cons p11 .nil))) (by decide +kernel)
private theorem p62631379 : Nat.Prime 62631379 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (353, 1), (9857, 1)]) (.cons p2 (.cons p3 (.cons p353 (.cons p9857 .nil)))) (by decide +kernel)
private theorem p62631409 : Nat.Prime 62631409 :=
  certified_prime (a:=19) (f:=[(2, 4), (3, 1), (7, 2), (31, 1), (859, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 (.cons p859 .nil))))) (by decide +kernel)
private theorem row1977 : Covered 1977 1978 :=
  one (certified_pair (j:=1977) (d:=15) p62631379 p62631409 (by decide +kernel))
private theorem p4219 : Nat.Prime 4219 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (19, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p37 .nil)))) (by decide +kernel)
private theorem p62694341 : Nat.Prime 62694341 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (743, 1), (4219, 1)]) (.cons p2 (.cons p5 (.cons p743 (.cons p4219 .nil)))) (by decide +kernel)
private theorem p1362937 : Nat.Prime 1362937 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (109, 1), (521, 1)]) (.cons p2 (.cons p3 (.cons p109 (.cons p521 .nil)))) (by decide +kernel)
private theorem p62695103 : Nat.Prime 62695103 :=
  certified_prime (a:=5) (f:=[(2, 1), (23, 1), (1362937, 1)]) (.cons p2 (.cons p23 (.cons p1362937 .nil))) (by decide +kernel)
private theorem row1978 : Covered 1978 1979 :=
  one (certified_pair (j:=1978) (d:=381) p62694341 p62695103 (by decide +kernel))
private theorem p62757983 : Nat.Prime 62757983 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (17, 1), (457, 1), (577, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p457 (.cons p577 .nil))))) (by decide +kernel)
private theorem p11579 : Nat.Prime 11579 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (827, 1)]) (.cons p2 (.cons p7 (.cons p827 .nil))) (by decide +kernel)
private theorem p62758181 : Nat.Prime 62758181 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (271, 1), (11579, 1)]) (.cons p2 (.cons p5 (.cons p271 (.cons p11579 .nil)))) (by decide +kernel)
private theorem row1979 : Covered 1979 1980 :=
  one (certified_pair (j:=1979) (d:=99) p62757983 p62758181 (by decide +kernel))
private theorem p349007 : Nat.Prime 349007 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (97, 1), (257, 1)]) (.cons p2 (.cons p7 (.cons p97 (.cons p257 .nil)))) (by decide +kernel)
private theorem p62821261 : Nat.Prime 62821261 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (349007, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p349007 .nil)))) (by decide +kernel)
private theorem p337751 : Nat.Prime 337751 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 3), (7, 1), (193, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p193 .nil)))) (by decide +kernel)
private theorem p62821687 : Nat.Prime 62821687 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (31, 1), (337751, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p337751 .nil)))) (by decide +kernel)
private theorem row1980 : Covered 1980 1981 :=
  one (certified_pair (j:=1980) (d:=213) p62821261 p62821687 (by decide +kernel))
private theorem p1122941 : Nat.Prime 1122941 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (7, 1), (13, 1), (617, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p617 .nil))))) (by decide +kernel)
private theorem p62884697 : Nat.Prime 62884697 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (1122941, 1)]) (.cons p2 (.cons p7 (.cons p1122941 .nil))) (by decide +kernel)
private theorem p1654871 : Nat.Prime 1654871 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (47, 1), (503, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p47 (.cons p503 .nil))))) (by decide +kernel)
private theorem p62885099 : Nat.Prime 62885099 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (1654871, 1)]) (.cons p2 (.cons p19 (.cons p1654871 .nil))) (by decide +kernel)
private theorem row1981 : Covered 1981 1982 :=
  one (certified_pair (j:=1981) (d:=201) p62884697 p62885099 (by decide +kernel))
private theorem p201757 : Nat.Prime 201757 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (17, 1), (23, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p23 (.cons p43 .nil))))) (by decide +kernel)
private theorem p15737047 : Nat.Prime 15737047 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (201757, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p201757 .nil)))) (by decide +kernel)
private theorem p62948189 : Nat.Prime 62948189 :=
  certified_prime (a:=2) (f:=[(2, 2), (15737047, 1)]) (.cons p2 (.cons p15737047 .nil)) (by decide +kernel)
private theorem p1697 : Nat.Prime 1697 :=
  certified_prime (a:=3) (f:=[(2, 5), (53, 1)]) (.cons p2 (.cons p53 .nil)) (by decide +kernel)
private theorem p62948519 : Nat.Prime 62948519 :=
  certified_prime (a:=7) (f:=[(2, 1), (17, 1), (1091, 1), (1697, 1)]) (.cons p2 (.cons p17 (.cons p1091 (.cons p1697 .nil)))) (by decide +kernel)
private theorem row1982 : Covered 1982 1983 :=
  one (certified_pair (j:=1982) (d:=165) p62948189 p62948519 (by decide +kernel))
private theorem p4813 : Nat.Prime 4813 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (401, 1)]) (.cons p2 (.cons p3 (.cons p401 .nil))) (by decide +kernel)
private theorem p63011797 : Nat.Prime 63011797 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1091, 1), (4813, 1)]) (.cons p2 (.cons p3 (.cons p1091 (.cons p4813 .nil)))) (by decide +kernel)
private theorem p1500283 : Nat.Prime 1500283 :=
  certified_prime (a:=19) (f:=[(2, 1), (3, 7), (7, 3)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p63011887 : Nat.Prime 63011887 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (1500283, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1500283 .nil)))) (by decide +kernel)
private theorem row1983 : Covered 1983 1984 :=
  one (certified_pair (j:=1983) (d:=45) p63011797 p63011887 (by decide +kernel))
private theorem p63075251 : Nat.Prime 63075251 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 3), (7, 2), (19, 1), (271, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p19 (.cons p271 .nil))))) (by decide +kernel)
private theorem p3942217 : Nat.Prime 3942217 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (18251, 1)]) (.cons p2 (.cons p3 (.cons p18251 .nil))) (by decide +kernel)
private theorem p63075473 : Nat.Prime 63075473 :=
  certified_prime (a:=3) (f:=[(2, 4), (3942217, 1)]) (.cons p2 (.cons p3942217 .nil)) (by decide +kernel)
private theorem row1984 : Covered 1984 1985 :=
  one (certified_pair (j:=1984) (d:=111) p63075251 p63075473 (by decide +kernel))
private theorem p10687 : Nat.Prime 10687 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (13, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p137 .nil)))) (by decide +kernel)
private theorem p63138797 : Nat.Prime 63138797 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (211, 1), (10687, 1)]) (.cons p2 (.cons p7 (.cons p211 (.cons p10687 .nil)))) (by decide +kernel)
private theorem p3929 : Nat.Prime 3929 :=
  certified_prime (a:=3) (f:=[(2, 3), (491, 1)]) (.cons p2 (.cons p491 .nil)) (by decide +kernel)
private theorem p63139031 : Nat.Prime 63139031 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (1607, 1), (3929, 1)]) (.cons p2 (.cons p5 (.cons p1607 (.cons p3929 .nil)))) (by decide +kernel)
private theorem row1985 : Covered 1985 1986 :=
  one (certified_pair (j:=1985) (d:=117) p63138797 p63139031 (by decide +kernel))
private theorem p24611 : Nat.Prime 24611 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (23, 1), (107, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p107 .nil)))) (by decide +kernel)
private theorem p49223 : Nat.Prime 49223 :=
  certified_prime (a:=5) (f:=[(2, 1), (24611, 1)]) (.cons p2 (.cons p24611 .nil)) (by decide +kernel)
private theorem p63202333 : Nat.Prime 63202333 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (107, 1), (49223, 1)]) (.cons p2 (.cons p3 (.cons p107 (.cons p49223 .nil)))) (by decide +kernel)
private theorem p1753 : Nat.Prime 1753 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p73 .nil))) (by decide +kernel)
private theorem p63202663 : Nat.Prime 63202663 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (1753, 1), (2003, 1)]) (.cons p2 (.cons p3 (.cons p1753 (.cons p2003 .nil)))) (by decide +kernel)
private theorem row1986 : Covered 1986 1987 :=
  one (certified_pair (j:=1986) (d:=165) p63202333 p63202663 (by decide +kernel))
private theorem p63266087 : Nat.Prime 63266087 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (19, 1), (83, 1), (1543, 1)]) (.cons p2 (.cons p13 (.cons p19 (.cons p83 (.cons p1543 .nil))))) (by decide +kernel)
private theorem p4519 : Nat.Prime 4519 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (251, 1)]) (.cons p2 (.cons p3 (.cons p251 .nil))) (by decide +kernel)
private theorem p451901 : Nat.Prime 451901 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (4519, 1)]) (.cons p2 (.cons p5 (.cons p4519 .nil))) (by decide +kernel)
private theorem p63266141 : Nat.Prime 63266141 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (451901, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p451901 .nil)))) (by decide +kernel)
private theorem row1987 : Covered 1987 1988 :=
  one (certified_pair (j:=1987) (d:=27) p63266087 p63266141 (by decide +kernel))
private theorem p63329627 : Nat.Prime 63329627 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (43, 1), (101, 1), (317, 1)]) (.cons p2 (.cons p23 (.cons p43 (.cons p101 (.cons p317 .nil))))) (by decide +kernel)
private theorem p11087 : Nat.Prime 11087 :=
  certified_prime (a:=5) (f:=[(2, 1), (23, 1), (241, 1)]) (.cons p2 (.cons p23 (.cons p241 .nil))) (by decide +kernel)
private theorem p66523 : Nat.Prime 66523 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11087, 1)]) (.cons p2 (.cons p3 (.cons p11087 .nil))) (by decide +kernel)
private theorem p63329897 : Nat.Prime 63329897 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (17, 1), (66523, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p66523 .nil)))) (by decide +kernel)
private theorem row1988 : Covered 1988 1989 :=
  one (certified_pair (j:=1988) (d:=135) p63329627 p63329897 (by decide +kernel))
private theorem p7873 : Nat.Prime 7873 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p41 .nil))) (by decide +kernel)
private theorem p63393397 : Nat.Prime 63393397 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (61, 1), (7873, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p61 (.cons p7873 .nil))))) (by decide +kernel)
private theorem p11447 : Nat.Prime 11447 :=
  certified_prime (a:=5) (f:=[(2, 1), (59, 1), (97, 1)]) (.cons p2 (.cons p59 (.cons p97 .nil))) (by decide +kernel)
private theorem p63393487 : Nat.Prime 63393487 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (71, 1), (11447, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p71 (.cons p11447 .nil))))) (by decide +kernel)
private theorem row1989 : Covered 1989 1990 :=
  one (certified_pair (j:=1989) (d:=45) p63393397 p63393487 (by decide +kernel))
private theorem p5843 : Nat.Prime 5843 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (127, 1)]) (.cons p2 (.cons p23 (.cons p127 .nil))) (by decide +kernel)
private theorem p35059 : Nat.Prime 35059 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (5843, 1)]) (.cons p2 (.cons p3 (.cons p5843 .nil))) (by decide +kernel)
private theorem p63456791 : Nat.Prime 63456791 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (181, 1), (35059, 1)]) (.cons p2 (.cons p5 (.cons p181 (.cons p35059 .nil)))) (by decide +kernel)
private theorem p2731 : Nat.Prime 2731 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 .nil))))) (by decide +kernel)
private theorem p63457517 : Nat.Prime 63457517 :=
  certified_prime (a:=2) (f:=[(2, 2), (37, 1), (157, 1), (2731, 1)]) (.cons p2 (.cons p37 (.cons p157 (.cons p2731 .nil)))) (by decide +kernel)
private theorem row1990 : Covered 1990 1991 :=
  one (certified_pair (j:=1990) (d:=363) p63456791 p63457517 (by decide +kernel))
private theorem p63520889 : Nat.Prime 63520889 :=
  certified_prime (a:=3) (f:=[(2, 3), (2459, 1), (3229, 1)]) (.cons p2 (.cons p2459 (.cons p3229 .nil))) (by decide +kernel)
private theorem p8929 : Nat.Prime 8929 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 2), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p63520907 : Nat.Prime 63520907 :=
  certified_prime (a:=2) (f:=[(2, 1), (3557, 1), (8929, 1)]) (.cons p2 (.cons p3557 (.cons p8929 .nil))) (by decide +kernel)
private theorem row1991 : Covered 1991 1992 :=
  one (certified_pair (j:=1991) (d:=9) p63520889 p63520907 (by decide +kernel))
private theorem p1399 : Nat.Prime 1399 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 1), (233, 1)]) (.cons p2 (.cons p3 (.cons p233 .nil))) (by decide +kernel)
private theorem p63584551 : Nat.Prime 63584551 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 2), (101, 1), (1399, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p101 (.cons p1399 .nil))))) (by decide +kernel)
private theorem p63584797 : Nat.Prime 63584797 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (37, 1), (47, 1), (277, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p37 (.cons p47 (.cons p277 .nil)))))) (by decide +kernel)
private theorem row1992 : Covered 1992 1993 :=
  one (certified_pair (j:=1992) (d:=123) p63584551 p63584797 (by decide +kernel))
private theorem p578621 : Nat.Prime 578621 :=
  certified_prime (a:=10) (f:=[(2, 2), (5, 1), (7, 1), (4133, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p4133 .nil)))) (by decide +kernel)
private theorem p63648311 : Nat.Prime 63648311 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (11, 1), (578621, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p578621 .nil)))) (by decide +kernel)
private theorem p48073 : Nat.Prime 48073 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (2003, 1)]) (.cons p2 (.cons p3 (.cons p2003 .nil))) (by decide +kernel)
private theorem p63648653 : Nat.Prime 63648653 :=
  certified_prime (a:=2) (f:=[(2, 2), (331, 1), (48073, 1)]) (.cons p2 (.cons p331 (.cons p48073 .nil))) (by decide +kernel)
private theorem row1993 : Covered 1993 1994 :=
  one (certified_pair (j:=1993) (d:=171) p63648311 p63648653 (by decide +kernel))
private theorem p284429 : Nat.Prime 284429 :=
  certified_prime (a:=2) (f:=[(2, 2), (211, 1), (337, 1)]) (.cons p2 (.cons p211 (.cons p337 .nil))) (by decide +kernel)
private theorem p63712097 : Nat.Prime 63712097 :=
  certified_prime (a:=3) (f:=[(2, 5), (7, 1), (284429, 1)]) (.cons p2 (.cons p7 (.cons p284429 .nil))) (by decide +kernel)
private theorem p94529 : Nat.Prime 94529 :=
  certified_prime (a:=3) (f:=[(2, 6), (7, 1), (211, 1)]) (.cons p2 (.cons p7 (.cons p211 .nil))) (by decide +kernel)
private theorem p63712547 : Nat.Prime 63712547 :=
  certified_prime (a:=2) (f:=[(2, 1), (337, 1), (94529, 1)]) (.cons p2 (.cons p337 (.cons p94529 .nil))) (by decide +kernel)
private theorem row1994 : Covered 1994 1995 :=
  one (certified_pair (j:=1994) (d:=225) p63712097 p63712547 (by decide +kernel))
private theorem p5314669 : Nat.Prime 5314669 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (211, 1), (2099, 1)]) (.cons p2 (.cons p3 (.cons p211 (.cons p2099 .nil)))) (by decide +kernel)
private theorem p63776029 : Nat.Prime 63776029 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5314669, 1)]) (.cons p2 (.cons p3 (.cons p5314669 .nil))) (by decide +kernel)
private theorem p21737 : Nat.Prime 21737 :=
  certified_prime (a:=6) (f:=[(2, 3), (11, 1), (13, 1), (19, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p19 .nil)))) (by decide +kernel)
private theorem p63776359 : Nat.Prime 63776359 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (163, 1), (21737, 1)]) (.cons p2 (.cons p3 (.cons p163 (.cons p21737 .nil)))) (by decide +kernel)
private theorem row1995 : Covered 1995 1996 :=
  one (certified_pair (j:=1995) (d:=165) p63776029 p63776359 (by decide +kernel))
private theorem p31919861 : Nat.Prime 31919861 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (23, 2), (431, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p23 (.cons p431 .nil))))) (by decide +kernel)
private theorem p63839723 : Nat.Prime 63839723 :=
  certified_prime (a:=2) (f:=[(2, 1), (31919861, 1)]) (.cons p2 (.cons p31919861 .nil)) (by decide +kernel)
private theorem p142501 : Nat.Prime 142501 :=
  certified_prime (a:=11) (f:=[(2, 2), (3, 1), (5, 4), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p3990029 : Nat.Prime 3990029 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (142501, 1)]) (.cons p2 (.cons p7 (.cons p142501 .nil))) (by decide +kernel)
private theorem p7980059 : Nat.Prime 7980059 :=
  certified_prime (a:=2) (f:=[(2, 1), (3990029, 1)]) (.cons p2 (.cons p3990029 .nil)) (by decide +kernel)
private theorem p63840473 : Nat.Prime 63840473 :=
  certified_prime (a:=3) (f:=[(2, 3), (7980059, 1)]) (.cons p2 (.cons p7980059 .nil)) (by decide +kernel)
private theorem row1996 : Covered 1996 1997 :=
  one (certified_pair (j:=1996) (d:=375) p63839723 p63840473 (by decide +kernel))
private theorem p12791 : Nat.Prime 12791 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (1279, 1)]) (.cons p2 (.cons p5 (.cons p1279 .nil))) (by decide +kernel)
private theorem p31951919 : Nat.Prime 31951919 :=
  certified_prime (a:=17) (f:=[(2, 1), (1249, 1), (12791, 1)]) (.cons p2 (.cons p1249 (.cons p12791 .nil))) (by decide +kernel)
private theorem p63903839 : Nat.Prime 63903839 :=
  certified_prime (a:=17) (f:=[(2, 1), (31951919, 1)]) (.cons p2 (.cons p31951919 .nil)) (by decide +kernel)
private theorem p39157 : Nat.Prime 39157 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (13, 1), (251, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p251 .nil)))) (by decide +kernel)
private theorem p15976057 : Nat.Prime 15976057 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (17, 1), (39157, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p39157 .nil)))) (by decide +kernel)
private theorem p63904229 : Nat.Prime 63904229 :=
  certified_prime (a:=2) (f:=[(2, 2), (15976057, 1)]) (.cons p2 (.cons p15976057 .nil)) (by decide +kernel)
private theorem row1997 : Covered 1997 1998 :=
  one (certified_pair (j:=1997) (d:=195) p63903839 p63904229 (by decide +kernel))
private theorem p15101 : Nat.Prime 15101 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (151, 1)]) (.cons p2 (.cons p5 (.cons p151 .nil))) (by decide +kernel)
private theorem p63967837 : Nat.Prime 63967837 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (353, 1), (15101, 1)]) (.cons p2 (.cons p3 (.cons p353 (.cons p15101 .nil)))) (by decide +kernel)
private theorem p3553787 : Nat.Prime 3553787 :=
  certified_prime (a:=2) (f:=[(2, 1), (73, 1), (101, 1), (241, 1)]) (.cons p2 (.cons p73 (.cons p101 (.cons p241 .nil)))) (by decide +kernel)
private theorem p63968167 : Nat.Prime 63968167 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (3553787, 1)]) (.cons p2 (.cons p3 (.cons p3553787 .nil))) (by decide +kernel)
private theorem row1998 : Covered 1998 1999 :=
  one (certified_pair (j:=1998) (d:=165) p63967837 p63968167 (by decide +kernel))
private theorem p64031951 : Nat.Prime 64031951 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 2), (53, 1), (73, 1), (331, 1)]) (.cons p2 (.cons p5 (.cons p53 (.cons p73 (.cons p331 .nil))))) (by decide +kernel)
private theorem p3253 : Nat.Prime 3253 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (271, 1)]) (.cons p2 (.cons p3 (.cons p271 .nil))) (by decide +kernel)
private theorem p64032053 : Nat.Prime 64032053 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (19, 1), (37, 1), (3253, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p37 (.cons p3253 .nil))))) (by decide +kernel)
private theorem row1999 : Covered 1999 2000 :=
  one (certified_pair (j:=1999) (d:=51) p64031951 p64032053 (by decide +kernel))
private theorem p64095809 : Nat.Prime 64095809 :=
  certified_prime (a:=3) (f:=[(2, 6), (7, 1), (173, 1), (827, 1)]) (.cons p2 (.cons p7 (.cons p173 (.cons p827 .nil)))) (by decide +kernel)
private theorem p13597 : Nat.Prime 13597 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (11, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p103 .nil)))) (by decide +kernel)
private theorem p64096259 : Nat.Prime 64096259 :=
  certified_prime (a:=2) (f:=[(2, 1), (2357, 1), (13597, 1)]) (.cons p2 (.cons p2357 (.cons p13597 .nil))) (by decide +kernel)
private theorem row2000 : Covered 2000 2001 :=
  one (certified_pair (j:=2000) (d:=225) p64095809 p64096259 (by decide +kernel))
private theorem p8101 : Nat.Prime 8101 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 4), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p486061 : Nat.Prime 486061 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (8101, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p8101 .nil)))) (by decide +kernel)
private theorem p64160053 : Nat.Prime 64160053 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (486061, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p486061 .nil)))) (by decide +kernel)
private theorem p64160143 : Nat.Prime 64160143 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (17, 1), (31, 1), (103, 1), (197, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p31 (.cons p103 (.cons p197 .nil)))))) (by decide +kernel)
private theorem row2001 : Covered 2001 2002 :=
  one (certified_pair (j:=2001) (d:=45) p64160053 p64160143 (by decide +kernel))
private theorem p58921 : Nat.Prime 58921 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 1), (491, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p491 .nil)))) (by decide +kernel)
private theorem p64223891 : Nat.Prime 64223891 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (109, 1), (58921, 1)]) (.cons p2 (.cons p5 (.cons p109 (.cons p58921 .nil)))) (by decide +kernel)
private theorem p81919 : Nat.Prime 81919 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (37, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p41 .nil)))) (by decide +kernel)
private theorem p64224497 : Nat.Prime 64224497 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 2), (81919, 1)]) (.cons p2 (.cons p7 (.cons p81919 .nil))) (by decide +kernel)
private theorem row2002 : Covered 2002 2003 :=
  one (certified_pair (j:=2002) (d:=303) p64223891 p64224497 (by decide +kernel))
private theorem p229601 : Nat.Prime 229601 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 2), (7, 1), (41, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p41 .nil)))) (by decide +kernel)
private theorem p32144141 : Nat.Prime 32144141 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (7, 1), (229601, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p229601 .nil)))) (by decide +kernel)
private theorem p64288283 : Nat.Prime 64288283 :=
  certified_prime (a:=2) (f:=[(2, 1), (32144141, 1)]) (.cons p2 (.cons p32144141 .nil)) (by decide +kernel)
private theorem p64288361 : Nat.Prime 64288361 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (29, 1), (157, 1), (353, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p157 (.cons p353 .nil))))) (by decide +kernel)
private theorem row2003 : Covered 2003 2004 :=
  one (certified_pair (j:=2003) (d:=39) p64288283 p64288361 (by decide +kernel))
private theorem p233161 : Nat.Prime 233161 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (29, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p67 .nil))))) (by decide +kernel)
private theorem p64352437 : Nat.Prime 64352437 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (23, 1), (233161, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p233161 .nil)))) (by decide +kernel)
private theorem p1217 : Nat.Prime 1217 :=
  certified_prime (a:=3) (f:=[(2, 6), (19, 1)]) (.cons p2 (.cons p19 .nil)) (by decide +kernel)
private theorem p1259 : Nat.Prime 1259 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (37, 1)]) (.cons p2 (.cons p17 (.cons p37 .nil))) (by decide +kernel)
private theorem p64352527 : Nat.Prime 64352527 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (7, 1), (1217, 1), (1259, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1217 (.cons p1259 .nil))))) (by decide +kernel)
private theorem row2004 : Covered 2004 2005 :=
  one (certified_pair (j:=2004) (d:=45) p64352437 p64352527 (by decide +kernel))
private theorem p13859 : Nat.Prime 13859 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 2), (41, 1)]) (.cons p2 (.cons p13 (.cons p41 .nil))) (by decide +kernel)
private theorem p4601189 : Nat.Prime 4601189 :=
  certified_prime (a:=2) (f:=[(2, 2), (83, 1), (13859, 1)]) (.cons p2 (.cons p83 (.cons p13859 .nil))) (by decide +kernel)
private theorem p64416647 : Nat.Prime 64416647 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (4601189, 1)]) (.cons p2 (.cons p7 (.cons p4601189 .nil))) (by decide +kernel)
private theorem p2377 : Nat.Prime 2377 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p64416701 : Nat.Prime 64416701 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 2), (271, 1), (2377, 1)]) (.cons p2 (.cons p5 (.cons p271 (.cons p2377 .nil)))) (by decide +kernel)
private theorem row2005 : Covered 2005 2006 :=
  one (certified_pair (j:=2005) (d:=27) p64416647 p64416701 (by decide +kernel))
private theorem p1343351 : Nat.Prime 1343351 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (67, 1), (401, 1)]) (.cons p2 (.cons p5 (.cons p67 (.cons p401 .nil)))) (by decide +kernel)
private theorem p16120213 : Nat.Prime 16120213 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1343351, 1)]) (.cons p2 (.cons p3 (.cons p1343351 .nil))) (by decide +kernel)
private theorem p64480853 : Nat.Prime 64480853 :=
  certified_prime (a:=2) (f:=[(2, 2), (16120213, 1)]) (.cons p2 (.cons p16120213 .nil)) (by decide +kernel)
private theorem p4007 : Nat.Prime 4007 :=
  certified_prime (a:=5) (f:=[(2, 1), (2003, 1)]) (.cons p2 (.cons p2003 .nil)) (by decide +kernel)
private theorem p216379 : Nat.Prime 216379 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (4007, 1)]) (.cons p2 (.cons p3 (.cons p4007 .nil))) (by decide +kernel)
private theorem p64480943 : Nat.Prime 64480943 :=
  certified_prime (a:=5) (f:=[(2, 1), (149, 1), (216379, 1)]) (.cons p2 (.cons p149 (.cons p216379 .nil))) (by decide +kernel)
private theorem row2006 : Covered 2006 2007 :=
  one (certified_pair (j:=2006) (d:=45) p64480853 p64480943 (by decide +kernel))
private theorem p64545001 : Nat.Prime 64545001 :=
  certified_prime (a:=28) (f:=[(2, 3), (3, 1), (5, 4), (13, 1), (331, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p331 .nil))))) (by decide +kernel)
private theorem p64033 : Nat.Prime 64033 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (23, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p29 .nil)))) (by decide +kernel)
private theorem p1536793 : Nat.Prime 1536793 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (64033, 1)]) (.cons p2 (.cons p3 (.cons p64033 .nil))) (by decide +kernel)
private theorem p64545307 : Nat.Prime 64545307 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (1536793, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1536793 .nil)))) (by decide +kernel)
private theorem row2007 : Covered 2007 2008 :=
  one (certified_pair (j:=2007) (d:=153) p64545001 p64545307 (by decide +kernel))
private theorem p3833 : Nat.Prime 3833 :=
  certified_prime (a:=3) (f:=[(2, 3), (479, 1)]) (.cons p2 (.cons p479 .nil)) (by decide +kernel)
private theorem p329639 : Nat.Prime 329639 :=
  certified_prime (a:=7) (f:=[(2, 1), (43, 1), (3833, 1)]) (.cons p2 (.cons p43 (.cons p3833 .nil))) (by decide +kernel)
private theorem p659279 : Nat.Prime 659279 :=
  certified_prime (a:=11) (f:=[(2, 1), (329639, 1)]) (.cons p2 (.cons p329639 .nil)) (by decide +kernel)
private theorem p64609343 : Nat.Prime 64609343 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 2), (659279, 1)]) (.cons p2 (.cons p7 (.cons p659279 .nil))) (by decide +kernel)
private theorem p3230477 : Nat.Prime 3230477 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (47507, 1)]) (.cons p2 (.cons p17 (.cons p47507 .nil))) (by decide +kernel)
private theorem p64609541 : Nat.Prime 64609541 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (3230477, 1)]) (.cons p2 (.cons p5 (.cons p3230477 .nil))) (by decide +kernel)
private theorem row2008 : Covered 2008 2009 :=
  one (certified_pair (j:=2008) (d:=99) p64609343 p64609541 (by decide +kernel))
private theorem p230977 : Nat.Prime 230977 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 2), (401, 1)]) (.cons p2 (.cons p3 (.cons p401 .nil))) (by decide +kernel)
private theorem p64673561 : Nat.Prime 64673561 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (7, 1), (230977, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p230977 .nil)))) (by decide +kernel)
private theorem p32336981 : Nat.Prime 32336981 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (13, 1), (277, 1), (449, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p277 (.cons p449 .nil))))) (by decide +kernel)
private theorem p64673963 : Nat.Prime 64673963 :=
  certified_prime (a:=2) (f:=[(2, 1), (32336981, 1)]) (.cons p2 (.cons p32336981 .nil)) (by decide +kernel)
private theorem row2009 : Covered 2009 2010 :=
  one (certified_pair (j:=2009) (d:=201) p64673561 p64673963 (by decide +kernel))
private theorem p567877 : Nat.Prime 567877 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (37, 1), (1279, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p1279 .nil)))) (by decide +kernel)
private theorem p64737979 : Nat.Prime 64737979 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (19, 1), (567877, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p567877 .nil)))) (by decide +kernel)
private theorem p64738249 : Nat.Prime 64738249 :=
  certified_prime (a:=23) (f:=[(2, 3), (3, 1), (443, 1), (6089, 1)]) (.cons p2 (.cons p3 (.cons p443 (.cons p6089 .nil)))) (by decide +kernel)
private theorem row2010 : Covered 2010 2011 :=
  one (certified_pair (j:=2010) (d:=135) p64737979 p64738249 (by decide +kernel))
private theorem p6971 : Nat.Prime 6971 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (17, 1), (41, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p41 .nil)))) (by decide +kernel)
private theorem p2314373 : Nat.Prime 2314373 :=
  certified_prime (a:=2) (f:=[(2, 2), (83, 1), (6971, 1)]) (.cons p2 (.cons p83 (.cons p6971 .nil))) (by decide +kernel)
private theorem p4628747 : Nat.Prime 4628747 :=
  certified_prime (a:=2) (f:=[(2, 1), (2314373, 1)]) (.cons p2 (.cons p2314373 .nil)) (by decide +kernel)
private theorem p64802459 : Nat.Prime 64802459 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (4628747, 1)]) (.cons p2 (.cons p7 (.cons p4628747 .nil))) (by decide +kernel)
private theorem p12637 : Nat.Prime 12637 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 5), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p64802537 : Nat.Prime 64802537 :=
  certified_prime (a:=3) (f:=[(2, 3), (641, 1), (12637, 1)]) (.cons p2 (.cons p641 (.cons p12637 .nil))) (by decide +kernel)
private theorem row2011 : Covered 2011 2012 :=
  one (certified_pair (j:=2011) (d:=39) p64802459 p64802537 (by decide +kernel))
private theorem p3137 : Nat.Prime 3137 :=
  certified_prime (a:=3) (f:=[(2, 6), (7, 2)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p64866887 : Nat.Prime 64866887 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 2), (211, 1), (3137, 1)]) (.cons p2 (.cons p7 (.cons p211 (.cons p3137 .nil)))) (by decide +kernel)
private theorem p3243347 : Nat.Prime 3243347 :=
  certified_prime (a:=2) (f:=[(2, 1), (37, 1), (41, 1), (1069, 1)]) (.cons p2 (.cons p37 (.cons p41 (.cons p1069 .nil)))) (by decide +kernel)
private theorem p64866941 : Nat.Prime 64866941 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (3243347, 1)]) (.cons p2 (.cons p5 (.cons p3243347 .nil))) (by decide +kernel)
private theorem row2012 : Covered 2012 2013 :=
  one (certified_pair (j:=2012) (d:=27) p64866887 p64866941 (by decide +kernel))
private theorem p50101 : Nat.Prime 50101 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 2), (167, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p167 .nil)))) (by decide +kernel)
private theorem p64930897 : Nat.Prime 64930897 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 4), (50101, 1)]) (.cons p2 (.cons p3 (.cons p50101 .nil))) (by decide +kernel)
private theorem p1082197 : Nat.Prime 1082197 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (23, 1), (1307, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p1307 .nil)))) (by decide +kernel)
private theorem p10821971 : Nat.Prime 10821971 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (1082197, 1)]) (.cons p2 (.cons p5 (.cons p1082197 .nil))) (by decide +kernel)
private theorem p64931827 : Nat.Prime 64931827 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (10821971, 1)]) (.cons p2 (.cons p3 (.cons p10821971 .nil))) (by decide +kernel)
private theorem row2013 : Covered 2013 2014 :=
  one (certified_pair (j:=2013) (d:=465) p64930897 p64931827 (by decide +kernel))
private theorem p47581 : Nat.Prime 47581 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (13, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p61 .nil))))) (by decide +kernel)
private theorem p64995647 : Nat.Prime 64995647 :=
  certified_prime (a:=5) (f:=[(2, 1), (683, 1), (47581, 1)]) (.cons p2 (.cons p683 (.cons p47581 .nil))) (by decide +kernel)
private theorem p10181 : Nat.Prime 10181 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (509, 1)]) (.cons p2 (.cons p5 (.cons p509 .nil))) (by decide +kernel)
private theorem p122173 : Nat.Prime 122173 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (10181, 1)]) (.cons p2 (.cons p3 (.cons p10181 .nil))) (by decide +kernel)
private theorem p64996037 : Nat.Prime 64996037 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (19, 1), (122173, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p122173 .nil)))) (by decide +kernel)
private theorem row2014 : Covered 2014 2015 :=
  one (certified_pair (j:=2014) (d:=195) p64995647 p64996037 (by decide +kernel))
private theorem p67211 : Nat.Prime 67211 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (13, 1), (47, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p13 (.cons p47 .nil))))) (by decide +kernel)
private theorem p65060249 : Nat.Prime 65060249 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 2), (67211, 1)]) (.cons p2 (.cons p11 (.cons p67211 .nil))) (by decide +kernel)
private theorem p2243 : Nat.Prime 2243 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (59, 1)]) (.cons p2 (.cons p19 (.cons p59 .nil))) (by decide +kernel)
private theorem p2417 : Nat.Prime 2417 :=
  certified_prime (a:=3) (f:=[(2, 4), (151, 1)]) (.cons p2 (.cons p151 .nil)) (by decide +kernel)
private theorem p14503 : Nat.Prime 14503 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (2417, 1)]) (.cons p2 (.cons p3 (.cons p2417 .nil))) (by decide +kernel)
private theorem p65060459 : Nat.Prime 65060459 :=
  certified_prime (a:=2) (f:=[(2, 1), (2243, 1), (14503, 1)]) (.cons p2 (.cons p2243 (.cons p14503 .nil))) (by decide +kernel)
private theorem row2015 : Covered 2015 2016 :=
  one (certified_pair (j:=2015) (d:=105) p65060249 p65060459 (by decide +kernel))
private theorem p7103 : Nat.Prime 7103 :=
  certified_prime (a:=5) (f:=[(2, 1), (53, 1), (67, 1)]) (.cons p2 (.cons p53 (.cons p67 .nil))) (by decide +kernel)
private theorem p14207 : Nat.Prime 14207 :=
  certified_prime (a:=5) (f:=[(2, 1), (7103, 1)]) (.cons p2 (.cons p7103 .nil)) (by decide +kernel)
private theorem p65124889 : Nat.Prime 65124889 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (191, 1), (14207, 1)]) (.cons p2 (.cons p3 (.cons p191 (.cons p14207 .nil)))) (by decide +kernel)
private theorem p65124907 : Nat.Prime 65124907 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (73, 1), (1931, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p73 (.cons p1931 .nil)))))) (by decide +kernel)
private theorem row2016 : Covered 2016 2017 :=
  one (certified_pair (j:=2016) (d:=9) p65124889 p65124907 (by decide +kernel))
private theorem p5081 : Nat.Prime 5081 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (127, 1)]) (.cons p2 (.cons p5 (.cons p127 .nil))) (by decide +kernel)
private theorem p65189231 : Nat.Prime 65189231 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (1283, 1), (5081, 1)]) (.cons p2 (.cons p5 (.cons p1283 (.cons p5081 .nil)))) (by decide +kernel)
private theorem p77239 : Nat.Prime 77239 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (613, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p613 .nil)))) (by decide +kernel)
private theorem p65189717 : Nat.Prime 65189717 :=
  certified_prime (a:=2) (f:=[(2, 2), (211, 1), (77239, 1)]) (.cons p2 (.cons p211 (.cons p77239 .nil))) (by decide +kernel)
private theorem row2017 : Covered 2017 2018 :=
  one (certified_pair (j:=2017) (d:=243) p65189231 p65189717 (by decide +kernel))
private theorem p70621 : Nat.Prime 70621 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (11, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p107 .nil))))) (by decide +kernel)
private theorem p2966083 : Nat.Prime 2966083 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (70621, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p70621 .nil)))) (by decide +kernel)
private theorem p65253827 : Nat.Prime 65253827 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (2966083, 1)]) (.cons p2 (.cons p11 (.cons p2966083 .nil))) (by decide +kernel)
private theorem p65254337 : Nat.Prime 65254337 :=
  certified_prime (a:=3) (f:=[(2, 6), (7, 1), (113, 1), (1289, 1)]) (.cons p2 (.cons p7 (.cons p113 (.cons p1289 .nil)))) (by decide +kernel)
private theorem row2018 : Covered 2018 2019 :=
  one (certified_pair (j:=2018) (d:=255) p65253827 p65254337 (by decide +kernel))
private theorem p76129 : Nat.Prime 76129 :=
  certified_prime (a:=17) (f:=[(2, 5), (3, 1), (13, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p61 .nil)))) (by decide +kernel)
private theorem p65318683 : Nat.Prime 65318683 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (11, 1), (13, 1), (76129, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p76129 .nil))))) (by decide +kernel)
private theorem p65318761 : Nat.Prime 65318761 :=
  certified_prime (a:=19) (f:=[(2, 3), (3, 2), (5, 1), (13, 1), (17, 1), (821, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p17 (.cons p821 .nil)))))) (by decide +kernel)
private theorem row2019 : Covered 2019 2020 :=
  one (certified_pair (j:=2019) (d:=39) p65318683 p65318761 (by decide +kernel))
private theorem p40063 : Nat.Prime 40063 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (607, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p607 .nil)))) (by decide +kernel)
private theorem p160253 : Nat.Prime 160253 :=
  certified_prime (a:=2) (f:=[(2, 2), (40063, 1)]) (.cons p2 (.cons p40063 .nil)) (by decide +kernel)
private theorem p16345807 : Nat.Prime 16345807 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (17, 1), (160253, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p160253 .nil)))) (by decide +kernel)
private theorem p65383229 : Nat.Prime 65383229 :=
  certified_prime (a:=2) (f:=[(2, 2), (16345807, 1)]) (.cons p2 (.cons p16345807 .nil)) (by decide +kernel)
private theorem p65383559 : Nat.Prime 65383559 :=
  certified_prime (a:=13) (f:=[(2, 1), (67, 1), (409, 1), (1193, 1)]) (.cons p2 (.cons p67 (.cons p409 (.cons p1193 .nil)))) (by decide +kernel)
private theorem row2020 : Covered 2020 2021 :=
  one (certified_pair (j:=2020) (d:=165) p65383229 p65383559 (by decide +kernel))
private theorem p962471 : Nat.Prime 962471 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (109, 1), (883, 1)]) (.cons p2 (.cons p5 (.cons p109 (.cons p883 .nil)))) (by decide +kernel)
private theorem p65448029 : Nat.Prime 65448029 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (962471, 1)]) (.cons p2 (.cons p17 (.cons p962471 .nil))) (by decide +kernel)
private theorem p2801 : Nat.Prime 2801 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 2), (7, 1)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p65448167 : Nat.Prime 65448167 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (1669, 1), (2801, 1)]) (.cons p2 (.cons p7 (.cons p1669 (.cons p2801 .nil)))) (by decide +kernel)
private theorem row2021 : Covered 2021 2022 :=
  one (certified_pair (j:=2021) (d:=69) p65448029 p65448167 (by decide +kernel))
private theorem p909899 : Nat.Prime 909899 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (59, 1), (701, 1)]) (.cons p2 (.cons p11 (.cons p59 (.cons p701 .nil)))) (by decide +kernel)
private theorem p65512729 : Nat.Prime 65512729 :=
  certified_prime (a:=31) (f:=[(2, 3), (3, 2), (909899, 1)]) (.cons p2 (.cons p3 (.cons p909899 .nil))) (by decide +kernel)
private theorem p8537 : Nat.Prime 8537 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (97, 1)]) (.cons p2 (.cons p11 (.cons p97 .nil))) (by decide +kernel)
private theorem p65512939 : Nat.Prime 65512939 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1279, 1), (8537, 1)]) (.cons p2 (.cons p3 (.cons p1279 (.cons p8537 .nil)))) (by decide +kernel)
private theorem row2022 : Covered 2022 2023 :=
  one (certified_pair (j:=2022) (d:=105) p65512729 p65512939 (by decide +kernel))
private theorem p862861 : Nat.Prime 862861 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (5, 1), (73, 1), (197, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p73 (.cons p197 .nil))))) (by decide +kernel)
private theorem p65577437 : Nat.Prime 65577437 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (862861, 1)]) (.cons p2 (.cons p19 (.cons p862861 .nil))) (by decide +kernel)
private theorem p907 : Nat.Prime 907 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p151 .nil))) (by decide +kernel)
private theorem p5443 : Nat.Prime 5443 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (907, 1)]) (.cons p2 (.cons p3 (.cons p907 .nil))) (by decide +kernel)
private theorem p130633 : Nat.Prime 130633 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (5443, 1)]) (.cons p2 (.cons p3 (.cons p5443 .nil))) (by decide +kernel)
private theorem p65577767 : Nat.Prime 65577767 :=
  certified_prime (a:=5) (f:=[(2, 1), (251, 1), (130633, 1)]) (.cons p2 (.cons p251 (.cons p130633 .nil))) (by decide +kernel)
private theorem row2023 : Covered 2023 2024 :=
  one (certified_pair (j:=2023) (d:=165) p65577437 p65577767 (by decide +kernel))
private theorem p65642303 : Nat.Prime 65642303 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (19, 1), (53, 1), (2963, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p53 (.cons p2963 .nil))))) (by decide +kernel)
private theorem p65642501 : Nat.Prime 65642501 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 4), (7, 1), (11, 2), (31, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p31 .nil))))) (by decide +kernel)
private theorem row2024 : Covered 2024 2025 :=
  one (certified_pair (j:=2024) (d:=99) p65642303 p65642501 (by decide +kernel))
private theorem p142223 : Nat.Prime 142223 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (47, 1), (89, 1)]) (.cons p2 (.cons p17 (.cons p47 (.cons p89 .nil)))) (by decide +kernel)
private theorem p65707027 : Nat.Prime 65707027 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (142223, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p142223 .nil))))) (by decide +kernel)
private theorem p6367 : Nat.Prime 6367 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1061, 1)]) (.cons p2 (.cons p3 (.cons p1061 .nil))) (by decide +kernel)
private theorem p65707441 : Nat.Prime 65707441 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (5, 1), (43, 1), (6367, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43 (.cons p6367 .nil))))) (by decide +kernel)
private theorem row2025 : Covered 2025 2026 :=
  one (certified_pair (j:=2025) (d:=207) p65707027 p65707441 (by decide +kernel))
private theorem p16442983 : Nat.Prime 16442983 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (463, 1), (1973, 1)]) (.cons p2 (.cons p3 (.cons p463 (.cons p1973 .nil)))) (by decide +kernel)
private theorem p65771933 : Nat.Prime 65771933 :=
  certified_prime (a:=2) (f:=[(2, 2), (16442983, 1)]) (.cons p2 (.cons p16442983 .nil)) (by decide +kernel)
private theorem p7727 : Nat.Prime 7727 :=
  certified_prime (a:=5) (f:=[(2, 1), (3863, 1)]) (.cons p2 (.cons p3863 .nil)) (by decide +kernel)
private theorem p1730849 : Nat.Prime 1730849 :=
  certified_prime (a:=3) (f:=[(2, 5), (7, 1), (7727, 1)]) (.cons p2 (.cons p7 (.cons p7727 .nil))) (by decide +kernel)
private theorem p65772263 : Nat.Prime 65772263 :=
  certified_prime (a:=7) (f:=[(2, 1), (19, 1), (1730849, 1)]) (.cons p2 (.cons p19 (.cons p1730849 .nil))) (by decide +kernel)
private theorem row2026 : Covered 2026 2027 :=
  one (certified_pair (j:=2026) (d:=165) p65771933 p65772263 (by decide +kernel))
private theorem p65836481 : Nat.Prime 65836481 :=
  certified_prime (a:=6) (f:=[(2, 6), (5, 1), (233, 1), (883, 1)]) (.cons p2 (.cons p5 (.cons p233 (.cons p883 .nil)))) (by decide +kernel)
private theorem p100057 : Nat.Prime 100057 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (11, 1), (379, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p379 .nil)))) (by decide +kernel)
private theorem p65837507 : Nat.Prime 65837507 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (47, 1), (100057, 1)]) (.cons p2 (.cons p7 (.cons p47 (.cons p100057 .nil)))) (by decide +kernel)
private theorem row2027 : Covered 2027 2028 :=
  one (certified_pair (j:=2027) (d:=513) p65836481 p65837507 (by decide +kernel))
private theorem p35317 : Nat.Prime 35317 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 4), (109, 1)]) (.cons p2 (.cons p3 (.cons p109 .nil))) (by decide +kernel)
private theorem p65901523 : Nat.Prime 65901523 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (311, 1), (35317, 1)]) (.cons p2 (.cons p3 (.cons p311 (.cons p35317 .nil)))) (by decide +kernel)
private theorem p65902321 : Nat.Prime 65902321 :=
  certified_prime (a:=23) (f:=[(2, 4), (3, 2), (5, 1), (11, 1), (53, 1), (157, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p53 (.cons p157 .nil)))))) (by decide +kernel)
private theorem row2028 : Covered 2028 2029 :=
  one (certified_pair (j:=2028) (d:=399) p65901523 p65902321 (by decide +kernel))
private theorem p499747 : Nat.Prime 499747 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (43, 1), (149, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p43 (.cons p149 .nil))))) (by decide +kernel)
private theorem p2998483 : Nat.Prime 2998483 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (499747, 1)]) (.cons p2 (.cons p3 (.cons p499747 .nil))) (by decide +kernel)
private theorem p65966627 : Nat.Prime 65966627 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (2998483, 1)]) (.cons p2 (.cons p11 (.cons p2998483 .nil))) (by decide +kernel)
private theorem p4783 : Nat.Prime 4783 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (797, 1)]) (.cons p2 (.cons p3 (.cons p797 .nil))) (by decide +kernel)
private theorem p65967137 : Nat.Prime 65967137 :=
  certified_prime (a:=3) (f:=[(2, 5), (431, 1), (4783, 1)]) (.cons p2 (.cons p431 (.cons p4783 .nil))) (by decide +kernel)
private theorem row2029 : Covered 2029 2030 :=
  one (certified_pair (j:=2029) (d:=255) p65966627 p65967137 (by decide +kernel))
private theorem p66031841 : Nat.Prime 66031841 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (7, 1), (19, 1), (29, 1), (107, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p19 (.cons p29 (.cons p107 .nil)))))) (by decide +kernel)
private theorem p2063497 : Nat.Prime 2063497 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (127, 1), (677, 1)]) (.cons p2 (.cons p3 (.cons p127 (.cons p677 .nil)))) (by decide +kernel)
private theorem p33015953 : Nat.Prime 33015953 :=
  certified_prime (a:=3) (f:=[(2, 4), (2063497, 1)]) (.cons p2 (.cons p2063497 .nil)) (by decide +kernel)
private theorem p66031907 : Nat.Prime 66031907 :=
  certified_prime (a:=2) (f:=[(2, 1), (33015953, 1)]) (.cons p2 (.cons p33015953 .nil)) (by decide +kernel)
private theorem row2030 : Covered 2030 2031 :=
  one (certified_pair (j:=2030) (d:=33) p66031841 p66031907 (by decide +kernel))
private theorem p66096757 : Nat.Prime 66096757 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 3), (11, 1), (23, 1), (41, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p23 (.cons p41 (.cons p59 .nil)))))) (by decide +kernel)
private theorem p6449 : Nat.Prime 6449 :=
  certified_prime (a:=3) (f:=[(2, 4), (13, 1), (31, 1)]) (.cons p2 (.cons p13 (.cons p31 .nil))) (by decide +kernel)
private theorem p12899 : Nat.Prime 12899 :=
  certified_prime (a:=2) (f:=[(2, 1), (6449, 1)]) (.cons p2 (.cons p6449 .nil)) (by decide +kernel)
private theorem p25799 : Nat.Prime 25799 :=
  certified_prime (a:=7) (f:=[(2, 1), (12899, 1)]) (.cons p2 (.cons p12899 .nil)) (by decide +kernel)
private theorem p66097039 : Nat.Prime 66097039 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (61, 1), (25799, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p61 (.cons p25799 .nil))))) (by decide +kernel)
private theorem row2031 : Covered 2031 2032 :=
  one (certified_pair (j:=2031) (d:=141) p66096757 p66097039 (by decide +kernel))
private theorem p66161687 : Nat.Prime 66161687 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (601, 1), (2897, 1)]) (.cons p2 (.cons p19 (.cons p601 (.cons p2897 .nil)))) (by decide +kernel)
private theorem p66162221 : Nat.Prime 66162221 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (647, 1), (5113, 1)]) (.cons p2 (.cons p5 (.cons p647 (.cons p5113 .nil)))) (by decide +kernel)
private theorem row2032 : Covered 2032 2033 :=
  one (certified_pair (j:=2032) (d:=267) p66161687 p66162221 (by decide +kernel))
private theorem p13417 : Nat.Prime 13417 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (13, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p43 .nil)))) (by decide +kernel)
private theorem p66226313 : Nat.Prime 66226313 :=
  certified_prime (a:=3) (f:=[(2, 3), (617, 1), (13417, 1)]) (.cons p2 (.cons p617 (.cons p13417 .nil))) (by decide +kernel)
private theorem p946111 : Nat.Prime 946111 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (47, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p47 (.cons p61 .nil)))))) (by decide +kernel)
private theorem p66227771 : Nat.Prime 66227771 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (7, 1), (946111, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p946111 .nil)))) (by decide +kernel)
private theorem row2033 : Covered 2033 2034 :=
  one (certified_pair (j:=2033) (d:=729) p66226313 p66227771 (by decide +kernel))
private theorem p117539 : Nat.Prime 117539 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (3457, 1)]) (.cons p2 (.cons p17 (.cons p3457 .nil))) (by decide +kernel)
private theorem p66291997 : Nat.Prime 66291997 :=
  certified_prime (a:=11) (f:=[(2, 2), (3, 1), (47, 1), (117539, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p117539 .nil)))) (by decide +kernel)
private theorem p66292327 : Nat.Prime 66292327 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (41, 1), (43, 1), (2089, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p43 (.cons p2089 .nil))))) (by decide +kernel)
private theorem row2034 : Covered 2034 2035 :=
  one (certified_pair (j:=2034) (d:=165) p66291997 p66292327 (by decide +kernel))
private theorem p66357251 : Nat.Prime 66357251 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 3), (433, 1), (613, 1)]) (.cons p2 (.cons p5 (.cons p433 (.cons p613 .nil)))) (by decide +kernel)
private theorem p32401 : Nat.Prime 32401 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 4), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p518417 : Nat.Prime 518417 :=
  certified_prime (a:=3) (f:=[(2, 4), (32401, 1)]) (.cons p2 (.cons p32401 .nil)) (by decide +kernel)
private theorem p66357377 : Nat.Prime 66357377 :=
  certified_prime (a:=3) (f:=[(2, 7), (518417, 1)]) (.cons p2 (.cons p518417 .nil)) (by decide +kernel)
private theorem row2035 : Covered 2035 2036 :=
  one (certified_pair (j:=2035) (d:=63) p66357251 p66357377 (by decide +kernel))
private theorem p10597 : Nat.Prime 10597 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (883, 1)]) (.cons p2 (.cons p3 (.cons p883 .nil))) (by decide +kernel)
private theorem p66421997 : Nat.Prime 66421997 :=
  certified_prime (a:=2) (f:=[(2, 2), (1567, 1), (10597, 1)]) (.cons p2 (.cons p1567 (.cons p10597 .nil))) (by decide +kernel)
private theorem p61961 : Nat.Prime 61961 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (1549, 1)]) (.cons p2 (.cons p5 (.cons p1549 .nil))) (by decide +kernel)
private theorem p123923 : Nat.Prime 123923 :=
  certified_prime (a:=2) (f:=[(2, 1), (61961, 1)]) (.cons p2 (.cons p61961 .nil)) (by decide +kernel)
private theorem p247847 : Nat.Prime 247847 :=
  certified_prime (a:=5) (f:=[(2, 1), (123923, 1)]) (.cons p2 (.cons p123923 .nil)) (by decide +kernel)
private theorem p33211499 : Nat.Prime 33211499 :=
  certified_prime (a:=2) (f:=[(2, 1), (67, 1), (247847, 1)]) (.cons p2 (.cons p67 (.cons p247847 .nil))) (by decide +kernel)
private theorem p66422999 : Nat.Prime 66422999 :=
  certified_prime (a:=11) (f:=[(2, 1), (33211499, 1)]) (.cons p2 (.cons p33211499 .nil)) (by decide +kernel)
private theorem row2036 : Covered 2036 2037 :=
  one (certified_pair (j:=2036) (d:=501) p66421997 p66422999 (by decide +kernel))
private theorem p27361 : Nat.Prime 27361 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 2), (5, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p66487231 : Nat.Prime 66487231 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 5), (5, 1), (27361, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p27361 .nil)))) (by decide +kernel)
private theorem p5540683 : Nat.Prime 5540683 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (29, 1), (4549, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 (.cons p4549 .nil))))) (by decide +kernel)
private theorem p66488197 : Nat.Prime 66488197 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5540683, 1)]) (.cons p2 (.cons p3 (.cons p5540683 .nil))) (by decide +kernel)
private theorem row2037 : Covered 2037 2038 :=
  one (certified_pair (j:=2037) (d:=483) p66487231 p66488197 (by decide +kernel))
private theorem p66552821 : Nat.Prime 66552821 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (19, 1), (43, 1), (4073, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p43 (.cons p4073 .nil))))) (by decide +kernel)
private theorem p432163 : Nat.Prime 432163 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (53, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p151 .nil)))) (by decide +kernel)
private theorem p66553103 : Nat.Prime 66553103 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (11, 1), (432163, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p432163 .nil)))) (by decide +kernel)
private theorem row2038 : Covered 2038 2039 :=
  one (certified_pair (j:=2038) (d:=141) p66552821 p66553103 (by decide +kernel))
private theorem p19121 : Nat.Prime 19121 :=
  certified_prime (a:=6) (f:=[(2, 4), (5, 1), (239, 1)]) (.cons p2 (.cons p5 (.cons p239 .nil))) (by decide +kernel)
private theorem p33308783 : Nat.Prime 33308783 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (67, 1), (19121, 1)]) (.cons p2 (.cons p13 (.cons p67 (.cons p19121 .nil)))) (by decide +kernel)
private theorem p66617567 : Nat.Prime 66617567 :=
  certified_prime (a:=5) (f:=[(2, 1), (33308783, 1)]) (.cons p2 (.cons p33308783 .nil)) (by decide +kernel)
private theorem p6311 : Nat.Prime 6311 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (631, 1)]) (.cons p2 (.cons p5 (.cons p631 .nil))) (by decide +kernel)
private theorem p66618917 : Nat.Prime 66618917 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (13, 1), (29, 1), (6311, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p29 (.cons p6311 .nil))))) (by decide +kernel)
private theorem row2039 : Covered 2039 2040 :=
  one (certified_pair (j:=2039) (d:=675) p66617567 p66618917 (by decide +kernel))
private theorem p2437 : Nat.Prime 2437 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 .nil)))) (by decide +kernel)
private theorem p9749 : Nat.Prime 9749 :=
  certified_prime (a:=2) (f:=[(2, 2), (2437, 1)]) (.cons p2 (.cons p2437 .nil)) (by decide +kernel)
private theorem p292471 : Nat.Prime 292471 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (9749, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p9749 .nil)))) (by decide +kernel)
private theorem p66683389 : Nat.Prime 66683389 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (19, 1), (292471, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p292471 .nil)))) (by decide +kernel)
private theorem p18523 : Nat.Prime 18523 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (7, 3)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p74093 : Nat.Prime 74093 :=
  certified_prime (a:=2) (f:=[(2, 2), (18523, 1)]) (.cons p2 (.cons p18523 .nil)) (by decide +kernel)
private theorem p3704651 : Nat.Prime 3704651 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (74093, 1)]) (.cons p2 (.cons p5 (.cons p74093 .nil))) (by decide +kernel)
private theorem p66683719 : Nat.Prime 66683719 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (3704651, 1)]) (.cons p2 (.cons p3 (.cons p3704651 .nil))) (by decide +kernel)
private theorem row2040 : Covered 2040 2041 :=
  one (certified_pair (j:=2040) (d:=165) p66683389 p66683719 (by decide +kernel))
private theorem p66748709 : Nat.Prime 66748709 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (421, 1), (3049, 1)]) (.cons p2 (.cons p13 (.cons p421 (.cons p3049 .nil)))) (by decide +kernel)
private theorem p66749087 : Nat.Prime 66749087 :=
  certified_prime (a:=5) (f:=[(2, 1), (3137, 1), (10639, 1)]) (.cons p2 (.cons p3137 (.cons p10639 .nil))) (by decide +kernel)
private theorem row2041 : Covered 2041 2042 :=
  one (certified_pair (j:=2041) (d:=189) p66748709 p66749087 (by decide +kernel))
private theorem p6681427 : Nat.Prime 6681427 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (19, 1), (29, 1), (43, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p29 (.cons p43 (.cons p47 .nil)))))) (by decide +kernel)
private theorem p66814271 : Nat.Prime 66814271 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 1), (6681427, 1)]) (.cons p2 (.cons p5 (.cons p6681427 .nil))) (by decide +kernel)
private theorem p66814277 : Nat.Prime 66814277 :=
  certified_prime (a:=2) (f:=[(2, 2), (61, 2), (67, 2)]) (.cons p2 (.cons p61 (.cons p67 .nil))) (by decide +kernel)
private theorem row2042 : Covered 2042 2043 :=
  one (certified_pair (j:=2042) (d:=3) p66814271 p66814277 (by decide +kernel))
private theorem p237161 : Nat.Prime 237161 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (7, 2), (11, 2)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p66879403 : Nat.Prime 66879403 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (47, 1), (237161, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p237161 .nil)))) (by decide +kernel)
private theorem p66879961 : Nat.Prime 66879961 :=
  certified_prime (a:=26) (f:=[(2, 3), (3, 1), (5, 1), (7, 1), (103, 1), (773, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p103 (.cons p773 .nil)))))) (by decide +kernel)
private theorem row2043 : Covered 2043 2044 :=
  one (certified_pair (j:=2043) (d:=279) p66879403 p66879961 (by decide +kernel))
private theorem p28463 : Nat.Prime 28463 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (19, 1), (107, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p107 .nil)))) (by decide +kernel)
private theorem p8368123 : Nat.Prime 8368123 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 2), (28463, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p28463 .nil)))) (by decide +kernel)
private theorem p33472493 : Nat.Prime 33472493 :=
  certified_prime (a:=2) (f:=[(2, 2), (8368123, 1)]) (.cons p2 (.cons p8368123 .nil)) (by decide +kernel)
private theorem p66944987 : Nat.Prime 66944987 :=
  certified_prime (a:=2) (f:=[(2, 1), (33472493, 1)]) (.cons p2 (.cons p33472493 .nil)) (by decide +kernel)
private theorem p9413 : Nat.Prime 9413 :=
  certified_prime (a:=3) (f:=[(2, 2), (13, 1), (181, 1)]) (.cons p2 (.cons p13 (.cons p181 .nil))) (by decide +kernel)
private theorem p66945257 : Nat.Prime 66945257 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (127, 1), (9413, 1)]) (.cons p2 (.cons p7 (.cons p127 (.cons p9413 .nil)))) (by decide +kernel)
private theorem row2044 : Covered 2044 2045 :=
  one (certified_pair (j:=2044) (d:=135) p66944987 p66945257 (by decide +kernel))
private theorem p67010417 : Nat.Prime 67010417 :=
  certified_prime (a:=3) (f:=[(2, 4), (11, 1), (19, 1), (29, 1), (691, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p29 (.cons p691 .nil))))) (by decide +kernel)
private theorem p67010771 : Nat.Prime 67010771 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (17, 1), (43, 1), (89, 1), (103, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p43 (.cons p89 (.cons p103 .nil)))))) (by decide +kernel)
private theorem row2045 : Covered 2045 2046 :=
  one (certified_pair (j:=2045) (d:=177) p67010417 p67010771 (by decide +kernel))
private theorem p67075933 : Nat.Prime 67075933 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (11, 1), (229, 1), (317, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p229 (.cons p317 .nil)))))) (by decide +kernel)
private theorem p12547 : Nat.Prime 12547 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (17, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p41 .nil)))) (by decide +kernel)
private theorem p67076263 : Nat.Prime 67076263 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 5), (11, 1), (12547, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p12547 .nil)))) (by decide +kernel)
private theorem row2046 : Covered 2046 2047 :=
  one (certified_pair (j:=2046) (d:=165) p67075933 p67076263 (by decide +kernel))
private theorem p67141631 : Nat.Prime 67141631 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (19, 1), (313, 1), (1129, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p313 (.cons p1129 .nil))))) (by decide +kernel)
private theorem p67141637 : Nat.Prime 67141637 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 2), (241, 2)]) (.cons p2 (.cons p17 (.cons p241 .nil))) (by decide +kernel)
private theorem row2047 : Covered 2047 2048 :=
  one (certified_pair (j:=2047) (d:=3) p67141631 p67141637 (by decide +kernel))

theorem block1536 : Covered 1536 2048 :=
  (join (join (join (join (join (join (join (join (join row1536 row1537) (join row1538 row1539)) (join (join row1540 row1541) (join row1542 row1543))) (join (join (join row1544 row1545) (join row1546 row1547)) (join (join row1548 row1549) (join row1550 row1551)))) (join (join (join (join row1552 row1553) (join row1554 row1555)) (join (join row1556 row1557) (join row1558 row1559))) (join (join (join row1560 row1561) (join row1562 row1563)) (join (join row1564 row1565) (join row1566 row1567))))) (join (join (join (join (join row1568 row1569) (join row1570 row1571)) (join (join row1572 row1573) (join row1574 row1575))) (join (join (join row1576 row1577) (join row1578 row1579)) (join (join row1580 row1581) (join row1582 row1583)))) (join (join (join (join row1584 row1585) (join row1586 row1587)) (join (join row1588 row1589) (join row1590 row1591))) (join (join (join row1592 row1593) (join row1594 row1595)) (join (join row1596 row1597) (join row1598 row1599)))))) (join (join (join (join (join (join row1600 row1601) (join row1602 row1603)) (join (join row1604 row1605) (join row1606 row1607))) (join (join (join row1608 row1609) (join row1610 row1611)) (join (join row1612 row1613) (join row1614 row1615)))) (join (join (join (join row1616 row1617) (join row1618 row1619)) (join (join row1620 row1621) (join row1622 row1623))) (join (join (join row1624 row1625) (join row1626 row1627)) (join (join row1628 row1629) (join row1630 row1631))))) (join (join (join (join (join row1632 row1633) (join row1634 row1635)) (join (join row1636 row1637) (join row1638 row1639))) (join (join (join row1640 row1641) (join row1642 row1643)) (join (join row1644 row1645) (join row1646 row1647)))) (join (join (join (join row1648 row1649) (join row1650 row1651)) (join (join row1652 row1653) (join row1654 row1655))) (join (join (join row1656 row1657) (join row1658 row1659)) (join (join row1660 row1661) (join row1662 row1663))))))) (join (join (join (join (join (join (join row1664 row1665) (join row1666 row1667)) (join (join row1668 row1669) (join row1670 row1671))) (join (join (join row1672 row1673) (join row1674 row1675)) (join (join row1676 row1677) (join row1678 row1679)))) (join (join (join (join row1680 row1681) (join row1682 row1683)) (join (join row1684 row1685) (join row1686 row1687))) (join (join (join row1688 row1689) (join row1690 row1691)) (join (join row1692 row1693) (join row1694 row1695))))) (join (join (join (join (join row1696 row1697) (join row1698 row1699)) (join (join row1700 row1701) (join row1702 row1703))) (join (join (join row1704 row1705) (join row1706 row1707)) (join (join row1708 row1709) (join row1710 row1711)))) (join (join (join (join row1712 row1713) (join row1714 row1715)) (join (join row1716 row1717) (join row1718 row1719))) (join (join (join row1720 row1721) (join row1722 row1723)) (join (join row1724 row1725) (join row1726 row1727)))))) (join (join (join (join (join (join row1728 row1729) (join row1730 row1731)) (join (join row1732 row1733) (join row1734 row1735))) (join (join (join row1736 row1737) (join row1738 row1739)) (join (join row1740 row1741) (join row1742 row1743)))) (join (join (join (join row1744 row1745) (join row1746 row1747)) (join (join row1748 row1749) (join row1750 row1751))) (join (join (join row1752 row1753) (join row1754 row1755)) (join (join row1756 row1757) (join row1758 row1759))))) (join (join (join (join (join row1760 row1761) (join row1762 row1763)) (join (join row1764 row1765) (join row1766 row1767))) (join (join (join row1768 row1769) (join row1770 row1771)) (join (join row1772 row1773) (join row1774 row1775)))) (join (join (join (join row1776 row1777) (join row1778 row1779)) (join (join row1780 row1781) (join row1782 row1783))) (join (join (join row1784 row1785) (join row1786 row1787)) (join (join row1788 row1789) (join row1790 row1791)))))))) (join (join (join (join (join (join (join (join row1792 row1793) (join row1794 row1795)) (join (join row1796 row1797) (join row1798 row1799))) (join (join (join row1800 row1801) (join row1802 row1803)) (join (join row1804 row1805) (join row1806 row1807)))) (join (join (join (join row1808 row1809) (join row1810 row1811)) (join (join row1812 row1813) (join row1814 row1815))) (join (join (join row1816 row1817) (join row1818 row1819)) (join (join row1820 row1821) (join row1822 row1823))))) (join (join (join (join (join row1824 row1825) (join row1826 row1827)) (join (join row1828 row1829) (join row1830 row1831))) (join (join (join row1832 row1833) (join row1834 row1835)) (join (join row1836 row1837) (join row1838 row1839)))) (join (join (join (join row1840 row1841) (join row1842 row1843)) (join (join row1844 row1845) (join row1846 row1847))) (join (join (join row1848 row1849) (join row1850 row1851)) (join (join row1852 row1853) (join row1854 row1855)))))) (join (join (join (join (join (join row1856 row1857) (join row1858 row1859)) (join (join row1860 row1861) (join row1862 row1863))) (join (join (join row1864 row1865) (join row1866 row1867)) (join (join row1868 row1869) (join row1870 row1871)))) (join (join (join (join row1872 row1873) (join row1874 row1875)) (join (join row1876 row1877) (join row1878 row1879))) (join (join (join row1880 row1881) (join row1882 row1883)) (join (join row1884 row1885) (join row1886 row1887))))) (join (join (join (join (join row1888 row1889) (join row1890 row1891)) (join (join row1892 row1893) (join row1894 row1895))) (join (join (join row1896 row1897) (join row1898 row1899)) (join (join row1900 row1901) (join row1902 row1903)))) (join (join (join (join row1904 row1905) (join row1906 row1907)) (join (join row1908 row1909) (join row1910 row1911))) (join (join (join row1912 row1913) (join row1914 row1915)) (join (join row1916 row1917) (join row1918 row1919))))))) (join (join (join (join (join (join (join row1920 row1921) (join row1922 row1923)) (join (join row1924 row1925) (join row1926 row1927))) (join (join (join row1928 row1929) (join row1930 row1931)) (join (join row1932 row1933) (join row1934 row1935)))) (join (join (join (join row1936 row1937) (join row1938 row1939)) (join (join row1940 row1941) (join row1942 row1943))) (join (join (join row1944 row1945) (join row1946 row1947)) (join (join row1948 row1949) (join row1950 row1951))))) (join (join (join (join (join row1952 row1953) (join row1954 row1955)) (join (join row1956 row1957) (join row1958 row1959))) (join (join (join row1960 row1961) (join row1962 row1963)) (join (join row1964 row1965) (join row1966 row1967)))) (join (join (join (join row1968 row1969) (join row1970 row1971)) (join (join row1972 row1973) (join row1974 row1975))) (join (join (join row1976 row1977) (join row1978 row1979)) (join (join row1980 row1981) (join row1982 row1983)))))) (join (join (join (join (join (join row1984 row1985) (join row1986 row1987)) (join (join row1988 row1989) (join row1990 row1991))) (join (join (join row1992 row1993) (join row1994 row1995)) (join (join row1996 row1997) (join row1998 row1999)))) (join (join (join (join row2000 row2001) (join row2002 row2003)) (join (join row2004 row2005) (join row2006 row2007))) (join (join (join row2008 row2009) (join row2010 row2011)) (join (join row2012 row2013) (join row2014 row2015))))) (join (join (join (join (join row2016 row2017) (join row2018 row2019)) (join (join row2020 row2021) (join row2022 row2023))) (join (join (join row2024 row2025) (join row2026 row2027)) (join (join row2028 row2029) (join row2030 row2031)))) (join (join (join (join row2032 row2033) (join row2034 row2035)) (join (join row2036 row2037) (join row2038 row2039))) (join (join (join row2040 row2041) (join row2042 row2043)) (join (join row2044 row2045) (join row2046 row2047)))))))))

end Erdos470PrimePairs.Finite
