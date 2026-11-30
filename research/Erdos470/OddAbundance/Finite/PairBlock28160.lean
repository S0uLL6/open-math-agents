module
public import PairLucas

public section
namespace Erdos470PrimePairs.Finite

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

private theorem p2 : Nat.Prime 2 := by norm_num
private theorem p61 : Nat.Prime 61 := by norm_num
private theorem p79 : Nat.Prime 79 := by norm_num
private theorem p3 : Nat.Prime 3 := by norm_num
private theorem p11 : Nat.Prime 11 := by norm_num
private theorem p23 : Nat.Prime 23 := by norm_num
private theorem p277 : Nat.Prime 277 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p4987 : Nat.Prime 4987 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (277, 1)]) (.cons p2 (.cons p3 (.cons p277 .nil))) (by decide +kernel)
private theorem p329143 : Nat.Prime 329143 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (11, 1), (4987, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p4987 .nil)))) (by decide +kernel)
private theorem p104009189 : Nat.Prime 104009189 :=
  certified_prime (a:=2) (f:=[(2, 2), (79, 1), (329143, 1)]) (.cons p2 (.cons p79 (.cons p329143 .nil))) (by decide +kernel)
private theorem p12689121059 : Nat.Prime 12689121059 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (61, 1), (104009189, 1)]) (.cons p2 (.cons p61 (.cons p104009189 .nil))) (by decide +kernel)
private theorem p5 : Nat.Prime 5 := by norm_num
private theorem p13 : Nat.Prime 13 := by norm_num
private theorem p38611 : Nat.Prime 38611 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (5, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p13 .nil))))) (by decide +kernel)
private theorem p5019431 : Nat.Prime 5019431 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (13, 1), (38611, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p38611 .nil)))) (by decide +kernel)
private theorem p12689121569 : Nat.Prime 12689121569 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (79, 1), (5019431, 1)]) (.cons p2 (.cons p79 (.cons p5019431 .nil))) (by decide +kernel)
private theorem row28160 : Covered 28160 28161 :=
  one (certified_pair (j:=28160) (d:=255) p12689121059 p12689121569 (by decide +kernel))
private theorem p17 : Nat.Prime 17 := by norm_num
private theorem p307 : Nat.Prime 307 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p601 : Nat.Prime 601 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p19 : Nat.Prime 19 := by norm_num
private theorem p191 : Nat.Prime 191 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 1), (19, 1)]) (.cons p2 (.cons p5 (.cons p19 .nil))) (by decide +kernel)
private theorem p3821 : Nat.Prime 3821 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (191, 1)]) (.cons p2 (.cons p5 (.cons p191 .nil))) (by decide +kernel)
private theorem p12690022447 : Nat.Prime 12690022447 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (3, 2), (307, 1), (601, 1), (3821, 1)]) (.cons p2 (.cons p3 (.cons p307 (.cons p601 (.cons p3821 .nil))))) (by decide +kernel)
private theorem p7 : Nat.Prime 7 := by norm_num
private theorem p641 : Nat.Prime 641 :=
  certified_prime (a:=3) (f:=[(2, 7), (5, 1)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p3847 : Nat.Prime 3847 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (641, 1)]) (.cons p2 (.cons p3 (.cons p641 .nil))) (by decide +kernel)
private theorem p21581671 : Nat.Prime 21581671 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (17, 1), (3847, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p17 (.cons p3847 .nil)))))) (by decide +kernel)
private theorem p12690022549 : Nat.Prime 12690022549 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 2), (3, 1), (7, 2), (21581671, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p21581671 .nil)))) (by decide +kernel)
private theorem row28161 : Covered 28161 28162 :=
  one (certified_pair (j:=28161) (d:=51) p12690022447 p12690022549 (by decide +kernel))
private theorem p47 : Nat.Prime 47 := by norm_num
private theorem p2539 : Nat.Prime 2539 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p41 : Nat.Prime 41 := by norm_num
private theorem p31 : Nat.Prime 31 := by norm_num
private theorem p311 : Nat.Prime 311 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (31, 1)]) (.cons p2 (.cons p5 (.cons p31 .nil))) (by decide +kernel)
private theorem p2499197 : Nat.Prime 2499197 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (41, 1), (311, 1)]) (.cons p2 (.cons p7 (.cons p41 (.cons p311 .nil)))) (by decide +kernel)
private theorem p12690922367 : Nat.Prime 12690922367 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (2539, 1), (2499197, 1)]) (.cons p2 (.cons p2539 (.cons p2499197 .nil))) (by decide +kernel)
private theorem p251 : Nat.Prime 251 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 3)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p400597 : Nat.Prime 400597 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (19, 1), (251, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p251 .nil))))) (by decide +kernel)
private theorem p1602389 : Nat.Prime 1602389 :=
  certified_prime (a:=2) (f:=[(2, 2), (400597, 1)]) (.cons p2 (.cons p400597 .nil)) (by decide +kernel)
private theorem p3204779 : Nat.Prime 3204779 :=
  certified_prime (a:=2) (f:=[(2, 1), (1602389, 1)]) (.cons p2 (.cons p1602389 .nil)) (by decide +kernel)
private theorem p57686023 : Nat.Prime 57686023 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (3204779, 1)]) (.cons p2 (.cons p3 (.cons p3204779 .nil))) (by decide +kernel)
private theorem p12690925061 : Nat.Prime 12690925061 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (57686023, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p57686023 .nil)))) (by decide +kernel)
private theorem row28162 : Covered 28162 28163 :=
  one (certified_pair (j:=28162) (d:=1347) p12690922367 p12690925061 (by decide +kernel))
private theorem p769 : Nat.Prime 769 :=
  certified_prime (a:=11) (f:=[(2, 8), (3, 1)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p5665993 : Nat.Prime 5665993 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (307, 1), (769, 1)]) (.cons p2 (.cons p3 (.cons p307 (.cons p769 .nil)))) (by decide +kernel)
private theorem p22663973 : Nat.Prime 22663973 :=
  certified_prime (a:=2) (f:=[(2, 2), (5665993, 1)]) (.cons p2 (.cons p5665993 .nil)) (by decide +kernel)
private theorem p453279461 : Nat.Prime 453279461 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (22663973, 1)]) (.cons p2 (.cons p5 (.cons p22663973 .nil))) (by decide +kernel)
private theorem p906558923 : Nat.Prime 906558923 :=
  certified_prime (a:=2) (f:=[(2, 1), (453279461, 1)]) (.cons p2 (.cons p453279461 .nil)) (by decide +kernel)
private theorem p12691824923 : Nat.Prime 12691824923 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (906558923, 1)]) (.cons p2 (.cons p7 (.cons p906558923 .nil))) (by decide +kernel)
private theorem p507673 : Nat.Prime 507673 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (11, 1), (641, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p641 .nil)))) (by decide +kernel)
private theorem p12691825001 : Nat.Prime 12691825001 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 5), (507673, 1)]) (.cons p2 (.cons p5 (.cons p507673 .nil))) (by decide +kernel)
private theorem row28163 : Covered 28163 28164 :=
  one (certified_pair (j:=28163) (d:=39) p12691824923 p12691825001 (by decide +kernel))
private theorem p139 : Nat.Prime 139 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p127 : Nat.Prime 127 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p509 : Nat.Prime 509 :=
  certified_prime (a:=2) (f:=[(2, 2), (127, 1)]) (.cons p2 (.cons p127 .nil)) (by decide +kernel)
private theorem p1019 : Nat.Prime 1019 :=
  certified_prime (a:=2) (f:=[(2, 1), (509, 1)]) (.cons p2 (.cons p509 .nil)) (by decide +kernel)
private theorem p2039 : Nat.Prime 2039 :=
  certified_prime (a:=7) (f:=[(2, 1), (1019, 1)]) (.cons p2 (.cons p1019 .nil)) (by decide +kernel)
private theorem p1057727173 : Nat.Prime 1057727173 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (139, 1), (311, 1), (2039, 1)]) (.cons p2 (.cons p3 (.cons p139 (.cons p311 (.cons p2039 .nil))))) (by decide +kernel)
private theorem p12692726077 : Nat.Prime 12692726077 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (1057727173, 1)]) (.cons p2 (.cons p3 (.cons p1057727173 .nil))) (by decide +kernel)
private theorem p137 : Nat.Prime 137 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1)]) (.cons p2 (.cons p17 .nil)) (by decide +kernel)
private theorem p190633 : Nat.Prime 190633 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (13, 2), (47, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p47 .nil)))) (by decide +kernel)
private theorem p12692726407 : Nat.Prime 12692726407 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 5), (137, 1), (190633, 1)]) (.cons p2 (.cons p3 (.cons p137 (.cons p190633 .nil)))) (by decide +kernel)
private theorem row28164 : Covered 28164 28165 :=
  one (certified_pair (j:=28164) (d:=165) p12692726077 p12692726407 (by decide +kernel))
private theorem p463 : Nat.Prime 463 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p4861 : Nat.Prime 4861 :=
  certified_prime (a:=11) (f:=[(2, 2), (3, 5), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p13503859 : Nat.Prime 13503859 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (463, 1), (4861, 1)]) (.cons p2 (.cons p3 (.cons p463 (.cons p4861 .nil)))) (by decide +kernel)
private theorem p12693627461 : Nat.Prime 12693627461 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (47, 1), (13503859, 1)]) (.cons p2 (.cons p5 (.cons p47 (.cons p13503859 .nil)))) (by decide +kernel)
private theorem p37 : Nat.Prime 37 := by norm_num
private theorem p223 : Nat.Prime 223 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p37 .nil))) (by decide +kernel)
private theorem p2677 : Nat.Prime 2677 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (223, 1)]) (.cons p2 (.cons p3 (.cons p223 .nil))) (by decide +kernel)
private theorem p10709 : Nat.Prime 10709 :=
  certified_prime (a:=2) (f:=[(2, 2), (2677, 1)]) (.cons p2 (.cons p2677 .nil)) (by decide +kernel)
private theorem p21419 : Nat.Prime 21419 :=
  certified_prime (a:=2) (f:=[(2, 1), (10709, 1)]) (.cons p2 (.cons p10709 .nil)) (by decide +kernel)
private theorem p83 : Nat.Prime 83 := by norm_num
private theorem p42331 : Nat.Prime 42331 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (17, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p83 .nil))))) (by decide +kernel)
private theorem p12693627647 : Nat.Prime 12693627647 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 1), (21419, 1), (42331, 1)]) (.cons p2 (.cons p7 (.cons p21419 (.cons p42331 .nil)))) (by decide +kernel)
private theorem row28165 : Covered 28165 28166 :=
  one (certified_pair (j:=28165) (d:=93) p12693627461 p12693627647 (by decide +kernel))
private theorem p73 : Nat.Prime 73 := by norm_num
private theorem p193 : Nat.Prime 193 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p761 : Nat.Prime 761 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (19, 1)]) (.cons p2 (.cons p5 (.cons p19 .nil))) (by decide +kernel)
private theorem p10868603 : Nat.Prime 10868603 :=
  certified_prime (a:=2) (f:=[(2, 1), (37, 1), (193, 1), (761, 1)]) (.cons p2 (.cons p37 (.cons p193 (.cons p761 .nil)))) (by decide +kernel)
private theorem p1586816039 : Nat.Prime 1586816039 :=
  certified_prime (a:=7) (f:=[(2, 1), (73, 1), (10868603, 1)]) (.cons p2 (.cons p73 (.cons p10868603 .nil))) (by decide +kernel)
private theorem p12694528313 : Nat.Prime 12694528313 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (1586816039, 1)]) (.cons p2 (.cons p1586816039 .nil)) (by decide +kernel)
private theorem p181 : Nat.Prime 181 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p257 : Nat.Prime 257 :=
  certified_prime (a:=3) (f:=[(2, 8)]) (.cons p2 .nil) (by decide +kernel)
private theorem p1543 : Nat.Prime 1543 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (257, 1)]) (.cons p2 (.cons p3 (.cons p257 .nil))) (by decide +kernel)
private theorem p43 : Nat.Prime 43 := by norm_num
private theorem p1033 : Nat.Prime 1033 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p43 .nil))) (by decide +kernel)
private theorem p22727 : Nat.Prime 22727 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (1033, 1)]) (.cons p2 (.cons p11 (.cons p1033 .nil))) (by decide +kernel)
private theorem p12694529483 : Nat.Prime 12694529483 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (181, 1), (1543, 1), (22727, 1)]) (.cons p2 (.cons p181 (.cons p1543 (.cons p22727 .nil)))) (by decide +kernel)
private theorem row28166 : Covered 28166 28167 :=
  one (certified_pair (j:=28166) (d:=585) p12694528313 p12694529483 (by decide +kernel))
private theorem p883 : Nat.Prime 883 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 2)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p8169517 : Nat.Prime 8169517 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (257, 1), (883, 1)]) (.cons p2 (.cons p3 (.cons p257 (.cons p883 .nil)))) (by decide +kernel)
private theorem p12695429419 : Nat.Prime 12695429419 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (37, 1), (8169517, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p37 (.cons p8169517 .nil))))) (by decide +kernel)
private theorem p131 : Nat.Prime 131 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p491 : Nat.Prime 491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 2)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p2018993 : Nat.Prime 2018993 :=
  certified_prime (a:=3) (f:=[(2, 4), (257, 1), (491, 1)]) (.cons p2 (.cons p257 (.cons p491 .nil))) (by decide +kernel)
private theorem p4037987 : Nat.Prime 4037987 :=
  certified_prime (a:=2) (f:=[(2, 1), (2018993, 1)]) (.cons p2 (.cons p2018993 .nil)) (by decide +kernel)
private theorem p12695431129 : Nat.Prime 12695431129 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 3), (3, 1), (131, 1), (4037987, 1)]) (.cons p2 (.cons p3 (.cons p131 (.cons p4037987 .nil)))) (by decide +kernel)
private theorem row28167 : Covered 28167 28168 :=
  one (certified_pair (j:=28167) (d:=855) p12695429419 p12695431129 (by decide +kernel))
private theorem p3631 : Nat.Prime 3631 :=
  certified_prime (a:=15) (f:=[(2, 1), (3, 1), (5, 1), (11, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p406673 : Nat.Prime 406673 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (3631, 1)]) (.cons p2 (.cons p7 (.cons p3631 .nil))) (by decide +kernel)
private theorem p12696331061 : Nat.Prime 12696331061 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (223, 1), (406673, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p223 (.cons p406673 .nil))))) (by decide +kernel)
private theorem p829 : Nat.Prime 829 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p1249 : Nat.Prime 1249 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p613 : Nat.Prime 613 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p6131 : Nat.Prime 6131 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (613, 1)]) (.cons p2 (.cons p5 (.cons p613 .nil))) (by decide +kernel)
private theorem p12696332303 : Nat.Prime 12696332303 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (829, 1), (1249, 1), (6131, 1)]) (.cons p2 (.cons p829 (.cons p1249 (.cons p6131 .nil)))) (by decide +kernel)
private theorem row28168 : Covered 28168 28169 :=
  one (certified_pair (j:=28168) (d:=621) p12696331061 p12696332303 (by decide +kernel))
private theorem p5333 : Nat.Prime 5333 :=
  certified_prime (a:=2) (f:=[(2, 2), (31, 1), (43, 1)]) (.cons p2 (.cons p31 (.cons p43 .nil))) (by decide +kernel)
private theorem p29761 : Nat.Prime 29761 :=
  certified_prime (a:=17) (f:=[(2, 6), (3, 1), (5, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 .nil)))) (by decide +kernel)
private theorem p12697233041 : Nat.Prime 12697233041 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (5, 1), (5333, 1), (29761, 1)]) (.cons p2 (.cons p5 (.cons p5333 (.cons p29761 .nil)))) (by decide +kernel)
private theorem p109 : Nat.Prime 109 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 3)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p433 : Nat.Prime 433 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 3)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p14723 : Nat.Prime 14723 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (433, 1)]) (.cons p2 (.cons p17 (.cons p433 .nil))) (by decide +kernel)
private theorem p58244189 : Nat.Prime 58244189 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 1), (43, 1), (14723, 1)]) (.cons p2 (.cons p23 (.cons p43 (.cons p14723 .nil)))) (by decide +kernel)
private theorem p12697233203 : Nat.Prime 12697233203 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (109, 1), (58244189, 1)]) (.cons p2 (.cons p109 (.cons p58244189 .nil))) (by decide +kernel)
private theorem row28169 : Covered 28169 28170 :=
  one (certified_pair (j:=28169) (d:=81) p12697233041 p12697233203 (by decide +kernel))
private theorem p29 : Nat.Prime 29 := by norm_num
private theorem p26251 : Nat.Prime 26251 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 4), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p14595557 : Nat.Prime 14595557 :=
  certified_prime (a:=2) (f:=[(2, 2), (139, 1), (26251, 1)]) (.cons p2 (.cons p139 (.cons p26251 .nil))) (by decide +kernel)
private theorem p12698134591 : Nat.Prime 12698134591 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (29, 1), (14595557, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p14595557 .nil))))) (by decide +kernel)
private theorem p149 : Nat.Prime 149 :=
  certified_prime (a:=2) (f:=[(2, 2), (37, 1)]) (.cons p2 (.cons p37 .nil)) (by decide +kernel)
private theorem p2683 : Nat.Prime 2683 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (149, 1)]) (.cons p2 (.cons p3 (.cons p149 .nil))) (by decide +kernel)
private theorem p12698134597 : Nat.Prime 12698134597 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 2), (3, 2), (7, 2), (2683, 2)]) (.cons p2 (.cons p3 (.cons p7 (.cons p2683 .nil)))) (by decide +kernel)
private theorem row28170 : Covered 28170 28171 :=
  one (certified_pair (j:=28170) (d:=3) p12698134591 p12698134597 (by decide +kernel))
private theorem p101 : Nat.Prime 101 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p576757 : Nat.Prime 576757 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (37, 1), (433, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p433 .nil)))) (by decide +kernel)
private theorem p12699035627 : Nat.Prime 12699035627 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (101, 1), (109, 1), (576757, 1)]) (.cons p2 (.cons p101 (.cons p109 (.cons p576757 .nil)))) (by decide +kernel)
private theorem p313 : Nat.Prime 313 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p22676851 : Nat.Prime 22676851 :=
  certified_prime (a:=15) (f:=[(2, 1), (3, 2), (5, 2), (7, 1), (23, 1), (313, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p23 (.cons p313 .nil)))))) (by decide +kernel)
private theorem p1587379571 : Nat.Prime 1587379571 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (22676851, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p22676851 .nil)))) (by decide +kernel)
private theorem p12699036569 : Nat.Prime 12699036569 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (1587379571, 1)]) (.cons p2 (.cons p1587379571 .nil)) (by decide +kernel)
private theorem row28171 : Covered 28171 28172 :=
  one (certified_pair (j:=28171) (d:=471) p12699035627 p12699036569 (by decide +kernel))
private theorem p3761 : Nat.Prime 3761 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (47, 1)]) (.cons p2 (.cons p5 (.cons p47 .nil))) (by decide +kernel)
private theorem p7523 : Nat.Prime 7523 :=
  certified_prime (a:=2) (f:=[(2, 1), (3761, 1)]) (.cons p2 (.cons p3761 .nil)) (by decide +kernel)
private theorem p82467127 : Nat.Prime 82467127 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (7, 1), (29, 1), (7523, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 (.cons p7523 .nil))))) (by decide +kernel)
private theorem p12699937559 : Nat.Prime 12699937559 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (7, 1), (11, 1), (82467127, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p82467127 .nil)))) (by decide +kernel)
private theorem p521 : Nat.Prime 521 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p2161 : Nat.Prime 2161 :=
  certified_prime (a:=23) (f:=[(2, 4), (3, 3), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p529164071 : Nat.Prime 529164071 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (47, 1), (521, 1), (2161, 1)]) (.cons p2 (.cons p5 (.cons p47 (.cons p521 (.cons p2161 .nil))))) (by decide +kernel)
private theorem p3174984427 : Nat.Prime 3174984427 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (529164071, 1)]) (.cons p2 (.cons p3 (.cons p529164071 .nil))) (by decide +kernel)
private theorem p12699937709 : Nat.Prime 12699937709 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3174984427, 1)]) (.cons p2 (.cons p3174984427 .nil)) (by decide +kernel)
private theorem row28172 : Covered 28172 28173 :=
  one (certified_pair (j:=28172) (d:=75) p12699937559 p12699937709 (by decide +kernel))
private theorem p263 : Nat.Prime 263 :=
  certified_prime (a:=5) (f:=[(2, 1), (131, 1)]) (.cons p2 (.cons p131 .nil)) (by decide +kernel)
private theorem p2297 : Nat.Prime 2297 :=
  certified_prime (a:=5) (f:=[(2, 3), (7, 1), (41, 1)]) (.cons p2 (.cons p7 (.cons p41 .nil))) (by decide +kernel)
private theorem p1341449 : Nat.Prime 1341449 :=
  certified_prime (a:=3) (f:=[(2, 3), (73, 1), (2297, 1)]) (.cons p2 (.cons p73 (.cons p2297 .nil))) (by decide +kernel)
private theorem p12700839133 : Nat.Prime 12700839133 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 2), (3, 2), (263, 1), (1341449, 1)]) (.cons p2 (.cons p3 (.cons p263 (.cons p1341449 .nil)))) (by decide +kernel)
private theorem p60480187 : Nat.Prime 60480187 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (13, 1), (17, 2), (2683, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 (.cons p2683 .nil))))) (by decide +kernel)
private theorem p12700839271 : Nat.Prime 12700839271 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (60480187, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p60480187 .nil))))) (by decide +kernel)
private theorem row28173 : Covered 28173 28174 :=
  one (certified_pair (j:=28173) (d:=69) p12700839133 p12700839271 (by decide +kernel))
private theorem p163 : Nat.Prime 163 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 4)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p653 : Nat.Prime 653 :=
  certified_prime (a:=2) (f:=[(2, 2), (163, 1)]) (.cons p2 (.cons p163 .nil)) (by decide +kernel)
private theorem p1307 : Nat.Prime 1307 :=
  certified_prime (a:=2) (f:=[(2, 1), (653, 1)]) (.cons p2 (.cons p653 .nil)) (by decide +kernel)
private theorem p241 : Nat.Prime 241 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p8677 : Nat.Prime 8677 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (241, 1)]) (.cons p2 (.cons p3 (.cons p241 .nil))) (by decide +kernel)
private theorem p22681679 : Nat.Prime 22681679 :=
  certified_prime (a:=11) (f:=[(2, 1), (1307, 1), (8677, 1)]) (.cons p2 (.cons p1307 (.cons p8677 .nil))) (by decide +kernel)
private theorem p12701740241 : Nat.Prime 12701740241 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (5, 1), (7, 1), (22681679, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p22681679 .nil)))) (by decide +kernel)
private theorem p4733 : Nat.Prime 4733 :=
  certified_prime (a:=5) (f:=[(2, 2), (7, 1), (13, 2)]) (.cons p2 (.cons p7 (.cons p13 .nil))) (by decide +kernel)
private theorem p9467 : Nat.Prime 9467 :=
  certified_prime (a:=2) (f:=[(2, 1), (4733, 1)]) (.cons p2 (.cons p4733 .nil)) (by decide +kernel)
private theorem p15601 : Nat.Prime 15601 :=
  certified_prime (a:=23) (f:=[(2, 4), (3, 1), (5, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p12701741363 : Nat.Prime 12701741363 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (43, 1), (9467, 1), (15601, 1)]) (.cons p2 (.cons p43 (.cons p9467 (.cons p15601 .nil)))) (by decide +kernel)
private theorem row28174 : Covered 28174 28175 :=
  one (certified_pair (j:=28174) (d:=561) p12701740241 p12701741363 (by decide +kernel))
private theorem p71 : Nat.Prime 71 := by norm_num
private theorem p97 : Nat.Prime 97 := by norm_num
private theorem p1553 : Nat.Prime 1553 :=
  certified_prime (a:=3) (f:=[(2, 4), (97, 1)]) (.cons p2 (.cons p97 .nil)) (by decide +kernel)
private theorem p37273 : Nat.Prime 37273 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (1553, 1)]) (.cons p2 (.cons p3 (.cons p1553 .nil))) (by decide +kernel)
private theorem p3578209 : Nat.Prime 3578209 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (37273, 1)]) (.cons p2 (.cons p3 (.cons p37273 .nil))) (by decide +kernel)
private theorem p12702641951 : Nat.Prime 12702641951 :=
  certified_prime_with_fuel (fuel:=34) (a:=17) (f:=[(2, 1), (5, 2), (71, 1), (3578209, 1)]) (.cons p2 (.cons p5 (.cons p71 (.cons p3578209 .nil)))) (by decide +kernel)
private theorem p283 : Nat.Prime 283 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p17317 : Nat.Prime 17317 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (13, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p37 .nil)))) (by decide +kernel)
private theorem p3175660729 : Nat.Prime 3175660729 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 4), (283, 1), (17317, 1)]) (.cons p2 (.cons p3 (.cons p283 (.cons p17317 .nil)))) (by decide +kernel)
private theorem p12702642917 : Nat.Prime 12702642917 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3175660729, 1)]) (.cons p2 (.cons p3175660729 .nil)) (by decide +kernel)
private theorem row28175 : Covered 28175 28176 :=
  one (certified_pair (j:=28175) (d:=483) p12702641951 p12702642917 (by decide +kernel))
private theorem p9391 : Nat.Prime 9391 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (313, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p313 .nil)))) (by decide +kernel)
private theorem p192477937 : Nat.Prime 192477937 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 1), (7, 1), (61, 1), (9391, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p61 (.cons p9391 .nil))))) (by decide +kernel)
private theorem p12703543843 : Nat.Prime 12703543843 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (192477937, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p192477937 .nil)))) (by decide +kernel)
private theorem p113 : Nat.Prime 113 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p1583 : Nat.Prime 1583 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (113, 1)]) (.cons p2 (.cons p7 (.cons p113 .nil))) (by decide +kernel)
private theorem p56989 : Nat.Prime 56989 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (1583, 1)]) (.cons p2 (.cons p3 (.cons p1583 .nil))) (by decide +kernel)
private theorem p1025803 : Nat.Prime 1025803 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (56989, 1)]) (.cons p2 (.cons p3 (.cons p56989 .nil))) (by decide +kernel)
private theorem p12703544353 : Nat.Prime 12703544353 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 5), (3, 2), (43, 1), (1025803, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p1025803 .nil)))) (by decide +kernel)
private theorem row28176 : Covered 28176 28177 :=
  one (certified_pair (j:=28176) (d:=255) p12703543843 p12703544353 (by decide +kernel))
private theorem p53 : Nat.Prime 53 := by norm_num
private theorem p73141 : Nat.Prime 73141 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (5, 1), (23, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p53 .nil))))) (by decide +kernel)
private theorem p12704445419 : Nat.Prime 12704445419 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (19, 1), (653, 1), (73141, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p653 (.cons p73141 .nil))))) (by decide +kernel)
private theorem p4519 : Nat.Prime 4519 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (251, 1)]) (.cons p2 (.cons p3 (.cons p251 .nil))) (by decide +kernel)
private theorem p234989 : Nat.Prime 234989 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (4519, 1)]) (.cons p2 (.cons p13 (.cons p4519 .nil))) (by decide +kernel)
private theorem p14569319 : Nat.Prime 14569319 :=
  certified_prime (a:=7) (f:=[(2, 1), (31, 1), (234989, 1)]) (.cons p2 (.cons p31 (.cons p234989 .nil))) (by decide +kernel)
private theorem p12704446169 : Nat.Prime 12704446169 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (109, 1), (14569319, 1)]) (.cons p2 (.cons p109 (.cons p14569319 .nil))) (by decide +kernel)
private theorem row28177 : Covered 28177 28178 :=
  one (certified_pair (j:=28177) (d:=375) p12704445419 p12704446169 (by decide +kernel))
private theorem p1409 : Nat.Prime 1409 :=
  certified_prime (a:=3) (f:=[(2, 7), (11, 1)]) (.cons p2 (.cons p11 .nil)) (by decide +kernel)
private theorem p11273 : Nat.Prime 11273 :=
  certified_prime (a:=3) (f:=[(2, 3), (1409, 1)]) (.cons p2 (.cons p1409 .nil)) (by decide +kernel)
private theorem p12705347381 : Nat.Prime 12705347381 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (47, 1), (109, 1), (11273, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p47 (.cons p109 (.cons p11273 .nil)))))) (by decide +kernel)
private theorem p421 : Nat.Prime 421 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p65677 : Nat.Prime 65677 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (421, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p421 .nil)))) (by decide +kernel)
private theorem p19309039 : Nat.Prime 19309039 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 2), (65677, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p65677 .nil)))) (by decide +kernel)
private theorem p12705347663 : Nat.Prime 12705347663 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 1), (47, 1), (19309039, 1)]) (.cons p2 (.cons p7 (.cons p47 (.cons p19309039 .nil)))) (by decide +kernel)
private theorem row28178 : Covered 28178 28179 :=
  one (certified_pair (j:=28178) (d:=141) p12705347381 p12705347663 (by decide +kernel))
private theorem p89 : Nat.Prime 89 := by norm_num
private theorem p229 : Nat.Prime 229 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p19 .nil))) (by decide +kernel)
private theorem p787 : Nat.Prime 787 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p131 .nil))) (by decide +kernel)
private theorem p4723 : Nat.Prime 4723 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (787, 1)]) (.cons p2 (.cons p3 (.cons p787 .nil))) (by decide +kernel)
private theorem p12706249117 : Nat.Prime 12706249117 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (89, 1), (229, 1), (4723, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p89 (.cons p229 (.cons p4723 .nil)))))) (by decide +kernel)
private theorem p571 : Nat.Prime 571 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p12706249447 : Nat.Prime 12706249447 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (11, 2), (17, 1), (571, 1), (601, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 (.cons p571 (.cons p601 .nil)))))) (by decide +kernel)
private theorem row28179 : Covered 28179 28180 :=
  one (certified_pair (j:=28179) (d:=165) p12706249117 p12706249447 (by decide +kernel))
private theorem p1831 : Nat.Prime 1831 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p61 .nil)))) (by decide +kernel)
private theorem p173 : Nat.Prime 173 :=
  certified_prime (a:=2) (f:=[(2, 2), (43, 1)]) (.cons p2 (.cons p43 .nil)) (by decide +kernel)
private theorem p347 : Nat.Prime 347 :=
  certified_prime (a:=2) (f:=[(2, 1), (173, 1)]) (.cons p2 (.cons p173 .nil)) (by decide +kernel)
private theorem p1735001 : Nat.Prime 1735001 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 4), (347, 1)]) (.cons p2 (.cons p5 (.cons p347 .nil))) (by decide +kernel)
private theorem p3470003 : Nat.Prime 3470003 :=
  certified_prime (a:=2) (f:=[(2, 1), (1735001, 1)]) (.cons p2 (.cons p1735001 .nil)) (by decide +kernel)
private theorem p12707150987 : Nat.Prime 12707150987 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (1831, 1), (3470003, 1)]) (.cons p2 (.cons p1831 (.cons p3470003 .nil))) (by decide +kernel)
private theorem p337 : Nat.Prime 337 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p12707151161 : Nat.Prime 12707151161 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 1), (11, 1), (17, 1), (71, 2), (337, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p17 (.cons p71 (.cons p337 .nil)))))) (by decide +kernel)
private theorem row28180 : Covered 28180 28181 :=
  one (certified_pair (j:=28180) (d:=87) p12707150987 p12707151161 (by decide +kernel))
private theorem p661 : Nat.Prime 661 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p522191 : Nat.Prime 522191 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (79, 1), (661, 1)]) (.cons p2 (.cons p5 (.cons p79 (.cons p661 .nil)))) (by decide +kernel)
private theorem p1044383 : Nat.Prime 1044383 :=
  certified_prime (a:=5) (f:=[(2, 1), (522191, 1)]) (.cons p2 (.cons p522191 .nil)) (by decide +kernel)
private theorem p3177013087 : Nat.Prime 3177013087 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (13, 2), (1044383, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p1044383 .nil)))) (by decide +kernel)
private theorem p12708052349 : Nat.Prime 12708052349 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3177013087, 1)]) (.cons p2 (.cons p3177013087 .nil)) (by decide +kernel)
private theorem p59 : Nat.Prime 59 := by norm_num
private theorem p135979 : Nat.Prime 135979 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (131, 1), (173, 1)]) (.cons p2 (.cons p3 (.cons p131 (.cons p173 .nil)))) (by decide +kernel)
private theorem p577638793 : Nat.Prime 577638793 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (59, 1), (135979, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p135979 .nil)))) (by decide +kernel)
private theorem p12708053447 : Nat.Prime 12708053447 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (11, 1), (577638793, 1)]) (.cons p2 (.cons p11 (.cons p577638793 .nil))) (by decide +kernel)
private theorem row28181 : Covered 28181 28182 :=
  one (certified_pair (j:=28181) (d:=549) p12708052349 p12708053447 (by decide +kernel))
private theorem p68327713 : Nat.Prime 68327713 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 6), (29, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p101 .nil)))) (by decide +kernel)
private theorem p12708954619 : Nat.Prime 12708954619 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (31, 1), (68327713, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p68327713 .nil)))) (by decide +kernel)
private theorem p6229 : Nat.Prime 6229 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (173, 1)]) (.cons p2 (.cons p3 (.cons p173 .nil))) (by decide +kernel)
private theorem p24917 : Nat.Prime 24917 :=
  certified_prime (a:=2) (f:=[(2, 2), (6229, 1)]) (.cons p2 (.cons p6229 .nil)) (by decide +kernel)
private theorem p149503 : Nat.Prime 149503 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (24917, 1)]) (.cons p2 (.cons p3 (.cons p24917 .nil))) (by decide +kernel)
private theorem p3289067 : Nat.Prime 3289067 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (149503, 1)]) (.cons p2 (.cons p11 (.cons p149503 .nil))) (by decide +kernel)
private theorem p12708954889 : Nat.Prime 12708954889 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 3), (3, 1), (7, 1), (23, 1), (3289067, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 (.cons p3289067 .nil))))) (by decide +kernel)
private theorem row28182 : Covered 28182 28183 :=
  one (certified_pair (j:=28182) (d:=135) p12708954619 p12708954889 (by decide +kernel))
private theorem p431 : Nat.Prime 431 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p43 .nil))) (by decide +kernel)
private theorem p863 : Nat.Prime 863 :=
  certified_prime (a:=5) (f:=[(2, 1), (431, 1)]) (.cons p2 (.cons p431 .nil)) (by decide +kernel)
private theorem p74219 : Nat.Prime 74219 :=
  certified_prime (a:=2) (f:=[(2, 1), (43, 1), (863, 1)]) (.cons p2 (.cons p43 (.cons p863 .nil))) (by decide +kernel)
private theorem p12709855313 : Nat.Prime 12709855313 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (7, 1), (11, 1), (139, 1), (74219, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p139 (.cons p74219 .nil))))) (by decide +kernel)
private theorem p1103 : Nat.Prime 1103 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (29, 1)]) (.cons p2 (.cons p19 (.cons p29 .nil))) (by decide +kernel)
private theorem p227 : Nat.Prime 227 :=
  certified_prime (a:=2) (f:=[(2, 1), (113, 1)]) (.cons p2 (.cons p113 .nil)) (by decide +kernel)
private theorem p24517 : Nat.Prime 24517 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 3), (227, 1)]) (.cons p2 (.cons p3 (.cons p227 .nil))) (by decide +kernel)
private theorem p12709857971 : Nat.Prime 12709857971 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (47, 1), (1103, 1), (24517, 1)]) (.cons p2 (.cons p5 (.cons p47 (.cons p1103 (.cons p24517 .nil))))) (by decide +kernel)
private theorem row28183 : Covered 28183 28184 :=
  one (certified_pair (j:=28183) (d:=1329) p12709855313 p12709857971 (by decide +kernel))
private theorem p881 : Nat.Prime 881 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (11, 1)]) (.cons p2 (.cons p5 (.cons p11 .nil))) (by decide +kernel)
private theorem p102506113 : Nat.Prime 102506113 :=
  certified_prime (a:=5) (f:=[(2, 7), (3, 2), (101, 1), (881, 1)]) (.cons p2 (.cons p3 (.cons p101 (.cons p881 .nil)))) (by decide +kernel)
private theorem p12710758013 : Nat.Prime 12710758013 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (31, 1), (102506113, 1)]) (.cons p2 (.cons p31 (.cons p102506113 .nil))) (by decide +kernel)
private theorem p167 : Nat.Prime 167 :=
  certified_prime (a:=5) (f:=[(2, 1), (83, 1)]) (.cons p2 (.cons p83 .nil)) (by decide +kernel)
private theorem p1049 : Nat.Prime 1049 :=
  certified_prime (a:=3) (f:=[(2, 3), (131, 1)]) (.cons p2 (.cons p131 .nil)) (by decide +kernel)
private theorem p2099 : Nat.Prime 2099 :=
  certified_prime (a:=2) (f:=[(2, 1), (1049, 1)]) (.cons p2 (.cons p1049 .nil)) (by decide +kernel)
private theorem p29387 : Nat.Prime 29387 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (2099, 1)]) (.cons p2 (.cons p7 (.cons p2099 .nil))) (by decide +kernel)
private theorem p12710759111 : Nat.Prime 12710759111 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (37, 1), (167, 1), (29387, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p37 (.cons p167 (.cons p29387 .nil)))))) (by decide +kernel)
private theorem row28184 : Covered 28184 28185 :=
  one (certified_pair (j:=28184) (d:=549) p12710758013 p12710759111 (by decide +kernel))
private theorem p1051 : Nat.Prime 1051 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p409 : Nat.Prime 409 :=
  certified_prime (a:=21) (f:=[(2, 3), (3, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p8999 : Nat.Prime 8999 :=
  certified_prime (a:=7) (f:=[(2, 1), (11, 1), (409, 1)]) (.cons p2 (.cons p11 (.cons p409 .nil))) (by decide +kernel)
private theorem p71993 : Nat.Prime 71993 :=
  certified_prime (a:=3) (f:=[(2, 3), (8999, 1)]) (.cons p2 (.cons p8999 .nil)) (by decide +kernel)
private theorem p151329287 : Nat.Prime 151329287 :=
  certified_prime (a:=5) (f:=[(2, 1), (1051, 1), (71993, 1)]) (.cons p2 (.cons p1051 (.cons p71993 .nil))) (by decide +kernel)
private theorem p12711660109 : Nat.Prime 12711660109 :=
  certified_prime_with_fuel (fuel:=34) (a:=14) (f:=[(2, 2), (3, 1), (7, 1), (151329287, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p151329287 .nil)))) (by decide +kernel)
private theorem p1223 : Nat.Prime 1223 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (47, 1)]) (.cons p2 (.cons p13 (.cons p47 .nil))) (by decide +kernel)
private theorem p2447 : Nat.Prime 2447 :=
  certified_prime (a:=5) (f:=[(2, 1), (1223, 1)]) (.cons p2 (.cons p1223 .nil)) (by decide +kernel)
private theorem p12711660919 : Nat.Prime 12711660919 :=
  certified_prime_with_fuel (fuel:=34) (a:=12) (f:=[(2, 1), (3, 1), (11, 1), (31, 1), (2447, 1), (2539, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p31 (.cons p2447 (.cons p2539 .nil)))))) (by decide +kernel)
private theorem row28185 : Covered 28185 28186 :=
  one (certified_pair (j:=28185) (d:=405) p12711660109 p12711660919 (by decide +kernel))
private theorem p677 : Nat.Prime 677 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 2)]) (.cons p2 (.cons p13 .nil)) (by decide +kernel)
private theorem p67 : Nat.Prime 67 := by norm_num
private theorem p8443 : Nat.Prime 8443 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p67 .nil)))) (by decide +kernel)
private theorem p33773 : Nat.Prime 33773 :=
  certified_prime (a:=2) (f:=[(2, 2), (8443, 1)]) (.cons p2 (.cons p8443 .nil)) (by decide +kernel)
private theorem p12712562477 : Nat.Prime 12712562477 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (139, 1), (677, 1), (33773, 1)]) (.cons p2 (.cons p139 (.cons p677 (.cons p33773 .nil)))) (by decide +kernel)
private theorem p281 : Nat.Prime 281 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (7, 1)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p1291 : Nat.Prime 1291 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43 .nil)))) (by decide +kernel)
private theorem p12911 : Nat.Prime 12911 :=
  certified_prime (a:=23) (f:=[(2, 1), (5, 1), (1291, 1)]) (.cons p2 (.cons p5 (.cons p1291 .nil))) (by decide +kernel)
private theorem p154933 : Nat.Prime 154933 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (12911, 1)]) (.cons p2 (.cons p3 (.cons p12911 .nil))) (by decide +kernel)
private theorem p6356281259 : Nat.Prime 6356281259 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (73, 1), (281, 1), (154933, 1)]) (.cons p2 (.cons p73 (.cons p281 (.cons p154933 .nil)))) (by decide +kernel)
private theorem p12712562519 : Nat.Prime 12712562519 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 1), (6356281259, 1)]) (.cons p2 (.cons p6356281259 .nil)) (by decide +kernel)
private theorem row28186 : Covered 28186 28187 :=
  one (certified_pair (j:=28186) (d:=21) p12712562477 p12712562519 (by decide +kernel))
private theorem p239 : Nat.Prime 239 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p7 (.cons p17 .nil))) (by decide +kernel)
private theorem p2917 : Nat.Prime 2917 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 6)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p12713464469 : Nat.Prime 12713464469 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (47, 1), (97, 1), (239, 1), (2917, 1)]) (.cons p2 (.cons p47 (.cons p97 (.cons p239 (.cons p2917 .nil))))) (by decide +kernel)
private theorem p1931 : Nat.Prime 1931 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (193, 1)]) (.cons p2 (.cons p5 (.cons p193 .nil))) (by decide +kernel)
private theorem p293 : Nat.Prime 293 :=
  certified_prime (a:=2) (f:=[(2, 2), (73, 1)]) (.cons p2 (.cons p73 .nil)) (by decide +kernel)
private theorem p3517 : Nat.Prime 3517 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (293, 1)]) (.cons p2 (.cons p3 (.cons p293 .nil))) (by decide +kernel)
private theorem p126613 : Nat.Prime 126613 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (3517, 1)]) (.cons p2 (.cons p3 (.cons p3517 .nil))) (by decide +kernel)
private theorem p6356732279 : Nat.Prime 6356732279 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (13, 1), (1931, 1), (126613, 1)]) (.cons p2 (.cons p13 (.cons p1931 (.cons p126613 .nil)))) (by decide +kernel)
private theorem p12713464559 : Nat.Prime 12713464559 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (6356732279, 1)]) (.cons p2 (.cons p6356732279 .nil)) (by decide +kernel)
private theorem row28187 : Covered 28187 28188 :=
  one (certified_pair (j:=28187) (d:=45) p12713464469 p12713464559 (by decide +kernel))
private theorem p7151 : Nat.Prime 7151 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (11, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p14303 : Nat.Prime 14303 :=
  certified_prime (a:=5) (f:=[(2, 1), (7151, 1)]) (.cons p2 (.cons p7151 .nil)) (by decide +kernel)
private theorem p12714365791 : Nat.Prime 12714365791 :=
  certified_prime_with_fuel (fuel:=34) (a:=12) (f:=[(2, 1), (3, 2), (5, 1), (7, 1), (17, 1), (83, 1), (14303, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p17 (.cons p83 (.cons p14303 .nil))))))) (by decide +kernel)
private theorem p211 : Nat.Prime 211 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p2753 : Nat.Prime 2753 :=
  certified_prime (a:=3) (f:=[(2, 6), (43, 1)]) (.cons p2 (.cons p43 .nil)) (by decide +kernel)
private theorem p55764769 : Nat.Prime 55764769 :=
  certified_prime (a:=26) (f:=[(2, 5), (3, 1), (211, 1), (2753, 1)]) (.cons p2 (.cons p3 (.cons p211 (.cons p2753 .nil)))) (by decide +kernel)
private theorem p12714367333 : Nat.Prime 12714367333 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (19, 1), (55764769, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p55764769 .nil)))) (by decide +kernel)
private theorem row28188 : Covered 28188 28189 :=
  one (certified_pair (j:=28188) (d:=771) p12714365791 p12714367333 (by decide +kernel))
private theorem p379 : Nat.Prime 379 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p6351283 : Nat.Prime 6351283 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 2), (19, 1), (379, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p379 .nil))))) (by decide +kernel)
private theorem p12715268567 : Nat.Prime 12715268567 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 1), (11, 1), (13, 1), (6351283, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p13 (.cons p6351283 .nil))))) (by decide +kernel)
private theorem p449 : Nat.Prime 449 :=
  certified_prime (a:=3) (f:=[(2, 6), (7, 1)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p179 : Nat.Prime 179 :=
  certified_prime (a:=2) (f:=[(2, 1), (89, 1)]) (.cons p2 (.cons p89 .nil)) (by decide +kernel)
private theorem p359 : Nat.Prime 359 :=
  certified_prime (a:=7) (f:=[(2, 1), (179, 1)]) (.cons p2 (.cons p179 .nil)) (by decide +kernel)
private theorem p24413 : Nat.Prime 24413 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (359, 1)]) (.cons p2 (.cons p17 (.cons p359 .nil))) (by decide +kernel)
private theorem p7079771 : Nat.Prime 7079771 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (29, 1), (24413, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p24413 .nil)))) (by decide +kernel)
private theorem p12715268717 : Nat.Prime 12715268717 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (449, 1), (7079771, 1)]) (.cons p2 (.cons p449 (.cons p7079771 .nil))) (by decide +kernel)
private theorem row28189 : Covered 28189 28190 :=
  one (certified_pair (j:=28189) (d:=75) p12715268567 p12715268717 (by decide +kernel))
private theorem p331 : Nat.Prime 331 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p9931 : Nat.Prime 9931 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (5, 1), (331, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p331 .nil)))) (by decide +kernel)
private theorem p357517 : Nat.Prime 357517 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (9931, 1)]) (.cons p2 (.cons p3 (.cons p9931 .nil))) (by decide +kernel)
private theorem p2145103 : Nat.Prime 2145103 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (357517, 1)]) (.cons p2 (.cons p3 (.cons p357517 .nil))) (by decide +kernel)
private theorem p244541743 : Nat.Prime 244541743 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (19, 1), (2145103, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p2145103 .nil)))) (by decide +kernel)
private theorem p12716170637 : Nat.Prime 12716170637 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (13, 1), (244541743, 1)]) (.cons p2 (.cons p13 (.cons p244541743 .nil))) (by decide +kernel)
private theorem p271 : Nat.Prime 271 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p4337 : Nat.Prime 4337 :=
  certified_prime (a:=3) (f:=[(2, 4), (271, 1)]) (.cons p2 (.cons p271 .nil)) (by decide +kernel)
private theorem p97816699 : Nat.Prime 97816699 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (179, 1), (4337, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p179 (.cons p4337 .nil))))) (by decide +kernel)
private theorem p12716170871 : Nat.Prime 12716170871 :=
  certified_prime_with_fuel (fuel:=34) (a:=29) (f:=[(2, 1), (5, 1), (13, 1), (97816699, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p97816699 .nil)))) (by decide +kernel)
private theorem row28190 : Covered 28190 28191 :=
  one (certified_pair (j:=28190) (d:=117) p12716170637 p12716170871 (by decide +kernel))
private theorem p557 : Nat.Prime 557 :=
  certified_prime (a:=2) (f:=[(2, 2), (139, 1)]) (.cons p2 (.cons p139 .nil)) (by decide +kernel)
private theorem p3673 : Nat.Prime 3673 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p1059755999 : Nat.Prime 1059755999 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (37, 1), (557, 1), (3673, 1)]) (.cons p2 (.cons p7 (.cons p37 (.cons p557 (.cons p3673 .nil))))) (by decide +kernel)
private theorem p12717071989 : Nat.Prime 12717071989 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 2), (3, 1), (1059755999, 1)]) (.cons p2 (.cons p3 (.cons p1059755999 .nil))) (by decide +kernel)
private theorem p107 : Nat.Prime 107 :=
  certified_prime (a:=2) (f:=[(2, 1), (53, 1)]) (.cons p2 (.cons p53 .nil)) (by decide +kernel)
private theorem p3697 : Nat.Prime 3697 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p111553279 : Nat.Prime 111553279 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (47, 1), (107, 1), (3697, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p107 (.cons p3697 .nil))))) (by decide +kernel)
private theorem p12717073807 : Nat.Prime 12717073807 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (19, 1), (111553279, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p111553279 .nil)))) (by decide +kernel)
private theorem row28191 : Covered 28191 28192 :=
  one (certified_pair (j:=28191) (d:=909) p12717071989 p12717073807 (by decide +kernel))
private theorem p487 : Nat.Prime 487 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 5)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p1009 : Nat.Prime 1009 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p647 : Nat.Prime 647 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (19, 1)]) (.cons p2 (.cons p17 (.cons p19 .nil))) (by decide +kernel)
private theorem p12941 : Nat.Prime 12941 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (647, 1)]) (.cons p2 (.cons p5 (.cons p647 .nil))) (by decide +kernel)
private theorem p12717974807 : Nat.Prime 12717974807 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (487, 1), (1009, 1), (12941, 1)]) (.cons p2 (.cons p487 (.cons p1009 (.cons p12941 .nil)))) (by decide +kernel)
private theorem p1932823 : Nat.Prime 1932823 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 5), (41, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p97 .nil)))) (by decide +kernel)
private theorem p12717975341 : Nat.Prime 12717975341 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (47, 1), (1932823, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p47 (.cons p1932823 .nil))))) (by decide +kernel)
private theorem row28192 : Covered 28192 28193 :=
  one (certified_pair (j:=28192) (d:=267) p12717974807 p12717975341 (by decide +kernel))
private theorem p5861 : Nat.Prime 5861 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (293, 1)]) (.cons p2 (.cons p5 (.cons p293 .nil))) (by decide +kernel)
private theorem p351661 : Nat.Prime 351661 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (5861, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p5861 .nil)))) (by decide +kernel)
private theorem p7736543 : Nat.Prime 7736543 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (351661, 1)]) (.cons p2 (.cons p11 (.cons p351661 .nil))) (by decide +kernel)
private theorem p46419259 : Nat.Prime 46419259 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7736543, 1)]) (.cons p2 (.cons p3 (.cons p7736543 .nil))) (by decide +kernel)
private theorem p12718876967 : Nat.Prime 12718876967 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (137, 1), (46419259, 1)]) (.cons p2 (.cons p137 (.cons p46419259 .nil))) (by decide +kernel)
private theorem p33122077 : Nat.Prime 33122077 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (13, 1), (241, 1), (881, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p241 (.cons p881 .nil))))) (by decide +kernel)
private theorem p529953233 : Nat.Prime 529953233 :=
  certified_prime (a:=3) (f:=[(2, 4), (33122077, 1)]) (.cons p2 (.cons p33122077 .nil)) (by decide +kernel)
private theorem p3179719399 : Nat.Prime 3179719399 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (529953233, 1)]) (.cons p2 (.cons p3 (.cons p529953233 .nil))) (by decide +kernel)
private theorem p12718877597 : Nat.Prime 12718877597 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3179719399, 1)]) (.cons p2 (.cons p3179719399 .nil)) (by decide +kernel)
private theorem row28193 : Covered 28193 28194 :=
  one (certified_pair (j:=28193) (d:=315) p12718876967 p12718877597 (by decide +kernel))
private theorem p1709 : Nat.Prime 1709 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (61, 1)]) (.cons p2 (.cons p7 (.cons p61 .nil))) (by decide +kernel)
private theorem p100950631 : Nat.Prime 100950631 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (179, 1), (1709, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p179 (.cons p1709 .nil)))))) (by decide +kernel)
private theorem p12719779507 : Nat.Prime 12719779507 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (100950631, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p100950631 .nil)))) (by decide +kernel)
private theorem p1567 : Nat.Prime 1567 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p9403 : Nat.Prime 9403 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1567, 1)]) (.cons p2 (.cons p3 (.cons p1567 .nil))) (by decide +kernel)
private theorem p4344187 : Nat.Prime 4344187 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (9403, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p9403 .nil))))) (by decide +kernel)
private theorem p12719779537 : Nat.Prime 12719779537 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 4), (3, 1), (61, 1), (4344187, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p4344187 .nil)))) (by decide +kernel)
private theorem row28194 : Covered 28194 28195 :=
  one (certified_pair (j:=28194) (d:=15) p12719779507 p12719779537 (by decide +kernel))
private theorem p751 : Nat.Prime 751 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 3)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p2129 : Nat.Prime 2129 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (19, 1)]) (.cons p2 (.cons p7 (.cons p19 .nil))) (by decide +kernel)
private theorem p28779823 : Nat.Prime 28779823 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (751, 1), (2129, 1)]) (.cons p2 (.cons p3 (.cons p751 (.cons p2129 .nil)))) (by decide +kernel)
private theorem p12720681767 : Nat.Prime 12720681767 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 1), (13, 1), (17, 1), (28779823, 1)]) (.cons p2 (.cons p13 (.cons p17 (.cons p28779823 .nil)))) (by decide +kernel)
private theorem p269 : Nat.Prime 269 :=
  certified_prime (a:=2) (f:=[(2, 2), (67, 1)]) (.cons p2 (.cons p67 .nil)) (by decide +kernel)
private theorem p1181 : Nat.Prime 1181 :=
  certified_prime (a:=7) (f:=[(2, 2), (5, 1), (59, 1)]) (.cons p2 (.cons p5 (.cons p59 .nil))) (by decide +kernel)
private theorem p30707 : Nat.Prime 30707 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (1181, 1)]) (.cons p2 (.cons p13 (.cons p1181 .nil))) (by decide +kernel)
private theorem p12720681821 : Nat.Prime 12720681821 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 2), (5, 1), (7, 1), (11, 1), (269, 1), (30707, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p269 (.cons p30707 .nil)))))) (by decide +kernel)
private theorem row28195 : Covered 28195 28196 :=
  one (certified_pair (j:=28195) (d:=27) p12720681767 p12720681821 (by decide +kernel))
private theorem p3121 : Nat.Prime 3121 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p16872127 : Nat.Prime 16872127 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (17, 1), (53, 1), (3121, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p53 (.cons p3121 .nil))))) (by decide +kernel)
private theorem p12721583759 : Nat.Prime 12721583759 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (13, 1), (29, 1), (16872127, 1)]) (.cons p2 (.cons p13 (.cons p29 (.cons p16872127 .nil)))) (by decide +kernel)
private theorem p7019 : Nat.Prime 7019 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 2), (29, 1)]) (.cons p2 (.cons p11 (.cons p29 .nil))) (by decide +kernel)
private theorem p1066889 : Nat.Prime 1066889 :=
  certified_prime (a:=3) (f:=[(2, 3), (19, 1), (7019, 1)]) (.cons p2 (.cons p19 (.cons p7019 .nil))) (by decide +kernel)
private theorem p12721584437 : Nat.Prime 12721584437 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (11, 1), (271, 1), (1066889, 1)]) (.cons p2 (.cons p11 (.cons p271 (.cons p1066889 .nil)))) (by decide +kernel)
private theorem row28196 : Covered 28196 28197 :=
  one (certified_pair (j:=28196) (d:=339) p12721583759 p12721584437 (by decide +kernel))
private theorem p7561 : Nat.Prime 7561 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 3), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p607 : Nat.Prime 607 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p101 .nil))) (by decide +kernel)
private theorem p40063 : Nat.Prime 40063 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (607, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p607 .nil)))) (by decide +kernel)
private theorem p12722486407 : Nat.Prime 12722486407 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 1), (3, 1), (7, 1), (7561, 1), (40063, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p7561 (.cons p40063 .nil))))) (by decide +kernel)
private theorem p212041441 : Nat.Prime 212041441 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 2), (5, 1), (13, 1), (47, 1), (241, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p47 (.cons p241 .nil)))))) (by decide +kernel)
private theorem p12722486461 : Nat.Prime 12722486461 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (212041441, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p212041441 .nil)))) (by decide +kernel)
private theorem row28197 : Covered 28197 28198 :=
  one (certified_pair (j:=28197) (d:=27) p12722486407 p12722486461 (by decide +kernel))
private theorem p383 : Nat.Prime 383 :=
  certified_prime (a:=5) (f:=[(2, 1), (191, 1)]) (.cons p2 (.cons p191 .nil)) (by decide +kernel)
private theorem p353 : Nat.Prime 353 :=
  certified_prime (a:=3) (f:=[(2, 5), (11, 1)]) (.cons p2 (.cons p11 .nil)) (by decide +kernel)
private theorem p4943 : Nat.Prime 4943 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (353, 1)]) (.cons p2 (.cons p7 (.cons p353 .nil))) (by decide +kernel)
private theorem p9887 : Nat.Prime 9887 :=
  certified_prime (a:=5) (f:=[(2, 1), (4943, 1)]) (.cons p2 (.cons p4943 .nil)) (by decide +kernel)
private theorem p2076271 : Nat.Prime 2076271 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (9887, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p9887 .nil))))) (by decide +kernel)
private theorem p1590423587 : Nat.Prime 1590423587 :=
  certified_prime (a:=2) (f:=[(2, 1), (383, 1), (2076271, 1)]) (.cons p2 (.cons p383 (.cons p2076271 .nil))) (by decide +kernel)
private theorem p12723388697 : Nat.Prime 12723388697 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (1590423587, 1)]) (.cons p2 (.cons p1590423587 .nil)) (by decide +kernel)
private theorem p1433 : Nat.Prime 1433 :=
  certified_prime (a:=3) (f:=[(2, 3), (179, 1)]) (.cons p2 (.cons p179 .nil)) (by decide +kernel)
private theorem p20063 : Nat.Prime 20063 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (1433, 1)]) (.cons p2 (.cons p7 (.cons p1433 .nil))) (by decide +kernel)
private theorem p40127 : Nat.Prime 40127 :=
  certified_prime (a:=5) (f:=[(2, 1), (20063, 1)]) (.cons p2 (.cons p20063 .nil)) (by decide +kernel)
private theorem p12723388907 : Nat.Prime 12723388907 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (23, 1), (61, 1), (113, 1), (40127, 1)]) (.cons p2 (.cons p23 (.cons p61 (.cons p113 (.cons p40127 .nil))))) (by decide +kernel)
private theorem row28198 : Covered 28198 28199 :=
  one (certified_pair (j:=28198) (d:=105) p12723388697 p12723388907 (by decide +kernel))
private theorem p1303 : Nat.Prime 1303 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (7, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 .nil)))) (by decide +kernel)
private theorem p11909 : Nat.Prime 11909 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (229, 1)]) (.cons p2 (.cons p13 (.cons p229 .nil))) (by decide +kernel)
private theorem p6362145071 : Nat.Prime 6362145071 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (41, 1), (1303, 1), (11909, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p1303 (.cons p11909 .nil))))) (by decide +kernel)
private theorem p12724290143 : Nat.Prime 12724290143 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (6362145071, 1)]) (.cons p2 (.cons p6362145071 .nil)) (by decide +kernel)
private theorem p997 : Nat.Prime 997 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p83 .nil))) (by decide +kernel)
private theorem p37537 : Nat.Prime 37537 :=
  certified_prime (a:=13) (f:=[(2, 5), (3, 1), (17, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p23 .nil)))) (by decide +kernel)
private theorem p12724292261 : Nat.Prime 12724292261 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 2), (5, 1), (17, 1), (997, 1), (37537, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p997 (.cons p37537 .nil))))) (by decide +kernel)
private theorem row28199 : Covered 28199 28200 :=
  one (certified_pair (j:=28199) (d:=1059) p12724290143 p12724292261 (by decide +kernel))
private theorem p1279 : Nat.Prime 1279 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (71, 1)]) (.cons p2 (.cons p3 (.cons p71 .nil))) (by decide +kernel)
private theorem p15349 : Nat.Prime 15349 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1279, 1)]) (.cons p2 (.cons p3 (.cons p1279 .nil))) (by decide +kernel)
private theorem p982337 : Nat.Prime 982337 :=
  certified_prime (a:=3) (f:=[(2, 6), (15349, 1)]) (.cons p2 (.cons p15349 .nil)) (by decide +kernel)
private theorem p12725193499 : Nat.Prime 12725193499 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (17, 1), (127, 1), (982337, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p127 (.cons p982337 .nil))))) (by decide +kernel)
private theorem p1803457 : Nat.Prime 1803457 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 2), (31, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p101 .nil)))) (by decide +kernel)
private theorem p10820743 : Nat.Prime 10820743 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1803457, 1)]) (.cons p2 (.cons p3 (.cons p1803457 .nil))) (by decide +kernel)
private theorem p12725193769 : Nat.Prime 12725193769 :=
  certified_prime_with_fuel (fuel:=34) (a:=23) (f:=[(2, 3), (3, 1), (7, 2), (10820743, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p10820743 .nil)))) (by decide +kernel)
private theorem row28200 : Covered 28200 28201 :=
  one (certified_pair (j:=28200) (d:=135) p12725193499 p12725193769 (by decide +kernel))
private theorem p991 : Nat.Prime 991 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p2126687 : Nat.Prime 2126687 :=
  certified_prime (a:=5) (f:=[(2, 1), (29, 1), (37, 1), (991, 1)]) (.cons p2 (.cons p29 (.cons p37 (.cons p991 .nil)))) (by decide +kernel)
private theorem p12726095009 : Nat.Prime 12726095009 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (11, 1), (17, 1), (2126687, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p2126687 .nil)))) (by decide +kernel)
private theorem p5953 : Nat.Prime 5953 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p97171 : Nat.Prime 97171 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (5, 1), (41, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 (.cons p79 .nil))))) (by decide +kernel)
private theorem p12726097187 : Nat.Prime 12726097187 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (11, 1), (5953, 1), (97171, 1)]) (.cons p2 (.cons p11 (.cons p5953 (.cons p97171 .nil)))) (by decide +kernel)
private theorem row28201 : Covered 28201 28202 :=
  one (certified_pair (j:=28201) (d:=1089) p12726095009 p12726097187 (by decide +kernel))
private theorem p20047 : Nat.Prime 20047 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (257, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p257 .nil)))) (by decide +kernel)
private theorem p12726998327 : Nat.Prime 12726998327 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 1), (137, 1), (331, 1), (20047, 1)]) (.cons p2 (.cons p7 (.cons p137 (.cons p331 (.cons p20047 .nil))))) (by decide +kernel)
private theorem p853 : Nat.Prime 853 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p71 .nil))) (by decide +kernel)
private theorem p443 : Nat.Prime 443 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (17, 1)]) (.cons p2 (.cons p13 (.cons p17 .nil))) (by decide +kernel)
private theorem p373007 : Nat.Prime 373007 :=
  certified_prime (a:=5) (f:=[(2, 1), (421, 1), (443, 1)]) (.cons p2 (.cons p421 (.cons p443 .nil))) (by decide +kernel)
private theorem p636349943 : Nat.Prime 636349943 :=
  certified_prime (a:=5) (f:=[(2, 1), (853, 1), (373007, 1)]) (.cons p2 (.cons p853 (.cons p373007 .nil))) (by decide +kernel)
private theorem p12726998861 : Nat.Prime 12726998861 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (636349943, 1)]) (.cons p2 (.cons p5 (.cons p636349943 .nil))) (by decide +kernel)
private theorem row28202 : Covered 28202 28203 :=
  one (certified_pair (j:=28202) (d:=267) p12726998327 p12726998861 (by decide +kernel))
private theorem p424263361 : Nat.Prime 424263361 :=
  certified_prime (a:=13) (f:=[(2, 6), (3, 1), (5, 1), (47, 1), (9403, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p47 (.cons p9403 .nil))))) (by decide +kernel)
private theorem p12727900831 : Nat.Prime 12727900831 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (424263361, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p424263361 .nil)))) (by decide +kernel)
private theorem p6202681 : Nat.Prime 6202681 :=
  certified_prime (a:=51) (f:=[(2, 3), (3, 1), (5, 1), (11, 1), (37, 1), (127, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p37 (.cons p127 .nil)))))) (by decide +kernel)
private theorem p12727901413 : Nat.Prime 12727901413 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 2), (3, 3), (19, 1), (6202681, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p6202681 .nil)))) (by decide +kernel)
private theorem row28203 : Covered 28203 28204 :=
  one (certified_pair (j:=28203) (d:=291) p12727900831 p12727901413 (by decide +kernel))
private theorem p233 : Nat.Prime 233 :=
  certified_prime (a:=3) (f:=[(2, 3), (29, 1)]) (.cons p2 (.cons p29 .nil)) (by decide +kernel)
private theorem p2797 : Nat.Prime 2797 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (233, 1)]) (.cons p2 (.cons p3 (.cons p233 .nil))) (by decide +kernel)
private theorem p100693 : Nat.Prime 100693 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (2797, 1)]) (.cons p2 (.cons p3 (.cons p2797 .nil))) (by decide +kernel)
private theorem p12728803517 : Nat.Prime 12728803517 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (11, 1), (13, 2), (17, 1), (100693, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p17 (.cons p100693 .nil))))) (by decide +kernel)
private theorem p6173 : Nat.Prime 6173 :=
  certified_prime (a:=2) (f:=[(2, 2), (1543, 1)]) (.cons p2 (.cons p1543 .nil)) (by decide +kernel)
private theorem p12347 : Nat.Prime 12347 :=
  certified_prime (a:=2) (f:=[(2, 1), (6173, 1)]) (.cons p2 (.cons p6173 .nil)) (by decide +kernel)
private theorem p370411 : Nat.Prime 370411 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (12347, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p12347 .nil)))) (by decide +kernel)
private theorem p52598363 : Nat.Prime 52598363 :=
  certified_prime (a:=2) (f:=[(2, 1), (71, 1), (370411, 1)]) (.cons p2 (.cons p71 (.cons p370411 .nil))) (by decide +kernel)
private theorem p12728803847 : Nat.Prime 12728803847 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (11, 2), (52598363, 1)]) (.cons p2 (.cons p11 (.cons p52598363 .nil))) (by decide +kernel)
private theorem row28204 : Covered 28204 28205 :=
  one (certified_pair (j:=28204) (d:=165) p12728803517 p12728803847 (by decide +kernel))
private theorem p419 : Nat.Prime 419 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (19, 1)]) (.cons p2 (.cons p11 (.cons p19 .nil))) (by decide +kernel)
private theorem p33023 : Nat.Prime 33023 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (19, 1), (79, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p79 .nil)))) (by decide +kernel)
private theorem p55346549 : Nat.Prime 55346549 :=
  certified_prime (a:=2) (f:=[(2, 2), (419, 1), (33023, 1)]) (.cons p2 (.cons p419 (.cons p33023 .nil))) (by decide +kernel)
private theorem p12729706271 : Nat.Prime 12729706271 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (23, 1), (55346549, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p55346549 .nil)))) (by decide +kernel)
private theorem p8059 : Nat.Prime 8059 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p79 .nil)))) (by decide +kernel)
private theorem p12729706277 : Nat.Prime 12729706277 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 2), (8059, 2)]) (.cons p2 (.cons p7 (.cons p8059 .nil))) (by decide +kernel)
private theorem row28205 : Covered 28205 28206 :=
  one (certified_pair (j:=28205) (d:=3) p12729706271 p12729706277 (by decide +kernel))
private theorem p5197 : Nat.Prime 5197 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (433, 1)]) (.cons p2 (.cons p3 (.cons p433 .nil))) (by decide +kernel)
private theorem p51971 : Nat.Prime 51971 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (5197, 1)]) (.cons p2 (.cons p5 (.cons p5197 .nil))) (by decide +kernel)
private theorem p12730608277 : Nat.Prime 12730608277 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (137, 1), (149, 1), (51971, 1)]) (.cons p2 (.cons p3 (.cons p137 (.cons p149 (.cons p51971 .nil))))) (by decide +kernel)
private theorem p199 : Nat.Prime 199 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p91939 : Nat.Prime 91939 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (199, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p199 .nil))))) (by decide +kernel)
private theorem p192888023 : Nat.Prime 192888023 :=
  certified_prime (a:=5) (f:=[(2, 1), (1049, 1), (91939, 1)]) (.cons p2 (.cons p1049 (.cons p91939 .nil))) (by decide +kernel)
private theorem p12730609519 : Nat.Prime 12730609519 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (192888023, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p192888023 .nil)))) (by decide +kernel)
private theorem row28206 : Covered 28206 28207 :=
  one (certified_pair (j:=28206) (d:=621) p12730608277 p12730609519 (by decide +kernel))
private theorem p2371 : Nat.Prime 2371 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p79 .nil)))) (by decide +kernel)
private theorem p839 : Nat.Prime 839 :=
  certified_prime (a:=11) (f:=[(2, 1), (419, 1)]) (.cons p2 (.cons p419 .nil)) (by decide +kernel)
private theorem p67121 : Nat.Prime 67121 :=
  certified_prime (a:=6) (f:=[(2, 4), (5, 1), (839, 1)]) (.cons p2 (.cons p5 (.cons p839 .nil))) (by decide +kernel)
private theorem p12731511281 : Nat.Prime 12731511281 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (5, 1), (2371, 1), (67121, 1)]) (.cons p2 (.cons p5 (.cons p2371 (.cons p67121 .nil)))) (by decide +kernel)
private theorem p3288097 : Nat.Prime 3288097 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 2), (7, 2), (233, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p233 .nil)))) (by decide +kernel)
private theorem p52609553 : Nat.Prime 52609553 :=
  certified_prime (a:=3) (f:=[(2, 4), (3288097, 1)]) (.cons p2 (.cons p3288097 .nil)) (by decide +kernel)
private theorem p12731511827 : Nat.Prime 12731511827 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (11, 2), (52609553, 1)]) (.cons p2 (.cons p11 (.cons p52609553 .nil))) (by decide +kernel)
private theorem row28207 : Covered 28207 28208 :=
  one (certified_pair (j:=28207) (d:=273) p12731511281 p12731511827 (by decide +kernel))
private theorem p9157 : Nat.Prime 9157 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p109 .nil)))) (by decide +kernel)
private theorem p36629 : Nat.Prime 36629 :=
  certified_prime (a:=2) (f:=[(2, 2), (9157, 1)]) (.cons p2 (.cons p9157 .nil)) (by decide +kernel)
private theorem p73259 : Nat.Prime 73259 :=
  certified_prime (a:=2) (f:=[(2, 1), (36629, 1)]) (.cons p2 (.cons p36629 .nil)) (by decide +kernel)
private theorem p6366207101 : Nat.Prime 6366207101 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 2), (11, 1), (79, 1), (73259, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p79 (.cons p73259 .nil))))) (by decide +kernel)
private theorem p12732414203 : Nat.Prime 12732414203 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (6366207101, 1)]) (.cons p2 (.cons p6366207101 .nil)) (by decide +kernel)
private theorem p318310357 : Nat.Prime 318310357 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (13, 1), (31, 1), (9403, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p31 (.cons p9403 .nil)))))) (by decide +kernel)
private theorem p12732414281 : Nat.Prime 12732414281 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 1), (318310357, 1)]) (.cons p2 (.cons p5 (.cons p318310357 .nil))) (by decide +kernel)
private theorem row28208 : Covered 28208 28209 :=
  one (certified_pair (j:=28208) (d:=39) p12732414203 p12732414281 (by decide +kernel))
private theorem p1889 : Nat.Prime 1889 :=
  certified_prime (a:=3) (f:=[(2, 5), (59, 1)]) (.cons p2 (.cons p59 .nil)) (by decide +kernel)
private theorem p3779 : Nat.Prime 3779 :=
  certified_prime (a:=2) (f:=[(2, 1), (1889, 1)]) (.cons p2 (.cons p1889 .nil)) (by decide +kernel)
private theorem p7559 : Nat.Prime 7559 :=
  certified_prime (a:=13) (f:=[(2, 1), (3779, 1)]) (.cons p2 (.cons p3779 .nil)) (by decide +kernel)
private theorem p12733316917 : Nat.Prime 12733316917 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 2), (3, 1), (229, 1), (613, 1), (7559, 1)]) (.cons p2 (.cons p3 (.cons p229 (.cons p613 (.cons p7559 .nil))))) (by decide +kernel)
private theorem p1259 : Nat.Prime 1259 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (37, 1)]) (.cons p2 (.cons p17 (.cons p37 .nil))) (by decide +kernel)
private theorem p2777 : Nat.Prime 2777 :=
  certified_prime (a:=3) (f:=[(2, 3), (347, 1)]) (.cons p2 (.cons p347 .nil)) (by decide +kernel)
private theorem p12733317007 : Nat.Prime 12733317007 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (3, 1), (607, 1), (1259, 1), (2777, 1)]) (.cons p2 (.cons p3 (.cons p607 (.cons p1259 (.cons p2777 .nil))))) (by decide +kernel)
private theorem row28209 : Covered 28209 28210 :=
  one (certified_pair (j:=28209) (d:=45) p12733316917 p12733317007 (by decide +kernel))
private theorem p29363 : Nat.Prime 29363 :=
  certified_prime (a:=2) (f:=[(2, 1), (53, 1), (277, 1)]) (.cons p2 (.cons p53 (.cons p277 .nil))) (by decide +kernel)
private theorem p176179 : Nat.Prime 176179 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (29363, 1)]) (.cons p2 (.cons p3 (.cons p29363 .nil))) (by decide +kernel)
private theorem p12734218121 : Nat.Prime 12734218121 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 1), (13, 1), (139, 1), (176179, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p139 (.cons p176179 .nil))))) (by decide +kernel)
private theorem p9479 : Nat.Prime 9479 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (677, 1)]) (.cons p2 (.cons p7 (.cons p677 .nil))) (by decide +kernel)
private theorem p35353 : Nat.Prime 35353 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (491, 1)]) (.cons p2 (.cons p3 (.cons p491 .nil))) (by decide +kernel)
private theorem p12734221307 : Nat.Prime 12734221307 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (19, 1), (9479, 1), (35353, 1)]) (.cons p2 (.cons p19 (.cons p9479 (.cons p35353 .nil)))) (by decide +kernel)
private theorem row28210 : Covered 28210 28211 :=
  one (certified_pair (j:=28210) (d:=1593) p12734218121 p12734221307 (by decide +kernel))
private theorem p1399 : Nat.Prime 1399 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 1), (233, 1)]) (.cons p2 (.cons p3 (.cons p233 .nil))) (by decide +kernel)
private theorem p33577 : Nat.Prime 33577 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (1399, 1)]) (.cons p2 (.cons p3 (.cons p1399 .nil))) (by decide +kernel)
private theorem p335771 : Nat.Prime 335771 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (33577, 1)]) (.cons p2 (.cons p5 (.cons p33577 .nil))) (by decide +kernel)
private theorem p12735122489 : Nat.Prime 12735122489 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (11, 1), (431, 1), (335771, 1)]) (.cons p2 (.cons p11 (.cons p431 (.cons p335771 .nil)))) (by decide +kernel)
private theorem p103 : Nat.Prime 103 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p7417 : Nat.Prime 7417 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (103, 1)]) (.cons p2 (.cons p3 (.cons p103 .nil))) (by decide +kernel)
private theorem p14551 : Nat.Prime 14551 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (97, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p97 .nil)))) (by decide +kernel)
private theorem p12735122507 : Nat.Prime 12735122507 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (59, 1), (7417, 1), (14551, 1)]) (.cons p2 (.cons p59 (.cons p7417 (.cons p14551 .nil)))) (by decide +kernel)
private theorem row28211 : Covered 28211 28212 :=
  one (certified_pair (j:=28211) (d:=9) p12735122489 p12735122507 (by decide +kernel))
private theorem p2729 : Nat.Prime 2729 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (31, 1)]) (.cons p2 (.cons p11 (.cons p31 .nil))) (by decide +kernel)
private theorem p3889 : Nat.Prime 3889 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 5)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p38891 : Nat.Prime 38891 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (3889, 1)]) (.cons p2 (.cons p5 (.cons p3889 .nil))) (by decide +kernel)
private theorem p12736024681 : Nat.Prime 12736024681 :=
  certified_prime_with_fuel (fuel:=34) (a:=22) (f:=[(2, 3), (3, 1), (5, 1), (2729, 1), (38891, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2729 (.cons p38891 .nil))))) (by decide +kernel)
private theorem p317 : Nat.Prime 317 :=
  certified_prime (a:=2) (f:=[(2, 2), (79, 1)]) (.cons p2 (.cons p79 .nil)) (by decide +kernel)
private theorem p159431 : Nat.Prime 159431 :=
  certified_prime (a:=23) (f:=[(2, 1), (5, 1), (107, 1), (149, 1)]) (.cons p2 (.cons p5 (.cons p107 (.cons p149 .nil)))) (by decide +kernel)
private theorem p318863 : Nat.Prime 318863 :=
  certified_prime (a:=5) (f:=[(2, 1), (159431, 1)]) (.cons p2 (.cons p159431 .nil)) (by decide +kernel)
private theorem p12736025947 : Nat.Prime 12736025947 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (317, 1), (318863, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p317 (.cons p318863 .nil))))) (by decide +kernel)
private theorem row28212 : Covered 28212 28213 :=
  one (certified_pair (j:=28212) (d:=633) p12736024681 p12736025947 (by decide +kernel))
private theorem p2393 : Nat.Prime 2393 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (23, 1)]) (.cons p2 (.cons p13 (.cons p23 .nil))) (by decide +kernel)
private theorem p4787 : Nat.Prime 4787 :=
  certified_prime (a:=2) (f:=[(2, 1), (2393, 1)]) (.cons p2 (.cons p2393 .nil)) (by decide +kernel)
private theorem p28723 : Nat.Prime 28723 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (4787, 1)]) (.cons p2 (.cons p3 (.cons p4787 .nil))) (by decide +kernel)
private theorem p12736927121 : Nat.Prime 12736927121 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (5, 1), (23, 1), (241, 1), (28723, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p241 (.cons p28723 .nil))))) (by decide +kernel)
private theorem p577 : Nat.Prime 577 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 2)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p673 : Nat.Prime 673 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p31842323 : Nat.Prime 31842323 :=
  certified_prime (a:=2) (f:=[(2, 1), (41, 1), (577, 1), (673, 1)]) (.cons p2 (.cons p41 (.cons p577 (.cons p673 .nil)))) (by decide +kernel)
private theorem p6368464601 : Nat.Prime 6368464601 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 2), (31842323, 1)]) (.cons p2 (.cons p5 (.cons p31842323 .nil))) (by decide +kernel)
private theorem p12736929203 : Nat.Prime 12736929203 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (6368464601, 1)]) (.cons p2 (.cons p6368464601 .nil)) (by decide +kernel)
private theorem row28213 : Covered 28213 28214 :=
  one (certified_pair (j:=28213) (d:=1041) p12736927121 p12736929203 (by decide +kernel))
private theorem p8731 : Nat.Prime 8731 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p97 .nil)))) (by decide +kernel)
private theorem p36473 : Nat.Prime 36473 :=
  certified_prime (a:=3) (f:=[(2, 3), (47, 1), (97, 1)]) (.cons p2 (.cons p47 (.cons p97 .nil))) (by decide +kernel)
private theorem p636891527 : Nat.Prime 636891527 :=
  certified_prime (a:=5) (f:=[(2, 1), (8731, 1), (36473, 1)]) (.cons p2 (.cons p8731 (.cons p36473 .nil))) (by decide +kernel)
private theorem p12737830541 : Nat.Prime 12737830541 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (636891527, 1)]) (.cons p2 (.cons p5 (.cons p636891527 .nil))) (by decide +kernel)
private theorem p20963 : Nat.Prime 20963 :=
  certified_prime (a:=2) (f:=[(2, 1), (47, 1), (223, 1)]) (.cons p2 (.cons p47 (.cons p223 .nil))) (by decide +kernel)
private theorem p6329 : Nat.Prime 6329 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (113, 1)]) (.cons p2 (.cons p7 (.cons p113 .nil))) (by decide +kernel)
private theorem p12659 : Nat.Prime 12659 :=
  certified_prime (a:=2) (f:=[(2, 1), (6329, 1)]) (.cons p2 (.cons p6329 .nil)) (by decide +kernel)
private theorem p303817 : Nat.Prime 303817 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (12659, 1)]) (.cons p2 (.cons p3 (.cons p12659 .nil))) (by decide +kernel)
private theorem p12737831543 : Nat.Prime 12737831543 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (20963, 1), (303817, 1)]) (.cons p2 (.cons p20963 (.cons p303817 .nil))) (by decide +kernel)
private theorem row28214 : Covered 28214 28215 :=
  one (certified_pair (j:=28214) (d:=501) p12737830541 p12737831543 (by decide +kernel))
private theorem p4801 : Nat.Prime 4801 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 1), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p12738733351 : Nat.Prime 12738733351 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (7, 2), (19, 2), (4801, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p19 (.cons p4801 .nil)))))) (by decide +kernel)
private theorem p11057929 : Nat.Prime 11057929 :=
  certified_prime (a:=29) (f:=[(2, 3), (3, 1), (7, 2), (9403, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p9403 .nil)))) (by decide +kernel)
private theorem p44231717 : Nat.Prime 44231717 :=
  certified_prime (a:=2) (f:=[(2, 2), (11057929, 1)]) (.cons p2 (.cons p11057929 .nil)) (by decide +kernel)
private theorem p265390303 : Nat.Prime 265390303 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (44231717, 1)]) (.cons p2 (.cons p3 (.cons p44231717 .nil))) (by decide +kernel)
private theorem p1061561213 : Nat.Prime 1061561213 :=
  certified_prime (a:=2) (f:=[(2, 2), (265390303, 1)]) (.cons p2 (.cons p265390303 .nil)) (by decide +kernel)
private theorem p12738734557 : Nat.Prime 12738734557 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (1061561213, 1)]) (.cons p2 (.cons p3 (.cons p1061561213 .nil))) (by decide +kernel)
private theorem row28215 : Covered 28215 28216 :=
  one (certified_pair (j:=28215) (d:=603) p12738733351 p12738734557 (by decide +kernel))
private theorem p683 : Nat.Prime 683 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (31, 1)]) (.cons p2 (.cons p11 (.cons p31 .nil))) (by decide +kernel)
private theorem p1367 : Nat.Prime 1367 :=
  certified_prime (a:=5) (f:=[(2, 1), (683, 1)]) (.cons p2 (.cons p683 .nil)) (by decide +kernel)
private theorem p10937 : Nat.Prime 10937 :=
  certified_prime (a:=3) (f:=[(2, 3), (1367, 1)]) (.cons p2 (.cons p1367 .nil)) (by decide +kernel)
private theorem p45826031 : Nat.Prime 45826031 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (419, 1), (10937, 1)]) (.cons p2 (.cons p5 (.cons p419 (.cons p10937 .nil)))) (by decide +kernel)
private theorem p12739636619 : Nat.Prime 12739636619 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (139, 1), (45826031, 1)]) (.cons p2 (.cons p139 (.cons p45826031 .nil))) (by decide +kernel)
private theorem p46819 : Nat.Prime 46819 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 4), (17, 2)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p12739637177 : Nat.Prime 12739637177 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (7, 1), (43, 1), (113, 1), (46819, 1)]) (.cons p2 (.cons p7 (.cons p43 (.cons p113 (.cons p46819 .nil))))) (by decide +kernel)
private theorem row28216 : Covered 28216 28217 :=
  one (certified_pair (j:=28216) (d:=279) p12739636619 p12739637177 (by decide +kernel))
private theorem p50962159 : Nat.Prime 50962159 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (13, 1), (17, 1), (23, 1), (557, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 (.cons p23 (.cons p557 .nil)))))) (by decide +kernel)
private theorem p12740539751 : Nat.Prime 12740539751 :=
  certified_prime_with_fuel (fuel:=34) (a:=14) (f:=[(2, 1), (5, 3), (50962159, 1)]) (.cons p2 (.cons p5 (.cons p50962159 .nil))) (by decide +kernel)
private theorem p1861 : Nat.Prime 1861 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 .nil)))) (by decide +kernel)
private theorem p2617 : Nat.Prime 2617 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p109 .nil))) (by decide +kernel)
private theorem p3185134999 : Nat.Prime 3185134999 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (109, 1), (1861, 1), (2617, 1)]) (.cons p2 (.cons p3 (.cons p109 (.cons p1861 (.cons p2617 .nil))))) (by decide +kernel)
private theorem p12740539997 : Nat.Prime 12740539997 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3185134999, 1)]) (.cons p2 (.cons p3185134999 .nil)) (by decide +kernel)
private theorem row28217 : Covered 28217 28218 :=
  one (certified_pair (j:=28217) (d:=123) p12740539751 p12740539997 (by decide +kernel))
private theorem p11467 : Nat.Prime 11467 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (7, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p12741442381 : Nat.Prime 12741442381 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 2), (3, 2), (5, 1), (6173, 1), (11467, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p6173 (.cons p11467 .nil))))) (by decide +kernel)
private theorem p139123 : Nat.Prime 139123 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (59, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p131 .nil)))) (by decide +kernel)
private theorem p5008429 : Nat.Prime 5008429 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (139123, 1)]) (.cons p2 (.cons p3 (.cons p139123 .nil))) (by decide +kernel)
private theorem p2123573897 : Nat.Prime 2123573897 :=
  certified_prime (a:=3) (f:=[(2, 3), (53, 1), (5008429, 1)]) (.cons p2 (.cons p53 (.cons p5008429 .nil))) (by decide +kernel)
private theorem p12741443383 : Nat.Prime 12741443383 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (2123573897, 1)]) (.cons p2 (.cons p3 (.cons p2123573897 .nil))) (by decide +kernel)
private theorem row28218 : Covered 28218 28219 :=
  one (certified_pair (j:=28218) (d:=501) p12741442381 p12741443383 (by decide +kernel))
private theorem p367 : Nat.Prime 367 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p61 .nil))) (by decide +kernel)
private theorem p3917 : Nat.Prime 3917 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (89, 1)]) (.cons p2 (.cons p11 (.cons p89 .nil))) (by decide +kernel)
private theorem p12742345697 : Nat.Prime 12742345697 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (277, 1), (367, 1), (3917, 1)]) (.cons p2 (.cons p277 (.cons p367 (.cons p3917 .nil)))) (by decide +kernel)
private theorem p727 : Nat.Prime 727 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (11, 2)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p11633 : Nat.Prime 11633 :=
  certified_prime (a:=3) (f:=[(2, 4), (727, 1)]) (.cons p2 (.cons p727 .nil)) (by decide +kernel)
private theorem p547681 : Nat.Prime 547681 :=
  certified_prime (a:=22) (f:=[(2, 5), (3, 1), (5, 1), (7, 1), (163, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p163 .nil))))) (by decide +kernel)
private theorem p12742346147 : Nat.Prime 12742346147 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (11633, 1), (547681, 1)]) (.cons p2 (.cons p11633 (.cons p547681 .nil))) (by decide +kernel)
private theorem row28219 : Covered 28219 28220 :=
  one (certified_pair (j:=28219) (d:=225) p12742345697 p12742346147 (by decide +kernel))
private theorem p70717 : Nat.Prime 70717 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (71, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p71 (.cons p83 .nil)))) (by decide +kernel)
private theorem p282869 : Nat.Prime 282869 :=
  certified_prime (a:=2) (f:=[(2, 2), (70717, 1)]) (.cons p2 (.cons p70717 .nil)) (by decide +kernel)
private theorem p12743248451 : Nat.Prime 12743248451 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 2), (17, 1), (53, 1), (282869, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p53 (.cons p282869 .nil))))) (by decide +kernel)
private theorem p13681 : Nat.Prime 13681 :=
  certified_prime (a:=22) (f:=[(2, 4), (3, 2), (5, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p12743249537 : Nat.Prime 12743249537 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 7), (19, 1), (383, 1), (13681, 1)]) (.cons p2 (.cons p19 (.cons p383 (.cons p13681 .nil)))) (by decide +kernel)
private theorem row28220 : Covered 28220 28221 :=
  one (certified_pair (j:=28220) (d:=543) p12743248451 p12743249537 (by decide +kernel))
private theorem p531006337 : Nat.Prime 531006337 :=
  certified_prime (a:=15) (f:=[(2, 7), (3, 2), (7, 2), (23, 1), (409, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 (.cons p409 .nil))))) (by decide +kernel)
private theorem p12744152089 : Nat.Prime 12744152089 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 3), (3, 1), (531006337, 1)]) (.cons p2 (.cons p3 (.cons p531006337 .nil))) (by decide +kernel)
private theorem p1091 : Nat.Prime 1091 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (109, 1)]) (.cons p2 (.cons p5 (.cons p109 .nil))) (by decide +kernel)
private theorem p563 : Nat.Prime 563 :=
  certified_prime (a:=2) (f:=[(2, 1), (281, 1)]) (.cons p2 (.cons p281 .nil)) (by decide +kernel)
private theorem p278123 : Nat.Prime 278123 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (19, 1), (563, 1)]) (.cons p2 (.cons p13 (.cons p19 (.cons p563 .nil)))) (by decide +kernel)
private theorem p12744152107 : Nat.Prime 12744152107 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (1091, 1), (278123, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1091 (.cons p278123 .nil))))) (by decide +kernel)
private theorem row28221 : Covered 28221 28222 :=
  one (certified_pair (j:=28221) (d:=9) p12744152089 p12744152107 (by decide +kernel))
private theorem p342241 : Nat.Prime 342241 :=
  certified_prime (a:=19) (f:=[(2, 5), (3, 1), (5, 1), (23, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p31 .nil))))) (by decide +kernel)
private theorem p12745054841 : Nat.Prime 12745054841 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 1), (7, 2), (19, 1), (342241, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p19 (.cons p342241 .nil))))) (by decide +kernel)
private theorem p2953 : Nat.Prime 2953 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 2), (41, 1)]) (.cons p2 (.cons p3 (.cons p41 .nil))) (by decide +kernel)
private theorem p88591 : Nat.Prime 88591 :=
  certified_prime (a:=15) (f:=[(2, 1), (3, 1), (5, 1), (2953, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2953 .nil)))) (by decide +kernel)
private theorem p6372527813 : Nat.Prime 6372527813 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 2), (367, 1), (88591, 1)]) (.cons p2 (.cons p7 (.cons p367 (.cons p88591 .nil)))) (by decide +kernel)
private theorem p12745055627 : Nat.Prime 12745055627 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (6372527813, 1)]) (.cons p2 (.cons p6372527813 .nil)) (by decide +kernel)
private theorem row28222 : Covered 28222 28223 :=
  one (certified_pair (j:=28222) (d:=393) p12745054841 p12745055627 (by decide +kernel))
private theorem p12745958177 : Nat.Prime 12745958177 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (7, 1), (19, 1), (43, 1), (257, 1), (271, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p43 (.cons p257 (.cons p271 .nil)))))) (by decide +kernel)
private theorem p23041 : Nat.Prime 23041 :=
  certified_prime (a:=11) (f:=[(2, 9), (3, 2), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p276593 : Nat.Prime 276593 :=
  certified_prime (a:=3) (f:=[(2, 4), (59, 1), (293, 1)]) (.cons p2 (.cons p59 (.cons p293 .nil))) (by decide +kernel)
private theorem p12745958627 : Nat.Prime 12745958627 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (23041, 1), (276593, 1)]) (.cons p2 (.cons p23041 (.cons p276593 .nil))) (by decide +kernel)
private theorem row28223 : Covered 28223 28224 :=
  one (certified_pair (j:=28223) (d:=225) p12745958177 p12745958627 (by decide +kernel))
private theorem p12746861551 : Nat.Prime 12746861551 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (5, 2), (19, 1), (29, 1), (101, 1), (509, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p29 (.cons p101 (.cons p509 .nil))))))) (by decide +kernel)
private theorem p9697 : Nat.Prime 9697 :=
  certified_prime (a:=10) (f:=[(2, 5), (3, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p101 .nil))) (by decide +kernel)
private theorem p15649 : Nat.Prime 15649 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 1), (163, 1)]) (.cons p2 (.cons p3 (.cons p163 .nil))) (by decide +kernel)
private theorem p12746861653 : Nat.Prime 12746861653 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (9697, 1), (15649, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p9697 (.cons p15649 .nil))))) (by decide +kernel)
private theorem row28224 : Covered 28224 28225 :=
  one (certified_pair (j:=28224) (d:=51) p12746861551 p12746861653 (by decide +kernel))
private theorem p593 : Nat.Prime 593 :=
  certified_prime (a:=3) (f:=[(2, 4), (37, 1)]) (.cons p2 (.cons p37 .nil)) (by decide +kernel)
private theorem p5051 : Nat.Prime 5051 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (101, 1)]) (.cons p2 (.cons p5 (.cons p101 .nil))) (by decide +kernel)
private theorem p1343567 : Nat.Prime 1343567 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (19, 1), (5051, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p5051 .nil)))) (by decide +kernel)
private theorem p12747763697 : Nat.Prime 12747763697 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (593, 1), (1343567, 1)]) (.cons p2 (.cons p593 (.cons p1343567 .nil))) (by decide +kernel)
private theorem p2789 : Nat.Prime 2789 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (41, 1)]) (.cons p2 (.cons p17 (.cons p41 .nil))) (by decide +kernel)
private theorem p12747765971 : Nat.Prime 12747765971 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 1), (5, 1), (59, 1), (61, 1), (127, 1), (2789, 1)]) (.cons p2 (.cons p5 (.cons p59 (.cons p61 (.cons p127 (.cons p2789 .nil)))))) (by decide +kernel)
private theorem row28225 : Covered 28225 28226 :=
  one (certified_pair (j:=28225) (d:=1137) p12747763697 p12747765971 (by decide +kernel))
private theorem p1187 : Nat.Prime 1187 :=
  certified_prime (a:=2) (f:=[(2, 1), (593, 1)]) (.cons p2 (.cons p593 .nil)) (by decide +kernel)
private theorem p16619 : Nat.Prime 16619 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (1187, 1)]) (.cons p2 (.cons p7 (.cons p1187 .nil))) (by decide +kernel)
private theorem p31963 : Nat.Prime 31963 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (761, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p761 .nil)))) (by decide +kernel)
private theorem p383557 : Nat.Prime 383557 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (31963, 1)]) (.cons p2 (.cons p3 (.cons p31963 .nil))) (by decide +kernel)
private theorem p12748667567 : Nat.Prime 12748667567 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (16619, 1), (383557, 1)]) (.cons p2 (.cons p16619 (.cons p383557 .nil))) (by decide +kernel)
private theorem p547 : Nat.Prime 547 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p1471 : Nat.Prime 1471 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (7, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p12748668629 : Nat.Prime 12748668629 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (17, 1), (233, 1), (547, 1), (1471, 1)]) (.cons p2 (.cons p17 (.cons p233 (.cons p547 (.cons p1471 .nil))))) (by decide +kernel)
private theorem row28226 : Covered 28226 28227 :=
  one (certified_pair (j:=28226) (d:=531) p12748667567 p12748668629 (by decide +kernel))
private theorem p941 : Nat.Prime 941 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (47, 1)]) (.cons p2 (.cons p5 (.cons p47 .nil))) (by decide +kernel)
private theorem p12749571361 : Nat.Prime 12749571361 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 5), (3, 2), (5, 1), (97, 2), (941, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p97 (.cons p941 .nil))))) (by decide +kernel)
private theorem p304039 : Nat.Prime 304039 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (19, 1), (127, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p127 .nil))))) (by decide +kernel)
private theorem p12749571427 : Nat.Prime 12749571427 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (29, 1), (241, 1), (304039, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p241 (.cons p304039 .nil))))) (by decide +kernel)
private theorem row28227 : Covered 28227 28228 :=
  one (certified_pair (j:=28227) (d:=33) p12749571361 p12749571427 (by decide +kernel))
private theorem p1627 : Nat.Prime 1627 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (271, 1)]) (.cons p2 (.cons p3 (.cons p271 .nil))) (by decide +kernel)
private theorem p12853301 : Nat.Prime 12853301 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (79, 1), (1627, 1)]) (.cons p2 (.cons p5 (.cons p79 (.cons p1627 .nil)))) (by decide +kernel)
private theorem p12750474593 : Nat.Prime 12750474593 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (31, 1), (12853301, 1)]) (.cons p2 (.cons p31 (.cons p12853301 .nil))) (by decide +kernel)
private theorem p2543 : Nat.Prime 2543 :=
  certified_prime (a:=5) (f:=[(2, 1), (31, 1), (41, 1)]) (.cons p2 (.cons p31 (.cons p41 .nil))) (by decide +kernel)
private theorem p619 : Nat.Prime 619 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p103 .nil))) (by decide +kernel)
private theorem p100279 : Nat.Prime 100279 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (619, 1)]) (.cons p2 (.cons p3 (.cons p619 .nil))) (by decide +kernel)
private theorem p12750474851 : Nat.Prime 12750474851 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 2), (2543, 1), (100279, 1)]) (.cons p2 (.cons p5 (.cons p2543 (.cons p100279 .nil)))) (by decide +kernel)
private theorem row28228 : Covered 28228 28229 :=
  one (certified_pair (j:=28228) (d:=129) p12750474593 p12750474851 (by decide +kernel))
private theorem p5737 : Nat.Prime 5737 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (239, 1)]) (.cons p2 (.cons p3 (.cons p239 .nil))) (by decide +kernel)
private theorem p1447 : Nat.Prime 1447 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (241, 1)]) (.cons p2 (.cons p3 (.cons p241 .nil))) (by decide +kernel)
private theorem p34729 : Nat.Prime 34729 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (1447, 1)]) (.cons p2 (.cons p3 (.cons p1447 .nil))) (by decide +kernel)
private theorem p12751377473 : Nat.Prime 12751377473 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 6), (5737, 1), (34729, 1)]) (.cons p2 (.cons p5737 (.cons p34729 .nil))) (by decide +kernel)
private theorem p2741 : Nat.Prime 2741 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (137, 1)]) (.cons p2 (.cons p5 (.cons p137 .nil))) (by decide +kernel)
private theorem p1163 : Nat.Prime 1163 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (83, 1)]) (.cons p2 (.cons p7 (.cons p83 .nil))) (by decide +kernel)
private theorem p58151 : Nat.Prime 58151 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (1163, 1)]) (.cons p2 (.cons p5 (.cons p1163 .nil))) (by decide +kernel)
private theorem p465209 : Nat.Prime 465209 :=
  certified_prime (a:=3) (f:=[(2, 3), (58151, 1)]) (.cons p2 (.cons p58151 .nil)) (by decide +kernel)
private theorem p12751378691 : Nat.Prime 12751378691 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (5, 1), (2741, 1), (465209, 1)]) (.cons p2 (.cons p5 (.cons p2741 (.cons p465209 .nil)))) (by decide +kernel)
private theorem row28229 : Covered 28229 28230 :=
  one (certified_pair (j:=28229) (d:=609) p12751377473 p12751378691 (by decide +kernel))
private theorem p439 : Nat.Prime 439 :=
  certified_prime (a:=15) (f:=[(2, 1), (3, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p73 .nil))) (by decide +kernel)
private theorem p4391 : Nat.Prime 4391 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (439, 1)]) (.cons p2 (.cons p5 (.cons p439 .nil))) (by decide +kernel)
private theorem p26347 : Nat.Prime 26347 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (4391, 1)]) (.cons p2 (.cons p3 (.cons p4391 .nil))) (by decide +kernel)
private theorem p105389 : Nat.Prime 105389 :=
  certified_prime (a:=2) (f:=[(2, 2), (26347, 1)]) (.cons p2 (.cons p26347 .nil)) (by decide +kernel)
private theorem p12752279779 : Nat.Prime 12752279779 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (3, 1), (7, 1), (43, 1), (67, 1), (105389, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p43 (.cons p67 (.cons p105389 .nil)))))) (by decide +kernel)
private theorem p157 : Nat.Prime 157 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p868211 : Nat.Prime 868211 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (7, 1), (79, 1), (157, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p79 (.cons p157 .nil))))) (by decide +kernel)
private theorem p12752283169 : Nat.Prime 12752283169 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 5), (3, 3), (17, 1), (868211, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p868211 .nil)))) (by decide +kernel)
private theorem row28230 : Covered 28230 28231 :=
  one (certified_pair (j:=28230) (d:=1695) p12752279779 p12752283169 (by decide +kernel))
private theorem p5009 : Nat.Prime 5009 :=
  certified_prime (a:=3) (f:=[(2, 4), (313, 1)]) (.cons p2 (.cons p313 .nil)) (by decide +kernel)
private theorem p7907 : Nat.Prime 7907 :=
  certified_prime (a:=2) (f:=[(2, 1), (59, 1), (67, 1)]) (.cons p2 (.cons p59 (.cons p67 .nil))) (by decide +kernel)
private theorem p12753184487 : Nat.Prime 12753184487 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (7, 1), (23, 1), (5009, 1), (7907, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p5009 (.cons p7907 .nil))))) (by decide +kernel)
private theorem p28439 : Nat.Prime 28439 :=
  certified_prime (a:=11) (f:=[(2, 1), (59, 1), (241, 1)]) (.cons p2 (.cons p59 (.cons p241 .nil))) (by decide +kernel)
private theorem p86170171 : Nat.Prime 86170171 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (101, 1), (28439, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p101 (.cons p28439 .nil))))) (by decide +kernel)
private theorem p12753185309 : Nat.Prime 12753185309 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (37, 1), (86170171, 1)]) (.cons p2 (.cons p37 (.cons p86170171 .nil))) (by decide +kernel)
private theorem row28231 : Covered 28231 28232 :=
  one (certified_pair (j:=28231) (d:=411) p12753184487 p12753185309 (by decide +kernel))
private theorem p967 : Nat.Prime 967 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 .nil)))) (by decide +kernel)
private theorem p23209 : Nat.Prime 23209 :=
  certified_prime (a:=31) (f:=[(2, 3), (3, 1), (967, 1)]) (.cons p2 (.cons p3 (.cons p967 .nil))) (by decide +kernel)
private theorem p3271 : Nat.Prime 3271 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p109 .nil)))) (by decide +kernel)
private theorem p137383 : Nat.Prime 137383 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (3271, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p3271 .nil)))) (by decide +kernel)
private theorem p12754088189 : Nat.Prime 12754088189 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (23209, 1), (137383, 1)]) (.cons p2 (.cons p23209 (.cons p137383 .nil))) (by decide +kernel)
private theorem p61317733 : Nat.Prime 61317733 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (37, 1), (109, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p37 (.cons p109 (.cons p181 .nil)))))) (by decide +kernel)
private theorem p245270933 : Nat.Prime 245270933 :=
  certified_prime (a:=2) (f:=[(2, 2), (61317733, 1)]) (.cons p2 (.cons p61317733 .nil)) (by decide +kernel)
private theorem p6377044259 : Nat.Prime 6377044259 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (13, 1), (245270933, 1)]) (.cons p2 (.cons p13 (.cons p245270933 .nil))) (by decide +kernel)
private theorem p12754088519 : Nat.Prime 12754088519 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (6377044259, 1)]) (.cons p2 (.cons p6377044259 .nil)) (by decide +kernel)
private theorem row28232 : Covered 28232 28233 :=
  one (certified_pair (j:=28232) (d:=165) p12754088189 p12754088519 (by decide +kernel))
private theorem p742519 : Nat.Prime 742519 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (71, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p71 (.cons p83 .nil))))) (by decide +kernel)
private theorem p12754991383 : Nat.Prime 12754991383 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (409, 1), (742519, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p409 (.cons p742519 .nil))))) (by decide +kernel)
private theorem p265729 : Nat.Prime 265729 :=
  certified_prime (a:=19) (f:=[(2, 9), (3, 1), (173, 1)]) (.cons p2 (.cons p3 (.cons p173 .nil))) (by decide +kernel)
private theorem p42516641 : Nat.Prime 42516641 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (265729, 1)]) (.cons p2 (.cons p5 (.cons p265729 .nil))) (by decide +kernel)
private theorem p12754992301 : Nat.Prime 12754992301 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 2), (3, 1), (5, 2), (42516641, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p42516641 .nil)))) (by decide +kernel)
private theorem row28233 : Covered 28233 28234 :=
  one (certified_pair (j:=28233) (d:=459) p12754991383 p12754992301 (by decide +kernel))
private theorem p11059 : Nat.Prime 11059 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (19, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p97 .nil)))) (by decide +kernel)
private theorem p7166233 : Nat.Prime 7166233 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 4), (11059, 1)]) (.cons p2 (.cons p3 (.cons p11059 .nil))) (by decide +kernel)
private theorem p12755894741 : Nat.Prime 12755894741 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (89, 1), (7166233, 1)]) (.cons p2 (.cons p5 (.cons p89 (.cons p7166233 .nil)))) (by decide +kernel)
private theorem p44279 : Nat.Prime 44279 :=
  certified_prime (a:=7) (f:=[(2, 1), (13, 2), (131, 1)]) (.cons p2 (.cons p13 (.cons p131 .nil))) (by decide +kernel)
private theorem p11512541 : Nat.Prime 11512541 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (13, 1), (44279, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p44279 .nil)))) (by decide +kernel)
private theorem p23025083 : Nat.Prime 23025083 :=
  certified_prime (a:=2) (f:=[(2, 1), (11512541, 1)]) (.cons p2 (.cons p11512541 .nil)) (by decide +kernel)
private theorem p12755895983 : Nat.Prime 12755895983 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (277, 1), (23025083, 1)]) (.cons p2 (.cons p277 (.cons p23025083 .nil))) (by decide +kernel)
private theorem row28234 : Covered 28234 28235 :=
  one (certified_pair (j:=28234) (d:=621) p12755894741 p12755895983 (by decide +kernel))
private theorem p233641 : Nat.Prime 233641 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 2), (5, 1), (11, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p59 .nil))))) (by decide +kernel)
private theorem p455599951 : Nat.Prime 455599951 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 2), (13, 1), (233641, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p233641 .nil))))) (by decide +kernel)
private theorem p12756798629 : Nat.Prime 12756798629 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (455599951, 1)]) (.cons p2 (.cons p7 (.cons p455599951 .nil))) (by decide +kernel)
private theorem p1117 : Nat.Prime 1117 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p299357 : Nat.Prime 299357 :=
  certified_prime (a:=2) (f:=[(2, 2), (67, 1), (1117, 1)]) (.cons p2 (.cons p67 (.cons p1117 .nil))) (by decide +kernel)
private theorem p12756799199 : Nat.Prime 12756799199 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (11, 1), (13, 1), (149, 1), (299357, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p149 (.cons p299357 .nil))))) (by decide +kernel)
private theorem row28235 : Covered 28235 28236 :=
  one (certified_pair (j:=28235) (d:=285) p12756798629 p12756799199 (by decide +kernel))
private theorem p37303223 : Nat.Prime 37303223 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (29, 1), (59, 1), (991, 1)]) (.cons p2 (.cons p11 (.cons p29 (.cons p59 (.cons p991 .nil))))) (by decide +kernel)
private theorem p12757702267 : Nat.Prime 12757702267 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (19, 1), (37303223, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p37303223 .nil)))) (by decide +kernel)
private theorem p7369 : Nat.Prime 7369 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (307, 1)]) (.cons p2 (.cons p3 (.cons p307 .nil))) (by decide +kernel)
private theorem p1046399 : Nat.Prime 1046399 :=
  certified_prime (a:=7) (f:=[(2, 1), (71, 1), (7369, 1)]) (.cons p2 (.cons p71 (.cons p7369 .nil))) (by decide +kernel)
private theorem p2092799 : Nat.Prime 2092799 :=
  certified_prime (a:=7) (f:=[(2, 1), (1046399, 1)]) (.cons p2 (.cons p1046399 .nil)) (by decide +kernel)
private theorem p531570947 : Nat.Prime 531570947 :=
  certified_prime (a:=2) (f:=[(2, 1), (127, 1), (2092799, 1)]) (.cons p2 (.cons p127 (.cons p2092799 .nil))) (by decide +kernel)
private theorem p12757702729 : Nat.Prime 12757702729 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 3), (3, 1), (531570947, 1)]) (.cons p2 (.cons p3 (.cons p531570947 .nil))) (by decide +kernel)
private theorem row28236 : Covered 28236 28237 :=
  one (certified_pair (j:=28236) (d:=231) p12757702267 p12757702729 (by decide +kernel))
private theorem p6269 : Nat.Prime 6269 :=
  certified_prime (a:=2) (f:=[(2, 2), (1567, 1)]) (.cons p2 (.cons p1567 .nil)) (by decide +kernel)
private theorem p12758606111 : Nat.Prime 12758606111 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (5, 1), (43, 1), (4733, 1), (6269, 1)]) (.cons p2 (.cons p5 (.cons p43 (.cons p4733 (.cons p6269 .nil))))) (by decide +kernel)
private theorem p2017 : Nat.Prime 2017 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p56477 : Nat.Prime 56477 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (2017, 1)]) (.cons p2 (.cons p7 (.cons p2017 .nil))) (by decide +kernel)
private theorem p12758606117 : Nat.Prime 12758606117 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (56477, 2)]) (.cons p2 (.cons p56477 .nil)) (by decide +kernel)
private theorem row28237 : Covered 28237 28238 :=
  one (certified_pair (j:=28237) (d:=3) p12758606111 p12758606117 (by decide +kernel))
private theorem p2843 : Nat.Prime 2843 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (29, 1)]) (.cons p2 (.cons p7 (.cons p29 .nil))) (by decide +kernel)
private theorem p102001 : Nat.Prime 102001 :=
  certified_prime (a:=31) (f:=[(2, 4), (3, 1), (5, 3), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p12759509093 : Nat.Prime 12759509093 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (11, 1), (2843, 1), (102001, 1)]) (.cons p2 (.cons p11 (.cons p2843 (.cons p102001 .nil)))) (by decide +kernel)
private theorem p51817 : Nat.Prime 51817 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (17, 1), (127, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p127 .nil)))) (by decide +kernel)
private theorem p207269 : Nat.Prime 207269 :=
  certified_prime (a:=2) (f:=[(2, 2), (51817, 1)]) (.cons p2 (.cons p51817 .nil)) (by decide +kernel)
private theorem p414539 : Nat.Prime 414539 :=
  certified_prime (a:=2) (f:=[(2, 1), (207269, 1)]) (.cons p2 (.cons p207269 .nil)) (by decide +kernel)
private theorem p1275951043 : Nat.Prime 1275951043 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 4), (19, 1), (414539, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p414539 .nil)))) (by decide +kernel)
private theorem p12759510431 : Nat.Prime 12759510431 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 1), (5, 1), (1275951043, 1)]) (.cons p2 (.cons p5 (.cons p1275951043 .nil))) (by decide +kernel)
private theorem row28238 : Covered 28238 28239 :=
  one (certified_pair (j:=28238) (d:=669) p12759509093 p12759510431 (by decide +kernel))
private theorem p9901 : Nat.Prime 9901 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p3544559 : Nat.Prime 3544559 :=
  certified_prime (a:=7) (f:=[(2, 1), (179, 1), (9901, 1)]) (.cons p2 (.cons p179 (.cons p9901 .nil))) (by decide +kernel)
private theorem p212673541 : Nat.Prime 212673541 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (3544559, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p3544559 .nil)))) (by decide +kernel)
private theorem p12760412461 : Nat.Prime 12760412461 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (212673541, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p212673541 .nil)))) (by decide +kernel)
private theorem p643 : Nat.Prime 643 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p107 .nil))) (by decide +kernel)
private theorem p160751 : Nat.Prime 160751 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 3), (643, 1)]) (.cons p2 (.cons p5 (.cons p643 .nil))) (by decide +kernel)
private theorem p303819391 : Nat.Prime 303819391 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (5, 1), (7, 1), (160751, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p160751 .nil))))) (by decide +kernel)
private theorem p12760414423 : Nat.Prime 12760414423 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (303819391, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p303819391 .nil)))) (by decide +kernel)
private theorem row28239 : Covered 28239 28240 :=
  one (certified_pair (j:=28239) (d:=981) p12760412461 p12760414423 (by decide +kernel))
private theorem p1321 : Nat.Prime 1321 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p2557 : Nat.Prime 2557 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (71, 1)]) (.cons p2 (.cons p3 (.cons p71 .nil))) (by decide +kernel)
private theorem p12761317067 : Nat.Prime 12761317067 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (1321, 1), (1889, 1), (2557, 1)]) (.cons p2 (.cons p1321 (.cons p1889 (.cons p2557 .nil)))) (by decide +kernel)
private theorem p12761317241 : Nat.Prime 12761317241 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 1), (7, 1), (17, 1), (23, 1), (41, 1), (2843, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 (.cons p23 (.cons p41 (.cons p2843 .nil))))))) (by decide +kernel)
private theorem row28240 : Covered 28240 28241 :=
  one (certified_pair (j:=28240) (d:=87) p12761317067 p12761317241 (by decide +kernel))
private theorem p523 : Nat.Prime 523 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p17783 : Nat.Prime 17783 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (523, 1)]) (.cons p2 (.cons p17 (.cons p523 .nil))) (by decide +kernel)
private theorem p11665649 : Nat.Prime 11665649 :=
  certified_prime (a:=3) (f:=[(2, 4), (41, 1), (17783, 1)]) (.cons p2 (.cons p41 (.cons p17783 .nil))) (by decide +kernel)
private theorem p12762220007 : Nat.Prime 12762220007 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (547, 1), (11665649, 1)]) (.cons p2 (.cons p547 (.cons p11665649 .nil))) (by decide +kernel)
private theorem p4051 : Nat.Prime 4051 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 4), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p10789 : Nat.Prime 10789 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (29, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p31 .nil)))) (by decide +kernel)
private theorem p12762221789 : Nat.Prime 12762221789 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (73, 1), (4051, 1), (10789, 1)]) (.cons p2 (.cons p73 (.cons p4051 (.cons p10789 .nil)))) (by decide +kernel)
private theorem row28241 : Covered 28241 28242 :=
  one (certified_pair (j:=28241) (d:=891) p12762220007 p12762221789 (by decide +kernel))
private theorem p4153 : Nat.Prime 4153 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (173, 1)]) (.cons p2 (.cons p3 (.cons p173 .nil))) (by decide +kernel)
private theorem p34147 : Nat.Prime 34147 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (271, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p271 .nil)))) (by decide +kernel)
private theorem p12763124191 : Nat.Prime 12763124191 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (3, 2), (5, 1), (4153, 1), (34147, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p4153 (.cons p34147 .nil))))) (by decide +kernel)
private theorem p23971 : Nat.Prime 23971 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (5, 1), (17, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p47 .nil))))) (by decide +kernel)
private theorem p2157391 : Nat.Prime 2157391 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (23971, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23971 .nil)))) (by decide +kernel)
private theorem p12763125157 : Nat.Prime 12763125157 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 2), (3, 1), (17, 1), (29, 1), (2157391, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p29 (.cons p2157391 .nil))))) (by decide +kernel)
private theorem row28242 : Covered 28242 28243 :=
  one (certified_pair (j:=28242) (d:=483) p12763124191 p12763125157 (by decide +kernel))
private theorem p54013 : Nat.Prime 54013 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (643, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p643 .nil)))) (by decide +kernel)
private theorem p12764028083 : Nat.Prime 12764028083 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (13, 1), (61, 1), (149, 1), (54013, 1)]) (.cons p2 (.cons p13 (.cons p61 (.cons p149 (.cons p54013 .nil))))) (by decide +kernel)
private theorem p10223 : Nat.Prime 10223 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (269, 1)]) (.cons p2 (.cons p19 (.cons p269 .nil))) (by decide +kernel)
private theorem p15607 : Nat.Prime 15607 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (17, 2)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p12764028881 : Nat.Prime 12764028881 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 4), (5, 1), (10223, 1), (15607, 1)]) (.cons p2 (.cons p5 (.cons p10223 (.cons p15607 .nil)))) (by decide +kernel)
private theorem row28243 : Covered 28243 28244 :=
  one (certified_pair (j:=28243) (d:=399) p12764028083 p12764028881 (by decide +kernel))
private theorem p12541 : Nat.Prime 12541 :=
  certified_prime (a:=14) (f:=[(2, 2), (3, 1), (5, 1), (11, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p19 .nil))))) (by decide +kernel)
private theorem p12764932097 : Nat.Prime 12764932097 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 11), (7, 1), (71, 1), (12541, 1)]) (.cons p2 (.cons p7 (.cons p71 (.cons p12541 .nil)))) (by decide +kernel)
private theorem p18080641 : Nat.Prime 18080641 :=
  certified_prime (a:=19) (f:=[(2, 7), (3, 2), (5, 1), (43, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43 (.cons p73 .nil))))) (by decide +kernel)
private theorem p12764932547 : Nat.Prime 12764932547 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (353, 1), (18080641, 1)]) (.cons p2 (.cons p353 (.cons p18080641 .nil))) (by decide +kernel)
private theorem row28244 : Covered 28244 28245 :=
  one (certified_pair (j:=28244) (d:=225) p12764932097 p12764932547 (by decide +kernel))
private theorem p102197 : Nat.Prime 102197 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (881, 1)]) (.cons p2 (.cons p29 (.cons p881 .nil))) (by decide +kernel)
private theorem p12765836059 : Nat.Prime 12765836059 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (109, 1), (191, 1), (102197, 1)]) (.cons p2 (.cons p3 (.cons p109 (.cons p191 (.cons p102197 .nil))))) (by decide +kernel)
private theorem p349 : Nat.Prime 349 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p1809217 : Nat.Prime 1809217 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 4), (349, 1)]) (.cons p2 (.cons p3 (.cons p349 .nil))) (by decide +kernel)
private theorem p10855303 : Nat.Prime 10855303 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (1809217, 1)]) (.cons p2 (.cons p3 (.cons p1809217 .nil))) (by decide +kernel)
private theorem p12765836329 : Nat.Prime 12765836329 :=
  certified_prime_with_fuel (fuel:=34) (a:=41) (f:=[(2, 3), (3, 1), (7, 2), (10855303, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p10855303 .nil)))) (by decide +kernel)
private theorem row28245 : Covered 28245 28246 :=
  one (certified_pair (j:=28245) (d:=135) p12765836059 p12765836329 (by decide +kernel))
private theorem p887 : Nat.Prime 887 :=
  certified_prime (a:=5) (f:=[(2, 1), (443, 1)]) (.cons p2 (.cons p443 .nil)) (by decide +kernel)
private theorem p12766740017 : Nat.Prime 12766740017 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (59, 1), (79, 1), (193, 1), (887, 1)]) (.cons p2 (.cons p59 (.cons p79 (.cons p193 (.cons p887 .nil))))) (by decide +kernel)
private theorem p36898093 : Nat.Prime 36898093 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 5), (7, 1), (11, 1), (17, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p17 (.cons p29 .nil)))))) (by decide +kernel)
private theorem p12766740179 : Nat.Prime 12766740179 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (173, 1), (36898093, 1)]) (.cons p2 (.cons p173 (.cons p36898093 .nil))) (by decide +kernel)
private theorem row28246 : Covered 28246 28247 :=
  one (certified_pair (j:=28246) (d:=81) p12766740017 p12766740179 (by decide +kernel))
private theorem p8353 : Nat.Prime 8353 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 2), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p152851 : Nat.Prime 152851 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (1019, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1019 .nil)))) (by decide +kernel)
private theorem p12767644031 : Nat.Prime 12767644031 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (8353, 1), (152851, 1)]) (.cons p2 (.cons p5 (.cons p8353 (.cons p152851 .nil)))) (by decide +kernel)
private theorem p1153 : Nat.Prime 1153 :=
  certified_prime (a:=5) (f:=[(2, 7), (3, 2)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p12767644037 : Nat.Prime 12767644037 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 2), (7, 4), (1153, 2)]) (.cons p2 (.cons p7 (.cons p1153 .nil))) (by decide +kernel)
private theorem row28247 : Covered 28247 28248 :=
  one (certified_pair (j:=28247) (d:=3) p12767644031 p12767644037 (by decide +kernel))
private theorem p151 : Nat.Prime 151 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p9787 : Nat.Prime 9787 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (233, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p233 .nil)))) (by decide +kernel)
private theorem p352333 : Nat.Prime 352333 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (9787, 1)]) (.cons p2 (.cons p3 (.cons p9787 .nil))) (by decide +kernel)
private theorem p12768547921 : Nat.Prime 12768547921 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 4), (3, 1), (5, 1), (151, 1), (352333, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p151 (.cons p352333 .nil))))) (by decide +kernel)
private theorem p35747 : Nat.Prime 35747 :=
  certified_prime (a:=2) (f:=[(2, 1), (61, 1), (293, 1)]) (.cons p2 (.cons p61 (.cons p293 .nil))) (by decide +kernel)
private theorem p2359303 : Nat.Prime 2359303 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (11, 1), (35747, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p35747 .nil)))) (by decide +kernel)
private theorem p51904667 : Nat.Prime 51904667 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (2359303, 1)]) (.cons p2 (.cons p11 (.cons p2359303 .nil))) (by decide +kernel)
private theorem p12768548083 : Nat.Prime 12768548083 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (41, 1), (51904667, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p51904667 .nil)))) (by decide +kernel)
private theorem row28248 : Covered 28248 28249 :=
  one (certified_pair (j:=28248) (d:=81) p12768547921 p12768548083 (by decide +kernel))
private theorem p503 : Nat.Prime 503 :=
  certified_prime (a:=5) (f:=[(2, 1), (251, 1)]) (.cons p2 (.cons p251 .nil)) (by decide +kernel)
private theorem p6959 : Nat.Prime 6959 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 2), (71, 1)]) (.cons p2 (.cons p7 (.cons p71 .nil))) (by decide +kernel)
private theorem p167017 : Nat.Prime 167017 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (6959, 1)]) (.cons p2 (.cons p3 (.cons p6959 .nil))) (by decide +kernel)
private theorem p12769451753 : Nat.Prime 12769451753 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (19, 1), (503, 1), (167017, 1)]) (.cons p2 (.cons p19 (.cons p503 (.cons p167017 .nil)))) (by decide +kernel)
private theorem p11087 : Nat.Prime 11087 :=
  certified_prime (a:=5) (f:=[(2, 1), (23, 1), (241, 1)]) (.cons p2 (.cons p23 (.cons p241 .nil))) (by decide +kernel)
private theorem p12769452251 : Nat.Prime 12769452251 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 1), (5, 3), (17, 1), (271, 1), (11087, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p271 (.cons p11087 .nil))))) (by decide +kernel)
private theorem row28249 : Covered 28249 28250 :=
  one (certified_pair (j:=28249) (d:=249) p12769451753 p12769452251 (by decide +kernel))
private theorem p94961 : Nat.Prime 94961 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (1187, 1)]) (.cons p2 (.cons p5 (.cons p1187 .nil))) (by decide +kernel)
private theorem p12770355281 : Nat.Prime 12770355281 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (5, 1), (41, 2), (94961, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p94961 .nil)))) (by decide +kernel)
private theorem p733 : Nat.Prime 733 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p61 .nil))) (by decide +kernel)
private theorem p12770356787 : Nat.Prime 12770356787 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (11, 1), (17, 1), (37, 1), (733, 1), (1259, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p37 (.cons p733 (.cons p1259 .nil)))))) (by decide +kernel)
private theorem row28250 : Covered 28250 28251 :=
  one (certified_pair (j:=28250) (d:=753) p12770355281 p12770356787 (by decide +kernel))
private theorem p645013 : Nat.Prime 645013 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (19, 1), (23, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p23 (.cons p41 .nil))))) (by decide +kernel)
private theorem p6450131 : Nat.Prime 6450131 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (645013, 1)]) (.cons p2 (.cons p5 (.cons p645013 .nil))) (by decide +kernel)
private theorem p709514411 : Nat.Prime 709514411 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (6450131, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p6450131 .nil)))) (by decide +kernel)
private theorem p12771259399 : Nat.Prime 12771259399 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (709514411, 1)]) (.cons p2 (.cons p3 (.cons p709514411 .nil))) (by decide +kernel)
private theorem p631 : Nat.Prime 631 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p1451 : Nat.Prime 1451 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (29, 1)]) (.cons p2 (.cons p5 (.cons p29 .nil))) (by decide +kernel)
private theorem p2903 : Nat.Prime 2903 :=
  certified_prime (a:=5) (f:=[(2, 1), (1451, 1)]) (.cons p2 (.cons p1451 .nil)) (by decide +kernel)
private theorem p12771260797 : Nat.Prime 12771260797 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (83, 1), (631, 1), (2903, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p83 (.cons p631 (.cons p2903 .nil)))))) (by decide +kernel)
private theorem row28251 : Covered 28251 28252 :=
  one (certified_pair (j:=28251) (d:=699) p12771259399 p12771260797 (by decide +kernel))
private theorem p18803 : Nat.Prime 18803 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (17, 1), (79, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p79 .nil)))) (by decide +kernel)
private theorem p11321 : Nat.Prime 11321 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (283, 1)]) (.cons p2 (.cons p5 (.cons p283 .nil))) (by decide +kernel)
private theorem p339631 : Nat.Prime 339631 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (11321, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11321 .nil)))) (by decide +kernel)
private theorem p12772163387 : Nat.Prime 12772163387 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (18803, 1), (339631, 1)]) (.cons p2 (.cons p18803 (.cons p339631 .nil))) (by decide +kernel)
private theorem p7933 : Nat.Prime 7933 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (661, 1)]) (.cons p2 (.cons p3 (.cons p661 .nil))) (by decide +kernel)
private theorem p364919 : Nat.Prime 364919 :=
  certified_prime (a:=7) (f:=[(2, 1), (23, 1), (7933, 1)]) (.cons p2 (.cons p23 (.cons p7933 .nil))) (by decide +kernel)
private theorem p12772165001 : Nat.Prime 12772165001 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 3), (5, 4), (7, 1), (364919, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p364919 .nil)))) (by decide +kernel)
private theorem row28252 : Covered 28252 28253 :=
  one (certified_pair (j:=28252) (d:=807) p12772163387 p12772165001 (by decide +kernel))
private theorem p1229 : Nat.Prime 1229 :=
  certified_prime (a:=2) (f:=[(2, 2), (307, 1)]) (.cons p2 (.cons p307 .nil)) (by decide +kernel)
private theorem p6553 : Nat.Prime 6553 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 2), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p12773068283 : Nat.Prime 12773068283 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (13, 1), (61, 1), (1229, 1), (6553, 1)]) (.cons p2 (.cons p13 (.cons p61 (.cons p1229 (.cons p6553 .nil))))) (by decide +kernel)
private theorem p3037 : Nat.Prime 3037 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p23 .nil)))) (by decide +kernel)
private theorem p72889 : Nat.Prime 72889 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (3037, 1)]) (.cons p2 (.cons p3 (.cons p3037 .nil))) (by decide +kernel)
private theorem p12773068361 : Nat.Prime 12773068361 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 1), (13, 1), (337, 1), (72889, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p337 (.cons p72889 .nil))))) (by decide +kernel)
private theorem row28253 : Covered 28253 28254 :=
  one (certified_pair (j:=28253) (d:=39) p12773068283 p12773068361 (by decide +kernel))
private theorem p1021 : Nat.Prime 1021 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p3331 : Nat.Prime 3331 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 .nil)))) (by decide +kernel)
private theorem p12773971957 : Nat.Prime 12773971957 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 2), (3, 1), (313, 1), (1021, 1), (3331, 1)]) (.cons p2 (.cons p3 (.cons p313 (.cons p1021 (.cons p3331 .nil))))) (by decide +kernel)
private theorem p1481 : Nat.Prime 1481 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (37, 1)]) (.cons p2 (.cons p5 (.cons p37 .nil))) (by decide +kernel)
private theorem p2963 : Nat.Prime 2963 :=
  certified_prime (a:=2) (f:=[(2, 1), (1481, 1)]) (.cons p2 (.cons p1481 .nil)) (by decide +kernel)
private theorem p1663 : Nat.Prime 1663 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (277, 1)]) (.cons p2 (.cons p3 (.cons p277 .nil))) (by decide +kernel)
private theorem p6653 : Nat.Prime 6653 :=
  certified_prime (a:=2) (f:=[(2, 2), (1663, 1)]) (.cons p2 (.cons p1663 .nil)) (by decide +kernel)
private theorem p239509 : Nat.Prime 239509 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (6653, 1)]) (.cons p2 (.cons p3 (.cons p6653 .nil))) (by decide +kernel)
private theorem p12773973007 : Nat.Prime 12773973007 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (2963, 1), (239509, 1)]) (.cons p2 (.cons p3 (.cons p2963 (.cons p239509 .nil)))) (by decide +kernel)
private theorem row28254 : Covered 28254 28255 :=
  one (certified_pair (j:=28254) (d:=525) p12773971957 p12773973007 (by decide +kernel))
private theorem p184993 : Nat.Prime 184993 :=
  certified_prime (a:=10) (f:=[(2, 5), (3, 1), (41, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p47 .nil)))) (by decide +kernel)
private theorem p1596859577 : Nat.Prime 1596859577 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (83, 1), (184993, 1)]) (.cons p2 (.cons p13 (.cons p83 (.cons p184993 .nil)))) (by decide +kernel)
private theorem p12774876617 : Nat.Prime 12774876617 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (1596859577, 1)]) (.cons p2 (.cons p1596859577 .nil)) (by decide +kernel)
private theorem p197 : Nat.Prime 197 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p12774876731 : Nat.Prime 12774876731 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (7, 2), (11, 1), (53, 1), (197, 1), (227, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p53 (.cons p197 (.cons p227 .nil))))))) (by decide +kernel)
private theorem row28255 : Covered 28255 28256 :=
  one (certified_pair (j:=28255) (d:=57) p12774876617 p12774876731 (by decide +kernel))
private theorem p39373 : Nat.Prime 39373 :=
  certified_prime (a:=22) (f:=[(2, 2), (3, 1), (17, 1), (193, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p193 .nil)))) (by decide +kernel)
private theorem p472477 : Nat.Prime 472477 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (39373, 1)]) (.cons p2 (.cons p3 (.cons p39373 .nil))) (by decide +kernel)
private theorem p4724771 : Nat.Prime 4724771 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (472477, 1)]) (.cons p2 (.cons p5 (.cons p472477 .nil))) (by decide +kernel)
private theorem p122844047 : Nat.Prime 122844047 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (4724771, 1)]) (.cons p2 (.cons p13 (.cons p4724771 .nil))) (by decide +kernel)
private theorem p12775780889 : Nat.Prime 12775780889 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (13, 1), (122844047, 1)]) (.cons p2 (.cons p13 (.cons p122844047 .nil))) (by decide +kernel)
private theorem p1039 : Nat.Prime 1039 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (173, 1)]) (.cons p2 (.cons p3 (.cons p173 .nil))) (by decide +kernel)
private theorem p10711 : Nat.Prime 10711 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p17 .nil))))) (by decide +kernel)
private theorem p912555779 : Nat.Prime 912555779 :=
  certified_prime (a:=2) (f:=[(2, 1), (41, 1), (1039, 1), (10711, 1)]) (.cons p2 (.cons p41 (.cons p1039 (.cons p10711 .nil)))) (by decide +kernel)
private theorem p12775780907 : Nat.Prime 12775780907 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (912555779, 1)]) (.cons p2 (.cons p7 (.cons p912555779 .nil))) (by decide +kernel)
private theorem row28256 : Covered 28256 28257 :=
  one (certified_pair (j:=28256) (d:=9) p12775780889 p12775780907 (by decide +kernel))
private theorem p370661 : Nat.Prime 370661 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (43, 1), (431, 1)]) (.cons p2 (.cons p5 (.cons p43 (.cons p431 .nil)))) (by decide +kernel)
private theorem p12776684671 : Nat.Prime 12776684671 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (3, 2), (5, 1), (383, 1), (370661, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p383 (.cons p370661 .nil))))) (by decide +kernel)
private theorem p12577 : Nat.Prime 12577 :=
  certified_prime (a:=10) (f:=[(2, 5), (3, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p131 .nil))) (by decide +kernel)
private theorem p201233 : Nat.Prime 201233 :=
  certified_prime (a:=3) (f:=[(2, 4), (12577, 1)]) (.cons p2 (.cons p12577 .nil)) (by decide +kernel)
private theorem p12776685637 : Nat.Prime 12776685637 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (13, 1), (37, 1), (201233, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p37 (.cons p201233 .nil)))))) (by decide +kernel)
private theorem row28257 : Covered 28257 28258 :=
  one (certified_pair (j:=28257) (d:=483) p12776684671 p12776685637 (by decide +kernel))
private theorem p1531 : Nat.Prime 1531 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p275581 : Nat.Prime 275581 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (1531, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1531 .nil)))) (by decide +kernel)
private theorem p12777588647 : Nat.Prime 12777588647 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (97, 1), (239, 1), (275581, 1)]) (.cons p2 (.cons p97 (.cons p239 (.cons p275581 .nil)))) (by decide +kernel)
private theorem p1069 : Nat.Prime 1069 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p89 .nil))) (by decide +kernel)
private theorem p9547 : Nat.Prime 9547 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (37, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p43 .nil)))) (by decide +kernel)
private theorem p12777590237 : Nat.Prime 12777590237 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (313, 1), (1069, 1), (9547, 1)]) (.cons p2 (.cons p313 (.cons p1069 (.cons p9547 .nil)))) (by decide +kernel)
private theorem row28258 : Covered 28258 28259 :=
  one (certified_pair (j:=28258) (d:=795) p12777588647 p12777590237 (by decide +kernel))
private theorem p1973 : Nat.Prime 1973 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (29, 1)]) (.cons p2 (.cons p17 (.cons p29 .nil))) (by decide +kernel)
private theorem p3947 : Nat.Prime 3947 :=
  certified_prime (a:=2) (f:=[(2, 1), (1973, 1)]) (.cons p2 (.cons p1973 .nil)) (by decide +kernel)
private theorem p8936009 : Nat.Prime 8936009 :=
  certified_prime (a:=3) (f:=[(2, 3), (283, 1), (3947, 1)]) (.cons p2 (.cons p283 (.cons p3947 .nil))) (by decide +kernel)
private theorem p12778492871 : Nat.Prime 12778492871 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (11, 1), (13, 1), (8936009, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p13 (.cons p8936009 .nil))))) (by decide +kernel)
private theorem p106109 : Nat.Prime 106109 :=
  certified_prime (a:=2) (f:=[(2, 2), (41, 1), (647, 1)]) (.cons p2 (.cons p41 (.cons p647 .nil))) (by decide +kernel)
private theorem p12778494653 : Nat.Prime 12778494653 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (11, 1), (17, 1), (23, 1), (106109, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p17 (.cons p23 (.cons p106109 .nil)))))) (by decide +kernel)
private theorem row28259 : Covered 28259 28260 :=
  one (certified_pair (j:=28259) (d:=891) p12778492871 p12778494653 (by decide +kernel))
private theorem p12779397877 : Nat.Prime 12779397877 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (59, 1), (239, 1), (10789, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p59 (.cons p239 (.cons p10789 .nil)))))) (by decide +kernel)
private theorem p3155407 : Nat.Prime 3155407 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (19, 1), (89, 1), (311, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p89 (.cons p311 .nil))))) (by decide +kernel)
private theorem p12779398351 : Nat.Prime 12779398351 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 4), (5, 2), (3155407, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p3155407 .nil)))) (by decide +kernel)
private theorem row28260 : Covered 28260 28261 :=
  one (certified_pair (j:=28260) (d:=237) p12779397877 p12779398351 (by decide +kernel))
private theorem p1669 : Nat.Prime 1669 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p139 .nil))) (by decide +kernel)
private theorem p16691 : Nat.Prime 16691 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (1669, 1)]) (.cons p2 (.cons p5 (.cons p1669 .nil))) (by decide +kernel)
private theorem p200293 : Nat.Prime 200293 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (16691, 1)]) (.cons p2 (.cons p3 (.cons p16691 .nil))) (by decide +kernel)
private theorem p3204689 : Nat.Prime 3204689 :=
  certified_prime (a:=3) (f:=[(2, 4), (200293, 1)]) (.cons p2 (.cons p200293 .nil)) (by decide +kernel)
private theorem p6409379 : Nat.Prime 6409379 :=
  certified_prime (a:=2) (f:=[(2, 1), (3204689, 1)]) (.cons p2 (.cons p3204689 .nil)) (by decide +kernel)
private theorem p12780301727 : Nat.Prime 12780301727 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (997, 1), (6409379, 1)]) (.cons p2 (.cons p997 (.cons p6409379 .nil))) (by decide +kernel)
private theorem p3541 : Nat.Prime 3541 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (5, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p59 .nil)))) (by decide +kernel)
private theorem p184133 : Nat.Prime 184133 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (3541, 1)]) (.cons p2 (.cons p13 (.cons p3541 .nil))) (by decide +kernel)
private theorem p3195075817 : Nat.Prime 3195075817 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (241, 1), (184133, 1)]) (.cons p2 (.cons p3 (.cons p241 (.cons p184133 .nil)))) (by decide +kernel)
private theorem p12780303269 : Nat.Prime 12780303269 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3195075817, 1)]) (.cons p2 (.cons p3195075817 .nil)) (by decide +kernel)
private theorem row28261 : Covered 28261 28262 :=
  one (certified_pair (j:=28261) (d:=771) p12780301727 p12780303269 (by decide +kernel))
private theorem p1259977 : Nat.Prime 1259977 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (47, 1), (1117, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p1117 .nil)))) (by decide +kernel)
private theorem p12781206689 : Nat.Prime 12781206689 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (317, 1), (1259977, 1)]) (.cons p2 (.cons p317 (.cons p1259977 .nil))) (by decide +kernel)
private theorem p3259 : Nat.Prime 3259 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (181, 1)]) (.cons p2 (.cons p3 (.cons p181 .nil))) (by decide +kernel)
private theorem p71699 : Nat.Prime 71699 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (3259, 1)]) (.cons p2 (.cons p11 (.cons p3259 .nil))) (by decide +kernel)
private theorem p12781207139 : Nat.Prime 12781207139 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (7, 2), (17, 1), (107, 1), (71699, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p107 (.cons p71699 .nil))))) (by decide +kernel)
private theorem row28262 : Covered 28262 28263 :=
  one (certified_pair (j:=28262) (d:=225) p12781206689 p12781207139 (by decide +kernel))
private theorem p44501 : Nat.Prime 44501 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 3), (89, 1)]) (.cons p2 (.cons p5 (.cons p89 .nil))) (by decide +kernel)
private theorem p12782111233 : Nat.Prime 12782111233 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 9), (3, 1), (11, 1), (17, 1), (44501, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 (.cons p44501 .nil))))) (by decide +kernel)
private theorem p3511 : Nat.Prime 3511 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 3), (5, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p12782111491 : Nat.Prime 12782111491 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (19, 1), (2129, 1), (3511, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p2129 (.cons p3511 .nil)))))) (by decide +kernel)
private theorem row28263 : Covered 28263 28264 :=
  one (certified_pair (j:=28263) (d:=129) p12782111233 p12782111491 (by decide +kernel))
private theorem p461 : Nat.Prime 461 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p23 .nil))) (by decide +kernel)
private theorem p3727 : Nat.Prime 3727 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p6932221 : Nat.Prime 6932221 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (31, 1), (3727, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 (.cons p3727 .nil))))) (by decide +kernel)
private theorem p6391507763 : Nat.Prime 6391507763 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (461, 1), (6932221, 1)]) (.cons p2 (.cons p461 (.cons p6932221 .nil))) (by decide +kernel)
private theorem p12783015527 : Nat.Prime 12783015527 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (6391507763, 1)]) (.cons p2 (.cons p6391507763 .nil)) (by decide +kernel)
private theorem p7877 : Nat.Prime 7877 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (179, 1)]) (.cons p2 (.cons p11 (.cons p179 .nil))) (by decide +kernel)
private theorem p12783016157 : Nat.Prime 12783016157 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (19, 1), (131, 1), (163, 1), (7877, 1)]) (.cons p2 (.cons p19 (.cons p131 (.cons p163 (.cons p7877 .nil))))) (by decide +kernel)
private theorem row28264 : Covered 28264 28265 :=
  one (certified_pair (j:=28264) (d:=315) p12783015527 p12783016157 (by decide +kernel))
private theorem p617 : Nat.Prime 617 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (11, 1)]) (.cons p2 (.cons p7 (.cons p11 .nil))) (by decide +kernel)
private theorem p11947589 : Nat.Prime 11947589 :=
  certified_prime (a:=2) (f:=[(2, 2), (47, 1), (103, 1), (617, 1)]) (.cons p2 (.cons p47 (.cons p103 (.cons p617 .nil)))) (by decide +kernel)
private theorem p12783920231 : Nat.Prime 12783920231 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (5, 1), (107, 1), (11947589, 1)]) (.cons p2 (.cons p5 (.cons p107 (.cons p11947589 .nil)))) (by decide +kernel)
private theorem p15737 : Nat.Prime 15737 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (281, 1)]) (.cons p2 (.cons p7 (.cons p281 .nil))) (by decide +kernel)
private theorem p12783920477 : Nat.Prime 12783920477 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (29, 1), (47, 1), (149, 1), (15737, 1)]) (.cons p2 (.cons p29 (.cons p47 (.cons p149 (.cons p15737 .nil))))) (by decide +kernel)
private theorem row28265 : Covered 28265 28266 :=
  one (certified_pair (j:=28265) (d:=123) p12783920231 p12783920477 (by decide +kernel))
private theorem p896803 : Nat.Prime 896803 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (137, 1), (1091, 1)]) (.cons p2 (.cons p3 (.cons p137 (.cons p1091 .nil)))) (by decide +kernel)
private theorem p21523273 : Nat.Prime 21523273 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (896803, 1)]) (.cons p2 (.cons p3 (.cons p896803 .nil))) (by decide +kernel)
private theorem p12784824163 : Nat.Prime 12784824163 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (3, 3), (11, 1), (21523273, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p21523273 .nil)))) (by decide +kernel)
private theorem p3583 : Nat.Prime 3583 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (199, 1)]) (.cons p2 (.cons p3 (.cons p199 .nil))) (by decide +kernel)
private theorem p57329 : Nat.Prime 57329 :=
  certified_prime (a:=3) (f:=[(2, 4), (3583, 1)]) (.cons p2 (.cons p3583 .nil)) (by decide +kernel)
private theorem p12784825633 : Nat.Prime 12784825633 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 5), (3, 1), (23, 1), (101, 1), (57329, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p101 (.cons p57329 .nil))))) (by decide +kernel)
private theorem row28266 : Covered 28266 28267 :=
  one (certified_pair (j:=28266) (d:=735) p12784824163 p12784825633 (by decide +kernel))
private theorem p92297 : Nat.Prime 92297 :=
  certified_prime (a:=3) (f:=[(2, 3), (83, 1), (139, 1)]) (.cons p2 (.cons p83 (.cons p139 .nil))) (by decide +kernel)
private theorem p1661347 : Nat.Prime 1661347 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (92297, 1)]) (.cons p2 (.cons p3 (.cons p92297 .nil))) (by decide +kernel)
private theorem p6645389 : Nat.Prime 6645389 :=
  certified_prime (a:=2) (f:=[(2, 2), (1661347, 1)]) (.cons p2 (.cons p1661347 .nil)) (by decide +kernel)
private theorem p13290779 : Nat.Prime 13290779 :=
  certified_prime (a:=2) (f:=[(2, 1), (6645389, 1)]) (.cons p2 (.cons p6645389 .nil)) (by decide +kernel)
private theorem p12785729399 : Nat.Prime 12785729399 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (13, 1), (37, 1), (13290779, 1)]) (.cons p2 (.cons p13 (.cons p37 (.cons p13290779 .nil)))) (by decide +kernel)
private theorem p1087 : Nat.Prime 1087 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p181 .nil))) (by decide +kernel)
private theorem p32611 : Nat.Prime 32611 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (1087, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1087 .nil)))) (by decide +kernel)
private theorem p98017 : Nat.Prime 98017 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (1021, 1)]) (.cons p2 (.cons p3 (.cons p1021 .nil))) (by decide +kernel)
private theorem p12785729549 : Nat.Prime 12785729549 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (32611, 1), (98017, 1)]) (.cons p2 (.cons p32611 (.cons p98017 .nil))) (by decide +kernel)
private theorem row28267 : Covered 28267 28268 :=
  one (certified_pair (j:=28267) (d:=75) p12785729399 p12785729549 (by decide +kernel))
private theorem p3253 : Nat.Prime 3253 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (271, 1)]) (.cons p2 (.cons p3 (.cons p271 .nil))) (by decide +kernel)
private theorem p8412259 : Nat.Prime 8412259 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (431, 1), (3253, 1)]) (.cons p2 (.cons p3 (.cons p431 (.cons p3253 .nil)))) (by decide +kernel)
private theorem p33649037 : Nat.Prime 33649037 :=
  certified_prime (a:=2) (f:=[(2, 2), (8412259, 1)]) (.cons p2 (.cons p8412259 .nil)) (by decide +kernel)
private theorem p12786634061 : Nat.Prime 12786634061 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (19, 1), (33649037, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p33649037 .nil)))) (by decide +kernel)
private theorem p1237 : Nat.Prime 1237 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p103 .nil))) (by decide +kernel)
private theorem p467587 : Nat.Prime 467587 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (7, 1), (1237, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1237 .nil)))) (by decide +kernel)
private theorem p12786634103 : Nat.Prime 12786634103 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (11, 2), (113, 1), (467587, 1)]) (.cons p2 (.cons p11 (.cons p113 (.cons p467587 .nil)))) (by decide +kernel)
private theorem row28268 : Covered 28268 28269 :=
  one (certified_pair (j:=28268) (d:=21) p12786634061 p12786634103 (by decide +kernel))
private theorem p499 : Nat.Prime 499 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p83 .nil))) (by decide +kernel)
private theorem p1483 : Nat.Prime 1483 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 .nil)))) (by decide +kernel)
private theorem p284737 : Nat.Prime 284737 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 1), (1483, 1)]) (.cons p2 (.cons p3 (.cons p1483 .nil))) (by decide +kernel)
private theorem p12787538671 : Nat.Prime 12787538671 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (499, 1), (284737, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p499 (.cons p284737 .nil))))) (by decide +kernel)
private theorem p1777 : Nat.Prime 1777 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p37 .nil))) (by decide +kernel)
private theorem p10663 : Nat.Prime 10663 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1777, 1)]) (.cons p2 (.cons p3 (.cons p1777 .nil))) (by decide +kernel)
private theorem p12787538773 : Nat.Prime 12787538773 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (37, 2), (73, 1), (10663, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p73 (.cons p10663 .nil))))) (by decide +kernel)
private theorem row28269 : Covered 28269 28270 :=
  one (certified_pair (j:=28269) (d:=51) p12787538671 p12787538773 (by decide +kernel))
private theorem p859 : Nat.Prime 859 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p140449 : Nat.Prime 140449 :=
  certified_prime (a:=17) (f:=[(2, 5), (3, 1), (7, 1), (11, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p19 .nil))))) (by decide +kernel)
private theorem p12788443247 : Nat.Prime 12788443247 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (53, 1), (859, 1), (140449, 1)]) (.cons p2 (.cons p53 (.cons p859 (.cons p140449 .nil)))) (by decide +kernel)
private theorem p2273 : Nat.Prime 2273 :=
  certified_prime (a:=3) (f:=[(2, 5), (71, 1)]) (.cons p2 (.cons p71 .nil)) (by decide +kernel)
private theorem p639422177 : Nat.Prime 639422177 :=
  certified_prime (a:=3) (f:=[(2, 5), (59, 1), (149, 1), (2273, 1)]) (.cons p2 (.cons p59 (.cons p149 (.cons p2273 .nil)))) (by decide +kernel)
private theorem p12788443541 : Nat.Prime 12788443541 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (639422177, 1)]) (.cons p2 (.cons p5 (.cons p639422177 .nil))) (by decide +kernel)
private theorem row28270 : Covered 28270 28271 :=
  one (certified_pair (j:=28270) (d:=147) p12788443247 p12788443541 (by decide +kernel))
private theorem p1031399 : Nat.Prime 1031399 :=
  certified_prime (a:=13) (f:=[(2, 1), (43, 1), (67, 1), (179, 1)]) (.cons p2 (.cons p43 (.cons p67 (.cons p179 .nil)))) (by decide +kernel)
private theorem p1598668451 : Nat.Prime 1598668451 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (31, 1), (1031399, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p1031399 .nil)))) (by decide +kernel)
private theorem p12789347609 : Nat.Prime 12789347609 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (1598668451, 1)]) (.cons p2 (.cons p1598668451 .nil)) (by decide +kernel)
private theorem p196541 : Nat.Prime 196541 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (31, 1), (317, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p317 .nil)))) (by decide +kernel)
private theorem p393083 : Nat.Prime 393083 :=
  certified_prime (a:=2) (f:=[(2, 1), (196541, 1)]) (.cons p2 (.cons p196541 .nil)) (by decide +kernel)
private theorem p130503557 : Nat.Prime 130503557 :=
  certified_prime (a:=2) (f:=[(2, 2), (83, 1), (393083, 1)]) (.cons p2 (.cons p83 (.cons p393083 .nil))) (by decide +kernel)
private theorem p12789348587 : Nat.Prime 12789348587 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 2), (130503557, 1)]) (.cons p2 (.cons p7 (.cons p130503557 .nil))) (by decide +kernel)
private theorem row28271 : Covered 28271 28272 :=
  one (certified_pair (j:=28271) (d:=489) p12789347609 p12789348587 (by decide +kernel))
private theorem p6961 : Nat.Prime 6961 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 1), (5, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 .nil)))) (by decide +kernel)
private theorem p1065854399 : Nat.Prime 1065854399 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (6961, 1), (10937, 1)]) (.cons p2 (.cons p7 (.cons p6961 (.cons p10937 .nil)))) (by decide +kernel)
private theorem p12790252789 : Nat.Prime 12790252789 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (1065854399, 1)]) (.cons p2 (.cons p3 (.cons p1065854399 .nil))) (by decide +kernel)
private theorem p2351 : Nat.Prime 2351 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 2), (47, 1)]) (.cons p2 (.cons p5 (.cons p47 .nil))) (by decide +kernel)
private theorem p3093917 : Nat.Prime 3093917 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (47, 1), (2351, 1)]) (.cons p2 (.cons p7 (.cons p47 (.cons p2351 .nil)))) (by decide +kernel)
private theorem p12790252879 : Nat.Prime 12790252879 :=
  certified_prime_with_fuel (fuel:=34) (a:=17) (f:=[(2, 1), (3, 1), (13, 1), (53, 1), (3093917, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p53 (.cons p3093917 .nil))))) (by decide +kernel)
private theorem row28272 : Covered 28272 28273 :=
  one (certified_pair (j:=28272) (d:=45) p12790252789 p12790252879 (by decide +kernel))
private theorem p9221 : Nat.Prime 9221 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (461, 1)]) (.cons p2 (.cons p5 (.cons p461 .nil))) (by decide +kernel)
private theorem p18443 : Nat.Prime 18443 :=
  certified_prime (a:=2) (f:=[(2, 1), (9221, 1)]) (.cons p2 (.cons p9221 .nil)) (by decide +kernel)
private theorem p36887 : Nat.Prime 36887 :=
  certified_prime (a:=5) (f:=[(2, 1), (18443, 1)]) (.cons p2 (.cons p18443 .nil)) (by decide +kernel)
private theorem p12791157443 : Nat.Prime 12791157443 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 1), (17, 1), (31, 1), (47, 1), (36887, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p31 (.cons p47 (.cons p36887 .nil)))))) (by decide +kernel)
private theorem p587 : Nat.Prime 587 :=
  certified_prime (a:=2) (f:=[(2, 1), (293, 1)]) (.cons p2 (.cons p293 .nil)) (by decide +kernel)
private theorem p2498273 : Nat.Prime 2498273 :=
  certified_prime (a:=3) (f:=[(2, 5), (7, 1), (19, 1), (587, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p587 .nil)))) (by decide +kernel)
private theorem p12791157761 : Nat.Prime 12791157761 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 10), (5, 1), (2498273, 1)]) (.cons p2 (.cons p5 (.cons p2498273 .nil))) (by decide +kernel)
private theorem row28273 : Covered 28273 28274 :=
  one (certified_pair (j:=28273) (d:=159) p12791157443 p12791157761 (by decide +kernel))
private theorem p827 : Nat.Prime 827 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (59, 1)]) (.cons p2 (.cons p7 (.cons p59 .nil))) (by decide +kernel)
private theorem p11579 : Nat.Prime 11579 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (827, 1)]) (.cons p2 (.cons p7 (.cons p827 .nil))) (by decide +kernel)
private theorem p389 : Nat.Prime 389 :=
  certified_prime (a:=2) (f:=[(2, 2), (97, 1)]) (.cons p2 (.cons p97 .nil)) (by decide +kernel)
private theorem p276191 : Nat.Prime 276191 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (71, 1), (389, 1)]) (.cons p2 (.cons p5 (.cons p71 (.cons p389 .nil)))) (by decide +kernel)
private theorem p12792062357 : Nat.Prime 12792062357 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (11579, 1), (276191, 1)]) (.cons p2 (.cons p11579 (.cons p276191 .nil))) (by decide +kernel)
private theorem p57269 : Nat.Prime 57269 :=
  certified_prime (a:=2) (f:=[(2, 2), (103, 1), (139, 1)]) (.cons p2 (.cons p103 (.cons p139 .nil))) (by decide +kernel)
private theorem p28176349 : Nat.Prime 28176349 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (41, 1), (57269, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p57269 .nil)))) (by decide +kernel)
private theorem p12792062447 : Nat.Prime 12792062447 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (227, 1), (28176349, 1)]) (.cons p2 (.cons p227 (.cons p28176349 .nil))) (by decide +kernel)
private theorem row28274 : Covered 28274 28275 :=
  one (certified_pair (j:=28274) (d:=45) p12792062357 p12792062447 (by decide +kernel))
private theorem p401 : Nat.Prime 401 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 2)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p12792966661 : Nat.Prime 12792966661 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 2), (3, 4), (5, 1), (47, 1), (401, 1), (419, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p47 (.cons p401 (.cons p419 .nil)))))) (by decide +kernel)
private theorem p5303 : Nat.Prime 5303 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (241, 1)]) (.cons p2 (.cons p11 (.cons p241 .nil))) (by decide +kernel)
private theorem p12792967807 : Nat.Prime 12792967807 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (3, 1), (17, 1), (67, 1), (353, 1), (5303, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p67 (.cons p353 (.cons p5303 .nil)))))) (by decide +kernel)
private theorem row28275 : Covered 28275 28276 :=
  one (certified_pair (j:=28275) (d:=573) p12792966661 p12792967807 (by decide +kernel))
private theorem p5431 : Nat.Prime 5431 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p181 .nil)))) (by decide +kernel)
private theorem p12793871873 : Nat.Prime 12793871873 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 9), (43, 1), (107, 1), (5431, 1)]) (.cons p2 (.cons p43 (.cons p107 (.cons p5431 .nil)))) (by decide +kernel)
private theorem p7552463 : Nat.Prime 7552463 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (233, 1), (853, 1)]) (.cons p2 (.cons p19 (.cons p233 (.cons p853 .nil)))) (by decide +kernel)
private theorem p12793872323 : Nat.Prime 12793872323 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (11, 2), (7552463, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p7552463 .nil)))) (by decide +kernel)
private theorem row28276 : Covered 28276 28277 :=
  one (certified_pair (j:=28276) (d:=225) p12793871873 p12793872323 (by decide +kernel))
private theorem p33353 : Nat.Prime 33353 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (379, 1)]) (.cons p2 (.cons p11 (.cons p379 .nil))) (by decide +kernel)
private theorem p400237 : Nat.Prime 400237 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (33353, 1)]) (.cons p2 (.cons p3 (.cons p33353 .nil))) (by decide +kernel)
private theorem p1599347053 : Nat.Prime 1599347053 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (37, 1), (400237, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p400237 .nil)))) (by decide +kernel)
private theorem p6397388213 : Nat.Prime 6397388213 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1599347053, 1)]) (.cons p2 (.cons p1599347053 .nil)) (by decide +kernel)
private theorem p12794776427 : Nat.Prime 12794776427 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (6397388213, 1)]) (.cons p2 (.cons p6397388213 .nil)) (by decide +kernel)
private theorem p719 : Nat.Prime 719 :=
  certified_prime (a:=11) (f:=[(2, 1), (359, 1)]) (.cons p2 (.cons p359 .nil)) (by decide +kernel)
private theorem p12794777561 : Nat.Prime 12794777561 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 1), (31, 1), (113, 1), (127, 1), (719, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p113 (.cons p127 (.cons p719 .nil)))))) (by decide +kernel)
private theorem row28277 : Covered 28277 28278 :=
  one (certified_pair (j:=28277) (d:=567) p12794776427 p12794777561 (by decide +kernel))
private theorem p23011 : Nat.Prime 23011 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p59 .nil))))) (by decide +kernel)
private theorem p14312843 : Nat.Prime 14312843 :=
  certified_prime (a:=2) (f:=[(2, 1), (311, 1), (23011, 1)]) (.cons p2 (.cons p311 (.cons p23011 .nil))) (by decide +kernel)
private theorem p12795681643 : Nat.Prime 12795681643 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (149, 1), (14312843, 1)]) (.cons p2 (.cons p3 (.cons p149 (.cons p14312843 .nil)))) (by decide +kernel)
private theorem p33851 : Nat.Prime 33851 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (677, 1)]) (.cons p2 (.cons p5 (.cons p677 .nil))) (by decide +kernel)
private theorem p3046591 : Nat.Prime 3046591 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (33851, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p33851 .nil)))) (by decide +kernel)
private theorem p12795682201 : Nat.Prime 12795682201 :=
  certified_prime_with_fuel (fuel:=34) (a:=17) (f:=[(2, 3), (3, 1), (5, 2), (7, 1), (3046591, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p3046591 .nil))))) (by decide +kernel)
private theorem row28278 : Covered 28278 28279 :=
  one (certified_pair (j:=28278) (d:=279) p12795681643 p12795682201 (by decide +kernel))
private theorem p15073 : Nat.Prime 15073 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (157, 1)]) (.cons p2 (.cons p3 (.cons p157 .nil))) (by decide +kernel)
private theorem p60293 : Nat.Prime 60293 :=
  certified_prime (a:=2) (f:=[(2, 2), (15073, 1)]) (.cons p2 (.cons p15073 .nil)) (by decide +kernel)
private theorem p12796586321 : Nat.Prime 12796586321 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (5, 1), (7, 1), (379, 1), (60293, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p379 (.cons p60293 .nil))))) (by decide +kernel)
private theorem p1327 : Nat.Prime 1327 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 .nil)))) (by decide +kernel)
private theorem p39521 : Nat.Prime 39521 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (13, 1), (19, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p19 .nil)))) (by decide +kernel)
private theorem p79043 : Nat.Prime 79043 :=
  certified_prime (a:=2) (f:=[(2, 1), (39521, 1)]) (.cons p2 (.cons p39521 .nil)) (by decide +kernel)
private theorem p12796587443 : Nat.Prime 12796587443 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (61, 1), (1327, 1), (79043, 1)]) (.cons p2 (.cons p61 (.cons p1327 (.cons p79043 .nil)))) (by decide +kernel)
private theorem row28279 : Covered 28279 28280 :=
  one (certified_pair (j:=28279) (d:=561) p12796586321 p12796587443 (by decide +kernel))
private theorem p599 : Nat.Prime 599 :=
  certified_prime (a:=7) (f:=[(2, 1), (13, 1), (23, 1)]) (.cons p2 (.cons p13 (.cons p23 .nil))) (by decide +kernel)
private theorem p8387 : Nat.Prime 8387 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (599, 1)]) (.cons p2 (.cons p7 (.cons p599 .nil))) (by decide +kernel)
private theorem p4176727 : Nat.Prime 4176727 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (83, 1), (8387, 1)]) (.cons p2 (.cons p3 (.cons p83 (.cons p8387 .nil)))) (by decide +kernel)
private theorem p12797491529 : Nat.Prime 12797491529 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (383, 1), (4176727, 1)]) (.cons p2 (.cons p383 (.cons p4176727 .nil))) (by decide +kernel)
private theorem p7001 : Nat.Prime 7001 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 3), (7, 1)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p48110873 : Nat.Prime 48110873 :=
  certified_prime (a:=3) (f:=[(2, 3), (859, 1), (7001, 1)]) (.cons p2 (.cons p859 (.cons p7001 .nil))) (by decide +kernel)
private theorem p12797492219 : Nat.Prime 12797492219 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (19, 1), (48110873, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p48110873 .nil)))) (by decide +kernel)
private theorem row28280 : Covered 28280 28281 :=
  one (certified_pair (j:=28280) (d:=345) p12797491529 p12797492219 (by decide +kernel))
private theorem p3474049 : Nat.Prime 3474049 :=
  certified_prime (a:=7) (f:=[(2, 7), (3, 1), (83, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p83 (.cons p109 .nil)))) (by decide +kernel)
private theorem p12798396517 : Nat.Prime 12798396517 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (307, 1), (3474049, 1)]) (.cons p2 (.cons p3 (.cons p307 (.cons p3474049 .nil)))) (by decide +kernel)
private theorem p5851 : Nat.Prime 5851 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p35107 : Nat.Prime 35107 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5851, 1)]) (.cons p2 (.cons p3 (.cons p5851 .nil))) (by decide +kernel)
private theorem p12798397279 : Nat.Prime 12798397279 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (3, 3), (43, 1), (157, 1), (35107, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p157 (.cons p35107 .nil))))) (by decide +kernel)
private theorem row28281 : Covered 28281 28282 :=
  one (certified_pair (j:=28281) (d:=381) p12798396517 p12798397279 (by decide +kernel))
private theorem p13792351 : Nat.Prime 13792351 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 2), (11, 1), (13, 1), (643, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p13 (.cons p643 .nil)))))) (by decide +kernel)
private theorem p12799301729 : Nat.Prime 12799301729 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (29, 1), (13792351, 1)]) (.cons p2 (.cons p29 (.cons p13792351 .nil))) (by decide +kernel)
private theorem p19681 : Nat.Prime 19681 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 1), (5, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 .nil)))) (by decide +kernel)
private theorem p25013 : Nat.Prime 25013 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 2), (37, 1)]) (.cons p2 (.cons p13 (.cons p37 .nil))) (by decide +kernel)
private theorem p12799302179 : Nat.Prime 12799302179 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (13, 1), (19681, 1), (25013, 1)]) (.cons p2 (.cons p13 (.cons p19681 (.cons p25013 .nil)))) (by decide +kernel)
private theorem row28282 : Covered 28282 28283 :=
  one (certified_pair (j:=28282) (d:=225) p12799301729 p12799302179 (by decide +kernel))
private theorem p3257 : Nat.Prime 3257 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (37, 1)]) (.cons p2 (.cons p11 (.cons p37 .nil))) (by decide +kernel)
private theorem p65141 : Nat.Prime 65141 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (3257, 1)]) (.cons p2 (.cons p5 (.cons p3257 .nil))) (by decide +kernel)
private theorem p51200827 : Nat.Prime 51200827 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (131, 1), (65141, 1)]) (.cons p2 (.cons p3 (.cons p131 (.cons p65141 .nil)))) (by decide +kernel)
private theorem p12800206751 : Nat.Prime 12800206751 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 1), (5, 3), (51200827, 1)]) (.cons p2 (.cons p5 (.cons p51200827 .nil))) (by decide +kernel)
private theorem p60607 : Nat.Prime 60607 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (13, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p37 .nil))))) (by decide +kernel)
private theorem p1454569 : Nat.Prime 1454569 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (60607, 1)]) (.cons p2 (.cons p3 (.cons p60607 .nil))) (by decide +kernel)
private theorem p145456901 : Nat.Prime 145456901 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (1454569, 1)]) (.cons p2 (.cons p5 (.cons p1454569 .nil))) (by decide +kernel)
private theorem p290913803 : Nat.Prime 290913803 :=
  certified_prime (a:=2) (f:=[(2, 1), (145456901, 1)]) (.cons p2 (.cons p145456901 .nil)) (by decide +kernel)
private theorem p12800207333 : Nat.Prime 12800207333 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (11, 1), (290913803, 1)]) (.cons p2 (.cons p11 (.cons p290913803 .nil))) (by decide +kernel)
private theorem row28283 : Covered 28283 28284 :=
  one (certified_pair (j:=28283) (d:=291) p12800206751 p12800207333 (by decide +kernel))
private theorem p6781 : Nat.Prime 6781 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p113 .nil)))) (by decide +kernel)
private theorem p81373 : Nat.Prime 81373 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (6781, 1)]) (.cons p2 (.cons p3 (.cons p6781 .nil))) (by decide +kernel)
private theorem p12801112123 : Nat.Prime 12801112123 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (157, 1), (167, 1), (81373, 1)]) (.cons p2 (.cons p3 (.cons p157 (.cons p167 (.cons p81373 .nil))))) (by decide +kernel)
private theorem p418337 : Nat.Prime 418337 :=
  certified_prime (a:=3) (f:=[(2, 5), (17, 1), (769, 1)]) (.cons p2 (.cons p17 (.cons p769 .nil))) (by decide +kernel)
private theorem p12801112201 : Nat.Prime 12801112201 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 3), (3, 2), (5, 2), (17, 1), (418337, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p418337 .nil))))) (by decide +kernel)
private theorem row28284 : Covered 28284 28285 :=
  one (certified_pair (j:=28284) (d:=39) p12801112123 p12801112201 (by decide +kernel))
private theorem p9431 : Nat.Prime 9431 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (23, 1), (41, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p41 .nil)))) (by decide +kernel)
private theorem p28575931 : Nat.Prime 28575931 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (101, 1), (9431, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p101 (.cons p9431 .nil))))) (by decide +kernel)
private theorem p12802017089 : Nat.Prime 12802017089 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 6), (7, 1), (28575931, 1)]) (.cons p2 (.cons p7 (.cons p28575931 .nil))) (by decide +kernel)
private theorem p31627 : Nat.Prime 31627 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (251, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p251 .nil)))) (by decide +kernel)
private theorem p316271 : Nat.Prime 316271 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (31627, 1)]) (.cons p2 (.cons p5 (.cons p31627 .nil))) (by decide +kernel)
private theorem p12802017539 : Nat.Prime 12802017539 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (37, 1), (547, 1), (316271, 1)]) (.cons p2 (.cons p37 (.cons p547 (.cons p316271 .nil)))) (by decide +kernel)
private theorem row28285 : Covered 28285 28286 :=
  one (certified_pair (j:=28285) (d:=225) p12802017089 p12802017539 (by decide +kernel))
private theorem p971 : Nat.Prime 971 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (97, 1)]) (.cons p2 (.cons p5 (.cons p97 .nil))) (by decide +kernel)
private theorem p10301 : Nat.Prime 10301 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (103, 1)]) (.cons p2 (.cons p5 (.cons p103 .nil))) (by decide +kernel)
private theorem p824081 : Nat.Prime 824081 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (10301, 1)]) (.cons p2 (.cons p5 (.cons p10301 .nil))) (by decide +kernel)
private theorem p12802922417 : Nat.Prime 12802922417 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (971, 1), (824081, 1)]) (.cons p2 (.cons p971 (.cons p824081 .nil))) (by decide +kernel)
private theorem p161039 : Nat.Prime 161039 :=
  certified_prime (a:=7) (f:=[(2, 1), (73, 1), (1103, 1)]) (.cons p2 (.cons p73 (.cons p1103 .nil))) (by decide +kernel)
private theorem p12802922579 : Nat.Prime 12802922579 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (127, 1), (313, 1), (161039, 1)]) (.cons p2 (.cons p127 (.cons p313 (.cons p161039 .nil)))) (by decide +kernel)
private theorem row28286 : Covered 28286 28287 :=
  one (certified_pair (j:=28286) (d:=81) p12802922417 p12802922579 (by decide +kernel))
private theorem p1879 : Nat.Prime 1879 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (313, 1)]) (.cons p2 (.cons p3 (.cons p313 .nil))) (by decide +kernel)
private theorem p75161 : Nat.Prime 75161 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (1879, 1)]) (.cons p2 (.cons p5 (.cons p1879 .nil))) (by decide +kernel)
private theorem p25404419 : Nat.Prime 25404419 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 2), (75161, 1)]) (.cons p2 (.cons p13 (.cons p75161 .nil))) (by decide +kernel)
private theorem p50808839 : Nat.Prime 50808839 :=
  certified_prime (a:=7) (f:=[(2, 1), (25404419, 1)]) (.cons p2 (.cons p25404419 .nil)) (by decide +kernel)
private theorem p12803827429 : Nat.Prime 12803827429 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 2), (3, 2), (7, 1), (50808839, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p50808839 .nil)))) (by decide +kernel)
private theorem p5023 : Nat.Prime 5023 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p164151641 : Nat.Prime 164151641 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (19, 1), (43, 1), (5023, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p43 (.cons p5023 .nil))))) (by decide +kernel)
private theorem p12803827999 : Nat.Prime 12803827999 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (164151641, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p164151641 .nil)))) (by decide +kernel)
private theorem row28287 : Covered 28287 28288 :=
  one (certified_pair (j:=28287) (d:=285) p12803827429 p12803827999 (by decide +kernel))
private theorem p8263 : Nat.Prime 8263 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 5), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p33053 : Nat.Prime 33053 :=
  certified_prime (a:=2) (f:=[(2, 2), (8263, 1)]) (.cons p2 (.cons p8263 .nil)) (by decide +kernel)
private theorem p49248971 : Nat.Prime 49248971 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (149, 1), (33053, 1)]) (.cons p2 (.cons p5 (.cons p149 (.cons p33053 .nil)))) (by decide +kernel)
private theorem p12804732461 : Nat.Prime 12804732461 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 2), (5, 1), (13, 1), (49248971, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p49248971 .nil)))) (by decide +kernel)
private theorem p8069 : Nat.Prime 8069 :=
  certified_prime (a:=2) (f:=[(2, 2), (2017, 1)]) (.cons p2 (.cons p2017 .nil)) (by decide +kernel)
private theorem p64553 : Nat.Prime 64553 :=
  certified_prime (a:=3) (f:=[(2, 3), (8069, 1)]) (.cons p2 (.cons p8069 .nil)) (by decide +kernel)
private theorem p33696667 : Nat.Prime 33696667 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (29, 1), (64553, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p64553 .nil)))) (by decide +kernel)
private theorem p6402366731 : Nat.Prime 6402366731 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (19, 1), (33696667, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p33696667 .nil)))) (by decide +kernel)
private theorem p12804733463 : Nat.Prime 12804733463 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (6402366731, 1)]) (.cons p2 (.cons p6402366731 .nil)) (by decide +kernel)
private theorem row28288 : Covered 28288 28289 :=
  one (certified_pair (j:=28288) (d:=501) p12804732461 p12804733463 (by decide +kernel))
private theorem p6944489 : Nat.Prime 6944489 :=
  certified_prime (a:=3) (f:=[(2, 3), (787, 1), (1103, 1)]) (.cons p2 (.cons p787 (.cons p1103 .nil))) (by decide +kernel)
private theorem p12805637717 : Nat.Prime 12805637717 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (461, 1), (6944489, 1)]) (.cons p2 (.cons p461 (.cons p6944489 .nil))) (by decide +kernel)
private theorem p1549 : Nat.Prime 1549 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (43, 1)]) (.cons p2 (.cons p3 (.cons p43 .nil))) (by decide +kernel)
private theorem p2066759 : Nat.Prime 2066759 :=
  certified_prime (a:=7) (f:=[(2, 1), (17, 1), (89, 1), (683, 1)]) (.cons p2 (.cons p17 (.cons p89 (.cons p683 .nil)))) (by decide +kernel)
private theorem p6402819383 : Nat.Prime 6402819383 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (1549, 1), (2066759, 1)]) (.cons p2 (.cons p1549 (.cons p2066759 .nil))) (by decide +kernel)
private theorem p12805638767 : Nat.Prime 12805638767 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (6402819383, 1)]) (.cons p2 (.cons p6402819383 .nil)) (by decide +kernel)
private theorem row28289 : Covered 28289 28290 :=
  one (certified_pair (j:=28289) (d:=525) p12805637717 p12805638767 (by decide +kernel))
private theorem p2347 : Nat.Prime 2347 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p23 .nil)))) (by decide +kernel)
private theorem p1938623 : Nat.Prime 1938623 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (59, 1), (2347, 1)]) (.cons p2 (.cons p7 (.cons p59 (.cons p2347 .nil)))) (by decide +kernel)
private theorem p12806543539 : Nat.Prime 12806543539 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 1), (3, 2), (367, 1), (1938623, 1)]) (.cons p2 (.cons p3 (.cons p367 (.cons p1938623 .nil)))) (by decide +kernel)
private theorem p23269 : Nat.Prime 23269 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (277, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p277 .nil)))) (by decide +kernel)
private theorem p418843 : Nat.Prime 418843 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (23269, 1)]) (.cons p2 (.cons p3 (.cons p23269 .nil))) (by decide +kernel)
private theorem p12806543569 : Nat.Prime 12806543569 :=
  certified_prime_with_fuel (fuel:=34) (a:=22) (f:=[(2, 4), (3, 1), (7, 2), (13, 1), (418843, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p418843 .nil))))) (by decide +kernel)
private theorem row28290 : Covered 28290 28291 :=
  one (certified_pair (j:=28290) (d:=15) p12806543539 p12806543569 (by decide +kernel))
private theorem p5419 : Nat.Prime 5419 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p43 .nil)))) (by decide +kernel)
private theorem p12807448847 : Nat.Prime 12807448847 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (23, 1), (191, 1), (269, 1), (5419, 1)]) (.cons p2 (.cons p23 (.cons p191 (.cons p269 (.cons p5419 .nil))))) (by decide +kernel)
private theorem p2203 : Nat.Prime 2203 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (367, 1)]) (.cons p2 (.cons p3 (.cons p367 .nil))) (by decide +kernel)
private theorem p457408891 : Nat.Prime 457408891 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (5, 1), (769, 1), (2203, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p769 (.cons p2203 .nil))))) (by decide +kernel)
private theorem p12807448949 : Nat.Prime 12807448949 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (457408891, 1)]) (.cons p2 (.cons p7 (.cons p457408891 .nil))) (by decide +kernel)
private theorem row28291 : Covered 28291 28292 :=
  one (certified_pair (j:=28291) (d:=51) p12807448847 p12807448949 (by decide +kernel))
private theorem p8093 : Nat.Prime 8093 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (17, 2)]) (.cons p2 (.cons p7 (.cons p17 .nil))) (by decide +kernel)
private theorem p12808354079 : Nat.Prime 12808354079 :=
  certified_prime_with_fuel (fuel:=34) (a:=19) (f:=[(2, 1), (13, 1), (29, 1), (2099, 1), (8093, 1)]) (.cons p2 (.cons p13 (.cons p29 (.cons p2099 (.cons p8093 .nil))))) (by decide +kernel)
private theorem p341629 : Nat.Prime 341629 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 3), (83, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p83 .nil)))) (by decide +kernel)
private theorem p12808354469 : Nat.Prime 12808354469 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 2), (7, 1), (13, 1), (103, 1), (341629, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p103 (.cons p341629 .nil))))) (by decide +kernel)
private theorem row28292 : Covered 28292 28293 :=
  one (certified_pair (j:=28292) (d:=195) p12808354079 p12808354469 (by decide +kernel))
private theorem p4133 : Nat.Prime 4133 :=
  certified_prime (a:=2) (f:=[(2, 2), (1033, 1)]) (.cons p2 (.cons p1033 .nil)) (by decide +kernel)
private theorem p9530699 : Nat.Prime 9530699 :=
  certified_prime (a:=2) (f:=[(2, 1), (1153, 1), (4133, 1)]) (.cons p2 (.cons p1153 (.cons p4133 .nil))) (by decide +kernel)
private theorem p12809259457 : Nat.Prime 12809259457 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 6), (3, 1), (7, 1), (9530699, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p9530699 .nil)))) (by decide +kernel)
private theorem p668821 : Nat.Prime 668821 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (71, 1), (157, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p71 (.cons p157 .nil))))) (by decide +kernel)
private theorem p112361929 : Nat.Prime 112361929 :=
  certified_prime (a:=31) (f:=[(2, 3), (3, 1), (7, 1), (668821, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p668821 .nil)))) (by decide +kernel)
private theorem p12809259907 : Nat.Prime 12809259907 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (19, 1), (112361929, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p112361929 .nil)))) (by decide +kernel)
private theorem row28293 : Covered 28293 28294 :=
  one (certified_pair (j:=28293) (d:=225) p12809259457 p12809259907 (by decide +kernel))
private theorem p1172233 : Nat.Prime 1172233 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 7), (67, 1)]) (.cons p2 (.cons p3 (.cons p67 .nil))) (by decide +kernel)
private theorem p4688933 : Nat.Prime 4688933 :=
  certified_prime (a:=2) (f:=[(2, 2), (1172233, 1)]) (.cons p2 (.cons p1172233 .nil)) (by decide +kernel)
private theorem p12810164957 : Nat.Prime 12810164957 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (683, 1), (4688933, 1)]) (.cons p2 (.cons p683 (.cons p4688933 .nil))) (by decide +kernel)
private theorem p19891561 : Nat.Prime 19891561 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 1), (5, 1), (13, 1), (41, 1), (311, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p41 (.cons p311 .nil)))))) (by decide +kernel)
private theorem p6405082643 : Nat.Prime 6405082643 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (23, 1), (19891561, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p19891561 .nil)))) (by decide +kernel)
private theorem p12810165287 : Nat.Prime 12810165287 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (6405082643, 1)]) (.cons p2 (.cons p6405082643 .nil)) (by decide +kernel)
private theorem row28294 : Covered 28294 28295 :=
  one (certified_pair (j:=28294) (d:=165) p12810164957 p12810165287 (by decide +kernel))
private theorem p27851 : Nat.Prime 27851 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (557, 1)]) (.cons p2 (.cons p5 (.cons p557 .nil))) (by decide +kernel)
private theorem p12811070087 : Nat.Prime 12811070087 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (17, 1), (83, 1), (163, 1), (27851, 1)]) (.cons p2 (.cons p17 (.cons p83 (.cons p163 (.cons p27851 .nil))))) (by decide +kernel)
private theorem p809 : Nat.Prime 809 :=
  certified_prime (a:=3) (f:=[(2, 3), (101, 1)]) (.cons p2 (.cons p101 .nil)) (by decide +kernel)
private theorem p14563 : Nat.Prime 14563 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (809, 1)]) (.cons p2 (.cons p3 (.cons p809 .nil))) (by decide +kernel)
private theorem p12811071101 : Nat.Prime 12811071101 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 2), (5, 2), (19, 1), (463, 1), (14563, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p463 (.cons p14563 .nil))))) (by decide +kernel)
private theorem row28295 : Covered 28295 28296 :=
  one (certified_pair (j:=28295) (d:=507) p12811070087 p12811071101 (by decide +kernel))
private theorem p1061 : Nat.Prime 1061 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (53, 1)]) (.cons p2 (.cons p5 (.cons p53 .nil))) (by decide +kernel)
private theorem p2687 : Nat.Prime 2687 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (79, 1)]) (.cons p2 (.cons p17 (.cons p79 .nil))) (by decide +kernel)
private theorem p12811976059 : Nat.Prime 12811976059 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (107, 1), (1061, 1), (2687, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p107 (.cons p1061 (.cons p2687 .nil)))))) (by decide +kernel)
private theorem p8641 : Nat.Prime 8641 :=
  certified_prime (a:=17) (f:=[(2, 6), (3, 3), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p20593 : Nat.Prime 20593 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (11, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p12811976137 : Nat.Prime 12811976137 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (3, 2), (8641, 1), (20593, 1)]) (.cons p2 (.cons p3 (.cons p8641 (.cons p20593 .nil)))) (by decide +kernel)
private theorem row28296 : Covered 28296 28297 :=
  one (certified_pair (j:=28296) (d:=39) p12811976059 p12811976137 (by decide +kernel))
private theorem p1693 : Nat.Prime 1693 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p3769 : Nat.Prime 3769 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (157, 1)]) (.cons p2 (.cons p3 (.cons p157 .nil))) (by decide +kernel)
private theorem p12812881337 : Nat.Prime 12812881337 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (251, 1), (1693, 1), (3769, 1)]) (.cons p2 (.cons p251 (.cons p1693 (.cons p3769 .nil)))) (by decide +kernel)
private theorem p187597 : Nat.Prime 187597 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 5), (193, 1)]) (.cons p2 (.cons p3 (.cons p193 .nil))) (by decide +kernel)
private theorem p1875971 : Nat.Prime 1875971 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (187597, 1)]) (.cons p2 (.cons p5 (.cons p187597 .nil))) (by decide +kernel)
private theorem p12812881931 : Nat.Prime 12812881931 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (5, 1), (683, 1), (1875971, 1)]) (.cons p2 (.cons p5 (.cons p683 (.cons p1875971 .nil)))) (by decide +kernel)
private theorem row28297 : Covered 28297 28298 :=
  one (certified_pair (j:=28297) (d:=297) p12812881337 p12812881931 (by decide +kernel))
private theorem p2549 : Nat.Prime 2549 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (13, 1)]) (.cons p2 (.cons p7 (.cons p13 .nil))) (by decide +kernel)
private theorem p5099 : Nat.Prime 5099 :=
  certified_prime (a:=2) (f:=[(2, 1), (2549, 1)]) (.cons p2 (.cons p2549 .nil)) (by decide +kernel)
private theorem p12813787001 : Nat.Prime 12813787001 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 3), (7, 1), (359, 1), (5099, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p359 (.cons p5099 .nil))))) (by decide +kernel)
private theorem p4817 : Nat.Prime 4817 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (43, 1)]) (.cons p2 (.cons p7 (.cons p43 .nil))) (by decide +kernel)
private theorem p472067 : Nat.Prime 472067 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (4817, 1)]) (.cons p2 (.cons p7 (.cons p4817 .nil))) (by decide +kernel)
private theorem p16994413 : Nat.Prime 16994413 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (472067, 1)]) (.cons p2 (.cons p3 (.cons p472067 .nil))) (by decide +kernel)
private theorem p12813787403 : Nat.Prime 12813787403 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (13, 1), (29, 1), (16994413, 1)]) (.cons p2 (.cons p13 (.cons p29 (.cons p16994413 .nil)))) (by decide +kernel)
private theorem row28298 : Covered 28298 28299 :=
  one (certified_pair (j:=28298) (d:=201) p12813787001 p12813787403 (by decide +kernel))
private theorem p659 : Nat.Prime 659 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (47, 1)]) (.cons p2 (.cons p7 (.cons p47 .nil))) (by decide +kernel)
private theorem p1523 : Nat.Prime 1523 :=
  certified_prime (a:=2) (f:=[(2, 1), (761, 1)]) (.cons p2 (.cons p761 .nil)) (by decide +kernel)
private theorem p12814692577 : Nat.Prime 12814692577 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 5), (3, 1), (7, 1), (19, 1), (659, 1), (1523, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p659 (.cons p1523 .nil)))))) (by decide +kernel)
private theorem p325081 : Nat.Prime 325081 :=
  certified_prime (a:=19) (f:=[(2, 3), (3, 3), (5, 1), (7, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p43 .nil))))) (by decide +kernel)
private theorem p2135782171 : Nat.Prime 2135782171 :=
  certified_prime (a:=15) (f:=[(2, 1), (3, 2), (5, 1), (73, 1), (325081, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p73 (.cons p325081 .nil))))) (by decide +kernel)
private theorem p12814693027 : Nat.Prime 12814693027 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (2135782171, 1)]) (.cons p2 (.cons p3 (.cons p2135782171 .nil))) (by decide +kernel)
private theorem row28299 : Covered 28299 28300 :=
  one (certified_pair (j:=28299) (d:=225) p12814692577 p12814693027 (by decide +kernel))
private theorem p2213 : Nat.Prime 2213 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (79, 1)]) (.cons p2 (.cons p7 (.cons p79 .nil))) (by decide +kernel)
private theorem p2711 : Nat.Prime 2711 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (271, 1)]) (.cons p2 (.cons p5 (.cons p271 .nil))) (by decide +kernel)
private theorem p16267 : Nat.Prime 16267 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (2711, 1)]) (.cons p2 (.cons p3 (.cons p2711 .nil))) (by decide +kernel)
private theorem p12815598077 : Nat.Prime 12815598077 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (89, 1), (2213, 1), (16267, 1)]) (.cons p2 (.cons p89 (.cons p2213 (.cons p16267 .nil)))) (by decide +kernel)
private theorem p3529 : Nat.Prime 3529 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 2), (7, 2)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p363151 : Nat.Prime 363151 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (5, 2), (269, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p269 .nil)))) (by decide +kernel)
private theorem p12815598791 : Nat.Prime 12815598791 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (3529, 1), (363151, 1)]) (.cons p2 (.cons p5 (.cons p3529 (.cons p363151 .nil)))) (by decide +kernel)
private theorem row28300 : Covered 28300 28301 :=
  one (certified_pair (j:=28300) (d:=357) p12815598077 p12815598791 (by decide +kernel))
private theorem p69654913 : Nat.Prime 69654913 :=
  certified_prime (a:=5) (f:=[(2, 7), (3, 1), (19, 1), (9547, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p9547 .nil)))) (by decide +kernel)
private theorem p12816503993 : Nat.Prime 12816503993 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (23, 1), (69654913, 1)]) (.cons p2 (.cons p23 (.cons p69654913 .nil))) (by decide +kernel)
private theorem p120910417 : Nat.Prime 120910417 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (11, 1), (31, 1), (83, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p31 (.cons p83 (.cons p89 .nil)))))) (by decide +kernel)
private theorem p12816504203 : Nat.Prime 12816504203 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (53, 1), (120910417, 1)]) (.cons p2 (.cons p53 (.cons p120910417 .nil))) (by decide +kernel)
private theorem row28301 : Covered 28301 28302 :=
  one (certified_pair (j:=28301) (d:=105) p12816503993 p12816504203 (by decide +kernel))
private theorem p7120783 : Nat.Prime 7120783 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (19, 1), (47, 1), (443, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p47 (.cons p443 .nil))))) (by decide +kernel)
private theorem p42724699 : Nat.Prime 42724699 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7120783, 1)]) (.cons p2 (.cons p3 (.cons p7120783 .nil))) (by decide +kernel)
private theorem p12817409701 : Nat.Prime 12817409701 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 2), (3, 1), (5, 2), (42724699, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p42724699 .nil)))) (by decide +kernel)
private theorem p319031 : Nat.Prime 319031 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (61, 1), (523, 1)]) (.cons p2 (.cons p5 (.cons p61 (.cons p523 .nil)))) (by decide +kernel)
private theorem p638063 : Nat.Prime 638063 :=
  certified_prime (a:=5) (f:=[(2, 1), (319031, 1)]) (.cons p2 (.cons p319031 .nil)) (by decide +kernel)
private theorem p39559907 : Nat.Prime 39559907 :=
  certified_prime (a:=2) (f:=[(2, 1), (31, 1), (638063, 1)]) (.cons p2 (.cons p31 (.cons p638063 .nil))) (by decide +kernel)
private theorem p712078327 : Nat.Prime 712078327 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (39559907, 1)]) (.cons p2 (.cons p3 (.cons p39559907 .nil))) (by decide +kernel)
private theorem p12817409887 : Nat.Prime 12817409887 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (712078327, 1)]) (.cons p2 (.cons p3 (.cons p712078327 .nil))) (by decide +kernel)
private theorem row28302 : Covered 28302 28303 :=
  one (certified_pair (j:=28302) (d:=93) p12817409701 p12817409887 (by decide +kernel))
private theorem p12818315381 : Nat.Prime 12818315381 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (13, 2), (23, 2), (67, 1), (107, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p23 (.cons p67 (.cons p107 .nil)))))) (by decide +kernel)
private theorem p640915783 : Nat.Prime 640915783 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (47, 1), (79, 1), (2213, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p47 (.cons p79 (.cons p2213 .nil)))))) (by decide +kernel)
private theorem p6409157831 : Nat.Prime 6409157831 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 1), (5, 1), (640915783, 1)]) (.cons p2 (.cons p5 (.cons p640915783 .nil))) (by decide +kernel)
private theorem p12818315663 : Nat.Prime 12818315663 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (6409157831, 1)]) (.cons p2 (.cons p6409157831 .nil)) (by decide +kernel)
private theorem row28303 : Covered 28303 28304 :=
  one (certified_pair (j:=28303) (d:=141) p12818315381 p12818315663 (by decide +kernel))
private theorem p28297 : Nat.Prime 28297 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (131, 1)]) (.cons p2 (.cons p3 (.cons p131 .nil))) (by decide +kernel)
private theorem p11205613 : Nat.Prime 11205613 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (11, 1), (28297, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p28297 .nil)))) (by decide +kernel)
private theorem p12819221273 : Nat.Prime 12819221273 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (11, 1), (13, 1), (11205613, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p11205613 .nil)))) (by decide +kernel)
private theorem p14153 : Nat.Prime 14153 :=
  certified_prime (a:=3) (f:=[(2, 3), (29, 1), (61, 1)]) (.cons p2 (.cons p29 (.cons p61 .nil))) (by decide +kernel)
private theorem p1281922129 : Nat.Prime 1281922129 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 2), (17, 1), (37, 1), (14153, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p37 (.cons p14153 .nil))))) (by decide +kernel)
private theorem p12819221291 : Nat.Prime 12819221291 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (1281922129, 1)]) (.cons p2 (.cons p5 (.cons p1281922129 .nil))) (by decide +kernel)
private theorem row28304 : Covered 28304 28305 :=
  one (certified_pair (j:=28304) (d:=9) p12819221273 p12819221291 (by decide +kernel))
private theorem p327211 : Nat.Prime 327211 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (839, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p839 .nil))))) (by decide +kernel)
private theorem p12820126981 : Nat.Prime 12820126981 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (653, 1), (327211, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p653 (.cons p327211 .nil))))) (by decide +kernel)
private theorem p9249731 : Nat.Prime 9249731 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (7, 2), (43, 1), (439, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p43 (.cons p439 .nil))))) (by decide +kernel)
private theorem p12820127167 : Nat.Prime 12820127167 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (3, 2), (7, 1), (11, 1), (9249731, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p9249731 .nil))))) (by decide +kernel)
private theorem row28305 : Covered 28305 28306 :=
  one (certified_pair (j:=28305) (d:=93) p12820126981 p12820127167 (by decide +kernel))
private theorem p12821032463 : Nat.Prime 12821032463 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 1), (23, 1), (71, 1), (449, 1), (1249, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p71 (.cons p449 (.cons p1249 .nil)))))) (by decide +kernel)
private theorem p45631 : Nat.Prime 45631 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 3), (5, 1), (13, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p12821033333 : Nat.Prime 12821033333 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (19, 1), (3697, 1), (45631, 1)]) (.cons p2 (.cons p19 (.cons p3697 (.cons p45631 .nil)))) (by decide +kernel)
private theorem row28306 : Covered 28306 28307 :=
  one (certified_pair (j:=28306) (d:=435) p12821032463 p12821033333 (by decide +kernel))
private theorem p1613 : Nat.Prime 1613 :=
  certified_prime (a:=3) (f:=[(2, 2), (13, 1), (31, 1)]) (.cons p2 (.cons p13 (.cons p31 .nil))) (by decide +kernel)
private theorem p7752079 : Nat.Prime 7752079 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (89, 1), (1613, 1)]) (.cons p2 (.cons p3 (.cons p89 (.cons p1613 .nil)))) (by decide +kernel)
private theorem p12821938667 : Nat.Prime 12821938667 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (827, 1), (7752079, 1)]) (.cons p2 (.cons p827 (.cons p7752079 .nil))) (by decide +kernel)
private theorem p320548471 : Nat.Prime 320548471 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (23, 1), (157, 1), (269, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p23 (.cons p157 (.cons p269 .nil))))))) (by decide +kernel)
private theorem p12821938841 : Nat.Prime 12821938841 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 1), (320548471, 1)]) (.cons p2 (.cons p5 (.cons p320548471 .nil))) (by decide +kernel)
private theorem row28307 : Covered 28307 28308 :=
  one (certified_pair (j:=28307) (d:=87) p12821938667 p12821938841 (by decide +kernel))
private theorem p2011 : Nat.Prime 2011 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p67 .nil)))) (by decide +kernel)
private theorem p768203 : Nat.Prime 768203 :=
  certified_prime (a:=2) (f:=[(2, 1), (191, 1), (2011, 1)]) (.cons p2 (.cons p191 (.cons p2011 .nil))) (by decide +kernel)
private theorem p12822844477 : Nat.Prime 12822844477 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 2), (3, 1), (13, 1), (107, 1), (768203, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p107 (.cons p768203 .nil))))) (by decide +kernel)
private theorem p79153363 : Nat.Prime 79153363 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 6), (233, 2)]) (.cons p2 (.cons p3 (.cons p233 .nil))) (by decide +kernel)
private theorem p12822844807 : Nat.Prime 12822844807 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (3, 4), (79153363, 1)]) (.cons p2 (.cons p3 (.cons p79153363 .nil))) (by decide +kernel)
private theorem row28308 : Covered 28308 28309 :=
  one (certified_pair (j:=28308) (d:=165) p12822844477 p12822844807 (by decide +kernel))
private theorem p20037109 : Nat.Prime 20037109 :=
  certified_prime (a:=19) (f:=[(2, 2), (3, 1), (7, 1), (13, 1), (59, 1), (311, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p59 (.cons p311 .nil)))))) (by decide +kernel)
private theorem p80148437 : Nat.Prime 80148437 :=
  certified_prime (a:=2) (f:=[(2, 2), (20037109, 1)]) (.cons p2 (.cons p20037109 .nil)) (by decide +kernel)
private theorem p6411874961 : Nat.Prime 6411874961 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (5, 1), (80148437, 1)]) (.cons p2 (.cons p5 (.cons p80148437 .nil))) (by decide +kernel)
private theorem p12823749923 : Nat.Prime 12823749923 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (6411874961, 1)]) (.cons p2 (.cons p6411874961 .nil)) (by decide +kernel)
private theorem p1787 : Nat.Prime 1787 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (47, 1)]) (.cons p2 (.cons p19 (.cons p47 .nil))) (by decide +kernel)
private theorem p53611 : Nat.Prime 53611 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (5, 1), (1787, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1787 .nil)))) (by decide +kernel)
private theorem p12823751201 : Nat.Prime 12823751201 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (5, 2), (13, 1), (23, 1), (53611, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p23 (.cons p53611 .nil))))) (by decide +kernel)
private theorem row28309 : Covered 28309 28310 :=
  one (certified_pair (j:=28309) (d:=639) p12823749923 p12823751201 (by decide +kernel))
private theorem p93871 : Nat.Prime 93871 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (7, 1), (149, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p149 .nil))))) (by decide +kernel)
private theorem p278796871 : Nat.Prime 278796871 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (5, 1), (11, 1), (93871, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p93871 .nil))))) (by decide +kernel)
private theorem p12824656067 : Nat.Prime 12824656067 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (23, 1), (278796871, 1)]) (.cons p2 (.cons p23 (.cons p278796871 .nil))) (by decide +kernel)
private theorem p10019263 : Nat.Prime 10019263 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (11, 1), (31, 1), (59, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p31 (.cons p59 (.cons p83 .nil)))))) (by decide +kernel)
private theorem p40077053 : Nat.Prime 40077053 :=
  certified_prime (a:=2) (f:=[(2, 2), (10019263, 1)]) (.cons p2 (.cons p10019263 .nil)) (by decide +kernel)
private theorem p12824656961 : Nat.Prime 12824656961 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 6), (5, 1), (40077053, 1)]) (.cons p2 (.cons p5 (.cons p40077053 .nil))) (by decide +kernel)
private theorem row28310 : Covered 28310 28311 :=
  one (certified_pair (j:=28310) (d:=447) p12824656067 p12824656961 (by decide +kernel))
private theorem p4729 : Nat.Prime 4729 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 1), (197, 1)]) (.cons p2 (.cons p3 (.cons p197 .nil))) (by decide +kernel)
private theorem p3679163 : Nat.Prime 3679163 :=
  certified_prime (a:=2) (f:=[(2, 1), (389, 1), (4729, 1)]) (.cons p2 (.cons p389 (.cons p4729 .nil))) (by decide +kernel)
private theorem p12825562219 : Nat.Prime 12825562219 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (83, 1), (3679163, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p83 (.cons p3679163 .nil))))) (by decide +kernel)
private theorem p5279 : Nat.Prime 5279 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (13, 1), (29, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p29 .nil)))) (by decide +kernel)
private theorem p12825562777 : Nat.Prime 12825562777 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 3), (3, 1), (13, 2), (599, 1), (5279, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p599 (.cons p5279 .nil))))) (by decide +kernel)
private theorem row28311 : Covered 28311 28312 :=
  one (certified_pair (j:=28311) (d:=279) p12825562219 p12825562777 (by decide +kernel))
private theorem p911 : Nat.Prime 911 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p502841 : Nat.Prime 502841 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (13, 1), (967, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p967 .nil)))) (by decide +kernel)
private theorem p12826468229 : Nat.Prime 12826468229 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (911, 1), (502841, 1)]) (.cons p2 (.cons p7 (.cons p911 (.cons p502841 .nil)))) (by decide +kernel)
private theorem p241117 : Nat.Prime 241117 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (71, 1), (283, 1)]) (.cons p2 (.cons p3 (.cons p71 (.cons p283 .nil)))) (by decide +kernel)
private theorem p1446703 : Nat.Prime 1446703 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (241117, 1)]) (.cons p2 (.cons p3 (.cons p241117 .nil))) (by decide +kernel)
private theorem p12826468799 : Nat.Prime 12826468799 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (11, 1), (13, 1), (31, 1), (1446703, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p31 (.cons p1446703 .nil))))) (by decide +kernel)
private theorem row28312 : Covered 28312 28313 :=
  one (certified_pair (j:=28312) (d:=285) p12826468229 p12826468799 (by decide +kernel))
private theorem p3686027 : Nat.Prime 3686027 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (227, 1), (353, 1)]) (.cons p2 (.cons p23 (.cons p227 (.cons p353 .nil)))) (by decide +kernel)
private theorem p22116163 : Nat.Prime 22116163 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (3686027, 1)]) (.cons p2 (.cons p3 (.cons p3686027 .nil))) (by decide +kernel)
private theorem p12827374541 : Nat.Prime 12827374541 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (29, 1), (22116163, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p22116163 .nil)))) (by decide +kernel)
private theorem p467 : Nat.Prime 467 :=
  certified_prime (a:=2) (f:=[(2, 1), (233, 1)]) (.cons p2 (.cons p233 .nil)) (by decide +kernel)
private theorem p2803 : Nat.Prime 2803 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (467, 1)]) (.cons p2 (.cons p3 (.cons p467 .nil))) (by decide +kernel)
private theorem p128939 : Nat.Prime 128939 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (2803, 1)]) (.cons p2 (.cons p23 (.cons p2803 .nil))) (by decide +kernel)
private theorem p1805147 : Nat.Prime 1805147 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (128939, 1)]) (.cons p2 (.cons p7 (.cons p128939 .nil))) (by decide +kernel)
private theorem p12827374583 : Nat.Prime 12827374583 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (11, 1), (17, 1), (19, 1), (1805147, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p19 (.cons p1805147 .nil))))) (by decide +kernel)
private theorem row28313 : Covered 28313 28314 :=
  one (certified_pair (j:=28313) (d:=21) p12827374541 p12827374583 (by decide +kernel))
private theorem p9437 : Nat.Prime 9437 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (337, 1)]) (.cons p2 (.cons p7 (.cons p337 .nil))) (by decide +kernel)
private theorem p53451169 : Nat.Prime 53451169 :=
  certified_prime (a:=13) (f:=[(2, 5), (3, 1), (59, 1), (9437, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p9437 .nil)))) (by decide +kernel)
private theorem p12828280561 : Nat.Prime 12828280561 :=
  certified_prime_with_fuel (fuel:=34) (a:=14) (f:=[(2, 4), (3, 1), (5, 1), (53451169, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p53451169 .nil)))) (by decide +kernel)
private theorem p21521 : Nat.Prime 21521 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (269, 1)]) (.cons p2 (.cons p5 (.cons p269 .nil))) (by decide +kernel)
private theorem p99347 : Nat.Prime 99347 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (3821, 1)]) (.cons p2 (.cons p13 (.cons p3821 .nil))) (by decide +kernel)
private theorem p12828280723 : Nat.Prime 12828280723 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (21521, 1), (99347, 1)]) (.cons p2 (.cons p3 (.cons p21521 (.cons p99347 .nil)))) (by decide +kernel)
private theorem row28314 : Covered 28314 28315 :=
  one (certified_pair (j:=28314) (d:=81) p12828280561 p12828280723 (by decide +kernel))
private theorem p21381977 : Nat.Prime 21381977 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (11, 1), (103, 1), (337, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p103 (.cons p337 .nil))))) (by decide +kernel)
private theorem p1282918621 : Nat.Prime 1282918621 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (21381977, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p21381977 .nil)))) (by decide +kernel)
private theorem p12829186211 : Nat.Prime 12829186211 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (1282918621, 1)]) (.cons p2 (.cons p5 (.cons p1282918621 .nil))) (by decide +kernel)
private theorem p12829187297 : Nat.Prime 12829187297 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 5), (19, 1), (23, 1), (173, 1), (5303, 1)]) (.cons p2 (.cons p19 (.cons p23 (.cons p173 (.cons p5303 .nil))))) (by decide +kernel)
private theorem row28315 : Covered 28315 28316 :=
  one (certified_pair (j:=28315) (d:=543) p12829186211 p12829187297 (by decide +kernel))
private theorem p4993 : Nat.Prime 4993 :=
  certified_prime (a:=5) (f:=[(2, 7), (3, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p11471 : Nat.Prime 11471 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (31, 1), (37, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p37 .nil)))) (by decide +kernel)
private theorem p22943 : Nat.Prime 22943 :=
  certified_prime (a:=5) (f:=[(2, 1), (11471, 1)]) (.cons p2 (.cons p11471 .nil)) (by decide +kernel)
private theorem p1603761587 : Nat.Prime 1603761587 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (4993, 1), (22943, 1)]) (.cons p2 (.cons p7 (.cons p4993 (.cons p22943 .nil)))) (by decide +kernel)
private theorem p12830092697 : Nat.Prime 12830092697 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (1603761587, 1)]) (.cons p2 (.cons p1603761587 .nil)) (by decide +kernel)
private theorem p1913 : Nat.Prime 1913 :=
  certified_prime (a:=3) (f:=[(2, 3), (239, 1)]) (.cons p2 (.cons p239 .nil)) (by decide +kernel)
private theorem p838349 : Nat.Prime 838349 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (79, 1), (379, 1)]) (.cons p2 (.cons p7 (.cons p79 (.cons p379 .nil)))) (by decide +kernel)
private theorem p6415046549 : Nat.Prime 6415046549 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1913, 1), (838349, 1)]) (.cons p2 (.cons p1913 (.cons p838349 .nil))) (by decide +kernel)
private theorem p12830093099 : Nat.Prime 12830093099 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (6415046549, 1)]) (.cons p2 (.cons p6415046549 .nil)) (by decide +kernel)
private theorem row28316 : Covered 28316 28317 :=
  one (certified_pair (j:=28316) (d:=201) p12830092697 p12830093099 (by decide +kernel))
private theorem p3469 : Nat.Prime 3469 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (17, 2)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p12830998441 : Nat.Prime 12830998441 :=
  certified_prime_with_fuel (fuel:=34) (a:=19) (f:=[(2, 3), (3, 1), (5, 1), (13, 1), (2371, 1), (3469, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p2371 (.cons p3469 .nil)))))) (by decide +kernel)
private theorem p124643 : Nat.Prime 124643 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (29, 1), (307, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p307 .nil)))) (by decide +kernel)
private theorem p12830999707 : Nat.Prime 12830999707 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (19, 1), (43, 1), (124643, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p43 (.cons p124643 .nil)))))) (by decide +kernel)
private theorem row28317 : Covered 28317 28318 :=
  one (certified_pair (j:=28317) (d:=633) p12830998441 p12830999707 (by decide +kernel))
private theorem p58369 : Nat.Prime 58369 :=
  certified_prime (a:=7) (f:=[(2, 10), (3, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p19 .nil))) (by decide +kernel)
private theorem p233477 : Nat.Prime 233477 :=
  certified_prime (a:=2) (f:=[(2, 2), (58369, 1)]) (.cons p2 (.cons p58369 .nil)) (by decide +kernel)
private theorem p1400863 : Nat.Prime 1400863 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (233477, 1)]) (.cons p2 (.cons p3 (.cons p233477 .nil))) (by decide +kernel)
private theorem p12831905081 : Nat.Prime 12831905081 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 1), (229, 1), (1400863, 1)]) (.cons p2 (.cons p5 (.cons p229 (.cons p1400863 .nil)))) (by decide +kernel)
private theorem p1439 : Nat.Prime 1439 :=
  certified_prime (a:=7) (f:=[(2, 1), (719, 1)]) (.cons p2 (.cons p719 .nil)) (by decide +kernel)
private theorem p17623 : Nat.Prime 17623 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (11, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p89 .nil)))) (by decide +kernel)
private theorem p12831905483 : Nat.Prime 12831905483 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (11, 1), (23, 1), (1439, 1), (17623, 1)]) (.cons p2 (.cons p11 (.cons p23 (.cons p1439 (.cons p17623 .nil))))) (by decide +kernel)
private theorem row28318 : Covered 28318 28319 :=
  one (certified_pair (j:=28318) (d:=201) p12831905081 p12831905483 (by decide +kernel))
private theorem p383069 : Nat.Prime 383069 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (13681, 1)]) (.cons p2 (.cons p7 (.cons p13681 .nil))) (by decide +kernel)
private theorem p12832811501 : Nat.Prime 12832811501 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 2), (5, 3), (67, 1), (383069, 1)]) (.cons p2 (.cons p5 (.cons p67 (.cons p383069 .nil)))) (by decide +kernel)
private theorem p1123 : Nat.Prime 1123 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 .nil)))) (by decide +kernel)
private theorem p4493 : Nat.Prime 4493 :=
  certified_prime (a:=2) (f:=[(2, 2), (1123, 1)]) (.cons p2 (.cons p1123 .nil)) (by decide +kernel)
private theorem p26959 : Nat.Prime 26959 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (4493, 1)]) (.cons p2 (.cons p3 (.cons p4493 .nil))) (by decide +kernel)
private theorem p3181163 : Nat.Prime 3181163 :=
  certified_prime (a:=2) (f:=[(2, 1), (59, 1), (26959, 1)]) (.cons p2 (.cons p59 (.cons p26959 .nil))) (by decide +kernel)
private theorem p12832811543 : Nat.Prime 12832811543 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (2017, 1), (3181163, 1)]) (.cons p2 (.cons p2017 (.cons p3181163 .nil))) (by decide +kernel)
private theorem row28319 : Covered 28319 28320 :=
  one (certified_pair (j:=28319) (d:=21) p12832811501 p12832811543 (by decide +kernel))
private theorem p2377 : Nat.Prime 2377 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p6337 : Nat.Prime 6337 :=
  certified_prime (a:=10) (f:=[(2, 6), (3, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p12833717749 : Nat.Prime 12833717749 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 2), (3, 1), (71, 1), (2377, 1), (6337, 1)]) (.cons p2 (.cons p3 (.cons p71 (.cons p2377 (.cons p6337 .nil))))) (by decide +kernel)
private theorem p821 : Nat.Prime 821 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (41, 1)]) (.cons p2 (.cons p5 (.cons p41 .nil))) (by decide +kernel)
private theorem p68998483 : Nat.Prime 68998483 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (23, 1), (29, 1), (821, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 (.cons p29 (.cons p821 .nil)))))) (by decide +kernel)
private theorem p12833717839 : Nat.Prime 12833717839 :=
  certified_prime_with_fuel (fuel:=34) (a:=12) (f:=[(2, 1), (3, 1), (31, 1), (68998483, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p68998483 .nil)))) (by decide +kernel)
private theorem row28320 : Covered 28320 28321 :=
  one (certified_pair (j:=28320) (d:=45) p12833717749 p12833717839 (by decide +kernel))
private theorem p907297 : Nat.Prime 907297 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (13, 1), (727, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p727 .nil)))) (by decide +kernel)
private theorem p12834623363 : Nat.Prime 12834623363 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (11, 1), (643, 1), (907297, 1)]) (.cons p2 (.cons p11 (.cons p643 (.cons p907297 .nil)))) (by decide +kernel)
private theorem p2387393 : Nat.Prime 2387393 :=
  certified_prime (a:=3) (f:=[(2, 6), (7, 1), (73, 2)]) (.cons p2 (.cons p7 (.cons p73 .nil))) (by decide +kernel)
private theorem p200541013 : Nat.Prime 200541013 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (2387393, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p2387393 .nil)))) (by decide +kernel)
private theorem p12834624833 : Nat.Prime 12834624833 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 6), (200541013, 1)]) (.cons p2 (.cons p200541013 .nil)) (by decide +kernel)
private theorem row28321 : Covered 28321 28322 :=
  one (certified_pair (j:=28321) (d:=735) p12834623363 p12834624833 (by decide +kernel))
private theorem p6720173 : Nat.Prime 6720173 :=
  certified_prime (a:=2) (f:=[(2, 2), (1229, 1), (1367, 1)]) (.cons p2 (.cons p1229 (.cons p1367 .nil))) (by decide +kernel)
private theorem p12835530431 : Nat.Prime 12835530431 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (5, 1), (191, 1), (6720173, 1)]) (.cons p2 (.cons p5 (.cons p191 (.cons p6720173 .nil)))) (by decide +kernel)
private theorem p12835530437 : Nat.Prime 12835530437 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (37, 2), (1531, 2)]) (.cons p2 (.cons p37 (.cons p1531 .nil))) (by decide +kernel)
private theorem row28322 : Covered 28322 28323 :=
  one (certified_pair (j:=28322) (d:=3) p12835530431 p12835530437 (by decide +kernel))
private theorem p11731 : Nat.Prime 11731 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (17, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p23 .nil))))) (by decide +kernel)
private theorem p12836435593 : Nat.Prime 12836435593 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (3, 1), (127, 1), (359, 1), (11731, 1)]) (.cons p2 (.cons p3 (.cons p127 (.cons p359 (.cons p11731 .nil))))) (by decide +kernel)
private theorem p17713 : Nat.Prime 17713 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 3), (41, 1)]) (.cons p2 (.cons p3 (.cons p41 .nil))) (by decide +kernel)
private theorem p70853 : Nat.Prime 70853 :=
  certified_prime (a:=2) (f:=[(2, 2), (17713, 1)]) (.cons p2 (.cons p17713 .nil)) (by decide +kernel)
private theorem p12836438011 : Nat.Prime 12836438011 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 3), (5, 1), (11, 1), (61, 1), (70853, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p61 (.cons p70853 .nil)))))) (by decide +kernel)
private theorem row28323 : Covered 28323 28324 :=
  one (certified_pair (j:=28323) (d:=1209) p12836435593 p12836438011 (by decide +kernel))
private theorem p397 : Nat.Prime 397 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p15881 : Nat.Prime 15881 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (397, 1)]) (.cons p2 (.cons p5 (.cons p397 .nil))) (by decide +kernel)
private theorem p12837342827 : Nat.Prime 12837342827 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (11, 1), (29, 1), (181, 1), (15881, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p29 (.cons p181 (.cons p15881 .nil)))))) (by decide +kernel)
private theorem p1877 : Nat.Prime 1877 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (67, 1)]) (.cons p2 (.cons p7 (.cons p67 .nil))) (by decide +kernel)
private theorem p12041 : Nat.Prime 12041 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (7, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p43 .nil)))) (by decide +kernel)
private theorem p12837343577 : Nat.Prime 12837343577 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (71, 1), (1877, 1), (12041, 1)]) (.cons p2 (.cons p71 (.cons p1877 (.cons p12041 .nil)))) (by decide +kernel)
private theorem row28324 : Covered 28324 28325 :=
  one (certified_pair (j:=28324) (d:=375) p12837342827 p12837343577 (by decide +kernel))
private theorem p6419124713 : Nat.Prime 6419124713 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (7, 1), (11, 1), (13, 1), (29, 1), (131, 1), (211, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p13 (.cons p29 (.cons p131 (.cons p211 .nil))))))) (by decide +kernel)
private theorem p12838249427 : Nat.Prime 12838249427 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (6419124713, 1)]) (.cons p2 (.cons p6419124713 .nil)) (by decide +kernel)
private theorem p649709 : Nat.Prime 649709 :=
  certified_prime (a:=2) (f:=[(2, 2), (59, 1), (2753, 1)]) (.cons p2 (.cons p59 (.cons p2753 .nil))) (by decide +kernel)
private theorem p12838249841 : Nat.Prime 12838249841 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (5, 1), (13, 1), (19, 1), (649709, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p19 (.cons p649709 .nil))))) (by decide +kernel)
private theorem row28325 : Covered 28325 28326 :=
  one (certified_pair (j:=28325) (d:=207) p12838249427 p12838249841 (by decide +kernel))
private theorem p6343 : Nat.Prime 6343 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p151 .nil)))) (by decide +kernel)
private theorem p25373 : Nat.Prime 25373 :=
  certified_prime (a:=2) (f:=[(2, 2), (6343, 1)]) (.cons p2 (.cons p6343 .nil)) (by decide +kernel)
private theorem p1065667 : Nat.Prime 1065667 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (25373, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p25373 .nil)))) (by decide +kernel)
private theorem p12839156017 : Nat.Prime 12839156017 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 4), (3, 1), (251, 1), (1065667, 1)]) (.cons p2 (.cons p3 (.cons p251 (.cons p1065667 .nil)))) (by decide +kernel)
private theorem p113647 : Nat.Prime 113647 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (13, 1), (31, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p31 (.cons p47 .nil))))) (by decide +kernel)
private theorem p12839156179 : Nat.Prime 12839156179 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (19, 1), (991, 1), (113647, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p991 (.cons p113647 .nil))))) (by decide +kernel)
private theorem row28326 : Covered 28326 28327 :=
  one (certified_pair (j:=28326) (d:=81) p12839156017 p12839156179 (by decide +kernel))
private theorem p12840061649 : Nat.Prime 12840061649 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (17, 1), (293, 1), (367, 1), (439, 1)]) (.cons p2 (.cons p17 (.cons p293 (.cons p367 (.cons p439 .nil))))) (by decide +kernel)
private theorem p9059 : Nat.Prime 9059 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (647, 1)]) (.cons p2 (.cons p7 (.cons p647 .nil))) (by decide +kernel)
private theorem p22861 : Nat.Prime 22861 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (127, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p127 .nil)))) (by decide +kernel)
private theorem p12840063539 : Nat.Prime 12840063539 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (31, 1), (9059, 1), (22861, 1)]) (.cons p2 (.cons p31 (.cons p9059 (.cons p22861 .nil)))) (by decide +kernel)
private theorem row28327 : Covered 28327 28328 :=
  one (certified_pair (j:=28327) (d:=945) p12840061649 p12840063539 (by decide +kernel))
private theorem p117833 : Nat.Prime 117833 :=
  certified_prime (a:=6) (f:=[(2, 3), (11, 1), (13, 1), (103, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p103 .nil)))) (by decide +kernel)
private theorem p131030297 : Nat.Prime 131030297 :=
  certified_prime (a:=3) (f:=[(2, 3), (139, 1), (117833, 1)]) (.cons p2 (.cons p139 (.cons p117833 .nil))) (by decide +kernel)
private theorem p12840969107 : Nat.Prime 12840969107 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 2), (131030297, 1)]) (.cons p2 (.cons p7 (.cons p131030297 .nil))) (by decide +kernel)
private theorem p2221 : Nat.Prime 2221 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 .nil)))) (by decide +kernel)
private theorem p361351 : Nat.Prime 361351 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 2), (11, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p73 .nil))))) (by decide +kernel)
private theorem p12840969137 : Nat.Prime 12840969137 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (2221, 1), (361351, 1)]) (.cons p2 (.cons p2221 (.cons p361351 .nil))) (by decide +kernel)
private theorem row28328 : Covered 28328 28329 :=
  one (certified_pair (j:=28328) (d:=15) p12840969107 p12840969137 (by decide +kernel))
private theorem p12301 : Nat.Prime 12301 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 2), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 .nil)))) (by decide +kernel)
private theorem p12841874971 : Nat.Prime 12841874971 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 1), (3, 1), (5, 1), (17, 1), (23, 1), (89, 1), (12301, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p23 (.cons p89 (.cons p12301 .nil))))))) (by decide +kernel)
private theorem p5309 : Nat.Prime 5309 :=
  certified_prime (a:=2) (f:=[(2, 2), (1327, 1)]) (.cons p2 (.cons p1327 .nil)) (by decide +kernel)
private theorem p100787 : Nat.Prime 100787 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (23, 1), (313, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p313 .nil)))) (by decide +kernel)
private theorem p12841876393 : Nat.Prime 12841876393 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 3), (3, 1), (5309, 1), (100787, 1)]) (.cons p2 (.cons p3 (.cons p5309 (.cons p100787 .nil)))) (by decide +kernel)
private theorem row28329 : Covered 28329 28330 :=
  one (certified_pair (j:=28329) (d:=711) p12841874971 p12841876393 (by decide +kernel))
private theorem p752977 : Nat.Prime 752977 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 4), (7, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p83 .nil)))) (by decide +kernel)
private theorem p3011909 : Nat.Prime 3011909 :=
  certified_prime (a:=2) (f:=[(2, 2), (752977, 1)]) (.cons p2 (.cons p752977 .nil)) (by decide +kernel)
private theorem p6023819 : Nat.Prime 6023819 :=
  certified_prime (a:=2) (f:=[(2, 1), (3011909, 1)]) (.cons p2 (.cons p3011909 .nil)) (by decide +kernel)
private theorem p12842782109 : Nat.Prime 12842782109 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 2), (13, 1), (41, 1), (6023819, 1)]) (.cons p2 (.cons p13 (.cons p41 (.cons p6023819 .nil)))) (by decide +kernel)
private theorem p5659 : Nat.Prime 5659 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p41 .nil)))) (by decide +kernel)
private theorem p192407 : Nat.Prime 192407 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (5659, 1)]) (.cons p2 (.cons p17 (.cons p5659 .nil))) (by decide +kernel)
private theorem p6421391219 : Nat.Prime 6421391219 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (11, 1), (37, 1), (41, 1), (192407, 1)]) (.cons p2 (.cons p11 (.cons p37 (.cons p41 (.cons p192407 .nil))))) (by decide +kernel)
private theorem p12842782439 : Nat.Prime 12842782439 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (6421391219, 1)]) (.cons p2 (.cons p6421391219 .nil)) (by decide +kernel)
private theorem row28330 : Covered 28330 28331 :=
  one (certified_pair (j:=28330) (d:=165) p12842782109 p12842782439 (by decide +kernel))
private theorem p709 : Nat.Prime 709 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p59 .nil))) (by decide +kernel)
private theorem p1084771 : Nat.Prime 1084771 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (17, 1), (709, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p709 .nil))))) (by decide +kernel)
private theorem p401365271 : Nat.Prime 401365271 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (37, 1), (1084771, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p1084771 .nil)))) (by decide +kernel)
private theorem p12843688673 : Nat.Prime 12843688673 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (401365271, 1)]) (.cons p2 (.cons p401365271 .nil)) (by decide +kernel)
private theorem p30726529 : Nat.Prime 30726529 :=
  certified_prime (a:=39) (f:=[(2, 7), (3, 1), (7, 2), (23, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 (.cons p71 .nil))))) (by decide +kernel)
private theorem p12843689123 : Nat.Prime 12843689123 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (11, 1), (19, 1), (30726529, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p30726529 .nil)))) (by decide +kernel)
private theorem row28331 : Covered 28331 28332 :=
  one (certified_pair (j:=28331) (d:=225) p12843688673 p12843689123 (by decide +kernel))
private theorem p3217 : Nat.Prime 3217 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p67 .nil))) (by decide +kernel)
private theorem p109379 : Nat.Prime 109379 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (3217, 1)]) (.cons p2 (.cons p17 (.cons p3217 .nil))) (by decide +kernel)
private theorem p12844594729 : Nat.Prime 12844594729 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 3), (3, 2), (7, 1), (233, 1), (109379, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p233 (.cons p109379 .nil))))) (by decide +kernel)
private theorem p25913 : Nat.Prime 25913 :=
  certified_prime (a:=3) (f:=[(2, 3), (41, 1), (79, 1)]) (.cons p2 (.cons p41 (.cons p79 .nil))) (by decide +kernel)
private theorem p51827 : Nat.Prime 51827 :=
  certified_prime (a:=2) (f:=[(2, 1), (25913, 1)]) (.cons p2 (.cons p25913 .nil)) (by decide +kernel)
private theorem p2140766063 : Nat.Prime 2140766063 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (1087, 1), (51827, 1)]) (.cons p2 (.cons p19 (.cons p1087 (.cons p51827 .nil)))) (by decide +kernel)
private theorem p12844596379 : Nat.Prime 12844596379 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (2140766063, 1)]) (.cons p2 (.cons p3 (.cons p2140766063 .nil))) (by decide +kernel)
private theorem row28332 : Covered 28332 28333 :=
  one (certified_pair (j:=28332) (d:=825) p12844594729 p12844596379 (by decide +kernel))
private theorem p2053 : Nat.Prime 2053 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (19, 1)]) (.cons p2 (.cons p3 (.cons p19 .nil))) (by decide +kernel)
private theorem p4111 : Nat.Prime 4111 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 1), (5, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p137 .nil)))) (by decide +kernel)
private theorem p12845501927 : Nat.Prime 12845501927 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (761, 1), (2053, 1), (4111, 1)]) (.cons p2 (.cons p761 (.cons p2053 (.cons p4111 .nil)))) (by decide +kernel)
private theorem p264289 : Nat.Prime 264289 :=
  certified_prime (a:=17) (f:=[(2, 5), (3, 1), (2753, 1)]) (.cons p2 (.cons p3 (.cons p2753 .nil))) (by decide +kernel)
private theorem p12845502557 : Nat.Prime 12845502557 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (29, 1), (419, 1), (264289, 1)]) (.cons p2 (.cons p29 (.cons p419 (.cons p264289 .nil)))) (by decide +kernel)
private theorem row28333 : Covered 28333 28334 :=
  one (certified_pair (j:=28333) (d:=315) p12845501927 p12845502557 (by decide +kernel))
private theorem p181549 : Nat.Prime 181549 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 3), (41, 2)]) (.cons p2 (.cons p3 (.cons p41 .nil))) (by decide +kernel)
private theorem p10529843 : Nat.Prime 10529843 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (181549, 1)]) (.cons p2 (.cons p29 (.cons p181549 .nil))) (by decide +kernel)
private theorem p12846408461 : Nat.Prime 12846408461 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (61, 1), (10529843, 1)]) (.cons p2 (.cons p5 (.cons p61 (.cons p10529843 .nil)))) (by decide +kernel)
private theorem p2381 : Nat.Prime 2381 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p8537 : Nat.Prime 8537 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (97, 1)]) (.cons p2 (.cons p11 (.cons p97 .nil))) (by decide +kernel)
private theorem p81306389 : Nat.Prime 81306389 :=
  certified_prime (a:=2) (f:=[(2, 2), (2381, 1), (8537, 1)]) (.cons p2 (.cons p2381 (.cons p8537 .nil))) (by decide +kernel)
private theorem p12846409463 : Nat.Prime 12846409463 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (79, 1), (81306389, 1)]) (.cons p2 (.cons p79 (.cons p81306389 .nil))) (by decide +kernel)
private theorem row28334 : Covered 28334 28335 :=
  one (certified_pair (j:=28334) (d:=501) p12846408461 p12846409463 (by decide +kernel))
private theorem p42961 : Nat.Prime 42961 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (5, 1), (179, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p179 .nil)))) (by decide +kernel)
private theorem p12847315207 : Nat.Prime 12847315207 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (3, 1), (11, 1), (23, 1), (197, 1), (42961, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p23 (.cons p197 (.cons p42961 .nil)))))) (by decide +kernel)
private theorem p305017 : Nat.Prime 305017 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (71, 1), (179, 1)]) (.cons p2 (.cons p3 (.cons p71 (.cons p179 .nil)))) (by decide +kernel)
private theorem p71373979 : Nat.Prime 71373979 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (13, 1), (305017, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p305017 .nil)))) (by decide +kernel)
private theorem p12847316221 : Nat.Prime 12847316221 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (71373979, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p71373979 .nil)))) (by decide +kernel)
private theorem row28335 : Covered 28335 28336 :=
  one (certified_pair (j:=28335) (d:=507) p12847315207 p12847316221 (by decide +kernel))
private theorem p23633 : Nat.Prime 23633 :=
  certified_prime (a:=5) (f:=[(2, 4), (7, 1), (211, 1)]) (.cons p2 (.cons p7 (.cons p211 .nil))) (by decide +kernel)
private theorem p67957 : Nat.Prime 67957 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (809, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p809 .nil)))) (by decide +kernel)
private theorem p12848222249 : Nat.Prime 12848222249 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (23633, 1), (67957, 1)]) (.cons p2 (.cons p23633 (.cons p67957 .nil))) (by decide +kernel)
private theorem p1231 : Nat.Prime 1231 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 .nil)))) (by decide +kernel)
private theorem p31063 : Nat.Prime 31063 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (31, 1), (167, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p167 .nil)))) (by decide +kernel)
private theorem p186379 : Nat.Prime 186379 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (31063, 1)]) (.cons p2 (.cons p3 (.cons p31063 .nil))) (by decide +kernel)
private theorem p6424111373 : Nat.Prime 6424111373 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (1231, 1), (186379, 1)]) (.cons p2 (.cons p7 (.cons p1231 (.cons p186379 .nil)))) (by decide +kernel)
private theorem p12848222747 : Nat.Prime 12848222747 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (6424111373, 1)]) (.cons p2 (.cons p6424111373 .nil)) (by decide +kernel)
private theorem row28336 : Covered 28336 28337 :=
  one (certified_pair (j:=28336) (d:=249) p12848222249 p12848222747 (by decide +kernel))
private theorem p2857 : Nat.Prime 2857 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p279328891 : Nat.Prime 279328891 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (2857, 1), (3259, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2857 (.cons p3259 .nil))))) (by decide +kernel)
private theorem p12849128987 : Nat.Prime 12849128987 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (23, 1), (279328891, 1)]) (.cons p2 (.cons p23 (.cons p279328891 .nil))) (by decide +kernel)
private theorem p28579 : Nat.Prime 28579 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (433, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p433 .nil)))) (by decide +kernel)
private theorem p1143161 : Nat.Prime 1143161 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (28579, 1)]) (.cons p2 (.cons p5 (.cons p28579 .nil))) (by decide +kernel)
private theorem p12849129641 : Nat.Prime 12849129641 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 1), (281, 1), (1143161, 1)]) (.cons p2 (.cons p5 (.cons p281 (.cons p1143161 .nil)))) (by decide +kernel)
private theorem row28337 : Covered 28337 28338 :=
  one (certified_pair (j:=28337) (d:=327) p12849128987 p12849129641 (by decide +kernel))
private theorem p278501 : Nat.Prime 278501 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 3), (557, 1)]) (.cons p2 (.cons p5 (.cons p557 .nil))) (by decide +kernel)
private theorem p12850036141 : Nat.Prime 12850036141 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (769, 1), (278501, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p769 (.cons p278501 .nil))))) (by decide +kernel)
private theorem p79321211 : Nat.Prime 79321211 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (2099, 1), (3779, 1)]) (.cons p2 (.cons p5 (.cons p2099 (.cons p3779 .nil)))) (by decide +kernel)
private theorem p12850036183 : Nat.Prime 12850036183 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 4), (79321211, 1)]) (.cons p2 (.cons p3 (.cons p79321211 .nil))) (by decide +kernel)
private theorem row28338 : Covered 28338 28339 :=
  one (certified_pair (j:=28338) (d:=21) p12850036141 p12850036183 (by decide +kernel))
private theorem p3491 : Nat.Prime 3491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (349, 1)]) (.cons p2 (.cons p5 (.cons p349 .nil))) (by decide +kernel)
private theorem p20947 : Nat.Prime 20947 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (3491, 1)]) (.cons p2 (.cons p3 (.cons p3491 .nil))) (by decide +kernel)
private theorem p306749 : Nat.Prime 306749 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (17, 1), (347, 1)]) (.cons p2 (.cons p13 (.cons p17 (.cons p347 .nil)))) (by decide +kernel)
private theorem p12850942607 : Nat.Prime 12850942607 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (20947, 1), (306749, 1)]) (.cons p2 (.cons p20947 (.cons p306749 .nil))) (by decide +kernel)
private theorem p6673 : Nat.Prime 6673 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p139 .nil))) (by decide +kernel)
private theorem p12850943477 : Nat.Prime 12850943477 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (109, 1), (631, 1), (6673, 1)]) (.cons p2 (.cons p7 (.cons p109 (.cons p631 (.cons p6673 .nil))))) (by decide +kernel)
private theorem row28339 : Covered 28339 28340 :=
  one (certified_pair (j:=28339) (d:=435) p12850942607 p12850943477 (by decide +kernel))
private theorem p6247 : Nat.Prime 6247 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (347, 1)]) (.cons p2 (.cons p3 (.cons p347 .nil))) (by decide +kernel)
private theorem p24989 : Nat.Prime 24989 :=
  certified_prime (a:=2) (f:=[(2, 2), (6247, 1)]) (.cons p2 (.cons p6247 .nil)) (by decide +kernel)
private theorem p1849187 : Nat.Prime 1849187 :=
  certified_prime (a:=2) (f:=[(2, 1), (37, 1), (24989, 1)]) (.cons p2 (.cons p37 (.cons p24989 .nil))) (by decide +kernel)
private theorem p12851849651 : Nat.Prime 12851849651 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 2), (139, 1), (1849187, 1)]) (.cons p2 (.cons p5 (.cons p139 (.cons p1849187 .nil)))) (by decide +kernel)
private theorem p69001 : Nat.Prime 69001 :=
  certified_prime (a:=19) (f:=[(2, 3), (3, 1), (5, 3), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 .nil)))) (by decide +kernel)
private theorem p12851850257 : Nat.Prime 12851850257 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (7, 1), (1663, 1), (69001, 1)]) (.cons p2 (.cons p7 (.cons p1663 (.cons p69001 .nil)))) (by decide +kernel)
private theorem row28340 : Covered 28340 28341 :=
  one (certified_pair (j:=28340) (d:=303) p12851849651 p12851850257 (by decide +kernel))
private theorem p12852756589 : Nat.Prime 12852756589 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 2), (3, 1), (7, 1), (41, 1), (43, 1), (59, 1), (1471, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p41 (.cons p43 (.cons p59 (.cons p1471 .nil))))))) (by decide +kernel)
private theorem p25603 : Nat.Prime 25603 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (17, 1), (251, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p251 .nil)))) (by decide +kernel)
private theorem p12852757207 : Nat.Prime 12852757207 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (167, 2), (25603, 1)]) (.cons p2 (.cons p3 (.cons p167 (.cons p25603 .nil)))) (by decide +kernel)
private theorem row28341 : Covered 28341 28342 :=
  one (certified_pair (j:=28341) (d:=309) p12852756589 p12852757207 (by decide +kernel))
private theorem p2179 : Nat.Prime 2179 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (11, 2)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p104593 : Nat.Prime 104593 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (2179, 1)]) (.cons p2 (.cons p3 (.cons p2179 .nil))) (by decide +kernel)
private theorem p627559 : Nat.Prime 627559 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (104593, 1)]) (.cons p2 (.cons p3 (.cons p104593 .nil))) (by decide +kernel)
private theorem p12853663439 : Nat.Prime 12853663439 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (7, 2), (11, 1), (19, 1), (627559, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p19 (.cons p627559 .nil))))) (by decide +kernel)
private theorem p1747 : Nat.Prime 1747 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (97, 1)]) (.cons p2 (.cons p3 (.cons p97 .nil))) (by decide +kernel)
private theorem p12853664309 : Nat.Prime 12853664309 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (523, 1), (1747, 1), (3517, 1)]) (.cons p2 (.cons p523 (.cons p1747 (.cons p3517 .nil)))) (by decide +kernel)
private theorem row28342 : Covered 28342 28343 :=
  one (certified_pair (j:=28342) (d:=435) p12853663439 p12853664309 (by decide +kernel))
private theorem p338278139 : Nat.Prime 338278139 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (17, 1), (31, 1), (163, 1), (179, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p31 (.cons p163 (.cons p179 .nil)))))) (by decide +kernel)
private theorem p12854569283 : Nat.Prime 12854569283 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (19, 1), (338278139, 1)]) (.cons p2 (.cons p19 (.cons p338278139 .nil))) (by decide +kernel)
private theorem p15391 : Nat.Prime 15391 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 4), (5, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p1385191 : Nat.Prime 1385191 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (15391, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p15391 .nil)))) (by decide +kernel)
private theorem p12854572481 : Nat.Prime 12854572481 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 6), (5, 1), (29, 1), (1385191, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p1385191 .nil)))) (by decide +kernel)
private theorem row28343 : Covered 28343 28344 :=
  one (certified_pair (j:=28343) (d:=1599) p12854569283 p12854572481 (by decide +kernel))
private theorem p36191 : Nat.Prime 36191 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (11, 1), (47, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p47 .nil))))) (by decide +kernel)
private theorem p31051879 : Nat.Prime 31051879 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (11, 1), (13, 1), (36191, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p36191 .nil))))) (by decide +kernel)
private theorem p12855477907 : Nat.Prime 12855477907 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (3, 2), (23, 1), (31051879, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p31051879 .nil)))) (by decide +kernel)
private theorem p2659 : Nat.Prime 2659 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (443, 1)]) (.cons p2 (.cons p3 (.cons p443 .nil))) (by decide +kernel)
private theorem p14389 : Nat.Prime 14389 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p109 .nil)))) (by decide +kernel)
private theorem p12855477937 : Nat.Prime 12855477937 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 4), (3, 1), (7, 1), (2659, 1), (14389, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p2659 (.cons p14389 .nil))))) (by decide +kernel)
private theorem row28344 : Covered 28344 28345 :=
  one (certified_pair (j:=28344) (d:=15) p12855477907 p12855477937 (by decide +kernel))
private theorem p5351 : Nat.Prime 5351 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 2), (107, 1)]) (.cons p2 (.cons p5 (.cons p107 .nil))) (by decide +kernel)
private theorem p267551 : Nat.Prime 267551 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 2), (5351, 1)]) (.cons p2 (.cons p5 (.cons p5351 .nil))) (by decide +kernel)
private theorem p535103 : Nat.Prime 535103 :=
  certified_prime (a:=5) (f:=[(2, 1), (267551, 1)]) (.cons p2 (.cons p267551 .nil)) (by decide +kernel)
private theorem p12856384679 : Nat.Prime 12856384679 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 1), (41, 1), (293, 1), (535103, 1)]) (.cons p2 (.cons p41 (.cons p293 (.cons p535103 .nil)))) (by decide +kernel)
private theorem p3671 : Nat.Prime 3671 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (367, 1)]) (.cons p2 (.cons p5 (.cons p367 .nil))) (by decide +kernel)
private theorem p67349 : Nat.Prime 67349 :=
  certified_prime (a:=2) (f:=[(2, 2), (113, 1), (149, 1)]) (.cons p2 (.cons p113 (.cons p149 .nil))) (by decide +kernel)
private theorem p12856385309 : Nat.Prime 12856385309 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (13, 1), (3671, 1), (67349, 1)]) (.cons p2 (.cons p13 (.cons p3671 (.cons p67349 .nil)))) (by decide +kernel)
private theorem row28345 : Covered 28345 28346 :=
  one (certified_pair (j:=28345) (d:=315) p12856384679 p12856385309 (by decide +kernel))
private theorem p36241 : Nat.Prime 36241 :=
  certified_prime (a:=19) (f:=[(2, 4), (3, 1), (5, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p151 .nil)))) (by decide +kernel)
private theorem p12857292053 : Nat.Prime 12857292053 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (11, 2), (733, 1), (36241, 1)]) (.cons p2 (.cons p11 (.cons p733 (.cons p36241 .nil)))) (by decide +kernel)
private theorem p774629 : Nat.Prime 774629 :=
  certified_prime (a:=2) (f:=[(2, 2), (31, 1), (6247, 1)]) (.cons p2 (.cons p31 (.cons p6247 .nil))) (by decide +kernel)
private theorem p12857292143 : Nat.Prime 12857292143 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (43, 1), (193, 1), (774629, 1)]) (.cons p2 (.cons p43 (.cons p193 (.cons p774629 .nil)))) (by decide +kernel)
private theorem row28346 : Covered 28346 28347 :=
  one (certified_pair (j:=28346) (d:=45) p12857292053 p12857292143 (by decide +kernel))
private theorem p1116163 : Nat.Prime 1116163 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (59, 1), (1051, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p1051 .nil)))) (by decide +kernel)
private theorem p13393957 : Nat.Prime 13393957 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (1116163, 1)]) (.cons p2 (.cons p3 (.cons p1116163 .nil))) (by decide +kernel)
private theorem p53575829 : Nat.Prime 53575829 :=
  certified_prime (a:=2) (f:=[(2, 2), (13393957, 1)]) (.cons p2 (.cons p13393957 .nil)) (by decide +kernel)
private theorem p12858198961 : Nat.Prime 12858198961 :=
  certified_prime_with_fuel (fuel:=34) (a:=14) (f:=[(2, 4), (3, 1), (5, 1), (53575829, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p53575829 .nil)))) (by decide +kernel)
private theorem p9649 : Nat.Prime 9649 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 2), (67, 1)]) (.cons p2 (.cons p3 (.cons p67 .nil))) (by decide +kernel)
private theorem p12858199507 : Nat.Prime 12858199507 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 2), (101, 1), (733, 1), (9649, 1)]) (.cons p2 (.cons p3 (.cons p101 (.cons p733 (.cons p9649 .nil))))) (by decide +kernel)
private theorem row28347 : Covered 28347 28348 :=
  one (certified_pair (j:=28347) (d:=273) p12858198961 p12858199507 (by decide +kernel))
private theorem p1193 : Nat.Prime 1193 :=
  certified_prime (a:=3) (f:=[(2, 3), (149, 1)]) (.cons p2 (.cons p149 .nil)) (by decide +kernel)
private theorem p138389 : Nat.Prime 138389 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (1193, 1)]) (.cons p2 (.cons p29 (.cons p1193 .nil))) (by decide +kernel)
private theorem p55909157 : Nat.Prime 55909157 :=
  certified_prime (a:=2) (f:=[(2, 2), (101, 1), (138389, 1)]) (.cons p2 (.cons p101 (.cons p138389 .nil))) (by decide +kernel)
private theorem p12859106111 : Nat.Prime 12859106111 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (5, 1), (23, 1), (55909157, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p55909157 .nil)))) (by decide +kernel)
private theorem p3214776673 : Nat.Prime 3214776673 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 2), (29, 1), (37, 1), (101, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p37 (.cons p101 (.cons p103 .nil)))))) (by decide +kernel)
private theorem p12859106693 : Nat.Prime 12859106693 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3214776673, 1)]) (.cons p2 (.cons p3214776673 .nil)) (by decide +kernel)
private theorem row28348 : Covered 28348 28349 :=
  one (certified_pair (j:=28348) (d:=291) p12859106111 p12859106693 (by decide +kernel))
private theorem p9803 : Nat.Prime 9803 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 2), (29, 1)]) (.cons p2 (.cons p13 (.cons p29 .nil))) (by decide +kernel)
private theorem p352909 : Nat.Prime 352909 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (9803, 1)]) (.cons p2 (.cons p3 (.cons p9803 .nil))) (by decide +kernel)
private theorem p1411637 : Nat.Prime 1411637 :=
  certified_prime (a:=2) (f:=[(2, 2), (352909, 1)]) (.cons p2 (.cons p352909 .nil)) (by decide +kernel)
private theorem p12860013071 : Nat.Prime 12860013071 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (5, 1), (911, 1), (1411637, 1)]) (.cons p2 (.cons p5 (.cons p911 (.cons p1411637 .nil)))) (by decide +kernel)
private theorem p78203 : Nat.Prime 78203 :=
  certified_prime (a:=2) (f:=[(2, 1), (61, 1), (641, 1)]) (.cons p2 (.cons p61 (.cons p641 .nil))) (by decide +kernel)
private theorem p12860014133 : Nat.Prime 12860014133 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 2), (839, 1), (78203, 1)]) (.cons p2 (.cons p7 (.cons p839 (.cons p78203 .nil)))) (by decide +kernel)
private theorem row28349 : Covered 28349 28350 :=
  one (certified_pair (j:=28349) (d:=531) p12860013071 p12860014133 (by decide +kernel))
private theorem p4703 : Nat.Prime 4703 :=
  certified_prime (a:=5) (f:=[(2, 1), (2351, 1)]) (.cons p2 (.cons p2351 .nil)) (by decide +kernel)
private theorem p56437 : Nat.Prime 56437 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (4703, 1)]) (.cons p2 (.cons p3 (.cons p4703 .nil))) (by decide +kernel)
private theorem p225749 : Nat.Prime 225749 :=
  certified_prime (a:=2) (f:=[(2, 2), (56437, 1)]) (.cons p2 (.cons p56437 .nil)) (by decide +kernel)
private theorem p12860920531 : Nat.Prime 12860920531 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 3), (5, 1), (211, 1), (225749, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p211 (.cons p225749 .nil))))) (by decide +kernel)
private theorem p371617 : Nat.Prime 371617 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (7, 2), (79, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p79 .nil)))) (by decide +kernel)
private theorem p12860921137 : Nat.Prime 12860921137 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 4), (3, 1), (7, 1), (103, 1), (371617, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p103 (.cons p371617 .nil))))) (by decide +kernel)
private theorem row28350 : Covered 28350 28351 :=
  one (certified_pair (j:=28350) (d:=303) p12860920531 p12860921137 (by decide +kernel))
private theorem p803864251 : Nat.Prime 803864251 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (5, 3), (7, 1), (53, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p53 (.cons p107 .nil)))))) (by decide +kernel)
private theorem p12861828017 : Nat.Prime 12861828017 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (803864251, 1)]) (.cons p2 (.cons p803864251 .nil)) (by decide +kernel)
private theorem p6221 : Nat.Prime 6221 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (311, 1)]) (.cons p2 (.cons p5 (.cons p311 .nil))) (by decide +kernel)
private theorem p74653 : Nat.Prime 74653 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (6221, 1)]) (.cons p2 (.cons p3 (.cons p6221 .nil))) (by decide +kernel)
private theorem p1194449 : Nat.Prime 1194449 :=
  certified_prime (a:=3) (f:=[(2, 4), (74653, 1)]) (.cons p2 (.cons p74653 .nil)) (by decide +kernel)
private theorem p9555593 : Nat.Prime 9555593 :=
  certified_prime (a:=3) (f:=[(2, 3), (1194449, 1)]) (.cons p2 (.cons p1194449 .nil)) (by decide +kernel)
private theorem p12861828179 : Nat.Prime 12861828179 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (673, 1), (9555593, 1)]) (.cons p2 (.cons p673 (.cons p9555593 .nil))) (by decide +kernel)
private theorem row28351 : Covered 28351 28352 :=
  one (certified_pair (j:=28351) (d:=81) p12861828017 p12861828179 (by decide +kernel))
private theorem p1410697 : Nat.Prime 1410697 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 4), (7, 1), (311, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p311 .nil)))) (by decide +kernel)
private theorem p12862735247 : Nat.Prime 12862735247 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (47, 1), (97, 1), (1410697, 1)]) (.cons p2 (.cons p47 (.cons p97 (.cons p1410697 .nil)))) (by decide +kernel)
private theorem p1601 : Nat.Prime 1601 :=
  certified_prime (a:=3) (f:=[(2, 6), (5, 2)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p3203 : Nat.Prime 3203 :=
  certified_prime (a:=2) (f:=[(2, 1), (1601, 1)]) (.cons p2 (.cons p1601 .nil)) (by decide +kernel)
private theorem p643136777 : Nat.Prime 643136777 :=
  certified_prime (a:=3) (f:=[(2, 3), (19, 1), (1321, 1), (3203, 1)]) (.cons p2 (.cons p19 (.cons p1321 (.cons p3203 .nil)))) (by decide +kernel)
private theorem p12862735541 : Nat.Prime 12862735541 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 2), (5, 1), (643136777, 1)]) (.cons p2 (.cons p5 (.cons p643136777 .nil))) (by decide +kernel)
private theorem row28352 : Covered 28352 28353 :=
  one (certified_pair (j:=28352) (d:=147) p12862735247 p12862735541 (by decide +kernel))
private theorem p1258181 : Nat.Prime 1258181 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (7, 1), (11, 1), (19, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p19 (.cons p43 .nil)))))) (by decide +kernel)
private theorem p1071970213 : Nat.Prime 1071970213 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (71, 1), (1258181, 1)]) (.cons p2 (.cons p3 (.cons p71 (.cons p1258181 .nil)))) (by decide +kernel)
private theorem p12863642557 : Nat.Prime 12863642557 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (1071970213, 1)]) (.cons p2 (.cons p3 (.cons p1071970213 .nil))) (by decide +kernel)
private theorem p26468401 : Nat.Prime 26468401 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 1), (5, 2), (7, 1), (23, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p23 (.cons p137 .nil)))))) (by decide +kernel)
private theorem p12863642887 : Nat.Prime 12863642887 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 5), (26468401, 1)]) (.cons p2 (.cons p3 (.cons p26468401 .nil))) (by decide +kernel)
private theorem row28353 : Covered 28353 28354 :=
  one (certified_pair (j:=28353) (d:=165) p12863642557 p12863642887 (by decide +kernel))
private theorem p480379 : Nat.Prime 480379 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 1), (59, 2)]) (.cons p2 (.cons p3 (.cons p23 (.cons p59 .nil)))) (by decide +kernel)
private theorem p62449271 : Nat.Prime 62449271 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (13, 1), (480379, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p480379 .nil)))) (by decide +kernel)
private theorem p12864549827 : Nat.Prime 12864549827 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (103, 1), (62449271, 1)]) (.cons p2 (.cons p103 (.cons p62449271 .nil))) (by decide +kernel)
private theorem p4229 : Nat.Prime 4229 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (151, 1)]) (.cons p2 (.cons p7 (.cons p151 .nil))) (by decide +kernel)
private theorem p12864550337 : Nat.Prime 12864550337 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 6), (11, 1), (29, 1), (149, 1), (4229, 1)]) (.cons p2 (.cons p11 (.cons p29 (.cons p149 (.cons p4229 .nil))))) (by decide +kernel)
private theorem row28354 : Covered 28354 28355 :=
  one (certified_pair (j:=28354) (d:=255) p12864549827 p12864550337 (by decide +kernel))
private theorem p373 : Nat.Prime 373 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p21090913 : Nat.Prime 21090913 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (19, 1), (31, 1), (373, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p31 (.cons p373 .nil))))) (by decide +kernel)
private theorem p12865456931 : Nat.Prime 12865456931 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (61, 1), (21090913, 1)]) (.cons p2 (.cons p5 (.cons p61 (.cons p21090913 .nil)))) (by decide +kernel)
private theorem p1637 : Nat.Prime 1637 :=
  certified_prime (a:=2) (f:=[(2, 2), (409, 1)]) (.cons p2 (.cons p409 .nil)) (by decide +kernel)
private theorem p14447 : Nat.Prime 14447 :=
  certified_prime (a:=5) (f:=[(2, 1), (31, 1), (233, 1)]) (.cons p2 (.cons p31 (.cons p233 .nil))) (by decide +kernel)
private theorem p12865458017 : Nat.Prime 12865458017 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (17, 1), (1637, 1), (14447, 1)]) (.cons p2 (.cons p17 (.cons p1637 (.cons p14447 .nil)))) (by decide +kernel)
private theorem row28355 : Covered 28355 28356 :=
  one (certified_pair (j:=28355) (d:=543) p12865456931 p12865458017 (by decide +kernel))
private theorem p6791 : Nat.Prime 6791 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (97, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p97 .nil)))) (by decide +kernel)
private theorem p164953391 : Nat.Prime 164953391 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (347, 1), (6791, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p347 (.cons p6791 .nil))))) (by decide +kernel)
private theorem p12866364499 : Nat.Prime 12866364499 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (3, 1), (13, 1), (164953391, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p164953391 .nil)))) (by decide +kernel)
private theorem p9927751 : Nat.Prime 9927751 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 3), (7, 1), (31, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p31 (.cons p61 .nil)))))) (by decide +kernel)
private theorem p12866365297 : Nat.Prime 12866365297 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 4), (3, 4), (9927751, 1)]) (.cons p2 (.cons p3 (.cons p9927751 .nil))) (by decide +kernel)
private theorem row28356 : Covered 28356 28357 :=
  one (certified_pair (j:=28356) (d:=399) p12866364499 p12866365297 (by decide +kernel))
private theorem p64901 : Nat.Prime 64901 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (11, 1), (59, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p59 .nil)))) (by decide +kernel)
private theorem p12867272261 : Nat.Prime 12867272261 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (23, 1), (431, 1), (64901, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p431 (.cons p64901 .nil))))) (by decide +kernel)
private theorem p7333 : Nat.Prime 7333 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (13, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p47 .nil)))) (by decide +kernel)
private theorem p29333 : Nat.Prime 29333 :=
  certified_prime (a:=2) (f:=[(2, 2), (7333, 1)]) (.cons p2 (.cons p7333 .nil)) (by decide +kernel)
private theorem p31333 : Nat.Prime 31333 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (373, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p373 .nil)))) (by decide +kernel)
private theorem p12867272447 : Nat.Prime 12867272447 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 1), (29333, 1), (31333, 1)]) (.cons p2 (.cons p7 (.cons p29333 (.cons p31333 .nil)))) (by decide +kernel)
private theorem row28357 : Covered 28357 28358 :=
  one (certified_pair (j:=28357) (d:=93) p12867272261 p12867272447 (by decide +kernel))
private theorem p10733 : Nat.Prime 10733 :=
  certified_prime (a:=2) (f:=[(2, 2), (2683, 1)]) (.cons p2 (.cons p2683 .nil)) (by decide +kernel)
private theorem p21467 : Nat.Prime 21467 :=
  certified_prime (a:=2) (f:=[(2, 1), (10733, 1)]) (.cons p2 (.cons p10733 .nil)) (by decide +kernel)
private theorem p12665531 : Nat.Prime 12665531 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (59, 1), (21467, 1)]) (.cons p2 (.cons p5 (.cons p59 (.cons p21467 .nil)))) (by decide +kernel)
private theorem p12868179497 : Nat.Prime 12868179497 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (127, 1), (12665531, 1)]) (.cons p2 (.cons p127 (.cons p12665531 .nil))) (by decide +kernel)
private theorem p7446863 : Nat.Prime 7446863 :=
  certified_prime (a:=5) (f:=[(2, 1), (59, 1), (223, 1), (283, 1)]) (.cons p2 (.cons p59 (.cons p223 (.cons p283 .nil)))) (by decide +kernel)
private theorem p14893727 : Nat.Prime 14893727 :=
  certified_prime (a:=5) (f:=[(2, 1), (7446863, 1)]) (.cons p2 (.cons p7446863 .nil)) (by decide +kernel)
private theorem p268087087 : Nat.Prime 268087087 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (14893727, 1)]) (.cons p2 (.cons p3 (.cons p14893727 .nil))) (by decide +kernel)
private theorem p1608522523 : Nat.Prime 1608522523 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (268087087, 1)]) (.cons p2 (.cons p3 (.cons p268087087 .nil))) (by decide +kernel)
private theorem p6434090093 : Nat.Prime 6434090093 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1608522523, 1)]) (.cons p2 (.cons p1608522523 .nil)) (by decide +kernel)
private theorem p12868180187 : Nat.Prime 12868180187 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (6434090093, 1)]) (.cons p2 (.cons p6434090093 .nil)) (by decide +kernel)
private theorem row28358 : Covered 28358 28359 :=
  one (certified_pair (j:=28358) (d:=345) p12868179497 p12868180187 (by decide +kernel))
private theorem p107242393 : Nat.Prime 107242393 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (17, 1), (31, 1), (61, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p31 (.cons p61 (.cons p139 .nil)))))) (by decide +kernel)
private theorem p1072423931 : Nat.Prime 1072423931 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (107242393, 1)]) (.cons p2 (.cons p5 (.cons p107242393 .nil))) (by decide +kernel)
private theorem p12869087173 : Nat.Prime 12869087173 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 2), (3, 1), (1072423931, 1)]) (.cons p2 (.cons p3 (.cons p1072423931 .nil))) (by decide +kernel)
private theorem p458791 : Nat.Prime 458791 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (41, 1), (373, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 (.cons p373 .nil))))) (by decide +kernel)
private theorem p12869087551 : Nat.Prime 12869087551 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (3, 1), (5, 2), (11, 1), (17, 1), (458791, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p17 (.cons p458791 .nil)))))) (by decide +kernel)
private theorem row28359 : Covered 28359 28360 :=
  one (certified_pair (j:=28359) (d:=189) p12869087173 p12869087551 (by decide +kernel))
private theorem p717551 : Nat.Prime 717551 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (113, 1), (127, 1)]) (.cons p2 (.cons p5 (.cons p113 (.cons p127 .nil)))) (by decide +kernel)
private theorem p12869994737 : Nat.Prime 12869994737 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (19, 1), (59, 1), (717551, 1)]) (.cons p2 (.cons p19 (.cons p59 (.cons p717551 .nil)))) (by decide +kernel)
private theorem p159223 : Nat.Prime 159223 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (17, 1), (223, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p223 .nil))))) (by decide +kernel)
private theorem p12869995091 : Nat.Prime 12869995091 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (59, 1), (137, 1), (159223, 1)]) (.cons p2 (.cons p5 (.cons p59 (.cons p137 (.cons p159223 .nil))))) (by decide +kernel)
private theorem row28360 : Covered 28360 28361 :=
  one (certified_pair (j:=28360) (d:=177) p12869994737 p12869995091 (by decide +kernel))
private theorem p10181 : Nat.Prime 10181 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (509, 1)]) (.cons p2 (.cons p5 (.cons p509 .nil))) (by decide +kernel)
private theorem p12870901649 : Nat.Prime 12870901649 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 4), (11, 2), (653, 1), (10181, 1)]) (.cons p2 (.cons p11 (.cons p653 (.cons p10181 .nil)))) (by decide +kernel)
private theorem p365983 : Nat.Prime 365983 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (181, 1), (337, 1)]) (.cons p2 (.cons p3 (.cons p181 (.cons p337 .nil)))) (by decide +kernel)
private theorem p1463933 : Nat.Prime 1463933 :=
  certified_prime (a:=2) (f:=[(2, 2), (365983, 1)]) (.cons p2 (.cons p365983 .nil)) (by decide +kernel)
private theorem p2927867 : Nat.Prime 2927867 :=
  certified_prime (a:=2) (f:=[(2, 1), (1463933, 1)]) (.cons p2 (.cons p1463933 .nil)) (by decide +kernel)
private theorem p919350239 : Nat.Prime 919350239 :=
  certified_prime (a:=11) (f:=[(2, 1), (157, 1), (2927867, 1)]) (.cons p2 (.cons p157 (.cons p2927867 .nil))) (by decide +kernel)
private theorem p12870903347 : Nat.Prime 12870903347 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (919350239, 1)]) (.cons p2 (.cons p7 (.cons p919350239 .nil))) (by decide +kernel)
private theorem row28361 : Covered 28361 28362 :=
  one (certified_pair (j:=28361) (d:=849) p12870901649 p12870903347 (by decide +kernel))
private theorem p6067 : Nat.Prime 6067 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (337, 1)]) (.cons p2 (.cons p3 (.cons p337 .nil))) (by decide +kernel)
private theorem p206279 : Nat.Prime 206279 :=
  certified_prime (a:=13) (f:=[(2, 1), (17, 1), (6067, 1)]) (.cons p2 (.cons p17 (.cons p6067 .nil))) (by decide +kernel)
private theorem p53632541 : Nat.Prime 53632541 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (13, 1), (206279, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p206279 .nil)))) (by decide +kernel)
private theorem p107265083 : Nat.Prime 107265083 :=
  certified_prime (a:=2) (f:=[(2, 1), (53632541, 1)]) (.cons p2 (.cons p53632541 .nil)) (by decide +kernel)
private theorem p12871809961 : Nat.Prime 12871809961 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (107265083, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p107265083 .nil)))) (by decide +kernel)
private theorem p97883 : Nat.Prime 97883 :=
  certified_prime (a:=2) (f:=[(2, 1), (109, 1), (449, 1)]) (.cons p2 (.cons p109 (.cons p449 .nil))) (by decide +kernel)
private theorem p12871810267 : Nat.Prime 12871810267 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (31, 1), (101, 1), (97883, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 (.cons p101 (.cons p97883 .nil)))))) (by decide +kernel)
private theorem row28362 : Covered 28362 28363 :=
  one (certified_pair (j:=28362) (d:=153) p12871809961 p12871810267 (by decide +kernel))
private theorem p5449 : Nat.Prime 5449 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (227, 1)]) (.cons p2 (.cons p3 (.cons p227 .nil))) (by decide +kernel)
private theorem p160908971 : Nat.Prime 160908971 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (2953, 1), (5449, 1)]) (.cons p2 (.cons p5 (.cons p2953 (.cons p5449 .nil)))) (by decide +kernel)
private theorem p12872717681 : Nat.Prime 12872717681 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (5, 1), (160908971, 1)]) (.cons p2 (.cons p5 (.cons p160908971 .nil))) (by decide +kernel)
private theorem p46153 : Nat.Prime 46153 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (641, 1)]) (.cons p2 (.cons p3 (.cons p641 .nil))) (by decide +kernel)
private theorem p139457 : Nat.Prime 139457 :=
  certified_prime (a:=3) (f:=[(2, 6), (2179, 1)]) (.cons p2 (.cons p2179 .nil)) (by decide +kernel)
private theorem p12872717843 : Nat.Prime 12872717843 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (46153, 1), (139457, 1)]) (.cons p2 (.cons p46153 (.cons p139457 .nil))) (by decide +kernel)
private theorem row28363 : Covered 28363 28364 :=
  one (certified_pair (j:=28363) (d:=81) p12872717681 p12872717843 (by decide +kernel))
private theorem p3797 : Nat.Prime 3797 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (73, 1)]) (.cons p2 (.cons p13 (.cons p73 .nil))) (by decide +kernel)
private theorem p22783 : Nat.Prime 22783 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (3797, 1)]) (.cons p2 (.cons p3 (.cons p3797 .nil))) (by decide +kernel)
private theorem p40361 : Nat.Prime 40361 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (1009, 1)]) (.cons p2 (.cons p5 (.cons p1009 .nil))) (by decide +kernel)
private theorem p12873625283 : Nat.Prime 12873625283 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (22783, 1), (40361, 1)]) (.cons p2 (.cons p7 (.cons p22783 (.cons p40361 .nil)))) (by decide +kernel)
private theorem p12873625601 : Nat.Prime 12873625601 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 12), (5, 2), (11, 2), (1039, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p1039 .nil)))) (by decide +kernel)
private theorem row28364 : Covered 28364 28365 :=
  one (certified_pair (j:=28364) (d:=159) p12873625283 p12873625601 (by decide +kernel))
private theorem p94009 : Nat.Prime 94009 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (3917, 1)]) (.cons p2 (.cons p3 (.cons p3917 .nil))) (by decide +kernel)
private theorem p12874532551 : Nat.Prime 12874532551 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (3, 1), (5, 2), (11, 1), (83, 1), (94009, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p83 (.cons p94009 .nil)))))) (by decide +kernel)
private theorem p3209 : Nat.Prime 3209 :=
  certified_prime (a:=3) (f:=[(2, 3), (401, 1)]) (.cons p2 (.cons p401 .nil)) (by decide +kernel)
private theorem p153268259 : Nat.Prime 153268259 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (13, 1), (167, 1), (3209, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p167 (.cons p3209 .nil))))) (by decide +kernel)
private theorem p12874533757 : Nat.Prime 12874533757 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (153268259, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p153268259 .nil)))) (by decide +kernel)
private theorem row28365 : Covered 28365 28366 :=
  one (certified_pair (j:=28365) (d:=603) p12874532551 p12874533757 (by decide +kernel))
private theorem p757 : Nat.Prime 757 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p12113 : Nat.Prime 12113 :=
  certified_prime (a:=3) (f:=[(2, 4), (757, 1)]) (.cons p2 (.cons p757 .nil)) (by decide +kernel)
private theorem p12875440673 : Nat.Prime 12875440673 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (59, 1), (563, 1), (12113, 1)]) (.cons p2 (.cons p59 (.cons p563 (.cons p12113 .nil)))) (by decide +kernel)
private theorem p20399 : Nat.Prime 20399 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (31, 1), (47, 1)]) (.cons p2 (.cons p7 (.cons p31 (.cons p47 .nil)))) (by decide +kernel)
private theorem p42633911 : Nat.Prime 42633911 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (11, 1), (19, 1), (20399, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p19 (.cons p20399 .nil))))) (by decide +kernel)
private theorem p12875441123 : Nat.Prime 12875441123 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (151, 1), (42633911, 1)]) (.cons p2 (.cons p151 (.cons p42633911 .nil))) (by decide +kernel)
private theorem row28366 : Covered 28366 28367 :=
  one (certified_pair (j:=28366) (d:=225) p12875440673 p12875441123 (by decide +kernel))
private theorem p68473 : Nat.Prime 68473 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 3), (317, 1)]) (.cons p2 (.cons p3 (.cons p317 .nil))) (by decide +kernel)
private theorem p12876347651 : Nat.Prime 12876347651 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 2), (3761, 1), (68473, 1)]) (.cons p2 (.cons p5 (.cons p3761 (.cons p68473 .nil)))) (by decide +kernel)
private theorem p12876349697 : Nat.Prime 12876349697 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 8), (7, 1), (73, 1), (257, 1), (383, 1)]) (.cons p2 (.cons p7 (.cons p73 (.cons p257 (.cons p383 .nil))))) (by decide +kernel)
private theorem row28367 : Covered 28367 28368 :=
  one (certified_pair (j:=28367) (d:=1023) p12876347651 p12876349697 (by decide +kernel))
private theorem p2237 : Nat.Prime 2237 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (43, 1)]) (.cons p2 (.cons p13 (.cons p43 .nil))) (by decide +kernel)
private theorem p456349 : Nat.Prime 456349 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (17, 1), (2237, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p2237 .nil)))) (by decide +kernel)
private theorem p12877256083 : Nat.Prime 12877256083 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (4703, 1), (456349, 1)]) (.cons p2 (.cons p3 (.cons p4703 (.cons p456349 .nil)))) (by decide +kernel)
private theorem p9463 : Nat.Prime 9463 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (19, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p83 .nil)))) (by decide +kernel)
private theorem p1987231 : Nat.Prime 1987231 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (9463, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p9463 .nil))))) (by decide +kernel)
private theorem p12877256881 : Nat.Prime 12877256881 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 4), (3, 4), (5, 1), (1987231, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1987231 .nil)))) (by decide +kernel)
private theorem row28368 : Covered 28368 28369 :=
  one (certified_pair (j:=28368) (d:=399) p12877256083 p12877256881 (by decide +kernel))
private theorem p14731 : Nat.Prime 14731 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (5, 1), (491, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p491 .nil)))) (by decide +kernel)
private theorem p43711 : Nat.Prime 43711 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 1), (5, 1), (31, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 (.cons p47 .nil))))) (by decide +kernel)
private theorem p437111 : Nat.Prime 437111 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (43711, 1)]) (.cons p2 (.cons p5 (.cons p43711 .nil))) (by decide +kernel)
private theorem p12878164283 : Nat.Prime 12878164283 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (14731, 1), (437111, 1)]) (.cons p2 (.cons p14731 (.cons p437111 .nil))) (by decide +kernel)
private theorem p12109 : Nat.Prime 12109 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (1009, 1)]) (.cons p2 (.cons p3 (.cons p1009 .nil))) (by decide +kernel)
private theorem p18938477 : Nat.Prime 18938477 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (23, 1), (12109, 1)]) (.cons p2 (.cons p17 (.cons p23 (.cons p12109 .nil)))) (by decide +kernel)
private theorem p12878164361 : Nat.Prime 12878164361 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 1), (17, 1), (18938477, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p18938477 .nil)))) (by decide +kernel)
private theorem row28369 : Covered 28369 28370 :=
  one (certified_pair (j:=28369) (d:=39) p12878164283 p12878164361 (by decide +kernel))
private theorem p6199 : Nat.Prime 6199 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1033, 1)]) (.cons p2 (.cons p3 (.cons p1033 .nil))) (by decide +kernel)
private theorem p433931 : Nat.Prime 433931 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (6199, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p6199 .nil)))) (by decide +kernel)
private theorem p229983431 : Nat.Prime 229983431 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (53, 1), (433931, 1)]) (.cons p2 (.cons p5 (.cons p53 (.cons p433931 .nil)))) (by decide +kernel)
private theorem p12879072137 : Nat.Prime 12879072137 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (7, 1), (229983431, 1)]) (.cons p2 (.cons p7 (.cons p229983431 .nil))) (by decide +kernel)
private theorem p10159 : Nat.Prime 10159 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1693, 1)]) (.cons p2 (.cons p3 (.cons p1693 .nil))) (by decide +kernel)
private theorem p12879072251 : Nat.Prime 12879072251 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 3), (11, 1), (461, 1), (10159, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p461 (.cons p10159 .nil))))) (by decide +kernel)
private theorem row28370 : Covered 28370 28371 :=
  one (certified_pair (j:=28370) (d:=57) p12879072137 p12879072251 (by decide +kernel))
private theorem p12879979669 : Nat.Prime 12879979669 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 3), (23, 1), (2039, 1), (2543, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p2039 (.cons p2543 .nil))))) (by decide +kernel)
private theorem p1015451 : Nat.Prime 1015451 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 2), (23, 1), (883, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p883 .nil)))) (by decide +kernel)
private theorem p306666203 : Nat.Prime 306666203 :=
  certified_prime (a:=2) (f:=[(2, 1), (151, 1), (1015451, 1)]) (.cons p2 (.cons p151 (.cons p1015451 .nil))) (by decide +kernel)
private theorem p12879980527 : Nat.Prime 12879980527 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (306666203, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p306666203 .nil)))) (by decide +kernel)
private theorem row28371 : Covered 28371 28372 :=
  one (certified_pair (j:=28371) (d:=429) p12879979669 p12879980527 (by decide +kernel))
private theorem p116243 : Nat.Prime 116243 :=
  certified_prime (a:=6) (f:=[(2, 1), (7, 1), (19, 2), (23, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p23 .nil)))) (by decide +kernel)
private theorem p12880886831 : Nat.Prime 12880886831 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (1583, 1), (116243, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p1583 (.cons p116243 .nil))))) (by decide +kernel)
private theorem p15319 : Nat.Prime 15319 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (23, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p37 .nil)))) (by decide +kernel)
private theorem p12880889237 : Nat.Prime 12880889237 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (31, 1), (6781, 1), (15319, 1)]) (.cons p2 (.cons p31 (.cons p6781 (.cons p15319 .nil)))) (by decide +kernel)
private theorem row28372 : Covered 28372 28373 :=
  one (certified_pair (j:=28372) (d:=1203) p12880886831 p12880889237 (by decide +kernel))
private theorem p13109 : Nat.Prime 13109 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (113, 1)]) (.cons p2 (.cons p29 (.cons p113 .nil))) (by decide +kernel)
private theorem p378876319 : Nat.Prime 378876319 :=
  certified_prime (a:=17) (f:=[(2, 1), (3, 1), (4817, 1), (13109, 1)]) (.cons p2 (.cons p3 (.cons p4817 (.cons p13109 .nil)))) (by decide +kernel)
private theorem p12881794847 : Nat.Prime 12881794847 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 1), (17, 1), (378876319, 1)]) (.cons p2 (.cons p17 (.cons p378876319 .nil))) (by decide +kernel)
private theorem p52009 : Nat.Prime 52009 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 1), (11, 1), (197, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p197 .nil)))) (by decide +kernel)
private theorem p12881797157 : Nat.Prime 12881797157 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 2), (19, 1), (3259, 1), (52009, 1)]) (.cons p2 (.cons p19 (.cons p3259 (.cons p52009 .nil)))) (by decide +kernel)
private theorem row28373 : Covered 28373 28374 :=
  one (certified_pair (j:=28373) (d:=1155) p12881794847 p12881797157 (by decide +kernel))
private theorem p18913 : Nat.Prime 18913 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (197, 1)]) (.cons p2 (.cons p3 (.cons p197 .nil))) (by decide +kernel)
private theorem p715705747 : Nat.Prime 715705747 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (17, 1), (53, 1), (18913, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p53 (.cons p18913 .nil)))))) (by decide +kernel)
private theorem p12882703447 : Nat.Prime 12882703447 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (715705747, 1)]) (.cons p2 (.cons p3 (.cons p715705747 .nil))) (by decide +kernel)
private theorem p1867 : Nat.Prime 1867 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (311, 1)]) (.cons p2 (.cons p3 (.cons p311 .nil))) (by decide +kernel)
private theorem p10033259 : Nat.Prime 10033259 :=
  certified_prime (a:=2) (f:=[(2, 1), (1867, 1), (2687, 1)]) (.cons p2 (.cons p1867 (.cons p2687 .nil))) (by decide +kernel)
private theorem p12882704557 : Nat.Prime 12882704557 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (107, 1), (10033259, 1)]) (.cons p2 (.cons p3 (.cons p107 (.cons p10033259 .nil)))) (by decide +kernel)
private theorem row28374 : Covered 28374 28375 :=
  one (certified_pair (j:=28374) (d:=555) p12882703447 p12882704557 (by decide +kernel))
private theorem p959173 : Nat.Prime 959173 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (67, 1), (1193, 1)]) (.cons p2 (.cons p3 (.cons p67 (.cons p1193 .nil)))) (by decide +kernel)
private theorem p12883611737 : Nat.Prime 12883611737 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (23, 1), (73, 1), (959173, 1)]) (.cons p2 (.cons p23 (.cons p73 (.cons p959173 .nil)))) (by decide +kernel)
private theorem p122561 : Nat.Prime 122561 :=
  certified_prime (a:=3) (f:=[(2, 6), (5, 1), (383, 1)]) (.cons p2 (.cons p5 (.cons p383 .nil))) (by decide +kernel)
private theorem p1288361233 : Nat.Prime 1288361233 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (73, 1), (122561, 1)]) (.cons p2 (.cons p3 (.cons p73 (.cons p122561 .nil)))) (by decide +kernel)
private theorem p12883612331 : Nat.Prime 12883612331 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (1288361233, 1)]) (.cons p2 (.cons p5 (.cons p1288361233 .nil))) (by decide +kernel)
private theorem row28375 : Covered 28375 28376 :=
  one (certified_pair (j:=28375) (d:=297) p12883611737 p12883612331 (by decide +kernel))
private theorem p5581 : Nat.Prime 5581 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (5, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 .nil)))) (by decide +kernel)
private theorem p1610564981 : Nat.Prime 1610564981 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (47, 1), (307, 1), (5581, 1)]) (.cons p2 (.cons p5 (.cons p47 (.cons p307 (.cons p5581 .nil))))) (by decide +kernel)
private theorem p12884519849 : Nat.Prime 12884519849 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (1610564981, 1)]) (.cons p2 (.cons p1610564981 .nil)) (by decide +kernel)
private theorem p59671 : Nat.Prime 59671 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 3), (5, 1), (13, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p17 .nil))))) (by decide +kernel)
private theorem p12884520347 : Nat.Prime 12884520347 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (107, 1), (1009, 1), (59671, 1)]) (.cons p2 (.cons p107 (.cons p1009 (.cons p59671 .nil)))) (by decide +kernel)
private theorem row28376 : Covered 28376 28377 :=
  one (certified_pair (j:=28376) (d:=249) p12884519849 p12884520347 (by decide +kernel))
private theorem p7588591 : Nat.Prime 7588591 :=
  certified_prime (a:=15) (f:=[(2, 1), (3, 1), (5, 1), (443, 1), (571, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p443 (.cons p571 .nil))))) (by decide +kernel)
private theorem p12885427519 : Nat.Prime 12885427519 :=
  certified_prime_with_fuel (fuel:=34) (a:=15) (f:=[(2, 1), (3, 1), (283, 1), (7588591, 1)]) (.cons p2 (.cons p3 (.cons p283 (.cons p7588591 .nil)))) (by decide +kernel)
private theorem p17929 : Nat.Prime 17929 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 3), (83, 1)]) (.cons p2 (.cons p3 (.cons p83 .nil))) (by decide +kernel)
private theorem p12885428869 : Nat.Prime 12885428869 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 2), (3, 1), (13, 1), (17, 1), (271, 1), (17929, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 (.cons p271 (.cons p17929 .nil)))))) (by decide +kernel)
private theorem row28377 : Covered 28377 28378 :=
  one (certified_pair (j:=28377) (d:=675) p12885427519 p12885428869 (by decide +kernel))
private theorem p279203 : Nat.Prime 279203 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 3), (11, 1), (37, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p37 .nil)))) (by decide +kernel)
private theorem p12886335263 : Nat.Prime 12886335263 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (47, 1), (491, 1), (279203, 1)]) (.cons p2 (.cons p47 (.cons p491 (.cons p279203 .nil)))) (by decide +kernel)
private theorem p174991 : Nat.Prime 174991 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (5, 1), (19, 1), (307, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p307 .nil))))) (by decide +kernel)
private theorem p92045267 : Nat.Prime 92045267 :=
  certified_prime (a:=2) (f:=[(2, 1), (263, 1), (174991, 1)]) (.cons p2 (.cons p263 (.cons p174991 .nil))) (by decide +kernel)
private theorem p12886337381 : Nat.Prime 12886337381 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (92045267, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p92045267 .nil)))) (by decide +kernel)
private theorem row28378 : Covered 28378 28379 :=
  one (certified_pair (j:=28378) (d:=1059) p12886335263 p12886337381 (by decide +kernel))
private theorem p12887244137 : Nat.Prime 12887244137 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (13, 1), (43, 1), (1433, 1), (2011, 1)]) (.cons p2 (.cons p13 (.cons p43 (.cons p1433 (.cons p2011 .nil))))) (by decide +kernel)
private theorem p83921 : Nat.Prime 83921 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (1049, 1)]) (.cons p2 (.cons p5 (.cons p1049 .nil))) (by decide +kernel)
private theorem p33736243 : Nat.Prime 33736243 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (67, 1), (83921, 1)]) (.cons p2 (.cons p3 (.cons p67 (.cons p83921 .nil)))) (by decide +kernel)
private theorem p12887244827 : Nat.Prime 12887244827 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (191, 1), (33736243, 1)]) (.cons p2 (.cons p191 (.cons p33736243 .nil))) (by decide +kernel)
private theorem row28379 : Covered 28379 28380 :=
  one (certified_pair (j:=28379) (d:=345) p12887244137 p12887244827 (by decide +kernel))
private theorem p10740127 : Nat.Prime 10740127 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (23, 1), (223, 1), (349, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p223 (.cons p349 .nil))))) (by decide +kernel)
private theorem p107401271 : Nat.Prime 107401271 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (10740127, 1)]) (.cons p2 (.cons p5 (.cons p10740127 .nil))) (by decide +kernel)
private theorem p2148025421 : Nat.Prime 2148025421 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (107401271, 1)]) (.cons p2 (.cons p5 (.cons p107401271 .nil))) (by decide +kernel)
private theorem p12888152527 : Nat.Prime 12888152527 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (2148025421, 1)]) (.cons p2 (.cons p3 (.cons p2148025421 .nil))) (by decide +kernel)
private theorem p1361 : Nat.Prime 1361 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p17 .nil))) (by decide +kernel)
private theorem p52609 : Nat.Prime 52609 :=
  certified_prime (a:=11) (f:=[(2, 7), (3, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p137 .nil))) (by decide +kernel)
private theorem p12888152821 : Nat.Prime 12888152821 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 2), (3, 2), (5, 1), (1361, 1), (52609, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1361 (.cons p52609 .nil))))) (by decide +kernel)
private theorem row28380 : Covered 28380 28381 :=
  one (certified_pair (j:=28380) (d:=147) p12888152527 p12888152821 (by decide +kernel))
private theorem p379090009 : Nat.Prime 379090009 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 2), (11, 1), (653, 1), (733, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p653 (.cons p733 .nil))))) (by decide +kernel)
private theorem p12889060307 : Nat.Prime 12889060307 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (17, 1), (379090009, 1)]) (.cons p2 (.cons p17 (.cons p379090009 .nil))) (by decide +kernel)
private theorem p811 : Nat.Prime 811 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p18734101 : Nat.Prime 18734101 :=
  certified_prime (a:=24) (f:=[(2, 2), (3, 1), (5, 2), (7, 1), (11, 1), (811, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p811 .nil)))))) (by decide +kernel)
private theorem p12889061489 : Nat.Prime 12889061489 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (43, 1), (18734101, 1)]) (.cons p2 (.cons p43 (.cons p18734101 .nil))) (by decide +kernel)
private theorem row28381 : Covered 28381 28382 :=
  one (certified_pair (j:=28381) (d:=591) p12889060307 p12889061489 (by decide +kernel))
private theorem p1302017 : Nat.Prime 1302017 :=
  certified_prime (a:=3) (f:=[(2, 9), (2543, 1)]) (.cons p2 (.cons p2543 .nil)) (by decide +kernel)
private theorem p23436307 : Nat.Prime 23436307 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (1302017, 1)]) (.cons p2 (.cons p3 (.cons p1302017 .nil))) (by decide +kernel)
private theorem p12889968851 : Nat.Prime 12889968851 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (5, 2), (11, 1), (23436307, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p23436307 .nil)))) (by decide +kernel)
private theorem p8853001 : Nat.Prime 8853001 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 3), (13, 1), (227, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p227 .nil))))) (by decide +kernel)
private theorem p12889969457 : Nat.Prime 12889969457 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (7, 1), (13, 1), (8853001, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p8853001 .nil)))) (by decide +kernel)
private theorem row28382 : Covered 28382 28383 :=
  one (certified_pair (j:=28382) (d:=303) p12889968851 p12889969457 (by decide +kernel))
private theorem p53711989 : Nat.Prime 53711989 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (11, 1), (43, 1), (9463, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p43 (.cons p9463 .nil))))) (by decide +kernel)
private theorem p12890877361 : Nat.Prime 12890877361 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 4), (3, 1), (5, 1), (53711989, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p53711989 .nil)))) (by decide +kernel)
private theorem p102611 : Nat.Prime 102611 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (31, 1), (331, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p331 .nil)))) (by decide +kernel)
private theorem p205223 : Nat.Prime 205223 :=
  certified_prime (a:=5) (f:=[(2, 1), (102611, 1)]) (.cons p2 (.cons p102611 .nil)) (by decide +kernel)
private theorem p12890877523 : Nat.Prime 12890877523 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (3, 1), (19, 2), (29, 1), (205223, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p29 (.cons p205223 .nil))))) (by decide +kernel)
private theorem row28383 : Covered 28383 28384 :=
  one (certified_pair (j:=28383) (d:=81) p12890877361 p12890877523 (by decide +kernel))
private theorem p1061227 : Nat.Prime 1061227 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (19, 1), (29, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p29 (.cons p107 .nil))))) (by decide +kernel)
private theorem p12891785597 : Nat.Prime 12891785597 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3037, 1), (1061227, 1)]) (.cons p2 (.cons p3037 (.cons p1061227 .nil))) (by decide +kernel)
private theorem p77661361 : Nat.Prime 77661361 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 2), (5, 1), (7, 1), (19, 1), (811, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p19 (.cons p811 .nil)))))) (by decide +kernel)
private theorem p12891785927 : Nat.Prime 12891785927 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (83, 1), (77661361, 1)]) (.cons p2 (.cons p83 (.cons p77661361 .nil))) (by decide +kernel)
private theorem row28384 : Covered 28384 28385 :=
  one (certified_pair (j:=28384) (d:=165) p12891785597 p12891785927 (by decide +kernel))
private theorem p438527 : Nat.Prime 438527 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (31, 1), (643, 1)]) (.cons p2 (.cons p11 (.cons p31 (.cons p643 .nil)))) (by decide +kernel)
private theorem p128926939 : Nat.Prime 128926939 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 2), (438527, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p438527 .nil)))) (by decide +kernel)
private theorem p12892693901 : Nat.Prime 12892693901 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 2), (128926939, 1)]) (.cons p2 (.cons p5 (.cons p128926939 .nil))) (by decide +kernel)
private theorem p21751 : Nat.Prime 21751 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 3), (29, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 .nil)))) (by decide +kernel)
private theorem p1957591 : Nat.Prime 1957591 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (21751, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p21751 .nil)))) (by decide +kernel)
private theorem p12892694327 : Nat.Prime 12892694327 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (37, 1), (89, 1), (1957591, 1)]) (.cons p2 (.cons p37 (.cons p89 (.cons p1957591 .nil)))) (by decide +kernel)
private theorem row28385 : Covered 28385 28386 :=
  one (certified_pair (j:=28385) (d:=213) p12892693901 p12892694327 (by decide +kernel))
private theorem p739 : Nat.Prime 739 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (41, 1)]) (.cons p2 (.cons p3 (.cons p41 .nil))) (by decide +kernel)
private theorem p44059 : Nat.Prime 44059 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (1049, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1049 .nil)))) (by decide +kernel)
private theorem p2148933667 : Nat.Prime 2148933667 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (739, 1), (44059, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p739 (.cons p44059 .nil))))) (by decide +kernel)
private theorem p12893602003 : Nat.Prime 12893602003 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (2148933667, 1)]) (.cons p2 (.cons p3 (.cons p2148933667 .nil))) (by decide +kernel)
private theorem p5441 : Nat.Prime 5441 :=
  certified_prime (a:=3) (f:=[(2, 6), (5, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p17 .nil))) (by decide +kernel)
private theorem p49369 : Nat.Prime 49369 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (11, 2), (17, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 .nil)))) (by decide +kernel)
private theorem p12893602993 : Nat.Prime 12893602993 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 4), (3, 1), (5441, 1), (49369, 1)]) (.cons p2 (.cons p3 (.cons p5441 (.cons p49369 .nil)))) (by decide +kernel)
private theorem row28386 : Covered 28386 28387 :=
  one (certified_pair (j:=28386) (d:=495) p12893602003 p12893602993 (by decide +kernel))
private theorem p7567201 : Nat.Prime 7567201 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 2), (5, 2), (1051, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1051 .nil)))) (by decide +kernel)
private theorem p90806413 : Nat.Prime 90806413 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7567201, 1)]) (.cons p2 (.cons p3 (.cons p7567201 .nil))) (by decide +kernel)
private theorem p12894510647 : Nat.Prime 12894510647 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (71, 1), (90806413, 1)]) (.cons p2 (.cons p71 (.cons p90806413 .nil))) (by decide +kernel)
private theorem p23869 : Nat.Prime 23869 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (13, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 .nil)))) (by decide +kernel)
private theorem p27011 : Nat.Prime 27011 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (37, 1), (73, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p73 .nil)))) (by decide +kernel)
private theorem p12894511181 : Nat.Prime 12894511181 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (23869, 1), (27011, 1)]) (.cons p2 (.cons p5 (.cons p23869 (.cons p27011 .nil)))) (by decide +kernel)
private theorem row28387 : Covered 28387 28388 :=
  one (certified_pair (j:=28387) (d:=267) p12894510647 p12894511181 (by decide +kernel))
private theorem p12895419293 : Nat.Prime 12895419293 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 2), (7, 1), (17, 2), (23, 1), (193, 1), (359, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p23 (.cons p193 (.cons p359 .nil)))))) (by decide +kernel)
private theorem p2521 : Nat.Prime 2521 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 2), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p56067041 : Nat.Prime 56067041 :=
  certified_prime (a:=11) (f:=[(2, 5), (5, 1), (139, 1), (2521, 1)]) (.cons p2 (.cons p5 (.cons p139 (.cons p2521 .nil)))) (by decide +kernel)
private theorem p12895419431 : Nat.Prime 12895419431 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (5, 1), (23, 1), (56067041, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p56067041 .nil)))) (by decide +kernel)
private theorem row28388 : Covered 28388 28389 :=
  one (certified_pair (j:=28388) (d:=69) p12895419293 p12895419431 (by decide +kernel))
private theorem p59705221 : Nat.Prime 59705221 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (19, 1), (83, 1), (631, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p83 (.cons p631 .nil)))))) (by decide +kernel)
private theorem p12896327737 : Nat.Prime 12896327737 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (3, 3), (59705221, 1)]) (.cons p2 (.cons p3 (.cons p59705221 .nil))) (by decide +kernel)
private theorem p1699 : Nat.Prime 1699 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (283, 1)]) (.cons p2 (.cons p3 (.cons p283 .nil))) (by decide +kernel)
private theorem p20389 : Nat.Prime 20389 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (1699, 1)]) (.cons p2 (.cons p3 (.cons p1699 .nil))) (by decide +kernel)
private theorem p12896327947 : Nat.Prime 12896327947 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (271, 1), (389, 1), (20389, 1)]) (.cons p2 (.cons p3 (.cons p271 (.cons p389 (.cons p20389 .nil))))) (by decide +kernel)
private theorem row28389 : Covered 28389 28390 :=
  one (certified_pair (j:=28389) (d:=105) p12896327737 p12896327947 (by decide +kernel))
private theorem p8161 : Nat.Prime 8161 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (5, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p7901 : Nat.Prime 7901 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (79, 1)]) (.cons p2 (.cons p5 (.cons p79 .nil))) (by decide +kernel)
private theorem p15803 : Nat.Prime 15803 :=
  certified_prime (a:=2) (f:=[(2, 1), (7901, 1)]) (.cons p2 (.cons p7901 .nil)) (by decide +kernel)
private theorem p31607 : Nat.Prime 31607 :=
  certified_prime (a:=5) (f:=[(2, 1), (15803, 1)]) (.cons p2 (.cons p15803 .nil)) (by decide +kernel)
private theorem p12897236351 : Nat.Prime 12897236351 :=
  certified_prime_with_fuel (fuel:=34) (a:=19) (f:=[(2, 1), (5, 2), (8161, 1), (31607, 1)]) (.cons p2 (.cons p5 (.cons p8161 (.cons p31607 .nil)))) (by decide +kernel)
private theorem p56783 : Nat.Prime 56783 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (29, 1), (89, 1)]) (.cons p2 (.cons p11 (.cons p29 (.cons p89 .nil)))) (by decide +kernel)
private theorem p12897236357 : Nat.Prime 12897236357 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (56783, 2)]) (.cons p2 (.cons p56783 .nil)) (by decide +kernel)
private theorem row28390 : Covered 28390 28391 :=
  one (certified_pair (j:=28390) (d:=3) p12897236351 p12897236357 (by decide +kernel))
private theorem p7614017 : Nat.Prime 7614017 :=
  certified_prime (a:=3) (f:=[(2, 6), (271, 1), (439, 1)]) (.cons p2 (.cons p271 (.cons p439 .nil))) (by decide +kernel)
private theorem p12898144799 : Nat.Prime 12898144799 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (7, 1), (11, 2), (7614017, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p7614017 .nil)))) (by decide +kernel)
private theorem p293139659 : Nat.Prime 293139659 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (31, 1), (47, 1), (2053, 1)]) (.cons p2 (.cons p7 (.cons p31 (.cons p47 (.cons p2053 .nil))))) (by decide +kernel)
private theorem p12898144997 : Nat.Prime 12898144997 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (11, 1), (293139659, 1)]) (.cons p2 (.cons p11 (.cons p293139659 .nil))) (by decide +kernel)
private theorem row28391 : Covered 28391 28392 :=
  one (certified_pair (j:=28391) (d:=99) p12898144799 p12898144997 (by decide +kernel))
private theorem p429968449 : Nat.Prime 429968449 :=
  certified_prime (a:=31) (f:=[(2, 6), (3, 2), (7, 1), (13, 2), (631, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p631 .nil))))) (by decide +kernel)
private theorem p12899053471 : Nat.Prime 12899053471 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (429968449, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p429968449 .nil)))) (by decide +kernel)
private theorem p823 : Nat.Prime 823 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p137 .nil))) (by decide +kernel)
private theorem p12899053477 : Nat.Prime 12899053477 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 2), (3, 2), (23, 2), (823, 2)]) (.cons p2 (.cons p3 (.cons p23 (.cons p823 .nil)))) (by decide +kernel)
private theorem row28392 : Covered 28392 28393 :=
  one (certified_pair (j:=28392) (d:=3) p12899053471 p12899053477 (by decide +kernel))
private theorem p12899961941 : Nat.Prime 12899961941 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (37, 1), (307, 1), (56783, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p307 (.cons p56783 .nil))))) (by decide +kernel)
private theorem p6367 : Nat.Prime 6367 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1061, 1)]) (.cons p2 (.cons p3 (.cons p1061 .nil))) (by decide +kernel)
private theorem p10337 : Nat.Prime 10337 :=
  certified_prime (a:=3) (f:=[(2, 5), (17, 1), (19, 1)]) (.cons p2 (.cons p17 (.cons p19 .nil))) (by decide +kernel)
private theorem p144719 : Nat.Prime 144719 :=
  certified_prime (a:=11) (f:=[(2, 1), (7, 1), (10337, 1)]) (.cons p2 (.cons p7 (.cons p10337 .nil))) (by decide +kernel)
private theorem p12899962223 : Nat.Prime 12899962223 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 1), (6367, 1), (144719, 1)]) (.cons p2 (.cons p7 (.cons p6367 (.cons p144719 .nil)))) (by decide +kernel)
private theorem row28393 : Covered 28393 28394 :=
  one (certified_pair (j:=28393) (d:=141) p12899961941 p12899962223 (by decide +kernel))
private theorem p12503 : Nat.Prime 12503 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (19, 1), (47, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p47 .nil)))) (by decide +kernel)
private theorem p46901 : Nat.Prime 46901 :=
  certified_prime (a:=11) (f:=[(2, 2), (5, 2), (7, 1), (67, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p67 .nil)))) (by decide +kernel)
private theorem p12900870467 : Nat.Prime 12900870467 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (11, 1), (12503, 1), (46901, 1)]) (.cons p2 (.cons p11 (.cons p12503 (.cons p46901 .nil)))) (by decide +kernel)
private theorem p4057 : Nat.Prime 4057 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (13, 2)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p28796587 : Nat.Prime 28796587 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (13, 2), (4057, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p4057 .nil))))) (by decide +kernel)
private theorem p12900870977 : Nat.Prime 12900870977 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 6), (7, 1), (28796587, 1)]) (.cons p2 (.cons p7 (.cons p28796587 .nil))) (by decide +kernel)
private theorem row28394 : Covered 28394 28395 :=
  one (certified_pair (j:=28394) (d:=255) p12900870467 p12900870977 (by decide +kernel))
private theorem p10667 : Nat.Prime 10667 :=
  certified_prime (a:=2) (f:=[(2, 1), (5333, 1)]) (.cons p2 (.cons p5333 .nil)) (by decide +kernel)
private theorem p12901779169 : Nat.Prime 12901779169 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 5), (3, 1), (43, 1), (293, 1), (10667, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p293 (.cons p10667 .nil))))) (by decide +kernel)
private theorem p22483 : Nat.Prime 22483 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (1249, 1)]) (.cons p2 (.cons p3 (.cons p1249 .nil))) (by decide +kernel)
private theorem p12901779619 : Nat.Prime 12901779619 :=
  certified_prime_with_fuel (fuel:=34) (a:=12) (f:=[(2, 1), (3, 1), (7, 1), (13, 1), (1051, 1), (22483, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p1051 (.cons p22483 .nil)))))) (by decide +kernel)
private theorem row28395 : Covered 28395 28396 :=
  one (certified_pair (j:=28395) (d:=225) p12901779169 p12901779619 (by decide +kernel))
private theorem p6197 : Nat.Prime 6197 :=
  certified_prime (a:=2) (f:=[(2, 2), (1549, 1)]) (.cons p2 (.cons p1549 .nil)) (by decide +kernel)
private theorem p347033 : Nat.Prime 347033 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (6197, 1)]) (.cons p2 (.cons p7 (.cons p6197 .nil))) (by decide +kernel)
private theorem p496257191 : Nat.Prime 496257191 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (11, 1), (13, 1), (347033, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p13 (.cons p347033 .nil))))) (by decide +kernel)
private theorem p12902686967 : Nat.Prime 12902686967 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (13, 1), (496257191, 1)]) (.cons p2 (.cons p13 (.cons p496257191 .nil))) (by decide +kernel)
private theorem p23497 : Nat.Prime 23497 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (11, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p89 .nil)))) (by decide +kernel)
private theorem p939881 : Nat.Prime 939881 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (23497, 1)]) (.cons p2 (.cons p5 (.cons p23497 .nil))) (by decide +kernel)
private theorem p5639287 : Nat.Prime 5639287 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (939881, 1)]) (.cons p2 (.cons p3 (.cons p939881 .nil))) (by decide +kernel)
private theorem p22557149 : Nat.Prime 22557149 :=
  certified_prime (a:=2) (f:=[(2, 2), (5639287, 1)]) (.cons p2 (.cons p5639287 .nil)) (by decide +kernel)
private theorem p12902689229 : Nat.Prime 12902689229 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (11, 1), (13, 1), (22557149, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p22557149 .nil)))) (by decide +kernel)
private theorem row28396 : Covered 28396 28397 :=
  one (certified_pair (j:=28396) (d:=1131) p12902686967 p12902689229 (by decide +kernel))
private theorem p1277 : Nat.Prime 1277 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (29, 1)]) (.cons p2 (.cons p11 (.cons p29 .nil))) (by decide +kernel)
private theorem p30649 : Nat.Prime 30649 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (1277, 1)]) (.cons p2 (.cons p3 (.cons p1277 .nil))) (by decide +kernel)
private theorem p105253 : Nat.Prime 105253 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 2), (179, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p179 .nil)))) (by decide +kernel)
private theorem p12903596789 : Nat.Prime 12903596789 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (30649, 1), (105253, 1)]) (.cons p2 (.cons p30649 (.cons p105253 .nil))) (by decide +kernel)
private theorem p28393 : Nat.Prime 28393 :=
  certified_prime (a:=15) (f:=[(2, 3), (3, 1), (7, 1), (13, 2)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p24531553 : Nat.Prime 24531553 :=
  certified_prime (a:=10) (f:=[(2, 5), (3, 3), (28393, 1)]) (.cons p2 (.cons p3 (.cons p28393 .nil))) (by decide +kernel)
private theorem p12903596879 : Nat.Prime 12903596879 :=
  certified_prime_with_fuel (fuel:=34) (a:=19) (f:=[(2, 1), (263, 1), (24531553, 1)]) (.cons p2 (.cons p263 (.cons p24531553 .nil))) (by decide +kernel)
private theorem row28397 : Covered 28397 28398 :=
  one (certified_pair (j:=28397) (d:=45) p12903596789 p12903596879 (by decide +kernel))
private theorem p797 : Nat.Prime 797 :=
  certified_prime (a:=2) (f:=[(2, 2), (199, 1)]) (.cons p2 (.cons p199 .nil)) (by decide +kernel)
private theorem p18233 : Nat.Prime 18233 :=
  certified_prime (a:=3) (f:=[(2, 3), (43, 1), (53, 1)]) (.cons p2 (.cons p43 (.cons p53 .nil))) (by decide +kernel)
private theorem p36467 : Nat.Prime 36467 :=
  certified_prime (a:=2) (f:=[(2, 1), (18233, 1)]) (.cons p2 (.cons p18233 .nil)) (by decide +kernel)
private theorem p12904504357 : Nat.Prime 12904504357 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (37, 1), (797, 1), (36467, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p797 (.cons p36467 .nil))))) (by decide +kernel)
private theorem p182561 : Nat.Prime 182561 :=
  certified_prime (a:=13) (f:=[(2, 5), (5, 1), (7, 1), (163, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p163 .nil)))) (by decide +kernel)
private theorem p12904506847 : Nat.Prime 12904506847 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (3, 3), (7, 1), (11, 1), (17, 1), (182561, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p17 (.cons p182561 .nil)))))) (by decide +kernel)
private theorem row28398 : Covered 28398 28399 :=
  one (certified_pair (j:=28398) (d:=1245) p12904504357 p12904506847 (by decide +kernel))
private theorem p80369 : Nat.Prime 80369 :=
  certified_prime (a:=3) (f:=[(2, 4), (5023, 1)]) (.cons p2 (.cons p5023 .nil)) (by decide +kernel)
private theorem p160739 : Nat.Prime 160739 :=
  certified_prime (a:=2) (f:=[(2, 1), (80369, 1)]) (.cons p2 (.cons p80369 .nil)) (by decide +kernel)
private theorem p16716857 : Nat.Prime 16716857 :=
  certified_prime (a:=5) (f:=[(2, 3), (13, 1), (160739, 1)]) (.cons p2 (.cons p13 (.cons p160739 .nil))) (by decide +kernel)
private theorem p6452706803 : Nat.Prime 6452706803 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (193, 1), (16716857, 1)]) (.cons p2 (.cons p193 (.cons p16716857 .nil))) (by decide +kernel)
private theorem p12905413607 : Nat.Prime 12905413607 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (6452706803, 1)]) (.cons p2 (.cons p6452706803 .nil)) (by decide +kernel)
private theorem p104075929 : Nat.Prime 104075929 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 5), (11, 1), (31, 1), (157, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p31 (.cons p157 .nil))))) (by decide +kernel)
private theorem p12905415197 : Nat.Prime 12905415197 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (31, 1), (104075929, 1)]) (.cons p2 (.cons p31 (.cons p104075929 .nil))) (by decide +kernel)
private theorem row28399 : Covered 28399 28400 :=
  one (certified_pair (j:=28399) (d:=795) p12905413607 p12905415197 (by decide +kernel))
private theorem p10091 : Nat.Prime 10091 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (1009, 1)]) (.cons p2 (.cons p5 (.cons p1009 .nil))) (by decide +kernel)
private theorem p867827 : Nat.Prime 867827 :=
  certified_prime (a:=2) (f:=[(2, 1), (43, 1), (10091, 1)]) (.cons p2 (.cons p43 (.cons p10091 .nil))) (by decide +kernel)
private theorem p6453161573 : Nat.Prime 6453161573 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (11, 1), (13, 2), (867827, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p867827 .nil)))) (by decide +kernel)
private theorem p12906323147 : Nat.Prime 12906323147 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (6453161573, 1)]) (.cons p2 (.cons p6453161573 .nil)) (by decide +kernel)
private theorem p47387 : Nat.Prime 47387 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (29, 1), (43, 1)]) (.cons p2 (.cons p19 (.cons p29 (.cons p43 .nil)))) (by decide +kernel)
private theorem p12906323321 : Nat.Prime 12906323321 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 3), (5, 1), (11, 1), (619, 1), (47387, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p619 (.cons p47387 .nil))))) (by decide +kernel)
private theorem row28400 : Covered 28400 28401 :=
  one (certified_pair (j:=28400) (d:=87) p12906323147 p12906323321 (by decide +kernel))
private theorem p22669 : Nat.Prime 22669 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1889, 1)]) (.cons p2 (.cons p3 (.cons p1889 .nil))) (by decide +kernel)
private theorem p272029 : Nat.Prime 272029 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (22669, 1)]) (.cons p2 (.cons p3 (.cons p22669 .nil))) (by decide +kernel)
private theorem p12907231993 : Nat.Prime 12907231993 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (3, 2), (659, 1), (272029, 1)]) (.cons p2 (.cons p3 (.cons p659 (.cons p272029 .nil)))) (by decide +kernel)
private theorem p907 : Nat.Prime 907 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p151 .nil))) (by decide +kernel)
private theorem p23027 : Nat.Prime 23027 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (397, 1)]) (.cons p2 (.cons p29 (.cons p397 .nil))) (by decide +kernel)
private theorem p12907232203 : Nat.Prime 12907232203 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (103, 1), (907, 1), (23027, 1)]) (.cons p2 (.cons p3 (.cons p103 (.cons p907 (.cons p23027 .nil))))) (by decide +kernel)
private theorem row28401 : Covered 28401 28402 :=
  one (certified_pair (j:=28401) (d:=105) p12907231993 p12907232203 (by decide +kernel))
private theorem p10271 : Nat.Prime 10271 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (13, 1), (79, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p79 .nil)))) (by decide +kernel)
private theorem p314189 : Nat.Prime 314189 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 3), (229, 1)]) (.cons p2 (.cons p7 (.cons p229 .nil))) (by decide +kernel)
private theorem p12908140877 : Nat.Prime 12908140877 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (10271, 1), (314189, 1)]) (.cons p2 (.cons p10271 (.cons p314189 .nil))) (by decide +kernel)
private theorem p1201 : Nat.Prime 1201 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p122503 : Nat.Prime 122503 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (17, 1), (1201, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p1201 .nil)))) (by decide +kernel)
private theorem p12908141111 : Nat.Prime 12908141111 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 1), (5, 1), (41, 1), (257, 1), (122503, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p257 (.cons p122503 .nil))))) (by decide +kernel)
private theorem row28402 : Covered 28402 28403 :=
  one (certified_pair (j:=28402) (d:=117) p12908140877 p12908141111 (by decide +kernel))
private theorem p2459 : Nat.Prime 2459 :=
  certified_prime (a:=2) (f:=[(2, 1), (1229, 1)]) (.cons p2 (.cons p1229 .nil)) (by decide +kernel)
private theorem p4919 : Nat.Prime 4919 :=
  certified_prime (a:=13) (f:=[(2, 1), (2459, 1)]) (.cons p2 (.cons p2459 .nil)) (by decide +kernel)
private theorem p38593 : Nat.Prime 38593 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 2), (67, 1)]) (.cons p2 (.cons p3 (.cons p67 .nil))) (by decide +kernel)
private theorem p12909049757 : Nat.Prime 12909049757 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (17, 1), (4919, 1), (38593, 1)]) (.cons p2 (.cons p17 (.cons p4919 (.cons p38593 .nil)))) (by decide +kernel)
private theorem p3163 : Nat.Prime 3163 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p31 .nil)))) (by decide +kernel)
private theorem p12653 : Nat.Prime 12653 :=
  certified_prime (a:=2) (f:=[(2, 2), (3163, 1)]) (.cons p2 (.cons p3163 .nil)) (by decide +kernel)
private theorem p25307 : Nat.Prime 25307 :=
  certified_prime (a:=2) (f:=[(2, 1), (12653, 1)]) (.cons p2 (.cons p12653 .nil)) (by decide +kernel)
private theorem p10627 : Nat.Prime 10627 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p23 .nil))))) (by decide +kernel)
private theorem p255049 : Nat.Prime 255049 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (10627, 1)]) (.cons p2 (.cons p3 (.cons p10627 .nil))) (by decide +kernel)
private theorem p12909050087 : Nat.Prime 12909050087 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (25307, 1), (255049, 1)]) (.cons p2 (.cons p25307 (.cons p255049 .nil))) (by decide +kernel)
private theorem row28403 : Covered 28403 28404 :=
  one (certified_pair (j:=28403) (d:=165) p12909049757 p12909050087 (by decide +kernel))
private theorem p15107 : Nat.Prime 15107 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (13, 1), (83, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p83 .nil)))) (by decide +kernel)
private theorem p12909958777 : Nat.Prime 12909958777 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (3, 2), (11, 1), (13, 1), (83, 1), (15107, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p83 (.cons p15107 .nil)))))) (by decide +kernel)
private theorem p14779 : Nat.Prime 14779 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (821, 1)]) (.cons p2 (.cons p3 (.cons p821 .nil))) (by decide +kernel)
private theorem p2141 : Nat.Prime 2141 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (107, 1)]) (.cons p2 (.cons p5 (.cons p107 .nil))) (by decide +kernel)
private theorem p145589 : Nat.Prime 145589 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (2141, 1)]) (.cons p2 (.cons p17 (.cons p2141 .nil))) (by decide +kernel)
private theorem p12909958987 : Nat.Prime 12909958987 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (14779, 1), (145589, 1)]) (.cons p2 (.cons p3 (.cons p14779 (.cons p145589 .nil)))) (by decide +kernel)
private theorem row28404 : Covered 28404 28405 :=
  one (certified_pair (j:=28404) (d:=105) p12909958777 p12909958987 (by decide +kernel))
private theorem p13217 : Nat.Prime 13217 :=
  certified_prime (a:=3) (f:=[(2, 5), (7, 1), (59, 1)]) (.cons p2 (.cons p7 (.cons p59 .nil))) (by decide +kernel)
private theorem p488419 : Nat.Prime 488419 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (29, 1), (401, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 (.cons p401 .nil))))) (by decide +kernel)
private theorem p12910867847 : Nat.Prime 12910867847 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (13217, 1), (488419, 1)]) (.cons p2 (.cons p13217 (.cons p488419 .nil))) (by decide +kernel)
private theorem p12547 : Nat.Prime 12547 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (17, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p41 .nil)))) (by decide +kernel)
private theorem p2634871 : Nat.Prime 2634871 :=
  certified_prime (a:=15) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (12547, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p12547 .nil))))) (by decide +kernel)
private theorem p12910867901 : Nat.Prime 12910867901 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 2), (7, 2), (2634871, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p2634871 .nil)))) (by decide +kernel)
private theorem row28405 : Covered 28405 28406 :=
  one (certified_pair (j:=28405) (d:=27) p12910867847 p12910867901 (by decide +kernel))
private theorem p947 : Nat.Prime 947 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (43, 1)]) (.cons p2 (.cons p11 (.cons p43 .nil))) (by decide +kernel)
private theorem p169891801 : Nat.Prime 169891801 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 1), (5, 2), (13, 1), (23, 1), (947, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p23 (.cons p947 .nil)))))) (by decide +kernel)
private theorem p12911776877 : Nat.Prime 12911776877 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (19, 1), (169891801, 1)]) (.cons p2 (.cons p19 (.cons p169891801 .nil))) (by decide +kernel)
private theorem p136963 : Nat.Prime 136963 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (1087, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1087 .nil)))) (by decide +kernel)
private theorem p13148449 : Nat.Prime 13148449 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (136963, 1)]) (.cons p2 (.cons p3 (.cons p136963 .nil))) (by decide +kernel)
private theorem p12911776919 : Nat.Prime 12911776919 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 1), (491, 1), (13148449, 1)]) (.cons p2 (.cons p491 (.cons p13148449 .nil))) (by decide +kernel)
private theorem row28406 : Covered 28406 28407 :=
  one (certified_pair (j:=28406) (d:=21) p12911776877 p12911776919 (by decide +kernel))
private theorem p48911689 : Nat.Prime 48911689 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 4), (7, 1), (41, 1), (263, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p41 (.cons p263 .nil))))) (by decide +kernel)
private theorem p1076057159 : Nat.Prime 1076057159 :=
  certified_prime (a:=7) (f:=[(2, 1), (11, 1), (48911689, 1)]) (.cons p2 (.cons p11 (.cons p48911689 .nil))) (by decide +kernel)
private theorem p12912685909 : Nat.Prime 12912685909 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (1076057159, 1)]) (.cons p2 (.cons p3 (.cons p1076057159 .nil))) (by decide +kernel)
private theorem p62207 : Nat.Prime 62207 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (1637, 1)]) (.cons p2 (.cons p19 (.cons p1637 .nil))) (by decide +kernel)
private theorem p2239453 : Nat.Prime 2239453 :=
  certified_prime (a:=11) (f:=[(2, 2), (3, 2), (62207, 1)]) (.cons p2 (.cons p3 (.cons p62207 .nil))) (by decide +kernel)
private theorem p12912685999 : Nat.Prime 12912685999 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (3, 1), (31, 2), (2239453, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p2239453 .nil)))) (by decide +kernel)
private theorem row28407 : Covered 28407 28408 :=
  one (certified_pair (j:=28407) (d:=45) p12912685909 p12912685999 (by decide +kernel))
private theorem p4651 : Nat.Prime 4651 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 .nil)))) (by decide +kernel)
private theorem p31496573 : Nat.Prime 31496573 :=
  certified_prime (a:=2) (f:=[(2, 2), (1693, 1), (4651, 1)]) (.cons p2 (.cons p1693 (.cons p4651 .nil))) (by decide +kernel)
private theorem p12913594931 : Nat.Prime 12913594931 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (41, 1), (31496573, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p31496573 .nil)))) (by decide +kernel)
private theorem p929 : Nat.Prime 929 :=
  certified_prime (a:=3) (f:=[(2, 5), (29, 1)]) (.cons p2 (.cons p29 .nil)) (by decide +kernel)
private theorem p7433 : Nat.Prime 7433 :=
  certified_prime (a:=3) (f:=[(2, 3), (929, 1)]) (.cons p2 (.cons p929 .nil)) (by decide +kernel)
private theorem p14867 : Nat.Prime 14867 :=
  certified_prime (a:=2) (f:=[(2, 1), (7433, 1)]) (.cons p2 (.cons p7433 .nil)) (by decide +kernel)
private theorem p807099697 : Nat.Prime 807099697 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (13, 1), (29, 1), (14867, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p29 (.cons p14867 .nil))))) (by decide +kernel)
private theorem p12913595153 : Nat.Prime 12913595153 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (807099697, 1)]) (.cons p2 (.cons p807099697 .nil)) (by decide +kernel)
private theorem row28408 : Covered 28408 28409 :=
  one (certified_pair (j:=28408) (d:=111) p12913594931 p12913595153 (by decide +kernel))
private theorem p67971073 : Nat.Prime 67971073 :=
  certified_prime (a:=5) (f:=[(2, 11), (3, 1), (13, 1), (23, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p23 (.cons p37 .nil))))) (by decide +kernel)
private theorem p12914503871 : Nat.Prime 12914503871 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (5, 1), (19, 1), (67971073, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p67971073 .nil)))) (by decide +kernel)
private theorem p75407 : Nat.Prime 75407 :=
  certified_prime (a:=5) (f:=[(2, 1), (37, 1), (1019, 1)]) (.cons p2 (.cons p37 (.cons p1019 .nil))) (by decide +kernel)
private theorem p3228626113 : Nat.Prime 3228626113 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1), (223, 1), (75407, 1)]) (.cons p2 (.cons p3 (.cons p223 (.cons p75407 .nil)))) (by decide +kernel)
private theorem p12914504453 : Nat.Prime 12914504453 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3228626113, 1)]) (.cons p2 (.cons p3228626113 .nil)) (by decide +kernel)
private theorem row28409 : Covered 28409 28410 :=
  one (certified_pair (j:=28409) (d:=291) p12914503871 p12914504453 (by decide +kernel))
private theorem p2550437 : Nat.Prime 2550437 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (79, 1), (1153, 1)]) (.cons p2 (.cons p7 (.cons p79 (.cons p1153 .nil)))) (by decide +kernel)
private theorem p12915412969 : Nat.Prime 12915412969 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 3), (3, 1), (211, 1), (2550437, 1)]) (.cons p2 (.cons p3 (.cons p211 (.cons p2550437 .nil)))) (by decide +kernel)
private theorem p230863 : Nat.Prime 230863 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (109, 1), (353, 1)]) (.cons p2 (.cons p3 (.cons p109 (.cons p353 .nil)))) (by decide +kernel)
private theorem p923453 : Nat.Prime 923453 :=
  certified_prime (a:=2) (f:=[(2, 2), (230863, 1)]) (.cons p2 (.cons p230863 .nil)) (by decide +kernel)
private theorem p12915413659 : Nat.Prime 12915413659 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 1), (3, 3), (7, 1), (37, 1), (923453, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p37 (.cons p923453 .nil))))) (by decide +kernel)
private theorem row28410 : Covered 28410 28411 :=
  one (certified_pair (j:=28410) (d:=345) p12915412969 p12915413659 (by decide +kernel))
private theorem p42487901 : Nat.Prime 42487901 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (7, 2), (13, 1), (23, 1), (29, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p23 (.cons p29 .nil)))))) (by decide +kernel)
private theorem p6458160953 : Nat.Prime 6458160953 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (19, 1), (42487901, 1)]) (.cons p2 (.cons p19 (.cons p42487901 .nil))) (by decide +kernel)
private theorem p12916321907 : Nat.Prime 12916321907 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (6458160953, 1)]) (.cons p2 (.cons p6458160953 .nil)) (by decide +kernel)
private theorem p30697 : Nat.Prime 30697 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (1279, 1)]) (.cons p2 (.cons p3 (.cons p1279 .nil))) (by decide +kernel)
private theorem p1657639 : Nat.Prime 1657639 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (30697, 1)]) (.cons p2 (.cons p3 (.cons p30697 .nil))) (by decide +kernel)
private theorem p12916323089 : Nat.Prime 12916323089 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (487, 1), (1657639, 1)]) (.cons p2 (.cons p487 (.cons p1657639 .nil))) (by decide +kernel)
private theorem row28411 : Covered 28411 28412 :=
  one (certified_pair (j:=28411) (d:=591) p12916321907 p12916323089 (by decide +kernel))
private theorem p14767 : Nat.Prime 14767 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (23, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p107 .nil)))) (by decide +kernel)
private theorem p2717129 : Nat.Prime 2717129 :=
  certified_prime (a:=3) (f:=[(2, 3), (23, 1), (14767, 1)]) (.cons p2 (.cons p23 (.cons p14767 .nil))) (by decide +kernel)
private theorem p12917231267 : Nat.Prime 12917231267 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (2377, 1), (2717129, 1)]) (.cons p2 (.cons p2377 (.cons p2717129 .nil))) (by decide +kernel)
private theorem p64793 : Nat.Prime 64793 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (13, 1), (89, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p89 .nil)))) (by decide +kernel)
private theorem p129587 : Nat.Prime 129587 :=
  certified_prime (a:=2) (f:=[(2, 1), (64793, 1)]) (.cons p2 (.cons p64793 .nil)) (by decide +kernel)
private theorem p12917232161 : Nat.Prime 12917232161 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 5), (5, 1), (7, 1), (89, 1), (129587, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p89 (.cons p129587 .nil))))) (by decide +kernel)
private theorem row28412 : Covered 28412 28413 :=
  one (certified_pair (j:=28412) (d:=447) p12917231267 p12917232161 (by decide +kernel))
private theorem p701 : Nat.Prime 701 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (7, 1)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p96739 : Nat.Prime 96739 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 1), (701, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p701 .nil)))) (by decide +kernel)
private theorem p20121713 : Nat.Prime 20121713 :=
  certified_prime (a:=3) (f:=[(2, 4), (13, 1), (96739, 1)]) (.cons p2 (.cons p13 (.cons p96739 .nil))) (by decide +kernel)
private theorem p12918139747 : Nat.Prime 12918139747 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (107, 1), (20121713, 1)]) (.cons p2 (.cons p3 (.cons p107 (.cons p20121713 .nil)))) (by decide +kernel)
private theorem p3461 : Nat.Prime 3461 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (173, 1)]) (.cons p2 (.cons p5 (.cons p173 .nil))) (by decide +kernel)
private theorem p560683 : Nat.Prime 560683 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 4), (3461, 1)]) (.cons p2 (.cons p3 (.cons p3461 .nil))) (by decide +kernel)
private theorem p2242733 : Nat.Prime 2242733 :=
  certified_prime (a:=2) (f:=[(2, 2), (560683, 1)]) (.cons p2 (.cons p560683 .nil)) (by decide +kernel)
private theorem p134563981 : Nat.Prime 134563981 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (2242733, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2242733 .nil)))) (by decide +kernel)
private theorem p12918142177 : Nat.Prime 12918142177 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 5), (3, 1), (134563981, 1)]) (.cons p2 (.cons p3 (.cons p134563981 .nil))) (by decide +kernel)
private theorem row28413 : Covered 28413 28414 :=
  one (certified_pair (j:=28413) (d:=1215) p12918139747 p12918142177 (by decide +kernel))
private theorem p6691 : Nat.Prime 6691 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (223, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p223 .nil)))) (by decide +kernel)
private theorem p4597 : Nat.Prime 4597 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (383, 1)]) (.cons p2 (.cons p3 (.cons p383 .nil))) (by decide +kernel)
private theorem p27583 : Nat.Prime 27583 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (4597, 1)]) (.cons p2 (.cons p3 (.cons p4597 .nil))) (by decide +kernel)
private theorem p12919049711 : Nat.Prime 12919049711 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (6691, 1), (27583, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p6691 (.cons p27583 .nil))))) (by decide +kernel)
private theorem p31271 : Nat.Prime 31271 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (53, 1), (59, 1)]) (.cons p2 (.cons p5 (.cons p53 (.cons p59 .nil)))) (by decide +kernel)
private theorem p12919050773 : Nat.Prime 12919050773 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (179, 1), (577, 1), (31271, 1)]) (.cons p2 (.cons p179 (.cons p577 (.cons p31271 .nil)))) (by decide +kernel)
private theorem row28414 : Covered 28414 28415 :=
  one (certified_pair (j:=28414) (d:=531) p12919049711 p12919050773 (by decide +kernel))
private theorem p691 : Nat.Prime 691 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 .nil)))) (by decide +kernel)
private theorem p160313 : Nat.Prime 160313 :=
  certified_prime (a:=3) (f:=[(2, 3), (29, 1), (691, 1)]) (.cons p2 (.cons p29 (.cons p691 .nil))) (by decide +kernel)
private theorem p961879 : Nat.Prime 961879 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (160313, 1)]) (.cons p2 (.cons p3 (.cons p160313 .nil))) (by decide +kernel)
private theorem p12919958729 : Nat.Prime 12919958729 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (23, 1), (73, 1), (961879, 1)]) (.cons p2 (.cons p23 (.cons p73 (.cons p961879 .nil)))) (by decide +kernel)
private theorem p56843 : Nat.Prime 56843 :=
  certified_prime (a:=2) (f:=[(2, 1), (97, 1), (293, 1)]) (.cons p2 (.cons p97 (.cons p293 .nil))) (by decide +kernel)
private theorem p10572799 : Nat.Prime 10572799 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (31, 1), (56843, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p56843 .nil)))) (by decide +kernel)
private theorem p12919960379 : Nat.Prime 12919960379 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (13, 1), (47, 1), (10572799, 1)]) (.cons p2 (.cons p13 (.cons p47 (.cons p10572799 .nil)))) (by decide +kernel)
private theorem row28415 : Covered 28415 28416 :=
  one (certified_pair (j:=28415) (d:=825) p12919958729 p12919960379 (by decide +kernel))
private theorem p2111 : Nat.Prime 2111 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (211, 1)]) (.cons p2 (.cons p5 (.cons p211 .nil))) (by decide +kernel)
private theorem p42221 : Nat.Prime 42221 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (2111, 1)]) (.cons p2 (.cons p5 (.cons p2111 .nil))) (by decide +kernel)
private theorem p84443 : Nat.Prime 84443 :=
  certified_prime (a:=2) (f:=[(2, 1), (42221, 1)]) (.cons p2 (.cons p42221 .nil)) (by decide +kernel)
private theorem p168887 : Nat.Prime 168887 :=
  certified_prime (a:=5) (f:=[(2, 1), (84443, 1)]) (.cons p2 (.cons p84443 .nil)) (by decide +kernel)
private theorem p12920868823 : Nat.Prime 12920868823 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (41, 1), (311, 1), (168887, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p311 (.cons p168887 .nil))))) (by decide +kernel)
private theorem p1289 : Nat.Prime 1289 :=
  certified_prime (a:=6) (f:=[(2, 3), (7, 1), (23, 1)]) (.cons p2 (.cons p7 (.cons p23 .nil))) (by decide +kernel)
private theorem p1489 : Nat.Prime 1489 :=
  certified_prime (a:=14) (f:=[(2, 4), (3, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p12920868973 : Nat.Prime 12920868973 :=
  certified_prime_with_fuel (fuel:=34) (a:=18) (f:=[(2, 2), (3, 2), (11, 1), (17, 1), (1289, 1), (1489, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 (.cons p1289 (.cons p1489 .nil)))))) (by decide +kernel)
private theorem row28416 : Covered 28416 28417 :=
  one (certified_pair (j:=28416) (d:=75) p12920868823 p12920868973 (by decide +kernel))
private theorem p3943 : Nat.Prime 3943 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (73, 1)]) (.cons p2 (.cons p3 (.cons p73 .nil))) (by decide +kernel)
private theorem p15773 : Nat.Prime 15773 :=
  certified_prime (a:=2) (f:=[(2, 2), (3943, 1)]) (.cons p2 (.cons p3943 .nil)) (by decide +kernel)
private theorem p31547 : Nat.Prime 31547 :=
  certified_prime (a:=2) (f:=[(2, 1), (15773, 1)]) (.cons p2 (.cons p15773 .nil)) (by decide +kernel)
private theorem p12921777389 : Nat.Prime 12921777389 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (13, 1), (7877, 1), (31547, 1)]) (.cons p2 (.cons p13 (.cons p7877 (.cons p31547 .nil)))) (by decide +kernel)
private theorem p23371 : Nat.Prime 23371 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (19, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p41 .nil))))) (by decide +kernel)
private theorem p276449 : Nat.Prime 276449 :=
  certified_prime (a:=3) (f:=[(2, 5), (53, 1), (163, 1)]) (.cons p2 (.cons p53 (.cons p163 .nil))) (by decide +kernel)
private theorem p12921779159 : Nat.Prime 12921779159 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (23371, 1), (276449, 1)]) (.cons p2 (.cons p23371 (.cons p276449 .nil))) (by decide +kernel)
private theorem row28417 : Covered 28417 28418 :=
  one (certified_pair (j:=28417) (d:=885) p12921777389 p12921779159 (by decide +kernel))
private theorem p3169 : Nat.Prime 3169 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p12922687637 : Nat.Prime 12922687637 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (37, 1), (59, 1), (467, 1), (3169, 1)]) (.cons p2 (.cons p37 (.cons p59 (.cons p467 (.cons p3169 .nil))))) (by decide +kernel)
private theorem p1217 : Nat.Prime 1217 :=
  certified_prime (a:=3) (f:=[(2, 6), (19, 1)]) (.cons p2 (.cons p19 .nil)) (by decide +kernel)
private theorem p408403 : Nat.Prime 408403 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (2521, 1)]) (.cons p2 (.cons p3 (.cons p2521 .nil))) (by decide +kernel)
private theorem p12922687727 : Nat.Prime 12922687727 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (13, 1), (1217, 1), (408403, 1)]) (.cons p2 (.cons p13 (.cons p1217 (.cons p408403 .nil)))) (by decide +kernel)
private theorem row28418 : Covered 28418 28419 :=
  one (certified_pair (j:=28418) (d:=45) p12922687637 p12922687727 (by decide +kernel))
private theorem p8761 : Nat.Prime 8761 :=
  certified_prime (a:=23) (f:=[(2, 3), (3, 1), (5, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p73 .nil)))) (by decide +kernel)
private theorem p52567 : Nat.Prime 52567 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (8761, 1)]) (.cons p2 (.cons p3 (.cons p8761 .nil))) (by decide +kernel)
private theorem p12923596951 : Nat.Prime 12923596951 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (3, 1), (5, 2), (11, 1), (149, 1), (52567, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p149 (.cons p52567 .nil)))))) (by decide +kernel)
private theorem p2593 : Nat.Prime 2593 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 4)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p5580137 : Nat.Prime 5580137 :=
  certified_prime (a:=3) (f:=[(2, 3), (269, 1), (2593, 1)]) (.cons p2 (.cons p269 (.cons p2593 .nil))) (by decide +kernel)
private theorem p12923597293 : Nat.Prime 12923597293 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (193, 1), (5580137, 1)]) (.cons p2 (.cons p3 (.cons p193 (.cons p5580137 .nil)))) (by decide +kernel)
private theorem row28419 : Covered 28419 28420 :=
  one (certified_pair (j:=28419) (d:=171) p12923596951 p12923597293 (by decide +kernel))
private theorem p1949 : Nat.Prime 1949 :=
  certified_prime (a:=2) (f:=[(2, 2), (487, 1)]) (.cons p2 (.cons p487 .nil)) (by decide +kernel)
private theorem p9109 : Nat.Prime 9109 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 2), (11, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p23 .nil)))) (by decide +kernel)
private theorem p12924505049 : Nat.Prime 12924505049 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (7, 1), (13, 1), (1949, 1), (9109, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p1949 (.cons p9109 .nil))))) (by decide +kernel)
private theorem p31151 : Nat.Prime 31151 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (7, 1), (89, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p89 .nil)))) (by decide +kernel)
private theorem p62303 : Nat.Prime 62303 :=
  certified_prime (a:=5) (f:=[(2, 1), (31151, 1)]) (.cons p2 (.cons p31151 .nil)) (by decide +kernel)
private theorem p103723 : Nat.Prime 103723 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (59, 1), (293, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p293 .nil)))) (by decide +kernel)
private theorem p12924508139 : Nat.Prime 12924508139 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (62303, 1), (103723, 1)]) (.cons p2 (.cons p62303 (.cons p103723 .nil))) (by decide +kernel)
private theorem row28420 : Covered 28420 28421 :=
  one (certified_pair (j:=28420) (d:=1545) p12924505049 p12924508139 (by decide +kernel))
private theorem p12925415957 : Nat.Prime 12925415957 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (113, 1), (139, 1), (409, 1), (503, 1)]) (.cons p2 (.cons p113 (.cons p139 (.cons p409 (.cons p503 .nil))))) (by decide +kernel)
private theorem p84299 : Nat.Prime 84299 :=
  certified_prime (a:=2) (f:=[(2, 1), (113, 1), (373, 1)]) (.cons p2 (.cons p113 (.cons p373 .nil))) (by decide +kernel)
private theorem p674393 : Nat.Prime 674393 :=
  certified_prime (a:=3) (f:=[(2, 3), (84299, 1)]) (.cons p2 (.cons p84299 .nil)) (by decide +kernel)
private theorem p12925416239 : Nat.Prime 12925416239 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (7, 1), (37, 2), (674393, 1)]) (.cons p2 (.cons p7 (.cons p37 (.cons p674393 .nil)))) (by decide +kernel)
private theorem row28421 : Covered 28421 28422 :=
  one (certified_pair (j:=28421) (d:=141) p12925415957 p12925416239 (by decide +kernel))
private theorem p1609 : Nat.Prime 1609 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p67 .nil))) (by decide +kernel)
private theorem p2564747 : Nat.Prime 2564747 :=
  certified_prime (a:=2) (f:=[(2, 1), (797, 1), (1609, 1)]) (.cons p2 (.cons p797 (.cons p1609 .nil))) (by decide +kernel)
private theorem p61553929 : Nat.Prime 61553929 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (2564747, 1)]) (.cons p2 (.cons p3 (.cons p2564747 .nil))) (by decide +kernel)
private theorem p12926325091 : Nat.Prime 12926325091 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (61553929, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p61553929 .nil))))) (by decide +kernel)
private theorem p2640181 : Nat.Prime 2640181 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (79, 1), (557, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p79 (.cons p557 .nil))))) (by decide +kernel)
private theorem p12926326177 : Nat.Prime 12926326177 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 5), (3, 2), (17, 1), (2640181, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p2640181 .nil)))) (by decide +kernel)
private theorem row28422 : Covered 28422 28423 :=
  one (certified_pair (j:=28422) (d:=543) p12926325091 p12926326177 (by decide +kernel))
private theorem p8863 : Nat.Prime 8863 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (211, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p211 .nil)))) (by decide +kernel)
private theorem p2003 : Nat.Prime 2003 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p4007 : Nat.Prime 4007 :=
  certified_prime (a:=5) (f:=[(2, 1), (2003, 1)]) (.cons p2 (.cons p2003 .nil)) (by decide +kernel)
private theorem p104183 : Nat.Prime 104183 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (4007, 1)]) (.cons p2 (.cons p13 (.cons p4007 .nil))) (by decide +kernel)
private theorem p12927235007 : Nat.Prime 12927235007 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 1), (8863, 1), (104183, 1)]) (.cons p2 (.cons p7 (.cons p8863 (.cons p104183 .nil)))) (by decide +kernel)
private theorem p33317617 : Nat.Prime 33317617 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (23, 1), (103, 1), (293, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p103 (.cons p293 .nil))))) (by decide +kernel)
private theorem p12927235397 : Nat.Prime 12927235397 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (97, 1), (33317617, 1)]) (.cons p2 (.cons p97 (.cons p33317617 .nil))) (by decide +kernel)
private theorem row28423 : Covered 28423 28424 :=
  one (certified_pair (j:=28423) (d:=195) p12927235007 p12927235397 (by decide +kernel))
private theorem p940913 : Nat.Prime 940913 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (31, 1), (271, 1)]) (.cons p2 (.cons p7 (.cons p31 (.cons p271 .nil)))) (by decide +kernel)
private theorem p1292814463 : Nat.Prime 1292814463 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (229, 1), (940913, 1)]) (.cons p2 (.cons p3 (.cons p229 (.cons p940913 .nil)))) (by decide +kernel)
private theorem p12928144631 : Nat.Prime 12928144631 :=
  certified_prime_with_fuel (fuel:=34) (a:=29) (f:=[(2, 1), (5, 1), (1292814463, 1)]) (.cons p2 (.cons p5 (.cons p1292814463 .nil))) (by decide +kernel)
private theorem p1381 : Nat.Prime 1381 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 .nil)))) (by decide +kernel)
private theorem p701549 : Nat.Prime 701549 :=
  certified_prime (a:=2) (f:=[(2, 2), (127, 1), (1381, 1)]) (.cons p2 (.cons p127 (.cons p1381 .nil))) (by decide +kernel)
private theorem p12928144973 : Nat.Prime 12928144973 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (17, 1), (271, 1), (701549, 1)]) (.cons p2 (.cons p17 (.cons p271 (.cons p701549 .nil)))) (by decide +kernel)
private theorem row28424 : Covered 28424 28425 :=
  one (certified_pair (j:=28424) (d:=171) p12928144631 p12928144973 (by decide +kernel))
private theorem p45763 : Nat.Prime 45763 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (29, 1), (263, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p263 .nil)))) (by decide +kernel)
private theorem p1811 : Nat.Prime 1811 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (181, 1)]) (.cons p2 (.cons p5 (.cons p181 .nil))) (by decide +kernel)
private theorem p47087 : Nat.Prime 47087 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (1811, 1)]) (.cons p2 (.cons p13 (.cons p1811 .nil))) (by decide +kernel)
private theorem p12929054287 : Nat.Prime 12929054287 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (3, 1), (45763, 1), (47087, 1)]) (.cons p2 (.cons p3 (.cons p45763 (.cons p47087 .nil)))) (by decide +kernel)
private theorem p7793 : Nat.Prime 7793 :=
  certified_prime (a:=3) (f:=[(2, 4), (487, 1)]) (.cons p2 (.cons p487 .nil)) (by decide +kernel)
private theorem p12929054581 : Nat.Prime 12929054581 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (13, 1), (709, 1), (7793, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p709 (.cons p7793 .nil)))))) (by decide +kernel)
private theorem row28425 : Covered 28425 28426 :=
  one (certified_pair (j:=28425) (d:=147) p12929054287 p12929054581 (by decide +kernel))
private theorem p2339 : Nat.Prime 2339 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (167, 1)]) (.cons p2 (.cons p7 (.cons p167 .nil))) (by decide +kernel)
private theorem p1381997 : Nat.Prime 1381997 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (11, 1), (641, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p641 .nil)))) (by decide +kernel)
private theorem p12929963933 : Nat.Prime 12929963933 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (2339, 1), (1381997, 1)]) (.cons p2 (.cons p2339 (.cons p1381997 .nil))) (by decide +kernel)
private theorem p92809 : Nat.Prime 92809 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 2), (1289, 1)]) (.cons p2 (.cons p3 (.cons p1289 .nil))) (by decide +kernel)
private theorem p12929964263 : Nat.Prime 12929964263 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (41, 1), (1699, 1), (92809, 1)]) (.cons p2 (.cons p41 (.cons p1699 (.cons p92809 .nil)))) (by decide +kernel)
private theorem row28426 : Covered 28426 28427 :=
  one (certified_pair (j:=28426) (d:=165) p12929963933 p12929964263 (by decide +kernel))
private theorem p5039 : Nat.Prime 5039 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 1), (229, 1)]) (.cons p2 (.cons p11 (.cons p229 .nil))) (by decide +kernel)
private theorem p10079 : Nat.Prime 10079 :=
  certified_prime (a:=11) (f:=[(2, 1), (5039, 1)]) (.cons p2 (.cons p5039 .nil)) (by decide +kernel)
private theorem p12930873209 : Nat.Prime 12930873209 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (11, 1), (61, 1), (239, 1), (10079, 1)]) (.cons p2 (.cons p11 (.cons p61 (.cons p239 (.cons p10079 .nil))))) (by decide +kernel)
private theorem p1423 : Nat.Prime 1423 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (79, 1)]) (.cons p2 (.cons p3 (.cons p79 .nil))) (by decide +kernel)
private theorem p5693 : Nat.Prime 5693 :=
  certified_prime (a:=2) (f:=[(2, 2), (1423, 1)]) (.cons p2 (.cons p1423 .nil)) (by decide +kernel)
private theorem p592073 : Nat.Prime 592073 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (5693, 1)]) (.cons p2 (.cons p13 (.cons p5693 .nil))) (by decide +kernel)
private theorem p230908471 : Nat.Prime 230908471 :=
  certified_prime (a:=21) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (592073, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p592073 .nil))))) (by decide +kernel)
private theorem p6465437189 : Nat.Prime 6465437189 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (230908471, 1)]) (.cons p2 (.cons p7 (.cons p230908471 .nil))) (by decide +kernel)
private theorem p12930874379 : Nat.Prime 12930874379 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (6465437189, 1)]) (.cons p2 (.cons p6465437189 .nil)) (by decide +kernel)
private theorem row28427 : Covered 28427 28428 :=
  one (certified_pair (j:=28427) (d:=585) p12930873209 p12930874379 (by decide +kernel))
private theorem p5653 : Nat.Prime 5653 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (157, 1)]) (.cons p2 (.cons p3 (.cons p157 .nil))) (by decide +kernel)
private theorem p22613 : Nat.Prime 22613 :=
  certified_prime (a:=2) (f:=[(2, 2), (5653, 1)]) (.cons p2 (.cons p5653 .nil)) (by decide +kernel)
private theorem p316583 : Nat.Prime 316583 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (22613, 1)]) (.cons p2 (.cons p7 (.cons p22613 .nil))) (by decide +kernel)
private theorem p23427143 : Nat.Prime 23427143 :=
  certified_prime (a:=5) (f:=[(2, 1), (37, 1), (316583, 1)]) (.cons p2 (.cons p37 (.cons p316583 .nil))) (by decide +kernel)
private theorem p46854287 : Nat.Prime 46854287 :=
  certified_prime (a:=5) (f:=[(2, 1), (23427143, 1)]) (.cons p2 (.cons p23427143 .nil)) (by decide +kernel)
private theorem p12931783213 : Nat.Prime 12931783213 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (23, 1), (46854287, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p46854287 .nil)))) (by decide +kernel)
private theorem p20526641 : Nat.Prime 20526641 :=
  certified_prime (a:=6) (f:=[(2, 4), (5, 1), (379, 1), (677, 1)]) (.cons p2 (.cons p5 (.cons p379 (.cons p677 .nil)))) (by decide +kernel)
private theorem p12931783831 : Nat.Prime 12931783831 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (7, 1), (20526641, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p20526641 .nil))))) (by decide +kernel)
private theorem row28428 : Covered 28428 28429 :=
  one (certified_pair (j:=28428) (d:=309) p12931783213 p12931783831 (by decide +kernel))
private theorem p18143 : Nat.Prime 18143 :=
  certified_prime (a:=5) (f:=[(2, 1), (47, 1), (193, 1)]) (.cons p2 (.cons p47 (.cons p193 .nil))) (by decide +kernel)
private theorem p12932693261 : Nat.Prime 12932693261 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 2), (5, 1), (29, 1), (1229, 1), (18143, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p1229 (.cons p18143 .nil))))) (by decide +kernel)
private theorem p346721 : Nat.Prime 346721 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (11, 1), (197, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p197 .nil)))) (by decide +kernel)
private theorem p6466346651 : Nat.Prime 6466346651 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 2), (373, 1), (346721, 1)]) (.cons p2 (.cons p5 (.cons p373 (.cons p346721 .nil)))) (by decide +kernel)
private theorem p12932693303 : Nat.Prime 12932693303 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (6466346651, 1)]) (.cons p2 (.cons p6466346651 .nil)) (by decide +kernel)
private theorem row28429 : Covered 28429 28430 :=
  one (certified_pair (j:=28429) (d:=21) p12932693261 p12932693303 (by decide +kernel))
private theorem p88237 : Nat.Prime 88237 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (19, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p43 .nil)))) (by decide +kernel)
private theorem p12933602987 : Nat.Prime 12933602987 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (83, 1), (883, 1), (88237, 1)]) (.cons p2 (.cons p83 (.cons p883 (.cons p88237 .nil)))) (by decide +kernel)
private theorem p750209 : Nat.Prime 750209 :=
  certified_prime (a:=3) (f:=[(2, 7), (5861, 1)]) (.cons p2 (.cons p5861 .nil)) (by decide +kernel)
private theorem p12933603161 : Nat.Prime 12933603161 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 1), (431, 1), (750209, 1)]) (.cons p2 (.cons p5 (.cons p431 (.cons p750209 .nil)))) (by decide +kernel)
private theorem row28430 : Covered 28430 28431 :=
  one (certified_pair (j:=28430) (d:=87) p12933602987 p12933603161 (by decide +kernel))
private theorem p3361 : Nat.Prime 3361 :=
  certified_prime (a:=22) (f:=[(2, 5), (3, 1), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p16879 : Nat.Prime 16879 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (29, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p97 .nil)))) (by decide +kernel)
private theorem p12934512733 : Nat.Prime 12934512733 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (19, 1), (3361, 1), (16879, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p3361 (.cons p16879 .nil))))) (by decide +kernel)
private theorem p457 : Nat.Prime 457 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p19 .nil))) (by decide +kernel)
private theorem p196549 : Nat.Prime 196549 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (1489, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p1489 .nil)))) (by decide +kernel)
private theorem p786197 : Nat.Prime 786197 :=
  certified_prime (a:=2) (f:=[(2, 2), (196549, 1)]) (.cons p2 (.cons p196549 .nil)) (by decide +kernel)
private theorem p718584059 : Nat.Prime 718584059 :=
  certified_prime (a:=2) (f:=[(2, 1), (457, 1), (786197, 1)]) (.cons p2 (.cons p457 (.cons p786197 .nil))) (by decide +kernel)
private theorem p12934513063 : Nat.Prime 12934513063 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (3, 2), (718584059, 1)]) (.cons p2 (.cons p3 (.cons p718584059 .nil))) (by decide +kernel)
private theorem row28431 : Covered 28431 28432 :=
  one (certified_pair (j:=28431) (d:=165) p12934512733 p12934513063 (by decide +kernel))
private theorem p5641 : Nat.Prime 5641 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 1), (5, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p47 .nil)))) (by decide +kernel)
private theorem p573277 : Nat.Prime 573277 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (11, 1), (43, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p43 (.cons p101 .nil))))) (by decide +kernel)
private theorem p12935422229 : Nat.Prime 12935422229 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5641, 1), (573277, 1)]) (.cons p2 (.cons p5641 (.cons p573277 .nil))) (by decide +kernel)
private theorem p417541 : Nat.Prime 417541 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (6959, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p6959 .nil)))) (by decide +kernel)
private theorem p4175411 : Nat.Prime 4175411 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (417541, 1)]) (.cons p2 (.cons p5 (.cons p417541 .nil))) (by decide +kernel)
private theorem p12935423279 : Nat.Prime 12935423279 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (1549, 1), (4175411, 1)]) (.cons p2 (.cons p1549 (.cons p4175411 .nil))) (by decide +kernel)
private theorem row28432 : Covered 28432 28433 :=
  one (certified_pair (j:=28432) (d:=525) p12935422229 p12935423279 (by decide +kernel))
private theorem p2062553 : Nat.Prime 2062553 :=
  certified_prime (a:=3) (f:=[(2, 3), (311, 1), (829, 1)]) (.cons p2 (.cons p311 (.cons p829 .nil))) (by decide +kernel)
private theorem p12936332417 : Nat.Prime 12936332417 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 7), (7, 2), (2062553, 1)]) (.cons p2 (.cons p7 (.cons p2062553 .nil))) (by decide +kernel)
private theorem p174815309 : Nat.Prime 174815309 :=
  certified_prime (a:=2) (f:=[(2, 2), (41, 1), (79, 1), (103, 1), (131, 1)]) (.cons p2 (.cons p41 (.cons p79 (.cons p103 (.cons p131 .nil))))) (by decide +kernel)
private theorem p12936332867 : Nat.Prime 12936332867 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (37, 1), (174815309, 1)]) (.cons p2 (.cons p37 (.cons p174815309 .nil))) (by decide +kernel)
private theorem row28433 : Covered 28433 28434 :=
  one (certified_pair (j:=28433) (d:=225) p12936332417 p12936332867 (by decide +kernel))
private theorem p82931041 : Nat.Prime 82931041 :=
  certified_prime (a:=13) (f:=[(2, 5), (3, 8), (5, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p79 .nil)))) (by decide +kernel)
private theorem p12937242397 : Nat.Prime 12937242397 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 2), (3, 1), (13, 1), (82931041, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p82931041 .nil)))) (by decide +kernel)
private theorem p1565873 : Nat.Prime 1565873 :=
  certified_prime (a:=5) (f:=[(2, 4), (7, 1), (11, 1), (31, 1), (41, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p31 (.cons p41 .nil))))) (by decide +kernel)
private theorem p12937242727 : Nat.Prime 12937242727 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 5), (17, 1), (1565873, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p1565873 .nil)))) (by decide +kernel)
private theorem row28434 : Covered 28434 28435 :=
  one (certified_pair (j:=28434) (d:=165) p12937242397 p12937242727 (by decide +kernel))
private theorem p1171 : Nat.Prime 1171 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p42157 : Nat.Prime 42157 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (1171, 1)]) (.cons p2 (.cons p3 (.cons p1171 .nil))) (by decide +kernel)
private theorem p12938151929 : Nat.Prime 12938151929 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (13, 2), (227, 1), (42157, 1)]) (.cons p2 (.cons p13 (.cons p227 (.cons p42157 .nil)))) (by decide +kernel)
private theorem p977 : Nat.Prime 977 :=
  certified_prime (a:=3) (f:=[(2, 4), (61, 1)]) (.cons p2 (.cons p61 .nil)) (by decide +kernel)
private theorem p63667 : Nat.Prime 63667 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 5), (131, 1)]) (.cons p2 (.cons p3 (.cons p131 .nil))) (by decide +kernel)
private theorem p497621273 : Nat.Prime 497621273 :=
  certified_prime (a:=3) (f:=[(2, 3), (977, 1), (63667, 1)]) (.cons p2 (.cons p977 (.cons p63667 .nil))) (by decide +kernel)
private theorem p12938153099 : Nat.Prime 12938153099 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (13, 1), (497621273, 1)]) (.cons p2 (.cons p13 (.cons p497621273 .nil))) (by decide +kernel)
private theorem row28435 : Covered 28435 28436 :=
  one (certified_pair (j:=28435) (d:=585) p12938151929 p12938153099 (by decide +kernel))
private theorem p71161 : Nat.Prime 71161 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (5, 1), (593, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p593 .nil)))) (by decide +kernel)
private theorem p12939062309 : Nat.Prime 12939062309 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (131, 1), (347, 1), (71161, 1)]) (.cons p2 (.cons p131 (.cons p347 (.cons p71161 .nil)))) (by decide +kernel)
private theorem p550177 : Nat.Prime 550177 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (11, 1), (521, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p521 .nil)))) (by decide +kernel)
private theorem p12939062687 : Nat.Prime 12939062687 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (11, 1), (1069, 1), (550177, 1)]) (.cons p2 (.cons p11 (.cons p1069 (.cons p550177 .nil)))) (by decide +kernel)
private theorem row28436 : Covered 28436 28437 :=
  one (certified_pair (j:=28436) (d:=189) p12939062309 p12939062687 (by decide +kernel))
private theorem p425713 : Nat.Prime 425713 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (7, 2), (181, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p181 .nil)))) (by decide +kernel)
private theorem p12939972349 : Nat.Prime 12939972349 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 2), (3, 1), (17, 1), (149, 1), (425713, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p149 (.cons p425713 .nil))))) (by decide +kernel)
private theorem p741121 : Nat.Prime 741121 :=
  certified_prime (a:=7) (f:=[(2, 8), (3, 1), (5, 1), (193, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p193 .nil)))) (by decide +kernel)
private theorem p718887371 : Nat.Prime 718887371 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (97, 1), (741121, 1)]) (.cons p2 (.cons p5 (.cons p97 (.cons p741121 .nil)))) (by decide +kernel)
private theorem p12939972679 : Nat.Prime 12939972679 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (718887371, 1)]) (.cons p2 (.cons p3 (.cons p718887371 .nil))) (by decide +kernel)
private theorem row28437 : Covered 28437 28438 :=
  one (certified_pair (j:=28437) (d:=165) p12939972349 p12939972679 (by decide +kernel))
private theorem p14127601 : Nat.Prime 14127601 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 2), (61, 1), (193, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p61 (.cons p193 .nil))))) (by decide +kernel)
private theorem p12940882517 : Nat.Prime 12940882517 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (229, 1), (14127601, 1)]) (.cons p2 (.cons p229 (.cons p14127601 .nil))) (by decide +kernel)
private theorem p937 : Nat.Prime 937 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p9371 : Nat.Prime 9371 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (937, 1)]) (.cons p2 (.cons p5 (.cons p937 .nil))) (by decide +kernel)
private theorem p18743 : Nat.Prime 18743 :=
  certified_prime (a:=5) (f:=[(2, 1), (9371, 1)]) (.cons p2 (.cons p9371 .nil)) (by decide +kernel)
private theorem p112459 : Nat.Prime 112459 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (18743, 1)]) (.cons p2 (.cons p3 (.cons p18743 .nil))) (by decide +kernel)
private theorem p26090489 : Nat.Prime 26090489 :=
  certified_prime (a:=3) (f:=[(2, 3), (29, 1), (112459, 1)]) (.cons p2 (.cons p29 (.cons p112459 .nil))) (by decide +kernel)
private theorem p208723913 : Nat.Prime 208723913 :=
  certified_prime (a:=3) (f:=[(2, 3), (26090489, 1)]) (.cons p2 (.cons p26090489 .nil)) (by decide +kernel)
private theorem p12940882607 : Nat.Prime 12940882607 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (31, 1), (208723913, 1)]) (.cons p2 (.cons p31 (.cons p208723913 .nil))) (by decide +kernel)
private theorem row28438 : Covered 28438 28439 :=
  one (certified_pair (j:=28438) (d:=45) p12940882517 p12940882607 (by decide +kernel))
private theorem p262511 : Nat.Prime 262511 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (26251, 1)]) (.cons p2 (.cons p5 (.cons p26251 .nil))) (by decide +kernel)
private theorem p76128191 : Nat.Prime 76128191 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 1), (29, 1), (262511, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p262511 .nil)))) (by decide +kernel)
private theorem p12941792471 : Nat.Prime 12941792471 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (5, 1), (17, 1), (76128191, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p76128191 .nil)))) (by decide +kernel)
private theorem p8467 : Nat.Prime 8467 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (17, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p83 .nil)))) (by decide +kernel)
private theorem p152407 : Nat.Prime 152407 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (8467, 1)]) (.cons p2 (.cons p3 (.cons p8467 .nil))) (by decide +kernel)
private theorem p12941792813 : Nat.Prime 12941792813 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 2), (13, 1), (23, 1), (71, 1), (152407, 1)]) (.cons p2 (.cons p13 (.cons p23 (.cons p71 (.cons p152407 .nil))))) (by decide +kernel)
private theorem row28439 : Covered 28439 28440 :=
  one (certified_pair (j:=28439) (d:=171) p12941792471 p12941792813 (by decide +kernel))
private theorem p2029 : Nat.Prime 2029 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 2)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p8117 : Nat.Prime 8117 :=
  certified_prime (a:=2) (f:=[(2, 2), (2029, 1)]) (.cons p2 (.cons p2029 .nil)) (by decide +kernel)
private theorem p12942702607 : Nat.Prime 12942702607 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (19, 1), (71, 1), (197, 1), (8117, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p71 (.cons p197 (.cons p8117 .nil)))))) (by decide +kernel)
private theorem p6793 : Nat.Prime 6793 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (283, 1)]) (.cons p2 (.cons p3 (.cons p283 .nil))) (by decide +kernel)
private theorem p12942702901 : Nat.Prime 12942702901 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 2), (5, 2), (29, 1), (73, 1), (6793, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p73 (.cons p6793 .nil)))))) (by decide +kernel)
private theorem row28440 : Covered 28440 28441 :=
  one (certified_pair (j:=28440) (d:=147) p12942702607 p12942702901 (by decide +kernel))
private theorem p12943612697 : Nat.Prime 12943612697 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (7, 1), (211, 1), (613, 1), (1787, 1)]) (.cons p2 (.cons p7 (.cons p211 (.cons p613 (.cons p1787 .nil))))) (by decide +kernel)
private theorem p12943613099 : Nat.Prime 12943613099 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (13, 1), (677, 1), (701, 1), (1049, 1)]) (.cons p2 (.cons p13 (.cons p677 (.cons p701 (.cons p1049 .nil))))) (by decide +kernel)
private theorem row28441 : Covered 28441 28442 :=
  one (certified_pair (j:=28441) (d:=201) p12943612697 p12943613099 (by decide +kernel))
private theorem p32413 : Nat.Prime 32413 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (37, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p73 .nil)))) (by decide +kernel)
private theorem p194479 : Nat.Prime 194479 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (32413, 1)]) (.cons p2 (.cons p3 (.cons p32413 .nil))) (by decide +kernel)
private theorem p497866241 : Nat.Prime 497866241 :=
  certified_prime (a:=13) (f:=[(2, 9), (5, 1), (194479, 1)]) (.cons p2 (.cons p5 (.cons p194479 .nil))) (by decide +kernel)
private theorem p12944522267 : Nat.Prime 12944522267 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (13, 1), (497866241, 1)]) (.cons p2 (.cons p13 (.cons p497866241 .nil))) (by decide +kernel)
private theorem p316957 : Nat.Prime 316957 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (61, 1), (433, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p433 .nil)))) (by decide +kernel)
private theorem p12944523881 : Nat.Prime 12944523881 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 1), (1021, 1), (316957, 1)]) (.cons p2 (.cons p5 (.cons p1021 (.cons p316957 .nil)))) (by decide +kernel)
private theorem row28442 : Covered 28442 28443 :=
  one (certified_pair (j:=28442) (d:=807) p12944522267 p12944523881 (by decide +kernel))
private theorem p8806417 : Nat.Prime 8806417 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (271, 1), (677, 1)]) (.cons p2 (.cons p3 (.cons p271 (.cons p677 .nil)))) (by decide +kernel)
private theorem p12945432991 : Nat.Prime 12945432991 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (7, 2), (8806417, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p8806417 .nil))))) (by decide +kernel)
private theorem p11657 : Nat.Prime 11657 :=
  certified_prime (a:=3) (f:=[(2, 3), (31, 1), (47, 1)]) (.cons p2 (.cons p31 (.cons p47 .nil))) (by decide +kernel)
private theorem p1492097 : Nat.Prime 1492097 :=
  certified_prime (a:=3) (f:=[(2, 7), (11657, 1)]) (.cons p2 (.cons p11657 .nil)) (by decide +kernel)
private theorem p12945433573 : Nat.Prime 12945433573 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 2), (3, 2), (241, 1), (1492097, 1)]) (.cons p2 (.cons p3 (.cons p241 (.cons p1492097 .nil)))) (by decide +kernel)
private theorem row28443 : Covered 28443 28444 :=
  one (certified_pair (j:=28443) (d:=291) p12945432991 p12945433573 (by decide +kernel))
private theorem p1063 : Nat.Prime 1063 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (59, 1)]) (.cons p2 (.cons p3 (.cons p59 .nil))) (by decide +kernel)
private theorem p20231 : Nat.Prime 20231 :=
  certified_prime (a:=29) (f:=[(2, 1), (5, 1), (7, 1), (17, 2)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p12946342907 : Nat.Prime 12946342907 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (43, 1), (1063, 1), (20231, 1)]) (.cons p2 (.cons p7 (.cons p43 (.cons p1063 (.cons p20231 .nil))))) (by decide +kernel)
private theorem p159563 : Nat.Prime 159563 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (17, 1), (19, 2)]) (.cons p2 (.cons p13 (.cons p17 (.cons p19 .nil)))) (by decide +kernel)
private theorem p319127 : Nat.Prime 319127 :=
  certified_prime (a:=5) (f:=[(2, 1), (159563, 1)]) (.cons p2 (.cons p159563 .nil)) (by decide +kernel)
private theorem p12946344137 : Nat.Prime 12946344137 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (11, 1), (461, 1), (319127, 1)]) (.cons p2 (.cons p11 (.cons p461 (.cons p319127 .nil)))) (by decide +kernel)
private theorem row28444 : Covered 28444 28445 :=
  one (certified_pair (j:=28444) (d:=615) p12946342907 p12946344137 (by decide +kernel))
private theorem p1013 : Nat.Prime 1013 :=
  certified_prime (a:=3) (f:=[(2, 2), (11, 1), (23, 1)]) (.cons p2 (.cons p11 (.cons p23 .nil))) (by decide +kernel)
private theorem p12157 : Nat.Prime 12157 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1013, 1)]) (.cons p2 (.cons p3 (.cons p1013 .nil))) (by decide +kernel)
private theorem p12947253629 : Nat.Prime 12947253629 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (181, 1), (1471, 1), (12157, 1)]) (.cons p2 (.cons p181 (.cons p1471 (.cons p12157 .nil)))) (by decide +kernel)
private theorem p4603 : Nat.Prime 4603 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p59 .nil)))) (by decide +kernel)
private theorem p82729 : Nat.Prime 82729 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 3), (383, 1)]) (.cons p2 (.cons p3 (.cons p383 .nil))) (by decide +kernel)
private theorem p12947253959 : Nat.Prime 12947253959 :=
  certified_prime_with_fuel (fuel:=34) (a:=19) (f:=[(2, 1), (17, 1), (4603, 1), (82729, 1)]) (.cons p2 (.cons p17 (.cons p4603 (.cons p82729 .nil)))) (by decide +kernel)
private theorem row28445 : Covered 28445 28446 :=
  one (certified_pair (j:=28445) (d:=165) p12947253629 p12947253959 (by decide +kernel))
private theorem p1459 : Nat.Prime 1459 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 6)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p102763207 : Nat.Prime 102763207 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (13, 1), (43, 1), (1459, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p43 (.cons p1459 .nil)))))) (by decide +kernel)
private theorem p12948164083 : Nat.Prime 12948164083 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (3, 2), (7, 1), (102763207, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p102763207 .nil)))) (by decide +kernel)
private theorem p3167 : Nat.Prime 3167 :=
  certified_prime (a:=5) (f:=[(2, 1), (1583, 1)]) (.cons p2 (.cons p1583 .nil)) (by decide +kernel)
private theorem p266029 : Nat.Prime 266029 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (7, 1), (3167, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p3167 .nil)))) (by decide +kernel)
private theorem p20750263 : Nat.Prime 20750263 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (266029, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p266029 .nil)))) (by decide +kernel)
private theorem p12948164113 : Nat.Prime 12948164113 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 4), (3, 1), (13, 1), (20750263, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p20750263 .nil)))) (by decide +kernel)
private theorem row28446 : Covered 28446 28447 :=
  one (certified_pair (j:=28446) (d:=15) p12948164083 p12948164113 (by decide +kernel))
private theorem p38085511 : Nat.Prime 38085511 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 1), (5, 1), (47, 1), (27011, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p47 (.cons p27011 .nil))))) (by decide +kernel)
private theorem p12949073741 : Nat.Prime 12949073741 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 2), (5, 1), (17, 1), (38085511, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p38085511 .nil)))) (by decide +kernel)
private theorem p172871 : Nat.Prime 172871 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 1), (59, 1), (293, 1)]) (.cons p2 (.cons p5 (.cons p59 (.cons p293 .nil)))) (by decide +kernel)
private theorem p12949075127 : Nat.Prime 12949075127 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (13, 1), (43, 1), (67, 1), (172871, 1)]) (.cons p2 (.cons p13 (.cons p43 (.cons p67 (.cons p172871 .nil))))) (by decide +kernel)
private theorem row28447 : Covered 28447 28448 :=
  one (certified_pair (j:=28447) (d:=693) p12949073741 p12949075127 (by decide +kernel))
private theorem p3191 : Nat.Prime 3191 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (11, 1), (29, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p29 .nil)))) (by decide +kernel)
private theorem p1014571 : Nat.Prime 1014571 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (11273, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11273 .nil)))) (by decide +kernel)
private theorem p6474992123 : Nat.Prime 6474992123 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3191, 1), (1014571, 1)]) (.cons p2 (.cons p3191 (.cons p1014571 .nil))) (by decide +kernel)
private theorem p12949984247 : Nat.Prime 12949984247 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (6474992123, 1)]) (.cons p2 (.cons p6474992123 .nil)) (by decide +kernel)
private theorem p953 : Nat.Prime 953 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (17, 1)]) (.cons p2 (.cons p7 (.cons p17 .nil))) (by decide +kernel)
private theorem p44119 : Nat.Prime 44119 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (19, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p43 .nil)))) (by decide +kernel)
private theorem p12949985357 : Nat.Prime 12949985357 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (11, 1), (953, 1), (44119, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p953 (.cons p44119 .nil))))) (by decide +kernel)
private theorem row28448 : Covered 28448 28449 :=
  one (certified_pair (j:=28448) (d:=555) p12949984247 p12949985357 (by decide +kernel))
private theorem p12950894911 : Nat.Prime 12950894911 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (3, 1), (5, 1), (601, 1), (677, 1), (1061, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p601 (.cons p677 (.cons p1061 .nil)))))) (by decide +kernel)
private theorem p372409 : Nat.Prime 372409 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (59, 1), (263, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p263 .nil)))) (by decide +kernel)
private theorem p119915699 : Nat.Prime 119915699 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (23, 1), (372409, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p372409 .nil)))) (by decide +kernel)
private theorem p12950895493 : Nat.Prime 12950895493 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 3), (119915699, 1)]) (.cons p2 (.cons p3 (.cons p119915699 .nil))) (by decide +kernel)
private theorem row28449 : Covered 28449 28450 :=
  one (certified_pair (j:=28449) (d:=291) p12950894911 p12950895493 (by decide +kernel))
private theorem p5711 : Nat.Prime 5711 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 1), (571, 1)]) (.cons p2 (.cons p5 (.cons p571 .nil))) (by decide +kernel)
private theorem p12951805571 : Nat.Prime 12951805571 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (53, 1), (389, 1), (5711, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p53 (.cons p389 (.cons p5711 .nil)))))) (by decide +kernel)
private theorem p2662789 : Nat.Prime 2662789 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (59, 1), (3761, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p3761 .nil)))) (by decide +kernel)
private theorem p12951805697 : Nat.Prime 12951805697 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 8), (19, 1), (2662789, 1)]) (.cons p2 (.cons p19 (.cons p2662789 .nil))) (by decide +kernel)
private theorem row28450 : Covered 28450 28451 :=
  one (certified_pair (j:=28450) (d:=63) p12951805571 p12951805697 (by decide +kernel))
private theorem p121321 : Nat.Prime 121321 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 2), (5, 1), (337, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p337 .nil)))) (by decide +kernel)
private theorem p22565707 : Nat.Prime 22565707 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (31, 1), (121321, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p121321 .nil)))) (by decide +kernel)
private theorem p12952715819 : Nat.Prime 12952715819 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (41, 1), (22565707, 1)]) (.cons p2 (.cons p7 (.cons p41 (.cons p22565707 .nil)))) (by decide +kernel)
private theorem p9045193 : Nat.Prime 9045193 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (13, 1), (53, 1), (547, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p53 (.cons p547 .nil))))) (by decide +kernel)
private theorem p12952716377 : Nat.Prime 12952716377 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (179, 1), (9045193, 1)]) (.cons p2 (.cons p179 (.cons p9045193 .nil))) (by decide +kernel)
private theorem row28451 : Covered 28451 28452 :=
  one (certified_pair (j:=28451) (d:=279) p12952715819 p12952716377 (by decide +kernel))
private theorem p13409551 : Nat.Prime 13409551 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (5, 2), (7, 1), (11, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p43 .nil)))))) (by decide +kernel)
private theorem p12953626267 : Nat.Prime 12953626267 :=
  certified_prime_with_fuel (fuel:=34) (a:=17) (f:=[(2, 1), (3, 1), (7, 1), (23, 1), (13409551, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 (.cons p13409551 .nil))))) (by decide +kernel)
private theorem p12953626921 : Nat.Prime 12953626921 :=
  certified_prime_with_fuel (fuel:=34) (a:=17) (f:=[(2, 3), (3, 4), (5, 1), (13, 2), (41, 1), (577, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p41 (.cons p577 .nil)))))) (by decide +kernel)
private theorem row28452 : Covered 28452 28453 :=
  one (certified_pair (j:=28452) (d:=327) p12953626267 p12953626921 (by decide +kernel))
private theorem p9814043 : Nat.Prime 9814043 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (31, 1), (22613, 1)]) (.cons p2 (.cons p7 (.cons p31 (.cons p22613 .nil)))) (by decide +kernel)
private theorem p588842581 : Nat.Prime 588842581 :=
  certified_prime (a:=13) (f:=[(2, 2), (3, 1), (5, 1), (9814043, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p9814043 .nil)))) (by decide +kernel)
private theorem p12954536783 : Nat.Prime 12954536783 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (11, 1), (588842581, 1)]) (.cons p2 (.cons p11 (.cons p588842581 .nil))) (by decide +kernel)
private theorem p327797 : Nat.Prime 327797 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (23, 1), (509, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p509 .nil)))) (by decide +kernel)
private theorem p647726873 : Nat.Prime 647726873 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (19, 1), (327797, 1)]) (.cons p2 (.cons p13 (.cons p19 (.cons p327797 .nil)))) (by decide +kernel)
private theorem p12954537461 : Nat.Prime 12954537461 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 2), (5, 1), (647726873, 1)]) (.cons p2 (.cons p5 (.cons p647726873 .nil))) (by decide +kernel)
private theorem row28453 : Covered 28453 28454 :=
  one (certified_pair (j:=28453) (d:=339) p12954536783 p12954537461 (by decide +kernel))
private theorem p4019 : Nat.Prime 4019 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (41, 1)]) (.cons p2 (.cons p7 (.cons p41 .nil))) (by decide +kernel)
private theorem p12955447451 : Nat.Prime 12955447451 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 2), (11, 1), (4019, 1), (5861, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p4019 (.cons p5861 .nil))))) (by decide +kernel)
private theorem p104933 : Nat.Prime 104933 :=
  certified_prime (a:=2) (f:=[(2, 2), (37, 1), (709, 1)]) (.cons p2 (.cons p37 (.cons p709 .nil))) (by decide +kernel)
private theorem p12955447913 : Nat.Prime 12955447913 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (11, 1), (23, 1), (61, 1), (104933, 1)]) (.cons p2 (.cons p11 (.cons p23 (.cons p61 (.cons p104933 .nil))))) (by decide +kernel)
private theorem row28454 : Covered 28454 28455 :=
  one (certified_pair (j:=28454) (d:=231) p12955447451 p12955447913 (by decide +kernel))
private theorem p119687 : Nat.Prime 119687 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (83, 1), (103, 1)]) (.cons p2 (.cons p7 (.cons p83 (.cons p103 .nil)))) (by decide +kernel)
private theorem p22261783 : Nat.Prime 22261783 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (31, 1), (119687, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p119687 .nil)))) (by decide +kernel)
private theorem p12956357707 : Nat.Prime 12956357707 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (97, 1), (22261783, 1)]) (.cons p2 (.cons p3 (.cons p97 (.cons p22261783 .nil)))) (by decide +kernel)
private theorem p1129 : Nat.Prime 1129 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p95633 : Nat.Prime 95633 :=
  certified_prime (a:=3) (f:=[(2, 4), (43, 1), (139, 1)]) (.cons p2 (.cons p43 (.cons p139 .nil))) (by decide +kernel)
private theorem p12956358841 : Nat.Prime 12956358841 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 3), (3, 1), (5, 1), (1129, 1), (95633, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1129 (.cons p95633 .nil))))) (by decide +kernel)
private theorem row28455 : Covered 28455 28456 :=
  one (certified_pair (j:=28455) (d:=567) p12956357707 p12956358841 (by decide +kernel))
private theorem p13267 : Nat.Prime 13267 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (11, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p67 .nil)))) (by decide +kernel)
private theorem p69761 : Nat.Prime 69761 :=
  certified_prime (a:=3) (f:=[(2, 7), (5, 1), (109, 1)]) (.cons p2 (.cons p5 (.cons p109 .nil))) (by decide +kernel)
private theorem p12957268619 : Nat.Prime 12957268619 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (13267, 1), (69761, 1)]) (.cons p2 (.cons p7 (.cons p13267 (.cons p69761 .nil)))) (by decide +kernel)
private theorem p71527 : Nat.Prime 71527 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (13, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p131 .nil))))) (by decide +kernel)
private theorem p1287487 : Nat.Prime 1287487 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (71527, 1)]) (.cons p2 (.cons p3 (.cons p71527 .nil))) (by decide +kernel)
private theorem p1619658647 : Nat.Prime 1619658647 :=
  certified_prime (a:=10) (f:=[(2, 1), (17, 1), (37, 1), (1287487, 1)]) (.cons p2 (.cons p17 (.cons p37 (.cons p1287487 .nil)))) (by decide +kernel)
private theorem p12957269177 : Nat.Prime 12957269177 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (1619658647, 1)]) (.cons p2 (.cons p1619658647 .nil)) (by decide +kernel)
private theorem row28456 : Covered 28456 28457 :=
  one (certified_pair (j:=28456) (d:=279) p12957268619 p12957269177 (by decide +kernel))
private theorem p6143 : Nat.Prime 6143 :=
  certified_prime (a:=5) (f:=[(2, 1), (37, 1), (83, 1)]) (.cons p2 (.cons p37 (.cons p83 .nil))) (by decide +kernel)
private theorem p6551 : Nat.Prime 6551 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 2), (131, 1)]) (.cons p2 (.cons p5 (.cons p131 .nil))) (by decide +kernel)
private theorem p12958179347 : Nat.Prime 12958179347 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (23, 1), (6143, 1), (6551, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p6143 (.cons p6551 .nil))))) (by decide +kernel)
private theorem p2591 : Nat.Prime 2591 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (37, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p37 .nil)))) (by decide +kernel)
private theorem p46639 : Nat.Prime 46639 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (2591, 1)]) (.cons p2 (.cons p3 (.cons p2591 .nil))) (by decide +kernel)
private theorem p12958179761 : Nat.Prime 12958179761 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (5, 1), (23, 1), (151, 1), (46639, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p151 (.cons p46639 .nil))))) (by decide +kernel)
private theorem row28457 : Covered 28457 28458 :=
  one (certified_pair (j:=28457) (d:=207) p12958179347 p12958179761 (by decide +kernel))
private theorem p479 : Nat.Prime 479 :=
  certified_prime (a:=13) (f:=[(2, 1), (239, 1)]) (.cons p2 (.cons p239 .nil)) (by decide +kernel)
private theorem p12959090173 : Nat.Prime 12959090173 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 2), (7, 4), (313, 1), (479, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p313 (.cons p479 .nil))))) (by decide +kernel)
private theorem p12377 : Nat.Prime 12377 :=
  certified_prime (a:=6) (f:=[(2, 3), (7, 1), (13, 1), (17, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p17 .nil)))) (by decide +kernel)
private theorem p12959090311 : Nat.Prime 12959090311 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (17, 1), (2053, 1), (12377, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p2053 (.cons p12377 .nil)))))) (by decide +kernel)
private theorem row28458 : Covered 28458 28459 :=
  one (certified_pair (j:=28458) (d:=69) p12959090173 p12959090311 (by decide +kernel))
private theorem p1993 : Nat.Prime 1993 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p83 .nil))) (by decide +kernel)
private theorem p801187 : Nat.Prime 801187 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (67, 1), (1993, 1)]) (.cons p2 (.cons p3 (.cons p67 (.cons p1993 .nil)))) (by decide +kernel)
private theorem p3240000229 : Nat.Prime 3240000229 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (337, 1), (801187, 1)]) (.cons p2 (.cons p3 (.cons p337 (.cons p801187 .nil)))) (by decide +kernel)
private theorem p12960000917 : Nat.Prime 12960000917 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3240000229, 1)]) (.cons p2 (.cons p3240000229 .nil)) (by decide +kernel)
private theorem p110161 : Nat.Prime 110161 :=
  certified_prime (a:=22) (f:=[(2, 4), (3, 4), (5, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p12960001007 : Nat.Prime 12960001007 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (59, 1), (997, 1), (110161, 1)]) (.cons p2 (.cons p59 (.cons p997 (.cons p110161 .nil)))) (by decide +kernel)
private theorem row28459 : Covered 28459 28460 :=
  one (certified_pair (j:=28459) (d:=45) p12960000917 p12960001007 (by decide +kernel))
private theorem p12960911657 : Nat.Prime 12960911657 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (7, 1), (11, 1), (17, 1), (607, 1), (2039, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p17 (.cons p607 (.cons p2039 .nil)))))) (by decide +kernel)
private theorem p1149017 : Nat.Prime 1149017 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 2), (1187, 1)]) (.cons p2 (.cons p11 (.cons p1187 .nil))) (by decide +kernel)
private theorem p1296091177 : Nat.Prime 1296091177 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (47, 1), (1149017, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p1149017 .nil)))) (by decide +kernel)
private theorem p12960911771 : Nat.Prime 12960911771 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (1296091177, 1)]) (.cons p2 (.cons p5 (.cons p1296091177 .nil))) (by decide +kernel)
private theorem row28460 : Covered 28460 28461 :=
  one (certified_pair (j:=28460) (d:=57) p12960911657 p12960911771 (by decide +kernel))
private theorem p50857 : Nat.Prime 50857 :=
  certified_prime (a:=19) (f:=[(2, 3), (3, 1), (13, 1), (163, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p163 .nil)))) (by decide +kernel)
private theorem p2160303647 : Nat.Prime 2160303647 :=
  certified_prime (a:=5) (f:=[(2, 1), (67, 1), (317, 1), (50857, 1)]) (.cons p2 (.cons p67 (.cons p317 (.cons p50857 .nil)))) (by decide +kernel)
private theorem p12961821883 : Nat.Prime 12961821883 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (2160303647, 1)]) (.cons p2 (.cons p3 (.cons p2160303647 .nil))) (by decide +kernel)
private theorem p20411 : Nat.Prime 20411 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (13, 1), (157, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p157 .nil)))) (by decide +kernel)
private theorem p612331 : Nat.Prime 612331 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (20411, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p20411 .nil)))) (by decide +kernel)
private theorem p25717903 : Nat.Prime 25717903 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (612331, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p612331 .nil)))) (by decide +kernel)
private theorem p12961823113 : Nat.Prime 12961823113 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (3, 2), (7, 1), (25717903, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p25717903 .nil)))) (by decide +kernel)
private theorem row28461 : Covered 28461 28462 :=
  one (certified_pair (j:=28461) (d:=615) p12961821883 p12961823113 (by decide +kernel))
private theorem p3109 : Nat.Prime 3109 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p37 .nil)))) (by decide +kernel)
private theorem p25117 : Nat.Prime 25117 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (13, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p23 .nil))))) (by decide +kernel)
private theorem p12962732999 : Nat.Prime 12962732999 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 1), (83, 1), (3109, 1), (25117, 1)]) (.cons p2 (.cons p83 (.cons p3109 (.cons p25117 .nil)))) (by decide +kernel)
private theorem p5827 : Nat.Prime 5827 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (971, 1)]) (.cons p2 (.cons p3 (.cons p971 .nil))) (by decide +kernel)
private theorem p58271 : Nat.Prime 58271 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (5827, 1)]) (.cons p2 (.cons p5 (.cons p5827 .nil))) (by decide +kernel)
private theorem p249283339 : Nat.Prime 249283339 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 1), (31, 1), (58271, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p31 (.cons p58271 .nil))))) (by decide +kernel)
private theorem p12962733629 : Nat.Prime 12962733629 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (13, 1), (249283339, 1)]) (.cons p2 (.cons p13 (.cons p249283339 .nil))) (by decide +kernel)
private theorem row28462 : Covered 28462 28463 :=
  one (certified_pair (j:=28462) (d:=315) p12962732999 p12962733629 (by decide +kernel))
private theorem p3533 : Nat.Prime 3533 :=
  certified_prime (a:=2) (f:=[(2, 2), (883, 1)]) (.cons p2 (.cons p883 .nil)) (by decide +kernel)
private theorem p20161 : Nat.Prime 20161 :=
  certified_prime (a:=13) (f:=[(2, 6), (3, 2), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p12963643967 : Nat.Prime 12963643967 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 1), (13, 1), (3533, 1), (20161, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p3533 (.cons p20161 .nil))))) (by decide +kernel)
private theorem p101797 : Nat.Prime 101797 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (17, 1), (499, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p499 .nil)))) (by decide +kernel)
private theorem p12963644357 : Nat.Prime 12963644357 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (13, 1), (31, 1), (79, 1), (101797, 1)]) (.cons p2 (.cons p13 (.cons p31 (.cons p79 (.cons p101797 .nil))))) (by decide +kernel)
private theorem row28463 : Covered 28463 28464 :=
  one (certified_pair (j:=28463) (d:=195) p12963643967 p12963644357 (by decide +kernel))
private theorem p81649 : Nat.Prime 81649 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 6), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p12964554817 : Nat.Prime 12964554817 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 6), (3, 1), (827, 1), (81649, 1)]) (.cons p2 (.cons p3 (.cons p827 (.cons p81649 .nil)))) (by decide +kernel)
private theorem p4721 : Nat.Prime 4721 :=
  certified_prime (a:=6) (f:=[(2, 4), (5, 1), (59, 1)]) (.cons p2 (.cons p5 (.cons p59 .nil))) (by decide +kernel)
private theorem p12964555267 : Nat.Prime 12964555267 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (17, 1), (19, 1), (109, 1), (4721, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 (.cons p19 (.cons p109 (.cons p4721 .nil))))))) (by decide +kernel)
private theorem row28464 : Covered 28464 28465 :=
  one (certified_pair (j:=28464) (d:=225) p12964554817 p12964555267 (by decide +kernel))
private theorem p5743 : Nat.Prime 5743 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 2), (11, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p29 .nil)))) (by decide +kernel)
private theorem p3359 : Nat.Prime 3359 :=
  certified_prime (a:=11) (f:=[(2, 1), (23, 1), (73, 1)]) (.cons p2 (.cons p23 (.cons p73 .nil))) (by decide +kernel)
private theorem p6719 : Nat.Prime 6719 :=
  certified_prime (a:=11) (f:=[(2, 1), (3359, 1)]) (.cons p2 (.cons p3359 .nil)) (by decide +kernel)
private theorem p80629 : Nat.Prime 80629 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (6719, 1)]) (.cons p2 (.cons p3 (.cons p6719 .nil))) (by decide +kernel)
private theorem p12965465717 : Nat.Prime 12965465717 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (5743, 1), (80629, 1)]) (.cons p2 (.cons p7 (.cons p5743 (.cons p80629 .nil)))) (by decide +kernel)
private theorem p1031 : Nat.Prime 1031 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (103, 1)]) (.cons p2 (.cons p5 (.cons p103 .nil))) (by decide +kernel)
private theorem p2063 : Nat.Prime 2063 :=
  certified_prime (a:=5) (f:=[(2, 1), (1031, 1)]) (.cons p2 (.cons p1031 .nil)) (by decide +kernel)
private theorem p2054749 : Nat.Prime 2054749 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (83, 1), (2063, 1)]) (.cons p2 (.cons p3 (.cons p83 (.cons p2063 .nil)))) (by decide +kernel)
private theorem p12965466191 : Nat.Prime 12965466191 :=
  certified_prime_with_fuel (fuel:=34) (a:=17) (f:=[(2, 1), (5, 1), (631, 1), (2054749, 1)]) (.cons p2 (.cons p5 (.cons p631 (.cons p2054749 .nil)))) (by decide +kernel)
private theorem row28465 : Covered 28465 28466 :=
  one (certified_pair (j:=28465) (d:=237) p12965465717 p12965466191 (by decide +kernel))
private theorem p21787 : Nat.Prime 21787 :=
  certified_prime (a:=23) (f:=[(2, 1), (3, 1), (3631, 1)]) (.cons p2 (.cons p3 (.cons p3631 .nil))) (by decide +kernel)
private theorem p87149 : Nat.Prime 87149 :=
  certified_prime (a:=2) (f:=[(2, 2), (21787, 1)]) (.cons p2 (.cons p21787 .nil)) (by decide +kernel)
private theorem p12966376817 : Nat.Prime 12966376817 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (17, 1), (547, 1), (87149, 1)]) (.cons p2 (.cons p17 (.cons p547 (.cons p87149 .nil)))) (by decide +kernel)
private theorem p6709 : Nat.Prime 6709 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p43 .nil)))) (by decide +kernel)
private theorem p161017 : Nat.Prime 161017 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (6709, 1)]) (.cons p2 (.cons p3 (.cons p6709 .nil))) (by decide +kernel)
private theorem p6483188489 : Nat.Prime 6483188489 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (7, 1), (719, 1), (161017, 1)]) (.cons p2 (.cons p7 (.cons p719 (.cons p161017 .nil)))) (by decide +kernel)
private theorem p12966376979 : Nat.Prime 12966376979 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (6483188489, 1)]) (.cons p2 (.cons p6483188489 .nil)) (by decide +kernel)
private theorem row28466 : Covered 28466 28467 :=
  one (certified_pair (j:=28466) (d:=81) p12966376817 p12966376979 (by decide +kernel))
private theorem p23491463 : Nat.Prime 23491463 :=
  certified_prime (a:=5) (f:=[(2, 1), (109, 1), (197, 1), (547, 1)]) (.cons p2 (.cons p109 (.cons p197 (.cons p547 .nil)))) (by decide +kernel)
private theorem p12967287577 : Nat.Prime 12967287577 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 3), (3, 1), (23, 1), (23491463, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p23491463 .nil)))) (by decide +kernel)
private theorem p1301 : Nat.Prime 1301 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p12967288171 : Nat.Prime 12967288171 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (457, 1), (727, 1), (1301, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p457 (.cons p727 (.cons p1301 .nil)))))) (by decide +kernel)
private theorem row28467 : Covered 28467 28468 :=
  one (certified_pair (j:=28467) (d:=297) p12967287577 p12967288171 (by decide +kernel))
private theorem p57179 : Nat.Prime 57179 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (23, 1), (113, 1)]) (.cons p2 (.cons p11 (.cons p23 (.cons p113 .nil)))) (by decide +kernel)
private theorem p21613663 : Nat.Prime 21613663 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (7, 1), (57179, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p57179 .nil)))) (by decide +kernel)
private theorem p1296819781 : Nat.Prime 1296819781 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (21613663, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p21613663 .nil)))) (by decide +kernel)
private theorem p12968197811 : Nat.Prime 12968197811 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (1296819781, 1)]) (.cons p2 (.cons p5 (.cons p1296819781 .nil))) (by decide +kernel)
private theorem p6007 : Nat.Prime 6007 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p13 .nil))))) (by decide +kernel)
private theorem p810512497 : Nat.Prime 810512497 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (937, 1), (6007, 1)]) (.cons p2 (.cons p3 (.cons p937 (.cons p6007 .nil)))) (by decide +kernel)
private theorem p12968199953 : Nat.Prime 12968199953 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (810512497, 1)]) (.cons p2 (.cons p810512497 .nil)) (by decide +kernel)
private theorem row28468 : Covered 28468 28469 :=
  one (certified_pair (j:=28468) (d:=1071) p12968197811 p12968199953 (by decide +kernel))
private theorem p14813 : Nat.Prime 14813 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (23, 2)]) (.cons p2 (.cons p7 (.cons p23 .nil))) (by decide +kernel)
private theorem p474017 : Nat.Prime 474017 :=
  certified_prime (a:=3) (f:=[(2, 5), (14813, 1)]) (.cons p2 (.cons p14813 .nil)) (by decide +kernel)
private theorem p2844103 : Nat.Prime 2844103 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (474017, 1)]) (.cons p2 (.cons p3 (.cons p474017 .nil))) (by decide +kernel)
private theorem p170646181 : Nat.Prime 170646181 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (2844103, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2844103 .nil)))) (by decide +kernel)
private theorem p12969109757 : Nat.Prime 12969109757 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (19, 1), (170646181, 1)]) (.cons p2 (.cons p19 (.cons p170646181 .nil))) (by decide +kernel)
private theorem p238877 : Nat.Prime 238877 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (61, 1), (89, 1)]) (.cons p2 (.cons p11 (.cons p61 (.cons p89 .nil)))) (by decide +kernel)
private theorem p6484555043 : Nat.Prime 6484555043 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 2), (277, 1), (238877, 1)]) (.cons p2 (.cons p7 (.cons p277 (.cons p238877 .nil)))) (by decide +kernel)
private theorem p12969110087 : Nat.Prime 12969110087 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (6484555043, 1)]) (.cons p2 (.cons p6484555043 .nil)) (by decide +kernel)
private theorem row28469 : Covered 28469 28470 :=
  one (certified_pair (j:=28469) (d:=165) p12969109757 p12969110087 (by decide +kernel))
private theorem p894731 : Nat.Prime 894731 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (131, 1), (683, 1)]) (.cons p2 (.cons p5 (.cons p131 (.cons p683 .nil)))) (by decide +kernel)
private theorem p12970020577 : Nat.Prime 12970020577 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 5), (3, 1), (151, 1), (894731, 1)]) (.cons p2 (.cons p3 (.cons p151 (.cons p894731 .nil)))) (by decide +kernel)
private theorem p5011 : Nat.Prime 5011 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (167, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p167 .nil)))) (by decide +kernel)
private theorem p4793 : Nat.Prime 4793 :=
  certified_prime (a:=3) (f:=[(2, 3), (599, 1)]) (.cons p2 (.cons p599 .nil)) (by decide +kernel)
private theorem p28759 : Nat.Prime 28759 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (4793, 1)]) (.cons p2 (.cons p3 (.cons p4793 .nil))) (by decide +kernel)
private theorem p12970021411 : Nat.Prime 12970021411 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (5011, 1), (28759, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p5011 (.cons p28759 .nil))))) (by decide +kernel)
private theorem row28470 : Covered 28470 28471 :=
  one (certified_pair (j:=28470) (d:=417) p12970020577 p12970021411 (by decide +kernel))
private theorem p4129 : Nat.Prime 4129 :=
  certified_prime (a:=13) (f:=[(2, 5), (3, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p43 .nil))) (by decide +kernel)
private theorem p511997 : Nat.Prime 511997 :=
  certified_prime (a:=2) (f:=[(2, 2), (31, 1), (4129, 1)]) (.cons p2 (.cons p31 (.cons p4129 .nil))) (by decide +kernel)
private theorem p12970931999 : Nat.Prime 12970931999 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (53, 1), (239, 1), (511997, 1)]) (.cons p2 (.cons p53 (.cons p239 (.cons p511997 .nil)))) (by decide +kernel)
private theorem p1397729 : Nat.Prime 1397729 :=
  certified_prime (a:=3) (f:=[(2, 5), (31, 1), (1409, 1)]) (.cons p2 (.cons p31 (.cons p1409 .nil))) (by decide +kernel)
private theorem p2795459 : Nat.Prime 2795459 :=
  certified_prime (a:=2) (f:=[(2, 1), (1397729, 1)]) (.cons p2 (.cons p1397729 .nil)) (by decide +kernel)
private theorem p5590919 : Nat.Prime 5590919 :=
  certified_prime (a:=11) (f:=[(2, 1), (2795459, 1)]) (.cons p2 (.cons p2795459 .nil)) (by decide +kernel)
private theorem p111818381 : Nat.Prime 111818381 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (5590919, 1)]) (.cons p2 (.cons p5 (.cons p5590919 .nil))) (by decide +kernel)
private theorem p12970932197 : Nat.Prime 12970932197 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (29, 1), (111818381, 1)]) (.cons p2 (.cons p29 (.cons p111818381 .nil))) (by decide +kernel)
private theorem row28471 : Covered 28471 28472 :=
  one (certified_pair (j:=28471) (d:=99) p12970931999 p12970932197 (by decide +kernel))
private theorem p81074017 : Nat.Prime 81074017 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 2), (89, 1), (3163, 1)]) (.cons p2 (.cons p3 (.cons p89 (.cons p3163 .nil)))) (by decide +kernel)
private theorem p12971842721 : Nat.Prime 12971842721 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (5, 1), (81074017, 1)]) (.cons p2 (.cons p5 (.cons p81074017 .nil))) (by decide +kernel)
private theorem p12011 : Nat.Prime 12011 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (1201, 1)]) (.cons p2 (.cons p5 (.cons p1201 .nil))) (by decide +kernel)
private theorem p24023 : Nat.Prime 24023 :=
  certified_prime (a:=5) (f:=[(2, 1), (12011, 1)]) (.cons p2 (.cons p12011 .nil)) (by decide +kernel)
private theorem p43529677 : Nat.Prime 43529677 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (151, 1), (24023, 1)]) (.cons p2 (.cons p3 (.cons p151 (.cons p24023 .nil)))) (by decide +kernel)
private theorem p12971843747 : Nat.Prime 12971843747 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (149, 1), (43529677, 1)]) (.cons p2 (.cons p149 (.cons p43529677 .nil))) (by decide +kernel)
private theorem row28472 : Covered 28472 28473 :=
  one (certified_pair (j:=28472) (d:=513) p12971842721 p12971843747 (by decide +kernel))
private theorem p18289 : Nat.Prime 18289 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 2), (127, 1)]) (.cons p2 (.cons p3 (.cons p127 .nil))) (by decide +kernel)
private theorem p432425117 : Nat.Prime 432425117 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 1), (257, 1), (18289, 1)]) (.cons p2 (.cons p23 (.cons p257 (.cons p18289 .nil)))) (by decide +kernel)
private theorem p12972753511 : Nat.Prime 12972753511 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (432425117, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p432425117 .nil)))) (by decide +kernel)
private theorem p143263 : Nat.Prime 143263 :=
  certified_prime (a:=29) (f:=[(2, 1), (3, 3), (7, 1), (379, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p379 .nil)))) (by decide +kernel)
private theorem p3151787 : Nat.Prime 3151787 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (143263, 1)]) (.cons p2 (.cons p11 (.cons p143263 .nil))) (by decide +kernel)
private theorem p12972755293 : Nat.Prime 12972755293 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 2), (3, 1), (7, 3), (3151787, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p3151787 .nil)))) (by decide +kernel)
private theorem row28473 : Covered 28473 28474 :=
  one (certified_pair (j:=28473) (d:=891) p12972753511 p12972755293 (by decide +kernel))
private theorem p13711 : Nat.Prime 13711 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (457, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p457 .nil)))) (by decide +kernel)
private theorem p301643 : Nat.Prime 301643 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (13711, 1)]) (.cons p2 (.cons p11 (.cons p13711 .nil))) (by decide +kernel)
private theorem p12973665431 : Nat.Prime 12973665431 :=
  certified_prime_with_fuel (fuel:=34) (a:=22) (f:=[(2, 1), (5, 1), (11, 1), (17, 1), (23, 1), (301643, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p17 (.cons p23 (.cons p301643 .nil)))))) (by decide +kernel)
private theorem p77224201 : Nat.Prime 77224201 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (5, 2), (17, 1), (67, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p67 (.cons p113 .nil)))))) (by decide +kernel)
private theorem p3243416443 : Nat.Prime 3243416443 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (77224201, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p77224201 .nil)))) (by decide +kernel)
private theorem p12973665773 : Nat.Prime 12973665773 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3243416443, 1)]) (.cons p2 (.cons p3243416443 .nil)) (by decide +kernel)
private theorem row28474 : Covered 28474 28475 :=
  one (certified_pair (j:=28474) (d:=171) p12973665431 p12973665773 (by decide +kernel))
private theorem p1097 : Nat.Prime 1097 :=
  certified_prime (a:=3) (f:=[(2, 3), (137, 1)]) (.cons p2 (.cons p137 .nil)) (by decide +kernel)
private theorem p15359 : Nat.Prime 15359 :=
  certified_prime (a:=11) (f:=[(2, 1), (7, 1), (1097, 1)]) (.cons p2 (.cons p7 (.cons p1097 .nil))) (by decide +kernel)
private theorem p17599 : Nat.Prime 17599 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (7, 1), (419, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p419 .nil)))) (by decide +kernel)
private theorem p422377 : Nat.Prime 422377 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (17599, 1)]) (.cons p2 (.cons p3 (.cons p17599 .nil))) (by decide +kernel)
private theorem p12974576687 : Nat.Prime 12974576687 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (15359, 1), (422377, 1)]) (.cons p2 (.cons p15359 (.cons p422377 .nil))) (by decide +kernel)
private theorem p569 : Nat.Prime 569 :=
  certified_prime (a:=3) (f:=[(2, 3), (71, 1)]) (.cons p2 (.cons p71 .nil)) (by decide +kernel)
private theorem p1140121 : Nat.Prime 1140121 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 2), (5, 1), (3167, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p3167 .nil)))) (by decide +kernel)
private theorem p12974576981 : Nat.Prime 12974576981 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (569, 1), (1140121, 1)]) (.cons p2 (.cons p5 (.cons p569 (.cons p1140121 .nil)))) (by decide +kernel)
private theorem row28475 : Covered 28475 28476 :=
  one (certified_pair (j:=28475) (d:=147) p12974576687 p12974576981 (by decide +kernel))
private theorem p1721 : Nat.Prime 1721 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p43 .nil))) (by decide +kernel)
private theorem p309781 : Nat.Prime 309781 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (1721, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1721 .nil)))) (by decide +kernel)
private theorem p12975486967 : Nat.Prime 12975486967 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (13, 1), (179, 1), (309781, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p179 (.cons p309781 .nil))))) (by decide +kernel)
private theorem p23977 : Nat.Prime 23977 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 4), (37, 1)]) (.cons p2 (.cons p3 (.cons p37 .nil))) (by decide +kernel)
private theorem p12975489229 : Nat.Prime 12975489229 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 2), (3, 1), (13, 1), (3469, 1), (23977, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p3469 (.cons p23977 .nil))))) (by decide +kernel)
private theorem row28476 : Covered 28476 28477 :=
  one (certified_pair (j:=28476) (d:=1131) p12975486967 p12975489229 (by decide +kernel))
private theorem p405893 : Nat.Prime 405893 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (47, 1), (127, 1)]) (.cons p2 (.cons p17 (.cons p47 (.cons p127 .nil)))) (by decide +kernel)
private theorem p12976399211 : Nat.Prime 12976399211 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (23, 1), (139, 1), (405893, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p139 (.cons p405893 .nil))))) (by decide +kernel)
private theorem p4930243 : Nat.Prime 4930243 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (797, 1), (1031, 1)]) (.cons p2 (.cons p3 (.cons p797 (.cons p1031 .nil)))) (by decide +kernel)
private theorem p12976399577 : Nat.Prime 12976399577 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (7, 1), (47, 1), (4930243, 1)]) (.cons p2 (.cons p7 (.cons p47 (.cons p4930243 .nil)))) (by decide +kernel)
private theorem row28477 : Covered 28477 28478 :=
  one (certified_pair (j:=28477) (d:=183) p12976399211 p12976399577 (by decide +kernel))
private theorem p12977310011 : Nat.Prime 12977310011 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (23, 1), (73, 1), (109, 1), (1013, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p23 (.cons p73 (.cons p109 (.cons p1013 .nil))))))) (by decide +kernel)
private theorem p1597 : Nat.Prime 1597 :=
  certified_prime (a:=11) (f:=[(2, 2), (3, 1), (7, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 .nil)))) (by decide +kernel)
private theorem p12977311433 : Nat.Prime 12977311433 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (89, 1), (101, 1), (113, 1), (1597, 1)]) (.cons p2 (.cons p89 (.cons p101 (.cons p113 (.cons p1597 .nil))))) (by decide +kernel)
private theorem row28478 : Covered 28478 28479 :=
  one (certified_pair (j:=28478) (d:=711) p12977310011 p12977311433 (by decide +kernel))
private theorem p432607393 : Nat.Prime 432607393 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 4), (7, 1), (113, 1), (211, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p113 (.cons p211 .nil))))) (by decide +kernel)
private theorem p12978221791 : Nat.Prime 12978221791 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (432607393, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p432607393 .nil)))) (by decide +kernel)
private theorem p4003 : Nat.Prime 4003 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p29 .nil)))) (by decide +kernel)
private theorem p90059 : Nat.Prime 90059 :=
  certified_prime (a:=2) (f:=[(2, 1), (37, 1), (1217, 1)]) (.cons p2 (.cons p37 (.cons p1217 .nil))) (by decide +kernel)
private theorem p12978222373 : Nat.Prime 12978222373 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 2), (4003, 1), (90059, 1)]) (.cons p2 (.cons p3 (.cons p4003 (.cons p90059 .nil)))) (by decide +kernel)
private theorem row28479 : Covered 28479 28480 :=
  one (certified_pair (j:=28479) (d:=291) p12978221791 p12978222373 (by decide +kernel))
private theorem p12979133441 : Nat.Prime 12979133441 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 10), (5, 1), (7, 1), (13, 1), (89, 1), (313, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p89 (.cons p313 .nil)))))) (by decide +kernel)
private theorem p209340863 : Nat.Prime 209340863 :=
  certified_prime (a:=5) (f:=[(2, 1), (113, 1), (449, 1), (2063, 1)]) (.cons p2 (.cons p113 (.cons p449 (.cons p2063 .nil)))) (by decide +kernel)
private theorem p12979133507 : Nat.Prime 12979133507 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (31, 1), (209340863, 1)]) (.cons p2 (.cons p31 (.cons p209340863 .nil))) (by decide +kernel)
private theorem row28480 : Covered 28480 28481 :=
  one (certified_pair (j:=28480) (d:=33) p12979133441 p12979133507 (by decide +kernel))
private theorem p113177 : Nat.Prime 113177 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (43, 1), (47, 1)]) (.cons p2 (.cons p7 (.cons p43 (.cons p47 .nil)))) (by decide +kernel)
private theorem p231786497 : Nat.Prime 231786497 :=
  certified_prime (a:=3) (f:=[(2, 11), (113177, 1)]) (.cons p2 (.cons p113177 .nil)) (by decide +kernel)
private theorem p12980043833 : Nat.Prime 12980043833 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (7, 1), (231786497, 1)]) (.cons p2 (.cons p7 (.cons p231786497 .nil))) (by decide +kernel)
private theorem p11610059 : Nat.Prime 11610059 :=
  certified_prime (a:=2) (f:=[(2, 1), (31, 1), (199, 1), (941, 1)]) (.cons p2 (.cons p31 (.cons p199 (.cons p941 .nil)))) (by decide +kernel)
private theorem p12980045963 : Nat.Prime 12980045963 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (13, 1), (43, 1), (11610059, 1)]) (.cons p2 (.cons p13 (.cons p43 (.cons p11610059 .nil)))) (by decide +kernel)
private theorem row28481 : Covered 28481 28482 :=
  one (certified_pair (j:=28481) (d:=1065) p12980043833 p12980045963 (by decide +kernel))
private theorem p106681 : Nat.Prime 106681 :=
  certified_prime (a:=23) (f:=[(2, 3), (3, 1), (5, 1), (7, 1), (127, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p127 .nil))))) (by decide +kernel)
private theorem p1066811 : Nat.Prime 1066811 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (106681, 1)]) (.cons p2 (.cons p5 (.cons p106681 .nil))) (by decide +kernel)
private theorem p166422517 : Nat.Prime 166422517 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (13, 1), (1066811, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p1066811 .nil)))) (by decide +kernel)
private theorem p12980956327 : Nat.Prime 12980956327 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (166422517, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p166422517 .nil)))) (by decide +kernel)
private theorem p5479 : Nat.Prime 5479 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p83 .nil)))) (by decide +kernel)
private theorem p12980956381 : Nat.Prime 12980956381 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (5479, 1), (5641, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p5479 (.cons p5641 .nil)))))) (by decide +kernel)
private theorem row28482 : Covered 28482 28483 :=
  one (certified_pair (j:=28482) (d:=27) p12980956327 p12980956381 (by decide +kernel))
private theorem p1571 : Nat.Prime 1571 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (157, 1)]) (.cons p2 (.cons p5 (.cons p157 .nil))) (by decide +kernel)
private theorem p12981867383 : Nat.Prime 12981867383 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (11, 1), (19, 1), (53, 1), (373, 1), (1571, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p53 (.cons p373 (.cons p1571 .nil)))))) (by decide +kernel)
private theorem p3593 : Nat.Prime 3593 :=
  certified_prime (a:=3) (f:=[(2, 3), (449, 1)]) (.cons p2 (.cons p449 .nil)) (by decide +kernel)
private theorem p3613 : Nat.Prime 3613 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p43 .nil)))) (by decide +kernel)
private theorem p36131 : Nat.Prime 36131 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (3613, 1)]) (.cons p2 (.cons p5 (.cons p3613 .nil))) (by decide +kernel)
private theorem p12981868301 : Nat.Prime 12981868301 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 2), (3593, 1), (36131, 1)]) (.cons p2 (.cons p5 (.cons p3593 (.cons p36131 .nil)))) (by decide +kernel)
private theorem row28483 : Covered 28483 28484 :=
  one (certified_pair (j:=28483) (d:=459) p12981867383 p12981868301 (by decide +kernel))
private theorem p47251 : Nat.Prime 47251 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 3), (5, 3), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p12982779263 : Nat.Prime 12982779263 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (37, 1), (47, 1), (79, 1), (47251, 1)]) (.cons p2 (.cons p37 (.cons p47 (.cons p79 (.cons p47251 .nil))))) (by decide +kernel)
private theorem p8311 : Nat.Prime 8311 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (277, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p277 .nil)))) (by decide +kernel)
private theorem p92734139 : Nat.Prime 92734139 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (797, 1), (8311, 1)]) (.cons p2 (.cons p7 (.cons p797 (.cons p8311 .nil)))) (by decide +kernel)
private theorem p12982779461 : Nat.Prime 12982779461 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (92734139, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p92734139 .nil)))) (by decide +kernel)
private theorem row28484 : Covered 28484 28485 :=
  one (certified_pair (j:=28484) (d:=99) p12982779263 p12982779461 (by decide +kernel))
private theorem p4243 : Nat.Prime 4243 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p101 .nil)))) (by decide +kernel)
private theorem p1468079 : Nat.Prime 1468079 :=
  certified_prime (a:=7) (f:=[(2, 1), (173, 1), (4243, 1)]) (.cons p2 (.cons p173 (.cons p4243 .nil))) (by decide +kernel)
private theorem p12983690677 : Nat.Prime 12983690677 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 2), (3, 1), (11, 1), (67, 1), (1468079, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p67 (.cons p1468079 .nil))))) (by decide +kernel)
private theorem p69191 : Nat.Prime 69191 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (11, 1), (17, 1), (37, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p17 (.cons p37 .nil))))) (by decide +kernel)
private theorem p12983691151 : Nat.Prime 12983691151 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (3, 3), (5, 2), (139, 1), (69191, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p139 (.cons p69191 .nil))))) (by decide +kernel)
private theorem row28485 : Covered 28485 28486 :=
  one (certified_pair (j:=28485) (d:=237) p12983690677 p12983691151 (by decide +kernel))
private theorem p70951 : Nat.Prime 70951 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 2), (11, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p43 .nil))))) (by decide +kernel)
private theorem p7946513 : Nat.Prime 7946513 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (70951, 1)]) (.cons p2 (.cons p7 (.cons p70951 .nil))) (by decide +kernel)
private theorem p12984602243 : Nat.Prime 12984602243 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (19, 1), (43, 1), (7946513, 1)]) (.cons p2 (.cons p19 (.cons p43 (.cons p7946513 .nil)))) (by decide +kernel)
private theorem p18481 : Nat.Prime 18481 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 1), (5, 1), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 .nil))))) (by decide +kernel)
private theorem p12984602753 : Nat.Prime 12984602753 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 7), (11, 1), (499, 1), (18481, 1)]) (.cons p2 (.cons p11 (.cons p499 (.cons p18481 .nil)))) (by decide +kernel)
private theorem row28486 : Covered 28486 28487 :=
  one (certified_pair (j:=28486) (d:=255) p12984602243 p12984602753 (by decide +kernel))
private theorem p14081 : Nat.Prime 14081 :=
  certified_prime (a:=3) (f:=[(2, 8), (5, 1), (11, 1)]) (.cons p2 (.cons p5 (.cons p11 .nil))) (by decide +kernel)
private theorem p844861 : Nat.Prime 844861 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (14081, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p14081 .nil)))) (by decide +kernel)
private theorem p12985513571 : Nat.Prime 12985513571 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (29, 1), (53, 1), (844861, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p53 (.cons p844861 .nil))))) (by decide +kernel)
private theorem p17041 : Nat.Prime 17041 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p71 .nil)))) (by decide +kernel)
private theorem p23813 : Nat.Prime 23813 :=
  certified_prime (a:=2) (f:=[(2, 2), (5953, 1)]) (.cons p2 (.cons p5953 .nil)) (by decide +kernel)
private theorem p12985514657 : Nat.Prime 12985514657 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (17041, 1), (23813, 1)]) (.cons p2 (.cons p17041 (.cons p23813 .nil))) (by decide +kernel)
private theorem row28487 : Covered 28487 28488 :=
  one (certified_pair (j:=28487) (d:=543) p12985513571 p12985514657 (by decide +kernel))
private theorem p9662519 : Nat.Prime 9662519 :=
  certified_prime (a:=11) (f:=[(2, 1), (307, 1), (15737, 1)]) (.cons p2 (.cons p307 (.cons p15737 .nil))) (by decide +kernel)
private theorem p135275267 : Nat.Prime 135275267 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (9662519, 1)]) (.cons p2 (.cons p7 (.cons p9662519 .nil))) (by decide +kernel)
private theorem p12986425633 : Nat.Prime 12986425633 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 5), (3, 1), (135275267, 1)]) (.cons p2 (.cons p3 (.cons p135275267 .nil))) (by decide +kernel)
private theorem p603739 : Nat.Prime 603739 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (17, 1), (1973, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p1973 .nil)))) (by decide +kernel)
private theorem p12986425891 : Nat.Prime 12986425891 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (239, 1), (603739, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p239 (.cons p603739 .nil))))) (by decide +kernel)
private theorem row28488 : Covered 28488 28489 :=
  one (certified_pair (j:=28488) (d:=129) p12986425633 p12986425891 (by decide +kernel))
private theorem p4230403 : Nat.Prime 4230403 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 2), (5827, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p5827 .nil)))) (by decide +kernel)
private theorem p12987337211 : Nat.Prime 12987337211 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (307, 1), (4230403, 1)]) (.cons p2 (.cons p5 (.cons p307 (.cons p4230403 .nil)))) (by decide +kernel)
private theorem p38873 : Nat.Prime 38873 :=
  certified_prime (a:=3) (f:=[(2, 3), (43, 1), (113, 1)]) (.cons p2 (.cons p43 (.cons p113 .nil))) (by decide +kernel)
private theorem p544223 : Nat.Prime 544223 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (38873, 1)]) (.cons p2 (.cons p7 (.cons p38873 .nil))) (by decide +kernel)
private theorem p12987337673 : Nat.Prime 12987337673 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (19, 1), (157, 1), (544223, 1)]) (.cons p2 (.cons p19 (.cons p157 (.cons p544223 .nil)))) (by decide +kernel)
private theorem row28489 : Covered 28489 28490 :=
  one (certified_pair (j:=28489) (d:=231) p12987337211 p12987337673 (by decide +kernel))
private theorem p5519 : Nat.Prime 5519 :=
  certified_prime (a:=13) (f:=[(2, 1), (31, 1), (89, 1)]) (.cons p2 (.cons p31 (.cons p89 .nil))) (by decide +kernel)
private theorem p235337 : Nat.Prime 235337 :=
  certified_prime (a:=3) (f:=[(2, 3), (23, 1), (1279, 1)]) (.cons p2 (.cons p23 (.cons p1279 .nil))) (by decide +kernel)
private theorem p12988249031 : Nat.Prime 12988249031 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (5519, 1), (235337, 1)]) (.cons p2 (.cons p5 (.cons p5519 (.cons p235337 .nil)))) (by decide +kernel)
private theorem p2423 : Nat.Prime 2423 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (173, 1)]) (.cons p2 (.cons p7 (.cons p173 .nil))) (by decide +kernel)
private theorem p180392351 : Nat.Prime 180392351 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 2), (1489, 1), (2423, 1)]) (.cons p2 (.cons p5 (.cons p1489 (.cons p2423 .nil)))) (by decide +kernel)
private theorem p3247062319 : Nat.Prime 3247062319 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 2), (180392351, 1)]) (.cons p2 (.cons p3 (.cons p180392351 .nil))) (by decide +kernel)
private theorem p12988249277 : Nat.Prime 12988249277 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3247062319, 1)]) (.cons p2 (.cons p3247062319 .nil)) (by decide +kernel)
private theorem row28490 : Covered 28490 28491 :=
  one (certified_pair (j:=28490) (d:=123) p12988249031 p12988249277 (by decide +kernel))
private theorem p12989160469 : Nat.Prime 12989160469 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 2), (167, 1), (1451, 1), (1489, 1)]) (.cons p2 (.cons p3 (.cons p167 (.cons p1451 (.cons p1489 .nil))))) (by decide +kernel)
private theorem p21323 : Nat.Prime 21323 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (1523, 1)]) (.cons p2 (.cons p7 (.cons p1523 .nil))) (by decide +kernel)
private theorem p16921 : Nat.Prime 16921 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 2), (5, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p47 .nil)))) (by decide +kernel)
private theorem p101527 : Nat.Prime 101527 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (16921, 1)]) (.cons p2 (.cons p3 (.cons p16921 .nil))) (by decide +kernel)
private theorem p12989161327 : Nat.Prime 12989161327 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (21323, 1), (101527, 1)]) (.cons p2 (.cons p3 (.cons p21323 (.cons p101527 .nil)))) (by decide +kernel)
private theorem row28491 : Covered 28491 28492 :=
  one (certified_pair (j:=28491) (d:=429) p12989160469 p12989161327 (by decide +kernel))
private theorem p14251 : Nat.Prime 14251 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 3), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p18041767 : Nat.Prime 18041767 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (211, 1), (14251, 1)]) (.cons p2 (.cons p3 (.cons p211 (.cons p14251 .nil)))) (by decide +kernel)
private theorem p324751807 : Nat.Prime 324751807 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (18041767, 1)]) (.cons p2 (.cons p3 (.cons p18041767 .nil))) (by decide +kernel)
private theorem p12990072281 : Nat.Prime 12990072281 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 3), (5, 1), (324751807, 1)]) (.cons p2 (.cons p5 (.cons p324751807 .nil))) (by decide +kernel)
private theorem p4931 : Nat.Prime 4931 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (17, 1), (29, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p29 .nil)))) (by decide +kernel)
private theorem p295861 : Nat.Prime 295861 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (4931, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p4931 .nil)))) (by decide +kernel)
private theorem p12990073067 : Nat.Prime 12990073067 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (29, 1), (757, 1), (295861, 1)]) (.cons p2 (.cons p29 (.cons p757 (.cons p295861 .nil)))) (by decide +kernel)
private theorem row28492 : Covered 28492 28493 :=
  one (certified_pair (j:=28492) (d:=393) p12990072281 p12990073067 (by decide +kernel))
private theorem p77239 : Nat.Prime 77239 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (613, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p613 .nil)))) (by decide +kernel)
private theorem p5561209 : Nat.Prime 5561209 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (77239, 1)]) (.cons p2 (.cons p3 (.cons p77239 .nil))) (by decide +kernel)
private theorem p1623873029 : Nat.Prime 1623873029 :=
  certified_prime (a:=2) (f:=[(2, 2), (73, 1), (5561209, 1)]) (.cons p2 (.cons p73 (.cons p5561209 .nil))) (by decide +kernel)
private theorem p12990984233 : Nat.Prime 12990984233 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (1623873029, 1)]) (.cons p2 (.cons p1623873029 .nil)) (by decide +kernel)
private theorem p1057037 : Nat.Prime 1057037 :=
  certified_prime (a:=2) (f:=[(2, 2), (401, 1), (659, 1)]) (.cons p2 (.cons p401 (.cons p659 .nil))) (by decide +kernel)
private theorem p12990984731 : Nat.Prime 12990984731 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (1229, 1), (1057037, 1)]) (.cons p2 (.cons p5 (.cons p1229 (.cons p1057037 .nil)))) (by decide +kernel)
private theorem row28493 : Covered 28493 28494 :=
  one (certified_pair (j:=28493) (d:=249) p12990984233 p12990984731 (by decide +kernel))
private theorem p12991896301 : Nat.Prime 12991896301 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (5, 2), (67, 1), (317, 1), (2039, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p67 (.cons p317 (.cons p2039 .nil)))))) (by decide +kernel)
private theorem p12451 : Nat.Prime 12451 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (83, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p83 .nil)))) (by decide +kernel)
private theorem p12991896343 : Nat.Prime 12991896343 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (3, 5), (19, 1), (113, 1), (12451, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p113 (.cons p12451 .nil))))) (by decide +kernel)
private theorem row28494 : Covered 28494 28495 :=
  one (certified_pair (j:=28494) (d:=21) p12991896301 p12991896343 (by decide +kernel))
private theorem p2333 : Nat.Prime 2333 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (53, 1)]) (.cons p2 (.cons p11 (.cons p53 .nil))) (by decide +kernel)
private theorem p13999 : Nat.Prime 13999 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (2333, 1)]) (.cons p2 (.cons p3 (.cons p2333 .nil))) (by decide +kernel)
private theorem p6496403939 : Nat.Prime 6496403939 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (331, 1), (701, 1), (13999, 1)]) (.cons p2 (.cons p331 (.cons p701 (.cons p13999 .nil)))) (by decide +kernel)
private theorem p12992807879 : Nat.Prime 12992807879 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (6496403939, 1)]) (.cons p2 (.cons p6496403939 .nil)) (by decide +kernel)
private theorem p6029 : Nat.Prime 6029 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (137, 1)]) (.cons p2 (.cons p11 (.cons p137 .nil))) (by decide +kernel)
private theorem p538763 : Nat.Prime 538763 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (29, 1), (1327, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p1327 .nil)))) (by decide +kernel)
private theorem p12992808509 : Nat.Prime 12992808509 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (6029, 1), (538763, 1)]) (.cons p2 (.cons p6029 (.cons p538763 .nil))) (by decide +kernel)
private theorem row28495 : Covered 28495 28496 :=
  one (certified_pair (j:=28495) (d:=315) p12992807879 p12992808509 (by decide +kernel))
private theorem p6569 : Nat.Prime 6569 :=
  certified_prime (a:=3) (f:=[(2, 3), (821, 1)]) (.cons p2 (.cons p821 .nil)) (by decide +kernel)
private theorem p13019759 : Nat.Prime 13019759 :=
  certified_prime (a:=7) (f:=[(2, 1), (991, 1), (6569, 1)]) (.cons p2 (.cons p991 (.cons p6569 .nil))) (by decide +kernel)
private theorem p12993719483 : Nat.Prime 12993719483 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (499, 1), (13019759, 1)]) (.cons p2 (.cons p499 (.cons p13019759 .nil))) (by decide +kernel)
private theorem p743 : Nat.Prime 743 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (53, 1)]) (.cons p2 (.cons p7 (.cons p53 .nil))) (by decide +kernel)
private theorem p312289 : Nat.Prime 312289 :=
  certified_prime (a:=14) (f:=[(2, 5), (3, 1), (3253, 1)]) (.cons p2 (.cons p3 (.cons p3253 .nil))) (by decide +kernel)
private theorem p12993720713 : Nat.Prime 12993720713 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (7, 1), (743, 1), (312289, 1)]) (.cons p2 (.cons p7 (.cons p743 (.cons p312289 .nil)))) (by decide +kernel)
private theorem row28496 : Covered 28496 28497 :=
  one (certified_pair (j:=28496) (d:=615) p12993719483 p12993720713 (by decide +kernel))
private theorem p18199 : Nat.Prime 18199 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 3), (337, 1)]) (.cons p2 (.cons p3 (.cons p337 .nil))) (by decide +kernel)
private theorem p23801 : Nat.Prime 23801 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (7, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p12994631971 : Nat.Prime 12994631971 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (18199, 1), (23801, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p18199 (.cons p23801 .nil))))) (by decide +kernel)
private theorem p135360751 : Nat.Prime 135360751 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 1), (5, 3), (7, 1), (19, 1), (23, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p19 (.cons p23 (.cons p59 .nil))))))) (by decide +kernel)
private theorem p12994632097 : Nat.Prime 12994632097 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 5), (3, 1), (135360751, 1)]) (.cons p2 (.cons p3 (.cons p135360751 .nil))) (by decide +kernel)
private theorem row28497 : Covered 28497 28498 :=
  one (certified_pair (j:=28497) (d:=63) p12994631971 p12994632097 (by decide +kernel))
private theorem p229433 : Nat.Prime 229433 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (17, 1), (241, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p241 .nil)))) (by decide +kernel)
private theorem p12995543987 : Nat.Prime 12995543987 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (127, 1), (223, 1), (229433, 1)]) (.cons p2 (.cons p127 (.cons p223 (.cons p229433 .nil)))) (by decide +kernel)
private theorem p6043 : Nat.Prime 6043 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (19, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p53 .nil)))) (by decide +kernel)
private theorem p12995544017 : Nat.Prime 12995544017 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (7, 2), (13, 1), (211, 1), (6043, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p211 (.cons p6043 .nil))))) (by decide +kernel)
private theorem row28498 : Covered 28498 28499 :=
  one (certified_pair (j:=28498) (d:=15) p12995543987 p12995544017 (by decide +kernel))
private theorem p403993 : Nat.Prime 403993 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (31, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p181 .nil)))) (by decide +kernel)
private theorem p12996454811 : Nat.Prime 12996454811 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (3217, 1), (403993, 1)]) (.cons p2 (.cons p5 (.cons p3217 (.cons p403993 .nil)))) (by decide +kernel)
private theorem p541 : Nat.Prime 541 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p11903 : Nat.Prime 11903 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (541, 1)]) (.cons p2 (.cons p11 (.cons p541 .nil))) (by decide +kernel)
private theorem p136483 : Nat.Prime 136483 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (23, 2), (43, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p43 .nil)))) (by decide +kernel)
private theorem p12996457193 : Nat.Prime 12996457193 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (11903, 1), (136483, 1)]) (.cons p2 (.cons p11903 (.cons p136483 .nil))) (by decide +kernel)
private theorem row28499 : Covered 28499 28500 :=
  one (certified_pair (j:=28499) (d:=1191) p12996454811 p12996457193 (by decide +kernel))
private theorem p1607 : Nat.Prime 1607 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (73, 1)]) (.cons p2 (.cons p11 (.cons p73 .nil))) (by decide +kernel)
private theorem p38569 : Nat.Prime 38569 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 1), (1607, 1)]) (.cons p2 (.cons p3 (.cons p1607 .nil))) (by decide +kernel)
private theorem p12997367311 : Nat.Prime 12997367311 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (47, 1), (239, 1), (38569, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p47 (.cons p239 (.cons p38569 .nil)))))) (by decide +kernel)
private theorem p39929 : Nat.Prime 39929 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (23, 1), (31, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p31 .nil)))) (by decide +kernel)
private theorem p120346007 : Nat.Prime 120346007 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (137, 1), (39929, 1)]) (.cons p2 (.cons p11 (.cons p137 (.cons p39929 .nil)))) (by decide +kernel)
private theorem p12997368757 : Nat.Prime 12997368757 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 3), (120346007, 1)]) (.cons p2 (.cons p3 (.cons p120346007 .nil))) (by decide +kernel)
private theorem row28500 : Covered 28500 28501 :=
  one (certified_pair (j:=28500) (d:=723) p12997367311 p12997368757 (by decide +kernel))
private theorem p32497 : Nat.Prime 32497 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (677, 1)]) (.cons p2 (.cons p3 (.cons p677 .nil))) (by decide +kernel)
private theorem p1624785007 : Nat.Prime 1624785007 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (641, 1), (32497, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p641 (.cons p32497 .nil))))) (by decide +kernel)
private theorem p6499140029 : Nat.Prime 6499140029 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1624785007, 1)]) (.cons p2 (.cons p1624785007 .nil)) (by decide +kernel)
private theorem p12998280059 : Nat.Prime 12998280059 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (6499140029, 1)]) (.cons p2 (.cons p6499140029 .nil)) (by decide +kernel)
private theorem p12998280137 : Nat.Prime 12998280137 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (73, 1), (97, 1), (269, 1), (853, 1)]) (.cons p2 (.cons p73 (.cons p97 (.cons p269 (.cons p853 .nil))))) (by decide +kernel)
private theorem row28501 : Covered 28501 28502 :=
  one (certified_pair (j:=28501) (d:=39) p12998280059 p12998280137 (by decide +kernel))
private theorem p11519 : Nat.Prime 11519 :=
  certified_prime (a:=7) (f:=[(2, 1), (13, 1), (443, 1)]) (.cons p2 (.cons p13 (.cons p443 .nil))) (by decide +kernel)
private theorem p12999191501 : Nat.Prime 12999191501 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 3), (37, 1), (61, 1), (11519, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p61 (.cons p11519 .nil))))) (by decide +kernel)
private theorem p9406073 : Nat.Prime 9406073 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (149, 1), (607, 1)]) (.cons p2 (.cons p13 (.cons p149 (.cons p607 .nil)))) (by decide +kernel)
private theorem p12999192887 : Nat.Prime 12999192887 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (691, 1), (9406073, 1)]) (.cons p2 (.cons p691 (.cons p9406073 .nil))) (by decide +kernel)
private theorem row28502 : Covered 28502 28503 :=
  one (certified_pair (j:=28502) (d:=693) p12999191501 p12999192887 (by decide +kernel))
private theorem p9497 : Nat.Prime 9497 :=
  certified_prime (a:=3) (f:=[(2, 3), (1187, 1)]) (.cons p2 (.cons p1187 .nil)) (by decide +kernel)
private theorem p5584237 : Nat.Prime 5584237 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 2), (9497, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p9497 .nil)))) (by decide +kernel)
private theorem p13000103737 : Nat.Prime 13000103737 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 3), (3, 1), (97, 1), (5584237, 1)]) (.cons p2 (.cons p3 (.cons p97 (.cons p5584237 .nil)))) (by decide +kernel)
private theorem p4549 : Nat.Prime 4549 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (379, 1)]) (.cons p2 (.cons p3 (.cons p379 .nil))) (by decide +kernel)
private theorem p476299 : Nat.Prime 476299 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (47, 1), (563, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p563 .nil)))) (by decide +kernel)
private theorem p13000104907 : Nat.Prime 13000104907 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (3, 1), (4549, 1), (476299, 1)]) (.cons p2 (.cons p3 (.cons p4549 (.cons p476299 .nil)))) (by decide +kernel)
private theorem row28503 : Covered 28503 28504 :=
  one (certified_pair (j:=28503) (d:=585) p13000103737 p13000104907 (by decide +kernel))
private theorem p68531 : Nat.Prime 68531 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (7, 1), (11, 1), (89, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p89 .nil))))) (by decide +kernel)
private theorem p13001016011 : Nat.Prime 13001016011 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (5, 1), (61, 1), (311, 1), (68531, 1)]) (.cons p2 (.cons p5 (.cons p61 (.cons p311 (.cons p68531 .nil))))) (by decide +kernel)
private theorem p21105547 : Nat.Prime 21105547 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (11, 2), (4153, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p4153 .nil))))) (by decide +kernel)
private theorem p13001016953 : Nat.Prime 13001016953 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (7, 1), (11, 1), (21105547, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p21105547 .nil)))) (by decide +kernel)
private theorem row28504 : Covered 28504 28505 :=
  one (certified_pair (j:=28504) (d:=471) p13001016011 p13001016953 (by decide +kernel))
private theorem p1697 : Nat.Prime 1697 :=
  certified_prime (a:=3) (f:=[(2, 5), (53, 1)]) (.cons p2 (.cons p53 .nil)) (by decide +kernel)
private theorem p13001928659 : Nat.Prime 13001928659 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (23, 1), (193, 1), (863, 1), (1697, 1)]) (.cons p2 (.cons p23 (.cons p193 (.cons p863 (.cons p1697 .nil))))) (by decide +kernel)
private theorem p768799 : Nat.Prime 768799 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (23, 1), (619, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p619 .nil)))) (by decide +kernel)
private theorem p13001928689 : Nat.Prime 13001928689 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (7, 1), (151, 1), (768799, 1)]) (.cons p2 (.cons p7 (.cons p151 (.cons p768799 .nil)))) (by decide +kernel)
private theorem row28505 : Covered 28505 28506 :=
  one (certified_pair (j:=28505) (d:=15) p13001928659 p13001928689 (by decide +kernel))
private theorem p8231 : Nat.Prime 8231 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (823, 1)]) (.cons p2 (.cons p5 (.cons p823 .nil))) (by decide +kernel)
private theorem p19178231 : Nat.Prime 19178231 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (233, 1), (8231, 1)]) (.cons p2 (.cons p5 (.cons p233 (.cons p8231 .nil)))) (by decide +kernel)
private theorem p13002840619 : Nat.Prime 13002840619 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (113, 1), (19178231, 1)]) (.cons p2 (.cons p3 (.cons p113 (.cons p19178231 .nil)))) (by decide +kernel)
private theorem p570901 : Nat.Prime 570901 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 2), (11, 1), (173, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p173 .nil))))) (by decide +kernel)
private theorem p13002841177 : Nat.Prime 13002841177 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (3, 1), (13, 1), (73, 1), (570901, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p73 (.cons p570901 .nil))))) (by decide +kernel)
private theorem row28506 : Covered 28506 28507 :=
  one (certified_pair (j:=28506) (d:=279) p13002840619 p13002841177 (by decide +kernel))
private theorem p17581 : Nat.Prime 17581 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (293, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p293 .nil)))) (by decide +kernel)
private theorem p8931149 : Nat.Prime 8931149 :=
  certified_prime (a:=2) (f:=[(2, 2), (127, 1), (17581, 1)]) (.cons p2 (.cons p127 (.cons p17581 .nil))) (by decide +kernel)
private theorem p71449193 : Nat.Prime 71449193 :=
  certified_prime (a:=3) (f:=[(2, 3), (8931149, 1)]) (.cons p2 (.cons p8931149 .nil)) (by decide +kernel)
private theorem p13003753127 : Nat.Prime 13003753127 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 1), (13, 1), (71449193, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p71449193 .nil)))) (by decide +kernel)
private theorem p21277 : Nat.Prime 21277 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 3), (197, 1)]) (.cons p2 (.cons p3 (.cons p197 .nil))) (by decide +kernel)
private theorem p127663 : Nat.Prime 127663 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (21277, 1)]) (.cons p2 (.cons p3 (.cons p21277 .nil))) (by decide +kernel)
private theorem p13003753181 : Nat.Prime 13003753181 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (463, 1), (127663, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p463 (.cons p127663 .nil))))) (by decide +kernel)
private theorem row28507 : Covered 28507 28508 :=
  one (certified_pair (j:=28507) (d:=27) p13003753127 p13003753181 (by decide +kernel))
private theorem p1901 : Nat.Prime 1901 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (19, 1)]) (.cons p2 (.cons p5 (.cons p19 .nil))) (by decide +kernel)
private theorem p46445233 : Nat.Prime 46445233 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (509, 1), (1901, 1)]) (.cons p2 (.cons p3 (.cons p509 (.cons p1901 .nil)))) (by decide +kernel)
private theorem p13004665241 : Nat.Prime 13004665241 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 1), (7, 1), (46445233, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p46445233 .nil)))) (by decide +kernel)
private theorem p30059 : Nat.Prime 30059 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (19, 1), (113, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p113 .nil)))) (by decide +kernel)
private theorem p216319 : Nat.Prime 216319 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (31, 1), (1163, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p1163 .nil)))) (by decide +kernel)
private theorem p13004665643 : Nat.Prime 13004665643 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (30059, 1), (216319, 1)]) (.cons p2 (.cons p30059 (.cons p216319 .nil))) (by decide +kernel)
private theorem row28508 : Covered 28508 28509 :=
  one (certified_pair (j:=28508) (d:=201) p13004665241 p13004665643 (by decide +kernel))
private theorem p4751 : Nat.Prime 4751 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 3), (19, 1)]) (.cons p2 (.cons p5 (.cons p19 .nil))) (by decide +kernel)
private theorem p90316511 : Nat.Prime 90316511 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 1), (1901, 1), (4751, 1)]) (.cons p2 (.cons p5 (.cons p1901 (.cons p4751 .nil)))) (by decide +kernel)
private theorem p180633023 : Nat.Prime 180633023 :=
  certified_prime (a:=5) (f:=[(2, 1), (90316511, 1)]) (.cons p2 (.cons p90316511 .nil)) (by decide +kernel)
private theorem p13005577657 : Nat.Prime 13005577657 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (3, 2), (180633023, 1)]) (.cons p2 (.cons p3 (.cons p180633023 .nil))) (by decide +kernel)
private theorem p5807 : Nat.Prime 5807 :=
  certified_prime (a:=5) (f:=[(2, 1), (2903, 1)]) (.cons p2 (.cons p2903 .nil)) (by decide +kernel)
private theorem p373273 : Nat.Prime 373273 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (103, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p103 (.cons p151 .nil)))) (by decide +kernel)
private theorem p13005577867 : Nat.Prime 13005577867 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (5807, 1), (373273, 1)]) (.cons p2 (.cons p3 (.cons p5807 (.cons p373273 .nil)))) (by decide +kernel)
private theorem row28509 : Covered 28509 28510 :=
  one (certified_pair (j:=28509) (d:=105) p13005577657 p13005577867 (by decide +kernel))
private theorem p937067 : Nat.Prime 937067 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (23, 1), (1567, 1)]) (.cons p2 (.cons p13 (.cons p23 (.cons p1567 .nil)))) (by decide +kernel)
private theorem p13006489961 : Nat.Prime 13006489961 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 1), (347, 1), (937067, 1)]) (.cons p2 (.cons p5 (.cons p347 (.cons p937067 .nil)))) (by decide +kernel)
private theorem p3251 : Nat.Prime 3251 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 3), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p13006490267 : Nat.Prime 13006490267 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (11, 1), (83, 1), (313, 1), (3251, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p83 (.cons p313 (.cons p3251 .nil)))))) (by decide +kernel)
private theorem row28510 : Covered 28510 28511 :=
  one (certified_pair (j:=28510) (d:=153) p13006489961 p13006490267 (by decide +kernel))
private theorem p92503 : Nat.Prime 92503 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 4), (571, 1)]) (.cons p2 (.cons p3 (.cons p571 .nil))) (by decide +kernel)
private theorem p104898403 : Nat.Prime 104898403 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 4), (7, 1), (92503, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p92503 .nil)))) (by decide +kernel)
private theorem p13007401973 : Nat.Prime 13007401973 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (31, 1), (104898403, 1)]) (.cons p2 (.cons p31 (.cons p104898403 .nil))) (by decide +kernel)
private theorem p1907 : Nat.Prime 1907 :=
  certified_prime (a:=2) (f:=[(2, 1), (953, 1)]) (.cons p2 (.cons p953 .nil)) (by decide +kernel)
private theorem p110232229 : Nat.Prime 110232229 :=
  certified_prime (a:=11) (f:=[(2, 2), (3, 1), (1907, 1), (4817, 1)]) (.cons p2 (.cons p3 (.cons p1907 (.cons p4817 .nil)))) (by decide +kernel)
private theorem p13007403023 : Nat.Prime 13007403023 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (59, 1), (110232229, 1)]) (.cons p2 (.cons p59 (.cons p110232229 .nil))) (by decide +kernel)
private theorem row28511 : Covered 28511 28512 :=
  one (certified_pair (j:=28511) (d:=525) p13007401973 p13007403023 (by decide +kernel))
private theorem p5783 : Nat.Prime 5783 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 2), (59, 1)]) (.cons p2 (.cons p7 (.cons p59 .nil))) (by decide +kernel)
private theorem p7351 : Nat.Prime 7351 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 2), (7, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p13008314899 : Nat.Prime 13008314899 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 1), (3, 2), (17, 1), (5783, 1), (7351, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p5783 (.cons p7351 .nil))))) (by decide +kernel)
private theorem p38715223 : Nat.Prime 38715223 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (13, 1), (17, 1), (43, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p17 (.cons p43 (.cons p97 .nil))))))) (by decide +kernel)
private theorem p13008314929 : Nat.Prime 13008314929 :=
  certified_prime_with_fuel (fuel:=34) (a:=17) (f:=[(2, 4), (3, 1), (7, 1), (38715223, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p38715223 .nil)))) (by decide +kernel)
private theorem row28512 : Covered 28512 28513 :=
  one (certified_pair (j:=28512) (d:=15) p13008314899 p13008314929 (by decide +kernel))
private theorem p13009225961 : Nat.Prime 13009225961 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 1), (23, 1), (179, 1), (197, 1), (401, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p179 (.cons p197 (.cons p401 .nil)))))) (by decide +kernel)
private theorem p21017 : Nat.Prime 21017 :=
  certified_prime (a:=3) (f:=[(2, 3), (37, 1), (71, 1)]) (.cons p2 (.cons p37 (.cons p71 .nil))) (by decide +kernel)
private theorem p8597 : Nat.Prime 8597 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (307, 1)]) (.cons p2 (.cons p7 (.cons p307 .nil))) (by decide +kernel)
private theorem p309493 : Nat.Prime 309493 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (8597, 1)]) (.cons p2 (.cons p3 (.cons p8597 .nil))) (by decide +kernel)
private theorem p13009228763 : Nat.Prime 13009228763 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (21017, 1), (309493, 1)]) (.cons p2 (.cons p21017 (.cons p309493 .nil))) (by decide +kernel)
private theorem row28513 : Covered 28513 28514 :=
  one (certified_pair (j:=28513) (d:=1401) p13009225961 p13009228763 (by decide +kernel))
private theorem p13010138747 : Nat.Prime 13010138747 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (11, 1), (29, 1), (509, 1), (40063, 1)]) (.cons p2 (.cons p11 (.cons p29 (.cons p509 (.cons p40063 .nil))))) (by decide +kernel)
private theorem p109831 : Nat.Prime 109831 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (523, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p523 .nil))))) (by decide +kernel)
private theorem p13010140937 : Nat.Prime 13010140937 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (13, 1), (17, 1), (67, 1), (109831, 1)]) (.cons p2 (.cons p13 (.cons p17 (.cons p67 (.cons p109831 .nil))))) (by decide +kernel)
private theorem row28514 : Covered 28514 28515 :=
  one (certified_pair (j:=28514) (d:=1095) p13010138747 p13010140937 (by decide +kernel))
private theorem p2113 : Nat.Prime 2113 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p16063027 : Nat.Prime 16063027 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (181, 1), (2113, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p181 (.cons p2113 .nil))))) (by decide +kernel)
private theorem p13011051871 : Nat.Prime 13011051871 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 4), (5, 1), (16063027, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p16063027 .nil)))) (by decide +kernel)
private theorem p6906079 : Nat.Prime 6906079 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (593, 1), (647, 1)]) (.cons p2 (.cons p3 (.cons p593 (.cons p647 .nil)))) (by decide +kernel)
private theorem p13011052837 : Nat.Prime 13011052837 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (157, 1), (6906079, 1)]) (.cons p2 (.cons p3 (.cons p157 (.cons p6906079 .nil)))) (by decide +kernel)
private theorem row28515 : Covered 28515 28516 :=
  one (certified_pair (j:=28515) (d:=483) p13011051871 p13011052837 (by decide +kernel))
private theorem p10427 : Nat.Prime 10427 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (401, 1)]) (.cons p2 (.cons p13 (.cons p401 .nil))) (by decide +kernel)
private theorem p187687 : Nat.Prime 187687 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (10427, 1)]) (.cons p2 (.cons p3 (.cons p10427 .nil))) (by decide +kernel)
private theorem p13011964337 : Nat.Prime 13011964337 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (7, 1), (619, 1), (187687, 1)]) (.cons p2 (.cons p7 (.cons p619 (.cons p187687 .nil)))) (by decide +kernel)
private theorem p138143 : Nat.Prime 138143 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 2), (239, 1)]) (.cons p2 (.cons p17 (.cons p239 .nil))) (by decide +kernel)
private theorem p6505982729 : Nat.Prime 6505982729 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (7, 1), (29, 2), (138143, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p138143 .nil)))) (by decide +kernel)
private theorem p13011965459 : Nat.Prime 13011965459 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (6505982729, 1)]) (.cons p2 (.cons p6505982729 .nil)) (by decide +kernel)
private theorem row28516 : Covered 28516 28517 :=
  one (certified_pair (j:=28516) (d:=561) p13011964337 p13011965459 (by decide +kernel))
private theorem p28537 : Nat.Prime 28537 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (29, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p41 .nil)))) (by decide +kernel)
private theorem p2853701 : Nat.Prime 2853701 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (28537, 1)]) (.cons p2 (.cons p5 (.cons p28537 .nil))) (by decide +kernel)
private theorem p17122207 : Nat.Prime 17122207 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (2853701, 1)]) (.cons p2 (.cons p3 (.cons p2853701 .nil))) (by decide +kernel)
private theorem p13012877321 : Nat.Prime 13012877321 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 3), (5, 1), (19, 1), (17122207, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p17122207 .nil)))) (by decide +kernel)
private theorem p27061 : Nat.Prime 27061 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (11, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p41 .nil))))) (by decide +kernel)
private theorem p29983589 : Nat.Prime 29983589 :=
  certified_prime (a:=2) (f:=[(2, 2), (277, 1), (27061, 1)]) (.cons p2 (.cons p277 (.cons p27061 .nil))) (by decide +kernel)
private theorem p13012877627 : Nat.Prime 13012877627 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (31, 1), (29983589, 1)]) (.cons p2 (.cons p7 (.cons p31 (.cons p29983589 .nil)))) (by decide +kernel)
private theorem row28517 : Covered 28517 28518 :=
  one (certified_pair (j:=28517) (d:=153) p13012877321 p13012877627 (by decide +kernel))
private theorem p16431553 : Nat.Prime 16431553 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 3), (37, 1), (257, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p257 .nil)))) (by decide +kernel)
private theorem p13013789977 : Nat.Prime 13013789977 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (3, 2), (11, 1), (16431553, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p16431553 .nil)))) (by decide +kernel)
private theorem p10531 : Nat.Prime 10531 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (5, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p8003561 : Nat.Prime 8003561 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (19, 1), (10531, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p10531 .nil)))) (by decide +kernel)
private theorem p13013790187 : Nat.Prime 13013790187 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (271, 1), (8003561, 1)]) (.cons p2 (.cons p3 (.cons p271 (.cons p8003561 .nil)))) (by decide +kernel)
private theorem row28518 : Covered 28518 28519 :=
  one (certified_pair (j:=28518) (d:=105) p13013789977 p13013790187 (by decide +kernel))
private theorem p3041 : Nat.Prime 3041 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (19, 1)]) (.cons p2 (.cons p5 (.cons p19 .nil))) (by decide +kernel)
private theorem p11336849 : Nat.Prime 11336849 :=
  certified_prime (a:=3) (f:=[(2, 4), (233, 1), (3041, 1)]) (.cons p2 (.cons p233 (.cons p3041 .nil))) (by decide +kernel)
private theorem p13014702653 : Nat.Prime 13014702653 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (41, 1), (11336849, 1)]) (.cons p2 (.cons p7 (.cons p41 (.cons p11336849 .nil)))) (by decide +kernel)
private theorem p522469 : Nat.Prime 522469 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 2), (23, 1), (631, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p631 .nil)))) (by decide +kernel)
private theorem p13014702791 : Nat.Prime 13014702791 :=
  certified_prime_with_fuel (fuel:=34) (a:=17) (f:=[(2, 1), (5, 1), (47, 1), (53, 1), (522469, 1)]) (.cons p2 (.cons p5 (.cons p47 (.cons p53 (.cons p522469 .nil))))) (by decide +kernel)
private theorem row28519 : Covered 28519 28520 :=
  one (certified_pair (j:=28519) (d:=69) p13014702653 p13014702791 (by decide +kernel))
private theorem p925193 : Nat.Prime 925193 :=
  certified_prime (a:=3) (f:=[(2, 3), (109, 1), (1061, 1)]) (.cons p2 (.cons p109 (.cons p1061 .nil))) (by decide +kernel)
private theorem p6507807563 : Nat.Prime 6507807563 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3517, 1), (925193, 1)]) (.cons p2 (.cons p3517 (.cons p925193 .nil))) (by decide +kernel)
private theorem p13015615127 : Nat.Prime 13015615127 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (6507807563, 1)]) (.cons p2 (.cons p6507807563 .nil)) (by decide +kernel)
private theorem p326369 : Nat.Prime 326369 :=
  certified_prime (a:=3) (f:=[(2, 5), (7, 1), (31, 1), (47, 1)]) (.cons p2 (.cons p7 (.cons p31 (.cons p47 .nil)))) (by decide +kernel)
private theorem p652739 : Nat.Prime 652739 :=
  certified_prime (a:=2) (f:=[(2, 1), (326369, 1)]) (.cons p2 (.cons p326369 .nil)) (by decide +kernel)
private theorem p13015615661 : Nat.Prime 13015615661 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (997, 1), (652739, 1)]) (.cons p2 (.cons p5 (.cons p997 (.cons p652739 .nil)))) (by decide +kernel)
private theorem row28520 : Covered 28520 28521 :=
  one (certified_pair (j:=28520) (d:=267) p13015615127 p13015615661 (by decide +kernel))
private theorem p1643501 : Nat.Prime 1643501 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 3), (19, 1), (173, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p173 .nil)))) (by decide +kernel)
private theorem p1084710661 : Nat.Prime 1084710661 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (5, 1), (11, 1), (1643501, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p1643501 .nil))))) (by decide +kernel)
private theorem p13016527933 : Nat.Prime 13016527933 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (1084710661, 1)]) (.cons p2 (.cons p3 (.cons p1084710661 .nil))) (by decide +kernel)
private theorem p918857 : Nat.Prime 918857 :=
  certified_prime (a:=3) (f:=[(2, 3), (331, 1), (347, 1)]) (.cons p2 (.cons p331 (.cons p347 .nil))) (by decide +kernel)
private theorem p13016528263 : Nat.Prime 13016528263 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (3, 2), (787, 1), (918857, 1)]) (.cons p2 (.cons p3 (.cons p787 (.cons p918857 .nil)))) (by decide +kernel)
private theorem row28521 : Covered 28521 28522 :=
  one (certified_pair (j:=28521) (d:=165) p13016527933 p13016528263 (by decide +kernel))
private theorem p974651 : Nat.Prime 974651 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 2), (101, 1), (193, 1)]) (.cons p2 (.cons p5 (.cons p101 (.cons p193 .nil)))) (by decide +kernel)
private theorem p17543719 : Nat.Prime 17543719 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (974651, 1)]) (.cons p2 (.cons p3 (.cons p974651 .nil))) (by decide +kernel)
private theorem p13017439499 : Nat.Prime 13017439499 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (53, 1), (17543719, 1)]) (.cons p2 (.cons p7 (.cons p53 (.cons p17543719 .nil)))) (by decide +kernel)
private theorem p1548221 : Nat.Prime 1548221 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (199, 1), (389, 1)]) (.cons p2 (.cons p5 (.cons p199 (.cons p389 .nil)))) (by decide +kernel)
private theorem p13017442169 : Nat.Prime 13017442169 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (1051, 1), (1548221, 1)]) (.cons p2 (.cons p1051 (.cons p1548221 .nil))) (by decide +kernel)
private theorem row28522 : Covered 28522 28523 :=
  one (certified_pair (j:=28522) (d:=1335) p13017439499 p13017442169 (by decide +kernel))
private theorem p4211 : Nat.Prime 4211 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (421, 1)]) (.cons p2 (.cons p5 (.cons p421 .nil))) (by decide +kernel)
private theorem p8423 : Nat.Prime 8423 :=
  certified_prime (a:=5) (f:=[(2, 1), (4211, 1)]) (.cons p2 (.cons p4211 .nil)) (by decide +kernel)
private theorem p13018352957 : Nat.Prime 13018352957 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (17, 2), (191, 1), (8423, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p191 (.cons p8423 .nil))))) (by decide +kernel)
private theorem p207941 : Nat.Prime 207941 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (37, 1), (281, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p281 .nil)))) (by decide +kernel)
private theorem p13018354247 : Nat.Prime 13018354247 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (23, 1), (1361, 1), (207941, 1)]) (.cons p2 (.cons p23 (.cons p1361 (.cons p207941 .nil)))) (by decide +kernel)
private theorem row28523 : Covered 28523 28524 :=
  one (certified_pair (j:=28523) (d:=645) p13018352957 p13018354247 (by decide +kernel))
private theorem p6481 : Nat.Prime 6481 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 4), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p52923847 : Nat.Prime 52923847 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1361, 1), (6481, 1)]) (.cons p2 (.cons p3 (.cons p1361 (.cons p6481 .nil)))) (by decide +kernel)
private theorem p13019266363 : Nat.Prime 13019266363 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (41, 1), (52923847, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p52923847 .nil)))) (by decide +kernel)
private theorem p13019266441 : Nat.Prime 13019266441 :=
  certified_prime_with_fuel (fuel:=34) (a:=23) (f:=[(2, 3), (3, 2), (5, 1), (233, 1), (269, 1), (577, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p233 (.cons p269 (.cons p577 .nil)))))) (by decide +kernel)
private theorem row28524 : Covered 28524 28525 :=
  one (certified_pair (j:=28524) (d:=39) p13019266363 p13019266441 (by decide +kernel))
private theorem p14307889 : Nat.Prime 14307889 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (7, 1), (97, 1), (439, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p97 (.cons p439 .nil))))) (by decide +kernel)
private theorem p13020178991 : Nat.Prime 13020178991 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (13, 1), (14307889, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p14307889 .nil))))) (by decide +kernel)
private theorem p380707 : Nat.Prime 380707 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (107, 1), (593, 1)]) (.cons p2 (.cons p3 (.cons p107 (.cons p593 .nil)))) (by decide +kernel)
private theorem p171318151 : Nat.Prime 171318151 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 2), (380707, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p380707 .nil)))) (by decide +kernel)
private theorem p13020179477 : Nat.Prime 13020179477 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (19, 1), (171318151, 1)]) (.cons p2 (.cons p19 (.cons p171318151 .nil))) (by decide +kernel)
private theorem row28525 : Covered 28525 28526 :=
  one (certified_pair (j:=28525) (d:=243) p13020178991 p13020179477 (by decide +kernel))
private theorem p231223 : Nat.Prime 231223 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (89, 1), (433, 1)]) (.cons p2 (.cons p3 (.cons p89 (.cons p433 .nil)))) (by decide +kernel)
private theorem p13021092023 : Nat.Prime 13021092023 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (37, 1), (761, 1), (231223, 1)]) (.cons p2 (.cons p37 (.cons p761 (.cons p231223 .nil)))) (by decide +kernel)
private theorem p95401 : Nat.Prime 95401 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (5, 2), (53, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p53 .nil)))) (by decide +kernel)
private theorem p26903083 : Nat.Prime 26903083 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (47, 1), (95401, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p95401 .nil)))) (by decide +kernel)
private theorem p13021092173 : Nat.Prime 13021092173 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (11, 2), (26903083, 1)]) (.cons p2 (.cons p11 (.cons p26903083 .nil))) (by decide +kernel)
private theorem row28526 : Covered 28526 28527 :=
  one (certified_pair (j:=28526) (d:=75) p13021092023 p13021092173 (by decide +kernel))
private theorem p13022004337 : Nat.Prime 13022004337 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 4), (3, 1), (11, 1), (31, 1), (101, 1), (7877, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p31 (.cons p101 (.cons p7877 .nil)))))) (by decide +kernel)
private theorem p35521 : Nat.Prime 35521 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 1), (5, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 .nil)))) (by decide +kernel)
private theorem p1847093 : Nat.Prime 1847093 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (35521, 1)]) (.cons p2 (.cons p13 (.cons p35521 .nil))) (by decide +kernel)
private theorem p13022005651 : Nat.Prime 13022005651 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (5, 2), (47, 1), (1847093, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p47 (.cons p1847093 .nil))))) (by decide +kernel)
private theorem row28527 : Covered 28527 28528 :=
  one (certified_pair (j:=28527) (d:=657) p13022004337 p13022005651 (by decide +kernel))
private theorem p19852009 : Nat.Prime 19852009 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (11, 1), (29, 1), (2593, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p29 (.cons p2593 .nil))))) (by decide +kernel)
private theorem p1627864739 : Nat.Prime 1627864739 :=
  certified_prime (a:=2) (f:=[(2, 1), (41, 1), (19852009, 1)]) (.cons p2 (.cons p41 (.cons p19852009 .nil))) (by decide +kernel)
private theorem p13022917913 : Nat.Prime 13022917913 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (1627864739, 1)]) (.cons p2 (.cons p1627864739 .nil)) (by decide +kernel)
private theorem p322589 : Nat.Prime 322589 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (41, 1), (281, 1)]) (.cons p2 (.cons p7 (.cons p41 (.cons p281 .nil)))) (by decide +kernel)
private theorem p13022917931 : Nat.Prime 13022917931 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (367, 1), (322589, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p367 (.cons p322589 .nil))))) (by decide +kernel)
private theorem row28528 : Covered 28528 28529 :=
  one (certified_pair (j:=28528) (d:=9) p13022917913 p13022917931 (by decide +kernel))
private theorem p1824577 : Nat.Prime 1824577 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 1), (13, 1), (17, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 (.cons p43 .nil))))) (by decide +kernel)
private theorem p13023830627 : Nat.Prime 13023830627 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (43, 1), (83, 1), (1824577, 1)]) (.cons p2 (.cons p43 (.cons p83 (.cons p1824577 .nil)))) (by decide +kernel)
private theorem p7547 : Nat.Prime 7547 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 3), (11, 1)]) (.cons p2 (.cons p7 (.cons p11 .nil))) (by decide +kernel)
private theorem p3803689 : Nat.Prime 3803689 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (7, 1), (7547, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p7547 .nil)))) (by decide +kernel)
private theorem p13023831137 : Nat.Prime 13023831137 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (107, 1), (3803689, 1)]) (.cons p2 (.cons p107 (.cons p3803689 .nil))) (by decide +kernel)
private theorem row28529 : Covered 28529 28530 :=
  one (certified_pair (j:=28529) (d:=255) p13023830627 p13023831137 (by decide +kernel))
private theorem p1151 : Nat.Prime 1151 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 2), (23, 1)]) (.cons p2 (.cons p5 (.cons p23 .nil))) (by decide +kernel)
private theorem p5821 : Nat.Prime 5821 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p97 .nil)))) (by decide +kernel)
private theorem p241198957 : Nat.Prime 241198957 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (1151, 1), (5821, 1)]) (.cons p2 (.cons p3 (.cons p1151 (.cons p5821 .nil)))) (by decide +kernel)
private theorem p13024743679 : Nat.Prime 13024743679 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (3, 3), (241198957, 1)]) (.cons p2 (.cons p3 (.cons p241198957 .nil))) (by decide +kernel)
private theorem p12921373 : Nat.Prime 12921373 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (151, 1), (2377, 1)]) (.cons p2 (.cons p3 (.cons p151 (.cons p2377 .nil)))) (by decide +kernel)
private theorem p155056477 : Nat.Prime 155056477 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (12921373, 1)]) (.cons p2 (.cons p3 (.cons p12921373 .nil))) (by decide +kernel)
private theorem p13024744069 : Nat.Prime 13024744069 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (155056477, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p155056477 .nil)))) (by decide +kernel)
private theorem row28530 : Covered 28530 28531 :=
  one (certified_pair (j:=28530) (d:=195) p13024743679 p13024744069 (by decide +kernel))
private theorem p342780437 : Nat.Prime 342780437 :=
  certified_prime (a:=2) (f:=[(2, 2), (223, 1), (571, 1), (673, 1)]) (.cons p2 (.cons p223 (.cons p571 (.cons p673 .nil)))) (by decide +kernel)
private theorem p13025656607 : Nat.Prime 13025656607 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (19, 1), (342780437, 1)]) (.cons p2 (.cons p19 (.cons p342780437 .nil))) (by decide +kernel)
private theorem p2621 : Nat.Prime 2621 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (131, 1)]) (.cons p2 (.cons p5 (.cons p131 .nil))) (by decide +kernel)
private theorem p135683929 : Nat.Prime 135683929 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 2), (719, 1), (2621, 1)]) (.cons p2 (.cons p3 (.cons p719 (.cons p2621 .nil)))) (by decide +kernel)
private theorem p3256414297 : Nat.Prime 3256414297 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (135683929, 1)]) (.cons p2 (.cons p3 (.cons p135683929 .nil))) (by decide +kernel)
private theorem p13025657189 : Nat.Prime 13025657189 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3256414297, 1)]) (.cons p2 (.cons p3256414297 .nil)) (by decide +kernel)
private theorem row28531 : Covered 28531 28532 :=
  one (certified_pair (j:=28531) (d:=291) p13025656607 p13025657189 (by decide +kernel))
private theorem p13026569921 : Nat.Prime 13026569921 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 6), (5, 1), (7, 1), (13, 1), (439, 1), (1019, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p439 (.cons p1019 .nil)))))) (by decide +kernel)
private theorem p59359 : Nat.Prime 59359 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (13, 1), (761, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p761 .nil)))) (by decide +kernel)
private theorem p13026569987 : Nat.Prime 13026569987 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (179, 1), (613, 1), (59359, 1)]) (.cons p2 (.cons p179 (.cons p613 (.cons p59359 .nil)))) (by decide +kernel)
private theorem row28532 : Covered 28532 28533 :=
  one (certified_pair (j:=28532) (d:=33) p13026569921 p13026569987 (by decide +kernel))
private theorem p4547 : Nat.Prime 4547 :=
  certified_prime (a:=2) (f:=[(2, 1), (2273, 1)]) (.cons p2 (.cons p2273 .nil)) (by decide +kernel)
private theorem p8527 : Nat.Prime 8527 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 2), (29, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 .nil)))) (by decide +kernel)
private theorem p77544539 : Nat.Prime 77544539 :=
  certified_prime (a:=2) (f:=[(2, 1), (4547, 1), (8527, 1)]) (.cons p2 (.cons p4547 (.cons p8527 .nil))) (by decide +kernel)
private theorem p13027482553 : Nat.Prime 13027482553 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (3, 1), (7, 1), (77544539, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p77544539 .nil)))) (by decide +kernel)
private theorem p554597 : Nat.Prime 554597 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (29, 1), (683, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p683 .nil)))) (by decide +kernel)
private theorem p13027483531 : Nat.Prime 13027483531 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 4), (5, 1), (29, 1), (554597, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p554597 .nil))))) (by decide +kernel)
private theorem row28533 : Covered 28533 28534 :=
  one (certified_pair (j:=28533) (d:=489) p13027482553 p13027483531 (by decide +kernel))
private theorem p48481 : Nat.Prime 48481 :=
  certified_prime (a:=17) (f:=[(2, 5), (3, 1), (5, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p101 .nil)))) (by decide +kernel)
private theorem p13028396093 : Nat.Prime 13028396093 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (23, 2), (127, 1), (48481, 1)]) (.cons p2 (.cons p23 (.cons p127 (.cons p48481 .nil)))) (by decide +kernel)
private theorem p11801 : Nat.Prime 11801 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (59, 1)]) (.cons p2 (.cons p5 (.cons p59 .nil))) (by decide +kernel)
private theorem p141613 : Nat.Prime 141613 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11801, 1)]) (.cons p2 (.cons p3 (.cons p11801 .nil))) (by decide +kernel)
private theorem p56645201 : Nat.Prime 56645201 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 2), (141613, 1)]) (.cons p2 (.cons p5 (.cons p141613 .nil))) (by decide +kernel)
private theorem p13028396231 : Nat.Prime 13028396231 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (23, 1), (56645201, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p56645201 .nil)))) (by decide +kernel)
private theorem row28534 : Covered 28534 28535 :=
  one (certified_pair (j:=28534) (d:=69) p13028396093 p13028396231 (by decide +kernel))
private theorem p1783 : Nat.Prime 1783 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 4), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p59224129 : Nat.Prime 59224129 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 1), (173, 1), (1783, 1)]) (.cons p2 (.cons p3 (.cons p173 (.cons p1783 .nil)))) (by decide +kernel)
private theorem p13029308381 : Nat.Prime 13029308381 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (59224129, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p59224129 .nil)))) (by decide +kernel)
private theorem p2153 : Nat.Prime 2153 :=
  certified_prime (a:=3) (f:=[(2, 3), (269, 1)]) (.cons p2 (.cons p269 .nil)) (by decide +kernel)
private theorem p89241851 : Nat.Prime 89241851 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 2), (829, 1), (2153, 1)]) (.cons p2 (.cons p5 (.cons p829 (.cons p2153 .nil)))) (by decide +kernel)
private theorem p13029310247 : Nat.Prime 13029310247 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (73, 1), (89241851, 1)]) (.cons p2 (.cons p73 (.cons p89241851 .nil))) (by decide +kernel)
private theorem row28535 : Covered 28535 28536 :=
  one (certified_pair (j:=28535) (d:=933) p13029308381 p13029310247 (by decide +kernel))
private theorem p13030222459 : Nat.Prime 13030222459 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (3, 1), (11, 1), (17, 1), (19, 1), (193, 1), (3167, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 (.cons p19 (.cons p193 (.cons p3167 .nil))))))) (by decide +kernel)
private theorem p13030222537 : Nat.Prime 13030222537 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (3, 2), (157, 1), (1021, 1), (1129, 1)]) (.cons p2 (.cons p3 (.cons p157 (.cons p1021 (.cons p1129 .nil))))) (by decide +kernel)
private theorem row28536 : Covered 28536 28537 :=
  one (certified_pair (j:=28536) (d:=39) p13030222459 p13030222537 (by decide +kernel))
private theorem p919 : Nat.Prime 919 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 3), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p202567 : Nat.Prime 202567 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 2), (13, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p53 .nil))))) (by decide +kernel)
private theorem p13031135111 : Nat.Prime 13031135111 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 1), (5, 1), (7, 1), (919, 1), (202567, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p919 (.cons p202567 .nil))))) (by decide +kernel)
private theorem p13031136317 : Nat.Prime 13031136317 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (11, 1), (31, 1), (151, 2), (419, 1)]) (.cons p2 (.cons p11 (.cons p31 (.cons p151 (.cons p419 .nil))))) (by decide +kernel)
private theorem row28537 : Covered 28537 28538 :=
  one (certified_pair (j:=28537) (d:=603) p13031135111 p13031136317 (by decide +kernel))
private theorem p10259 : Nat.Prime 10259 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (223, 1)]) (.cons p2 (.cons p23 (.cons p223 .nil))) (by decide +kernel)
private theorem p13032048737 : Nat.Prime 13032048737 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (7, 1), (53, 1), (107, 1), (10259, 1)]) (.cons p2 (.cons p7 (.cons p53 (.cons p107 (.cons p10259 .nil))))) (by decide +kernel)
private theorem p3075047 : Nat.Prime 3075047 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (101, 1), (1171, 1)]) (.cons p2 (.cons p13 (.cons p101 (.cons p1171 .nil)))) (by decide +kernel)
private theorem p13032049187 : Nat.Prime 13032049187 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (13, 1), (163, 1), (3075047, 1)]) (.cons p2 (.cons p13 (.cons p163 (.cons p3075047 .nil)))) (by decide +kernel)
private theorem row28538 : Covered 28538 28539 :=
  one (certified_pair (j:=28538) (d:=225) p13032048737 p13032049187 (by decide +kernel))
private theorem p25771 : Nat.Prime 25771 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (859, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p859 .nil)))) (by decide +kernel)
private theorem p13032961663 : Nat.Prime 13032961663 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (12041, 1), (25771, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p12041 (.cons p25771 .nil))))) (by decide +kernel)
private theorem p15511 : Nat.Prime 15511 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p47 .nil))))) (by decide +kernel)
private theorem p72405349 : Nat.Prime 72405349 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (389, 1), (15511, 1)]) (.cons p2 (.cons p3 (.cons p389 (.cons p15511 .nil)))) (by decide +kernel)
private theorem p13032962821 : Nat.Prime 13032962821 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 2), (3, 2), (5, 1), (72405349, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p72405349 .nil)))) (by decide +kernel)
private theorem row28539 : Covered 28539 28540 :=
  one (certified_pair (j:=28539) (d:=579) p13032961663 p13032962821 (by decide +kernel))
private theorem p162517 : Nat.Prime 162517 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (29, 1), (467, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p467 .nil)))) (by decide +kernel)
private theorem p1625171 : Nat.Prime 1625171 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (162517, 1)]) (.cons p2 (.cons p5 (.cons p162517 .nil))) (by decide +kernel)
private theorem p3250343 : Nat.Prime 3250343 :=
  certified_prime (a:=5) (f:=[(2, 1), (1625171, 1)]) (.cons p2 (.cons p1625171 .nil)) (by decide +kernel)
private theorem p13033875431 : Nat.Prime 13033875431 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (5, 1), (401, 1), (3250343, 1)]) (.cons p2 (.cons p5 (.cons p401 (.cons p3250343 .nil)))) (by decide +kernel)
private theorem p381911 : Nat.Prime 381911 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (181, 1), (211, 1)]) (.cons p2 (.cons p5 (.cons p181 (.cons p211 .nil)))) (by decide +kernel)
private theorem p763823 : Nat.Prime 763823 :=
  certified_prime (a:=5) (f:=[(2, 1), (381911, 1)]) (.cons p2 (.cons p381911 .nil)) (by decide +kernel)
private theorem p3258468919 : Nat.Prime 3258468919 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (79, 1), (763823, 1)]) (.cons p2 (.cons p3 (.cons p79 (.cons p763823 .nil)))) (by decide +kernel)
private theorem p13033875677 : Nat.Prime 13033875677 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3258468919, 1)]) (.cons p2 (.cons p3258468919 .nil)) (by decide +kernel)
private theorem row28540 : Covered 28540 28541 :=
  one (certified_pair (j:=28540) (d:=123) p13033875431 p13033875677 (by decide +kernel))
private theorem p30509 : Nat.Prime 30509 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (263, 1)]) (.cons p2 (.cons p29 (.cons p263 .nil))) (by decide +kernel)
private theorem p13034787197 : Nat.Prime 13034787197 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (17, 1), (61, 1), (103, 1), (30509, 1)]) (.cons p2 (.cons p17 (.cons p61 (.cons p103 (.cons p30509 .nil))))) (by decide +kernel)
private theorem p283365013 : Nat.Prime 283365013 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (19, 1), (43, 1), (4129, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p43 (.cons p4129 .nil)))))) (by decide +kernel)
private theorem p13034790599 : Nat.Prime 13034790599 :=
  certified_prime_with_fuel (fuel:=34) (a:=17) (f:=[(2, 1), (23, 1), (283365013, 1)]) (.cons p2 (.cons p23 (.cons p283365013 .nil))) (by decide +kernel)
private theorem row28541 : Covered 28541 28542 :=
  one (certified_pair (j:=28541) (d:=1701) p13034787197 p13034790599 (by decide +kernel))
private theorem p58719379 : Nat.Prime 58719379 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1471, 1), (6653, 1)]) (.cons p2 (.cons p3 (.cons p1471 (.cons p6653 .nil)))) (by decide +kernel)
private theorem p13035702139 : Nat.Prime 13035702139 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (37, 1), (58719379, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p58719379 .nil)))) (by decide +kernel)
private theorem p31950251 : Nat.Prime 31950251 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 3), (227, 1), (563, 1)]) (.cons p2 (.cons p5 (.cons p227 (.cons p563 .nil)))) (by decide +kernel)
private theorem p13035702409 : Nat.Prime 13035702409 :=
  certified_prime_with_fuel (fuel:=34) (a:=23) (f:=[(2, 3), (3, 1), (17, 1), (31950251, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p31950251 .nil)))) (by decide +kernel)
private theorem row28542 : Covered 28542 28543 :=
  one (certified_pair (j:=28542) (d:=135) p13035702139 p13035702409 (by decide +kernel))
private theorem p8111 : Nat.Prime 8111 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (811, 1)]) (.cons p2 (.cons p5 (.cons p811 .nil))) (by decide +kernel)
private theorem p36529 : Nat.Prime 36529 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (761, 1)]) (.cons p2 (.cons p3 (.cons p761 .nil))) (by decide +kernel)
private theorem p13036615637 : Nat.Prime 13036615637 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (11, 1), (8111, 1), (36529, 1)]) (.cons p2 (.cons p11 (.cons p8111 (.cons p36529 .nil)))) (by decide +kernel)
private theorem p277363 : Nat.Prime 277363 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (19, 1), (811, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p811 .nil)))) (by decide +kernel)
private theorem p13036615727 : Nat.Prime 13036615727 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (71, 1), (331, 1), (277363, 1)]) (.cons p2 (.cons p71 (.cons p331 (.cons p277363 .nil)))) (by decide +kernel)
private theorem row28543 : Covered 28543 28544 :=
  one (certified_pair (j:=28543) (d:=45) p13036615637 p13036615727 (by decide +kernel))
private theorem p1667 : Nat.Prime 1667 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (17, 1)]) (.cons p2 (.cons p7 (.cons p17 .nil))) (by decide +kernel)
private theorem p6611323 : Nat.Prime 6611323 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (661, 1), (1667, 1)]) (.cons p2 (.cons p3 (.cons p661 (.cons p1667 .nil)))) (by decide +kernel)
private theorem p13037528957 : Nat.Prime 13037528957 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (17, 1), (29, 1), (6611323, 1)]) (.cons p2 (.cons p17 (.cons p29 (.cons p6611323 .nil)))) (by decide +kernel)
private theorem p2461769 : Nat.Prime 2461769 :=
  certified_prime (a:=3) (f:=[(2, 3), (127, 1), (2423, 1)]) (.cons p2 (.cons p127 (.cons p2423 .nil))) (by decide +kernel)
private theorem p19694153 : Nat.Prime 19694153 :=
  certified_prime (a:=3) (f:=[(2, 3), (2461769, 1)]) (.cons p2 (.cons p2461769 .nil)) (by decide +kernel)
private theorem p13037529287 : Nat.Prime 13037529287 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (331, 1), (19694153, 1)]) (.cons p2 (.cons p331 (.cons p19694153 .nil))) (by decide +kernel)
private theorem row28544 : Covered 28544 28545 :=
  one (certified_pair (j:=28544) (d:=165) p13037528957 p13037529287 (by decide +kernel))
private theorem p5869 : Nat.Prime 5869 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (163, 1)]) (.cons p2 (.cons p3 (.cons p163 .nil))) (by decide +kernel)
private theorem p129119 : Nat.Prime 129119 :=
  certified_prime (a:=7) (f:=[(2, 1), (11, 1), (5869, 1)]) (.cons p2 (.cons p11 (.cons p5869 .nil))) (by decide +kernel)
private theorem p2324143 : Nat.Prime 2324143 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (129119, 1)]) (.cons p2 (.cons p3 (.cons p129119 .nil))) (by decide +kernel)
private theorem p13038442231 : Nat.Prime 13038442231 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (17, 1), (2324143, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p17 (.cons p2324143 .nil)))))) (by decide +kernel)
private theorem p12281 : Nat.Prime 12281 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (307, 1)]) (.cons p2 (.cons p5 (.cons p307 .nil))) (by decide +kernel)
private theorem p13038442957 : Nat.Prime 13038442957 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 2), (7, 1), (11, 1), (383, 1), (12281, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p383 (.cons p12281 .nil)))))) (by decide +kernel)
private theorem row28545 : Covered 28545 28546 :=
  one (certified_pair (j:=28545) (d:=363) p13038442231 p13038442957 (by decide +kernel))
private theorem p15824461 : Nat.Prime 15824461 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (23, 1), (11467, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p11467 .nil))))) (by decide +kernel)
private theorem p6519677933 : Nat.Prime 6519677933 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (103, 1), (15824461, 1)]) (.cons p2 (.cons p103 (.cons p15824461 .nil))) (by decide +kernel)
private theorem p13039355867 : Nat.Prime 13039355867 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (6519677933, 1)]) (.cons p2 (.cons p6519677933 .nil)) (by decide +kernel)
private theorem p3729793 : Nat.Prime 3729793 :=
  certified_prime (a:=5) (f:=[(2, 7), (3, 1), (11, 1), (883, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p883 .nil)))) (by decide +kernel)
private theorem p13039356329 : Nat.Prime 13039356329 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (19, 1), (23, 1), (3729793, 1)]) (.cons p2 (.cons p19 (.cons p23 (.cons p3729793 .nil)))) (by decide +kernel)
private theorem row28546 : Covered 28546 28547 :=
  one (certified_pair (j:=28546) (d:=231) p13039355867 p13039356329 (by decide +kernel))
private theorem p78367 : Nat.Prime 78367 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (37, 1), (353, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p353 .nil)))) (by decide +kernel)
private theorem p101877101 : Nat.Prime 101877101 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (13, 1), (78367, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p78367 .nil)))) (by decide +kernel)
private theorem p13040268929 : Nat.Prime 13040268929 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 7), (101877101, 1)]) (.cons p2 (.cons p101877101 .nil)) (by decide +kernel)
private theorem p693779 : Nat.Prime 693779 :=
  certified_prime (a:=2) (f:=[(2, 1), (79, 1), (4391, 1)]) (.cons p2 (.cons p79 (.cons p4391 .nil))) (by decide +kernel)
private theorem p51339647 : Nat.Prime 51339647 :=
  certified_prime (a:=5) (f:=[(2, 1), (37, 1), (693779, 1)]) (.cons p2 (.cons p37 (.cons p693779 .nil))) (by decide +kernel)
private theorem p13040270339 : Nat.Prime 13040270339 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (127, 1), (51339647, 1)]) (.cons p2 (.cons p127 (.cons p51339647 .nil))) (by decide +kernel)
private theorem row28547 : Covered 28547 28548 :=
  one (certified_pair (j:=28547) (d:=705) p13040268929 p13040270339 (by decide +kernel))
private theorem p10867 : Nat.Prime 10867 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1811, 1)]) (.cons p2 (.cons p3 (.cons p1811 .nil))) (by decide +kernel)
private theorem p35056943 : Nat.Prime 35056943 :=
  certified_prime (a:=5) (f:=[(2, 1), (1613, 1), (10867, 1)]) (.cons p2 (.cons p1613 (.cons p10867 .nil))) (by decide +kernel)
private theorem p13041182797 : Nat.Prime 13041182797 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 2), (3, 1), (31, 1), (35056943, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p35056943 .nil)))) (by decide +kernel)
private theorem p197593691 : Nat.Prime 197593691 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (23, 1), (31, 1), (37, 1), (107, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p23 (.cons p31 (.cons p37 (.cons p107 .nil))))))) (by decide +kernel)
private theorem p13041183607 : Nat.Prime 13041183607 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (3, 1), (11, 1), (197593691, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p197593691 .nil)))) (by decide +kernel)
private theorem row28548 : Covered 28548 28549 :=
  one (certified_pair (j:=28548) (d:=405) p13041182797 p13041183607 (by decide +kernel))
private theorem p3853 : Nat.Prime 3853 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (107, 1)]) (.cons p2 (.cons p3 (.cons p107 .nil))) (by decide +kernel)
private theorem p6521048381 : Nat.Prime 6521048381 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (7, 2), (11, 1), (157, 1), (3853, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p157 (.cons p3853 .nil)))))) (by decide +kernel)
private theorem p13042096763 : Nat.Prime 13042096763 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (6521048381, 1)]) (.cons p2 (.cons p6521048381 .nil)) (by decide +kernel)
private theorem p86509 : Nat.Prime 86509 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 5), (89, 1)]) (.cons p2 (.cons p3 (.cons p89 .nil))) (by decide +kernel)
private theorem p13042096841 : Nat.Prime 13042096841 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 3), (5, 1), (3769, 1), (86509, 1)]) (.cons p2 (.cons p5 (.cons p3769 (.cons p86509 .nil)))) (by decide +kernel)
private theorem row28549 : Covered 28549 28550 :=
  one (certified_pair (j:=28549) (d:=39) p13042096763 p13042096841 (by decide +kernel))
private theorem p39050929 : Nat.Prime 39050929 :=
  certified_prime (a:=26) (f:=[(2, 4), (3, 2), (7, 1), (19, 1), (2039, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p2039 .nil))))) (by decide +kernel)
private theorem p13043010287 : Nat.Prime 13043010287 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (167, 1), (39050929, 1)]) (.cons p2 (.cons p167 (.cons p39050929 .nil))) (by decide +kernel)
private theorem p11173 : Nat.Prime 11173 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 2), (19, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 .nil)))) (by decide +kernel)
private theorem p134077 : Nat.Prime 134077 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11173, 1)]) (.cons p2 (.cons p3 (.cons p11173 .nil))) (by decide +kernel)
private theorem p652150529 : Nat.Prime 652150529 :=
  certified_prime (a:=3) (f:=[(2, 8), (19, 1), (134077, 1)]) (.cons p2 (.cons p19 (.cons p134077 .nil))) (by decide +kernel)
private theorem p13043010581 : Nat.Prime 13043010581 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (652150529, 1)]) (.cons p2 (.cons p5 (.cons p652150529 .nil))) (by decide +kernel)
private theorem row28550 : Covered 28550 28551 :=
  one (certified_pair (j:=28550) (d:=147) p13043010287 p13043010581 (by decide +kernel))
private theorem p51307 : Nat.Prime 51307 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (17, 1), (503, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p503 .nil)))) (by decide +kernel)
private theorem p307843 : Nat.Prime 307843 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (51307, 1)]) (.cons p2 (.cons p3 (.cons p51307 .nil))) (by decide +kernel)
private theorem p13043923597 : Nat.Prime 13043923597 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 2), (3, 2), (11, 1), (107, 1), (307843, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p107 (.cons p307843 .nil))))) (by decide +kernel)
private theorem p1789 : Nat.Prime 1789 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (149, 1)]) (.cons p2 (.cons p3 (.cons p149 .nil))) (by decide +kernel)
private theorem p1215197 : Nat.Prime 1215197 :=
  certified_prime (a:=2) (f:=[(2, 2), (461, 1), (659, 1)]) (.cons p2 (.cons p461 (.cons p659 .nil))) (by decide +kernel)
private theorem p13043924599 : Nat.Prime 13043924599 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (3, 1), (1789, 1), (1215197, 1)]) (.cons p2 (.cons p3 (.cons p1789 (.cons p1215197 .nil)))) (by decide +kernel)
private theorem row28551 : Covered 28551 28552 :=
  one (certified_pair (j:=28551) (d:=501) p13043923597 p13043924599 (by decide +kernel))
private theorem p28571 : Nat.Prime 28571 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (2857, 1)]) (.cons p2 (.cons p5 (.cons p2857 .nil))) (by decide +kernel)
private theorem p3314237 : Nat.Prime 3314237 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (28571, 1)]) (.cons p2 (.cons p29 (.cons p28571 .nil))) (by decide +kernel)
private theorem p19885423 : Nat.Prime 19885423 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (3314237, 1)]) (.cons p2 (.cons p3 (.cons p3314237 .nil))) (by decide +kernel)
private theorem p1630604687 : Nat.Prime 1630604687 :=
  certified_prime (a:=5) (f:=[(2, 1), (41, 1), (19885423, 1)]) (.cons p2 (.cons p41 (.cons p19885423 .nil))) (by decide +kernel)
private theorem p13044837497 : Nat.Prime 13044837497 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (1630604687, 1)]) (.cons p2 (.cons p1630604687 .nil)) (by decide +kernel)
private theorem p7621 : Nat.Prime 7621 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (127, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p127 .nil)))) (by decide +kernel)
private theorem p121937 : Nat.Prime 121937 :=
  certified_prime (a:=3) (f:=[(2, 4), (7621, 1)]) (.cons p2 (.cons p7621 .nil)) (by decide +kernel)
private theorem p731623 : Nat.Prime 731623 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (121937, 1)]) (.cons p2 (.cons p3 (.cons p121937 .nil))) (by decide +kernel)
private theorem p13044838091 : Nat.Prime 13044838091 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (1783, 1), (731623, 1)]) (.cons p2 (.cons p5 (.cons p1783 (.cons p731623 .nil)))) (by decide +kernel)
private theorem row28552 : Covered 28552 28553 :=
  one (certified_pair (j:=28552) (d:=297) p13044837497 p13044838091 (by decide +kernel))
private theorem p5594233 : Nat.Prime 5594233 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (7, 2), (67, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p67 (.cons p71 .nil))))) (by decide +kernel)
private theorem p13045751357 : Nat.Prime 13045751357 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (11, 1), (53, 1), (5594233, 1)]) (.cons p2 (.cons p11 (.cons p53 (.cons p5594233 .nil)))) (by decide +kernel)
private theorem p1579 : Nat.Prime 1579 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (263, 1)]) (.cons p2 (.cons p3 (.cons p263 .nil))) (by decide +kernel)
private theorem p22091 : Nat.Prime 22091 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (47, 2)]) (.cons p2 (.cons p5 (.cons p47 .nil))) (by decide +kernel)
private theorem p13045751687 : Nat.Prime 13045751687 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (11, 1), (17, 1), (1579, 1), (22091, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p1579 (.cons p22091 .nil))))) (by decide +kernel)
private theorem row28553 : Covered 28553 28554 :=
  one (certified_pair (j:=28553) (d:=165) p13045751357 p13045751687 (by decide +kernel))
private theorem p13046663653 : Nat.Prime 13046663653 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (19, 1), (61, 1), (107, 1), (797, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p19 (.cons p61 (.cons p107 (.cons p797 .nil))))))) (by decide +kernel)
private theorem p10313 : Nat.Prime 10313 :=
  certified_prime (a:=3) (f:=[(2, 3), (1289, 1)]) (.cons p2 (.cons p1289 .nil)) (by decide +kernel)
private theorem p42169 : Nat.Prime 42169 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (7, 1), (251, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p251 .nil)))) (by decide +kernel)
private theorem p13046666911 : Nat.Prime 13046666911 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (10313, 1), (42169, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p10313 (.cons p42169 .nil))))) (by decide +kernel)
private theorem row28554 : Covered 28554 28555 :=
  one (certified_pair (j:=28554) (d:=1629) p13046663653 p13046666911 (by decide +kernel))
private theorem p2801 : Nat.Prime 2801 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 2), (7, 1)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p1493 : Nat.Prime 1493 :=
  certified_prime (a:=2) (f:=[(2, 2), (373, 1)]) (.cons p2 (.cons p373 .nil)) (by decide +kernel)
private theorem p179161 : Nat.Prime 179161 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (1493, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1493 .nil)))) (by decide +kernel)
private theorem p13047578987 : Nat.Prime 13047578987 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (13, 1), (2801, 1), (179161, 1)]) (.cons p2 (.cons p13 (.cons p2801 (.cons p179161 .nil)))) (by decide +kernel)
private theorem p1871 : Nat.Prime 1871 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (11, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p17 .nil)))) (by decide +kernel)
private theorem p14969 : Nat.Prime 14969 :=
  certified_prime (a:=3) (f:=[(2, 3), (1871, 1)]) (.cons p2 (.cons p1871 .nil)) (by decide +kernel)
private theorem p13047579161 : Nat.Prime 13047579161 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 3), (5, 1), (7, 1), (11, 1), (283, 1), (14969, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p283 (.cons p14969 .nil)))))) (by decide +kernel)
private theorem row28555 : Covered 28555 28556 :=
  one (certified_pair (j:=28555) (d:=87) p13047578987 p13047579161 (by decide +kernel))
private theorem p69406871 : Nat.Prime 69406871 :=
  certified_prime (a:=21) (f:=[(2, 1), (5, 1), (13, 1), (23, 1), (139, 1), (167, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p23 (.cons p139 (.cons p167 .nil)))))) (by decide +kernel)
private theorem p13048491749 : Nat.Prime 13048491749 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (47, 1), (69406871, 1)]) (.cons p2 (.cons p47 (.cons p69406871 .nil))) (by decide +kernel)
private theorem p932035289 : Nat.Prime 932035289 :=
  certified_prime (a:=3) (f:=[(2, 3), (41, 1), (251, 1), (11321, 1)]) (.cons p2 (.cons p41 (.cons p251 (.cons p11321 .nil)))) (by decide +kernel)
private theorem p13048494047 : Nat.Prime 13048494047 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 1), (932035289, 1)]) (.cons p2 (.cons p7 (.cons p932035289 .nil))) (by decide +kernel)
private theorem row28556 : Covered 28556 28557 :=
  one (certified_pair (j:=28556) (d:=1149) p13048491749 p13048494047 (by decide +kernel))
private theorem p15269 : Nat.Prime 15269 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (347, 1)]) (.cons p2 (.cons p11 (.cons p347 .nil))) (by decide +kernel)
private theorem p13049406547 : Nat.Prime 13049406547 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (23, 1), (563, 1), (15269, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p23 (.cons p563 (.cons p15269 .nil)))))) (by decide +kernel)
private theorem p10601 : Nat.Prime 10601 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (53, 1)]) (.cons p2 (.cons p5 (.cons p53 .nil))) (by decide +kernel)
private theorem p13049406961 : Nat.Prime 13049406961 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 4), (3, 1), (5, 1), (23, 1), (223, 1), (10601, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p223 (.cons p10601 .nil)))))) (by decide +kernel)
private theorem row28557 : Covered 28557 28558 :=
  one (certified_pair (j:=28557) (d:=207) p13049406547 p13049406961 (by decide +kernel))
private theorem p1468969 : Nat.Prime 1468969 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (97, 1), (631, 1)]) (.cons p2 (.cons p3 (.cons p97 (.cons p631 .nil)))) (by decide +kernel)
private theorem p13050320597 : Nat.Prime 13050320597 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (2221, 1), (1468969, 1)]) (.cons p2 (.cons p2221 (.cons p1468969 .nil))) (by decide +kernel)
private theorem p92951 : Nat.Prime 92951 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 2), (11, 1), (13, 2)]) (.cons p2 (.cons p5 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p50193541 : Nat.Prime 50193541 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (5, 1), (92951, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p92951 .nil)))) (by decide +kernel)
private theorem p501935411 : Nat.Prime 501935411 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (50193541, 1)]) (.cons p2 (.cons p5 (.cons p50193541 .nil))) (by decide +kernel)
private theorem p13050320687 : Nat.Prime 13050320687 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (13, 1), (501935411, 1)]) (.cons p2 (.cons p13 (.cons p501935411 .nil))) (by decide +kernel)
private theorem row28558 : Covered 28558 28559 :=
  one (certified_pair (j:=28558) (d:=45) p13050320597 p13050320687 (by decide +kernel))
private theorem p28372249 : Nat.Prime 28372249 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 3), (23, 1), (5711, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p5711 .nil)))) (by decide +kernel)
private theorem p13051234541 : Nat.Prime 13051234541 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 2), (5, 1), (23, 1), (28372249, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p28372249 .nil)))) (by decide +kernel)
private theorem p4937 : Nat.Prime 4937 :=
  certified_prime (a:=3) (f:=[(2, 3), (617, 1)]) (.cons p2 (.cons p617 .nil)) (by decide +kernel)
private theorem p710929 : Nat.Prime 710929 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 2), (4937, 1)]) (.cons p2 (.cons p3 (.cons p4937 .nil))) (by decide +kernel)
private theorem p13051234583 : Nat.Prime 13051234583 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (67, 1), (137, 1), (710929, 1)]) (.cons p2 (.cons p67 (.cons p137 (.cons p710929 .nil)))) (by decide +kernel)
private theorem row28559 : Covered 28559 28560 :=
  one (certified_pair (j:=28559) (d:=21) p13051234541 p13051234583 (by decide +kernel))
private theorem p47290393 : Nat.Prime 47290393 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 4), (19, 1), (23, 1), (167, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p23 (.cons p167 .nil))))) (by decide +kernel)
private theorem p13052148469 : Nat.Prime 13052148469 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (23, 1), (47290393, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p47290393 .nil)))) (by decide +kernel)
private theorem p5503 : Nat.Prime 5503 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p131 .nil)))) (by decide +kernel)
private theorem p12018553 : Nat.Prime 12018553 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (7, 1), (13, 1), (5503, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p5503 .nil))))) (by decide +kernel)
private theorem p13052148559 : Nat.Prime 13052148559 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (181, 1), (12018553, 1)]) (.cons p2 (.cons p3 (.cons p181 (.cons p12018553 .nil)))) (by decide +kernel)
private theorem row28560 : Covered 28560 28561 :=
  one (certified_pair (j:=28560) (d:=45) p13052148469 p13052148559 (by decide +kernel))
private theorem p28559 : Nat.Prime 28559 :=
  certified_prime (a:=11) (f:=[(2, 1), (109, 1), (131, 1)]) (.cons p2 (.cons p109 (.cons p131 .nil))) (by decide +kernel)
private theorem p70940557 : Nat.Prime 70940557 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 3), (23, 1), (28559, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p28559 .nil)))) (by decide +kernel)
private theorem p13053062489 : Nat.Prime 13053062489 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (23, 1), (70940557, 1)]) (.cons p2 (.cons p23 (.cons p70940557 .nil))) (by decide +kernel)
private theorem p4349 : Nat.Prime 4349 :=
  certified_prime (a:=2) (f:=[(2, 2), (1087, 1)]) (.cons p2 (.cons p1087 .nil)) (by decide +kernel)
private theorem p13053062507 : Nat.Prime 13053062507 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (11, 1), (227, 1), (601, 1), (4349, 1)]) (.cons p2 (.cons p11 (.cons p227 (.cons p601 (.cons p4349 .nil))))) (by decide +kernel)
private theorem row28561 : Covered 28561 28562 :=
  one (certified_pair (j:=28561) (d:=9) p13053062489 p13053062507 (by decide +kernel))
private theorem p3263493997 : Nat.Prime 3263493997 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 3), (7, 1), (97, 1), (191, 1), (233, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p97 (.cons p191 (.cons p233 .nil)))))) (by decide +kernel)
private theorem p13053975989 : Nat.Prime 13053975989 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3263493997, 1)]) (.cons p2 (.cons p3263493997 .nil)) (by decide +kernel)
private theorem p12739 : Nat.Prime 12739 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (193, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p193 .nil)))) (by decide +kernel)
private theorem p50957 : Nat.Prime 50957 :=
  certified_prime (a:=2) (f:=[(2, 2), (12739, 1)]) (.cons p2 (.cons p12739 .nil)) (by decide +kernel)
private theorem p917227 : Nat.Prime 917227 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (50957, 1)]) (.cons p2 (.cons p3 (.cons p50957 .nil))) (by decide +kernel)
private theorem p5503363 : Nat.Prime 5503363 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (917227, 1)]) (.cons p2 (.cons p3 (.cons p917227 .nil))) (by decide +kernel)
private theorem p6526988519 : Nat.Prime 6526988519 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (593, 1), (5503363, 1)]) (.cons p2 (.cons p593 (.cons p5503363 .nil))) (by decide +kernel)
private theorem p13053977039 : Nat.Prime 13053977039 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (6526988519, 1)]) (.cons p2 (.cons p6526988519 .nil)) (by decide +kernel)
private theorem row28562 : Covered 28562 28563 :=
  one (certified_pair (j:=28562) (d:=525) p13053975989 p13053977039 (by decide +kernel))
private theorem p13054890031 : Nat.Prime 13054890031 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (13, 2), (73, 1), (5039, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 (.cons p73 (.cons p5039 .nil))))))) (by decide +kernel)
private theorem p1087907591 : Nat.Prime 1087907591 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (7, 1), (11, 1), (23, 1), (47, 1), (1307, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p23 (.cons p47 (.cons p1307 .nil))))))) (by decide +kernel)
private theorem p13054891093 : Nat.Prime 13054891093 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 2), (3, 1), (1087907591, 1)]) (.cons p2 (.cons p3 (.cons p1087907591 .nil))) (by decide +kernel)
private theorem row28563 : Covered 28563 28564 :=
  one (certified_pair (j:=28563) (d:=531) p13054890031 p13054891093 (by decide +kernel))
private theorem p6947 : Nat.Prime 6947 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (151, 1)]) (.cons p2 (.cons p23 (.cons p151 .nil))) (by decide +kernel)
private theorem p7752853 : Nat.Prime 7752853 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (31, 1), (6947, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p6947 .nil)))) (by decide +kernel)
private theorem p13055804453 : Nat.Prime 13055804453 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (421, 1), (7752853, 1)]) (.cons p2 (.cons p421 (.cons p7752853 .nil))) (by decide +kernel)
private theorem p158233 : Nat.Prime 158233 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (19, 1), (347, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p347 .nil)))) (by decide +kernel)
private theorem p13055804831 : Nat.Prime 13055804831 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (5, 1), (37, 1), (223, 1), (158233, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p223 (.cons p158233 .nil))))) (by decide +kernel)
private theorem row28564 : Covered 28564 28565 :=
  one (certified_pair (j:=28564) (d:=189) p13055804453 p13055804831 (by decide +kernel))
private theorem p57143 : Nat.Prime 57143 :=
  certified_prime (a:=5) (f:=[(2, 1), (28571, 1)]) (.cons p2 (.cons p28571 .nil)) (by decide +kernel)
private theorem p593487199 : Nat.Prime 593487199 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (577, 1), (57143, 1)]) (.cons p2 (.cons p3 (.cons p577 (.cons p57143 .nil)))) (by decide +kernel)
private theorem p13056718379 : Nat.Prime 13056718379 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (11, 1), (593487199, 1)]) (.cons p2 (.cons p11 (.cons p593487199 .nil))) (by decide +kernel)
private theorem p44617 : Nat.Prime 44617 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (11, 1), (13, 2)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p52648061 : Nat.Prime 52648061 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (59, 1), (44617, 1)]) (.cons p2 (.cons p5 (.cons p59 (.cons p44617 .nil)))) (by decide +kernel)
private theorem p13056719129 : Nat.Prime 13056719129 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (31, 1), (52648061, 1)]) (.cons p2 (.cons p31 (.cons p52648061 .nil))) (by decide +kernel)
private theorem row28565 : Covered 28565 28566 :=
  one (certified_pair (j:=28565) (d:=375) p13056718379 p13056719129 (by decide +kernel))
private theorem p22751 : Nat.Prime 22751 :=
  certified_prime (a:=21) (f:=[(2, 1), (5, 3), (7, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p45503 : Nat.Prime 45503 :=
  certified_prime (a:=5) (f:=[(2, 1), (22751, 1)]) (.cons p2 (.cons p22751 .nil)) (by decide +kernel)
private theorem p13057631887 : Nat.Prime 13057631887 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (3, 1), (13, 2), (283, 1), (45503, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p283 (.cons p45503 .nil))))) (by decide +kernel)
private theorem p40163 : Nat.Prime 40163 :=
  certified_prime (a:=2) (f:=[(2, 1), (43, 1), (467, 1)]) (.cons p2 (.cons p43 (.cons p467 .nil))) (by decide +kernel)
private theorem p13057633909 : Nat.Prime 13057633909 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 2), (3, 2), (11, 1), (821, 1), (40163, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p821 (.cons p40163 .nil))))) (by decide +kernel)
private theorem row28566 : Covered 28566 28567 :=
  one (certified_pair (j:=28566) (d:=1011) p13057631887 p13057633909 (by decide +kernel))
private theorem p225147361 : Nat.Prime 225147361 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (5, 1), (197, 1), (2381, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p197 (.cons p2381 .nil))))) (by decide +kernel)
private theorem p13058546939 : Nat.Prime 13058546939 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (29, 1), (225147361, 1)]) (.cons p2 (.cons p29 (.cons p225147361 .nil))) (by decide +kernel)
private theorem p124633 : Nat.Prime 124633 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (577, 1)]) (.cons p2 (.cons p3 (.cons p577 .nil))) (by decide +kernel)
private theorem p13058547209 : Nat.Prime 13058547209 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (7, 1), (1871, 1), (124633, 1)]) (.cons p2 (.cons p7 (.cons p1871 (.cons p124633 .nil)))) (by decide +kernel)
private theorem row28567 : Covered 28567 28568 :=
  one (certified_pair (j:=28567) (d:=135) p13058546939 p13058547209 (by decide +kernel))
private theorem p13059461213 : Nat.Prime 13059461213 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 2), (7, 1), (631, 1), (839, 1), (881, 1)]) (.cons p2 (.cons p7 (.cons p631 (.cons p839 (.cons p881 .nil))))) (by decide +kernel)
private theorem p17987 : Nat.Prime 17987 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (23, 2)]) (.cons p2 (.cons p17 (.cons p23 .nil))) (by decide +kernel)
private theorem p13059461351 : Nat.Prime 13059461351 :=
  certified_prime_with_fuel (fuel:=34) (a:=31) (f:=[(2, 1), (5, 2), (13, 1), (1117, 1), (17987, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p1117 (.cons p17987 .nil))))) (by decide +kernel)
private theorem row28568 : Covered 28568 28569 :=
  one (certified_pair (j:=28568) (d:=69) p13059461213 p13059461351 (by decide +kernel))
private theorem p239201 : Nat.Prime 239201 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 2), (13, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p23 .nil)))) (by decide +kernel)
private theorem p13060374601 : Nat.Prime 13060374601 :=
  certified_prime_with_fuel (fuel:=34) (a:=23) (f:=[(2, 3), (3, 1), (5, 2), (7, 1), (13, 1), (239201, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 (.cons p239201 .nil)))))) (by decide +kernel)
private theorem p10515601 : Nat.Prime 10515601 :=
  certified_prime (a:=14) (f:=[(2, 4), (3, 2), (5, 2), (23, 1), (127, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p127 .nil))))) (by decide +kernel)
private theorem p13060376443 : Nat.Prime 13060376443 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 3), (23, 1), (10515601, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p10515601 .nil)))) (by decide +kernel)
private theorem row28569 : Covered 28569 28570 :=
  one (certified_pair (j:=28569) (d:=921) p13060374601 p13060376443 (by decide +kernel))
private theorem p70985261 : Nat.Prime 70985261 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (43, 1), (59, 1), (1399, 1)]) (.cons p2 (.cons p5 (.cons p43 (.cons p59 (.cons p1399 .nil))))) (by decide +kernel)
private theorem p6530644013 : Nat.Prime 6530644013 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (23, 1), (70985261, 1)]) (.cons p2 (.cons p23 (.cons p70985261 .nil))) (by decide +kernel)
private theorem p13061288027 : Nat.Prime 13061288027 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (6530644013, 1)]) (.cons p2 (.cons p6530644013 .nil)) (by decide +kernel)
private theorem p6451 : Nat.Prime 6451 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (43, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43 .nil)))) (by decide +kernel)
private theorem p38707 : Nat.Prime 38707 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (6451, 1)]) (.cons p2 (.cons p3 (.cons p6451 .nil))) (by decide +kernel)
private theorem p8825197 : Nat.Prime 8825197 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (19, 1), (38707, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p38707 .nil)))) (by decide +kernel)
private theorem p13061291561 : Nat.Prime 13061291561 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 3), (5, 1), (37, 1), (8825197, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p8825197 .nil)))) (by decide +kernel)
private theorem row28570 : Covered 28570 28571 :=
  one (certified_pair (j:=28570) (d:=1767) p13061288027 p13061291561 (by decide +kernel))
private theorem p5987 : Nat.Prime 5987 :=
  certified_prime (a:=2) (f:=[(2, 1), (41, 1), (73, 1)]) (.cons p2 (.cons p41 (.cons p73 .nil))) (by decide +kernel)
private theorem p1915841 : Nat.Prime 1915841 :=
  certified_prime (a:=3) (f:=[(2, 6), (5, 1), (5987, 1)]) (.cons p2 (.cons p5 (.cons p5987 .nil))) (by decide +kernel)
private theorem p13062203939 : Nat.Prime 13062203939 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (487, 1), (1915841, 1)]) (.cons p2 (.cons p7 (.cons p487 (.cons p1915841 .nil)))) (by decide +kernel)
private theorem p155621 : Nat.Prime 155621 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (31, 1), (251, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p251 .nil)))) (by decide +kernel)
private theorem p13062204257 : Nat.Prime 13062204257 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (43, 1), (61, 1), (155621, 1)]) (.cons p2 (.cons p43 (.cons p61 (.cons p155621 .nil)))) (by decide +kernel)
private theorem row28571 : Covered 28571 28572 :=
  one (certified_pair (j:=28571) (d:=159) p13062203939 p13062204257 (by decide +kernel))
private theorem p15277 : Nat.Prime 15277 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (19, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p67 .nil)))) (by decide +kernel)
private theorem p2969 : Nat.Prime 2969 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (53, 1)]) (.cons p2 (.cons p7 (.cons p53 .nil))) (by decide +kernel)
private theorem p71257 : Nat.Prime 71257 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (2969, 1)]) (.cons p2 (.cons p3 (.cons p2969 .nil))) (by decide +kernel)
private theorem p13063118269 : Nat.Prime 13063118269 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 2), (3, 1), (15277, 1), (71257, 1)]) (.cons p2 (.cons p3 (.cons p15277 (.cons p71257 .nil)))) (by decide +kernel)
private theorem p4268993 : Nat.Prime 4268993 :=
  certified_prime (a:=3) (f:=[(2, 6), (7, 1), (13, 1), (733, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p733 .nil)))) (by decide +kernel)
private theorem p725728811 : Nat.Prime 725728811 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (17, 1), (4268993, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p4268993 .nil)))) (by decide +kernel)
private theorem p13063118599 : Nat.Prime 13063118599 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (725728811, 1)]) (.cons p2 (.cons p3 (.cons p725728811 .nil))) (by decide +kernel)
private theorem row28572 : Covered 28572 28573 :=
  one (certified_pair (j:=28572) (d:=165) p13063118269 p13063118599 (by decide +kernel))
private theorem p2733061 : Nat.Prime 2733061 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (11, 1), (41, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p41 (.cons p101 .nil)))))) (by decide +kernel)
private theorem p13064031581 : Nat.Prime 13064031581 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (239, 1), (2733061, 1)]) (.cons p2 (.cons p5 (.cons p239 (.cons p2733061 .nil)))) (by decide +kernel)
private theorem p46477 : Nat.Prime 46477 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (1291, 1)]) (.cons p2 (.cons p3 (.cons p1291 .nil))) (by decide +kernel)
private theorem p13064034023 : Nat.Prime 13064034023 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (13, 1), (19, 1), (569, 1), (46477, 1)]) (.cons p2 (.cons p13 (.cons p19 (.cons p569 (.cons p46477 .nil))))) (by decide +kernel)
private theorem row28573 : Covered 28573 28574 :=
  one (certified_pair (j:=28573) (d:=1221) p13064031581 p13064034023 (by decide +kernel))
private theorem p144479 : Nat.Prime 144479 :=
  certified_prime (a:=11) (f:=[(2, 1), (29, 1), (47, 1), (53, 1)]) (.cons p2 (.cons p29 (.cons p47 (.cons p53 .nil)))) (by decide +kernel)
private theorem p13064947013 : Nat.Prime 13064947013 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (13, 1), (37, 1), (47, 1), (144479, 1)]) (.cons p2 (.cons p13 (.cons p37 (.cons p47 (.cons p144479 .nil))))) (by decide +kernel)
private theorem p20563 : Nat.Prime 20563 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (23, 1), (149, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p149 .nil)))) (by decide +kernel)
private theorem p329009 : Nat.Prime 329009 :=
  certified_prime (a:=3) (f:=[(2, 4), (20563, 1)]) (.cons p2 (.cons p20563 .nil)) (by decide +kernel)
private theorem p13064947391 : Nat.Prime 13064947391 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 1), (5, 1), (11, 1), (19, 2), (329009, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p19 (.cons p329009 .nil))))) (by decide +kernel)
private theorem row28574 : Covered 28574 28575 :=
  one (certified_pair (j:=28574) (d:=189) p13064947013 p13064947391 (by decide +kernel))
private theorem p713981 : Nat.Prime 713981 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (29, 1), (1231, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p1231 .nil)))) (by decide +kernel)
private theorem p1427963 : Nat.Prime 1427963 :=
  certified_prime (a:=2) (f:=[(2, 1), (713981, 1)]) (.cons p2 (.cons p713981 .nil)) (by decide +kernel)
private theorem p13065861451 : Nat.Prime 13065861451 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (5, 2), (61, 1), (1427963, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p61 (.cons p1427963 .nil))))) (by decide +kernel)
private theorem p47221 : Nat.Prime 47221 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (787, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p787 .nil)))) (by decide +kernel)
private theorem p13065861817 : Nat.Prime 13065861817 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (3, 4), (7, 1), (61, 1), (47221, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p61 (.cons p47221 .nil))))) (by decide +kernel)
private theorem row28575 : Covered 28575 28576 :=
  one (certified_pair (j:=28575) (d:=183) p13065861451 p13065861817 (by decide +kernel))
private theorem p182701 : Nat.Prime 182701 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 2), (5, 2), (7, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p29 .nil))))) (by decide +kernel)
private theorem p816673471 : Nat.Prime 816673471 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (149, 1), (182701, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p149 (.cons p182701 .nil))))) (by decide +kernel)
private theorem p13066775537 : Nat.Prime 13066775537 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (816673471, 1)]) (.cons p2 (.cons p816673471 .nil)) (by decide +kernel)
private theorem p65099 : Nat.Prime 65099 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 2), (269, 1)]) (.cons p2 (.cons p11 (.cons p269 .nil))) (by decide +kernel)
private theorem p130199 : Nat.Prime 130199 :=
  certified_prime (a:=11) (f:=[(2, 1), (65099, 1)]) (.cons p2 (.cons p65099 .nil)) (by decide +kernel)
private theorem p2603981 : Nat.Prime 2603981 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (130199, 1)]) (.cons p2 (.cons p5 (.cons p130199 .nil))) (by decide +kernel)
private theorem p13066776659 : Nat.Prime 13066776659 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (13, 1), (193, 1), (2603981, 1)]) (.cons p2 (.cons p13 (.cons p193 (.cons p2603981 .nil)))) (by decide +kernel)
private theorem row28576 : Covered 28576 28577 :=
  one (certified_pair (j:=28576) (d:=561) p13066775537 p13066776659 (by decide +kernel))
private theorem p1429 : Nat.Prime 1429 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p13067690561 : Nat.Prime 13067690561 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 6), (5, 1), (17, 1), (41, 2), (1429, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p41 (.cons p1429 .nil))))) (by decide +kernel)
private theorem p10211 : Nat.Prime 10211 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (1021, 1)]) (.cons p2 (.cons p5 (.cons p1021 .nil))) (by decide +kernel)
private theorem p13067690627 : Nat.Prime 13067690627 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (23, 1), (43, 1), (647, 1), (10211, 1)]) (.cons p2 (.cons p23 (.cons p43 (.cons p647 (.cons p10211 .nil))))) (by decide +kernel)
private theorem row28577 : Covered 28577 28578 :=
  one (certified_pair (j:=28577) (d:=33) p13067690561 p13067690627 (by decide +kernel))
private theorem p2383 : Nat.Prime 2383 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (397, 1)]) (.cons p2 (.cons p3 (.cons p397 .nil))) (by decide +kernel)
private theorem p9533 : Nat.Prime 9533 :=
  certified_prime (a:=2) (f:=[(2, 2), (2383, 1)]) (.cons p2 (.cons p2383 .nil)) (by decide +kernel)
private theorem p2287921 : Nat.Prime 2287921 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 1), (9533, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p9533 .nil)))) (by decide +kernel)
private theorem p13068604753 : Nat.Prime 13068604753 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 4), (3, 1), (7, 1), (17, 1), (2287921, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p2287921 .nil))))) (by decide +kernel)
private theorem p11119 : Nat.Prime 11119 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p109 .nil)))) (by decide +kernel)
private theorem p435620183 : Nat.Prime 435620183 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (1031, 1), (11119, 1)]) (.cons p2 (.cons p19 (.cons p1031 (.cons p11119 .nil)))) (by decide +kernel)
private theorem p13068605491 : Nat.Prime 13068605491 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (435620183, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p435620183 .nil)))) (by decide +kernel)
private theorem row28578 : Covered 28578 28579 :=
  one (certified_pair (j:=28578) (d:=369) p13068604753 p13068605491 (by decide +kernel))
private theorem p4091 : Nat.Prime 4091 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (409, 1)]) (.cons p2 (.cons p5 (.cons p409 .nil))) (by decide +kernel)
private theorem p1306951771 : Nat.Prime 1306951771 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (23, 1), (463, 1), (4091, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p463 (.cons p4091 .nil)))))) (by decide +kernel)
private theorem p13069517711 : Nat.Prime 13069517711 :=
  certified_prime_with_fuel (fuel:=34) (a:=19) (f:=[(2, 1), (5, 1), (1306951771, 1)]) (.cons p2 (.cons p5 (.cons p1306951771 .nil))) (by decide +kernel)
private theorem p1847 : Nat.Prime 1847 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (71, 1)]) (.cons p2 (.cons p13 (.cons p71 .nil))) (by decide +kernel)
private theorem p6907781 : Nat.Prime 6907781 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (17, 1), (1847, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p17 (.cons p1847 .nil))))) (by decide +kernel)
private theorem p13069521653 : Nat.Prime 13069521653 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (11, 1), (43, 1), (6907781, 1)]) (.cons p2 (.cons p11 (.cons p43 (.cons p6907781 .nil)))) (by decide +kernel)
private theorem row28579 : Covered 28579 28580 :=
  one (certified_pair (j:=28579) (d:=1971) p13069517711 p13069521653 (by decide +kernel))
private theorem p25729201 : Nat.Prime 25729201 :=
  certified_prime (a:=17) (f:=[(2, 4), (3, 2), (5, 2), (7, 1), (1021, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p1021 .nil))))) (by decide +kernel)
private theorem p13070434109 : Nat.Prime 13070434109 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (127, 1), (25729201, 1)]) (.cons p2 (.cons p127 (.cons p25729201 .nil))) (by decide +kernel)
private theorem p343958801 : Nat.Prime 343958801 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 2), (683, 1), (1259, 1)]) (.cons p2 (.cons p5 (.cons p683 (.cons p1259 .nil)))) (by decide +kernel)
private theorem p13070434439 : Nat.Prime 13070434439 :=
  certified_prime_with_fuel (fuel:=34) (a:=17) (f:=[(2, 1), (19, 1), (343958801, 1)]) (.cons p2 (.cons p19 (.cons p343958801 .nil))) (by decide +kernel)
private theorem row28580 : Covered 28580 28581 :=
  one (certified_pair (j:=28580) (d:=165) p13070434109 p13070434439 (by decide +kernel))
private theorem p563809 : Nat.Prime 563809 :=
  certified_prime (a:=23) (f:=[(2, 5), (3, 1), (7, 1), (839, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p839 .nil)))) (by decide +kernel)
private theorem p181546499 : Nat.Prime 181546499 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (23, 1), (563809, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p563809 .nil)))) (by decide +kernel)
private theorem p13071347929 : Nat.Prime 13071347929 :=
  certified_prime_with_fuel (fuel:=34) (a:=14) (f:=[(2, 3), (3, 2), (181546499, 1)]) (.cons p2 (.cons p3 (.cons p181546499 .nil))) (by decide +kernel)
private theorem p402691 : Nat.Prime 402691 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (31, 1), (433, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 (.cons p433 .nil))))) (by decide +kernel)
private theorem p2178558311 : Nat.Prime 2178558311 :=
  certified_prime (a:=23) (f:=[(2, 1), (5, 1), (541, 1), (402691, 1)]) (.cons p2 (.cons p5 (.cons p541 (.cons p402691 .nil)))) (by decide +kernel)
private theorem p13071349867 : Nat.Prime 13071349867 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (3, 1), (2178558311, 1)]) (.cons p2 (.cons p3 (.cons p2178558311 .nil))) (by decide +kernel)
private theorem row28581 : Covered 28581 28582 :=
  one (certified_pair (j:=28581) (d:=969) p13071347929 p13071349867 (by decide +kernel))
private theorem p7193 : Nat.Prime 7193 :=
  certified_prime (a:=3) (f:=[(2, 3), (29, 1), (31, 1)]) (.cons p2 (.cons p29 (.cons p31 .nil))) (by decide +kernel)
private theorem p258949 : Nat.Prime 258949 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (7193, 1)]) (.cons p2 (.cons p3 (.cons p7193 .nil))) (by decide +kernel)
private theorem p13072263419 : Nat.Prime 13072263419 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (43, 1), (587, 1), (258949, 1)]) (.cons p2 (.cons p43 (.cons p587 (.cons p258949 .nil)))) (by decide +kernel)
private theorem p1723 : Nat.Prime 1723 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p41 .nil)))) (by decide +kernel)
private theorem p17231 : Nat.Prime 17231 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (1723, 1)]) (.cons p2 (.cons p5 (.cons p1723 .nil))) (by decide +kernel)
private theorem p13072263689 : Nat.Prime 13072263689 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (11, 1), (37, 1), (233, 1), (17231, 1)]) (.cons p2 (.cons p11 (.cons p37 (.cons p233 (.cons p17231 .nil))))) (by decide +kernel)
private theorem row28582 : Covered 28582 28583 :=
  one (certified_pair (j:=28582) (d:=135) p13072263419 p13072263689 (by decide +kernel))
private theorem p4252823 : Nat.Prime 4252823 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (17, 1), (107, 1), (167, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p107 (.cons p167 .nil))))) (by decide +kernel)
private theorem p13073177903 : Nat.Prime 13073177903 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (29, 1), (53, 1), (4252823, 1)]) (.cons p2 (.cons p29 (.cons p53 (.cons p4252823 .nil)))) (by decide +kernel)
private theorem p23131 : Nat.Prime 23131 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (257, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p257 .nil)))) (by decide +kernel)
private theorem p13073178581 : Nat.Prime 13073178581 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (11, 1), (367, 1), (23131, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p367 (.cons p23131 .nil)))))) (by decide +kernel)
private theorem row28583 : Covered 28583 28584 :=
  one (certified_pair (j:=28583) (d:=339) p13073177903 p13073178581 (by decide +kernel))
private theorem p6353 : Nat.Prime 6353 :=
  certified_prime (a:=3) (f:=[(2, 4), (397, 1)]) (.cons p2 (.cons p397 .nil)) (by decide +kernel)
private theorem p13074092821 : Nat.Prime 13074092821 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 3), (5, 1), (37, 1), (103, 1), (6353, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 (.cons p103 (.cons p6353 .nil)))))) (by decide +kernel)
private theorem p35051 : Nat.Prime 35051 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (701, 1)]) (.cons p2 (.cons p5 (.cons p701 .nil))) (by decide +kernel)
private theorem p13074093103 : Nat.Prime 13074093103 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (83, 1), (107, 1), (35051, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p83 (.cons p107 (.cons p35051 .nil)))))) (by decide +kernel)
private theorem row28584 : Covered 28584 28585 :=
  one (certified_pair (j:=28584) (d:=141) p13074092821 p13074093103 (by decide +kernel))
private theorem p1241927 : Nat.Prime 1241927 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (43, 1), (2063, 1)]) (.cons p2 (.cons p7 (.cons p43 (.cons p2063 .nil)))) (by decide +kernel)
private theorem p6537503729 : Nat.Prime 6537503729 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (7, 1), (47, 1), (1241927, 1)]) (.cons p2 (.cons p7 (.cons p47 (.cons p1241927 .nil)))) (by decide +kernel)
private theorem p13075007459 : Nat.Prime 13075007459 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (6537503729, 1)]) (.cons p2 (.cons p6537503729 .nil)) (by decide +kernel)
private theorem p37144909 : Nat.Prime 37144909 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (23, 1), (113, 1), (397, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p113 (.cons p397 .nil))))) (by decide +kernel)
private theorem p13075007969 : Nat.Prime 13075007969 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (11, 1), (37144909, 1)]) (.cons p2 (.cons p11 (.cons p37144909 .nil))) (by decide +kernel)
private theorem row28585 : Covered 28585 28586 :=
  one (certified_pair (j:=28585) (d:=255) p13075007459 p13075007969 (by decide +kernel))
private theorem p10513 : Nat.Prime 10513 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 2), (73, 1)]) (.cons p2 (.cons p3 (.cons p73 .nil))) (by decide +kernel)
private theorem p155473 : Nat.Prime 155473 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (41, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p79 .nil)))) (by decide +kernel)
private theorem p621893 : Nat.Prime 621893 :=
  certified_prime (a:=2) (f:=[(2, 2), (155473, 1)]) (.cons p2 (.cons p155473 .nil)) (by decide +kernel)
private theorem p13075922219 : Nat.Prime 13075922219 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (10513, 1), (621893, 1)]) (.cons p2 (.cons p10513 (.cons p621893 .nil))) (by decide +kernel)
private theorem p5849 : Nat.Prime 5849 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (43, 1)]) (.cons p2 (.cons p17 (.cons p43 .nil))) (by decide +kernel)
private theorem p11699 : Nat.Prime 11699 :=
  certified_prime (a:=2) (f:=[(2, 1), (5849, 1)]) (.cons p2 (.cons p5849 .nil)) (by decide +kernel)
private theorem p23399 : Nat.Prime 23399 :=
  certified_prime (a:=17) (f:=[(2, 1), (11699, 1)]) (.cons p2 (.cons p11699 .nil)) (by decide +kernel)
private theorem p13075922777 : Nat.Prime 13075922777 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (7, 1), (17, 1), (587, 1), (23399, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p587 (.cons p23399 .nil))))) (by decide +kernel)
private theorem row28586 : Covered 28586 28587 :=
  one (certified_pair (j:=28586) (d:=279) p13075922219 p13075922777 (by decide +kernel))
private theorem p566833 : Nat.Prime 566833 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (7, 2), (241, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p241 .nil)))) (by decide +kernel)
private theorem p13076837311 : Nat.Prime 13076837311 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (769, 1), (566833, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p769 (.cons p566833 .nil))))) (by decide +kernel)
private theorem p13076837317 : Nat.Prime 13076837317 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 4), (6353, 2)]) (.cons p2 (.cons p3 (.cons p6353 .nil))) (by decide +kernel)
private theorem row28587 : Covered 28587 28588 :=
  one (certified_pair (j:=28587) (d:=3) p13076837311 p13076837317 (by decide +kernel))
private theorem p28351 : Nat.Prime 28351 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 4), (5, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p5273287 : Nat.Prime 5273287 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (31, 1), (28351, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p28351 .nil)))) (by decide +kernel)
private theorem p6538875881 : Nat.Prime 6538875881 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 3), (5, 1), (31, 1), (5273287, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p5273287 .nil)))) (by decide +kernel)
private theorem p13077751763 : Nat.Prime 13077751763 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (6538875881, 1)]) (.cons p2 (.cons p6538875881 .nil)) (by decide +kernel)
private theorem p2861 : Nat.Prime 2861 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p1836763 : Nat.Prime 1836763 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (107, 1), (2861, 1)]) (.cons p2 (.cons p3 (.cons p107 (.cons p2861 .nil)))) (by decide +kernel)
private theorem p13077752561 : Nat.Prime 13077752561 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (5, 1), (89, 1), (1836763, 1)]) (.cons p2 (.cons p5 (.cons p89 (.cons p1836763 .nil)))) (by decide +kernel)
private theorem row28588 : Covered 28588 28589 :=
  one (certified_pair (j:=28588) (d:=399) p13077751763 p13077752561 (by decide +kernel))
private theorem p2287 : Nat.Prime 2287 :=
  certified_prime (a:=19) (f:=[(2, 1), (3, 2), (127, 1)]) (.cons p2 (.cons p3 (.cons p127 .nil))) (by decide +kernel)
private theorem p13078666901 : Nat.Prime 13078666901 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 2), (5, 2), (13, 1), (53, 1), (83, 1), (2287, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p53 (.cons p83 (.cons p2287 .nil)))))) (by decide +kernel)
private theorem p112067 : Nat.Prime 112067 :=
  certified_prime (a:=2) (f:=[(2, 1), (137, 1), (409, 1)]) (.cons p2 (.cons p137 (.cons p409 .nil))) (by decide +kernel)
private theorem p934190513 : Nat.Prime 934190513 :=
  certified_prime (a:=3) (f:=[(2, 4), (521, 1), (112067, 1)]) (.cons p2 (.cons p521 (.cons p112067 .nil))) (by decide +kernel)
private theorem p13078667183 : Nat.Prime 13078667183 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 1), (934190513, 1)]) (.cons p2 (.cons p7 (.cons p934190513 .nil))) (by decide +kernel)
private theorem row28589 : Covered 28589 28590 :=
  one (certified_pair (j:=28589) (d:=141) p13078666901 p13078667183 (by decide +kernel))
private theorem p115769 : Nat.Prime 115769 :=
  certified_prime (a:=3) (f:=[(2, 3), (29, 1), (499, 1)]) (.cons p2 (.cons p29 (.cons p499 .nil))) (by decide +kernel)
private theorem p13079581621 : Nat.Prime 13079581621 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (269, 1), (115769, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p269 (.cons p115769 .nil)))))) (by decide +kernel)
private theorem p497701 : Nat.Prime 497701 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (5, 2), (7, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p79 .nil))))) (by decide +kernel)
private theorem p2179930381 : Nat.Prime 2179930381 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (73, 1), (497701, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p73 (.cons p497701 .nil))))) (by decide +kernel)
private theorem p13079582287 : Nat.Prime 13079582287 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (2179930381, 1)]) (.cons p2 (.cons p3 (.cons p2179930381 .nil))) (by decide +kernel)
private theorem row28590 : Covered 28590 28591 :=
  one (certified_pair (j:=28590) (d:=333) p13079581621 p13079582287 (by decide +kernel))
private theorem p156241 : Nat.Prime 156241 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 2), (5, 1), (7, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p31 .nil))))) (by decide +kernel)
private theorem p71870861 : Nat.Prime 71870861 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (23, 1), (156241, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p156241 .nil)))) (by decide +kernel)
private theorem p13080496703 : Nat.Prime 13080496703 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 1), (13, 1), (71870861, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p71870861 .nil)))) (by decide +kernel)
private theorem p7489 : Nat.Prime 7489 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p33589 : Nat.Prime 33589 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (311, 1)]) (.cons p2 (.cons p3 (.cons p311 .nil))) (by decide +kernel)
private theorem p13080497093 : Nat.Prime 13080497093 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (13, 1), (7489, 1), (33589, 1)]) (.cons p2 (.cons p13 (.cons p7489 (.cons p33589 .nil)))) (by decide +kernel)
private theorem row28591 : Covered 28591 28592 :=
  one (certified_pair (j:=28591) (d:=195) p13080496703 p13080497093 (by decide +kernel))
private theorem p3049 : Nat.Prime 3049 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (127, 1)]) (.cons p2 (.cons p3 (.cons p127 .nil))) (by decide +kernel)
private theorem p2145197 : Nat.Prime 2145197 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (31547, 1)]) (.cons p2 (.cons p17 (.cons p31547 .nil))) (by decide +kernel)
private theorem p13081411307 : Nat.Prime 13081411307 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3049, 1), (2145197, 1)]) (.cons p2 (.cons p3049 (.cons p2145197 .nil))) (by decide +kernel)
private theorem p12641 : Nat.Prime 12641 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (79, 1)]) (.cons p2 (.cons p5 (.cons p79 .nil))) (by decide +kernel)
private theorem p13081412441 : Nat.Prime 13081412441 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 1), (41, 1), (631, 1), (12641, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p631 (.cons p12641 .nil))))) (by decide +kernel)
private theorem row28592 : Covered 28592 28593 :=
  one (certified_pair (j:=28592) (d:=567) p13081411307 p13081412441 (by decide +kernel))
private theorem p2417 : Nat.Prime 2417 :=
  certified_prime (a:=3) (f:=[(2, 4), (151, 1)]) (.cons p2 (.cons p151 .nil)) (by decide +kernel)
private theorem p10613 : Nat.Prime 10613 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (379, 1)]) (.cons p2 (.cons p7 (.cons p379 .nil))) (by decide +kernel)
private theorem p13082326711 : Nat.Prime 13082326711 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (17, 1), (2417, 1), (10613, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p2417 (.cons p10613 .nil)))))) (by decide +kernel)
private theorem p13082327053 : Nat.Prime 13082327053 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (43, 1), (103, 1), (131, 1), (1879, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p103 (.cons p131 (.cons p1879 .nil)))))) (by decide +kernel)
private theorem row28593 : Covered 28593 28594 :=
  one (certified_pair (j:=28593) (d:=171) p13082326711 p13082327053 (by decide +kernel))
private theorem p333331 : Nat.Prime 333331 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (41, 1), (271, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 (.cons p271 .nil))))) (by decide +kernel)
private theorem p13083241751 : Nat.Prime 13083241751 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 1), (5, 3), (157, 1), (333331, 1)]) (.cons p2 (.cons p5 (.cons p157 (.cons p333331 .nil)))) (by decide +kernel)
private theorem p4474433 : Nat.Prime 4474433 :=
  certified_prime (a:=3) (f:=[(2, 6), (151, 1), (463, 1)]) (.cons p2 (.cons p151 (.cons p463 .nil))) (by decide +kernel)
private theorem p13083242093 : Nat.Prime 13083242093 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (17, 1), (43, 1), (4474433, 1)]) (.cons p2 (.cons p17 (.cons p43 (.cons p4474433 .nil)))) (by decide +kernel)
private theorem row28594 : Covered 28594 28595 :=
  one (certified_pair (j:=28594) (d:=171) p13083241751 p13083242093 (by decide +kernel))
private theorem p13084156961 : Nat.Prime 13084156961 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (5, 1), (7, 1), (19, 1), (43, 1), (79, 1), (181, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p19 (.cons p43 (.cons p79 (.cons p181 .nil))))))) (by decide +kernel)
private theorem p2749 : Nat.Prime 2749 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (229, 1)]) (.cons p2 (.cons p3 (.cons p229 .nil))) (by decide +kernel)
private theorem p802709 : Nat.Prime 802709 :=
  certified_prime (a:=2) (f:=[(2, 2), (73, 1), (2749, 1)]) (.cons p2 (.cons p73 (.cons p2749 .nil))) (by decide +kernel)
private theorem p40135451 : Nat.Prime 40135451 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (802709, 1)]) (.cons p2 (.cons p5 (.cons p802709 .nil))) (by decide +kernel)
private theorem p13084157027 : Nat.Prime 13084157027 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (163, 1), (40135451, 1)]) (.cons p2 (.cons p163 (.cons p40135451 .nil))) (by decide +kernel)
private theorem row28595 : Covered 28595 28596 :=
  one (certified_pair (j:=28595) (d:=33) p13084156961 p13084157027 (by decide +kernel))
private theorem p11358569 : Nat.Prime 11358569 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (149, 1), (733, 1)]) (.cons p2 (.cons p13 (.cons p149 (.cons p733 .nil)))) (by decide +kernel)
private theorem p272605657 : Nat.Prime 272605657 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (11358569, 1)]) (.cons p2 (.cons p3 (.cons p11358569 .nil))) (by decide +kernel)
private theorem p13085071537 : Nat.Prime 13085071537 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 4), (3, 1), (272605657, 1)]) (.cons p2 (.cons p3 (.cons p272605657 .nil))) (by decide +kernel)
private theorem p13085072659 : Nat.Prime 13085072659 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (3, 2), (7, 1), (29, 1), (31, 1), (71, 1), (1627, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 (.cons p31 (.cons p71 (.cons p1627 .nil))))))) (by decide +kernel)
private theorem row28596 : Covered 28596 28597 :=
  one (certified_pair (j:=28596) (d:=561) p13085071537 p13085072659 (by decide +kernel))
private theorem p2207 : Nat.Prime 2207 :=
  certified_prime (a:=5) (f:=[(2, 1), (1103, 1)]) (.cons p2 (.cons p1103 .nil)) (by decide +kernel)
private theorem p4561 : Nat.Prime 4561 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (5, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p592931 : Nat.Prime 592931 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (13, 1), (4561, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p4561 .nil)))) (by decide +kernel)
private theorem p13085987171 : Nat.Prime 13085987171 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (2207, 1), (592931, 1)]) (.cons p2 (.cons p5 (.cons p2207 (.cons p592931 .nil)))) (by decide +kernel)
private theorem p11789 : Nat.Prime 11789 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (421, 1)]) (.cons p2 (.cons p7 (.cons p421 .nil))) (by decide +kernel)
private theorem p1508993 : Nat.Prime 1508993 :=
  certified_prime (a:=3) (f:=[(2, 7), (11789, 1)]) (.cons p2 (.cons p11789 .nil)) (by decide +kernel)
private theorem p13085987297 : Nat.Prime 13085987297 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (271, 1), (1508993, 1)]) (.cons p2 (.cons p271 (.cons p1508993 .nil))) (by decide +kernel)
private theorem row28597 : Covered 28597 28598 :=
  one (certified_pair (j:=28597) (d:=63) p13085987171 p13085987297 (by decide +kernel))
private theorem p1213 : Nat.Prime 1213 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p101 .nil))) (by decide +kernel)
private theorem p152173277 : Nat.Prime 152173277 :=
  certified_prime (a:=2) (f:=[(2, 2), (79, 1), (397, 1), (1213, 1)]) (.cons p2 (.cons p79 (.cons p397 (.cons p1213 .nil)))) (by decide +kernel)
private theorem p13086901823 : Nat.Prime 13086901823 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (43, 1), (152173277, 1)]) (.cons p2 (.cons p43 (.cons p152173277 .nil))) (by decide +kernel)
private theorem p44129 : Nat.Prime 44129 :=
  certified_prime (a:=3) (f:=[(2, 5), (7, 1), (197, 1)]) (.cons p2 (.cons p7 (.cons p197 .nil))) (by decide +kernel)
private theorem p1941677 : Nat.Prime 1941677 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (44129, 1)]) (.cons p2 (.cons p11 (.cons p44129 .nil))) (by decide +kernel)
private theorem p13086902981 : Nat.Prime 13086902981 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (337, 1), (1941677, 1)]) (.cons p2 (.cons p5 (.cons p337 (.cons p1941677 .nil)))) (by decide +kernel)
private theorem row28598 : Covered 28598 28599 :=
  one (certified_pair (j:=28598) (d:=579) p13086901823 p13086902981 (by decide +kernel))
private theorem p201413 : Nat.Prime 201413 :=
  certified_prime (a:=2) (f:=[(2, 2), (43, 1), (1171, 1)]) (.cons p2 (.cons p43 (.cons p1171 .nil))) (by decide +kernel)
private theorem p22961083 : Nat.Prime 22961083 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (19, 1), (201413, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p201413 .nil)))) (by decide +kernel)
private theorem p13087817311 : Nat.Prime 13087817311 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (19, 1), (22961083, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p22961083 .nil))))) (by decide +kernel)
private theorem p121183499 : Nat.Prime 121183499 :=
  certified_prime (a:=2) (f:=[(2, 1), (281, 1), (383, 1), (563, 1)]) (.cons p2 (.cons p281 (.cons p383 (.cons p563 .nil)))) (by decide +kernel)
private theorem p13087817893 : Nat.Prime 13087817893 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 2), (3, 3), (121183499, 1)]) (.cons p2 (.cons p3 (.cons p121183499 .nil))) (by decide +kernel)
private theorem row28599 : Covered 28599 28600 :=
  one (certified_pair (j:=28599) (d:=291) p13087817311 p13087817893 (by decide +kernel))
private theorem p877 : Nat.Prime 877 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p73 .nil))) (by decide +kernel)
private theorem p850691 : Nat.Prime 850691 :=
  certified_prime (a:=10) (f:=[(2, 1), (5, 1), (97, 1), (877, 1)]) (.cons p2 (.cons p5 (.cons p97 (.cons p877 .nil)))) (by decide +kernel)
private theorem p13088731727 : Nat.Prime 13088731727 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 2), (157, 1), (850691, 1)]) (.cons p2 (.cons p7 (.cons p157 (.cons p850691 .nil)))) (by decide +kernel)
private theorem p348661 : Nat.Prime 348661 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (5, 1), (13, 1), (149, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p149 .nil))))) (by decide +kernel)
private theorem p13088733941 : Nat.Prime 13088733941 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (1877, 1), (348661, 1)]) (.cons p2 (.cons p5 (.cons p1877 (.cons p348661 .nil)))) (by decide +kernel)
private theorem row28600 : Covered 28600 28601 :=
  one (certified_pair (j:=28600) (d:=1107) p13088731727 p13088733941 (by decide +kernel))
private theorem p9137 : Nat.Prime 9137 :=
  certified_prime (a:=3) (f:=[(2, 4), (571, 1)]) (.cons p2 (.cons p571 .nil)) (by decide +kernel)
private theorem p2713 : Nat.Prime 2713 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p113 .nil))) (by decide +kernel)
private theorem p10853 : Nat.Prime 10853 :=
  certified_prime (a:=2) (f:=[(2, 2), (2713, 1)]) (.cons p2 (.cons p2713 .nil)) (by decide +kernel)
private theorem p716299 : Nat.Prime 716299 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (10853, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p10853 .nil)))) (by decide +kernel)
private theorem p13089647927 : Nat.Prime 13089647927 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (9137, 1), (716299, 1)]) (.cons p2 (.cons p9137 (.cons p716299 .nil))) (by decide +kernel)
private theorem p46591 : Nat.Prime 46591 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (1553, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1553 .nil)))) (by decide +kernel)
private theorem p1951 : Nat.Prime 1951 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p70237 : Nat.Prime 70237 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (1951, 1)]) (.cons p2 (.cons p3 (.cons p1951 .nil))) (by decide +kernel)
private theorem p13089648269 : Nat.Prime 13089648269 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (46591, 1), (70237, 1)]) (.cons p2 (.cons p46591 (.cons p70237 .nil))) (by decide +kernel)
private theorem row28601 : Covered 28601 28602 :=
  one (certified_pair (j:=28601) (d:=171) p13089647927 p13089648269 (by decide +kernel))
private theorem p75703 : Nat.Prime 75703 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (11, 1), (31, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p31 (.cons p37 .nil))))) (by decide +kernel)
private theorem p198341861 : Nat.Prime 198341861 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (131, 1), (75703, 1)]) (.cons p2 (.cons p5 (.cons p131 (.cons p75703 .nil)))) (by decide +kernel)
private theorem p13090562827 : Nat.Prime 13090562827 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (198341861, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p198341861 .nil)))) (by decide +kernel)
private theorem p3299 : Nat.Prime 3299 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (97, 1)]) (.cons p2 (.cons p17 (.cons p97 .nil))) (by decide +kernel)
private theorem p13090563961 : Nat.Prime 13090563961 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 3), (3, 1), (5, 1), (43, 1), (769, 1), (3299, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43 (.cons p769 (.cons p3299 .nil)))))) (by decide +kernel)
private theorem row28602 : Covered 28602 28603 :=
  one (certified_pair (j:=28602) (d:=567) p13090562827 p13090563961 (by decide +kernel))
private theorem p9843217 : Nat.Prime 9843217 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (19, 1), (43, 1), (251, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p43 (.cons p251 .nil))))) (by decide +kernel)
private theorem p13091478611 : Nat.Prime 13091478611 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (19, 1), (9843217, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p19 (.cons p9843217 .nil))))) (by decide +kernel)
private theorem p88037 : Nat.Prime 88037 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (1693, 1)]) (.cons p2 (.cons p13 (.cons p1693 .nil))) (by decide +kernel)
private theorem p528223 : Nat.Prime 528223 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (88037, 1)]) (.cons p2 (.cons p3 (.cons p88037 .nil))) (by decide +kernel)
private theorem p13091478833 : Nat.Prime 13091478833 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (1549, 1), (528223, 1)]) (.cons p2 (.cons p1549 (.cons p528223 .nil))) (by decide +kernel)
private theorem row28603 : Covered 28603 28604 :=
  one (certified_pair (j:=28603) (d:=111) p13091478611 p13091478833 (by decide +kernel))
private theorem p4513 : Nat.Prime 4513 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p18131 : Nat.Prime 18131 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 2), (37, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p37 .nil)))) (by decide +kernel)
private theorem p36263 : Nat.Prime 36263 :=
  certified_prime (a:=5) (f:=[(2, 1), (18131, 1)]) (.cons p2 (.cons p18131 .nil)) (by decide +kernel)
private theorem p13092393521 : Nat.Prime 13092393521 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (5, 1), (4513, 1), (36263, 1)]) (.cons p2 (.cons p5 (.cons p4513 (.cons p36263 .nil)))) (by decide +kernel)
private theorem p13092394643 : Nat.Prime 13092394643 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (43, 1), (53, 1), (883, 1), (3253, 1)]) (.cons p2 (.cons p43 (.cons p53 (.cons p883 (.cons p3253 .nil))))) (by decide +kernel)
private theorem row28604 : Covered 28604 28605 :=
  one (certified_pair (j:=28604) (d:=561) p13092393521 p13092394643 (by decide +kernel))
private theorem p13093309351 : Nat.Prime 13093309351 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (3, 2), (5, 2), (11, 1), (47, 1), (167, 1), (337, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p47 (.cons p167 (.cons p337 .nil))))))) (by decide +kernel)
private theorem p3539 : Nat.Prime 3539 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (61, 1)]) (.cons p2 (.cons p29 (.cons p61 .nil))) (by decide +kernel)
private theorem p25374631 : Nat.Prime 25374631 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (239, 1), (3539, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p239 (.cons p3539 .nil))))) (by decide +kernel)
private theorem p13093309597 : Nat.Prime 13093309597 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (43, 1), (25374631, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p25374631 .nil)))) (by decide +kernel)
private theorem row28605 : Covered 28605 28606 :=
  one (certified_pair (j:=28605) (d:=123) p13093309351 p13093309597 (by decide +kernel))
private theorem p24793 : Nat.Prime 24793 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (1033, 1)]) (.cons p2 (.cons p3 (.cons p1033 .nil))) (by decide +kernel)
private theorem p26407 : Nat.Prime 26407 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 4), (163, 1)]) (.cons p2 (.cons p3 (.cons p163 .nil))) (by decide +kernel)
private theorem p264071 : Nat.Prime 264071 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (26407, 1)]) (.cons p2 (.cons p5 (.cons p26407 .nil))) (by decide +kernel)
private theorem p13094224607 : Nat.Prime 13094224607 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (24793, 1), (264071, 1)]) (.cons p2 (.cons p24793 (.cons p264071 .nil))) (by decide +kernel)
private theorem p1635143 : Nat.Prime 1635143 :=
  certified_prime (a:=5) (f:=[(2, 1), (79, 2), (131, 1)]) (.cons p2 (.cons p79 (.cons p131 .nil))) (by decide +kernel)
private theorem p297596027 : Nat.Prime 297596027 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (13, 1), (1635143, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p1635143 .nil)))) (by decide +kernel)
private theorem p13094225189 : Nat.Prime 13094225189 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (11, 1), (297596027, 1)]) (.cons p2 (.cons p11 (.cons p297596027 .nil))) (by decide +kernel)
private theorem row28606 : Covered 28606 28607 :=
  one (certified_pair (j:=28606) (d:=291) p13094224607 p13094225189 (by decide +kernel))
private theorem p13883 : Nat.Prime 13883 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (631, 1)]) (.cons p2 (.cons p11 (.cons p631 .nil))) (by decide +kernel)
private theorem p13095139751 : Nat.Prime 13095139751 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 3), (7, 3), (11, 1), (13883, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p13883 .nil))))) (by decide +kernel)
private theorem p1206703 : Nat.Prime 1206703 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (7, 1), (61, 1), (157, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p61 (.cons p157 .nil))))) (by decide +kernel)
private theorem p13095140957 : Nat.Prime 13095140957 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (2713, 1), (1206703, 1)]) (.cons p2 (.cons p2713 (.cons p1206703 .nil))) (by decide +kernel)
private theorem row28607 : Covered 28607 28608 :=
  one (certified_pair (j:=28607) (d:=603) p13095139751 p13095140957 (by decide +kernel))
private theorem p3931 : Nat.Prime 3931 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p131 .nil)))) (by decide +kernel)
private theorem p7211 : Nat.Prime 7211 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (103, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p103 .nil)))) (by decide +kernel)
private theorem p13096055743 : Nat.Prime 13096055743 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (3931, 1), (7211, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p3931 (.cons p7211 .nil)))))) (by decide +kernel)
private theorem p251171 : Nat.Prime 251171 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (25117, 1)]) (.cons p2 (.cons p5 (.cons p25117 .nil))) (by decide +kernel)
private theorem p13096055941 : Nat.Prime 13096055941 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (11, 1), (79, 1), (251171, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p79 (.cons p251171 .nil)))))) (by decide +kernel)
private theorem row28608 : Covered 28608 28609 :=
  one (certified_pair (j:=28608) (d:=99) p13096055743 p13096055941 (by decide +kernel))
private theorem p3739 : Nat.Prime 3739 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (7, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p89 .nil)))) (by decide +kernel)
private theorem p9354979 : Nat.Prime 9354979 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (139, 1), (3739, 1)]) (.cons p2 (.cons p3 (.cons p139 (.cons p3739 .nil)))) (by decide +kernel)
private theorem p37419917 : Nat.Prime 37419917 :=
  certified_prime (a:=2) (f:=[(2, 2), (9354979, 1)]) (.cons p2 (.cons p9354979 .nil)) (by decide +kernel)
private theorem p13096970951 : Nat.Prime 13096970951 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 2), (7, 1), (37419917, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p37419917 .nil)))) (by decide +kernel)
private theorem p1283 : Nat.Prime 1283 :=
  certified_prime (a:=2) (f:=[(2, 1), (641, 1)]) (.cons p2 (.cons p641 .nil)) (by decide +kernel)
private theorem p127601 : Nat.Prime 127601 :=
  certified_prime (a:=6) (f:=[(2, 4), (5, 2), (11, 1), (29, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p29 .nil)))) (by decide +kernel)
private theorem p2552021 : Nat.Prime 2552021 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (127601, 1)]) (.cons p2 (.cons p5 (.cons p127601 .nil))) (by decide +kernel)
private theorem p13096971773 : Nat.Prime 13096971773 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (1283, 1), (2552021, 1)]) (.cons p2 (.cons p1283 (.cons p2552021 .nil))) (by decide +kernel)
private theorem row28609 : Covered 28609 28610 :=
  one (certified_pair (j:=28609) (d:=411) p13096970951 p13096971773 (by decide +kernel))
private theorem p14327 : Nat.Prime 14327 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (19, 1), (29, 1)]) (.cons p2 (.cons p13 (.cons p19 (.cons p29 .nil)))) (by decide +kernel)
private theorem p13097886671 : Nat.Prime 13097886671 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (11, 1), (8311, 1), (14327, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p8311 (.cons p14327 .nil))))) (by decide +kernel)
private theorem p1093 : Nat.Prime 1093 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p4373 : Nat.Prime 4373 :=
  certified_prime (a:=2) (f:=[(2, 2), (1093, 1)]) (.cons p2 (.cons p1093 .nil)) (by decide +kernel)
private theorem p2693 : Nat.Prime 2693 :=
  certified_prime (a:=2) (f:=[(2, 2), (673, 1)]) (.cons p2 (.cons p673 .nil)) (by decide +kernel)
private theorem p5387 : Nat.Prime 5387 :=
  certified_prime (a:=2) (f:=[(2, 1), (2693, 1)]) (.cons p2 (.cons p2693 .nil)) (by decide +kernel)
private theorem p13097887157 : Nat.Prime 13097887157 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (139, 1), (4373, 1), (5387, 1)]) (.cons p2 (.cons p139 (.cons p4373 (.cons p5387 .nil)))) (by decide +kernel)
private theorem row28610 : Covered 28610 28611 :=
  one (certified_pair (j:=28610) (d:=243) p13097886671 p13097887157 (by decide +kernel))
private theorem p4529323 : Nat.Prime 4529323 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (103, 1), (349, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p103 (.cons p349 .nil))))) (by decide +kernel)
private theorem p13098802117 : Nat.Prime 13098802117 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (241, 1), (4529323, 1)]) (.cons p2 (.cons p3 (.cons p241 (.cons p4529323 .nil)))) (by decide +kernel)
private theorem p87803 : Nat.Prime 87803 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (13, 1), (307, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p307 .nil)))) (by decide +kernel)
private theorem p103958753 : Nat.Prime 103958753 :=
  certified_prime (a:=3) (f:=[(2, 5), (37, 1), (87803, 1)]) (.cons p2 (.cons p37 (.cons p87803 .nil))) (by decide +kernel)
private theorem p13098802879 : Nat.Prime 13098802879 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (3, 2), (7, 1), (103958753, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p103958753 .nil)))) (by decide +kernel)
private theorem row28611 : Covered 28611 28612 :=
  one (certified_pair (j:=28611) (d:=381) p13098802117 p13098802879 (by decide +kernel))
private theorem p14522969 : Nat.Prime 14522969 :=
  certified_prime (a:=3) (f:=[(2, 3), (29, 1), (59, 1), (1061, 1)]) (.cons p2 (.cons p29 (.cons p59 (.cons p1061 .nil)))) (by decide +kernel)
private theorem p13099718039 : Nat.Prime 13099718039 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (11, 1), (41, 1), (14522969, 1)]) (.cons p2 (.cons p11 (.cons p41 (.cons p14522969 .nil)))) (by decide +kernel)
private theorem p1511971 : Nat.Prime 1511971 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (101, 1), (499, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p101 (.cons p499 .nil))))) (by decide +kernel)
private theorem p9071827 : Nat.Prime 9071827 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1511971, 1)]) (.cons p2 (.cons p3 (.cons p1511971 .nil))) (by decide +kernel)
private theorem p13099718189 : Nat.Prime 13099718189 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (19, 2), (9071827, 1)]) (.cons p2 (.cons p19 (.cons p9071827 .nil))) (by decide +kernel)
private theorem row28612 : Covered 28612 28613 :=
  one (certified_pair (j:=28612) (d:=75) p13099718039 p13099718189 (by decide +kernel))
private theorem p128857 : Nat.Prime 128857 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (7, 1), (13, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p59 .nil))))) (by decide +kernel)
private theorem p13100633477 : Nat.Prime 13100633477 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (3631, 1), (128857, 1)]) (.cons p2 (.cons p7 (.cons p3631 (.cons p128857 .nil)))) (by decide +kernel)
private theorem p18691 : Nat.Prime 18691 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p89 .nil))))) (by decide +kernel)
private theorem p87613 : Nat.Prime 87613 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 2), (149, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p149 .nil)))) (by decide +kernel)
private theorem p350453 : Nat.Prime 350453 :=
  certified_prime (a:=2) (f:=[(2, 2), (87613, 1)]) (.cons p2 (.cons p87613 .nil)) (by decide +kernel)
private theorem p13100634047 : Nat.Prime 13100634047 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (18691, 1), (350453, 1)]) (.cons p2 (.cons p18691 (.cons p350453 .nil))) (by decide +kernel)
private theorem row28613 : Covered 28613 28614 :=
  one (certified_pair (j:=28613) (d:=285) p13100633477 p13100634047 (by decide +kernel))
private theorem p3803 : Nat.Prime 3803 :=
  certified_prime (a:=2) (f:=[(2, 1), (1901, 1)]) (.cons p2 (.cons p1901 .nil)) (by decide +kernel)
private theorem p5981 : Nat.Prime 5981 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (13, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p23 .nil)))) (by decide +kernel)
private theorem p272948917 : Nat.Prime 272948917 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (3803, 1), (5981, 1)]) (.cons p2 (.cons p3 (.cons p3803 (.cons p5981 .nil)))) (by decide +kernel)
private theorem p13101548017 : Nat.Prime 13101548017 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 4), (3, 1), (272948917, 1)]) (.cons p2 (.cons p3 (.cons p272948917 .nil))) (by decide +kernel)
private theorem p1895479 : Nat.Prime 1895479 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (19, 1), (1279, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 (.cons p1279 .nil))))) (by decide +kernel)
private theorem p727863937 : Nat.Prime 727863937 :=
  certified_prime (a:=5) (f:=[(2, 7), (3, 1), (1895479, 1)]) (.cons p2 (.cons p3 (.cons p1895479 .nil))) (by decide +kernel)
private theorem p13101550867 : Nat.Prime 13101550867 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 2), (727863937, 1)]) (.cons p2 (.cons p3 (.cons p727863937 .nil))) (by decide +kernel)
private theorem row28614 : Covered 28614 28615 :=
  one (certified_pair (j:=28614) (d:=1425) p13101548017 p13101550867 (by decide +kernel))
private theorem p14304001 : Nat.Prime 14304001 :=
  certified_prime (a:=14) (f:=[(2, 8), (3, 1), (5, 3), (149, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p149 .nil)))) (by decide +kernel)
private theorem p13102464917 : Nat.Prime 13102464917 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (229, 1), (14304001, 1)]) (.cons p2 (.cons p229 (.cons p14304001 .nil))) (by decide +kernel)
private theorem p5199391 : Nat.Prime 5199391 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 4), (5, 1), (7, 2), (131, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p131 .nil))))) (by decide +kernel)
private theorem p187178077 : Nat.Prime 187178077 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5199391, 1)]) (.cons p2 (.cons p3 (.cons p5199391 .nil))) (by decide +kernel)
private theorem p13102465391 : Nat.Prime 13102465391 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (187178077, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p187178077 .nil)))) (by decide +kernel)
private theorem row28615 : Covered 28615 28616 :=
  one (certified_pair (j:=28615) (d:=237) p13102464917 p13102465391 (by decide +kernel))
private theorem p24967 : Nat.Prime 24967 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (19, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p73 .nil)))) (by decide +kernel)
private theorem p6551690339 : Nat.Prime 6551690339 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (179, 1), (733, 1), (24967, 1)]) (.cons p2 (.cons p179 (.cons p733 (.cons p24967 .nil)))) (by decide +kernel)
private theorem p13103380679 : Nat.Prime 13103380679 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (6551690339, 1)]) (.cons p2 (.cons p6551690339 .nil)) (by decide +kernel)
private theorem p2671 : Nat.Prime 2671 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p89 .nil)))) (by decide +kernel)
private theorem p13103381117 : Nat.Prime 13103381117 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (241, 1), (727, 1), (2671, 1)]) (.cons p2 (.cons p7 (.cons p241 (.cons p727 (.cons p2671 .nil))))) (by decide +kernel)
private theorem row28616 : Covered 28616 28617 :=
  one (certified_pair (j:=28616) (d:=219) p13103380679 p13103381117 (by decide +kernel))
private theorem p9539 : Nat.Prime 9539 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (251, 1)]) (.cons p2 (.cons p19 (.cons p251 .nil))) (by decide +kernel)
private theorem p13104296641 : Nat.Prime 13104296641 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 6), (3, 4), (5, 1), (53, 1), (9539, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p53 (.cons p9539 .nil))))) (by decide +kernel)
private theorem p51907 : Nat.Prime 51907 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (41, 1), (211, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p211 .nil)))) (by decide +kernel)
private theorem p207629 : Nat.Prime 207629 :=
  certified_prime (a:=2) (f:=[(2, 2), (51907, 1)]) (.cons p2 (.cons p51907 .nil)) (by decide +kernel)
private theorem p13104296707 : Nat.Prime 13104296707 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (67, 1), (157, 1), (207629, 1)]) (.cons p2 (.cons p3 (.cons p67 (.cons p157 (.cons p207629 .nil))))) (by decide +kernel)
private theorem row28617 : Covered 28617 28618 :=
  one (certified_pair (j:=28617) (d:=33) p13104296641 p13104296707 (by decide +kernel))
private theorem p46811 : Nat.Prime 46811 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (31, 1), (151, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p151 .nil)))) (by decide +kernel)
private theorem p2808661 : Nat.Prime 2808661 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (46811, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p46811 .nil)))) (by decide +kernel)
private theorem p13105212227 : Nat.Prime 13105212227 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (2333, 1), (2808661, 1)]) (.cons p2 (.cons p2333 (.cons p2808661 .nil))) (by decide +kernel)
private theorem p332417 : Nat.Prime 332417 :=
  certified_prime (a:=3) (f:=[(2, 7), (7, 2), (53, 1)]) (.cons p2 (.cons p7 (.cons p53 .nil))) (by decide +kernel)
private theorem p2659337 : Nat.Prime 2659337 :=
  certified_prime (a:=3) (f:=[(2, 3), (332417, 1)]) (.cons p2 (.cons p332417 .nil)) (by decide +kernel)
private theorem p13105212737 : Nat.Prime 13105212737 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 6), (7, 1), (11, 1), (2659337, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p2659337 .nil)))) (by decide +kernel)
private theorem row28618 : Covered 28618 28619 :=
  one (certified_pair (j:=28618) (d:=255) p13105212227 p13105212737 (by decide +kernel))
private theorem p13873 : Nat.Prime 13873 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (17, 2)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p13106128307 : Nat.Prime 13106128307 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (41, 2), (281, 1), (13873, 1)]) (.cons p2 (.cons p41 (.cons p281 (.cons p13873 .nil)))) (by decide +kernel)
private theorem p117019003 : Nat.Prime 117019003 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (29, 1), (41, 1), (47, 1), (349, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p41 (.cons p47 (.cons p349 .nil)))))) (by decide +kernel)
private theorem p13106128337 : Nat.Prime 13106128337 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (7, 1), (117019003, 1)]) (.cons p2 (.cons p7 (.cons p117019003 .nil))) (by decide +kernel)
private theorem row28619 : Covered 28619 28620 :=
  one (certified_pair (j:=28619) (d:=15) p13106128307 p13106128337 (by decide +kernel))
private theorem p9133 : Nat.Prime 9133 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (761, 1)]) (.cons p2 (.cons p3 (.cons p761 .nil))) (by decide +kernel)
private theorem p54799 : Nat.Prime 54799 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (9133, 1)]) (.cons p2 (.cons p3 (.cons p9133 .nil))) (by decide +kernel)
private theorem p182042279 : Nat.Prime 182042279 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 1), (151, 1), (54799, 1)]) (.cons p2 (.cons p11 (.cons p151 (.cons p54799 .nil)))) (by decide +kernel)
private theorem p13107044089 : Nat.Prime 13107044089 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 3), (3, 2), (182042279, 1)]) (.cons p2 (.cons p3 (.cons p182042279 .nil))) (by decide +kernel)
private theorem p2707 : Nat.Prime 2707 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p41 .nil)))) (by decide +kernel)
private theorem p97453 : Nat.Prime 97453 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (2707, 1)]) (.cons p2 (.cons p3 (.cons p2707 .nil))) (by decide +kernel)
private theorem p2338873 : Nat.Prime 2338873 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (97453, 1)]) (.cons p2 (.cons p3 (.cons p97453 .nil))) (by decide +kernel)
private theorem p2184507383 : Nat.Prime 2184507383 :=
  certified_prime (a:=5) (f:=[(2, 1), (467, 1), (2338873, 1)]) (.cons p2 (.cons p467 (.cons p2338873 .nil))) (by decide +kernel)
private theorem p13107044299 : Nat.Prime 13107044299 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (2184507383, 1)]) (.cons p2 (.cons p3 (.cons p2184507383 .nil))) (by decide +kernel)
private theorem row28620 : Covered 28620 28621 :=
  one (certified_pair (j:=28620) (d:=105) p13107044089 p13107044299 (by decide +kernel))
private theorem p11538697 : Nat.Prime 11538697 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (13, 1), (31, 1), (1193, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p31 (.cons p1193 .nil))))) (by decide +kernel)
private theorem p46154789 : Nat.Prime 46154789 :=
  certified_prime (a:=2) (f:=[(2, 2), (11538697, 1)]) (.cons p2 (.cons p11538697 .nil)) (by decide +kernel)
private theorem p13107960077 : Nat.Prime 13107960077 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (71, 1), (46154789, 1)]) (.cons p2 (.cons p71 (.cons p46154789 .nil))) (by decide +kernel)
private theorem p595816369 : Nat.Prime 595816369 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 1), (7, 1), (29, 1), (47, 1), (1301, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 (.cons p47 (.cons p1301 .nil)))))) (by decide +kernel)
private theorem p13107960119 : Nat.Prime 13107960119 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (11, 1), (595816369, 1)]) (.cons p2 (.cons p11 (.cons p595816369 .nil))) (by decide +kernel)
private theorem row28621 : Covered 28621 28622 :=
  one (certified_pair (j:=28621) (d:=21) p13107960077 p13107960119 (by decide +kernel))
private theorem p1873 : Nat.Prime 1873 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p4201 : Nat.Prime 4201 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (5, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p13108876019 : Nat.Prime 13108876019 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 2), (17, 1), (1873, 1), (4201, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p1873 (.cons p4201 .nil))))) (by decide +kernel)
private theorem p24859 : Nat.Prime 24859 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (1381, 1)]) (.cons p2 (.cons p3 (.cons p1381 .nil))) (by decide +kernel)
private theorem p447463 : Nat.Prime 447463 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (24859, 1)]) (.cons p2 (.cons p3 (.cons p24859 .nil))) (by decide +kernel)
private theorem p13108876049 : Nat.Prime 13108876049 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (1831, 1), (447463, 1)]) (.cons p2 (.cons p1831 (.cons p447463 .nil))) (by decide +kernel)
private theorem row28622 : Covered 28622 28623 :=
  one (certified_pair (j:=28622) (d:=15) p13108876019 p13108876049 (by decide +kernel))
private theorem p3677 : Nat.Prime 3677 :=
  certified_prime (a:=2) (f:=[(2, 2), (919, 1)]) (.cons p2 (.cons p919 .nil)) (by decide +kernel)
private theorem p13109791951 : Nat.Prime 13109791951 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 3), (5, 2), (19, 1), (139, 1), (3677, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p139 (.cons p3677 .nil)))))) (by decide +kernel)
private theorem p298411 : Nat.Prime 298411 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (7, 3), (29, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p29 .nil))))) (by decide +kernel)
private theorem p13109792053 : Nat.Prime 13109792053 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (523, 1), (298411, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p523 (.cons p298411 .nil))))) (by decide +kernel)
private theorem row28623 : Covered 28623 28624 :=
  one (certified_pair (j:=28623) (d:=51) p13109791951 p13109792053 (by decide +kernel))
private theorem p13110707837 : Nat.Prime 13110707837 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (17, 1), (89, 1), (1451, 1), (1493, 1)]) (.cons p2 (.cons p17 (.cons p89 (.cons p1451 (.cons p1493 .nil))))) (by decide +kernel)
private theorem p8369 : Nat.Prime 8369 :=
  certified_prime (a:=3) (f:=[(2, 4), (523, 1)]) (.cons p2 (.cons p523 .nil)) (by decide +kernel)
private theorem p89799371 : Nat.Prime 89799371 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (29, 1), (37, 1), (8369, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p37 (.cons p8369 .nil))))) (by decide +kernel)
private theorem p13110708167 : Nat.Prime 13110708167 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (73, 1), (89799371, 1)]) (.cons p2 (.cons p73 (.cons p89799371 .nil))) (by decide +kernel)
private theorem row28624 : Covered 28624 28625 :=
  one (certified_pair (j:=28624) (d:=165) p13110707837 p13110708167 (by decide +kernel))
private theorem p259123 : Nat.Prime 259123 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (19, 1), (2273, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p2273 .nil)))) (by decide +kernel)
private theorem p655581191 : Nat.Prime 655581191 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (11, 1), (23, 1), (259123, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p23 (.cons p259123 .nil))))) (by decide +kernel)
private theorem p13111623821 : Nat.Prime 13111623821 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (655581191, 1)]) (.cons p2 (.cons p5 (.cons p655581191 .nil))) (by decide +kernel)
private theorem p5323 : Nat.Prime 5323 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (887, 1)]) (.cons p2 (.cons p3 (.cons p887 .nil))) (by decide +kernel)
private theorem p13111624247 : Nat.Prime 13111624247 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 1), (29, 1), (5323, 1), (6067, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p5323 (.cons p6067 .nil))))) (by decide +kernel)
private theorem row28625 : Covered 28625 28626 :=
  one (certified_pair (j:=28625) (d:=213) p13111623821 p13111624247 (by decide +kernel))
private theorem p13112539837 : Nat.Prime 13112539837 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (31, 1), (53, 1), (103, 1), (587, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p31 (.cons p53 (.cons p103 (.cons p587 .nil))))))) (by decide +kernel)
private theorem p4621 : Nat.Prime 4621 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 .nil))))) (by decide +kernel)
private theorem p7753 : Nat.Prime 7753 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (17, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p19 .nil)))) (by decide +kernel)
private theorem p13112540359 : Nat.Prime 13112540359 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (3, 1), (61, 1), (4621, 1), (7753, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p4621 (.cons p7753 .nil))))) (by decide +kernel)
private theorem row28626 : Covered 28626 28627 :=
  one (certified_pair (j:=28626) (d:=261) p13112539837 p13112540359 (by decide +kernel))
private theorem p96907 : Nat.Prime 96907 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (31, 1), (521, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p521 .nil)))) (by decide +kernel)
private theorem p192844931 : Nat.Prime 192844931 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (199, 1), (96907, 1)]) (.cons p2 (.cons p5 (.cons p199 (.cons p96907 .nil)))) (by decide +kernel)
private theorem p13113455309 : Nat.Prime 13113455309 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (17, 1), (192844931, 1)]) (.cons p2 (.cons p17 (.cons p192844931 .nil))) (by decide +kernel)
private theorem p983 : Nat.Prime 983 :=
  certified_prime (a:=5) (f:=[(2, 1), (491, 1)]) (.cons p2 (.cons p491 .nil)) (by decide +kernel)
private theorem p11343821 : Nat.Prime 11343821 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (577, 1), (983, 1)]) (.cons p2 (.cons p5 (.cons p577 (.cons p983 .nil)))) (by decide +kernel)
private theorem p6556728539 : Nat.Prime 6556728539 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (17, 2), (11343821, 1)]) (.cons p2 (.cons p17 (.cons p11343821 .nil))) (by decide +kernel)
private theorem p13113457079 : Nat.Prime 13113457079 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (6556728539, 1)]) (.cons p2 (.cons p6556728539 .nil)) (by decide +kernel)
private theorem row28627 : Covered 28627 28628 :=
  one (certified_pair (j:=28627) (d:=885) p13113455309 p13113457079 (by decide +kernel))
private theorem p2503 : Nat.Prime 2503 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (139, 1)]) (.cons p2 (.cons p3 (.cons p139 .nil))) (by decide +kernel)
private theorem p85103 : Nat.Prime 85103 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (2503, 1)]) (.cons p2 (.cons p17 (.cons p2503 .nil))) (by decide +kernel)
private theorem p13114372301 : Nat.Prime 13114372301 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 2), (23, 1), (67, 1), (85103, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p67 (.cons p85103 .nil))))) (by decide +kernel)
private theorem p50159 : Nat.Prime 50159 :=
  certified_prime (a:=7) (f:=[(2, 1), (31, 1), (809, 1)]) (.cons p2 (.cons p31 (.cons p809 .nil))) (by decide +kernel)
private theorem p15649609 : Nat.Prime 15649609 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (13, 1), (50159, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p50159 .nil)))) (by decide +kernel)
private theorem p13114372343 : Nat.Prime 13114372343 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (419, 1), (15649609, 1)]) (.cons p2 (.cons p419 (.cons p15649609 .nil))) (by decide +kernel)
private theorem row28628 : Covered 28628 28629 :=
  one (certified_pair (j:=28628) (d:=21) p13114372301 p13114372343 (by decide +kernel))
private theorem p104089591 : Nat.Prime 104089591 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (5, 1), (11, 1), (101, 1), (347, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p101 (.cons p347 .nil)))))) (by decide +kernel)
private theorem p13115288467 : Nat.Prime 13115288467 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (104089591, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p104089591 .nil)))) (by decide +kernel)
private theorem p55333 : Nat.Prime 55333 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (29, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p53 .nil)))) (by decide +kernel)
private theorem p331999 : Nat.Prime 331999 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (55333, 1)]) (.cons p2 (.cons p3 (.cons p55333 .nil))) (by decide +kernel)
private theorem p13115288497 : Nat.Prime 13115288497 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 4), (3, 1), (823, 1), (331999, 1)]) (.cons p2 (.cons p3 (.cons p823 (.cons p331999 .nil)))) (by decide +kernel)
private theorem row28629 : Covered 28629 28630 :=
  one (certified_pair (j:=28629) (d:=15) p13115288467 p13115288497 (by decide +kernel))
private theorem p8377 : Nat.Prime 8377 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (349, 1)]) (.cons p2 (.cons p3 (.cons p349 .nil))) (by decide +kernel)
private theorem p13116203981 : Nat.Prime 13116203981 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (11, 2), (647, 1), (8377, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p647 (.cons p8377 .nil))))) (by decide +kernel)
private theorem p6698777 : Nat.Prime 6698777 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (37, 1), (53, 1), (61, 1)]) (.cons p2 (.cons p7 (.cons p37 (.cons p53 (.cons p61 .nil))))) (by decide +kernel)
private theorem p13116205367 : Nat.Prime 13116205367 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 1), (11, 1), (89, 1), (6698777, 1)]) (.cons p2 (.cons p11 (.cons p89 (.cons p6698777 .nil)))) (by decide +kernel)
private theorem row28630 : Covered 28630 28631 :=
  one (certified_pair (j:=28630) (d:=693) p13116203981 p13116205367 (by decide +kernel))
private theorem p3319 : Nat.Prime 3319 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (7, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p79 .nil)))) (by decide +kernel)
private theorem p1652863 : Nat.Prime 1652863 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (83, 1), (3319, 1)]) (.cons p2 (.cons p3 (.cons p83 (.cons p3319 .nil)))) (by decide +kernel)
private theorem p13117120769 : Nat.Prime 13117120769 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 8), (31, 1), (1652863, 1)]) (.cons p2 (.cons p31 (.cons p1652863 .nil))) (by decide +kernel)
private theorem p5573 : Nat.Prime 5573 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (199, 1)]) (.cons p2 (.cons p7 (.cons p199 .nil))) (by decide +kernel)
private theorem p66877 : Nat.Prime 66877 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (5573, 1)]) (.cons p2 (.cons p3 (.cons p5573 .nil))) (by decide +kernel)
private theorem p13117121027 : Nat.Prime 13117121027 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (281, 1), (349, 1), (66877, 1)]) (.cons p2 (.cons p281 (.cons p349 (.cons p66877 .nil)))) (by decide +kernel)
private theorem row28631 : Covered 28631 28632 :=
  one (certified_pair (j:=28631) (d:=129) p13117120769 p13117121027 (by decide +kernel))
private theorem p340339 : Nat.Prime 340339 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (131, 1), (433, 1)]) (.cons p2 (.cons p3 (.cons p131 (.cons p433 .nil)))) (by decide +kernel)
private theorem p1361357 : Nat.Prime 1361357 :=
  certified_prime (a:=2) (f:=[(2, 2), (340339, 1)]) (.cons p2 (.cons p340339 .nil)) (by decide +kernel)
private theorem p198758123 : Nat.Prime 198758123 :=
  certified_prime (a:=2) (f:=[(2, 1), (73, 1), (1361357, 1)]) (.cons p2 (.cons p73 (.cons p1361357 .nil))) (by decide +kernel)
private theorem p13118036119 : Nat.Prime 13118036119 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (198758123, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p198758123 .nil)))) (by decide +kernel)
private theorem p35969 : Nat.Prime 35969 :=
  certified_prime (a:=3) (f:=[(2, 7), (281, 1)]) (.cons p2 (.cons p281 .nil)) (by decide +kernel)
private theorem p1093169849 : Nat.Prime 1093169849 :=
  certified_prime (a:=3) (f:=[(2, 3), (29, 1), (131, 1), (35969, 1)]) (.cons p2 (.cons p29 (.cons p131 (.cons p35969 .nil)))) (by decide +kernel)
private theorem p13118038189 : Nat.Prime 13118038189 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (1093169849, 1)]) (.cons p2 (.cons p3 (.cons p1093169849 .nil))) (by decide +kernel)
private theorem row28632 : Covered 28632 28633 :=
  one (certified_pair (j:=28632) (d:=1035) p13118036119 p13118038189 (by decide +kernel))
private theorem p11491 : Nat.Prime 11491 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (383, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p383 .nil)))) (by decide +kernel)
private theorem p13118952953 : Nat.Prime 13118952953 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (7, 1), (19, 1), (29, 1), (37, 1), (11491, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p29 (.cons p37 (.cons p11491 .nil)))))) (by decide +kernel)
private theorem p3181 : Nat.Prime 3181 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (5, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p53 .nil)))) (by decide +kernel)
private theorem p13665577 : Nat.Prime 13665577 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (179, 1), (3181, 1)]) (.cons p2 (.cons p3 (.cons p179 (.cons p3181 .nil)))) (by decide +kernel)
private theorem p1311895393 : Nat.Prime 1311895393 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (13665577, 1)]) (.cons p2 (.cons p3 (.cons p13665577 .nil))) (by decide +kernel)
private theorem p13118953931 : Nat.Prime 13118953931 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (1311895393, 1)]) (.cons p2 (.cons p5 (.cons p1311895393 .nil))) (by decide +kernel)
private theorem row28633 : Covered 28633 28634 :=
  one (certified_pair (j:=28633) (d:=489) p13118952953 p13118953931 (by decide +kernel))
private theorem p3389 : Nat.Prime 3389 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (11, 2)]) (.cons p2 (.cons p7 (.cons p11 .nil))) (by decide +kernel)
private theorem p5231 : Nat.Prime 5231 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (523, 1)]) (.cons p2 (.cons p5 (.cons p523 .nil))) (by decide +kernel)
private theorem p10463 : Nat.Prime 10463 :=
  certified_prime (a:=5) (f:=[(2, 1), (5231, 1)]) (.cons p2 (.cons p5231 .nil)) (by decide +kernel)
private theorem p13119869591 : Nat.Prime 13119869591 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (5, 1), (37, 1), (3389, 1), (10463, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p3389 (.cons p10463 .nil))))) (by decide +kernel)
private theorem p16699 : Nat.Prime 16699 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 2), (23, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p23 .nil)))) (by decide +kernel)
private theorem p13119869933 : Nat.Prime 13119869933 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (13, 1), (29, 1), (521, 1), (16699, 1)]) (.cons p2 (.cons p13 (.cons p29 (.cons p521 (.cons p16699 .nil))))) (by decide +kernel)
private theorem row28634 : Covered 28634 28635 :=
  one (certified_pair (j:=28634) (d:=171) p13119869591 p13119869933 (by decide +kernel))
private theorem p91116569 : Nat.Prime 91116569 :=
  certified_prime (a:=3) (f:=[(2, 3), (1193, 1), (9547, 1)]) (.cons p2 (.cons p1193 (.cons p9547 .nil))) (by decide +kernel)
private theorem p1093398829 : Nat.Prime 1093398829 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (91116569, 1)]) (.cons p2 (.cons p3 (.cons p91116569 .nil))) (by decide +kernel)
private theorem p13120785949 : Nat.Prime 13120785949 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (1093398829, 1)]) (.cons p2 (.cons p3 (.cons p1093398829 .nil))) (by decide +kernel)
private theorem p1109 : Nat.Prime 1109 :=
  certified_prime (a:=2) (f:=[(2, 2), (277, 1)]) (.cons p2 (.cons p277 .nil)) (by decide +kernel)
private theorem p4072249 : Nat.Prime 4072249 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 3), (17, 1), (1109, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p1109 .nil)))) (by decide +kernel)
private theorem p13120786279 : Nat.Prime 13120786279 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (3, 2), (179, 1), (4072249, 1)]) (.cons p2 (.cons p3 (.cons p179 (.cons p4072249 .nil)))) (by decide +kernel)
private theorem row28635 : Covered 28635 28636 :=
  one (certified_pair (j:=28635) (d:=165) p13120785949 p13120786279 (by decide +kernel))
private theorem p12119 : Nat.Prime 12119 :=
  certified_prime (a:=7) (f:=[(2, 1), (73, 1), (83, 1)]) (.cons p2 (.cons p73 (.cons p83 .nil))) (by decide +kernel)
private theorem p541369 : Nat.Prime 541369 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (73, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p73 (.cons p103 .nil)))) (by decide +kernel)
private theorem p13121701823 : Nat.Prime 13121701823 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (12119, 1), (541369, 1)]) (.cons p2 (.cons p12119 (.cons p541369 .nil))) (by decide +kernel)
private theorem p2441 : Nat.Prime 2441 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (61, 1)]) (.cons p2 (.cons p5 (.cons p61 .nil))) (by decide +kernel)
private theorem p3343 : Nat.Prime 3343 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (557, 1)]) (.cons p2 (.cons p3 (.cons p557 .nil))) (by decide +kernel)
private theorem p48961579 : Nat.Prime 48961579 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (2441, 1), (3343, 1)]) (.cons p2 (.cons p3 (.cons p2441 (.cons p3343 .nil)))) (by decide +kernel)
private theorem p13121703173 : Nat.Prime 13121703173 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (67, 1), (48961579, 1)]) (.cons p2 (.cons p67 (.cons p48961579 .nil))) (by decide +kernel)
private theorem row28636 : Covered 28636 28637 :=
  one (certified_pair (j:=28636) (d:=675) p13121701823 p13121703173 (by decide +kernel))
private theorem p61899143 : Nat.Prime 61899143 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (59, 2), (523, 1)]) (.cons p2 (.cons p17 (.cons p59 (.cons p523 .nil)))) (by decide +kernel)
private theorem p13122618317 : Nat.Prime 13122618317 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (53, 1), (61899143, 1)]) (.cons p2 (.cons p53 (.cons p61899143 .nil))) (by decide +kernel)
private theorem p21491 : Nat.Prime 21491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (307, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p307 .nil)))) (by decide +kernel)
private theorem p13122619511 : Nat.Prime 13122619511 :=
  certified_prime_with_fuel (fuel:=34) (a:=21) (f:=[(2, 1), (5, 1), (7, 1), (11, 1), (13, 1), (61, 1), (21491, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p13 (.cons p61 (.cons p21491 .nil))))))) (by decide +kernel)
private theorem row28637 : Covered 28637 28638 :=
  one (certified_pair (j:=28637) (d:=597) p13122618317 p13122619511 (by decide +kernel))
private theorem p76649 : Nat.Prime 76649 :=
  certified_prime (a:=6) (f:=[(2, 3), (11, 1), (13, 1), (67, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p67 .nil)))) (by decide +kernel)
private theorem p1093627933 : Nat.Prime 1093627933 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (29, 1), (41, 1), (76649, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p41 (.cons p76649 .nil))))) (by decide +kernel)
private theorem p13123535197 : Nat.Prime 13123535197 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (1093627933, 1)]) (.cons p2 (.cons p3 (.cons p1093627933 .nil))) (by decide +kernel)
private theorem p6427 : Nat.Prime 6427 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (7, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p13123535527 : Nat.Prime 13123535527 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (17, 1), (6427, 1), (6673, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p6427 (.cons p6673 .nil))))) (by decide +kernel)
private theorem row28638 : Covered 28638 28639 :=
  one (certified_pair (j:=28638) (d:=165) p13123535197 p13123535527 (by decide +kernel))
private theorem p11071 : Nat.Prime 11071 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (5, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 .nil)))) (by decide +kernel)
private theorem p7373287 : Nat.Prime 7373287 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (37, 1), (11071, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p11071 .nil)))) (by decide +kernel)
private theorem p13124450861 : Nat.Prime 13124450861 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (89, 1), (7373287, 1)]) (.cons p2 (.cons p5 (.cons p89 (.cons p7373287 .nil)))) (by decide +kernel)
private theorem p7393 : Nat.Prime 7393 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p4877 : Nat.Prime 4877 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 1), (53, 1)]) (.cons p2 (.cons p23 (.cons p53 .nil))) (by decide +kernel)
private theorem p68279 : Nat.Prime 68279 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (4877, 1)]) (.cons p2 (.cons p7 (.cons p4877 .nil))) (by decide +kernel)
private theorem p13124452823 : Nat.Prime 13124452823 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (13, 1), (7393, 1), (68279, 1)]) (.cons p2 (.cons p13 (.cons p7393 (.cons p68279 .nil)))) (by decide +kernel)
private theorem row28639 : Covered 28639 28640 :=
  one (certified_pair (j:=28639) (d:=981) p13124450861 p13124452823 (by decide +kernel))
private theorem p368359 : Nat.Prime 368359 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (29, 2), (73, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p73 .nil)))) (by decide +kernel)
private theorem p13125367889 : Nat.Prime 13125367889 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 4), (17, 1), (131, 1), (368359, 1)]) (.cons p2 (.cons p17 (.cons p131 (.cons p368359 .nil)))) (by decide +kernel)
private theorem p13125368819 : Nat.Prime 13125368819 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (257, 1), (1117, 1), (22861, 1)]) (.cons p2 (.cons p257 (.cons p1117 (.cons p22861 .nil)))) (by decide +kernel)
private theorem row28640 : Covered 28640 28641 :=
  one (certified_pair (j:=28640) (d:=465) p13125367889 p13125368819 (by decide +kernel))
private theorem p773 : Nat.Prime 773 :=
  certified_prime (a:=2) (f:=[(2, 2), (193, 1)]) (.cons p2 (.cons p193 .nil)) (by decide +kernel)
private theorem p18553 : Nat.Prime 18553 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (773, 1)]) (.cons p2 (.cons p3 (.cons p773 .nil))) (by decide +kernel)
private theorem p117917 : Nat.Prime 117917 :=
  certified_prime (a:=2) (f:=[(2, 2), (41, 1), (719, 1)]) (.cons p2 (.cons p41 (.cons p719 .nil))) (by decide +kernel)
private theorem p13126284607 : Nat.Prime 13126284607 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (18553, 1), (117917, 1)]) (.cons p2 (.cons p3 (.cons p18553 (.cons p117917 .nil)))) (by decide +kernel)
private theorem p4073 : Nat.Prime 4073 :=
  certified_prime (a:=3) (f:=[(2, 3), (509, 1)]) (.cons p2 (.cons p509 .nil)) (by decide +kernel)
private theorem p89521 : Nat.Prime 89521 :=
  certified_prime (a:=14) (f:=[(2, 4), (3, 1), (5, 1), (373, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p373 .nil)))) (by decide +kernel)
private theorem p13126285189 : Nat.Prime 13126285189 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 2), (3, 2), (4073, 1), (89521, 1)]) (.cons p2 (.cons p3 (.cons p4073 (.cons p89521 .nil)))) (by decide +kernel)
private theorem row28641 : Covered 28641 28642 :=
  one (certified_pair (j:=28641) (d:=291) p13126284607 p13126285189 (by decide +kernel))
private theorem p11681 : Nat.Prime 11681 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (73, 1)]) (.cons p2 (.cons p5 (.cons p73 .nil))) (by decide +kernel)
private theorem p13127201249 : Nat.Prime 13127201249 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (7, 1), (29, 1), (173, 1), (11681, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p173 (.cons p11681 .nil))))) (by decide +kernel)
private theorem p14591 : Nat.Prime 14591 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (1459, 1)]) (.cons p2 (.cons p5 (.cons p1459 .nil))) (by decide +kernel)
private theorem p34603 : Nat.Prime 34603 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (73, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p73 (.cons p79 .nil)))) (by decide +kernel)
private theorem p13127201699 : Nat.Prime 13127201699 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (13, 1), (14591, 1), (34603, 1)]) (.cons p2 (.cons p13 (.cons p14591 (.cons p34603 .nil)))) (by decide +kernel)
private theorem row28642 : Covered 28642 28643 :=
  one (certified_pair (j:=28642) (d:=225) p13127201249 p13127201699 (by decide +kernel))
private theorem p13128117731 : Nat.Prime 13128117731 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (5, 1), (7, 2), (13, 2), (59, 1), (2687, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p59 (.cons p2687 .nil)))))) (by decide +kernel)
private theorem p13128118433 : Nat.Prime 13128118433 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 5), (11, 1), (13, 1), (1667, 1), (1721, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p1667 (.cons p1721 .nil))))) (by decide +kernel)
private theorem row28643 : Covered 28643 28644 :=
  one (certified_pair (j:=28643) (d:=351) p13128117731 p13128118433 (by decide +kernel))
private theorem p3433 : Nat.Prime 3433 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p384497 : Nat.Prime 384497 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (3433, 1)]) (.cons p2 (.cons p7 (.cons p3433 .nil))) (by decide +kernel)
private theorem p13129034563 : Nat.Prime 13129034563 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (271, 1), (384497, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p271 (.cons p384497 .nil))))) (by decide +kernel)
private theorem p8623 : Nat.Prime 8623 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (479, 1)]) (.cons p2 (.cons p3 (.cons p479 .nil))) (by decide +kernel)
private theorem p13129034881 : Nat.Prime 13129034881 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 7), (3, 1), (5, 1), (13, 1), (61, 1), (8623, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p61 (.cons p8623 .nil)))))) (by decide +kernel)
private theorem row28644 : Covered 28644 28645 :=
  one (certified_pair (j:=28644) (d:=159) p13129034563 p13129034881 (by decide +kernel))
private theorem p2128031 : Nat.Prime 2128031 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (241, 1), (883, 1)]) (.cons p2 (.cons p5 (.cons p241 (.cons p883 .nil)))) (by decide +kernel)
private theorem p13129951271 : Nat.Prime 13129951271 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 1), (5, 1), (617, 1), (2128031, 1)]) (.cons p2 (.cons p5 (.cons p617 (.cons p2128031 .nil)))) (by decide +kernel)
private theorem p1759 : Nat.Prime 1759 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (293, 1)]) (.cons p2 (.cons p3 (.cons p293 .nil))) (by decide +kernel)
private theorem p38699 : Nat.Prime 38699 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (1759, 1)]) (.cons p2 (.cons p11 (.cons p1759 .nil))) (by decide +kernel)
private theorem p13129951517 : Nat.Prime 13129951517 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (11, 2), (701, 1), (38699, 1)]) (.cons p2 (.cons p11 (.cons p701 (.cons p38699 .nil)))) (by decide +kernel)
private theorem row28645 : Covered 28645 28646 :=
  one (certified_pair (j:=28645) (d:=123) p13129951271 p13129951517 (by decide +kernel))
private theorem p53815033 : Nat.Prime 53815033 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 2), (23, 1), (32497, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p32497 .nil)))) (by decide +kernel)
private theorem p13130868053 : Nat.Prime 13130868053 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (61, 1), (53815033, 1)]) (.cons p2 (.cons p61 (.cons p53815033 .nil))) (by decide +kernel)
private theorem p1665931 : Nat.Prime 1665931 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (7933, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p7933 .nil))))) (by decide +kernel)
private theorem p13130868143 : Nat.Prime 13130868143 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 1), (563, 1), (1665931, 1)]) (.cons p2 (.cons p7 (.cons p563 (.cons p1665931 .nil)))) (by decide +kernel)
private theorem row28646 : Covered 28646 28647 :=
  one (certified_pair (j:=28646) (d:=45) p13130868053 p13130868143 (by decide +kernel))
private theorem p679699 : Nat.Prime 679699 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (41, 1), (307, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p307 .nil)))) (by decide +kernel)
private theorem p218863079 : Nat.Prime 218863079 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (23, 1), (679699, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p679699 .nil)))) (by decide +kernel)
private theorem p13131784741 : Nat.Prime 13131784741 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (218863079, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p218863079 .nil)))) (by decide +kernel)
private theorem p56118739 : Nat.Prime 56118739 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 1), (13, 1), (113, 1), (6367, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p113 (.cons p6367 .nil))))) (by decide +kernel)
private theorem p13131784927 : Nat.Prime 13131784927 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (13, 1), (56118739, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p56118739 .nil)))) (by decide +kernel)
private theorem row28647 : Covered 28647 28648 :=
  one (certified_pair (j:=28647) (d:=93) p13131784741 p13131784927 (by decide +kernel))
private theorem p7583 : Nat.Prime 7583 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (223, 1)]) (.cons p2 (.cons p17 (.cons p223 .nil))) (by decide +kernel)
private theorem p90997 : Nat.Prime 90997 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7583, 1)]) (.cons p2 (.cons p3 (.cons p7583 .nil))) (by decide +kernel)
private theorem p909971 : Nat.Prime 909971 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (90997, 1)]) (.cons p2 (.cons p5 (.cons p90997 .nil))) (by decide +kernel)
private theorem p13132701473 : Nat.Prime 13132701473 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (11, 1), (41, 1), (909971, 1)]) (.cons p2 (.cons p11 (.cons p41 (.cons p909971 .nil)))) (by decide +kernel)
private theorem p27983 : Nat.Prime 27983 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (823, 1)]) (.cons p2 (.cons p17 (.cons p823 .nil))) (by decide +kernel)
private theorem p13132701731 : Nat.Prime 13132701731 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (71, 1), (661, 1), (27983, 1)]) (.cons p2 (.cons p5 (.cons p71 (.cons p661 (.cons p27983 .nil))))) (by decide +kernel)
private theorem row28648 : Covered 28648 28649 :=
  one (certified_pair (j:=28648) (d:=129) p13132701473 p13132701731 (by decide +kernel))
private theorem p5087 : Nat.Prime 5087 :=
  certified_prime (a:=5) (f:=[(2, 1), (2543, 1)]) (.cons p2 (.cons p2543 .nil)) (by decide +kernel)
private theorem p10102783 : Nat.Prime 10102783 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (331, 1), (5087, 1)]) (.cons p2 (.cons p3 (.cons p331 (.cons p5087 .nil)))) (by decide +kernel)
private theorem p13133617901 : Nat.Prime 13133617901 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 2), (5, 2), (13, 1), (10102783, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p10102783 .nil)))) (by decide +kernel)
private theorem p28771 : Nat.Prime 28771 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p137 .nil))))) (by decide +kernel)
private theorem p4948613 : Nat.Prime 4948613 :=
  certified_prime (a:=2) (f:=[(2, 2), (43, 1), (28771, 1)]) (.cons p2 (.cons p43 (.cons p28771 .nil))) (by decide +kernel)
private theorem p13133618903 : Nat.Prime 13133618903 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (1327, 1), (4948613, 1)]) (.cons p2 (.cons p1327 (.cons p4948613 .nil))) (by decide +kernel)
private theorem row28649 : Covered 28649 28650 :=
  one (certified_pair (j:=28649) (d:=501) p13133617901 p13133618903 (by decide +kernel))
private theorem p1990081 : Nat.Prime 1990081 :=
  certified_prime (a:=19) (f:=[(2, 6), (3, 2), (5, 1), (691, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p691 .nil)))) (by decide +kernel)
private theorem p1094544551 : Nat.Prime 1094544551 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (11, 1), (1990081, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p1990081 .nil)))) (by decide +kernel)
private theorem p2189089103 : Nat.Prime 2189089103 :=
  certified_prime (a:=5) (f:=[(2, 1), (1094544551, 1)]) (.cons p2 (.cons p1094544551 .nil)) (by decide +kernel)
private theorem p13134534619 : Nat.Prime 13134534619 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (2189089103, 1)]) (.cons p2 (.cons p3 (.cons p2189089103 .nil))) (by decide +kernel)
private theorem p13134535849 : Nat.Prime 13134535849 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 3), (3, 2), (7, 2), (23, 1), (157, 1), (1031, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 (.cons p157 (.cons p1031 .nil)))))) (by decide +kernel)
private theorem row28650 : Covered 28650 28651 :=
  one (certified_pair (j:=28650) (d:=615) p13134534619 p13134535849 (by decide +kernel))
private theorem p33377 : Nat.Prime 33377 :=
  certified_prime (a:=5) (f:=[(2, 5), (7, 1), (149, 1)]) (.cons p2 (.cons p7 (.cons p149 .nil))) (by decide +kernel)
private theorem p49193 : Nat.Prime 49193 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (13, 1), (43, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p43 .nil)))) (by decide +kernel)
private theorem p98387 : Nat.Prime 98387 :=
  certified_prime (a:=2) (f:=[(2, 1), (49193, 1)]) (.cons p2 (.cons p49193 .nil)) (by decide +kernel)
private theorem p13135451597 : Nat.Prime 13135451597 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (33377, 1), (98387, 1)]) (.cons p2 (.cons p33377 (.cons p98387 .nil))) (by decide +kernel)
private theorem p218371 : Nat.Prime 218371 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (29, 1), (251, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p251 .nil))))) (by decide +kernel)
private theorem p63764333 : Nat.Prime 63764333 :=
  certified_prime (a:=2) (f:=[(2, 2), (73, 1), (218371, 1)]) (.cons p2 (.cons p73 (.cons p218371 .nil))) (by decide +kernel)
private theorem p13135452599 : Nat.Prime 13135452599 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (103, 1), (63764333, 1)]) (.cons p2 (.cons p103 (.cons p63764333 .nil))) (by decide +kernel)
private theorem row28651 : Covered 28651 28652 :=
  one (certified_pair (j:=28651) (d:=501) p13135451597 p13135452599 (by decide +kernel))
private theorem p2293 : Nat.Prime 2293 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (191, 1)]) (.cons p2 (.cons p3 (.cons p191 .nil))) (by decide +kernel)
private theorem p13136367701 : Nat.Prime 13136367701 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 2), (59, 1), (971, 1), (2293, 1)]) (.cons p2 (.cons p5 (.cons p59 (.cons p971 (.cons p2293 .nil))))) (by decide +kernel)
private theorem p543859 : Nat.Prime 543859 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (7, 1), (23, 1), (563, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 (.cons p563 .nil))))) (by decide +kernel)
private theorem p13136370287 : Nat.Prime 13136370287 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (13, 1), (929, 1), (543859, 1)]) (.cons p2 (.cons p13 (.cons p929 (.cons p543859 .nil)))) (by decide +kernel)
private theorem row28652 : Covered 28652 28653 :=
  one (certified_pair (j:=28652) (d:=1293) p13136367701 p13136370287 (by decide +kernel))
private theorem p857 : Nat.Prime 857 :=
  certified_prime (a:=3) (f:=[(2, 3), (107, 1)]) (.cons p2 (.cons p107 .nil)) (by decide +kernel)
private theorem p1277449 : Nat.Prime 1277449 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (17, 1), (31, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p31 (.cons p101 .nil))))) (by decide +kernel)
private theorem p2189547587 : Nat.Prime 2189547587 :=
  certified_prime (a:=2) (f:=[(2, 1), (857, 1), (1277449, 1)]) (.cons p2 (.cons p857 (.cons p1277449 .nil))) (by decide +kernel)
private theorem p13137285523 : Nat.Prime 13137285523 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (2189547587, 1)]) (.cons p2 (.cons p3 (.cons p2189547587 .nil))) (by decide +kernel)
private theorem p2027359 : Nat.Prime 2027359 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (23, 1), (59, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p59 (.cons p83 .nil))))) (by decide +kernel)
private theorem p13137286321 : Nat.Prime 13137286321 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 4), (3, 4), (5, 1), (2027359, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2027359 .nil)))) (by decide +kernel)
private theorem row28653 : Covered 28653 28654 :=
  one (certified_pair (j:=28653) (d:=399) p13137285523 p13137286321 (by decide +kernel))
private theorem p13138202243 : Nat.Prime 13138202243 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (11, 1), (17, 1), (71, 1), (241, 1), (2053, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p71 (.cons p241 (.cons p2053 .nil)))))) (by decide +kernel)
private theorem p13138203521 : Nat.Prime 13138203521 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 7), (5, 1), (13, 1), (23, 1), (71, 1), (967, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p23 (.cons p71 (.cons p967 .nil)))))) (by decide +kernel)
private theorem row28654 : Covered 28654 28655 :=
  one (certified_pair (j:=28654) (d:=639) p13138202243 p13138203521 (by decide +kernel))
private theorem p735673 : Nat.Prime 735673 :=
  certified_prime (a:=19) (f:=[(2, 3), (3, 1), (7, 1), (29, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 (.cons p151 .nil))))) (by decide +kernel)
private theorem p13139119781 : Nat.Prime 13139119781 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (19, 1), (47, 1), (735673, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p47 (.cons p735673 .nil))))) (by decide +kernel)
private theorem p9769 : Nat.Prime 9769 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (11, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p37 .nil)))) (by decide +kernel)
private theorem p1269971 : Nat.Prime 1269971 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (13, 1), (9769, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p9769 .nil)))) (by decide +kernel)
private theorem p13139119967 : Nat.Prime 13139119967 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 1), (739, 1), (1269971, 1)]) (.cons p2 (.cons p7 (.cons p739 (.cons p1269971 .nil)))) (by decide +kernel)
private theorem row28655 : Covered 28655 28656 :=
  one (certified_pair (j:=28655) (d:=93) p13139119781 p13139119967 (by decide +kernel))
private theorem p9949 : Nat.Prime 9949 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (829, 1)]) (.cons p2 (.cons p3 (.cons p829 .nil))) (by decide +kernel)
private theorem p179083 : Nat.Prime 179083 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (9949, 1)]) (.cons p2 (.cons p3 (.cons p9949 .nil))) (by decide +kernel)
private theorem p13140036043 : Nat.Prime 13140036043 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (1747, 1), (179083, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1747 (.cons p179083 .nil))))) (by decide +kernel)
private theorem p665251 : Nat.Prime 665251 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 3), (887, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p887 .nil)))) (by decide +kernel)
private theorem p13140037753 : Nat.Prime 13140037753 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 3), (3, 1), (823, 1), (665251, 1)]) (.cons p2 (.cons p3 (.cons p823 (.cons p665251 .nil)))) (by decide +kernel)
private theorem row28656 : Covered 28656 28657 :=
  one (certified_pair (j:=28656) (d:=855) p13140036043 p13140037753 (by decide +kernel))
private theorem p5927 : Nat.Prime 5927 :=
  certified_prime (a:=5) (f:=[(2, 1), (2963, 1)]) (.cons p2 (.cons p2963 .nil)) (by decide +kernel)
private theorem p2281 : Nat.Prime 2281 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p1108567 : Nat.Prime 1108567 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 5), (2281, 1)]) (.cons p2 (.cons p3 (.cons p2281 .nil))) (by decide +kernel)
private theorem p13140953219 : Nat.Prime 13140953219 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5927, 1), (1108567, 1)]) (.cons p2 (.cons p5927 (.cons p1108567 .nil))) (by decide +kernel)
private theorem p262567 : Nat.Prime 262567 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (29, 1), (503, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p503 .nil)))) (by decide +kernel)
private theorem p8927279 : Nat.Prime 8927279 :=
  certified_prime (a:=7) (f:=[(2, 1), (17, 1), (262567, 1)]) (.cons p2 (.cons p17 (.cons p262567 .nil))) (by decide +kernel)
private theorem p13140954689 : Nat.Prime 13140954689 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 6), (23, 1), (8927279, 1)]) (.cons p2 (.cons p23 (.cons p8927279 .nil))) (by decide +kernel)
private theorem row28657 : Covered 28657 28658 :=
  one (certified_pair (j:=28657) (d:=735) p13140953219 p13140954689 (by decide +kernel))
private theorem p6141061 : Nat.Prime 6141061 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 2), (5, 1), (109, 1), (313, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p109 (.cons p313 .nil))))) (by decide +kernel)
private theorem p13141870541 : Nat.Prime 13141870541 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (107, 1), (6141061, 1)]) (.cons p2 (.cons p5 (.cons p107 (.cons p6141061 .nil)))) (by decide +kernel)
private theorem p43481 : Nat.Prime 43481 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (1087, 1)]) (.cons p2 (.cons p5 (.cons p1087 .nil))) (by decide +kernel)
private theorem p73830739 : Nat.Prime 73830739 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (283, 1), (43481, 1)]) (.cons p2 (.cons p3 (.cons p283 (.cons p43481 .nil)))) (by decide +kernel)
private theorem p13141871543 : Nat.Prime 13141871543 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (89, 1), (73830739, 1)]) (.cons p2 (.cons p89 (.cons p73830739 .nil))) (by decide +kernel)
private theorem row28658 : Covered 28658 28659 :=
  one (certified_pair (j:=28658) (d:=501) p13141870541 p13141871543 (by decide +kernel))
private theorem p2731 : Nat.Prime 2731 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 .nil))))) (by decide +kernel)
private theorem p4320443 : Nat.Prime 4320443 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (113, 1), (2731, 1)]) (.cons p2 (.cons p7 (.cons p113 (.cons p2731 .nil)))) (by decide +kernel)
private theorem p13142787607 : Nat.Prime 13142787607 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (13, 2), (4320443, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p4320443 .nil)))) (by decide +kernel)
private theorem p3881 : Nat.Prime 3881 :=
  certified_prime (a:=13) (f:=[(2, 3), (5, 1), (97, 1)]) (.cons p2 (.cons p5 (.cons p97 .nil))) (by decide +kernel)
private theorem p77621 : Nat.Prime 77621 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (3881, 1)]) (.cons p2 (.cons p5 (.cons p3881 .nil))) (by decide +kernel)
private theorem p13195571 : Nat.Prime 13195571 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (17, 1), (77621, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p77621 .nil)))) (by decide +kernel)
private theorem p13142788717 : Nat.Prime 13142788717 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 2), (3, 1), (83, 1), (13195571, 1)]) (.cons p2 (.cons p3 (.cons p83 (.cons p13195571 .nil)))) (by decide +kernel)
private theorem row28659 : Covered 28659 28660 :=
  one (certified_pair (j:=28659) (d:=555) p13142787607 p13142788717 (by decide +kernel))
private theorem p135463 : Nat.Prime 135463 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (107, 1), (211, 1)]) (.cons p2 (.cons p3 (.cons p107 (.cons p211 .nil)))) (by decide +kernel)
private theorem p51746867 : Nat.Prime 51746867 :=
  certified_prime (a:=2) (f:=[(2, 1), (191, 1), (135463, 1)]) (.cons p2 (.cons p191 (.cons p135463 .nil))) (by decide +kernel)
private theorem p13143704219 : Nat.Prime 13143704219 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (127, 1), (51746867, 1)]) (.cons p2 (.cons p127 (.cons p51746867 .nil))) (by decide +kernel)
private theorem p10204741 : Nat.Prime 10204741 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 2), (5, 1), (7, 2), (13, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 (.cons p89 .nil)))))) (by decide +kernel)
private theorem p13143706409 : Nat.Prime 13143706409 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 3), (7, 1), (23, 1), (10204741, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p10204741 .nil)))) (by decide +kernel)
private theorem row28660 : Covered 28660 28661 :=
  one (certified_pair (j:=28660) (d:=1095) p13143704219 p13143706409 (by decide +kernel))
private theorem p45015829 : Nat.Prime 45015829 :=
  certified_prime (a:=19) (f:=[(2, 2), (3, 1), (11, 1), (13, 1), (37, 1), (709, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p37 (.cons p709 .nil)))))) (by decide +kernel)
private theorem p13144622069 : Nat.Prime 13144622069 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (73, 1), (45015829, 1)]) (.cons p2 (.cons p73 (.cons p45015829 .nil))) (by decide +kernel)
private theorem p7649 : Nat.Prime 7649 :=
  certified_prime (a:=3) (f:=[(2, 5), (239, 1)]) (.cons p2 (.cons p239 .nil)) (by decide +kernel)
private theorem p6572311463 : Nat.Prime 6572311463 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (349, 1), (1231, 1), (7649, 1)]) (.cons p2 (.cons p349 (.cons p1231 (.cons p7649 .nil)))) (by decide +kernel)
private theorem p13144622927 : Nat.Prime 13144622927 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (6572311463, 1)]) (.cons p2 (.cons p6572311463 .nil)) (by decide +kernel)
private theorem row28661 : Covered 28661 28662 :=
  one (certified_pair (j:=28661) (d:=429) p13144622069 p13144622927 (by decide +kernel))
private theorem p13145538781 : Nat.Prime 13145538781 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (11, 1), (2287, 1), (2903, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p2287 (.cons p2903 .nil)))))) (by decide +kernel)
private theorem p354461 : Nat.Prime 354461 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (37, 1), (479, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p479 .nil)))) (by decide +kernel)
private theorem p13145540647 : Nat.Prime 13145540647 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (883, 1), (354461, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p883 (.cons p354461 .nil))))) (by decide +kernel)
private theorem row28662 : Covered 28662 28663 :=
  one (certified_pair (j:=28662) (d:=933) p13145538781 p13145540647 (by decide +kernel))
private theorem p79873 : Nat.Prime 79873 :=
  certified_prime (a:=7) (f:=[(2, 11), (3, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p182589679 : Nat.Prime 182589679 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (127, 1), (79873, 1)]) (.cons p2 (.cons p3 (.cons p127 (.cons p79873 .nil)))) (by decide +kernel)
private theorem p3286614223 : Nat.Prime 3286614223 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (182589679, 1)]) (.cons p2 (.cons p3 (.cons p182589679 .nil))) (by decide +kernel)
private theorem p13146456893 : Nat.Prime 13146456893 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3286614223, 1)]) (.cons p2 (.cons p3286614223 .nil)) (by decide +kernel)
private theorem p7691 : Nat.Prime 7691 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (769, 1)]) (.cons p2 (.cons p5 (.cons p769 .nil))) (by decide +kernel)
private theorem p24419 : Nat.Prime 24419 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (421, 1)]) (.cons p2 (.cons p29 (.cons p421 .nil))) (by decide +kernel)
private theorem p13146457031 : Nat.Prime 13146457031 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (7691, 1), (24419, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p7691 (.cons p24419 .nil))))) (by decide +kernel)
private theorem row28663 : Covered 28663 28664 :=
  one (certified_pair (j:=28663) (d:=69) p13146456893 p13146457031 (by decide +kernel))
private theorem p2428403 : Nat.Prime 2428403 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (149, 1), (281, 1)]) (.cons p2 (.cons p29 (.cons p149 (.cons p281 .nil)))) (by decide +kernel)
private theorem p13147373843 : Nat.Prime 13147373843 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (2707, 1), (2428403, 1)]) (.cons p2 (.cons p2707 (.cons p2428403 .nil))) (by decide +kernel)
private theorem p6287 : Nat.Prime 6287 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (449, 1)]) (.cons p2 (.cons p7 (.cons p449 .nil))) (by decide +kernel)
private theorem p82171091 : Nat.Prime 82171091 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (1307, 1), (6287, 1)]) (.cons p2 (.cons p5 (.cons p1307 (.cons p6287 .nil)))) (by decide +kernel)
private theorem p164342183 : Nat.Prime 164342183 :=
  certified_prime (a:=5) (f:=[(2, 1), (82171091, 1)]) (.cons p2 (.cons p82171091 .nil)) (by decide +kernel)
private theorem p13147374641 : Nat.Prime 13147374641 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 4), (5, 1), (164342183, 1)]) (.cons p2 (.cons p5 (.cons p164342183 .nil))) (by decide +kernel)
private theorem row28664 : Covered 28664 28665 :=
  one (certified_pair (j:=28664) (d:=399) p13147373843 p13147374641 (by decide +kernel))
private theorem p2243 : Nat.Prime 2243 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (59, 1)]) (.cons p2 (.cons p19 (.cons p59 .nil))) (by decide +kernel)
private theorem p88817 : Nat.Prime 88817 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (13, 1), (61, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p61 .nil)))) (by decide +kernel)
private theorem p13148291047 : Nat.Prime 13148291047 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (2243, 1), (88817, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p2243 (.cons p88817 .nil))))) (by decide +kernel)
private theorem p2411 : Nat.Prime 2411 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (241, 1)]) (.cons p2 (.cons p5 (.cons p241 .nil))) (by decide +kernel)
private theorem p10099 : Nat.Prime 10099 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (11, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 .nil)))) (by decide +kernel)
private theorem p13148292061 : Nat.Prime 13148292061 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 2), (3, 3), (5, 1), (2411, 1), (10099, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2411 (.cons p10099 .nil))))) (by decide +kernel)
private theorem row28665 : Covered 28665 28666 :=
  one (certified_pair (j:=28665) (d:=507) p13148291047 p13148292061 (by decide +kernel))
private theorem p13149208889 : Nat.Prime 13149208889 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (37, 1), (193, 1), (337, 1), (683, 1)]) (.cons p2 (.cons p37 (.cons p193 (.cons p337 (.cons p683 .nil))))) (by decide +kernel)
private theorem p51768539 : Nat.Prime 51768539 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (29, 1), (151, 1), (257, 1)]) (.cons p2 (.cons p23 (.cons p29 (.cons p151 (.cons p257 .nil))))) (by decide +kernel)
private theorem p13149208907 : Nat.Prime 13149208907 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (127, 1), (51768539, 1)]) (.cons p2 (.cons p127 (.cons p51768539 .nil))) (by decide +kernel)
private theorem row28666 : Covered 28666 28667 :=
  one (certified_pair (j:=28666) (d:=9) p13149208889 p13149208907 (by decide +kernel))
private theorem p10039 : Nat.Prime 10039 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (239, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p239 .nil)))) (by decide +kernel)
private theorem p81869 : Nat.Prime 81869 :=
  certified_prime (a:=2) (f:=[(2, 2), (97, 1), (211, 1)]) (.cons p2 (.cons p97 (.cons p211 .nil))) (by decide +kernel)
private theorem p6575063129 : Nat.Prime 6575063129 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (10039, 1), (81869, 1)]) (.cons p2 (.cons p10039 (.cons p81869 .nil))) (by decide +kernel)
private theorem p13150126259 : Nat.Prime 13150126259 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (6575063129, 1)]) (.cons p2 (.cons p6575063129 .nil)) (by decide +kernel)
private theorem p4297 : Nat.Prime 4297 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (179, 1)]) (.cons p2 (.cons p3 (.cons p179 .nil))) (by decide +kernel)
private theorem p14713 : Nat.Prime 14713 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (613, 1)]) (.cons p2 (.cons p3 (.cons p613 .nil))) (by decide +kernel)
private theorem p13150126289 : Nat.Prime 13150126289 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (13, 1), (4297, 1), (14713, 1)]) (.cons p2 (.cons p13 (.cons p4297 (.cons p14713 .nil)))) (by decide +kernel)
private theorem row28667 : Covered 28667 28668 :=
  one (certified_pair (j:=28667) (d:=15) p13150126259 p13150126289 (by decide +kernel))
private theorem p438368113 : Nat.Prime 438368113 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 6), (7, 2), (13, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p59 .nil))))) (by decide +kernel)
private theorem p13151043391 : Nat.Prime 13151043391 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (438368113, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p438368113 .nil)))) (by decide +kernel)
private theorem p4813 : Nat.Prime 4813 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (401, 1)]) (.cons p2 (.cons p3 (.cons p401 .nil))) (by decide +kernel)
private theorem p5534951 : Nat.Prime 5534951 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 2), (23, 1), (4813, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p4813 .nil)))) (by decide +kernel)
private theorem p33209707 : Nat.Prime 33209707 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5534951, 1)]) (.cons p2 (.cons p3 (.cons p5534951 .nil))) (by decide +kernel)
private theorem p13151043973 : Nat.Prime 13151043973 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 2), (11, 1), (33209707, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p33209707 .nil)))) (by decide +kernel)
private theorem row28668 : Covered 28668 28669 :=
  one (certified_pair (j:=28668) (d:=291) p13151043391 p13151043973 (by decide +kernel))
private theorem p10061 : Nat.Prime 10061 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (503, 1)]) (.cons p2 (.cons p5 (.cons p503 .nil))) (by decide +kernel)
private theorem p13339 : Nat.Prime 13339 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (13, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 .nil)))) (by decide +kernel)
private theorem p13151960543 : Nat.Prime 13151960543 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 2), (10061, 1), (13339, 1)]) (.cons p2 (.cons p7 (.cons p10061 (.cons p13339 .nil)))) (by decide +kernel)
private theorem p760229 : Nat.Prime 760229 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (19, 1), (1429, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p1429 .nil)))) (by decide +kernel)
private theorem p13151961701 : Nat.Prime 13151961701 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 2), (173, 1), (760229, 1)]) (.cons p2 (.cons p5 (.cons p173 (.cons p760229 .nil)))) (by decide +kernel)
private theorem row28669 : Covered 28669 28670 :=
  one (certified_pair (j:=28669) (d:=579) p13151960543 p13151961701 (by decide +kernel))
private theorem p8039 : Nat.Prime 8039 :=
  certified_prime (a:=11) (f:=[(2, 1), (4019, 1)]) (.cons p2 (.cons p4019 .nil)) (by decide +kernel)
private theorem p305483 : Nat.Prime 305483 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (8039, 1)]) (.cons p2 (.cons p19 (.cons p8039 .nil))) (by decide +kernel)
private theorem p7942559 : Nat.Prime 7942559 :=
  certified_prime (a:=7) (f:=[(2, 1), (13, 1), (305483, 1)]) (.cons p2 (.cons p13 (.cons p305483 .nil))) (by decide +kernel)
private theorem p3288219427 : Nat.Prime 3288219427 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (23, 1), (7942559, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p7942559 .nil)))) (by decide +kernel)
private theorem p13152877709 : Nat.Prime 13152877709 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3288219427, 1)]) (.cons p2 (.cons p3288219427 .nil)) (by decide +kernel)
private theorem p30983 : Nat.Prime 30983 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (2213, 1)]) (.cons p2 (.cons p7 (.cons p2213 .nil))) (by decide +kernel)
private theorem p61967 : Nat.Prime 61967 :=
  certified_prime (a:=5) (f:=[(2, 1), (30983, 1)]) (.cons p2 (.cons p30983 .nil)) (by decide +kernel)
private theorem p1115407 : Nat.Prime 1115407 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (61967, 1)]) (.cons p2 (.cons p3 (.cons p61967 .nil))) (by decide +kernel)
private theorem p98155817 : Nat.Prime 98155817 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (1115407, 1)]) (.cons p2 (.cons p11 (.cons p1115407 .nil))) (by decide +kernel)
private theorem p13152879479 : Nat.Prime 13152879479 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (67, 1), (98155817, 1)]) (.cons p2 (.cons p67 (.cons p98155817 .nil))) (by decide +kernel)
private theorem row28670 : Covered 28670 28671 :=
  one (certified_pair (j:=28670) (d:=885) p13152877709 p13152879479 (by decide +kernel))
private theorem p5527 : Nat.Prime 5527 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (307, 1)]) (.cons p2 (.cons p3 (.cons p307 .nil))) (by decide +kernel)
private theorem p585863 : Nat.Prime 585863 :=
  certified_prime (a:=5) (f:=[(2, 1), (53, 1), (5527, 1)]) (.cons p2 (.cons p53 (.cons p5527 .nil))) (by decide +kernel)
private theorem p13153796077 : Nat.Prime 13153796077 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (1871, 1), (585863, 1)]) (.cons p2 (.cons p3 (.cons p1871 (.cons p585863 .nil)))) (by decide +kernel)
private theorem p25579 : Nat.Prime 25579 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 2), (29, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 .nil)))) (by decide +kernel)
private theorem p13153796119 : Nat.Prime 13153796119 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (3, 3), (89, 1), (107, 1), (25579, 1)]) (.cons p2 (.cons p3 (.cons p89 (.cons p107 (.cons p25579 .nil))))) (by decide +kernel)
private theorem row28671 : Covered 28671 28672 :=
  one (certified_pair (j:=28671) (d:=21) p13153796077 p13153796119 (by decide +kernel))

theorem block28160 : Covered 28160 28672 :=
  (join (join (join (join (join (join (join (join (join row28160 row28161) (join row28162 row28163)) (join (join row28164 row28165) (join row28166 row28167))) (join (join (join row28168 row28169) (join row28170 row28171)) (join (join row28172 row28173) (join row28174 row28175)))) (join (join (join (join row28176 row28177) (join row28178 row28179)) (join (join row28180 row28181) (join row28182 row28183))) (join (join (join row28184 row28185) (join row28186 row28187)) (join (join row28188 row28189) (join row28190 row28191))))) (join (join (join (join (join row28192 row28193) (join row28194 row28195)) (join (join row28196 row28197) (join row28198 row28199))) (join (join (join row28200 row28201) (join row28202 row28203)) (join (join row28204 row28205) (join row28206 row28207)))) (join (join (join (join row28208 row28209) (join row28210 row28211)) (join (join row28212 row28213) (join row28214 row28215))) (join (join (join row28216 row28217) (join row28218 row28219)) (join (join row28220 row28221) (join row28222 row28223)))))) (join (join (join (join (join (join row28224 row28225) (join row28226 row28227)) (join (join row28228 row28229) (join row28230 row28231))) (join (join (join row28232 row28233) (join row28234 row28235)) (join (join row28236 row28237) (join row28238 row28239)))) (join (join (join (join row28240 row28241) (join row28242 row28243)) (join (join row28244 row28245) (join row28246 row28247))) (join (join (join row28248 row28249) (join row28250 row28251)) (join (join row28252 row28253) (join row28254 row28255))))) (join (join (join (join (join row28256 row28257) (join row28258 row28259)) (join (join row28260 row28261) (join row28262 row28263))) (join (join (join row28264 row28265) (join row28266 row28267)) (join (join row28268 row28269) (join row28270 row28271)))) (join (join (join (join row28272 row28273) (join row28274 row28275)) (join (join row28276 row28277) (join row28278 row28279))) (join (join (join row28280 row28281) (join row28282 row28283)) (join (join row28284 row28285) (join row28286 row28287))))))) (join (join (join (join (join (join (join row28288 row28289) (join row28290 row28291)) (join (join row28292 row28293) (join row28294 row28295))) (join (join (join row28296 row28297) (join row28298 row28299)) (join (join row28300 row28301) (join row28302 row28303)))) (join (join (join (join row28304 row28305) (join row28306 row28307)) (join (join row28308 row28309) (join row28310 row28311))) (join (join (join row28312 row28313) (join row28314 row28315)) (join (join row28316 row28317) (join row28318 row28319))))) (join (join (join (join (join row28320 row28321) (join row28322 row28323)) (join (join row28324 row28325) (join row28326 row28327))) (join (join (join row28328 row28329) (join row28330 row28331)) (join (join row28332 row28333) (join row28334 row28335)))) (join (join (join (join row28336 row28337) (join row28338 row28339)) (join (join row28340 row28341) (join row28342 row28343))) (join (join (join row28344 row28345) (join row28346 row28347)) (join (join row28348 row28349) (join row28350 row28351)))))) (join (join (join (join (join (join row28352 row28353) (join row28354 row28355)) (join (join row28356 row28357) (join row28358 row28359))) (join (join (join row28360 row28361) (join row28362 row28363)) (join (join row28364 row28365) (join row28366 row28367)))) (join (join (join (join row28368 row28369) (join row28370 row28371)) (join (join row28372 row28373) (join row28374 row28375))) (join (join (join row28376 row28377) (join row28378 row28379)) (join (join row28380 row28381) (join row28382 row28383))))) (join (join (join (join (join row28384 row28385) (join row28386 row28387)) (join (join row28388 row28389) (join row28390 row28391))) (join (join (join row28392 row28393) (join row28394 row28395)) (join (join row28396 row28397) (join row28398 row28399)))) (join (join (join (join row28400 row28401) (join row28402 row28403)) (join (join row28404 row28405) (join row28406 row28407))) (join (join (join row28408 row28409) (join row28410 row28411)) (join (join row28412 row28413) (join row28414 row28415)))))))) (join (join (join (join (join (join (join (join row28416 row28417) (join row28418 row28419)) (join (join row28420 row28421) (join row28422 row28423))) (join (join (join row28424 row28425) (join row28426 row28427)) (join (join row28428 row28429) (join row28430 row28431)))) (join (join (join (join row28432 row28433) (join row28434 row28435)) (join (join row28436 row28437) (join row28438 row28439))) (join (join (join row28440 row28441) (join row28442 row28443)) (join (join row28444 row28445) (join row28446 row28447))))) (join (join (join (join (join row28448 row28449) (join row28450 row28451)) (join (join row28452 row28453) (join row28454 row28455))) (join (join (join row28456 row28457) (join row28458 row28459)) (join (join row28460 row28461) (join row28462 row28463)))) (join (join (join (join row28464 row28465) (join row28466 row28467)) (join (join row28468 row28469) (join row28470 row28471))) (join (join (join row28472 row28473) (join row28474 row28475)) (join (join row28476 row28477) (join row28478 row28479)))))) (join (join (join (join (join (join row28480 row28481) (join row28482 row28483)) (join (join row28484 row28485) (join row28486 row28487))) (join (join (join row28488 row28489) (join row28490 row28491)) (join (join row28492 row28493) (join row28494 row28495)))) (join (join (join (join row28496 row28497) (join row28498 row28499)) (join (join row28500 row28501) (join row28502 row28503))) (join (join (join row28504 row28505) (join row28506 row28507)) (join (join row28508 row28509) (join row28510 row28511))))) (join (join (join (join (join row28512 row28513) (join row28514 row28515)) (join (join row28516 row28517) (join row28518 row28519))) (join (join (join row28520 row28521) (join row28522 row28523)) (join (join row28524 row28525) (join row28526 row28527)))) (join (join (join (join row28528 row28529) (join row28530 row28531)) (join (join row28532 row28533) (join row28534 row28535))) (join (join (join row28536 row28537) (join row28538 row28539)) (join (join row28540 row28541) (join row28542 row28543))))))) (join (join (join (join (join (join (join row28544 row28545) (join row28546 row28547)) (join (join row28548 row28549) (join row28550 row28551))) (join (join (join row28552 row28553) (join row28554 row28555)) (join (join row28556 row28557) (join row28558 row28559)))) (join (join (join (join row28560 row28561) (join row28562 row28563)) (join (join row28564 row28565) (join row28566 row28567))) (join (join (join row28568 row28569) (join row28570 row28571)) (join (join row28572 row28573) (join row28574 row28575))))) (join (join (join (join (join row28576 row28577) (join row28578 row28579)) (join (join row28580 row28581) (join row28582 row28583))) (join (join (join row28584 row28585) (join row28586 row28587)) (join (join row28588 row28589) (join row28590 row28591)))) (join (join (join (join row28592 row28593) (join row28594 row28595)) (join (join row28596 row28597) (join row28598 row28599))) (join (join (join row28600 row28601) (join row28602 row28603)) (join (join row28604 row28605) (join row28606 row28607)))))) (join (join (join (join (join (join row28608 row28609) (join row28610 row28611)) (join (join row28612 row28613) (join row28614 row28615))) (join (join (join row28616 row28617) (join row28618 row28619)) (join (join row28620 row28621) (join row28622 row28623)))) (join (join (join (join row28624 row28625) (join row28626 row28627)) (join (join row28628 row28629) (join row28630 row28631))) (join (join (join row28632 row28633) (join row28634 row28635)) (join (join row28636 row28637) (join row28638 row28639))))) (join (join (join (join (join row28640 row28641) (join row28642 row28643)) (join (join row28644 row28645) (join row28646 row28647))) (join (join (join row28648 row28649) (join row28650 row28651)) (join (join row28652 row28653) (join row28654 row28655)))) (join (join (join (join row28656 row28657) (join row28658 row28659)) (join (join row28660 row28661) (join row28662 row28663))) (join (join (join row28664 row28665) (join row28666 row28667)) (join (join row28668 row28669) (join row28670 row28671)))))))))

end Erdos470PrimePairs.Finite
