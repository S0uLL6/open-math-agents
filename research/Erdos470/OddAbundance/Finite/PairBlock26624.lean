module
public import PairLucas

public section
namespace Erdos470PrimePairs.Finite

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

private theorem p2 : Nat.Prime 2 := by norm_num
private theorem p5 : Nat.Prime 5 := by norm_num
private theorem p11 : Nat.Prime 11 := by norm_num
private theorem p19 : Nat.Prime 19 := by norm_num
private theorem p419 : Nat.Prime 419 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (19, 1)]) (.cons p2 (.cons p11 (.cons p19 .nil))) (by decide +kernel)
private theorem p839 : Nat.Prime 839 :=
  certified_prime (a:=11) (f:=[(2, 1), (419, 1)]) (.cons p2 (.cons p419 .nil)) (by decide +kernel)
private theorem p3 : Nat.Prime 3 := by norm_num
private theorem p43 : Nat.Prime 43 := by norm_num
private theorem p13 : Nat.Prime 13 := by norm_num
private theorem p131 : Nat.Prime 131 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p168991 : Nat.Prime 168991 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (43, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43 (.cons p131 .nil))))) (by decide +kernel)
private theorem p11342675921 : Nat.Prime 11342675921 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 4), (5, 1), (839, 1), (168991, 1)]) (.cons p2 (.cons p5 (.cons p839 (.cons p168991 .nil)))) (by decide +kernel)
private theorem p89 : Nat.Prime 89 := by norm_num
private theorem p179 : Nat.Prime 179 :=
  certified_prime (a:=2) (f:=[(2, 1), (89, 1)]) (.cons p2 (.cons p89 .nil)) (by decide +kernel)
private theorem p359 : Nat.Prime 359 :=
  certified_prime (a:=7) (f:=[(2, 1), (179, 1)]) (.cons p2 (.cons p179 .nil)) (by decide +kernel)
private theorem p761 : Nat.Prime 761 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (19, 1)]) (.cons p2 (.cons p5 (.cons p19 .nil))) (by decide +kernel)
private theorem p97 : Nat.Prime 97 := by norm_num
private theorem p53 : Nat.Prime 53 := by norm_num
private theorem p107 : Nat.Prime 107 :=
  certified_prime (a:=2) (f:=[(2, 1), (53, 1)]) (.cons p2 (.cons p53 .nil)) (by decide +kernel)
private theorem p20759 : Nat.Prime 20759 :=
  certified_prime (a:=7) (f:=[(2, 1), (97, 1), (107, 1)]) (.cons p2 (.cons p97 (.cons p107 .nil))) (by decide +kernel)
private theorem p11342676083 : Nat.Prime 11342676083 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (359, 1), (761, 1), (20759, 1)]) (.cons p2 (.cons p359 (.cons p761 (.cons p20759 .nil)))) (by decide +kernel)
private theorem row26624 : Covered 26624 26625 :=
  one (certified_pair (j:=26624) (d:=81) p11342675921 p11342676083 (by decide +kernel))
private theorem p67 : Nat.Prime 67 := by norm_num
private theorem p29 : Nat.Prime 29 := by norm_num
private theorem p233 : Nat.Prime 233 :=
  certified_prime (a:=3) (f:=[(2, 3), (29, 1)]) (.cons p2 (.cons p29 .nil)) (by decide +kernel)
private theorem p467 : Nat.Prime 467 :=
  certified_prime (a:=2) (f:=[(2, 1), (233, 1)]) (.cons p2 (.cons p233 .nil)) (by decide +kernel)
private theorem p17747 : Nat.Prime 17747 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (467, 1)]) (.cons p2 (.cons p19 (.cons p467 .nil))) (by decide +kernel)
private theorem p1890587911 : Nat.Prime 1890587911 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (53, 1), (67, 1), (17747, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p53 (.cons p67 (.cons p17747 .nil)))))) (by decide +kernel)
private theorem p11343527467 : Nat.Prime 11343527467 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (1890587911, 1)]) (.cons p2 (.cons p3 (.cons p1890587911 .nil))) (by decide +kernel)
private theorem p163 : Nat.Prime 163 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 4)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p7 : Nat.Prime 7 := by norm_num
private theorem p743 : Nat.Prime 743 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (53, 1)]) (.cons p2 (.cons p7 (.cons p53 .nil))) (by decide +kernel)
private theorem p1487 : Nat.Prime 1487 :=
  certified_prime (a:=5) (f:=[(2, 1), (743, 1)]) (.cons p2 (.cons p743 .nil)) (by decide +kernel)
private theorem p115987 : Nat.Prime 115987 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (1487, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p1487 .nil)))) (by decide +kernel)
private theorem p11343528601 : Nat.Prime 11343528601 :=
  certified_prime_with_fuel (fuel:=34) (a:=14) (f:=[(2, 3), (3, 1), (5, 2), (163, 1), (115987, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p163 (.cons p115987 .nil))))) (by decide +kernel)
private theorem row26625 : Covered 26625 26626 :=
  one (certified_pair (j:=26625) (d:=567) p11343527467 p11343528601 (by decide +kernel))
private theorem p151 : Nat.Prime 151 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p1511 : Nat.Prime 1511 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (151, 1)]) (.cons p2 (.cons p5 (.cons p151 .nil))) (by decide +kernel)
private theorem p47 : Nat.Prime 47 := by norm_num
private theorem p659 : Nat.Prime 659 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (47, 1)]) (.cons p2 (.cons p7 (.cons p47 .nil))) (by decide +kernel)
private theorem p21089 : Nat.Prime 21089 :=
  certified_prime (a:=3) (f:=[(2, 5), (659, 1)]) (.cons p2 (.cons p659 .nil)) (by decide +kernel)
private theorem p42179 : Nat.Prime 42179 :=
  certified_prime (a:=2) (f:=[(2, 1), (21089, 1)]) (.cons p2 (.cons p21089 .nil)) (by decide +kernel)
private theorem p11344379483 : Nat.Prime 11344379483 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (89, 1), (1511, 1), (42179, 1)]) (.cons p2 (.cons p89 (.cons p1511 (.cons p42179 .nil)))) (by decide +kernel)
private theorem p23 : Nat.Prime 23 := by norm_num
private theorem p193 : Nat.Prime 193 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p1901 : Nat.Prime 1901 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (19, 1)]) (.cons p2 (.cons p5 (.cons p19 .nil))) (by decide +kernel)
private theorem p3803 : Nat.Prime 3803 :=
  certified_prime (a:=2) (f:=[(2, 1), (1901, 1)]) (.cons p2 (.cons p1901 .nil)) (by decide +kernel)
private theorem p8807749 : Nat.Prime 8807749 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (193, 1), (3803, 1)]) (.cons p2 (.cons p3 (.cons p193 (.cons p3803 .nil)))) (by decide +kernel)
private theorem p11344380713 : Nat.Prime 11344380713 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 3), (7, 1), (23, 1), (8807749, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p8807749 .nil)))) (by decide +kernel)
private theorem row26626 : Covered 26626 26627 :=
  one (certified_pair (j:=26626) (d:=615) p11344379483 p11344380713 (by decide +kernel))
private theorem p73 : Nat.Prime 73 := by norm_num
private theorem p293 : Nat.Prime 293 :=
  certified_prime (a:=2) (f:=[(2, 2), (73, 1)]) (.cons p2 (.cons p73 .nil)) (by decide +kernel)
private theorem p5861 : Nat.Prime 5861 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (293, 1)]) (.cons p2 (.cons p5 (.cons p293 .nil))) (by decide +kernel)
private theorem p241 : Nat.Prime 241 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p251 : Nat.Prime 251 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 3)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p483929 : Nat.Prime 483929 :=
  certified_prime (a:=3) (f:=[(2, 3), (241, 1), (251, 1)]) (.cons p2 (.cons p241 (.cons p251 .nil))) (by decide +kernel)
private theorem p11345231477 : Nat.Prime 11345231477 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5861, 1), (483929, 1)]) (.cons p2 (.cons p5861 (.cons p483929 .nil))) (by decide +kernel)
private theorem p157 : Nat.Prime 157 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p353 : Nat.Prime 353 :=
  certified_prime (a:=3) (f:=[(2, 5), (11, 1)]) (.cons p2 (.cons p11 .nil)) (by decide +kernel)
private theorem p31 : Nat.Prime 31 := by norm_num
private theorem p1861 : Nat.Prime 1861 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 .nil)))) (by decide +kernel)
private theorem p11345232911 : Nat.Prime 11345232911 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (5, 1), (11, 1), (157, 1), (353, 1), (1861, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p157 (.cons p353 (.cons p1861 .nil)))))) (by decide +kernel)
private theorem row26627 : Covered 26627 26628 :=
  one (certified_pair (j:=26627) (d:=717) p11345231477 p11345232911 (by decide +kernel))
private theorem p71 : Nat.Prime 71 := by norm_num
private theorem p569 : Nat.Prime 569 :=
  certified_prime (a:=3) (f:=[(2, 3), (71, 1)]) (.cons p2 (.cons p71 .nil)) (by decide +kernel)
private theorem p17 : Nat.Prime 17 := by norm_num
private theorem p103 : Nat.Prime 103 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p3323399 : Nat.Prime 3323399 :=
  certified_prime (a:=7) (f:=[(2, 1), (13, 1), (17, 1), (73, 1), (103, 1)]) (.cons p2 (.cons p13 (.cons p17 (.cons p73 (.cons p103 .nil))))) (by decide +kernel)
private theorem p11346084187 : Nat.Prime 11346084187 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (569, 1), (3323399, 1)]) (.cons p2 (.cons p3 (.cons p569 (.cons p3323399 .nil)))) (by decide +kernel)
private theorem p45943 : Nat.Prime 45943 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (13, 1), (19, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 (.cons p31 .nil))))) (by decide +kernel)
private theorem p9648031 : Nat.Prime 9648031 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (45943, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p45943 .nil))))) (by decide +kernel)
private theorem p11346084457 : Nat.Prime 11346084457 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 3), (3, 1), (7, 2), (9648031, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p9648031 .nil)))) (by decide +kernel)
private theorem row26628 : Covered 26628 26629 :=
  one (certified_pair (j:=26628) (d:=135) p11346084187 p11346084457 (by decide +kernel))
private theorem p51539 : Nat.Prime 51539 :=
  certified_prime (a:=2) (f:=[(2, 1), (73, 1), (353, 1)]) (.cons p2 (.cons p73 (.cons p353 .nil))) (by decide +kernel)
private theorem p103079 : Nat.Prime 103079 :=
  certified_prime (a:=7) (f:=[(2, 1), (51539, 1)]) (.cons p2 (.cons p51539 .nil)) (by decide +kernel)
private theorem p5673468161 : Nat.Prime 5673468161 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 8), (5, 1), (43, 1), (103079, 1)]) (.cons p2 (.cons p5 (.cons p43 (.cons p103079 .nil)))) (by decide +kernel)
private theorem p11346936323 : Nat.Prime 11346936323 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5673468161, 1)]) (.cons p2 (.cons p5673468161 .nil)) (by decide +kernel)
private theorem p59 : Nat.Prime 59 := by norm_num
private theorem p83 : Nat.Prime 83 := by norm_num
private theorem p139 : Nat.Prime 139 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p557 : Nat.Prime 557 :=
  certified_prime (a:=2) (f:=[(2, 2), (139, 1)]) (.cons p2 (.cons p139 .nil)) (by decide +kernel)
private theorem p11346936641 : Nat.Prime 11346936641 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 6), (5, 1), (13, 1), (59, 1), (83, 1), (557, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p59 (.cons p83 (.cons p557 .nil)))))) (by decide +kernel)
private theorem row26629 : Covered 26629 26630 :=
  one (certified_pair (j:=26629) (d:=159) p11346936323 p11346936641 (by decide +kernel))
private theorem p701 : Nat.Prime 701 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (7, 1)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p283694701 : Nat.Prime 283694701 :=
  certified_prime (a:=21) (f:=[(2, 2), (3, 1), (5, 2), (19, 1), (71, 1), (701, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p71 (.cons p701 .nil)))))) (by decide +kernel)
private theorem p11347788041 : Nat.Prime 11347788041 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 1), (283694701, 1)]) (.cons p2 (.cons p5 (.cons p283694701 .nil))) (by decide +kernel)
private theorem p11467 : Nat.Prime 11467 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (7, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p47679787 : Nat.Prime 47679787 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (7, 1), (11, 1), (11467, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p11467 .nil))))) (by decide +kernel)
private theorem p11347789307 : Nat.Prime 11347789307 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (17, 1), (47679787, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p47679787 .nil)))) (by decide +kernel)
private theorem row26630 : Covered 26630 26631 :=
  one (certified_pair (j:=26630) (d:=633) p11347788041 p11347789307 (by decide +kernel))
private theorem p461 : Nat.Prime 461 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p23 .nil))) (by decide +kernel)
private theorem p311 : Nat.Prime 311 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (31, 1)]) (.cons p2 (.cons p5 (.cons p31 .nil))) (by decide +kernel)
private theorem p21149 : Nat.Prime 21149 :=
  certified_prime (a:=3) (f:=[(2, 2), (17, 1), (311, 1)]) (.cons p2 (.cons p17 (.cons p311 .nil))) (by decide +kernel)
private theorem p4102907 : Nat.Prime 4102907 :=
  certified_prime (a:=2) (f:=[(2, 1), (97, 1), (21149, 1)]) (.cons p2 (.cons p97 (.cons p21149 .nil))) (by decide +kernel)
private theorem p11348640763 : Nat.Prime 11348640763 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (461, 1), (4102907, 1)]) (.cons p2 (.cons p3 (.cons p461 (.cons p4102907 .nil)))) (by decide +kernel)
private theorem p421 : Nat.Prime 421 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p61 : Nat.Prime 61 := by norm_num
private theorem p4759 : Nat.Prime 4759 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p61 .nil)))) (by decide +kernel)
private theorem p19037 : Nat.Prime 19037 :=
  certified_prime (a:=2) (f:=[(2, 2), (4759, 1)]) (.cons p2 (.cons p4759 .nil)) (by decide +kernel)
private theorem p11348641033 : Nat.Prime 11348641033 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (3, 1), (59, 1), (421, 1), (19037, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p421 (.cons p19037 .nil))))) (by decide +kernel)
private theorem row26631 : Covered 26631 26632 :=
  one (certified_pair (j:=26631) (d:=135) p11348640763 p11348641033 (by decide +kernel))
private theorem p683 : Nat.Prime 683 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (31, 1)]) (.cons p2 (.cons p11 (.cons p31 .nil))) (by decide +kernel)
private theorem p2663 : Nat.Prime 2663 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 3)]) (.cons p2 (.cons p11 .nil)) (by decide +kernel)
private theorem p87303793 : Nat.Prime 87303793 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (683, 1), (2663, 1)]) (.cons p2 (.cons p3 (.cons p683 (.cons p2663 .nil)))) (by decide +kernel)
private theorem p11349493091 : Nat.Prime 11349493091 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (13, 1), (87303793, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p87303793 .nil)))) (by decide +kernel)
private theorem p79 : Nat.Prime 79 := by norm_num
private theorem p317 : Nat.Prime 317 :=
  certified_prime (a:=2) (f:=[(2, 2), (79, 1)]) (.cons p2 (.cons p79 .nil)) (by decide +kernel)
private theorem p1567 : Nat.Prime 1567 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p20863039 : Nat.Prime 20863039 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (7, 1), (317, 1), (1567, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p317 (.cons p1567 .nil))))) (by decide +kernel)
private theorem p11349493217 : Nat.Prime 11349493217 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (17, 1), (20863039, 1)]) (.cons p2 (.cons p17 (.cons p20863039 .nil))) (by decide +kernel)
private theorem row26632 : Covered 26632 26633 :=
  one (certified_pair (j:=26632) (d:=63) p11349493091 p11349493217 (by decide +kernel))
private theorem p211 : Nat.Prime 211 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p3539 : Nat.Prime 3539 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (61, 1)]) (.cons p2 (.cons p29 (.cons p61 .nil))) (by decide +kernel)
private theorem p176951 : Nat.Prime 176951 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 2), (3539, 1)]) (.cons p2 (.cons p5 (.cons p3539 .nil))) (by decide +kernel)
private theorem p298693289 : Nat.Prime 298693289 :=
  certified_prime (a:=3) (f:=[(2, 3), (211, 1), (176951, 1)]) (.cons p2 (.cons p211 (.cons p176951 .nil))) (by decide +kernel)
private theorem p11350344983 : Nat.Prime 11350344983 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (19, 1), (298693289, 1)]) (.cons p2 (.cons p19 (.cons p298693289 .nil))) (by decide +kernel)
private theorem p503 : Nat.Prime 503 :=
  certified_prime (a:=5) (f:=[(2, 1), (251, 1)]) (.cons p2 (.cons p251 .nil)) (by decide +kernel)
private theorem p109 : Nat.Prime 109 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 3)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p9811 : Nat.Prime 9811 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p109 .nil)))) (by decide +kernel)
private theorem p11350345901 : Nat.Prime 11350345901 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 2), (23, 1), (503, 1), (9811, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p503 (.cons p9811 .nil))))) (by decide +kernel)
private theorem row26633 : Covered 26633 26634 :=
  one (certified_pair (j:=26633) (d:=459) p11350344983 p11350345901 (by decide +kernel))
private theorem p37 : Nat.Prime 37 := by norm_num
private theorem p269 : Nat.Prime 269 :=
  certified_prime (a:=2) (f:=[(2, 2), (67, 1)]) (.cons p2 (.cons p67 .nil)) (by decide +kernel)
private theorem p52551841 : Nat.Prime 52551841 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (5, 1), (11, 1), (37, 1), (269, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p37 (.cons p269 .nil)))))) (by decide +kernel)
private theorem p11351197657 : Nat.Prime 11351197657 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (3, 3), (52551841, 1)]) (.cons p2 (.cons p3 (.cons p52551841 .nil))) (by decide +kernel)
private theorem p431 : Nat.Prime 431 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p43 .nil))) (by decide +kernel)
private theorem p1373 : Nat.Prime 1373 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 3)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p11351197867 : Nat.Prime 11351197867 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (23, 1), (139, 1), (431, 1), (1373, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p139 (.cons p431 (.cons p1373 .nil)))))) (by decide +kernel)
private theorem row26634 : Covered 26634 26635 :=
  one (certified_pair (j:=26634) (d:=105) p11351197657 p11351197867 (by decide +kernel))
private theorem p11352050081 : Nat.Prime 11352050081 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (5, 1), (7, 1), (19, 1), (701, 1), (761, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p19 (.cons p701 (.cons p761 .nil)))))) (by decide +kernel)
private theorem p613 : Nat.Prime 613 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p298691 : Nat.Prime 298691 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (17, 1), (251, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 (.cons p251 .nil))))) (by decide +kernel)
private theorem p11352050147 : Nat.Prime 11352050147 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (31, 1), (613, 1), (298691, 1)]) (.cons p2 (.cons p31 (.cons p613 (.cons p298691 .nil)))) (by decide +kernel)
private theorem row26635 : Covered 26635 26636 :=
  one (certified_pair (j:=26635) (d:=33) p11352050081 p11352050147 (by decide +kernel))
private theorem p26641 : Nat.Prime 26641 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 2), (5, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 .nil)))) (by decide +kernel)
private theorem p61700557 : Nat.Prime 61700557 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (193, 1), (26641, 1)]) (.cons p2 (.cons p3 (.cons p193 (.cons p26641 .nil)))) (by decide +kernel)
private theorem p11352902489 : Nat.Prime 11352902489 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (23, 1), (61700557, 1)]) (.cons p2 (.cons p23 (.cons p61700557 .nil))) (by decide +kernel)
private theorem p337 : Nat.Prime 337 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p4051 : Nat.Prime 4051 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 4), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p1531279 : Nat.Prime 1531279 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (7, 1), (4051, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p4051 .nil)))) (by decide +kernel)
private theorem p11352902507 : Nat.Prime 11352902507 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (11, 1), (337, 1), (1531279, 1)]) (.cons p2 (.cons p11 (.cons p337 (.cons p1531279 .nil)))) (by decide +kernel)
private theorem row26636 : Covered 26636 26637 :=
  one (certified_pair (j:=26636) (d:=9) p11352902489 p11352902507 (by decide +kernel))
private theorem p239 : Nat.Prime 239 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p7 (.cons p17 .nil))) (by decide +kernel)
private theorem p5737 : Nat.Prime 5737 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (239, 1)]) (.cons p2 (.cons p3 (.cons p239 .nil))) (by decide +kernel)
private theorem p4979717 : Nat.Prime 4979717 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (31, 1), (5737, 1)]) (.cons p2 (.cons p7 (.cons p31 (.cons p5737 .nil)))) (by decide +kernel)
private theorem p11353754761 : Nat.Prime 11353754761 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (19, 1), (4979717, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p4979717 .nil))))) (by decide +kernel)
private theorem p173 : Nat.Prime 173 :=
  certified_prime (a:=2) (f:=[(2, 2), (43, 1)]) (.cons p2 (.cons p43 .nil)) (by decide +kernel)
private theorem p83497 : Nat.Prime 83497 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (7, 2), (71, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p71 .nil)))) (by decide +kernel)
private theorem p11353755067 : Nat.Prime 11353755067 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (131, 1), (173, 1), (83497, 1)]) (.cons p2 (.cons p3 (.cons p131 (.cons p173 (.cons p83497 .nil))))) (by decide +kernel)
private theorem row26637 : Covered 26637 26638 :=
  one (certified_pair (j:=26637) (d:=153) p11353754761 p11353755067 (by decide +kernel))
private theorem p4651 : Nat.Prime 4651 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 .nil)))) (by decide +kernel)
private theorem p1453 : Nat.Prime 1453 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 2)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p8719 : Nat.Prime 8719 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1453, 1)]) (.cons p2 (.cons p3 (.cons p1453 .nil))) (by decide +kernel)
private theorem p610331 : Nat.Prime 610331 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (8719, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p8719 .nil)))) (by decide +kernel)
private theorem p1220663 : Nat.Prime 1220663 :=
  certified_prime (a:=5) (f:=[(2, 1), (610331, 1)]) (.cons p2 (.cons p610331 .nil)) (by decide +kernel)
private theorem p11354607227 : Nat.Prime 11354607227 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (4651, 1), (1220663, 1)]) (.cons p2 (.cons p4651 (.cons p1220663 .nil))) (by decide +kernel)
private theorem p433 : Nat.Prime 433 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 3)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p192817 : Nat.Prime 192817 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (13, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p103 .nil)))) (by decide +kernel)
private theorem p11354607497 : Nat.Prime 11354607497 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (17, 1), (433, 1), (192817, 1)]) (.cons p2 (.cons p17 (.cons p433 (.cons p192817 .nil)))) (by decide +kernel)
private theorem row26638 : Covered 26638 26639 :=
  one (certified_pair (j:=26638) (d:=135) p11354607227 p11354607497 (by decide +kernel))
private theorem p3329 : Nat.Prime 3329 :=
  certified_prime (a:=3) (f:=[(2, 8), (13, 1)]) (.cons p2 (.cons p13 .nil)) (by decide +kernel)
private theorem p26633 : Nat.Prime 26633 :=
  certified_prime (a:=3) (f:=[(2, 3), (3329, 1)]) (.cons p2 (.cons p3329 .nil)) (by decide +kernel)
private theorem p53267 : Nat.Prime 53267 :=
  certified_prime (a:=2) (f:=[(2, 1), (26633, 1)]) (.cons p2 (.cons p26633 .nil)) (by decide +kernel)
private theorem p17578111 : Nat.Prime 17578111 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (53267, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p53267 .nil))))) (by decide +kernel)
private theorem p11355459707 : Nat.Prime 11355459707 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (17, 1), (19, 1), (17578111, 1)]) (.cons p2 (.cons p17 (.cons p19 (.cons p17578111 .nil)))) (by decide +kernel)
private theorem p2856001 : Nat.Prime 2856001 :=
  certified_prime (a:=13) (f:=[(2, 6), (3, 1), (5, 3), (7, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p17 .nil))))) (by decide +kernel)
private theorem p11355459977 : Nat.Prime 11355459977 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (7, 1), (71, 1), (2856001, 1)]) (.cons p2 (.cons p7 (.cons p71 (.cons p2856001 .nil)))) (by decide +kernel)
private theorem row26639 : Covered 26639 26640 :=
  one (certified_pair (j:=26639) (d:=135) p11355459707 p11355459977 (by decide +kernel))
private theorem p1531 : Nat.Prime 1531 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p5519 : Nat.Prime 5519 :=
  certified_prime (a:=13) (f:=[(2, 1), (31, 1), (89, 1)]) (.cons p2 (.cons p31 (.cons p89 .nil))) (by decide +kernel)
private theorem p176609 : Nat.Prime 176609 :=
  certified_prime (a:=3) (f:=[(2, 5), (5519, 1)]) (.cons p2 (.cons p5519 .nil)) (by decide +kernel)
private theorem p11356311919 : Nat.Prime 11356311919 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (1531, 1), (176609, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1531 (.cons p176609 .nil))))) (by decide +kernel)
private theorem p197 : Nat.Prime 197 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p378241 : Nat.Prime 378241 :=
  certified_prime (a:=11) (f:=[(2, 7), (3, 1), (5, 1), (197, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p197 .nil)))) (by decide +kernel)
private theorem p2269447 : Nat.Prime 2269447 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (378241, 1)]) (.cons p2 (.cons p3 (.cons p378241 .nil))) (by decide +kernel)
private theorem p11356312789 : Nat.Prime 11356312789 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 2), (139, 1), (2269447, 1)]) (.cons p2 (.cons p3 (.cons p139 (.cons p2269447 .nil)))) (by decide +kernel)
private theorem row26640 : Covered 26640 26641 :=
  one (certified_pair (j:=26640) (d:=435) p11356311919 p11356312789 (by decide +kernel))
private theorem p751 : Nat.Prime 751 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 3)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p437083 : Nat.Prime 437083 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (97, 1), (751, 1)]) (.cons p2 (.cons p3 (.cons p97 (.cons p751 .nil)))) (by decide +kernel)
private theorem p11357164673 : Nat.Prime 11357164673 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 7), (7, 1), (29, 1), (437083, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p437083 .nil)))) (by decide +kernel)
private theorem p4643 : Nat.Prime 4643 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (211, 1)]) (.cons p2 (.cons p11 (.cons p211 .nil))) (by decide +kernel)
private theorem p724309 : Nat.Prime 724309 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (13, 1), (4643, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p4643 .nil)))) (by decide +kernel)
private theorem p5678582561 : Nat.Prime 5678582561 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (5, 1), (7, 2), (724309, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p724309 .nil)))) (by decide +kernel)
private theorem p11357165123 : Nat.Prime 11357165123 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5678582561, 1)]) (.cons p2 (.cons p5678582561 .nil)) (by decide +kernel)
private theorem row26641 : Covered 26641 26642 :=
  one (certified_pair (j:=26641) (d:=225) p11357164673 p11357165123 (by decide +kernel))
private theorem p587 : Nat.Prime 587 :=
  certified_prime (a:=2) (f:=[(2, 1), (293, 1)]) (.cons p2 (.cons p293 .nil)) (by decide +kernel)
private theorem p8219 : Nat.Prime 8219 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (587, 1)]) (.cons p2 (.cons p7 (.cons p587 .nil))) (by decide +kernel)
private theorem p181 : Nat.Prime 181 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p3259 : Nat.Prime 3259 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (181, 1)]) (.cons p2 (.cons p3 (.cons p181 .nil))) (by decide +kernel)
private theorem p13037 : Nat.Prime 13037 :=
  certified_prime (a:=2) (f:=[(2, 2), (3259, 1)]) (.cons p2 (.cons p3259 .nil)) (by decide +kernel)
private theorem p11358016919 : Nat.Prime 11358016919 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (53, 1), (8219, 1), (13037, 1)]) (.cons p2 (.cons p53 (.cons p8219 (.cons p13037 .nil)))) (by decide +kernel)
private theorem p167 : Nat.Prime 167 :=
  certified_prime (a:=5) (f:=[(2, 1), (83, 1)]) (.cons p2 (.cons p83 .nil)) (by decide +kernel)
private theorem p229 : Nat.Prime 229 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p19 .nil))) (by decide +kernel)
private theorem p5303 : Nat.Prime 5303 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (241, 1)]) (.cons p2 (.cons p11 (.cons p241 .nil))) (by decide +kernel)
private theorem p10607 : Nat.Prime 10607 :=
  certified_prime (a:=5) (f:=[(2, 1), (5303, 1)]) (.cons p2 (.cons p5303 .nil)) (by decide +kernel)
private theorem p11358018029 : Nat.Prime 11358018029 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (167, 1), (229, 1), (10607, 1)]) (.cons p2 (.cons p7 (.cons p167 (.cons p229 (.cons p10607 .nil))))) (by decide +kernel)
private theorem row26642 : Covered 26642 26643 :=
  one (certified_pair (j:=26642) (d:=555) p11358016919 p11358018029 (by decide +kernel))
private theorem p182261 : Nat.Prime 182261 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (13, 1), (701, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p701 .nil)))) (by decide +kernel)
private theorem p11358870043 : Nat.Prime 11358870043 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (17, 1), (47, 1), (182261, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 (.cons p47 (.cons p182261 .nil)))))) (by decide +kernel)
private theorem p257 : Nat.Prime 257 :=
  certified_prime (a:=3) (f:=[(2, 8)]) (.cons p2 .nil) (by decide +kernel)
private theorem p787 : Nat.Prime 787 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p131 .nil))) (by decide +kernel)
private theorem p2427109 : Nat.Prime 2427109 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (257, 1), (787, 1)]) (.cons p2 (.cons p3 (.cons p257 (.cons p787 .nil)))) (by decide +kernel)
private theorem p11358870121 : Nat.Prime 11358870121 :=
  certified_prime_with_fuel (fuel:=34) (a:=17) (f:=[(2, 3), (3, 2), (5, 1), (13, 1), (2427109, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p2427109 .nil))))) (by decide +kernel)
private theorem row26643 : Covered 26643 26644 :=
  one (certified_pair (j:=26643) (d:=39) p11358870043 p11358870121 (by decide +kernel))
private theorem p307 : Nat.Prime 307 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p1151 : Nat.Prime 1151 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 2), (23, 1)]) (.cons p2 (.cons p5 (.cons p23 .nil))) (by decide +kernel)
private theorem p6360427 : Nat.Prime 6360427 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (307, 1), (1151, 1)]) (.cons p2 (.cons p3 (.cons p307 (.cons p1151 .nil)))) (by decide +kernel)
private theorem p11359722623 : Nat.Prime 11359722623 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (19, 1), (47, 1), (6360427, 1)]) (.cons p2 (.cons p19 (.cons p47 (.cons p6360427 .nil)))) (by decide +kernel)
private theorem p919 : Nat.Prime 919 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 3), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p19585729 : Nat.Prime 19585729 :=
  certified_prime (a:=17) (f:=[(2, 6), (3, 2), (37, 1), (919, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p919 .nil)))) (by decide +kernel)
private theorem p11359722821 : Nat.Prime 11359722821 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (29, 1), (19585729, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p19585729 .nil)))) (by decide +kernel)
private theorem row26644 : Covered 26644 26645 :=
  one (certified_pair (j:=26644) (d:=99) p11359722623 p11359722821 (by decide +kernel))
private theorem p191 : Nat.Prime 191 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 1), (19, 1)]) (.cons p2 (.cons p5 (.cons p19 .nil))) (by decide +kernel)
private theorem p113 : Nat.Prime 113 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p227 : Nat.Prime 227 :=
  certified_prime (a:=2) (f:=[(2, 1), (113, 1)]) (.cons p2 (.cons p113 .nil)) (by decide +kernel)
private theorem p2339 : Nat.Prime 2339 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (167, 1)]) (.cons p2 (.cons p7 (.cons p167 .nil))) (by decide +kernel)
private theorem p4679 : Nat.Prime 4679 :=
  certified_prime (a:=11) (f:=[(2, 1), (2339, 1)]) (.cons p2 (.cons p2339 .nil)) (by decide +kernel)
private theorem p11360574569 : Nat.Prime 11360574569 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (7, 1), (191, 1), (227, 1), (4679, 1)]) (.cons p2 (.cons p7 (.cons p191 (.cons p227 (.cons p4679 .nil))))) (by decide +kernel)
private theorem p137 : Nat.Prime 137 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1)]) (.cons p2 (.cons p17 .nil)) (by decide +kernel)
private theorem p491 : Nat.Prime 491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 2)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p983 : Nat.Prime 983 :=
  certified_prime (a:=5) (f:=[(2, 1), (491, 1)]) (.cons p2 (.cons p491 .nil)) (by decide +kernel)
private theorem p11360576219 : Nat.Prime 11360576219 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (137, 1), (983, 1), (42179, 1)]) (.cons p2 (.cons p137 (.cons p983 (.cons p42179 .nil)))) (by decide +kernel)
private theorem row26645 : Covered 26645 26646 :=
  one (certified_pair (j:=26645) (d:=825) p11360574569 p11360576219 (by decide +kernel))
private theorem p1993 : Nat.Prime 1993 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p83 .nil))) (by decide +kernel)
private theorem p277 : Nat.Prime 277 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p950111 : Nat.Prime 950111 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 3), (277, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p277 .nil)))) (by decide +kernel)
private theorem p11361427339 : Nat.Prime 11361427339 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (1993, 1), (950111, 1)]) (.cons p2 (.cons p3 (.cons p1993 (.cons p950111 .nil)))) (by decide +kernel)
private theorem p641 : Nat.Prime 641 :=
  certified_prime (a:=3) (f:=[(2, 7), (5, 1)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p1773007 : Nat.Prime 1773007 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (461, 1), (641, 1)]) (.cons p2 (.cons p3 (.cons p461 (.cons p641 .nil)))) (by decide +kernel)
private theorem p11361428857 : Nat.Prime 11361428857 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (3, 2), (89, 1), (1773007, 1)]) (.cons p2 (.cons p3 (.cons p89 (.cons p1773007 .nil)))) (by decide +kernel)
private theorem row26646 : Covered 26646 26647 :=
  one (certified_pair (j:=26646) (d:=759) p11361427339 p11361428857 (by decide +kernel))
private theorem p43067 : Nat.Prime 43067 :=
  certified_prime (a:=2) (f:=[(2, 1), (61, 1), (353, 1)]) (.cons p2 (.cons p61 (.cons p353 .nil))) (by decide +kernel)
private theorem p1499 : Nat.Prime 1499 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (107, 1)]) (.cons p2 (.cons p7 (.cons p107 .nil))) (by decide +kernel)
private theorem p65957 : Nat.Prime 65957 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (1499, 1)]) (.cons p2 (.cons p11 (.cons p1499 .nil))) (by decide +kernel)
private theorem p11362280477 : Nat.Prime 11362280477 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (43067, 1), (65957, 1)]) (.cons p2 (.cons p43067 (.cons p65957 .nil))) (by decide +kernel)
private theorem p127 : Nat.Prime 127 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p4987 : Nat.Prime 4987 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (277, 1)]) (.cons p2 (.cons p3 (.cons p277 .nil))) (by decide +kernel)
private theorem p87402163 : Nat.Prime 87402163 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 1), (127, 1), (4987, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p127 (.cons p4987 .nil))))) (by decide +kernel)
private theorem p11362281191 : Nat.Prime 11362281191 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (13, 1), (87402163, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p87402163 .nil)))) (by decide +kernel)
private theorem row26647 : Covered 26647 26648 :=
  one (certified_pair (j:=26647) (d:=357) p11362280477 p11362281191 (by decide +kernel))
private theorem p41 : Nat.Prime 41 := by norm_num
private theorem p1135859 : Nat.Prime 1135859 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (71, 1), (421, 1)]) (.cons p2 (.cons p19 (.cons p71 (.cons p421 .nil)))) (by decide +kernel)
private theorem p11363133437 : Nat.Prime 11363133437 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (41, 1), (61, 1), (1135859, 1)]) (.cons p2 (.cons p41 (.cons p61 (.cons p1135859 .nil)))) (by decide +kernel)
private theorem p2851 : Nat.Prime 2851 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 2), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p8779 : Nat.Prime 8779 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p19 .nil))))) (by decide +kernel)
private theorem p11363133767 : Nat.Prime 11363133767 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (227, 1), (2851, 1), (8779, 1)]) (.cons p2 (.cons p227 (.cons p2851 (.cons p8779 .nil)))) (by decide +kernel)
private theorem row26648 : Covered 26648 26649 :=
  one (certified_pair (j:=26648) (d:=165) p11363133437 p11363133767 (by decide +kernel))
private theorem p2767 : Nat.Prime 2767 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (461, 1)]) (.cons p2 (.cons p3 (.cons p461 .nil))) (by decide +kernel)
private theorem p11363985991 : Nat.Prime 11363985991 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (3, 3), (5, 1), (7, 1), (41, 1), (53, 1), (2767, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p41 (.cons p53 (.cons p2767 .nil))))))) (by decide +kernel)
private theorem p1052221 : Nat.Prime 1052221 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (13, 1), (19, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p19 (.cons p71 .nil)))))) (by decide +kernel)
private theorem p946998901 : Nat.Prime 946998901 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 2), (5, 2), (1052221, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1052221 .nil)))) (by decide +kernel)
private theorem p11363986813 : Nat.Prime 11363986813 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 2), (3, 1), (946998901, 1)]) (.cons p2 (.cons p3 (.cons p946998901 .nil))) (by decide +kernel)
private theorem row26649 : Covered 26649 26650 :=
  one (certified_pair (j:=26649) (d:=411) p11363985991 p11363986813 (by decide +kernel))
private theorem p5821 : Nat.Prime 5821 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p97 .nil)))) (by decide +kernel)
private theorem p2179 : Nat.Prime 2179 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (11, 2)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p976193 : Nat.Prime 976193 :=
  certified_prime (a:=21) (f:=[(2, 6), (7, 1), (2179, 1)]) (.cons p2 (.cons p7 (.cons p2179 .nil))) (by decide +kernel)
private theorem p11364838907 : Nat.Prime 11364838907 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5821, 1), (976193, 1)]) (.cons p2 (.cons p5821 (.cons p976193 .nil))) (by decide +kernel)
private theorem p1873 : Nat.Prime 1873 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p12641 : Nat.Prime 12641 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (79, 1)]) (.cons p2 (.cons p5 (.cons p79 .nil))) (by decide +kernel)
private theorem p151693 : Nat.Prime 151693 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (12641, 1)]) (.cons p2 (.cons p3 (.cons p12641 .nil))) (by decide +kernel)
private theorem p11364839561 : Nat.Prime 11364839561 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 1), (1873, 1), (151693, 1)]) (.cons p2 (.cons p5 (.cons p1873 (.cons p151693 .nil)))) (by decide +kernel)
private theorem row26650 : Covered 26650 26651 :=
  one (certified_pair (j:=26650) (d:=327) p11364838907 p11364839561 (by decide +kernel))
private theorem p26371 : Nat.Prime 26371 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (293, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p293 .nil)))) (by decide +kernel)
private theorem p6487267 : Nat.Prime 6487267 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (41, 1), (26371, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p26371 .nil)))) (by decide +kernel)
private theorem p38923603 : Nat.Prime 38923603 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (6487267, 1)]) (.cons p2 (.cons p3 (.cons p6487267 .nil))) (by decide +kernel)
private theorem p11365692077 : Nat.Prime 11365692077 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (73, 1), (38923603, 1)]) (.cons p2 (.cons p73 (.cons p38923603 .nil))) (by decide +kernel)
private theorem p1777 : Nat.Prime 1777 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p37 .nil))) (by decide +kernel)
private theorem p10663 : Nat.Prime 10663 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1777, 1)]) (.cons p2 (.cons p3 (.cons p1777 .nil))) (by decide +kernel)
private theorem p27190651 : Nat.Prime 27190651 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 2), (17, 1), (10663, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p10663 .nil))))) (by decide +kernel)
private theorem p11365692119 : Nat.Prime 11365692119 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (11, 1), (19, 1), (27190651, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p27190651 .nil)))) (by decide +kernel)
private theorem row26651 : Covered 26651 26652 :=
  one (certified_pair (j:=26651) (d:=21) p11365692077 p11365692119 (by decide +kernel))
private theorem p389 : Nat.Prime 389 :=
  certified_prime (a:=2) (f:=[(2, 2), (97, 1)]) (.cons p2 (.cons p97 .nil)) (by decide +kernel)
private theorem p51263 : Nat.Prime 51263 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 2), (71, 1)]) (.cons p2 (.cons p19 (.cons p71 .nil))) (by decide +kernel)
private theorem p11366544991 : Nat.Prime 11366544991 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (19, 1), (389, 1), (51263, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p389 (.cons p51263 .nil)))))) (by decide +kernel)
private theorem p5923 : Nat.Prime 5923 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p47 .nil)))) (by decide +kernel)
private theorem p11366544997 : Nat.Prime 11366544997 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 4), (5923, 2)]) (.cons p2 (.cons p3 (.cons p5923 .nil))) (by decide +kernel)
private theorem row26652 : Covered 26652 26653 :=
  one (certified_pair (j:=26652) (d:=3) p11366544991 p11366544997 (by decide +kernel))
private theorem p2081 : Nat.Prime 2081 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p1140389 : Nat.Prime 1140389 :=
  certified_prime (a:=2) (f:=[(2, 2), (137, 1), (2081, 1)]) (.cons p2 (.cons p137 (.cons p2081 .nil))) (by decide +kernel)
private theorem p11367397553 : Nat.Prime 11367397553 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (7, 1), (89, 1), (1140389, 1)]) (.cons p2 (.cons p7 (.cons p89 (.cons p1140389 .nil)))) (by decide +kernel)
private theorem p10789 : Nat.Prime 10789 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (29, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p31 .nil)))) (by decide +kernel)
private theorem p439 : Nat.Prime 439 :=
  certified_prime (a:=15) (f:=[(2, 1), (3, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p73 .nil))) (by decide +kernel)
private theorem p105361 : Nat.Prime 105361 :=
  certified_prime (a:=17) (f:=[(2, 4), (3, 1), (5, 1), (439, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p439 .nil)))) (by decide +kernel)
private theorem p11367398291 : Nat.Prime 11367398291 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (10789, 1), (105361, 1)]) (.cons p2 (.cons p5 (.cons p10789 (.cons p105361 .nil)))) (by decide +kernel)
private theorem row26653 : Covered 26653 26654 :=
  one (certified_pair (j:=26653) (d:=369) p11367397553 p11367398291 (by decide +kernel))
private theorem p22817 : Nat.Prime 22817 :=
  certified_prime (a:=3) (f:=[(2, 5), (23, 1), (31, 1)]) (.cons p2 (.cons p23 (.cons p31 .nil))) (by decide +kernel)
private theorem p11368250813 : Nat.Prime 11368250813 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (17, 2), (431, 1), (22817, 1)]) (.cons p2 (.cons p17 (.cons p431 (.cons p22817 .nil)))) (by decide +kernel)
private theorem p1367 : Nat.Prime 1367 :=
  certified_prime (a:=5) (f:=[(2, 1), (683, 1)]) (.cons p2 (.cons p683 .nil)) (by decide +kernel)
private theorem p41011 : Nat.Prime 41011 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (1367, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1367 .nil)))) (by decide +kernel)
private theorem p8120179 : Nat.Prime 8120179 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (11, 1), (41011, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p41011 .nil)))) (by decide +kernel)
private theorem p32480717 : Nat.Prime 32480717 :=
  certified_prime (a:=2) (f:=[(2, 2), (8120179, 1)]) (.cons p2 (.cons p8120179 .nil)) (by decide +kernel)
private theorem p11368250951 : Nat.Prime 11368250951 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 2), (7, 1), (32480717, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p32480717 .nil)))) (by decide +kernel)
private theorem row26654 : Covered 26654 26655 :=
  one (certified_pair (j:=26654) (d:=69) p11368250813 p11368250951 (by decide +kernel))
private theorem p2029 : Nat.Prime 2029 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 2)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p379 : Nat.Prime 379 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p33353 : Nat.Prime 33353 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (379, 1)]) (.cons p2 (.cons p11 (.cons p379 .nil))) (by decide +kernel)
private theorem p11369103817 : Nat.Prime 11369103817 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (3, 1), (7, 1), (2029, 1), (33353, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p2029 (.cons p33353 .nil))))) (by decide +kernel)
private theorem p101 : Nat.Prime 101 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p607 : Nat.Prime 607 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p101 .nil))) (by decide +kernel)
private theorem p991 : Nat.Prime 991 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p208111 : Nat.Prime 208111 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (991, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p991 .nil))))) (by decide +kernel)
private theorem p11369103931 : Nat.Prime 11369103931 :=
  certified_prime_with_fuel (fuel:=34) (a:=15) (f:=[(2, 1), (3, 2), (5, 1), (607, 1), (208111, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p607 (.cons p208111 .nil))))) (by decide +kernel)
private theorem row26655 : Covered 26655 26656 :=
  one (certified_pair (j:=26655) (d:=57) p11369103817 p11369103931 (by decide +kernel))
private theorem p14897 : Nat.Prime 14897 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 2), (19, 1)]) (.cons p2 (.cons p7 (.cons p19 .nil))) (by decide +kernel)
private theorem p54517 : Nat.Prime 54517 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (11, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p59 .nil))))) (by decide +kernel)
private theorem p11369956487 : Nat.Prime 11369956487 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (7, 1), (14897, 1), (54517, 1)]) (.cons p2 (.cons p7 (.cons p14897 (.cons p54517 .nil)))) (by decide +kernel)
private theorem p30661 : Nat.Prime 30661 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p73 .nil))))) (by decide +kernel)
private theorem p15451 : Nat.Prime 15451 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (103, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p103 .nil)))) (by decide +kernel)
private theorem p92707 : Nat.Prime 92707 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (15451, 1)]) (.cons p2 (.cons p3 (.cons p15451 .nil))) (by decide +kernel)
private theorem p11369957309 : Nat.Prime 11369957309 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (30661, 1), (92707, 1)]) (.cons p2 (.cons p30661 (.cons p92707 .nil))) (by decide +kernel)
private theorem row26656 : Covered 26656 26657 :=
  one (certified_pair (j:=26656) (d:=411) p11369956487 p11369957309 (by decide +kernel))
private theorem p5039 : Nat.Prime 5039 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 1), (229, 1)]) (.cons p2 (.cons p11 (.cons p229 .nil))) (by decide +kernel)
private theorem p4242839 : Nat.Prime 4242839 :=
  certified_prime (a:=19) (f:=[(2, 1), (421, 1), (5039, 1)]) (.cons p2 (.cons p421 (.cons p5039 .nil))) (by decide +kernel)
private theorem p8485679 : Nat.Prime 8485679 :=
  certified_prime (a:=11) (f:=[(2, 1), (4242839, 1)]) (.cons p2 (.cons p4242839 .nil)) (by decide +kernel)
private theorem p11370809861 : Nat.Prime 11370809861 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (67, 1), (8485679, 1)]) (.cons p2 (.cons p5 (.cons p67 (.cons p8485679 .nil)))) (by decide +kernel)
private theorem p8030233 : Nat.Prime 8030233 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (7, 1), (47, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p47 (.cons p113 .nil))))) (by decide +kernel)
private theorem p96362797 : Nat.Prime 96362797 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (8030233, 1)]) (.cons p2 (.cons p3 (.cons p8030233 .nil))) (by decide +kernel)
private theorem p11370810047 : Nat.Prime 11370810047 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (59, 1), (96362797, 1)]) (.cons p2 (.cons p59 (.cons p96362797 .nil))) (by decide +kernel)
private theorem row26657 : Covered 26657 26658 :=
  one (certified_pair (j:=26657) (d:=93) p11370809861 p11370810047 (by decide +kernel))
private theorem p60413 : Nat.Prime 60413 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (1373, 1)]) (.cons p2 (.cons p11 (.cons p1373 .nil))) (by decide +kernel)
private theorem p3745607 : Nat.Prime 3745607 :=
  certified_prime (a:=5) (f:=[(2, 1), (31, 1), (60413, 1)]) (.cons p2 (.cons p31 (.cons p60413 .nil))) (by decide +kernel)
private theorem p11371662853 : Nat.Prime 11371662853 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 2), (3, 1), (11, 1), (23, 1), (3745607, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p23 (.cons p3745607 .nil))))) (by decide +kernel)
private theorem p457 : Nat.Prime 457 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p19 .nil))) (by decide +kernel)
private theorem p296137 : Nat.Prime 296137 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 4), (457, 1)]) (.cons p2 (.cons p3 (.cons p457 .nil))) (by decide +kernel)
private theorem p4738193 : Nat.Prime 4738193 :=
  certified_prime (a:=3) (f:=[(2, 4), (296137, 1)]) (.cons p2 (.cons p296137 .nil)) (by decide +kernel)
private theorem p379055441 : Nat.Prime 379055441 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (4738193, 1)]) (.cons p2 (.cons p5 (.cons p4738193 .nil))) (by decide +kernel)
private theorem p11371663231 : Nat.Prime 11371663231 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (379055441, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p379055441 .nil)))) (by decide +kernel)
private theorem row26658 : Covered 26658 26659 :=
  one (certified_pair (j:=26658) (d:=189) p11371662853 p11371663231 (by decide +kernel))
private theorem p1361 : Nat.Prime 1361 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p17 .nil))) (by decide +kernel)
private theorem p2089 : Nat.Prime 2089 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p5686258001 : Nat.Prime 5686258001 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 4), (5, 3), (1361, 1), (2089, 1)]) (.cons p2 (.cons p5 (.cons p1361 (.cons p2089 .nil)))) (by decide +kernel)
private theorem p11372516003 : Nat.Prime 11372516003 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5686258001, 1)]) (.cons p2 (.cons p5686258001 .nil)) (by decide +kernel)
private theorem p223 : Nat.Prime 223 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p37 .nil))) (by decide +kernel)
private theorem p1811 : Nat.Prime 1811 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (181, 1)]) (.cons p2 (.cons p5 (.cons p181 .nil))) (by decide +kernel)
private theorem p807707 : Nat.Prime 807707 :=
  certified_prime (a:=2) (f:=[(2, 1), (223, 1), (1811, 1)]) (.cons p2 (.cons p223 (.cons p1811 .nil))) (by decide +kernel)
private theorem p6461657 : Nat.Prime 6461657 :=
  certified_prime (a:=3) (f:=[(2, 3), (807707, 1)]) (.cons p2 (.cons p807707 .nil)) (by decide +kernel)
private theorem p11372516321 : Nat.Prime 11372516321 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (5, 1), (11, 1), (6461657, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p6461657 .nil)))) (by decide +kernel)
private theorem row26659 : Covered 26659 26660 :=
  one (certified_pair (j:=26659) (d:=159) p11372516003 p11372516321 (by decide +kernel))
private theorem p3299 : Nat.Prime 3299 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (97, 1)]) (.cons p2 (.cons p17 (.cons p97 .nil))) (by decide +kernel)
private theorem p39218513 : Nat.Prime 39218513 :=
  certified_prime (a:=3) (f:=[(2, 4), (743, 1), (3299, 1)]) (.cons p2 (.cons p743 (.cons p3299 .nil))) (by decide +kernel)
private theorem p11373368771 : Nat.Prime 11373368771 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (29, 1), (39218513, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p39218513 .nil)))) (by decide +kernel)
private theorem p571 : Nat.Prime 571 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p367 : Nat.Prime 367 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p61 .nil))) (by decide +kernel)
private theorem p38903 : Nat.Prime 38903 :=
  certified_prime (a:=5) (f:=[(2, 1), (53, 1), (367, 1)]) (.cons p2 (.cons p53 (.cons p367 .nil))) (by decide +kernel)
private theorem p11373369857 : Nat.Prime 11373369857 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 9), (571, 1), (38903, 1)]) (.cons p2 (.cons p571 (.cons p38903 .nil))) (by decide +kernel)
private theorem row26660 : Covered 26660 26661 :=
  one (certified_pair (j:=26660) (d:=543) p11373368771 p11373369857 (by decide +kernel))
private theorem p199 : Nat.Prime 199 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p548843 : Nat.Prime 548843 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (197, 1), (199, 1)]) (.cons p2 (.cons p7 (.cons p197 (.cons p199 .nil)))) (by decide +kernel)
private theorem p11374222333 : Nat.Prime 11374222333 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 2), (3, 1), (11, 1), (157, 1), (548843, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p157 (.cons p548843 .nil))))) (by decide +kernel)
private theorem p17681 : Nat.Prime 17681 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (13, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p17 .nil)))) (by decide +kernel)
private theorem p11374222663 : Nat.Prime 11374222663 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 4), (11, 1), (19, 2), (17681, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p19 (.cons p17681 .nil))))) (by decide +kernel)
private theorem row26661 : Covered 26661 26662 :=
  one (certified_pair (j:=26661) (d:=165) p11374222333 p11374222663 (by decide +kernel))
private theorem p347 : Nat.Prime 347 :=
  certified_prime (a:=2) (f:=[(2, 1), (173, 1)]) (.cons p2 (.cons p173 .nil)) (by decide +kernel)
private theorem p2083 : Nat.Prime 2083 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (347, 1)]) (.cons p2 (.cons p3 (.cons p347 .nil))) (by decide +kernel)
private theorem p11375075531 : Nat.Prime 11375075531 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (13, 1), (17, 1), (353, 1), (2083, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p17 (.cons p353 (.cons p2083 .nil))))))) (by decide +kernel)
private theorem p6521 : Nat.Prime 6521 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (163, 1)]) (.cons p2 (.cons p5 (.cons p163 .nil))) (by decide +kernel)
private theorem p36341 : Nat.Prime 36341 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (23, 1), (79, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p79 .nil)))) (by decide +kernel)
private theorem p218047 : Nat.Prime 218047 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (36341, 1)]) (.cons p2 (.cons p3 (.cons p36341 .nil))) (by decide +kernel)
private theorem p11375075897 : Nat.Prime 11375075897 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (6521, 1), (218047, 1)]) (.cons p2 (.cons p6521 (.cons p218047 .nil))) (by decide +kernel)
private theorem row26662 : Covered 26662 26663 :=
  one (certified_pair (j:=26662) (d:=183) p11375075531 p11375075897 (by decide +kernel))
private theorem p7043 : Nat.Prime 7043 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (503, 1)]) (.cons p2 (.cons p7 (.cons p503 .nil))) (by decide +kernel)
private theorem p14087 : Nat.Prime 14087 :=
  certified_prime (a:=5) (f:=[(2, 1), (7043, 1)]) (.cons p2 (.cons p7043 .nil)) (by decide +kernel)
private theorem p11375928677 : Nat.Prime 11375928677 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (151, 1), (191, 1), (14087, 1)]) (.cons p2 (.cons p7 (.cons p151 (.cons p191 (.cons p14087 .nil))))) (by decide +kernel)
private theorem p2473 : Nat.Prime 2473 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p103 .nil))) (by decide +kernel)
private theorem p39569 : Nat.Prime 39569 :=
  certified_prime (a:=3) (f:=[(2, 4), (2473, 1)]) (.cons p2 (.cons p2473 .nil)) (by decide +kernel)
private theorem p517087693 : Nat.Prime 517087693 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 3), (11, 2), (39569, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p39569 .nil)))) (by decide +kernel)
private theorem p11375929247 : Nat.Prime 11375929247 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (11, 1), (517087693, 1)]) (.cons p2 (.cons p11 (.cons p517087693 .nil))) (by decide +kernel)
private theorem row26663 : Covered 26663 26664 :=
  one (certified_pair (j:=26663) (d:=285) p11375928677 p11375929247 (by decide +kernel))
private theorem p1283 : Nat.Prime 1283 :=
  certified_prime (a:=2) (f:=[(2, 1), (641, 1)]) (.cons p2 (.cons p641 .nil)) (by decide +kernel)
private theorem p92377 : Nat.Prime 92377 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (1283, 1)]) (.cons p2 (.cons p3 (.cons p1283 .nil))) (by decide +kernel)
private theorem p11376781813 : Nat.Prime 11376781813 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 2), (3, 2), (11, 1), (311, 1), (92377, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p311 (.cons p92377 .nil))))) (by decide +kernel)
private theorem p119291 : Nat.Prime 119291 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (79, 1), (151, 1)]) (.cons p2 (.cons p5 (.cons p79 (.cons p151 .nil)))) (by decide +kernel)
private theorem p11376782671 : Nat.Prime 11376782671 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (17, 2), (119291, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p17 (.cons p119291 .nil)))))) (by decide +kernel)
private theorem row26664 : Covered 26664 26665 :=
  one (certified_pair (j:=26664) (d:=429) p11376781813 p11376782671 (by decide +kernel))
private theorem p13463 : Nat.Prime 13463 :=
  certified_prime (a:=5) (f:=[(2, 1), (53, 1), (127, 1)]) (.cons p2 (.cons p53 (.cons p127 .nil))) (by decide +kernel)
private theorem p109400339 : Nat.Prime 109400339 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (239, 1), (13463, 1)]) (.cons p2 (.cons p17 (.cons p239 (.cons p13463 .nil)))) (by decide +kernel)
private theorem p11377635257 : Nat.Prime 11377635257 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (13, 1), (109400339, 1)]) (.cons p2 (.cons p13 (.cons p109400339 .nil))) (by decide +kernel)
private theorem p7993 : Nat.Prime 7993 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (37, 1)]) (.cons p2 (.cons p3 (.cons p37 .nil))) (by decide +kernel)
private theorem p11377635851 : Nat.Prime 11377635851 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (5, 2), (7, 3), (83, 1), (7993, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p83 (.cons p7993 .nil))))) (by decide +kernel)
private theorem row26665 : Covered 26665 26666 :=
  one (certified_pair (j:=26665) (d:=297) p11377635257 p11377635851 (by decide +kernel))
private theorem p1667 : Nat.Prime 1667 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (17, 1)]) (.cons p2 (.cons p7 (.cons p17 .nil))) (by decide +kernel)
private theorem p11378488577 : Nat.Prime 11378488577 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 8), (7, 1), (13, 1), (293, 1), (1667, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p293 (.cons p1667 .nil))))) (by decide +kernel)
private theorem p2729 : Nat.Prime 2729 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (31, 1)]) (.cons p2 (.cons p11 (.cons p31 .nil))) (by decide +kernel)
private theorem p88894447 : Nat.Prime 88894447 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (61, 1), (89, 1), (2729, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p89 (.cons p2729 .nil))))) (by decide +kernel)
private theorem p5689244609 : Nat.Prime 5689244609 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 6), (88894447, 1)]) (.cons p2 (.cons p88894447 .nil)) (by decide +kernel)
private theorem p11378489219 : Nat.Prime 11378489219 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5689244609, 1)]) (.cons p2 (.cons p5689244609 .nil)) (by decide +kernel)
private theorem row26666 : Covered 26666 26667 :=
  one (certified_pair (j:=26666) (d:=321) p11378488577 p11378489219 (by decide +kernel))
private theorem p1033 : Nat.Prime 1033 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p43 .nil))) (by decide +kernel)
private theorem p3221 : Nat.Prime 3221 :=
  certified_prime (a:=10) (f:=[(2, 2), (5, 1), (7, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p23 .nil)))) (by decide +kernel)
private theorem p11379342061 : Nat.Prime 11379342061 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (19, 1), (1033, 1), (3221, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p1033 (.cons p3221 .nil)))))) (by decide +kernel)
private theorem p281 : Nat.Prime 281 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (7, 1)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p563 : Nat.Prime 563 :=
  certified_prime (a:=2) (f:=[(2, 1), (281, 1)]) (.cons p2 (.cons p281 .nil)) (by decide +kernel)
private theorem p148633 : Nat.Prime 148633 :=
  certified_prime (a:=15) (f:=[(2, 3), (3, 1), (11, 1), (563, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p563 .nil)))) (by decide +kernel)
private theorem p1896557081 : Nat.Prime 1896557081 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (11, 1), (29, 1), (148633, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p29 (.cons p148633 .nil))))) (by decide +kernel)
private theorem p11379342487 : Nat.Prime 11379342487 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (1896557081, 1)]) (.cons p2 (.cons p3 (.cons p1896557081 .nil))) (by decide +kernel)
private theorem row26667 : Covered 26667 26668 :=
  one (certified_pair (j:=26667) (d:=213) p11379342061 p11379342487 (by decide +kernel))
private theorem p519881 : Nat.Prime 519881 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (41, 1), (317, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p317 .nil)))) (by decide +kernel)
private theorem p11380195091 : Nat.Prime 11380195091 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (199, 1), (519881, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p199 (.cons p519881 .nil))))) (by decide +kernel)
private theorem p17389 : Nat.Prime 17389 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (7, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 .nil)))) (by decide +kernel)
private theorem p401 : Nat.Prime 401 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 2)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p40903 : Nat.Prime 40903 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (401, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p401 .nil)))) (by decide +kernel)
private theorem p11380196273 : Nat.Prime 11380196273 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (17389, 1), (40903, 1)]) (.cons p2 (.cons p17389 (.cons p40903 .nil))) (by decide +kernel)
private theorem row26668 : Covered 26668 26669 :=
  one (certified_pair (j:=26668) (d:=591) p11380195091 p11380196273 (by decide +kernel))
private theorem p43773263 : Nat.Prime 43773263 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (47, 1), (113, 1), (317, 1)]) (.cons p2 (.cons p13 (.cons p47 (.cons p113 (.cons p317 .nil))))) (by decide +kernel)
private theorem p11381048381 : Nat.Prime 11381048381 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (13, 1), (43773263, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p43773263 .nil)))) (by decide +kernel)
private theorem p15101 : Nat.Prime 15101 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (151, 1)]) (.cons p2 (.cons p5 (.cons p151 .nil))) (by decide +kernel)
private theorem p11381049863 : Nat.Prime 11381049863 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 1), (13, 1), (41, 1), (101, 1), (15101, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p41 (.cons p101 (.cons p15101 .nil)))))) (by decide +kernel)
private theorem row26669 : Covered 26669 26670 :=
  one (certified_pair (j:=26669) (d:=741) p11381048381 p11381049863 (by decide +kernel))
private theorem p863 : Nat.Prime 863 :=
  certified_prime (a:=5) (f:=[(2, 1), (431, 1)]) (.cons p2 (.cons p431 .nil)) (by decide +kernel)
private theorem p53507 : Nat.Prime 53507 :=
  certified_prime (a:=2) (f:=[(2, 1), (31, 1), (863, 1)]) (.cons p2 (.cons p31 (.cons p863 .nil))) (by decide +kernel)
private theorem p11381902027 : Nat.Prime 11381902027 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (11, 2), (293, 1), (53507, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p293 (.cons p53507 .nil))))) (by decide +kernel)
private theorem p2713 : Nat.Prime 2713 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p113 .nil))) (by decide +kernel)
private theorem p34961 : Nat.Prime 34961 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (19, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p23 .nil)))) (by decide +kernel)
private theorem p11381903161 : Nat.Prime 11381903161 :=
  certified_prime_with_fuel (fuel:=34) (a:=14) (f:=[(2, 3), (3, 1), (5, 1), (2713, 1), (34961, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2713 (.cons p34961 .nil))))) (by decide +kernel)
private theorem row26670 : Covered 26670 26671 :=
  one (certified_pair (j:=26670) (d:=567) p11381902027 p11381903161 (by decide +kernel))
private theorem p2833 : Nat.Prime 2833 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p59 .nil))) (by decide +kernel)
private theorem p11382756029 : Nat.Prime 11382756029 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (17, 1), (23, 1), (367, 1), (2833, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p23 (.cons p367 (.cons p2833 .nil)))))) (by decide +kernel)
private theorem p5521 : Nat.Prime 5521 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (5, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 .nil)))) (by decide +kernel)
private theorem p247451221 : Nat.Prime 247451221 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 3), (5, 1), (83, 1), (5521, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p83 (.cons p5521 .nil))))) (by decide +kernel)
private theorem p11382756167 : Nat.Prime 11382756167 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 1), (23, 1), (247451221, 1)]) (.cons p2 (.cons p23 (.cons p247451221 .nil))) (by decide +kernel)
private theorem row26671 : Covered 26671 26672 :=
  one (certified_pair (j:=26671) (d:=69) p11382756029 p11382756167 (by decide +kernel))
private theorem p149 : Nat.Prime 149 :=
  certified_prime (a:=2) (f:=[(2, 2), (37, 1)]) (.cons p2 (.cons p37 .nil)) (by decide +kernel)
private theorem p355737799 : Nat.Prime 355737799 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (13, 1), (19, 1), (149, 1), (179, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 (.cons p149 (.cons p179 .nil)))))) (by decide +kernel)
private theorem p1422951197 : Nat.Prime 1422951197 :=
  certified_prime (a:=2) (f:=[(2, 2), (355737799, 1)]) (.cons p2 (.cons p355737799 .nil)) (by decide +kernel)
private theorem p11383609577 : Nat.Prime 11383609577 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (1422951197, 1)]) (.cons p2 (.cons p1422951197 .nil)) (by decide +kernel)
private theorem p463 : Nat.Prime 463 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p8537 : Nat.Prime 8537 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (97, 1)]) (.cons p2 (.cons p11 (.cons p97 .nil))) (by decide +kernel)
private theorem p409777 : Nat.Prime 409777 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (8537, 1)]) (.cons p2 (.cons p3 (.cons p8537 .nil))) (by decide +kernel)
private theorem p2458663 : Nat.Prime 2458663 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (409777, 1)]) (.cons p2 (.cons p3 (.cons p409777 .nil))) (by decide +kernel)
private theorem p11383609691 : Nat.Prime 11383609691 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (463, 1), (2458663, 1)]) (.cons p2 (.cons p5 (.cons p463 (.cons p2458663 .nil)))) (by decide +kernel)
private theorem row26672 : Covered 26672 26673 :=
  one (certified_pair (j:=26672) (d:=57) p11383609577 p11383609691 (by decide +kernel))
private theorem p1217 : Nat.Prime 1217 :=
  certified_prime (a:=3) (f:=[(2, 6), (19, 1)]) (.cons p2 (.cons p19 .nil)) (by decide +kernel)
private theorem p4731697 : Nat.Prime 4731697 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 5), (1217, 1)]) (.cons p2 (.cons p3 (.cons p1217 .nil))) (by decide +kernel)
private theorem p11384462983 : Nat.Prime 11384462983 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (401, 1), (4731697, 1)]) (.cons p2 (.cons p3 (.cons p401 (.cons p4731697 .nil)))) (by decide +kernel)
private theorem p593 : Nat.Prime 593 :=
  certified_prime (a:=3) (f:=[(2, 4), (37, 1)]) (.cons p2 (.cons p37 .nil)) (by decide +kernel)
private theorem p5749729 : Nat.Prime 5749729 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (101, 1), (593, 1)]) (.cons p2 (.cons p3 (.cons p101 (.cons p593 .nil)))) (by decide +kernel)
private theorem p11384463421 : Nat.Prime 11384463421 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 2), (3, 2), (5, 1), (11, 1), (5749729, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p5749729 .nil))))) (by decide +kernel)
private theorem row26673 : Covered 26673 26674 :=
  one (certified_pair (j:=26673) (d:=219) p11384462983 p11384463421 (by decide +kernel))
private theorem p757 : Nat.Prime 757 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p373 : Nat.Prime 373 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p22381 : Nat.Prime 22381 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (373, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p373 .nil)))) (by decide +kernel)
private theorem p940003 : Nat.Prime 940003 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (22381, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p22381 .nil)))) (by decide +kernel)
private theorem p11385316337 : Nat.Prime 11385316337 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (757, 1), (940003, 1)]) (.cons p2 (.cons p757 (.cons p940003 .nil))) (by decide +kernel)
private theorem p24223 : Nat.Prime 24223 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (367, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p367 .nil)))) (by decide +kernel)
private theorem p96893 : Nat.Prime 96893 :=
  certified_prime (a:=2) (f:=[(2, 2), (24223, 1)]) (.cons p2 (.cons p24223 .nil)) (by decide +kernel)
private theorem p5232223 : Nat.Prime 5232223 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (96893, 1)]) (.cons p2 (.cons p3 (.cons p96893 .nil))) (by decide +kernel)
private theorem p711582329 : Nat.Prime 711582329 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (5232223, 1)]) (.cons p2 (.cons p17 (.cons p5232223 .nil))) (by decide +kernel)
private theorem p5692658633 : Nat.Prime 5692658633 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (711582329, 1)]) (.cons p2 (.cons p711582329 .nil)) (by decide +kernel)
private theorem p11385317267 : Nat.Prime 11385317267 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5692658633, 1)]) (.cons p2 (.cons p5692658633 .nil)) (by decide +kernel)
private theorem row26674 : Covered 26674 26675 :=
  one (certified_pair (j:=26674) (d:=465) p11385316337 p11385317267 (by decide +kernel))
private theorem p20113 : Nat.Prime 20113 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 1), (419, 1)]) (.cons p2 (.cons p3 (.cons p419 .nil))) (by decide +kernel)
private theorem p56611 : Nat.Prime 56611 :=
  certified_prime (a:=26) (f:=[(2, 1), (3, 2), (5, 1), (17, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p37 .nil))))) (by decide +kernel)
private theorem p11386170431 : Nat.Prime 11386170431 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (5, 1), (20113, 1), (56611, 1)]) (.cons p2 (.cons p5 (.cons p20113 (.cons p56611 .nil)))) (by decide +kernel)
private theorem p53353 : Nat.Prime 53353 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 3), (13, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 .nil)))) (by decide +kernel)
private theorem p11386170437 : Nat.Prime 11386170437 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (53353, 2)]) (.cons p2 (.cons p53353 .nil)) (by decide +kernel)
private theorem row26675 : Covered 26675 26676 :=
  one (certified_pair (j:=26675) (d:=3) p11386170431 p11386170437 (by decide +kernel))
private theorem p12637 : Nat.Prime 12637 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 5), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p11387023783 : Nat.Prime 11387023783 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (3, 1), (179, 1), (839, 1), (12637, 1)]) (.cons p2 (.cons p3 (.cons p179 (.cons p839 (.cons p12637 .nil))))) (by decide +kernel)
private theorem p1039 : Nat.Prime 1039 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (173, 1)]) (.cons p2 (.cons p3 (.cons p173 .nil))) (by decide +kernel)
private theorem p9133 : Nat.Prime 9133 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (761, 1)]) (.cons p2 (.cons p3 (.cons p761 .nil))) (by decide +kernel)
private theorem p948918701 : Nat.Prime 948918701 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (1039, 1), (9133, 1)]) (.cons p2 (.cons p5 (.cons p1039 (.cons p9133 .nil)))) (by decide +kernel)
private theorem p11387024413 : Nat.Prime 11387024413 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (948918701, 1)]) (.cons p2 (.cons p3 (.cons p948918701 .nil))) (by decide +kernel)
private theorem row26676 : Covered 26676 26677 :=
  one (certified_pair (j:=26676) (d:=315) p11387023783 p11387024413 (by decide +kernel))
private theorem p883 : Nat.Prime 883 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 2)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p4067099 : Nat.Prime 4067099 :=
  certified_prime (a:=6) (f:=[(2, 1), (7, 2), (47, 1), (883, 1)]) (.cons p2 (.cons p7 (.cons p47 (.cons p883 .nil)))) (by decide +kernel)
private theorem p203354951 : Nat.Prime 203354951 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (4067099, 1)]) (.cons p2 (.cons p5 (.cons p4067099 .nil))) (by decide +kernel)
private theorem p11387877257 : Nat.Prime 11387877257 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (7, 1), (203354951, 1)]) (.cons p2 (.cons p7 (.cons p203354951 .nil))) (by decide +kernel)
private theorem p283 : Nat.Prime 283 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p1699 : Nat.Prime 1699 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (283, 1)]) (.cons p2 (.cons p3 (.cons p283 .nil))) (by decide +kernel)
private theorem p455333 : Nat.Prime 455333 :=
  certified_prime (a:=2) (f:=[(2, 2), (67, 1), (1699, 1)]) (.cons p2 (.cons p67 (.cons p1699 .nil))) (by decide +kernel)
private theorem p11387878331 : Nat.Prime 11387878331 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (5, 1), (41, 1), (61, 1), (455333, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p61 (.cons p455333 .nil))))) (by decide +kernel)
private theorem row26677 : Covered 26677 26678 :=
  one (certified_pair (j:=26677) (d:=537) p11387877257 p11387878331 (by decide +kernel))
private theorem p3851 : Nat.Prime 3851 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (7, 1), (11, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p7703 : Nat.Prime 7703 :=
  certified_prime (a:=5) (f:=[(2, 1), (3851, 1)]) (.cons p2 (.cons p3851 .nil)) (by decide +kernel)
private theorem p18481 : Nat.Prime 18481 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 1), (5, 1), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 .nil))))) (by decide +kernel)
private theorem p11388731441 : Nat.Prime 11388731441 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (5, 1), (7703, 1), (18481, 1)]) (.cons p2 (.cons p5 (.cons p7703 (.cons p18481 .nil)))) (by decide +kernel)
private theorem p953 : Nat.Prime 953 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (17, 1)]) (.cons p2 (.cons p7 (.cons p17 .nil))) (by decide +kernel)
private theorem p28471829 : Nat.Prime 28471829 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (11, 1), (97, 1), (953, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p97 (.cons p953 .nil))))) (by decide +kernel)
private theorem p5694365801 : Nat.Prime 5694365801 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 2), (28471829, 1)]) (.cons p2 (.cons p5 (.cons p28471829 .nil))) (by decide +kernel)
private theorem p11388731603 : Nat.Prime 11388731603 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5694365801, 1)]) (.cons p2 (.cons p5694365801 .nil)) (by decide +kernel)
private theorem row26678 : Covered 26678 26679 :=
  one (certified_pair (j:=26678) (d:=81) p11388731441 p11388731603 (by decide +kernel))
private theorem p1559 : Nat.Prime 1559 :=
  certified_prime (a:=19) (f:=[(2, 1), (19, 1), (41, 1)]) (.cons p2 (.cons p19 (.cons p41 .nil))) (by decide +kernel)
private theorem p59243 : Nat.Prime 59243 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (1559, 1)]) (.cons p2 (.cons p19 (.cons p1559 .nil))) (by decide +kernel)
private theorem p11389585237 : Nat.Prime 11389585237 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 2), (3, 1), (37, 1), (433, 1), (59243, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p433 (.cons p59243 .nil))))) (by decide +kernel)
private theorem p2749 : Nat.Prime 2749 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (229, 1)]) (.cons p2 (.cons p3 (.cons p229 .nil))) (by decide +kernel)
private theorem p4289 : Nat.Prime 4289 :=
  certified_prime (a:=3) (f:=[(2, 6), (67, 1)]) (.cons p2 (.cons p67 .nil)) (by decide +kernel)
private theorem p11389585327 : Nat.Prime 11389585327 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (23, 1), (2749, 1), (4289, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 (.cons p2749 (.cons p4289 .nil)))))) (by decide +kernel)
private theorem row26679 : Covered 26679 26680 :=
  one (certified_pair (j:=26679) (d:=45) p11389585237 p11389585327 (by decide +kernel))
private theorem p1129 : Nat.Prime 1129 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p4517 : Nat.Prime 4517 :=
  certified_prime (a:=2) (f:=[(2, 2), (1129, 1)]) (.cons p2 (.cons p1129 .nil)) (by decide +kernel)
private theorem p1201523 : Nat.Prime 1201523 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (19, 1), (4517, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p4517 .nil)))) (by decide +kernel)
private theorem p14418277 : Nat.Prime 14418277 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1201523, 1)]) (.cons p2 (.cons p3 (.cons p1201523 .nil))) (by decide +kernel)
private theorem p11390438831 : Nat.Prime 11390438831 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (79, 1), (14418277, 1)]) (.cons p2 (.cons p5 (.cons p79 (.cons p14418277 .nil)))) (by decide +kernel)
private theorem p2113 : Nat.Prime 2113 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p1831 : Nat.Prime 1831 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p61 .nil)))) (by decide +kernel)
private theorem p29297 : Nat.Prime 29297 :=
  certified_prime (a:=3) (f:=[(2, 4), (1831, 1)]) (.cons p2 (.cons p1831 .nil)) (by decide +kernel)
private theorem p123809123 : Nat.Prime 123809123 :=
  certified_prime (a:=2) (f:=[(2, 1), (2113, 1), (29297, 1)]) (.cons p2 (.cons p2113 (.cons p29297 .nil))) (by decide +kernel)
private theorem p11390439317 : Nat.Prime 11390439317 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 2), (23, 1), (123809123, 1)]) (.cons p2 (.cons p23 (.cons p123809123 .nil))) (by decide +kernel)
private theorem row26680 : Covered 26680 26681 :=
  one (certified_pair (j:=26680) (d:=243) p11390438831 p11390439317 (by decide +kernel))
private theorem p405211 : Nat.Prime 405211 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (1039, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p1039 .nil))))) (by decide +kernel)
private theorem p11345909 : Nat.Prime 11345909 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (405211, 1)]) (.cons p2 (.cons p7 (.cons p405211 .nil))) (by decide +kernel)
private theorem p11391292637 : Nat.Prime 11391292637 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (251, 1), (11345909, 1)]) (.cons p2 (.cons p251 (.cons p11345909 .nil))) (by decide +kernel)
private theorem p4099 : Nat.Prime 4099 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (683, 1)]) (.cons p2 (.cons p3 (.cons p683 .nil))) (by decide +kernel)
private theorem p397 : Nat.Prime 397 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p99251 : Nat.Prime 99251 :=
  certified_prime (a:=10) (f:=[(2, 1), (5, 3), (397, 1)]) (.cons p2 (.cons p5 (.cons p397 .nil))) (by decide +kernel)
private theorem p198503 : Nat.Prime 198503 :=
  certified_prime (a:=5) (f:=[(2, 1), (99251, 1)]) (.cons p2 (.cons p99251 .nil)) (by decide +kernel)
private theorem p11391293159 : Nat.Prime 11391293159 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (7, 1), (4099, 1), (198503, 1)]) (.cons p2 (.cons p7 (.cons p4099 (.cons p198503 .nil)))) (by decide +kernel)
private theorem row26681 : Covered 26681 26682 :=
  one (certified_pair (j:=26681) (d:=261) p11391292637 p11391293159 (by decide +kernel))
private theorem p3331037 : Nat.Prime 3331037 :=
  certified_prime (a:=2) (f:=[(2, 2), (37, 1), (71, 1), (317, 1)]) (.cons p2 (.cons p37 (.cons p71 (.cons p317 .nil)))) (by decide +kernel)
private theorem p11392146541 : Nat.Prime 11392146541 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (19, 1), (3331037, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p3331037 .nil))))) (by decide +kernel)
private theorem p1153 : Nat.Prime 1153 :=
  certified_prime (a:=5) (f:=[(2, 7), (3, 2)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p419693 : Nat.Prime 419693 :=
  certified_prime (a:=5) (f:=[(2, 2), (7, 1), (13, 1), (1153, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p1153 .nil)))) (by decide +kernel)
private theorem p65472109 : Nat.Prime 65472109 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (419693, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p419693 .nil)))) (by decide +kernel)
private theorem p11392146967 : Nat.Prime 11392146967 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (29, 1), (65472109, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p65472109 .nil)))) (by decide +kernel)
private theorem row26682 : Covered 26682 26683 :=
  one (certified_pair (j:=26682) (d:=213) p11392146541 p11392146967 (by decide +kernel))
private theorem p5514521 : Nat.Prime 5514521 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (11, 1), (83, 1), (151, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p83 (.cons p151 .nil))))) (by decide +kernel)
private theorem p11393000387 : Nat.Prime 11393000387 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (1033, 1), (5514521, 1)]) (.cons p2 (.cons p1033 (.cons p5514521 .nil))) (by decide +kernel)
private theorem p1633171 : Nat.Prime 1633171 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 1), (5, 1), (7, 2), (11, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p101 .nil)))))) (by decide +kernel)
private theorem p11393000897 : Nat.Prime 11393000897 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 6), (109, 1), (1633171, 1)]) (.cons p2 (.cons p109 (.cons p1633171 .nil))) (by decide +kernel)
private theorem row26683 : Covered 26683 26684 :=
  one (certified_pair (j:=26683) (d:=255) p11393000387 p11393000897 (by decide +kernel))
private theorem p3461 : Nat.Prime 3461 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (173, 1)]) (.cons p2 (.cons p5 (.cons p173 .nil))) (by decide +kernel)
private theorem p329207 : Nat.Prime 329207 :=
  certified_prime (a:=5) (f:=[(2, 1), (241, 1), (683, 1)]) (.cons p2 (.cons p241 (.cons p683 .nil))) (by decide +kernel)
private theorem p11393854271 : Nat.Prime 11393854271 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 1), (5, 1), (3461, 1), (329207, 1)]) (.cons p2 (.cons p5 (.cons p3461 (.cons p329207 .nil)))) (by decide +kernel)
private theorem p1697 : Nat.Prime 1697 :=
  certified_prime (a:=3) (f:=[(2, 5), (53, 1)]) (.cons p2 (.cons p53 .nil)) (by decide +kernel)
private theorem p98737 : Nat.Prime 98737 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (11, 2), (17, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 .nil)))) (by decide +kernel)
private theorem p11393854853 : Nat.Prime 11393854853 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (17, 1), (1697, 1), (98737, 1)]) (.cons p2 (.cons p17 (.cons p1697 (.cons p98737 .nil)))) (by decide +kernel)
private theorem row26684 : Covered 26684 26685 :=
  one (certified_pair (j:=26684) (d:=291) p11393854271 p11393854853 (by decide +kernel))
private theorem p379823617 : Nat.Prime 379823617 :=
  certified_prime (a:=5) (f:=[(2, 9), (3, 2), (139, 1), (593, 1)]) (.cons p2 (.cons p3 (.cons p139 (.cons p593 .nil)))) (by decide +kernel)
private theorem p11394708511 : Nat.Prime 11394708511 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (379823617, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p379823617 .nil)))) (by decide +kernel)
private theorem p17791 : Nat.Prime 17791 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (593, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p593 .nil)))) (by decide +kernel)
private theorem p11394708517 : Nat.Prime 11394708517 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 2), (17791, 2)]) (.cons p2 (.cons p3 (.cons p17791 .nil))) (by decide +kernel)
private theorem row26685 : Covered 26685 26686 :=
  one (certified_pair (j:=26685) (d:=3) p11394708511 p11394708517 (by decide +kernel))
private theorem p11161 : Nat.Prime 11161 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (5, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 .nil)))) (by decide +kernel)
private theorem p3995639 : Nat.Prime 3995639 :=
  certified_prime (a:=7) (f:=[(2, 1), (179, 1), (11161, 1)]) (.cons p2 (.cons p179 (.cons p11161 .nil))) (by decide +kernel)
private theorem p11395562429 : Nat.Prime 11395562429 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (23, 1), (31, 1), (3995639, 1)]) (.cons p2 (.cons p23 (.cons p31 (.cons p3995639 .nil)))) (by decide +kernel)
private theorem p3547 : Nat.Prime 3547 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (197, 1)]) (.cons p2 (.cons p3 (.cons p197 .nil))) (by decide +kernel)
private theorem p5270843 : Nat.Prime 5270843 :=
  certified_prime (a:=2) (f:=[(2, 1), (743, 1), (3547, 1)]) (.cons p2 (.cons p743 (.cons p3547 .nil))) (by decide +kernel)
private theorem p11395562567 : Nat.Prime 11395562567 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (23, 1), (47, 1), (5270843, 1)]) (.cons p2 (.cons p23 (.cons p47 (.cons p5270843 .nil)))) (by decide +kernel)
private theorem row26686 : Covered 26686 26687 :=
  one (certified_pair (j:=26686) (d:=69) p11395562429 p11395562567 (by decide +kernel))
private theorem p773 : Nat.Prime 773 :=
  certified_prime (a:=2) (f:=[(2, 2), (193, 1)]) (.cons p2 (.cons p193 .nil)) (by decide +kernel)
private theorem p11396416301 : Nat.Prime 11396416301 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 2), (379, 1), (389, 1), (773, 1)]) (.cons p2 (.cons p5 (.cons p379 (.cons p389 (.cons p773 .nil))))) (by decide +kernel)
private theorem p1213 : Nat.Prime 1213 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p101 .nil))) (by decide +kernel)
private theorem p45953293 : Nat.Prime 45953293 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (11, 1), (41, 1), (1213, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p41 (.cons p1213 .nil)))))) (by decide +kernel)
private theorem p183813173 : Nat.Prime 183813173 :=
  certified_prime (a:=2) (f:=[(2, 2), (45953293, 1)]) (.cons p2 (.cons p45953293 .nil)) (by decide +kernel)
private theorem p11396416727 : Nat.Prime 11396416727 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (31, 1), (183813173, 1)]) (.cons p2 (.cons p31 (.cons p183813173 .nil))) (by decide +kernel)
private theorem row26687 : Covered 26687 26688 :=
  one (certified_pair (j:=26687) (d:=213) p11396416301 p11396416727 (by decide +kernel))
private theorem p547 : Nat.Prime 547 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p11397270121 : Nat.Prime 11397270121 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (401, 1), (433, 1), (547, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p401 (.cons p433 (.cons p547 .nil)))))) (by decide +kernel)
private theorem p199889 : Nat.Prime 199889 :=
  certified_prime (a:=6) (f:=[(2, 4), (13, 1), (31, 2)]) (.cons p2 (.cons p13 (.cons p31 .nil))) (by decide +kernel)
private theorem p11397271003 : Nat.Prime 11397271003 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (17, 1), (43, 1), (199889, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 (.cons p43 (.cons p199889 .nil)))))) (by decide +kernel)
private theorem row26688 : Covered 26688 26689 :=
  one (certified_pair (j:=26688) (d:=441) p11397270121 p11397271003 (by decide +kernel))
private theorem p947 : Nat.Prime 947 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (43, 1)]) (.cons p2 (.cons p11 (.cons p43 .nil))) (by decide +kernel)
private theorem p558731 : Nat.Prime 558731 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (59, 1), (947, 1)]) (.cons p2 (.cons p5 (.cons p59 (.cons p947 .nil)))) (by decide +kernel)
private theorem p1117463 : Nat.Prime 1117463 :=
  certified_prime (a:=5) (f:=[(2, 1), (558731, 1)]) (.cons p2 (.cons p558731 .nil)) (by decide +kernel)
private theorem p6704779 : Nat.Prime 6704779 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1117463, 1)]) (.cons p2 (.cons p3 (.cons p1117463 .nil))) (by decide +kernel)
private theorem p67047791 : Nat.Prime 67047791 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (6704779, 1)]) (.cons p2 (.cons p5 (.cons p6704779 .nil))) (by decide +kernel)
private theorem p11398124471 : Nat.Prime 11398124471 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 1), (5, 1), (17, 1), (67047791, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p67047791 .nil)))) (by decide +kernel)
private theorem p61333 : Nat.Prime 61333 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (19, 1), (269, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p269 .nil)))) (by decide +kernel)
private theorem p123892661 : Nat.Prime 123892661 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (101, 1), (61333, 1)]) (.cons p2 (.cons p5 (.cons p101 (.cons p61333 .nil)))) (by decide +kernel)
private theorem p11398124813 : Nat.Prime 11398124813 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (23, 1), (123892661, 1)]) (.cons p2 (.cons p23 (.cons p123892661 .nil))) (by decide +kernel)
private theorem row26689 : Covered 26689 26690 :=
  one (certified_pair (j:=26689) (d:=171) p11398124471 p11398124813 (by decide +kernel))
private theorem p1249 : Nat.Prime 1249 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p134213 : Nat.Prime 134213 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (29, 1), (89, 1)]) (.cons p2 (.cons p13 (.cons p29 (.cons p89 .nil)))) (by decide +kernel)
private theorem p11398978517 : Nat.Prime 11398978517 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (17, 1), (1249, 1), (134213, 1)]) (.cons p2 (.cons p17 (.cons p1249 (.cons p134213 .nil)))) (by decide +kernel)
private theorem p443 : Nat.Prime 443 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (17, 1)]) (.cons p2 (.cons p13 (.cons p17 .nil))) (by decide +kernel)
private theorem p887 : Nat.Prime 887 :=
  certified_prime (a:=5) (f:=[(2, 1), (443, 1)]) (.cons p2 (.cons p443 .nil)) (by decide +kernel)
private theorem p7649 : Nat.Prime 7649 :=
  certified_prime (a:=3) (f:=[(2, 5), (239, 1)]) (.cons p2 (.cons p239 .nil)) (by decide +kernel)
private theorem p15299 : Nat.Prime 15299 :=
  certified_prime (a:=2) (f:=[(2, 1), (7649, 1)]) (.cons p2 (.cons p7649 .nil)) (by decide +kernel)
private theorem p162842557 : Nat.Prime 162842557 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (887, 1), (15299, 1)]) (.cons p2 (.cons p3 (.cons p887 (.cons p15299 .nil)))) (by decide +kernel)
private theorem p11398978991 : Nat.Prime 11398978991 :=
  certified_prime_with_fuel (fuel:=34) (a:=21) (f:=[(2, 1), (5, 1), (7, 1), (162842557, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p162842557 .nil)))) (by decide +kernel)
private theorem row26690 : Covered 26690 26691 :=
  one (certified_pair (j:=26690) (d:=237) p11398978517 p11398978991 (by decide +kernel))
private theorem p1571 : Nat.Prime 1571 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (157, 1)]) (.cons p2 (.cons p5 (.cons p157 .nil))) (by decide +kernel)
private theorem p3001 : Nat.Prime 3001 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 1), (5, 3)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p11399832679 : Nat.Prime 11399832679 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (31, 1), (1571, 1), (3001, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p31 (.cons p1571 (.cons p3001 .nil)))))) (by decide +kernel)
private theorem p3917 : Nat.Prime 3917 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (89, 1)]) (.cons p2 (.cons p11 (.cons p89 .nil))) (by decide +kernel)
private theorem p2887 : Nat.Prime 2887 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (13, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p37 .nil)))) (by decide +kernel)
private theorem p11549 : Nat.Prime 11549 :=
  certified_prime (a:=2) (f:=[(2, 2), (2887, 1)]) (.cons p2 (.cons p2887 .nil)) (by decide +kernel)
private theorem p11399833117 : Nat.Prime 11399833117 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 2), (7, 1), (3917, 1), (11549, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p3917 (.cons p11549 .nil))))) (by decide +kernel)
private theorem row26691 : Covered 26691 26692 :=
  one (certified_pair (j:=26691) (d:=219) p11399832679 p11399833117 (by decide +kernel))
private theorem p4880431 : Nat.Prime 4880431 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (211, 1), (257, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p211 (.cons p257 .nil))))) (by decide +kernel)
private theorem p5700343409 : Nat.Prime 5700343409 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (73, 1), (4880431, 1)]) (.cons p2 (.cons p73 (.cons p4880431 .nil))) (by decide +kernel)
private theorem p11400686819 : Nat.Prime 11400686819 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5700343409, 1)]) (.cons p2 (.cons p5700343409 .nil)) (by decide +kernel)
private theorem p6967 : Nat.Prime 6967 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 4), (43, 1)]) (.cons p2 (.cons p3 (.cons p43 .nil))) (by decide +kernel)
private theorem p51137 : Nat.Prime 51137 :=
  certified_prime (a:=3) (f:=[(2, 6), (17, 1), (47, 1)]) (.cons p2 (.cons p17 (.cons p47 .nil))) (by decide +kernel)
private theorem p11400687329 : Nat.Prime 11400687329 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (6967, 1), (51137, 1)]) (.cons p2 (.cons p6967 (.cons p51137 .nil))) (by decide +kernel)
private theorem row26692 : Covered 26692 26693 :=
  one (certified_pair (j:=26692) (d:=255) p11400686819 p11400687329 (by decide +kernel))
private theorem p8521 : Nat.Prime 8521 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p71 .nil)))) (by decide +kernel)
private theorem p334513 : Nat.Prime 334513 :=
  certified_prime (a:=19) (f:=[(2, 4), (3, 2), (23, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p101 .nil)))) (by decide +kernel)
private theorem p11401541093 : Nat.Prime 11401541093 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (8521, 1), (334513, 1)]) (.cons p2 (.cons p8521 (.cons p334513 .nil))) (by decide +kernel)
private theorem p677 : Nat.Prime 677 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 2)]) (.cons p2 (.cons p13 .nil)) (by decide +kernel)
private theorem p320899 : Nat.Prime 320899 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (79, 1), (677, 1)]) (.cons p2 (.cons p3 (.cons p79 (.cons p677 .nil)))) (by decide +kernel)
private theorem p11401541471 : Nat.Prime 11401541471 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (5, 1), (11, 1), (17, 1), (19, 1), (320899, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p17 (.cons p19 (.cons p320899 .nil)))))) (by decide +kernel)
private theorem row26693 : Covered 26693 26694 :=
  one (certified_pair (j:=26693) (d:=189) p11401541093 p11401541471 (by decide +kernel))
private theorem p10753 : Nat.Prime 10753 :=
  certified_prime (a:=11) (f:=[(2, 9), (3, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p11402395177 : Nat.Prime 11402395177 :=
  certified_prime_with_fuel (fuel:=34) (a:=14) (f:=[(2, 3), (3, 1), (17, 1), (23, 1), (113, 1), (10753, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p23 (.cons p113 (.cons p10753 .nil)))))) (by decide +kernel)
private theorem p20089 : Nat.Prime 20089 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 4), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p11402395867 : Nat.Prime 11402395867 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 3), (23, 1), (457, 1), (20089, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p457 (.cons p20089 .nil))))) (by decide +kernel)
private theorem row26694 : Covered 26694 26695 :=
  one (certified_pair (j:=26694) (d:=345) p11402395177 p11402395867 (by decide +kernel))
private theorem p1423 : Nat.Prime 1423 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (79, 1)]) (.cons p2 (.cons p3 (.cons p79 .nil))) (by decide +kernel)
private theorem p5693 : Nat.Prime 5693 :=
  certified_prime (a:=2) (f:=[(2, 2), (1423, 1)]) (.cons p2 (.cons p1423 .nil)) (by decide +kernel)
private theorem p6907 : Nat.Prime 6907 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1151, 1)]) (.cons p2 (.cons p3 (.cons p1151 .nil))) (by decide +kernel)
private theorem p11403249791 : Nat.Prime 11403249791 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 1), (5, 1), (29, 1), (5693, 1), (6907, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p5693 (.cons p6907 .nil))))) (by decide +kernel)
private theorem p499 : Nat.Prime 499 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p83 .nil))) (by decide +kernel)
private theorem p11403249797 : Nat.Prime 11403249797 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 2), (107, 2), (499, 2)]) (.cons p2 (.cons p107 (.cons p499 .nil))) (by decide +kernel)
private theorem row26695 : Covered 26695 26696 :=
  one (certified_pair (j:=26695) (d:=3) p11403249791 p11403249797 (by decide +kernel))
private theorem p10223 : Nat.Prime 10223 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (269, 1)]) (.cons p2 (.cons p19 (.cons p269 .nil))) (by decide +kernel)
private theorem p271 : Nat.Prime 271 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p11383 : Nat.Prime 11383 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (271, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p271 .nil)))) (by decide +kernel)
private theorem p11404104083 : Nat.Prime 11404104083 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 2), (10223, 1), (11383, 1)]) (.cons p2 (.cons p7 (.cons p10223 (.cons p11383 .nil)))) (by decide +kernel)
private theorem p809 : Nat.Prime 809 :=
  certified_prime (a:=3) (f:=[(2, 3), (101, 1)]) (.cons p2 (.cons p101 .nil)) (by decide +kernel)
private theorem p1907 : Nat.Prime 1907 :=
  certified_prime (a:=2) (f:=[(2, 1), (953, 1)]) (.cons p2 (.cons p953 .nil)) (by decide +kernel)
private theorem p712756507 : Nat.Prime 712756507 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (809, 1), (1907, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p809 (.cons p1907 .nil)))))) (by decide +kernel)
private theorem p11404104113 : Nat.Prime 11404104113 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (712756507, 1)]) (.cons p2 (.cons p712756507 .nil)) (by decide +kernel)
private theorem row26696 : Covered 26696 26697 :=
  one (certified_pair (j:=26696) (d:=15) p11404104083 p11404104113 (by decide +kernel))
private theorem p1069 : Nat.Prime 1069 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p89 .nil))) (by decide +kernel)
private theorem p6131 : Nat.Prime 6131 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (613, 1)]) (.cons p2 (.cons p5 (.cons p613 .nil))) (by decide +kernel)
private theorem p12263 : Nat.Prime 12263 :=
  certified_prime (a:=5) (f:=[(2, 1), (6131, 1)]) (.cons p2 (.cons p6131 .nil)) (by decide +kernel)
private theorem p11404957891 : Nat.Prime 11404957891 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 1), (3, 1), (5, 1), (29, 1), (1069, 1), (12263, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p1069 (.cons p12263 .nil)))))) (by decide +kernel)
private theorem p1650023 : Nat.Prime 1650023 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (179, 1), (419, 1)]) (.cons p2 (.cons p11 (.cons p179 (.cons p419 .nil)))) (by decide +kernel)
private theorem p11404958977 : Nat.Prime 11404958977 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 8), (3, 3), (1650023, 1)]) (.cons p2 (.cons p3 (.cons p1650023 .nil))) (by decide +kernel)
private theorem row26697 : Covered 26697 26698 :=
  one (certified_pair (j:=26697) (d:=543) p11404957891 p11404958977 (by decide +kernel))
private theorem p23269 : Nat.Prime 23269 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (277, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p277 .nil)))) (by decide +kernel)
private theorem p85118003 : Nat.Prime 85118003 :=
  certified_prime (a:=2) (f:=[(2, 1), (31, 1), (59, 1), (23269, 1)]) (.cons p2 (.cons p31 (.cons p59 (.cons p23269 .nil)))) (by decide +kernel)
private theorem p11405812403 : Nat.Prime 11405812403 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (67, 1), (85118003, 1)]) (.cons p2 (.cons p67 (.cons p85118003 .nil))) (by decide +kernel)
private theorem p252341 : Nat.Prime 252341 :=
  certified_prime (a:=10) (f:=[(2, 2), (5, 1), (11, 1), (31, 1), (37, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p31 (.cons p37 .nil))))) (by decide +kernel)
private theorem p11405813201 : Nat.Prime 11405813201 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (5, 2), (113, 1), (252341, 1)]) (.cons p2 (.cons p5 (.cons p113 (.cons p252341 .nil)))) (by decide +kernel)
private theorem row26698 : Covered 26698 26699 :=
  one (certified_pair (j:=26698) (d:=399) p11405812403 p11405813201 (by decide +kernel))
private theorem p55009 : Nat.Prime 55009 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 2), (191, 1)]) (.cons p2 (.cons p3 (.cons p191 .nil))) (by decide +kernel)
private theorem p35645833 : Nat.Prime 35645833 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 4), (55009, 1)]) (.cons p2 (.cons p3 (.cons p55009 .nil))) (by decide +kernel)
private theorem p142583333 : Nat.Prime 142583333 :=
  certified_prime (a:=2) (f:=[(2, 2), (35645833, 1)]) (.cons p2 (.cons p35645833 .nil)) (by decide +kernel)
private theorem p11406666641 : Nat.Prime 11406666641 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (5, 1), (142583333, 1)]) (.cons p2 (.cons p5 (.cons p142583333 .nil))) (by decide +kernel)
private theorem p3023 : Nat.Prime 3023 :=
  certified_prime (a:=5) (f:=[(2, 1), (1511, 1)]) (.cons p2 (.cons p1511 .nil)) (by decide +kernel)
private theorem p11406667763 : Nat.Prime 11406667763 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 2), (139, 1), (277, 1), (3023, 1)]) (.cons p2 (.cons p7 (.cons p139 (.cons p277 (.cons p3023 .nil))))) (by decide +kernel)
private theorem row26699 : Covered 26699 26700 :=
  one (certified_pair (j:=26699) (d:=561) p11406666641 p11406667763 (by decide +kernel))
private theorem p2741 : Nat.Prime 2741 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (137, 1)]) (.cons p2 (.cons p5 (.cons p137 .nil))) (by decide +kernel)
private theorem p138727 : Nat.Prime 138727 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (7, 1), (367, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p367 .nil)))) (by decide +kernel)
private theorem p11407521211 : Nat.Prime 11407521211 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (2741, 1), (138727, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2741 (.cons p138727 .nil))))) (by decide +kernel)
private theorem p3877 : Nat.Prime 3877 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (17, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p19 .nil)))) (by decide +kernel)
private theorem p488503 : Nat.Prime 488503 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (3877, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p3877 .nil)))) (by decide +kernel)
private theorem p11407522057 : Nat.Prime 11407522057 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 3), (3, 1), (7, 1), (139, 1), (488503, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p139 (.cons p488503 .nil))))) (by decide +kernel)
private theorem row26700 : Covered 26700 26701 :=
  one (certified_pair (j:=26700) (d:=423) p11407521211 p11407522057 (by decide +kernel))
private theorem p971 : Nat.Prime 971 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (97, 1)]) (.cons p2 (.cons p5 (.cons p97 .nil))) (by decide +kernel)
private theorem p689411 : Nat.Prime 689411 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (71, 1), (971, 1)]) (.cons p2 (.cons p5 (.cons p71 (.cons p971 .nil)))) (by decide +kernel)
private theorem p4136467 : Nat.Prime 4136467 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (689411, 1)]) (.cons p2 (.cons p3 (.cons p689411 .nil))) (by decide +kernel)
private theorem p11408375987 : Nat.Prime 11408375987 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (197, 1), (4136467, 1)]) (.cons p2 (.cons p7 (.cons p197 (.cons p4136467 .nil)))) (by decide +kernel)
private theorem p1231 : Nat.Prime 1231 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 .nil)))) (by decide +kernel)
private theorem p1459 : Nat.Prime 1459 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 6)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p11408376209 : Nat.Prime 11408376209 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (397, 1), (1231, 1), (1459, 1)]) (.cons p2 (.cons p397 (.cons p1231 (.cons p1459 .nil)))) (by decide +kernel)
private theorem row26701 : Covered 26701 26702 :=
  one (certified_pair (j:=26701) (d:=111) p11408375987 p11408376209 (by decide +kernel))
private theorem p661 : Nat.Prime 661 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p158461531 : Nat.Prime 158461531 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (61, 1), (131, 1), (661, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p61 (.cons p131 (.cons p661 .nil)))))) (by decide +kernel)
private theorem p2852307559 : Nat.Prime 2852307559 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (158461531, 1)]) (.cons p2 (.cons p3 (.cons p158461531 .nil))) (by decide +kernel)
private theorem p11409230237 : Nat.Prime 11409230237 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (2852307559, 1)]) (.cons p2 (.cons p2852307559 .nil)) (by decide +kernel)
private theorem p18793 : Nat.Prime 18793 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 4), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p17552663 : Nat.Prime 17552663 :=
  certified_prime (a:=5) (f:=[(2, 1), (467, 1), (18793, 1)]) (.cons p2 (.cons p467 (.cons p18793 .nil))) (by decide +kernel)
private theorem p11409230951 : Nat.Prime 11409230951 :=
  certified_prime_with_fuel (fuel:=34) (a:=17) (f:=[(2, 1), (5, 2), (13, 1), (17552663, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p17552663 .nil)))) (by decide +kernel)
private theorem row26702 : Covered 26702 26703 :=
  one (certified_pair (j:=26702) (d:=357) p11409230237 p11409230951 (by decide +kernel))
private theorem p14406673 : Nat.Prime 14406673 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (7, 1), (53, 1), (809, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p53 (.cons p809 .nil))))) (by decide +kernel)
private theorem p11410085017 : Nat.Prime 11410085017 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (3, 2), (11, 1), (14406673, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p14406673 .nil)))) (by decide +kernel)
private theorem p4451 : Nat.Prime 4451 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (89, 1)]) (.cons p2 (.cons p5 (.cons p89 .nil))) (by decide +kernel)
private theorem p82681777 : Nat.Prime 82681777 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 3), (43, 1), (4451, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p4451 .nil)))) (by decide +kernel)
private theorem p11410085227 : Nat.Prime 11410085227 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (23, 1), (82681777, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p82681777 .nil)))) (by decide +kernel)
private theorem row26703 : Covered 26703 26704 :=
  one (certified_pair (j:=26703) (d:=105) p11410085017 p11410085227 (by decide +kernel))
private theorem p1931 : Nat.Prime 1931 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (193, 1)]) (.cons p2 (.cons p5 (.cons p193 .nil))) (by decide +kernel)
private theorem p12959 : Nat.Prime 12959 :=
  certified_prime (a:=7) (f:=[(2, 1), (11, 1), (19, 1), (31, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p31 .nil)))) (by decide +kernel)
private theorem p155509 : Nat.Prime 155509 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (12959, 1)]) (.cons p2 (.cons p3 (.cons p12959 .nil))) (by decide +kernel)
private theorem p11410939403 : Nat.Prime 11410939403 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (19, 1), (1931, 1), (155509, 1)]) (.cons p2 (.cons p19 (.cons p1931 (.cons p155509 .nil)))) (by decide +kernel)
private theorem p40753357 : Nat.Prime 40753357 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (109, 1), (4451, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p109 (.cons p4451 .nil))))) (by decide +kernel)
private theorem p11410939961 : Nat.Prime 11410939961 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 1), (7, 1), (40753357, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p40753357 .nil)))) (by decide +kernel)
private theorem row26704 : Covered 26704 26705 :=
  one (certified_pair (j:=26704) (d:=279) p11410939403 p11410939961 (by decide +kernel))
private theorem p10253 : Nat.Prime 10253 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (233, 1)]) (.cons p2 (.cons p11 (.cons p233 .nil))) (by decide +kernel)
private theorem p11411794061 : Nat.Prime 11411794061 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (19, 1), (29, 1), (101, 1), (10253, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p29 (.cons p101 (.cons p10253 .nil)))))) (by decide +kernel)
private theorem p4021 : Nat.Prime 4021 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p67 .nil)))) (by decide +kernel)
private theorem p3281137 : Nat.Prime 3281137 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (17, 1), (4021, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p4021 .nil)))) (by decide +kernel)
private theorem p11411794487 : Nat.Prime 11411794487 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (37, 1), (47, 1), (3281137, 1)]) (.cons p2 (.cons p37 (.cons p47 (.cons p3281137 .nil)))) (by decide +kernel)
private theorem row26705 : Covered 26705 26706 :=
  one (certified_pair (j:=26705) (d:=213) p11411794061 p11411794487 (by decide +kernel))
private theorem p11412648727 : Nat.Prime 11412648727 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (17, 2), (41, 1), (229, 1), (701, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p41 (.cons p229 (.cons p701 .nil)))))) (by decide +kernel)
private theorem p64373 : Nat.Prime 64373 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (11, 2), (19, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p19 .nil)))) (by decide +kernel)
private theorem p128747 : Nat.Prime 128747 :=
  certified_prime (a:=2) (f:=[(2, 1), (64373, 1)]) (.cons p2 (.cons p64373 .nil)) (by decide +kernel)
private theorem p11412649069 : Nat.Prime 11412649069 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 2), (3, 1), (83, 1), (89, 1), (128747, 1)]) (.cons p2 (.cons p3 (.cons p83 (.cons p89 (.cons p128747 .nil))))) (by decide +kernel)
private theorem row26706 : Covered 26706 26707 :=
  one (certified_pair (j:=26706) (d:=171) p11412648727 p11412649069 (by decide +kernel))
private theorem p719 : Nat.Prime 719 :=
  certified_prime (a:=11) (f:=[(2, 1), (359, 1)]) (.cons p2 (.cons p359 .nil)) (by decide +kernel)
private theorem p1439 : Nat.Prime 1439 :=
  certified_prime (a:=7) (f:=[(2, 1), (719, 1)]) (.cons p2 (.cons p719 .nil)) (by decide +kernel)
private theorem p349 : Nat.Prime 349 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p3491 : Nat.Prime 3491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (349, 1)]) (.cons p2 (.cons p5 (.cons p349 .nil))) (by decide +kernel)
private theorem p11413503329 : Nat.Prime 11413503329 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (71, 1), (1439, 1), (3491, 1)]) (.cons p2 (.cons p71 (.cons p1439 (.cons p3491 .nil)))) (by decide +kernel)
private theorem p2393 : Nat.Prime 2393 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (23, 1)]) (.cons p2 (.cons p13 (.cons p23 .nil))) (by decide +kernel)
private theorem p406811 : Nat.Prime 406811 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (17, 1), (2393, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p2393 .nil)))) (by decide +kernel)
private theorem p813623 : Nat.Prime 813623 :=
  certified_prime (a:=5) (f:=[(2, 1), (406811, 1)]) (.cons p2 (.cons p406811 .nil)) (by decide +kernel)
private theorem p34172167 : Nat.Prime 34172167 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (813623, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p813623 .nil)))) (by decide +kernel)
private theorem p11413503779 : Nat.Prime 11413503779 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (167, 1), (34172167, 1)]) (.cons p2 (.cons p167 (.cons p34172167 .nil))) (by decide +kernel)
private theorem row26707 : Covered 26707 26708 :=
  one (certified_pair (j:=26707) (d:=225) p11413503329 p11413503779 (by decide +kernel))
private theorem p26161 : Nat.Prime 26161 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 1), (5, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p109 .nil)))) (by decide +kernel)
private theorem p54539 : Nat.Prime 54539 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (37, 1), (67, 1)]) (.cons p2 (.cons p11 (.cons p37 (.cons p67 .nil)))) (by decide +kernel)
private theorem p11414358233 : Nat.Prime 11414358233 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (26161, 1), (54539, 1)]) (.cons p2 (.cons p26161 (.cons p54539 .nil))) (by decide +kernel)
private theorem p577 : Nat.Prime 577 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 2)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p1493 : Nat.Prime 1493 :=
  certified_prime (a:=2) (f:=[(2, 2), (373, 1)]) (.cons p2 (.cons p373 .nil)) (by decide +kernel)
private theorem p11414358251 : Nat.Prime 11414358251 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (5, 3), (53, 1), (577, 1), (1493, 1)]) (.cons p2 (.cons p5 (.cons p53 (.cons p577 (.cons p1493 .nil))))) (by decide +kernel)
private theorem row26708 : Covered 26708 26709 :=
  one (certified_pair (j:=26708) (d:=9) p11414358233 p11414358251 (by decide +kernel))
private theorem p853 : Nat.Prime 853 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p71 .nil))) (by decide +kernel)
private theorem p446081 : Nat.Prime 446081 :=
  certified_prime (a:=3) (f:=[(2, 7), (5, 1), (17, 1), (41, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p41 .nil)))) (by decide +kernel)
private theorem p11415212791 : Nat.Prime 11415212791 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (853, 1), (446081, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p853 (.cons p446081 .nil))))) (by decide +kernel)
private theorem p1279 : Nat.Prime 1279 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (71, 1)]) (.cons p2 (.cons p3 (.cons p71 .nil))) (by decide +kernel)
private theorem p1103 : Nat.Prime 1103 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (29, 1)]) (.cons p2 (.cons p19 (.cons p29 .nil))) (by decide +kernel)
private theorem p2207 : Nat.Prime 2207 :=
  certified_prime (a:=5) (f:=[(2, 1), (1103, 1)]) (.cons p2 (.cons p1103 .nil)) (by decide +kernel)
private theorem p11415213133 : Nat.Prime 11415213133 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 2), (3, 1), (337, 1), (1279, 1), (2207, 1)]) (.cons p2 (.cons p3 (.cons p337 (.cons p1279 (.cons p2207 .nil))))) (by decide +kernel)
private theorem row26709 : Covered 26709 26710 :=
  one (certified_pair (j:=26709) (d:=171) p11415212791 p11415213133 (by decide +kernel))
private theorem p5683 : Nat.Prime 5683 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (947, 1)]) (.cons p2 (.cons p3 (.cons p947 .nil))) (by decide +kernel)
private theorem p200881 : Nat.Prime 200881 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 4), (5, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 .nil)))) (by decide +kernel)
private theorem p11416067231 : Nat.Prime 11416067231 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (5683, 1), (200881, 1)]) (.cons p2 (.cons p5 (.cons p5683 (.cons p200881 .nil)))) (by decide +kernel)
private theorem p161071 : Nat.Prime 161071 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (13, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 (.cons p59 .nil)))))) (by decide +kernel)
private theorem p11416068197 : Nat.Prime 11416068197 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (13, 1), (29, 1), (47, 1), (161071, 1)]) (.cons p2 (.cons p13 (.cons p29 (.cons p47 (.cons p161071 .nil))))) (by decide +kernel)
private theorem row26710 : Covered 26710 26711 :=
  one (certified_pair (j:=26710) (d:=483) p11416067231 p11416068197 (by decide +kernel))
private theorem p15551 : Nat.Prime 15551 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (311, 1)]) (.cons p2 (.cons p5 (.cons p311 .nil))) (by decide +kernel)
private theorem p248193961 : Nat.Prime 248193961 :=
  certified_prime (a:=59) (f:=[(2, 3), (3, 1), (5, 1), (7, 1), (19, 1), (15551, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p19 (.cons p15551 .nil)))))) (by decide +kernel)
private theorem p11416922207 : Nat.Prime 11416922207 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (23, 1), (248193961, 1)]) (.cons p2 (.cons p23 (.cons p248193961 .nil))) (by decide +kernel)
private theorem p2549 : Nat.Prime 2549 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (13, 1)]) (.cons p2 (.cons p7 (.cons p13 .nil))) (by decide +kernel)
private theorem p1101169 : Nat.Prime 1101169 :=
  certified_prime (a:=14) (f:=[(2, 4), (3, 3), (2549, 1)]) (.cons p2 (.cons p3 (.cons p2549 .nil))) (by decide +kernel)
private theorem p4404677 : Nat.Prime 4404677 :=
  certified_prime (a:=2) (f:=[(2, 2), (1101169, 1)]) (.cons p2 (.cons p1101169 .nil)) (by decide +kernel)
private theorem p2854230697 : Nat.Prime 2854230697 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 4), (4404677, 1)]) (.cons p2 (.cons p3 (.cons p4404677 .nil))) (by decide +kernel)
private theorem p11416922789 : Nat.Prime 11416922789 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (2854230697, 1)]) (.cons p2 (.cons p2854230697 .nil)) (by decide +kernel)
private theorem row26711 : Covered 26711 26712 :=
  one (certified_pair (j:=26711) (d:=291) p11416922207 p11416922789 (by decide +kernel))
private theorem p11417777281 : Nat.Prime 11417777281 :=
  certified_prime_with_fuel (fuel:=34) (a:=17) (f:=[(2, 7), (3, 3), (5, 1), (7, 1), (13, 1), (53, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 (.cons p53 (.cons p137 .nil))))))) (by decide +kernel)
private theorem p68209 : Nat.Prime 68209 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 1), (7, 2), (29, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 .nil)))) (by decide +kernel)
private theorem p11417777347 : Nat.Prime 11417777347 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (23, 1), (1213, 1), (68209, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p1213 (.cons p68209 .nil))))) (by decide +kernel)
private theorem row26712 : Covered 26712 26713 :=
  one (certified_pair (j:=26712) (d:=33) p11417777281 p11417777347 (by decide +kernel))
private theorem p4933 : Nat.Prime 4933 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (137, 1)]) (.cons p2 (.cons p3 (.cons p137 .nil))) (by decide +kernel)
private theorem p144671 : Nat.Prime 144671 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (17, 1), (23, 1), (37, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p23 (.cons p37 .nil))))) (by decide +kernel)
private theorem p289343 : Nat.Prime 289343 :=
  certified_prime (a:=5) (f:=[(2, 1), (144671, 1)]) (.cons p2 (.cons p144671 .nil)) (by decide +kernel)
private theorem p11418632153 : Nat.Prime 11418632153 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (4933, 1), (289343, 1)]) (.cons p2 (.cons p4933 (.cons p289343 .nil))) (by decide +kernel)
private theorem p997 : Nat.Prime 997 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p83 .nil))) (by decide +kernel)
private theorem p3989 : Nat.Prime 3989 :=
  certified_prime (a:=2) (f:=[(2, 2), (997, 1)]) (.cons p2 (.cons p997 .nil)) (by decide +kernel)
private theorem p11418632171 : Nat.Prime 11418632171 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (5, 1), (11, 1), (53, 1), (491, 1), (3989, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p53 (.cons p491 (.cons p3989 .nil)))))) (by decide +kernel)
private theorem row26713 : Covered 26713 26714 :=
  one (certified_pair (j:=26713) (d:=9) p11418632153 p11418632171 (by decide +kernel))
private theorem p219605513 : Nat.Prime 219605513 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (41, 1), (101, 1), (947, 1)]) (.cons p2 (.cons p7 (.cons p41 (.cons p101 (.cons p947 .nil))))) (by decide +kernel)
private theorem p439211027 : Nat.Prime 439211027 :=
  certified_prime (a:=2) (f:=[(2, 1), (219605513, 1)]) (.cons p2 (.cons p219605513 .nil)) (by decide +kernel)
private theorem p11419486703 : Nat.Prime 11419486703 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (13, 1), (439211027, 1)]) (.cons p2 (.cons p13 (.cons p439211027 .nil))) (by decide +kernel)
private theorem p1973 : Nat.Prime 1973 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (29, 1)]) (.cons p2 (.cons p17 (.cons p29 .nil))) (by decide +kernel)
private theorem p2953 : Nat.Prime 2953 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 2), (41, 1)]) (.cons p2 (.cons p3 (.cons p41 .nil))) (by decide +kernel)
private theorem p81567767 : Nat.Prime 81567767 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (1973, 1), (2953, 1)]) (.cons p2 (.cons p7 (.cons p1973 (.cons p2953 .nil)))) (by decide +kernel)
private theorem p11419487381 : Nat.Prime 11419487381 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 2), (5, 1), (7, 1), (81567767, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p81567767 .nil)))) (by decide +kernel)
private theorem row26714 : Covered 26714 26715 :=
  one (certified_pair (j:=26714) (d:=339) p11419486703 p11419487381 (by decide +kernel))
private theorem p16381 : Nat.Prime 16381 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 .nil))))) (by decide +kernel)
private theorem p11420341771 : Nat.Prime 11420341771 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (17, 1), (1367, 1), (16381, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p1367 (.cons p16381 .nil)))))) (by decide +kernel)
private theorem p1237 : Nat.Prime 1237 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p103 .nil))) (by decide +kernel)
private theorem p526963 : Nat.Prime 526963 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (71, 1), (1237, 1)]) (.cons p2 (.cons p3 (.cons p71 (.cons p1237 .nil)))) (by decide +kernel)
private theorem p11420342137 : Nat.Prime 11420342137 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (3, 2), (7, 1), (43, 1), (526963, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p43 (.cons p526963 .nil))))) (by decide +kernel)
private theorem row26715 : Covered 26715 26716 :=
  one (certified_pair (j:=26715) (d:=183) p11420341771 p11420342137 (by decide +kernel))
private theorem p6991 : Nat.Prime 6991 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (233, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p233 .nil)))) (by decide +kernel)
private theorem p184212851 : Nat.Prime 184212851 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (17, 1), (31, 1), (6991, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p31 (.cons p6991 .nil))))) (by decide +kernel)
private theorem p11421196763 : Nat.Prime 11421196763 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (31, 1), (184212851, 1)]) (.cons p2 (.cons p31 (.cons p184212851 .nil))) (by decide +kernel)
private theorem p6491 : Nat.Prime 6491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (59, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p59 .nil)))) (by decide +kernel)
private theorem p12983 : Nat.Prime 12983 :=
  certified_prime (a:=5) (f:=[(2, 1), (6491, 1)]) (.cons p2 (.cons p6491 .nil)) (by decide +kernel)
private theorem p11421197033 : Nat.Prime 11421197033 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (7, 1), (23, 1), (683, 1), (12983, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p683 (.cons p12983 .nil))))) (by decide +kernel)
private theorem row26716 : Covered 26716 26717 :=
  one (certified_pair (j:=26716) (d:=135) p11421196763 p11421197033 (by decide +kernel))
private theorem p141121 : Nat.Prime 141121 :=
  certified_prime (a:=11) (f:=[(2, 6), (3, 2), (5, 1), (7, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p11422051499 : Nat.Prime 11422051499 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (11, 1), (13, 1), (283, 1), (141121, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p283 (.cons p141121 .nil))))) (by decide +kernel)
private theorem p2801 : Nat.Prime 2801 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 2), (7, 1)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p653 : Nat.Prime 653 :=
  certified_prime (a:=2) (f:=[(2, 2), (163, 1)]) (.cons p2 (.cons p163 .nil)) (by decide +kernel)
private theorem p1307 : Nat.Prime 1307 :=
  certified_prime (a:=2) (f:=[(2, 1), (653, 1)]) (.cons p2 (.cons p653 .nil)) (by decide +kernel)
private theorem p509731 : Nat.Prime 509731 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (1307, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p1307 .nil))))) (by decide +kernel)
private theorem p11422052249 : Nat.Prime 11422052249 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (2801, 1), (509731, 1)]) (.cons p2 (.cons p2801 (.cons p509731 .nil))) (by decide +kernel)
private theorem row26717 : Covered 26717 26718 :=
  one (certified_pair (j:=26717) (d:=375) p11422051499 p11422052249 (by decide +kernel))
private theorem p4201 : Nat.Prime 4201 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (5, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p11422905493 : Nat.Prime 11422905493 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (347, 1), (653, 1), (4201, 1)]) (.cons p2 (.cons p3 (.cons p347 (.cons p653 (.cons p4201 .nil))))) (by decide +kernel)
private theorem p709057 : Nat.Prime 709057 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 2), (1231, 1)]) (.cons p2 (.cons p3 (.cons p1231 .nil))) (by decide +kernel)
private theorem p11422908271 : Nat.Prime 11422908271 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (179, 1), (709057, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p179 (.cons p709057 .nil))))) (by decide +kernel)
private theorem row26718 : Covered 26718 26719 :=
  one (certified_pair (j:=26718) (d:=1389) p11422905493 p11422908271 (by decide +kernel))
private theorem p2671 : Nat.Prime 2671 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p89 .nil)))) (by decide +kernel)
private theorem p26711 : Nat.Prime 26711 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (2671, 1)]) (.cons p2 (.cons p5 (.cons p2671 .nil))) (by decide +kernel)
private theorem p10577557 : Nat.Prime 10577557 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (11, 1), (26711, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p26711 .nil)))) (by decide +kernel)
private theorem p190396027 : Nat.Prime 190396027 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (10577557, 1)]) (.cons p2 (.cons p3 (.cons p10577557 .nil))) (by decide +kernel)
private theorem p1142376163 : Nat.Prime 1142376163 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (190396027, 1)]) (.cons p2 (.cons p3 (.cons p190396027 .nil))) (by decide +kernel)
private theorem p11423761631 : Nat.Prime 11423761631 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (1142376163, 1)]) (.cons p2 (.cons p5 (.cons p1142376163 .nil))) (by decide +kernel)
private theorem p140659 : Nat.Prime 140659 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (17, 1), (197, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p197 .nil))))) (by decide +kernel)
private theorem p13221947 : Nat.Prime 13221947 :=
  certified_prime (a:=2) (f:=[(2, 1), (47, 1), (140659, 1)]) (.cons p2 (.cons p47 (.cons p140659 .nil))) (by decide +kernel)
private theorem p2855940553 : Nat.Prime 2855940553 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (13221947, 1)]) (.cons p2 (.cons p3 (.cons p13221947 .nil))) (by decide +kernel)
private theorem p11423762213 : Nat.Prime 11423762213 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (2855940553, 1)]) (.cons p2 (.cons p2855940553 .nil)) (by decide +kernel)
private theorem row26719 : Covered 26719 26720 :=
  one (certified_pair (j:=26719) (d:=291) p11423761631 p11423762213 (by decide +kernel))
private theorem p9221 : Nat.Prime 9221 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (461, 1)]) (.cons p2 (.cons p5 (.cons p461 .nil))) (by decide +kernel)
private theorem p47653 : Nat.Prime 47653 :=
  certified_prime (a:=13) (f:=[(2, 2), (3, 1), (11, 1), (19, 2)]) (.cons p2 (.cons p3 (.cons p11 (.cons p19 .nil)))) (by decide +kernel)
private theorem p11424616139 : Nat.Prime 11424616139 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (13, 1), (9221, 1), (47653, 1)]) (.cons p2 (.cons p13 (.cons p9221 (.cons p47653 .nil)))) (by decide +kernel)
private theorem p60917 : Nat.Prime 60917 :=
  certified_prime (a:=2) (f:=[(2, 2), (97, 1), (157, 1)]) (.cons p2 (.cons p97 (.cons p157 .nil))) (by decide +kernel)
private theorem p11424617849 : Nat.Prime 11424617849 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (7, 1), (17, 1), (197, 1), (60917, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p197 (.cons p60917 .nil))))) (by decide +kernel)
private theorem row26720 : Covered 26720 26721 :=
  one (certified_pair (j:=26720) (d:=855) p11424616139 p11424617849 (by decide +kernel))
private theorem p541 : Nat.Prime 541 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p7753 : Nat.Prime 7753 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (17, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p19 .nil)))) (by decide +kernel)
private theorem p11425472053 : Nat.Prime 11425472053 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 2), (3, 1), (227, 1), (541, 1), (7753, 1)]) (.cons p2 (.cons p3 (.cons p227 (.cons p541 (.cons p7753 .nil))))) (by decide +kernel)
private theorem p11425472143 : Nat.Prime 11425472143 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (29, 1), (61, 1), (103, 1), (1493, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 (.cons p61 (.cons p103 (.cons p1493 .nil))))))) (by decide +kernel)
private theorem row26721 : Covered 26721 26722 :=
  one (certified_pair (j:=26721) (d:=45) p11425472053 p11425472143 (by decide +kernel))
private theorem p827 : Nat.Prime 827 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (59, 1)]) (.cons p2 (.cons p7 (.cons p59 .nil))) (by decide +kernel)
private theorem p3109 : Nat.Prime 3109 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p37 .nil)))) (by decide +kernel)
private theorem p68399 : Nat.Prime 68399 :=
  certified_prime (a:=7) (f:=[(2, 1), (11, 1), (3109, 1)]) (.cons p2 (.cons p11 (.cons p3109 .nil))) (by decide +kernel)
private theorem p11426326547 : Nat.Prime 11426326547 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (101, 1), (827, 1), (68399, 1)]) (.cons p2 (.cons p101 (.cons p827 (.cons p68399 .nil)))) (by decide +kernel)
private theorem p313 : Nat.Prime 313 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p11426327921 : Nat.Prime 11426327921 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 4), (5, 1), (7, 1), (19, 1), (47, 1), (73, 1), (313, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p19 (.cons p47 (.cons p73 (.cons p313 .nil))))))) (by decide +kernel)
private theorem row26722 : Covered 26722 26723 :=
  one (certified_pair (j:=26722) (d:=687) p11426326547 p11426327921 (by decide +kernel))
private theorem p4027 : Nat.Prime 4027 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p61 .nil)))) (by decide +kernel)
private theorem p2053771 : Nat.Prime 2053771 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (17, 1), (4027, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p4027 .nil))))) (by decide +kernel)
private theorem p5713590923 : Nat.Prime 5713590923 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (13, 1), (107, 1), (2053771, 1)]) (.cons p2 (.cons p13 (.cons p107 (.cons p2053771 .nil)))) (by decide +kernel)
private theorem p11427181847 : Nat.Prime 11427181847 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (5713590923, 1)]) (.cons p2 (.cons p5713590923 .nil)) (by decide +kernel)
private theorem p543427 : Nat.Prime 543427 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (6967, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p6967 .nil)))) (by decide +kernel)
private theorem p11427182957 : Nat.Prime 11427182957 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (751, 1), (543427, 1)]) (.cons p2 (.cons p7 (.cons p751 (.cons p543427 .nil)))) (by decide +kernel)
private theorem row26723 : Covered 26723 26724 :=
  one (certified_pair (j:=26723) (d:=555) p11427181847 p11427182957 (by decide +kernel))
private theorem p691 : Nat.Prime 691 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 .nil)))) (by decide +kernel)
private theorem p6911 : Nat.Prime 6911 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (691, 1)]) (.cons p2 (.cons p5 (.cons p691 .nil))) (by decide +kernel)
private theorem p1465133 : Nat.Prime 1465133 :=
  certified_prime (a:=2) (f:=[(2, 2), (53, 1), (6911, 1)]) (.cons p2 (.cons p53 (.cons p6911 .nil))) (by decide +kernel)
private theorem p380934581 : Nat.Prime 380934581 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (13, 1), (1465133, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p1465133 .nil)))) (by decide +kernel)
private theorem p11428037431 : Nat.Prime 11428037431 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 1), (3, 1), (5, 1), (380934581, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p380934581 .nil)))) (by decide +kernel)
private theorem p331 : Nat.Prime 331 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p1931717 : Nat.Prime 1931717 :=
  certified_prime (a:=2) (f:=[(2, 2), (331, 1), (1459, 1)]) (.cons p2 (.cons p331 (.cons p1459 .nil))) (by decide +kernel)
private theorem p11428037773 : Nat.Prime 11428037773 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 2), (3, 1), (17, 1), (29, 1), (1931717, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p29 (.cons p1931717 .nil))))) (by decide +kernel)
private theorem row26724 : Covered 26724 26725 :=
  one (certified_pair (j:=26724) (d:=171) p11428037431 p11428037773 (by decide +kernel))
private theorem p18797521 : Nat.Prime 18797521 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (5, 1), (7, 1), (67, 1), (167, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p67 (.cons p167 .nil)))))) (by decide +kernel)
private theorem p300760337 : Nat.Prime 300760337 :=
  certified_prime (a:=3) (f:=[(2, 4), (18797521, 1)]) (.cons p2 (.cons p18797521 .nil)) (by decide +kernel)
private theorem p11428892807 : Nat.Prime 11428892807 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (19, 1), (300760337, 1)]) (.cons p2 (.cons p19 (.cons p300760337 .nil))) (by decide +kernel)
private theorem p1117 : Nat.Prime 1117 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p674669 : Nat.Prime 674669 :=
  certified_prime (a:=2) (f:=[(2, 2), (151, 1), (1117, 1)]) (.cons p2 (.cons p151 (.cons p1117 .nil))) (by decide +kernel)
private theorem p11428892861 : Nat.Prime 11428892861 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 2), (5, 1), (7, 1), (11, 2), (674669, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p674669 .nil))))) (by decide +kernel)
private theorem row26725 : Covered 26725 26726 :=
  one (certified_pair (j:=26725) (d:=27) p11428892807 p11428892861 (by decide +kernel))
private theorem p525409 : Nat.Prime 525409 :=
  certified_prime (a:=14) (f:=[(2, 5), (3, 1), (13, 1), (421, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p421 .nil)))) (by decide +kernel)
private theorem p11429747387 : Nat.Prime 11429747387 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (73, 1), (149, 1), (525409, 1)]) (.cons p2 (.cons p73 (.cons p149 (.cons p525409 .nil)))) (by decide +kernel)
private theorem p1549 : Nat.Prime 1549 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (43, 1)]) (.cons p2 (.cons p3 (.cons p43 .nil))) (by decide +kernel)
private theorem p1621 : Nat.Prime 1621 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 4), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p11429748809 : Nat.Prime 11429748809 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (569, 1), (1549, 1), (1621, 1)]) (.cons p2 (.cons p569 (.cons p1549 (.cons p1621 .nil)))) (by decide +kernel)
private theorem row26726 : Covered 26726 26727 :=
  one (certified_pair (j:=26726) (d:=711) p11429747387 p11429748809 (by decide +kernel))
private theorem p5449 : Nat.Prime 5449 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (227, 1)]) (.cons p2 (.cons p3 (.cons p227 .nil))) (by decide +kernel)
private theorem p185267 : Nat.Prime 185267 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (5449, 1)]) (.cons p2 (.cons p17 (.cons p5449 .nil))) (by decide +kernel)
private theorem p11430603367 : Nat.Prime 11430603367 :=
  certified_prime_with_fuel (fuel:=34) (a:=12) (f:=[(2, 1), (3, 1), (7, 1), (13, 1), (113, 1), (185267, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p113 (.cons p185267 .nil)))))) (by decide +kernel)
private theorem p17341 : Nat.Prime 17341 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (17, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p104047 : Nat.Prime 104047 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (17341, 1)]) (.cons p2 (.cons p3 (.cons p17341 .nil))) (by decide +kernel)
private theorem p11430603421 : Nat.Prime 11430603421 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (1831, 1), (104047, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1831 (.cons p104047 .nil))))) (by decide +kernel)
private theorem row26727 : Covered 26727 26728 :=
  one (certified_pair (j:=26727) (d:=27) p11430603367 p11430603421 (by decide +kernel))
private theorem p1321 : Nat.Prime 1321 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p4603 : Nat.Prime 4603 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p59 .nil)))) (by decide +kernel)
private theorem p5715729221 : Nat.Prime 5715729221 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (47, 1), (1321, 1), (4603, 1)]) (.cons p2 (.cons p5 (.cons p47 (.cons p1321 (.cons p4603 .nil))))) (by decide +kernel)
private theorem p11431458443 : Nat.Prime 11431458443 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5715729221, 1)]) (.cons p2 (.cons p5715729221 .nil)) (by decide +kernel)
private theorem p879343 : Nat.Prime 879343 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (37, 1), (233, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p37 (.cons p233 .nil))))) (by decide +kernel)
private theorem p11431459001 : Nat.Prime 11431459001 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 3), (13, 1), (879343, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p879343 .nil)))) (by decide +kernel)
private theorem row26728 : Covered 26728 26729 :=
  one (certified_pair (j:=26728) (d:=279) p11431458443 p11431459001 (by decide +kernel))
private theorem p1143231403 : Nat.Prime 1143231403 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (17, 2), (37, 1), (103, 1), (173, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p37 (.cons p103 (.cons p173 .nil)))))) (by decide +kernel)
private theorem p11432314031 : Nat.Prime 11432314031 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 1), (5, 1), (1143231403, 1)]) (.cons p2 (.cons p5 (.cons p1143231403 .nil))) (by decide +kernel)
private theorem p631 : Nat.Prime 631 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p1063 : Nat.Prime 1063 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (59, 1)]) (.cons p2 (.cons p3 (.cons p59 .nil))) (by decide +kernel)
private theorem p4261 : Nat.Prime 4261 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p71 .nil)))) (by decide +kernel)
private theorem p11432314133 : Nat.Prime 11432314133 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (631, 1), (1063, 1), (4261, 1)]) (.cons p2 (.cons p631 (.cons p1063 (.cons p4261 .nil)))) (by decide +kernel)
private theorem row26729 : Covered 26729 26730 :=
  one (certified_pair (j:=26729) (d:=51) p11432314031 p11432314133 (by decide +kernel))
private theorem p1297 : Nat.Prime 1297 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 4)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p5189 : Nat.Prime 5189 :=
  certified_prime (a:=2) (f:=[(2, 2), (1297, 1)]) (.cons p2 (.cons p1297 .nil)) (by decide +kernel)
private theorem p684949 : Nat.Prime 684949 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (5189, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p5189 .nil)))) (by decide +kernel)
private theorem p11433168709 : Nat.Prime 11433168709 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (107, 1), (684949, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p107 (.cons p684949 .nil))))) (by decide +kernel)
private theorem p14327281 : Nat.Prime 14327281 :=
  certified_prime (a:=14) (f:=[(2, 4), (3, 5), (5, 1), (11, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p67 .nil))))) (by decide +kernel)
private theorem p11433170239 : Nat.Prime 11433170239 :=
  certified_prime_with_fuel (fuel:=34) (a:=12) (f:=[(2, 1), (3, 1), (7, 1), (19, 1), (14327281, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p14327281 .nil))))) (by decide +kernel)
private theorem row26730 : Covered 26730 26731 :=
  one (certified_pair (j:=26730) (d:=765) p11433168709 p11433170239 (by decide +kernel))
private theorem p16334321 : Nat.Prime 16334321 :=
  certified_prime (a:=7) (f:=[(2, 4), (5, 1), (191, 1), (1069, 1)]) (.cons p2 (.cons p5 (.cons p191 (.cons p1069 .nil)))) (by decide +kernel)
private theorem p5717012351 : Nat.Prime 5717012351 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 2), (7, 1), (16334321, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p16334321 .nil)))) (by decide +kernel)
private theorem p11434024703 : Nat.Prime 11434024703 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (5717012351, 1)]) (.cons p2 (.cons p5717012351 .nil)) (by decide +kernel)
private theorem p4003 : Nat.Prime 4003 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p29 .nil)))) (by decide +kernel)
private theorem p8501 : Nat.Prime 8501 :=
  certified_prime (a:=7) (f:=[(2, 2), (5, 3), (17, 1)]) (.cons p2 (.cons p5 (.cons p17 .nil))) (by decide +kernel)
private theorem p102013 : Nat.Prime 102013 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (8501, 1)]) (.cons p2 (.cons p3 (.cons p8501 .nil))) (by decide +kernel)
private theorem p11434025093 : Nat.Prime 11434025093 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (4003, 1), (102013, 1)]) (.cons p2 (.cons p7 (.cons p4003 (.cons p102013 .nil)))) (by decide +kernel)
private theorem row26731 : Covered 26731 26732 :=
  one (certified_pair (j:=26731) (d:=195) p11434024703 p11434025093 (by decide +kernel))
private theorem p5235751 : Nat.Prime 5235751 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 3), (13, 1), (179, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p179 .nil))))) (by decide +kernel)
private theorem p2858720047 : Nat.Prime 2858720047 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (7, 1), (13, 1), (5235751, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p5235751 .nil))))) (by decide +kernel)
private theorem p11434880189 : Nat.Prime 11434880189 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (2858720047, 1)]) (.cons p2 (.cons p2858720047 .nil)) (by decide +kernel)
private theorem p4931 : Nat.Prime 4931 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (17, 1), (29, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p29 .nil)))) (by decide +kernel)
private theorem p1159489 : Nat.Prime 1159489 :=
  certified_prime (a:=19) (f:=[(2, 6), (3, 3), (11, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p61 .nil)))) (by decide +kernel)
private theorem p11434880519 : Nat.Prime 11434880519 :=
  certified_prime_with_fuel (fuel:=34) (a:=31) (f:=[(2, 1), (4931, 1), (1159489, 1)]) (.cons p2 (.cons p4931 (.cons p1159489 .nil))) (by decide +kernel)
private theorem row26732 : Covered 26732 26733 :=
  one (certified_pair (j:=26732) (d:=165) p11434880189 p11434880519 (by decide +kernel))
private theorem p574949 : Nat.Prime 574949 :=
  certified_prime (a:=3) (f:=[(2, 2), (11, 1), (73, 1), (179, 1)]) (.cons p2 (.cons p11 (.cons p73 (.cons p179 .nil)))) (by decide +kernel)
private theorem p11435735611 : Nat.Prime 11435735611 :=
  certified_prime_with_fuel (fuel:=34) (a:=12) (f:=[(2, 1), (3, 2), (5, 1), (13, 1), (17, 1), (574949, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p17 (.cons p574949 .nil)))))) (by decide +kernel)
private theorem p4463 : Nat.Prime 4463 :=
  certified_prime (a:=5) (f:=[(2, 1), (23, 1), (97, 1)]) (.cons p2 (.cons p23 (.cons p97 .nil))) (by decide +kernel)
private theorem p374893 : Nat.Prime 374893 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (4463, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p4463 .nil)))) (by decide +kernel)
private theorem p11435736073 : Nat.Prime 11435736073 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (3, 1), (31, 1), (41, 1), (374893, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p41 (.cons p374893 .nil))))) (by decide +kernel)
private theorem row26733 : Covered 26733 26734 :=
  one (certified_pair (j:=26733) (d:=231) p11435735611 p11435736073 (by decide +kernel))
private theorem p39821 : Nat.Prime 39821 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (181, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p181 .nil)))) (by decide +kernel)
private theorem p142957391 : Nat.Prime 142957391 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (359, 1), (39821, 1)]) (.cons p2 (.cons p5 (.cons p359 (.cons p39821 .nil)))) (by decide +kernel)
private theorem p11436591281 : Nat.Prime 11436591281 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (5, 1), (142957391, 1)]) (.cons p2 (.cons p5 (.cons p142957391 .nil))) (by decide +kernel)
private theorem p397297 : Nat.Prime 397297 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (31, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p89 .nil)))) (by decide +kernel)
private theorem p11436591443 : Nat.Prime 11436591443 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (37, 1), (389, 1), (397297, 1)]) (.cons p2 (.cons p37 (.cons p389 (.cons p397297 .nil)))) (by decide +kernel)
private theorem row26734 : Covered 26734 26735 :=
  one (certified_pair (j:=26734) (d:=81) p11436591281 p11436591443 (by decide +kernel))
private theorem p11437446341 : Nat.Prime 11437446341 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 2), (5, 1), (19, 1), (193, 1), (277, 1), (563, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p193 (.cons p277 (.cons p563 .nil)))))) (by decide +kernel)
private theorem p14970481 : Nat.Prime 14970481 :=
  certified_prime (a:=29) (f:=[(2, 4), (3, 1), (5, 1), (7, 2), (19, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p19 (.cons p67 .nil)))))) (by decide +kernel)
private theorem p5718723743 : Nat.Prime 5718723743 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (191, 1), (14970481, 1)]) (.cons p2 (.cons p191 (.cons p14970481 .nil))) (by decide +kernel)
private theorem p11437447487 : Nat.Prime 11437447487 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (5718723743, 1)]) (.cons p2 (.cons p5718723743 .nil)) (by decide +kernel)
private theorem row26735 : Covered 26735 26736 :=
  one (certified_pair (j:=26735) (d:=573) p11437446341 p11437447487 (by decide +kernel))
private theorem p25761941 : Nat.Prime 25761941 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (41, 1), (89, 1), (353, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p89 (.cons p353 .nil))))) (by decide +kernel)
private theorem p51523883 : Nat.Prime 51523883 :=
  certified_prime (a:=2) (f:=[(2, 1), (25761941, 1)]) (.cons p2 (.cons p25761941 .nil)) (by decide +kernel)
private theorem p11438302027 : Nat.Prime 11438302027 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (37, 1), (51523883, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p51523883 .nil)))) (by decide +kernel)
private theorem p1783 : Nat.Prime 1783 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 4), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p8825851 : Nat.Prime 8825851 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 2), (11, 1), (1783, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p1783 .nil))))) (by decide +kernel)
private theorem p158865319 : Nat.Prime 158865319 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (8825851, 1)]) (.cons p2 (.cons p3 (.cons p8825851 .nil))) (by decide +kernel)
private theorem p11438302969 : Nat.Prime 11438302969 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 3), (3, 2), (158865319, 1)]) (.cons p2 (.cons p3 (.cons p158865319 .nil))) (by decide +kernel)
private theorem row26736 : Covered 26736 26737 :=
  one (certified_pair (j:=26736) (d:=471) p11438302027 p11438302969 (by decide +kernel))
private theorem p487 : Nat.Prime 487 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 5)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p808421 : Nat.Prime 808421 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (83, 1), (487, 1)]) (.cons p2 (.cons p5 (.cons p83 (.cons p487 .nil)))) (by decide +kernel)
private theorem p11439157151 : Nat.Prime 11439157151 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 2), (283, 1), (808421, 1)]) (.cons p2 (.cons p5 (.cons p283 (.cons p808421 .nil)))) (by decide +kernel)
private theorem p1987 : Nat.Prime 1987 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (331, 1)]) (.cons p2 (.cons p3 (.cons p331 .nil))) (by decide +kernel)
private theorem p150515251 : Nat.Prime 150515251 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 3), (101, 1), (1987, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p101 (.cons p1987 .nil))))) (by decide +kernel)
private theorem p11439159077 : Nat.Prime 11439159077 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (19, 1), (150515251, 1)]) (.cons p2 (.cons p19 (.cons p150515251 .nil))) (by decide +kernel)
private theorem row26737 : Covered 26737 26738 :=
  one (certified_pair (j:=26737) (d:=963) p11439157151 p11439159077 (by decide +kernel))
private theorem p1597 : Nat.Prime 1597 :=
  certified_prime (a:=11) (f:=[(2, 2), (3, 1), (7, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 .nil)))) (by decide +kernel)
private theorem p11440013681 : Nat.Prime 11440013681 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (5, 1), (151, 1), (593, 1), (1597, 1)]) (.cons p2 (.cons p5 (.cons p151 (.cons p593 (.cons p1597 .nil))))) (by decide +kernel)
private theorem p762871 : Nat.Prime 762871 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 1), (5, 1), (59, 1), (431, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p59 (.cons p431 .nil))))) (by decide +kernel)
private theorem p35092067 : Nat.Prime 35092067 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (762871, 1)]) (.cons p2 (.cons p23 (.cons p762871 .nil))) (by decide +kernel)
private theorem p11440013843 : Nat.Prime 11440013843 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (163, 1), (35092067, 1)]) (.cons p2 (.cons p163 (.cons p35092067 .nil))) (by decide +kernel)
private theorem row26738 : Covered 26738 26739 :=
  one (certified_pair (j:=26738) (d:=81) p11440013681 p11440013843 (by decide +kernel))
private theorem p11440867681 : Nat.Prime 11440867681 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 5), (3, 6), (5, 1), (11, 1), (37, 1), (241, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p37 (.cons p241 .nil)))))) (by decide +kernel)
private theorem p937 : Nat.Prime 937 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p11831 : Nat.Prime 11831 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (13, 2)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p23663 : Nat.Prime 23663 :=
  certified_prime (a:=5) (f:=[(2, 1), (11831, 1)]) (.cons p2 (.cons p11831 .nil)) (by decide +kernel)
private theorem p1906811867 : Nat.Prime 1906811867 :=
  certified_prime (a:=2) (f:=[(2, 1), (43, 1), (937, 1), (23663, 1)]) (.cons p2 (.cons p43 (.cons p937 (.cons p23663 .nil)))) (by decide +kernel)
private theorem p11440871203 : Nat.Prime 11440871203 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (1906811867, 1)]) (.cons p2 (.cons p3 (.cons p1906811867 .nil))) (by decide +kernel)
private theorem row26739 : Covered 26739 26740 :=
  one (certified_pair (j:=26739) (d:=1761) p11440867681 p11440871203 (by decide +kernel))
private theorem p528877 : Nat.Prime 528877 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (59, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p83 .nil)))) (by decide +kernel)
private theorem p11441725019 : Nat.Prime 11441725019 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (29, 1), (373, 1), (528877, 1)]) (.cons p2 (.cons p29 (.cons p373 (.cons p528877 .nil)))) (by decide +kernel)
private theorem p821 : Nat.Prime 821 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (41, 1)]) (.cons p2 (.cons p5 (.cons p41 .nil))) (by decide +kernel)
private theorem p14639 : Nat.Prime 14639 :=
  certified_prime (a:=11) (f:=[(2, 1), (13, 1), (563, 1)]) (.cons p2 (.cons p13 (.cons p563 .nil))) (by decide +kernel)
private theorem p11441725289 : Nat.Prime 11441725289 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 3), (7, 1), (17, 1), (821, 1), (14639, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p821 (.cons p14639 .nil))))) (by decide +kernel)
private theorem row26740 : Covered 26740 26741 :=
  one (certified_pair (j:=26740) (d:=135) p11441725019 p11441725289 (by decide +kernel))
private theorem p13183 : Nat.Prime 13183 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 3)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p2411 : Nat.Prime 2411 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (241, 1)]) (.cons p2 (.cons p5 (.cons p241 .nil))) (by decide +kernel)
private theorem p43399 : Nat.Prime 43399 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 2), (2411, 1)]) (.cons p2 (.cons p3 (.cons p2411 .nil))) (by decide +kernel)
private theorem p5721290171 : Nat.Prime 5721290171 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (13183, 1), (43399, 1)]) (.cons p2 (.cons p5 (.cons p13183 (.cons p43399 .nil)))) (by decide +kernel)
private theorem p11442580343 : Nat.Prime 11442580343 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (5721290171, 1)]) (.cons p2 (.cons p5721290171 .nil)) (by decide +kernel)
private theorem p1181 : Nat.Prime 1181 :=
  certified_prime (a:=7) (f:=[(2, 2), (5, 1), (59, 1)]) (.cons p2 (.cons p5 (.cons p59 .nil))) (by decide +kernel)
private theorem p4787 : Nat.Prime 4787 :=
  certified_prime (a:=2) (f:=[(2, 1), (2393, 1)]) (.cons p2 (.cons p2393 .nil)) (by decide +kernel)
private theorem p2422223 : Nat.Prime 2422223 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (23, 1), (4787, 1)]) (.cons p2 (.cons p11 (.cons p23 (.cons p4787 .nil)))) (by decide +kernel)
private theorem p11442581453 : Nat.Prime 11442581453 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (1181, 1), (2422223, 1)]) (.cons p2 (.cons p1181 (.cons p2422223 .nil))) (by decide +kernel)
private theorem row26741 : Covered 26741 26742 :=
  one (certified_pair (j:=26741) (d:=555) p11442580343 p11442581453 (by decide +kernel))
private theorem p23581 : Nat.Prime 23581 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (5, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p131 .nil)))) (by decide +kernel)
private theorem p235811 : Nat.Prime 235811 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (23581, 1)]) (.cons p2 (.cons p5 (.cons p23581 .nil))) (by decide +kernel)
private theorem p635746457 : Nat.Prime 635746457 :=
  certified_prime (a:=3) (f:=[(2, 3), (337, 1), (235811, 1)]) (.cons p2 (.cons p337 (.cons p235811 .nil))) (by decide +kernel)
private theorem p11443436227 : Nat.Prime 11443436227 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 2), (635746457, 1)]) (.cons p2 (.cons p3 (.cons p635746457 .nil))) (by decide +kernel)
private theorem p24179 : Nat.Prime 24179 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (11, 1), (157, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p157 .nil)))) (by decide +kernel)
private theorem p11443437121 : Nat.Prime 11443437121 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 6), (3, 1), (5, 1), (17, 1), (29, 1), (24179, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p29 (.cons p24179 .nil)))))) (by decide +kernel)
private theorem row26742 : Covered 26742 26743 :=
  one (certified_pair (j:=26742) (d:=447) p11443436227 p11443437121 (by decide +kernel))
private theorem p1163 : Nat.Prime 1163 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (83, 1)]) (.cons p2 (.cons p7 (.cons p83 .nil))) (by decide +kernel)
private theorem p11444292161 : Nat.Prime 11444292161 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 6), (5, 1), (7, 1), (23, 1), (191, 1), (1163, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p23 (.cons p191 (.cons p1163 .nil)))))) (by decide +kernel)
private theorem p9013 : Nat.Prime 9013 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (751, 1)]) (.cons p2 (.cons p3 (.cons p751 .nil))) (by decide +kernel)
private theorem p11444292803 : Nat.Prime 11444292803 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (719, 1), (883, 1), (9013, 1)]) (.cons p2 (.cons p719 (.cons p883 (.cons p9013 .nil)))) (by decide +kernel)
private theorem row26743 : Covered 26743 26744 :=
  one (certified_pair (j:=26743) (d:=321) p11444292161 p11444292803 (by decide +kernel))
private theorem p694487 : Nat.Prime 694487 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (26711, 1)]) (.cons p2 (.cons p13 (.cons p26711 .nil))) (by decide +kernel)
private theorem p5555897 : Nat.Prime 5555897 :=
  certified_prime (a:=3) (f:=[(2, 3), (694487, 1)]) (.cons p2 (.cons p694487 .nil)) (by decide +kernel)
private theorem p11445147821 : Nat.Prime 11445147821 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (103, 1), (5555897, 1)]) (.cons p2 (.cons p5 (.cons p103 (.cons p5555897 .nil)))) (by decide +kernel)
private theorem p34847 : Nat.Prime 34847 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (19, 1), (131, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p131 .nil)))) (by decide +kernel)
private theorem p81751063 : Nat.Prime 81751063 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (17, 1), (23, 1), (34847, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p23 (.cons p34847 .nil))))) (by decide +kernel)
private theorem p5722574411 : Nat.Prime 5722574411 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (81751063, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p81751063 .nil)))) (by decide +kernel)
private theorem p11445148823 : Nat.Prime 11445148823 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (5722574411, 1)]) (.cons p2 (.cons p5722574411 .nil)) (by decide +kernel)
private theorem row26744 : Covered 26744 26745 :=
  one (certified_pair (j:=26744) (d:=501) p11445147821 p11445148823 (by decide +kernel))
private theorem p37405241 : Nat.Prime 37405241 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (163, 1), (5737, 1)]) (.cons p2 (.cons p5 (.cons p163 (.cons p5737 .nil)))) (by decide +kernel)
private theorem p11446003747 : Nat.Prime 11446003747 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (3, 2), (17, 1), (37405241, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p37405241 .nil)))) (by decide +kernel)
private theorem p19031 : Nat.Prime 19031 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (11, 1), (173, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p173 .nil)))) (by decide +kernel)
private theorem p11446004641 : Nat.Prime 11446004641 :=
  certified_prime_with_fuel (fuel:=34) (a:=37) (f:=[(2, 5), (3, 1), (5, 1), (7, 1), (179, 1), (19031, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p179 (.cons p19031 .nil)))))) (by decide +kernel)
private theorem row26745 : Covered 26745 26746 :=
  one (certified_pair (j:=26745) (d:=447) p11446003747 p11446004641 (by decide +kernel))
private theorem p161237 : Nat.Prime 161237 :=
  certified_prime (a:=2) (f:=[(2, 2), (173, 1), (233, 1)]) (.cons p2 (.cons p173 (.cons p233 .nil))) (by decide +kernel)
private theorem p11446859579 : Nat.Prime 11446859579 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (11, 1), (461, 1), (161237, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p461 (.cons p161237 .nil))))) (by decide +kernel)
private theorem p8923 : Nat.Prime 8923 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1487, 1)]) (.cons p2 (.cons p3 (.cons p1487 .nil))) (by decide +kernel)
private theorem p1481219 : Nat.Prime 1481219 :=
  certified_prime (a:=2) (f:=[(2, 1), (83, 1), (8923, 1)]) (.cons p2 (.cons p83 (.cons p8923 .nil))) (by decide +kernel)
private theorem p62211199 : Nat.Prime 62211199 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (1481219, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1481219 .nil)))) (by decide +kernel)
private theorem p11446860617 : Nat.Prime 11446860617 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (23, 1), (62211199, 1)]) (.cons p2 (.cons p23 (.cons p62211199 .nil))) (by decide +kernel)
private theorem row26746 : Covered 26746 26747 :=
  one (certified_pair (j:=26746) (d:=519) p11446859579 p11446860617 (by decide +kernel))
private theorem p9056737 : Nat.Prime 9056737 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 2), (13, 1), (41, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p41 (.cons p59 .nil))))) (by decide +kernel)
private theorem p11447715569 : Nat.Prime 11447715569 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (79, 1), (9056737, 1)]) (.cons p2 (.cons p79 (.cons p9056737 .nil))) (by decide +kernel)
private theorem p647 : Nat.Prime 647 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (19, 1)]) (.cons p2 (.cons p17 (.cons p19 .nil))) (by decide +kernel)
private theorem p81163 : Nat.Prime 81163 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 5), (167, 1)]) (.cons p2 (.cons p3 (.cons p167 .nil))) (by decide +kernel)
private theorem p11447716499 : Nat.Prime 11447716499 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (109, 1), (647, 1), (81163, 1)]) (.cons p2 (.cons p109 (.cons p647 (.cons p81163 .nil)))) (by decide +kernel)
private theorem row26747 : Covered 26747 26748 :=
  one (certified_pair (j:=26747) (d:=465) p11447715569 p11447716499 (by decide +kernel))
private theorem p1123 : Nat.Prime 1123 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 .nil)))) (by decide +kernel)
private theorem p51659 : Nat.Prime 51659 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (1123, 1)]) (.cons p2 (.cons p23 (.cons p1123 .nil))) (by decide +kernel)
private theorem p103319 : Nat.Prime 103319 :=
  certified_prime (a:=13) (f:=[(2, 1), (51659, 1)]) (.cons p2 (.cons p51659 .nil)) (by decide +kernel)
private theorem p11448571753 : Nat.Prime 11448571753 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (3, 6), (19, 1), (103319, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p103319 .nil)))) (by decide +kernel)
private theorem p54323 : Nat.Prime 54323 :=
  certified_prime (a:=2) (f:=[(2, 1), (157, 1), (173, 1)]) (.cons p2 (.cons p157 (.cons p173 .nil))) (by decide +kernel)
private theorem p11448572251 : Nat.Prime 11448572251 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (5, 3), (281, 1), (54323, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p281 (.cons p54323 .nil))))) (by decide +kernel)
private theorem row26748 : Covered 26748 26749 :=
  one (certified_pair (j:=26748) (d:=249) p11448571753 p11448572251 (by decide +kernel))
private theorem p769 : Nat.Prime 769 :=
  certified_prime (a:=11) (f:=[(2, 8), (3, 1)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p2417 : Nat.Prime 2417 :=
  certified_prime (a:=3) (f:=[(2, 4), (151, 1)]) (.cons p2 (.cons p151 .nil)) (by decide +kernel)
private theorem p26021423 : Nat.Prime 26021423 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (769, 1), (2417, 1)]) (.cons p2 (.cons p7 (.cons p769 (.cons p2417 .nil)))) (by decide +kernel)
private theorem p52042847 : Nat.Prime 52042847 :=
  certified_prime (a:=5) (f:=[(2, 1), (26021423, 1)]) (.cons p2 (.cons p26021423 .nil)) (by decide +kernel)
private theorem p5724713171 : Nat.Prime 5724713171 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (52042847, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p52042847 .nil)))) (by decide +kernel)
private theorem p11449426343 : Nat.Prime 11449426343 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (5724713171, 1)]) (.cons p2 (.cons p5724713171 .nil)) (by decide +kernel)
private theorem p3929 : Nat.Prime 3929 :=
  certified_prime (a:=3) (f:=[(2, 3), (491, 1)]) (.cons p2 (.cons p491 .nil)) (by decide +kernel)
private theorem p1225849 : Nat.Prime 1225849 :=
  certified_prime (a:=58) (f:=[(2, 3), (3, 1), (13, 1), (3929, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p3929 .nil)))) (by decide +kernel)
private theorem p11449429661 : Nat.Prime 11449429661 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (467, 1), (1225849, 1)]) (.cons p2 (.cons p5 (.cons p467 (.cons p1225849 .nil)))) (by decide +kernel)
private theorem row26749 : Covered 26749 26750 :=
  one (certified_pair (j:=26749) (d:=1659) p11449426343 p11449429661 (by decide +kernel))
private theorem p13339 : Nat.Prime 13339 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (13, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 .nil)))) (by decide +kernel)
private theorem p133391 : Nat.Prime 133391 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (13339, 1)]) (.cons p2 (.cons p5 (.cons p13339 .nil))) (by decide +kernel)
private theorem p38683391 : Nat.Prime 38683391 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (29, 1), (133391, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p133391 .nil)))) (by decide +kernel)
private theorem p11450283737 : Nat.Prime 11450283737 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (37, 1), (38683391, 1)]) (.cons p2 (.cons p37 (.cons p38683391 .nil))) (by decide +kernel)
private theorem p263 : Nat.Prime 263 :=
  certified_prime (a:=5) (f:=[(2, 1), (131, 1)]) (.cons p2 (.cons p131 .nil)) (by decide +kernel)
private theorem p15685321 : Nat.Prime 15685321 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 1), (7, 1), (71, 1), (263, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p71 (.cons p263 .nil)))))) (by decide +kernel)
private theorem p11450284331 : Nat.Prime 11450284331 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (73, 1), (15685321, 1)]) (.cons p2 (.cons p5 (.cons p73 (.cons p15685321 .nil)))) (by decide +kernel)
private theorem row26750 : Covered 26750 26751 :=
  one (certified_pair (j:=26750) (d:=297) p11450283737 p11450284331 (by decide +kernel))
private theorem p8443 : Nat.Prime 8443 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p67 .nil)))) (by decide +kernel)
private theorem p29820677 : Nat.Prime 29820677 :=
  certified_prime (a:=2) (f:=[(2, 2), (883, 1), (8443, 1)]) (.cons p2 (.cons p883 (.cons p8443 .nil))) (by decide +kernel)
private theorem p11451139969 : Nat.Prime 11451139969 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 7), (3, 1), (29820677, 1)]) (.cons p2 (.cons p3 (.cons p29820677 .nil))) (by decide +kernel)
private theorem p1583 : Nat.Prime 1583 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (113, 1)]) (.cons p2 (.cons p7 (.cons p113 .nil))) (by decide +kernel)
private theorem p11451140227 : Nat.Prime 11451140227 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 1), (3, 2), (23, 1), (101, 1), (173, 1), (1583, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p101 (.cons p173 (.cons p1583 .nil)))))) (by decide +kernel)
private theorem row26751 : Covered 26751 26752 :=
  one (certified_pair (j:=26751) (d:=129) p11451139969 p11451140227 (by decide +kernel))
private theorem p4697291 : Nat.Prime 4697291 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (13, 1), (23, 1), (1571, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p23 (.cons p1571 .nil))))) (by decide +kernel)
private theorem p11451995459 : Nat.Prime 11451995459 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (23, 1), (53, 1), (4697291, 1)]) (.cons p2 (.cons p23 (.cons p53 (.cons p4697291 .nil)))) (by decide +kernel)
private theorem p4231 : Nat.Prime 4231 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p47 .nil)))) (by decide +kernel)
private theorem p11451996929 : Nat.Prime 11451996929 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 8), (97, 1), (109, 1), (4231, 1)]) (.cons p2 (.cons p97 (.cons p109 (.cons p4231 .nil)))) (by decide +kernel)
private theorem row26752 : Covered 26752 26753 :=
  one (certified_pair (j:=26752) (d:=735) p11451995459 p11451996929 (by decide +kernel))
private theorem p521 : Nat.Prime 521 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p55793 : Nat.Prime 55793 :=
  certified_prime (a:=3) (f:=[(2, 4), (11, 1), (317, 1)]) (.cons p2 (.cons p11 (.cons p317 .nil))) (by decide +kernel)
private theorem p11452852283 : Nat.Prime 11452852283 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (197, 1), (521, 1), (55793, 1)]) (.cons p2 (.cons p197 (.cons p521 (.cons p55793 .nil)))) (by decide +kernel)
private theorem p2626801 : Nat.Prime 2626801 :=
  certified_prime (a:=17) (f:=[(2, 4), (3, 1), (5, 2), (11, 1), (199, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p199 .nil))))) (by decide +kernel)
private theorem p11452852361 : Nat.Prime 11452852361 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 1), (109, 1), (2626801, 1)]) (.cons p2 (.cons p5 (.cons p109 (.cons p2626801 .nil)))) (by decide +kernel)
private theorem row26753 : Covered 26753 26754 :=
  one (certified_pair (j:=26753) (d:=39) p11452852283 p11452852361 (by decide +kernel))
private theorem p811 : Nat.Prime 811 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p238618909 : Nat.Prime 238618909 :=
  certified_prime (a:=17) (f:=[(2, 2), (3, 2), (11, 1), (743, 1), (811, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p743 (.cons p811 .nil))))) (by decide +kernel)
private theorem p11453707633 : Nat.Prime 11453707633 :=
  certified_prime_with_fuel (fuel:=34) (a:=17) (f:=[(2, 4), (3, 1), (238618909, 1)]) (.cons p2 (.cons p3 (.cons p238618909 .nil))) (by decide +kernel)
private theorem p10867 : Nat.Prime 10867 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1811, 1)]) (.cons p2 (.cons p3 (.cons p1811 .nil))) (by decide +kernel)
private theorem p11453709331 : Nat.Prime 11453709331 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (7, 2), (239, 1), (10867, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p239 (.cons p10867 .nil)))))) (by decide +kernel)
private theorem row26754 : Covered 26754 26755 :=
  one (certified_pair (j:=26754) (d:=849) p11453707633 p11453709331 (by decide +kernel))
private theorem p3727 : Nat.Prime 3727 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p4733291 : Nat.Prime 4733291 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (127, 1), (3727, 1)]) (.cons p2 (.cons p5 (.cons p127 (.cons p3727 .nil)))) (by decide +kernel)
private theorem p11454564221 : Nat.Prime 11454564221 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (11, 2), (4733291, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p4733291 .nil)))) (by decide +kernel)
private theorem p26993 : Nat.Prime 26993 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (241, 1)]) (.cons p2 (.cons p7 (.cons p241 .nil))) (by decide +kernel)
private theorem p53987 : Nat.Prime 53987 :=
  certified_prime (a:=2) (f:=[(2, 1), (26993, 1)]) (.cons p2 (.cons p26993 .nil)) (by decide +kernel)
private theorem p323923 : Nat.Prime 323923 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (53987, 1)]) (.cons p2 (.cons p3 (.cons p53987 .nil))) (by decide +kernel)
private theorem p11454565127 : Nat.Prime 11454565127 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (17681, 1), (323923, 1)]) (.cons p2 (.cons p17681 (.cons p323923 .nil))) (by decide +kernel)
private theorem row26755 : Covered 26755 26756 :=
  one (certified_pair (j:=26755) (d:=453) p11454564221 p11454565127 (by decide +kernel))
private theorem p36781 : Nat.Prime 36781 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (613, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p613 .nil)))) (by decide +kernel)
private theorem p220687 : Nat.Prime 220687 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (36781, 1)]) (.cons p2 (.cons p3 (.cons p36781 .nil))) (by decide +kernel)
private theorem p5727710399 : Nat.Prime 5727710399 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (19, 1), (683, 1), (220687, 1)]) (.cons p2 (.cons p19 (.cons p683 (.cons p220687 .nil)))) (by decide +kernel)
private theorem p11455420799 : Nat.Prime 11455420799 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5727710399, 1)]) (.cons p2 (.cons p5727710399 .nil)) (by decide +kernel)
private theorem p1455211 : Nat.Prime 1455211 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (19, 1), (23, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p23 (.cons p37 .nil)))))) (by decide +kernel)
private theorem p2863855249 : Nat.Prime 2863855249 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (41, 1), (1455211, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p1455211 .nil)))) (by decide +kernel)
private theorem p11455420997 : Nat.Prime 11455420997 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (2863855249, 1)]) (.cons p2 (.cons p2863855249 .nil)) (by decide +kernel)
private theorem row26756 : Covered 26756 26757 :=
  one (certified_pair (j:=26756) (d:=99) p11455420799 p11455420997 (by decide +kernel))
private theorem p1160717 : Nat.Prime 1160717 :=
  certified_prime (a:=2) (f:=[(2, 2), (439, 1), (661, 1)]) (.cons p2 (.cons p439 (.cons p661 .nil))) (by decide +kernel)
private theorem p11456276791 : Nat.Prime 11456276791 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (47, 1), (1160717, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p47 (.cons p1160717 .nil)))))) (by decide +kernel)
private theorem p21019 : Nat.Prime 21019 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (31, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p113 .nil)))) (by decide +kernel)
private theorem p210191 : Nat.Prime 210191 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (21019, 1)]) (.cons p2 (.cons p5 (.cons p21019 .nil))) (by decide +kernel)
private theorem p420383 : Nat.Prime 420383 :=
  certified_prime (a:=5) (f:=[(2, 1), (210191, 1)]) (.cons p2 (.cons p210191 .nil)) (by decide +kernel)
private theorem p11456277517 : Nat.Prime 11456277517 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 2), (757, 1), (420383, 1)]) (.cons p2 (.cons p3 (.cons p757 (.cons p420383 .nil)))) (by decide +kernel)
private theorem row26757 : Covered 26757 26758 :=
  one (certified_pair (j:=26757) (d:=363) p11456276791 p11456277517 (by decide +kernel))
private theorem p7621 : Nat.Prime 7621 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (127, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p127 .nil)))) (by decide +kernel)
private theorem p442019 : Nat.Prime 442019 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (7621, 1)]) (.cons p2 (.cons p29 (.cons p7621 .nil))) (by decide +kernel)
private theorem p71607079 : Nat.Prime 71607079 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (442019, 1)]) (.cons p2 (.cons p3 (.cons p442019 .nil))) (by decide +kernel)
private theorem p11457132641 : Nat.Prime 11457132641 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (5, 1), (71607079, 1)]) (.cons p2 (.cons p5 (.cons p71607079 .nil))) (by decide +kernel)
private theorem p5483 : Nat.Prime 5483 :=
  certified_prime (a:=2) (f:=[(2, 1), (2741, 1)]) (.cons p2 (.cons p2741 .nil)) (by decide +kernel)
private theorem p10771 : Nat.Prime 10771 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (359, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p359 .nil)))) (by decide +kernel)
private theorem p11457134243 : Nat.Prime 11457134243 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (97, 1), (5483, 1), (10771, 1)]) (.cons p2 (.cons p97 (.cons p5483 (.cons p10771 .nil)))) (by decide +kernel)
private theorem row26758 : Covered 26758 26759 :=
  one (certified_pair (j:=26758) (d:=801) p11457132641 p11457134243 (by decide +kernel))
private theorem p1091 : Nat.Prime 1091 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (109, 1)]) (.cons p2 (.cons p5 (.cons p109 .nil))) (by decide +kernel)
private theorem p750163 : Nat.Prime 750163 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (53, 1), (337, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p53 (.cons p337 .nil))))) (by decide +kernel)
private theorem p11457989663 : Nat.Prime 11457989663 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (7, 1), (1091, 1), (750163, 1)]) (.cons p2 (.cons p7 (.cons p1091 (.cons p750163 .nil)))) (by decide +kernel)
private theorem p5562131 : Nat.Prime 5562131 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (181, 1), (439, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p181 (.cons p439 .nil))))) (by decide +kernel)
private theorem p11457989861 : Nat.Prime 11457989861 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 2), (5, 1), (103, 1), (5562131, 1)]) (.cons p2 (.cons p5 (.cons p103 (.cons p5562131 .nil)))) (by decide +kernel)
private theorem row26759 : Covered 26759 26760 :=
  one (certified_pair (j:=26759) (d:=99) p11457989663 p11457989861 (by decide +kernel))
private theorem p93307 : Nat.Prime 93307 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (15551, 1)]) (.cons p2 (.cons p3 (.cons p15551 .nil))) (by decide +kernel)
private theorem p11458846057 : Nat.Prime 11458846057 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (3, 1), (7, 1), (17, 1), (43, 1), (93307, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p43 (.cons p93307 .nil)))))) (by decide +kernel)
private theorem p619 : Nat.Prime 619 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p103 .nil))) (by decide +kernel)
private theorem p144847 : Nat.Prime 144847 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (13, 1), (619, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p619 .nil)))) (by decide +kernel)
private theorem p11458846171 : Nat.Prime 11458846171 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 3), (5, 1), (293, 1), (144847, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p293 (.cons p144847 .nil))))) (by decide +kernel)
private theorem row26760 : Covered 26760 26761 :=
  one (certified_pair (j:=26760) (d:=57) p11458846057 p11458846171 (by decide +kernel))
private theorem p35149 : Nat.Prime 35149 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (29, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p101 .nil)))) (by decide +kernel)
private theorem p4991159 : Nat.Prime 4991159 :=
  certified_prime (a:=17) (f:=[(2, 1), (71, 1), (35149, 1)]) (.cons p2 (.cons p71 (.cons p35149 .nil))) (by decide +kernel)
private theorem p9982319 : Nat.Prime 9982319 :=
  certified_prime (a:=7) (f:=[(2, 1), (4991159, 1)]) (.cons p2 (.cons p4991159 .nil)) (by decide +kernel)
private theorem p11459702213 : Nat.Prime 11459702213 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (41, 1), (9982319, 1)]) (.cons p2 (.cons p7 (.cons p41 (.cons p9982319 .nil)))) (by decide +kernel)
private theorem p5641 : Nat.Prime 5641 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 1), (5, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p47 .nil)))) (by decide +kernel)
private theorem p11459702783 : Nat.Prime 11459702783 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (11, 1), (107, 1), (863, 1), (5641, 1)]) (.cons p2 (.cons p11 (.cons p107 (.cons p863 (.cons p5641 .nil))))) (by decide +kernel)
private theorem row26761 : Covered 26761 26762 :=
  one (certified_pair (j:=26761) (d:=285) p11459702213 p11459702783 (by decide +kernel))
private theorem p5011 : Nat.Prime 5011 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (167, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p167 .nil)))) (by decide +kernel)
private theorem p6353 : Nat.Prime 6353 :=
  certified_prime (a:=3) (f:=[(2, 4), (397, 1)]) (.cons p2 (.cons p397 .nil)) (by decide +kernel)
private theorem p1146055789 : Nat.Prime 1146055789 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5011, 1), (6353, 1)]) (.cons p2 (.cons p3 (.cons p5011 (.cons p6353 .nil)))) (by decide +kernel)
private theorem p11460557891 : Nat.Prime 11460557891 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (1146055789, 1)]) (.cons p2 (.cons p5 (.cons p1146055789 .nil))) (by decide +kernel)
private theorem p11909 : Nat.Prime 11909 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (229, 1)]) (.cons p2 (.cons p13 (.cons p229 .nil))) (by decide +kernel)
private theorem p23819 : Nat.Prime 23819 :=
  certified_prime (a:=2) (f:=[(2, 1), (11909, 1)]) (.cons p2 (.cons p11909 .nil)) (by decide +kernel)
private theorem p25581607 : Nat.Prime 25581607 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (179, 1), (23819, 1)]) (.cons p2 (.cons p3 (.cons p179 (.cons p23819 .nil)))) (by decide +kernel)
private theorem p11460559937 : Nat.Prime 11460559937 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 6), (7, 1), (25581607, 1)]) (.cons p2 (.cons p7 (.cons p25581607 .nil))) (by decide +kernel)
private theorem row26762 : Covered 26762 26763 :=
  one (certified_pair (j:=26762) (d:=1023) p11460557891 p11460559937 (by decide +kernel))
private theorem p1021 : Nat.Prime 1021 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p3037 : Nat.Prime 3037 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p23 .nil)))) (by decide +kernel)
private theorem p12149 : Nat.Prime 12149 :=
  certified_prime (a:=2) (f:=[(2, 2), (3037, 1)]) (.cons p2 (.cons p3037 .nil)) (by decide +kernel)
private theorem p11461415197 : Nat.Prime 11461415197 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (11, 1), (1021, 1), (12149, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p1021 (.cons p12149 .nil)))))) (by decide +kernel)
private theorem p57885937 : Nat.Prime 57885937 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (811, 1), (1487, 1)]) (.cons p2 (.cons p3 (.cons p811 (.cons p1487 .nil)))) (by decide +kernel)
private theorem p11461415527 : Nat.Prime 11461415527 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (11, 1), (57885937, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p57885937 .nil)))) (by decide +kernel)
private theorem row26763 : Covered 26763 26764 :=
  one (certified_pair (j:=26763) (d:=165) p11461415197 p11461415527 (by decide +kernel))
private theorem p13681 : Nat.Prime 13681 :=
  certified_prime (a:=22) (f:=[(2, 4), (3, 2), (5, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p13516829 : Nat.Prime 13516829 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (19, 1), (13681, 1)]) (.cons p2 (.cons p13 (.cons p19 (.cons p13681 .nil)))) (by decide +kernel)
private theorem p11462270993 : Nat.Prime 11462270993 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (53, 1), (13516829, 1)]) (.cons p2 (.cons p53 (.cons p13516829 .nil))) (by decide +kernel)
private theorem p9343 : Nat.Prime 9343 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 3), (173, 1)]) (.cons p2 (.cons p3 (.cons p173 .nil))) (by decide +kernel)
private theorem p11462272691 : Nat.Prime 11462272691 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (19, 1), (587, 1), (9343, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p19 (.cons p587 (.cons p9343 .nil)))))) (by decide +kernel)
private theorem row26764 : Covered 26764 26765 :=
  one (certified_pair (j:=26764) (d:=849) p11462270993 p11462272691 (by decide +kernel))
private theorem p2621 : Nat.Prime 2621 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (131, 1)]) (.cons p2 (.cons p5 (.cons p131 .nil))) (by decide +kernel)
private theorem p1031 : Nat.Prime 1031 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (103, 1)]) (.cons p2 (.cons p5 (.cons p103 .nil))) (by decide +kernel)
private theorem p2063 : Nat.Prime 2063 :=
  certified_prime (a:=5) (f:=[(2, 1), (1031, 1)]) (.cons p2 (.cons p1031 .nil)) (by decide +kernel)
private theorem p437357 : Nat.Prime 437357 :=
  certified_prime (a:=2) (f:=[(2, 2), (53, 1), (2063, 1)]) (.cons p2 (.cons p53 (.cons p2063 .nil))) (by decide +kernel)
private theorem p11463126971 : Nat.Prime 11463126971 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (2621, 1), (437357, 1)]) (.cons p2 (.cons p5 (.cons p2621 (.cons p437357 .nil)))) (by decide +kernel)
private theorem p70823 : Nat.Prime 70823 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (2083, 1)]) (.cons p2 (.cons p17 (.cons p2083 .nil))) (by decide +kernel)
private theorem p5099257 : Nat.Prime 5099257 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (70823, 1)]) (.cons p2 (.cons p3 (.cons p70823 .nil))) (by decide +kernel)
private theorem p11463129737 : Nat.Prime 11463129737 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (281, 1), (5099257, 1)]) (.cons p2 (.cons p281 (.cons p5099257 .nil))) (by decide +kernel)
private theorem row26765 : Covered 26765 26766 :=
  one (certified_pair (j:=26765) (d:=1383) p11463126971 p11463129737 (by decide +kernel))
private theorem p23981 : Nat.Prime 23981 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (11, 1), (109, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p109 .nil)))) (by decide +kernel)
private theorem p1007203 : Nat.Prime 1007203 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (23981, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23981 .nil)))) (by decide +kernel)
private theorem p11463984547 : Nat.Prime 11463984547 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (271, 1), (1007203, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p271 (.cons p1007203 .nil))))) (by decide +kernel)
private theorem p1999 : Nat.Prime 1999 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (37, 1)]) (.cons p2 (.cons p3 (.cons p37 .nil))) (by decide +kernel)
private theorem p475763 : Nat.Prime 475763 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (17, 1), (1999, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p1999 .nil)))) (by decide +kernel)
private theorem p11463985249 : Nat.Prime 11463985249 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 5), (3, 1), (251, 1), (475763, 1)]) (.cons p2 (.cons p3 (.cons p251 (.cons p475763 .nil)))) (by decide +kernel)
private theorem row26766 : Covered 26766 26767 :=
  one (certified_pair (j:=26766) (d:=351) p11463984547 p11463985249 (by decide +kernel))
private theorem p8248087 : Nat.Prime 8248087 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (7, 1), (11, 2), (541, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p541 .nil))))) (by decide +kernel)
private theorem p11464840931 : Nat.Prime 11464840931 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (139, 1), (8248087, 1)]) (.cons p2 (.cons p5 (.cons p139 (.cons p8248087 .nil)))) (by decide +kernel)
private theorem p1733 : Nat.Prime 1733 :=
  certified_prime (a:=2) (f:=[(2, 2), (433, 1)]) (.cons p2 (.cons p433 .nil)) (by decide +kernel)
private theorem p3467 : Nat.Prime 3467 :=
  certified_prime (a:=2) (f:=[(2, 1), (1733, 1)]) (.cons p2 (.cons p1733 .nil)) (by decide +kernel)
private theorem p4493 : Nat.Prime 4493 :=
  certified_prime (a:=2) (f:=[(2, 2), (1123, 1)]) (.cons p2 (.cons p1123 .nil)) (by decide +kernel)
private theorem p11464842017 : Nat.Prime 11464842017 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (23, 1), (3467, 1), (4493, 1)]) (.cons p2 (.cons p23 (.cons p3467 (.cons p4493 .nil)))) (by decide +kernel)
private theorem row26767 : Covered 26767 26768 :=
  one (certified_pair (j:=26767) (d:=543) p11464840931 p11464842017 (by decide +kernel))
private theorem p5843 : Nat.Prime 5843 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (127, 1)]) (.cons p2 (.cons p23 (.cons p127 .nil))) (by decide +kernel)
private theorem p35059 : Nat.Prime 35059 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (5843, 1)]) (.cons p2 (.cons p3 (.cons p5843 .nil))) (by decide +kernel)
private theorem p10237229 : Nat.Prime 10237229 :=
  certified_prime (a:=2) (f:=[(2, 2), (73, 1), (35059, 1)]) (.cons p2 (.cons p73 (.cons p35059 .nil))) (by decide +kernel)
private theorem p204744581 : Nat.Prime 204744581 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (10237229, 1)]) (.cons p2 (.cons p5 (.cons p10237229 .nil))) (by decide +kernel)
private theorem p11465696537 : Nat.Prime 11465696537 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (7, 1), (204744581, 1)]) (.cons p2 (.cons p7 (.cons p204744581 .nil))) (by decide +kernel)
private theorem p13499 : Nat.Prime 13499 :=
  certified_prime (a:=6) (f:=[(2, 1), (17, 1), (397, 1)]) (.cons p2 (.cons p17 (.cons p397 .nil))) (by decide +kernel)
private theorem p1913 : Nat.Prime 1913 :=
  certified_prime (a:=3) (f:=[(2, 3), (239, 1)]) (.cons p2 (.cons p239 .nil)) (by decide +kernel)
private theorem p424687 : Nat.Prime 424687 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (37, 1), (1913, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p1913 .nil)))) (by decide +kernel)
private theorem p11465699627 : Nat.Prime 11465699627 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (13499, 1), (424687, 1)]) (.cons p2 (.cons p13499 (.cons p424687 .nil))) (by decide +kernel)
private theorem row26768 : Covered 26768 26769 :=
  one (certified_pair (j:=26768) (d:=1545) p11465696537 p11465699627 (by decide +kernel))
private theorem p2281 : Nat.Prime 2281 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p36497 : Nat.Prime 36497 :=
  certified_prime (a:=3) (f:=[(2, 4), (2281, 1)]) (.cons p2 (.cons p2281 .nil)) (by decide +kernel)
private theorem p727 : Nat.Prime 727 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (11, 2)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p2909 : Nat.Prime 2909 :=
  certified_prime (a:=2) (f:=[(2, 2), (727, 1)]) (.cons p2 (.cons p727 .nil)) (by decide +kernel)
private theorem p52363 : Nat.Prime 52363 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (2909, 1)]) (.cons p2 (.cons p3 (.cons p2909 .nil))) (by decide +kernel)
private theorem p11466554467 : Nat.Prime 11466554467 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (36497, 1), (52363, 1)]) (.cons p2 (.cons p3 (.cons p36497 (.cons p52363 .nil)))) (by decide +kernel)
private theorem p3061 : Nat.Prime 3061 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (5, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p929 : Nat.Prime 929 :=
  certified_prime (a:=3) (f:=[(2, 5), (29, 1)]) (.cons p2 (.cons p29 .nil)) (by decide +kernel)
private theorem p13007 : Nat.Prime 13007 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (929, 1)]) (.cons p2 (.cons p7 (.cons p929 .nil))) (by decide +kernel)
private theorem p11466554977 : Nat.Prime 11466554977 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 5), (3, 2), (3061, 1), (13007, 1)]) (.cons p2 (.cons p3 (.cons p3061 (.cons p13007 .nil)))) (by decide +kernel)
private theorem row26769 : Covered 26769 26770 :=
  one (certified_pair (j:=26769) (d:=255) p11466554467 p11466554977 (by decide +kernel))
private theorem p409 : Nat.Prime 409 :=
  certified_prime (a:=21) (f:=[(2, 3), (3, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p11467411121 : Nat.Prime 11467411121 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (5, 1), (11, 1), (151, 1), (211, 1), (409, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p151 (.cons p211 (.cons p409 .nil)))))) (by decide +kernel)
private theorem p54163 : Nat.Prime 54163 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (17, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p59 .nil)))) (by decide +kernel)
private theorem p541631 : Nat.Prime 541631 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 1), (54163, 1)]) (.cons p2 (.cons p5 (.cons p54163 .nil))) (by decide +kernel)
private theorem p85577699 : Nat.Prime 85577699 :=
  certified_prime (a:=2) (f:=[(2, 1), (79, 1), (541631, 1)]) (.cons p2 (.cons p79 (.cons p541631 .nil))) (by decide +kernel)
private theorem p11467411667 : Nat.Prime 11467411667 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (67, 1), (85577699, 1)]) (.cons p2 (.cons p67 (.cons p85577699 .nil))) (by decide +kernel)
private theorem row26770 : Covered 26770 26771 :=
  one (certified_pair (j:=26770) (d:=273) p11467411121 p11467411667 (by decide +kernel))
private theorem p358383367 : Nat.Prime 358383367 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (11, 2), (47, 1), (389, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p47 (.cons p389 .nil))))) (by decide +kernel)
private theorem p1433533469 : Nat.Prime 1433533469 :=
  certified_prime (a:=2) (f:=[(2, 2), (358383367, 1)]) (.cons p2 (.cons p358383367 .nil)) (by decide +kernel)
private theorem p11468267753 : Nat.Prime 11468267753 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (1433533469, 1)]) (.cons p2 (.cons p1433533469 .nil)) (by decide +kernel)
private theorem p2677 : Nat.Prime 2677 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (223, 1)]) (.cons p2 (.cons p3 (.cons p223 .nil))) (by decide +kernel)
private theorem p28108501 : Nat.Prime 28108501 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 3), (7, 1), (2677, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p2677 .nil))))) (by decide +kernel)
private theorem p337302013 : Nat.Prime 337302013 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (28108501, 1)]) (.cons p2 (.cons p3 (.cons p28108501 .nil))) (by decide +kernel)
private theorem p11468268443 : Nat.Prime 11468268443 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (17, 1), (337302013, 1)]) (.cons p2 (.cons p17 (.cons p337302013 .nil))) (by decide +kernel)
private theorem row26771 : Covered 26771 26772 :=
  one (certified_pair (j:=26771) (d:=345) p11468267753 p11468268443 (by decide +kernel))
private theorem p42169 : Nat.Prime 42169 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (7, 1), (251, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p251 .nil)))) (by decide +kernel)
private theorem p11469124621 : Nat.Prime 11469124621 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (1511, 1), (42169, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1511 (.cons p42169 .nil))))) (by decide +kernel)
private theorem p26185217 : Nat.Prime 26185217 :=
  certified_prime (a:=3) (f:=[(2, 9), (199, 1), (257, 1)]) (.cons p2 (.cons p199 (.cons p257 .nil))) (by decide +kernel)
private theorem p11469125047 : Nat.Prime 11469125047 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (73, 1), (26185217, 1)]) (.cons p2 (.cons p3 (.cons p73 (.cons p26185217 .nil)))) (by decide +kernel)
private theorem row26772 : Covered 26772 26773 :=
  one (certified_pair (j:=26772) (d:=213) p11469124621 p11469125047 (by decide +kernel))
private theorem p9817 : Nat.Prime 9817 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (409, 1)]) (.cons p2 (.cons p3 (.cons p409 .nil))) (by decide +kernel)
private theorem p333779 : Nat.Prime 333779 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (9817, 1)]) (.cons p2 (.cons p17 (.cons p9817 .nil))) (by decide +kernel)
private theorem p11469981557 : Nat.Prime 11469981557 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (11, 2), (71, 1), (333779, 1)]) (.cons p2 (.cons p11 (.cons p71 (.cons p333779 .nil)))) (by decide +kernel)
private theorem p241687 : Nat.Prime 241687 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (29, 1), (463, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p463 .nil)))) (by decide +kernel)
private theorem p11469981647 : Nat.Prime 11469981647 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (61, 1), (389, 1), (241687, 1)]) (.cons p2 (.cons p61 (.cons p389 (.cons p241687 .nil)))) (by decide +kernel)
private theorem row26773 : Covered 26773 26774 :=
  one (certified_pair (j:=26773) (d:=45) p11469981557 p11469981647 (by decide +kernel))
private theorem p739 : Nat.Prime 739 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (41, 1)]) (.cons p2 (.cons p3 (.cons p41 .nil))) (by decide +kernel)
private theorem p20693 : Nat.Prime 20693 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (739, 1)]) (.cons p2 (.cons p7 (.cons p739 .nil))) (by decide +kernel)
private theorem p41387 : Nat.Prime 41387 :=
  certified_prime (a:=2) (f:=[(2, 1), (20693, 1)]) (.cons p2 (.cons p20693 .nil)) (by decide +kernel)
private theorem p1076063 : Nat.Prime 1076063 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (41387, 1)]) (.cons p2 (.cons p13 (.cons p41387 .nil))) (by decide +kernel)
private theorem p2152127 : Nat.Prime 2152127 :=
  certified_prime (a:=5) (f:=[(2, 1), (1076063, 1)]) (.cons p2 (.cons p1076063 .nil)) (by decide +kernel)
private theorem p11470836911 : Nat.Prime 11470836911 :=
  certified_prime_with_fuel (fuel:=34) (a:=14) (f:=[(2, 1), (5, 1), (13, 1), (41, 1), (2152127, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p41 (.cons p2152127 .nil))))) (by decide +kernel)
private theorem p1997 : Nat.Prime 1997 :=
  certified_prime (a:=2) (f:=[(2, 2), (499, 1)]) (.cons p2 (.cons p499 .nil)) (by decide +kernel)
private theorem p10331 : Nat.Prime 10331 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (1033, 1)]) (.cons p2 (.cons p5 (.cons p1033 .nil))) (by decide +kernel)
private theorem p11470839893 : Nat.Prime 11470839893 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (139, 1), (1997, 1), (10331, 1)]) (.cons p2 (.cons p139 (.cons p1997 (.cons p10331 .nil)))) (by decide +kernel)
private theorem row26774 : Covered 26774 26775 :=
  one (certified_pair (j:=26774) (d:=1491) p11470836911 p11470839893 (by decide +kernel))
private theorem p12583 : Nat.Prime 12583 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 3), (233, 1)]) (.cons p2 (.cons p3 (.cons p233 .nil))) (by decide +kernel)
private theorem p16883 : Nat.Prime 16883 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (367, 1)]) (.cons p2 (.cons p23 (.cons p367 .nil))) (by decide +kernel)
private theorem p11471694607 : Nat.Prime 11471694607 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 3), (12583, 1), (16883, 1)]) (.cons p2 (.cons p3 (.cons p12583 (.cons p16883 .nil)))) (by decide +kernel)
private theorem p1229 : Nat.Prime 1229 :=
  certified_prime (a:=2) (f:=[(2, 2), (307, 1)]) (.cons p2 (.cons p307 .nil)) (by decide +kernel)
private theorem p2459 : Nat.Prime 2459 :=
  certified_prime (a:=2) (f:=[(2, 1), (1229, 1)]) (.cons p2 (.cons p1229 .nil)) (by decide +kernel)
private theorem p4919 : Nat.Prime 4919 :=
  certified_prime (a:=13) (f:=[(2, 1), (2459, 1)]) (.cons p2 (.cons p2459 .nil)) (by decide +kernel)
private theorem p59029 : Nat.Prime 59029 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (4919, 1)]) (.cons p2 (.cons p3 (.cons p4919 .nil))) (by decide +kernel)
private theorem p11471695861 : Nat.Prime 11471695861 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (41, 1), (79, 1), (59029, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 (.cons p79 (.cons p59029 .nil)))))) (by decide +kernel)
private theorem row26775 : Covered 26775 26776 :=
  one (certified_pair (j:=26775) (d:=627) p11471694607 p11471695861 (by decide +kernel))
private theorem p4513 : Nat.Prime 4513 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p4673 : Nat.Prime 4673 :=
  certified_prime (a:=3) (f:=[(2, 6), (73, 1)]) (.cons p2 (.cons p73 .nil)) (by decide +kernel)
private theorem p5736275729 : Nat.Prime 5736275729 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (17, 1), (4513, 1), (4673, 1)]) (.cons p2 (.cons p17 (.cons p4513 (.cons p4673 .nil)))) (by decide +kernel)
private theorem p11472551459 : Nat.Prime 11472551459 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5736275729, 1)]) (.cons p2 (.cons p5736275729 .nil)) (by decide +kernel)
private theorem p2389 : Nat.Prime 2389 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (199, 1)]) (.cons p2 (.cons p3 (.cons p199 .nil))) (by decide +kernel)
private theorem p8337611 : Nat.Prime 8337611 :=
  certified_prime (a:=10) (f:=[(2, 1), (5, 1), (349, 1), (2389, 1)]) (.cons p2 (.cons p5 (.cons p349 (.cons p2389 .nil)))) (by decide +kernel)
private theorem p11472552737 : Nat.Prime 11472552737 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (43, 1), (8337611, 1)]) (.cons p2 (.cons p43 (.cons p8337611 .nil))) (by decide +kernel)
private theorem row26776 : Covered 26776 26777 :=
  one (certified_pair (j:=26776) (d:=639) p11472551459 p11472552737 (by decide +kernel))
private theorem p11473408871 : Nat.Prime 11473408871 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (11, 1), (61, 1), (137, 1), (1783, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p61 (.cons p137 (.cons p1783 .nil))))))) (by decide +kernel)
private theorem p1049 : Nat.Prime 1049 :=
  certified_prime (a:=3) (f:=[(2, 3), (131, 1)]) (.cons p2 (.cons p131 .nil)) (by decide +kernel)
private theorem p18386873 : Nat.Prime 18386873 :=
  certified_prime (a:=5) (f:=[(2, 3), (7, 1), (313, 1), (1049, 1)]) (.cons p2 (.cons p7 (.cons p313 (.cons p1049 .nil)))) (by decide +kernel)
private theorem p36773747 : Nat.Prime 36773747 :=
  certified_prime (a:=2) (f:=[(2, 1), (18386873, 1)]) (.cons p2 (.cons p18386873 .nil)) (by decide +kernel)
private theorem p220642483 : Nat.Prime 220642483 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (36773747, 1)]) (.cons p2 (.cons p3 (.cons p36773747 .nil))) (by decide +kernel)
private theorem p11473409117 : Nat.Prime 11473409117 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (13, 1), (220642483, 1)]) (.cons p2 (.cons p13 (.cons p220642483 .nil))) (by decide +kernel)
private theorem row26777 : Covered 26777 26778 :=
  one (certified_pair (j:=26777) (d:=123) p11473408871 p11473409117 (by decide +kernel))
private theorem p5701 : Nat.Prime 5701 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 2), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p1912377647 : Nat.Prime 1912377647 :=
  certified_prime (a:=5) (f:=[(2, 1), (179, 1), (937, 1), (5701, 1)]) (.cons p2 (.cons p179 (.cons p937 (.cons p5701 .nil)))) (by decide +kernel)
private theorem p11474265883 : Nat.Prime 11474265883 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (1912377647, 1)]) (.cons p2 (.cons p3 (.cons p1912377647 .nil))) (by decide +kernel)
private theorem p77929 : Nat.Prime 77929 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 1), (17, 1), (191, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p191 .nil)))) (by decide +kernel)
private theorem p11474265961 : Nat.Prime 11474265961 :=
  certified_prime_with_fuel (fuel:=34) (a:=26) (f:=[(2, 3), (3, 2), (5, 1), (409, 1), (77929, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p409 (.cons p77929 .nil))))) (by decide +kernel)
private theorem row26778 : Covered 26778 26779 :=
  one (certified_pair (j:=26778) (d:=39) p11474265883 p11474265961 (by decide +kernel))
private theorem p26881 : Nat.Prime 26881 :=
  certified_prime (a:=11) (f:=[(2, 8), (3, 1), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p11475122567 : Nat.Prime 11475122567 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (461, 1), (463, 1), (26881, 1)]) (.cons p2 (.cons p461 (.cons p463 (.cons p26881 .nil)))) (by decide +kernel)
private theorem p39089 : Nat.Prime 39089 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (349, 1)]) (.cons p2 (.cons p7 (.cons p349 .nil))) (by decide +kernel)
private theorem p11475123197 : Nat.Prime 11475123197 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (79, 1), (929, 1), (39089, 1)]) (.cons p2 (.cons p79 (.cons p929 (.cons p39089 .nil)))) (by decide +kernel)
private theorem row26779 : Covered 26779 26780 :=
  one (certified_pair (j:=26779) (d:=315) p11475122567 p11475123197 (by decide +kernel))
private theorem p1301 : Nat.Prime 1301 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p322649 : Nat.Prime 322649 :=
  certified_prime (a:=3) (f:=[(2, 3), (31, 1), (1301, 1)]) (.cons p2 (.cons p31 (.cons p1301 .nil))) (by decide +kernel)
private theorem p150999733 : Nat.Prime 150999733 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (13, 1), (322649, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p322649 .nil)))) (by decide +kernel)
private theorem p11475979709 : Nat.Prime 11475979709 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (19, 1), (150999733, 1)]) (.cons p2 (.cons p19 (.cons p150999733 .nil))) (by decide +kernel)
private theorem p509 : Nat.Prime 509 :=
  certified_prime (a:=2) (f:=[(2, 2), (127, 1)]) (.cons p2 (.cons p127 .nil)) (by decide +kernel)
private theorem p1019 : Nat.Prime 1019 :=
  certified_prime (a:=2) (f:=[(2, 1), (509, 1)]) (.cons p2 (.cons p509 .nil)) (by decide +kernel)
private theorem p1607 : Nat.Prime 1607 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (73, 1)]) (.cons p2 (.cons p11 (.cons p73 .nil))) (by decide +kernel)
private theorem p77137 : Nat.Prime 77137 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 1), (1607, 1)]) (.cons p2 (.cons p3 (.cons p1607 .nil))) (by decide +kernel)
private theorem p11475980039 : Nat.Prime 11475980039 :=
  certified_prime_with_fuel (fuel:=34) (a:=17) (f:=[(2, 1), (73, 1), (1019, 1), (77137, 1)]) (.cons p2 (.cons p73 (.cons p1019 (.cons p77137 .nil)))) (by decide +kernel)
private theorem row26780 : Covered 26780 26781 :=
  one (certified_pair (j:=26780) (d:=165) p11475979709 p11475980039 (by decide +kernel))
private theorem p76001 : Nat.Prime 76001 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 3), (19, 1)]) (.cons p2 (.cons p5 (.cons p19 .nil))) (by decide +kernel)
private theorem p152003 : Nat.Prime 152003 :=
  certified_prime (a:=2) (f:=[(2, 1), (76001, 1)]) (.cons p2 (.cons p76001 .nil)) (by decide +kernel)
private theorem p15808313 : Nat.Prime 15808313 :=
  certified_prime (a:=5) (f:=[(2, 3), (13, 1), (152003, 1)]) (.cons p2 (.cons p13 (.cons p152003 .nil))) (by decide +kernel)
private theorem p11476835239 : Nat.Prime 11476835239 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (11, 2), (15808313, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p15808313 .nil)))) (by decide +kernel)
private theorem p520067 : Nat.Prime 520067 :=
  certified_prime (a:=2) (f:=[(2, 1), (457, 1), (569, 1)]) (.cons p2 (.cons p457 (.cons p569 .nil))) (by decide +kernel)
private theorem p11476838557 : Nat.Prime 11476838557 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 2), (613, 1), (520067, 1)]) (.cons p2 (.cons p3 (.cons p613 (.cons p520067 .nil)))) (by decide +kernel)
private theorem row26781 : Covered 26781 26782 :=
  one (certified_pair (j:=26781) (d:=1659) p11476835239 p11476838557 (by decide +kernel))
private theorem p1277 : Nat.Prime 1277 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (29, 1)]) (.cons p2 (.cons p11 (.cons p29 .nil))) (by decide +kernel)
private theorem p1601 : Nat.Prime 1601 :=
  certified_prime (a:=3) (f:=[(2, 6), (5, 2)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p11477693879 : Nat.Prime 11477693879 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (7, 1), (401, 1), (1277, 1), (1601, 1)]) (.cons p2 (.cons p7 (.cons p401 (.cons p1277 (.cons p1601 .nil))))) (by decide +kernel)
private theorem p23561 : Nat.Prime 23561 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (19, 1), (31, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p31 .nil)))) (by decide +kernel)
private theorem p1087 : Nat.Prime 1087 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p181 .nil))) (by decide +kernel)
private theorem p4349 : Nat.Prime 4349 :=
  certified_prime (a:=2) (f:=[(2, 2), (1087, 1)]) (.cons p2 (.cons p1087 .nil)) (by decide +kernel)
private theorem p8699 : Nat.Prime 8699 :=
  certified_prime (a:=2) (f:=[(2, 1), (4349, 1)]) (.cons p2 (.cons p4349 .nil)) (by decide +kernel)
private theorem p121787 : Nat.Prime 121787 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (8699, 1)]) (.cons p2 (.cons p7 (.cons p8699 .nil))) (by decide +kernel)
private theorem p11477694029 : Nat.Prime 11477694029 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (23561, 1), (121787, 1)]) (.cons p2 (.cons p23561 (.cons p121787 .nil))) (by decide +kernel)
private theorem row26782 : Covered 26782 26783 :=
  one (certified_pair (j:=26782) (d:=75) p11477693879 p11477694029 (by decide +kernel))
private theorem p115597 : Nat.Prime 115597 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (13, 2), (19, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 .nil)))) (by decide +kernel)
private theorem p11478550907 : Nat.Prime 11478550907 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (131, 1), (379, 1), (115597, 1)]) (.cons p2 (.cons p131 (.cons p379 (.cons p115597 .nil)))) (by decide +kernel)
private theorem p14669 : Nat.Prime 14669 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (193, 1)]) (.cons p2 (.cons p19 (.cons p193 .nil))) (by decide +kernel)
private theorem p97813 : Nat.Prime 97813 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (11, 1), (13, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p19 .nil))))) (by decide +kernel)
private theorem p11478551177 : Nat.Prime 11478551177 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (14669, 1), (97813, 1)]) (.cons p2 (.cons p14669 (.cons p97813 .nil))) (by decide +kernel)
private theorem row26783 : Covered 26783 26784 :=
  one (certified_pair (j:=26783) (d:=135) p11478550907 p11478551177 (by decide +kernel))
private theorem p179579 : Nat.Prime 179579 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (101, 1), (127, 1)]) (.cons p2 (.cons p7 (.cons p101 (.cons p127 .nil)))) (by decide +kernel)
private theorem p11479407997 : Nat.Prime 11479407997 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (761, 1), (179579, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p761 (.cons p179579 .nil))))) (by decide +kernel)
private theorem p1753 : Nat.Prime 1753 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p73 .nil))) (by decide +kernel)
private theorem p1801 : Nat.Prime 1801 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p637744907 : Nat.Prime 637744907 :=
  certified_prime (a:=2) (f:=[(2, 1), (101, 1), (1753, 1), (1801, 1)]) (.cons p2 (.cons p101 (.cons p1753 (.cons p1801 .nil)))) (by decide +kernel)
private theorem p11479408327 : Nat.Prime 11479408327 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (3, 2), (637744907, 1)]) (.cons p2 (.cons p3 (.cons p637744907 .nil))) (by decide +kernel)
private theorem row26784 : Covered 26784 26785 :=
  one (certified_pair (j:=26784) (d:=165) p11479407997 p11479408327 (by decide +kernel))
private theorem p41651 : Nat.Prime 41651 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (7, 2), (17, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p11480265131 : Nat.Prime 11480265131 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (5, 1), (43, 1), (641, 1), (41651, 1)]) (.cons p2 (.cons p5 (.cons p43 (.cons p641 (.cons p41651 .nil))))) (by decide +kernel)
private theorem p479 : Nat.Prime 479 :=
  certified_prime (a:=13) (f:=[(2, 1), (239, 1)]) (.cons p2 (.cons p239 .nil)) (by decide +kernel)
private theorem p150407 : Nat.Prime 150407 :=
  certified_prime (a:=5) (f:=[(2, 1), (157, 1), (479, 1)]) (.cons p2 (.cons p157 (.cons p479 .nil))) (by decide +kernel)
private theorem p11480265497 : Nat.Prime 11480265497 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (7, 1), (29, 1), (47, 1), (150407, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p47 (.cons p150407 .nil))))) (by decide +kernel)
private theorem row26785 : Covered 26785 26786 :=
  one (certified_pair (j:=26785) (d:=183) p11480265131 p11480265497 (by decide +kernel))
private theorem p617 : Nat.Prime 617 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (11, 1)]) (.cons p2 (.cons p7 (.cons p11 .nil))) (by decide +kernel)
private theorem p29443 : Nat.Prime 29443 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (701, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p701 .nil)))) (by decide +kernel)
private theorem p11481121193 : Nat.Prime 11481121193 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (79, 1), (617, 1), (29443, 1)]) (.cons p2 (.cons p79 (.cons p617 (.cons p29443 .nil)))) (by decide +kernel)
private theorem p5740561901 : Nat.Prime 5740561901 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (5, 2), (1361, 1), (42179, 1)]) (.cons p2 (.cons p5 (.cons p1361 (.cons p42179 .nil)))) (by decide +kernel)
private theorem p11481123803 : Nat.Prime 11481123803 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5740561901, 1)]) (.cons p2 (.cons p5740561901 .nil)) (by decide +kernel)
private theorem row26786 : Covered 26786 26787 :=
  one (certified_pair (j:=26786) (d:=1305) p11481121193 p11481123803 (by decide +kernel))
private theorem p2377 : Nat.Prime 2377 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p1789 : Nat.Prime 1789 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (149, 1)]) (.cons p2 (.cons p3 (.cons p149 .nil))) (by decide +kernel)
private theorem p32203 : Nat.Prime 32203 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (1789, 1)]) (.cons p2 (.cons p3 (.cons p1789 .nil))) (by decide +kernel)
private theorem p11481979651 : Nat.Prime 11481979651 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (2377, 1), (32203, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2377 (.cons p32203 .nil))))) (by decide +kernel)
private theorem p11927 : Nat.Prime 11927 :=
  certified_prime (a:=5) (f:=[(2, 1), (67, 1), (89, 1)]) (.cons p2 (.cons p67 (.cons p89 .nil))) (by decide +kernel)
private theorem p11481979777 : Nat.Prime 11481979777 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 7), (3, 1), (23, 1), (109, 1), (11927, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p109 (.cons p11927 .nil))))) (by decide +kernel)
private theorem row26787 : Covered 26787 26788 :=
  one (certified_pair (j:=26787) (d:=63) p11481979651 p11481979777 (by decide +kernel))
private theorem p1523 : Nat.Prime 1523 :=
  certified_prime (a:=2) (f:=[(2, 1), (761, 1)]) (.cons p2 (.cons p761 .nil)) (by decide +kernel)
private theorem p8272937 : Nat.Prime 8272937 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (97, 1), (1523, 1)]) (.cons p2 (.cons p7 (.cons p97 (.cons p1523 .nil)))) (by decide +kernel)
private theorem p11482836557 : Nat.Prime 11482836557 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (347, 1), (8272937, 1)]) (.cons p2 (.cons p347 (.cons p8272937 .nil))) (by decide +kernel)
private theorem p78571 : Nat.Prime 78571 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 4), (5, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p97 .nil)))) (by decide +kernel)
private theorem p11482837367 : Nat.Prime 11482837367 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 1), (11, 1), (13, 1), (73, 1), (78571, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p13 (.cons p73 (.cons p78571 .nil)))))) (by decide +kernel)
private theorem row26788 : Covered 26788 26789 :=
  one (certified_pair (j:=26788) (d:=405) p11482836557 p11482837367 (by decide +kernel))
private theorem p30013 : Nat.Prime 30013 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (41, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p61 .nil)))) (by decide +kernel)
private theorem p11483694113 : Nat.Prime 11483694113 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (11, 1), (1087, 1), (30013, 1)]) (.cons p2 (.cons p11 (.cons p1087 (.cons p30013 .nil)))) (by decide +kernel)
private theorem p23629 : Nat.Prime 23629 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (179, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p179 .nil)))) (by decide +kernel)
private theorem p31899151 : Nat.Prime 31899151 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 3), (5, 2), (23629, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23629 .nil)))) (by decide +kernel)
private theorem p1148369437 : Nat.Prime 1148369437 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (31899151, 1)]) (.cons p2 (.cons p3 (.cons p31899151 .nil))) (by decide +kernel)
private theorem p11483694371 : Nat.Prime 11483694371 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (1148369437, 1)]) (.cons p2 (.cons p5 (.cons p1148369437 .nil))) (by decide +kernel)
private theorem row26789 : Covered 26789 26790 :=
  one (certified_pair (j:=26789) (d:=129) p11483694113 p11483694371 (by decide +kernel))
private theorem p12601 : Nat.Prime 12601 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (5, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p191409191 : Nat.Prime 191409191 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 2), (31, 1), (12601, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p31 (.cons p12601 .nil))))) (by decide +kernel)
private theorem p11484551461 : Nat.Prime 11484551461 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (191409191, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p191409191 .nil)))) (by decide +kernel)
private theorem p2177579 : Nat.Prime 2177579 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (61, 1), (1373, 1)]) (.cons p2 (.cons p13 (.cons p61 (.cons p1373 .nil)))) (by decide +kernel)
private theorem p11484551647 : Nat.Prime 11484551647 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (3, 2), (293, 1), (2177579, 1)]) (.cons p2 (.cons p3 (.cons p293 (.cons p2177579 .nil)))) (by decide +kernel)
private theorem row26790 : Covered 26790 26791 :=
  one (certified_pair (j:=26790) (d:=93) p11484551461 p11484551647 (by decide +kernel))
private theorem p23917 : Nat.Prime 23917 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1993, 1)]) (.cons p2 (.cons p3 (.cons p1993 .nil))) (by decide +kernel)
private theorem p143503 : Nat.Prime 143503 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (23917, 1)]) (.cons p2 (.cons p3 (.cons p23917 .nil))) (by decide +kernel)
private theorem p4879103 : Nat.Prime 4879103 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (143503, 1)]) (.cons p2 (.cons p17 (.cons p143503 .nil))) (by decide +kernel)
private theorem p11485408463 : Nat.Prime 11485408463 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (11, 1), (107, 1), (4879103, 1)]) (.cons p2 (.cons p11 (.cons p107 (.cons p4879103 .nil)))) (by decide +kernel)
private theorem p5233 : Nat.Prime 5233 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p109 .nil))) (by decide +kernel)
private theorem p4813 : Nat.Prime 4813 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (401, 1)]) (.cons p2 (.cons p3 (.cons p401 .nil))) (by decide +kernel)
private theorem p28879 : Nat.Prime 28879 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (4813, 1)]) (.cons p2 (.cons p3 (.cons p4813 .nil))) (by decide +kernel)
private theorem p11485409333 : Nat.Prime 11485409333 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (19, 1), (5233, 1), (28879, 1)]) (.cons p2 (.cons p19 (.cons p5233 (.cons p28879 .nil)))) (by decide +kernel)
private theorem row26791 : Covered 26791 26792 :=
  one (certified_pair (j:=26791) (d:=435) p11485408463 p11485409333 (by decide +kernel))
private theorem p17203 : Nat.Prime 17203 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (47, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p61 .nil)))) (by decide +kernel)
private theorem p68813 : Nat.Prime 68813 :=
  certified_prime (a:=2) (f:=[(2, 2), (17203, 1)]) (.cons p2 (.cons p17203 .nil)) (by decide +kernel)
private theorem p1148626597 : Nat.Prime 1148626597 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (107, 1), (68813, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p107 (.cons p68813 .nil))))) (by decide +kernel)
private theorem p11486265971 : Nat.Prime 11486265971 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (5, 1), (1148626597, 1)]) (.cons p2 (.cons p5 (.cons p1148626597 .nil))) (by decide +kernel)
private theorem p63067 : Nat.Prime 63067 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 1), (457, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p457 .nil)))) (by decide +kernel)
private theorem p11486266577 : Nat.Prime 11486266577 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (11383, 1), (63067, 1)]) (.cons p2 (.cons p11383 (.cons p63067 .nil))) (by decide +kernel)
private theorem row26792 : Covered 26792 26793 :=
  one (certified_pair (j:=26792) (d:=303) p11486265971 p11486266577 (by decide +kernel))
private theorem p102337 : Nat.Prime 102337 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1), (13, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p41 .nil)))) (by decide +kernel)
private theorem p11487123577 : Nat.Prime 11487123577 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (3, 2), (1559, 1), (102337, 1)]) (.cons p2 (.cons p3 (.cons p1559 (.cons p102337 .nil)))) (by decide +kernel)
private theorem p51449 : Nat.Prime 51449 :=
  certified_prime (a:=3) (f:=[(2, 3), (59, 1), (109, 1)]) (.cons p2 (.cons p59 (.cons p109 .nil))) (by decide +kernel)
private theorem p4321717 : Nat.Prime 4321717 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (51449, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p51449 .nil)))) (by decide +kernel)
private theorem p11487123787 : Nat.Prime 11487123787 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (443, 1), (4321717, 1)]) (.cons p2 (.cons p3 (.cons p443 (.cons p4321717 .nil)))) (by decide +kernel)
private theorem row26793 : Covered 26793 26794 :=
  one (certified_pair (j:=26793) (d:=105) p11487123577 p11487123787 (by decide +kernel))
private theorem p5711 : Nat.Prime 5711 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 1), (571, 1)]) (.cons p2 (.cons p5 (.cons p571 .nil))) (by decide +kernel)
private theorem p376927 : Nat.Prime 376927 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (5711, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p5711 .nil)))) (by decide +kernel)
private theorem p11487981107 : Nat.Prime 11487981107 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 2), (311, 1), (376927, 1)]) (.cons p2 (.cons p7 (.cons p311 (.cons p376927 .nil)))) (by decide +kernel)
private theorem p8353 : Nat.Prime 8353 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 2), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p11487981137 : Nat.Prime 11487981137 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (43, 1), (1999, 1), (8353, 1)]) (.cons p2 (.cons p43 (.cons p1999 (.cons p8353 .nil)))) (by decide +kernel)
private theorem row26794 : Covered 26794 26795 :=
  one (certified_pair (j:=26794) (d:=15) p11487981107 p11487981137 (by decide +kernel))
private theorem p523 : Nat.Prime 523 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p4211 : Nat.Prime 4211 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (421, 1)]) (.cons p2 (.cons p5 (.cons p421 .nil))) (by decide +kernel)
private theorem p8423 : Nat.Prime 8423 :=
  certified_prime (a:=5) (f:=[(2, 1), (4211, 1)]) (.cons p2 (.cons p4211 .nil)) (by decide +kernel)
private theorem p10983593 : Nat.Prime 10983593 :=
  certified_prime (a:=3) (f:=[(2, 3), (163, 1), (8423, 1)]) (.cons p2 (.cons p163 (.cons p8423 .nil))) (by decide +kernel)
private theorem p11488838279 : Nat.Prime 11488838279 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (523, 1), (10983593, 1)]) (.cons p2 (.cons p523 (.cons p10983593 .nil))) (by decide +kernel)
private theorem p2791 : Nat.Prime 2791 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 .nil)))) (by decide +kernel)
private theorem p11488838909 : Nat.Prime 11488838909 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (19, 1), (2791, 1), (54163, 1)]) (.cons p2 (.cons p19 (.cons p2791 (.cons p54163 .nil)))) (by decide +kernel)
private theorem row26795 : Covered 26795 26796 :=
  one (certified_pair (j:=26795) (d:=315) p11488838279 p11488838909 (by decide +kernel))
private theorem p3507233 : Nat.Prime 3507233 :=
  certified_prime (a:=3) (f:=[(2, 5), (127, 1), (863, 1)]) (.cons p2 (.cons p127 (.cons p863 .nil))) (by decide +kernel)
private theorem p11489695309 : Nat.Prime 11489695309 :=
  certified_prime_with_fuel (fuel:=34) (a:=19) (f:=[(2, 2), (3, 2), (7, 1), (13, 1), (3507233, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p3507233 .nil))))) (by decide +kernel)
private theorem p907 : Nat.Prime 907 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p151 .nil))) (by decide +kernel)
private theorem p103399 : Nat.Prime 103399 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (19, 1), (907, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p907 .nil)))) (by decide +kernel)
private theorem p1914949481 : Nat.Prime 1914949481 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (463, 1), (103399, 1)]) (.cons p2 (.cons p5 (.cons p463 (.cons p103399 .nil)))) (by decide +kernel)
private theorem p11489696887 : Nat.Prime 11489696887 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (1914949481, 1)]) (.cons p2 (.cons p3 (.cons p1914949481 .nil))) (by decide +kernel)
private theorem row26796 : Covered 26796 26797 :=
  one (certified_pair (j:=26796) (d:=789) p11489695309 p11489696887 (by decide +kernel))
private theorem p75553 : Nat.Prime 75553 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (787, 1)]) (.cons p2 (.cons p3 (.cons p787 .nil))) (by decide +kernel)
private theorem p11490553559 : Nat.Prime 11490553559 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (11, 1), (31, 1), (223, 1), (75553, 1)]) (.cons p2 (.cons p11 (.cons p31 (.cons p223 (.cons p75553 .nil))))) (by decide +kernel)
private theorem p83077 : Nat.Prime 83077 :=
  certified_prime (a:=14) (f:=[(2, 2), (3, 1), (7, 1), (23, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 (.cons p43 .nil))))) (by decide +kernel)
private theorem p1495387 : Nat.Prime 1495387 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (83077, 1)]) (.cons p2 (.cons p3 (.cons p83077 .nil))) (by decide +kernel)
private theorem p11490553709 : Nat.Prime 11490553709 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (17, 1), (113, 1), (1495387, 1)]) (.cons p2 (.cons p17 (.cons p113 (.cons p1495387 .nil)))) (by decide +kernel)
private theorem row26797 : Covered 26797 26798 :=
  one (certified_pair (j:=26797) (d:=75) p11490553559 p11490553709 (by decide +kernel))
private theorem p2333 : Nat.Prime 2333 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (53, 1)]) (.cons p2 (.cons p11 (.cons p53 .nil))) (by decide +kernel)
private theorem p2462797 : Nat.Prime 2462797 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (7, 1), (29, 1), (337, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 (.cons p337 .nil))))) (by decide +kernel)
private theorem p11491410803 : Nat.Prime 11491410803 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (2333, 1), (2462797, 1)]) (.cons p2 (.cons p2333 (.cons p2462797 .nil))) (by decide +kernel)
private theorem p881 : Nat.Prime 881 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (11, 1)]) (.cons p2 (.cons p5 (.cons p11 .nil))) (by decide +kernel)
private theorem p32609 : Nat.Prime 32609 :=
  certified_prime (a:=3) (f:=[(2, 5), (1019, 1)]) (.cons p2 (.cons p1019 .nil)) (by decide +kernel)
private theorem p11491411601 : Nat.Prime 11491411601 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (5, 2), (881, 1), (32609, 1)]) (.cons p2 (.cons p5 (.cons p881 (.cons p32609 .nil)))) (by decide +kernel)
private theorem row26798 : Covered 26798 26799 :=
  one (certified_pair (j:=26798) (d:=399) p11491410803 p11491411601 (by decide +kernel))
private theorem p49877 : Nat.Prime 49877 :=
  certified_prime (a:=2) (f:=[(2, 2), (37, 1), (337, 1)]) (.cons p2 (.cons p37 (.cons p337 .nil))) (by decide +kernel)
private theorem p1296803 : Nat.Prime 1296803 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (49877, 1)]) (.cons p2 (.cons p13 (.cons p49877 .nil))) (by decide +kernel)
private theorem p11492268187 : Nat.Prime 11492268187 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (3, 1), (7, 1), (211, 1), (1296803, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p211 (.cons p1296803 .nil))))) (by decide +kernel)
private theorem p59051 : Nat.Prime 59051 :=
  certified_prime (a:=10) (f:=[(2, 1), (5, 2), (1181, 1)]) (.cons p2 (.cons p5 (.cons p1181 .nil))) (by decide +kernel)
private theorem p11492269417 : Nat.Prime 11492269417 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 3), (3, 3), (17, 1), (53, 1), (59051, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p53 (.cons p59051 .nil))))) (by decide +kernel)
private theorem row26799 : Covered 26799 26800 :=
  one (certified_pair (j:=26799) (d:=615) p11492268187 p11492269417 (by decide +kernel))
private theorem p11353 : Nat.Prime 11353 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (11, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p43 .nil)))) (by decide +kernel)
private theorem p45413 : Nat.Prime 45413 :=
  certified_prime (a:=2) (f:=[(2, 2), (11353, 1)]) (.cons p2 (.cons p11353 .nil)) (by decide +kernel)
private theorem p3360563 : Nat.Prime 3360563 :=
  certified_prime (a:=2) (f:=[(2, 1), (37, 1), (45413, 1)]) (.cons p2 (.cons p37 (.cons p45413 .nil))) (by decide +kernel)
private theorem p1149312547 : Nat.Prime 1149312547 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (19, 1), (3360563, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p3360563 .nil)))) (by decide +kernel)
private theorem p11493125471 : Nat.Prime 11493125471 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (1149312547, 1)]) (.cons p2 (.cons p5 (.cons p1149312547 .nil))) (by decide +kernel)
private theorem p3217 : Nat.Prime 3217 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p67 .nil))) (by decide +kernel)
private theorem p244493 : Nat.Prime 244493 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (3217, 1)]) (.cons p2 (.cons p19 (.cons p3217 .nil))) (by decide +kernel)
private theorem p25427273 : Nat.Prime 25427273 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (244493, 1)]) (.cons p2 (.cons p13 (.cons p244493 .nil))) (by decide +kernel)
private theorem p11493127397 : Nat.Prime 11493127397 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (113, 1), (25427273, 1)]) (.cons p2 (.cons p113 (.cons p25427273 .nil))) (by decide +kernel)
private theorem row26800 : Covered 26800 26801 :=
  one (certified_pair (j:=26800) (d:=963) p11493125471 p11493127397 (by decide +kernel))
private theorem p137983 : Nat.Prime 137983 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (13, 1), (29, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p29 (.cons p61 .nil))))) (by decide +kernel)
private theorem p117285551 : Nat.Prime 117285551 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 2), (17, 1), (137983, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p137983 .nil)))) (by decide +kernel)
private theorem p11493983999 : Nat.Prime 11493983999 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (7, 2), (117285551, 1)]) (.cons p2 (.cons p7 (.cons p117285551 .nil))) (by decide +kernel)
private theorem p2141 : Nat.Prime 2141 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (107, 1)]) (.cons p2 (.cons p5 (.cons p107 .nil))) (by decide +kernel)
private theorem p27961 : Nat.Prime 27961 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 1), (233, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p233 .nil)))) (by decide +kernel)
private theorem p2873496049 : Nat.Prime 2873496049 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (2141, 1), (27961, 1)]) (.cons p2 (.cons p3 (.cons p2141 (.cons p27961 .nil)))) (by decide +kernel)
private theorem p11493984197 : Nat.Prime 11493984197 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (2873496049, 1)]) (.cons p2 (.cons p2873496049 .nil)) (by decide +kernel)
private theorem row26801 : Covered 26801 26802 :=
  one (certified_pair (j:=26801) (d:=99) p11493983999 p11493984197 (by decide +kernel))
private theorem p14821 : Nat.Prime 14821 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (13, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p19 .nil))))) (by decide +kernel)
private theorem p1319 : Nat.Prime 1319 :=
  certified_prime (a:=13) (f:=[(2, 1), (659, 1)]) (.cons p2 (.cons p659 .nil)) (by decide +kernel)
private theorem p129263 : Nat.Prime 129263 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 2), (1319, 1)]) (.cons p2 (.cons p7 (.cons p1319 .nil))) (by decide +kernel)
private theorem p11494841539 : Nat.Prime 11494841539 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (14821, 1), (129263, 1)]) (.cons p2 (.cons p3 (.cons p14821 (.cons p129263 .nil)))) (by decide +kernel)
private theorem p26573 : Nat.Prime 26573 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (13, 1), (73, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p73 .nil)))) (by decide +kernel)
private theorem p11494842049 : Nat.Prime 11494842049 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 6), (3, 2), (751, 1), (26573, 1)]) (.cons p2 (.cons p3 (.cons p751 (.cons p26573 .nil)))) (by decide +kernel)
private theorem row26802 : Covered 26802 26803 :=
  one (certified_pair (j:=26802) (d:=255) p11494841539 p11494842049 (by decide +kernel))
private theorem p3407 : Nat.Prime 3407 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (131, 1)]) (.cons p2 (.cons p13 (.cons p131 .nil))) (by decide +kernel)
private theorem p2623391 : Nat.Prime 2623391 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (7, 1), (11, 1), (3407, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p3407 .nil))))) (by decide +kernel)
private theorem p11495699363 : Nat.Prime 11495699363 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (313, 1), (2623391, 1)]) (.cons p2 (.cons p7 (.cons p313 (.cons p2623391 .nil)))) (by decide +kernel)
private theorem p5531 : Nat.Prime 5531 :=
  certified_prime (a:=10) (f:=[(2, 1), (5, 1), (7, 1), (79, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p79 .nil)))) (by decide +kernel)
private theorem p165931 : Nat.Prime 165931 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (5531, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p5531 .nil)))) (by decide +kernel)
private theorem p11495699681 : Nat.Prime 11495699681 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (5, 1), (433, 1), (165931, 1)]) (.cons p2 (.cons p5 (.cons p433 (.cons p165931 .nil)))) (by decide +kernel)
private theorem row26803 : Covered 26803 26804 :=
  one (certified_pair (j:=26803) (d:=159) p11495699363 p11495699681 (by decide +kernel))
private theorem p6007 : Nat.Prime 6007 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p13 .nil))))) (by decide +kernel)
private theorem p11496557021 : Nat.Prime 11496557021 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (13, 1), (17, 1), (433, 1), (6007, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p17 (.cons p433 (.cons p6007 .nil)))))) (by decide +kernel)
private theorem p3643 : Nat.Prime 3643 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (607, 1)]) (.cons p2 (.cons p3 (.cons p607 .nil))) (by decide +kernel)
private theorem p3343 : Nat.Prime 3343 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (557, 1)]) (.cons p2 (.cons p3 (.cons p557 .nil))) (by decide +kernel)
private theorem p1577897 : Nat.Prime 1577897 :=
  certified_prime (a:=3) (f:=[(2, 3), (59, 1), (3343, 1)]) (.cons p2 (.cons p59 (.cons p3343 .nil))) (by decide +kernel)
private theorem p11496557543 : Nat.Prime 11496557543 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (3643, 1), (1577897, 1)]) (.cons p2 (.cons p3643 (.cons p1577897 .nil))) (by decide +kernel)
private theorem row26804 : Covered 26804 26805 :=
  one (certified_pair (j:=26804) (d:=261) p11496557021 p11496557543 (by decide +kernel))
private theorem p48871 : Nat.Prime 48871 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (5, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p181 .nil)))) (by decide +kernel)
private theorem p488711 : Nat.Prime 488711 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (48871, 1)]) (.cons p2 (.cons p5 (.cons p48871 .nil))) (by decide +kernel)
private theorem p11497414987 : Nat.Prime 11497414987 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 2), (1307, 1), (488711, 1)]) (.cons p2 (.cons p3 (.cons p1307 (.cons p488711 .nil)))) (by decide +kernel)
private theorem p11497415161 : Nat.Prime 11497415161 :=
  certified_prime_with_fuel (fuel:=34) (a:=19) (f:=[(2, 3), (3, 1), (5, 1), (7, 1), (11, 2), (31, 1), (41, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p31 (.cons p41 (.cons p89 .nil)))))))) (by decide +kernel)
private theorem row26805 : Covered 26805 26806 :=
  one (certified_pair (j:=26805) (d:=87) p11497414987 p11497415161 (by decide +kernel))
private theorem p5419 : Nat.Prime 5419 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p43 .nil)))) (by decide +kernel)
private theorem p27919 : Nat.Prime 27919 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (11, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p47 .nil)))) (by decide +kernel)
private theorem p11498272637 : Nat.Prime 11498272637 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (19, 1), (5419, 1), (27919, 1)]) (.cons p2 (.cons p19 (.cons p5419 (.cons p27919 .nil)))) (by decide +kernel)
private theorem p2531 : Nat.Prime 2531 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p23 .nil)))) (by decide +kernel)
private theorem p20249 : Nat.Prime 20249 :=
  certified_prime (a:=3) (f:=[(2, 3), (2531, 1)]) (.cons p2 (.cons p2531 .nil)) (by decide +kernel)
private theorem p141961 : Nat.Prime 141961 :=
  certified_prime (a:=31) (f:=[(2, 3), (3, 1), (5, 1), (7, 1), (13, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 .nil))))) (by decide +kernel)
private theorem p5749136579 : Nat.Prime 5749136579 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (20249, 1), (141961, 1)]) (.cons p2 (.cons p20249 (.cons p141961 .nil))) (by decide +kernel)
private theorem p11498273159 : Nat.Prime 11498273159 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5749136579, 1)]) (.cons p2 (.cons p5749136579 .nil)) (by decide +kernel)
private theorem row26806 : Covered 26806 26807 :=
  one (certified_pair (j:=26806) (d:=261) p11498272637 p11498273159 (by decide +kernel))
private theorem p352301 : Nat.Prime 352301 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (13, 1), (271, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p271 .nil)))) (by decide +kernel)
private theorem p704603 : Nat.Prime 704603 :=
  certified_prime (a:=2) (f:=[(2, 1), (352301, 1)]) (.cons p2 (.cons p352301 .nil)) (by decide +kernel)
private theorem p1409207 : Nat.Prime 1409207 :=
  certified_prime (a:=5) (f:=[(2, 1), (704603, 1)]) (.cons p2 (.cons p704603 .nil)) (by decide +kernel)
private theorem p8455243 : Nat.Prime 8455243 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1409207, 1)]) (.cons p2 (.cons p3 (.cons p1409207 .nil))) (by decide +kernel)
private theorem p11499130481 : Nat.Prime 11499130481 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (5, 1), (17, 1), (8455243, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p8455243 .nil)))) (by decide +kernel)
private theorem p135731 : Nat.Prime 135731 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (7, 2), (277, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p277 .nil)))) (by decide +kernel)
private theorem p16287721 : Nat.Prime 16287721 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 1), (135731, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p135731 .nil)))) (by decide +kernel)
private theorem p11499131027 : Nat.Prime 11499131027 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (353, 1), (16287721, 1)]) (.cons p2 (.cons p353 (.cons p16287721 .nil))) (by decide +kernel)
private theorem row26807 : Covered 26807 26808 :=
  one (certified_pair (j:=26807) (d:=273) p11499130481 p11499131027 (by decide +kernel))
private theorem p2503 : Nat.Prime 2503 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (139, 1)]) (.cons p2 (.cons p3 (.cons p139 .nil))) (by decide +kernel)
private theorem p11499988447 : Nat.Prime 11499988447 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 4), (79, 1), (359, 1), (2503, 1)]) (.cons p2 (.cons p3 (.cons p79 (.cons p359 (.cons p2503 .nil))))) (by decide +kernel)
private theorem p23669 : Nat.Prime 23669 :=
  certified_prime (a:=2) (f:=[(2, 2), (61, 1), (97, 1)]) (.cons p2 (.cons p61 (.cons p97 .nil))) (by decide +kernel)
private theorem p47339 : Nat.Prime 47339 :=
  certified_prime (a:=2) (f:=[(2, 1), (23669, 1)]) (.cons p2 (.cons p23669 .nil)) (by decide +kernel)
private theorem p568069 : Nat.Prime 568069 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (47339, 1)]) (.cons p2 (.cons p3 (.cons p47339 .nil))) (by decide +kernel)
private theorem p11499988837 : Nat.Prime 11499988837 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (241, 1), (568069, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p241 (.cons p568069 .nil))))) (by decide +kernel)
private theorem row26808 : Covered 26808 26809 :=
  one (certified_pair (j:=26808) (d:=195) p11499988447 p11499988837 (by decide +kernel))
private theorem p1787 : Nat.Prime 1787 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (47, 1)]) (.cons p2 (.cons p19 (.cons p47 .nil))) (by decide +kernel)
private theorem p10723 : Nat.Prime 10723 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1787, 1)]) (.cons p2 (.cons p3 (.cons p1787 .nil))) (by decide +kernel)
private theorem p11500846421 : Nat.Prime 11500846421 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (47, 1), (163, 1), (10723, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p47 (.cons p163 (.cons p10723 .nil)))))) (by decide +kernel)
private theorem p6763 : Nat.Prime 6763 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 2), (23, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 .nil)))) (by decide +kernel)
private theorem p11500846703 : Nat.Prime 11500846703 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (47, 1), (79, 1), (229, 1), (6763, 1)]) (.cons p2 (.cons p47 (.cons p79 (.cons p229 (.cons p6763 .nil))))) (by decide +kernel)
private theorem row26809 : Covered 26809 26810 :=
  one (certified_pair (j:=26809) (d:=141) p11500846421 p11500846703 (by decide +kernel))
private theorem p70957 : Nat.Prime 70957 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 5), (73, 1)]) (.cons p2 (.cons p3 (.cons p73 .nil))) (by decide +kernel)
private theorem p81047 : Nat.Prime 81047 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 2), (827, 1)]) (.cons p2 (.cons p7 (.cons p827 .nil))) (by decide +kernel)
private theorem p11501703959 : Nat.Prime 11501703959 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (70957, 1), (81047, 1)]) (.cons p2 (.cons p70957 (.cons p81047 .nil))) (by decide +kernel)
private theorem p5981 : Nat.Prime 5981 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (13, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p23 .nil)))) (by decide +kernel)
private theorem p4067081 : Nat.Prime 4067081 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (17, 1), (5981, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p5981 .nil)))) (by decide +kernel)
private theorem p11501705069 : Nat.Prime 11501705069 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (101, 1), (4067081, 1)]) (.cons p2 (.cons p7 (.cons p101 (.cons p4067081 .nil)))) (by decide +kernel)
private theorem row26810 : Covered 26810 26811 :=
  one (certified_pair (j:=26810) (d:=555) p11501703959 p11501705069 (by decide +kernel))
private theorem p5903 : Nat.Prime 5903 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (227, 1)]) (.cons p2 (.cons p13 (.cons p227 .nil))) (by decide +kernel)
private theorem p12491 : Nat.Prime 12491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (1249, 1)]) (.cons p2 (.cons p5 (.cons p1249 .nil))) (by decide +kernel)
private theorem p11502562189 : Nat.Prime 11502562189 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 2), (3, 1), (13, 1), (5903, 1), (12491, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p5903 (.cons p12491 .nil))))) (by decide +kernel)
private theorem p122867 : Nat.Prime 122867 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (2671, 1)]) (.cons p2 (.cons p23 (.cons p2671 .nil))) (by decide +kernel)
private theorem p11502562807 : Nat.Prime 11502562807 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (3, 2), (7, 1), (743, 1), (122867, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p743 (.cons p122867 .nil))))) (by decide +kernel)
private theorem row26811 : Covered 26811 26812 :=
  one (certified_pair (j:=26811) (d:=309) p11502562189 p11502562807 (by decide +kernel))
private theorem p3271 : Nat.Prime 3271 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p109 .nil)))) (by decide +kernel)
private theorem p11503420091 : Nat.Prime 11503420091 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (17, 1), (137, 1), (151, 1), (3271, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p137 (.cons p151 (.cons p3271 .nil)))))) (by decide +kernel)
private theorem p3413 : Nat.Prime 3413 :=
  certified_prime (a:=2) (f:=[(2, 2), (853, 1)]) (.cons p2 (.cons p853 .nil)) (by decide +kernel)
private theorem p11503420937 : Nat.Prime 11503420937 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (7, 1), (139, 1), (433, 1), (3413, 1)]) (.cons p2 (.cons p7 (.cons p139 (.cons p433 (.cons p3413 .nil))))) (by decide +kernel)
private theorem row26812 : Covered 26812 26813 :=
  one (certified_pair (j:=26812) (d:=423) p11503420091 p11503420937 (by decide +kernel))
private theorem p3595087 : Nat.Prime 3595087 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (11, 1), (67, 1), (271, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p67 (.cons p271 .nil))))) (by decide +kernel)
private theorem p359508701 : Nat.Prime 359508701 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 2), (3595087, 1)]) (.cons p2 (.cons p5 (.cons p3595087 .nil))) (by decide +kernel)
private theorem p11504278433 : Nat.Prime 11504278433 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (359508701, 1)]) (.cons p2 (.cons p359508701 .nil)) (by decide +kernel)
private theorem p1489 : Nat.Prime 1489 :=
  certified_prime (a:=14) (f:=[(2, 4), (3, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p658139 : Nat.Prime 658139 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (17, 1), (1489, 1)]) (.cons p2 (.cons p13 (.cons p17 (.cons p1489 .nil)))) (by decide +kernel)
private theorem p1316279 : Nat.Prime 1316279 :=
  certified_prime (a:=17) (f:=[(2, 1), (658139, 1)]) (.cons p2 (.cons p658139 .nil)) (by decide +kernel)
private theorem p50018603 : Nat.Prime 50018603 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (1316279, 1)]) (.cons p2 (.cons p19 (.cons p1316279 .nil))) (by decide +kernel)
private theorem p11504278691 : Nat.Prime 11504278691 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (23, 1), (50018603, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p50018603 .nil)))) (by decide +kernel)
private theorem row26813 : Covered 26813 26814 :=
  one (certified_pair (j:=26813) (d:=129) p11504278433 p11504278691 (by decide +kernel))
private theorem p606811 : Nat.Prime 606811 :=
  certified_prime (a:=22) (f:=[(2, 1), (3, 1), (5, 1), (113, 1), (179, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p113 (.cons p179 .nil))))) (by decide +kernel)
private theorem p11505136561 : Nat.Prime 11505136561 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 4), (3, 1), (5, 1), (79, 1), (606811, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p79 (.cons p606811 .nil))))) (by decide +kernel)
private theorem p18041 : Nat.Prime 18041 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (11, 1), (41, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p41 .nil)))) (by decide +kernel)
private theorem p36083 : Nat.Prime 36083 :=
  certified_prime (a:=2) (f:=[(2, 1), (18041, 1)]) (.cons p2 (.cons p18041 .nil)) (by decide +kernel)
private theorem p1917522787 : Nat.Prime 1917522787 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (521, 1), (36083, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p521 (.cons p36083 .nil))))) (by decide +kernel)
private theorem p11505136723 : Nat.Prime 11505136723 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (3, 1), (1917522787, 1)]) (.cons p2 (.cons p3 (.cons p1917522787 .nil))) (by decide +kernel)
private theorem row26814 : Covered 26814 26815 :=
  one (certified_pair (j:=26814) (d:=81) p11505136561 p11505136723 (by decide +kernel))
private theorem p261499877 : Nat.Prime 261499877 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 2), (409, 1), (1321, 1)]) (.cons p2 (.cons p11 (.cons p409 (.cons p1321 .nil)))) (by decide +kernel)
private theorem p11505994589 : Nat.Prime 11505994589 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 2), (11, 1), (261499877, 1)]) (.cons p2 (.cons p11 (.cons p261499877 .nil))) (by decide +kernel)
private theorem p1013 : Nat.Prime 1013 :=
  certified_prime (a:=3) (f:=[(2, 2), (11, 1), (23, 1)]) (.cons p2 (.cons p11 (.cons p23 .nil))) (by decide +kernel)
private theorem p2689 : Nat.Prime 2689 :=
  certified_prime (a:=19) (f:=[(2, 7), (3, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p21791657 : Nat.Prime 21791657 :=
  certified_prime (a:=3) (f:=[(2, 3), (1013, 1), (2689, 1)]) (.cons p2 (.cons p1013 (.cons p2689 .nil))) (by decide +kernel)
private theorem p522999769 : Nat.Prime 522999769 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (21791657, 1)]) (.cons p2 (.cons p3 (.cons p21791657 .nil))) (by decide +kernel)
private theorem p11505994919 : Nat.Prime 11505994919 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (11, 1), (522999769, 1)]) (.cons p2 (.cons p11 (.cons p522999769 .nil))) (by decide +kernel)
private theorem row26815 : Covered 26815 26816 :=
  one (certified_pair (j:=26815) (d:=165) p11505994589 p11505994919 (by decide +kernel))
private theorem p877 : Nat.Prime 877 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p73 .nil))) (by decide +kernel)
private theorem p310459 : Nat.Prime 310459 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (59, 1), (877, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p877 .nil)))) (by decide +kernel)
private theorem p25457639 : Nat.Prime 25457639 :=
  certified_prime (a:=7) (f:=[(2, 1), (41, 1), (310459, 1)]) (.cons p2 (.cons p41 (.cons p310459 .nil))) (by decide +kernel)
private theorem p11506852829 : Nat.Prime 11506852829 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (113, 1), (25457639, 1)]) (.cons p2 (.cons p113 (.cons p25457639 .nil))) (by decide +kernel)
private theorem p2287 : Nat.Prime 2287 :=
  certified_prime (a:=19) (f:=[(2, 1), (3, 2), (127, 1)]) (.cons p2 (.cons p3 (.cons p127 .nil))) (by decide +kernel)
private theorem p51341 : Nat.Prime 51341 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (17, 1), (151, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p151 .nil)))) (by decide +kernel)
private theorem p11506852967 : Nat.Prime 11506852967 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 2), (2287, 1), (51341, 1)]) (.cons p2 (.cons p7 (.cons p2287 (.cons p51341 .nil)))) (by decide +kernel)
private theorem row26816 : Covered 26816 26817 :=
  one (certified_pair (j:=26816) (d:=69) p11506852829 p11506852967 (by decide +kernel))
private theorem p6874379 : Nat.Prime 6874379 :=
  certified_prime (a:=6) (f:=[(2, 1), (7, 1), (23, 1), (37, 1), (577, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p37 (.cons p577 .nil))))) (by decide +kernel)
private theorem p11507710447 : Nat.Prime 11507710447 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 3), (31, 1), (6874379, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p6874379 .nil)))) (by decide +kernel)
private theorem p38359039 : Nat.Prime 38359039 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (17, 1), (97, 1), (3877, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p97 (.cons p3877 .nil))))) (by decide +kernel)
private theorem p11507711701 : Nat.Prime 11507711701 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 2), (3, 1), (5, 2), (38359039, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p38359039 .nil)))) (by decide +kernel)
private theorem row26817 : Covered 26817 26818 :=
  one (certified_pair (j:=26817) (d:=627) p11507710447 p11507711701 (by decide +kernel))
private theorem p6263 : Nat.Prime 6263 :=
  certified_prime (a:=5) (f:=[(2, 1), (31, 1), (101, 1)]) (.cons p2 (.cons p31 (.cons p101 .nil))) (by decide +kernel)
private theorem p87683 : Nat.Prime 87683 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (6263, 1)]) (.cons p2 (.cons p7 (.cons p6263 .nil))) (by decide +kernel)
private theorem p11508569117 : Nat.Prime 11508569117 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 2), (11, 1), (19, 1), (157, 1), (87683, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p157 (.cons p87683 .nil))))) (by decide +kernel)
private theorem p558289 : Nat.Prime 558289 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 2), (3877, 1)]) (.cons p2 (.cons p3 (.cons p3877 .nil))) (by decide +kernel)
private theorem p11508569447 : Nat.Prime 11508569447 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (11, 1), (937, 1), (558289, 1)]) (.cons p2 (.cons p11 (.cons p937 (.cons p558289 .nil)))) (by decide +kernel)
private theorem row26818 : Covered 26818 26819 :=
  one (certified_pair (j:=26818) (d:=165) p11508569117 p11508569447 (by decide +kernel))
private theorem p7477 : Nat.Prime 7477 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p89 .nil)))) (by decide +kernel)
private theorem p74771 : Nat.Prime 74771 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7477, 1)]) (.cons p2 (.cons p5 (.cons p7477 .nil))) (by decide +kernel)
private theorem p149543 : Nat.Prime 149543 :=
  certified_prime (a:=5) (f:=[(2, 1), (74771, 1)]) (.cons p2 (.cons p74771 .nil)) (by decide +kernel)
private theorem p11509427453 : Nat.Prime 11509427453 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (71, 1), (271, 1), (149543, 1)]) (.cons p2 (.cons p71 (.cons p271 (.cons p149543 .nil)))) (by decide +kernel)
private theorem p138401 : Nat.Prime 138401 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 2), (173, 1)]) (.cons p2 (.cons p5 (.cons p173 .nil))) (by decide +kernel)
private theorem p27403399 : Nat.Prime 27403399 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (11, 1), (138401, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p138401 .nil)))) (by decide +kernel)
private theorem p1150942759 : Nat.Prime 1150942759 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (7, 1), (27403399, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p27403399 .nil)))) (by decide +kernel)
private theorem p11509427591 : Nat.Prime 11509427591 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (1150942759, 1)]) (.cons p2 (.cons p5 (.cons p1150942759 .nil))) (by decide +kernel)
private theorem row26819 : Covered 26819 26820 :=
  one (certified_pair (j:=26819) (d:=69) p11509427453 p11509427591 (by decide +kernel))
private theorem p6737 : Nat.Prime 6737 :=
  certified_prime (a:=3) (f:=[(2, 4), (421, 1)]) (.cons p2 (.cons p421 .nil)) (by decide +kernel)
private theorem p11510285767 : Nat.Prime 11510285767 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (19, 1), (2141, 1), (6737, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p2141 (.cons p6737 .nil)))))) (by decide +kernel)
private theorem p14767 : Nat.Prime 14767 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (23, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p107 .nil)))) (by decide +kernel)
private theorem p11510285821 : Nat.Prime 11510285821 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (11, 1), (1181, 1), (14767, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p1181 (.cons p14767 .nil)))))) (by decide +kernel)
private theorem row26820 : Covered 26820 26821 :=
  one (certified_pair (j:=26820) (d:=27) p11510285767 p11510285821 (by decide +kernel))
private theorem p305611 : Nat.Prime 305611 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (61, 1), (167, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p61 (.cons p167 .nil))))) (by decide +kernel)
private theorem p11511143927 : Nat.Prime 11511143927 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (37, 1), (509, 1), (305611, 1)]) (.cons p2 (.cons p37 (.cons p509 (.cons p305611 .nil)))) (by decide +kernel)
private theorem p55901 : Nat.Prime 55901 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (13, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p43 .nil)))) (by decide +kernel)
private theorem p1118021 : Nat.Prime 1118021 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (55901, 1)]) (.cons p2 (.cons p5 (.cons p55901 .nil))) (by decide +kernel)
private theorem p221368159 : Nat.Prime 221368159 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (11, 1), (1118021, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p1118021 .nil)))) (by decide +kernel)
private theorem p11511144269 : Nat.Prime 11511144269 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 2), (13, 1), (221368159, 1)]) (.cons p2 (.cons p13 (.cons p221368159 .nil))) (by decide +kernel)
private theorem row26821 : Covered 26821 26822 :=
  one (certified_pair (j:=26821) (d:=171) p11511143927 p11511144269 (by decide +kernel))
private theorem p3463 : Nat.Prime 3463 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (577, 1)]) (.cons p2 (.cons p3 (.cons p577 .nil))) (by decide +kernel)
private theorem p11512002419 : Nat.Prime 11512002419 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (367, 1), (647, 1), (3463, 1)]) (.cons p2 (.cons p7 (.cons p367 (.cons p647 (.cons p3463 .nil))))) (by decide +kernel)
private theorem p8941 : Nat.Prime 8941 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (149, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p149 .nil)))) (by decide +kernel)
private theorem p719500153 : Nat.Prime 719500153 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (7, 1), (479, 1), (8941, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p479 (.cons p8941 .nil))))) (by decide +kernel)
private theorem p11512002449 : Nat.Prime 11512002449 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (719500153, 1)]) (.cons p2 (.cons p719500153 .nil)) (by decide +kernel)
private theorem row26822 : Covered 26822 26823 :=
  one (certified_pair (j:=26822) (d:=15) p11512002419 p11512002449 (by decide +kernel))
private theorem p4957 : Nat.Prime 4957 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p59 .nil)))) (by decide +kernel)
private theorem p11512860523 : Nat.Prime 11512860523 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (269, 1), (1439, 1), (4957, 1)]) (.cons p2 (.cons p3 (.cons p269 (.cons p1439 (.cons p4957 .nil))))) (by decide +kernel)
private theorem p3041 : Nat.Prime 3041 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (19, 1)]) (.cons p2 (.cons p5 (.cons p19 .nil))) (by decide +kernel)
private theorem p4507 : Nat.Prime 4507 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (751, 1)]) (.cons p2 (.cons p3 (.cons p751 .nil))) (by decide +kernel)
private theorem p11512861081 : Nat.Prime 11512861081 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 3), (3, 1), (5, 1), (7, 1), (3041, 1), (4507, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p3041 (.cons p4507 .nil)))))) (by decide +kernel)
private theorem row26823 : Covered 26823 26824 :=
  one (certified_pair (j:=26823) (d:=279) p11512860523 p11512861081 (by decide +kernel))
private theorem p624727 : Nat.Prime 624727 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 3), (23, 1), (503, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p503 .nil)))) (by decide +kernel)
private theorem p11513718611 : Nat.Prime 11513718611 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (5, 1), (19, 1), (97, 1), (624727, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p97 (.cons p624727 .nil))))) (by decide +kernel)
private theorem p4801 : Nat.Prime 4801 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 1), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p11513719793 : Nat.Prime 11513719793 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (37, 1), (4051, 1), (4801, 1)]) (.cons p2 (.cons p37 (.cons p4051 (.cons p4801 .nil)))) (by decide +kernel)
private theorem row26824 : Covered 26824 26825 :=
  one (certified_pair (j:=26824) (d:=591) p11513718611 p11513719793 (by decide +kernel))
private theorem p62351 : Nat.Prime 62351 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (29, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p43 .nil)))) (by decide +kernel)
private theorem p124703 : Nat.Prime 124703 :=
  certified_prime (a:=5) (f:=[(2, 1), (62351, 1)]) (.cons p2 (.cons p62351 .nil)) (by decide +kernel)
private theorem p11514576209 : Nat.Prime 11514576209 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (29, 1), (199, 1), (124703, 1)]) (.cons p2 (.cons p29 (.cons p199 (.cons p124703 .nil)))) (by decide +kernel)
private theorem p2837501 : Nat.Prime 2837501 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 5), (227, 1)]) (.cons p2 (.cons p5 (.cons p227 .nil))) (by decide +kernel)
private theorem p11514579059 : Nat.Prime 11514579059 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (2029, 1), (2837501, 1)]) (.cons p2 (.cons p2029 (.cons p2837501 .nil))) (by decide +kernel)
private theorem row26825 : Covered 26825 26826 :=
  one (certified_pair (j:=26825) (d:=1425) p11514576209 p11514579059 (by decide +kernel))
private theorem p12041 : Nat.Prime 12041 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (7, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p43 .nil)))) (by decide +kernel)
private theorem p56448209 : Nat.Prime 56448209 :=
  certified_prime (a:=3) (f:=[(2, 4), (293, 1), (12041, 1)]) (.cons p2 (.cons p293 (.cons p12041 .nil))) (by decide +kernel)
private theorem p112896419 : Nat.Prime 112896419 :=
  certified_prime (a:=2) (f:=[(2, 1), (56448209, 1)]) (.cons p2 (.cons p56448209 .nil)) (by decide +kernel)
private theorem p11515434739 : Nat.Prime 11515434739 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (17, 1), (112896419, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p112896419 .nil)))) (by decide +kernel)
private theorem p19457 : Nat.Prime 19457 :=
  certified_prime (a:=3) (f:=[(2, 10), (19, 1)]) (.cons p2 (.cons p19 .nil)) (by decide +kernel)
private theorem p1751131 : Nat.Prime 1751131 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (19457, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19457 .nil)))) (by decide +kernel)
private theorem p11515437457 : Nat.Prime 11515437457 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 4), (3, 1), (137, 1), (1751131, 1)]) (.cons p2 (.cons p3 (.cons p137 (.cons p1751131 .nil)))) (by decide +kernel)
private theorem row26826 : Covered 26826 26827 :=
  one (certified_pair (j:=26826) (d:=1359) p11515434739 p11515437457 (by decide +kernel))
private theorem p2683 : Nat.Prime 2683 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (149, 1)]) (.cons p2 (.cons p3 (.cons p149 .nil))) (by decide +kernel)
private theorem p11516294561 : Nat.Prime 11516294561 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (5, 1), (139, 1), (193, 1), (2683, 1)]) (.cons p2 (.cons p5 (.cons p139 (.cons p193 (.cons p2683 .nil))))) (by decide +kernel)
private theorem p1911101 : Nat.Prime 1911101 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 2), (29, 1), (659, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p659 .nil)))) (by decide +kernel)
private theorem p11516294627 : Nat.Prime 11516294627 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (23, 1), (131, 1), (1911101, 1)]) (.cons p2 (.cons p23 (.cons p131 (.cons p1911101 .nil)))) (by decide +kernel)
private theorem row26827 : Covered 26827 26828 :=
  one (certified_pair (j:=26827) (d:=33) p11516294561 p11516294627 (by decide +kernel))
private theorem p103291 : Nat.Prime 103291 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (313, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p313 .nil))))) (by decide +kernel)
private theorem p11517153083 : Nat.Prime 11517153083 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (197, 1), (283, 1), (103291, 1)]) (.cons p2 (.cons p197 (.cons p283 (.cons p103291 .nil)))) (by decide +kernel)
private theorem p287928829 : Nat.Prime 287928829 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (11, 1), (271, 1), (2683, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p271 (.cons p2683 .nil))))) (by decide +kernel)
private theorem p11517153161 : Nat.Prime 11517153161 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 3), (5, 1), (287928829, 1)]) (.cons p2 (.cons p5 (.cons p287928829 .nil))) (by decide +kernel)
private theorem row26828 : Covered 26828 26829 :=
  one (certified_pair (j:=26828) (d:=39) p11517153083 p11517153161 (by decide +kernel))
private theorem p9598343 : Nat.Prime 9598343 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (79, 1), (4673, 1)]) (.cons p2 (.cons p13 (.cons p79 (.cons p4673 .nil)))) (by decide +kernel)
private theorem p11518011601 : Nat.Prime 11518011601 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 4), (3, 1), (5, 2), (9598343, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p9598343 .nil)))) (by decide +kernel)
private theorem p3359 : Nat.Prime 3359 :=
  certified_prime (a:=11) (f:=[(2, 1), (23, 1), (73, 1)]) (.cons p2 (.cons p23 (.cons p73 .nil))) (by decide +kernel)
private theorem p15115501 : Nat.Prime 15115501 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (5, 3), (3359, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p3359 .nil)))) (by decide +kernel)
private theorem p11518011763 : Nat.Prime 11518011763 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (127, 1), (15115501, 1)]) (.cons p2 (.cons p3 (.cons p127 (.cons p15115501 .nil)))) (by decide +kernel)
private theorem row26829 : Covered 26829 26830 :=
  one (certified_pair (j:=26829) (d:=81) p11518011601 p11518011763 (by decide +kernel))
private theorem p41138821 : Nat.Prime 41138821 :=
  certified_prime (a:=26) (f:=[(2, 2), (3, 3), (5, 1), (29, 1), (37, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p37 (.cons p71 .nil)))))) (by decide +kernel)
private theorem p11518869881 : Nat.Prime 11518869881 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 3), (5, 1), (7, 1), (41138821, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p41138821 .nil)))) (by decide +kernel)
private theorem p3486341 : Nat.Prime 3486341 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (13, 1), (23, 1), (53, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p13 (.cons p23 (.cons p53 .nil)))))) (by decide +kernel)
private theorem p5759435333 : Nat.Prime 5759435333 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (59, 1), (3486341, 1)]) (.cons p2 (.cons p7 (.cons p59 (.cons p3486341 .nil)))) (by decide +kernel)
private theorem p11518870667 : Nat.Prime 11518870667 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5759435333, 1)]) (.cons p2 (.cons p5759435333 .nil)) (by decide +kernel)
private theorem row26830 : Covered 26830 26831 :=
  one (certified_pair (j:=26830) (d:=393) p11518869881 p11518870667 (by decide +kernel))
private theorem p11519728697 : Nat.Prime 11519728697 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (7, 2), (29, 2), (83, 1), (421, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p83 (.cons p421 .nil))))) (by decide +kernel)
private theorem p15907 : Nat.Prime 15907 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (241, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p241 .nil)))) (by decide +kernel)
private theorem p1686143 : Nat.Prime 1686143 :=
  certified_prime (a:=5) (f:=[(2, 1), (53, 1), (15907, 1)]) (.cons p2 (.cons p53 (.cons p15907 .nil))) (by decide +kernel)
private theorem p94424009 : Nat.Prime 94424009 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (1686143, 1)]) (.cons p2 (.cons p7 (.cons p1686143 .nil))) (by decide +kernel)
private theorem p11519729099 : Nat.Prime 11519729099 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (61, 1), (94424009, 1)]) (.cons p2 (.cons p61 (.cons p94424009 .nil))) (by decide +kernel)
private theorem row26831 : Covered 26831 26832 :=
  one (certified_pair (j:=26831) (d:=201) p11519728697 p11519729099 (by decide +kernel))
private theorem p797 : Nat.Prime 797 :=
  certified_prime (a:=2) (f:=[(2, 2), (199, 1)]) (.cons p2 (.cons p199 .nil)) (by decide +kernel)
private theorem p35069 : Nat.Prime 35069 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (797, 1)]) (.cons p2 (.cons p11 (.cons p797 .nil))) (by decide +kernel)
private theorem p11520587329 : Nat.Prime 11520587329 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 6), (3, 1), (29, 1), (59, 1), (35069, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p59 (.cons p35069 .nil))))) (by decide +kernel)
private theorem p11520587779 : Nat.Prime 11520587779 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (17, 1), (43, 1), (353, 1), (1063, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p43 (.cons p353 (.cons p1063 .nil))))))) (by decide +kernel)
private theorem row26832 : Covered 26832 26833 :=
  one (certified_pair (j:=26832) (d:=225) p11520587329 p11520587779 (by decide +kernel))
private theorem p30593 : Nat.Prime 30593 :=
  certified_prime (a:=3) (f:=[(2, 7), (239, 1)]) (.cons p2 (.cons p239 .nil)) (by decide +kernel)
private theorem p94151 : Nat.Prime 94151 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (7, 1), (269, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p269 .nil)))) (by decide +kernel)
private theorem p11521446173 : Nat.Prime 11521446173 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (30593, 1), (94151, 1)]) (.cons p2 (.cons p30593 (.cons p94151 .nil))) (by decide +kernel)
private theorem p129469 : Nat.Prime 129469 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (10789, 1)]) (.cons p2 (.cons p3 (.cons p10789 .nil))) (by decide +kernel)
private theorem p11521446311 : Nat.Prime 11521446311 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 1), (5, 1), (11, 1), (809, 1), (129469, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p809 (.cons p129469 .nil))))) (by decide +kernel)
private theorem row26833 : Covered 26833 26834 :=
  one (certified_pair (j:=26833) (d:=69) p11521446173 p11521446311 (by decide +kernel))
private theorem p290249 : Nat.Prime 290249 :=
  certified_prime (a:=6) (f:=[(2, 3), (7, 1), (71, 1), (73, 1)]) (.cons p2 (.cons p7 (.cons p71 (.cons p73 .nil)))) (by decide +kernel)
private theorem p11522304803 : Nat.Prime 11522304803 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (23, 1), (863, 1), (290249, 1)]) (.cons p2 (.cons p23 (.cons p863 (.cons p290249 .nil)))) (by decide +kernel)
private theorem p7283 : Nat.Prime 7283 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (331, 1)]) (.cons p2 (.cons p11 (.cons p331 .nil))) (by decide +kernel)
private theorem p699169 : Nat.Prime 699169 :=
  certified_prime (a:=17) (f:=[(2, 5), (3, 1), (7283, 1)]) (.cons p2 (.cons p3 (.cons p7283 .nil))) (by decide +kernel)
private theorem p11522305121 : Nat.Prime 11522305121 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (5, 1), (103, 1), (699169, 1)]) (.cons p2 (.cons p5 (.cons p103 (.cons p699169 .nil)))) (by decide +kernel)
private theorem row26834 : Covered 26834 26835 :=
  one (certified_pair (j:=26834) (d:=159) p11522304803 p11522305121 (by decide +kernel))
private theorem p480131809 : Nat.Prime 480131809 :=
  certified_prime (a:=14) (f:=[(2, 5), (3, 1), (13, 1), (23, 1), (43, 1), (389, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p23 (.cons p43 (.cons p389 .nil)))))) (by decide +kernel)
private theorem p11523163417 : Nat.Prime 11523163417 :=
  certified_prime_with_fuel (fuel:=34) (a:=15) (f:=[(2, 3), (3, 1), (480131809, 1)]) (.cons p2 (.cons p3 (.cons p480131809 .nil))) (by decide +kernel)
private theorem p10009 : Nat.Prime 10009 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (139, 1)]) (.cons p2 (.cons p3 (.cons p139 .nil))) (by decide +kernel)
private theorem p4684213 : Nat.Prime 4684213 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (13, 1), (10009, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p10009 .nil)))) (by decide +kernel)
private theorem p384105467 : Nat.Prime 384105467 :=
  certified_prime (a:=2) (f:=[(2, 1), (41, 1), (4684213, 1)]) (.cons p2 (.cons p41 (.cons p4684213 .nil))) (by decide +kernel)
private theorem p11523164011 : Nat.Prime 11523164011 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 1), (3, 1), (5, 1), (384105467, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p384105467 .nil)))) (by decide +kernel)
private theorem row26835 : Covered 26835 26836 :=
  one (certified_pair (j:=26835) (d:=297) p11523163417 p11523164011 (by decide +kernel))
private theorem p11813 : Nat.Prime 11813 :=
  certified_prime (a:=2) (f:=[(2, 2), (2953, 1)]) (.cons p2 (.cons p2953 .nil)) (by decide +kernel)
private theorem p23627 : Nat.Prime 23627 :=
  certified_prime (a:=2) (f:=[(2, 1), (11813, 1)]) (.cons p2 (.cons p11813 .nil)) (by decide +kernel)
private theorem p121937 : Nat.Prime 121937 :=
  certified_prime (a:=3) (f:=[(2, 4), (7621, 1)]) (.cons p2 (.cons p7621 .nil)) (by decide +kernel)
private theorem p11524021997 : Nat.Prime 11524021997 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (23627, 1), (121937, 1)]) (.cons p2 (.cons p23627 (.cons p121937 .nil))) (by decide +kernel)
private theorem p20505379 : Nat.Prime 20505379 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (29, 1), (191, 1), (617, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p191 (.cons p617 .nil))))) (by decide +kernel)
private theorem p11524022999 : Nat.Prime 11524022999 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (281, 1), (20505379, 1)]) (.cons p2 (.cons p281 (.cons p20505379 .nil))) (by decide +kernel)
private theorem row26836 : Covered 26836 26837 :=
  one (certified_pair (j:=26836) (d:=501) p11524021997 p11524022999 (by decide +kernel))
private theorem p2917 : Nat.Prime 2917 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 6)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p13785743 : Nat.Prime 13785743 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (139, 1), (2917, 1)]) (.cons p2 (.cons p17 (.cons p139 (.cons p2917 .nil)))) (by decide +kernel)
private theorem p11524881149 : Nat.Prime 11524881149 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (11, 1), (19, 1), (13785743, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p13785743 .nil)))) (by decide +kernel)
private theorem p7275809 : Nat.Prime 7275809 :=
  certified_prime (a:=3) (f:=[(2, 5), (271, 1), (839, 1)]) (.cons p2 (.cons p271 (.cons p839 .nil))) (by decide +kernel)
private theorem p523858249 : Nat.Prime 523858249 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (7275809, 1)]) (.cons p2 (.cons p3 (.cons p7275809 .nil))) (by decide +kernel)
private theorem p11524881479 : Nat.Prime 11524881479 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (11, 1), (523858249, 1)]) (.cons p2 (.cons p11 (.cons p523858249 .nil))) (by decide +kernel)
private theorem row26837 : Covered 26837 26838 :=
  one (certified_pair (j:=26837) (d:=165) p11524881149 p11524881479 (by decide +kernel))
private theorem p234721 : Nat.Prime 234721 :=
  certified_prime (a:=13) (f:=[(2, 5), (3, 2), (5, 1), (163, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p163 .nil)))) (by decide +kernel)
private theorem p87316213 : Nat.Prime 87316213 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (31, 1), (234721, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p234721 .nil)))) (by decide +kernel)
private theorem p11525740117 : Nat.Prime 11525740117 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (87316213, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p87316213 .nil)))) (by decide +kernel)
private theorem p42337 : Nat.Prime 42337 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 3), (7, 2)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p11525740207 : Nat.Prime 11525740207 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (17, 2), (157, 1), (42337, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p157 (.cons p42337 .nil))))) (by decide +kernel)
private theorem row26838 : Covered 26838 26839 :=
  one (certified_pair (j:=26838) (d:=45) p11525740117 p11525740207 (by decide +kernel))
private theorem p2157731 : Nat.Prime 2157731 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (127, 1), (1699, 1)]) (.cons p2 (.cons p5 (.cons p127 (.cons p1699 .nil)))) (by decide +kernel)
private theorem p11526599003 : Nat.Prime 11526599003 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (2671, 1), (2157731, 1)]) (.cons p2 (.cons p2671 (.cons p2157731 .nil))) (by decide +kernel)
private theorem p24181 : Nat.Prime 24181 :=
  certified_prime (a:=17) (f:=[(2, 2), (3, 1), (5, 1), (13, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p31 .nil))))) (by decide +kernel)
private theorem p11526599081 : Nat.Prime 11526599081 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 3), (5, 1), (17, 1), (701, 1), (24181, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p701 (.cons p24181 .nil))))) (by decide +kernel)
private theorem row26839 : Covered 26839 26840 :=
  one (certified_pair (j:=26839) (d:=39) p11526599003 p11526599081 (by decide +kernel))
private theorem p4905301 : Nat.Prime 4905301 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 2), (83, 1), (197, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p83 (.cons p197 .nil))))) (by decide +kernel)
private theorem p11527457351 : Nat.Prime 11527457351 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 2), (47, 1), (4905301, 1)]) (.cons p2 (.cons p5 (.cons p47 (.cons p4905301 .nil)))) (by decide +kernel)
private theorem p16010359 : Nat.Prime 16010359 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (7, 2), (13, 1), (59, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p59 (.cons p71 .nil)))))) (by decide +kernel)
private theorem p160103591 : Nat.Prime 160103591 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (16010359, 1)]) (.cons p2 (.cons p5 (.cons p16010359 .nil))) (by decide +kernel)
private theorem p2881864639 : Nat.Prime 2881864639 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (160103591, 1)]) (.cons p2 (.cons p3 (.cons p160103591 .nil))) (by decide +kernel)
private theorem p11527458557 : Nat.Prime 11527458557 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (2881864639, 1)]) (.cons p2 (.cons p2881864639 .nil)) (by decide +kernel)
private theorem row26840 : Covered 26840 26841 :=
  one (certified_pair (j:=26840) (d:=603) p11527457351 p11527458557 (by decide +kernel))
private theorem p1451 : Nat.Prime 1451 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (29, 1)]) (.cons p2 (.cons p5 (.cons p29 .nil))) (by decide +kernel)
private theorem p2074931 : Nat.Prime 2074931 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (13, 1), (1451, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p13 (.cons p1451 .nil))))) (by decide +kernel)
private theorem p11528316637 : Nat.Prime 11528316637 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (463, 1), (2074931, 1)]) (.cons p2 (.cons p3 (.cons p463 (.cons p2074931 .nil)))) (by decide +kernel)
private theorem p14629 : Nat.Prime 14629 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (23, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p53 .nil)))) (by decide +kernel)
private theorem p146291 : Nat.Prime 146291 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (14629, 1)]) (.cons p2 (.cons p5 (.cons p14629 .nil))) (by decide +kernel)
private theorem p9655207 : Nat.Prime 9655207 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (146291, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p146291 .nil)))) (by decide +kernel)
private theorem p11528317159 : Nat.Prime 11528317159 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (199, 1), (9655207, 1)]) (.cons p2 (.cons p3 (.cons p199 (.cons p9655207 .nil)))) (by decide +kernel)
private theorem row26841 : Covered 26841 26842 :=
  one (certified_pair (j:=26841) (d:=261) p11528316637 p11528317159 (by decide +kernel))
private theorem p1479617 : Nat.Prime 1479617 :=
  certified_prime (a:=3) (f:=[(2, 6), (61, 1), (379, 1)]) (.cons p2 (.cons p61 (.cons p379 .nil))) (by decide +kernel)
private theorem p5764587833 : Nat.Prime 5764587833 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (487, 1), (1479617, 1)]) (.cons p2 (.cons p487 (.cons p1479617 .nil))) (by decide +kernel)
private theorem p11529175667 : Nat.Prime 11529175667 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5764587833, 1)]) (.cons p2 (.cons p5764587833 .nil)) (by decide +kernel)
private theorem p144114701 : Nat.Prime 144114701 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (811, 1), (1777, 1)]) (.cons p2 (.cons p5 (.cons p811 (.cons p1777 .nil)))) (by decide +kernel)
private theorem p11529176081 : Nat.Prime 11529176081 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (5, 1), (144114701, 1)]) (.cons p2 (.cons p5 (.cons p144114701 .nil))) (by decide +kernel)
private theorem row26842 : Covered 26842 26843 :=
  one (certified_pair (j:=26842) (d:=207) p11529175667 p11529176081 (by decide +kernel))
private theorem p1483 : Nat.Prime 1483 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 .nil)))) (by decide +kernel)
private theorem p2143 : Nat.Prime 2143 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p11530034333 : Nat.Prime 11530034333 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (907, 1), (1483, 1), (2143, 1)]) (.cons p2 (.cons p907 (.cons p1483 (.cons p2143 .nil)))) (by decide +kernel)
private theorem p5573 : Nat.Prime 5573 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (199, 1)]) (.cons p2 (.cons p7 (.cons p199 .nil))) (by decide +kernel)
private theorem p10889 : Nat.Prime 10889 :=
  certified_prime (a:=3) (f:=[(2, 3), (1361, 1)]) (.cons p2 (.cons p1361 .nil)) (by decide +kernel)
private theorem p11530035431 : Nat.Prime 11530035431 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 1), (5, 1), (19, 1), (5573, 1), (10889, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p5573 (.cons p10889 .nil))))) (by decide +kernel)
private theorem row26843 : Covered 26843 26844 :=
  one (certified_pair (j:=26843) (d:=549) p11530034333 p11530035431 (by decide +kernel))
private theorem p388481 : Nat.Prime 388481 :=
  certified_prime (a:=6) (f:=[(2, 7), (5, 1), (607, 1)]) (.cons p2 (.cons p5 (.cons p607 .nil))) (by decide +kernel)
private theorem p11530893043 : Nat.Prime 11530893043 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 1), (3, 2), (17, 1), (97, 1), (388481, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p97 (.cons p388481 .nil))))) (by decide +kernel)
private theorem p967 : Nat.Prime 967 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 .nil)))) (by decide +kernel)
private theorem p11530894801 : Nat.Prime 11530894801 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 4), (3, 1), (5, 2), (19, 1), (523, 1), (967, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p523 (.cons p967 .nil)))))) (by decide +kernel)
private theorem row26844 : Covered 26844 26845 :=
  one (certified_pair (j:=26844) (d:=879) p11530893043 p11530894801 (by decide +kernel))
private theorem p74797 : Nat.Prime 74797 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (23, 1), (271, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p271 .nil)))) (by decide +kernel)
private theorem p11531752679 : Nat.Prime 11531752679 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 1), (157, 1), (491, 1), (74797, 1)]) (.cons p2 (.cons p157 (.cons p491 (.cons p74797 .nil)))) (by decide +kernel)
private theorem p1171 : Nat.Prime 1171 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p7027 : Nat.Prime 7027 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1171, 1)]) (.cons p2 (.cons p3 (.cons p1171 .nil))) (by decide +kernel)
private theorem p70271 : Nat.Prime 70271 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (7027, 1)]) (.cons p2 (.cons p5 (.cons p7027 .nil))) (by decide +kernel)
private theorem p10259567 : Nat.Prime 10259567 :=
  certified_prime (a:=5) (f:=[(2, 1), (73, 1), (70271, 1)]) (.cons p2 (.cons p73 (.cons p70271 .nil))) (by decide +kernel)
private theorem p11531753309 : Nat.Prime 11531753309 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (281, 1), (10259567, 1)]) (.cons p2 (.cons p281 (.cons p10259567 .nil))) (by decide +kernel)
private theorem row26845 : Covered 26845 26846 :=
  one (certified_pair (j:=26845) (d:=315) p11531752679 p11531753309 (by decide +kernel))
private theorem p2203 : Nat.Prime 2203 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (367, 1)]) (.cons p2 (.cons p3 (.cons p367 .nil))) (by decide +kernel)
private theorem p22031 : Nat.Prime 22031 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (2203, 1)]) (.cons p2 (.cons p5 (.cons p2203 .nil))) (by decide +kernel)
private theorem p8179 : Nat.Prime 8179 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (29, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p47 .nil)))) (by decide +kernel)
private theorem p32717 : Nat.Prime 32717 :=
  certified_prime (a:=2) (f:=[(2, 2), (8179, 1)]) (.cons p2 (.cons p8179 .nil)) (by decide +kernel)
private theorem p11532611633 : Nat.Prime 11532611633 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (22031, 1), (32717, 1)]) (.cons p2 (.cons p22031 (.cons p32717 .nil))) (by decide +kernel)
private theorem p189881 : Nat.Prime 189881 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (47, 1), (101, 1)]) (.cons p2 (.cons p5 (.cons p47 (.cons p101 .nil)))) (by decide +kernel)
private theorem p78990497 : Nat.Prime 78990497 :=
  certified_prime (a:=3) (f:=[(2, 5), (13, 1), (189881, 1)]) (.cons p2 (.cons p13 (.cons p189881 .nil))) (by decide +kernel)
private theorem p11532612563 : Nat.Prime 11532612563 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (73, 1), (78990497, 1)]) (.cons p2 (.cons p73 (.cons p78990497 .nil))) (by decide +kernel)
private theorem row26846 : Covered 26846 26847 :=
  one (certified_pair (j:=26846) (d:=465) p11532611633 p11532612563 (by decide +kernel))
private theorem p207541 : Nat.Prime 207541 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (1153, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1153 .nil)))) (by decide +kernel)
private theorem p4565903 : Nat.Prime 4565903 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (207541, 1)]) (.cons p2 (.cons p11 (.cons p207541 .nil))) (by decide +kernel)
private theorem p11533470979 : Nat.Prime 11533470979 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (421, 1), (4565903, 1)]) (.cons p2 (.cons p3 (.cons p421 (.cons p4565903 .nil)))) (by decide +kernel)
private theorem p65011 : Nat.Prime 65011 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (197, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p197 .nil))))) (by decide +kernel)
private theorem p11533471489 : Nat.Prime 11533471489 :=
  certified_prime_with_fuel (fuel:=34) (a:=17) (f:=[(2, 8), (3, 2), (7, 1), (11, 1), (65011, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p65011 .nil))))) (by decide +kernel)
private theorem row26847 : Covered 26847 26848 :=
  one (certified_pair (j:=26847) (d:=255) p11533470979 p11533471489 (by decide +kernel))
private theorem p11534330303 : Nat.Prime 11534330303 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (11, 1), (61, 1), (1931, 1), (4451, 1)]) (.cons p2 (.cons p11 (.cons p61 (.cons p1931 (.cons p4451 .nil))))) (by decide +kernel)
private theorem p11534330501 : Nat.Prime 11534330501 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 2), (5, 3), (7, 2), (11, 1), (127, 1), (337, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p127 (.cons p337 .nil)))))) (by decide +kernel)
private theorem row26848 : Covered 26848 26849 :=
  one (certified_pair (j:=26848) (d:=99) p11534330303 p11534330501 (by decide +kernel))
private theorem p9649 : Nat.Prime 9649 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 2), (67, 1)]) (.cons p2 (.cons p3 (.cons p67 .nil))) (by decide +kernel)
private theorem p4033283 : Nat.Prime 4033283 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (19, 1), (9649, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p9649 .nil)))) (by decide +kernel)
private theorem p5767594691 : Nat.Prime 5767594691 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (13, 1), (4033283, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p13 (.cons p4033283 .nil))))) (by decide +kernel)
private theorem p11535189383 : Nat.Prime 11535189383 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (5767594691, 1)]) (.cons p2 (.cons p5767594691 .nil)) (by decide +kernel)
private theorem p11535189821 : Nat.Prime 11535189821 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (11, 1), (1783, 1), (4201, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p1783 (.cons p4201 .nil)))))) (by decide +kernel)
private theorem row26849 : Covered 26849 26850 :=
  one (certified_pair (j:=26849) (d:=219) p11535189383 p11535189821 (by decide +kernel))
private theorem p160222897 : Nat.Prime 160222897 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (19, 1), (157, 1), (373, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p157 (.cons p373 .nil))))) (by decide +kernel)
private theorem p961337383 : Nat.Prime 961337383 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (160222897, 1)]) (.cons p2 (.cons p3 (.cons p160222897 .nil))) (by decide +kernel)
private theorem p11536048597 : Nat.Prime 11536048597 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (961337383, 1)]) (.cons p2 (.cons p3 (.cons p961337383 .nil))) (by decide +kernel)
private theorem p38069 : Nat.Prime 38069 :=
  certified_prime (a:=2) (f:=[(2, 2), (31, 1), (307, 1)]) (.cons p2 (.cons p31 (.cons p307 .nil))) (by decide +kernel)
private theorem p11536049071 : Nat.Prime 11536049071 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (7, 1), (13, 1), (37, 1), (38069, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 (.cons p37 (.cons p38069 .nil))))))) (by decide +kernel)
private theorem row26850 : Covered 26850 26851 :=
  one (certified_pair (j:=26850) (d:=237) p11536048597 p11536049071 (by decide +kernel))
private theorem p359719 : Nat.Prime 359719 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (167, 1), (359, 1)]) (.cons p2 (.cons p3 (.cons p167 (.cons p359 .nil)))) (by decide +kernel)
private theorem p303602837 : Nat.Prime 303602837 :=
  certified_prime (a:=2) (f:=[(2, 2), (211, 1), (359719, 1)]) (.cons p2 (.cons p211 (.cons p359719 .nil))) (by decide +kernel)
private theorem p11536907807 : Nat.Prime 11536907807 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (19, 1), (303602837, 1)]) (.cons p2 (.cons p19 (.cons p303602837 .nil))) (by decide +kernel)
private theorem p5791 : Nat.Prime 5791 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (193, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p193 .nil)))) (by decide +kernel)
private theorem p92657 : Nat.Prime 92657 :=
  certified_prime (a:=3) (f:=[(2, 4), (5791, 1)]) (.cons p2 (.cons p5791 .nil)) (by decide +kernel)
private theorem p2884227097 : Nat.Prime 2884227097 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (1297, 1), (92657, 1)]) (.cons p2 (.cons p3 (.cons p1297 (.cons p92657 .nil)))) (by decide +kernel)
private theorem p11536908389 : Nat.Prime 11536908389 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (2884227097, 1)]) (.cons p2 (.cons p2884227097 .nil)) (by decide +kernel)
private theorem row26851 : Covered 26851 26852 :=
  one (certified_pair (j:=26851) (d:=291) p11536907807 p11536908389 (by decide +kernel))
private theorem p282097 : Nat.Prime 282097 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 3), (653, 1)]) (.cons p2 (.cons p3 (.cons p653 .nil))) (by decide +kernel)
private theorem p11537767301 : Nat.Prime 11537767301 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 2), (409, 1), (282097, 1)]) (.cons p2 (.cons p5 (.cons p409 (.cons p282097 .nil)))) (by decide +kernel)
private theorem p407177 : Nat.Prime 407177 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (11, 1), (661, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p661 .nil)))) (by decide +kernel)
private theorem p824126249 : Nat.Prime 824126249 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (23, 1), (407177, 1)]) (.cons p2 (.cons p11 (.cons p23 (.cons p407177 .nil)))) (by decide +kernel)
private theorem p11537767487 : Nat.Prime 11537767487 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 1), (824126249, 1)]) (.cons p2 (.cons p7 (.cons p824126249 .nil))) (by decide +kernel)
private theorem row26852 : Covered 26852 26853 :=
  one (certified_pair (j:=26852) (d:=93) p11537767301 p11537767487 (by decide +kernel))
private theorem p97151 : Nat.Prime 97151 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 2), (29, 1), (67, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p67 .nil)))) (by decide +kernel)
private theorem p11538624271 : Nat.Prime 11538624271 :=
  certified_prime_with_fuel (fuel:=34) (a:=15) (f:=[(2, 1), (3, 1), (5, 1), (37, 1), (107, 1), (97151, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 (.cons p107 (.cons p97151 .nil)))))) (by decide +kernel)
private theorem p726797 : Nat.Prime 726797 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (101, 1), (257, 1)]) (.cons p2 (.cons p7 (.cons p101 (.cons p257 .nil)))) (by decide +kernel)
private theorem p11538629173 : Nat.Prime 11538629173 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 2), (3, 4), (7, 2), (726797, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p726797 .nil)))) (by decide +kernel)
private theorem row26853 : Covered 26853 26854 :=
  one (certified_pair (j:=26853) (d:=2451) p11538624271 p11538629173 (by decide +kernel))
private theorem p7549 : Nat.Prime 7549 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (17, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p37 .nil)))) (by decide +kernel)
private theorem p30197 : Nat.Prime 30197 :=
  certified_prime (a:=2) (f:=[(2, 2), (7549, 1)]) (.cons p2 (.cons p7549 .nil)) (by decide +kernel)
private theorem p2717731 : Nat.Prime 2717731 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (30197, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p30197 .nil)))) (by decide +kernel)
private theorem p11539485827 : Nat.Prime 11539485827 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (11, 1), (193, 1), (2717731, 1)]) (.cons p2 (.cons p11 (.cons p193 (.cons p2717731 .nil)))) (by decide +kernel)
private theorem p6673 : Nat.Prime 6673 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p139 .nil))) (by decide +kernel)
private theorem p12878891 : Nat.Prime 12878891 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (193, 1), (6673, 1)]) (.cons p2 (.cons p5 (.cons p193 (.cons p6673 .nil)))) (by decide +kernel)
private theorem p11539486337 : Nat.Prime 11539486337 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 7), (7, 1), (12878891, 1)]) (.cons p2 (.cons p7 (.cons p12878891 .nil))) (by decide +kernel)
private theorem row26854 : Covered 26854 26855 :=
  one (certified_pair (j:=26854) (d:=255) p11539485827 p11539486337 (by decide +kernel))
private theorem p8599363 : Nat.Prime 8599363 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (19, 1), (241, 1), (313, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p241 (.cons p313 .nil))))) (by decide +kernel)
private theorem p11540345147 : Nat.Prime 11540345147 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (11, 1), (61, 1), (8599363, 1)]) (.cons p2 (.cons p11 (.cons p61 (.cons p8599363 .nil)))) (by decide +kernel)
private theorem p57701729 : Nat.Prime 57701729 :=
  certified_prime (a:=3) (f:=[(2, 5), (7, 1), (173, 1), (1489, 1)]) (.cons p2 (.cons p7 (.cons p173 (.cons p1489 .nil)))) (by decide +kernel)
private theorem p11540345801 : Nat.Prime 11540345801 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 3), (5, 2), (57701729, 1)]) (.cons p2 (.cons p5 (.cons p57701729 .nil))) (by decide +kernel)
private theorem row26855 : Covered 26855 26856 :=
  one (certified_pair (j:=26855) (d:=327) p11540345147 p11540345801 (by decide +kernel))
private theorem p43716683 : Nat.Prime 43716683 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (887, 1), (1297, 1)]) (.cons p2 (.cons p19 (.cons p887 (.cons p1297 .nil)))) (by decide +kernel)
private theorem p11541204313 : Nat.Prime 11541204313 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (3, 1), (11, 1), (43716683, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p43716683 .nil)))) (by decide +kernel)
private theorem p38083 : Nat.Prime 38083 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (577, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p577 .nil)))) (by decide +kernel)
private theorem p11541205483 : Nat.Prime 11541205483 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (53, 1), (953, 1), (38083, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p953 (.cons p38083 .nil))))) (by decide +kernel)
private theorem row26856 : Covered 26856 26857 :=
  one (certified_pair (j:=26856) (d:=585) p11541204313 p11541205483 (by decide +kernel))
private theorem p38333 : Nat.Prime 38333 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (37, 2)]) (.cons p2 (.cons p7 (.cons p37 .nil))) (by decide +kernel)
private theorem p76667 : Nat.Prime 76667 :=
  certified_prime (a:=2) (f:=[(2, 1), (38333, 1)]) (.cons p2 (.cons p38333 .nil)) (by decide +kernel)
private theorem p11542063517 : Nat.Prime 11542063517 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (61, 1), (617, 1), (76667, 1)]) (.cons p2 (.cons p61 (.cons p617 (.cons p76667 .nil)))) (by decide +kernel)
private theorem p11717 : Nat.Prime 11717 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (101, 1)]) (.cons p2 (.cons p29 (.cons p101 .nil))) (by decide +kernel)
private theorem p1759 : Nat.Prime 1759 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (293, 1)]) (.cons p2 (.cons p3 (.cons p293 .nil))) (by decide +kernel)
private theorem p49253 : Nat.Prime 49253 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (1759, 1)]) (.cons p2 (.cons p7 (.cons p1759 .nil))) (by decide +kernel)
private theorem p98507 : Nat.Prime 98507 :=
  certified_prime (a:=2) (f:=[(2, 1), (49253, 1)]) (.cons p2 (.cons p49253 .nil)) (by decide +kernel)
private theorem p11542065191 : Nat.Prime 11542065191 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 1), (5, 1), (11717, 1), (98507, 1)]) (.cons p2 (.cons p5 (.cons p11717 (.cons p98507 .nil)))) (by decide +kernel)
private theorem row26857 : Covered 26857 26858 :=
  one (certified_pair (j:=26857) (d:=837) p11542063517 p11542065191 (by decide +kernel))
private theorem p601 : Nat.Prime 601 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p6011 : Nat.Prime 6011 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (601, 1)]) (.cons p2 (.cons p5 (.cons p601 .nil))) (by decide +kernel)
private theorem p33361051 : Nat.Prime 33361051 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (37, 1), (6011, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 (.cons p6011 .nil))))) (by decide +kernel)
private theorem p11542923647 : Nat.Prime 11542923647 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 1), (173, 1), (33361051, 1)]) (.cons p2 (.cons p173 (.cons p33361051 .nil))) (by decide +kernel)
private theorem p16417 : Nat.Prime 16417 :=
  certified_prime (a:=10) (f:=[(2, 5), (3, 3), (19, 1)]) (.cons p2 (.cons p3 (.cons p19 .nil))) (by decide +kernel)
private theorem p25111 : Nat.Prime 25111 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (5, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 .nil)))) (by decide +kernel)
private theorem p11542924037 : Nat.Prime 11542924037 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (16417, 1), (25111, 1)]) (.cons p2 (.cons p7 (.cons p16417 (.cons p25111 .nil)))) (by decide +kernel)
private theorem row26858 : Covered 26858 26859 :=
  one (certified_pair (j:=26858) (d:=195) p11542923647 p11542924037 (by decide +kernel))
private theorem p3739 : Nat.Prime 3739 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (7, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p89 .nil)))) (by decide +kernel)
private theorem p14957 : Nat.Prime 14957 :=
  certified_prime (a:=2) (f:=[(2, 2), (3739, 1)]) (.cons p2 (.cons p3739 .nil)) (by decide +kernel)
private theorem p11543782687 : Nat.Prime 11543782687 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (307, 1), (419, 1), (14957, 1)]) (.cons p2 (.cons p3 (.cons p307 (.cons p419 (.cons p14957 .nil))))) (by decide +kernel)
private theorem p961982003 : Nat.Prime 961982003 :=
  certified_prime (a:=5) (f:=[(2, 1), (107, 1), (337, 1), (13339, 1)]) (.cons p2 (.cons p107 (.cons p337 (.cons p13339 .nil)))) (by decide +kernel)
private theorem p11543784037 : Nat.Prime 11543784037 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (961982003, 1)]) (.cons p2 (.cons p3 (.cons p961982003 .nil))) (by decide +kernel)
private theorem row26859 : Covered 26859 26860 :=
  one (certified_pair (j:=26859) (d:=675) p11543782687 p11543784037 (by decide +kernel))
private theorem p1109 : Nat.Prime 1109 :=
  certified_prime (a:=2) (f:=[(2, 2), (277, 1)]) (.cons p2 (.cons p277 .nil)) (by decide +kernel)
private theorem p19963 : Nat.Prime 19963 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (1109, 1)]) (.cons p2 (.cons p3 (.cons p1109 .nil))) (by decide +kernel)
private theorem p5783 : Nat.Prime 5783 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 2), (59, 1)]) (.cons p2 (.cons p7 (.cons p59 .nil))) (by decide +kernel)
private theorem p289151 : Nat.Prime 289151 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (5783, 1)]) (.cons p2 (.cons p5 (.cons p5783 .nil))) (by decide +kernel)
private theorem p11544642827 : Nat.Prime 11544642827 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (19963, 1), (289151, 1)]) (.cons p2 (.cons p19963 (.cons p289151 .nil))) (by decide +kernel)
private theorem p45631 : Nat.Prime 45631 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 3), (5, 1), (13, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p11544643001 : Nat.Prime 11544643001 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 3), (11, 1), (23, 1), (45631, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p23 (.cons p45631 .nil))))) (by decide +kernel)
private theorem row26860 : Covered 26860 26861 :=
  one (certified_pair (j:=26860) (d:=87) p11544642827 p11544643001 (by decide +kernel))
private theorem p26699 : Nat.Prime 26699 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (1907, 1)]) (.cons p2 (.cons p7 (.cons p1907 .nil))) (by decide +kernel)
private theorem p412339357 : Nat.Prime 412339357 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 3), (11, 1), (13, 1), (26699, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p26699 .nil))))) (by decide +kernel)
private theorem p11545501997 : Nat.Prime 11545501997 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (412339357, 1)]) (.cons p2 (.cons p7 (.cons p412339357 .nil))) (by decide +kernel)
private theorem p2306333 : Nat.Prime 2306333 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 3), (41, 2)]) (.cons p2 (.cons p7 (.cons p41 .nil))) (by decide +kernel)
private theorem p11545502999 : Nat.Prime 11545502999 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (2503, 1), (2306333, 1)]) (.cons p2 (.cons p2503 (.cons p2306333 .nil))) (by decide +kernel)
private theorem row26861 : Covered 26861 26862 :=
  one (certified_pair (j:=26861) (d:=501) p11545501997 p11545502999 (by decide +kernel))
private theorem p3181 : Nat.Prime 3181 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (5, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p53 .nil)))) (by decide +kernel)
private theorem p11546361991 : Nat.Prime 11546361991 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (31, 1), (1301, 1), (3181, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 (.cons p1301 (.cons p3181 .nil)))))) (by decide +kernel)
private theorem p11546362237 : Nat.Prime 11546362237 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 2), (3, 1), (43, 1), (79, 1), (149, 1), (1901, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p79 (.cons p149 (.cons p1901 .nil)))))) (by decide +kernel)
private theorem row26862 : Covered 26862 26863 :=
  one (certified_pair (j:=26862) (d:=123) p11546361991 p11546362237 (by decide +kernel))
private theorem p290657 : Nat.Prime 290657 :=
  certified_prime (a:=3) (f:=[(2, 5), (31, 1), (293, 1)]) (.cons p2 (.cons p31 (.cons p293 .nil))) (by decide +kernel)
private theorem p11547221297 : Nat.Prime 11547221297 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (13, 1), (191, 1), (290657, 1)]) (.cons p2 (.cons p13 (.cons p191 (.cons p290657 .nil)))) (by decide +kernel)
private theorem p14633 : Nat.Prime 14633 :=
  certified_prime (a:=3) (f:=[(2, 3), (31, 1), (59, 1)]) (.cons p2 (.cons p31 (.cons p59 .nil))) (by decide +kernel)
private theorem p11547222227 : Nat.Prime 11547222227 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (571, 1), (691, 1), (14633, 1)]) (.cons p2 (.cons p571 (.cons p691 (.cons p14633 .nil)))) (by decide +kernel)
private theorem row26863 : Covered 26863 26864 :=
  one (certified_pair (j:=26863) (d:=465) p11547221297 p11547222227 (by decide +kernel))
private theorem p383 : Nat.Prime 383 :=
  certified_prime (a:=5) (f:=[(2, 1), (191, 1)]) (.cons p2 (.cons p191 .nil)) (by decide +kernel)
private theorem p32491 : Nat.Prime 32491 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (19, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p5774040593 : Nat.Prime 5774040593 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (29, 1), (383, 1), (32491, 1)]) (.cons p2 (.cons p29 (.cons p383 (.cons p32491 .nil)))) (by decide +kernel)
private theorem p11548081187 : Nat.Prime 11548081187 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5774040593, 1)]) (.cons p2 (.cons p5774040593 .nil)) (by decide +kernel)
private theorem p25229 : Nat.Prime 25229 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (17, 1), (53, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p53 .nil)))) (by decide +kernel)
private theorem p201833 : Nat.Prime 201833 :=
  certified_prime (a:=3) (f:=[(2, 3), (25229, 1)]) (.cons p2 (.cons p25229 .nil)) (by decide +kernel)
private theorem p2421997 : Nat.Prime 2421997 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (201833, 1)]) (.cons p2 (.cons p3 (.cons p201833 .nil))) (by decide +kernel)
private theorem p11548081697 : Nat.Prime 11548081697 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (149, 1), (2421997, 1)]) (.cons p2 (.cons p149 (.cons p2421997 .nil))) (by decide +kernel)
private theorem row26864 : Covered 26864 26865 :=
  one (certified_pair (j:=26864) (d:=255) p11548081187 p11548081697 (by decide +kernel))
private theorem p17909 : Nat.Prime 17909 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 2), (37, 1)]) (.cons p2 (.cons p11 (.cons p37 .nil))) (by decide +kernel)
private theorem p91658263 : Nat.Prime 91658263 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (853, 1), (17909, 1)]) (.cons p2 (.cons p3 (.cons p853 (.cons p17909 .nil)))) (by decide +kernel)
private theorem p11548941139 : Nat.Prime 11548941139 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (91658263, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p91658263 .nil)))) (by decide +kernel)
private theorem p2239 : Nat.Prime 2239 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (373, 1)]) (.cons p2 (.cons p3 (.cons p373 .nil))) (by decide +kernel)
private theorem p240602941 : Nat.Prime 240602941 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (5, 1), (199, 1), (2239, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p199 (.cons p2239 .nil))))) (by decide +kernel)
private theorem p11548941169 : Nat.Prime 11548941169 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 4), (3, 1), (240602941, 1)]) (.cons p2 (.cons p3 (.cons p240602941 .nil))) (by decide +kernel)
private theorem row26865 : Covered 26865 26866 :=
  one (certified_pair (j:=26865) (d:=15) p11548941139 p11548941169 (by decide +kernel))
private theorem p673 : Nat.Prime 673 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p269201 : Nat.Prime 269201 :=
  certified_prime (a:=6) (f:=[(2, 4), (5, 2), (673, 1)]) (.cons p2 (.cons p5 (.cons p673 .nil))) (by decide +kernel)
private theorem p16690463 : Nat.Prime 16690463 :=
  certified_prime (a:=5) (f:=[(2, 1), (31, 1), (269201, 1)]) (.cons p2 (.cons p31 (.cons p269201 .nil))) (by decide +kernel)
private theorem p11549800397 : Nat.Prime 11549800397 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (173, 1), (16690463, 1)]) (.cons p2 (.cons p173 (.cons p16690463 .nil))) (by decide +kernel)
private theorem p1709 : Nat.Prime 1709 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (61, 1)]) (.cons p2 (.cons p7 (.cons p61 .nil))) (by decide +kernel)
private theorem p21523 : Nat.Prime 21523 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (17, 1), (211, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p211 .nil)))) (by decide +kernel)
private theorem p11549801399 : Nat.Prime 11549801399 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (157, 1), (1709, 1), (21523, 1)]) (.cons p2 (.cons p157 (.cons p1709 (.cons p21523 .nil)))) (by decide +kernel)
private theorem row26866 : Covered 26866 26867 :=
  one (certified_pair (j:=26866) (d:=501) p11549800397 p11549801399 (by decide +kernel))
private theorem p70123 : Nat.Prime 70123 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (29, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p29 (.cons p31 .nil))))) (by decide +kernel)
private theorem p577533029 : Nat.Prime 577533029 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (71, 1), (70123, 1)]) (.cons p2 (.cons p29 (.cons p71 (.cons p70123 .nil)))) (by decide +kernel)
private theorem p11550660581 : Nat.Prime 11550660581 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (577533029, 1)]) (.cons p2 (.cons p5 (.cons p577533029 .nil))) (by decide +kernel)
private theorem p13215859 : Nat.Prime 13215859 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (31, 1), (41, 1), (1733, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p41 (.cons p1733 .nil))))) (by decide +kernel)
private theorem p11550660767 : Nat.Prime 11550660767 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (19, 1), (23, 1), (13215859, 1)]) (.cons p2 (.cons p19 (.cons p23 (.cons p13215859 .nil)))) (by decide +kernel)
private theorem row26867 : Covered 26867 26868 :=
  one (certified_pair (j:=26867) (d:=93) p11550660581 p11550660767 (by decide +kernel))
private theorem p16043777 : Nat.Prime 16043777 :=
  certified_prime (a:=3) (f:=[(2, 8), (7, 2), (1279, 1)]) (.cons p2 (.cons p7 (.cons p1279 .nil))) (by decide +kernel)
private theorem p128350217 : Nat.Prime 128350217 :=
  certified_prime (a:=3) (f:=[(2, 3), (16043777, 1)]) (.cons p2 (.cons p16043777 .nil)) (by decide +kernel)
private theorem p11551519531 : Nat.Prime 11551519531 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 1), (3, 2), (5, 1), (128350217, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p128350217 .nil)))) (by decide +kernel)
private theorem p43755763 : Nat.Prime 43755763 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (73, 1), (283, 1), (353, 1)]) (.cons p2 (.cons p3 (.cons p73 (.cons p283 (.cons p353 .nil))))) (by decide +kernel)
private theorem p11551521433 : Nat.Prime 11551521433 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (3, 1), (11, 1), (43755763, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p43755763 .nil)))) (by decide +kernel)
private theorem row26868 : Covered 26868 26869 :=
  one (certified_pair (j:=26868) (d:=951) p11551519531 p11551521433 (by decide +kernel))
private theorem p11552380001 : Nat.Prime 11552380001 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 5), (5, 4), (7, 1), (19, 1), (43, 1), (101, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p19 (.cons p43 (.cons p101 .nil)))))) (by decide +kernel)
private theorem p140893 : Nat.Prime 140893 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (59, 1), (199, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p199 .nil)))) (by decide +kernel)
private theorem p11552380643 : Nat.Prime 11552380643 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (11, 1), (3727, 1), (140893, 1)]) (.cons p2 (.cons p11 (.cons p3727 (.cons p140893 .nil)))) (by decide +kernel)
private theorem row26869 : Covered 26869 26870 :=
  one (certified_pair (j:=26869) (d:=321) p11552380001 p11552380643 (by decide +kernel))
private theorem p5227 : Nat.Prime 5227 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p67 .nil)))) (by decide +kernel)
private theorem p7453703 : Nat.Prime 7453703 :=
  certified_prime (a:=5) (f:=[(2, 1), (23, 1), (31, 1), (5227, 1)]) (.cons p2 (.cons p23 (.cons p31 (.cons p5227 .nil)))) (by decide +kernel)
private theorem p11553239651 : Nat.Prime 11553239651 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (5, 2), (31, 1), (7453703, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p7453703 .nil)))) (by decide +kernel)
private theorem p1372771 : Nat.Prime 1372771 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (7, 1), (2179, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p2179 .nil))))) (by decide +kernel)
private theorem p11553240737 : Nat.Prime 11553240737 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (263, 1), (1372771, 1)]) (.cons p2 (.cons p263 (.cons p1372771 .nil))) (by decide +kernel)
private theorem row26870 : Covered 26870 26871 :=
  one (certified_pair (j:=26870) (d:=543) p11553239651 p11553240737 (by decide +kernel))
private theorem p1327 : Nat.Prime 1327 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 .nil)))) (by decide +kernel)
private theorem p5309 : Nat.Prime 5309 :=
  certified_prime (a:=2) (f:=[(2, 2), (1327, 1)]) (.cons p2 (.cons p1327 .nil)) (by decide +kernel)
private theorem p42473 : Nat.Prime 42473 :=
  certified_prime (a:=3) (f:=[(2, 3), (5309, 1)]) (.cons p2 (.cons p5309 .nil)) (by decide +kernel)
private theorem p11554100083 : Nat.Prime 11554100083 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (17, 1), (127, 1), (42473, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p127 (.cons p42473 .nil)))))) (by decide +kernel)
private theorem p4951 : Nat.Prime 4951 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p89119 : Nat.Prime 89119 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (4951, 1)]) (.cons p2 (.cons p3 (.cons p4951 .nil))) (by decide +kernel)
private theorem p11554100113 : Nat.Prime 11554100113 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 4), (3, 1), (37, 1), (73, 1), (89119, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p73 (.cons p89119 .nil))))) (by decide +kernel)
private theorem row26871 : Covered 26871 26872 :=
  one (certified_pair (j:=26871) (d:=15) p11554100083 p11554100113 (by decide +kernel))
private theorem p48337 : Nat.Prime 48337 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 1), (19, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p53 .nil)))) (by decide +kernel)
private theorem p11554959851 : Nat.Prime 11554959851 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 2), (7, 1), (683, 1), (48337, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p683 (.cons p48337 .nil))))) (by decide +kernel)
private theorem p4091 : Nat.Prime 4091 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (409, 1)]) (.cons p2 (.cons p5 (.cons p409 .nil))) (by decide +kernel)
private theorem p24547 : Nat.Prime 24547 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (4091, 1)]) (.cons p2 (.cons p3 (.cons p4091 .nil))) (by decide +kernel)
private theorem p11554960217 : Nat.Prime 11554960217 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (29, 1), (2029, 1), (24547, 1)]) (.cons p2 (.cons p29 (.cons p2029 (.cons p24547 .nil)))) (by decide +kernel)
private theorem row26872 : Covered 26872 26873 :=
  one (certified_pair (j:=26872) (d:=183) p11554959851 p11554960217 (by decide +kernel))
private theorem p449 : Nat.Prime 449 :=
  certified_prime (a:=3) (f:=[(2, 6), (7, 1)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p792037 : Nat.Prime 792037 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (7, 2), (449, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p449 .nil)))) (by decide +kernel)
private theorem p11555819831 : Nat.Prime 11555819831 :=
  certified_prime_with_fuel (fuel:=34) (a:=17) (f:=[(2, 1), (5, 1), (1459, 1), (792037, 1)]) (.cons p2 (.cons p5 (.cons p1459 (.cons p792037 .nil)))) (by decide +kernel)
private theorem p28087 : Nat.Prime 28087 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (31, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p151 .nil)))) (by decide +kernel)
private theorem p112349 : Nat.Prime 112349 :=
  certified_prime (a:=2) (f:=[(2, 2), (28087, 1)]) (.cons p2 (.cons p28087 .nil)) (by decide +kernel)
private theorem p224699 : Nat.Prime 224699 :=
  certified_prime (a:=2) (f:=[(2, 1), (112349, 1)]) (.cons p2 (.cons p112349 .nil)) (by decide +kernel)
private theorem p11555820173 : Nat.Prime 11555820173 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (13, 1), (23, 1), (43, 1), (224699, 1)]) (.cons p2 (.cons p13 (.cons p23 (.cons p43 (.cons p224699 .nil))))) (by decide +kernel)
private theorem row26873 : Covered 26873 26874 :=
  one (certified_pair (j:=26873) (d:=171) p11555819831 p11555820173 (by decide +kernel))
private theorem p7451 : Nat.Prime 7451 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (149, 1)]) (.cons p2 (.cons p5 (.cons p149 .nil))) (by decide +kernel)
private theorem p160509443 : Nat.Prime 160509443 :=
  certified_prime (a:=2) (f:=[(2, 1), (7451, 1), (10771, 1)]) (.cons p2 (.cons p7451 (.cons p10771 .nil))) (by decide +kernel)
private theorem p1926113317 : Nat.Prime 1926113317 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (160509443, 1)]) (.cons p2 (.cons p3 (.cons p160509443 .nil))) (by decide +kernel)
private theorem p11556679903 : Nat.Prime 11556679903 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (3, 1), (1926113317, 1)]) (.cons p2 (.cons p3 (.cons p1926113317 .nil))) (by decide +kernel)
private theorem p275159 : Nat.Prime 275159 :=
  certified_prime (a:=11) (f:=[(2, 1), (13, 1), (19, 1), (557, 1)]) (.cons p2 (.cons p13 (.cons p19 (.cons p557 .nil)))) (by decide +kernel)
private theorem p5503181 : Nat.Prime 5503181 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (275159, 1)]) (.cons p2 (.cons p5 (.cons p275159 .nil))) (by decide +kernel)
private theorem p11556680101 : Nat.Prime 11556680101 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 2), (3, 1), (5, 2), (7, 1), (5503181, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p5503181 .nil))))) (by decide +kernel)
private theorem row26874 : Covered 26874 26875 :=
  one (certified_pair (j:=26874) (d:=99) p11556679903 p11556680101 (by decide +kernel))
private theorem p34429 : Nat.Prime 34429 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (19, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p151 .nil)))) (by decide +kernel)
private theorem p11557539869 : Nat.Prime 11557539869 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (19, 1), (631, 1), (34429, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p631 (.cons p34429 .nil))))) (by decide +kernel)
private theorem p23059 : Nat.Prime 23059 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (7, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p61 .nil)))) (by decide +kernel)
private theorem p25457137 : Nat.Prime 25457137 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (23, 1), (23059, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p23059 .nil)))) (by decide +kernel)
private theorem p11557540199 : Nat.Prime 11557540199 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (227, 1), (25457137, 1)]) (.cons p2 (.cons p227 (.cons p25457137 .nil))) (by decide +kernel)
private theorem row26875 : Covered 26875 26876 :=
  one (certified_pair (j:=26875) (d:=165) p11557539869 p11557540199 (by decide +kernel))
private theorem p56681 : Nat.Prime 56681 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (13, 1), (109, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p109 .nil)))) (by decide +kernel)
private theorem p1133621 : Nat.Prime 1133621 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (56681, 1)]) (.cons p2 (.cons p5 (.cons p56681 .nil))) (by decide +kernel)
private theorem p11558399717 : Nat.Prime 11558399717 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (2549, 1), (1133621, 1)]) (.cons p2 (.cons p2549 (.cons p1133621 .nil))) (by decide +kernel)
private theorem p829 : Nat.Prime 829 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p2273 : Nat.Prime 2273 :=
  certified_prime (a:=3) (f:=[(2, 5), (71, 1)]) (.cons p2 (.cons p71 .nil)) (by decide +kernel)
private theorem p3067 : Nat.Prime 3067 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p73 .nil)))) (by decide +kernel)
private theorem p11558400479 : Nat.Prime 11558400479 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 1), (829, 1), (2273, 1), (3067, 1)]) (.cons p2 (.cons p829 (.cons p2273 (.cons p3067 .nil)))) (by decide +kernel)
private theorem row26876 : Covered 26876 26877 :=
  one (certified_pair (j:=26876) (d:=381) p11558399717 p11558400479 (by decide +kernel))
private theorem p11559260161 : Nat.Prime 11559260161 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 12), (3, 2), (5, 1), (7, 1), (17, 2), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p17 (.cons p31 .nil)))))) (by decide +kernel)
private theorem p1721 : Nat.Prime 1721 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p43 .nil))) (by decide +kernel)
private theorem p34421 : Nat.Prime 34421 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (1721, 1)]) (.cons p2 (.cons p5 (.cons p1721 .nil))) (by decide +kernel)
private theorem p1926543371 : Nat.Prime 1926543371 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (29, 1), (193, 1), (34421, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p193 (.cons p34421 .nil))))) (by decide +kernel)
private theorem p11559260227 : Nat.Prime 11559260227 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (1926543371, 1)]) (.cons p2 (.cons p3 (.cons p1926543371 .nil))) (by decide +kernel)
private theorem row26877 : Covered 26877 26878 :=
  one (certified_pair (j:=26877) (d:=33) p11559260161 p11559260227 (by decide +kernel))
private theorem p17669 : Nat.Prime 17669 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (631, 1)]) (.cons p2 (.cons p7 (.cons p631 .nil))) (by decide +kernel)
private theorem p32713 : Nat.Prime 32713 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (29, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p47 .nil)))) (by decide +kernel)
private theorem p11560119941 : Nat.Prime 11560119941 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 2), (5, 1), (17669, 1), (32713, 1)]) (.cons p2 (.cons p5 (.cons p17669 (.cons p32713 .nil)))) (by decide +kernel)
private theorem p89317 : Nat.Prime 89317 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (827, 1)]) (.cons p2 (.cons p3 (.cons p827 .nil))) (by decide +kernel)
private theorem p444620027 : Nat.Prime 444620027 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (131, 1), (89317, 1)]) (.cons p2 (.cons p19 (.cons p131 (.cons p89317 .nil)))) (by decide +kernel)
private theorem p11560120703 : Nat.Prime 11560120703 :=
  certified_prime_with_fuel (fuel:=34) (a:=17) (f:=[(2, 1), (13, 1), (444620027, 1)]) (.cons p2 (.cons p13 (.cons p444620027 .nil))) (by decide +kernel)
private theorem row26878 : Covered 26878 26879 :=
  one (certified_pair (j:=26878) (d:=381) p11560119941 p11560120703 (by decide +kernel))
private theorem p15391 : Nat.Prime 15391 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 4), (5, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p15649 : Nat.Prime 15649 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 1), (163, 1)]) (.cons p2 (.cons p3 (.cons p163 .nil))) (by decide +kernel)
private theorem p2890245109 : Nat.Prime 2890245109 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (15391, 1), (15649, 1)]) (.cons p2 (.cons p3 (.cons p15391 (.cons p15649 .nil)))) (by decide +kernel)
private theorem p11560980437 : Nat.Prime 11560980437 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (2890245109, 1)]) (.cons p2 (.cons p2890245109 .nil)) (by decide +kernel)
private theorem p18371 : Nat.Prime 18371 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (11, 1), (167, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p167 .nil)))) (by decide +kernel)
private theorem p11560980527 : Nat.Prime 11560980527 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (17, 1), (83, 1), (223, 1), (18371, 1)]) (.cons p2 (.cons p17 (.cons p83 (.cons p223 (.cons p18371 .nil))))) (by decide +kernel)
private theorem row26879 : Covered 26879 26880 :=
  one (certified_pair (j:=26879) (d:=45) p11560980437 p11560980527 (by decide +kernel))
private theorem p12379 : Nat.Prime 12379 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (2063, 1)]) (.cons p2 (.cons p3 (.cons p2063 .nil))) (by decide +kernel)
private theorem p222823 : Nat.Prime 222823 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (12379, 1)]) (.cons p2 (.cons p3 (.cons p12379 .nil))) (by decide +kernel)
private theorem p20945363 : Nat.Prime 20945363 :=
  certified_prime (a:=2) (f:=[(2, 1), (47, 1), (222823, 1)]) (.cons p2 (.cons p47 (.cons p222823 .nil))) (by decide +kernel)
private theorem p11561840377 : Nat.Prime 11561840377 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (3, 1), (23, 1), (20945363, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p20945363 .nil)))) (by decide +kernel)
private theorem p2069 : Nat.Prime 2069 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (47, 1)]) (.cons p2 (.cons p11 (.cons p47 .nil))) (by decide +kernel)
private theorem p186271 : Nat.Prime 186271 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (887, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p887 .nil))))) (by decide +kernel)
private theorem p11561840971 : Nat.Prime 11561840971 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (2069, 1), (186271, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2069 (.cons p186271 .nil))))) (by decide +kernel)
private theorem row26880 : Covered 26880 26881 :=
  one (certified_pair (j:=26880) (d:=297) p11561840377 p11561840971 (by decide +kernel))
private theorem p324941 : Nat.Prime 324941 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (11, 1), (211, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p211 .nil))))) (by decide +kernel)
private theorem p41592449 : Nat.Prime 41592449 :=
  certified_prime (a:=3) (f:=[(2, 7), (324941, 1)]) (.cons p2 (.cons p324941 .nil)) (by decide +kernel)
private theorem p11562700823 : Nat.Prime 11562700823 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (139, 1), (41592449, 1)]) (.cons p2 (.cons p139 (.cons p41592449 .nil))) (by decide +kernel)
private theorem p3623 : Nat.Prime 3623 :=
  certified_prime (a:=5) (f:=[(2, 1), (1811, 1)]) (.cons p2 (.cons p1811 .nil)) (by decide +kernel)
private theorem p7247 : Nat.Prime 7247 :=
  certified_prime (a:=5) (f:=[(2, 1), (3623, 1)]) (.cons p2 (.cons p3623 .nil)) (by decide +kernel)
private theorem p57977 : Nat.Prime 57977 :=
  certified_prime (a:=3) (f:=[(2, 3), (7247, 1)]) (.cons p2 (.cons p7247 .nil)) (by decide +kernel)
private theorem p11562700973 : Nat.Prime 11562700973 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (73, 1), (683, 1), (57977, 1)]) (.cons p2 (.cons p73 (.cons p683 (.cons p57977 .nil)))) (by decide +kernel)
private theorem row26881 : Covered 26881 26882 :=
  one (certified_pair (j:=26881) (d:=75) p11562700823 p11562700973 (by decide +kernel))
private theorem p11563561 : Nat.Prime 11563561 :=
  certified_prime (a:=47) (f:=[(2, 3), (3, 4), (5, 1), (43, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43 (.cons p83 .nil))))) (by decide +kernel)
private theorem p11563561001 : Nat.Prime 11563561001 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 3), (5, 3), (11563561, 1)]) (.cons p2 (.cons p5 (.cons p11563561 .nil))) (by decide +kernel)
private theorem p11563561307 : Nat.Prime 11563561307 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (11, 1), (53, 1), (101, 1), (149, 1), (659, 1)]) (.cons p2 (.cons p11 (.cons p53 (.cons p101 (.cons p149 (.cons p659 .nil)))))) (by decide +kernel)
private theorem row26882 : Covered 26882 26883 :=
  one (certified_pair (j:=26882) (d:=153) p11563561001 p11563561307 (by decide +kernel))
private theorem p2969 : Nat.Prime 2969 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (53, 1)]) (.cons p2 (.cons p7 (.cons p53 .nil))) (by decide +kernel)
private theorem p963701773 : Nat.Prime 963701773 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (2459, 1), (2969, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p2459 (.cons p2969 .nil))))) (by decide +kernel)
private theorem p11564421277 : Nat.Prime 11564421277 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 2), (3, 1), (963701773, 1)]) (.cons p2 (.cons p3 (.cons p963701773 .nil))) (by decide +kernel)
private theorem p1289 : Nat.Prime 1289 :=
  certified_prime (a:=6) (f:=[(2, 3), (7, 1), (23, 1)]) (.cons p2 (.cons p7 (.cons p23 .nil))) (by decide +kernel)
private theorem p23203 : Nat.Prime 23203 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (1289, 1)]) (.cons p2 (.cons p3 (.cons p1289 .nil))) (by decide +kernel)
private theorem p27689 : Nat.Prime 27689 :=
  certified_prime (a:=3) (f:=[(2, 3), (3461, 1)]) (.cons p2 (.cons p3461 .nil)) (by decide +kernel)
private theorem p11564421607 : Nat.Prime 11564421607 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (3, 2), (23203, 1), (27689, 1)]) (.cons p2 (.cons p3 (.cons p23203 (.cons p27689 .nil)))) (by decide +kernel)
private theorem row26883 : Covered 26883 26884 :=
  one (certified_pair (j:=26883) (d:=165) p11564421277 p11564421607 (by decide +kernel))
private theorem p3373 : Nat.Prime 3373 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (281, 1)]) (.cons p2 (.cons p3 (.cons p281 .nil))) (by decide +kernel)
private theorem p4621 : Nat.Prime 4621 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 .nil))))) (by decide +kernel)
private theorem p11565281687 : Nat.Prime 11565281687 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 1), (53, 1), (3373, 1), (4621, 1)]) (.cons p2 (.cons p7 (.cons p53 (.cons p3373 (.cons p4621 .nil))))) (by decide +kernel)
private theorem p4481 : Nat.Prime 4481 :=
  certified_prime (a:=3) (f:=[(2, 7), (5, 1), (7, 1)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p152174761 : Nat.Prime 152174761 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (5, 1), (283, 1), (4481, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p283 (.cons p4481 .nil))))) (by decide +kernel)
private theorem p11565281837 : Nat.Prime 11565281837 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (19, 1), (152174761, 1)]) (.cons p2 (.cons p19 (.cons p152174761 .nil))) (by decide +kernel)
private theorem row26884 : Covered 26884 26885 :=
  one (certified_pair (j:=26884) (d:=75) p11565281687 p11565281837 (by decide +kernel))
private theorem p704393 : Nat.Prime 704393 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 2), (521, 1)]) (.cons p2 (.cons p13 (.cons p521 .nil))) (by decide +kernel)
private theorem p1408787 : Nat.Prime 1408787 :=
  certified_prime (a:=2) (f:=[(2, 1), (704393, 1)]) (.cons p2 (.cons p704393 .nil)) (by decide +kernel)
private theorem p11566141271 : Nat.Prime 11566141271 :=
  certified_prime_with_fuel (fuel:=34) (a:=22) (f:=[(2, 1), (5, 1), (821, 1), (1408787, 1)]) (.cons p2 (.cons p5 (.cons p821 (.cons p1408787 .nil)))) (by decide +kernel)
private theorem p8963 : Nat.Prime 8963 :=
  certified_prime (a:=2) (f:=[(2, 1), (4481, 1)]) (.cons p2 (.cons p4481 .nil)) (by decide +kernel)
private theorem p15380509 : Nat.Prime 15380509 :=
  certified_prime (a:=24) (f:=[(2, 2), (3, 1), (11, 1), (13, 1), (8963, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p8963 .nil))))) (by decide +kernel)
private theorem p61522037 : Nat.Prime 61522037 :=
  certified_prime (a:=2) (f:=[(2, 2), (15380509, 1)]) (.cons p2 (.cons p15380509 .nil)) (by decide +kernel)
private theorem p11566142957 : Nat.Prime 11566142957 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (47, 1), (61522037, 1)]) (.cons p2 (.cons p47 (.cons p61522037 .nil))) (by decide +kernel)
private theorem row26885 : Covered 26885 26886 :=
  one (certified_pair (j:=26885) (d:=843) p11566141271 p11566142957 (by decide +kernel))
private theorem p19477 : Nat.Prime 19477 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (541, 1)]) (.cons p2 (.cons p3 (.cons p541 .nil))) (by decide +kernel)
private theorem p275404781 : Nat.Prime 275404781 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (101, 1), (19477, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p101 (.cons p19477 .nil))))) (by decide +kernel)
private theorem p11567000803 : Nat.Prime 11567000803 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (275404781, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p275404781 .nil)))) (by decide +kernel)
private theorem p11567004193 : Nat.Prime 11567004193 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 5), (3, 2), (71, 1), (331, 1), (1709, 1)]) (.cons p2 (.cons p3 (.cons p71 (.cons p331 (.cons p1709 .nil))))) (by decide +kernel)
private theorem row26886 : Covered 26886 26887 :=
  one (certified_pair (j:=26886) (d:=1695) p11567000803 p11567004193 (by decide +kernel))
private theorem p68491 : Nat.Prime 68491 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 2), (5, 1), (761, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p761 .nil)))) (by decide +kernel)
private theorem p1917749 : Nat.Prime 1917749 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (68491, 1)]) (.cons p2 (.cons p7 (.cons p68491 .nil))) (by decide +kernel)
private theorem p11567861969 : Nat.Prime 11567861969 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (13, 1), (29, 1), (1917749, 1)]) (.cons p2 (.cons p13 (.cons p29 (.cons p1917749 .nil)))) (by decide +kernel)
private theorem p21283 : Nat.Prime 21283 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (3547, 1)]) (.cons p2 (.cons p3 (.cons p3547 .nil))) (by decide +kernel)
private theorem p11567863859 : Nat.Prime 11567863859 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (359, 1), (757, 1), (21283, 1)]) (.cons p2 (.cons p359 (.cons p757 (.cons p21283 .nil)))) (by decide +kernel)
private theorem row26887 : Covered 26887 26888 :=
  one (certified_pair (j:=26887) (d:=945) p11567861969 p11567863859 (by decide +kernel))
private theorem p2213 : Nat.Prime 2213 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (79, 1)]) (.cons p2 (.cons p7 (.cons p79 .nil))) (by decide +kernel)
private theorem p1156872307 : Nat.Prime 1156872307 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (151, 1), (577, 1), (2213, 1)]) (.cons p2 (.cons p3 (.cons p151 (.cons p577 (.cons p2213 .nil))))) (by decide +kernel)
private theorem p11568723071 : Nat.Prime 11568723071 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (5, 1), (1156872307, 1)]) (.cons p2 (.cons p5 (.cons p1156872307 .nil))) (by decide +kernel)
private theorem p4019 : Nat.Prime 4019 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (41, 1)]) (.cons p2 (.cons p7 (.cons p41 .nil))) (by decide +kernel)
private theorem p42331 : Nat.Prime 42331 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (17, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p83 .nil))))) (by decide +kernel)
private theorem p11568723653 : Nat.Prime 11568723653 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (17, 1), (4019, 1), (42331, 1)]) (.cons p2 (.cons p17 (.cons p4019 (.cons p42331 .nil)))) (by decide +kernel)
private theorem row26888 : Covered 26888 26889 :=
  one (certified_pair (j:=26888) (d:=291) p11568723071 p11568723653 (by decide +kernel))
private theorem p87648361 : Nat.Prime 87648361 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (163, 1), (4481, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p163 (.cons p4481 .nil))))) (by decide +kernel)
private theorem p11569583653 : Nat.Prime 11569583653 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 2), (3, 1), (11, 1), (87648361, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p87648361 .nil)))) (by decide +kernel)
private theorem p18541 : Nat.Prime 18541 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (5, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p103 .nil)))) (by decide +kernel)
private theorem p385652801 : Nat.Prime 385652801 :=
  certified_prime (a:=3) (f:=[(2, 6), (5, 2), (13, 1), (18541, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p18541 .nil)))) (by decide +kernel)
private theorem p11569584031 : Nat.Prime 11569584031 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (385652801, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p385652801 .nil)))) (by decide +kernel)
private theorem row26889 : Covered 26889 26890 :=
  one (certified_pair (j:=26889) (d:=189) p11569583653 p11569584031 (by decide +kernel))
private theorem p644593 : Nat.Prime 644593 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (13, 1), (1033, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p1033 .nil)))) (by decide +kernel)
private theorem p11570444351 : Nat.Prime 11570444351 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 2), (359, 1), (644593, 1)]) (.cons p2 (.cons p5 (.cons p359 (.cons p644593 .nil)))) (by decide +kernel)
private theorem p26891 : Nat.Prime 26891 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (2689, 1)]) (.cons p2 (.cons p5 (.cons p2689 .nil))) (by decide +kernel)
private theorem p53783 : Nat.Prime 53783 :=
  certified_prime (a:=5) (f:=[(2, 1), (26891, 1)]) (.cons p2 (.cons p26891 .nil)) (by decide +kernel)
private theorem p11570444357 : Nat.Prime 11570444357 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (53783, 2)]) (.cons p2 (.cons p53783 .nil)) (by decide +kernel)
private theorem row26890 : Covered 26890 26891 :=
  one (certified_pair (j:=26890) (d:=3) p11570444351 p11570444357 (by decide +kernel))
private theorem p1627 : Nat.Prime 1627 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (271, 1)]) (.cons p2 (.cons p3 (.cons p271 .nil))) (by decide +kernel)
private theorem p4292027 : Nat.Prime 4292027 :=
  certified_prime (a:=2) (f:=[(2, 1), (1319, 1), (1627, 1)]) (.cons p2 (.cons p1319 (.cons p1627 .nil))) (by decide +kernel)
private theorem p11571304793 : Nat.Prime 11571304793 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (337, 1), (4292027, 1)]) (.cons p2 (.cons p337 (.cons p4292027 .nil))) (by decide +kernel)
private theorem p709 : Nat.Prime 709 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p59 .nil))) (by decide +kernel)
private theorem p34033 : Nat.Prime 34033 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (709, 1)]) (.cons p2 (.cons p3 (.cons p709 .nil))) (by decide +kernel)
private theorem p136133 : Nat.Prime 136133 :=
  certified_prime (a:=2) (f:=[(2, 2), (34033, 1)]) (.cons p2 (.cons p34033 .nil)) (by decide +kernel)
private theorem p5785652501 : Nat.Prime 5785652501 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (5, 4), (17, 1), (136133, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p136133 .nil)))) (by decide +kernel)
private theorem p11571305003 : Nat.Prime 11571305003 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5785652501, 1)]) (.cons p2 (.cons p5785652501 .nil)) (by decide +kernel)
private theorem row26891 : Covered 26891 26892 :=
  one (certified_pair (j:=26891) (d:=105) p11571304793 p11571305003 (by decide +kernel))
private theorem p2795209 : Nat.Prime 2795209 :=
  certified_prime (a:=22) (f:=[(2, 3), (3, 1), (13, 1), (17, 2), (31, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 (.cons p31 .nil))))) (by decide +kernel)
private theorem p11572165261 : Nat.Prime 11572165261 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 2), (3, 2), (5, 1), (23, 1), (2795209, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p2795209 .nil))))) (by decide +kernel)
private theorem p10039 : Nat.Prime 10039 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (239, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p239 .nil)))) (by decide +kernel)
private theorem p1204681 : Nat.Prime 1204681 :=
  certified_prime (a:=29) (f:=[(2, 3), (3, 1), (5, 1), (10039, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p10039 .nil)))) (by decide +kernel)
private theorem p11572165687 : Nat.Prime 11572165687 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (1601, 1), (1204681, 1)]) (.cons p2 (.cons p3 (.cons p1601 (.cons p1204681 .nil)))) (by decide +kernel)
private theorem row26892 : Covered 26892 26893 :=
  one (certified_pair (j:=26892) (d:=213) p11572165261 p11572165687 (by decide +kernel))
private theorem p9839 : Nat.Prime 9839 :=
  certified_prime (a:=7) (f:=[(2, 1), (4919, 1)]) (.cons p2 (.cons p4919 .nil)) (by decide +kernel)
private theorem p33255821 : Nat.Prime 33255821 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (13, 2), (9839, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p9839 .nil)))) (by decide +kernel)
private theorem p199534927 : Nat.Prime 199534927 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (33255821, 1)]) (.cons p2 (.cons p3 (.cons p33255821 .nil))) (by decide +kernel)
private theorem p11573025767 : Nat.Prime 11573025767 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (29, 1), (199534927, 1)]) (.cons p2 (.cons p29 (.cons p199534927 .nil))) (by decide +kernel)
private theorem p34877 : Nat.Prime 34877 :=
  certified_prime (a:=2) (f:=[(2, 2), (8719, 1)]) (.cons p2 (.cons p8719 .nil)) (by decide +kernel)
private theorem p15555143 : Nat.Prime 15555143 :=
  certified_prime (a:=5) (f:=[(2, 1), (223, 1), (34877, 1)]) (.cons p2 (.cons p223 (.cons p34877 .nil))) (by decide +kernel)
private theorem p2893256599 : Nat.Prime 2893256599 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (31, 1), (15555143, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p15555143 .nil)))) (by decide +kernel)
private theorem p11573026397 : Nat.Prime 11573026397 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (2893256599, 1)]) (.cons p2 (.cons p2893256599 .nil)) (by decide +kernel)
private theorem row26893 : Covered 26893 26894 :=
  one (certified_pair (j:=26893) (d:=315) p11573025767 p11573026397 (by decide +kernel))
private theorem p13751 : Nat.Prime 13751 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 4), (11, 1)]) (.cons p2 (.cons p5 (.cons p11 .nil))) (by decide +kernel)
private theorem p11573886677 : Nat.Prime 11573886677 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (11, 2), (37, 1), (47, 1), (13751, 1)]) (.cons p2 (.cons p11 (.cons p37 (.cons p47 (.cons p13751 .nil))))) (by decide +kernel)
private theorem p270937 : Nat.Prime 270937 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 2), (53, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p71 .nil)))) (by decide +kernel)
private theorem p11573886767 : Nat.Prime 11573886767 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (13, 1), (31, 1), (53, 1), (270937, 1)]) (.cons p2 (.cons p13 (.cons p31 (.cons p53 (.cons p270937 .nil))))) (by decide +kernel)
private theorem row26894 : Covered 26894 26895 :=
  one (certified_pair (j:=26894) (d:=45) p11573886677 p11573886767 (by decide +kernel))
private theorem p1669 : Nat.Prime 1669 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p139 .nil))) (by decide +kernel)
private theorem p70099 : Nat.Prime 70099 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (1669, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1669 .nil)))) (by decide +kernel)
private theorem p44863361 : Nat.Prime 44863361 :=
  certified_prime (a:=3) (f:=[(2, 7), (5, 1), (70099, 1)]) (.cons p2 (.cons p5 (.cons p70099 .nil))) (by decide +kernel)
private theorem p11574747139 : Nat.Prime 11574747139 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (43, 1), (44863361, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p44863361 .nil)))) (by decide +kernel)
private theorem p8971 : Nat.Prime 8971 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p23 .nil))))) (by decide +kernel)
private theorem p2511881 : Nat.Prime 2511881 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (7, 1), (8971, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p8971 .nil)))) (by decide +kernel)
private theorem p11574747649 : Nat.Prime 11574747649 :=
  certified_prime_with_fuel (fuel:=34) (a:=21) (f:=[(2, 9), (3, 2), (2511881, 1)]) (.cons p2 (.cons p3 (.cons p2511881 .nil))) (by decide +kernel)
private theorem row26895 : Covered 26895 26896 :=
  one (certified_pair (j:=26895) (d:=255) p11574747139 p11574747649 (by decide +kernel))
private theorem p122753 : Nat.Prime 122753 :=
  certified_prime (a:=3) (f:=[(2, 7), (7, 1), (137, 1)]) (.cons p2 (.cons p7 (.cons p137 .nil))) (by decide +kernel)
private theorem p5787803951 : Nat.Prime 5787803951 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 1), (5, 2), (23, 1), (41, 1), (122753, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p41 (.cons p122753 .nil))))) (by decide +kernel)
private theorem p11575607903 : Nat.Prime 11575607903 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (5787803951, 1)]) (.cons p2 (.cons p5787803951 .nil)) (by decide +kernel)
private theorem p1381 : Nat.Prime 1381 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 .nil)))) (by decide +kernel)
private theorem p87313 : Nat.Prime 87313 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (17, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p107 .nil)))) (by decide +kernel)
private theorem p2893902073 : Nat.Prime 2893902073 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (1381, 1), (87313, 1)]) (.cons p2 (.cons p3 (.cons p1381 (.cons p87313 .nil)))) (by decide +kernel)
private theorem p11575608293 : Nat.Prime 11575608293 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (2893902073, 1)]) (.cons p2 (.cons p2893902073 .nil)) (by decide +kernel)
private theorem row26896 : Covered 26896 26897 :=
  one (certified_pair (j:=26896) (d:=195) p11575607903 p11575608293 (by decide +kernel))
private theorem p2437 : Nat.Prime 2437 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 .nil)))) (by decide +kernel)
private theorem p24371 : Nat.Prime 24371 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (2437, 1)]) (.cons p2 (.cons p5 (.cons p2437 .nil))) (by decide +kernel)
private theorem p47501 : Nat.Prime 47501 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 4), (19, 1)]) (.cons p2 (.cons p5 (.cons p19 .nil))) (by decide +kernel)
private theorem p11576468711 : Nat.Prime 11576468711 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (5, 1), (24371, 1), (47501, 1)]) (.cons p2 (.cons p5 (.cons p24371 (.cons p47501 .nil)))) (by decide +kernel)
private theorem p28901 : Nat.Prime 28901 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 2), (17, 2)]) (.cons p2 (.cons p5 (.cons p17 .nil))) (by decide +kernel)
private theorem p11576468957 : Nat.Prime 11576468957 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (13, 1), (7703, 1), (28901, 1)]) (.cons p2 (.cons p13 (.cons p7703 (.cons p28901 .nil)))) (by decide +kernel)
private theorem row26897 : Covered 26897 26898 :=
  one (certified_pair (j:=26897) (d:=123) p11576468711 p11576468957 (by decide +kernel))
private theorem p385910977 : Nat.Prime 385910977 :=
  certified_prime (a:=20) (f:=[(2, 6), (3, 1), (11, 1), (19, 1), (59, 1), (163, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p19 (.cons p59 (.cons p163 .nil)))))) (by decide +kernel)
private theorem p11577329311 : Nat.Prime 11577329311 :=
  certified_prime_with_fuel (fuel:=34) (a:=29) (f:=[(2, 1), (3, 1), (5, 1), (385910977, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p385910977 .nil)))) (by decide +kernel)
private theorem p2017 : Nat.Prime 2017 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p53147 : Nat.Prime 53147 :=
  certified_prime (a:=2) (f:=[(2, 1), (26573, 1)]) (.cons p2 (.cons p26573 .nil)) (by decide +kernel)
private theorem p11577329893 : Nat.Prime 11577329893 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 3), (2017, 1), (53147, 1)]) (.cons p2 (.cons p3 (.cons p2017 (.cons p53147 .nil)))) (by decide +kernel)
private theorem row26898 : Covered 26898 26899 :=
  one (certified_pair (j:=26898) (d:=291) p11577329311 p11577329893 (by decide +kernel))
private theorem p11578190321 : Nat.Prime 11578190321 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (5, 1), (43, 1), (1361, 1), (2473, 1)]) (.cons p2 (.cons p5 (.cons p43 (.cons p1361 (.cons p2473 .nil))))) (by decide +kernel)
private theorem p5413 : Nat.Prime 5413 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (11, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p41 .nil)))) (by decide +kernel)
private theorem p26737 : Nat.Prime 26737 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 1), (557, 1)]) (.cons p2 (.cons p3 (.cons p557 .nil))) (by decide +kernel)
private theorem p5789095241 : Nat.Prime 5789095241 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 3), (5, 1), (5413, 1), (26737, 1)]) (.cons p2 (.cons p5 (.cons p5413 (.cons p26737 .nil)))) (by decide +kernel)
private theorem p11578190483 : Nat.Prime 11578190483 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5789095241, 1)]) (.cons p2 (.cons p5789095241 .nil)) (by decide +kernel)
private theorem row26899 : Covered 26899 26900 :=
  one (certified_pair (j:=26899) (d:=81) p11578190321 p11578190483 (by decide +kernel))
private theorem p72167 : Nat.Prime 72167 :=
  certified_prime (a:=5) (f:=[(2, 1), (36083, 1)]) (.cons p2 (.cons p36083 .nil)) (by decide +kernel)
private theorem p11579050817 : Nat.Prime 11579050817 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 6), (23, 1), (109, 1), (72167, 1)]) (.cons p2 (.cons p23 (.cons p109 (.cons p72167 .nil)))) (by decide +kernel)
private theorem p34217 : Nat.Prime 34217 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (13, 1), (47, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p47 .nil)))) (by decide +kernel)
private theorem p615907 : Nat.Prime 615907 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (34217, 1)]) (.cons p2 (.cons p3 (.cons p34217 .nil))) (by decide +kernel)
private theorem p231581033 : Nat.Prime 231581033 :=
  certified_prime (a:=3) (f:=[(2, 3), (47, 1), (615907, 1)]) (.cons p2 (.cons p47 (.cons p615907 .nil))) (by decide +kernel)
private theorem p11579051651 : Nat.Prime 11579051651 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 1), (5, 2), (231581033, 1)]) (.cons p2 (.cons p5 (.cons p231581033 .nil))) (by decide +kernel)
private theorem row26900 : Covered 26900 26901 :=
  one (certified_pair (j:=26900) (d:=417) p11579050817 p11579051651 (by decide +kernel))
private theorem p13496401 : Nat.Prime 13496401 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 2), (5, 2), (23, 1), (163, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p163 .nil))))) (by decide +kernel)
private theorem p11579912059 : Nat.Prime 11579912059 :=
  certified_prime_with_fuel (fuel:=34) (a:=15) (f:=[(2, 1), (3, 1), (11, 1), (13, 1), (13496401, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p13496401 .nil))))) (by decide +kernel)
private theorem p35449 : Nat.Prime 35449 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (7, 1), (211, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p211 .nil)))) (by decide +kernel)
private theorem p11579912137 : Nat.Prime 11579912137 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (3, 2), (13, 1), (349, 1), (35449, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p349 (.cons p35449 .nil))))) (by decide +kernel)
private theorem row26901 : Covered 26901 26902 :=
  one (certified_pair (j:=26901) (d:=39) p11579912059 p11579912137 (by decide +kernel))
private theorem p1693 : Nat.Prime 1693 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p10159 : Nat.Prime 10159 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1693, 1)]) (.cons p2 (.cons p3 (.cons p1693 .nil))) (by decide +kernel)
private theorem p22796797 : Nat.Prime 22796797 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (17, 1), (10159, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 (.cons p10159 .nil))))) (by decide +kernel)
private theorem p11580772877 : Nat.Prime 11580772877 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (127, 1), (22796797, 1)]) (.cons p2 (.cons p127 (.cons p22796797 .nil))) (by decide +kernel)
private theorem p1193 : Nat.Prime 1193 :=
  certified_prime (a:=3) (f:=[(2, 3), (149, 1)]) (.cons p2 (.cons p149 .nil)) (by decide +kernel)
private theorem p16453 : Nat.Prime 16453 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (457, 1)]) (.cons p2 (.cons p3 (.cons p457 .nil))) (by decide +kernel)
private theorem p11580773111 : Nat.Prime 11580773111 :=
  certified_prime_with_fuel (fuel:=34) (a:=19) (f:=[(2, 1), (5, 1), (59, 1), (1193, 1), (16453, 1)]) (.cons p2 (.cons p5 (.cons p59 (.cons p1193 (.cons p16453 .nil))))) (by decide +kernel)
private theorem row26902 : Covered 26902 26903 :=
  one (certified_pair (j:=26902) (d:=117) p11580772877 p11580773111 (by decide +kernel))
private theorem p2237 : Nat.Prime 2237 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (43, 1)]) (.cons p2 (.cons p13 (.cons p43 .nil))) (by decide +kernel)
private theorem p35461 : Nat.Prime 35461 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (5, 1), (197, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p197 .nil)))) (by decide +kernel)
private theorem p11581633523 : Nat.Prime 11581633523 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (73, 1), (2237, 1), (35461, 1)]) (.cons p2 (.cons p73 (.cons p2237 (.cons p35461 .nil)))) (by decide +kernel)
private theorem p6599 : Nat.Prime 6599 :=
  certified_prime (a:=13) (f:=[(2, 1), (3299, 1)]) (.cons p2 (.cons p3299 .nil)) (by decide +kernel)
private theorem p92387 : Nat.Prime 92387 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (6599, 1)]) (.cons p2 (.cons p7 (.cons p6599 .nil))) (by decide +kernel)
private theorem p11581634321 : Nat.Prime 11581634321 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (5, 1), (1567, 1), (92387, 1)]) (.cons p2 (.cons p5 (.cons p1567 (.cons p92387 .nil)))) (by decide +kernel)
private theorem row26903 : Covered 26903 26904 :=
  one (certified_pair (j:=26903) (d:=399) p11581633523 p11581634321 (by decide +kernel))
private theorem p62473 : Nat.Prime 62473 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (19, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p137 .nil)))) (by decide +kernel)
private theorem p64347191 : Nat.Prime 64347191 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 1), (103, 1), (62473, 1)]) (.cons p2 (.cons p5 (.cons p103 (.cons p62473 .nil)))) (by decide +kernel)
private theorem p128694383 : Nat.Prime 128694383 :=
  certified_prime (a:=5) (f:=[(2, 1), (64347191, 1)]) (.cons p2 (.cons p64347191 .nil)) (by decide +kernel)
private theorem p11582494471 : Nat.Prime 11582494471 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (128694383, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p128694383 .nil)))) (by decide +kernel)
private theorem p15823081 : Nat.Prime 15823081 :=
  certified_prime (a:=22) (f:=[(2, 3), (3, 3), (5, 1), (7, 2), (13, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 (.cons p23 .nil)))))) (by decide +kernel)
private theorem p11582495293 : Nat.Prime 11582495293 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (61, 1), (15823081, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p15823081 .nil)))) (by decide +kernel)
private theorem row26904 : Covered 26904 26905 :=
  one (certified_pair (j:=26904) (d:=411) p11582494471 p11582495293 (by decide +kernel))
private theorem p1409 : Nat.Prime 1409 :=
  certified_prime (a:=3) (f:=[(2, 7), (11, 1)]) (.cons p2 (.cons p11 .nil)) (by decide +kernel)
private theorem p2819 : Nat.Prime 2819 :=
  certified_prime (a:=2) (f:=[(2, 1), (1409, 1)]) (.cons p2 (.cons p1409 .nil)) (by decide +kernel)
private theorem p410903 : Nat.Prime 410903 :=
  certified_prime (a:=5) (f:=[(2, 1), (41, 1), (5011, 1)]) (.cons p2 (.cons p41 (.cons p5011 .nil))) (by decide +kernel)
private theorem p11583355571 : Nat.Prime 11583355571 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (2819, 1), (410903, 1)]) (.cons p2 (.cons p5 (.cons p2819 (.cons p410903 .nil)))) (by decide +kernel)
private theorem p202393 : Nat.Prime 202393 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (937, 1)]) (.cons p2 (.cons p3 (.cons p937 .nil))) (by decide +kernel)
private theorem p11583356177 : Nat.Prime 11583356177 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (7, 2), (73, 1), (202393, 1)]) (.cons p2 (.cons p7 (.cons p73 (.cons p202393 .nil)))) (by decide +kernel)
private theorem row26905 : Covered 26905 26906 :=
  one (certified_pair (j:=26905) (d:=303) p11583355571 p11583356177 (by decide +kernel))
private theorem p4273 : Nat.Prime 4273 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p89 .nil))) (by decide +kernel)
private theorem p9967 : Nat.Prime 9967 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p151 .nil)))) (by decide +kernel)
private theorem p1355513 : Nat.Prime 1355513 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (9967, 1)]) (.cons p2 (.cons p17 (.cons p9967 .nil))) (by decide +kernel)
private theorem p11584214099 : Nat.Prime 11584214099 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (4273, 1), (1355513, 1)]) (.cons p2 (.cons p4273 (.cons p1355513 .nil))) (by decide +kernel)
private theorem p643 : Nat.Prime 643 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p107 .nil))) (by decide +kernel)
private theorem p73303 : Nat.Prime 73303 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (19, 1), (643, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p643 .nil)))) (by decide +kernel)
private theorem p11584219697 : Nat.Prime 11584219697 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (7, 1), (17, 1), (83, 1), (73303, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p83 (.cons p73303 .nil))))) (by decide +kernel)
private theorem row26906 : Covered 26906 26907 :=
  one (certified_pair (j:=26906) (d:=2799) p11584214099 p11584219697 (by decide +kernel))
private theorem p6619 : Nat.Prime 6619 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1103, 1)]) (.cons p2 (.cons p3 (.cons p1103 .nil))) (by decide +kernel)
private theorem p423617 : Nat.Prime 423617 :=
  certified_prime (a:=3) (f:=[(2, 6), (6619, 1)]) (.cons p2 (.cons p6619 .nil)) (by decide +kernel)
private theorem p11585077717 : Nat.Prime 11585077717 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 2), (3, 1), (43, 1), (53, 1), (423617, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p53 (.cons p423617 .nil))))) (by decide +kernel)
private theorem p24421 : Nat.Prime 24421 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (5, 1), (11, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p37 .nil))))) (by decide +kernel)
private theorem p11585078191 : Nat.Prime 11585078191 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 3), (5, 1), (7, 1), (251, 1), (24421, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p251 (.cons p24421 .nil)))))) (by decide +kernel)
private theorem row26907 : Covered 26907 26908 :=
  one (certified_pair (j:=26907) (d:=237) p11585077717 p11585078191 (by decide +kernel))
private theorem p17491 : Nat.Prime 17491 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p53 .nil))))) (by decide +kernel)
private theorem p104947 : Nat.Prime 104947 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (17491, 1)]) (.cons p2 (.cons p3 (.cons p17491 .nil))) (by decide +kernel)
private theorem p11585938907 : Nat.Prime 11585938907 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (17, 2), (191, 1), (104947, 1)]) (.cons p2 (.cons p17 (.cons p191 (.cons p104947 .nil)))) (by decide +kernel)
private theorem p1189033 : Nat.Prime 1189033 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (13, 1), (37, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p37 (.cons p103 .nil))))) (by decide +kernel)
private theorem p7134199 : Nat.Prime 7134199 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 1), (1189033, 1)]) (.cons p2 (.cons p3 (.cons p1189033 .nil))) (by decide +kernel)
private theorem p11585939177 : Nat.Prime 11585939177 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (7, 1), (29, 1), (7134199, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p7134199 .nil)))) (by decide +kernel)
private theorem row26908 : Covered 26908 26909 :=
  one (certified_pair (j:=26908) (d:=135) p11585938907 p11585939177 (by decide +kernel))
private theorem p33013 : Nat.Prime 33013 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (7, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p131 .nil)))) (by decide +kernel)
private theorem p396157 : Nat.Prime 396157 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (33013, 1)]) (.cons p2 (.cons p3 (.cons p33013 .nil))) (by decide +kernel)
private theorem p11586799937 : Nat.Prime 11586799937 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 6), (457, 1), (396157, 1)]) (.cons p2 (.cons p457 (.cons p396157 .nil))) (by decide +kernel)
private theorem p7389541 : Nat.Prime 7389541 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (61, 1), (673, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p61 (.cons p673 .nil))))) (by decide +kernel)
private theorem p118232657 : Nat.Prime 118232657 :=
  certified_prime (a:=3) (f:=[(2, 4), (7389541, 1)]) (.cons p2 (.cons p7389541 .nil)) (by decide +kernel)
private theorem p11586800387 : Nat.Prime 11586800387 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 2), (118232657, 1)]) (.cons p2 (.cons p7 (.cons p118232657 .nil))) (by decide +kernel)
private theorem row26909 : Covered 26909 26910 :=
  one (certified_pair (j:=26909) (d:=225) p11586799937 p11586800387 (by decide +kernel))
private theorem p21458629 : Nat.Prime 21458629 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 3), (431, 1), (461, 1)]) (.cons p2 (.cons p3 (.cons p431 (.cons p461 .nil)))) (by decide +kernel)
private theorem p11587659661 : Nat.Prime 11587659661 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 2), (3, 3), (5, 1), (21458629, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p21458629 .nil)))) (by decide +kernel)
private theorem p15919 : Nat.Prime 15919 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (7, 1), (379, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p379 .nil)))) (by decide +kernel)
private theorem p11587662967 : Nat.Prime 11587662967 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (3, 1), (11, 1), (41, 1), (269, 1), (15919, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p41 (.cons p269 (.cons p15919 .nil)))))) (by decide +kernel)
private theorem row26910 : Covered 26910 26911 :=
  one (certified_pair (j:=26910) (d:=1653) p11587659661 p11587662967 (by decide +kernel))
private theorem p15643 : Nat.Prime 15643 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (11, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p79 .nil)))) (by decide +kernel)
private theorem p11588522117 : Nat.Prime 11588522117 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (167, 1), (1109, 1), (15643, 1)]) (.cons p2 (.cons p167 (.cons p1109 (.cons p15643 .nil)))) (by decide +kernel)
private theorem p545599 : Nat.Prime 545599 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (17, 1), (1783, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p1783 .nil)))) (by decide +kernel)
private theorem p98207821 : Nat.Prime 98207821 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (545599, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p545599 .nil)))) (by decide +kernel)
private theorem p11588522879 : Nat.Prime 11588522879 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 1), (59, 1), (98207821, 1)]) (.cons p2 (.cons p59 (.cons p98207821 .nil))) (by decide +kernel)
private theorem row26911 : Covered 26911 26912 :=
  one (certified_pair (j:=26911) (d:=381) p11588522117 p11588522879 (by decide +kernel))
private theorem p8969 : Nat.Prime 8969 :=
  certified_prime (a:=3) (f:=[(2, 3), (19, 1), (59, 1)]) (.cons p2 (.cons p19 (.cons p59 .nil))) (by decide +kernel)
private theorem p36216823 : Nat.Prime 36216823 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (673, 1), (8969, 1)]) (.cons p2 (.cons p3 (.cons p673 (.cons p8969 .nil)))) (by decide +kernel)
private theorem p579469169 : Nat.Prime 579469169 :=
  certified_prime (a:=3) (f:=[(2, 4), (36216823, 1)]) (.cons p2 (.cons p36216823 .nil)) (by decide +kernel)
private theorem p11589383381 : Nat.Prime 11589383381 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (579469169, 1)]) (.cons p2 (.cons p5 (.cons p579469169 .nil))) (by decide +kernel)
private theorem p2441 : Nat.Prime 2441 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (61, 1)]) (.cons p2 (.cons p5 (.cons p61 .nil))) (by decide +kernel)
private theorem p3002431 : Nat.Prime 3002431 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (41, 1), (2441, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 (.cons p2441 .nil))))) (by decide +kernel)
private theorem p30024311 : Nat.Prime 30024311 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (3002431, 1)]) (.cons p2 (.cons p5 (.cons p3002431 .nil))) (by decide +kernel)
private theorem p11589384047 : Nat.Prime 11589384047 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (193, 1), (30024311, 1)]) (.cons p2 (.cons p193 (.cons p30024311 .nil))) (by decide +kernel)
private theorem row26912 : Covered 26912 26913 :=
  one (certified_pair (j:=26912) (d:=333) p11589383381 p11589384047 (by decide +kernel))
private theorem p6481 : Nat.Prime 6481 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 4), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p11590244503 : Nat.Prime 11590244503 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (3, 1), (23, 1), (6481, 1), (12959, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p6481 (.cons p12959 .nil))))) (by decide +kernel)
private theorem p14859289 : Nat.Prime 14859289 :=
  certified_prime (a:=29) (f:=[(2, 3), (3, 4), (23, 1), (997, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p997 .nil)))) (by decide +kernel)
private theorem p11590245421 : Nat.Prime 11590245421 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (13, 1), (14859289, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p14859289 .nil))))) (by decide +kernel)
private theorem row26913 : Covered 26913 26914 :=
  one (certified_pair (j:=26913) (d:=459) p11590244503 p11590245421 (by decide +kernel))
private theorem p439723 : Nat.Prime 439723 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (17, 1), (479, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p479 .nil)))) (by decide +kernel)
private theorem p1758893 : Nat.Prime 1758893 :=
  certified_prime (a:=2) (f:=[(2, 2), (439723, 1)]) (.cons p2 (.cons p439723 .nil)) (by decide +kernel)
private theorem p11591104871 : Nat.Prime 11591104871 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (5, 1), (659, 1), (1758893, 1)]) (.cons p2 (.cons p5 (.cons p659 (.cons p1758893 .nil)))) (by decide +kernel)
private theorem p2027 : Nat.Prime 2027 :=
  certified_prime (a:=2) (f:=[(2, 1), (1013, 1)]) (.cons p2 (.cons p1013 .nil)) (by decide +kernel)
private theorem p11591107613 : Nat.Prime 11591107613 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (331, 1), (617, 1), (2027, 1)]) (.cons p2 (.cons p7 (.cons p331 (.cons p617 (.cons p2027 .nil))))) (by decide +kernel)
private theorem row26914 : Covered 26914 26915 :=
  one (certified_pair (j:=26914) (d:=1371) p11591104871 p11591107613 (by decide +kernel))
private theorem p11591966261 : Nat.Prime 11591966261 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (7, 3), (47, 1), (157, 1), (229, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p47 (.cons p157 (.cons p229 .nil)))))) (by decide +kernel)
private theorem p126949 : Nat.Prime 126949 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (71, 1), (149, 1)]) (.cons p2 (.cons p3 (.cons p71 (.cons p149 .nil)))) (by decide +kernel)
private theorem p6601349 : Nat.Prime 6601349 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (126949, 1)]) (.cons p2 (.cons p13 (.cons p126949 .nil))) (by decide +kernel)
private theorem p5795984423 : Nat.Prime 5795984423 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (439, 1), (6601349, 1)]) (.cons p2 (.cons p439 (.cons p6601349 .nil))) (by decide +kernel)
private theorem p11591968847 : Nat.Prime 11591968847 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (5795984423, 1)]) (.cons p2 (.cons p5795984423 .nil)) (by decide +kernel)
private theorem row26915 : Covered 26915 26916 :=
  one (certified_pair (j:=26915) (d:=1293) p11591966261 p11591968847 (by decide +kernel))
private theorem p40897 : Nat.Prime 40897 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 2), (71, 1)]) (.cons p2 (.cons p3 (.cons p71 .nil))) (by decide +kernel)
private theorem p7606843 : Nat.Prime 7606843 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (31, 1), (40897, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p40897 .nil)))) (by decide +kernel)
private theorem p11592828733 : Nat.Prime 11592828733 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (127, 1), (7606843, 1)]) (.cons p2 (.cons p3 (.cons p127 (.cons p7606843 .nil)))) (by decide +kernel)
private theorem p1879 : Nat.Prime 1879 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (313, 1)]) (.cons p2 (.cons p3 (.cons p313 .nil))) (by decide +kernel)
private theorem p33897161 : Nat.Prime 33897161 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (11, 1), (41, 1), (1879, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p41 (.cons p1879 .nil))))) (by decide +kernel)
private theorem p11592829063 : Nat.Prime 11592829063 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (3, 2), (19, 1), (33897161, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p33897161 .nil)))) (by decide +kernel)
private theorem row26916 : Covered 26916 26917 :=
  one (certified_pair (j:=26916) (d:=165) p11592828733 p11592829063 (by decide +kernel))
private theorem p6301 : Nat.Prime 6301 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 2), (5, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p22822223 : Nat.Prime 22822223 :=
  certified_prime (a:=5) (f:=[(2, 1), (1811, 1), (6301, 1)]) (.cons p2 (.cons p1811 (.cons p6301 .nil))) (by decide +kernel)
private theorem p45644447 : Nat.Prime 45644447 :=
  certified_prime (a:=5) (f:=[(2, 1), (22822223, 1)]) (.cons p2 (.cons p22822223 .nil)) (by decide +kernel)
private theorem p11593689539 : Nat.Prime 11593689539 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (127, 1), (45644447, 1)]) (.cons p2 (.cons p127 (.cons p45644447 .nil))) (by decide +kernel)
private theorem p6427 : Nat.Prime 6427 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (7, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p11593691009 : Nat.Prime 11593691009 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 7), (17, 1), (829, 1), (6427, 1)]) (.cons p2 (.cons p17 (.cons p829 (.cons p6427 .nil)))) (by decide +kernel)
private theorem row26917 : Covered 26917 26918 :=
  one (certified_pair (j:=26917) (d:=735) p11593689539 p11593691009 (by decide +kernel))
private theorem p11594551541 : Nat.Prime 11594551541 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 2), (5, 1), (11, 2), (13, 1), (41, 1), (89, 1), (101, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p13 (.cons p41 (.cons p89 (.cons p101 .nil))))))) (by decide +kernel)
private theorem p3235087 : Nat.Prime 3235087 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (139, 1), (431, 1)]) (.cons p2 (.cons p3 (.cons p139 (.cons p431 .nil)))) (by decide +kernel)
private theorem p828182273 : Nat.Prime 828182273 :=
  certified_prime (a:=3) (f:=[(2, 8), (3235087, 1)]) (.cons p2 (.cons p3235087 .nil)) (by decide +kernel)
private theorem p11594551823 : Nat.Prime 11594551823 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 1), (828182273, 1)]) (.cons p2 (.cons p7 (.cons p828182273 .nil))) (by decide +kernel)
private theorem row26918 : Covered 26918 26919 :=
  one (certified_pair (j:=26918) (d:=141) p11594551541 p11594551823 (by decide +kernel))
private theorem p859 : Nat.Prime 859 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p29207 : Nat.Prime 29207 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (859, 1)]) (.cons p2 (.cons p17 (.cons p859 .nil))) (by decide +kernel)
private theorem p11595412657 : Nat.Prime 11595412657 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 4), (3, 3), (919, 1), (29207, 1)]) (.cons p2 (.cons p3 (.cons p919 (.cons p29207 .nil)))) (by decide +kernel)
private theorem p4093 : Nat.Prime 4093 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p31 .nil)))) (by decide +kernel)
private theorem p1203343 : Nat.Prime 1203343 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (7, 2), (4093, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p4093 .nil)))) (by decide +kernel)
private theorem p26473547 : Nat.Prime 26473547 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (1203343, 1)]) (.cons p2 (.cons p11 (.cons p1203343 .nil))) (by decide +kernel)
private theorem p11595413587 : Nat.Prime 11595413587 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (3, 1), (73, 1), (26473547, 1)]) (.cons p2 (.cons p3 (.cons p73 (.cons p26473547 .nil)))) (by decide +kernel)
private theorem row26919 : Covered 26919 26920 :=
  one (certified_pair (j:=26919) (d:=465) p11595412657 p11595413587 (by decide +kernel))
private theorem p165661063 : Nat.Prime 165661063 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 2), (37, 1), (97, 1), (157, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p37 (.cons p97 (.cons p157 .nil)))))) (by decide +kernel)
private theorem p11596274411 : Nat.Prime 11596274411 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (165661063, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p165661063 .nil)))) (by decide +kernel)
private theorem p7243 : Nat.Prime 7243 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (17, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p71 .nil)))) (by decide +kernel)
private theorem p11596274777 : Nat.Prime 11596274777 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (29, 1), (67, 1), (103, 1), (7243, 1)]) (.cons p2 (.cons p29 (.cons p67 (.cons p103 (.cons p7243 .nil))))) (by decide +kernel)
private theorem row26920 : Covered 26920 26921 :=
  one (certified_pair (j:=26920) (d:=183) p11596274411 p11596274777 (by decide +kernel))
private theorem p236947 : Nat.Prime 236947 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (23, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p23 (.cons p101 .nil))))) (by decide +kernel)
private theorem p6634517 : Nat.Prime 6634517 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (236947, 1)]) (.cons p2 (.cons p7 (.cons p236947 .nil))) (by decide +kernel)
private theorem p11597135717 : Nat.Prime 11597135717 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (19, 1), (23, 1), (6634517, 1)]) (.cons p2 (.cons p19 (.cons p23 (.cons p6634517 .nil)))) (by decide +kernel)
private theorem p35753 : Nat.Prime 35753 :=
  certified_prime (a:=3) (f:=[(2, 3), (41, 1), (109, 1)]) (.cons p2 (.cons p41 (.cons p109 .nil))) (by decide +kernel)
private theorem p1573133 : Nat.Prime 1573133 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (35753, 1)]) (.cons p2 (.cons p11 (.cons p35753 .nil))) (by decide +kernel)
private theorem p5798568239 : Nat.Prime 5798568239 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (19, 1), (97, 1), (1573133, 1)]) (.cons p2 (.cons p19 (.cons p97 (.cons p1573133 .nil)))) (by decide +kernel)
private theorem p11597136479 : Nat.Prime 11597136479 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (5798568239, 1)]) (.cons p2 (.cons p5798568239 .nil)) (by decide +kernel)
private theorem row26921 : Covered 26921 26922 :=
  one (certified_pair (j:=26921) (d:=381) p11597135717 p11597136479 (by decide +kernel))
private theorem p1093 : Nat.Prime 1093 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p4373 : Nat.Prime 4373 :=
  certified_prime (a:=2) (f:=[(2, 2), (1093, 1)]) (.cons p2 (.cons p1093 .nil)) (by decide +kernel)
private theorem p8747 : Nat.Prime 8747 :=
  certified_prime (a:=2) (f:=[(2, 1), (4373, 1)]) (.cons p2 (.cons p4373 .nil)) (by decide +kernel)
private theorem p175727231 : Nat.Prime 175727231 :=
  certified_prime (a:=21) (f:=[(2, 1), (5, 1), (7, 2), (41, 1), (8747, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p41 (.cons p8747 .nil))))) (by decide +kernel)
private theorem p11597997247 : Nat.Prime 11597997247 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (175727231, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p175727231 .nil)))) (by decide +kernel)
private theorem p3559 : Nat.Prime 3559 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (593, 1)]) (.cons p2 (.cons p3 (.cons p593 .nil))) (by decide +kernel)
private theorem p7759 : Nat.Prime 7759 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (431, 1)]) (.cons p2 (.cons p3 (.cons p431 .nil))) (by decide +kernel)
private theorem p11597998021 : Nat.Prime 11597998021 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (3559, 1), (7759, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p3559 (.cons p7759 .nil)))))) (by decide +kernel)
private theorem row26922 : Covered 26922 26923 :=
  one (certified_pair (j:=26922) (d:=387) p11597997247 p11597998021 (by decide +kernel))
private theorem p26921 : Nat.Prime 26921 :=
  certified_prime (a:=13) (f:=[(2, 3), (5, 1), (673, 1)]) (.cons p2 (.cons p5 (.cons p673 .nil))) (by decide +kernel)
private theorem p341142913 : Nat.Prime 341142913 :=
  certified_prime (a:=5) (f:=[(2, 7), (3, 2), (11, 1), (26921, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p26921 .nil)))) (by decide +kernel)
private theorem p11598859043 : Nat.Prime 11598859043 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (17, 1), (341142913, 1)]) (.cons p2 (.cons p17 (.cons p341142913 .nil))) (by decide +kernel)
private theorem p6590261 : Nat.Prime 6590261 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (433, 1), (761, 1)]) (.cons p2 (.cons p5 (.cons p433 (.cons p761 .nil)))) (by decide +kernel)
private theorem p11598859361 : Nat.Prime 11598859361 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 5), (5, 1), (11, 1), (6590261, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p6590261 .nil)))) (by decide +kernel)
private theorem row26923 : Covered 26923 26924 :=
  one (certified_pair (j:=26923) (d:=159) p11598859043 p11598859361 (by decide +kernel))
private theorem p21863 : Nat.Prime 21863 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (643, 1)]) (.cons p2 (.cons p17 (.cons p643 .nil))) (by decide +kernel)
private theorem p11599720733 : Nat.Prime 11599720733 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (23, 1), (73, 1), (79, 1), (21863, 1)]) (.cons p2 (.cons p23 (.cons p73 (.cons p79 (.cons p21863 .nil))))) (by decide +kernel)
private theorem p1576049 : Nat.Prime 1576049 :=
  certified_prime (a:=3) (f:=[(2, 4), (137, 1), (719, 1)]) (.cons p2 (.cons p137 (.cons p719 .nil))) (by decide +kernel)
private theorem p50433569 : Nat.Prime 50433569 :=
  certified_prime (a:=3) (f:=[(2, 5), (1576049, 1)]) (.cons p2 (.cons p1576049 .nil)) (by decide +kernel)
private theorem p11599720871 : Nat.Prime 11599720871 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (23, 1), (50433569, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p50433569 .nil)))) (by decide +kernel)
private theorem row26924 : Covered 26924 26925 :=
  one (certified_pair (j:=26924) (d:=69) p11599720733 p11599720871 (by decide +kernel))
private theorem p13619 : Nat.Prime 13619 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (619, 1)]) (.cons p2 (.cons p11 (.cons p619 .nil))) (by decide +kernel)
private theorem p27239 : Nat.Prime 27239 :=
  certified_prime (a:=7) (f:=[(2, 1), (13619, 1)]) (.cons p2 (.cons p13619 .nil)) (by decide +kernel)
private theorem p326869 : Nat.Prime 326869 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (27239, 1)]) (.cons p2 (.cons p3 (.cons p27239 .nil))) (by decide +kernel)
private theorem p11600580811 : Nat.Prime 11600580811 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (13, 2), (326869, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 (.cons p326869 .nil)))))) (by decide +kernel)
private theorem p67189 : Nat.Prime 67189 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (11, 1), (509, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p509 .nil)))) (by decide +kernel)
private theorem p161119223 : Nat.Prime 161119223 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (109, 1), (67189, 1)]) (.cons p2 (.cons p11 (.cons p109 (.cons p67189 .nil)))) (by decide +kernel)
private theorem p11600584057 : Nat.Prime 11600584057 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 3), (3, 2), (161119223, 1)]) (.cons p2 (.cons p3 (.cons p161119223 .nil))) (by decide +kernel)
private theorem row26925 : Covered 26925 26926 :=
  one (certified_pair (j:=26925) (d:=1623) p11600580811 p11600584057 (by decide +kernel))
private theorem p105437 : Nat.Prime 105437 :=
  certified_prime (a:=2) (f:=[(2, 2), (43, 1), (613, 1)]) (.cons p2 (.cons p43 (.cons p613 .nil))) (by decide +kernel)
private theorem p1450180499 : Nat.Prime 1450180499 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (23, 2), (105437, 1)]) (.cons p2 (.cons p13 (.cons p23 (.cons p105437 .nil)))) (by decide +kernel)
private theorem p11601443993 : Nat.Prime 11601443993 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (1450180499, 1)]) (.cons p2 (.cons p1450180499 .nil)) (by decide +kernel)
private theorem p9798517 : Nat.Prime 9798517 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 3), (7, 1), (13, 1), (997, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p997 .nil))))) (by decide +kernel)
private theorem p156776273 : Nat.Prime 156776273 :=
  certified_prime (a:=3) (f:=[(2, 4), (9798517, 1)]) (.cons p2 (.cons p9798517 .nil)) (by decide +kernel)
private theorem p11601444203 : Nat.Prime 11601444203 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (37, 1), (156776273, 1)]) (.cons p2 (.cons p37 (.cons p156776273 .nil))) (by decide +kernel)
private theorem row26926 : Covered 26926 26927 :=
  one (certified_pair (j:=26926) (d:=105) p11601443993 p11601444203 (by decide +kernel))
private theorem p4877 : Nat.Prime 4877 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 1), (53, 1)]) (.cons p2 (.cons p23 (.cons p53 .nil))) (by decide +kernel)
private theorem p7253 : Nat.Prime 7253 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (37, 1)]) (.cons p2 (.cons p7 (.cons p37 .nil))) (by decide +kernel)
private theorem p11602304969 : Nat.Prime 11602304969 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (41, 1), (4877, 1), (7253, 1)]) (.cons p2 (.cons p41 (.cons p4877 (.cons p7253 .nil)))) (by decide +kernel)
private theorem p203821 : Nat.Prime 203821 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (43, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43 (.cons p79 .nil))))) (by decide +kernel)
private theorem p828736187 : Nat.Prime 828736187 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (107, 1), (203821, 1)]) (.cons p2 (.cons p19 (.cons p107 (.cons p203821 .nil)))) (by decide +kernel)
private theorem p11602306619 : Nat.Prime 11602306619 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (828736187, 1)]) (.cons p2 (.cons p7 (.cons p828736187 .nil))) (by decide +kernel)
private theorem row26927 : Covered 26927 26928 :=
  one (certified_pair (j:=26927) (d:=825) p11602304969 p11602306619 (by decide +kernel))
private theorem p3621463 : Nat.Prime 3621463 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (29, 1), (1601, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p29 (.cons p1601 .nil))))) (by decide +kernel)
private theorem p11603167453 : Nat.Prime 11603167453 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 2), (3, 2), (89, 1), (3621463, 1)]) (.cons p2 (.cons p3 (.cons p89 (.cons p3621463 .nil)))) (by decide +kernel)
private theorem p11603167591 : Nat.Prime 11603167591 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (17, 1), (1699, 1), (1913, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p17 (.cons p1699 (.cons p1913 .nil))))))) (by decide +kernel)
private theorem row26928 : Covered 26928 26929 :=
  one (certified_pair (j:=26928) (d:=69) p11603167453 p11603167591 (by decide +kernel))
private theorem p2699 : Nat.Prime 2699 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (71, 1)]) (.cons p2 (.cons p19 (.cons p71 .nil))) (by decide +kernel)
private theorem p210523 : Nat.Prime 210523 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (2699, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p2699 .nil)))) (by decide +kernel)
private theorem p11604027761 : Nat.Prime 11604027761 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (5, 1), (13, 1), (53, 1), (210523, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p53 (.cons p210523 .nil))))) (by decide +kernel)
private theorem p595873 : Nat.Prime 595873 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 2), (2069, 1)]) (.cons p2 (.cons p3 (.cons p2069 .nil))) (by decide +kernel)
private theorem p11604030803 : Nat.Prime 11604030803 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 1), (13, 1), (107, 1), (595873, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p107 (.cons p595873 .nil))))) (by decide +kernel)
private theorem row26929 : Covered 26929 26930 :=
  one (certified_pair (j:=26929) (d:=1521) p11604027761 p11604030803 (by decide +kernel))
private theorem p9677 : Nat.Prime 9677 :=
  certified_prime (a:=2) (f:=[(2, 2), (41, 1), (59, 1)]) (.cons p2 (.cons p41 (.cons p59 .nil))) (by decide +kernel)
private theorem p34333997 : Nat.Prime 34333997 :=
  certified_prime (a:=2) (f:=[(2, 2), (887, 1), (9677, 1)]) (.cons p2 (.cons p887 (.cons p9677 .nil))) (by decide +kernel)
private theorem p11604890987 : Nat.Prime 11604890987 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (13, 2), (34333997, 1)]) (.cons p2 (.cons p13 (.cons p34333997 .nil))) (by decide +kernel)
private theorem p14533 : Nat.Prime 14533 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (173, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p173 .nil)))) (by decide +kernel)
private theorem p11604891161 : Nat.Prime 11604891161 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 1), (14533, 1), (19963, 1)]) (.cons p2 (.cons p5 (.cons p14533 (.cons p19963 .nil)))) (by decide +kernel)
private theorem row26930 : Covered 26930 26931 :=
  one (certified_pair (j:=26930) (d:=87) p11604890987 p11604891161 (by decide +kernel))
private theorem p2837 : Nat.Prime 2837 :=
  certified_prime (a:=2) (f:=[(2, 2), (709, 1)]) (.cons p2 (.cons p709 .nil)) (by decide +kernel)
private theorem p681809 : Nat.Prime 681809 :=
  certified_prime (a:=3) (f:=[(2, 4), (43, 1), (991, 1)]) (.cons p2 (.cons p43 (.cons p991 .nil))) (by decide +kernel)
private theorem p11605752799 : Nat.Prime 11605752799 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (3, 1), (2837, 1), (681809, 1)]) (.cons p2 (.cons p3 (.cons p2837 (.cons p681809 .nil)))) (by decide +kernel)
private theorem p5741 : Nat.Prime 5741 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (41, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p41 .nil)))) (by decide +kernel)
private theorem p168463 : Nat.Prime 168463 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 2), (191, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p191 .nil)))) (by decide +kernel)
private theorem p11605752997 : Nat.Prime 11605752997 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (5741, 1), (168463, 1)]) (.cons p2 (.cons p3 (.cons p5741 (.cons p168463 .nil)))) (by decide +kernel)
private theorem row26931 : Covered 26931 26932 :=
  one (certified_pair (j:=26931) (d:=99) p11605752799 p11605752997 (by decide +kernel))
private theorem p20959 : Nat.Prime 20959 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (7, 1), (499, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p499 .nil)))) (by decide +kernel)
private theorem p503017 : Nat.Prime 503017 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (20959, 1)]) (.cons p2 (.cons p3 (.cons p20959 .nil))) (by decide +kernel)
private theorem p11606614259 : Nat.Prime 11606614259 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (83, 1), (139, 1), (503017, 1)]) (.cons p2 (.cons p83 (.cons p139 (.cons p503017 .nil)))) (by decide +kernel)
private theorem p676061 : Nat.Prime 676061 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (11, 1), (439, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p439 .nil))))) (by decide +kernel)
private theorem p11606615249 : Nat.Prime 11606615249 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (29, 1), (37, 1), (676061, 1)]) (.cons p2 (.cons p29 (.cons p37 (.cons p676061 .nil)))) (by decide +kernel)
private theorem row26932 : Covered 26932 26933 :=
  one (certified_pair (j:=26932) (d:=495) p11606614259 p11606615249 (by decide +kernel))
private theorem p32605271 : Nat.Prime 32605271 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 1), (797, 1), (4091, 1)]) (.cons p2 (.cons p5 (.cons p797 (.cons p4091 .nil)))) (by decide +kernel)
private theorem p11607476477 : Nat.Prime 11607476477 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (89, 1), (32605271, 1)]) (.cons p2 (.cons p89 (.cons p32605271 .nil))) (by decide +kernel)
private theorem p3140551 : Nat.Prime 3140551 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 2), (7, 1), (997, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p997 .nil))))) (by decide +kernel)
private theorem p37686613 : Nat.Prime 37686613 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (3140551, 1)]) (.cons p2 (.cons p3 (.cons p3140551 .nil))) (by decide +kernel)
private theorem p5803738403 : Nat.Prime 5803738403 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (11, 1), (37686613, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p37686613 .nil)))) (by decide +kernel)
private theorem p11607476807 : Nat.Prime 11607476807 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (5803738403, 1)]) (.cons p2 (.cons p5803738403 .nil)) (by decide +kernel)
private theorem row26933 : Covered 26933 26934 :=
  one (certified_pair (j:=26933) (d:=165) p11607476477 p11607476807 (by decide +kernel))
private theorem p389437 : Nat.Prime 389437 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (17, 1), (23, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p23 (.cons p83 .nil))))) (by decide +kernel)
private theorem p42059197 : Nat.Prime 42059197 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (389437, 1)]) (.cons p2 (.cons p3 (.cons p389437 .nil))) (by decide +kernel)
private theorem p11608338373 : Nat.Prime 11608338373 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (23, 1), (42059197, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p42059197 .nil)))) (by decide +kernel)
private theorem p13577 : Nat.Prime 13577 :=
  certified_prime (a:=3) (f:=[(2, 3), (1697, 1)]) (.cons p2 (.cons p1697 .nil)) (by decide +kernel)
private theorem p3095557 : Nat.Prime 3095557 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (19, 1), (13577, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p13577 .nil)))) (by decide +kernel)
private theorem p11608338751 : Nat.Prime 11608338751 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (3, 1), (5, 4), (3095557, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p3095557 .nil)))) (by decide +kernel)
private theorem row26934 : Covered 26934 26935 :=
  one (certified_pair (j:=26934) (d:=189) p11608338373 p11608338751 (by decide +kernel))
private theorem p483757 : Nat.Prime 483757 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (13, 1), (443, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p443 .nil))))) (by decide +kernel)
private theorem p11609200487 : Nat.Prime 11609200487 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (13, 2), (71, 1), (483757, 1)]) (.cons p2 (.cons p13 (.cons p71 (.cons p483757 .nil)))) (by decide +kernel)
private theorem p13177 : Nat.Prime 13177 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (61, 1)]) (.cons p2 (.cons p3 (.cons p61 .nil))) (by decide +kernel)
private theorem p11609200541 : Nat.Prime 11609200541 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (7, 2), (29, 1), (31, 1), (13177, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p29 (.cons p31 (.cons p13177 .nil)))))) (by decide +kernel)
private theorem row26935 : Covered 26935 26936 :=
  one (certified_pair (j:=26935) (d:=27) p11609200487 p11609200541 (by decide +kernel))
private theorem p22675903 : Nat.Prime 22675903 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (47, 1), (191, 1), (421, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p191 (.cons p421 .nil))))) (by decide +kernel)
private theorem p362814449 : Nat.Prime 362814449 :=
  certified_prime (a:=3) (f:=[(2, 4), (22675903, 1)]) (.cons p2 (.cons p22675903 .nil)) (by decide +kernel)
private theorem p11610062369 : Nat.Prime 11610062369 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (362814449, 1)]) (.cons p2 (.cons p362814449 .nil)) (by decide +kernel)
private theorem p20143 : Nat.Prime 20143 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 3), (373, 1)]) (.cons p2 (.cons p3 (.cons p373 .nil))) (by decide +kernel)
private theorem p288191 : Nat.Prime 288191 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (23, 1), (179, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p23 (.cons p179 .nil))))) (by decide +kernel)
private theorem p11610062627 : Nat.Prime 11610062627 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (20143, 1), (288191, 1)]) (.cons p2 (.cons p20143 (.cons p288191 .nil))) (by decide +kernel)
private theorem row26936 : Covered 26936 26937 :=
  one (certified_pair (j:=26936) (d:=129) p11610062369 p11610062627 (by decide +kernel))
private theorem p322525673 : Nat.Prime 322525673 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (67, 2), (1283, 1)]) (.cons p2 (.cons p7 (.cons p67 (.cons p1283 .nil)))) (by decide +kernel)
private theorem p11610924229 : Nat.Prime 11610924229 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 2), (322525673, 1)]) (.cons p2 (.cons p3 (.cons p322525673 .nil))) (by decide +kernel)
private theorem p2297 : Nat.Prime 2297 :=
  certified_prime (a:=5) (f:=[(2, 3), (7, 1), (41, 1)]) (.cons p2 (.cons p7 (.cons p41 .nil))) (by decide +kernel)
private theorem p376709 : Nat.Prime 376709 :=
  certified_prime (a:=2) (f:=[(2, 2), (41, 1), (2297, 1)]) (.cons p2 (.cons p41 (.cons p2297 .nil))) (by decide +kernel)
private theorem p11610924799 : Nat.Prime 11610924799 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (467, 1), (376709, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p467 (.cons p376709 .nil))))) (by decide +kernel)
private theorem row26937 : Covered 26937 26938 :=
  one (certified_pair (j:=26937) (d:=285) p11610924229 p11610924799 (by decide +kernel))
private theorem p8009 : Nat.Prime 8009 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p672757 : Nat.Prime 672757 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (8009, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p8009 .nil)))) (by decide +kernel)
private theorem p11611785821 : Nat.Prime 11611785821 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (863, 1), (672757, 1)]) (.cons p2 (.cons p5 (.cons p863 (.cons p672757 .nil)))) (by decide +kernel)
private theorem p2351 : Nat.Prime 2351 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 2), (47, 1)]) (.cons p2 (.cons p5 (.cons p47 .nil))) (by decide +kernel)
private theorem p3019 : Nat.Prime 3019 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (503, 1)]) (.cons p2 (.cons p3 (.cons p503 .nil))) (by decide +kernel)
private theorem p14195339 : Nat.Prime 14195339 :=
  certified_prime (a:=2) (f:=[(2, 1), (2351, 1), (3019, 1)]) (.cons p2 (.cons p2351 (.cons p3019 .nil))) (by decide +kernel)
private theorem p11611787303 : Nat.Prime 11611787303 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (409, 1), (14195339, 1)]) (.cons p2 (.cons p409 (.cons p14195339 .nil))) (by decide +kernel)
private theorem row26938 : Covered 26938 26939 :=
  one (certified_pair (j:=26938) (d:=741) p11611785821 p11611787303 (by decide +kernel))
private theorem p2383 : Nat.Prime 2383 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (397, 1)]) (.cons p2 (.cons p3 (.cons p397 .nil))) (by decide +kernel)
private theorem p5457071 : Nat.Prime 5457071 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (229, 1), (2383, 1)]) (.cons p2 (.cons p5 (.cons p229 (.cons p2383 .nil)))) (by decide +kernel)
private theorem p10914143 : Nat.Prime 10914143 :=
  certified_prime (a:=5) (f:=[(2, 1), (5457071, 1)]) (.cons p2 (.cons p5457071 .nil)) (by decide +kernel)
private theorem p11612648153 : Nat.Prime 11612648153 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (7, 1), (19, 1), (10914143, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p10914143 .nil)))) (by decide +kernel)
private theorem p28921 : Nat.Prime 28921 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (5, 1), (241, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p241 .nil)))) (by decide +kernel)
private theorem p40153 : Nat.Prime 40153 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (7, 1), (239, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p239 .nil)))) (by decide +kernel)
private theorem p11612649131 : Nat.Prime 11612649131 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (28921, 1), (40153, 1)]) (.cons p2 (.cons p5 (.cons p28921 (.cons p40153 .nil)))) (by decide +kernel)
private theorem row26939 : Covered 26939 26940 :=
  one (certified_pair (j:=26939) (d:=489) p11612648153 p11612649131 (by decide +kernel))
private theorem p9533 : Nat.Prime 9533 :=
  certified_prime (a:=2) (f:=[(2, 2), (2383, 1)]) (.cons p2 (.cons p2383 .nil)) (by decide +kernel)
private theorem p514783 : Nat.Prime 514783 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (9533, 1)]) (.cons p2 (.cons p3 (.cons p9533 .nil))) (by decide +kernel)
private theorem p2059133 : Nat.Prime 2059133 :=
  certified_prime (a:=2) (f:=[(2, 2), (514783, 1)]) (.cons p2 (.cons p514783 .nil)) (by decide +kernel)
private theorem p11613510121 : Nat.Prime 11613510121 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 3), (3, 1), (5, 1), (47, 1), (2059133, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p47 (.cons p2059133 .nil))))) (by decide +kernel)
private theorem p1867 : Nat.Prime 1867 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (311, 1)]) (.cons p2 (.cons p3 (.cons p311 .nil))) (by decide +kernel)
private theorem p18671 : Nat.Prime 18671 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (1867, 1)]) (.cons p2 (.cons p5 (.cons p1867 .nil))) (by decide +kernel)
private theorem p645195077 : Nat.Prime 645195077 :=
  certified_prime (a:=2) (f:=[(2, 2), (53, 1), (163, 1), (18671, 1)]) (.cons p2 (.cons p53 (.cons p163 (.cons p18671 .nil)))) (by decide +kernel)
private theorem p11613511387 : Nat.Prime 11613511387 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 2), (645195077, 1)]) (.cons p2 (.cons p3 (.cons p645195077 .nil))) (by decide +kernel)
private theorem row26940 : Covered 26940 26941 :=
  one (certified_pair (j:=26940) (d:=633) p11613510121 p11613511387 (by decide +kernel))
private theorem p7589 : Nat.Prime 7589 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (271, 1)]) (.cons p2 (.cons p7 (.cons p271 .nil))) (by decide +kernel)
private theorem p765211 : Nat.Prime 765211 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (23, 1), (1109, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p1109 .nil))))) (by decide +kernel)
private theorem p11614372559 : Nat.Prime 11614372559 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (7589, 1), (765211, 1)]) (.cons p2 (.cons p7589 (.cons p765211 .nil))) (by decide +kernel)
private theorem p1951 : Nat.Prime 1951 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p18149 : Nat.Prime 18149 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (349, 1)]) (.cons p2 (.cons p13 (.cons p349 .nil))) (by decide +kernel)
private theorem p36299 : Nat.Prime 36299 :=
  certified_prime (a:=2) (f:=[(2, 1), (18149, 1)]) (.cons p2 (.cons p18149 .nil)) (by decide +kernel)
private theorem p11614373237 : Nat.Prime 11614373237 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (41, 1), (1951, 1), (36299, 1)]) (.cons p2 (.cons p41 (.cons p1951 (.cons p36299 .nil)))) (by decide +kernel)
private theorem row26941 : Covered 26941 26942 :=
  one (certified_pair (j:=26941) (d:=339) p11614372559 p11614373237 (by decide +kernel))
private theorem p171823 : Nat.Prime 171823 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (7, 1), (4091, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p4091 .nil)))) (by decide +kernel)
private theorem p11615234801 : Nat.Prime 11615234801 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 4), (5, 2), (13, 2), (171823, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p171823 .nil)))) (by decide +kernel)
private theorem p11597 : Nat.Prime 11597 :=
  certified_prime (a:=3) (f:=[(2, 2), (13, 1), (223, 1)]) (.cons p2 (.cons p13 (.cons p223 .nil))) (by decide +kernel)
private theorem p2388983 : Nat.Prime 2388983 :=
  certified_prime (a:=5) (f:=[(2, 1), (103, 1), (11597, 1)]) (.cons p2 (.cons p103 (.cons p11597 .nil))) (by decide +kernel)
private theorem p11615235347 : Nat.Prime 11615235347 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (11, 1), (13, 1), (17, 1), (2388983, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p17 (.cons p2388983 .nil))))) (by decide +kernel)
private theorem row26942 : Covered 26942 26943 :=
  one (certified_pair (j:=26942) (d:=273) p11615234801 p11615235347 (by decide +kernel))
private theorem p3761 : Nat.Prime 3761 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (47, 1)]) (.cons p2 (.cons p5 (.cons p47 .nil))) (by decide +kernel)
private theorem p11616096727 : Nat.Prime 11616096727 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (13, 1), (67, 1), (197, 1), (3761, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p67 (.cons p197 (.cons p3761 .nil)))))) (by decide +kernel)
private theorem p6012473 : Nat.Prime 6012473 :=
  certified_prime (a:=3) (f:=[(2, 3), (157, 1), (4787, 1)]) (.cons p2 (.cons p157 (.cons p4787 .nil))) (by decide +kernel)
private theorem p11616097837 : Nat.Prime 11616097837 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (23, 1), (6012473, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 (.cons p6012473 .nil))))) (by decide +kernel)
private theorem row26943 : Covered 26943 26944 :=
  one (certified_pair (j:=26943) (d:=555) p11616096727 p11616097837 (by decide +kernel))
private theorem p27673 : Nat.Prime 27673 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (1153, 1)]) (.cons p2 (.cons p3 (.cons p1153 .nil))) (by decide +kernel)
private theorem p11616959363 : Nat.Prime 11616959363 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (431, 1), (487, 1), (27673, 1)]) (.cons p2 (.cons p431 (.cons p487 (.cons p27673 .nil)))) (by decide +kernel)
private theorem p11616959681 : Nat.Prime 11616959681 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 6), (5, 1), (41, 1), (523, 1), (1693, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p523 (.cons p1693 .nil))))) (by decide +kernel)
private theorem row26944 : Covered 26944 26945 :=
  one (certified_pair (j:=26944) (d:=159) p11616959363 p11616959681 (by decide +kernel))
private theorem p2258519 : Nat.Prime 2258519 :=
  certified_prime (a:=7) (f:=[(2, 1), (17, 1), (181, 1), (367, 1)]) (.cons p2 (.cons p17 (.cons p181 (.cons p367 .nil)))) (by decide +kernel)
private theorem p11617821737 : Nat.Prime 11617821737 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (643, 1), (2258519, 1)]) (.cons p2 (.cons p643 (.cons p2258519 .nil))) (by decide +kernel)
private theorem p1187 : Nat.Prime 1187 :=
  certified_prime (a:=2) (f:=[(2, 1), (593, 1)]) (.cons p2 (.cons p593 .nil)) (by decide +kernel)
private theorem p195751 : Nat.Prime 195751 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (5, 3), (29, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 .nil)))) (by decide +kernel)
private theorem p11617821851 : Nat.Prime 11617821851 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 2), (1187, 1), (195751, 1)]) (.cons p2 (.cons p5 (.cons p1187 (.cons p195751 .nil)))) (by decide +kernel)
private theorem row26945 : Covered 26945 26946 :=
  one (certified_pair (j:=26945) (d:=57) p11617821737 p11617821851 (by decide +kernel))
private theorem p121027957 : Nat.Prime 121027957 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (1123, 1), (1283, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1123 (.cons p1283 .nil))))) (by decide +kernel)
private theorem p484111829 : Nat.Prime 484111829 :=
  certified_prime (a:=2) (f:=[(2, 2), (121027957, 1)]) (.cons p2 (.cons p121027957 .nil)) (by decide +kernel)
private theorem p11618683897 : Nat.Prime 11618683897 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (3, 1), (484111829, 1)]) (.cons p2 (.cons p3 (.cons p484111829 .nil))) (by decide +kernel)
private theorem p49652497 : Nat.Prime 49652497 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (499, 1), (691, 1)]) (.cons p2 (.cons p3 (.cons p499 (.cons p691 .nil)))) (by decide +kernel)
private theorem p11618684299 : Nat.Prime 11618684299 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 2), (13, 1), (49652497, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p49652497 .nil)))) (by decide +kernel)
private theorem row26946 : Covered 26946 26947 :=
  one (certified_pair (j:=26946) (d:=201) p11618683897 p11618684299 (by decide +kernel))
private theorem p5803969 : Nat.Prime 5803969 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 1), (19, 1), (37, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p37 (.cons p43 .nil))))) (by decide +kernel)
private theorem p11619545939 : Nat.Prime 11619545939 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (7, 1), (11, 1), (13, 1), (5803969, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p13 (.cons p5803969 .nil))))) (by decide +kernel)
private theorem p189713 : Nat.Prime 189713 :=
  certified_prime (a:=3) (f:=[(2, 4), (71, 1), (167, 1)]) (.cons p2 (.cons p71 (.cons p167 .nil))) (by decide +kernel)
private theorem p2276557 : Nat.Prime 2276557 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (189713, 1)]) (.cons p2 (.cons p3 (.cons p189713 .nil))) (by decide +kernel)
private theorem p11619546929 : Nat.Prime 11619546929 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 4), (11, 1), (29, 1), (2276557, 1)]) (.cons p2 (.cons p11 (.cons p29 (.cons p2276557 .nil)))) (by decide +kernel)
private theorem row26947 : Covered 26947 26948 :=
  one (certified_pair (j:=26947) (d:=495) p11619545939 p11619546929 (by decide +kernel))
private theorem p72103 : Nat.Prime 72103 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (61, 1), (197, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p197 .nil)))) (by decide +kernel)
private theorem p11620407893 : Nat.Prime 11620407893 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (43, 1), (937, 1), (72103, 1)]) (.cons p2 (.cons p43 (.cons p937 (.cons p72103 .nil)))) (by decide +kernel)
private theorem p71339 : Nat.Prime 71339 :=
  certified_prime (a:=2) (f:=[(2, 1), (53, 1), (673, 1)]) (.cons p2 (.cons p53 (.cons p673 .nil))) (by decide +kernel)
private theorem p11620409711 : Nat.Prime 11620409711 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (13, 1), (179, 1), (71339, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p179 (.cons p71339 .nil)))))) (by decide +kernel)
private theorem row26948 : Covered 26948 26949 :=
  one (certified_pair (j:=26948) (d:=909) p11620407893 p11620409711 (by decide +kernel))
private theorem p733 : Nat.Prime 733 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p61 .nil))) (by decide +kernel)
private theorem p11621270803 : Nat.Prime 11621270803 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (733, 1), (1487, 1), (1777, 1)]) (.cons p2 (.cons p3 (.cons p733 (.cons p1487 (.cons p1777 .nil))))) (by decide +kernel)
private theorem p23563 : Nat.Prime 23563 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (11, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p17 .nil))))) (by decide +kernel)
private theorem p11621271601 : Nat.Prime 11621271601 :=
  certified_prime_with_fuel (fuel:=34) (a:=19) (f:=[(2, 4), (3, 2), (5, 2), (137, 1), (23563, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p137 (.cons p23563 .nil))))) (by decide +kernel)
private theorem row26949 : Covered 26949 26950 :=
  one (certified_pair (j:=26949) (d:=399) p11621270803 p11621271601 (by decide +kernel))
private theorem p823 : Nat.Prime 823 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p137 .nil))) (by decide +kernel)
private theorem p48025343 : Nat.Prime 48025343 :=
  certified_prime (a:=5) (f:=[(2, 1), (163, 1), (179, 1), (823, 1)]) (.cons p2 (.cons p163 (.cons p179 (.cons p823 .nil)))) (by decide +kernel)
private theorem p11622133007 : Nat.Prime 11622133007 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (11, 2), (48025343, 1)]) (.cons p2 (.cons p11 (.cons p48025343 .nil))) (by decide +kernel)
private theorem p8804647 : Nat.Prime 8804647 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (103, 1), (1583, 1)]) (.cons p2 (.cons p3 (.cons p103 (.cons p1583 .nil)))) (by decide +kernel)
private theorem p52827883 : Nat.Prime 52827883 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (8804647, 1)]) (.cons p2 (.cons p3 (.cons p8804647 .nil))) (by decide +kernel)
private theorem p11622134261 : Nat.Prime 11622134261 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (52827883, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p52827883 .nil)))) (by decide +kernel)
private theorem row26950 : Covered 26950 26951 :=
  one (certified_pair (j:=26950) (d:=627) p11622133007 p11622134261 (by decide +kernel))
private theorem p63857 : Nat.Prime 63857 :=
  certified_prime (a:=3) (f:=[(2, 4), (13, 1), (307, 1)]) (.cons p2 (.cons p13 (.cons p307 .nil))) (by decide +kernel)
private theorem p726437233 : Nat.Prime 726437233 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 2), (79, 1), (63857, 1)]) (.cons p2 (.cons p3 (.cons p79 (.cons p63857 .nil)))) (by decide +kernel)
private theorem p11622995729 : Nat.Prime 11622995729 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (726437233, 1)]) (.cons p2 (.cons p726437233 .nil)) (by decide +kernel)
private theorem p2347 : Nat.Prime 2347 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p23 .nil)))) (by decide +kernel)
private theorem p29833 : Nat.Prime 29833 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (11, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p113 .nil)))) (by decide +kernel)
private theorem p11622996467 : Nat.Prime 11622996467 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (83, 1), (2347, 1), (29833, 1)]) (.cons p2 (.cons p83 (.cons p2347 (.cons p29833 .nil)))) (by decide +kernel)
private theorem row26951 : Covered 26951 26952 :=
  one (certified_pair (j:=26951) (d:=369) p11622995729 p11622996467 (by decide +kernel))
private theorem p93871 : Nat.Prime 93871 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (7, 1), (149, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p149 .nil))))) (by decide +kernel)
private theorem p11623858189 : Nat.Prime 11623858189 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (17, 1), (607, 1), (93871, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p607 (.cons p93871 .nil))))) (by decide +kernel)
private theorem p992983 : Nat.Prime 992983 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (167, 1), (991, 1)]) (.cons p2 (.cons p3 (.cons p167 (.cons p991 .nil)))) (by decide +kernel)
private theorem p11623858999 : Nat.Prime 11623858999 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (1951, 1), (992983, 1)]) (.cons p2 (.cons p3 (.cons p1951 (.cons p992983 .nil)))) (by decide +kernel)
private theorem row26952 : Covered 26952 26953 :=
  one (certified_pair (j:=26952) (d:=405) p11623858189 p11623858999 (by decide +kernel))
private theorem p2381 : Nat.Prime 2381 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p976211 : Nat.Prime 976211 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (41, 1), (2381, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p2381 .nil)))) (by decide +kernel)
private theorem p25381487 : Nat.Prime 25381487 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (976211, 1)]) (.cons p2 (.cons p13 (.cons p976211 .nil))) (by decide +kernel)
private theorem p11624721047 : Nat.Prime 11624721047 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (229, 1), (25381487, 1)]) (.cons p2 (.cons p229 (.cons p25381487 .nil))) (by decide +kernel)
private theorem p24018019 : Nat.Prime 24018019 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (61, 1), (137, 1), (479, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p137 (.cons p479 .nil))))) (by decide +kernel)
private theorem p11624721197 : Nat.Prime 11624721197 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (11, 2), (24018019, 1)]) (.cons p2 (.cons p11 (.cons p24018019 .nil))) (by decide +kernel)
private theorem row26953 : Covered 26953 26954 :=
  one (certified_pair (j:=26953) (d:=75) p11624721047 p11624721197 (by decide +kernel))
private theorem p971389 : Nat.Prime 971389 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (11, 2), (223, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p223 .nil)))) (by decide +kernel)
private theorem p11625583553 : Nat.Prime 11625583553 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 6), (11, 1), (17, 1), (971389, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p971389 .nil)))) (by decide +kernel)
private theorem p2591 : Nat.Prime 2591 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (37, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p37 .nil)))) (by decide +kernel)
private theorem p3533 : Nat.Prime 3533 :=
  certified_prime (a:=2) (f:=[(2, 2), (883, 1)]) (.cons p2 (.cons p883 .nil)) (by decide +kernel)
private theorem p11625583811 : Nat.Prime 11625583811 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (127, 1), (2591, 1), (3533, 1)]) (.cons p2 (.cons p5 (.cons p127 (.cons p2591 (.cons p3533 .nil))))) (by decide +kernel)
private theorem row26954 : Covered 26954 26955 :=
  one (certified_pair (j:=26954) (d:=129) p11625583553 p11625583811 (by decide +kernel))
private theorem p11626446049 : Nat.Prime 11626446049 :=
  certified_prime_with_fuel (fuel:=34) (a:=46) (f:=[(2, 5), (3, 1), (7, 1), (199, 1), (227, 1), (383, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p199 (.cons p227 (.cons p383 .nil)))))) (by decide +kernel)
private theorem p11136443 : Nat.Prime 11136443 :=
  certified_prime (a:=2) (f:=[(2, 1), (73, 1), (83, 1), (919, 1)]) (.cons p2 (.cons p73 (.cons p83 (.cons p919 .nil)))) (by decide +kernel)
private theorem p1937741083 : Nat.Prime 1937741083 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (29, 1), (11136443, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p11136443 .nil)))) (by decide +kernel)
private theorem p11626446499 : Nat.Prime 11626446499 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (1937741083, 1)]) (.cons p2 (.cons p3 (.cons p1937741083 .nil))) (by decide +kernel)
private theorem row26955 : Covered 26955 26956 :=
  one (certified_pair (j:=26955) (d:=225) p11626446049 p11626446499 (by decide +kernel))
private theorem p6257 : Nat.Prime 6257 :=
  certified_prime (a:=3) (f:=[(2, 4), (17, 1), (23, 1)]) (.cons p2 (.cons p17 (.cons p23 .nil))) (by decide +kernel)
private theorem p5813654009 : Nat.Prime 5813654009 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (37, 1), (43, 1), (73, 1), (6257, 1)]) (.cons p2 (.cons p37 (.cons p43 (.cons p73 (.cons p6257 .nil))))) (by decide +kernel)
private theorem p11627308019 : Nat.Prime 11627308019 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5813654009, 1)]) (.cons p2 (.cons p5813654009 .nil)) (by decide +kernel)
private theorem p1101071 : Nat.Prime 1101071 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (103, 1), (1069, 1)]) (.cons p2 (.cons p5 (.cons p103 (.cons p1069 .nil)))) (by decide +kernel)
private theorem p726706861 : Nat.Prime 726706861 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (11, 1), (1101071, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p1101071 .nil))))) (by decide +kernel)
private theorem p11627309777 : Nat.Prime 11627309777 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (726706861, 1)]) (.cons p2 (.cons p726706861 .nil)) (by decide +kernel)
private theorem row26956 : Covered 26956 26957 :=
  one (certified_pair (j:=26956) (d:=879) p11627308019 p11627309777 (by decide +kernel))
private theorem p3371 : Nat.Prime 3371 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (337, 1)]) (.cons p2 (.cons p5 (.cons p337 .nil))) (by decide +kernel)
private theorem p726760633 : Nat.Prime 726760633 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (13, 1), (691, 1), (3371, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p691 (.cons p3371 .nil))))) (by decide +kernel)
private theorem p11628170129 : Nat.Prime 11628170129 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (726760633, 1)]) (.cons p2 (.cons p726760633 .nil)) (by decide +kernel)
private theorem p341543 : Nat.Prime 341543 :=
  certified_prime (a:=5) (f:=[(2, 1), (389, 1), (439, 1)]) (.cons p2 (.cons p389 (.cons p439 .nil))) (by decide +kernel)
private theorem p11628172979 : Nat.Prime 11628172979 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (29, 1), (587, 1), (341543, 1)]) (.cons p2 (.cons p29 (.cons p587 (.cons p341543 .nil)))) (by decide +kernel)
private theorem row26957 : Covered 26957 26958 :=
  one (certified_pair (j:=26957) (d:=1425) p11628170129 p11628172979 (by decide +kernel))
private theorem p347779 : Nat.Prime 347779 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (139, 2)]) (.cons p2 (.cons p3 (.cons p139 .nil))) (by decide +kernel)
private theorem p11629034203 : Nat.Prime 11629034203 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (5573, 1), (347779, 1)]) (.cons p2 (.cons p3 (.cons p5573 (.cons p347779 .nil)))) (by decide +kernel)
private theorem p1900169 : Nat.Prime 1900169 :=
  certified_prime (a:=3) (f:=[(2, 3), (23, 2), (449, 1)]) (.cons p2 (.cons p23 (.cons p449 .nil))) (by decide +kernel)
private theorem p11629034281 : Nat.Prime 11629034281 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 3), (3, 2), (5, 1), (17, 1), (1900169, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p1900169 .nil))))) (by decide +kernel)
private theorem row26958 : Covered 26958 26959 :=
  one (certified_pair (j:=26958) (d:=39) p11629034203 p11629034281 (by decide +kernel))
private theorem p15667 : Nat.Prime 15667 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (373, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p373 .nil)))) (by decide +kernel)
private theorem p11629896107 : Nat.Prime 11629896107 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (47, 1), (53, 1), (149, 1), (15667, 1)]) (.cons p2 (.cons p47 (.cons p53 (.cons p149 (.cons p15667 .nil))))) (by decide +kernel)
private theorem p2633 : Nat.Prime 2633 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (47, 1)]) (.cons p2 (.cons p7 (.cons p47 .nil))) (by decide +kernel)
private theorem p1453737227 : Nat.Prime 1453737227 :=
  certified_prime (a:=2) (f:=[(2, 1), (59, 1), (2633, 1), (4679, 1)]) (.cons p2 (.cons p59 (.cons p2633 (.cons p4679 .nil)))) (by decide +kernel)
private theorem p11629897817 : Nat.Prime 11629897817 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (1453737227, 1)]) (.cons p2 (.cons p1453737227 .nil)) (by decide +kernel)
private theorem row26959 : Covered 26959 26960 :=
  one (certified_pair (j:=26959) (d:=855) p11629896107 p11629897817 (by decide +kernel))
private theorem p830768537 : Nat.Prime 830768537 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (449, 1), (17791, 1)]) (.cons p2 (.cons p13 (.cons p449 (.cons p17791 .nil)))) (by decide +kernel)
private theorem p11630759519 : Nat.Prime 11630759519 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (7, 1), (830768537, 1)]) (.cons p2 (.cons p7 (.cons p830768537 .nil))) (by decide +kernel)
private theorem p17053 : Nat.Prime 17053 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 2), (29, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 .nil)))) (by decide +kernel)
private theorem p170509 : Nat.Prime 170509 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (13, 1), (1093, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p1093 .nil)))) (by decide +kernel)
private theorem p11630759909 : Nat.Prime 11630759909 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (17053, 1), (170509, 1)]) (.cons p2 (.cons p17053 (.cons p170509 .nil))) (by decide +kernel)
private theorem row26960 : Covered 26960 26961 :=
  one (certified_pair (j:=26960) (d:=195) p11630759519 p11630759909 (by decide +kernel))
private theorem p85931 : Nat.Prime 85931 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (13, 1), (661, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p661 .nil)))) (by decide +kernel)
private theorem p5155861 : Nat.Prime 5155861 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (85931, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p85931 .nil)))) (by decide +kernel)
private theorem p11631622417 : Nat.Prime 11631622417 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 4), (3, 1), (47, 1), (5155861, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p5155861 .nil)))) (by decide +kernel)
private theorem p102031777 : Nat.Prime 102031777 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 2), (7, 1), (11, 1), (43, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p43 (.cons p107 .nil)))))) (by decide +kernel)
private theorem p11631622579 : Nat.Prime 11631622579 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (19, 1), (102031777, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p102031777 .nil)))) (by decide +kernel)
private theorem row26961 : Covered 26961 26962 :=
  one (certified_pair (j:=26961) (d:=81) p11631622417 p11631622579 (by decide +kernel))
private theorem p6761 : Nat.Prime 6761 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (13, 2)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p13523 : Nat.Prime 13523 :=
  certified_prime (a:=2) (f:=[(2, 1), (6761, 1)]) (.cons p2 (.cons p6761 .nil)) (by decide +kernel)
private theorem p22989101 : Nat.Prime 22989101 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (17, 1), (13523, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p13523 .nil)))) (by decide +kernel)
private theorem p11632485107 : Nat.Prime 11632485107 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (11, 1), (23, 1), (22989101, 1)]) (.cons p2 (.cons p11 (.cons p23 (.cons p22989101 .nil)))) (by decide +kernel)
private theorem p11632485521 : Nat.Prime 11632485521 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 4), (5, 1), (19, 1), (23, 1), (229, 1), (1453, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p23 (.cons p229 (.cons p1453 .nil)))))) (by decide +kernel)
private theorem row26962 : Covered 26962 26963 :=
  one (certified_pair (j:=26962) (d:=207) p11632485107 p11632485521 (by decide +kernel))
private theorem p2057543 : Nat.Prime 2057543 :=
  certified_prime (a:=5) (f:=[(2, 1), (257, 1), (4003, 1)]) (.cons p2 (.cons p257 (.cons p4003 .nil))) (by decide +kernel)
private theorem p11633348123 : Nat.Prime 11633348123 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (11, 1), (257, 1), (2057543, 1)]) (.cons p2 (.cons p11 (.cons p257 (.cons p2057543 .nil)))) (by decide +kernel)
private theorem p4909 : Nat.Prime 4909 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (409, 1)]) (.cons p2 (.cons p3 (.cons p409 .nil))) (by decide +kernel)
private theorem p11633348201 : Nat.Prime 11633348201 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 3), (5, 2), (17, 2), (41, 1), (4909, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p41 (.cons p4909 .nil))))) (by decide +kernel)
private theorem row26963 : Covered 26963 26964 :=
  one (certified_pair (j:=26963) (d:=39) p11633348123 p11633348201 (by decide +kernel))
private theorem p7331 : Nat.Prime 7331 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (733, 1)]) (.cons p2 (.cons p5 (.cons p733 .nil))) (by decide +kernel)
private theorem p43987 : Nat.Prime 43987 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7331, 1)]) (.cons p2 (.cons p3 (.cons p7331 .nil))) (by decide +kernel)
private theorem p20849839 : Nat.Prime 20849839 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (79, 1), (43987, 1)]) (.cons p2 (.cons p3 (.cons p79 (.cons p43987 .nil)))) (by decide +kernel)
private theorem p11634210163 : Nat.Prime 11634210163 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (3, 2), (31, 1), (20849839, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p20849839 .nil)))) (by decide +kernel)
private theorem p5623 : Nat.Prime 5623 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (937, 1)]) (.cons p2 (.cons p3 (.cons p937 .nil))) (by decide +kernel)
private theorem p11634211921 : Nat.Prime 11634211921 :=
  certified_prime_with_fuel (fuel:=34) (a:=14) (f:=[(2, 4), (3, 1), (5, 1), (37, 1), (233, 1), (5623, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 (.cons p233 (.cons p5623 .nil)))))) (by decide +kernel)
private theorem row26964 : Covered 26964 26965 :=
  one (certified_pair (j:=26964) (d:=879) p11634210163 p11634211921 (by decide +kernel))
private theorem p7523 : Nat.Prime 7523 :=
  certified_prime (a:=2) (f:=[(2, 1), (3761, 1)]) (.cons p2 (.cons p3761 .nil)) (by decide +kernel)
private theorem p6289229 : Nat.Prime 6289229 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (19, 1), (7523, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p7523 .nil)))) (by decide +kernel)
private theorem p11635073651 : Nat.Prime 11635073651 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 2), (37, 1), (6289229, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p6289229 .nil)))) (by decide +kernel)
private theorem p14321 : Nat.Prime 14321 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (179, 1)]) (.cons p2 (.cons p5 (.cons p179 .nil))) (by decide +kernel)
private theorem p1804447 : Nat.Prime 1804447 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (7, 1), (14321, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p14321 .nil)))) (by decide +kernel)
private theorem p11635074257 : Nat.Prime 11635074257 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (13, 1), (31, 1), (1804447, 1)]) (.cons p2 (.cons p13 (.cons p31 (.cons p1804447 .nil)))) (by decide +kernel)
private theorem row26965 : Covered 26965 26966 :=
  one (certified_pair (j:=26965) (d:=303) p11635073651 p11635074257 (by decide +kernel))
private theorem p13147 : Nat.Prime 13147 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (313, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p313 .nil)))) (by decide +kernel)
private theorem p11635936409 : Nat.Prime 11635936409 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (317, 1), (349, 1), (13147, 1)]) (.cons p2 (.cons p317 (.cons p349 (.cons p13147 .nil)))) (by decide +kernel)
private theorem p14813 : Nat.Prime 14813 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (23, 2)]) (.cons p2 (.cons p7 (.cons p23 .nil))) (by decide +kernel)
private theorem p392761 : Nat.Prime 392761 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (5, 1), (1091, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1091 .nil)))) (by decide +kernel)
private theorem p11635937387 : Nat.Prime 11635937387 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (14813, 1), (392761, 1)]) (.cons p2 (.cons p14813 (.cons p392761 .nil))) (by decide +kernel)
private theorem row26966 : Covered 26966 26967 :=
  one (certified_pair (j:=26966) (d:=489) p11635936409 p11635937387 (by decide +kernel))
private theorem p11636799007 : Nat.Prime 11636799007 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (3, 1), (7, 2), (41, 1), (953, 1), (1013, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p41 (.cons p953 (.cons p1013 .nil)))))) (by decide +kernel)
private theorem p11636800741 : Nat.Prime 11636800741 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 3), (5, 1), (131, 1), (179, 1), (919, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p131 (.cons p179 (.cons p919 .nil)))))) (by decide +kernel)
private theorem row26967 : Covered 26967 26968 :=
  one (certified_pair (j:=26967) (d:=867) p11636799007 p11636800741 (by decide +kernel))
private theorem p5907443 : Nat.Prime 5907443 :=
  certified_prime (a:=6) (f:=[(2, 1), (19, 1), (83, 1), (1873, 1)]) (.cons p2 (.cons p19 (.cons p83 (.cons p1873 .nil)))) (by decide +kernel)
private theorem p11637662711 : Nat.Prime 11637662711 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (5, 1), (197, 1), (5907443, 1)]) (.cons p2 (.cons p5 (.cons p197 (.cons p5907443 .nil)))) (by decide +kernel)
private theorem p11637663053 : Nat.Prime 11637663053 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (353, 1), (2591, 1), (3181, 1)]) (.cons p2 (.cons p353 (.cons p2591 (.cons p3181 .nil)))) (by decide +kernel)
private theorem row26968 : Covered 26968 26969 :=
  one (certified_pair (j:=26968) (d:=171) p11637662711 p11637663053 (by decide +kernel))
private theorem p1258219 : Nat.Prime 1258219 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (13, 1), (19, 1), (283, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 (.cons p283 .nil))))) (by decide +kernel)
private theorem p11638525751 : Nat.Prime 11638525751 :=
  certified_prime_with_fuel (fuel:=34) (a:=17) (f:=[(2, 1), (5, 3), (37, 1), (1258219, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p1258219 .nil)))) (by decide +kernel)
private theorem p23087 : Nat.Prime 23087 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (17, 1), (97, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p97 .nil)))) (by decide +kernel)
private theorem p11638526093 : Nat.Prime 11638526093 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (193, 1), (653, 1), (23087, 1)]) (.cons p2 (.cons p193 (.cons p653 (.cons p23087 .nil)))) (by decide +kernel)
private theorem row26969 : Covered 26969 26970 :=
  one (certified_pair (j:=26969) (d:=171) p11638525751 p11638526093 (by decide +kernel))
private theorem p7481 : Nat.Prime 7481 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (11, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p17 .nil)))) (by decide +kernel)
private theorem p2593 : Nat.Prime 2593 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 4)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p25931 : Nat.Prime 25931 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (2593, 1)]) (.cons p2 (.cons p5 (.cons p2593 .nil))) (by decide +kernel)
private theorem p11639388661 : Nat.Prime 11639388661 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (7481, 1), (25931, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7481 (.cons p25931 .nil))))) (by decide +kernel)
private theorem p18287 : Nat.Prime 18287 :=
  certified_prime (a:=5) (f:=[(2, 1), (41, 1), (223, 1)]) (.cons p2 (.cons p41 (.cons p223 .nil))) (by decide +kernel)
private theorem p146297 : Nat.Prime 146297 :=
  certified_prime (a:=3) (f:=[(2, 3), (18287, 1)]) (.cons p2 (.cons p18287 .nil)) (by decide +kernel)
private theorem p1939898221 : Nat.Prime 1939898221 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (13, 1), (17, 1), (146297, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p17 (.cons p146297 .nil)))))) (by decide +kernel)
private theorem p11639389327 : Nat.Prime 11639389327 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (3, 1), (1939898221, 1)]) (.cons p2 (.cons p3 (.cons p1939898221 .nil))) (by decide +kernel)
private theorem row26970 : Covered 26970 26971 :=
  one (certified_pair (j:=26970) (d:=333) p11639388661 p11639389327 (by decide +kernel))
private theorem p2803 : Nat.Prime 2803 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (467, 1)]) (.cons p2 (.cons p3 (.cons p467 .nil))) (by decide +kernel)
private theorem p269089 : Nat.Prime 269089 :=
  certified_prime (a:=13) (f:=[(2, 5), (3, 1), (2803, 1)]) (.cons p2 (.cons p3 (.cons p2803 .nil))) (by decide +kernel)
private theorem p11640251963 : Nat.Prime 11640251963 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (43, 1), (503, 1), (269089, 1)]) (.cons p2 (.cons p43 (.cons p503 (.cons p269089 .nil)))) (by decide +kernel)
private theorem p1023949 : Nat.Prime 1023949 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (19, 1), (499, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p499 .nil)))) (by decide +kernel)
private theorem p11640252233 : Nat.Prime 11640252233 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (7, 2), (29, 1), (1023949, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p1023949 .nil)))) (by decide +kernel)
private theorem row26971 : Covered 26971 26972 :=
  one (certified_pair (j:=26971) (d:=135) p11640251963 p11640252233 (by decide +kernel))
private theorem p2039 : Nat.Prime 2039 :=
  certified_prime (a:=7) (f:=[(2, 1), (1019, 1)]) (.cons p2 (.cons p1019 .nil)) (by decide +kernel)
private theorem p4079 : Nat.Prime 4079 :=
  certified_prime (a:=11) (f:=[(2, 1), (2039, 1)]) (.cons p2 (.cons p2039 .nil)) (by decide +kernel)
private theorem p10729 : Nat.Prime 10729 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (149, 1)]) (.cons p2 (.cons p3 (.cons p149 .nil))) (by decide +kernel)
private theorem p11641115207 : Nat.Prime 11641115207 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 1), (19, 1), (4079, 1), (10729, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p4079 (.cons p10729 .nil))))) (by decide +kernel)
private theorem p15809 : Nat.Prime 15809 :=
  certified_prime (a:=3) (f:=[(2, 6), (13, 1), (19, 1)]) (.cons p2 (.cons p13 (.cons p19 .nil))) (by decide +kernel)
private theorem p582055763 : Nat.Prime 582055763 :=
  certified_prime (a:=2) (f:=[(2, 1), (41, 1), (449, 1), (15809, 1)]) (.cons p2 (.cons p41 (.cons p449 (.cons p15809 .nil)))) (by decide +kernel)
private theorem p11641115261 : Nat.Prime 11641115261 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 2), (5, 1), (582055763, 1)]) (.cons p2 (.cons p5 (.cons p582055763 .nil))) (by decide +kernel)
private theorem row26972 : Covered 26972 26973 :=
  one (certified_pair (j:=26972) (d:=27) p11641115207 p11641115261 (by decide +kernel))
private theorem p53407 : Nat.Prime 53407 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 3), (23, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p43 .nil)))) (by decide +kernel)
private theorem p11641978303 : Nat.Prime 11641978303 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (3, 1), (47, 1), (773, 1), (53407, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p773 (.cons p53407 .nil))))) (by decide +kernel)
private theorem p15937 : Nat.Prime 15937 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p83 .nil))) (by decide +kernel)
private theorem p11641978501 : Nat.Prime 11641978501 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (5, 3), (487, 1), (15937, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p487 (.cons p15937 .nil))))) (by decide +kernel)
private theorem row26973 : Covered 26973 26974 :=
  one (certified_pair (j:=26973) (d:=99) p11641978303 p11641978501 (by decide +kernel))
private theorem p3049 : Nat.Prime 3049 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (127, 1)]) (.cons p2 (.cons p3 (.cons p127 .nil))) (by decide +kernel)
private theorem p12197 : Nat.Prime 12197 :=
  certified_prime (a:=2) (f:=[(2, 2), (3049, 1)]) (.cons p2 (.cons p3049 .nil)) (by decide +kernel)
private theorem p11642841503 : Nat.Prime 11642841503 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (239, 1), (1997, 1), (12197, 1)]) (.cons p2 (.cons p239 (.cons p1997 (.cons p12197 .nil)))) (by decide +kernel)
private theorem p9721 : Nat.Prime 9721 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 5), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p11642841701 : Nat.Prime 11642841701 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 2), (5, 2), (7, 1), (29, 1), (59, 1), (9721, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p29 (.cons p59 (.cons p9721 .nil)))))) (by decide +kernel)
private theorem row26974 : Covered 26974 26975 :=
  one (certified_pair (j:=26974) (d:=99) p11642841503 p11642841701 (by decide +kernel))
private theorem p4523 : Nat.Prime 4523 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (17, 1), (19, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p19 .nil)))) (by decide +kernel)
private theorem p643583 : Nat.Prime 643583 :=
  certified_prime (a:=5) (f:=[(2, 1), (83, 1), (3877, 1)]) (.cons p2 (.cons p83 (.cons p3877 .nil))) (by decide +kernel)
private theorem p11643703637 : Nat.Prime 11643703637 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (4523, 1), (643583, 1)]) (.cons p2 (.cons p4523 (.cons p643583 .nil))) (by decide +kernel)
private theorem p1223 : Nat.Prime 1223 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (47, 1)]) (.cons p2 (.cons p13 (.cons p47 .nil))) (by decide +kernel)
private theorem p2111 : Nat.Prime 2111 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (211, 1)]) (.cons p2 (.cons p5 (.cons p211 .nil))) (by decide +kernel)
private theorem p11643706031 : Nat.Prime 11643706031 :=
  certified_prime_with_fuel (fuel:=34) (a:=19) (f:=[(2, 1), (5, 1), (11, 1), (41, 1), (1223, 1), (2111, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p41 (.cons p1223 (.cons p2111 .nil)))))) (by decide +kernel)
private theorem row26975 : Covered 26975 26976 :=
  one (certified_pair (j:=26975) (d:=1197) p11643703637 p11643706031 (by decide +kernel))
private theorem p3823 : Nat.Prime 3823 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p11644567453 : Nat.Prime 11644567453 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 2), (3, 4), (7, 1), (17, 1), (79, 1), (3823, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p79 (.cons p3823 .nil)))))) (by decide +kernel)
private theorem p11644568743 : Nat.Prime 11644568743 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (197, 1), (257, 1), (38333, 1)]) (.cons p2 (.cons p3 (.cons p197 (.cons p257 (.cons p38333 .nil))))) (by decide +kernel)
private theorem row26976 : Covered 26976 26977 :=
  one (certified_pair (j:=26976) (d:=645) p11644567453 p11644568743 (by decide +kernel))
private theorem p11645431337 : Nat.Prime 11645431337 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (7, 2), (11, 1), (67, 1), (173, 1), (233, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p67 (.cons p173 (.cons p233 .nil)))))) (by decide +kernel)
private theorem p60923 : Nat.Prime 60923 :=
  certified_prime (a:=2) (f:=[(2, 1), (83, 1), (367, 1)]) (.cons p2 (.cons p83 (.cons p367 .nil))) (by decide +kernel)
private theorem p11645431451 : Nat.Prime 11645431451 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 2), (3823, 1), (60923, 1)]) (.cons p2 (.cons p5 (.cons p3823 (.cons p60923 .nil)))) (by decide +kernel)
private theorem row26977 : Covered 26977 26978 :=
  one (certified_pair (j:=26977) (d:=57) p11645431337 p11645431451 (by decide +kernel))
private theorem p393031 : Nat.Prime 393031 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (11, 1), (397, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p397 .nil))))) (by decide +kernel)
private theorem p11646294593 : Nat.Prime 11646294593 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 6), (463, 1), (393031, 1)]) (.cons p2 (.cons p463 (.cons p393031 .nil))) (by decide +kernel)
private theorem p2306197 : Nat.Prime 2306197 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (29, 1), (47, 2)]) (.cons p2 (.cons p3 (.cons p29 (.cons p47 .nil)))) (by decide +kernel)
private theorem p11646294851 : Nat.Prime 11646294851 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 2), (101, 1), (2306197, 1)]) (.cons p2 (.cons p5 (.cons p101 (.cons p2306197 .nil)))) (by decide +kernel)
private theorem row26978 : Covered 26978 26979 :=
  one (certified_pair (j:=26978) (d:=129) p11646294593 p11646294851 (by decide +kernel))
private theorem p17989 : Nat.Prime 17989 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1499, 1)]) (.cons p2 (.cons p3 (.cons p1499 .nil))) (by decide +kernel)
private theorem p176472091 : Nat.Prime 176472091 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (109, 1), (17989, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p109 (.cons p17989 .nil))))) (by decide +kernel)
private theorem p11647158007 : Nat.Prime 11647158007 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (176472091, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p176472091 .nil)))) (by decide +kernel)
private theorem p1747 : Nat.Prime 1747 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (97, 1)]) (.cons p2 (.cons p3 (.cons p97 .nil))) (by decide +kernel)
private theorem p11647158157 : Nat.Prime 11647158157 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 5), (19, 3), (1747, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p1747 .nil)))) (by decide +kernel)
private theorem row26979 : Covered 26979 26980 :=
  one (certified_pair (j:=26979) (d:=75) p11647158007 p11647158157 (by decide +kernel))
private theorem p482759 : Nat.Prime 482759 :=
  certified_prime (a:=7) (f:=[(2, 1), (281, 1), (859, 1)]) (.cons p2 (.cons p281 (.cons p859 .nil))) (by decide +kernel)
private theorem p965519 : Nat.Prime 965519 :=
  certified_prime (a:=7) (f:=[(2, 1), (482759, 1)]) (.cons p2 (.cons p482759 .nil)) (by decide +kernel)
private theorem p5824010609 : Nat.Prime 5824010609 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (13, 1), (29, 1), (965519, 1)]) (.cons p2 (.cons p13 (.cons p29 (.cons p965519 .nil)))) (by decide +kernel)
private theorem p11648021219 : Nat.Prime 11648021219 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5824010609, 1)]) (.cons p2 (.cons p5824010609 .nil)) (by decide +kernel)
private theorem p11648021729 : Nat.Prime 11648021729 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (7, 1), (163, 1), (263, 1), (1213, 1)]) (.cons p2 (.cons p7 (.cons p163 (.cons p263 (.cons p1213 .nil))))) (by decide +kernel)
private theorem row26980 : Covered 26980 26981 :=
  one (certified_pair (j:=26980) (d:=255) p11648021219 p11648021729 (by decide +kernel))
private theorem p4049 : Nat.Prime 4049 :=
  certified_prime (a:=3) (f:=[(2, 4), (11, 1), (23, 1)]) (.cons p2 (.cons p11 (.cons p23 .nil))) (by decide +kernel)
private theorem p11648883923 : Nat.Prime 11648883923 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (13, 1), (17, 1), (23, 1), (283, 1), (4049, 1)]) (.cons p2 (.cons p13 (.cons p17 (.cons p23 (.cons p283 (.cons p4049 .nil)))))) (by decide +kernel)
private theorem p1806589 : Nat.Prime 1806589 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (7, 1), (67, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p67 (.cons p107 .nil))))) (by decide +kernel)
private theorem p11648885873 : Nat.Prime 11648885873 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (13, 1), (31, 1), (1806589, 1)]) (.cons p2 (.cons p13 (.cons p31 (.cons p1806589 .nil)))) (by decide +kernel)
private theorem row26981 : Covered 26981 26982 :=
  one (certified_pair (j:=26981) (d:=975) p11648883923 p11648885873 (by decide +kernel))
private theorem p87433 : Nat.Prime 87433 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (3643, 1)]) (.cons p2 (.cons p3 (.cons p3643 .nil))) (by decide +kernel)
private theorem p11649747787 : Nat.Prime 11649747787 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (53, 1), (419, 1), (87433, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p419 (.cons p87433 .nil))))) (by decide +kernel)
private theorem p176191 : Nat.Prime 176191 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (839, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p839 .nil))))) (by decide +kernel)
private theorem p11649748921 : Nat.Prime 11649748921 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (19, 1), (29, 1), (176191, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p29 (.cons p176191 .nil)))))) (by decide +kernel)
private theorem row26982 : Covered 26982 26983 :=
  one (certified_pair (j:=26982) (d:=567) p11649747787 p11649748921 (by decide +kernel))
private theorem p24481 : Nat.Prime 24481 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 2), (5, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p2154329 : Nat.Prime 2154329 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (24481, 1)]) (.cons p2 (.cons p11 (.cons p24481 .nil))) (by decide +kernel)
private theorem p728163203 : Nat.Prime 728163203 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 2), (2154329, 1)]) (.cons p2 (.cons p13 (.cons p2154329 .nil))) (by decide +kernel)
private theorem p1456326407 : Nat.Prime 1456326407 :=
  certified_prime (a:=5) (f:=[(2, 1), (728163203, 1)]) (.cons p2 (.cons p728163203 .nil)) (by decide +kernel)
private theorem p11650611257 : Nat.Prime 11650611257 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (1456326407, 1)]) (.cons p2 (.cons p1456326407 .nil)) (by decide +kernel)
private theorem p56556371 : Nat.Prime 56556371 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (13, 1), (439, 1), (991, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p439 (.cons p991 .nil))))) (by decide +kernel)
private theorem p11650612427 : Nat.Prime 11650612427 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (103, 1), (56556371, 1)]) (.cons p2 (.cons p103 (.cons p56556371 .nil))) (by decide +kernel)
private theorem row26983 : Covered 26983 26984 :=
  one (certified_pair (j:=26983) (d:=585) p11650611257 p11650612427 (by decide +kernel))
private theorem p11651475221 : Nat.Prime 11651475221 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 2), (5, 1), (7, 1), (11, 1), (43, 1), (251, 1), (701, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p43 (.cons p251 (.cons p701 .nil))))))) (by decide +kernel)
private theorem p3853 : Nat.Prime 3853 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (107, 1)]) (.cons p2 (.cons p3 (.cons p107 .nil))) (by decide +kernel)
private theorem p3328993 : Nat.Prime 3328993 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 3), (3853, 1)]) (.cons p2 (.cons p3 (.cons p3853 .nil))) (by decide +kernel)
private theorem p5825737751 : Nat.Prime 5825737751 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 3), (7, 1), (3328993, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p3328993 .nil)))) (by decide +kernel)
private theorem p11651475503 : Nat.Prime 11651475503 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (5825737751, 1)]) (.cons p2 (.cons p5825737751 .nil)) (by decide +kernel)
private theorem row26984 : Covered 26984 26985 :=
  one (certified_pair (j:=26984) (d:=141) p11651475221 p11651475503 (by decide +kernel))
private theorem p79769 : Nat.Prime 79769 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 2), (59, 1)]) (.cons p2 (.cons p13 (.cons p59 .nil))) (by decide +kernel)
private theorem p5902907 : Nat.Prime 5902907 :=
  certified_prime (a:=2) (f:=[(2, 1), (37, 1), (79769, 1)]) (.cons p2 (.cons p37 (.cons p79769 .nil))) (by decide +kernel)
private theorem p11652338419 : Nat.Prime 11652338419 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (3, 1), (7, 1), (47, 1), (5902907, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p47 (.cons p5902907 .nil))))) (by decide +kernel)
private theorem p5477 : Nat.Prime 5477 :=
  certified_prime (a:=2) (f:=[(2, 2), (37, 2)]) (.cons p2 (.cons p37 .nil)) (by decide +kernel)
private theorem p11652339409 : Nat.Prime 11652339409 :=
  certified_prime_with_fuel (fuel:=34) (a:=19) (f:=[(2, 4), (3, 1), (127, 1), (349, 1), (5477, 1)]) (.cons p2 (.cons p3 (.cons p127 (.cons p349 (.cons p5477 .nil))))) (by decide +kernel)
private theorem row26985 : Covered 26985 26986 :=
  one (certified_pair (j:=26985) (d:=495) p11652338419 p11652339409 (by decide +kernel))
private theorem p2693 : Nat.Prime 2693 :=
  certified_prime (a:=2) (f:=[(2, 2), (673, 1)]) (.cons p2 (.cons p673 .nil)) (by decide +kernel)
private theorem p242371 : Nat.Prime 242371 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (2693, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2693 .nil)))) (by decide +kernel)
private theorem p2423711 : Nat.Prime 2423711 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (242371, 1)]) (.cons p2 (.cons p5 (.cons p242371 .nil))) (by decide +kernel)
private theorem p11653202489 : Nat.Prime 11653202489 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (601, 1), (2423711, 1)]) (.cons p2 (.cons p601 (.cons p2423711 .nil))) (by decide +kernel)
private theorem p529691023 : Nat.Prime 529691023 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (7, 1), (701, 1), (1999, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p701 (.cons p1999 .nil))))) (by decide +kernel)
private theorem p11653202507 : Nat.Prime 11653202507 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (11, 1), (529691023, 1)]) (.cons p2 (.cons p11 (.cons p529691023 .nil))) (by decide +kernel)
private theorem row26986 : Covered 26986 26987 :=
  one (certified_pair (j:=26986) (d:=9) p11653202489 p11653202507 (by decide +kernel))
private theorem p5153 : Nat.Prime 5153 :=
  certified_prime (a:=5) (f:=[(2, 5), (7, 1), (23, 1)]) (.cons p2 (.cons p7 (.cons p23 .nil))) (by decide +kernel)
private theorem p14879 : Nat.Prime 14879 :=
  certified_prime (a:=7) (f:=[(2, 1), (43, 1), (173, 1)]) (.cons p2 (.cons p43 (.cons p173 .nil))) (by decide +kernel)
private theorem p5827033013 : Nat.Prime 5827033013 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (19, 1), (5153, 1), (14879, 1)]) (.cons p2 (.cons p19 (.cons p5153 (.cons p14879 .nil)))) (by decide +kernel)
private theorem p11654066027 : Nat.Prime 11654066027 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5827033013, 1)]) (.cons p2 (.cons p5827033013 .nil)) (by decide +kernel)
private theorem p6983 : Nat.Prime 6983 :=
  certified_prime (a:=5) (f:=[(2, 1), (3491, 1)]) (.cons p2 (.cons p3491 .nil)) (by decide +kernel)
private theorem p13967 : Nat.Prime 13967 :=
  certified_prime (a:=5) (f:=[(2, 1), (6983, 1)]) (.cons p2 (.cons p6983 .nil)) (by decide +kernel)
private theorem p8324333 : Nat.Prime 8324333 :=
  certified_prime (a:=2) (f:=[(2, 2), (149, 1), (13967, 1)]) (.cons p2 (.cons p149 (.cons p13967 .nil))) (by decide +kernel)
private theorem p11654066201 : Nat.Prime 11654066201 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 3), (5, 2), (7, 1), (8324333, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p8324333 .nil)))) (by decide +kernel)
private theorem row26987 : Covered 26987 26988 :=
  one (certified_pair (j:=26987) (d:=87) p11654066027 p11654066201 (by decide +kernel))
private theorem p25601 : Nat.Prime 25601 :=
  certified_prime (a:=3) (f:=[(2, 10), (5, 2)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p51203 : Nat.Prime 51203 :=
  certified_prime (a:=2) (f:=[(2, 1), (25601, 1)]) (.cons p2 (.cons p25601 .nil)) (by decide +kernel)
private theorem p11654929267 : Nat.Prime 11654929267 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (59, 1), (643, 1), (51203, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p643 (.cons p51203 .nil))))) (by decide +kernel)
private theorem p242811047 : Nat.Prime 242811047 :=
  certified_prime (a:=5) (f:=[(2, 1), (23, 1), (89, 1), (127, 1), (467, 1)]) (.cons p2 (.cons p23 (.cons p89 (.cons p127 (.cons p467 .nil))))) (by decide +kernel)
private theorem p11654930257 : Nat.Prime 11654930257 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 4), (3, 1), (242811047, 1)]) (.cons p2 (.cons p3 (.cons p242811047 .nil))) (by decide +kernel)
private theorem row26988 : Covered 26988 26989 :=
  one (certified_pair (j:=26988) (d:=495) p11654929267 p11654930257 (by decide +kernel))
private theorem p11655793277 : Nat.Prime 11655793277 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (19, 2), (1787, 1), (4517, 1)]) (.cons p2 (.cons p19 (.cons p1787 (.cons p4517 .nil)))) (by decide +kernel)
private theorem p1447 : Nat.Prime 1447 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (241, 1)]) (.cons p2 (.cons p3 (.cons p241 .nil))) (by decide +kernel)
private theorem p6581 : Nat.Prime 6581 :=
  certified_prime (a:=14) (f:=[(2, 2), (5, 1), (7, 1), (47, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p47 .nil)))) (by decide +kernel)
private theorem p57136243 : Nat.Prime 57136243 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1447, 1), (6581, 1)]) (.cons p2 (.cons p3 (.cons p1447 (.cons p6581 .nil)))) (by decide +kernel)
private theorem p342817459 : Nat.Prime 342817459 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (57136243, 1)]) (.cons p2 (.cons p3 (.cons p57136243 .nil))) (by decide +kernel)
private theorem p11655793607 : Nat.Prime 11655793607 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (17, 1), (342817459, 1)]) (.cons p2 (.cons p17 (.cons p342817459 .nil))) (by decide +kernel)
private theorem row26989 : Covered 26989 26990 :=
  one (certified_pair (j:=26989) (d:=165) p11655793277 p11655793607 (by decide +kernel))
private theorem p8581 : Nat.Prime 8581 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p13 .nil))))) (by decide +kernel)
private theorem p51487 : Nat.Prime 51487 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (8581, 1)]) (.cons p2 (.cons p3 (.cons p8581 .nil))) (by decide +kernel)
private theorem p582832841 : Nat.Prime 582832841 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (283, 1), (51487, 1)]) (.cons p2 (.cons p5 (.cons p283 (.cons p51487 .nil)))) (by decide +kernel)
private theorem p11656656821 : Nat.Prime 11656656821 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (582832841, 1)]) (.cons p2 (.cons p5 (.cons p582832841 .nil))) (by decide +kernel)
private theorem p37649 : Nat.Prime 37649 :=
  certified_prime (a:=3) (f:=[(2, 4), (13, 1), (181, 1)]) (.cons p2 (.cons p13 (.cons p181 .nil))) (by decide +kernel)
private theorem p25801 : Nat.Prime 25801 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 2), (43, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43 .nil)))) (by decide +kernel)
private theorem p154807 : Nat.Prime 154807 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (25801, 1)]) (.cons p2 (.cons p3 (.cons p25801 .nil))) (by decide +kernel)
private theorem p11656657487 : Nat.Prime 11656657487 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (37649, 1), (154807, 1)]) (.cons p2 (.cons p37649 (.cons p154807 .nil))) (by decide +kernel)
private theorem row26990 : Covered 26990 26991 :=
  one (certified_pair (j:=26990) (d:=333) p11656656821 p11656657487 (by decide +kernel))
private theorem p21588001 : Nat.Prime 21588001 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 1), (5, 3), (7, 1), (257, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p257 .nil))))) (by decide +kernel)
private theorem p647640031 : Nat.Prime 647640031 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (21588001, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p21588001 .nil)))) (by decide +kernel)
private theorem p11657520559 : Nat.Prime 11657520559 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (647640031, 1)]) (.cons p2 (.cons p3 (.cons p647640031 .nil))) (by decide +kernel)
private theorem p2706017 : Nat.Prime 2706017 :=
  certified_prime (a:=3) (f:=[(2, 5), (103, 1), (821, 1)]) (.cons p2 (.cons p103 (.cons p821 .nil))) (by decide +kernel)
private theorem p11657521237 : Nat.Prime 11657521237 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (359, 1), (2706017, 1)]) (.cons p2 (.cons p3 (.cons p359 (.cons p2706017 .nil)))) (by decide +kernel)
private theorem row26991 : Covered 26991 26992 :=
  one (certified_pair (j:=26991) (d:=339) p11657520559 p11657521237 (by decide +kernel))
private theorem p2251 : Nat.Prime 2251 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (5, 3)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p2701201 : Nat.Prime 2701201 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 2), (2251, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2251 .nil)))) (by decide +kernel)
private theorem p5829191759 : Nat.Prime 5829191759 :=
  certified_prime_with_fuel (fuel:=33) (a:=29) (f:=[(2, 1), (13, 1), (83, 1), (2701201, 1)]) (.cons p2 (.cons p13 (.cons p83 (.cons p2701201 .nil)))) (by decide +kernel)
private theorem p11658383519 : Nat.Prime 11658383519 :=
  certified_prime_with_fuel (fuel:=34) (a:=17) (f:=[(2, 1), (5829191759, 1)]) (.cons p2 (.cons p5829191759 .nil)) (by decide +kernel)
private theorem p1291 : Nat.Prime 1291 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43 .nil)))) (by decide +kernel)
private theorem p1427 : Nat.Prime 1427 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (31, 1)]) (.cons p2 (.cons p23 (.cons p31 .nil))) (by decide +kernel)
private theorem p19979 : Nat.Prime 19979 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (1427, 1)]) (.cons p2 (.cons p7 (.cons p1427 .nil))) (by decide +kernel)
private theorem p11658385829 : Nat.Prime 11658385829 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (113, 1), (1291, 1), (19979, 1)]) (.cons p2 (.cons p113 (.cons p1291 (.cons p19979 .nil)))) (by decide +kernel)
private theorem row26992 : Covered 26992 26993 :=
  one (certified_pair (j:=26992) (d:=1155) p11658383519 p11658385829 (by decide +kernel))
private theorem p300977 : Nat.Prime 300977 :=
  certified_prime (a:=3) (f:=[(2, 4), (13, 1), (1447, 1)]) (.cons p2 (.cons p13 (.cons p1447 .nil))) (by decide +kernel)
private theorem p11659247027 : Nat.Prime 11659247027 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (2767, 1), (300977, 1)]) (.cons p2 (.cons p7 (.cons p2767 (.cons p300977 .nil)))) (by decide +kernel)
private theorem p3267727 : Nat.Prime 3267727 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (11, 2), (643, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p643 .nil))))) (by decide +kernel)
private theorem p11659249937 : Nat.Prime 11659249937 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (223, 1), (3267727, 1)]) (.cons p2 (.cons p223 (.cons p3267727 .nil))) (by decide +kernel)
private theorem row26993 : Covered 26993 26994 :=
  one (certified_pair (j:=26993) (d:=1455) p11659247027 p11659249937 (by decide +kernel))
private theorem p2800219 : Nat.Prime 2800219 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (41, 1), (11383, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p11383 .nil)))) (by decide +kernel)
private theorem p11660111917 : Nat.Prime 11660111917 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 2), (3, 1), (347, 1), (2800219, 1)]) (.cons p2 (.cons p3 (.cons p347 (.cons p2800219 .nil)))) (by decide +kernel)
private theorem p2999 : Nat.Prime 2999 :=
  certified_prime (a:=17) (f:=[(2, 1), (1499, 1)]) (.cons p2 (.cons p1499 .nil)) (by decide +kernel)
private theorem p16194601 : Nat.Prime 16194601 :=
  certified_prime (a:=19) (f:=[(2, 3), (3, 3), (5, 2), (2999, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2999 .nil)))) (by decide +kernel)
private theorem p1943352121 : Nat.Prime 1943352121 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 1), (5, 1), (16194601, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p16194601 .nil)))) (by decide +kernel)
private theorem p11660112727 : Nat.Prime 11660112727 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (1943352121, 1)]) (.cons p2 (.cons p3 (.cons p1943352121 .nil))) (by decide +kernel)
private theorem row26994 : Covered 26994 26995 :=
  one (certified_pair (j:=26994) (d:=405) p11660111917 p11660112727 (by decide +kernel))
private theorem p1097 : Nat.Prime 1097 :=
  certified_prime (a:=3) (f:=[(2, 3), (137, 1)]) (.cons p2 (.cons p137 .nil)) (by decide +kernel)
private theorem p20521 : Nat.Prime 20521 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 3), (5, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p11660976167 : Nat.Prime 11660976167 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (7, 1), (37, 1), (1097, 1), (20521, 1)]) (.cons p2 (.cons p7 (.cons p37 (.cons p1097 (.cons p20521 .nil))))) (by decide +kernel)
private theorem p190913 : Nat.Prime 190913 :=
  certified_prime (a:=3) (f:=[(2, 6), (19, 1), (157, 1)]) (.cons p2 (.cons p19 (.cons p157 .nil))) (by decide +kernel)
private theorem p1145479 : Nat.Prime 1145479 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (190913, 1)]) (.cons p2 (.cons p3 (.cons p190913 .nil))) (by decide +kernel)
private theorem p11660976221 : Nat.Prime 11660976221 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (509, 1), (1145479, 1)]) (.cons p2 (.cons p5 (.cons p509 (.cons p1145479 .nil)))) (by decide +kernel)
private theorem row26995 : Covered 26995 26996 :=
  one (certified_pair (j:=26995) (d:=27) p11660976167 p11660976221 (by decide +kernel))
private theorem p17159 : Nat.Prime 17159 :=
  certified_prime (a:=7) (f:=[(2, 1), (23, 1), (373, 1)]) (.cons p2 (.cons p23 (.cons p373 .nil))) (by decide +kernel)
private theorem p7079 : Nat.Prime 7079 :=
  certified_prime (a:=7) (f:=[(2, 1), (3539, 1)]) (.cons p2 (.cons p3539 .nil)) (by decide +kernel)
private theorem p14159 : Nat.Prime 14159 :=
  certified_prime (a:=13) (f:=[(2, 1), (7079, 1)]) (.cons p2 (.cons p7079 .nil)) (by decide +kernel)
private theorem p339817 : Nat.Prime 339817 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (14159, 1)]) (.cons p2 (.cons p3 (.cons p14159 .nil))) (by decide +kernel)
private theorem p11661839807 : Nat.Prime 11661839807 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (17159, 1), (339817, 1)]) (.cons p2 (.cons p17159 (.cons p339817 .nil))) (by decide +kernel)
private theorem p15121 : Nat.Prime 15121 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 3), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p423389 : Nat.Prime 423389 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (15121, 1)]) (.cons p2 (.cons p7 (.cons p15121 .nil))) (by decide +kernel)
private theorem p846779 : Nat.Prime 846779 :=
  certified_prime (a:=2) (f:=[(2, 1), (423389, 1)]) (.cons p2 (.cons p423389 .nil)) (by decide +kernel)
private theorem p11661840389 : Nat.Prime 11661840389 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (11, 1), (313, 1), (846779, 1)]) (.cons p2 (.cons p11 (.cons p313 (.cons p846779 .nil)))) (by decide +kernel)
private theorem row26996 : Covered 26996 26997 :=
  one (certified_pair (j:=26996) (d:=291) p11661839807 p11661840389 (by decide +kernel))
private theorem p11662703761 : Nat.Prime 11662703761 :=
  certified_prime_with_fuel (fuel:=34) (a:=19) (f:=[(2, 4), (3, 1), (5, 1), (223, 1), (359, 1), (607, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p223 (.cons p359 (.cons p607 .nil)))))) (by decide +kernel)
private theorem p95621 : Nat.Prime 95621 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (7, 1), (683, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p683 .nil)))) (by decide +kernel)
private theorem p5354777 : Nat.Prime 5354777 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (95621, 1)]) (.cons p2 (.cons p7 (.cons p95621 .nil))) (by decide +kernel)
private theorem p11662704307 : Nat.Prime 11662704307 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (3, 2), (11, 2), (5354777, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p5354777 .nil)))) (by decide +kernel)
private theorem row26997 : Covered 26997 26998 :=
  one (certified_pair (j:=26997) (d:=273) p11662703761 p11662704307 (by decide +kernel))
private theorem p3389 : Nat.Prime 3389 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (11, 2)]) (.cons p2 (.cons p7 (.cons p11 .nil))) (by decide +kernel)
private theorem p6779 : Nat.Prime 6779 :=
  certified_prime (a:=2) (f:=[(2, 1), (3389, 1)]) (.cons p2 (.cons p3389 .nil)) (by decide +kernel)
private theorem p7681 : Nat.Prime 7681 :=
  certified_prime (a:=17) (f:=[(2, 9), (3, 1), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p11663567777 : Nat.Prime 11663567777 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (7, 1), (6779, 1), (7681, 1)]) (.cons p2 (.cons p7 (.cons p6779 (.cons p7681 .nil)))) (by decide +kernel)
private theorem p895957 : Nat.Prime 895957 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (197, 1), (379, 1)]) (.cons p2 (.cons p3 (.cons p197 (.cons p379 .nil)))) (by decide +kernel)
private theorem p11663568227 : Nat.Prime 11663568227 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (23, 1), (283, 1), (895957, 1)]) (.cons p2 (.cons p23 (.cons p283 (.cons p895957 .nil)))) (by decide +kernel)
private theorem row26998 : Covered 26998 26999 :=
  one (certified_pair (j:=26998) (d:=225) p11663567777 p11663568227 (by decide +kernel))
private theorem p2971 : Nat.Prime 2971 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 3), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p4159 : Nat.Prime 4159 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p49425557 : Nat.Prime 49425557 :=
  certified_prime (a:=2) (f:=[(2, 2), (2971, 1), (4159, 1)]) (.cons p2 (.cons p2971 (.cons p4159 .nil))) (by decide +kernel)
private theorem p11664431453 : Nat.Prime 11664431453 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (59, 1), (49425557, 1)]) (.cons p2 (.cons p59 (.cons p49425557 .nil))) (by decide +kernel)
private theorem p11664432551 : Nat.Prime 11664432551 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 1), (5, 2), (293, 1), (709, 1), (1123, 1)]) (.cons p2 (.cons p5 (.cons p293 (.cons p709 (.cons p1123 .nil))))) (by decide +kernel)
private theorem row26999 : Covered 26999 27000 :=
  one (certified_pair (j:=26999) (d:=549) p11664431453 p11664432551 (by decide +kernel))
private theorem p3797 : Nat.Prime 3797 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (73, 1)]) (.cons p2 (.cons p13 (.cons p73 .nil))) (by decide +kernel)
private theorem p11665295281 : Nat.Prime 11665295281 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 4), (3, 2), (5, 1), (17, 1), (251, 1), (3797, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p251 (.cons p3797 .nil)))))) (by decide +kernel)
private theorem p54167 : Nat.Prime 54167 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (53, 1), (73, 1)]) (.cons p2 (.cons p7 (.cons p53 (.cons p73 .nil)))) (by decide +kernel)
private theorem p11665296787 : Nat.Prime 11665296787 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (13, 1), (251, 1), (54167, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p251 (.cons p54167 .nil)))))) (by decide +kernel)
private theorem row27000 : Covered 27000 27001 :=
  one (certified_pair (j:=27000) (d:=753) p11665295281 p11665296787 (by decide +kernel))
private theorem p248597 : Nat.Prime 248597 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (3271, 1)]) (.cons p2 (.cons p19 (.cons p3271 .nil))) (by decide +kernel)
private theorem p11666160017 : Nat.Prime 11666160017 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (7, 1), (419, 1), (248597, 1)]) (.cons p2 (.cons p7 (.cons p419 (.cons p248597 .nil)))) (by decide +kernel)
private theorem p124108087 : Nat.Prime 124108087 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (53, 1), (383, 1), (1019, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p383 (.cons p1019 .nil))))) (by decide +kernel)
private theorem p11666160179 : Nat.Prime 11666160179 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (47, 1), (124108087, 1)]) (.cons p2 (.cons p47 (.cons p124108087 .nil))) (by decide +kernel)
private theorem row27001 : Covered 27001 27002 :=
  one (certified_pair (j:=27001) (d:=81) p11666160017 p11666160179 (by decide +kernel))
private theorem p32099 : Nat.Prime 32099 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (1459, 1)]) (.cons p2 (.cons p11 (.cons p1459 .nil))) (by decide +kernel)
private theorem p11667023531 : Nat.Prime 11667023531 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (19, 1), (1913, 1), (32099, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p1913 (.cons p32099 .nil))))) (by decide +kernel)
private theorem p7573 : Nat.Prime 7573 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (631, 1)]) (.cons p2 (.cons p3 (.cons p631 .nil))) (by decide +kernel)
private theorem p24718273 : Nat.Prime 24718273 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1), (17, 1), (7573, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p7573 .nil)))) (by decide +kernel)
private theorem p11667024857 : Nat.Prime 11667024857 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (59, 1), (24718273, 1)]) (.cons p2 (.cons p59 (.cons p24718273 .nil))) (by decide +kernel)
private theorem row27002 : Covered 27002 27003 :=
  one (certified_pair (j:=27002) (d:=663) p11667023531 p11667024857 (by decide +kernel))
private theorem p11667888241 : Nat.Prime 11667888241 :=
  certified_prime_with_fuel (fuel:=34) (a:=19) (f:=[(2, 4), (3, 1), (5, 1), (41, 2), (28921, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 (.cons p28921 .nil))))) (by decide +kernel)
private theorem p454357 : Nat.Prime 454357 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (7, 1), (601, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p601 .nil)))) (by decide +kernel)
private theorem p18174281 : Nat.Prime 18174281 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (454357, 1)]) (.cons p2 (.cons p5 (.cons p454357 .nil))) (by decide +kernel)
private theorem p11667888403 : Nat.Prime 11667888403 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (107, 1), (18174281, 1)]) (.cons p2 (.cons p3 (.cons p107 (.cons p18174281 .nil)))) (by decide +kernel)
private theorem row27003 : Covered 27003 27004 :=
  one (certified_pair (j:=27003) (d:=81) p11667888241 p11667888403 (by decide +kernel))
private theorem p18439 : Nat.Prime 18439 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (439, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p439 .nil)))) (by decide +kernel)
private theorem p11668752371 : Nat.Prime 11668752371 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (11, 2), (523, 1), (18439, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p523 (.cons p18439 .nil))))) (by decide +kernel)
private theorem p35353 : Nat.Prime 35353 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (491, 1)]) (.cons p2 (.cons p3 (.cons p491 .nil))) (by decide +kernel)
private theorem p11668752593 : Nat.Prime 11668752593 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (7, 2), (421, 1), (35353, 1)]) (.cons p2 (.cons p7 (.cons p421 (.cons p35353 .nil)))) (by decide +kernel)
private theorem row27004 : Covered 27004 27005 :=
  one (certified_pair (j:=27004) (d:=111) p11668752371 p11668752593 (by decide +kernel))
private theorem p110090713 : Nat.Prime 110090713 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (19, 1), (127, 1), (1901, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p127 (.cons p1901 .nil))))) (by decide +kernel)
private theorem p11669615579 : Nat.Prime 11669615579 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (53, 1), (110090713, 1)]) (.cons p2 (.cons p53 (.cons p110090713 .nil))) (by decide +kernel)
private theorem p12907 : Nat.Prime 12907 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (239, 1)]) (.cons p2 (.cons p3 (.cons p239 .nil))) (by decide +kernel)
private theorem p309769 : Nat.Prime 309769 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (12907, 1)]) (.cons p2 (.cons p3 (.cons p12907 .nil))) (by decide +kernel)
private theorem p11669617769 : Nat.Prime 11669617769 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (17, 1), (277, 1), (309769, 1)]) (.cons p2 (.cons p17 (.cons p277 (.cons p309769 .nil)))) (by decide +kernel)
private theorem row27005 : Covered 27005 27006 :=
  one (certified_pair (j:=27005) (d:=1095) p11669615579 p11669617769 (by decide +kernel))
private theorem p3119 : Nat.Prime 3119 :=
  certified_prime (a:=7) (f:=[(2, 1), (1559, 1)]) (.cons p2 (.cons p1559 .nil)) (by decide +kernel)
private theorem p11670480823 : Nat.Prime 11670480823 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (7, 2), (11, 1), (13, 1), (89, 1), (3119, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p13 (.cons p89 (.cons p3119 .nil))))))) (by decide +kernel)
private theorem p7333 : Nat.Prime 7333 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (13, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p47 .nil)))) (by decide +kernel)
private theorem p117329 : Nat.Prime 117329 :=
  certified_prime (a:=3) (f:=[(2, 4), (7333, 1)]) (.cons p2 (.cons p7333 .nil)) (by decide +kernel)
private theorem p11670480973 : Nat.Prime 11670480973 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 4), (307, 1), (117329, 1)]) (.cons p2 (.cons p3 (.cons p307 (.cons p117329 .nil)))) (by decide +kernel)
private theorem row27006 : Covered 27006 27007 :=
  one (certified_pair (j:=27006) (d:=75) p11670480823 p11670480973 (by decide +kernel))
private theorem p92941 : Nat.Prime 92941 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (1549, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1549 .nil)))) (by decide +kernel)
private theorem p11671344899 : Nat.Prime 11671344899 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (37, 1), (1697, 1), (92941, 1)]) (.cons p2 (.cons p37 (.cons p1697 (.cons p92941 .nil)))) (by decide +kernel)
private theorem p22807 : Nat.Prime 22807 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p181 .nil)))) (by decide +kernel)
private theorem p11671345409 : Nat.Prime 11671345409 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 8), (1999, 1), (22807, 1)]) (.cons p2 (.cons p1999 (.cons p22807 .nil))) (by decide +kernel)
private theorem row27007 : Covered 27007 27008 :=
  one (certified_pair (j:=27007) (d:=255) p11671344899 p11671345409 (by decide +kernel))
private theorem p973333 : Nat.Prime 973333 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (19, 1), (1423, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p1423 .nil)))) (by decide +kernel)
private theorem p11672209337 : Nat.Prime 11672209337 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (1499, 1), (973333, 1)]) (.cons p2 (.cons p1499 (.cons p973333 .nil))) (by decide +kernel)
private theorem p9067 : Nat.Prime 9067 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1511, 1)]) (.cons p2 (.cons p3 (.cons p1511 .nil))) (by decide +kernel)
private theorem p1777133 : Nat.Prime 1777133 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (9067, 1)]) (.cons p2 (.cons p7 (.cons p9067 .nil))) (by decide +kernel)
private theorem p5836104773 : Nat.Prime 5836104773 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (821, 1), (1777133, 1)]) (.cons p2 (.cons p821 (.cons p1777133 .nil))) (by decide +kernel)
private theorem p11672209547 : Nat.Prime 11672209547 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5836104773, 1)]) (.cons p2 (.cons p5836104773 .nil)) (by decide +kernel)
private theorem row27008 : Covered 27008 27009 :=
  one (certified_pair (j:=27008) (d:=105) p11672209337 p11672209547 (by decide +kernel))
private theorem p21101 : Nat.Prime 21101 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (211, 1)]) (.cons p2 (.cons p5 (.cons p211 .nil))) (by decide +kernel)
private theorem p11673073201 : Nat.Prime 11673073201 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 4), (3, 1), (5, 2), (461, 1), (21101, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p461 (.cons p21101 .nil))))) (by decide +kernel)
private theorem p2375473 : Nat.Prime 2375473 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (11, 2), (409, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p409 .nil)))) (by decide +kernel)
private theorem p11673074323 : Nat.Prime 11673074323 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (3, 3), (7, 1), (13, 1), (2375473, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p2375473 .nil))))) (by decide +kernel)
private theorem row27009 : Covered 27009 27010 :=
  one (certified_pair (j:=27009) (d:=561) p11673073201 p11673074323 (by decide +kernel))
private theorem p4707233 : Nat.Prime 4707233 :=
  certified_prime (a:=3) (f:=[(2, 5), (17, 2), (509, 1)]) (.cons p2 (.cons p17 (.cons p509 .nil))) (by decide +kernel)
private theorem p11673937841 : Nat.Prime 11673937841 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (5, 1), (31, 1), (4707233, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p4707233 .nil)))) (by decide +kernel)
private theorem p151523 : Nat.Prime 151523 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (79, 1), (137, 1)]) (.cons p2 (.cons p7 (.cons p79 (.cons p137 .nil)))) (by decide +kernel)
private theorem p31213739 : Nat.Prime 31213739 :=
  certified_prime (a:=2) (f:=[(2, 1), (103, 1), (151523, 1)]) (.cons p2 (.cons p103 (.cons p151523 .nil))) (by decide +kernel)
private theorem p11673938387 : Nat.Prime 11673938387 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (11, 1), (17, 1), (31213739, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p31213739 .nil)))) (by decide +kernel)
private theorem row27010 : Covered 27010 27011 :=
  one (certified_pair (j:=27010) (d:=273) p11673937841 p11673938387 (by decide +kernel))
private theorem p9538237 : Nat.Prime 9538237 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 6), (3271, 1)]) (.cons p2 (.cons p3 (.cons p3271 .nil))) (by decide +kernel)
private theorem p343376533 : Nat.Prime 343376533 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (9538237, 1)]) (.cons p2 (.cons p3 (.cons p9538237 .nil))) (by decide +kernel)
private theorem p11674802123 : Nat.Prime 11674802123 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (17, 1), (343376533, 1)]) (.cons p2 (.cons p17 (.cons p343376533 .nil))) (by decide +kernel)
private theorem p1051 : Nat.Prime 1051 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p527603 : Nat.Prime 527603 :=
  certified_prime (a:=2) (f:=[(2, 1), (251, 1), (1051, 1)]) (.cons p2 (.cons p251 (.cons p1051 .nil))) (by decide +kernel)
private theorem p3165619 : Nat.Prime 3165619 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (527603, 1)]) (.cons p2 (.cons p3 (.cons p527603 .nil))) (by decide +kernel)
private theorem p11674802873 : Nat.Prime 11674802873 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (461, 1), (3165619, 1)]) (.cons p2 (.cons p461 (.cons p3165619 .nil))) (by decide +kernel)
private theorem row27011 : Covered 27011 27012 :=
  one (certified_pair (j:=27011) (d:=375) p11674802123 p11674802873 (by decide +kernel))
private theorem p44351 : Nat.Prime 44351 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 2), (887, 1)]) (.cons p2 (.cons p5 (.cons p887 .nil))) (by decide +kernel)
private theorem p11675666857 : Nat.Prime 11675666857 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 3), (3, 1), (7, 1), (1567, 1), (44351, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1567 (.cons p44351 .nil))))) (by decide +kernel)
private theorem p6361 : Nat.Prime 6361 :=
  certified_prime (a:=19) (f:=[(2, 3), (3, 1), (5, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p53 .nil)))) (by decide +kernel)
private theorem p38167 : Nat.Prime 38167 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (6361, 1)]) (.cons p2 (.cons p3 (.cons p6361 .nil))) (by decide +kernel)
private theorem p11675666971 : Nat.Prime 11675666971 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (3, 3), (5, 1), (11, 1), (103, 1), (38167, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p103 (.cons p38167 .nil)))))) (by decide +kernel)
private theorem row27012 : Covered 27012 27013 :=
  one (certified_pair (j:=27012) (d:=57) p11675666857 p11675666971 (by decide +kernel))
private theorem p5273 : Nat.Prime 5273 :=
  certified_prime (a:=3) (f:=[(2, 3), (659, 1)]) (.cons p2 (.cons p659 .nil)) (by decide +kernel)
private theorem p145956641 : Nat.Prime 145956641 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (173, 1), (5273, 1)]) (.cons p2 (.cons p5 (.cons p173 (.cons p5273 .nil)))) (by decide +kernel)
private theorem p11676531281 : Nat.Prime 11676531281 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (5, 1), (145956641, 1)]) (.cons p2 (.cons p5 (.cons p145956641 .nil))) (by decide +kernel)
private theorem p3517 : Nat.Prime 3517 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (293, 1)]) (.cons p2 (.cons p3 (.cons p293 .nil))) (by decide +kernel)
private theorem p31321 : Nat.Prime 31321 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 3), (5, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 .nil)))) (by decide +kernel)
private theorem p11676531443 : Nat.Prime 11676531443 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (53, 1), (3517, 1), (31321, 1)]) (.cons p2 (.cons p53 (.cons p3517 (.cons p31321 .nil)))) (by decide +kernel)
private theorem row27013 : Covered 27013 27014 :=
  one (certified_pair (j:=27013) (d:=81) p11676531281 p11676531443 (by decide +kernel))
private theorem p6803 : Nat.Prime 6803 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (179, 1)]) (.cons p2 (.cons p19 (.cons p179 .nil))) (by decide +kernel)
private theorem p81637 : Nat.Prime 81637 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (6803, 1)]) (.cons p2 (.cons p3 (.cons p6803 .nil))) (by decide +kernel)
private theorem p326549 : Nat.Prime 326549 :=
  certified_prime (a:=2) (f:=[(2, 2), (81637, 1)]) (.cons p2 (.cons p81637 .nil)) (by decide +kernel)
private theorem p3918589 : Nat.Prime 3918589 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (326549, 1)]) (.cons p2 (.cons p3 (.cons p326549 .nil))) (by decide +kernel)
private theorem p11677395221 : Nat.Prime 11677395221 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (149, 1), (3918589, 1)]) (.cons p2 (.cons p5 (.cons p149 (.cons p3918589 .nil)))) (by decide +kernel)
private theorem p911 : Nat.Prime 911 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p1823 : Nat.Prime 1823 :=
  certified_prime (a:=5) (f:=[(2, 1), (911, 1)]) (.cons p2 (.cons p911 .nil)) (by decide +kernel)
private theorem p5199197 : Nat.Prime 5199197 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 1), (31, 1), (1823, 1)]) (.cons p2 (.cons p23 (.cons p31 (.cons p1823 .nil)))) (by decide +kernel)
private theorem p11677396463 : Nat.Prime 11677396463 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (1123, 1), (5199197, 1)]) (.cons p2 (.cons p1123 (.cons p5199197 .nil))) (by decide +kernel)
private theorem row27014 : Covered 27014 27015 :=
  one (certified_pair (j:=27014) (d:=621) p11677395221 p11677396463 (by decide +kernel))
private theorem p102440879 : Nat.Prime 102440879 :=
  certified_prime (a:=7) (f:=[(2, 1), (17, 1), (41, 1), (43, 1), (1709, 1)]) (.cons p2 (.cons p17 (.cons p41 (.cons p43 (.cons p1709 .nil))))) (by decide +kernel)
private theorem p11678260207 : Nat.Prime 11678260207 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (19, 1), (102440879, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p102440879 .nil)))) (by decide +kernel)
private theorem p152657 : Nat.Prime 152657 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (29, 1), (47, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p47 .nil)))) (by decide +kernel)
private theorem p11678260501 : Nat.Prime 11678260501 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 2), (5, 3), (17, 1), (152657, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p152657 .nil))))) (by decide +kernel)
private theorem row27015 : Covered 27015 27016 :=
  one (certified_pair (j:=27015) (d:=147) p11678260207 p11678260501 (by decide +kernel))
private theorem p11679124553 : Nat.Prime 11679124553 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (23, 1), (71, 1), (83, 1), (10771, 1)]) (.cons p2 (.cons p23 (.cons p71 (.cons p83 (.cons p10771 .nil))))) (by decide +kernel)
private theorem p16879 : Nat.Prime 16879 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (29, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p97 .nil)))) (by decide +kernel)
private theorem p2329303 : Nat.Prime 2329303 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (23, 1), (16879, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p16879 .nil)))) (by decide +kernel)
private theorem p11679125243 : Nat.Prime 11679125243 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (23, 1), (109, 1), (2329303, 1)]) (.cons p2 (.cons p23 (.cons p109 (.cons p2329303 .nil)))) (by decide +kernel)
private theorem row27016 : Covered 27016 27017 :=
  one (certified_pair (j:=27016) (d:=345) p11679124553 p11679125243 (by decide +kernel))
private theorem p7535477 : Nat.Prime 7535477 :=
  certified_prime (a:=3) (f:=[(2, 2), (13, 1), (19, 1), (29, 1), (263, 1)]) (.cons p2 (.cons p13 (.cons p19 (.cons p29 (.cons p263 .nil))))) (by decide +kernel)
private theorem p11679989351 : Nat.Prime 11679989351 :=
  certified_prime_with_fuel (fuel:=34) (a:=14) (f:=[(2, 1), (5, 2), (31, 1), (7535477, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p7535477 .nil)))) (by decide +kernel)
private theorem p4691 : Nat.Prime 4691 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (67, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p67 .nil)))) (by decide +kernel)
private theorem p265454309 : Nat.Prime 265454309 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (43, 1), (47, 1), (4691, 1)]) (.cons p2 (.cons p7 (.cons p43 (.cons p47 (.cons p4691 .nil))))) (by decide +kernel)
private theorem p11679989597 : Nat.Prime 11679989597 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 2), (11, 1), (265454309, 1)]) (.cons p2 (.cons p11 (.cons p265454309 .nil))) (by decide +kernel)
private theorem row27017 : Covered 27017 27018 :=
  one (certified_pair (j:=27017) (d:=123) p11679989351 p11679989597 (by decide +kernel))
private theorem p8464387 : Nat.Prime 8464387 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (19, 1), (10607, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p10607 .nil))))) (by decide +kernel)
private theorem p11680854061 : Nat.Prime 11680854061 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (23, 1), (8464387, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p8464387 .nil))))) (by decide +kernel)
private theorem p54721 : Nat.Prime 54721 :=
  certified_prime (a:=11) (f:=[(2, 6), (3, 2), (5, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p11680854103 : Nat.Prime 11680854103 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 3), (59, 1), (67, 1), (54721, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p67 (.cons p54721 .nil))))) (by decide +kernel)
private theorem row27018 : Covered 27018 27019 :=
  one (certified_pair (j:=27018) (d:=21) p11680854061 p11680854103 (by decide +kernel))
private theorem p7937 : Nat.Prime 7937 :=
  certified_prime (a:=3) (f:=[(2, 8), (31, 1)]) (.cons p2 (.cons p31 .nil)) (by decide +kernel)
private theorem p111119 : Nat.Prime 111119 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (7937, 1)]) (.cons p2 (.cons p7 (.cons p7937 .nil))) (by decide +kernel)
private theorem p11681718233 : Nat.Prime 11681718233 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (17, 1), (773, 1), (111119, 1)]) (.cons p2 (.cons p17 (.cons p773 (.cons p111119 .nil)))) (by decide +kernel)
private theorem p100109 : Nat.Prime 100109 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (863, 1)]) (.cons p2 (.cons p29 (.cons p863 .nil))) (by decide +kernel)
private theorem p11681719211 : Nat.Prime 11681719211 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (5, 1), (7, 1), (1667, 1), (100109, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p1667 (.cons p100109 .nil))))) (by decide +kernel)
private theorem row27019 : Covered 27019 27020 :=
  one (certified_pair (j:=27019) (d:=489) p11681718233 p11681719211 (by decide +kernel))
private theorem p730161451 : Nat.Prime 730161451 :=
  certified_prime (a:=15) (f:=[(2, 1), (3, 2), (5, 2), (19, 1), (23, 1), (47, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p23 (.cons p47 (.cons p79 .nil))))))) (by decide +kernel)
private theorem p11682583217 : Nat.Prime 11682583217 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (730161451, 1)]) (.cons p2 (.cons p730161451 .nil)) (by decide +kernel)
private theorem p21683 : Nat.Prime 21683 :=
  certified_prime (a:=2) (f:=[(2, 1), (37, 1), (293, 1)]) (.cons p2 (.cons p37 (.cons p293 .nil))) (by decide +kernel)
private theorem p11682583571 : Nat.Prime 11682583571 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (43, 1), (179, 1), (21683, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p43 (.cons p179 (.cons p21683 .nil)))))) (by decide +kernel)
private theorem row27020 : Covered 27020 27021 :=
  one (certified_pair (j:=27020) (d:=177) p11682583217 p11682583571 (by decide +kernel))
private theorem p161543 : Nat.Prime 161543 :=
  certified_prime (a:=5) (f:=[(2, 1), (37, 2), (59, 1)]) (.cons p2 (.cons p37 (.cons p59 .nil))) (by decide +kernel)
private theorem p969259 : Nat.Prime 969259 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (161543, 1)]) (.cons p2 (.cons p3 (.cons p161543 .nil))) (by decide +kernel)
private theorem p11683447987 : Nat.Prime 11683447987 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (7, 2), (41, 1), (969259, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p41 (.cons p969259 .nil))))) (by decide +kernel)
private theorem p3919 : Nat.Prime 3919 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (653, 1)]) (.cons p2 (.cons p3 (.cons p653 .nil))) (by decide +kernel)
private theorem p11683448209 : Nat.Prime 11683448209 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 4), (3, 3), (67, 1), (103, 1), (3919, 1)]) (.cons p2 (.cons p3 (.cons p67 (.cons p103 (.cons p3919 .nil))))) (by decide +kernel)
private theorem row27021 : Covered 27021 27022 :=
  one (certified_pair (j:=27021) (d:=111) p11683447987 p11683448209 (by decide +kernel))
private theorem p34849 : Nat.Prime 34849 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 2), (11, 2)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p11684312117 : Nat.Prime 11684312117 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (109, 1), (769, 1), (34849, 1)]) (.cons p2 (.cons p109 (.cons p769 (.cons p34849 .nil)))) (by decide +kernel)
private theorem p11684313551 : Nat.Prime 11684313551 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 2), (7, 1), (13, 2), (251, 1), (787, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p251 (.cons p787 .nil)))))) (by decide +kernel)
private theorem row27022 : Covered 27022 27023 :=
  one (certified_pair (j:=27022) (d:=717) p11684312117 p11684313551 (by decide +kernel))
private theorem p73032359 : Nat.Prime 73032359 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (151, 1), (179, 1), (193, 1)]) (.cons p2 (.cons p7 (.cons p151 (.cons p179 (.cons p193 .nil))))) (by decide +kernel)
private theorem p146064719 : Nat.Prime 146064719 :=
  certified_prime (a:=11) (f:=[(2, 1), (73032359, 1)]) (.cons p2 (.cons p73032359 .nil)) (by decide +kernel)
private theorem p11685177521 : Nat.Prime 11685177521 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (5, 1), (146064719, 1)]) (.cons p2 (.cons p5 (.cons p146064719 .nil))) (by decide +kernel)
private theorem p13278611 : Nat.Prime 13278611 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (383, 1), (3467, 1)]) (.cons p2 (.cons p5 (.cons p383 (.cons p3467 .nil)))) (by decide +kernel)
private theorem p5842588841 : Nat.Prime 5842588841 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (11, 1), (13278611, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p13278611 .nil)))) (by decide +kernel)
private theorem p11685177683 : Nat.Prime 11685177683 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5842588841, 1)]) (.cons p2 (.cons p5842588841 .nil)) (by decide +kernel)
private theorem row27023 : Covered 27023 27024 :=
  one (certified_pair (j:=27023) (d:=81) p11685177521 p11685177683 (by decide +kernel))
private theorem p1593841 : Nat.Prime 1593841 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (5, 1), (29, 1), (229, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p229 .nil))))) (by decide +kernel)
private theorem p11686042213 : Nat.Prime 11686042213 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (47, 1), (1593841, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p47 (.cons p1593841 .nil))))) (by decide +kernel)
private theorem p9007 : Nat.Prime 9007 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (19, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p79 .nil)))) (by decide +kernel)
private theorem p22913809 : Nat.Prime 22913809 :=
  certified_prime (a:=29) (f:=[(2, 4), (3, 1), (53, 1), (9007, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p9007 .nil)))) (by decide +kernel)
private theorem p11686042591 : Nat.Prime 11686042591 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (17, 1), (22913809, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p22913809 .nil))))) (by decide +kernel)
private theorem row27024 : Covered 27024 27025 :=
  one (certified_pair (j:=27024) (d:=189) p11686042213 p11686042591 (by decide +kernel))
private theorem p109387 : Nat.Prime 109387 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (59, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p103 .nil)))) (by decide +kernel)
private theorem p11686907081 : Nat.Prime 11686907081 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 1), (2671, 1), (109387, 1)]) (.cons p2 (.cons p5 (.cons p2671 (.cons p109387 .nil)))) (by decide +kernel)
private theorem p10841287 : Nat.Prime 10841287 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (19, 1), (61, 1), (1559, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p61 (.cons p1559 .nil))))) (by decide +kernel)
private theorem p11686907387 : Nat.Prime 11686907387 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 2), (11, 1), (10841287, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p10841287 .nil)))) (by decide +kernel)
private theorem row27025 : Covered 27025 27026 :=
  one (certified_pair (j:=27025) (d:=153) p11686907081 p11686907387 (by decide +kernel))
private theorem p251653 : Nat.Prime 251653 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (67, 1), (313, 1)]) (.cons p2 (.cons p3 (.cons p67 (.cons p313 .nil)))) (by decide +kernel)
private theorem p11687771933 : Nat.Prime 11687771933 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (17, 1), (683, 1), (251653, 1)]) (.cons p2 (.cons p17 (.cons p683 (.cons p251653 .nil)))) (by decide +kernel)
private theorem p15107 : Nat.Prime 15107 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (13, 1), (83, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p83 .nil)))) (by decide +kernel)
private theorem p11687772263 : Nat.Prime 11687772263 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (587, 1), (659, 1), (15107, 1)]) (.cons p2 (.cons p587 (.cons p659 (.cons p15107 .nil)))) (by decide +kernel)
private theorem row27026 : Covered 27026 27027 :=
  one (certified_pair (j:=27026) (d:=165) p11687771933 p11687772263 (by decide +kernel))
private theorem p197077 : Nat.Prime 197077 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (1493, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p1493 .nil)))) (by decide +kernel)
private theorem p11688636871 : Nat.Prime 11688636871 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (659, 1), (197077, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p659 (.cons p197077 .nil))))) (by decide +kernel)
private theorem p6121 : Nat.Prime 6121 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (5, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p12241 : Nat.Prime 12241 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 2), (5, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p11688637117 : Nat.Prime 11688637117 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (6121, 1), (12241, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p6121 (.cons p12241 .nil))))) (by decide +kernel)
private theorem row27027 : Covered 27027 27028 :=
  one (certified_pair (j:=27027) (d:=123) p11688636871 p11688637117 (by decide +kernel))
private theorem p2922375311 : Nat.Prime 2922375311 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (17, 1), (1453, 1), (11831, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p1453 (.cons p11831 .nil))))) (by decide +kernel)
private theorem p5844750623 : Nat.Prime 5844750623 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (2922375311, 1)]) (.cons p2 (.cons p2922375311 .nil)) (by decide +kernel)
private theorem p11689501247 : Nat.Prime 11689501247 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (5844750623, 1)]) (.cons p2 (.cons p5844750623 .nil)) (by decide +kernel)
private theorem p6971 : Nat.Prime 6971 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (17, 1), (41, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p41 .nil)))) (by decide +kernel)
private theorem p11689502597 : Nat.Prime 11689502597 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (67, 1), (6257, 1), (6971, 1)]) (.cons p2 (.cons p67 (.cons p6257 (.cons p6971 .nil)))) (by decide +kernel)
private theorem row27028 : Covered 27028 27029 :=
  one (certified_pair (j:=27028) (d:=675) p11689501247 p11689502597 (by decide +kernel))
private theorem p237967 : Nat.Prime 237967 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (17, 1), (2333, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p2333 .nil)))) (by decide +kernel)
private theorem p11690366843 : Nat.Prime 11690366843 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 1), (11, 2), (29, 1), (237967, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p29 (.cons p237967 .nil))))) (by decide +kernel)
private theorem p9769 : Nat.Prime 9769 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (11, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p37 .nil)))) (by decide +kernel)
private theorem p29917 : Nat.Prime 29917 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (277, 1)]) (.cons p2 (.cons p3 (.cons p277 .nil))) (by decide +kernel)
private theorem p11690366921 : Nat.Prime 11690366921 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 1), (9769, 1), (29917, 1)]) (.cons p2 (.cons p5 (.cons p9769 (.cons p29917 .nil)))) (by decide +kernel)
private theorem row27029 : Covered 27029 27030 :=
  one (certified_pair (j:=27029) (d:=39) p11690366843 p11690366921 (by decide +kernel))
private theorem p60373 : Nat.Prime 60373 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (13, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p43 .nil)))) (by decide +kernel)
private theorem p11691231451 : Nat.Prime 11691231451 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (1291, 1), (60373, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1291 (.cons p60373 .nil))))) (by decide +kernel)
private theorem p9181 : Nat.Prime 9181 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (5, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p11691232297 : Nat.Prime 11691232297 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (3, 1), (97, 1), (547, 1), (9181, 1)]) (.cons p2 (.cons p3 (.cons p97 (.cons p547 (.cons p9181 .nil))))) (by decide +kernel)
private theorem row27030 : Covered 27030 27031 :=
  one (certified_pair (j:=27030) (d:=423) p11691231451 p11691232297 (by decide +kernel))
private theorem p739631 : Nat.Prime 739631 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (37, 1), (1999, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p1999 .nil)))) (by decide +kernel)
private theorem p1479263 : Nat.Prime 1479263 :=
  certified_prime (a:=5) (f:=[(2, 1), (739631, 1)]) (.cons p2 (.cons p739631 .nil)) (by decide +kernel)
private theorem p11692094753 : Nat.Prime 11692094753 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (13, 1), (19, 1), (1479263, 1)]) (.cons p2 (.cons p13 (.cons p19 (.cons p1479263 .nil)))) (by decide +kernel)
private theorem p34592009 : Nat.Prime 34592009 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (17, 1), (19, 1), (1217, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p19 (.cons p1217 .nil))))) (by decide +kernel)
private theorem p11692099043 : Nat.Prime 11692099043 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (13, 2), (34592009, 1)]) (.cons p2 (.cons p13 (.cons p34592009 .nil))) (by decide +kernel)
private theorem row27031 : Covered 27031 27032 :=
  one (certified_pair (j:=27031) (d:=2145) p11692094753 p11692099043 (by decide +kernel))
private theorem p74006087 : Nat.Prime 74006087 :=
  certified_prime (a:=10) (f:=[(2, 1), (7, 1), (11, 1), (29, 1), (73, 1), (227, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p29 (.cons p73 (.cons p227 .nil)))))) (by decide +kernel)
private theorem p11692961747 : Nat.Prime 11692961747 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (79, 1), (74006087, 1)]) (.cons p2 (.cons p79 (.cons p74006087 .nil))) (by decide +kernel)
private theorem p6379 : Nat.Prime 6379 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1063, 1)]) (.cons p2 (.cons p3 (.cons p1063 .nil))) (by decide +kernel)
private theorem p11692962161 : Nat.Prime 11692962161 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (5, 1), (11, 1), (2083, 1), (6379, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p2083 (.cons p6379 .nil))))) (by decide +kernel)
private theorem row27032 : Covered 27032 27033 :=
  one (certified_pair (j:=27032) (d:=207) p11692961747 p11692962161 (by decide +kernel))
private theorem p5023121 : Nat.Prime 5023121 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (37, 1), (1697, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p1697 .nil)))) (by decide +kernel)
private theorem p10046243 : Nat.Prime 10046243 :=
  certified_prime (a:=2) (f:=[(2, 1), (5023121, 1)]) (.cons p2 (.cons p5023121 .nil)) (by decide +kernel)
private theorem p11693826853 : Nat.Prime 11693826853 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (97, 1), (10046243, 1)]) (.cons p2 (.cons p3 (.cons p97 (.cons p10046243 .nil)))) (by decide +kernel)
private theorem p1348769 : Nat.Prime 1348769 :=
  certified_prime (a:=3) (f:=[(2, 5), (113, 1), (373, 1)]) (.cons p2 (.cons p113 (.cons p373 .nil))) (by decide +kernel)
private theorem p11693827231 : Nat.Prime 11693827231 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (17, 2), (1348769, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p1348769 .nil))))) (by decide +kernel)
private theorem row27033 : Covered 27033 27034 :=
  one (certified_pair (j:=27033) (d:=189) p11693826853 p11693827231 (by decide +kernel))
private theorem p16493 : Nat.Prime 16493 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (19, 1), (31, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p31 .nil)))) (by decide +kernel)
private theorem p11694691511 : Nat.Prime 11694691511 :=
  certified_prime_with_fuel (fuel:=34) (a:=31) (f:=[(2, 1), (5, 1), (17, 1), (43, 1), (97, 1), (16493, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p43 (.cons p97 (.cons p16493 .nil)))))) (by decide +kernel)
private theorem p7019 : Nat.Prime 7019 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 2), (29, 1)]) (.cons p2 (.cons p11 (.cons p29 .nil))) (by decide +kernel)
private theorem p11694692813 : Nat.Prime 11694692813 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (11, 1), (19, 1), (1993, 1), (7019, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p1993 (.cons p7019 .nil))))) (by decide +kernel)
private theorem row27034 : Covered 27034 27035 :=
  one (certified_pair (j:=27034) (d:=651) p11694691511 p11694692813 (by decide +kernel))
private theorem p10930427 : Nat.Prime 10930427 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (239, 1), (1759, 1)]) (.cons p2 (.cons p13 (.cons p239 (.cons p1759 .nil)))) (by decide +kernel)
private theorem p11695556891 : Nat.Prime 11695556891 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (107, 1), (10930427, 1)]) (.cons p2 (.cons p5 (.cons p107 (.cons p10930427 .nil)))) (by decide +kernel)
private theorem p444901 : Nat.Prime 444901 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 2), (1483, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1483 .nil)))) (by decide +kernel)
private theorem p47159507 : Nat.Prime 47159507 :=
  certified_prime (a:=2) (f:=[(2, 1), (53, 1), (444901, 1)]) (.cons p2 (.cons p53 (.cons p444901 .nil))) (by decide +kernel)
private theorem p11695557737 : Nat.Prime 11695557737 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (31, 1), (47159507, 1)]) (.cons p2 (.cons p31 (.cons p47159507 .nil))) (by decide +kernel)
private theorem row27035 : Covered 27035 27036 :=
  one (certified_pair (j:=27035) (d:=423) p11695556891 p11695557737 (by decide +kernel))
private theorem p64271 : Nat.Prime 64271 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (6427, 1)]) (.cons p2 (.cons p5 (.cons p6427 .nil))) (by decide +kernel)
private theorem p11696422207 : Nat.Prime 11696422207 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (7, 2), (619, 1), (64271, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p619 (.cons p64271 .nil))))) (by decide +kernel)
private theorem p15377 : Nat.Prime 15377 :=
  certified_prime (a:=3) (f:=[(2, 4), (31, 2)]) (.cons p2 (.cons p31 .nil)) (by decide +kernel)
private theorem p11696422789 : Nat.Prime 11696422789 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 3), (7043, 1), (15377, 1)]) (.cons p2 (.cons p3 (.cons p7043 (.cons p15377 .nil)))) (by decide +kernel)
private theorem row27036 : Covered 27036 27037 :=
  one (certified_pair (j:=27036) (d:=291) p11696422207 p11696422789 (by decide +kernel))
private theorem p190783 : Nat.Prime 190783 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (3533, 1)]) (.cons p2 (.cons p3 (.cons p3533 .nil))) (by decide +kernel)
private theorem p11697287297 : Nat.Prime 11697287297 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 7), (479, 1), (190783, 1)]) (.cons p2 (.cons p479 (.cons p190783 .nil))) (by decide +kernel)
private theorem p14561 : Nat.Prime 14561 :=
  certified_prime (a:=6) (f:=[(2, 5), (5, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p11697288131 : Nat.Prime 11697288131 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (67, 1), (109, 1), (14561, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p67 (.cons p109 (.cons p14561 .nil)))))) (by decide +kernel)
private theorem row27037 : Covered 27037 27038 :=
  one (certified_pair (j:=27037) (d:=417) p11697287297 p11697288131 (by decide +kernel))
private theorem p25423 : Nat.Prime 25423 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (19, 1), (223, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p223 .nil)))) (by decide +kernel)
private theorem p101693 : Nat.Prime 101693 :=
  certified_prime (a:=2) (f:=[(2, 2), (25423, 1)]) (.cons p2 (.cons p25423 .nil)) (by decide +kernel)
private theorem p11698152563 : Nat.Prime 11698152563 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (113, 1), (509, 1), (101693, 1)]) (.cons p2 (.cons p113 (.cons p509 (.cons p101693 .nil)))) (by decide +kernel)
private theorem p8209 : Nat.Prime 8209 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 3), (19, 1)]) (.cons p2 (.cons p3 (.cons p19 .nil))) (by decide +kernel)
private theorem p11698153361 : Nat.Prime 11698153361 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (5, 1), (47, 1), (379, 1), (8209, 1)]) (.cons p2 (.cons p5 (.cons p47 (.cons p379 (.cons p8209 .nil))))) (by decide +kernel)
private theorem row27038 : Covered 27038 27039 :=
  one (certified_pair (j:=27038) (d:=399) p11698152563 p11698153361 (by decide +kernel))
private theorem p91757 : Nat.Prime 91757 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (29, 1), (113, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p113 .nil)))) (by decide +kernel)
private theorem p11699017501 : Nat.Prime 11699017501 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 2), (3, 1), (5, 4), (17, 1), (91757, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p91757 .nil))))) (by decide +kernel)
private theorem p11887 : Nat.Prime 11887 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (283, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p283 .nil)))) (by decide +kernel)
private theorem p11699018983 : Nat.Prime 11699018983 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (73, 1), (107, 1), (11887, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p73 (.cons p107 (.cons p11887 .nil)))))) (by decide +kernel)
private theorem row27039 : Covered 27039 27040 :=
  one (certified_pair (j:=27039) (d:=741) p11699017501 p11699018983 (by decide +kernel))
private theorem p738163 : Nat.Prime 738163 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (23, 1), (1783, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p1783 .nil)))) (by decide +kernel)
private theorem p11699883551 : Nat.Prime 11699883551 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (5, 2), (317, 1), (738163, 1)]) (.cons p2 (.cons p5 (.cons p317 (.cons p738163 .nil)))) (by decide +kernel)
private theorem p3863 : Nat.Prime 3863 :=
  certified_prime (a:=5) (f:=[(2, 1), (1931, 1)]) (.cons p2 (.cons p1931 .nil)) (by decide +kernel)
private theorem p54083 : Nat.Prime 54083 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (3863, 1)]) (.cons p2 (.cons p7 (.cons p3863 .nil))) (by decide +kernel)
private theorem p11699883557 : Nat.Prime 11699883557 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (54083, 2)]) (.cons p2 (.cons p54083 .nil)) (by decide +kernel)
private theorem row27040 : Covered 27040 27041 :=
  one (certified_pair (j:=27040) (d:=3) p11699883551 p11699883557 (by decide +kernel))
private theorem p31119013 : Nat.Prime 31119013 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (467, 1), (617, 1)]) (.cons p2 (.cons p3 (.cons p467 (.cons p617 .nil)))) (by decide +kernel)
private theorem p11700748889 : Nat.Prime 11700748889 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (47, 1), (31119013, 1)]) (.cons p2 (.cons p47 (.cons p31119013 .nil))) (by decide +kernel)
private theorem p56239 : Nat.Prime 56239 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (13, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p103 .nil))))) (by decide +kernel)
private theorem p11700748907 : Nat.Prime 11700748907 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 2), (11, 1), (193, 1), (56239, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p193 (.cons p56239 .nil))))) (by decide +kernel)
private theorem row27041 : Covered 27041 27042 :=
  one (certified_pair (j:=27041) (d:=9) p11700748889 p11700748907 (by decide +kernel))
private theorem p149423 : Nat.Prime 149423 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (13, 1), (821, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p821 .nil)))) (by decide +kernel)
private theorem p11701613977 : Nat.Prime 11701613977 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (3, 1), (13, 1), (251, 1), (149423, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p251 (.cons p149423 .nil))))) (by decide +kernel)
private theorem p2939 : Nat.Prime 2939 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (113, 1)]) (.cons p2 (.cons p13 (.cons p113 .nil))) (by decide +kernel)
private theorem p52903 : Nat.Prime 52903 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (2939, 1)]) (.cons p2 (.cons p3 (.cons p2939 .nil))) (by decide +kernel)
private theorem p11701614571 : Nat.Prime 11701614571 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (73, 1), (101, 1), (52903, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p73 (.cons p101 (.cons p52903 .nil)))))) (by decide +kernel)
private theorem row27042 : Covered 27042 27043 :=
  one (certified_pair (j:=27042) (d:=297) p11701613977 p11701614571 (by decide +kernel))
private theorem p58512397 : Nat.Prime 58512397 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (541, 1), (9013, 1)]) (.cons p2 (.cons p3 (.cons p541 (.cons p9013 .nil)))) (by decide +kernel)
private theorem p5851239701 : Nat.Prime 5851239701 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 2), (58512397, 1)]) (.cons p2 (.cons p5 (.cons p58512397 .nil))) (by decide +kernel)
private theorem p11702479403 : Nat.Prime 11702479403 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5851239701, 1)]) (.cons p2 (.cons p5851239701 .nil)) (by decide +kernel)
private theorem p11702479961 : Nat.Prime 11702479961 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 3), (5, 1), (67, 1), (1901, 1), (2297, 1)]) (.cons p2 (.cons p5 (.cons p67 (.cons p1901 (.cons p2297 .nil))))) (by decide +kernel)
private theorem row27043 : Covered 27043 27044 :=
  one (certified_pair (j:=27043) (d:=279) p11702479403 p11702479961 (by decide +kernel))
private theorem p49481 : Nat.Prime 49481 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (1237, 1)]) (.cons p2 (.cons p5 (.cons p1237 .nil))) (by decide +kernel)
private theorem p11703345083 : Nat.Prime 11703345083 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (11, 1), (13, 1), (827, 1), (49481, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p827 (.cons p49481 .nil))))) (by decide +kernel)
private theorem p20149 : Nat.Prime 20149 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (23, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p73 .nil)))) (by decide +kernel)
private theorem p11703345161 : Nat.Prime 11703345161 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 1), (13, 1), (1117, 1), (20149, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p1117 (.cons p20149 .nil))))) (by decide +kernel)
private theorem row27044 : Covered 27044 27045 :=
  one (certified_pair (j:=27044) (d:=39) p11703345083 p11703345161 (by decide +kernel))
private theorem p459421 : Nat.Prime 459421 :=
  certified_prime (a:=11) (f:=[(2, 2), (3, 1), (5, 1), (13, 1), (19, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p19 (.cons p31 .nil)))))) (by decide +kernel)
private theorem p11704209397 : Nat.Prime 11704209397 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 2), (3, 1), (11, 1), (193, 1), (459421, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p193 (.cons p459421 .nil))))) (by decide +kernel)
private theorem p40039 : Nat.Prime 40039 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (6673, 1)]) (.cons p2 (.cons p3 (.cons p6673 .nil))) (by decide +kernel)
private theorem p1121093 : Nat.Prime 1121093 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (40039, 1)]) (.cons p2 (.cons p7 (.cons p40039 .nil))) (by decide +kernel)
private theorem p13453117 : Nat.Prime 13453117 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (1121093, 1)]) (.cons p2 (.cons p3 (.cons p1121093 .nil))) (by decide +kernel)
private theorem p11704211791 : Nat.Prime 11704211791 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (29, 1), (13453117, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p13453117 .nil))))) (by decide +kernel)
private theorem row27045 : Covered 27045 27046 :=
  one (certified_pair (j:=27045) (d:=1197) p11704209397 p11704211791 (by decide +kernel))
private theorem p7727 : Nat.Prime 7727 :=
  certified_prime (a:=5) (f:=[(2, 1), (3863, 1)]) (.cons p2 (.cons p3863 .nil)) (by decide +kernel)
private theorem p54101 : Nat.Prime 54101 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 2), (541, 1)]) (.cons p2 (.cons p5 (.cons p541 .nil))) (by decide +kernel)
private theorem p11705075957 : Nat.Prime 11705075957 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (7727, 1), (54101, 1)]) (.cons p2 (.cons p7 (.cons p7727 (.cons p54101 .nil)))) (by decide +kernel)
private theorem p128393 : Nat.Prime 128393 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (1459, 1)]) (.cons p2 (.cons p11 (.cons p1459 .nil))) (by decide +kernel)
private theorem p11705076239 : Nat.Prime 11705076239 :=
  certified_prime_with_fuel (fuel:=34) (a:=17) (f:=[(2, 1), (79, 1), (577, 1), (128393, 1)]) (.cons p2 (.cons p79 (.cons p577 (.cons p128393 .nil)))) (by decide +kernel)
private theorem row27046 : Covered 27046 27047 :=
  one (certified_pair (j:=27046) (d:=141) p11705075957 p11705076239 (by decide +kernel))
private theorem p11705941157 : Nat.Prime 11705941157 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (13, 3), (37, 2), (139, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p37 (.cons p139 .nil))))) (by decide +kernel)
private theorem p337541 : Nat.Prime 337541 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (2411, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p2411 .nil)))) (by decide +kernel)
private theorem p675083 : Nat.Prime 675083 :=
  certified_prime (a:=2) (f:=[(2, 1), (337541, 1)]) (.cons p2 (.cons p337541 .nil)) (by decide +kernel)
private theorem p4050499 : Nat.Prime 4050499 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (675083, 1)]) (.cons p2 (.cons p3 (.cons p675083 .nil))) (by decide +kernel)
private theorem p11705942111 : Nat.Prime 11705942111 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 1), (5, 1), (17, 2), (4050499, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p4050499 .nil)))) (by decide +kernel)
private theorem row27047 : Covered 27047 27048 :=
  one (certified_pair (j:=27047) (d:=477) p11705941157 p11705942111 (by decide +kernel))
private theorem p599 : Nat.Prime 599 :=
  certified_prime (a:=7) (f:=[(2, 1), (13, 1), (23, 1)]) (.cons p2 (.cons p13 (.cons p23 .nil))) (by decide +kernel)
private theorem p37139 : Nat.Prime 37139 :=
  certified_prime (a:=2) (f:=[(2, 1), (31, 1), (599, 1)]) (.cons p2 (.cons p31 (.cons p599 .nil))) (by decide +kernel)
private theorem p88687933 : Nat.Prime 88687933 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (199, 1), (37139, 1)]) (.cons p2 (.cons p3 (.cons p199 (.cons p37139 .nil)))) (by decide +kernel)
private theorem p11706807157 : Nat.Prime 11706807157 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (88687933, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p88687933 .nil)))) (by decide +kernel)
private theorem p2011 : Nat.Prime 2011 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p67 .nil)))) (by decide +kernel)
private theorem p32341 : Nat.Prime 32341 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 .nil))))) (by decide +kernel)
private theorem p970231 : Nat.Prime 970231 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (32341, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p32341 .nil)))) (by decide +kernel)
private theorem p11706807247 : Nat.Prime 11706807247 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (2011, 1), (970231, 1)]) (.cons p2 (.cons p3 (.cons p2011 (.cons p970231 .nil)))) (by decide +kernel)
private theorem row27048 : Covered 27048 27049 :=
  one (certified_pair (j:=27048) (d:=45) p11706807157 p11706807247 (by decide +kernel))
private theorem p830567 : Nat.Prime 830567 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (19, 1), (1987, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p1987 .nil)))) (by decide +kernel)
private theorem p11707672433 : Nat.Prime 11707672433 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (881, 1), (830567, 1)]) (.cons p2 (.cons p881 (.cons p830567 .nil))) (by decide +kernel)
private theorem p6221 : Nat.Prime 6221 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (311, 1)]) (.cons p2 (.cons p5 (.cons p311 .nil))) (by decide +kernel)
private theorem p7841 : Nat.Prime 7841 :=
  certified_prime (a:=12) (f:=[(2, 5), (5, 1), (7, 2)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p15683 : Nat.Prime 15683 :=
  certified_prime (a:=2) (f:=[(2, 1), (7841, 1)]) (.cons p2 (.cons p7841 .nil)) (by decide +kernel)
private theorem p1170767317 : Nat.Prime 1170767317 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (6221, 1), (15683, 1)]) (.cons p2 (.cons p3 (.cons p6221 (.cons p15683 .nil)))) (by decide +kernel)
private theorem p11707673171 : Nat.Prime 11707673171 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (1170767317, 1)]) (.cons p2 (.cons p5 (.cons p1170767317 .nil))) (by decide +kernel)
private theorem row27049 : Covered 27049 27050 :=
  one (certified_pair (j:=27049) (d:=369) p11707672433 p11707673171 (by decide +kernel))
private theorem p25771 : Nat.Prime 25771 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (859, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p859 .nil)))) (by decide +kernel)
private theorem p45433 : Nat.Prime 45433 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (631, 1)]) (.cons p2 (.cons p3 (.cons p631 .nil))) (by decide +kernel)
private theorem p11708538431 : Nat.Prime 11708538431 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (25771, 1), (45433, 1)]) (.cons p2 (.cons p5 (.cons p25771 (.cons p45433 .nil)))) (by decide +kernel)
private theorem p11708538437 : Nat.Prime 11708538437 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 2), (59, 2), (131, 2)]) (.cons p2 (.cons p7 (.cons p59 (.cons p131 .nil)))) (by decide +kernel)
private theorem row27050 : Covered 27050 27051 :=
  one (certified_pair (j:=27050) (d:=3) p11708538431 p11708538437 (by decide +kernel))
private theorem p73043 : Nat.Prime 73043 :=
  certified_prime (a:=2) (f:=[(2, 1), (59, 1), (619, 1)]) (.cons p2 (.cons p59 (.cons p619 .nil))) (by decide +kernel)
private theorem p438259 : Nat.Prime 438259 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (73043, 1)]) (.cons p2 (.cons p3 (.cons p73043 .nil))) (by decide +kernel)
private theorem p11709403963 : Nat.Prime 11709403963 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (61, 1), (73, 1), (438259, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p73 (.cons p438259 .nil))))) (by decide +kernel)
private theorem p1126771 : Nat.Prime 1126771 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (23, 2), (71, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p71 .nil))))) (by decide +kernel)
private theorem p11709404233 : Nat.Prime 11709404233 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (3, 1), (433, 1), (1126771, 1)]) (.cons p2 (.cons p3 (.cons p433 (.cons p1126771 .nil)))) (by decide +kernel)
private theorem row27051 : Covered 27051 27052 :=
  one (certified_pair (j:=27051) (d:=135) p11709403963 p11709404233 (by decide +kernel))
private theorem p65327 : Nat.Prime 65327 :=
  certified_prime (a:=5) (f:=[(2, 1), (89, 1), (367, 1)]) (.cons p2 (.cons p89 (.cons p367 .nil))) (by decide +kernel)
private theorem p914579 : Nat.Prime 914579 :=
  certified_prime (a:=10) (f:=[(2, 1), (7, 1), (65327, 1)]) (.cons p2 (.cons p7 (.cons p65327 .nil))) (by decide +kernel)
private theorem p532284979 : Nat.Prime 532284979 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (97, 1), (914579, 1)]) (.cons p2 (.cons p3 (.cons p97 (.cons p914579 .nil)))) (by decide +kernel)
private theorem p11710269539 : Nat.Prime 11710269539 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (11, 1), (532284979, 1)]) (.cons p2 (.cons p11 (.cons p532284979 .nil))) (by decide +kernel)
private theorem p27059 : Nat.Prime 27059 :=
  certified_prime (a:=2) (f:=[(2, 1), (83, 1), (163, 1)]) (.cons p2 (.cons p83 (.cons p163 .nil))) (by decide +kernel)
private theorem p15910693 : Nat.Prime 15910693 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 2), (27059, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p27059 .nil)))) (by decide +kernel)
private theorem p11710270049 : Nat.Prime 11710270049 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (23, 1), (15910693, 1)]) (.cons p2 (.cons p23 (.cons p15910693 .nil))) (by decide +kernel)
private theorem row27052 : Covered 27052 27053 :=
  one (certified_pair (j:=27052) (d:=255) p11710269539 p11710270049 (by decide +kernel))
private theorem p19489 : Nat.Prime 19489 :=
  certified_prime (a:=19) (f:=[(2, 5), (3, 1), (7, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 .nil)))) (by decide +kernel)
private theorem p2003 : Nat.Prime 2003 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p60091 : Nat.Prime 60091 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (2003, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2003 .nil)))) (by decide +kernel)
private theorem p11711134991 : Nat.Prime 11711134991 :=
  certified_prime_with_fuel (fuel:=34) (a:=17) (f:=[(2, 1), (5, 1), (19489, 1), (60091, 1)]) (.cons p2 (.cons p5 (.cons p19489 (.cons p60091 .nil)))) (by decide +kernel)
private theorem p2236657 : Nat.Prime 2236657 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (17, 1), (2741, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p2741 .nil)))) (by decide +kernel)
private theorem p11711136053 : Nat.Prime 11711136053 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (11, 1), (17, 1), (2236657, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p17 (.cons p2236657 .nil))))) (by decide +kernel)
private theorem row27053 : Covered 27053 27054 :=
  one (certified_pair (j:=27053) (d:=531) p11711134991 p11711136053 (by decide +kernel))
private theorem p11712000571 : Nat.Prime 11712000571 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (17, 1), (31, 1), (457, 1), (1621, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p31 (.cons p457 (.cons p1621 .nil))))))) (by decide +kernel)
private theorem p5483147 : Nat.Prime 5483147 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (29, 1), (67, 1), (83, 1)]) (.cons p2 (.cons p17 (.cons p29 (.cons p67 (.cons p83 .nil))))) (by decide +kernel)
private theorem p11712001993 : Nat.Prime 11712001993 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 3), (3, 1), (89, 1), (5483147, 1)]) (.cons p2 (.cons p3 (.cons p89 (.cons p5483147 .nil)))) (by decide +kernel)
private theorem row27054 : Covered 27054 27055 :=
  one (certified_pair (j:=27054) (d:=711) p11712000571 p11712001993 (by decide +kernel))
private theorem p88327 : Nat.Prime 88327 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (7, 1), (701, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p701 .nil)))) (by decide +kernel)
private theorem p5856433409 : Nat.Prime 5856433409 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 8), (7, 1), (37, 1), (88327, 1)]) (.cons p2 (.cons p7 (.cons p37 (.cons p88327 .nil)))) (by decide +kernel)
private theorem p11712866819 : Nat.Prime 11712866819 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5856433409, 1)]) (.cons p2 (.cons p5856433409 .nil)) (by decide +kernel)
private theorem p190639 : Nat.Prime 190639 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (17, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p89 .nil))))) (by decide +kernel)
private theorem p1906391 : Nat.Prime 1906391 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (190639, 1)]) (.cons p2 (.cons p5 (.cons p190639 .nil))) (by decide +kernel)
private theorem p11438347 : Nat.Prime 11438347 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1906391, 1)]) (.cons p2 (.cons p3 (.cons p1906391 .nil))) (by decide +kernel)
private theorem p11712867329 : Nat.Prime 11712867329 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 10), (11438347, 1)]) (.cons p2 (.cons p11438347 .nil)) (by decide +kernel)
private theorem row27055 : Covered 27055 27056 :=
  one (certified_pair (j:=27055) (d:=255) p11712866819 p11712867329 (by decide +kernel))
private theorem p178781 : Nat.Prime 178781 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (1277, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p1277 .nil)))) (by decide +kernel)
private theorem p13944919 : Nat.Prime 13944919 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (13, 1), (178781, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p178781 .nil)))) (by decide +kernel)
private theorem p418347571 : Nat.Prime 418347571 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (5, 1), (13944919, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13944919 .nil)))) (by decide +kernel)
private theorem p11713731989 : Nat.Prime 11713731989 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (418347571, 1)]) (.cons p2 (.cons p7 (.cons p418347571 .nil))) (by decide +kernel)
private theorem p13044247 : Nat.Prime 13044247 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (659, 1), (3299, 1)]) (.cons p2 (.cons p3 (.cons p659 (.cons p3299 .nil)))) (by decide +kernel)
private theorem p11713733807 : Nat.Prime 11713733807 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (449, 1), (13044247, 1)]) (.cons p2 (.cons p449 (.cons p13044247 .nil))) (by decide +kernel)
private theorem row27056 : Covered 27056 27057 :=
  one (certified_pair (j:=27056) (d:=909) p11713731989 p11713733807 (by decide +kernel))
private theorem p325405501 : Nat.Prime 325405501 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 3), (7, 1), (17, 1), (1823, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p17 (.cons p1823 .nil)))))) (by decide +kernel)
private theorem p11714598037 : Nat.Prime 11714598037 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 2), (325405501, 1)]) (.cons p2 (.cons p3 (.cons p325405501 .nil))) (by decide +kernel)
private theorem p6329 : Nat.Prime 6329 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (113, 1)]) (.cons p2 (.cons p7 (.cons p113 .nil))) (by decide +kernel)
private theorem p55783807 : Nat.Prime 55783807 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (113, 1), (6329, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p113 (.cons p6329 .nil))))) (by decide +kernel)
private theorem p11714599471 : Nat.Prime 11714599471 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (55783807, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p55783807 .nil))))) (by decide +kernel)
private theorem row27057 : Covered 27057 27058 :=
  one (certified_pair (j:=27057) (d:=717) p11714598037 p11714599471 (by decide +kernel))
private theorem p1171546459 : Nat.Prime 1171546459 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (79, 1), (137, 1), (18041, 1)]) (.cons p2 (.cons p3 (.cons p79 (.cons p137 (.cons p18041 .nil))))) (by decide +kernel)
private theorem p11715464591 : Nat.Prime 11715464591 :=
  certified_prime_with_fuel (fuel:=34) (a:=23) (f:=[(2, 1), (5, 1), (1171546459, 1)]) (.cons p2 (.cons p5 (.cons p1171546459 .nil))) (by decide +kernel)
private theorem p244072181 : Nat.Prime 244072181 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (41, 1), (27059, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p41 (.cons p27059 .nil))))) (by decide +kernel)
private theorem p2928866173 : Nat.Prime 2928866173 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (244072181, 1)]) (.cons p2 (.cons p3 (.cons p244072181 .nil))) (by decide +kernel)
private theorem p11715464693 : Nat.Prime 11715464693 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (2928866173, 1)]) (.cons p2 (.cons p2928866173 .nil)) (by decide +kernel)
private theorem row27058 : Covered 27058 27059 :=
  one (certified_pair (j:=27058) (d:=51) p11715464591 p11715464693 (by decide +kernel))
private theorem p340591 : Nat.Prime 340591 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (11353, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11353 .nil)))) (by decide +kernel)
private theorem p146454131 : Nat.Prime 146454131 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (43, 1), (340591, 1)]) (.cons p2 (.cons p5 (.cons p43 (.cons p340591 .nil)))) (by decide +kernel)
private theorem p11716330481 : Nat.Prime 11716330481 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 4), (5, 1), (146454131, 1)]) (.cons p2 (.cons p5 (.cons p146454131 .nil))) (by decide +kernel)
private theorem p253787 : Nat.Prime 253787 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (43, 1), (227, 1)]) (.cons p2 (.cons p13 (.cons p43 (.cons p227 .nil)))) (by decide +kernel)
private theorem p11716330643 : Nat.Prime 11716330643 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (41, 1), (563, 1), (253787, 1)]) (.cons p2 (.cons p41 (.cons p563 (.cons p253787 .nil)))) (by decide +kernel)
private theorem row27059 : Covered 27059 27060 :=
  one (certified_pair (j:=27059) (d:=81) p11716330481 p11716330643 (by decide +kernel))
private theorem p5801 : Nat.Prime 5801 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (29, 1)]) (.cons p2 (.cons p5 (.cons p29 .nil))) (by decide +kernel)
private theorem p336643 : Nat.Prime 336643 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 1), (19, 1), (2953, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p2953 .nil)))) (by decide +kernel)
private theorem p11717196259 : Nat.Prime 11717196259 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (5801, 1), (336643, 1)]) (.cons p2 (.cons p3 (.cons p5801 (.cons p336643 .nil)))) (by decide +kernel)
private theorem p40684711 : Nat.Prime 40684711 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (31, 1), (41, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p31 (.cons p41 (.cons p97 .nil))))))) (by decide +kernel)
private theorem p11717196769 : Nat.Prime 11717196769 :=
  certified_prime_with_fuel (fuel:=34) (a:=19) (f:=[(2, 5), (3, 2), (40684711, 1)]) (.cons p2 (.cons p3 (.cons p40684711 .nil))) (by decide +kernel)
private theorem row27060 : Covered 27060 27061 :=
  one (certified_pair (j:=27060) (d:=255) p11717196259 p11717196769 (by decide +kernel))
private theorem p28627 : Nat.Prime 28627 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (13, 1), (367, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p367 .nil)))) (by decide +kernel)
private theorem p11718061673 : Nat.Prime 11718061673 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (19, 1), (2693, 1), (28627, 1)]) (.cons p2 (.cons p19 (.cons p2693 (.cons p28627 .nil)))) (by decide +kernel)
private theorem p1201 : Nat.Prime 1201 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p11718063323 : Nat.Prime 11718063323 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (23, 1), (157, 1), (193, 1), (1201, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p157 (.cons p193 (.cons p1201 .nil)))))) (by decide +kernel)
private theorem row27061 : Covered 27061 27062 :=
  one (certified_pair (j:=27061) (d:=825) p11718061673 p11718063323 (by decide +kernel))
private theorem p311177 : Nat.Prime 311177 :=
  certified_prime (a:=3) (f:=[(2, 3), (97, 1), (401, 1)]) (.cons p2 (.cons p97 (.cons p401 .nil))) (by decide +kernel)
private theorem p4356479 : Nat.Prime 4356479 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (311177, 1)]) (.cons p2 (.cons p7 (.cons p311177 .nil))) (by decide +kernel)
private theorem p11718928511 : Nat.Prime 11718928511 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (5, 1), (269, 1), (4356479, 1)]) (.cons p2 (.cons p5 (.cons p269 (.cons p4356479 .nil)))) (by decide +kernel)
private theorem p11718928517 : Nat.Prime 11718928517 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 2), (113, 2), (479, 2)]) (.cons p2 (.cons p113 (.cons p479 .nil))) (by decide +kernel)
private theorem row27062 : Covered 27062 27063 :=
  one (certified_pair (j:=27062) (d:=3) p11718928511 p11718928517 (by decide +kernel))
private theorem p734047 : Nat.Prime 734047 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (19, 1), (47, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p47 (.cons p137 .nil))))) (by decide +kernel)
private theorem p11719794403 : Nat.Prime 11719794403 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 2), (887, 1), (734047, 1)]) (.cons p2 (.cons p3 (.cons p887 (.cons p734047 .nil)))) (by decide +kernel)
private theorem p24416239 : Nat.Prime 24416239 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (41, 1), (1289, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p41 (.cons p1289 .nil)))))) (by decide +kernel)
private theorem p11719794721 : Nat.Prime 11719794721 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 5), (3, 1), (5, 1), (24416239, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p24416239 .nil)))) (by decide +kernel)
private theorem row27063 : Covered 27063 27064 :=
  one (certified_pair (j:=27063) (d:=159) p11719794403 p11719794721 (by decide +kernel))
private theorem p13693 : Nat.Prime 13693 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (163, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p163 .nil)))) (by decide +kernel)
private theorem p1172066029 : Nat.Prime 1172066029 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (1019, 1), (13693, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1019 (.cons p13693 .nil))))) (by decide +kernel)
private theorem p11720660291 : Nat.Prime 11720660291 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (1172066029, 1)]) (.cons p2 (.cons p5 (.cons p1172066029 .nil))) (by decide +kernel)
private theorem p5279 : Nat.Prime 5279 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (13, 1), (29, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p29 .nil)))) (by decide +kernel)
private theorem p10559 : Nat.Prime 10559 :=
  certified_prime (a:=23) (f:=[(2, 1), (5279, 1)]) (.cons p2 (.cons p5279 .nil)) (by decide +kernel)
private theorem p5722979 : Nat.Prime 5722979 :=
  certified_prime (a:=2) (f:=[(2, 1), (271, 1), (10559, 1)]) (.cons p2 (.cons p271 (.cons p10559 .nil))) (by decide +kernel)
private theorem p11720660993 : Nat.Prime 11720660993 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 11), (5722979, 1)]) (.cons p2 (.cons p5722979 .nil)) (by decide +kernel)
private theorem row27064 : Covered 27064 27065 :=
  one (certified_pair (j:=27064) (d:=351) p11720660291 p11720660993 (by decide +kernel))
private theorem p1083721 : Nat.Prime 1083721 :=
  certified_prime (a:=19) (f:=[(2, 3), (3, 1), (5, 1), (11, 1), (821, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p821 .nil))))) (by decide +kernel)
private theorem p11721526337 : Nat.Prime 11721526337 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 6), (13, 2), (1083721, 1)]) (.cons p2 (.cons p13 (.cons p1083721 .nil))) (by decide +kernel)
private theorem p13267 : Nat.Prime 13267 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (11, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p67 .nil)))) (by decide +kernel)
private theorem p11721527171 : Nat.Prime 11721527171 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (53, 1), (1667, 1), (13267, 1)]) (.cons p2 (.cons p5 (.cons p53 (.cons p1667 (.cons p13267 .nil))))) (by decide +kernel)
private theorem row27065 : Covered 27065 27066 :=
  one (certified_pair (j:=27065) (d:=417) p11721526337 p11721527171 (by decide +kernel))
private theorem p40933 : Nat.Prime 40933 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (379, 1)]) (.cons p2 (.cons p3 (.cons p379 .nil))) (by decide +kernel)
private theorem p651244031 : Nat.Prime 651244031 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (37, 1), (43, 1), (40933, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p43 (.cons p40933 .nil))))) (by decide +kernel)
private theorem p11722392559 : Nat.Prime 11722392559 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (651244031, 1)]) (.cons p2 (.cons p3 (.cons p651244031 .nil))) (by decide +kernel)
private theorem p2129 : Nat.Prime 2129 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (19, 1)]) (.cons p2 (.cons p7 (.cons p19 .nil))) (by decide +kernel)
private theorem p976866103 : Nat.Prime 976866103 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (29, 1), (293, 1), (2129, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p293 (.cons p2129 .nil))))) (by decide +kernel)
private theorem p11722393237 : Nat.Prime 11722393237 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 2), (3, 1), (976866103, 1)]) (.cons p2 (.cons p3 (.cons p976866103 .nil))) (by decide +kernel)
private theorem row27066 : Covered 27066 27067 :=
  one (certified_pair (j:=27066) (d:=339) p11722392559 p11722393237 (by decide +kernel))
private theorem p4073 : Nat.Prime 4073 :=
  certified_prime (a:=3) (f:=[(2, 3), (509, 1)]) (.cons p2 (.cons p509 .nil)) (by decide +kernel)
private theorem p18217 : Nat.Prime 18217 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (11, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p23 .nil)))) (by decide +kernel)
private theorem p11723258879 : Nat.Prime 11723258879 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 1), (79, 1), (4073, 1), (18217, 1)]) (.cons p2 (.cons p79 (.cons p4073 (.cons p18217 .nil)))) (by decide +kernel)
private theorem p13309 : Nat.Prime 13309 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (1109, 1)]) (.cons p2 (.cons p3 (.cons p1109 .nil))) (by decide +kernel)
private theorem p11723259269 : Nat.Prime 11723259269 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (163, 1), (193, 1), (13309, 1)]) (.cons p2 (.cons p7 (.cons p163 (.cons p193 (.cons p13309 .nil))))) (by decide +kernel)
private theorem row27067 : Covered 27067 27068 :=
  one (certified_pair (j:=27067) (d:=195) p11723258879 p11723259269 (by decide +kernel))
private theorem p9439 : Nat.Prime 9439 :=
  certified_prime (a:=22) (f:=[(2, 1), (3, 1), (11, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p88721 : Nat.Prime 88721 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (1109, 1)]) (.cons p2 (.cons p5 (.cons p1109 .nil))) (by decide +kernel)
private theorem p11724125267 : Nat.Prime 11724125267 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (9439, 1), (88721, 1)]) (.cons p2 (.cons p7 (.cons p9439 (.cons p88721 .nil)))) (by decide +kernel)
private theorem p93787 : Nat.Prime 93787 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (7, 2), (11, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p29 .nil))))) (by decide +kernel)
private theorem p11724125297 : Nat.Prime 11724125297 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (13, 1), (601, 1), (93787, 1)]) (.cons p2 (.cons p13 (.cons p601 (.cons p93787 .nil)))) (by decide +kernel)
private theorem row27068 : Covered 27068 27069 :=
  one (certified_pair (j:=27068) (d:=15) p11724125267 p11724125297 (by decide +kernel))
private theorem p4793 : Nat.Prime 4793 :=
  certified_prime (a:=3) (f:=[(2, 3), (599, 1)]) (.cons p2 (.cons p599 .nil)) (by decide +kernel)
private theorem p1782997 : Nat.Prime 1782997 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (31, 1), (4793, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p4793 .nil)))) (by decide +kernel)
private theorem p7131989 : Nat.Prime 7131989 :=
  certified_prime (a:=2) (f:=[(2, 2), (1782997, 1)]) (.cons p2 (.cons p1782997 .nil)) (by decide +kernel)
private theorem p11724989917 : Nat.Prime 11724989917 :=
  certified_prime_with_fuel (fuel:=34) (a:=14) (f:=[(2, 2), (3, 1), (137, 1), (7131989, 1)]) (.cons p2 (.cons p3 (.cons p137 (.cons p7131989 .nil)))) (by decide +kernel)
private theorem p1481 : Nat.Prime 1481 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (37, 1)]) (.cons p2 (.cons p5 (.cons p37 .nil))) (by decide +kernel)
private theorem p71089 : Nat.Prime 71089 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (1481, 1)]) (.cons p2 (.cons p3 (.cons p1481 .nil))) (by decide +kernel)
private theorem p11724993127 : Nat.Prime 11724993127 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (7, 2), (11, 1), (17, 1), (71089, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p17 (.cons p71089 .nil)))))) (by decide +kernel)
private theorem row27069 : Covered 27069 27070 :=
  one (certified_pair (j:=27069) (d:=1605) p11724989917 p11724993127 (by decide +kernel))
private theorem p3083 : Nat.Prime 3083 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (67, 1)]) (.cons p2 (.cons p23 (.cons p67 .nil))) (by decide +kernel)
private theorem p366433049 : Nat.Prime 366433049 :=
  certified_prime (a:=3) (f:=[(2, 3), (83, 1), (179, 1), (3083, 1)]) (.cons p2 (.cons p83 (.cons p179 (.cons p3083 .nil)))) (by decide +kernel)
private theorem p11725857569 : Nat.Prime 11725857569 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (366433049, 1)]) (.cons p2 (.cons p366433049 .nil)) (by decide +kernel)
private theorem p11725858019 : Nat.Prime 11725858019 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (7, 1), (17, 1), (19, 1), (673, 1), (3853, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p19 (.cons p673 (.cons p3853 .nil)))))) (by decide +kernel)
private theorem row27070 : Covered 27070 27071 :=
  one (certified_pair (j:=27070) (d:=225) p11725857569 p11725858019 (by decide +kernel))
private theorem p5333 : Nat.Prime 5333 :=
  certified_prime (a:=2) (f:=[(2, 2), (31, 1), (43, 1)]) (.cons p2 (.cons p31 (.cons p43 .nil))) (by decide +kernel)
private theorem p10667 : Nat.Prime 10667 :=
  certified_prime (a:=2) (f:=[(2, 1), (5333, 1)]) (.cons p2 (.cons p5333 .nil)) (by decide +kernel)
private theorem p11726723783 : Nat.Prime 11726723783 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (523, 1), (1051, 1), (10667, 1)]) (.cons p2 (.cons p523 (.cons p1051 (.cons p10667 .nil)))) (by decide +kernel)
private theorem p2963 : Nat.Prime 2963 :=
  certified_prime (a:=2) (f:=[(2, 1), (1481, 1)]) (.cons p2 (.cons p1481 .nil)) (by decide +kernel)
private theorem p225513931 : Nat.Prime 225513931 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (43, 1), (59, 1), (2963, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43 (.cons p59 (.cons p2963 .nil)))))) (by decide +kernel)
private theorem p11726724413 : Nat.Prime 11726724413 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (13, 1), (225513931, 1)]) (.cons p2 (.cons p13 (.cons p225513931 .nil))) (by decide +kernel)
private theorem row27071 : Covered 27071 27072 :=
  one (certified_pair (j:=27071) (d:=315) p11726723783 p11726724413 (by decide +kernel))
private theorem p4567 : Nat.Prime 4567 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (761, 1)]) (.cons p2 (.cons p3 (.cons p761 .nil))) (by decide +kernel)
private theorem p11727590167 : Nat.Prime 11727590167 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (331, 1), (431, 1), (4567, 1)]) (.cons p2 (.cons p3 (.cons p331 (.cons p431 (.cons p4567 .nil))))) (by decide +kernel)
private theorem p2557 : Nat.Prime 2557 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (71, 1)]) (.cons p2 (.cons p3 (.cons p71 .nil))) (by decide +kernel)
private theorem p71597 : Nat.Prime 71597 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (2557, 1)]) (.cons p2 (.cons p7 (.cons p2557 .nil))) (by decide +kernel)
private theorem p5584567 : Nat.Prime 5584567 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (13, 1), (71597, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p71597 .nil)))) (by decide +kernel)
private theorem p11727590701 : Nat.Prime 11727590701 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (5, 2), (7, 1), (5584567, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p5584567 .nil))))) (by decide +kernel)
private theorem row27072 : Covered 27072 27073 :=
  one (certified_pair (j:=27072) (d:=267) p11727590167 p11727590701 (by decide +kernel))
private theorem p7109 : Nat.Prime 7109 :=
  certified_prime (a:=2) (f:=[(2, 2), (1777, 1)]) (.cons p2 (.cons p1777 .nil)) (by decide +kernel)
private theorem p31727 : Nat.Prime 31727 :=
  certified_prime (a:=5) (f:=[(2, 1), (29, 1), (547, 1)]) (.cons p2 (.cons p29 (.cons p547 .nil))) (by decide +kernel)
private theorem p11728456637 : Nat.Prime 11728456637 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (13, 1), (7109, 1), (31727, 1)]) (.cons p2 (.cons p13 (.cons p7109 (.cons p31727 .nil)))) (by decide +kernel)
private theorem p119891 : Nat.Prime 119891 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (19, 1), (631, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p631 .nil)))) (by decide +kernel)
private theorem p11728456967 : Nat.Prime 11728456967 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (41, 1), (1193, 1), (119891, 1)]) (.cons p2 (.cons p41 (.cons p1193 (.cons p119891 .nil)))) (by decide +kernel)
private theorem row27073 : Covered 27073 27074 :=
  one (certified_pair (j:=27073) (d:=165) p11728456637 p11728456967 (by decide +kernel))
private theorem p2445647 : Nat.Prime 2445647 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (73, 1), (2393, 1)]) (.cons p2 (.cons p7 (.cons p73 (.cons p2393 .nil)))) (by decide +kernel)
private theorem p11729323013 : Nat.Prime 11729323013 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (11, 1), (109, 1), (2445647, 1)]) (.cons p2 (.cons p11 (.cons p109 (.cons p2445647 .nil)))) (by decide +kernel)
private theorem p11729323391 : Nat.Prime 11729323391 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (19, 1), (61, 1), (359, 1), (2819, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p61 (.cons p359 (.cons p2819 .nil)))))) (by decide +kernel)
private theorem row27074 : Covered 27074 27075 :=
  one (certified_pair (j:=27074) (d:=189) p11729323013 p11729323391 (by decide +kernel))
private theorem p18047 : Nat.Prime 18047 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (1289, 1)]) (.cons p2 (.cons p7 (.cons p1289 .nil))) (by decide +kernel)
private theorem p11730189061 : Nat.Prime 11730189061 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (23, 1), (157, 1), (18047, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p157 (.cons p18047 .nil)))))) (by decide +kernel)
private theorem p18899 : Nat.Prime 18899 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (859, 1)]) (.cons p2 (.cons p11 (.cons p859 .nil))) (by decide +kernel)
private theorem p340183 : Nat.Prime 340183 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (18899, 1)]) (.cons p2 (.cons p3 (.cons p18899 .nil))) (by decide +kernel)
private theorem p11730190207 : Nat.Prime 11730190207 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (821, 1), (340183, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p821 (.cons p340183 .nil))))) (by decide +kernel)
private theorem row27075 : Covered 27075 27076 :=
  one (certified_pair (j:=27075) (d:=573) p11730189061 p11730190207 (by decide +kernel))
private theorem p11579 : Nat.Prime 11579 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (827, 1)]) (.cons p2 (.cons p7 (.cons p827 .nil))) (by decide +kernel)
private theorem p11731055429 : Nat.Prime 11731055429 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (17, 1), (47, 1), (317, 1), (11579, 1)]) (.cons p2 (.cons p17 (.cons p47 (.cons p317 (.cons p11579 .nil))))) (by decide +kernel)
private theorem p11731056767 : Nat.Prime 11731056767 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (11, 1), (13, 1), (31, 1), (61, 1), (109, 1), (199, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p31 (.cons p61 (.cons p109 (.cons p199 .nil))))))) (by decide +kernel)
private theorem row27076 : Covered 27076 27077 :=
  one (certified_pair (j:=27076) (d:=669) p11731055429 p11731056767 (by decide +kernel))
private theorem p84457 : Nat.Prime 84457 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (17, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p23 .nil)))) (by decide +kernel)
private theorem p11731921871 : Nat.Prime 11731921871 :=
  certified_prime_with_fuel (fuel:=34) (a:=31) (f:=[(2, 1), (5, 1), (29, 1), (479, 1), (84457, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p479 (.cons p84457 .nil))))) (by decide +kernel)
private theorem p26908081 : Nat.Prime 26908081 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 1), (5, 1), (191, 1), (587, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p191 (.cons p587 .nil))))) (by decide +kernel)
private theorem p11731923317 : Nat.Prime 11731923317 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (109, 1), (26908081, 1)]) (.cons p2 (.cons p109 (.cons p26908081 .nil))) (by decide +kernel)
private theorem row27077 : Covered 27077 27078 :=
  one (certified_pair (j:=27077) (d:=723) p11731921871 p11731923317 (by decide +kernel))
private theorem p4391 : Nat.Prime 4391 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (439, 1)]) (.cons p2 (.cons p5 (.cons p439 .nil))) (by decide +kernel)
private theorem p8783 : Nat.Prime 8783 :=
  certified_prime (a:=5) (f:=[(2, 1), (4391, 1)]) (.cons p2 (.cons p4391 .nil)) (by decide +kernel)
private theorem p11732788117 : Nat.Prime 11732788117 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 2), (3, 4), (7, 1), (19, 1), (31, 1), (8783, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p31 (.cons p8783 .nil)))))) (by decide +kernel)
private theorem p97773251 : Nat.Prime 97773251 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 3), (113, 1), (3461, 1)]) (.cons p2 (.cons p5 (.cons p113 (.cons p3461 .nil)))) (by decide +kernel)
private theorem p1955465021 : Nat.Prime 1955465021 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (97773251, 1)]) (.cons p2 (.cons p5 (.cons p97773251 .nil))) (by decide +kernel)
private theorem p11732790127 : Nat.Prime 11732790127 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (1955465021, 1)]) (.cons p2 (.cons p3 (.cons p1955465021 .nil))) (by decide +kernel)
private theorem row27078 : Covered 27078 27079 :=
  one (certified_pair (j:=27078) (d:=1005) p11732788117 p11732790127 (by decide +kernel))
private theorem p1162669 : Nat.Prime 1162669 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (29, 1), (257, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p29 (.cons p257 .nil))))) (by decide +kernel)
private theorem p202304407 : Nat.Prime 202304407 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (29, 1), (1162669, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p1162669 .nil)))) (by decide +kernel)
private theorem p11733655607 : Nat.Prime 11733655607 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (29, 1), (202304407, 1)]) (.cons p2 (.cons p29 (.cons p202304407 .nil))) (by decide +kernel)
private theorem p1889 : Nat.Prime 1889 :=
  certified_prime (a:=3) (f:=[(2, 5), (59, 1)]) (.cons p2 (.cons p59 .nil)) (by decide +kernel)
private theorem p22669 : Nat.Prime 22669 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1889, 1)]) (.cons p2 (.cons p3 (.cons p1889 .nil))) (by decide +kernel)
private theorem p2933413939 : Nat.Prime 2933413939 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (13, 1), (79, 1), (22669, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p79 (.cons p22669 .nil)))))) (by decide +kernel)
private theorem p11733655757 : Nat.Prime 11733655757 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (2933413939, 1)]) (.cons p2 (.cons p2933413939 .nil)) (by decide +kernel)
private theorem row27079 : Covered 27079 27080 :=
  one (certified_pair (j:=27079) (d:=75) p11733655607 p11733655757 (by decide +kernel))
private theorem p11734521899 : Nat.Prime 11734521899 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (11, 1), (17, 2), (1297, 1), (1423, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p1297 (.cons p1423 .nil))))) (by decide +kernel)
private theorem p99371 : Nat.Prime 99371 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (19, 1), (523, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p523 .nil)))) (by decide +kernel)
private theorem p11734522649 : Nat.Prime 11734522649 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (29, 1), (509, 1), (99371, 1)]) (.cons p2 (.cons p29 (.cons p509 (.cons p99371 .nil)))) (by decide +kernel)
private theorem row27080 : Covered 27080 27081 :=
  one (certified_pair (j:=27080) (d:=375) p11734521899 p11734522649 (by decide +kernel))
private theorem p10515581 : Nat.Prime 10515581 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (449, 1), (1171, 1)]) (.cons p2 (.cons p5 (.cons p449 (.cons p1171 .nil)))) (by decide +kernel)
private theorem p11735388397 : Nat.Prime 11735388397 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 2), (3, 2), (31, 1), (10515581, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p10515581 .nil)))) (by decide +kernel)
private theorem p5201857 : Nat.Prime 5201857 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 2), (11, 1), (821, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p821 .nil)))) (by decide +kernel)
private theorem p1955898233 : Nat.Prime 1955898233 :=
  certified_prime (a:=3) (f:=[(2, 3), (47, 1), (5201857, 1)]) (.cons p2 (.cons p47 (.cons p5201857 .nil))) (by decide +kernel)
private theorem p11735389399 : Nat.Prime 11735389399 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (3, 1), (1955898233, 1)]) (.cons p2 (.cons p3 (.cons p1955898233 .nil))) (by decide +kernel)
private theorem row27081 : Covered 27081 27082 :=
  one (certified_pair (j:=27081) (d:=501) p11735388397 p11735389399 (by decide +kernel))
private theorem p47287 : Nat.Prime 47287 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (37, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p71 .nil)))) (by decide +kernel)
private theorem p5868127553 : Nat.Prime 5868127553 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 6), (7, 1), (277, 1), (47287, 1)]) (.cons p2 (.cons p7 (.cons p277 (.cons p47287 .nil)))) (by decide +kernel)
private theorem p11736255107 : Nat.Prime 11736255107 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5868127553, 1)]) (.cons p2 (.cons p5868127553 .nil)) (by decide +kernel)
private theorem p11736256001 : Nat.Prime 11736256001 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 9), (5, 3), (7, 1), (17, 1), (23, 1), (67, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 (.cons p23 (.cons p67 .nil)))))) (by decide +kernel)
private theorem row27082 : Covered 27082 27083 :=
  one (certified_pair (j:=27082) (d:=447) p11736255107 p11736256001 (by decide +kernel))
private theorem p2579 : Nat.Prime 2579 :=
  certified_prime (a:=2) (f:=[(2, 1), (1289, 1)]) (.cons p2 (.cons p1289 .nil)) (by decide +kernel)
private theorem p3187 : Nat.Prime 3187 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (59, 1)]) (.cons p2 (.cons p3 (.cons p59 .nil))) (by decide +kernel)
private theorem p49315639 : Nat.Prime 49315639 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (2579, 1), (3187, 1)]) (.cons p2 (.cons p3 (.cons p2579 (.cons p3187 .nil)))) (by decide +kernel)
private theorem p11737122083 : Nat.Prime 11737122083 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (17, 1), (49315639, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p49315639 .nil)))) (by decide +kernel)
private theorem p7335701 : Nat.Prime 7335701 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (109, 1), (673, 1)]) (.cons p2 (.cons p5 (.cons p109 (.cons p673 .nil)))) (by decide +kernel)
private theorem p14671403 : Nat.Prime 14671403 :=
  certified_prime (a:=2) (f:=[(2, 1), (7335701, 1)]) (.cons p2 (.cons p7335701 .nil)) (by decide +kernel)
private theorem p11737122401 : Nat.Prime 11737122401 :=
  certified_prime_with_fuel (fuel:=34) (a:=21) (f:=[(2, 5), (5, 2), (14671403, 1)]) (.cons p2 (.cons p5 (.cons p14671403 .nil))) (by decide +kernel)
private theorem row27083 : Covered 27083 27084 :=
  one (certified_pair (j:=27083) (d:=159) p11737122083 p11737122401 (by decide +kernel))
private theorem p5869 : Nat.Prime 5869 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (163, 1)]) (.cons p2 (.cons p3 (.cons p163 .nil))) (by decide +kernel)
private theorem p11737988263 : Nat.Prime 11737988263 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (3, 3), (7, 1), (11, 1), (13, 1), (37, 1), (5869, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p13 (.cons p37 (.cons p5869 .nil))))))) (by decide +kernel)
private theorem p188653 : Nat.Prime 188653 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (79, 1), (199, 1)]) (.cons p2 (.cons p3 (.cons p79 (.cons p199 .nil)))) (by decide +kernel)
private theorem p11737989661 : Nat.Prime 11737989661 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (17, 1), (61, 1), (188653, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p61 (.cons p188653 .nil)))))) (by decide +kernel)
private theorem row27084 : Covered 27084 27085 :=
  one (certified_pair (j:=27084) (d:=699) p11737988263 p11737989661 (by decide +kernel))
private theorem p1086931 : Nat.Prime 1086931 :=
  certified_prime (a:=14) (f:=[(2, 1), (3, 2), (5, 1), (13, 1), (929, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p929 .nil))))) (by decide +kernel)
private theorem p1173885481 : Nat.Prime 1173885481 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 3), (5, 1), (1086931, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1086931 .nil)))) (by decide +kernel)
private theorem p11738854811 : Nat.Prime 11738854811 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (5, 1), (1173885481, 1)]) (.cons p2 (.cons p5 (.cons p1173885481 .nil))) (by decide +kernel)
private theorem p2161 : Nat.Prime 2161 :=
  certified_prime (a:=23) (f:=[(2, 4), (3, 3), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p12967 : Nat.Prime 12967 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (2161, 1)]) (.cons p2 (.cons p3 (.cons p2161 .nil))) (by decide +kernel)
private theorem p129671 : Nat.Prime 129671 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (12967, 1)]) (.cons p2 (.cons p5 (.cons p12967 .nil))) (by decide +kernel)
private theorem p35789197 : Nat.Prime 35789197 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (23, 1), (129671, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p129671 .nil)))) (by decide +kernel)
private theorem p11738856617 : Nat.Prime 11738856617 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (41, 1), (35789197, 1)]) (.cons p2 (.cons p41 (.cons p35789197 .nil))) (by decide +kernel)
private theorem row27085 : Covered 27085 27086 :=
  one (certified_pair (j:=27085) (d:=903) p11738854811 p11738856617 (by decide +kernel))
private theorem p9791 : Nat.Prime 9791 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (11, 1), (89, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p89 .nil)))) (by decide +kernel)
private theorem p87609869 : Nat.Prime 87609869 :=
  certified_prime (a:=2) (f:=[(2, 2), (2237, 1), (9791, 1)]) (.cons p2 (.cons p2237 (.cons p9791 .nil))) (by decide +kernel)
private theorem p11739722447 : Nat.Prime 11739722447 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (67, 1), (87609869, 1)]) (.cons p2 (.cons p67 (.cons p87609869 .nil))) (by decide +kernel)
private theorem p27091 : Nat.Prime 27091 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (7, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p43 .nil))))) (by decide +kernel)
private theorem p48113617 : Nat.Prime 48113617 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (37, 1), (27091, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p27091 .nil)))) (by decide +kernel)
private theorem p11739722549 : Nat.Prime 11739722549 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (61, 1), (48113617, 1)]) (.cons p2 (.cons p61 (.cons p48113617 .nil))) (by decide +kernel)
private theorem row27086 : Covered 27086 27087 :=
  one (certified_pair (j:=27086) (d:=51) p11739722447 p11739722549 (by decide +kernel))
private theorem p9029 : Nat.Prime 9029 :=
  certified_prime (a:=2) (f:=[(2, 2), (37, 1), (61, 1)]) (.cons p2 (.cons p37 (.cons p61 .nil))) (by decide +kernel)
private theorem p11740589281 : Nat.Prime 11740589281 :=
  certified_prime_with_fuel (fuel:=34) (a:=19) (f:=[(2, 5), (3, 3), (5, 1), (7, 1), (43, 1), (9029, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p43 (.cons p9029 .nil)))))) (by decide +kernel)
private theorem p195676489 : Nat.Prime 195676489 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (7, 1), (43, 1), (9029, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p43 (.cons p9029 .nil))))) (by decide +kernel)
private theorem p1956764891 : Nat.Prime 1956764891 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (195676489, 1)]) (.cons p2 (.cons p5 (.cons p195676489 .nil))) (by decide +kernel)
private theorem p11740589347 : Nat.Prime 11740589347 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (3, 1), (1956764891, 1)]) (.cons p2 (.cons p3 (.cons p1956764891 .nil))) (by decide +kernel)
private theorem row27087 : Covered 27087 27088 :=
  one (certified_pair (j:=27087) (d:=33) p11740589281 p11740589347 (by decide +kernel))
private theorem p4219 : Nat.Prime 4219 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (19, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p37 .nil)))) (by decide +kernel)
private theorem p936619 : Nat.Prime 936619 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (37, 1), (4219, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p4219 .nil)))) (by decide +kernel)
private theorem p5870727893 : Nat.Prime 5870727893 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1567, 1), (936619, 1)]) (.cons p2 (.cons p1567 (.cons p936619 .nil))) (by decide +kernel)
private theorem p11741455787 : Nat.Prime 11741455787 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5870727893, 1)]) (.cons p2 (.cons p5870727893 .nil)) (by decide +kernel)
private theorem p7583 : Nat.Prime 7583 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (223, 1)]) (.cons p2 (.cons p17 (.cons p223 .nil))) (by decide +kernel)
private theorem p193549 : Nat.Prime 193549 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (127, 2)]) (.cons p2 (.cons p3 (.cons p127 .nil))) (by decide +kernel)
private theorem p11741456537 : Nat.Prime 11741456537 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (7583, 1), (193549, 1)]) (.cons p2 (.cons p7583 (.cons p193549 .nil))) (by decide +kernel)
private theorem row27088 : Covered 27088 27089 :=
  one (certified_pair (j:=27088) (d:=375) p11741455787 p11741456537 (by decide +kernel))
private theorem p38833 : Nat.Prime 38833 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (809, 1)]) (.cons p2 (.cons p3 (.cons p809 .nil))) (by decide +kernel)
private theorem p11742322541 : Nat.Prime 11742322541 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (13, 1), (1163, 1), (38833, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p1163 (.cons p38833 .nil))))) (by decide +kernel)
private theorem p5581 : Nat.Prime 5581 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (5, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 .nil)))) (by decide +kernel)
private theorem p105199 : Nat.Prime 105199 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (89, 1), (197, 1)]) (.cons p2 (.cons p3 (.cons p89 (.cons p197 .nil)))) (by decide +kernel)
private theorem p1051991 : Nat.Prime 1051991 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (105199, 1)]) (.cons p2 (.cons p5 (.cons p105199 .nil))) (by decide +kernel)
private theorem p11742323543 : Nat.Prime 11742323543 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (5581, 1), (1051991, 1)]) (.cons p2 (.cons p5581 (.cons p1051991 .nil))) (by decide +kernel)
private theorem row27089 : Covered 27089 27090 :=
  one (certified_pair (j:=27089) (d:=501) p11742322541 p11742323543 (by decide +kernel))
private theorem p30817 : Nat.Prime 30817 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 2), (107, 1)]) (.cons p2 (.cons p3 (.cons p107 .nil))) (by decide +kernel)
private theorem p184903 : Nat.Prime 184903 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (30817, 1)]) (.cons p2 (.cons p3 (.cons p30817 .nil))) (by decide +kernel)
private theorem p11743189531 : Nat.Prime 11743189531 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (29, 1), (73, 1), (184903, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p73 (.cons p184903 .nil)))))) (by decide +kernel)
private theorem p3520141 : Nat.Prime 3520141 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (13, 1), (4513, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p4513 .nil))))) (by decide +kernel)
private theorem p11743190377 : Nat.Prime 11743190377 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (3, 1), (139, 1), (3520141, 1)]) (.cons p2 (.cons p3 (.cons p139 (.cons p3520141 .nil)))) (by decide +kernel)
private theorem row27090 : Covered 27090 27091 :=
  one (certified_pair (j:=27090) (d:=423) p11743189531 p11743190377 (by decide +kernel))
private theorem p2099 : Nat.Prime 2099 :=
  certified_prime (a:=2) (f:=[(2, 1), (1049, 1)]) (.cons p2 (.cons p1049 .nil)) (by decide +kernel)
private theorem p34952549 : Nat.Prime 34952549 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 1), (181, 1), (2099, 1)]) (.cons p2 (.cons p23 (.cons p181 (.cons p2099 .nil)))) (by decide +kernel)
private theorem p2936014117 : Nat.Prime 2936014117 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (34952549, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p34952549 .nil)))) (by decide +kernel)
private theorem p11744056469 : Nat.Prime 11744056469 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (2936014117, 1)]) (.cons p2 (.cons p2936014117 .nil)) (by decide +kernel)
private theorem p19421 : Nat.Prime 19421 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (971, 1)]) (.cons p2 (.cons p5 (.cons p971 .nil))) (by decide +kernel)
private theorem p504947 : Nat.Prime 504947 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (19421, 1)]) (.cons p2 (.cons p13 (.cons p19421 .nil))) (by decide +kernel)
private theorem p11744057327 : Nat.Prime 11744057327 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (29, 1), (401, 1), (504947, 1)]) (.cons p2 (.cons p29 (.cons p401 (.cons p504947 .nil)))) (by decide +kernel)
private theorem row27091 : Covered 27091 27092 :=
  one (certified_pair (j:=27091) (d:=429) p11744056469 p11744057327 (by decide +kernel))
private theorem p6101 : Nat.Prime 6101 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (61, 1)]) (.cons p2 (.cons p5 (.cons p61 .nil))) (by decide +kernel)
private theorem p12203 : Nat.Prime 12203 :=
  certified_prime (a:=2) (f:=[(2, 1), (6101, 1)]) (.cons p2 (.cons p6101 .nil)) (by decide +kernel)
private theorem p5347 : Nat.Prime 5347 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 5), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p481231 : Nat.Prime 481231 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (5347, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p5347 .nil)))) (by decide +kernel)
private theorem p11744923787 : Nat.Prime 11744923787 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (12203, 1), (481231, 1)]) (.cons p2 (.cons p12203 (.cons p481231 .nil))) (by decide +kernel)
private theorem p5471 : Nat.Prime 5471 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (547, 1)]) (.cons p2 (.cons p5 (.cons p547 .nil))) (by decide +kernel)
private theorem p11744923961 : Nat.Prime 11744923961 :=
  certified_prime_with_fuel (fuel:=34) (a:=12) (f:=[(2, 3), (5, 1), (7, 1), (11, 1), (17, 1), (41, 1), (5471, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p17 (.cons p41 (.cons p5471 .nil))))))) (by decide +kernel)
private theorem row27092 : Covered 27092 27093 :=
  one (certified_pair (j:=27092) (d:=87) p11744923787 p11744923961 (by decide +kernel))
private theorem p3511 : Nat.Prime 3511 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 3), (5, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p3793 : Nat.Prime 3793 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p79 .nil))) (by decide +kernel)
private theorem p11745790687 : Nat.Prime 11745790687 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (7, 2), (3511, 1), (3793, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p3511 (.cons p3793 .nil))))) (by decide +kernel)
private theorem p3011 : Nat.Prime 3011 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p43 .nil)))) (by decide +kernel)
private theorem p22763161 : Nat.Prime 22763161 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 3), (5, 1), (7, 1), (3011, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p3011 .nil))))) (by decide +kernel)
private theorem p11745791077 : Nat.Prime 11745791077 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (43, 1), (22763161, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p22763161 .nil)))) (by decide +kernel)
private theorem row27093 : Covered 27093 27094 :=
  one (certified_pair (j:=27093) (d:=195) p11745790687 p11745791077 (by decide +kernel))
private theorem p167809381 : Nat.Prime 167809381 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (17, 1), (23, 2), (311, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p23 (.cons p311 .nil)))))) (by decide +kernel)
private theorem p11746656671 : Nat.Prime 11746656671 :=
  certified_prime_with_fuel (fuel:=34) (a:=14) (f:=[(2, 1), (5, 1), (7, 1), (167809381, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p167809381 .nil)))) (by decide +kernel)
private theorem p4271 : Nat.Prime 4271 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (61, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p61 .nil)))) (by decide +kernel)
private theorem p8543 : Nat.Prime 8543 :=
  certified_prime (a:=5) (f:=[(2, 1), (4271, 1)]) (.cons p2 (.cons p4271 .nil)) (by decide +kernel)
private theorem p11746659173 : Nat.Prime 11746659173 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (173, 1), (1987, 1), (8543, 1)]) (.cons p2 (.cons p173 (.cons p1987 (.cons p8543 .nil)))) (by decide +kernel)
private theorem row27094 : Covered 27094 27095 :=
  one (certified_pair (j:=27094) (d:=1251) p11746656671 p11746659173 (by decide +kernel))
private theorem p364513 : Nat.Prime 364513 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (3797, 1)]) (.cons p2 (.cons p3 (.cons p3797 .nil))) (by decide +kernel)
private theorem p5873762483 : Nat.Prime 5873762483 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (1151, 1), (364513, 1)]) (.cons p2 (.cons p7 (.cons p1151 (.cons p364513 .nil)))) (by decide +kernel)
private theorem p11747524967 : Nat.Prime 11747524967 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (5873762483, 1)]) (.cons p2 (.cons p5873762483 .nil)) (by decide +kernel)
private theorem p246073 : Nat.Prime 246073 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (10253, 1)]) (.cons p2 (.cons p3 (.cons p10253 .nil))) (by decide +kernel)
private theorem p11747525021 : Nat.Prime 11747525021 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (11, 1), (31, 1), (246073, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p31 (.cons p246073 .nil)))))) (by decide +kernel)
private theorem row27095 : Covered 27095 27096 :=
  one (certified_pair (j:=27095) (d:=27) p11747524967 p11747525021 (by decide +kernel))
private theorem p20341 : Nat.Prime 20341 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p113 .nil)))) (by decide +kernel)
private theorem p48131 : Nat.Prime 48131 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (4813, 1)]) (.cons p2 (.cons p5 (.cons p4813 .nil))) (by decide +kernel)
private theorem p11748392053 : Nat.Prime 11748392053 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (20341, 1), (48131, 1)]) (.cons p2 (.cons p3 (.cons p20341 (.cons p48131 .nil)))) (by decide +kernel)
private theorem p1958065357 : Nat.Prime 1958065357 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (13, 1), (113, 1), (277, 1), (401, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p113 (.cons p277 (.cons p401 .nil)))))) (by decide +kernel)
private theorem p11748392143 : Nat.Prime 11748392143 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (1958065357, 1)]) (.cons p2 (.cons p3 (.cons p1958065357 .nil))) (by decide +kernel)
private theorem row27096 : Covered 27096 27097 :=
  one (certified_pair (j:=27096) (d:=45) p11748392053 p11748392143 (by decide +kernel))
private theorem p471101 : Nat.Prime 471101 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (7, 1), (673, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p673 .nil)))) (by decide +kernel)
private theorem p40514687 : Nat.Prime 40514687 :=
  certified_prime (a:=5) (f:=[(2, 1), (43, 1), (471101, 1)]) (.cons p2 (.cons p43 (.cons p471101 .nil))) (by decide +kernel)
private theorem p11749259231 : Nat.Prime 11749259231 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 1), (5, 1), (29, 1), (40514687, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p40514687 .nil)))) (by decide +kernel)
private theorem p11749259237 : Nat.Prime 11749259237 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (11, 2), (13, 2), (379, 2)]) (.cons p2 (.cons p11 (.cons p13 (.cons p379 .nil)))) (by decide +kernel)
private theorem row27097 : Covered 27097 27098 :=
  one (certified_pair (j:=27097) (d:=3) p11749259231 p11749259237 (by decide +kernel))
private theorem p16979951 : Nat.Prime 16979951 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (13, 1), (151, 1), (173, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p151 (.cons p173 .nil))))) (by decide +kernel)
private theorem p11750126093 : Nat.Prime 11750126093 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (173, 1), (16979951, 1)]) (.cons p2 (.cons p173 (.cons p16979951 .nil))) (by decide +kernel)
private theorem p10271 : Nat.Prime 10271 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (13, 1), (79, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p79 .nil)))) (by decide +kernel)
private theorem p11750126711 : Nat.Prime 11750126711 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (59, 1), (277, 1), (10271, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p59 (.cons p277 (.cons p10271 .nil)))))) (by decide +kernel)
private theorem row27098 : Covered 27098 27099 :=
  one (certified_pair (j:=27098) (d:=309) p11750126093 p11750126711 (by decide +kernel))
private theorem p732971 : Nat.Prime 732971 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (37, 1), (283, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p37 (.cons p283 .nil))))) (by decide +kernel)
private theorem p5863769 : Nat.Prime 5863769 :=
  certified_prime (a:=3) (f:=[(2, 3), (732971, 1)]) (.cons p2 (.cons p732971 .nil)) (by decide +kernel)
private theorem p11750993077 : Nat.Prime 11750993077 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (167, 1), (5863769, 1)]) (.cons p2 (.cons p3 (.cons p167 (.cons p5863769 .nil)))) (by decide +kernel)
private theorem p76831 : Nat.Prime 76831 :=
  certified_prime (a:=29) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (197, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p197 .nil))))) (by decide +kernel)
private theorem p11750994127 : Nat.Prime 11750994127 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (3, 2), (29, 1), (293, 1), (76831, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p293 (.cons p76831 .nil))))) (by decide +kernel)
private theorem row27099 : Covered 27099 27100 :=
  one (certified_pair (j:=27099) (d:=525) p11750993077 p11750994127 (by decide +kernel))
private theorem p4152601 : Nat.Prime 4152601 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 3), (5, 2), (769, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p769 .nil)))) (by decide +kernel)
private theorem p11751860831 : Nat.Prime 11751860831 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (283, 1), (4152601, 1)]) (.cons p2 (.cons p5 (.cons p283 (.cons p4152601 .nil)))) (by decide +kernel)
private theorem p11751860837 : Nat.Prime 11751860837 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (67, 2), (809, 2)]) (.cons p2 (.cons p67 (.cons p809 .nil))) (by decide +kernel)
private theorem row27100 : Covered 27100 27101 :=
  one (certified_pair (j:=27100) (d:=3) p11751860831 p11751860837 (by decide +kernel))
private theorem p8429 : Nat.Prime 8429 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (43, 1)]) (.cons p2 (.cons p7 (.cons p43 .nil))) (by decide +kernel)
private theorem p2444411 : Nat.Prime 2444411 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (29, 1), (8429, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p8429 .nil)))) (by decide +kernel)
private theorem p11752728089 : Nat.Prime 11752728089 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (601, 1), (2444411, 1)]) (.cons p2 (.cons p601 (.cons p2444411 .nil))) (by decide +kernel)
private theorem p32377 : Nat.Prime 32377 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (19, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p71 .nil)))) (by decide +kernel)
private theorem p129509 : Nat.Prime 129509 :=
  certified_prime (a:=2) (f:=[(2, 2), (32377, 1)]) (.cons p2 (.cons p32377 .nil)) (by decide +kernel)
private theorem p259019 : Nat.Prime 259019 :=
  certified_prime (a:=2) (f:=[(2, 1), (129509, 1)]) (.cons p2 (.cons p129509 .nil)) (by decide +kernel)
private theorem p11752728107 : Nat.Prime 11752728107 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 2), (463, 1), (259019, 1)]) (.cons p2 (.cons p7 (.cons p463 (.cons p259019 .nil)))) (by decide +kernel)
private theorem row27101 : Covered 27101 27102 :=
  one (certified_pair (j:=27101) (d:=9) p11752728089 p11752728107 (by decide +kernel))
private theorem p6708673 : Nat.Prime 6708673 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 2), (19, 1), (613, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p613 .nil)))) (by decide +kernel)
private theorem p11753595097 : Nat.Prime 11753595097 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (3, 1), (73, 1), (6708673, 1)]) (.cons p2 (.cons p3 (.cons p73 (.cons p6708673 .nil)))) (by decide +kernel)
private theorem p4111 : Nat.Prime 4111 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 1), (5, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p137 .nil)))) (by decide +kernel)
private theorem p391786523 : Nat.Prime 391786523 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (2803, 1), (4111, 1)]) (.cons p2 (.cons p17 (.cons p2803 (.cons p4111 .nil)))) (by decide +kernel)
private theorem p11753595691 : Nat.Prime 11753595691 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (391786523, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p391786523 .nil)))) (by decide +kernel)
private theorem row27102 : Covered 27102 27103 :=
  one (certified_pair (j:=27102) (d:=297) p11753595097 p11753595691 (by decide +kernel))
private theorem p11754462617 : Nat.Prime 11754462617 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (13, 1), (23, 1), (1021, 1), (4813, 1)]) (.cons p2 (.cons p13 (.cons p23 (.cons p1021 (.cons p4813 .nil))))) (by decide +kernel)
private theorem p14431 : Nat.Prime 14431 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p37 .nil))))) (by decide +kernel)
private theorem p1269929 : Nat.Prime 1269929 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (14431, 1)]) (.cons p2 (.cons p11 (.cons p14431 .nil))) (by decide +kernel)
private theorem p5877231413 : Nat.Prime 5877231413 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (13, 1), (89, 1), (1269929, 1)]) (.cons p2 (.cons p13 (.cons p89 (.cons p1269929 .nil)))) (by decide +kernel)
private theorem p11754462827 : Nat.Prime 11754462827 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5877231413, 1)]) (.cons p2 (.cons p5877231413 .nil)) (by decide +kernel)
private theorem row27103 : Covered 27103 27104 :=
  one (certified_pair (j:=27103) (d:=105) p11754462617 p11754462827 (by decide +kernel))
private theorem p2609 : Nat.Prime 2609 :=
  certified_prime (a:=3) (f:=[(2, 4), (163, 1)]) (.cons p2 (.cons p163 .nil)) (by decide +kernel)
private theorem p3313 : Nat.Prime 3313 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 2), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p1126421 : Nat.Prime 1126421 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (17, 1), (3313, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p3313 .nil)))) (by decide +kernel)
private theorem p11755329557 : Nat.Prime 11755329557 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (2609, 1), (1126421, 1)]) (.cons p2 (.cons p2609 (.cons p1126421 .nil))) (by decide +kernel)
private theorem p656429 : Nat.Prime 656429 :=
  certified_prime (a:=2) (f:=[(2, 2), (379, 1), (433, 1)]) (.cons p2 (.cons p379 (.cons p433 .nil))) (by decide +kernel)
private theorem p158855819 : Nat.Prime 158855819 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 2), (656429, 1)]) (.cons p2 (.cons p11 (.cons p656429 .nil))) (by decide +kernel)
private theorem p11755330607 : Nat.Prime 11755330607 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (37, 1), (158855819, 1)]) (.cons p2 (.cons p37 (.cons p158855819 .nil))) (by decide +kernel)
private theorem row27104 : Covered 27104 27105 :=
  one (certified_pair (j:=27104) (d:=525) p11755329557 p11755330607 (by decide +kernel))
private theorem p195936617 : Nat.Prime 195936617 :=
  certified_prime (a:=3) (f:=[(2, 3), (31, 1), (127, 1), (6221, 1)]) (.cons p2 (.cons p31 (.cons p127 (.cons p6221 .nil)))) (by decide +kernel)
private theorem p11756197021 : Nat.Prime 11756197021 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (195936617, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p195936617 .nil)))) (by decide +kernel)
private theorem p6597193 : Nat.Prime 6597193 :=
  certified_prime (a:=19) (f:=[(2, 3), (3, 1), (7, 1), (107, 1), (367, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p107 (.cons p367 .nil))))) (by decide +kernel)
private theorem p11756197927 : Nat.Prime 11756197927 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (3, 4), (11, 1), (6597193, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p6597193 .nil)))) (by decide +kernel)
private theorem row27105 : Covered 27105 27106 :=
  one (certified_pair (j:=27105) (d:=453) p11756197021 p11756197927 (by decide +kernel))
private theorem p9787 : Nat.Prime 9787 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (233, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p233 .nil)))) (by decide +kernel)
private theorem p11757064379 : Nat.Prime 11757064379 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (19, 1), (101, 1), (313, 1), (9787, 1)]) (.cons p2 (.cons p19 (.cons p101 (.cons p313 (.cons p9787 .nil))))) (by decide +kernel)
private theorem p49633 : Nat.Prime 49633 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (11, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p47 .nil)))) (by decide +kernel)
private theorem p31268791 : Nat.Prime 31268791 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (7, 1), (49633, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p49633 .nil))))) (by decide +kernel)
private theorem p11757065417 : Nat.Prime 11757065417 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (47, 1), (31268791, 1)]) (.cons p2 (.cons p47 (.cons p31268791 .nil))) (by decide +kernel)
private theorem row27106 : Covered 27106 27107 :=
  one (certified_pair (j:=27106) (d:=519) p11757064379 p11757065417 (by decide +kernel))
private theorem p22397 : Nat.Prime 22397 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (509, 1)]) (.cons p2 (.cons p11 (.cons p509 .nil))) (by decide +kernel)
private theorem p10937 : Nat.Prime 10937 :=
  certified_prime (a:=3) (f:=[(2, 3), (1367, 1)]) (.cons p2 (.cons p1367 .nil)) (by decide +kernel)
private theorem p262489 : Nat.Prime 262489 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (10937, 1)]) (.cons p2 (.cons p3 (.cons p10937 .nil))) (by decide +kernel)
private theorem p11757932267 : Nat.Prime 11757932267 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (22397, 1), (262489, 1)]) (.cons p2 (.cons p22397 (.cons p262489 .nil))) (by decide +kernel)
private theorem p9311 : Nat.Prime 9311 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 2), (19, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p19 .nil)))) (by decide +kernel)
private theorem p7169471 : Nat.Prime 7169471 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (7, 1), (11, 1), (9311, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p9311 .nil))))) (by decide +kernel)
private theorem p11757932441 : Nat.Prime 11757932441 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 3), (5, 1), (41, 1), (7169471, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p7169471 .nil)))) (by decide +kernel)
private theorem row27107 : Covered 27107 27108 :=
  one (certified_pair (j:=27107) (d:=87) p11757932267 p11757932441 (by decide +kernel))
private theorem p4889 : Nat.Prime 4889 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (47, 1)]) (.cons p2 (.cons p13 (.cons p47 .nil))) (by decide +kernel)
private theorem p5417 : Nat.Prime 5417 :=
  certified_prime (a:=3) (f:=[(2, 3), (677, 1)]) (.cons p2 (.cons p677 .nil)) (by decide +kernel)
private theorem p400859 : Nat.Prime 400859 :=
  certified_prime (a:=2) (f:=[(2, 1), (37, 1), (5417, 1)]) (.cons p2 (.cons p37 (.cons p5417 .nil))) (by decide +kernel)
private theorem p11758797907 : Nat.Prime 11758797907 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (4889, 1), (400859, 1)]) (.cons p2 (.cons p3 (.cons p4889 (.cons p400859 .nil)))) (by decide +kernel)
private theorem p644671 : Nat.Prime 644671 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 2), (5, 1), (13, 1), (19, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p19 (.cons p29 .nil)))))) (by decide +kernel)
private theorem p6446711 : Nat.Prime 6446711 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (644671, 1)]) (.cons p2 (.cons p5 (.cons p644671 .nil))) (by decide +kernel)
private theorem p12893423 : Nat.Prime 12893423 :=
  certified_prime (a:=5) (f:=[(2, 1), (6446711, 1)]) (.cons p2 (.cons p6446711 .nil)) (by decide +kernel)
private theorem p11758801777 : Nat.Prime 11758801777 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 4), (3, 1), (19, 1), (12893423, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p12893423 .nil)))) (by decide +kernel)
private theorem row27108 : Covered 27108 27109 :=
  one (certified_pair (j:=27108) (d:=1935) p11758797907 p11758801777 (by decide +kernel))
private theorem p12409 : Nat.Prime 12409 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (11, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p47 .nil)))) (by decide +kernel)
private theorem p2208803 : Nat.Prime 2208803 :=
  certified_prime (a:=2) (f:=[(2, 1), (89, 1), (12409, 1)]) (.cons p2 (.cons p89 (.cons p12409 .nil))) (by decide +kernel)
private theorem p11759667173 : Nat.Prime 11759667173 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (11, 3), (2208803, 1)]) (.cons p2 (.cons p11 (.cons p2208803 .nil))) (by decide +kernel)
private theorem p29881 : Nat.Prime 29881 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (5, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p83 .nil)))) (by decide +kernel)
private theorem p11759667551 : Nat.Prime 11759667551 :=
  certified_prime_with_fuel (fuel:=34) (a:=14) (f:=[(2, 1), (5, 2), (17, 1), (463, 1), (29881, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p463 (.cons p29881 .nil))))) (by decide +kernel)
private theorem row27109 : Covered 27109 27110 :=
  one (certified_pair (j:=27109) (d:=189) p11759667173 p11759667551 (by decide +kernel))
private theorem p11760534761 : Nat.Prime 11760534761 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 1), (13, 1), (89, 1), (163, 1), (1559, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p89 (.cons p163 (.cons p1559 .nil)))))) (by decide +kernel)
private theorem p13411 : Nat.Prime 13411 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (149, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p149 .nil)))) (by decide +kernel)
private theorem p31319 : Nat.Prime 31319 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (2237, 1)]) (.cons p2 (.cons p7 (.cons p2237 .nil))) (by decide +kernel)
private theorem p840038219 : Nat.Prime 840038219 :=
  certified_prime (a:=2) (f:=[(2, 1), (13411, 1), (31319, 1)]) (.cons p2 (.cons p13411 (.cons p31319 .nil))) (by decide +kernel)
private theorem p11760535067 : Nat.Prime 11760535067 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (840038219, 1)]) (.cons p2 (.cons p7 (.cons p840038219 .nil))) (by decide +kernel)
private theorem row27110 : Covered 27110 27111 :=
  one (certified_pair (j:=27110) (d:=153) p11760534761 p11760535067 (by decide +kernel))
private theorem p13399 : Nat.Prime 13399 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p29 .nil))))) (by decide +kernel)
private theorem p11761401019 : Nat.Prime 11761401019 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (13399, 1), (146297, 1)]) (.cons p2 (.cons p3 (.cons p13399 (.cons p146297 .nil)))) (by decide +kernel)
private theorem p22901 : Nat.Prime 22901 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (229, 1)]) (.cons p2 (.cons p5 (.cons p229 .nil))) (by decide +kernel)
private theorem p11761403977 : Nat.Prime 11761403977 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (3, 2), (7, 1), (1019, 1), (22901, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1019 (.cons p22901 .nil))))) (by decide +kernel)
private theorem row27111 : Covered 27111 27112 :=
  one (certified_pair (j:=27111) (d:=1479) p11761401019 p11761403977 (by decide +kernel))
private theorem p11762269439 : Nat.Prime 11762269439 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (37, 1), (229, 1), (541, 1), (1283, 1)]) (.cons p2 (.cons p37 (.cons p229 (.cons p541 (.cons p1283 .nil))))) (by decide +kernel)
private theorem p4297 : Nat.Prime 4297 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (179, 1)]) (.cons p2 (.cons p3 (.cons p179 .nil))) (by decide +kernel)
private theorem p17189 : Nat.Prime 17189 :=
  certified_prime (a:=2) (f:=[(2, 2), (4297, 1)]) (.cons p2 (.cons p4297 .nil)) (by decide +kernel)
private theorem p309403 : Nat.Prime 309403 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (17189, 1)]) (.cons p2 (.cons p3 (.cons p17189 .nil))) (by decide +kernel)
private theorem p1856419 : Nat.Prime 1856419 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (309403, 1)]) (.cons p2 (.cons p3 (.cons p309403 .nil))) (by decide +kernel)
private theorem p2940567697 : Nat.Prime 2940567697 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (11, 1), (1856419, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p1856419 .nil)))) (by decide +kernel)
private theorem p11762270789 : Nat.Prime 11762270789 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (2940567697, 1)]) (.cons p2 (.cons p2940567697 .nil)) (by decide +kernel)
private theorem row27112 : Covered 27112 27113 :=
  one (certified_pair (j:=27112) (d:=675) p11762269439 p11762270789 (by decide +kernel))
private theorem p25819 : Nat.Prime 25819 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (331, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p331 .nil)))) (by decide +kernel)
private theorem p8778461 : Nat.Prime 8778461 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (17, 1), (25819, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p25819 .nil)))) (by decide +kernel)
private theorem p11763137741 : Nat.Prime 11763137741 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (67, 1), (8778461, 1)]) (.cons p2 (.cons p5 (.cons p67 (.cons p8778461 .nil)))) (by decide +kernel)
private theorem p13099 : Nat.Prime 13099 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (37, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p59 .nil)))) (by decide +kernel)
private theorem p40819 : Nat.Prime 40819 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (6803, 1)]) (.cons p2 (.cons p3 (.cons p6803 .nil))) (by decide +kernel)
private theorem p11763137783 : Nat.Prime 11763137783 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (11, 1), (13099, 1), (40819, 1)]) (.cons p2 (.cons p11 (.cons p13099 (.cons p40819 .nil)))) (by decide +kernel)
private theorem row27113 : Covered 27113 27114 :=
  one (certified_pair (j:=27113) (d:=21) p11763137741 p11763137783 (by decide +kernel))
private theorem p172427 : Nat.Prime 172427 :=
  certified_prime (a:=2) (f:=[(2, 1), (73, 1), (1181, 1)]) (.cons p2 (.cons p73 (.cons p1181 .nil))) (by decide +kernel)
private theorem p11764004503 : Nat.Prime 11764004503 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (83, 1), (137, 1), (172427, 1)]) (.cons p2 (.cons p3 (.cons p83 (.cons p137 (.cons p172427 .nil))))) (by decide +kernel)
private theorem p8669 : Nat.Prime 8669 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (197, 1)]) (.cons p2 (.cons p11 (.cons p197 .nil))) (by decide +kernel)
private theorem p11764006381 : Nat.Prime 11764006381 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 3), (5, 1), (7, 1), (359, 1), (8669, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p359 (.cons p8669 .nil)))))) (by decide +kernel)
private theorem row27114 : Covered 27114 27115 :=
  one (certified_pair (j:=27114) (d:=939) p11764004503 p11764006381 (by decide +kernel))
private theorem p8753 : Nat.Prime 8753 :=
  certified_prime (a:=3) (f:=[(2, 4), (547, 1)]) (.cons p2 (.cons p547 .nil)) (by decide +kernel)
private theorem p16385617 : Nat.Prime 16385617 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (13, 1), (8753, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p8753 .nil)))) (by decide +kernel)
private theorem p11764873007 : Nat.Prime 11764873007 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (359, 1), (16385617, 1)]) (.cons p2 (.cons p359 (.cons p16385617 .nil))) (by decide +kernel)
private theorem p11764873301 : Nat.Prime 11764873301 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 2), (5, 2), (181, 1), (509, 1), (1277, 1)]) (.cons p2 (.cons p5 (.cons p181 (.cons p509 (.cons p1277 .nil))))) (by decide +kernel)
private theorem row27115 : Covered 27115 27116 :=
  one (certified_pair (j:=27115) (d:=147) p11764873007 p11764873301 (by decide +kernel))
private theorem p90289 : Nat.Prime 90289 :=
  certified_prime (a:=23) (f:=[(2, 4), (3, 3), (11, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p19 .nil)))) (by decide +kernel)
private theorem p11765740169 : Nat.Prime 11765740169 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (7, 1), (13, 1), (179, 1), (90289, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p179 (.cons p90289 .nil))))) (by decide +kernel)
private theorem p12413 : Nat.Prime 12413 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (107, 1)]) (.cons p2 (.cons p29 (.cons p107 .nil))) (by decide +kernel)
private theorem p2308819 : Nat.Prime 2308819 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (31, 1), (12413, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p12413 .nil)))) (by decide +kernel)
private theorem p5882870813 : Nat.Prime 5882870813 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (7, 2), (13, 1), (2308819, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p2308819 .nil)))) (by decide +kernel)
private theorem p11765741627 : Nat.Prime 11765741627 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5882870813, 1)]) (.cons p2 (.cons p5882870813 .nil)) (by decide +kernel)
private theorem row27116 : Covered 27116 27117 :=
  one (certified_pair (j:=27116) (d:=729) p11765740169 p11765741627 (by decide +kernel))
private theorem p3433 : Nat.Prime 3433 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p15688811 : Nat.Prime 15688811 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (457, 1), (3433, 1)]) (.cons p2 (.cons p5 (.cons p457 (.cons p3433 .nil)))) (by decide +kernel)
private theorem p11766608251 : Nat.Prime 11766608251 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (5, 3), (15688811, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p15688811 .nil)))) (by decide +kernel)
private theorem p7457 : Nat.Prime 7457 :=
  certified_prime (a:=3) (f:=[(2, 5), (233, 1)]) (.cons p2 (.cons p233 .nil)) (by decide +kernel)
private theorem p11766609097 : Nat.Prime 11766609097 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 3), (3, 1), (11, 1), (43, 1), (139, 1), (7457, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p43 (.cons p139 (.cons p7457 .nil)))))) (by decide +kernel)
private theorem row27117 : Covered 27117 27118 :=
  one (certified_pair (j:=27117) (d:=423) p11766608251 p11766609097 (by decide +kernel))
private theorem p3617 : Nat.Prime 3617 :=
  certified_prime (a:=3) (f:=[(2, 5), (113, 1)]) (.cons p2 (.cons p113 .nil)) (by decide +kernel)
private theorem p1176747547 : Nat.Prime 1176747547 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (43, 1), (97, 1), (3617, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p43 (.cons p97 (.cons p3617 .nil)))))) (by decide +kernel)
private theorem p11767475471 : Nat.Prime 11767475471 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (5, 1), (1176747547, 1)]) (.cons p2 (.cons p5 (.cons p1176747547 .nil))) (by decide +kernel)
private theorem p3412841 : Nat.Prime 3412841 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (41, 1), (2081, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p2081 .nil)))) (by decide +kernel)
private theorem p6825683 : Nat.Prime 6825683 :=
  certified_prime (a:=2) (f:=[(2, 1), (3412841, 1)]) (.cons p2 (.cons p3412841 .nil)) (by decide +kernel)
private theorem p11767477493 : Nat.Prime 11767477493 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (431, 1), (6825683, 1)]) (.cons p2 (.cons p431 (.cons p6825683 .nil))) (by decide +kernel)
private theorem row27118 : Covered 27118 27119 :=
  one (certified_pair (j:=27118) (d:=1011) p11767475471 p11767477493 (by decide +kernel))
private theorem p46381 : Nat.Prime 46381 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (5, 1), (773, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p773 .nil)))) (by decide +kernel)
private theorem p11768343893 : Nat.Prime 11768343893 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (229, 1), (277, 1), (46381, 1)]) (.cons p2 (.cons p229 (.cons p277 (.cons p46381 .nil)))) (by decide +kernel)
private theorem p713233 : Nat.Prime 713233 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 3), (13, 1), (127, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p127 .nil)))) (by decide +kernel)
private theorem p47073379 : Nat.Prime 47073379 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (713233, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p713233 .nil)))) (by decide +kernel)
private theorem p11768344751 : Nat.Prime 11768344751 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 3), (47073379, 1)]) (.cons p2 (.cons p5 (.cons p47073379 .nil))) (by decide +kernel)
private theorem row27119 : Covered 27119 27120 :=
  one (certified_pair (j:=27119) (d:=429) p11768343893 p11768344751 (by decide +kernel))
private theorem p21794837 : Nat.Prime 21794837 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (59, 1), (79, 1), (167, 1)]) (.cons p2 (.cons p7 (.cons p59 (.cons p79 (.cons p167 .nil))))) (by decide +kernel)
private theorem p11769211981 : Nat.Prime 11769211981 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 2), (3, 3), (5, 1), (21794837, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p21794837 .nil)))) (by decide +kernel)
private theorem p3583 : Nat.Prime 3583 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (199, 1)]) (.cons p2 (.cons p3 (.cons p199 .nil))) (by decide +kernel)
private theorem p5388833 : Nat.Prime 5388833 :=
  certified_prime (a:=3) (f:=[(2, 5), (47, 1), (3583, 1)]) (.cons p2 (.cons p47 (.cons p3583 .nil))) (by decide +kernel)
private theorem p10777667 : Nat.Prime 10777667 :=
  certified_prime (a:=2) (f:=[(2, 1), (5388833, 1)]) (.cons p2 (.cons p5388833 .nil)) (by decide +kernel)
private theorem p280219343 : Nat.Prime 280219343 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (10777667, 1)]) (.cons p2 (.cons p13 (.cons p10777667 .nil))) (by decide +kernel)
private theorem p11769212407 : Nat.Prime 11769212407 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (280219343, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p280219343 .nil)))) (by decide +kernel)
private theorem row27120 : Covered 27120 27121 :=
  one (certified_pair (j:=27120) (d:=213) p11769211981 p11769212407 (by decide +kernel))
private theorem p26107 : Nat.Prime 26107 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (19, 1), (229, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p229 .nil)))) (by decide +kernel)
private theorem p226347691 : Nat.Prime 226347691 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (17, 2), (26107, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p26107 .nil))))) (by decide +kernel)
private theorem p11770079933 : Nat.Prime 11770079933 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (13, 1), (226347691, 1)]) (.cons p2 (.cons p13 (.cons p226347691 .nil))) (by decide +kernel)
private theorem p13297 : Nat.Prime 13297 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (277, 1)]) (.cons p2 (.cons p3 (.cons p277 .nil))) (by decide +kernel)
private theorem p8616457 : Nat.Prime 8616457 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 4), (13297, 1)]) (.cons p2 (.cons p3 (.cons p13297 .nil))) (by decide +kernel)
private theorem p11770080263 : Nat.Prime 11770080263 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (683, 1), (8616457, 1)]) (.cons p2 (.cons p683 (.cons p8616457 .nil))) (by decide +kernel)
private theorem row27121 : Covered 27121 27122 :=
  one (certified_pair (j:=27121) (d:=165) p11770079933 p11770080263 (by decide +kernel))
private theorem p11519 : Nat.Prime 11519 :=
  certified_prime (a:=7) (f:=[(2, 1), (13, 1), (443, 1)]) (.cons p2 (.cons p13 (.cons p443 .nil))) (by decide +kernel)
private theorem p23039 : Nat.Prime 23039 :=
  certified_prime (a:=7) (f:=[(2, 1), (11519, 1)]) (.cons p2 (.cons p11519 .nil)) (by decide +kernel)
private theorem p255457 : Nat.Prime 255457 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 2), (887, 1)]) (.cons p2 (.cons p3 (.cons p887 .nil))) (by decide +kernel)
private theorem p11770947647 : Nat.Prime 11770947647 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (23039, 1), (255457, 1)]) (.cons p2 (.cons p23039 (.cons p255457 .nil))) (by decide +kernel)
private theorem p7643473 : Nat.Prime 7643473 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (17, 2), (19, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p19 (.cons p29 .nil))))) (by decide +kernel)
private theorem p11770948421 : Nat.Prime 11770948421 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (11, 1), (7643473, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p7643473 .nil))))) (by decide +kernel)
private theorem row27122 : Covered 27122 27123 :=
  one (certified_pair (j:=27122) (d:=387) p11770947647 p11770948421 (by decide +kernel))
private theorem p697217 : Nat.Prime 697217 :=
  certified_prime (a:=3) (f:=[(2, 7), (13, 1), (419, 1)]) (.cons p2 (.cons p13 (.cons p419 .nil))) (by decide +kernel)
private theorem p4183303 : Nat.Prime 4183303 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (697217, 1)]) (.cons p2 (.cons p3 (.cons p697217 .nil))) (by decide +kernel)
private theorem p11771814643 : Nat.Prime 11771814643 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (67, 1), (4183303, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p67 (.cons p4183303 .nil))))) (by decide +kernel)
private theorem p33119 : Nat.Prime 33119 :=
  certified_prime (a:=7) (f:=[(2, 1), (29, 1), (571, 1)]) (.cons p2 (.cons p29 (.cons p571 .nil))) (by decide +kernel)
private theorem p11771817361 : Nat.Prime 11771817361 :=
  certified_prime_with_fuel (fuel:=34) (a:=14) (f:=[(2, 4), (3, 1), (5, 1), (1481, 1), (33119, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1481 (.cons p33119 .nil))))) (by decide +kernel)
private theorem row27123 : Covered 27123 27124 :=
  one (certified_pair (j:=27123) (d:=1359) p11771814643 p11771817361 (by decide +kernel))
private theorem p14621 : Nat.Prime 14621 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (17, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p43 .nil)))) (by decide +kernel)
private theorem p11772682991 : Nat.Prime 11772682991 :=
  certified_prime_with_fuel (fuel:=34) (a:=17) (f:=[(2, 1), (5, 1), (73, 1), (1103, 1), (14621, 1)]) (.cons p2 (.cons p5 (.cons p73 (.cons p1103 (.cons p14621 .nil))))) (by decide +kernel)
private theorem p9629 : Nat.Prime 9629 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (83, 1)]) (.cons p2 (.cons p29 (.cons p83 .nil))) (by decide +kernel)
private theorem p11772685013 : Nat.Prime 11772685013 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (11, 1), (37, 1), (751, 1), (9629, 1)]) (.cons p2 (.cons p11 (.cons p37 (.cons p751 (.cons p9629 .nil))))) (by decide +kernel)
private theorem row27124 : Covered 27124 27125 :=
  one (certified_pair (j:=27124) (d:=1011) p11772682991 p11772685013 (by decide +kernel))
private theorem p11320723 : Nat.Prime 11320723 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 4), (7, 1), (67, 1), (149, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p67 (.cons p149 .nil))))) (by decide +kernel)
private theorem p452828921 : Nat.Prime 452828921 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (11320723, 1)]) (.cons p2 (.cons p5 (.cons p11320723 .nil))) (by decide +kernel)
private theorem p11773551947 : Nat.Prime 11773551947 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (13, 1), (452828921, 1)]) (.cons p2 (.cons p13 (.cons p452828921 .nil))) (by decide +kernel)
private theorem p11773552121 : Nat.Prime 11773552121 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 3), (5, 1), (11, 1), (1789, 1), (14957, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p1789 (.cons p14957 .nil))))) (by decide +kernel)
private theorem row27125 : Covered 27125 27126 :=
  one (certified_pair (j:=27125) (d:=87) p11773551947 p11773552121 (by decide +kernel))
private theorem p131203 : Nat.Prime 131203 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (37, 1), (197, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p197 .nil)))) (by decide +kernel)
private theorem p11774419627 : Nat.Prime 11774419627 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (14957, 1), (131203, 1)]) (.cons p2 (.cons p3 (.cons p14957 (.cons p131203 .nil)))) (by decide +kernel)
private theorem p10391 : Nat.Prime 10391 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 1), (1039, 1)]) (.cons p2 (.cons p5 (.cons p1039 .nil))) (by decide +kernel)
private theorem p2680879 : Nat.Prime 2680879 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (43, 1), (10391, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p10391 .nil)))) (by decide +kernel)
private theorem p11774420569 : Nat.Prime 11774420569 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 3), (3, 2), (61, 1), (2680879, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p2680879 .nil)))) (by decide +kernel)
private theorem row27126 : Covered 27126 27127 :=
  one (certified_pair (j:=27126) (d:=471) p11774419627 p11774420569 (by decide +kernel))
private theorem p21673 : Nat.Prime 21673 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 2), (7, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p43 .nil)))) (by decide +kernel)
private theorem p135829 : Nat.Prime 135829 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (7, 3), (11, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p11775287669 : Nat.Prime 11775287669 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (21673, 1), (135829, 1)]) (.cons p2 (.cons p21673 (.cons p135829 .nil))) (by decide +kernel)
private theorem p379163 : Nat.Prime 379163 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (53, 1), (73, 1)]) (.cons p2 (.cons p7 (.cons p53 (.cons p73 .nil)))) (by decide +kernel)
private theorem p4549957 : Nat.Prime 4549957 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (379163, 1)]) (.cons p2 (.cons p3 (.cons p379163 .nil))) (by decide +kernel)
private theorem p5887644359 : Nat.Prime 5887644359 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (647, 1), (4549957, 1)]) (.cons p2 (.cons p647 (.cons p4549957 .nil))) (by decide +kernel)
private theorem p11775288719 : Nat.Prime 11775288719 :=
  certified_prime_with_fuel (fuel:=34) (a:=17) (f:=[(2, 1), (5887644359, 1)]) (.cons p2 (.cons p5887644359 .nil)) (by decide +kernel)
private theorem row27127 : Covered 27127 27128 :=
  one (certified_pair (j:=27127) (d:=525) p11775287669 p11775288719 (by decide +kernel))
private theorem p115001 : Nat.Prime 115001 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 4), (23, 1)]) (.cons p2 (.cons p5 (.cons p23 .nil))) (by decide +kernel)
private theorem p230003 : Nat.Prime 230003 :=
  certified_prime (a:=2) (f:=[(2, 1), (115001, 1)]) (.cons p2 (.cons p115001 .nil)) (by decide +kernel)
private theorem p4600061 : Nat.Prime 4600061 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (230003, 1)]) (.cons p2 (.cons p5 (.cons p230003 .nil))) (by decide +kernel)
private theorem p147201953 : Nat.Prime 147201953 :=
  certified_prime (a:=3) (f:=[(2, 5), (4600061, 1)]) (.cons p2 (.cons p4600061 .nil)) (by decide +kernel)
private theorem p2944039061 : Nat.Prime 2944039061 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (147201953, 1)]) (.cons p2 (.cons p5 (.cons p147201953 .nil))) (by decide +kernel)
private theorem p5888078123 : Nat.Prime 5888078123 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (2944039061, 1)]) (.cons p2 (.cons p2944039061 .nil)) (by decide +kernel)
private theorem p11776156247 : Nat.Prime 11776156247 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (5888078123, 1)]) (.cons p2 (.cons p5888078123 .nil)) (by decide +kernel)
private theorem p13669 : Nat.Prime 13669 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (17, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p67 .nil)))) (by decide +kernel)
private theorem p300719 : Nat.Prime 300719 :=
  certified_prime (a:=19) (f:=[(2, 1), (11, 1), (13669, 1)]) (.cons p2 (.cons p11 (.cons p13669 .nil))) (by decide +kernel)
private theorem p33079091 : Nat.Prime 33079091 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (300719, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p300719 .nil)))) (by decide +kernel)
private theorem p11776156397 : Nat.Prime 11776156397 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (89, 1), (33079091, 1)]) (.cons p2 (.cons p89 (.cons p33079091 .nil))) (by decide +kernel)
private theorem row27128 : Covered 27128 27129 :=
  one (certified_pair (j:=27128) (d:=75) p11776156247 p11776156397 (by decide +kernel))
private theorem p161977 : Nat.Prime 161977 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (17, 1), (397, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p397 .nil)))) (by decide +kernel)
private theorem p1962837287 : Nat.Prime 1962837287 :=
  certified_prime (a:=5) (f:=[(2, 1), (73, 1), (83, 1), (161977, 1)]) (.cons p2 (.cons p73 (.cons p83 (.cons p161977 .nil)))) (by decide +kernel)
private theorem p11777023723 : Nat.Prime 11777023723 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (1962837287, 1)]) (.cons p2 (.cons p3 (.cons p1962837287 .nil))) (by decide +kernel)
private theorem p351763 : Nat.Prime 351763 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (23, 1), (2549, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p2549 .nil)))) (by decide +kernel)
private theorem p11777025241 : Nat.Prime 11777025241 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 3), (3, 3), (5, 1), (31, 1), (351763, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 (.cons p351763 .nil))))) (by decide +kernel)
private theorem row27129 : Covered 27129 27130 :=
  one (certified_pair (j:=27129) (d:=759) p11777023723 p11777025241 (by decide +kernel))
private theorem p215239 : Nat.Prime 215239 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (29, 1), (1237, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p1237 .nil)))) (by decide +kernel)
private theorem p860957 : Nat.Prime 860957 :=
  certified_prime (a:=2) (f:=[(2, 2), (215239, 1)]) (.cons p2 (.cons p215239 .nil)) (by decide +kernel)
private theorem p15497227 : Nat.Prime 15497227 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (860957, 1)]) (.cons p2 (.cons p3 (.cons p860957 .nil))) (by decide +kernel)
private theorem p11777892521 : Nat.Prime 11777892521 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 1), (19, 1), (15497227, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p15497227 .nil)))) (by decide +kernel)
private theorem p3541 : Nat.Prime 3541 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (5, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p59 .nil)))) (by decide +kernel)
private theorem p4270447 : Nat.Prime 4270447 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (67, 1), (3541, 1)]) (.cons p2 (.cons p3 (.cons p67 (.cons p3541 .nil)))) (by decide +kernel)
private theorem p11777892827 : Nat.Prime 11777892827 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (197, 1), (4270447, 1)]) (.cons p2 (.cons p7 (.cons p197 (.cons p4270447 .nil)))) (by decide +kernel)
private theorem row27130 : Covered 27130 27131 :=
  one (certified_pair (j:=27130) (d:=153) p11777892521 p11777892827 (by decide +kernel))
private theorem p10301 : Nat.Prime 10301 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (103, 1)]) (.cons p2 (.cons p5 (.cons p103 .nil))) (by decide +kernel)
private theorem p30091 : Nat.Prime 30091 :=
  certified_prime (a:=21) (f:=[(2, 1), (3, 1), (5, 1), (17, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p59 .nil))))) (by decide +kernel)
private theorem p11778760859 : Nat.Prime 11778760859 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (19, 1), (10301, 1), (30091, 1)]) (.cons p2 (.cons p19 (.cons p10301 (.cons p30091 .nil)))) (by decide +kernel)
private theorem p2467 : Nat.Prime 2467 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (137, 1)]) (.cons p2 (.cons p3 (.cons p137 .nil))) (by decide +kernel)
private theorem p3391 : Nat.Prime 3391 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p113 .nil)))) (by decide +kernel)
private theorem p33462389 : Nat.Prime 33462389 :=
  certified_prime (a:=2) (f:=[(2, 2), (2467, 1), (3391, 1)]) (.cons p2 (.cons p2467 (.cons p3391 .nil))) (by decide +kernel)
private theorem p1472345117 : Nat.Prime 1472345117 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (33462389, 1)]) (.cons p2 (.cons p11 (.cons p33462389 .nil))) (by decide +kernel)
private theorem p11778760937 : Nat.Prime 11778760937 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (1472345117, 1)]) (.cons p2 (.cons p1472345117 .nil)) (by decide +kernel)
private theorem row27131 : Covered 27131 27132 :=
  one (certified_pair (j:=27131) (d:=39) p11778760859 p11778760937 (by decide +kernel))
private theorem p38977 : Nat.Prime 38977 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1), (7, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 .nil)))) (by decide +kernel)
private theorem p1963271491 : Nat.Prime 1963271491 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (5, 1), (23, 1), (73, 1), (38977, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p73 (.cons p38977 .nil)))))) (by decide +kernel)
private theorem p11779628947 : Nat.Prime 11779628947 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (1963271491, 1)]) (.cons p2 (.cons p3 (.cons p1963271491 .nil))) (by decide +kernel)
private theorem p11779629361 : Nat.Prime 11779629361 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 4), (3, 1), (5, 1), (4603, 1), (10663, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p4603 (.cons p10663 .nil))))) (by decide +kernel)
private theorem row27132 : Covered 27132 27133 :=
  one (certified_pair (j:=27132) (d:=207) p11779628947 p11779629361 (by decide +kernel))
private theorem p1933 : Nat.Prime 1933 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 .nil)))) (by decide +kernel)
private theorem p23197 : Nat.Prime 23197 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1933, 1)]) (.cons p2 (.cons p3 (.cons p1933 .nil))) (by decide +kernel)
private theorem p92789 : Nat.Prime 92789 :=
  certified_prime (a:=2) (f:=[(2, 2), (23197, 1)]) (.cons p2 (.cons p23197 .nil)) (by decide +kernel)
private theorem p2226937 : Nat.Prime 2226937 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (92789, 1)]) (.cons p2 (.cons p3 (.cons p92789 .nil))) (by decide +kernel)
private theorem p11780496731 : Nat.Prime 11780496731 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (23, 2), (2226937, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p2226937 .nil)))) (by decide +kernel)
private theorem p2719 : Nat.Prime 2719 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (151, 1)]) (.cons p2 (.cons p3 (.cons p151 .nil))) (by decide +kernel)
private theorem p353471 : Nat.Prime 353471 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (13, 1), (2719, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p2719 .nil)))) (by decide +kernel)
private theorem p706943 : Nat.Prime 706943 :=
  certified_prime (a:=5) (f:=[(2, 1), (353471, 1)]) (.cons p2 (.cons p353471 .nil)) (by decide +kernel)
private theorem p11780498153 : Nat.Prime 11780498153 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (2083, 1), (706943, 1)]) (.cons p2 (.cons p2083 (.cons p706943 .nil))) (by decide +kernel)
private theorem row27133 : Covered 27133 27134 :=
  one (certified_pair (j:=27133) (d:=711) p11780496731 p11780498153 (by decide +kernel))
private theorem p11781365231 : Nat.Prime 11781365231 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (5, 1), (53, 1), (317, 1), (70123, 1)]) (.cons p2 (.cons p5 (.cons p53 (.cons p317 (.cons p70123 .nil))))) (by decide +kernel)
private theorem p42071 : Nat.Prime 42071 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (601, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p601 .nil)))) (by decide +kernel)
private theorem p84143 : Nat.Prime 84143 :=
  certified_prime (a:=5) (f:=[(2, 1), (42071, 1)]) (.cons p2 (.cons p42071 .nil)) (by decide +kernel)
private theorem p2945341573 : Nat.Prime 2945341573 :=
  certified_prime (a:=13) (f:=[(2, 2), (3, 1), (2917, 1), (84143, 1)]) (.cons p2 (.cons p3 (.cons p2917 (.cons p84143 .nil)))) (by decide +kernel)
private theorem p11781366293 : Nat.Prime 11781366293 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (2945341573, 1)]) (.cons p2 (.cons p2945341573 .nil)) (by decide +kernel)
private theorem row27134 : Covered 27134 27135 :=
  one (certified_pair (j:=27134) (d:=531) p11781365231 p11781366293 (by decide +kernel))
private theorem p90803 : Nat.Prime 90803 :=
  certified_prime (a:=2) (f:=[(2, 1), (83, 1), (547, 1)]) (.cons p2 (.cons p83 (.cons p547 .nil))) (by decide +kernel)
private theorem p11782234069 : Nat.Prime 11782234069 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (983, 1), (90803, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p983 (.cons p90803 .nil))))) (by decide +kernel)
private theorem p11782234159 : Nat.Prime 11782234159 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (3, 1), (457, 1), (1097, 1), (3917, 1)]) (.cons p2 (.cons p3 (.cons p457 (.cons p1097 (.cons p3917 .nil))))) (by decide +kernel)
private theorem row27135 : Covered 27135 27136 :=
  one (certified_pair (j:=27135) (d:=45) p11782234069 p11782234159 (by decide +kernel))

theorem block26624 : Covered 26624 27136 :=
  (join (join (join (join (join (join (join (join (join row26624 row26625) (join row26626 row26627)) (join (join row26628 row26629) (join row26630 row26631))) (join (join (join row26632 row26633) (join row26634 row26635)) (join (join row26636 row26637) (join row26638 row26639)))) (join (join (join (join row26640 row26641) (join row26642 row26643)) (join (join row26644 row26645) (join row26646 row26647))) (join (join (join row26648 row26649) (join row26650 row26651)) (join (join row26652 row26653) (join row26654 row26655))))) (join (join (join (join (join row26656 row26657) (join row26658 row26659)) (join (join row26660 row26661) (join row26662 row26663))) (join (join (join row26664 row26665) (join row26666 row26667)) (join (join row26668 row26669) (join row26670 row26671)))) (join (join (join (join row26672 row26673) (join row26674 row26675)) (join (join row26676 row26677) (join row26678 row26679))) (join (join (join row26680 row26681) (join row26682 row26683)) (join (join row26684 row26685) (join row26686 row26687)))))) (join (join (join (join (join (join row26688 row26689) (join row26690 row26691)) (join (join row26692 row26693) (join row26694 row26695))) (join (join (join row26696 row26697) (join row26698 row26699)) (join (join row26700 row26701) (join row26702 row26703)))) (join (join (join (join row26704 row26705) (join row26706 row26707)) (join (join row26708 row26709) (join row26710 row26711))) (join (join (join row26712 row26713) (join row26714 row26715)) (join (join row26716 row26717) (join row26718 row26719))))) (join (join (join (join (join row26720 row26721) (join row26722 row26723)) (join (join row26724 row26725) (join row26726 row26727))) (join (join (join row26728 row26729) (join row26730 row26731)) (join (join row26732 row26733) (join row26734 row26735)))) (join (join (join (join row26736 row26737) (join row26738 row26739)) (join (join row26740 row26741) (join row26742 row26743))) (join (join (join row26744 row26745) (join row26746 row26747)) (join (join row26748 row26749) (join row26750 row26751))))))) (join (join (join (join (join (join (join row26752 row26753) (join row26754 row26755)) (join (join row26756 row26757) (join row26758 row26759))) (join (join (join row26760 row26761) (join row26762 row26763)) (join (join row26764 row26765) (join row26766 row26767)))) (join (join (join (join row26768 row26769) (join row26770 row26771)) (join (join row26772 row26773) (join row26774 row26775))) (join (join (join row26776 row26777) (join row26778 row26779)) (join (join row26780 row26781) (join row26782 row26783))))) (join (join (join (join (join row26784 row26785) (join row26786 row26787)) (join (join row26788 row26789) (join row26790 row26791))) (join (join (join row26792 row26793) (join row26794 row26795)) (join (join row26796 row26797) (join row26798 row26799)))) (join (join (join (join row26800 row26801) (join row26802 row26803)) (join (join row26804 row26805) (join row26806 row26807))) (join (join (join row26808 row26809) (join row26810 row26811)) (join (join row26812 row26813) (join row26814 row26815)))))) (join (join (join (join (join (join row26816 row26817) (join row26818 row26819)) (join (join row26820 row26821) (join row26822 row26823))) (join (join (join row26824 row26825) (join row26826 row26827)) (join (join row26828 row26829) (join row26830 row26831)))) (join (join (join (join row26832 row26833) (join row26834 row26835)) (join (join row26836 row26837) (join row26838 row26839))) (join (join (join row26840 row26841) (join row26842 row26843)) (join (join row26844 row26845) (join row26846 row26847))))) (join (join (join (join (join row26848 row26849) (join row26850 row26851)) (join (join row26852 row26853) (join row26854 row26855))) (join (join (join row26856 row26857) (join row26858 row26859)) (join (join row26860 row26861) (join row26862 row26863)))) (join (join (join (join row26864 row26865) (join row26866 row26867)) (join (join row26868 row26869) (join row26870 row26871))) (join (join (join row26872 row26873) (join row26874 row26875)) (join (join row26876 row26877) (join row26878 row26879)))))))) (join (join (join (join (join (join (join (join row26880 row26881) (join row26882 row26883)) (join (join row26884 row26885) (join row26886 row26887))) (join (join (join row26888 row26889) (join row26890 row26891)) (join (join row26892 row26893) (join row26894 row26895)))) (join (join (join (join row26896 row26897) (join row26898 row26899)) (join (join row26900 row26901) (join row26902 row26903))) (join (join (join row26904 row26905) (join row26906 row26907)) (join (join row26908 row26909) (join row26910 row26911))))) (join (join (join (join (join row26912 row26913) (join row26914 row26915)) (join (join row26916 row26917) (join row26918 row26919))) (join (join (join row26920 row26921) (join row26922 row26923)) (join (join row26924 row26925) (join row26926 row26927)))) (join (join (join (join row26928 row26929) (join row26930 row26931)) (join (join row26932 row26933) (join row26934 row26935))) (join (join (join row26936 row26937) (join row26938 row26939)) (join (join row26940 row26941) (join row26942 row26943)))))) (join (join (join (join (join (join row26944 row26945) (join row26946 row26947)) (join (join row26948 row26949) (join row26950 row26951))) (join (join (join row26952 row26953) (join row26954 row26955)) (join (join row26956 row26957) (join row26958 row26959)))) (join (join (join (join row26960 row26961) (join row26962 row26963)) (join (join row26964 row26965) (join row26966 row26967))) (join (join (join row26968 row26969) (join row26970 row26971)) (join (join row26972 row26973) (join row26974 row26975))))) (join (join (join (join (join row26976 row26977) (join row26978 row26979)) (join (join row26980 row26981) (join row26982 row26983))) (join (join (join row26984 row26985) (join row26986 row26987)) (join (join row26988 row26989) (join row26990 row26991)))) (join (join (join (join row26992 row26993) (join row26994 row26995)) (join (join row26996 row26997) (join row26998 row26999))) (join (join (join row27000 row27001) (join row27002 row27003)) (join (join row27004 row27005) (join row27006 row27007))))))) (join (join (join (join (join (join (join row27008 row27009) (join row27010 row27011)) (join (join row27012 row27013) (join row27014 row27015))) (join (join (join row27016 row27017) (join row27018 row27019)) (join (join row27020 row27021) (join row27022 row27023)))) (join (join (join (join row27024 row27025) (join row27026 row27027)) (join (join row27028 row27029) (join row27030 row27031))) (join (join (join row27032 row27033) (join row27034 row27035)) (join (join row27036 row27037) (join row27038 row27039))))) (join (join (join (join (join row27040 row27041) (join row27042 row27043)) (join (join row27044 row27045) (join row27046 row27047))) (join (join (join row27048 row27049) (join row27050 row27051)) (join (join row27052 row27053) (join row27054 row27055)))) (join (join (join (join row27056 row27057) (join row27058 row27059)) (join (join row27060 row27061) (join row27062 row27063))) (join (join (join row27064 row27065) (join row27066 row27067)) (join (join row27068 row27069) (join row27070 row27071)))))) (join (join (join (join (join (join row27072 row27073) (join row27074 row27075)) (join (join row27076 row27077) (join row27078 row27079))) (join (join (join row27080 row27081) (join row27082 row27083)) (join (join row27084 row27085) (join row27086 row27087)))) (join (join (join (join row27088 row27089) (join row27090 row27091)) (join (join row27092 row27093) (join row27094 row27095))) (join (join (join row27096 row27097) (join row27098 row27099)) (join (join row27100 row27101) (join row27102 row27103))))) (join (join (join (join (join row27104 row27105) (join row27106 row27107)) (join (join row27108 row27109) (join row27110 row27111))) (join (join (join row27112 row27113) (join row27114 row27115)) (join (join row27116 row27117) (join row27118 row27119)))) (join (join (join (join row27120 row27121) (join row27122 row27123)) (join (join row27124 row27125) (join row27126 row27127))) (join (join (join row27128 row27129) (join row27130 row27131)) (join (join row27132 row27133) (join row27134 row27135)))))))))

end Erdos470PrimePairs.Finite
