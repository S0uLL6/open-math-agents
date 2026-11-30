module
public import PairLucas

public section
namespace Erdos470PrimePairs.Finite

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

private theorem p2 : Nat.Prime 2 := by norm_num
private theorem p3 : Nat.Prime 3 := by norm_num
private theorem p61 : Nat.Prime 61 := by norm_num
private theorem p367 : Nat.Prime 367 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p61 .nil))) (by decide +kernel)
private theorem p5 : Nat.Prime 5 := by norm_num
private theorem p11 : Nat.Prime 11 := by norm_num
private theorem p661 : Nat.Prime 661 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p97 : Nat.Prime 97 := by norm_num
private theorem p53 : Nat.Prime 53 := by norm_num
private theorem p107 : Nat.Prime 107 :=
  certified_prime (a:=2) (f:=[(2, 1), (53, 1)]) (.cons p2 (.cons p53 .nil)) (by decide +kernel)
private theorem p20759 : Nat.Prime 20759 :=
  certified_prime (a:=7) (f:=[(2, 1), (97, 1), (107, 1)]) (.cons p2 (.cons p97 (.cons p107 .nil))) (by decide +kernel)
private theorem p10071727067 : Nat.Prime 10071727067 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (367, 1), (661, 1), (20759, 1)]) (.cons p2 (.cons p367 (.cons p661 (.cons p20759 .nil)))) (by decide +kernel)
private theorem p23 : Nat.Prime 23 := by norm_num
private theorem p257 : Nat.Prime 257 :=
  certified_prime (a:=3) (f:=[(2, 8)]) (.cons p2 .nil) (by decide +kernel)
private theorem p109 : Nat.Prime 109 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 3)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p977 : Nat.Prime 977 :=
  certified_prime (a:=3) (f:=[(2, 4), (61, 1)]) (.cons p2 (.cons p61 .nil)) (by decide +kernel)
private theorem p212987 : Nat.Prime 212987 :=
  certified_prime (a:=2) (f:=[(2, 1), (109, 1), (977, 1)]) (.cons p2 (.cons p109 (.cons p977 .nil))) (by decide +kernel)
private theorem p10071729257 : Nat.Prime 10071729257 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (23, 1), (257, 1), (212987, 1)]) (.cons p2 (.cons p23 (.cons p257 (.cons p212987 .nil)))) (by decide +kernel)
private theorem row25088 : Covered 25088 25089 :=
  one (certified_pair (j:=25088) (d:=1095) p10071727067 p10071729257 (by decide +kernel))
private theorem p17 : Nat.Prime 17 := by norm_num
private theorem p43 : Nat.Prime 43 := by norm_num
private theorem p173 : Nat.Prime 173 :=
  certified_prime (a:=2) (f:=[(2, 2), (43, 1)]) (.cons p2 (.cons p43 .nil)) (by decide +kernel)
private theorem p47 : Nat.Prime 47 := by norm_num
private theorem p283 : Nat.Prime 283 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p7 : Nat.Prime 7 := by norm_num
private theorem p2017 : Nat.Prime 2017 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p10072530907 : Nat.Prime 10072530907 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (173, 1), (283, 1), (2017, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p173 (.cons p283 (.cons p2017 .nil)))))) (by decide +kernel)
private theorem p1747 : Nat.Prime 1747 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (97, 1)]) (.cons p2 (.cons p3 (.cons p97 .nil))) (by decide +kernel)
private theorem p139 : Nat.Prime 139 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p6673 : Nat.Prime 6673 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p139 .nil))) (by decide +kernel)
private theorem p40039 : Nat.Prime 40039 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (6673, 1)]) (.cons p2 (.cons p3 (.cons p6673 .nil))) (by decide +kernel)
private theorem p419688799 : Nat.Prime 419688799 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1747, 1), (40039, 1)]) (.cons p2 (.cons p3 (.cons p1747 (.cons p40039 .nil)))) (by decide +kernel)
private theorem p10072531177 : Nat.Prime 10072531177 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 3), (3, 1), (419688799, 1)]) (.cons p2 (.cons p3 (.cons p419688799 .nil))) (by decide +kernel)
private theorem row25089 : Covered 25089 25090 :=
  one (certified_pair (j:=25089) (d:=135) p10072530907 p10072531177 (by decide +kernel))
private theorem p701 : Nat.Prime 701 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (7, 1)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p29443 : Nat.Prime 29443 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (701, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p701 .nil)))) (by decide +kernel)
private theorem p19 : Nat.Prime 19 := by norm_num
private theorem p2851 : Nat.Prime 2851 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 2), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p34213 : Nat.Prime 34213 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (2851, 1)]) (.cons p2 (.cons p3 (.cons p2851 .nil))) (by decide +kernel)
private theorem p10073333591 : Nat.Prime 10073333591 :=
  certified_prime_with_fuel (fuel:=34) (a:=23) (f:=[(2, 1), (5, 1), (29443, 1), (34213, 1)]) (.cons p2 (.cons p5 (.cons p29443 (.cons p34213 .nil)))) (by decide +kernel)
private theorem p1033 : Nat.Prime 1033 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p43 .nil))) (by decide +kernel)
private theorem p22727 : Nat.Prime 22727 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (1033, 1)]) (.cons p2 (.cons p11 (.cons p1033 .nil))) (by decide +kernel)
private theorem p15545269 : Nat.Prime 15545269 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (19, 1), (22727, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p22727 .nil)))) (by decide +kernel)
private theorem p2518333579 : Nat.Prime 2518333579 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 4), (15545269, 1)]) (.cons p2 (.cons p3 (.cons p15545269 .nil))) (by decide +kernel)
private theorem p10073334317 : Nat.Prime 10073334317 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (2518333579, 1)]) (.cons p2 (.cons p2518333579 .nil)) (by decide +kernel)
private theorem row25090 : Covered 25090 25091 :=
  one (certified_pair (j:=25090) (d:=363) p10073333591 p10073334317 (by decide +kernel))
private theorem p13 : Nat.Prime 13 := by norm_num
private theorem p131 : Nat.Prime 131 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p263 : Nat.Prime 263 :=
  certified_prime (a:=5) (f:=[(2, 1), (131, 1)]) (.cons p2 (.cons p131 .nil)) (by decide +kernel)
private theorem p1579 : Nat.Prime 1579 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (263, 1)]) (.cons p2 (.cons p3 (.cons p263 .nil))) (by decide +kernel)
private theorem p6317 : Nat.Prime 6317 :=
  certified_prime (a:=2) (f:=[(2, 2), (1579, 1)]) (.cons p2 (.cons p1579 .nil)) (by decide +kernel)
private theorem p31 : Nat.Prime 31 := by norm_num
private theorem p1429 : Nat.Prime 1429 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p797383 : Nat.Prime 797383 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (31, 1), (1429, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p1429 .nil)))) (by decide +kernel)
private theorem p10074136823 : Nat.Prime 10074136823 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (6317, 1), (797383, 1)]) (.cons p2 (.cons p6317 (.cons p797383 .nil))) (by decide +kernel)
private theorem p41 : Nat.Prime 41 := by norm_num
private theorem p73 : Nat.Prime 73 := by norm_num
private theorem p17959 : Nat.Prime 17959 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (41, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p73 .nil)))) (by decide +kernel)
private theorem p2518534243 : Nat.Prime 2518534243 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (7, 2), (53, 1), (17959, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p53 (.cons p17959 .nil))))) (by decide +kernel)
private theorem p10074136973 : Nat.Prime 10074136973 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (2518534243, 1)]) (.cons p2 (.cons p2518534243 .nil)) (by decide +kernel)
private theorem row25091 : Covered 25091 25092 :=
  one (certified_pair (j:=25091) (d:=75) p10074136823 p10074136973 (by decide +kernel))
private theorem p29 : Nat.Prime 29 := by norm_num
private theorem p523 : Nat.Prime 523 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p8369 : Nat.Prime 8369 :=
  certified_prime (a:=3) (f:=[(2, 4), (523, 1)]) (.cons p2 (.cons p523 .nil)) (by decide +kernel)
private theorem p3682361 : Nat.Prime 3682361 :=
  certified_prime (a:=12) (f:=[(2, 3), (5, 1), (11, 1), (8369, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p8369 .nil)))) (by decide +kernel)
private theorem p839578309 : Nat.Prime 839578309 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (19, 1), (3682361, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p3682361 .nil)))) (by decide +kernel)
private theorem p10074939709 : Nat.Prime 10074939709 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (839578309, 1)]) (.cons p2 (.cons p3 (.cons p839578309 .nil))) (by decide +kernel)
private theorem p233 : Nat.Prime 233 :=
  certified_prime (a:=3) (f:=[(2, 3), (29, 1)]) (.cons p2 (.cons p29 .nil)) (by decide +kernel)
private theorem p439 : Nat.Prime 439 :=
  certified_prime (a:=15) (f:=[(2, 1), (3, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p73 .nil))) (by decide +kernel)
private theorem p126433 : Nat.Prime 126433 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 2), (439, 1)]) (.cons p2 (.cons p3 (.cons p439 .nil))) (by decide +kernel)
private theorem p10074940039 : Nat.Prime 10074940039 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 1), (3, 2), (19, 1), (233, 1), (126433, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p233 (.cons p126433 .nil))))) (by decide +kernel)
private theorem row25092 : Covered 25092 25093 :=
  one (certified_pair (j:=25092) (d:=165) p10074939709 p10074940039 (by decide +kernel))
private theorem p397 : Nat.Prime 397 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p393031 : Nat.Prime 393031 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (11, 1), (397, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p397 .nil))))) (by decide +kernel)
private theorem p10075742717 : Nat.Prime 10075742717 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (13, 1), (17, 1), (29, 1), (393031, 1)]) (.cons p2 (.cons p13 (.cons p17 (.cons p29 (.cons p393031 .nil))))) (by decide +kernel)
private theorem p379 : Nat.Prime 379 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p83 : Nat.Prime 83 := by norm_num
private theorem p167 : Nat.Prime 167 :=
  certified_prime (a:=5) (f:=[(2, 1), (83, 1)]) (.cons p2 (.cons p83 .nil)) (by decide +kernel)
private theorem p2339 : Nat.Prime 2339 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (167, 1)]) (.cons p2 (.cons p7 (.cons p167 .nil))) (by decide +kernel)
private theorem p947 : Nat.Prime 947 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (43, 1)]) (.cons p2 (.cons p11 (.cons p43 .nil))) (by decide +kernel)
private theorem p5683 : Nat.Prime 5683 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (947, 1)]) (.cons p2 (.cons p3 (.cons p947 .nil))) (by decide +kernel)
private theorem p10075743047 : Nat.Prime 10075743047 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (379, 1), (2339, 1), (5683, 1)]) (.cons p2 (.cons p379 (.cons p2339 (.cons p5683 .nil)))) (by decide +kernel)
private theorem row25093 : Covered 25093 25094 :=
  one (certified_pair (j:=25093) (d:=165) p10075742717 p10075743047 (by decide +kernel))
private theorem p307 : Nat.Prime 307 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p2069 : Nat.Prime 2069 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (47, 1)]) (.cons p2 (.cons p11 (.cons p47 .nil))) (by decide +kernel)
private theorem p3811099 : Nat.Prime 3811099 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (307, 1), (2069, 1)]) (.cons p2 (.cons p3 (.cons p307 (.cons p2069 .nil)))) (by decide +kernel)
private theorem p10076545757 : Nat.Prime 10076545757 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (661, 1), (3811099, 1)]) (.cons p2 (.cons p661 (.cons p3811099 .nil))) (by decide +kernel)
private theorem p811 : Nat.Prime 811 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p37307 : Nat.Prime 37307 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (811, 1)]) (.cons p2 (.cons p23 (.cons p811 .nil))) (by decide +kernel)
private theorem p331 : Nat.Prime 331 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p135049 : Nat.Prime 135049 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (17, 1), (331, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p331 .nil)))) (by decide +kernel)
private theorem p10076546087 : Nat.Prime 10076546087 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (37307, 1), (135049, 1)]) (.cons p2 (.cons p37307 (.cons p135049 .nil))) (by decide +kernel)
private theorem row25094 : Covered 25094 25095 :=
  one (certified_pair (j:=25094) (d:=165) p10076545757 p10076546087 (by decide +kernel))
private theorem p449 : Nat.Prime 449 :=
  certified_prime (a:=3) (f:=[(2, 6), (7, 1)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p487 : Nat.Prime 487 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 5)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p7793 : Nat.Prime 7793 :=
  certified_prime (a:=3) (f:=[(2, 4), (487, 1)]) (.cons p2 (.cons p487 .nil)) (by decide +kernel)
private theorem p155861 : Nat.Prime 155861 :=
  certified_prime (a:=7) (f:=[(2, 2), (5, 1), (7793, 1)]) (.cons p2 (.cons p5 (.cons p7793 .nil))) (by decide +kernel)
private theorem p839779069 : Nat.Prime 839779069 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (449, 1), (155861, 1)]) (.cons p2 (.cons p3 (.cons p449 (.cons p155861 .nil)))) (by decide +kernel)
private theorem p10077348829 : Nat.Prime 10077348829 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (839779069, 1)]) (.cons p2 (.cons p3 (.cons p839779069 .nil))) (by decide +kernel)
private theorem p1009 : Nat.Prime 1009 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p137 : Nat.Prime 137 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1)]) (.cons p2 (.cons p17 .nil)) (by decide +kernel)
private theorem p61651 : Nat.Prime 61651 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 2), (137, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p137 .nil)))) (by decide +kernel)
private theorem p10077349159 : Nat.Prime 10077349159 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 4), (1009, 1), (61651, 1)]) (.cons p2 (.cons p3 (.cons p1009 (.cons p61651 .nil)))) (by decide +kernel)
private theorem row25095 : Covered 25095 25096 :=
  one (certified_pair (j:=25095) (d:=165) p10077348829 p10077349159 (by decide +kernel))
private theorem p193 : Nat.Prime 193 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p1931 : Nat.Prime 1931 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (193, 1)]) (.cons p2 (.cons p5 (.cons p193 .nil))) (by decide +kernel)
private theorem p193810609 : Nat.Prime 193810609 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 2), (17, 1), (41, 1), (1931, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p41 (.cons p1931 .nil))))) (by decide +kernel)
private theorem p10078151669 : Nat.Prime 10078151669 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (13, 1), (193810609, 1)]) (.cons p2 (.cons p13 (.cons p193810609 .nil))) (by decide +kernel)
private theorem p863299 : Nat.Prime 863299 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 4), (73, 2)]) (.cons p2 (.cons p3 (.cons p73 .nil))) (by decide +kernel)
private theorem p10078152527 : Nat.Prime 10078152527 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 1), (13, 1), (449, 1), (863299, 1)]) (.cons p2 (.cons p13 (.cons p449 (.cons p863299 .nil)))) (by decide +kernel)
private theorem row25096 : Covered 25096 25097 :=
  one (certified_pair (j:=25096) (d:=429) p10078151669 p10078152527 (by decide +kernel))
private theorem p1049 : Nat.Prime 1049 :=
  certified_prime (a:=3) (f:=[(2, 3), (131, 1)]) (.cons p2 (.cons p131 .nil)) (by decide +kernel)
private theorem p12589 : Nat.Prime 12589 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1049, 1)]) (.cons p2 (.cons p3 (.cons p1049 .nil))) (by decide +kernel)
private theorem p641 : Nat.Prime 641 :=
  certified_prime (a:=3) (f:=[(2, 7), (5, 1)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p1283 : Nat.Prime 1283 :=
  certified_prime (a:=2) (f:=[(2, 1), (641, 1)]) (.cons p2 (.cons p641 .nil)) (by decide +kernel)
private theorem p33359 : Nat.Prime 33359 :=
  certified_prime (a:=7) (f:=[(2, 1), (13, 1), (1283, 1)]) (.cons p2 (.cons p13 (.cons p1283 .nil))) (by decide +kernel)
private theorem p2519738707 : Nat.Prime 2519738707 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (12589, 1), (33359, 1)]) (.cons p2 (.cons p3 (.cons p12589 (.cons p33359 .nil)))) (by decide +kernel)
private theorem p10078954829 : Nat.Prime 10078954829 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (2519738707, 1)]) (.cons p2 (.cons p2519738707 .nil)) (by decide +kernel)
private theorem p293 : Nat.Prime 293 :=
  certified_prime (a:=2) (f:=[(2, 2), (73, 1)]) (.cons p2 (.cons p73 .nil)) (by decide +kernel)
private theorem p37 : Nat.Prime 37 := by norm_num
private theorem p1777 : Nat.Prime 1777 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p37 .nil))) (by decide +kernel)
private theorem p1613 : Nat.Prime 1613 :=
  certified_prime (a:=3) (f:=[(2, 2), (13, 1), (31, 1)]) (.cons p2 (.cons p13 (.cons p31 .nil))) (by decide +kernel)
private theorem p9679 : Nat.Prime 9679 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1613, 1)]) (.cons p2 (.cons p3 (.cons p1613 .nil))) (by decide +kernel)
private theorem p10078955639 : Nat.Prime 10078955639 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (293, 1), (1777, 1), (9679, 1)]) (.cons p2 (.cons p293 (.cons p1777 (.cons p9679 .nil)))) (by decide +kernel)
private theorem row25097 : Covered 25097 25098 :=
  one (certified_pair (j:=25097) (d:=405) p10078954829 p10078955639 (by decide +kernel))
private theorem p353 : Nat.Prime 353 :=
  certified_prime (a:=3) (f:=[(2, 5), (11, 1)]) (.cons p2 (.cons p11 .nil)) (by decide +kernel)
private theorem p4943 : Nat.Prime 4943 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (353, 1)]) (.cons p2 (.cons p7 (.cons p353 .nil))) (by decide +kernel)
private theorem p9887 : Nat.Prime 9887 :=
  certified_prime (a:=5) (f:=[(2, 1), (4943, 1)]) (.cons p2 (.cons p4943 .nil)) (by decide +kernel)
private theorem p7850279 : Nat.Prime 7850279 :=
  certified_prime (a:=13) (f:=[(2, 1), (397, 1), (9887, 1)]) (.cons p2 (.cons p397 (.cons p9887 .nil))) (by decide +kernel)
private theorem p10079758237 : Nat.Prime 10079758237 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (107, 1), (7850279, 1)]) (.cons p2 (.cons p3 (.cons p107 (.cons p7850279 .nil)))) (by decide +kernel)
private theorem p3539 : Nat.Prime 3539 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (61, 1)]) (.cons p2 (.cons p29 (.cons p61 .nil))) (by decide +kernel)
private theorem p347 : Nat.Prime 347 :=
  certified_prime (a:=2) (f:=[(2, 1), (173, 1)]) (.cons p2 (.cons p173 .nil)) (by decide +kernel)
private theorem p158233 : Nat.Prime 158233 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (19, 1), (347, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p347 .nil)))) (by decide +kernel)
private theorem p10079758567 : Nat.Prime 10079758567 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (3539, 1), (158233, 1)]) (.cons p2 (.cons p3 (.cons p3539 (.cons p158233 .nil)))) (by decide +kernel)
private theorem row25098 : Covered 25098 25099 :=
  one (certified_pair (j:=25098) (d:=165) p10079758237 p10079758567 (by decide +kernel))
private theorem p277 : Nat.Prime 277 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p433 : Nat.Prime 433 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 3)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p191 : Nat.Prime 191 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 1), (19, 1)]) (.cons p2 (.cons p5 (.cons p19 .nil))) (by decide +kernel)
private theorem p21011 : Nat.Prime 21011 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (191, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p191 .nil)))) (by decide +kernel)
private theorem p42023 : Nat.Prime 42023 :=
  certified_prime (a:=5) (f:=[(2, 1), (21011, 1)]) (.cons p2 (.cons p21011 .nil)) (by decide +kernel)
private theorem p10080561287 : Nat.Prime 10080561287 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (277, 1), (433, 1), (42023, 1)]) (.cons p2 (.cons p277 (.cons p433 (.cons p42023 .nil)))) (by decide +kernel)
private theorem p67 : Nat.Prime 67 := by norm_num
private theorem p491 : Nat.Prime 491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 2)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p1741 : Nat.Prime 1741 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 .nil)))) (by decide +kernel)
private theorem p38303 : Nat.Prime 38303 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (1741, 1)]) (.cons p2 (.cons p11 (.cons p1741 .nil))) (by decide +kernel)
private theorem p76607 : Nat.Prime 76607 :=
  certified_prime (a:=5) (f:=[(2, 1), (38303, 1)]) (.cons p2 (.cons p38303 .nil)) (by decide +kernel)
private theorem p10080561917 : Nat.Prime 10080561917 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (67, 1), (491, 1), (76607, 1)]) (.cons p2 (.cons p67 (.cons p491 (.cons p76607 .nil)))) (by decide +kernel)
private theorem row25099 : Covered 25099 25100 :=
  one (certified_pair (j:=25099) (d:=315) p10080561287 p10080561917 (by decide +kernel))
private theorem p181 : Nat.Prime 181 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p269 : Nat.Prime 269 :=
  certified_prime (a:=2) (f:=[(2, 2), (67, 1)]) (.cons p2 (.cons p67 .nil)) (by decide +kernel)
private theorem p3229 : Nat.Prime 3229 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (269, 1)]) (.cons p2 (.cons p3 (.cons p269 .nil))) (by decide +kernel)
private theorem p12917 : Nat.Prime 12917 :=
  certified_prime (a:=2) (f:=[(2, 2), (3229, 1)]) (.cons p2 (.cons p3229 .nil)) (by decide +kernel)
private theorem p1265867 : Nat.Prime 1265867 :=
  certified_prime (a:=6) (f:=[(2, 1), (7, 2), (12917, 1)]) (.cons p2 (.cons p7 (.cons p12917 .nil))) (by decide +kernel)
private theorem p10081364789 : Nat.Prime 10081364789 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (11, 1), (181, 1), (1265867, 1)]) (.cons p2 (.cons p11 (.cons p181 (.cons p1265867 .nil)))) (by decide +kernel)
private theorem p313 : Nat.Prime 313 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p1879 : Nat.Prime 1879 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (313, 1)]) (.cons p2 (.cons p3 (.cons p313 .nil))) (by decide +kernel)
private theorem p2399 : Nat.Prime 2399 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 1), (109, 1)]) (.cons p2 (.cons p11 (.cons p109 .nil))) (by decide +kernel)
private theorem p4799 : Nat.Prime 4799 :=
  certified_prime (a:=7) (f:=[(2, 1), (2399, 1)]) (.cons p2 (.cons p2399 .nil)) (by decide +kernel)
private theorem p10081364879 : Nat.Prime 10081364879 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (13, 1), (43, 1), (1879, 1), (4799, 1)]) (.cons p2 (.cons p13 (.cons p43 (.cons p1879 (.cons p4799 .nil))))) (by decide +kernel)
private theorem row25100 : Covered 25100 25101 :=
  one (certified_pair (j:=25100) (d:=45) p10081364789 p10081364879 (by decide +kernel))
private theorem p691 : Nat.Prime 691 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 .nil)))) (by decide +kernel)
private theorem p6911 : Nat.Prime 6911 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (691, 1)]) (.cons p2 (.cons p5 (.cons p691 .nil))) (by decide +kernel)
private theorem p10082167639 : Nat.Prime 10082167639 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (3, 1), (19, 1), (67, 1), (191, 1), (6911, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p67 (.cons p191 (.cons p6911 .nil)))))) (by decide +kernel)
private theorem p89 : Nat.Prime 89 := by norm_num
private theorem p179 : Nat.Prime 179 :=
  certified_prime (a:=2) (f:=[(2, 1), (89, 1)]) (.cons p2 (.cons p89 .nil)) (by decide +kernel)
private theorem p21143 : Nat.Prime 21143 :=
  certified_prime (a:=10) (f:=[(2, 1), (11, 1), (31, 2)]) (.cons p2 (.cons p11 (.cons p31 .nil))) (by decide +kernel)
private theorem p4693747 : Nat.Prime 4693747 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (37, 1), (21143, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p21143 .nil)))) (by decide +kernel)
private theorem p10082168557 : Nat.Prime 10082168557 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (179, 1), (4693747, 1)]) (.cons p2 (.cons p3 (.cons p179 (.cons p4693747 .nil)))) (by decide +kernel)
private theorem row25101 : Covered 25101 25102 :=
  one (certified_pair (j:=25101) (d:=459) p10082167639 p10082168557 (by decide +kernel))
private theorem p359 : Nat.Prime 359 :=
  certified_prime (a:=7) (f:=[(2, 1), (179, 1)]) (.cons p2 (.cons p179 .nil)) (by decide +kernel)
private theorem p719 : Nat.Prime 719 :=
  certified_prime (a:=11) (f:=[(2, 1), (359, 1)]) (.cons p2 (.cons p359 .nil)) (by decide +kernel)
private theorem p577 : Nat.Prime 577 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 2)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p71549 : Nat.Prime 71549 :=
  certified_prime (a:=2) (f:=[(2, 2), (31, 1), (577, 1)]) (.cons p2 (.cons p31 (.cons p577 .nil))) (by decide +kernel)
private theorem p10082971277 : Nat.Prime 10082971277 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 2), (719, 1), (71549, 1)]) (.cons p2 (.cons p7 (.cons p719 (.cons p71549 .nil)))) (by decide +kernel)
private theorem p101 : Nat.Prime 101 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p809 : Nat.Prime 809 :=
  certified_prime (a:=3) (f:=[(2, 3), (101, 1)]) (.cons p2 (.cons p101 .nil)) (by decide +kernel)
private theorem p593 : Nat.Prime 593 :=
  certified_prime (a:=3) (f:=[(2, 4), (37, 1)]) (.cons p2 (.cons p37 .nil)) (by decide +kernel)
private theorem p1187 : Nat.Prime 1187 :=
  certified_prime (a:=2) (f:=[(2, 1), (593, 1)]) (.cons p2 (.cons p593 .nil)) (by decide +kernel)
private theorem p1008297151 : Nat.Prime 1008297151 :=
  certified_prime (a:=15) (f:=[(2, 1), (3, 1), (5, 2), (7, 1), (809, 1), (1187, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p809 (.cons p1187 .nil)))))) (by decide +kernel)
private theorem p10082971511 : Nat.Prime 10082971511 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (1008297151, 1)]) (.cons p2 (.cons p5 (.cons p1008297151 .nil))) (by decide +kernel)
private theorem row25102 : Covered 25102 25103 :=
  one (certified_pair (j:=25102) (d:=117) p10082971277 p10082971511 (by decide +kernel))
private theorem p373 : Nat.Prime 373 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p198437 : Nat.Prime 198437 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (19, 1), (373, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p373 .nil)))) (by decide +kernel)
private theorem p10083774593 : Nat.Prime 10083774593 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 7), (397, 1), (198437, 1)]) (.cons p2 (.cons p397 (.cons p198437 .nil))) (by decide +kernel)
private theorem p10487 : Nat.Prime 10487 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 2), (107, 1)]) (.cons p2 (.cons p7 (.cons p107 .nil))) (by decide +kernel)
private theorem p19231 : Nat.Prime 19231 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (641, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p641 .nil)))) (by decide +kernel)
private theorem p10083774851 : Nat.Prime 10083774851 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (5, 2), (10487, 1), (19231, 1)]) (.cons p2 (.cons p5 (.cons p10487 (.cons p19231 .nil)))) (by decide +kernel)
private theorem row25103 : Covered 25103 25104 :=
  one (certified_pair (j:=25103) (d:=129) p10083774593 p10083774851 (by decide +kernel))
private theorem p127 : Nat.Prime 127 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p509 : Nat.Prime 509 :=
  certified_prime (a:=2) (f:=[(2, 2), (127, 1)]) (.cons p2 (.cons p127 .nil)) (by decide +kernel)
private theorem p4073 : Nat.Prime 4073 :=
  certified_prime (a:=3) (f:=[(2, 3), (509, 1)]) (.cons p2 (.cons p509 .nil)) (by decide +kernel)
private theorem p8147 : Nat.Prime 8147 :=
  certified_prime (a:=2) (f:=[(2, 1), (4073, 1)]) (.cons p2 (.cons p4073 .nil)) (by decide +kernel)
private theorem p391057 : Nat.Prime 391057 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (8147, 1)]) (.cons p2 (.cons p3 (.cons p8147 .nil))) (by decide +kernel)
private theorem p10084577917 : Nat.Prime 10084577917 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 2), (3, 1), (7, 1), (307, 1), (391057, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p307 (.cons p391057 .nil))))) (by decide +kernel)
private theorem p2789 : Nat.Prime 2789 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (41, 1)]) (.cons p2 (.cons p17 (.cons p41 .nil))) (by decide +kernel)
private theorem p20750161 : Nat.Prime 20750161 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 1), (31, 1), (2789, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 (.cons p2789 .nil))))) (by decide +kernel)
private theorem p10084578247 : Nat.Prime 10084578247 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (3, 5), (20750161, 1)]) (.cons p2 (.cons p3 (.cons p20750161 .nil))) (by decide +kernel)
private theorem row25104 : Covered 25104 25105 :=
  one (certified_pair (j:=25104) (d:=165) p10084577917 p10084578247 (by decide +kernel))
private theorem p1344359 : Nat.Prime 1344359 :=
  certified_prime (a:=7) (f:=[(2, 1), (37, 2), (491, 1)]) (.cons p2 (.cons p37 (.cons p491 .nil))) (by decide +kernel)
private theorem p10085381219 : Nat.Prime 10085381219 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (11, 2), (31, 1), (1344359, 1)]) (.cons p2 (.cons p11 (.cons p31 (.cons p1344359 .nil)))) (by decide +kernel)
private theorem p2945497 : Nat.Prime 2945497 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (31, 1), (37, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p37 (.cons p107 .nil))))) (by decide +kernel)
private theorem p10085381729 : Nat.Prime 10085381729 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (107, 1), (2945497, 1)]) (.cons p2 (.cons p107 (.cons p2945497 .nil))) (by decide +kernel)
private theorem row25105 : Covered 25105 25106 :=
  one (certified_pair (j:=25105) (d:=255) p10085381219 p10085381729 (by decide +kernel))
private theorem p79 : Nat.Prime 79 := by norm_num
private theorem p317 : Nat.Prime 317 :=
  certified_prime (a:=2) (f:=[(2, 2), (79, 1)]) (.cons p2 (.cons p79 .nil)) (by decide +kernel)
private theorem p8243 : Nat.Prime 8243 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (317, 1)]) (.cons p2 (.cons p13 (.cons p317 .nil))) (by decide +kernel)
private theorem p829 : Nat.Prime 829 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p611803 : Nat.Prime 611803 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (41, 1), (829, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p829 .nil)))) (by decide +kernel)
private theorem p10086184259 : Nat.Prime 10086184259 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (8243, 1), (611803, 1)]) (.cons p2 (.cons p8243 (.cons p611803 .nil))) (by decide +kernel)
private theorem p281 : Nat.Prime 281 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (7, 1)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p563 : Nat.Prime 563 :=
  certified_prime (a:=2) (f:=[(2, 1), (281, 1)]) (.cons p2 (.cons p281 .nil)) (by decide +kernel)
private theorem p769 : Nat.Prime 769 :=
  certified_prime (a:=11) (f:=[(2, 8), (3, 1)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p39989 : Nat.Prime 39989 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (769, 1)]) (.cons p2 (.cons p13 (.cons p769 .nil))) (by decide +kernel)
private theorem p10086185537 : Nat.Prime 10086185537 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 6), (7, 1), (563, 1), (39989, 1)]) (.cons p2 (.cons p7 (.cons p563 (.cons p39989 .nil)))) (by decide +kernel)
private theorem row25106 : Covered 25106 25107 :=
  one (certified_pair (j:=25106) (d:=639) p10086184259 p10086185537 (by decide +kernel))
private theorem p1788473 : Nat.Prime 1788473 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (109, 1), (293, 1)]) (.cons p2 (.cons p7 (.cons p109 (.cons p293 .nil)))) (by decide +kernel)
private theorem p10086987721 : Nat.Prime 10086987721 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 3), (3, 1), (5, 1), (47, 1), (1788473, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p47 (.cons p1788473 .nil))))) (by decide +kernel)
private theorem p401 : Nat.Prime 401 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 2)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p1213 : Nat.Prime 1213 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p101 .nil))) (by decide +kernel)
private theorem p14557 : Nat.Prime 14557 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1213, 1)]) (.cons p2 (.cons p3 (.cons p1213 .nil))) (by decide +kernel)
private theorem p349369 : Nat.Prime 349369 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (14557, 1)]) (.cons p2 (.cons p3 (.cons p14557 .nil))) (by decide +kernel)
private theorem p1397477 : Nat.Prime 1397477 :=
  certified_prime (a:=2) (f:=[(2, 2), (349369, 1)]) (.cons p2 (.cons p349369 .nil)) (by decide +kernel)
private theorem p10086988987 : Nat.Prime 10086988987 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 2), (401, 1), (1397477, 1)]) (.cons p2 (.cons p3 (.cons p401 (.cons p1397477 .nil)))) (by decide +kernel)
private theorem row25107 : Covered 25107 25108 :=
  one (certified_pair (j:=25107) (d:=633) p10086987721 p10086988987 (by decide +kernel))
private theorem p2504417 : Nat.Prime 2504417 :=
  certified_prime (a:=3) (f:=[(2, 5), (61, 1), (1283, 1)]) (.cons p2 (.cons p61 (.cons p1283 .nil))) (by decide +kernel)
private theorem p10087791677 : Nat.Prime 10087791677 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (19, 1), (53, 1), (2504417, 1)]) (.cons p2 (.cons p19 (.cons p53 (.cons p2504417 .nil)))) (by decide +kernel)
private theorem p2393 : Nat.Prime 2393 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (23, 1)]) (.cons p2 (.cons p13 (.cons p23 .nil))) (by decide +kernel)
private theorem p10037 : Nat.Prime 10037 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (193, 1)]) (.cons p2 (.cons p13 (.cons p193 .nil))) (by decide +kernel)
private theorem p2107771 : Nat.Prime 2107771 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (10037, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p10037 .nil))))) (by decide +kernel)
private theorem p10087792007 : Nat.Prime 10087792007 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (2393, 1), (2107771, 1)]) (.cons p2 (.cons p2393 (.cons p2107771 .nil))) (by decide +kernel)
private theorem row25108 : Covered 25108 25109 :=
  one (certified_pair (j:=25108) (d:=165) p10087791677 p10087792007 (by decide +kernel))
private theorem p371779 : Nat.Prime 371779 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (43, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p43 (.cons p131 .nil))))) (by decide +kernel)
private theorem p157634297 : Nat.Prime 157634297 :=
  certified_prime (a:=3) (f:=[(2, 3), (53, 1), (371779, 1)]) (.cons p2 (.cons p53 (.cons p371779 .nil))) (by decide +kernel)
private theorem p1261074377 : Nat.Prime 1261074377 :=
  certified_prime (a:=3) (f:=[(2, 3), (157634297, 1)]) (.cons p2 (.cons p157634297 .nil)) (by decide +kernel)
private theorem p10088595017 : Nat.Prime 10088595017 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (1261074377, 1)]) (.cons p2 (.cons p1261074377 .nil)) (by decide +kernel)
private theorem p2269 : Nat.Prime 2269 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 4), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p349 : Nat.Prime 349 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p317591 : Nat.Prime 317591 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (13, 1), (349, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p349 .nil))))) (by decide +kernel)
private theorem p10088595707 : Nat.Prime 10088595707 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (2269, 1), (317591, 1)]) (.cons p2 (.cons p7 (.cons p2269 (.cons p317591 .nil)))) (by decide +kernel)
private theorem row25109 : Covered 25109 25110 :=
  one (certified_pair (j:=25109) (d:=345) p10088595017 p10088595707 (by decide +kernel))
private theorem p991 : Nat.Prime 991 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p10089398749 : Nat.Prime 10089398749 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 2), (3, 1), (11, 1), (13, 1), (17, 1), (349, 1), (991, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p17 (.cons p349 (.cons p991 .nil))))))) (by decide +kernel)
private theorem p113489 : Nat.Prime 113489 :=
  certified_prime (a:=3) (f:=[(2, 4), (41, 1), (173, 1)]) (.cons p2 (.cons p41 (.cons p173 .nil))) (by decide +kernel)
private theorem p10089399079 : Nat.Prime 10089399079 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (11, 1), (449, 1), (113489, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p449 (.cons p113489 .nil))))) (by decide +kernel)
private theorem row25110 : Covered 25110 25111 :=
  one (certified_pair (j:=25110) (d:=165) p10089398749 p10089399079 (by decide +kernel))
private theorem p419 : Nat.Prime 419 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (19, 1)]) (.cons p2 (.cons p11 (.cons p19 .nil))) (by decide +kernel)
private theorem p839 : Nat.Prime 839 :=
  certified_prime (a:=11) (f:=[(2, 1), (419, 1)]) (.cons p2 (.cons p419 .nil)) (by decide +kernel)
private theorem p113 : Nat.Prime 113 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p122719 : Nat.Prime 122719 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (113, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p113 (.cons p181 .nil)))) (by decide +kernel)
private theorem p10090201619 : Nat.Prime 10090201619 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 2), (839, 1), (122719, 1)]) (.cons p2 (.cons p7 (.cons p839 (.cons p122719 .nil)))) (by decide +kernel)
private theorem p81901 : Nat.Prime 81901 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 2), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 .nil))))) (by decide +kernel)
private theorem p57330701 : Nat.Prime 57330701 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 2), (7, 1), (81901, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p81901 .nil)))) (by decide +kernel)
private theorem p10090203377 : Nat.Prime 10090203377 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (11, 1), (57330701, 1)]) (.cons p2 (.cons p11 (.cons p57330701 .nil))) (by decide +kernel)
private theorem row25111 : Covered 25111 25112 :=
  one (certified_pair (j:=25111) (d:=879) p10090201619 p10090203377 (by decide +kernel))
private theorem p457 : Nat.Prime 457 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p19 .nil))) (by decide +kernel)
private theorem p1398421 : Nat.Prime 1398421 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (17, 1), (457, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p457 .nil))))) (by decide +kernel)
private theorem p10091005937 : Nat.Prime 10091005937 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (11, 1), (41, 1), (1398421, 1)]) (.cons p2 (.cons p11 (.cons p41 (.cons p1398421 .nil)))) (by decide +kernel)
private theorem p463 : Nat.Prime 463 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p20369 : Nat.Prime 20369 :=
  certified_prime (a:=3) (f:=[(2, 4), (19, 1), (67, 1)]) (.cons p2 (.cons p19 (.cons p67 .nil))) (by decide +kernel)
private theorem p10091006291 : Nat.Prime 10091006291 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (107, 1), (463, 1), (20369, 1)]) (.cons p2 (.cons p5 (.cons p107 (.cons p463 (.cons p20369 .nil))))) (by decide +kernel)
private theorem row25112 : Covered 25112 25113 :=
  one (certified_pair (j:=25112) (d:=177) p10091005937 p10091006291 (by decide +kernel))
private theorem p2791 : Nat.Prime 2791 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 .nil)))) (by decide +kernel)
private theorem p37377073 : Nat.Prime 37377073 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 3), (31, 1), (2791, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p2791 .nil)))) (by decide +kernel)
private theorem p10091809711 : Nat.Prime 10091809711 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 3), (5, 1), (37377073, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37377073 .nil)))) (by decide +kernel)
private theorem p49057 : Nat.Prime 49057 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (7, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p73 .nil)))) (by decide +kernel)
private theorem p10091809813 : Nat.Prime 10091809813 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (31, 1), (79, 1), (49057, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 (.cons p79 (.cons p49057 .nil)))))) (by decide +kernel)
private theorem row25113 : Covered 25113 25114 :=
  one (certified_pair (j:=25113) (d:=51) p10091809711 p10091809813 (by decide +kernel))
private theorem p271 : Nat.Prime 271 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p1627 : Nat.Prime 1627 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (271, 1)]) (.cons p2 (.cons p3 (.cons p271 .nil))) (by decide +kernel)
private theorem p31649 : Nat.Prime 31649 :=
  certified_prime (a:=3) (f:=[(2, 5), (23, 1), (43, 1)]) (.cons p2 (.cons p23 (.cons p43 .nil))) (by decide +kernel)
private theorem p720900923 : Nat.Prime 720900923 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (1627, 1), (31649, 1)]) (.cons p2 (.cons p7 (.cons p1627 (.cons p31649 .nil)))) (by decide +kernel)
private theorem p10092612923 : Nat.Prime 10092612923 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (720900923, 1)]) (.cons p2 (.cons p7 (.cons p720900923 .nil))) (by decide +kernel)
private theorem p1061 : Nat.Prime 1061 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (53, 1)]) (.cons p2 (.cons p5 (.cons p53 .nil))) (by decide +kernel)
private theorem p1663 : Nat.Prime 1663 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (277, 1)]) (.cons p2 (.cons p3 (.cons p277 .nil))) (by decide +kernel)
private theorem p10092613961 : Nat.Prime 10092613961 :=
  certified_prime_with_fuel (fuel:=34) (a:=15) (f:=[(2, 3), (5, 1), (11, 1), (13, 1), (1061, 1), (1663, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p13 (.cons p1061 (.cons p1663 .nil)))))) (by decide +kernel)
private theorem row25114 : Covered 25114 25115 :=
  one (certified_pair (j:=25114) (d:=519) p10092612923 p10092613961 (by decide +kernel))
private theorem p25111 : Nat.Prime 25111 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (5, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 .nil)))) (by decide +kernel)
private theorem p31941193 : Nat.Prime 31941193 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (53, 1), (25111, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p25111 .nil)))) (by decide +kernel)
private theorem p10093416989 : Nat.Prime 10093416989 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (79, 1), (31941193, 1)]) (.cons p2 (.cons p79 (.cons p31941193 .nil))) (by decide +kernel)
private theorem p251 : Nat.Prime 251 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 3)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p6299 : Nat.Prime 6299 :=
  certified_prime (a:=2) (f:=[(2, 1), (47, 1), (67, 1)]) (.cons p2 (.cons p47 (.cons p67 .nil))) (by decide +kernel)
private theorem p20106409 : Nat.Prime 20106409 :=
  certified_prime (a:=31) (f:=[(2, 3), (3, 1), (7, 1), (19, 1), (6299, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p6299 .nil))))) (by decide +kernel)
private theorem p10093417319 : Nat.Prime 10093417319 :=
  certified_prime_with_fuel (fuel:=34) (a:=19) (f:=[(2, 1), (251, 1), (20106409, 1)]) (.cons p2 (.cons p251 (.cons p20106409 .nil))) (by decide +kernel)
private theorem row25115 : Covered 25115 25116 :=
  one (certified_pair (j:=25115) (d:=165) p10093416989 p10093417319 (by decide +kernel))
private theorem p59 : Nat.Prime 59 := by norm_num
private theorem p71 : Nat.Prime 71 := by norm_num
private theorem p2376229 : Nat.Prime 2376229 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (71, 1), (2789, 1)]) (.cons p2 (.cons p3 (.cons p71 (.cons p2789 .nil)))) (by decide +kernel)
private theorem p10094220793 : Nat.Prime 10094220793 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (3, 2), (59, 1), (2376229, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p2376229 .nil)))) (by decide +kernel)
private theorem p268921 : Nat.Prime 268921 :=
  certified_prime (a:=19) (f:=[(2, 3), (3, 4), (5, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p83 .nil)))) (by decide +kernel)
private theorem p4302737 : Nat.Prime 4302737 :=
  certified_prime (a:=3) (f:=[(2, 4), (268921, 1)]) (.cons p2 (.cons p268921 .nil)) (by decide +kernel)
private theorem p10094221003 : Nat.Prime 10094221003 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (23, 1), (4302737, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p23 (.cons p4302737 .nil))))) (by decide +kernel)
private theorem row25116 : Covered 25116 25117 :=
  one (certified_pair (j:=25116) (d:=105) p10094220793 p10094221003 (by decide +kernel))
private theorem p1897561 : Nat.Prime 1897561 :=
  certified_prime (a:=46) (f:=[(2, 3), (3, 3), (5, 1), (7, 1), (251, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p251 .nil))))) (by decide +kernel)
private theorem p10095024521 : Nat.Prime 10095024521 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 3), (5, 1), (7, 1), (19, 1), (1897561, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p19 (.cons p1897561 .nil))))) (by decide +kernel)
private theorem p66414637 : Nat.Prime 66414637 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (661, 1), (2791, 1)]) (.cons p2 (.cons p3 (.cons p661 (.cons p2791 .nil)))) (by decide +kernel)
private theorem p5047512413 : Nat.Prime 5047512413 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (19, 1), (66414637, 1)]) (.cons p2 (.cons p19 (.cons p66414637 .nil))) (by decide +kernel)
private theorem p10095024827 : Nat.Prime 10095024827 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5047512413, 1)]) (.cons p2 (.cons p5047512413 .nil)) (by decide +kernel)
private theorem row25117 : Covered 25117 25118 :=
  one (certified_pair (j:=25117) (d:=153) p10095024521 p10095024827 (by decide +kernel))
private theorem p859 : Nat.Prime 859 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p6914951 : Nat.Prime 6914951 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (7, 1), (23, 1), (859, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p23 (.cons p859 .nil))))) (by decide +kernel)
private theorem p10095828461 : Nat.Prime 10095828461 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 2), (5, 1), (73, 1), (6914951, 1)]) (.cons p2 (.cons p5 (.cons p73 (.cons p6914951 .nil)))) (by decide +kernel)
private theorem p953 : Nat.Prime 953 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (17, 1)]) (.cons p2 (.cons p7 (.cons p17 .nil))) (by decide +kernel)
private theorem p157 : Nat.Prime 157 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p937 : Nat.Prime 937 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p5623 : Nat.Prime 5623 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (937, 1)]) (.cons p2 (.cons p3 (.cons p937 .nil))) (by decide +kernel)
private theorem p5296867 : Nat.Prime 5296867 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (157, 1), (5623, 1)]) (.cons p2 (.cons p3 (.cons p157 (.cons p5623 .nil)))) (by decide +kernel)
private theorem p10095828503 : Nat.Prime 10095828503 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (953, 1), (5296867, 1)]) (.cons p2 (.cons p953 (.cons p5296867 .nil))) (by decide +kernel)
private theorem row25118 : Covered 25118 25119 :=
  one (certified_pair (j:=25118) (d:=21) p10095828461 p10095828503 (by decide +kernel))
private theorem p3001 : Nat.Prime 3001 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 1), (5, 3)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p648217 : Nat.Prime 648217 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (3001, 1)]) (.cons p2 (.cons p3 (.cons p3001 .nil))) (by decide +kernel)
private theorem p2592869 : Nat.Prime 2592869 :=
  certified_prime (a:=2) (f:=[(2, 2), (648217, 1)]) (.cons p2 (.cons p648217 .nil)) (by decide +kernel)
private theorem p10096631887 : Nat.Prime 10096631887 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (59, 1), (2592869, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p59 (.cons p2592869 .nil))))) (by decide +kernel)
private theorem p2108737 : Nat.Prime 2108737 :=
  certified_prime (a:=19) (f:=[(2, 6), (3, 2), (7, 1), (523, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p523 .nil)))) (by decide +kernel)
private theorem p10096632757 : Nat.Prime 10096632757 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 2), (7, 1), (19, 1), (2108737, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p2108737 .nil))))) (by decide +kernel)
private theorem row25119 : Covered 25119 25120 :=
  one (certified_pair (j:=25119) (d:=435) p10096631887 p10096632757 (by decide +kernel))
private theorem p11399 : Nat.Prime 11399 :=
  certified_prime (a:=11) (f:=[(2, 1), (41, 1), (139, 1)]) (.cons p2 (.cons p41 (.cons p139 .nil))) (by decide +kernel)
private theorem p91193 : Nat.Prime 91193 :=
  certified_prime (a:=3) (f:=[(2, 3), (11399, 1)]) (.cons p2 (.cons p11399 .nil)) (by decide +kernel)
private theorem p10097436119 : Nat.Prime 10097436119 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (7, 1), (11, 1), (719, 1), (91193, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p719 (.cons p91193 .nil))))) (by decide +kernel)
private theorem p37677001 : Nat.Prime 37677001 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 3), (19, 1), (661, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p661 .nil))))) (by decide +kernel)
private theorem p10097436269 : Nat.Prime 10097436269 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (67, 1), (37677001, 1)]) (.cons p2 (.cons p67 (.cons p37677001 .nil))) (by decide +kernel)
private theorem row25120 : Covered 25120 25121 :=
  one (certified_pair (j:=25120) (d:=75) p10097436119 p10097436269 (by decide +kernel))
private theorem p12619 : Nat.Prime 12619 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (701, 1)]) (.cons p2 (.cons p3 (.cons p701 .nil))) (by decide +kernel)
private theorem p883331 : Nat.Prime 883331 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (12619, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p12619 .nil)))) (by decide +kernel)
private theorem p10098239993 : Nat.Prime 10098239993 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (1429, 1), (883331, 1)]) (.cons p2 (.cons p1429 (.cons p883331 .nil))) (by decide +kernel)
private theorem p205759 : Nat.Prime 205759 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 2), (7, 1), (23, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 (.cons p71 .nil))))) (by decide +kernel)
private theorem p10098240203 : Nat.Prime 10098240203 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (53, 1), (463, 1), (205759, 1)]) (.cons p2 (.cons p53 (.cons p463 (.cons p205759 .nil)))) (by decide +kernel)
private theorem row25121 : Covered 25121 25122 :=
  one (certified_pair (j:=25121) (d:=105) p10098239993 p10098240203 (by decide +kernel))
private theorem p1459 : Nat.Prime 1459 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 6)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p10099043347 : Nat.Prime 10099043347 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (29, 1), (1459, 1), (5683, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 (.cons p1459 (.cons p5683 .nil)))))) (by decide +kernel)
private theorem p1597 : Nat.Prime 1597 :=
  certified_prime (a:=11) (f:=[(2, 2), (3, 1), (7, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 .nil)))) (by decide +kernel)
private theorem p4391 : Nat.Prime 4391 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (439, 1)]) (.cons p2 (.cons p5 (.cons p439 .nil))) (by decide +kernel)
private theorem p8783 : Nat.Prime 8783 :=
  certified_prime (a:=5) (f:=[(2, 1), (4391, 1)]) (.cons p2 (.cons p4391 .nil)) (by decide +kernel)
private theorem p10099044721 : Nat.Prime 10099044721 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 4), (3, 2), (5, 1), (1597, 1), (8783, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1597 (.cons p8783 .nil))))) (by decide +kernel)
private theorem row25122 : Covered 25122 25123 :=
  one (certified_pair (j:=25122) (d:=687) p10099043347 p10099044721 (by decide +kernel))
private theorem p1123 : Nat.Prime 1123 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 .nil)))) (by decide +kernel)
private theorem p105563 : Nat.Prime 105563 :=
  certified_prime (a:=2) (f:=[(2, 1), (47, 1), (1123, 1)]) (.cons p2 (.cons p47 (.cons p1123 .nil))) (by decide +kernel)
private theorem p4433647 : Nat.Prime 4433647 :=
  certified_prime (a:=19) (f:=[(2, 1), (3, 1), (7, 1), (105563, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p105563 .nil)))) (by decide +kernel)
private theorem p10099847867 : Nat.Prime 10099847867 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (17, 1), (67, 1), (4433647, 1)]) (.cons p2 (.cons p17 (.cons p67 (.cons p4433647 .nil)))) (by decide +kernel)
private theorem p613 : Nat.Prime 613 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p7841497 : Nat.Prime 7841497 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (13, 1), (41, 1), (613, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p41 (.cons p613 .nil))))) (by decide +kernel)
private theorem p10099848137 : Nat.Prime 10099848137 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (7, 1), (23, 1), (7841497, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p7841497 .nil)))) (by decide +kernel)
private theorem row25123 : Covered 25123 25124 :=
  one (certified_pair (j:=25123) (d:=135) p10099847867 p10099848137 (by decide +kernel))
private theorem p11677 : Nat.Prime 11677 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p139 .nil)))) (by decide +kernel)
private theorem p7723 : Nat.Prime 7723 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (11, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p30893 : Nat.Prime 30893 :=
  certified_prime (a:=2) (f:=[(2, 2), (7723, 1)]) (.cons p2 (.cons p7723 .nil)) (by decide +kernel)
private theorem p721475123 : Nat.Prime 721475123 :=
  certified_prime (a:=2) (f:=[(2, 1), (11677, 1), (30893, 1)]) (.cons p2 (.cons p11677 (.cons p30893 .nil))) (by decide +kernel)
private theorem p10100651723 : Nat.Prime 10100651723 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (721475123, 1)]) (.cons p2 (.cons p7 (.cons p721475123 .nil))) (by decide +kernel)
private theorem p53681 : Nat.Prime 53681 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (11, 1), (61, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p61 .nil)))) (by decide +kernel)
private theorem p429449 : Nat.Prime 429449 :=
  certified_prime (a:=3) (f:=[(2, 3), (53681, 1)]) (.cons p2 (.cons p53681 .nil)) (by decide +kernel)
private theorem p858899 : Nat.Prime 858899 :=
  certified_prime (a:=2) (f:=[(2, 1), (429449, 1)]) (.cons p2 (.cons p429449 .nil)) (by decide +kernel)
private theorem p252516307 : Nat.Prime 252516307 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 2), (858899, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p858899 .nil)))) (by decide +kernel)
private theorem p10100652281 : Nat.Prime 10100652281 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 3), (5, 1), (252516307, 1)]) (.cons p2 (.cons p5 (.cons p252516307 .nil))) (by decide +kernel)
private theorem row25124 : Covered 25124 25125 :=
  one (certified_pair (j:=25124) (d:=279) p10100651723 p10100652281 (by decide +kernel))
private theorem p1697 : Nat.Prime 1697 :=
  certified_prime (a:=3) (f:=[(2, 5), (53, 1)]) (.cons p2 (.cons p53 .nil)) (by decide +kernel)
private theorem p132367 : Nat.Prime 132367 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (1697, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p1697 .nil)))) (by decide +kernel)
private theorem p10101455239 : Nat.Prime 10101455239 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (3, 1), (7, 1), (23, 1), (79, 1), (132367, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 (.cons p79 (.cons p132367 .nil)))))) (by decide +kernel)
private theorem p6337 : Nat.Prime 6337 :=
  certified_prime (a:=10) (f:=[(2, 6), (3, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p44279 : Nat.Prime 44279 :=
  certified_prime (a:=7) (f:=[(2, 1), (13, 2), (131, 1)]) (.cons p2 (.cons p13 (.cons p131 .nil))) (by decide +kernel)
private theorem p10101456829 : Nat.Prime 10101456829 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 2), (6337, 1), (44279, 1)]) (.cons p2 (.cons p3 (.cons p6337 (.cons p44279 .nil)))) (by decide +kernel)
private theorem row25125 : Covered 25125 25126 :=
  one (certified_pair (j:=25125) (d:=795) p10101455239 p10101456829 (by decide +kernel))
private theorem p2939 : Nat.Prime 2939 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (113, 1)]) (.cons p2 (.cons p13 (.cons p113 .nil))) (by decide +kernel)
private theorem p10102259969 : Nat.Prime 10102259969 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 8), (29, 1), (463, 1), (2939, 1)]) (.cons p2 (.cons p29 (.cons p463 (.cons p2939 .nil)))) (by decide +kernel)
private theorem p1433 : Nat.Prime 1433 :=
  certified_prime (a:=3) (f:=[(2, 3), (179, 1)]) (.cons p2 (.cons p179 .nil)) (by decide +kernel)
private theorem p5051130113 : Nat.Prime 5051130113 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 8), (7, 2), (281, 1), (1433, 1)]) (.cons p2 (.cons p7 (.cons p281 (.cons p1433 .nil)))) (by decide +kernel)
private theorem p10102260227 : Nat.Prime 10102260227 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5051130113, 1)]) (.cons p2 (.cons p5051130113 .nil)) (by decide +kernel)
private theorem row25126 : Covered 25126 25127 :=
  one (certified_pair (j:=25126) (d:=129) p10102259969 p10102260227 (by decide +kernel))
private theorem p17431 : Nat.Prime 17431 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p83 .nil))))) (by decide +kernel)
private theorem p209173 : Nat.Prime 209173 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (17431, 1)]) (.cons p2 (.cons p3 (.cons p17431 .nil))) (by decide +kernel)
private theorem p1255039 : Nat.Prime 1255039 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (209173, 1)]) (.cons p2 (.cons p3 (.cons p209173 .nil))) (by decide +kernel)
private theorem p10103063951 : Nat.Prime 10103063951 :=
  certified_prime_with_fuel (fuel:=34) (a:=14) (f:=[(2, 1), (5, 2), (7, 1), (23, 1), (1255039, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p23 (.cons p1255039 .nil))))) (by decide +kernel)
private theorem p4051 : Nat.Prime 4051 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 4), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p148574477 : Nat.Prime 148574477 :=
  certified_prime (a:=2) (f:=[(2, 2), (53, 1), (173, 1), (4051, 1)]) (.cons p2 (.cons p53 (.cons p173 (.cons p4051 .nil)))) (by decide +kernel)
private theorem p10103064437 : Nat.Prime 10103064437 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (17, 1), (148574477, 1)]) (.cons p2 (.cons p17 (.cons p148574477 .nil))) (by decide +kernel)
private theorem row25127 : Covered 25127 25128 :=
  one (certified_pair (j:=25127) (d:=243) p10103063951 p10103064437 (by decide +kernel))
private theorem p5419 : Nat.Prime 5419 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p43 .nil)))) (by decide +kernel)
private theorem p130057 : Nat.Prime 130057 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (5419, 1)]) (.cons p2 (.cons p3 (.cons p5419 .nil))) (by decide +kernel)
private theorem p10103868217 : Nat.Prime 10103868217 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (3, 2), (13, 1), (83, 1), (130057, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p83 (.cons p130057 .nil))))) (by decide +kernel)
private theorem p2531 : Nat.Prime 2531 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p23 .nil)))) (by decide +kernel)
private theorem p9371 : Nat.Prime 9371 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (937, 1)]) (.cons p2 (.cons p5 (.cons p937 .nil))) (by decide +kernel)
private theorem p10103868427 : Nat.Prime 10103868427 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (71, 1), (2531, 1), (9371, 1)]) (.cons p2 (.cons p3 (.cons p71 (.cons p2531 (.cons p9371 .nil))))) (by decide +kernel)
private theorem row25128 : Covered 25128 25129 :=
  one (certified_pair (j:=25128) (d:=105) p10103868217 p10103868427 (by decide +kernel))
private theorem p739 : Nat.Prime 739 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (41, 1)]) (.cons p2 (.cons p3 (.cons p41 .nil))) (by decide +kernel)
private theorem p2957 : Nat.Prime 2957 :=
  certified_prime (a:=2) (f:=[(2, 2), (739, 1)]) (.cons p2 (.cons p739 .nil)) (by decide +kernel)
private theorem p41399 : Nat.Prime 41399 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (2957, 1)]) (.cons p2 (.cons p7 (.cons p2957 .nil))) (by decide +kernel)
private theorem p2235547 : Nat.Prime 2235547 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (41399, 1)]) (.cons p2 (.cons p3 (.cons p41399 .nil))) (by decide +kernel)
private theorem p5052336221 : Nat.Prime 5052336221 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (5, 1), (113, 1), (2235547, 1)]) (.cons p2 (.cons p5 (.cons p113 (.cons p2235547 .nil)))) (by decide +kernel)
private theorem p10104672443 : Nat.Prime 10104672443 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5052336221, 1)]) (.cons p2 (.cons p5052336221 .nil)) (by decide +kernel)
private theorem p2423 : Nat.Prime 2423 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (173, 1)]) (.cons p2 (.cons p7 (.cons p173 .nil))) (by decide +kernel)
private theorem p58153 : Nat.Prime 58153 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (2423, 1)]) (.cons p2 (.cons p3 (.cons p2423 .nil))) (by decide +kernel)
private theorem p1395673 : Nat.Prime 1395673 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (58153, 1)]) (.cons p2 (.cons p3 (.cons p58153 .nil))) (by decide +kernel)
private theorem p10104672521 : Nat.Prime 10104672521 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 1), (181, 1), (1395673, 1)]) (.cons p2 (.cons p5 (.cons p181 (.cons p1395673 .nil)))) (by decide +kernel)
private theorem row25129 : Covered 25129 25130 :=
  one (certified_pair (j:=25129) (d:=39) p10104672443 p10104672521 (by decide +kernel))
private theorem p103 : Nat.Prime 103 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p673 : Nat.Prime 673 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p2693 : Nat.Prime 2693 :=
  certified_prime (a:=2) (f:=[(2, 2), (673, 1)]) (.cons p2 (.cons p673 .nil)) (by decide +kernel)
private theorem p2132857 : Nat.Prime 2132857 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (11, 1), (2693, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p2693 .nil)))) (by decide +kernel)
private theorem p10105476467 : Nat.Prime 10105476467 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (23, 1), (103, 1), (2132857, 1)]) (.cons p2 (.cons p23 (.cons p103 (.cons p2132857 .nil)))) (by decide +kernel)
private theorem p229 : Nat.Prime 229 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p19 .nil))) (by decide +kernel)
private theorem p827 : Nat.Prime 827 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (59, 1)]) (.cons p2 (.cons p7 (.cons p59 .nil))) (by decide +kernel)
private theorem p10105476881 : Nat.Prime 10105476881 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (5, 1), (23, 1), (29, 1), (229, 1), (827, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p29 (.cons p229 (.cons p827 .nil)))))) (by decide +kernel)
private theorem row25130 : Covered 25130 25131 :=
  one (certified_pair (j:=25130) (d:=207) p10105476467 p10105476881 (by decide +kernel))
private theorem p149 : Nat.Prime 149 :=
  certified_prime (a:=2) (f:=[(2, 2), (37, 1)]) (.cons p2 (.cons p37 .nil)) (by decide +kernel)
private theorem p1193 : Nat.Prime 1193 :=
  certified_prime (a:=3) (f:=[(2, 3), (149, 1)]) (.cons p2 (.cons p149 .nil)) (by decide +kernel)
private theorem p100213 : Nat.Prime 100213 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (1193, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1193 .nil)))) (by decide +kernel)
private theorem p38281367 : Nat.Prime 38281367 :=
  certified_prime (a:=5) (f:=[(2, 1), (191, 1), (100213, 1)]) (.cons p2 (.cons p191 (.cons p100213 .nil))) (by decide +kernel)
private theorem p10106280889 : Nat.Prime 10106280889 :=
  certified_prime_with_fuel (fuel:=34) (a:=23) (f:=[(2, 3), (3, 1), (11, 1), (38281367, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p38281367 .nil)))) (by decide +kernel)
private theorem p1117 : Nat.Prime 1117 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p1684380151 : Nat.Prime 1684380151 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (5, 2), (1117, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1117 .nil)))) (by decide +kernel)
private theorem p10106280907 : Nat.Prime 10106280907 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (1684380151, 1)]) (.cons p2 (.cons p3 (.cons p1684380151 .nil))) (by decide +kernel)
private theorem row25131 : Covered 25131 25132 :=
  one (certified_pair (j:=25131) (d:=9) p10106280889 p10106280907 (by decide +kernel))
private theorem p389 : Nat.Prime 389 :=
  certified_prime (a:=2) (f:=[(2, 2), (97, 1)]) (.cons p2 (.cons p97 .nil)) (by decide +kernel)
private theorem p6823 : Nat.Prime 6823 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (379, 1)]) (.cons p2 (.cons p3 (.cons p379 .nil))) (by decide +kernel)
private theorem p109169 : Nat.Prime 109169 :=
  certified_prime (a:=3) (f:=[(2, 4), (6823, 1)]) (.cons p2 (.cons p6823 .nil)) (by decide +kernel)
private theorem p10107084359 : Nat.Prime 10107084359 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (7, 1), (17, 1), (389, 1), (109169, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p389 (.cons p109169 .nil))))) (by decide +kernel)
private theorem p311 : Nat.Prime 311 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (31, 1)]) (.cons p2 (.cons p5 (.cons p31 .nil))) (by decide +kernel)
private theorem p6999367 : Nat.Prime 6999367 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 2), (31, 1), (311, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p31 (.cons p311 .nil))))) (by decide +kernel)
private theorem p10107085949 : Nat.Prime 10107085949 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (19, 2), (6999367, 1)]) (.cons p2 (.cons p19 (.cons p6999367 .nil))) (by decide +kernel)
private theorem row25132 : Covered 25132 25133 :=
  one (certified_pair (j:=25132) (d:=795) p10107084359 p10107085949 (by decide +kernel))
private theorem p1609 : Nat.Prime 1609 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p67 .nil))) (by decide +kernel)
private theorem p4931 : Nat.Prime 4931 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (17, 1), (29, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p29 .nil)))) (by decide +kernel)
private theorem p10107889247 : Nat.Prime 10107889247 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 2), (13, 1), (1609, 1), (4931, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p1609 (.cons p4931 .nil))))) (by decide +kernel)
private theorem p853 : Nat.Prime 853 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p71 .nil))) (by decide +kernel)
private theorem p7351 : Nat.Prime 7351 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 2), (7, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p10107889637 : Nat.Prime 10107889637 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (13, 1), (31, 1), (853, 1), (7351, 1)]) (.cons p2 (.cons p13 (.cons p31 (.cons p853 (.cons p7351 .nil))))) (by decide +kernel)
private theorem row25133 : Covered 25133 25134 :=
  one (certified_pair (j:=25133) (d:=195) p10107889247 p10107889637 (by decide +kernel))
private theorem p567649 : Nat.Prime 567649 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 5), (73, 1)]) (.cons p2 (.cons p3 (.cons p73 .nil))) (by decide +kernel)
private theorem p421195559 : Nat.Prime 421195559 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (53, 1), (567649, 1)]) (.cons p2 (.cons p7 (.cons p53 (.cons p567649 .nil)))) (by decide +kernel)
private theorem p10108693417 : Nat.Prime 10108693417 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (3, 1), (421195559, 1)]) (.cons p2 (.cons p3 (.cons p421195559 .nil))) (by decide +kernel)
private theorem p239 : Nat.Prime 239 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p7 (.cons p17 .nil))) (by decide +kernel)
private theorem p3347 : Nat.Prime 3347 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (239, 1)]) (.cons p2 (.cons p7 (.cons p239 .nil))) (by decide +kernel)
private theorem p568991 : Nat.Prime 568991 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (17, 1), (3347, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p3347 .nil)))) (by decide +kernel)
private theorem p10108694107 : Nat.Prime 10108694107 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 3), (7, 1), (47, 1), (568991, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p47 (.cons p568991 .nil))))) (by decide +kernel)
private theorem row25134 : Covered 25134 25135 :=
  one (certified_pair (j:=25134) (d:=345) p10108693417 p10108694107 (by decide +kernel))
private theorem p677 : Nat.Prime 677 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 2)]) (.cons p2 (.cons p13 .nil)) (by decide +kernel)
private theorem p5417 : Nat.Prime 5417 :=
  certified_prime (a:=3) (f:=[(2, 3), (677, 1)]) (.cons p2 (.cons p677 .nil)) (by decide +kernel)
private theorem p10109497919 : Nat.Prime 10109497919 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (13, 1), (179, 1), (401, 1), (5417, 1)]) (.cons p2 (.cons p13 (.cons p179 (.cons p401 (.cons p5417 .nil))))) (by decide +kernel)
private theorem p15319 : Nat.Prime 15319 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (23, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p37 .nil)))) (by decide +kernel)
private theorem p10109498309 : Nat.Prime 10109498309 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 2), (7, 3), (13, 1), (37, 1), (15319, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p37 (.cons p15319 .nil))))) (by decide +kernel)
private theorem row25135 : Covered 25135 25136 :=
  one (certified_pair (j:=25135) (d:=195) p10109497919 p10109498309 (by decide +kernel))
private theorem p1398769 : Nat.Prime 1398769 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 1), (7, 1), (23, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 (.cons p181 .nil))))) (by decide +kernel)
private theorem p10110302333 : Nat.Prime 10110302333 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (13, 1), (139, 1), (1398769, 1)]) (.cons p2 (.cons p13 (.cons p139 (.cons p1398769 .nil)))) (by decide +kernel)
private theorem p510931 : Nat.Prime 510931 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (7, 1), (811, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p811 .nil))))) (by decide +kernel)
private theorem p297361843 : Nat.Prime 297361843 :=
  certified_prime (a:=19) (f:=[(2, 1), (3, 1), (97, 1), (510931, 1)]) (.cons p2 (.cons p3 (.cons p97 (.cons p510931 .nil)))) (by decide +kernel)
private theorem p10110302663 : Nat.Prime 10110302663 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (17, 1), (297361843, 1)]) (.cons p2 (.cons p17 (.cons p297361843 .nil))) (by decide +kernel)
private theorem row25136 : Covered 25136 25137 :=
  one (certified_pair (j:=25136) (d:=165) p10110302333 p10110302663 (by decide +kernel))
private theorem p431 : Nat.Prime 431 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p43 .nil))) (by decide +kernel)
private theorem p863 : Nat.Prime 863 :=
  certified_prime (a:=5) (f:=[(2, 1), (431, 1)]) (.cons p2 (.cons p431 .nil)) (by decide +kernel)
private theorem p5743 : Nat.Prime 5743 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 2), (11, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p29 .nil)))) (by decide +kernel)
private theorem p22973 : Nat.Prime 22973 :=
  certified_prime (a:=2) (f:=[(2, 2), (5743, 1)]) (.cons p2 (.cons p5743 .nil)) (by decide +kernel)
private theorem p10111106491 : Nat.Prime 10111106491 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (17, 1), (863, 1), (22973, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p863 (.cons p22973 .nil)))))) (by decide +kernel)
private theorem p227 : Nat.Prime 227 :=
  certified_prime (a:=2) (f:=[(2, 1), (113, 1)]) (.cons p2 (.cons p113 .nil)) (by decide +kernel)
private theorem p201577 : Nat.Prime 201577 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (37, 1), (227, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p227 .nil)))) (by decide +kernel)
private theorem p2015771 : Nat.Prime 2015771 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (201577, 1)]) (.cons p2 (.cons p5 (.cons p201577 .nil))) (by decide +kernel)
private theorem p10111107337 : Nat.Prime 10111107337 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (3, 1), (11, 1), (19, 1), (2015771, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p19 (.cons p2015771 .nil))))) (by decide +kernel)
private theorem row25137 : Covered 25137 25138 :=
  one (certified_pair (j:=25137) (d:=423) p10111106491 p10111107337 (by decide +kernel))
private theorem p3251 : Nat.Prime 3251 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 3), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p12639889 : Nat.Prime 12639889 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 5), (3251, 1)]) (.cons p2 (.cons p3 (.cons p3251 .nil))) (by decide +kernel)
private theorem p126398891 : Nat.Prime 126398891 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (12639889, 1)]) (.cons p2 (.cons p5 (.cons p12639889 .nil))) (by decide +kernel)
private theorem p10111911281 : Nat.Prime 10111911281 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (5, 1), (126398891, 1)]) (.cons p2 (.cons p5 (.cons p126398891 .nil))) (by decide +kernel)
private theorem p121889 : Nat.Prime 121889 :=
  certified_prime (a:=3) (f:=[(2, 5), (13, 1), (293, 1)]) (.cons p2 (.cons p13 (.cons p293 .nil))) (by decide +kernel)
private theorem p5055955721 : Nat.Prime 5055955721 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 3), (5, 1), (17, 1), (61, 1), (121889, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p61 (.cons p121889 .nil))))) (by decide +kernel)
private theorem p10111911443 : Nat.Prime 10111911443 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5055955721, 1)]) (.cons p2 (.cons p5055955721 .nil)) (by decide +kernel)
private theorem row25138 : Covered 25138 25139 :=
  one (certified_pair (j:=25138) (d:=81) p10111911281 p10111911443 (by decide +kernel))
private theorem p151 : Nat.Prime 151 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p2341 : Nat.Prime 2341 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 2), (5, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p224737 : Nat.Prime 224737 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 1), (2341, 1)]) (.cons p2 (.cons p3 (.cons p2341 .nil))) (by decide +kernel)
private theorem p10112715527 : Nat.Prime 10112715527 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 1), (149, 1), (151, 1), (224737, 1)]) (.cons p2 (.cons p149 (.cons p151 (.cons p224737 .nil)))) (by decide +kernel)
private theorem p1759 : Nat.Prime 1759 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (293, 1)]) (.cons p2 (.cons p3 (.cons p293 .nil))) (by decide +kernel)
private theorem p2528179039 : Nat.Prime 2528179039 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (7, 1), (11, 1), (17, 1), (61, 1), (1759, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p17 (.cons p61 (.cons p1759 .nil))))))) (by decide +kernel)
private theorem p10112716157 : Nat.Prime 10112716157 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (2528179039, 1)]) (.cons p2 (.cons p2528179039 .nil)) (by decide +kernel)
private theorem row25139 : Covered 25139 25140 :=
  one (certified_pair (j:=25139) (d:=315) p10112715527 p10112716157 (by decide +kernel))
private theorem p1532351 : Nat.Prime 1532351 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 2), (19, 1), (1613, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p1613 .nil)))) (by decide +kernel)
private theorem p3064703 : Nat.Prime 3064703 :=
  certified_prime (a:=5) (f:=[(2, 1), (1532351, 1)]) (.cons p2 (.cons p1532351 .nil)) (by decide +kernel)
private theorem p337117331 : Nat.Prime 337117331 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (3064703, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p3064703 .nil)))) (by decide +kernel)
private theorem p10113519931 : Nat.Prime 10113519931 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (337117331, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p337117331 .nil)))) (by decide +kernel)
private theorem p2417 : Nat.Prime 2417 :=
  certified_prime (a:=3) (f:=[(2, 4), (151, 1)]) (.cons p2 (.cons p151 .nil)) (by decide +kernel)
private theorem p174347 : Nat.Prime 174347 :=
  certified_prime (a:=2) (f:=[(2, 1), (179, 1), (487, 1)]) (.cons p2 (.cons p179 (.cons p487 .nil))) (by decide +kernel)
private theorem p10113520777 : Nat.Prime 10113520777 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (3, 1), (2417, 1), (174347, 1)]) (.cons p2 (.cons p3 (.cons p2417 (.cons p174347 .nil)))) (by decide +kernel)
private theorem row25140 : Covered 25140 25141 :=
  one (certified_pair (j:=25140) (d:=423) p10113519931 p10113520777 (by decide +kernel))
private theorem p1601 : Nat.Prime 1601 :=
  certified_prime (a:=3) (f:=[(2, 6), (5, 2)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p3203 : Nat.Prime 3203 :=
  certified_prime (a:=2) (f:=[(2, 1), (1601, 1)]) (.cons p2 (.cons p1601 .nil)) (by decide +kernel)
private theorem p733 : Nat.Prime 733 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p61 .nil))) (by decide +kernel)
private theorem p1578883 : Nat.Prime 1578883 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (359, 1), (733, 1)]) (.cons p2 (.cons p3 (.cons p359 (.cons p733 .nil)))) (by decide +kernel)
private theorem p10114324499 : Nat.Prime 10114324499 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3203, 1), (1578883, 1)]) (.cons p2 (.cons p3203 (.cons p1578883 .nil))) (by decide +kernel)
private theorem p4139 : Nat.Prime 4139 :=
  certified_prime (a:=2) (f:=[(2, 1), (2069, 1)]) (.cons p2 (.cons p2069 .nil)) (by decide +kernel)
private theorem p152729 : Nat.Prime 152729 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (1123, 1)]) (.cons p2 (.cons p17 (.cons p1123 .nil))) (by decide +kernel)
private theorem p10114325297 : Nat.Prime 10114325297 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (4139, 1), (152729, 1)]) (.cons p2 (.cons p4139 (.cons p152729 .nil))) (by decide +kernel)
private theorem row25141 : Covered 25141 25142 :=
  one (certified_pair (j:=25141) (d:=399) p10114324499 p10114325297 (by decide +kernel))
private theorem p1409 : Nat.Prime 1409 :=
  certified_prime (a:=3) (f:=[(2, 7), (11, 1)]) (.cons p2 (.cons p11 .nil)) (by decide +kernel)
private theorem p39883 : Nat.Prime 39883 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 2), (23, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p23 .nil)))) (by decide +kernel)
private theorem p3589471 : Nat.Prime 3589471 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (39883, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p39883 .nil)))) (by decide +kernel)
private theorem p10115129279 : Nat.Prime 10115129279 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 1), (1409, 1), (3589471, 1)]) (.cons p2 (.cons p1409 (.cons p3589471 .nil))) (by decide +kernel)
private theorem p109471 : Nat.Prime 109471 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (41, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 (.cons p89 .nil))))) (by decide +kernel)
private theorem p1094711 : Nat.Prime 1094711 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (109471, 1)]) (.cons p2 (.cons p5 (.cons p109471 .nil))) (by decide +kernel)
private theorem p361254631 : Nat.Prime 361254631 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (1094711, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p1094711 .nil))))) (by decide +kernel)
private theorem p10115129669 : Nat.Prime 10115129669 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (361254631, 1)]) (.cons p2 (.cons p7 (.cons p361254631 .nil))) (by decide +kernel)
private theorem row25142 : Covered 25142 25143 :=
  one (certified_pair (j:=25142) (d:=195) p10115129279 p10115129669 (by decide +kernel))
private theorem p773 : Nat.Prime 773 :=
  certified_prime (a:=2) (f:=[(2, 2), (193, 1)]) (.cons p2 (.cons p193 .nil)) (by decide +kernel)
private theorem p13275503 : Nat.Prime 13275503 :=
  certified_prime (a:=5) (f:=[(2, 1), (31, 1), (277, 1), (773, 1)]) (.cons p2 (.cons p31 (.cons p277 (.cons p773 .nil)))) (by decide +kernel)
private theorem p10115933287 : Nat.Prime 10115933287 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (127, 1), (13275503, 1)]) (.cons p2 (.cons p3 (.cons p127 (.cons p13275503 .nil)))) (by decide +kernel)
private theorem p22877 : Nat.Prime 22877 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (19, 1), (43, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p43 .nil)))) (by decide +kernel)
private theorem p10115934877 : Nat.Prime 10115934877 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 2), (3, 2), (71, 1), (173, 1), (22877, 1)]) (.cons p2 (.cons p3 (.cons p71 (.cons p173 (.cons p22877 .nil))))) (by decide +kernel)
private theorem row25143 : Covered 25143 25144 :=
  one (certified_pair (j:=25143) (d:=795) p10115933287 p10115934877 (by decide +kernel))
private theorem p27539 : Nat.Prime 27539 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (281, 1)]) (.cons p2 (.cons p7 (.cons p281 .nil))) (by decide +kernel)
private theorem p881249 : Nat.Prime 881249 :=
  certified_prime (a:=3) (f:=[(2, 5), (27539, 1)]) (.cons p2 (.cons p27539 .nil)) (by decide +kernel)
private theorem p10116738521 : Nat.Prime 10116738521 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 3), (5, 1), (7, 1), (41, 1), (881249, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p41 (.cons p881249 .nil))))) (by decide +kernel)
private theorem p1051 : Nat.Prime 1051 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p1453 : Nat.Prime 1453 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 2)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p8719 : Nat.Prime 8719 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1453, 1)]) (.cons p2 (.cons p3 (.cons p1453 .nil))) (by decide +kernel)
private theorem p209257 : Nat.Prime 209257 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (8719, 1)]) (.cons p2 (.cons p3 (.cons p8719 .nil))) (by decide +kernel)
private theorem p10116738923 : Nat.Prime 10116738923 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (23, 1), (1051, 1), (209257, 1)]) (.cons p2 (.cons p23 (.cons p1051 (.cons p209257 .nil)))) (by decide +kernel)
private theorem row25144 : Covered 25144 25145 :=
  one (certified_pair (j:=25144) (d:=201) p10116738521 p10116738923 (by decide +kernel))
private theorem p7641649 : Nat.Prime 7641649 :=
  certified_prime (a:=39) (f:=[(2, 4), (3, 3), (7, 2), (19, 2)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 .nil)))) (by decide +kernel)
private theorem p10117543277 : Nat.Prime 10117543277 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (331, 1), (7641649, 1)]) (.cons p2 (.cons p331 (.cons p7641649 .nil))) (by decide +kernel)
private theorem p94583 : Nat.Prime 94583 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 2), (131, 1)]) (.cons p2 (.cons p19 (.cons p131 .nil))) (by decide +kernel)
private theorem p10117543511 : Nat.Prime 10117543511 :=
  certified_prime_with_fuel (fuel:=34) (a:=23) (f:=[(2, 1), (5, 1), (19, 1), (563, 1), (94583, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p563 (.cons p94583 .nil))))) (by decide +kernel)
private theorem row25145 : Covered 25145 25146 :=
  one (certified_pair (j:=25145) (d:=117) p10117543277 p10117543511 (by decide +kernel))
private theorem p9349 : Nat.Prime 9349 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (19, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p41 .nil)))) (by decide +kernel)
private theorem p90191 : Nat.Prime 90191 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (29, 1), (311, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p311 .nil)))) (by decide +kernel)
private theorem p10118347909 : Nat.Prime 10118347909 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 2), (3, 1), (9349, 1), (90191, 1)]) (.cons p2 (.cons p3 (.cons p9349 (.cons p90191 .nil)))) (by decide +kernel)
private theorem p857 : Nat.Prime 857 :=
  certified_prime (a:=3) (f:=[(2, 3), (107, 1)]) (.cons p2 (.cons p107 .nil)) (by decide +kernel)
private theorem p3542839 : Nat.Prime 3542839 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (53, 1), (857, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p53 (.cons p857 .nil))))) (by decide +kernel)
private theorem p99199493 : Nat.Prime 99199493 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (3542839, 1)]) (.cons p2 (.cons p7 (.cons p3542839 .nil))) (by decide +kernel)
private theorem p10118348287 : Nat.Prime 10118348287 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (99199493, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p99199493 .nil)))) (by decide +kernel)
private theorem row25146 : Covered 25146 25147 :=
  one (certified_pair (j:=25146) (d:=189) p10118347909 p10118348287 (by decide +kernel))
private theorem p2143 : Nat.Prime 2143 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p62131 : Nat.Prime 62131 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (19, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p109 .nil))))) (by decide +kernel)
private theorem p10119151709 : Nat.Prime 10119151709 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (19, 1), (2143, 1), (62131, 1)]) (.cons p2 (.cons p19 (.cons p2143 (.cons p62131 .nil)))) (by decide +kernel)
private theorem p223 : Nat.Prime 223 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p37 .nil))) (by decide +kernel)
private theorem p409 : Nat.Prime 409 :=
  certified_prime (a:=21) (f:=[(2, 3), (3, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p4091 : Nat.Prime 4091 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (409, 1)]) (.cons p2 (.cons p5 (.cons p409 .nil))) (by decide +kernel)
private theorem p5059576979 : Nat.Prime 5059576979 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (47, 1), (59, 1), (223, 1), (4091, 1)]) (.cons p2 (.cons p47 (.cons p59 (.cons p223 (.cons p4091 .nil))))) (by decide +kernel)
private theorem p10119153959 : Nat.Prime 10119153959 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 1), (5059576979, 1)]) (.cons p2 (.cons p5059576979 .nil)) (by decide +kernel)
private theorem row25147 : Covered 25147 25148 :=
  one (certified_pair (j:=25147) (d:=1125) p10119151709 p10119153959 (by decide +kernel))
private theorem p59833 : Nat.Prime 59833 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (277, 1)]) (.cons p2 (.cons p3 (.cons p277 .nil))) (by decide +kernel)
private theorem p239333 : Nat.Prime 239333 :=
  certified_prime (a:=2) (f:=[(2, 2), (59833, 1)]) (.cons p2 (.cons p59833 .nil)) (by decide +kernel)
private theorem p10119956573 : Nat.Prime 10119956573 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (11, 1), (31, 2), (239333, 1)]) (.cons p2 (.cons p11 (.cons p31 (.cons p239333 .nil)))) (by decide +kernel)
private theorem p607 : Nat.Prime 607 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p101 .nil))) (by decide +kernel)
private theorem p69467 : Nat.Prime 69467 :=
  certified_prime (a:=2) (f:=[(2, 1), (47, 1), (739, 1)]) (.cons p2 (.cons p47 (.cons p739 .nil))) (by decide +kernel)
private theorem p1667209 : Nat.Prime 1667209 :=
  certified_prime (a:=31) (f:=[(2, 3), (3, 1), (69467, 1)]) (.cons p2 (.cons p3 (.cons p69467 .nil))) (by decide +kernel)
private theorem p10119958631 : Nat.Prime 10119958631 :=
  certified_prime_with_fuel (fuel:=34) (a:=17) (f:=[(2, 1), (5, 1), (607, 1), (1667209, 1)]) (.cons p2 (.cons p5 (.cons p607 (.cons p1667209 .nil)))) (by decide +kernel)
private theorem row25148 : Covered 25148 25149 :=
  one (certified_pair (j:=25148) (d:=1029) p10119956573 p10119958631 (by decide +kernel))
private theorem p518057 : Nat.Prime 518057 :=
  certified_prime (a:=5) (f:=[(2, 3), (7, 1), (11, 1), (29, 2)]) (.cons p2 (.cons p7 (.cons p11 (.cons p29 .nil)))) (by decide +kernel)
private theorem p38336219 : Nat.Prime 38336219 :=
  certified_prime (a:=2) (f:=[(2, 1), (37, 1), (518057, 1)]) (.cons p2 (.cons p37 (.cons p518057 .nil))) (by decide +kernel)
private theorem p10120761817 : Nat.Prime 10120761817 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (3, 1), (11, 1), (38336219, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p38336219 .nil)))) (by decide +kernel)
private theorem p911 : Nat.Prime 911 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p1823 : Nat.Prime 1823 :=
  certified_prime (a:=5) (f:=[(2, 1), (911, 1)]) (.cons p2 (.cons p911 .nil)) (by decide +kernel)
private theorem p10939 : Nat.Prime 10939 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1823, 1)]) (.cons p2 (.cons p3 (.cons p1823 .nil))) (by decide +kernel)
private theorem p56226461 : Nat.Prime 56226461 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (257, 1), (10939, 1)]) (.cons p2 (.cons p5 (.cons p257 (.cons p10939 .nil)))) (by decide +kernel)
private theorem p1686793831 : Nat.Prime 1686793831 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (56226461, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p56226461 .nil)))) (by decide +kernel)
private theorem p10120762987 : Nat.Prime 10120762987 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (1686793831, 1)]) (.cons p2 (.cons p3 (.cons p1686793831 .nil))) (by decide +kernel)
private theorem row25149 : Covered 25149 25150 :=
  one (certified_pair (j:=25149) (d:=585) p10120761817 p10120762987 (by decide +kernel))
private theorem p9461 : Nat.Prime 9461 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (11, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p43 .nil)))) (by decide +kernel)
private theorem p10121567021 : Nat.Prime 10121567021 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (149, 1), (359, 1), (9461, 1)]) (.cons p2 (.cons p5 (.cons p149 (.cons p359 (.cons p9461 .nil))))) (by decide +kernel)
private theorem p2441 : Nat.Prime 2441 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (61, 1)]) (.cons p2 (.cons p5 (.cons p61 .nil))) (by decide +kernel)
private theorem p54559 : Nat.Prime 54559 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (433, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p433 .nil)))) (by decide +kernel)
private theorem p5060783723 : Nat.Prime 5060783723 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (19, 1), (2441, 1), (54559, 1)]) (.cons p2 (.cons p19 (.cons p2441 (.cons p54559 .nil)))) (by decide +kernel)
private theorem p10121567447 : Nat.Prime 10121567447 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (5060783723, 1)]) (.cons p2 (.cons p5060783723 .nil)) (by decide +kernel)
private theorem row25150 : Covered 25150 25151 :=
  one (certified_pair (j:=25150) (d:=213) p10121567021 p10121567447 (by decide +kernel))
private theorem p6871 : Nat.Prime 6871 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (229, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p229 .nil)))) (by decide +kernel)
private theorem p687101 : Nat.Prime 687101 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (6871, 1)]) (.cons p2 (.cons p5 (.cons p6871 .nil))) (by decide +kernel)
private theorem p10122371933 : Nat.Prime 10122371933 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (29, 1), (127, 1), (687101, 1)]) (.cons p2 (.cons p29 (.cons p127 (.cons p687101 .nil)))) (by decide +kernel)
private theorem p3083 : Nat.Prime 3083 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (67, 1)]) (.cons p2 (.cons p23 (.cons p67 .nil))) (by decide +kernel)
private theorem p505613 : Nat.Prime 505613 :=
  certified_prime (a:=2) (f:=[(2, 2), (41, 1), (3083, 1)]) (.cons p2 (.cons p41 (.cons p3083 .nil))) (by decide +kernel)
private theorem p5061186131 : Nat.Prime 5061186131 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (5, 1), (7, 1), (11, 1), (13, 1), (505613, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p13 (.cons p505613 .nil)))))) (by decide +kernel)
private theorem p10122372263 : Nat.Prime 10122372263 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (5061186131, 1)]) (.cons p2 (.cons p5061186131 .nil)) (by decide +kernel)
private theorem row25151 : Covered 25151 25152 :=
  one (certified_pair (j:=25151) (d:=165) p10122371933 p10122372263 (by decide +kernel))
private theorem p541 : Nat.Prime 541 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p187466239 : Nat.Prime 187466239 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 5), (23, 1), (31, 1), (541, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p31 (.cons p541 .nil))))) (by decide +kernel)
private theorem p10123176907 : Nat.Prime 10123176907 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 3), (187466239, 1)]) (.cons p2 (.cons p3 (.cons p187466239 .nil))) (by decide +kernel)
private theorem p2273 : Nat.Prime 2273 :=
  certified_prime (a:=3) (f:=[(2, 5), (71, 1)]) (.cons p2 (.cons p71 .nil)) (by decide +kernel)
private theorem p4547 : Nat.Prime 4547 :=
  certified_prime (a:=2) (f:=[(2, 1), (2273, 1)]) (.cons p2 (.cons p2273 .nil)) (by decide +kernel)
private theorem p27283 : Nat.Prime 27283 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (4547, 1)]) (.cons p2 (.cons p3 (.cons p4547 .nil))) (by decide +kernel)
private theorem p109133 : Nat.Prime 109133 :=
  certified_prime (a:=2) (f:=[(2, 2), (27283, 1)]) (.cons p2 (.cons p27283 .nil)) (by decide +kernel)
private theorem p10123177081 : Nat.Prime 10123177081 :=
  certified_prime_with_fuel (fuel:=34) (a:=14) (f:=[(2, 3), (3, 1), (5, 1), (773, 1), (109133, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p773 (.cons p109133 .nil))))) (by decide +kernel)
private theorem row25152 : Covered 25152 25153 :=
  one (certified_pair (j:=25152) (d:=87) p10123176907 p10123177081 (by decide +kernel))
private theorem p15233 : Nat.Prime 15233 :=
  certified_prime (a:=3) (f:=[(2, 7), (7, 1), (17, 1)]) (.cons p2 (.cons p7 (.cons p17 .nil))) (by decide +kernel)
private theorem p1310039 : Nat.Prime 1310039 :=
  certified_prime (a:=11) (f:=[(2, 1), (43, 1), (15233, 1)]) (.cons p2 (.cons p43 (.cons p15233 .nil))) (by decide +kernel)
private theorem p110043277 : Nat.Prime 110043277 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (1310039, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1310039 .nil)))) (by decide +kernel)
private theorem p5061990743 : Nat.Prime 5061990743 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (23, 1), (110043277, 1)]) (.cons p2 (.cons p23 (.cons p110043277 .nil))) (by decide +kernel)
private theorem p10123981487 : Nat.Prime 10123981487 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (5061990743, 1)]) (.cons p2 (.cons p5061990743 .nil)) (by decide +kernel)
private theorem p149533 : Nat.Prime 149533 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (17, 1), (733, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p733 .nil)))) (by decide +kernel)
private theorem p81645019 : Nat.Prime 81645019 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (7, 1), (13, 1), (149533, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p149533 .nil))))) (by decide +kernel)
private theorem p10123982357 : Nat.Prime 10123982357 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (31, 1), (81645019, 1)]) (.cons p2 (.cons p31 (.cons p81645019 .nil))) (by decide +kernel)
private theorem row25153 : Covered 25153 25154 :=
  one (certified_pair (j:=25153) (d:=435) p10123981487 p10123982357 (by decide +kernel))
private theorem p1223 : Nat.Prime 1223 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (47, 1)]) (.cons p2 (.cons p13 (.cons p47 .nil))) (by decide +kernel)
private theorem p103314149 : Nat.Prime 103314149 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (431, 1), (1223, 1)]) (.cons p2 (.cons p7 (.cons p431 (.cons p1223 .nil)))) (by decide +kernel)
private theorem p10124786603 : Nat.Prime 10124786603 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 2), (103314149, 1)]) (.cons p2 (.cons p7 (.cons p103314149 .nil))) (by decide +kernel)
private theorem p461 : Nat.Prime 461 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p23 .nil))) (by decide +kernel)
private theorem p2767 : Nat.Prime 2767 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (461, 1)]) (.cons p2 (.cons p3 (.cons p461 .nil))) (by decide +kernel)
private theorem p4775843 : Nat.Prime 4775843 :=
  certified_prime (a:=2) (f:=[(2, 1), (863, 1), (2767, 1)]) (.cons p2 (.cons p863 (.cons p2767 .nil))) (by decide +kernel)
private theorem p10124787161 : Nat.Prime 10124787161 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 1), (53, 1), (4775843, 1)]) (.cons p2 (.cons p5 (.cons p53 (.cons p4775843 .nil)))) (by decide +kernel)
private theorem row25154 : Covered 25154 25155 :=
  one (certified_pair (j:=25154) (d:=279) p10124786603 p10124787161 (by decide +kernel))
private theorem p5701 : Nat.Prime 5701 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 2), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p10125591709 : Nat.Prime 10125591709 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 2), (3, 1), (283, 1), (523, 1), (5701, 1)]) (.cons p2 (.cons p3 (.cons p283 (.cons p523 (.cons p5701 .nil))))) (by decide +kernel)
private theorem p2833 : Nat.Prime 2833 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p59 .nil))) (by decide +kernel)
private theorem p45329 : Nat.Prime 45329 :=
  certified_prime (a:=3) (f:=[(2, 4), (2833, 1)]) (.cons p2 (.cons p2833 .nil)) (by decide +kernel)
private theorem p562532891 : Nat.Prime 562532891 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (17, 1), (73, 1), (45329, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p73 (.cons p45329 .nil))))) (by decide +kernel)
private theorem p10125592039 : Nat.Prime 10125592039 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (562532891, 1)]) (.cons p2 (.cons p3 (.cons p562532891 .nil))) (by decide +kernel)
private theorem row25155 : Covered 25155 25156 :=
  one (certified_pair (j:=25155) (d:=165) p10125591709 p10125592039 (by decide +kernel))
private theorem p4241 : Nat.Prime 4241 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (53, 1)]) (.cons p2 (.cons p5 (.cons p53 .nil))) (by decide +kernel)
private theorem p2551 : Nat.Prime 2551 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 2), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p1193869 : Nat.Prime 1193869 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (13, 1), (2551, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p2551 .nil)))) (by decide +kernel)
private theorem p10126396859 : Nat.Prime 10126396859 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (4241, 1), (1193869, 1)]) (.cons p2 (.cons p4241 (.cons p1193869 .nil))) (by decide +kernel)
private theorem p213349 : Nat.Prime 213349 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (23, 1), (773, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p773 .nil)))) (by decide +kernel)
private theorem p10126396937 : Nat.Prime 10126396937 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (17, 1), (349, 1), (213349, 1)]) (.cons p2 (.cons p17 (.cons p349 (.cons p213349 .nil)))) (by decide +kernel)
private theorem row25156 : Covered 25156 25157 :=
  one (certified_pair (j:=25156) (d:=39) p10126396859 p10126396937 (by decide +kernel))
private theorem p503 : Nat.Prime 503 :=
  certified_prime (a:=5) (f:=[(2, 1), (251, 1)]) (.cons p2 (.cons p251 .nil)) (by decide +kernel)
private theorem p443 : Nat.Prime 443 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (17, 1)]) (.cons p2 (.cons p13 (.cons p17 .nil))) (by decide +kernel)
private theorem p218843 : Nat.Prime 218843 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (19, 1), (443, 1)]) (.cons p2 (.cons p13 (.cons p19 (.cons p443 .nil)))) (by decide +kernel)
private theorem p437687 : Nat.Prime 437687 :=
  certified_prime (a:=5) (f:=[(2, 1), (218843, 1)]) (.cons p2 (.cons p218843 .nil)) (by decide +kernel)
private theorem p10127201807 : Nat.Prime 10127201807 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (23, 1), (503, 1), (437687, 1)]) (.cons p2 (.cons p23 (.cons p503 (.cons p437687 .nil)))) (by decide +kernel)
private theorem p8837 : Nat.Prime 8837 :=
  certified_prime (a:=2) (f:=[(2, 2), (47, 2)]) (.cons p2 (.cons p47 .nil)) (by decide +kernel)
private theorem p101272021 : Nat.Prime 101272021 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (191, 1), (8837, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p191 (.cons p8837 .nil))))) (by decide +kernel)
private theorem p10127202101 : Nat.Prime 10127202101 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 2), (5, 2), (101272021, 1)]) (.cons p2 (.cons p5 (.cons p101272021 .nil))) (by decide +kernel)
private theorem row25157 : Covered 25157 25158 :=
  one (certified_pair (j:=25157) (d:=147) p10127201807 p10127202101 (by decide +kernel))
private theorem p108791 : Nat.Prime 108791 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (11, 1), (23, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p23 (.cons p43 .nil))))) (by decide +kernel)
private theorem p10128006937 : Nat.Prime 10128006937 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (3, 3), (431, 1), (108791, 1)]) (.cons p2 (.cons p3 (.cons p431 (.cons p108791 .nil)))) (by decide +kernel)
private theorem p5197 : Nat.Prime 5197 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (433, 1)]) (.cons p2 (.cons p3 (.cons p433 .nil))) (by decide +kernel)
private theorem p10128007147 : Nat.Prime 10128007147 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (379, 1), (857, 1), (5197, 1)]) (.cons p2 (.cons p3 (.cons p379 (.cons p857 (.cons p5197 .nil))))) (by decide +kernel)
private theorem row25158 : Covered 25158 25159 :=
  one (certified_pair (j:=25158) (d:=105) p10128006937 p10128007147 (by decide +kernel))
private theorem p7079 : Nat.Prime 7079 :=
  certified_prime (a:=7) (f:=[(2, 1), (3539, 1)]) (.cons p2 (.cons p3539 .nil)) (by decide +kernel)
private theorem p56633 : Nat.Prime 56633 :=
  certified_prime (a:=3) (f:=[(2, 3), (7079, 1)]) (.cons p2 (.cons p7079 .nil)) (by decide +kernel)
private theorem p10128812051 : Nat.Prime 10128812051 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 2), (7, 2), (73, 1), (56633, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p73 (.cons p56633 .nil))))) (by decide +kernel)
private theorem p596093 : Nat.Prime 596093 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (61, 1), (349, 1)]) (.cons p2 (.cons p7 (.cons p61 (.cons p349 .nil)))) (by decide +kernel)
private theorem p633050767 : Nat.Prime 633050767 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (59, 1), (596093, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p596093 .nil)))) (by decide +kernel)
private theorem p10128812273 : Nat.Prime 10128812273 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (633050767, 1)]) (.cons p2 (.cons p633050767 .nil)) (by decide +kernel)
private theorem row25159 : Covered 25159 25160 :=
  one (certified_pair (j:=25159) (d:=111) p10128812051 p10128812273 (by decide +kernel))
private theorem p599 : Nat.Prime 599 :=
  certified_prime (a:=7) (f:=[(2, 1), (13, 1), (23, 1)]) (.cons p2 (.cons p13 (.cons p23 .nil))) (by decide +kernel)
private theorem p361772041 : Nat.Prime 361772041 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 1), (7, 1), (599, 1), (719, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p599 (.cons p719 .nil)))))) (by decide +kernel)
private theorem p10129617149 : Nat.Prime 10129617149 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (361772041, 1)]) (.cons p2 (.cons p7 (.cons p361772041 .nil))) (by decide +kernel)
private theorem p1037233 : Nat.Prime 1037233 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 3), (7, 4)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p10129617479 : Nat.Prime 10129617479 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (19, 1), (257, 1), (1037233, 1)]) (.cons p2 (.cons p19 (.cons p257 (.cons p1037233 .nil)))) (by decide +kernel)
private theorem row25160 : Covered 25160 25161 :=
  one (certified_pair (j:=25160) (d:=165) p10129617149 p10129617479 (by decide +kernel))
private theorem p197 : Nat.Prime 197 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p32309 : Nat.Prime 32309 :=
  certified_prime (a:=2) (f:=[(2, 2), (41, 1), (197, 1)]) (.cons p2 (.cons p41 (.cons p197 .nil))) (by decide +kernel)
private theorem p10130422333 : Nat.Prime 10130422333 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (17, 1), (29, 1), (53, 1), (32309, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p29 (.cons p53 (.cons p32309 .nil)))))) (by decide +kernel)
private theorem p8387 : Nat.Prime 8387 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (599, 1)]) (.cons p2 (.cons p7 (.cons p599 .nil))) (by decide +kernel)
private theorem p70350157 : Nat.Prime 70350157 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (233, 1), (8387, 1)]) (.cons p2 (.cons p3 (.cons p233 (.cons p8387 .nil)))) (by decide +kernel)
private theorem p281400629 : Nat.Prime 281400629 :=
  certified_prime (a:=2) (f:=[(2, 2), (70350157, 1)]) (.cons p2 (.cons p70350157 .nil)) (by decide +kernel)
private theorem p562801259 : Nat.Prime 562801259 :=
  certified_prime (a:=2) (f:=[(2, 1), (281400629, 1)]) (.cons p2 (.cons p281400629 .nil)) (by decide +kernel)
private theorem p10130422663 : Nat.Prime 10130422663 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (3, 2), (562801259, 1)]) (.cons p2 (.cons p3 (.cons p562801259 .nil))) (by decide +kernel)
private theorem row25161 : Covered 25161 25162 :=
  one (certified_pair (j:=25161) (d:=165) p10130422333 p10130422663 (by decide +kernel))
private theorem p11133217 : Nat.Prime 11133217 :=
  certified_prime (a:=10) (f:=[(2, 5), (3, 2), (29, 1), (31, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p31 (.cons p43 .nil))))) (by decide +kernel)
private theorem p10131227471 : Nat.Prime 10131227471 :=
  certified_prime_with_fuel (fuel:=34) (a:=14) (f:=[(2, 1), (5, 1), (7, 1), (13, 1), (11133217, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p11133217 .nil))))) (by decide +kernel)
private theorem p761 : Nat.Prime 761 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (19, 1)]) (.cons p2 (.cons p5 (.cons p19 .nil))) (by decide +kernel)
private theorem p51749 : Nat.Prime 51749 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (761, 1)]) (.cons p2 (.cons p17 (.cons p761 .nil))) (by decide +kernel)
private theorem p724487 : Nat.Prime 724487 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (51749, 1)]) (.cons p2 (.cons p7 (.cons p51749 .nil))) (by decide +kernel)
private theorem p5795897 : Nat.Prime 5795897 :=
  certified_prime (a:=3) (f:=[(2, 3), (724487, 1)]) (.cons p2 (.cons p724487 .nil)) (by decide +kernel)
private theorem p10131227957 : Nat.Prime 10131227957 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (19, 1), (23, 1), (5795897, 1)]) (.cons p2 (.cons p19 (.cons p23 (.cons p5795897 .nil)))) (by decide +kernel)
private theorem row25162 : Covered 25162 25163 :=
  one (certified_pair (j:=25162) (d:=243) p10131227471 p10131227957 (by decide +kernel))
private theorem p421 : Nat.Prime 421 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p601 : Nat.Prime 601 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p169483 : Nat.Prime 169483 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (47, 1), (601, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p601 .nil)))) (by decide +kernel)
private theorem p10132032707 : Nat.Prime 10132032707 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (71, 1), (421, 1), (169483, 1)]) (.cons p2 (.cons p71 (.cons p421 (.cons p169483 .nil)))) (by decide +kernel)
private theorem p1423 : Nat.Prime 1423 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (79, 1)]) (.cons p2 (.cons p3 (.cons p79 .nil))) (by decide +kernel)
private theorem p111253 : Nat.Prime 111253 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (73, 1), (127, 1)]) (.cons p2 (.cons p3 (.cons p73 (.cons p127 .nil)))) (by decide +kernel)
private theorem p10132033217 : Nat.Prime 10132033217 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 6), (1423, 1), (111253, 1)]) (.cons p2 (.cons p1423 (.cons p111253 .nil))) (by decide +kernel)
private theorem row25163 : Covered 25163 25164 :=
  one (certified_pair (j:=25163) (d:=255) p10132032707 p10132033217 (by decide +kernel))
private theorem p168880633 : Nat.Prime 168880633 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (839, 1), (8387, 1)]) (.cons p2 (.cons p3 (.cons p839 (.cons p8387 .nil)))) (by decide +kernel)
private theorem p1688806331 : Nat.Prime 1688806331 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (168880633, 1)]) (.cons p2 (.cons p5 (.cons p168880633 .nil))) (by decide +kernel)
private theorem p10132837987 : Nat.Prime 10132837987 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (3, 1), (1688806331, 1)]) (.cons p2 (.cons p3 (.cons p1688806331 .nil))) (by decide +kernel)
private theorem p2081 : Nat.Prime 2081 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p10132838497 : Nat.Prime 10132838497 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 5), (3, 2), (11, 1), (29, 1), (53, 1), (2081, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p29 (.cons p53 (.cons p2081 .nil)))))) (by decide +kernel)
private theorem row25164 : Covered 25164 25165 :=
  one (certified_pair (j:=25164) (d:=255) p10132837987 p10132838497 (by decide +kernel))
private theorem p2797 : Nat.Prime 2797 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (233, 1)]) (.cons p2 (.cons p3 (.cons p233 .nil))) (by decide +kernel)
private theorem p253341073 : Nat.Prime 253341073 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 2), (17, 1), (37, 1), (2797, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p37 (.cons p2797 .nil))))) (by decide +kernel)
private theorem p10133642921 : Nat.Prime 10133642921 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 1), (253341073, 1)]) (.cons p2 (.cons p5 (.cons p253341073 .nil))) (by decide +kernel)
private theorem p5981 : Nat.Prime 5981 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (13, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p23 .nil)))) (by decide +kernel)
private theorem p619 : Nat.Prime 619 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p103 .nil))) (by decide +kernel)
private theorem p2477 : Nat.Prime 2477 :=
  certified_prime (a:=2) (f:=[(2, 2), (619, 1)]) (.cons p2 (.cons p619 .nil)) (by decide +kernel)
private theorem p44587 : Nat.Prime 44587 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (2477, 1)]) (.cons p2 (.cons p3 (.cons p2477 .nil))) (by decide +kernel)
private theorem p10133644187 : Nat.Prime 10133644187 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (19, 1), (5981, 1), (44587, 1)]) (.cons p2 (.cons p19 (.cons p5981 (.cons p44587 .nil)))) (by decide +kernel)
private theorem row25165 : Covered 25165 25166 :=
  one (certified_pair (j:=25165) (d:=633) p10133642921 p10133644187 (by decide +kernel))
private theorem p743 : Nat.Prime 743 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (53, 1)]) (.cons p2 (.cons p7 (.cons p53 .nil))) (by decide +kernel)
private theorem p5839 : Nat.Prime 5839 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (7, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p139 .nil)))) (by decide +kernel)
private theorem p10134448673 : Nat.Prime 10134448673 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (73, 1), (743, 1), (5839, 1)]) (.cons p2 (.cons p73 (.cons p743 (.cons p5839 .nil)))) (by decide +kernel)
private theorem p626201 : Nat.Prime 626201 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (31, 1), (101, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p101 .nil)))) (by decide +kernel)
private theorem p1252403 : Nat.Prime 1252403 :=
  certified_prime (a:=2) (f:=[(2, 1), (626201, 1)]) (.cons p2 (.cons p626201 .nil)) (by decide +kernel)
private theorem p2504807 : Nat.Prime 2504807 :=
  certified_prime (a:=5) (f:=[(2, 1), (1252403, 1)]) (.cons p2 (.cons p1252403 .nil)) (by decide +kernel)
private theorem p10134449123 : Nat.Prime 10134449123 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (17, 2), (2504807, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p2504807 .nil)))) (by decide +kernel)
private theorem row25166 : Covered 25166 25167 :=
  one (certified_pair (j:=25166) (d:=225) p10134448673 p10134449123 (by decide +kernel))
private theorem p10267 : Nat.Prime 10267 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (29, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p59 .nil)))) (by decide +kernel)
private theorem p10135253857 : Nat.Prime 10135253857 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 5), (3, 1), (7, 1), (13, 1), (113, 1), (10267, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p113 (.cons p10267 .nil)))))) (by decide +kernel)
private theorem p1291 : Nat.Prime 1291 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43 .nil)))) (by decide +kernel)
private theorem p10237631 : Nat.Prime 10237631 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (13, 1), (61, 1), (1291, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p61 (.cons p1291 .nil))))) (by decide +kernel)
private theorem p10135254691 : Nat.Prime 10135254691 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (11, 1), (10237631, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p10237631 .nil))))) (by decide +kernel)
private theorem row25167 : Covered 25167 25168 :=
  one (certified_pair (j:=25167) (d:=417) p10135253857 p10135254691 (by decide +kernel))
private theorem p6397 : Nat.Prime 6397 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p41 .nil)))) (by decide +kernel)
private theorem p25589 : Nat.Prime 25589 :=
  certified_prime (a:=2) (f:=[(2, 2), (6397, 1)]) (.cons p2 (.cons p6397 .nil)) (by decide +kernel)
private theorem p10136058791 : Nat.Prime 10136058791 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (5, 1), (11, 1), (13, 1), (277, 1), (25589, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p13 (.cons p277 (.cons p25589 .nil)))))) (by decide +kernel)
private theorem p1031 : Nat.Prime 1031 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (103, 1)]) (.cons p2 (.cons p5 (.cons p103 .nil))) (by decide +kernel)
private theorem p2063 : Nat.Prime 2063 :=
  certified_prime (a:=5) (f:=[(2, 1), (1031, 1)]) (.cons p2 (.cons p1031 .nil)) (by decide +kernel)
private theorem p4127 : Nat.Prime 4127 :=
  certified_prime (a:=5) (f:=[(2, 1), (2063, 1)]) (.cons p2 (.cons p2063 .nil)) (by decide +kernel)
private theorem p55819 : Nat.Prime 55819 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (443, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p443 .nil)))) (by decide +kernel)
private theorem p10136060573 : Nat.Prime 10136060573 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (11, 1), (4127, 1), (55819, 1)]) (.cons p2 (.cons p11 (.cons p4127 (.cons p55819 .nil)))) (by decide +kernel)
private theorem row25168 : Covered 25168 25169 :=
  one (certified_pair (j:=25168) (d:=891) p10136058791 p10136060573 (by decide +kernel))
private theorem p997 : Nat.Prime 997 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p83 .nil))) (by decide +kernel)
private theorem p1423717 : Nat.Prime 1423717 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (17, 1), (997, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p997 .nil))))) (by decide +kernel)
private theorem p10136865041 : Nat.Prime 10136865041 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (5, 1), (89, 1), (1423717, 1)]) (.cons p2 (.cons p5 (.cons p89 (.cons p1423717 .nil)))) (by decide +kernel)
private theorem p6691 : Nat.Prime 6691 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (223, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p223 .nil)))) (by decide +kernel)
private theorem p50182501 : Nat.Prime 50182501 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 4), (6691, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p6691 .nil)))) (by decide +kernel)
private theorem p10136865203 : Nat.Prime 10136865203 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (101, 1), (50182501, 1)]) (.cons p2 (.cons p101 (.cons p50182501 .nil))) (by decide +kernel)
private theorem row25169 : Covered 25169 25170 :=
  one (certified_pair (j:=25169) (d:=81) p10136865041 p10136865203 (by decide +kernel))
private theorem p2593 : Nat.Prime 2593 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 4)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p10137670591 : Nat.Prime 10137670591 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (19, 4), (2593, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p2593 .nil))))) (by decide +kernel)
private theorem p10137670597 : Nat.Prime 10137670597 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 2), (3, 2), (97, 2), (173, 2)]) (.cons p2 (.cons p3 (.cons p97 (.cons p173 .nil)))) (by decide +kernel)
private theorem row25170 : Covered 25170 25171 :=
  one (certified_pair (j:=25170) (d:=3) p10137670591 p10137670597 (by decide +kernel))
private theorem p3061 : Nat.Prime 3061 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (5, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p3434443 : Nat.Prime 3434443 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (17, 1), (3061, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 (.cons p3061 .nil))))) (by decide +kernel)
private theorem p123639949 : Nat.Prime 123639949 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (3434443, 1)]) (.cons p2 (.cons p3 (.cons p3434443 .nil))) (by decide +kernel)
private theorem p10138475819 : Nat.Prime 10138475819 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (41, 1), (123639949, 1)]) (.cons p2 (.cons p41 (.cons p123639949 .nil))) (by decide +kernel)
private theorem p1145849 : Nat.Prime 1145849 :=
  certified_prime (a:=6) (f:=[(2, 3), (11, 1), (29, 1), (449, 1)]) (.cons p2 (.cons p11 (.cons p29 (.cons p449 .nil)))) (by decide +kernel)
private theorem p2291699 : Nat.Prime 2291699 :=
  certified_prime (a:=2) (f:=[(2, 1), (1145849, 1)]) (.cons p2 (.cons p1145849 .nil)) (by decide +kernel)
private theorem p10138476377 : Nat.Prime 10138476377 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (7, 1), (79, 1), (2291699, 1)]) (.cons p2 (.cons p7 (.cons p79 (.cons p2291699 .nil)))) (by decide +kernel)
private theorem row25171 : Covered 25171 25172 :=
  one (certified_pair (j:=25171) (d:=279) p10138475819 p10138476377 (by decide +kernel))
private theorem p199 : Nat.Prime 199 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p47363 : Nat.Prime 47363 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (17, 1), (199, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p199 .nil)))) (by decide +kernel)
private theorem p10139281589 : Nat.Prime 10139281589 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (109, 1), (491, 1), (47363, 1)]) (.cons p2 (.cons p109 (.cons p491 (.cons p47363 .nil)))) (by decide +kernel)
private theorem p1481 : Nat.Prime 1481 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (37, 1)]) (.cons p2 (.cons p5 (.cons p37 .nil))) (by decide +kernel)
private theorem p49702361 : Nat.Prime 49702361 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (839, 1), (1481, 1)]) (.cons p2 (.cons p5 (.cons p839 (.cons p1481 .nil)))) (by decide +kernel)
private theorem p298214167 : Nat.Prime 298214167 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (49702361, 1)]) (.cons p2 (.cons p3 (.cons p49702361 .nil))) (by decide +kernel)
private theorem p10139281679 : Nat.Prime 10139281679 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (17, 1), (298214167, 1)]) (.cons p2 (.cons p17 (.cons p298214167 .nil))) (by decide +kernel)
private theorem row25172 : Covered 25172 25173 :=
  one (certified_pair (j:=25172) (d:=45) p10139281589 p10139281679 (by decide +kernel))
private theorem p1511 : Nat.Prime 1511 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (151, 1)]) (.cons p2 (.cons p5 (.cons p151 .nil))) (by decide +kernel)
private theorem p3023 : Nat.Prime 3023 :=
  certified_prime (a:=5) (f:=[(2, 1), (1511, 1)]) (.cons p2 (.cons p1511 .nil)) (by decide +kernel)
private theorem p10140085177 : Nat.Prime 10140085177 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (3, 1), (13, 2), (827, 1), (3023, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p827 (.cons p3023 .nil))))) (by decide +kernel)
private theorem p5011 : Nat.Prime 5011 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (167, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p167 .nil)))) (by decide +kernel)
private theorem p337261 : Nat.Prime 337261 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (11, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p73 .nil)))))) (by decide +kernel)
private theorem p10140089227 : Nat.Prime 10140089227 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (5011, 1), (337261, 1)]) (.cons p2 (.cons p3 (.cons p5011 (.cons p337261 .nil)))) (by decide +kernel)
private theorem row25173 : Covered 25173 25174 :=
  one (certified_pair (j:=25173) (d:=2025) p10140085177 p10140089227 (by decide +kernel))
private theorem p1201 : Nat.Prime 1201 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p33629 : Nat.Prime 33629 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (1201, 1)]) (.cons p2 (.cons p7 (.cons p1201 .nil))) (by decide +kernel)
private theorem p53940917 : Nat.Prime 53940917 :=
  certified_prime (a:=2) (f:=[(2, 2), (401, 1), (33629, 1)]) (.cons p2 (.cons p401 (.cons p33629 .nil))) (by decide +kernel)
private theorem p10140892397 : Nat.Prime 10140892397 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (47, 1), (53940917, 1)]) (.cons p2 (.cons p47 (.cons p53940917 .nil))) (by decide +kernel)
private theorem p8269 : Nat.Prime 8269 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p53 .nil)))) (by decide +kernel)
private theorem p181919 : Nat.Prime 181919 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 1), (8269, 1)]) (.cons p2 (.cons p11 (.cons p8269 .nil))) (by decide +kernel)
private theorem p24377147 : Nat.Prime 24377147 :=
  certified_prime (a:=2) (f:=[(2, 1), (67, 1), (181919, 1)]) (.cons p2 (.cons p67 (.cons p181919 .nil))) (by decide +kernel)
private theorem p195017177 : Nat.Prime 195017177 :=
  certified_prime (a:=3) (f:=[(2, 3), (24377147, 1)]) (.cons p2 (.cons p24377147 .nil)) (by decide +kernel)
private theorem p5070446603 : Nat.Prime 5070446603 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (13, 1), (195017177, 1)]) (.cons p2 (.cons p13 (.cons p195017177 .nil))) (by decide +kernel)
private theorem p10140893207 : Nat.Prime 10140893207 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (5070446603, 1)]) (.cons p2 (.cons p5070446603 .nil)) (by decide +kernel)
private theorem row25174 : Covered 25174 25175 :=
  one (certified_pair (j:=25174) (d:=405) p10140892397 p10140893207 (by decide +kernel))
private theorem p2447321 : Nat.Prime 2447321 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (17, 1), (59, 1), (61, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p59 (.cons p61 .nil))))) (by decide +kernel)
private theorem p724407017 : Nat.Prime 724407017 :=
  certified_prime (a:=3) (f:=[(2, 3), (37, 1), (2447321, 1)]) (.cons p2 (.cons p37 (.cons p2447321 .nil))) (by decide +kernel)
private theorem p10141698239 : Nat.Prime 10141698239 :=
  certified_prime_with_fuel (fuel:=34) (a:=14) (f:=[(2, 1), (7, 1), (724407017, 1)]) (.cons p2 (.cons p7 (.cons p724407017 .nil))) (by decide +kernel)
private theorem p88903 : Nat.Prime 88903 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (11, 1), (449, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p449 .nil)))) (by decide +kernel)
private theorem p10141698629 : Nat.Prime 10141698629 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (19, 2), (79, 1), (88903, 1)]) (.cons p2 (.cons p19 (.cons p79 (.cons p88903 .nil)))) (by decide +kernel)
private theorem row25175 : Covered 25175 25176 :=
  one (certified_pair (j:=25175) (d:=195) p10141698239 p10141698629 (by decide +kernel))
private theorem p11353 : Nat.Prime 11353 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (11, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p43 .nil)))) (by decide +kernel)
private theorem p1634833 : Nat.Prime 1634833 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (11353, 1)]) (.cons p2 (.cons p3 (.cons p11353 .nil))) (by decide +kernel)
private theorem p10142503933 : Nat.Prime 10142503933 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 2), (3, 1), (11, 1), (47, 1), (1634833, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p47 (.cons p1634833 .nil))))) (by decide +kernel)
private theorem p7489 : Nat.Prime 7489 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p5691641 : Nat.Prime 5691641 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (19, 1), (7489, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p7489 .nil)))) (by decide +kernel)
private theorem p10142504263 : Nat.Prime 10142504263 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 4), (11, 1), (5691641, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p5691641 .nil)))) (by decide +kernel)
private theorem row25176 : Covered 25176 25177 :=
  one (certified_pair (j:=25176) (d:=165) p10142503933 p10142504263 (by decide +kernel))
private theorem p14629 : Nat.Prime 14629 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (23, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p53 .nil)))) (by decide +kernel)
private theorem p69337 : Nat.Prime 69337 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 4), (107, 1)]) (.cons p2 (.cons p3 (.cons p107 .nil))) (by decide +kernel)
private theorem p10143309731 : Nat.Prime 10143309731 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (14629, 1), (69337, 1)]) (.cons p2 (.cons p5 (.cons p14629 (.cons p69337 .nil)))) (by decide +kernel)
private theorem p631 : Nat.Prime 631 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p21841 : Nat.Prime 21841 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (5, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 .nil))))) (by decide +kernel)
private theorem p10143309857 : Nat.Prime 10143309857 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (23, 1), (631, 1), (21841, 1)]) (.cons p2 (.cons p23 (.cons p631 (.cons p21841 .nil)))) (by decide +kernel)
private theorem row25177 : Covered 25177 25178 :=
  one (certified_pair (j:=25177) (d:=63) p10143309731 p10143309857 (by decide +kernel))
private theorem p1109 : Nat.Prime 1109 :=
  certified_prime (a:=2) (f:=[(2, 2), (277, 1)]) (.cons p2 (.cons p277 .nil)) (by decide +kernel)
private theorem p53233 : Nat.Prime 53233 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (1109, 1)]) (.cons p2 (.cons p3 (.cons p1109 .nil))) (by decide +kernel)
private theorem p319399 : Nat.Prime 319399 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (53233, 1)]) (.cons p2 (.cons p3 (.cons p53233 .nil))) (by decide +kernel)
private theorem p3193991 : Nat.Prime 3193991 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (319399, 1)]) (.cons p2 (.cons p5 (.cons p319399 .nil))) (by decide +kernel)
private theorem p10144115417 : Nat.Prime 10144115417 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (397, 1), (3193991, 1)]) (.cons p2 (.cons p397 (.cons p3193991 .nil))) (by decide +kernel)
private theorem p2857 : Nat.Prime 2857 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p1775309 : Nat.Prime 1775309 :=
  certified_prime (a:=2) (f:=[(2, 2), (31, 1), (103, 1), (139, 1)]) (.cons p2 (.cons p31 (.cons p103 (.cons p139 .nil)))) (by decide +kernel)
private theorem p10144115627 : Nat.Prime 10144115627 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (2857, 1), (1775309, 1)]) (.cons p2 (.cons p2857 (.cons p1775309 .nil))) (by decide +kernel)
private theorem row25178 : Covered 25178 25179 :=
  one (certified_pair (j:=25178) (d:=105) p10144115417 p10144115627 (by decide +kernel))
private theorem p2617 : Nat.Prime 2617 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p109 .nil))) (by decide +kernel)
private theorem p22279 : Nat.Prime 22279 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (47, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p79 .nil)))) (by decide +kernel)
private theorem p10144920883 : Nat.Prime 10144920883 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (29, 1), (2617, 1), (22279, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p2617 (.cons p22279 .nil))))) (by decide +kernel)
private theorem p4696723 : Nat.Prime 4696723 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (311, 1), (839, 1)]) (.cons p2 (.cons p3 (.cons p311 (.cons p839 .nil)))) (by decide +kernel)
private theorem p10144921681 : Nat.Prime 10144921681 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 4), (3, 3), (5, 1), (4696723, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p4696723 .nil)))) (by decide +kernel)
private theorem row25179 : Covered 25179 25180 :=
  one (certified_pair (j:=25179) (d:=399) p10144920883 p10144921681 (by decide +kernel))
private theorem p5477 : Nat.Prime 5477 :=
  certified_prime (a:=2) (f:=[(2, 2), (37, 2)]) (.cons p2 (.cons p37 .nil)) (by decide +kernel)
private theorem p10145726249 : Nat.Prime 10145726249 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (7, 1), (19, 1), (1741, 1), (5477, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p1741 (.cons p5477 .nil))))) (by decide +kernel)
private theorem p22349 : Nat.Prime 22349 :=
  certified_prime (a:=2) (f:=[(2, 2), (37, 1), (151, 1)]) (.cons p2 (.cons p37 (.cons p151 .nil))) (by decide +kernel)
private theorem p44699 : Nat.Prime 44699 :=
  certified_prime (a:=2) (f:=[(2, 1), (22349, 1)]) (.cons p2 (.cons p22349 .nil)) (by decide +kernel)
private theorem p89399 : Nat.Prime 89399 :=
  certified_prime (a:=7) (f:=[(2, 1), (44699, 1)]) (.cons p2 (.cons p44699 .nil)) (by decide +kernel)
private theorem p715193 : Nat.Prime 715193 :=
  certified_prime (a:=3) (f:=[(2, 3), (89399, 1)]) (.cons p2 (.cons p89399 .nil)) (by decide +kernel)
private theorem p10145727899 : Nat.Prime 10145727899 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 1), (41, 1), (173, 1), (715193, 1)]) (.cons p2 (.cons p41 (.cons p173 (.cons p715193 .nil)))) (by decide +kernel)
private theorem row25180 : Covered 25180 25181 :=
  one (certified_pair (j:=25180) (d:=825) p10145726249 p10145727899 (by decide +kernel))
private theorem p19889 : Nat.Prime 19889 :=
  certified_prime (a:=3) (f:=[(2, 4), (11, 1), (113, 1)]) (.cons p2 (.cons p11 (.cons p113 .nil))) (by decide +kernel)
private theorem p23189 : Nat.Prime 23189 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (17, 1), (31, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p31 .nil)))) (by decide +kernel)
private theorem p10146532463 : Nat.Prime 10146532463 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (11, 1), (19889, 1), (23189, 1)]) (.cons p2 (.cons p11 (.cons p19889 (.cons p23189 .nil)))) (by decide +kernel)
private theorem p47743 : Nat.Prime 47743 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (73, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p73 (.cons p109 .nil)))) (by decide +kernel)
private theorem p10146533333 : Nat.Prime 10146533333 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (13, 1), (61, 1), (67, 1), (47743, 1)]) (.cons p2 (.cons p13 (.cons p61 (.cons p67 (.cons p47743 .nil))))) (by decide +kernel)
private theorem row25181 : Covered 25181 25182 :=
  one (certified_pair (j:=25181) (d:=435) p10146532463 p10146533333 (by decide +kernel))
private theorem p93956831 : Nat.Prime 93956831 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (11, 1), (41, 1), (83, 1), (251, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p41 (.cons p83 (.cons p251 .nil)))))) (by decide +kernel)
private theorem p10147337749 : Nat.Prime 10147337749 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 2), (3, 3), (93956831, 1)]) (.cons p2 (.cons p3 (.cons p93956831 .nil))) (by decide +kernel)
private theorem p9547 : Nat.Prime 9547 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (37, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p43 .nil)))) (by decide +kernel)
private theorem p57283 : Nat.Prime 57283 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (9547, 1)]) (.cons p2 (.cons p3 (.cons p9547 .nil))) (by decide +kernel)
private theorem p1691223293 : Nat.Prime 1691223293 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 2), (61, 1), (57283, 1)]) (.cons p2 (.cons p11 (.cons p61 (.cons p57283 .nil)))) (by decide +kernel)
private theorem p10147339759 : Nat.Prime 10147339759 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (1691223293, 1)]) (.cons p2 (.cons p3 (.cons p1691223293 .nil))) (by decide +kernel)
private theorem row25182 : Covered 25182 25183 :=
  one (certified_pair (j:=25182) (d:=1005) p10147337749 p10147339759 (by decide +kernel))
private theorem p3307 : Nat.Prime 3307 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (19, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p29 .nil)))) (by decide +kernel)
private theorem p37423 : Nat.Prime 37423 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 5), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p10148144603 : Nat.Prime 10148144603 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (41, 1), (3307, 1), (37423, 1)]) (.cons p2 (.cons p41 (.cons p3307 (.cons p37423 .nil)))) (by decide +kernel)
private theorem p57089 : Nat.Prime 57089 :=
  certified_prime (a:=3) (f:=[(2, 8), (223, 1)]) (.cons p2 (.cons p223 .nil)) (by decide +kernel)
private theorem p2511917 : Nat.Prime 2511917 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (57089, 1)]) (.cons p2 (.cons p11 (.cons p57089 .nil))) (by decide +kernel)
private theorem p10148144681 : Nat.Prime 10148144681 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 1), (101, 1), (2511917, 1)]) (.cons p2 (.cons p5 (.cons p101 (.cons p2511917 .nil)))) (by decide +kernel)
private theorem row25183 : Covered 25183 25184 :=
  one (certified_pair (j:=25183) (d:=39) p10148144603 p10148144681 (by decide +kernel))
private theorem p941461 : Nat.Prime 941461 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (13, 1), (17, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p17 (.cons p71 .nil)))))) (by decide +kernel)
private theorem p10148949581 : Nat.Prime 10148949581 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (7, 2), (11, 1), (941461, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p941461 .nil))))) (by decide +kernel)
private theorem p929 : Nat.Prime 929 :=
  certified_prime (a:=3) (f:=[(2, 5), (29, 1)]) (.cons p2 (.cons p29 .nil)) (by decide +kernel)
private theorem p1039 : Nat.Prime 1039 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (173, 1)]) (.cons p2 (.cons p3 (.cons p173 .nil))) (by decide +kernel)
private theorem p4157 : Nat.Prime 4157 :=
  certified_prime (a:=2) (f:=[(2, 2), (1039, 1)]) (.cons p2 (.cons p1039 .nil)) (by decide +kernel)
private theorem p5462299 : Nat.Prime 5462299 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (73, 1), (4157, 1)]) (.cons p2 (.cons p3 (.cons p73 (.cons p4157 .nil)))) (by decide +kernel)
private theorem p10148951543 : Nat.Prime 10148951543 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (929, 1), (5462299, 1)]) (.cons p2 (.cons p929 (.cons p5462299 .nil))) (by decide +kernel)
private theorem row25184 : Covered 25184 25185 :=
  one (certified_pair (j:=25184) (d:=981) p10148949581 p10148951543 (by decide +kernel))
private theorem p2711 : Nat.Prime 2711 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (271, 1)]) (.cons p2 (.cons p5 (.cons p271 .nil))) (by decide +kernel)
private theorem p10149756277 : Nat.Prime 10149756277 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (113, 1), (251, 1), (2711, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p113 (.cons p251 (.cons p2711 .nil)))))) (by decide +kernel)
private theorem p17417 : Nat.Prime 17417 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (311, 1)]) (.cons p2 (.cons p7 (.cons p311 .nil))) (by decide +kernel)
private theorem p10149756751 : Nat.Prime 10149756751 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (3, 2), (5, 3), (7, 1), (37, 1), (17417, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p37 (.cons p17417 .nil)))))) (by decide +kernel)
private theorem row25185 : Covered 25185 25186 :=
  one (certified_pair (j:=25185) (d:=237) p10149756277 p10149756751 (by decide +kernel))
private theorem p13249 : Nat.Prime 13249 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 2), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p13681 : Nat.Prime 13681 :=
  certified_prime (a:=22) (f:=[(2, 4), (3, 2), (5, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p383069 : Nat.Prime 383069 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (13681, 1)]) (.cons p2 (.cons p7 (.cons p13681 .nil))) (by decide +kernel)
private theorem p10150562363 : Nat.Prime 10150562363 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (13249, 1), (383069, 1)]) (.cons p2 (.cons p13249 (.cons p383069 .nil))) (by decide +kernel)
private theorem p8239093 : Nat.Prime 8239093 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (109, 1), (6299, 1)]) (.cons p2 (.cons p3 (.cons p109 (.cons p6299 .nil)))) (by decide +kernel)
private theorem p181260047 : Nat.Prime 181260047 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (8239093, 1)]) (.cons p2 (.cons p11 (.cons p8239093 .nil))) (by decide +kernel)
private theorem p10150562633 : Nat.Prime 10150562633 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (7, 1), (181260047, 1)]) (.cons p2 (.cons p7 (.cons p181260047 .nil))) (by decide +kernel)
private theorem row25186 : Covered 25186 25187 :=
  one (certified_pair (j:=25186) (d:=135) p10150562363 p10150562633 (by decide +kernel))
private theorem p82483 : Nat.Prime 82483 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (59, 1), (233, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p233 .nil)))) (by decide +kernel)
private theorem p494899 : Nat.Prime 494899 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (82483, 1)]) (.cons p2 (.cons p3 (.cons p82483 .nil))) (by decide +kernel)
private theorem p10151368289 : Nat.Prime 10151368289 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (641, 1), (494899, 1)]) (.cons p2 (.cons p641 (.cons p494899 .nil))) (by decide +kernel)
private theorem p9739 : Nat.Prime 9739 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (541, 1)]) (.cons p2 (.cons p3 (.cons p541 .nil))) (by decide +kernel)
private theorem p2659 : Nat.Prime 2659 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (443, 1)]) (.cons p2 (.cons p3 (.cons p443 .nil))) (by decide +kernel)
private theorem p74453 : Nat.Prime 74453 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (2659, 1)]) (.cons p2 (.cons p7 (.cons p2659 .nil))) (by decide +kernel)
private theorem p10151368739 : Nat.Prime 10151368739 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (9739, 1), (74453, 1)]) (.cons p2 (.cons p7 (.cons p9739 (.cons p74453 .nil)))) (by decide +kernel)
private theorem row25187 : Covered 25187 25188 :=
  one (certified_pair (j:=25187) (d:=225) p10151368289 p10151368739 (by decide +kernel))
private theorem p1399 : Nat.Prime 1399 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 1), (233, 1)]) (.cons p2 (.cons p3 (.cons p233 .nil))) (by decide +kernel)
private theorem p45730513 : Nat.Prime 45730513 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (227, 1), (1399, 1)]) (.cons p2 (.cons p3 (.cons p227 (.cons p1399 .nil)))) (by decide +kernel)
private theorem p10152173887 : Nat.Prime 10152173887 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (3, 1), (37, 1), (45730513, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p45730513 .nil)))) (by decide +kernel)
private theorem p241 : Nat.Prime 241 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p1447 : Nat.Prime 1447 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (241, 1)]) (.cons p2 (.cons p3 (.cons p241 .nil))) (by decide +kernel)
private theorem p120859229 : Nat.Prime 120859229 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (19, 1), (157, 1), (1447, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p157 (.cons p1447 .nil))))) (by decide +kernel)
private theorem p10152175237 : Nat.Prime 10152175237 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (120859229, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p120859229 .nil)))) (by decide +kernel)
private theorem row25188 : Covered 25188 25189 :=
  one (certified_pair (j:=25188) (d:=675) p10152173887 p10152175237 (by decide +kernel))
private theorem p28201 : Nat.Prime 28201 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (5, 2), (47, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p47 .nil)))) (by decide +kernel)
private theorem p10152980423 : Nat.Prime 10152980423 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (13, 1), (61, 1), (227, 1), (28201, 1)]) (.cons p2 (.cons p13 (.cons p61 (.cons p227 (.cons p28201 .nil))))) (by decide +kernel)
private theorem p27751 : Nat.Prime 27751 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 3), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 .nil)))) (by decide +kernel)
private theorem p10152980861 : Nat.Prime 10152980861 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 2), (5, 1), (11, 1), (1663, 1), (27751, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p1663 (.cons p27751 .nil))))) (by decide +kernel)
private theorem row25189 : Covered 25189 25190 :=
  one (certified_pair (j:=25189) (d:=219) p10152980423 p10152980861 (by decide +kernel))
private theorem p9473 : Nat.Prime 9473 :=
  certified_prime (a:=3) (f:=[(2, 8), (37, 1)]) (.cons p2 (.cons p37 .nil)) (by decide +kernel)
private theorem p10153786619 : Nat.Prime 10153786619 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (19, 1), (67, 1), (421, 1), (9473, 1)]) (.cons p2 (.cons p19 (.cons p67 (.cons p421 (.cons p9473 .nil))))) (by decide +kernel)
private theorem p7331 : Nat.Prime 7331 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (733, 1)]) (.cons p2 (.cons p5 (.cons p733 .nil))) (by decide +kernel)
private theorem p24733 : Nat.Prime 24733 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (229, 1)]) (.cons p2 (.cons p3 (.cons p229 .nil))) (by decide +kernel)
private theorem p10153786889 : Nat.Prime 10153786889 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (7, 1), (7331, 1), (24733, 1)]) (.cons p2 (.cons p7 (.cons p7331 (.cons p24733 .nil)))) (by decide +kernel)
private theorem row25190 : Covered 25190 25191 :=
  one (certified_pair (j:=25190) (d:=135) p10153786619 p10153786889 (by decide +kernel))
private theorem p1583 : Nat.Prime 1583 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (113, 1)]) (.cons p2 (.cons p7 (.cons p113 .nil))) (by decide +kernel)
private theorem p3167 : Nat.Prime 3167 :=
  certified_prime (a:=5) (f:=[(2, 1), (1583, 1)]) (.cons p2 (.cons p1583 .nil)) (by decide +kernel)
private theorem p1237 : Nat.Prime 1237 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p103 .nil))) (by decide +kernel)
private theorem p44533 : Nat.Prime 44533 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (1237, 1)]) (.cons p2 (.cons p3 (.cons p1237 .nil))) (by decide +kernel)
private theorem p10154592793 : Nat.Prime 10154592793 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 3), (3, 2), (3167, 1), (44533, 1)]) (.cons p2 (.cons p3 (.cons p3167 (.cons p44533 .nil)))) (by decide +kernel)
private theorem p1087 : Nat.Prime 1087 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p181 .nil))) (by decide +kernel)
private theorem p4349 : Nat.Prime 4349 :=
  certified_prime (a:=2) (f:=[(2, 2), (1087, 1)]) (.cons p2 (.cons p1087 .nil)) (by decide +kernel)
private theorem p8699 : Nat.Prime 8699 :=
  certified_prime (a:=2) (f:=[(2, 1), (4349, 1)]) (.cons p2 (.cons p4349 .nil)) (by decide +kernel)
private theorem p69593 : Nat.Prime 69593 :=
  certified_prime (a:=3) (f:=[(2, 3), (8699, 1)]) (.cons p2 (.cons p8699 .nil)) (by decide +kernel)
private theorem p10154593003 : Nat.Prime 10154593003 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (83, 1), (293, 1), (69593, 1)]) (.cons p2 (.cons p3 (.cons p83 (.cons p293 (.cons p69593 .nil))))) (by decide +kernel)
private theorem row25191 : Covered 25191 25192 :=
  one (certified_pair (j:=25191) (d:=105) p10154592793 p10154593003 (by decide +kernel))
private theorem p66337 : Nat.Prime 66337 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (691, 1)]) (.cons p2 (.cons p3 (.cons p691 .nil))) (by decide +kernel)
private theorem p10155398657 : Nat.Prime 10155398657 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 9), (13, 1), (23, 1), (66337, 1)]) (.cons p2 (.cons p13 (.cons p23 (.cons p66337 .nil)))) (by decide +kernel)
private theorem p53449471 : Nat.Prime 53449471 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (5, 1), (19, 1), (23, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p23 (.cons p151 .nil)))))) (by decide +kernel)
private theorem p10155399491 : Nat.Prime 10155399491 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (19, 1), (53449471, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p53449471 .nil)))) (by decide +kernel)
private theorem row25192 : Covered 25192 25193 :=
  one (certified_pair (j:=25192) (d:=417) p10155398657 p10155399491 (by decide +kernel))
private theorem p6323 : Nat.Prime 6323 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (109, 1)]) (.cons p2 (.cons p29 (.cons p109 .nil))) (by decide +kernel)
private theorem p200779 : Nat.Prime 200779 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (109, 1), (307, 1)]) (.cons p2 (.cons p3 (.cons p109 (.cons p307 .nil)))) (by decide +kernel)
private theorem p10156204937 : Nat.Prime 10156204937 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (6323, 1), (200779, 1)]) (.cons p2 (.cons p6323 (.cons p200779 .nil))) (by decide +kernel)
private theorem p36709 : Nat.Prime 36709 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (19, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p23 .nil))))) (by decide +kernel)
private theorem p725443259 : Nat.Prime 725443259 :=
  certified_prime (a:=2) (f:=[(2, 1), (41, 1), (241, 1), (36709, 1)]) (.cons p2 (.cons p41 (.cons p241 (.cons p36709 .nil)))) (by decide +kernel)
private theorem p10156205627 : Nat.Prime 10156205627 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (7, 1), (725443259, 1)]) (.cons p2 (.cons p7 (.cons p725443259 .nil))) (by decide +kernel)
private theorem row25193 : Covered 25193 25194 :=
  one (certified_pair (j:=25193) (d:=345) p10156204937 p10156205627 (by decide +kernel))
private theorem p10247 : Nat.Prime 10247 :=
  certified_prime (a:=5) (f:=[(2, 1), (47, 1), (109, 1)]) (.cons p2 (.cons p47 (.cons p109 .nil))) (by decide +kernel)
private theorem p82601 : Nat.Prime 82601 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (7, 1), (59, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p59 .nil)))) (by decide +kernel)
private theorem p165203 : Nat.Prime 165203 :=
  certified_prime (a:=2) (f:=[(2, 1), (82601, 1)]) (.cons p2 (.cons p82601 .nil)) (by decide +kernel)
private theorem p10157010847 : Nat.Prime 10157010847 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (10247, 1), (165203, 1)]) (.cons p2 (.cons p3 (.cons p10247 (.cons p165203 .nil)))) (by decide +kernel)
private theorem p479 : Nat.Prime 479 :=
  certified_prime (a:=13) (f:=[(2, 1), (239, 1)]) (.cons p2 (.cons p239 .nil)) (by decide +kernel)
private theorem p153281 : Nat.Prime 153281 :=
  certified_prime (a:=3) (f:=[(2, 6), (5, 1), (479, 1)]) (.cons p2 (.cons p5 (.cons p479 .nil))) (by decide +kernel)
private theorem p846417683 : Nat.Prime 846417683 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (251, 1), (153281, 1)]) (.cons p2 (.cons p11 (.cons p251 (.cons p153281 .nil)))) (by decide +kernel)
private theorem p10157012197 : Nat.Prime 10157012197 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (846417683, 1)]) (.cons p2 (.cons p3 (.cons p846417683 .nil))) (by decide +kernel)
private theorem row25194 : Covered 25194 25195 :=
  one (certified_pair (j:=25194) (d:=675) p10157010847 p10157012197 (by decide +kernel))
private theorem p253945441 : Nat.Prime 253945441 :=
  certified_prime (a:=22) (f:=[(2, 5), (3, 2), (5, 1), (7, 2), (59, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p59 (.cons p61 .nil)))))) (by decide +kernel)
private theorem p10157817641 : Nat.Prime 10157817641 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 3), (5, 1), (253945441, 1)]) (.cons p2 (.cons p5 (.cons p253945441 .nil))) (by decide +kernel)
private theorem p1669 : Nat.Prime 1669 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p139 .nil))) (by decide +kernel)
private theorem p600841 : Nat.Prime 600841 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 2), (5, 1), (1669, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1669 .nil)))) (by decide +kernel)
private theorem p10157817947 : Nat.Prime 10157817947 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (79, 1), (107, 1), (600841, 1)]) (.cons p2 (.cons p79 (.cons p107 (.cons p600841 .nil)))) (by decide +kernel)
private theorem row25195 : Covered 25195 25196 :=
  one (certified_pair (j:=25195) (d:=153) p10157817641 p10157817947 (by decide +kernel))
private theorem p12601 : Nat.Prime 12601 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (5, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p10158623777 : Nat.Prime 10158623777 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (7, 1), (59, 1), (61, 1), (12601, 1)]) (.cons p2 (.cons p7 (.cons p59 (.cons p61 (.cons p12601 .nil))))) (by decide +kernel)
private theorem p5039 : Nat.Prime 5039 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 1), (229, 1)]) (.cons p2 (.cons p11 (.cons p229 .nil))) (by decide +kernel)
private theorem p26454751 : Nat.Prime 26454751 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 3), (7, 1), (5039, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p5039 .nil))))) (by decide +kernel)
private theorem p317457013 : Nat.Prime 317457013 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (26454751, 1)]) (.cons p2 (.cons p3 (.cons p26454751 .nil))) (by decide +kernel)
private theorem p5079312209 : Nat.Prime 5079312209 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (317457013, 1)]) (.cons p2 (.cons p317457013 .nil)) (by decide +kernel)
private theorem p10158624419 : Nat.Prime 10158624419 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5079312209, 1)]) (.cons p2 (.cons p5079312209 .nil)) (by decide +kernel)
private theorem row25196 : Covered 25196 25197 :=
  one (certified_pair (j:=25196) (d:=321) p10158623777 p10158624419 (by decide +kernel))
private theorem p33073 : Nat.Prime 33073 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (13, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p53 .nil)))) (by decide +kernel)
private theorem p12799 : Nat.Prime 12799 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 4), (79, 1)]) (.cons p2 (.cons p3 (.cons p79 .nil))) (by decide +kernel)
private theorem p51197 : Nat.Prime 51197 :=
  certified_prime (a:=2) (f:=[(2, 2), (12799, 1)]) (.cons p2 (.cons p12799 .nil)) (by decide +kernel)
private theorem p10159430287 : Nat.Prime 10159430287 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (3, 1), (33073, 1), (51197, 1)]) (.cons p2 (.cons p3 (.cons p33073 (.cons p51197 .nil)))) (by decide +kernel)
private theorem p9277 : Nat.Prime 9277 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (773, 1)]) (.cons p2 (.cons p3 (.cons p773 .nil))) (by decide +kernel)
private theorem p4341637 : Nat.Prime 4341637 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (13, 1), (9277, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p9277 .nil)))) (by decide +kernel)
private theorem p10159430581 : Nat.Prime 10159430581 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 2), (3, 2), (5, 1), (13, 1), (4341637, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p4341637 .nil))))) (by decide +kernel)
private theorem row25197 : Covered 25197 25198 :=
  one (certified_pair (j:=25197) (d:=147) p10159430287 p10159430581 (by decide +kernel))
private theorem p617 : Nat.Prime 617 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (11, 1)]) (.cons p2 (.cons p7 (.cons p11 .nil))) (by decide +kernel)
private theorem p10160236487 : Nat.Prime 10160236487 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (41, 1), (409, 1), (491, 1), (617, 1)]) (.cons p2 (.cons p41 (.cons p409 (.cons p491 (.cons p617 .nil))))) (by decide +kernel)
private theorem p1129 : Nat.Prime 1129 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p203221 : Nat.Prime 203221 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (1129, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1129 .nil)))) (by decide +kernel)
private theorem p10160237117 : Nat.Prime 10160237117 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (29, 1), (431, 1), (203221, 1)]) (.cons p2 (.cons p29 (.cons p431 (.cons p203221 .nil)))) (by decide +kernel)
private theorem row25198 : Covered 25198 25199 :=
  one (certified_pair (j:=25198) (d:=315) p10160236487 p10160237117 (by decide +kernel))
private theorem p2761153 : Nat.Prime 2761153 :=
  certified_prime (a:=10) (f:=[(2, 6), (3, 1), (73, 1), (197, 1)]) (.cons p2 (.cons p3 (.cons p73 (.cons p197 .nil)))) (by decide +kernel)
private theorem p110446121 : Nat.Prime 110446121 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (2761153, 1)]) (.cons p2 (.cons p5 (.cons p2761153 .nil))) (by decide +kernel)
private theorem p10161043133 : Nat.Prime 10161043133 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (23, 1), (110446121, 1)]) (.cons p2 (.cons p23 (.cons p110446121 .nil))) (by decide +kernel)
private theorem p19183 : Nat.Prime 19183 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (23, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p139 .nil)))) (by decide +kernel)
private theorem p10161043271 : Nat.Prime 10161043271 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (7, 2), (23, 1), (47, 1), (19183, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p23 (.cons p47 (.cons p19183 .nil)))))) (by decide +kernel)
private theorem row25199 : Covered 25199 25200 :=
  one (certified_pair (j:=25199) (d:=69) p10161043133 p10161043271 (by decide +kernel))
private theorem p35521 : Nat.Prime 35521 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 1), (5, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 .nil)))) (by decide +kernel)
private theorem p5683361 : Nat.Prime 5683361 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (35521, 1)]) (.cons p2 (.cons p5 (.cons p35521 .nil))) (by decide +kernel)
private theorem p10161849469 : Nat.Prime 10161849469 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 2), (3, 1), (149, 1), (5683361, 1)]) (.cons p2 (.cons p3 (.cons p149 (.cons p5683361 .nil)))) (by decide +kernel)
private theorem p56454721 : Nat.Prime 56454721 :=
  certified_prime (a:=26) (f:=[(2, 6), (3, 1), (5, 1), (7, 1), (31, 1), (271, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p31 (.cons p271 .nil)))))) (by decide +kernel)
private theorem p564547211 : Nat.Prime 564547211 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (56454721, 1)]) (.cons p2 (.cons p5 (.cons p56454721 .nil))) (by decide +kernel)
private theorem p10161849799 : Nat.Prime 10161849799 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (3, 2), (564547211, 1)]) (.cons p2 (.cons p3 (.cons p564547211 .nil))) (by decide +kernel)
private theorem row25200 : Covered 25200 25201 :=
  one (certified_pair (j:=25200) (d:=165) p10161849469 p10161849799 (by decide +kernel))
private theorem p19489 : Nat.Prime 19489 :=
  certified_prime (a:=19) (f:=[(2, 5), (3, 1), (7, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 .nil)))) (by decide +kernel)
private theorem p97717847 : Nat.Prime 97717847 :=
  certified_prime (a:=5) (f:=[(2, 1), (23, 1), (109, 1), (19489, 1)]) (.cons p2 (.cons p23 (.cons p109 (.cons p19489 .nil)))) (by decide +kernel)
private theorem p10162656089 : Nat.Prime 10162656089 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (13, 1), (97717847, 1)]) (.cons p2 (.cons p13 (.cons p97717847 .nil))) (by decide +kernel)
private theorem p12641 : Nat.Prime 12641 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (79, 1)]) (.cons p2 (.cons p5 (.cons p79 .nil))) (by decide +kernel)
private theorem p100493 : Nat.Prime 100493 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (37, 1), (97, 1)]) (.cons p2 (.cons p7 (.cons p37 (.cons p97 .nil)))) (by decide +kernel)
private theorem p5081328053 : Nat.Prime 5081328053 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (12641, 1), (100493, 1)]) (.cons p2 (.cons p12641 (.cons p100493 .nil))) (by decide +kernel)
private theorem p10162656107 : Nat.Prime 10162656107 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5081328053, 1)]) (.cons p2 (.cons p5081328053 .nil)) (by decide +kernel)
private theorem row25201 : Covered 25201 25202 :=
  one (certified_pair (j:=25201) (d:=9) p10162656089 p10162656107 (by decide +kernel))
private theorem p145192321 : Nat.Prime 145192321 :=
  certified_prime (a:=37) (f:=[(2, 7), (3, 2), (5, 1), (7, 1), (13, 1), (277, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 (.cons p277 .nil)))))) (by decide +kernel)
private theorem p10163462471 : Nat.Prime 10163462471 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 1), (5, 1), (7, 1), (145192321, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p145192321 .nil)))) (by decide +kernel)
private theorem p163 : Nat.Prime 163 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 4)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p2689 : Nat.Prime 2689 :=
  certified_prime (a:=19) (f:=[(2, 7), (3, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p10163462717 : Nat.Prime 10163462717 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (11, 1), (17, 1), (31, 1), (163, 1), (2689, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p31 (.cons p163 (.cons p2689 .nil)))))) (by decide +kernel)
private theorem row25202 : Covered 25202 25203 :=
  one (certified_pair (j:=25202) (d:=123) p10163462471 p10163462717 (by decide +kernel))
private theorem p3137 : Nat.Prime 3137 :=
  certified_prime (a:=3) (f:=[(2, 6), (7, 2)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p815621 : Nat.Prime 815621 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (13, 1), (3137, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p3137 .nil)))) (by decide +kernel)
private theorem p10164268903 : Nat.Prime 10164268903 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (31, 1), (67, 1), (815621, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p67 (.cons p815621 .nil))))) (by decide +kernel)
private theorem p2801 : Nat.Prime 2801 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 2), (7, 1)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p18822721 : Nat.Prime 18822721 :=
  certified_prime (a:=29) (f:=[(2, 6), (3, 1), (5, 1), (7, 1), (2801, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p2801 .nil))))) (by decide +kernel)
private theorem p10164269341 : Nat.Prime 10164269341 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 2), (3, 3), (5, 1), (18822721, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p18822721 .nil)))) (by decide +kernel)
private theorem row25203 : Covered 25203 25204 :=
  one (certified_pair (j:=25203) (d:=219) p10164268903 p10164269341 (by decide +kernel))
private theorem p1529963 : Nat.Prime 1529963 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (103, 1), (1061, 1)]) (.cons p2 (.cons p7 (.cons p103 (.cons p1061 .nil)))) (by decide +kernel)
private theorem p10165074173 : Nat.Prime 10165074173 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (11, 1), (151, 1), (1529963, 1)]) (.cons p2 (.cons p11 (.cons p151 (.cons p1529963 .nil)))) (by decide +kernel)
private theorem p211 : Nat.Prime 211 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p2111 : Nat.Prime 2111 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (211, 1)]) (.cons p2 (.cons p5 (.cons p211 .nil))) (by decide +kernel)
private theorem p3593 : Nat.Prime 3593 :=
  certified_prime (a:=3) (f:=[(2, 3), (449, 1)]) (.cons p2 (.cons p449 .nil)) (by decide +kernel)
private theorem p7187 : Nat.Prime 7187 :=
  certified_prime (a:=2) (f:=[(2, 1), (3593, 1)]) (.cons p2 (.cons p3593 .nil)) (by decide +kernel)
private theorem p10165077191 : Nat.Prime 10165077191 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (5, 1), (67, 1), (2111, 1), (7187, 1)]) (.cons p2 (.cons p5 (.cons p67 (.cons p2111 (.cons p7187 .nil))))) (by decide +kernel)
private theorem row25204 : Covered 25204 25205 :=
  one (certified_pair (j:=25204) (d:=1509) p10165074173 p10165077191 (by decide +kernel))
private theorem p1499 : Nat.Prime 1499 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (107, 1)]) (.cons p2 (.cons p7 (.cons p107 .nil))) (by decide +kernel)
private theorem p8311 : Nat.Prime 8311 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (277, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p277 .nil)))) (by decide +kernel)
private theorem p2541470557 : Nat.Prime 2541470557 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (17, 1), (1499, 1), (8311, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p1499 (.cons p8311 .nil))))) (by decide +kernel)
private theorem p10165882229 : Nat.Prime 10165882229 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (2541470557, 1)]) (.cons p2 (.cons p2541470557 .nil)) (by decide +kernel)
private theorem p547 : Nat.Prime 547 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p129061 : Nat.Prime 129061 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 3), (5, 1), (239, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p239 .nil)))) (by decide +kernel)
private theorem p2323099 : Nat.Prime 2323099 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (129061, 1)]) (.cons p2 (.cons p3 (.cons p129061 .nil))) (by decide +kernel)
private theorem p9292397 : Nat.Prime 9292397 :=
  certified_prime (a:=2) (f:=[(2, 2), (2323099, 1)]) (.cons p2 (.cons p2323099 .nil)) (by decide +kernel)
private theorem p10165882319 : Nat.Prime 10165882319 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 1), (547, 1), (9292397, 1)]) (.cons p2 (.cons p547 (.cons p9292397 .nil))) (by decide +kernel)
private theorem row25205 : Covered 25205 25206 :=
  one (certified_pair (j:=25205) (d:=45) p10165882229 p10165882319 (by decide +kernel))
private theorem p43447387 : Nat.Prime 43447387 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (53, 1), (317, 1), (431, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p317 (.cons p431 .nil))))) (by decide +kernel)
private theorem p10166688559 : Nat.Prime 10166688559 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (13, 1), (43447387, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p43447387 .nil)))) (by decide +kernel)
private theorem p12241 : Nat.Prime 12241 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 2), (5, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p77020373 : Nat.Prime 77020373 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 2), (13, 1), (12241, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p12241 .nil)))) (by decide +kernel)
private theorem p10166689237 : Nat.Prime 10166689237 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 2), (3, 1), (11, 1), (77020373, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p77020373 .nil)))) (by decide +kernel)
private theorem row25206 : Covered 25206 25207 :=
  one (certified_pair (j:=25206) (d:=339) p10166688559 p10166689237 (by decide +kernel))
private theorem p18690247 : Nat.Prime 18690247 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (331, 1), (3137, 1)]) (.cons p2 (.cons p3 (.cons p331 (.cons p3137 .nil)))) (by decide +kernel)
private theorem p10167494369 : Nat.Prime 10167494369 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (17, 1), (18690247, 1)]) (.cons p2 (.cons p17 (.cons p18690247 .nil))) (by decide +kernel)
private theorem p10167496739 : Nat.Prime 10167496739 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (97, 1), (107, 1), (167, 1), (419, 1)]) (.cons p2 (.cons p7 (.cons p97 (.cons p107 (.cons p167 (.cons p419 .nil)))))) (by decide +kernel)
private theorem row25207 : Covered 25207 25208 :=
  one (certified_pair (j:=25207) (d:=1185) p10167494369 p10167496739 (by decide +kernel))
private theorem p41737 : Nat.Prime 41737 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (37, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p47 .nil)))) (by decide +kernel)
private theorem p10168301837 : Nat.Prime 10168301837 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 2), (11, 1), (113, 1), (41737, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p113 (.cons p41737 .nil))))) (by decide +kernel)
private theorem p140551 : Nat.Prime 140551 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (937, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p937 .nil)))) (by decide +kernel)
private theorem p10168302647 : Nat.Prime 10168302647 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (61, 1), (593, 1), (140551, 1)]) (.cons p2 (.cons p61 (.cons p593 (.cons p140551 .nil)))) (by decide +kernel)
private theorem row25208 : Covered 25208 25209 :=
  one (certified_pair (j:=25208) (d:=405) p10168301837 p10168302647 (by decide +kernel))
private theorem p2281 : Nat.Prime 2281 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p10169108581 : Nat.Prime 10169108581 :=
  certified_prime_with_fuel (fuel:=34) (a:=22) (f:=[(2, 2), (3, 1), (5, 1), (67, 1), (1109, 1), (2281, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p67 (.cons p1109 (.cons p2281 .nil)))))) (by decide +kernel)
private theorem p587 : Nat.Prime 587 :=
  certified_prime (a:=2) (f:=[(2, 1), (293, 1)]) (.cons p2 (.cons p293 .nil)) (by decide +kernel)
private theorem p4583 : Nat.Prime 4583 :=
  certified_prime (a:=5) (f:=[(2, 1), (29, 1), (79, 1)]) (.cons p2 (.cons p29 (.cons p79 .nil))) (by decide +kernel)
private theorem p137491 : Nat.Prime 137491 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (4583, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p4583 .nil)))) (by decide +kernel)
private theorem p10169109343 : Nat.Prime 10169109343 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (587, 1), (137491, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p587 (.cons p137491 .nil))))) (by decide +kernel)
private theorem row25209 : Covered 25209 25210 :=
  one (certified_pair (j:=25209) (d:=381) p10169108581 p10169109343 (by decide +kernel))
private theorem p383 : Nat.Prime 383 :=
  certified_prime (a:=5) (f:=[(2, 1), (191, 1)]) (.cons p2 (.cons p191 .nil)) (by decide +kernel)
private theorem p4597 : Nat.Prime 4597 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (383, 1)]) (.cons p2 (.cons p3 (.cons p383 .nil))) (by decide +kernel)
private theorem p5449 : Nat.Prime 5449 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (227, 1)]) (.cons p2 (.cons p3 (.cons p227 .nil))) (by decide +kernel)
private theorem p10169915519 : Nat.Prime 10169915519 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (7, 1), (29, 1), (4597, 1), (5449, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p4597 (.cons p5449 .nil))))) (by decide +kernel)
private theorem p521 : Nat.Prime 521 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p751 : Nat.Prime 751 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 3)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p133814683 : Nat.Prime 133814683 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (19, 1), (521, 1), (751, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p521 (.cons p751 .nil))))) (by decide +kernel)
private theorem p10169915909 : Nat.Prime 10169915909 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (19, 1), (133814683, 1)]) (.cons p2 (.cons p19 (.cons p133814683 .nil))) (by decide +kernel)
private theorem row25210 : Covered 25210 25211 :=
  one (certified_pair (j:=25210) (d:=195) p10169915519 p10169915909 (by decide +kernel))
private theorem p2609 : Nat.Prime 2609 :=
  certified_prime (a:=3) (f:=[(2, 4), (163, 1)]) (.cons p2 (.cons p163 .nil)) (by decide +kernel)
private theorem p1949161 : Nat.Prime 1949161 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 1), (37, 1), (439, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 (.cons p439 .nil))))) (by decide +kernel)
private theorem p10170722099 : Nat.Prime 10170722099 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (2609, 1), (1949161, 1)]) (.cons p2 (.cons p2609 (.cons p1949161 .nil))) (by decide +kernel)
private theorem p20023 : Nat.Prime 20023 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (47, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p71 .nil)))) (by decide +kernel)
private theorem p10170722897 : Nat.Prime 10170722897 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (53, 1), (599, 1), (20023, 1)]) (.cons p2 (.cons p53 (.cons p599 (.cons p20023 .nil)))) (by decide +kernel)
private theorem row25211 : Covered 25211 25212 :=
  one (certified_pair (j:=25211) (d:=399) p10170722099 p10170722897 (by decide +kernel))
private theorem p3581 : Nat.Prime 3581 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (179, 1)]) (.cons p2 (.cons p5 (.cons p179 .nil))) (by decide +kernel)
private theorem p179051 : Nat.Prime 179051 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 2), (3581, 1)]) (.cons p2 (.cons p5 (.cons p3581 .nil))) (by decide +kernel)
private theorem p10171529209 : Nat.Prime 10171529209 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 3), (3, 3), (263, 1), (179051, 1)]) (.cons p2 (.cons p3 (.cons p263 (.cons p179051 .nil)))) (by decide +kernel)
private theorem p23687 : Nat.Prime 23687 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (911, 1)]) (.cons p2 (.cons p13 (.cons p911 .nil))) (by decide +kernel)
private theorem p71569 : Nat.Prime 71569 :=
  certified_prime (a:=19) (f:=[(2, 4), (3, 2), (7, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p71 .nil)))) (by decide +kernel)
private theorem p10171529419 : Nat.Prime 10171529419 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (23687, 1), (71569, 1)]) (.cons p2 (.cons p3 (.cons p23687 (.cons p71569 .nil)))) (by decide +kernel)
private theorem row25212 : Covered 25212 25213 :=
  one (certified_pair (j:=25212) (d:=105) p10171529209 p10171529419 (by decide +kernel))
private theorem p1483 : Nat.Prime 1483 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 .nil)))) (by decide +kernel)
private theorem p50423 : Nat.Prime 50423 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (1483, 1)]) (.cons p2 (.cons p17 (.cons p1483 .nil))) (by decide +kernel)
private theorem p10172336021 : Nat.Prime 10172336021 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (11, 1), (131, 1), (50423, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p131 (.cons p50423 .nil)))))) (by decide +kernel)
private theorem p2075987 : Nat.Prime 2075987 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (197, 1), (479, 1)]) (.cons p2 (.cons p11 (.cons p197 (.cons p479 .nil)))) (by decide +kernel)
private theorem p5086168151 : Nat.Prime 5086168151 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 2), (7, 2), (2075987, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p2075987 .nil)))) (by decide +kernel)
private theorem p10172336303 : Nat.Prime 10172336303 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (5086168151, 1)]) (.cons p2 (.cons p5086168151 .nil)) (by decide +kernel)
private theorem row25213 : Covered 25213 25214 :=
  one (certified_pair (j:=25213) (d:=141) p10172336021 p10172336303 (by decide +kernel))
private theorem p569 : Nat.Prime 569 :=
  certified_prime (a:=3) (f:=[(2, 3), (71, 1)]) (.cons p2 (.cons p71 .nil)) (by decide +kernel)
private theorem p129733 : Nat.Prime 129733 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (19, 1), (569, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p569 .nil)))) (by decide +kernel)
private theorem p97818683 : Nat.Prime 97818683 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (29, 1), (129733, 1)]) (.cons p2 (.cons p13 (.cons p29 (.cons p129733 .nil)))) (by decide +kernel)
private theorem p10173143033 : Nat.Prime 10173143033 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (13, 1), (97818683, 1)]) (.cons p2 (.cons p13 (.cons p97818683 .nil))) (by decide +kernel)
private theorem p1913 : Nat.Prime 1913 :=
  certified_prime (a:=3) (f:=[(2, 3), (239, 1)]) (.cons p2 (.cons p239 .nil)) (by decide +kernel)
private theorem p29066123 : Nat.Prime 29066123 :=
  certified_prime (a:=2) (f:=[(2, 1), (71, 1), (107, 1), (1913, 1)]) (.cons p2 (.cons p71 (.cons p107 (.cons p1913 .nil)))) (by decide +kernel)
private theorem p10173143051 : Nat.Prime 10173143051 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 2), (7, 1), (29066123, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p29066123 .nil)))) (by decide +kernel)
private theorem row25214 : Covered 25214 25215 :=
  one (certified_pair (j:=25214) (d:=9) p10173143033 p10173143051 (by decide +kernel))
private theorem p647 : Nat.Prime 647 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (19, 1)]) (.cons p2 (.cons p17 (.cons p19 .nil))) (by decide +kernel)
private theorem p2717401 : Nat.Prime 2717401 :=
  certified_prime (a:=19) (f:=[(2, 3), (3, 1), (5, 2), (7, 1), (647, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p647 .nil))))) (by decide +kernel)
private theorem p32608813 : Nat.Prime 32608813 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (2717401, 1)]) (.cons p2 (.cons p3 (.cons p2717401 .nil))) (by decide +kernel)
private theorem p10173949657 : Nat.Prime 10173949657 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (3, 1), (13, 1), (32608813, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p32608813 .nil)))) (by decide +kernel)
private theorem p47431 : Nat.Prime 47431 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 2), (5, 1), (17, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p31 .nil))))) (by decide +kernel)
private theorem p13565267 : Nat.Prime 13565267 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (13, 1), (47431, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p47431 .nil)))) (by decide +kernel)
private theorem p10173950251 : Nat.Prime 10173950251 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (5, 3), (13565267, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13565267 .nil)))) (by decide +kernel)
private theorem row25215 : Covered 25215 25216 :=
  one (certified_pair (j:=25215) (d:=297) p10173949657 p10173950251 (by decide +kernel))
private theorem p2663 : Nat.Prime 2663 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 3)]) (.cons p2 (.cons p11 .nil)) (by decide +kernel)
private theorem p197063 : Nat.Prime 197063 :=
  certified_prime (a:=5) (f:=[(2, 1), (37, 1), (2663, 1)]) (.cons p2 (.cons p37 (.cons p2663 .nil))) (by decide +kernel)
private theorem p10174756817 : Nat.Prime 10174756817 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (7, 1), (461, 1), (197063, 1)]) (.cons p2 (.cons p7 (.cons p461 (.cons p197063 .nil)))) (by decide +kernel)
private theorem p1861 : Nat.Prime 1861 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 .nil)))) (by decide +kernel)
private theorem p34171 : Nat.Prime 34171 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (17, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p67 .nil))))) (by decide +kernel)
private theorem p635922311 : Nat.Prime 635922311 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (1861, 1), (34171, 1)]) (.cons p2 (.cons p5 (.cons p1861 (.cons p34171 .nil)))) (by decide +kernel)
private theorem p5087378489 : Nat.Prime 5087378489 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (635922311, 1)]) (.cons p2 (.cons p635922311 .nil)) (by decide +kernel)
private theorem p10174756979 : Nat.Prime 10174756979 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5087378489, 1)]) (.cons p2 (.cons p5087378489 .nil)) (by decide +kernel)
private theorem row25216 : Covered 25216 25217 :=
  one (certified_pair (j:=25216) (d:=81) p10174756817 p10174756979 (by decide +kernel))
private theorem p92849 : Nat.Prime 92849 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (829, 1)]) (.cons p2 (.cons p7 (.cons p829 .nil))) (by decide +kernel)
private theorem p185699 : Nat.Prime 185699 :=
  certified_prime (a:=2) (f:=[(2, 1), (92849, 1)]) (.cons p2 (.cons p92849 .nil)) (by decide +kernel)
private theorem p7056563 : Nat.Prime 7056563 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (185699, 1)]) (.cons p2 (.cons p19 (.cons p185699 .nil))) (by decide +kernel)
private theorem p10175563847 : Nat.Prime 10175563847 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 1), (103, 1), (7056563, 1)]) (.cons p2 (.cons p7 (.cons p103 (.cons p7056563 .nil)))) (by decide +kernel)
private theorem p9463 : Nat.Prime 9463 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (19, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p83 .nil)))) (by decide +kernel)
private theorem p10753 : Nat.Prime 10753 :=
  certified_prime (a:=11) (f:=[(2, 9), (3, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p10175563901 : Nat.Prime 10175563901 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 2), (5, 2), (9463, 1), (10753, 1)]) (.cons p2 (.cons p5 (.cons p9463 (.cons p10753 .nil)))) (by decide +kernel)
private theorem row25217 : Covered 25217 25218 :=
  one (certified_pair (j:=25217) (d:=27) p10175563847 p10175563901 (by decide +kernel))
private theorem p1229 : Nat.Prime 1229 :=
  certified_prime (a:=2) (f:=[(2, 2), (307, 1)]) (.cons p2 (.cons p307 .nil)) (by decide +kernel)
private theorem p7753 : Nat.Prime 7753 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (17, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p19 .nil)))) (by decide +kernel)
private theorem p10176370717 : Nat.Prime 10176370717 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (89, 1), (1229, 1), (7753, 1)]) (.cons p2 (.cons p3 (.cons p89 (.cons p1229 (.cons p7753 .nil))))) (by decide +kernel)
private theorem p1172933 : Nat.Prime 1172933 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (47, 1), (367, 1)]) (.cons p2 (.cons p17 (.cons p47 (.cons p367 .nil)))) (by decide +kernel)
private theorem p2345867 : Nat.Prime 2345867 :=
  certified_prime (a:=2) (f:=[(2, 1), (1172933, 1)]) (.cons p2 (.cons p1172933 .nil)) (by decide +kernel)
private theorem p10176371047 : Nat.Prime 10176371047 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (241, 1), (2345867, 1)]) (.cons p2 (.cons p3 (.cons p241 (.cons p2345867 .nil)))) (by decide +kernel)
private theorem row25218 : Covered 25218 25219 :=
  one (certified_pair (j:=25218) (d:=165) p10176370717 p10176371047 (by decide +kernel))
private theorem p22124299 : Nat.Prime 22124299 :=
  certified_prime (a:=18) (f:=[(2, 1), (3, 1), (7, 1), (23, 1), (37, 1), (619, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 (.cons p37 (.cons p619 .nil)))))) (by decide +kernel)
private theorem p10177177541 : Nat.Prime 10177177541 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (23, 1), (22124299, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p22124299 .nil)))) (by decide +kernel)
private theorem p2239 : Nat.Prime 2239 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (373, 1)]) (.cons p2 (.cons p3 (.cons p373 .nil))) (by decide +kernel)
private theorem p1191149 : Nat.Prime 1191149 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (19, 1), (2239, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p2239 .nil)))) (by decide +kernel)
private theorem p9529193 : Nat.Prime 9529193 :=
  certified_prime (a:=3) (f:=[(2, 3), (1191149, 1)]) (.cons p2 (.cons p1191149 .nil)) (by decide +kernel)
private theorem p57175159 : Nat.Prime 57175159 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (9529193, 1)]) (.cons p2 (.cons p3 (.cons p9529193 .nil))) (by decide +kernel)
private theorem p10177178303 : Nat.Prime 10177178303 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (89, 1), (57175159, 1)]) (.cons p2 (.cons p89 (.cons p57175159 .nil))) (by decide +kernel)
private theorem row25219 : Covered 25219 25220 :=
  one (certified_pair (j:=25219) (d:=381) p10177177541 p10177178303 (by decide +kernel))
private theorem p1285099 : Nat.Prime 1285099 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (17, 1), (43, 1), (293, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p43 (.cons p293 .nil))))) (by decide +kernel)
private theorem p115658911 : Nat.Prime 115658911 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (1285099, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1285099 .nil)))) (by decide +kernel)
private theorem p10177984169 : Nat.Prime 10177984169 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (11, 1), (115658911, 1)]) (.cons p2 (.cons p11 (.cons p115658911 .nil))) (by decide +kernel)
private theorem p919 : Nat.Prime 919 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 3), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p5083909 : Nat.Prime 5083909 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (461, 1), (919, 1)]) (.cons p2 (.cons p3 (.cons p461 (.cons p919 .nil)))) (by decide +kernel)
private theorem p10177985819 : Nat.Prime 10177985819 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (11, 1), (13, 1), (5083909, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p13 (.cons p5083909 .nil))))) (by decide +kernel)
private theorem row25220 : Covered 25220 25221 :=
  one (certified_pair (j:=25220) (d:=825) p10177984169 p10177985819 (by decide +kernel))
private theorem p883 : Nat.Prime 883 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 2)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p3533 : Nat.Prime 3533 :=
  certified_prime (a:=2) (f:=[(2, 2), (883, 1)]) (.cons p2 (.cons p883 .nil)) (by decide +kernel)
private theorem p53353 : Nat.Prime 53353 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 3), (13, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 .nil)))) (by decide +kernel)
private theorem p10178792047 : Nat.Prime 10178792047 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 3), (3533, 1), (53353, 1)]) (.cons p2 (.cons p3 (.cons p3533 (.cons p53353 .nil)))) (by decide +kernel)
private theorem p2003 : Nat.Prime 2003 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p4007 : Nat.Prime 4007 :=
  certified_prime (a:=5) (f:=[(2, 1), (2003, 1)]) (.cons p2 (.cons p2003 .nil)) (by decide +kernel)
private theorem p32057 : Nat.Prime 32057 :=
  certified_prime (a:=3) (f:=[(2, 3), (4007, 1)]) (.cons p2 (.cons p4007 .nil)) (by decide +kernel)
private theorem p192343 : Nat.Prime 192343 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (32057, 1)]) (.cons p2 (.cons p3 (.cons p32057 .nil))) (by decide +kernel)
private theorem p17310871 : Nat.Prime 17310871 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (192343, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p192343 .nil)))) (by decide +kernel)
private theorem p10178792149 : Nat.Prime 10178792149 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 2), (3, 1), (7, 2), (17310871, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17310871 .nil)))) (by decide +kernel)
private theorem row25221 : Covered 25221 25222 :=
  one (certified_pair (j:=25221) (d:=51) p10178792047 p10178792149 (by decide +kernel))
private theorem p821 : Nat.Prime 821 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (41, 1)]) (.cons p2 (.cons p5 (.cons p41 .nil))) (by decide +kernel)
private theorem p1021 : Nat.Prime 1021 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p55323907 : Nat.Prime 55323907 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (821, 1), (1021, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p821 (.cons p1021 .nil))))) (by decide +kernel)
private theorem p10179598889 : Nat.Prime 10179598889 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (23, 1), (55323907, 1)]) (.cons p2 (.cons p23 (.cons p55323907 .nil))) (by decide +kernel)
private theorem p211969 : Nat.Prime 211969 :=
  certified_prime (a:=11) (f:=[(2, 10), (3, 2), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p36882607 : Nat.Prime 36882607 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (29, 1), (211969, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p211969 .nil)))) (by decide +kernel)
private theorem p221295643 : Nat.Prime 221295643 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (36882607, 1)]) (.cons p2 (.cons p3 (.cons p36882607 .nil))) (by decide +kernel)
private theorem p10179599579 : Nat.Prime 10179599579 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (23, 1), (221295643, 1)]) (.cons p2 (.cons p23 (.cons p221295643 .nil))) (by decide +kernel)
private theorem row25222 : Covered 25222 25223 :=
  one (certified_pair (j:=25222) (d:=345) p10179598889 p10179599579 (by decide +kernel))
private theorem p1951 : Nat.Prime 1951 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p4717519 : Nat.Prime 4717519 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (13, 1), (31, 1), (1951, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p31 (.cons p1951 .nil))))) (by decide +kernel)
private theorem p10180406003 : Nat.Prime 10180406003 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (13, 1), (83, 1), (4717519, 1)]) (.cons p2 (.cons p13 (.cons p83 (.cons p4717519 .nil)))) (by decide +kernel)
private theorem p54151 : Nat.Prime 54151 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 2), (19, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p541511 : Nat.Prime 541511 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (54151, 1)]) (.cons p2 (.cons p5 (.cons p54151 .nil))) (by decide +kernel)
private theorem p10180406801 : Nat.Prime 10180406801 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 4), (5, 2), (47, 1), (541511, 1)]) (.cons p2 (.cons p5 (.cons p47 (.cons p541511 .nil)))) (by decide +kernel)
private theorem row25223 : Covered 25223 25224 :=
  one (certified_pair (j:=25223) (d:=399) p10180406003 p10180406801 (by decide +kernel))
private theorem p35771 : Nat.Prime 35771 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (7, 2), (73, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p73 .nil)))) (by decide +kernel)
private theorem p10181213563 : Nat.Prime 10181213563 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (41, 1), (89, 1), (35771, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p41 (.cons p89 (.cons p35771 .nil)))))) (by decide +kernel)
private theorem p1753 : Nat.Prime 1753 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p73 .nil))) (by decide +kernel)
private theorem p10181213641 : Nat.Prime 10181213641 :=
  certified_prime_with_fuel (fuel:=34) (a:=19) (f:=[(2, 3), (3, 2), (5, 1), (13, 1), (17, 1), (73, 1), (1753, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p17 (.cons p73 (.cons p1753 .nil))))))) (by decide +kernel)
private theorem row25224 : Covered 25224 25225 :=
  one (certified_pair (j:=25224) (d:=39) p10181213563 p10181213641 (by decide +kernel))
private theorem p967 : Nat.Prime 967 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 .nil)))) (by decide +kernel)
private theorem p10182020699 : Nat.Prime 10182020699 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (17, 1), (29, 1), (59, 1), (181, 1), (967, 1)]) (.cons p2 (.cons p17 (.cons p29 (.cons p59 (.cons p181 (.cons p967 .nil)))))) (by decide +kernel)
private theorem p1801 : Nat.Prime 1801 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p3868549 : Nat.Prime 3868549 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (179, 1), (1801, 1)]) (.cons p2 (.cons p3 (.cons p179 (.cons p1801 .nil)))) (by decide +kernel)
private theorem p10182020969 : Nat.Prime 10182020969 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (7, 1), (47, 1), (3868549, 1)]) (.cons p2 (.cons p7 (.cons p47 (.cons p3868549 .nil)))) (by decide +kernel)
private theorem row25225 : Covered 25225 25226 :=
  one (certified_pair (j:=25225) (d:=135) p10182020699 p10182020969 (by decide +kernel))
private theorem p33713 : Nat.Prime 33713 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 2), (43, 1)]) (.cons p2 (.cons p7 (.cons p43 .nil))) (by decide +kernel)
private theorem p67427 : Nat.Prime 67427 :=
  certified_prime (a:=2) (f:=[(2, 1), (33713, 1)]) (.cons p2 (.cons p33713 .nil)) (by decide +kernel)
private theorem p6068431 : Nat.Prime 6068431 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (67427, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p67427 .nil)))) (by decide +kernel)
private theorem p10182827219 : Nat.Prime 10182827219 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (839, 1), (6068431, 1)]) (.cons p2 (.cons p839 (.cons p6068431 .nil))) (by decide +kernel)
private theorem p4817 : Nat.Prime 4817 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (43, 1)]) (.cons p2 (.cons p7 (.cons p43 .nil))) (by decide +kernel)
private theorem p144511 : Nat.Prime 144511 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (4817, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p4817 .nil)))) (by decide +kernel)
private theorem p1734133 : Nat.Prime 1734133 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (144511, 1)]) (.cons p2 (.cons p3 (.cons p144511 .nil))) (by decide +kernel)
private theorem p10182828977 : Nat.Prime 10182828977 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (367, 1), (1734133, 1)]) (.cons p2 (.cons p367 (.cons p1734133 .nil))) (by decide +kernel)
private theorem row25226 : Covered 25226 25227 :=
  one (certified_pair (j:=25226) (d:=879) p10182827219 p10182828977 (by decide +kernel))
private theorem p10331 : Nat.Prime 10331 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (1033, 1)]) (.cons p2 (.cons p5 (.cons p1033 .nil))) (by decide +kernel)
private theorem p20663 : Nat.Prime 20663 :=
  certified_prime (a:=5) (f:=[(2, 1), (10331, 1)]) (.cons p2 (.cons p10331 .nil)) (by decide +kernel)
private theorem p123979 : Nat.Prime 123979 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (20663, 1)]) (.cons p2 (.cons p3 (.cons p20663 .nil))) (by decide +kernel)
private theorem p10183635061 : Nat.Prime 10183635061 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (37, 2), (123979, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 (.cons p123979 .nil))))) (by decide +kernel)
private theorem p6737 : Nat.Prime 6737 :=
  certified_prime (a:=3) (f:=[(2, 4), (421, 1)]) (.cons p2 (.cons p421 .nil)) (by decide +kernel)
private theorem p10183635727 : Nat.Prime 10183635727 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (37, 1), (619, 1), (6737, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p37 (.cons p619 (.cons p6737 .nil)))))) (by decide +kernel)
private theorem row25227 : Covered 25227 25228 :=
  one (certified_pair (j:=25227) (d:=333) p10183635061 p10183635727 (by decide +kernel))
private theorem p3643 : Nat.Prime 3643 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (607, 1)]) (.cons p2 (.cons p3 (.cons p607 .nil))) (by decide +kernel)
private theorem p80147 : Nat.Prime 80147 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (3643, 1)]) (.cons p2 (.cons p11 (.cons p3643 .nil))) (by decide +kernel)
private theorem p3526469 : Nat.Prime 3526469 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (80147, 1)]) (.cons p2 (.cons p11 (.cons p80147 .nil))) (by decide +kernel)
private theorem p10184442473 : Nat.Prime 10184442473 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (19, 2), (3526469, 1)]) (.cons p2 (.cons p19 (.cons p3526469 .nil))) (by decide +kernel)
private theorem p2917 : Nat.Prime 2917 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 6)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p10184442971 : Nat.Prime 10184442971 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (13, 1), (107, 1), (251, 1), (2917, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p107 (.cons p251 (.cons p2917 .nil)))))) (by decide +kernel)
private theorem row25228 : Covered 25228 25229 :=
  one (certified_pair (j:=25228) (d:=249) p10184442473 p10184442971 (by decide +kernel))
private theorem p10091 : Nat.Prime 10091 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (1009, 1)]) (.cons p2 (.cons p5 (.cons p1009 .nil))) (by decide +kernel)
private theorem p10185249941 : Nat.Prime 10185249941 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 2), (5, 1), (109, 1), (463, 1), (10091, 1)]) (.cons p2 (.cons p5 (.cons p109 (.cons p463 (.cons p10091 .nil))))) (by decide +kernel)
private theorem p541711 : Nat.Prime 541711 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 2), (5, 1), (13, 1), (463, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p463 .nil))))) (by decide +kernel)
private theorem p10185250223 : Nat.Prime 10185250223 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 1), (17, 1), (79, 1), (541711, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p79 (.cons p541711 .nil))))) (by decide +kernel)
private theorem row25229 : Covered 25229 25230 :=
  one (certified_pair (j:=25229) (d:=141) p10185249941 p10185250223 (by decide +kernel))
private theorem p3329 : Nat.Prime 3329 :=
  certified_prime (a:=3) (f:=[(2, 8), (13, 1)]) (.cons p2 (.cons p13 .nil)) (by decide +kernel)
private theorem p6659 : Nat.Prime 6659 :=
  certified_prime (a:=2) (f:=[(2, 1), (3329, 1)]) (.cons p2 (.cons p3329 .nil)) (by decide +kernel)
private theorem p412859 : Nat.Prime 412859 :=
  certified_prime (a:=2) (f:=[(2, 1), (31, 1), (6659, 1)]) (.cons p2 (.cons p31 (.cons p6659 .nil))) (by decide +kernel)
private theorem p10186057249 : Nat.Prime 10186057249 :=
  certified_prime_with_fuel (fuel:=34) (a:=17) (f:=[(2, 5), (3, 1), (257, 1), (412859, 1)]) (.cons p2 (.cons p3 (.cons p257 (.cons p412859 .nil)))) (by decide +kernel)
private theorem p1297 : Nat.Prime 1297 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 4)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p915683 : Nat.Prime 915683 :=
  certified_prime (a:=2) (f:=[(2, 1), (353, 1), (1297, 1)]) (.cons p2 (.cons p353 (.cons p1297 .nil))) (by decide +kernel)
private theorem p1697676283 : Nat.Prime 1697676283 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (103, 1), (915683, 1)]) (.cons p2 (.cons p3 (.cons p103 (.cons p915683 .nil)))) (by decide +kernel)
private theorem p10186057699 : Nat.Prime 10186057699 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (1697676283, 1)]) (.cons p2 (.cons p3 (.cons p1697676283 .nil))) (by decide +kernel)
private theorem row25230 : Covered 25230 25231 :=
  one (certified_pair (j:=25230) (d:=225) p10186057249 p10186057699 (by decide +kernel))
private theorem p1877 : Nat.Prime 1877 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (67, 1)]) (.cons p2 (.cons p7 (.cons p67 .nil))) (by decide +kernel)
private theorem p994811 : Nat.Prime 994811 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (53, 1), (1877, 1)]) (.cons p2 (.cons p5 (.cons p53 (.cons p1877 .nil)))) (by decide +kernel)
private theorem p79584881 : Nat.Prime 79584881 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (994811, 1)]) (.cons p2 (.cons p5 (.cons p994811 .nil))) (by decide +kernel)
private theorem p10186864769 : Nat.Prime 10186864769 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 7), (79584881, 1)]) (.cons p2 (.cons p79584881 .nil)) (by decide +kernel)
private theorem p391802501 : Nat.Prime 391802501 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 4), (53, 1), (2957, 1)]) (.cons p2 (.cons p5 (.cons p53 (.cons p2957 .nil)))) (by decide +kernel)
private theorem p10186865027 : Nat.Prime 10186865027 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (13, 1), (391802501, 1)]) (.cons p2 (.cons p13 (.cons p391802501 .nil))) (by decide +kernel)
private theorem row25231 : Covered 25231 25232 :=
  one (certified_pair (j:=25231) (d:=129) p10186864769 p10186865027 (by decide +kernel))
private theorem p2243 : Nat.Prime 2243 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (59, 1)]) (.cons p2 (.cons p19 (.cons p59 .nil))) (by decide +kernel)
private theorem p919631 : Nat.Prime 919631 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (41, 1), (2243, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p2243 .nil)))) (by decide +kernel)
private theorem p10187672219 : Nat.Prime 10187672219 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (29, 1), (191, 1), (919631, 1)]) (.cons p2 (.cons p29 (.cons p191 (.cons p919631 .nil)))) (by decide +kernel)
private theorem p20051 : Nat.Prime 20051 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (401, 1)]) (.cons p2 (.cons p5 (.cons p401 .nil))) (by decide +kernel)
private theorem p10187672489 : Nat.Prime 10187672489 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (7, 1), (43, 1), (211, 1), (20051, 1)]) (.cons p2 (.cons p7 (.cons p43 (.cons p211 (.cons p20051 .nil))))) (by decide +kernel)
private theorem row25232 : Covered 25232 25233 :=
  one (certified_pair (j:=25232) (d:=135) p10187672219 p10187672489 (by decide +kernel))
private theorem p7297 : Nat.Prime 7297 :=
  certified_prime (a:=5) (f:=[(2, 7), (3, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p19 .nil))) (by decide +kernel)
private theorem p43783 : Nat.Prime 43783 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7297, 1)]) (.cons p2 (.cons p3 (.cons p7297 .nil))) (by decide +kernel)
private theorem p10188479233 : Nat.Prime 10188479233 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 8), (3, 2), (101, 1), (43783, 1)]) (.cons p2 (.cons p3 (.cons p101 (.cons p43783 .nil)))) (by decide +kernel)
private theorem p2549 : Nat.Prime 2549 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (13, 1)]) (.cons p2 (.cons p7 (.cons p13 .nil))) (by decide +kernel)
private theorem p4441 : Nat.Prime 4441 :=
  certified_prime (a:=21) (f:=[(2, 3), (3, 1), (5, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 .nil)))) (by decide +kernel)
private theorem p26647 : Nat.Prime 26647 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (4441, 1)]) (.cons p2 (.cons p3 (.cons p4441 .nil))) (by decide +kernel)
private theorem p10188480451 : Nat.Prime 10188480451 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (5, 2), (2549, 1), (26647, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2549 (.cons p26647 .nil))))) (by decide +kernel)
private theorem row25233 : Covered 25233 25234 :=
  one (certified_pair (j:=25233) (d:=609) p10188479233 p10188480451 (by decide +kernel))
private theorem p80141 : Nat.Prime 80141 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (4007, 1)]) (.cons p2 (.cons p5 (.cons p4007 .nil))) (by decide +kernel)
private theorem p10189287023 : Nat.Prime 10189287023 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (151, 1), (421, 1), (80141, 1)]) (.cons p2 (.cons p151 (.cons p421 (.cons p80141 .nil)))) (by decide +kernel)
private theorem p172993 : Nat.Prime 172993 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1), (17, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p53 .nil)))) (by decide +kernel)
private theorem p10189287701 : Nat.Prime 10189287701 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 2), (19, 1), (31, 1), (172993, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p31 (.cons p172993 .nil))))) (by decide +kernel)
private theorem row25234 : Covered 25234 25235 :=
  one (certified_pair (j:=25234) (d:=339) p10189287023 p10189287701 (by decide +kernel))
private theorem p8761 : Nat.Prime 8761 :=
  certified_prime (a:=23) (f:=[(2, 3), (3, 1), (5, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p73 .nil)))) (by decide +kernel)
private theorem p41089091 : Nat.Prime 41089091 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (67, 1), (8761, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p67 (.cons p8761 .nil))))) (by decide +kernel)
private theorem p10190094569 : Nat.Prime 10190094569 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (31, 1), (41089091, 1)]) (.cons p2 (.cons p31 (.cons p41089091 .nil))) (by decide +kernel)
private theorem p148817 : Nat.Prime 148817 :=
  certified_prime (a:=3) (f:=[(2, 4), (71, 1), (131, 1)]) (.cons p2 (.cons p71 (.cons p131 .nil))) (by decide +kernel)
private theorem p10190095259 : Nat.Prime 10190095259 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (67, 1), (73, 1), (148817, 1)]) (.cons p2 (.cons p7 (.cons p67 (.cons p73 (.cons p148817 .nil))))) (by decide +kernel)
private theorem row25235 : Covered 25235 25236 :=
  one (certified_pair (j:=25235) (d:=345) p10190094569 p10190095259 (by decide +kernel))
private theorem p4643 : Nat.Prime 4643 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (211, 1)]) (.cons p2 (.cons p11 (.cons p211 .nil))) (by decide +kernel)
private theorem p10190902129 : Nat.Prime 10190902129 :=
  certified_prime_with_fuel (fuel:=34) (a:=19) (f:=[(2, 4), (3, 1), (11, 1), (4157, 1), (4643, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p4157 (.cons p4643 .nil))))) (by decide +kernel)
private theorem p56616127 : Nat.Prime 56616127 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (83, 1), (109, 1), (149, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p83 (.cons p109 (.cons p149 .nil)))))) (by decide +kernel)
private theorem p1698483811 : Nat.Prime 1698483811 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (5, 1), (56616127, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p56616127 .nil)))) (by decide +kernel)
private theorem p10190902867 : Nat.Prime 10190902867 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (1698483811, 1)]) (.cons p2 (.cons p3 (.cons p1698483811 .nil))) (by decide +kernel)
private theorem row25236 : Covered 25236 25237 :=
  one (certified_pair (j:=25236) (d:=369) p10190902129 p10190902867 (by decide +kernel))
private theorem p6121 : Nat.Prime 6121 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (5, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p10191709841 : Nat.Prime 10191709841 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (5, 1), (13, 1), (1601, 1), (6121, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p1601 (.cons p6121 .nil))))) (by decide +kernel)
private theorem p603989 : Nat.Prime 603989 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (11, 1), (37, 1), (53, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p37 (.cons p53 .nil))))) (by decide +kernel)
private theorem p10191710387 : Nat.Prime 10191710387 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (11, 1), (13, 1), (59, 1), (603989, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p59 (.cons p603989 .nil))))) (by decide +kernel)
private theorem row25237 : Covered 25237 25238 :=
  one (certified_pair (j:=25237) (d:=273) p10191709841 p10191710387 (by decide +kernel))
private theorem p887 : Nat.Prime 887 :=
  certified_prime (a:=5) (f:=[(2, 1), (443, 1)]) (.cons p2 (.cons p443 .nil)) (by decide +kernel)
private theorem p11491 : Nat.Prime 11491 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (383, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p383 .nil)))) (by decide +kernel)
private theorem p203850341 : Nat.Prime 203850341 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (887, 1), (11491, 1)]) (.cons p2 (.cons p5 (.cons p887 (.cons p11491 .nil)))) (by decide +kernel)
private theorem p10192517051 : Nat.Prime 10192517051 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (5, 2), (203850341, 1)]) (.cons p2 (.cons p5 (.cons p203850341 .nil))) (by decide +kernel)
private theorem p1699 : Nat.Prime 1699 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (283, 1)]) (.cons p2 (.cons p3 (.cons p283 .nil))) (by decide +kernel)
private theorem p749891 : Nat.Prime 749891 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (31, 1), (41, 1), (59, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p41 (.cons p59 .nil))))) (by decide +kernel)
private theorem p10192518473 : Nat.Prime 10192518473 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (1699, 1), (749891, 1)]) (.cons p2 (.cons p1699 (.cons p749891 .nil))) (by decide +kernel)
private theorem row25238 : Covered 25238 25239 :=
  one (certified_pair (j:=25238) (d:=711) p10192517051 p10192518473 (by decide +kernel))
private theorem p7237 : Nat.Prime 7237 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (67, 1)]) (.cons p2 (.cons p3 (.cons p67 .nil))) (by decide +kernel)
private theorem p1085551 : Nat.Prime 1085551 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (5, 2), (7237, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7237 .nil)))) (by decide +kernel)
private theorem p10193323891 : Nat.Prime 10193323891 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (3, 1), (5, 1), (313, 1), (1085551, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p313 (.cons p1085551 .nil))))) (by decide +kernel)
private theorem p35969 : Nat.Prime 35969 :=
  certified_prime (a:=3) (f:=[(2, 7), (281, 1)]) (.cons p2 (.cons p281 .nil)) (by decide +kernel)
private theorem p70786993 : Nat.Prime 70786993 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (41, 1), (35969, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p35969 .nil)))) (by decide +kernel)
private theorem p10193326993 : Nat.Prime 10193326993 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 4), (3, 2), (70786993, 1)]) (.cons p2 (.cons p3 (.cons p70786993 .nil))) (by decide +kernel)
private theorem row25239 : Covered 25239 25240 :=
  one (certified_pair (j:=25239) (d:=1551) p10193323891 p10193326993 (by decide +kernel))
private theorem p1531 : Nat.Prime 1531 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p83231 : Nat.Prime 83231 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (29, 1), (41, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p29 (.cons p41 .nil))))) (by decide +kernel)
private theorem p10194132881 : Nat.Prime 10194132881 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 4), (5, 1), (1531, 1), (83231, 1)]) (.cons p2 (.cons p5 (.cons p1531 (.cons p83231 .nil)))) (by decide +kernel)
private theorem p416393 : Nat.Prime 416393 :=
  certified_prime (a:=3) (f:=[(2, 3), (23, 1), (31, 1), (73, 1)]) (.cons p2 (.cons p23 (.cons p31 (.cons p73 .nil)))) (by decide +kernel)
private theorem p10194133427 : Nat.Prime 10194133427 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (12241, 1), (416393, 1)]) (.cons p2 (.cons p12241 (.cons p416393 .nil))) (by decide +kernel)
private theorem row25240 : Covered 25240 25241 :=
  one (certified_pair (j:=25240) (d:=273) p10194132881 p10194133427 (by decide +kernel))
private theorem p295283 : Nat.Prime 295283 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (41, 1), (277, 1)]) (.cons p2 (.cons p13 (.cons p41 (.cons p277 .nil)))) (by decide +kernel)
private theorem p10194940859 : Nat.Prime 10194940859 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (61, 1), (283, 1), (295283, 1)]) (.cons p2 (.cons p61 (.cons p283 (.cons p295283 .nil)))) (by decide +kernel)
private theorem p1063 : Nat.Prime 1063 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (59, 1)]) (.cons p2 (.cons p3 (.cons p59 .nil))) (by decide +kernel)
private theorem p1828361 : Nat.Prime 1828361 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (43, 1), (1063, 1)]) (.cons p2 (.cons p5 (.cons p43 (.cons p1063 .nil)))) (by decide +kernel)
private theorem p10194940937 : Nat.Prime 10194940937 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (17, 1), (41, 1), (1828361, 1)]) (.cons p2 (.cons p17 (.cons p41 (.cons p1828361 .nil)))) (by decide +kernel)
private theorem row25241 : Covered 25241 25242 :=
  one (certified_pair (j:=25241) (d:=39) p10194940859 p10194940937 (by decide +kernel))
private theorem p6997 : Nat.Prime 6997 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (11, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p53 .nil)))) (by decide +kernel)
private theorem p467 : Nat.Prime 467 :=
  certified_prime (a:=2) (f:=[(2, 1), (233, 1)]) (.cons p2 (.cons p233 .nil)) (by decide +kernel)
private theorem p12143 : Nat.Prime 12143 :=
  certified_prime (a:=10) (f:=[(2, 1), (13, 1), (467, 1)]) (.cons p2 (.cons p13 (.cons p467 .nil))) (by decide +kernel)
private theorem p169929143 : Nat.Prime 169929143 :=
  certified_prime (a:=5) (f:=[(2, 1), (6997, 1), (12143, 1)]) (.cons p2 (.cons p6997 (.cons p12143 .nil))) (by decide +kernel)
private theorem p10195748581 : Nat.Prime 10195748581 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (169929143, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p169929143 .nil)))) (by decide +kernel)
private theorem p80918641 : Nat.Prime 80918641 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 2), (5, 1), (11, 1), (17, 1), (601, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p17 (.cons p601 .nil)))))) (by decide +kernel)
private theorem p10195748767 : Nat.Prime 10195748767 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (3, 2), (7, 1), (80918641, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p80918641 .nil)))) (by decide +kernel)
private theorem row25242 : Covered 25242 25243 :=
  one (certified_pair (j:=25242) (d:=93) p10195748581 p10195748767 (by decide +kernel))
private theorem p7699 : Nat.Prime 7699 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1283, 1)]) (.cons p2 (.cons p3 (.cons p1283 .nil))) (by decide +kernel)
private theorem p29133017 : Nat.Prime 29133017 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (43, 1), (7699, 1)]) (.cons p2 (.cons p11 (.cons p43 (.cons p7699 .nil)))) (by decide +kernel)
private theorem p10196555951 : Nat.Prime 10196555951 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 2), (7, 1), (29133017, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p29133017 .nil)))) (by decide +kernel)
private theorem p1873 : Nat.Prime 1873 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p18731 : Nat.Prime 18731 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (1873, 1)]) (.cons p2 (.cons p5 (.cons p1873 .nil))) (by decide +kernel)
private theorem p2549139253 : Nat.Prime 2549139253 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (11, 1), (1031, 1), (18731, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p1031 (.cons p18731 .nil))))) (by decide +kernel)
private theorem p10196557013 : Nat.Prime 10196557013 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (2549139253, 1)]) (.cons p2 (.cons p2549139253 .nil)) (by decide +kernel)
private theorem row25243 : Covered 25243 25244 :=
  one (certified_pair (j:=25243) (d:=531) p10196555951 p10196557013 (by decide +kernel))
private theorem p6679 : Nat.Prime 6679 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (7, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p53 .nil)))) (by decide +kernel)
private theorem p26717 : Nat.Prime 26717 :=
  certified_prime (a:=2) (f:=[(2, 2), (6679, 1)]) (.cons p2 (.cons p6679 .nil)) (by decide +kernel)
private theorem p534341 : Nat.Prime 534341 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (26717, 1)]) (.cons p2 (.cons p5 (.cons p26717 .nil))) (by decide +kernel)
private theorem p5098681823 : Nat.Prime 5098681823 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (13, 1), (367, 1), (534341, 1)]) (.cons p2 (.cons p13 (.cons p367 (.cons p534341 .nil)))) (by decide +kernel)
private theorem p10197363647 : Nat.Prime 10197363647 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (5098681823, 1)]) (.cons p2 (.cons p5098681823 .nil)) (by decide +kernel)
private theorem p12757 : Nat.Prime 12757 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1063, 1)]) (.cons p2 (.cons p3 (.cons p1063 .nil))) (by decide +kernel)
private theorem p76543 : Nat.Prime 76543 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (12757, 1)]) (.cons p2 (.cons p3 (.cons p12757 .nil))) (by decide +kernel)
private theorem p28014739 : Nat.Prime 28014739 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (61, 1), (76543, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p76543 .nil)))) (by decide +kernel)
private theorem p10197364997 : Nat.Prime 10197364997 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (13, 1), (28014739, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p28014739 .nil)))) (by decide +kernel)
private theorem row25244 : Covered 25244 25245 :=
  one (certified_pair (j:=25244) (d:=675) p10197363647 p10197364997 (by decide +kernel))
private theorem p849847673 : Nat.Prime 849847673 :=
  certified_prime (a:=3) (f:=[(2, 3), (37, 1), (41, 1), (239, 1), (293, 1)]) (.cons p2 (.cons p37 (.cons p41 (.cons p239 (.cons p293 .nil))))) (by decide +kernel)
private theorem p10198172077 : Nat.Prime 10198172077 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (849847673, 1)]) (.cons p2 (.cons p3 (.cons p849847673 .nil))) (by decide +kernel)
private theorem p4019 : Nat.Prime 4019 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (41, 1)]) (.cons p2 (.cons p7 (.cons p41 .nil))) (by decide +kernel)
private theorem p10198172311 : Nat.Prime 10198172311 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 1), (3, 1), (5, 1), (41, 1), (2063, 1), (4019, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 (.cons p2063 (.cons p4019 .nil)))))) (by decide +kernel)
private theorem row25245 : Covered 25245 25246 :=
  one (certified_pair (j:=25245) (d:=117) p10198172077 p10198172311 (by decide +kernel))
private theorem p109073 : Nat.Prime 109073 :=
  certified_prime (a:=3) (f:=[(2, 4), (17, 1), (401, 1)]) (.cons p2 (.cons p17 (.cons p401 .nil))) (by decide +kernel)
private theorem p10198979939 : Nat.Prime 10198979939 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (6679, 1), (109073, 1)]) (.cons p2 (.cons p7 (.cons p6679 (.cons p109073 .nil)))) (by decide +kernel)
private theorem p7773613 : Nat.Prime 7773613 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (11, 1), (47, 1), (179, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p47 (.cons p179 .nil)))))) (by decide +kernel)
private theorem p10198980257 : Nat.Prime 10198980257 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (41, 1), (7773613, 1)]) (.cons p2 (.cons p41 (.cons p7773613 .nil))) (by decide +kernel)
private theorem row25246 : Covered 25246 25247 :=
  one (certified_pair (j:=25246) (d:=159) p10198979939 p10198980257 (by decide +kernel))
private theorem p2083 : Nat.Prime 2083 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (347, 1)]) (.cons p2 (.cons p3 (.cons p347 .nil))) (by decide +kernel)
private theorem p3157829 : Nat.Prime 3157829 :=
  certified_prime (a:=2) (f:=[(2, 2), (379, 1), (2083, 1)]) (.cons p2 (.cons p379 (.cons p2083 .nil))) (by decide +kernel)
private theorem p10199787671 : Nat.Prime 10199787671 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 1), (5, 1), (17, 1), (19, 1), (3157829, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p19 (.cons p3157829 .nil))))) (by decide +kernel)
private theorem p4093013 : Nat.Prime 4093013 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (11, 1), (97, 1), (137, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p97 (.cons p137 .nil))))) (by decide +kernel)
private theorem p10199788397 : Nat.Prime 10199788397 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (89, 1), (4093013, 1)]) (.cons p2 (.cons p7 (.cons p89 (.cons p4093013 .nil)))) (by decide +kernel)
private theorem row25247 : Covered 25247 25248 :=
  one (certified_pair (j:=25247) (d:=363) p10199787671 p10199788397 (by decide +kernel))
private theorem p1327 : Nat.Prime 1327 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 .nil)))) (by decide +kernel)
private theorem p32029 : Nat.Prime 32029 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (17, 1), (157, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p157 .nil)))) (by decide +kernel)
private theorem p10200595921 : Nat.Prime 10200595921 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 4), (3, 1), (5, 1), (1327, 1), (32029, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1327 (.cons p32029 .nil))))) (by decide +kernel)
private theorem p2418349 : Nat.Prime 2418349 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (79, 1), (2551, 1)]) (.cons p2 (.cons p3 (.cons p79 (.cons p2551 .nil)))) (by decide +kernel)
private theorem p10200596083 : Nat.Prime 10200596083 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (19, 1), (37, 1), (2418349, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p37 (.cons p2418349 .nil))))) (by decide +kernel)
private theorem row25248 : Covered 25248 25249 :=
  one (certified_pair (j:=25248) (d:=81) p10200595921 p10200596083 (by decide +kernel))
private theorem p1889 : Nat.Prime 1889 :=
  certified_prime (a:=3) (f:=[(2, 5), (59, 1)]) (.cons p2 (.cons p59 .nil)) (by decide +kernel)
private theorem p3779 : Nat.Prime 3779 :=
  certified_prime (a:=2) (f:=[(2, 1), (1889, 1)]) (.cons p2 (.cons p1889 .nil)) (by decide +kernel)
private theorem p79397 : Nat.Prime 79397 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 1), (863, 1)]) (.cons p2 (.cons p23 (.cons p863 .nil))) (by decide +kernel)
private theorem p10201402943 : Nat.Prime 10201402943 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (17, 1), (3779, 1), (79397, 1)]) (.cons p2 (.cons p17 (.cons p3779 (.cons p79397 .nil)))) (by decide +kernel)
private theorem p3943 : Nat.Prime 3943 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (73, 1)]) (.cons p2 (.cons p3 (.cons p73 .nil))) (by decide +kernel)
private theorem p157721 : Nat.Prime 157721 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (3943, 1)]) (.cons p2 (.cons p5 (.cons p3943 .nil))) (by decide +kernel)
private theorem p946327 : Nat.Prime 946327 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (157721, 1)]) (.cons p2 (.cons p3 (.cons p157721 .nil))) (by decide +kernel)
private theorem p10201405061 : Nat.Prime 10201405061 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 2), (5, 1), (7, 2), (11, 1), (946327, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p946327 .nil))))) (by decide +kernel)
private theorem row25249 : Covered 25249 25250 :=
  one (certified_pair (j:=25249) (d:=1059) p10201402943 p10201405061 (by decide +kernel))
private theorem p25253 : Nat.Prime 25253 :=
  certified_prime (a:=2) (f:=[(2, 2), (59, 1), (107, 1)]) (.cons p2 (.cons p59 (.cons p107 .nil))) (by decide +kernel)
private theorem p10202212001 : Nat.Prime 10202212001 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (5, 3), (101, 1), (25253, 1)]) (.cons p2 (.cons p5 (.cons p101 (.cons p25253 .nil)))) (by decide +kernel)
private theorem p999433 : Nat.Prime 999433 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (7, 1), (661, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p661 .nil)))) (by decide +kernel)
private theorem p5101106033 : Nat.Prime 5101106033 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (11, 1), (29, 1), (999433, 1)]) (.cons p2 (.cons p11 (.cons p29 (.cons p999433 .nil)))) (by decide +kernel)
private theorem p10202212067 : Nat.Prime 10202212067 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5101106033, 1)]) (.cons p2 (.cons p5101106033 .nil)) (by decide +kernel)
private theorem row25250 : Covered 25250 25251 :=
  one (certified_pair (j:=25250) (d:=33) p10202212001 p10202212067 (by decide +kernel))
private theorem p35427151 : Nat.Prime 35427151 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 2), (11, 1), (17, 1), (421, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p17 (.cons p421 .nil)))))) (by decide +kernel)
private theorem p212562907 : Nat.Prime 212562907 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (35427151, 1)]) (.cons p2 (.cons p3 (.cons p35427151 .nil))) (by decide +kernel)
private theorem p850251629 : Nat.Prime 850251629 :=
  certified_prime (a:=2) (f:=[(2, 2), (212562907, 1)]) (.cons p2 (.cons p212562907 .nil)) (by decide +kernel)
private theorem p10203019549 : Nat.Prime 10203019549 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 2), (3, 1), (850251629, 1)]) (.cons p2 (.cons p3 (.cons p850251629 .nil))) (by decide +kernel)
private theorem p2381 : Nat.Prime 2381 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p28573 : Nat.Prime 28573 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (2381, 1)]) (.cons p2 (.cons p3 (.cons p2381 .nil))) (by decide +kernel)
private theorem p171439 : Nat.Prime 171439 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (28573, 1)]) (.cons p2 (.cons p3 (.cons p28573 .nil))) (by decide +kernel)
private theorem p10203020647 : Nat.Prime 10203020647 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (13, 1), (109, 1), (171439, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p109 (.cons p171439 .nil)))))) (by decide +kernel)
private theorem row25251 : Covered 25251 25252 :=
  one (certified_pair (j:=25251) (d:=549) p10203019549 p10203020647 (by decide +kernel))
private theorem p3109 : Nat.Prime 3109 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p37 .nil)))) (by decide +kernel)
private theorem p31091 : Nat.Prime 31091 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (3109, 1)]) (.cons p2 (.cons p5 (.cons p3109 .nil))) (by decide +kernel)
private theorem p994913 : Nat.Prime 994913 :=
  certified_prime (a:=3) (f:=[(2, 5), (31091, 1)]) (.cons p2 (.cons p31091 .nil)) (by decide +kernel)
private theorem p10203827729 : Nat.Prime 10203827729 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (641, 1), (994913, 1)]) (.cons p2 (.cons p641 (.cons p994913 .nil))) (by decide +kernel)
private theorem p907 : Nat.Prime 907 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p151 .nil))) (by decide +kernel)
private theorem p54421 : Nat.Prime 54421 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (907, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p907 .nil)))) (by decide +kernel)
private theorem p10203828659 : Nat.Prime 10203828659 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (241, 1), (389, 1), (54421, 1)]) (.cons p2 (.cons p241 (.cons p389 (.cons p54421 .nil)))) (by decide +kernel)
private theorem row25252 : Covered 25252 25253 :=
  one (certified_pair (j:=25252) (d:=465) p10203827729 p10203828659 (by decide +kernel))
private theorem p683 : Nat.Prime 683 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (31, 1)]) (.cons p2 (.cons p11 (.cons p31 .nil))) (by decide +kernel)
private theorem p1367 : Nat.Prime 1367 :=
  certified_prime (a:=5) (f:=[(2, 1), (683, 1)]) (.cons p2 (.cons p683 .nil)) (by decide +kernel)
private theorem p10204635863 : Nat.Prime 10204635863 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (19, 1), (31, 1), (1367, 1), (6337, 1)]) (.cons p2 (.cons p19 (.cons p31 (.cons p1367 (.cons p6337 .nil))))) (by decide +kernel)
private theorem p41621 : Nat.Prime 41621 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (2081, 1)]) (.cons p2 (.cons p5 (.cons p2081 .nil))) (by decide +kernel)
private theorem p10204636781 : Nat.Prime 10204636781 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 2), (5, 1), (13, 1), (23, 1), (41, 1), (41621, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p23 (.cons p41 (.cons p41621 .nil)))))) (by decide +kernel)
private theorem row25253 : Covered 25253 25254 :=
  one (certified_pair (j:=25253) (d:=459) p10204635863 p10204636781 (by decide +kernel))
private theorem p2647 : Nat.Prime 2647 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (7, 2)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p121763 : Nat.Prime 121763 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (2647, 1)]) (.cons p2 (.cons p23 (.cons p2647 .nil))) (by decide +kernel)
private theorem p10205444083 : Nat.Prime 10205444083 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (61, 1), (229, 1), (121763, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p229 (.cons p121763 .nil))))) (by decide +kernel)
private theorem p53087 : Nat.Prime 53087 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (19, 1), (127, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p127 .nil)))) (by decide +kernel)
private theorem p10205444881 : Nat.Prime 10205444881 :=
  certified_prime_with_fuel (fuel:=34) (a:=19) (f:=[(2, 4), (3, 3), (5, 1), (89, 1), (53087, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p89 (.cons p53087 .nil))))) (by decide +kernel)
private theorem row25254 : Covered 25254 25255 :=
  one (certified_pair (j:=25254) (d:=399) p10205444083 p10205444881 (by decide +kernel))
private theorem p1907 : Nat.Prime 1907 :=
  certified_prime (a:=2) (f:=[(2, 1), (953, 1)]) (.cons p2 (.cons p953 .nil)) (by decide +kernel)
private theorem p72467 : Nat.Prime 72467 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (1907, 1)]) (.cons p2 (.cons p19 (.cons p1907 .nil))) (by decide +kernel)
private theorem p10206252281 : Nat.Prime 10206252281 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 3), (5, 1), (7, 1), (503, 1), (72467, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p503 (.cons p72467 .nil))))) (by decide +kernel)
private theorem p18341 : Nat.Prime 18341 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (7, 1), (131, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p131 .nil)))) (by decide +kernel)
private theorem p134292803 : Nat.Prime 134292803 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (523, 1), (18341, 1)]) (.cons p2 (.cons p7 (.cons p523 (.cons p18341 .nil)))) (by decide +kernel)
private theorem p268585607 : Nat.Prime 268585607 :=
  certified_prime (a:=5) (f:=[(2, 1), (134292803, 1)]) (.cons p2 (.cons p134292803 .nil)) (by decide +kernel)
private theorem p10206253067 : Nat.Prime 10206253067 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (19, 1), (268585607, 1)]) (.cons p2 (.cons p19 (.cons p268585607 .nil))) (by decide +kernel)
private theorem row25255 : Covered 25255 25256 :=
  one (certified_pair (j:=25255) (d:=393) p10206252281 p10206253067 (by decide +kernel))
private theorem p79493 : Nat.Prime 79493 :=
  certified_prime (a:=5) (f:=[(2, 2), (7, 1), (17, 1), (167, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p167 .nil)))) (by decide +kernel)
private theorem p10207060187 : Nat.Prime 10207060187 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (19, 1), (31, 1), (109, 1), (79493, 1)]) (.cons p2 (.cons p19 (.cons p31 (.cons p109 (.cons p79493 .nil))))) (by decide +kernel)
private theorem p881 : Nat.Prime 881 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (11, 1)]) (.cons p2 (.cons p5 (.cons p11 .nil))) (by decide +kernel)
private theorem p24137 : Nat.Prime 24137 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (431, 1)]) (.cons p2 (.cons p7 (.cons p431 .nil))) (by decide +kernel)
private theorem p1448221 : Nat.Prime 1448221 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (24137, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p24137 .nil)))) (by decide +kernel)
private theorem p10207061609 : Nat.Prime 10207061609 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (881, 1), (1448221, 1)]) (.cons p2 (.cons p881 (.cons p1448221 .nil))) (by decide +kernel)
private theorem row25256 : Covered 25256 25257 :=
  one (certified_pair (j:=25256) (d:=711) p10207060187 p10207061609 (by decide +kernel))
private theorem p5209 : Nat.Prime 5209 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 1), (7, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 .nil)))) (by decide +kernel)
private theorem p10207868941 : Nat.Prime 10207868941 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 3), (5, 1), (19, 1), (191, 1), (5209, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p191 (.cons p5209 .nil)))))) (by decide +kernel)
private theorem p2969 : Nat.Prime 2969 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (53, 1)]) (.cons p2 (.cons p7 (.cons p53 .nil))) (by decide +kernel)
private theorem p5939 : Nat.Prime 5939 :=
  certified_prime (a:=2) (f:=[(2, 1), (2969, 1)]) (.cons p2 (.cons p2969 .nil)) (by decide +kernel)
private theorem p1140289 : Nat.Prime 1140289 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 1), (5939, 1)]) (.cons p2 (.cons p3 (.cons p5939 .nil))) (by decide +kernel)
private theorem p4561157 : Nat.Prime 4561157 :=
  certified_prime (a:=2) (f:=[(2, 2), (1140289, 1)]) (.cons p2 (.cons p1140289 .nil)) (by decide +kernel)
private theorem p10207869367 : Nat.Prime 10207869367 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (3, 1), (373, 1), (4561157, 1)]) (.cons p2 (.cons p3 (.cons p373 (.cons p4561157 .nil)))) (by decide +kernel)
private theorem row25257 : Covered 25257 25258 :=
  one (certified_pair (j:=25257) (d:=213) p10207868941 p10207869367 (by decide +kernel))
private theorem p6329 : Nat.Prime 6329 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (113, 1)]) (.cons p2 (.cons p7 (.cons p113 .nil))) (by decide +kernel)
private theorem p10208677001 : Nat.Prime 10208677001 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 3), (5, 3), (1613, 1), (6329, 1)]) (.cons p2 (.cons p5 (.cons p1613 (.cons p6329 .nil)))) (by decide +kernel)
private theorem p192377 : Nat.Prime 192377 :=
  certified_prime (a:=3) (f:=[(2, 3), (139, 1), (173, 1)]) (.cons p2 (.cons p139 (.cons p173 .nil))) (by decide +kernel)
private theorem p10208677883 : Nat.Prime 10208677883 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (13, 2), (157, 1), (192377, 1)]) (.cons p2 (.cons p13 (.cons p157 (.cons p192377 .nil)))) (by decide +kernel)
private theorem row25258 : Covered 25258 25259 :=
  one (certified_pair (j:=25258) (d:=441) p10208677001 p10208677883 (by decide +kernel))
private theorem p26687 : Nat.Prime 26687 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (1213, 1)]) (.cons p2 (.cons p11 (.cons p1213 .nil))) (by decide +kernel)
private theorem p729248963 : Nat.Prime 729248963 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (1051, 1), (26687, 1)]) (.cons p2 (.cons p13 (.cons p1051 (.cons p26687 .nil)))) (by decide +kernel)
private theorem p10209485483 : Nat.Prime 10209485483 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (729248963, 1)]) (.cons p2 (.cons p7 (.cons p729248963 .nil))) (by decide +kernel)
private theorem p1510279 : Nat.Prime 1510279 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 2), (11, 1), (467, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p467 .nil))))) (by decide +kernel)
private theorem p10209486041 : Nat.Prime 10209486041 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 1), (13, 2), (1510279, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p1510279 .nil)))) (by decide +kernel)
private theorem row25259 : Covered 25259 25260 :=
  one (certified_pair (j:=25259) (d:=279) p10209485483 p10209486041 (by decide +kernel))
private theorem p144409 : Nat.Prime 144409 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (11, 1), (547, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p547 .nil)))) (by decide +kernel)
private theorem p10210293937 : Nat.Prime 10210293937 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 4), (3, 2), (491, 1), (144409, 1)]) (.cons p2 (.cons p3 (.cons p491 (.cons p144409 .nil)))) (by decide +kernel)
private theorem p11273 : Nat.Prime 11273 :=
  certified_prime (a:=3) (f:=[(2, 3), (1409, 1)]) (.cons p2 (.cons p1409 .nil)) (by decide +kernel)
private theorem p10210294291 : Nat.Prime 10210294291 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (19, 1), (227, 1), (11273, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p19 (.cons p227 (.cons p11273 .nil))))))) (by decide +kernel)
private theorem row25260 : Covered 25260 25261 :=
  one (certified_pair (j:=25260) (d:=177) p10210293937 p10210294291 (by decide +kernel))
private theorem p7459 : Nat.Prime 7459 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p113 .nil)))) (by decide +kernel)
private theorem p342241 : Nat.Prime 342241 :=
  certified_prime (a:=19) (f:=[(2, 5), (3, 1), (5, 1), (23, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p31 .nil))))) (by decide +kernel)
private theorem p10211102477 : Nat.Prime 10211102477 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7459, 1), (342241, 1)]) (.cons p2 (.cons p7459 (.cons p342241 .nil))) (by decide +kernel)
private theorem p6113 : Nat.Prime 6113 :=
  certified_prime (a:=3) (f:=[(2, 5), (191, 1)]) (.cons p2 (.cons p191 .nil)) (by decide +kernel)
private theorem p12227 : Nat.Prime 12227 :=
  certified_prime (a:=2) (f:=[(2, 1), (6113, 1)]) (.cons p2 (.cons p6113 .nil)) (by decide +kernel)
private theorem p73363 : Nat.Prime 73363 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (12227, 1)]) (.cons p2 (.cons p3 (.cons p12227 .nil))) (by decide +kernel)
private theorem p10211102519 : Nat.Prime 10211102519 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (69593, 1), (73363, 1)]) (.cons p2 (.cons p69593 (.cons p73363 .nil))) (by decide +kernel)
private theorem row25261 : Covered 25261 25262 :=
  one (certified_pair (j:=25261) (d:=21) p10211102477 p10211102519 (by decide +kernel))
private theorem p5441 : Nat.Prime 5441 :=
  certified_prime (a:=3) (f:=[(2, 6), (5, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p17 .nil))) (by decide +kernel)
private theorem p10883 : Nat.Prime 10883 :=
  certified_prime (a:=2) (f:=[(2, 1), (5441, 1)]) (.cons p2 (.cons p5441 .nil)) (by decide +kernel)
private theorem p10211910689 : Nat.Prime 10211910689 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (7, 1), (59, 1), (71, 1), (10883, 1)]) (.cons p2 (.cons p7 (.cons p59 (.cons p71 (.cons p10883 .nil))))) (by decide +kernel)
private theorem p35705983 : Nat.Prime 35705983 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 2), (23, 1), (1531, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p23 (.cons p1531 .nil))))) (by decide +kernel)
private theorem p10211911139 : Nat.Prime 10211911139 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (11, 1), (13, 1), (35705983, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p35705983 .nil)))) (by decide +kernel)
private theorem row25262 : Covered 25262 25263 :=
  one (certified_pair (j:=25262) (d:=225) p10211910689 p10211911139 (by decide +kernel))
private theorem p1702119871 : Nat.Prime 1702119871 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (5, 1), (11, 1), (1123, 1), (1531, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p1123 (.cons p1531 .nil)))))) (by decide +kernel)
private theorem p10212719227 : Nat.Prime 10212719227 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (1702119871, 1)]) (.cons p2 (.cons p3 (.cons p1702119871 .nil))) (by decide +kernel)
private theorem p2089 : Nat.Prime 2089 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p626701 : Nat.Prime 626701 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 2), (2089, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2089 .nil)))) (by decide +kernel)
private theorem p10212719497 : Nat.Prime 10212719497 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (3, 1), (7, 1), (97, 1), (626701, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p97 (.cons p626701 .nil))))) (by decide +kernel)
private theorem row25263 : Covered 25263 25264 :=
  one (certified_pair (j:=25263) (d:=135) p10212719227 p10212719497 (by decide +kernel))
private theorem p51521 : Nat.Prime 51521 :=
  certified_prime (a:=3) (f:=[(2, 6), (5, 1), (7, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p23 .nil)))) (by decide +kernel)
private theorem p2163883 : Nat.Prime 2163883 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (51521, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p51521 .nil)))) (by decide +kernel)
private theorem p10213527761 : Nat.Prime 10213527761 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (5, 1), (59, 1), (2163883, 1)]) (.cons p2 (.cons p5 (.cons p59 (.cons p2163883 .nil)))) (by decide +kernel)
private theorem p10213527923 : Nat.Prime 10213527923 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (13, 1), (29, 1), (53, 1), (131, 1), (1951, 1)]) (.cons p2 (.cons p13 (.cons p29 (.cons p53 (.cons p131 (.cons p1951 .nil)))))) (by decide +kernel)
private theorem row25264 : Covered 25264 25265 :=
  one (certified_pair (j:=25264) (d:=81) p10213527761 p10213527923 (by decide +kernel))
private theorem p2447 : Nat.Prime 2447 :=
  certified_prime (a:=5) (f:=[(2, 1), (1223, 1)]) (.cons p2 (.cons p1223 .nil)) (by decide +kernel)
private theorem p1043557 : Nat.Prime 1043557 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (19, 1), (23, 1), (199, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p23 (.cons p199 .nil))))) (by decide +kernel)
private theorem p5107167959 : Nat.Prime 5107167959 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (2447, 1), (1043557, 1)]) (.cons p2 (.cons p2447 (.cons p1043557 .nil))) (by decide +kernel)
private theorem p10214335919 : Nat.Prime 10214335919 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5107167959, 1)]) (.cons p2 (.cons p5107167959 .nil)) (by decide +kernel)
private theorem p2719 : Nat.Prime 2719 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (151, 1)]) (.cons p2 (.cons p3 (.cons p151 .nil))) (by decide +kernel)
private theorem p10214336789 : Nat.Prime 10214336789 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (43, 1), (2719, 1), (21841, 1)]) (.cons p2 (.cons p43 (.cons p2719 (.cons p21841 .nil)))) (by decide +kernel)
private theorem row25265 : Covered 25265 25266 :=
  one (certified_pair (j:=25265) (d:=435) p10214335919 p10214336789 (by decide +kernel))
private theorem p1723 : Nat.Prime 1723 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p41 .nil)))) (by decide +kernel)
private theorem p12705403 : Nat.Prime 12705403 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1229, 1), (1723, 1)]) (.cons p2 (.cons p3 (.cons p1229 (.cons p1723 .nil)))) (by decide +kernel)
private theorem p10215144013 : Nat.Prime 10215144013 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (67, 1), (12705403, 1)]) (.cons p2 (.cons p3 (.cons p67 (.cons p12705403 .nil)))) (by decide +kernel)
private theorem p1259 : Nat.Prime 1259 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (37, 1)]) (.cons p2 (.cons p17 (.cons p37 .nil))) (by decide +kernel)
private theorem p450761 : Nat.Prime 450761 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (59, 1), (191, 1)]) (.cons p2 (.cons p5 (.cons p59 (.cons p191 .nil)))) (by decide +kernel)
private theorem p10215145783 : Nat.Prime 10215145783 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (1259, 1), (450761, 1)]) (.cons p2 (.cons p3 (.cons p1259 (.cons p450761 .nil)))) (by decide +kernel)
private theorem row25266 : Covered 25266 25267 :=
  one (certified_pair (j:=25266) (d:=885) p10215144013 p10215145783 (by decide +kernel))
private theorem p22171 : Nat.Prime 22171 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (739, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p739 .nil)))) (by decide +kernel)
private theorem p11519 : Nat.Prime 11519 :=
  certified_prime (a:=7) (f:=[(2, 1), (13, 1), (443, 1)]) (.cons p2 (.cons p13 (.cons p443 .nil))) (by decide +kernel)
private theorem p23039 : Nat.Prime 23039 :=
  certified_prime (a:=7) (f:=[(2, 1), (11519, 1)]) (.cons p2 (.cons p11519 .nil)) (by decide +kernel)
private theorem p10215953381 : Nat.Prime 10215953381 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (22171, 1), (23039, 1)]) (.cons p2 (.cons p5 (.cons p22171 (.cons p23039 .nil)))) (by decide +kernel)
private theorem p1097 : Nat.Prime 1097 :=
  certified_prime (a:=3) (f:=[(2, 3), (137, 1)]) (.cons p2 (.cons p137 .nil)) (by decide +kernel)
private theorem p179909 : Nat.Prime 179909 :=
  certified_prime (a:=2) (f:=[(2, 2), (41, 1), (1097, 1)]) (.cons p2 (.cons p41 (.cons p1097 .nil))) (by decide +kernel)
private theorem p14032903 : Nat.Prime 14032903 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (13, 1), (179909, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p179909 .nil)))) (by decide +kernel)
private theorem p56131613 : Nat.Prime 56131613 :=
  certified_prime (a:=2) (f:=[(2, 2), (14032903, 1)]) (.cons p2 (.cons p14032903 .nil)) (by decide +kernel)
private theorem p10215953567 : Nat.Prime 10215953567 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 1), (13, 1), (56131613, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p56131613 .nil)))) (by decide +kernel)
private theorem row25267 : Covered 25267 25268 :=
  one (certified_pair (j:=25267) (d:=93) p10215953381 p10215953567 (by decide +kernel))
private theorem p1321 : Nat.Prime 1321 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p24169 : Nat.Prime 24169 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (19, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p53 .nil)))) (by decide +kernel)
private theorem p241691 : Nat.Prime 241691 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (24169, 1)]) (.cons p2 (.cons p5 (.cons p24169 .nil))) (by decide +kernel)
private theorem p10216761953 : Nat.Prime 10216761953 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (1321, 1), (241691, 1)]) (.cons p2 (.cons p1321 (.cons p241691 .nil))) (by decide +kernel)
private theorem p2547821 : Nat.Prime 2547821 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (37, 1), (313, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p37 (.cons p313 .nil))))) (by decide +kernel)
private theorem p10216762211 : Nat.Prime 10216762211 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 1), (5, 1), (401, 1), (2547821, 1)]) (.cons p2 (.cons p5 (.cons p401 (.cons p2547821 .nil)))) (by decide +kernel)
private theorem row25268 : Covered 25268 25269 :=
  one (certified_pair (j:=25268) (d:=129) p10216761953 p10216762211 (by decide +kernel))
private theorem p54919 : Nat.Prime 54919 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 5), (113, 1)]) (.cons p2 (.cons p3 (.cons p113 .nil))) (by decide +kernel)
private theorem p425732089 : Nat.Prime 425732089 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (17, 1), (19, 1), (54919, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p19 (.cons p54919 .nil))))) (by decide +kernel)
private theorem p10217570137 : Nat.Prime 10217570137 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 3), (3, 1), (425732089, 1)]) (.cons p2 (.cons p3 (.cons p425732089 .nil))) (by decide +kernel)
private theorem p337 : Nat.Prime 337 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p4211 : Nat.Prime 4211 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (421, 1)]) (.cons p2 (.cons p5 (.cons p421 .nil))) (by decide +kernel)
private theorem p11352857 : Nat.Prime 11352857 :=
  certified_prime (a:=3) (f:=[(2, 3), (337, 1), (4211, 1)]) (.cons p2 (.cons p337 (.cons p4211 .nil))) (by decide +kernel)
private theorem p1702928551 : Nat.Prime 1702928551 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 2), (11352857, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11352857 .nil)))) (by decide +kernel)
private theorem p10217571307 : Nat.Prime 10217571307 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (1702928551, 1)]) (.cons p2 (.cons p3 (.cons p1702928551 .nil))) (by decide +kernel)
private theorem row25269 : Covered 25269 25270 :=
  one (certified_pair (j:=25269) (d:=585) p10217570137 p10217571307 (by decide +kernel))
private theorem p3797 : Nat.Prime 3797 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (73, 1)]) (.cons p2 (.cons p13 (.cons p73 .nil))) (by decide +kernel)
private theorem p774589 : Nat.Prime 774589 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (17, 1), (3797, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p3797 .nil)))) (by decide +kernel)
private theorem p10218378089 : Nat.Prime 10218378089 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (17, 1), (97, 1), (774589, 1)]) (.cons p2 (.cons p17 (.cons p97 (.cons p774589 .nil)))) (by decide +kernel)
private theorem p3571 : Nat.Prime 3571 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p17 .nil))))) (by decide +kernel)
private theorem p1449827 : Nat.Prime 1449827 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (29, 1), (3571, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p3571 .nil)))) (by decide +kernel)
private theorem p5109190349 : Nat.Prime 5109190349 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (881, 1), (1449827, 1)]) (.cons p2 (.cons p881 (.cons p1449827 .nil))) (by decide +kernel)
private theorem p10218380699 : Nat.Prime 10218380699 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5109190349, 1)]) (.cons p2 (.cons p5109190349 .nil)) (by decide +kernel)
private theorem row25270 : Covered 25270 25271 :=
  one (certified_pair (j:=25270) (d:=1305) p10218378089 p10218380699 (by decide +kernel))
private theorem p38131297 : Nat.Prime 38131297 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (7, 1), (179, 1), (317, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p179 (.cons p317 .nil))))) (by decide +kernel)
private theorem p10219187597 : Nat.Prime 10219187597 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (67, 1), (38131297, 1)]) (.cons p2 (.cons p67 (.cons p38131297 .nil))) (by decide +kernel)
private theorem p8059297 : Nat.Prime 8059297 :=
  certified_prime (a:=10) (f:=[(2, 5), (3, 1), (7, 1), (67, 1), (179, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p67 (.cons p179 .nil))))) (by decide +kernel)
private theorem p5109594299 : Nat.Prime 5109594299 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (317, 1), (8059297, 1)]) (.cons p2 (.cons p317 (.cons p8059297 .nil))) (by decide +kernel)
private theorem p10219188599 : Nat.Prime 10219188599 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5109594299, 1)]) (.cons p2 (.cons p5109594299 .nil)) (by decide +kernel)
private theorem row25271 : Covered 25271 25272 :=
  one (certified_pair (j:=25271) (d:=501) p10219187597 p10219188599 (by decide +kernel))
private theorem p6759257 : Nat.Prime 6759257 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 2), (43, 1), (401, 1)]) (.cons p2 (.cons p7 (.cons p43 (.cons p401 .nil)))) (by decide +kernel)
private theorem p243333253 : Nat.Prime 243333253 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (6759257, 1)]) (.cons p2 (.cons p3 (.cons p6759257 .nil))) (by decide +kernel)
private theorem p10219996627 : Nat.Prime 10219996627 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (3, 1), (7, 1), (243333253, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p243333253 .nil)))) (by decide +kernel)
private theorem p3871211 : Nat.Prime 3871211 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (29, 1), (1907, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p29 (.cons p1907 .nil))))) (by decide +kernel)
private theorem p10219997041 : Nat.Prime 10219997041 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 4), (3, 1), (5, 1), (11, 1), (3871211, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p3871211 .nil))))) (by decide +kernel)
private theorem row25272 : Covered 25272 25273 :=
  one (certified_pair (j:=25272) (d:=207) p10219996627 p10219997041 (by decide +kernel))
private theorem p1949 : Nat.Prime 1949 :=
  certified_prime (a:=2) (f:=[(2, 2), (487, 1)]) (.cons p2 (.cons p487 .nil)) (by decide +kernel)
private theorem p5651 : Nat.Prime 5651 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (113, 1)]) (.cons p2 (.cons p5 (.cons p113 .nil))) (by decide +kernel)
private theorem p10220805473 : Nat.Prime 10220805473 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (29, 1), (1949, 1), (5651, 1)]) (.cons p2 (.cons p29 (.cons p1949 (.cons p5651 .nil)))) (by decide +kernel)
private theorem p2633 : Nat.Prime 2633 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (47, 1)]) (.cons p2 (.cons p7 (.cons p47 .nil))) (by decide +kernel)
private theorem p1493 : Nat.Prime 1493 :=
  certified_prime (a:=2) (f:=[(2, 2), (373, 1)]) (.cons p2 (.cons p373 .nil)) (by decide +kernel)
private theorem p388181 : Nat.Prime 388181 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (13, 1), (1493, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p1493 .nil)))) (by decide +kernel)
private theorem p10220805731 : Nat.Prime 10220805731 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (5, 1), (2633, 1), (388181, 1)]) (.cons p2 (.cons p5 (.cons p2633 (.cons p388181 .nil)))) (by decide +kernel)
private theorem row25273 : Covered 25273 25274 :=
  one (certified_pair (j:=25273) (d:=129) p10220805473 p10220805731 (by decide +kernel))
private theorem p3361 : Nat.Prime 3361 :=
  certified_prime (a:=22) (f:=[(2, 5), (3, 1), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p7603 : Nat.Prime 7603 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p181 .nil)))) (by decide +kernel)
private theorem p76031 : Nat.Prime 76031 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7603, 1)]) (.cons p2 (.cons p5 (.cons p7603 .nil))) (by decide +kernel)
private theorem p1520621 : Nat.Prime 1520621 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (76031, 1)]) (.cons p2 (.cons p5 (.cons p76031 .nil))) (by decide +kernel)
private theorem p10221614363 : Nat.Prime 10221614363 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3361, 1), (1520621, 1)]) (.cons p2 (.cons p3361 (.cons p1520621 .nil))) (by decide +kernel)
private theorem p255540361 : Nat.Prime 255540361 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (5, 1), (71, 1), (89, 1), (337, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p71 (.cons p89 (.cons p337 .nil)))))) (by decide +kernel)
private theorem p10221614441 : Nat.Prime 10221614441 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 1), (255540361, 1)]) (.cons p2 (.cons p5 (.cons p255540361 .nil))) (by decide +kernel)
private theorem row25274 : Covered 25274 25275 :=
  one (certified_pair (j:=25274) (d:=39) p10221614363 p10221614441 (by decide +kernel))
private theorem p9661 : Nat.Prime 9661 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p23 .nil))))) (by decide +kernel)
private theorem p3400673 : Nat.Prime 3400673 :=
  certified_prime (a:=3) (f:=[(2, 5), (11, 1), (9661, 1)]) (.cons p2 (.cons p11 (.cons p9661 .nil))) (by decide +kernel)
private theorem p10222423039 : Nat.Prime 10222423039 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (167, 1), (3400673, 1)]) (.cons p2 (.cons p3 (.cons p167 (.cons p3400673 .nil)))) (by decide +kernel)
private theorem p571 : Nat.Prime 571 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p3181 : Nat.Prime 3181 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (5, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p53 .nil)))) (by decide +kernel)
private theorem p10222423429 : Nat.Prime 10222423429 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (67, 1), (571, 1), (3181, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p67 (.cons p571 (.cons p3181 .nil)))))) (by decide +kernel)
private theorem row25275 : Covered 25275 25276 :=
  one (certified_pair (j:=25275) (d:=195) p10222423039 p10222423429 (by decide +kernel))
private theorem p2153 : Nat.Prime 2153 :=
  certified_prime (a:=3) (f:=[(2, 3), (269, 1)]) (.cons p2 (.cons p269 .nil)) (by decide +kernel)
private theorem p17851 : Nat.Prime 17851 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 2), (7, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p17 .nil))))) (by decide +kernel)
private theorem p10223231999 : Nat.Prime 10223231999 :=
  certified_prime_with_fuel (fuel:=34) (a:=14) (f:=[(2, 1), (7, 1), (19, 1), (2153, 1), (17851, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p2153 (.cons p17851 .nil))))) (by decide +kernel)
private theorem p7043 : Nat.Prime 7043 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (503, 1)]) (.cons p2 (.cons p7 (.cons p503 .nil))) (by decide +kernel)
private theorem p1309999 : Nat.Prime 1309999 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (31, 1), (7043, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p7043 .nil)))) (by decide +kernel)
private theorem p10223232197 : Nat.Prime 10223232197 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (1951, 1), (1309999, 1)]) (.cons p2 (.cons p1951 (.cons p1309999 .nil))) (by decide +kernel)
private theorem row25276 : Covered 25276 25277 :=
  one (certified_pair (j:=25276) (d:=99) p10223231999 p10223232197 (by decide +kernel))
private theorem p3331 : Nat.Prime 3331 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 .nil)))) (by decide +kernel)
private theorem p4057159 : Nat.Prime 4057159 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (7, 1), (29, 1), (3331, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 (.cons p3331 .nil))))) (by decide +kernel)
private theorem p1022404069 : Nat.Prime 1022404069 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (7, 1), (4057159, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p4057159 .nil)))) (by decide +kernel)
private theorem p10224040691 : Nat.Prime 10224040691 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (1022404069, 1)]) (.cons p2 (.cons p5 (.cons p1022404069 .nil))) (by decide +kernel)
private theorem p10224041297 : Nat.Prime 10224041297 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (7, 2), (109, 1), (181, 1), (661, 1)]) (.cons p2 (.cons p7 (.cons p109 (.cons p181 (.cons p661 .nil))))) (by decide +kernel)
private theorem row25277 : Covered 25277 25278 :=
  one (certified_pair (j:=25277) (d:=303) p10224040691 p10224041297 (by decide +kernel))
private theorem p346793 : Nat.Prime 346793 :=
  certified_prime (a:=3) (f:=[(2, 3), (67, 1), (647, 1)]) (.cons p2 (.cons p67 (.cons p647 .nil))) (by decide +kernel)
private theorem p2080759 : Nat.Prime 2080759 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (346793, 1)]) (.cons p2 (.cons p3 (.cons p346793 .nil))) (by decide +kernel)
private theorem p10224849727 : Nat.Prime 10224849727 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (3, 3), (7, 1), (13, 1), (2080759, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p2080759 .nil))))) (by decide +kernel)
private theorem p3257 : Nat.Prime 3257 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (37, 1)]) (.cons p2 (.cons p11 (.cons p37 .nil))) (by decide +kernel)
private theorem p1524277 : Nat.Prime 1524277 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (13, 1), (3257, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p3257 .nil)))) (by decide +kernel)
private theorem p10224850117 : Nat.Prime 10224850117 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (43, 1), (1524277, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p43 (.cons p1524277 .nil))))) (by decide +kernel)
private theorem row25278 : Covered 25278 25279 :=
  one (certified_pair (j:=25278) (d:=195) p10224849727 p10224850117 (by decide +kernel))
private theorem p22091 : Nat.Prime 22091 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (47, 2)]) (.cons p2 (.cons p5 (.cons p47 .nil))) (by decide +kernel)
private theorem p2556414703 : Nat.Prime 2556414703 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (2143, 1), (22091, 1)]) (.cons p2 (.cons p3 (.cons p2143 (.cons p22091 .nil)))) (by decide +kernel)
private theorem p10225658813 : Nat.Prime 10225658813 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (2556414703, 1)]) (.cons p2 (.cons p2556414703 .nil)) (by decide +kernel)
private theorem p17137 : Nat.Prime 17137 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (7, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p925399 : Nat.Prime 925399 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (17137, 1)]) (.cons p2 (.cons p3 (.cons p17137 .nil))) (by decide +kernel)
private theorem p10225658951 : Nat.Prime 10225658951 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 2), (13, 1), (17, 1), (925399, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p17 (.cons p925399 .nil))))) (by decide +kernel)
private theorem row25279 : Covered 25279 25280 :=
  one (certified_pair (j:=25279) (d:=69) p10225658813 p10225658951 (by decide +kernel))
private theorem p659 : Nat.Prime 659 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (47, 1)]) (.cons p2 (.cons p7 (.cons p47 .nil))) (by decide +kernel)
private theorem p3079 : Nat.Prime 3079 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 4), (19, 1)]) (.cons p2 (.cons p3 (.cons p19 .nil))) (by decide +kernel)
private theorem p36523099 : Nat.Prime 36523099 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (659, 1), (3079, 1)]) (.cons p2 (.cons p3 (.cons p659 (.cons p3079 .nil)))) (by decide +kernel)
private theorem p10226467721 : Nat.Prime 10226467721 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 1), (7, 1), (36523099, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p36523099 .nil)))) (by decide +kernel)
private theorem p21649 : Nat.Prime 21649 :=
  certified_prime (a:=14) (f:=[(2, 4), (3, 1), (11, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p41 .nil)))) (by decide +kernel)
private theorem p5113234013 : Nat.Prime 5113234013 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (137, 1), (431, 1), (21649, 1)]) (.cons p2 (.cons p137 (.cons p431 (.cons p21649 .nil)))) (by decide +kernel)
private theorem p10226468027 : Nat.Prime 10226468027 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5113234013, 1)]) (.cons p2 (.cons p5113234013 .nil)) (by decide +kernel)
private theorem row25280 : Covered 25280 25281 :=
  one (certified_pair (j:=25280) (d:=153) p10226467721 p10226468027 (by decide +kernel))
private theorem p103237 : Nat.Prime 103237 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (1229, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1229 .nil)))) (by decide +kernel)
private theorem p10227276643 : Nat.Prime 10227276643 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (19, 1), (79, 1), (103237, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p19 (.cons p79 (.cons p103237 .nil)))))) (by decide +kernel)
private theorem p41729 : Nat.Prime 41729 :=
  certified_prime (a:=3) (f:=[(2, 8), (163, 1)]) (.cons p2 (.cons p163 .nil)) (by decide +kernel)
private theorem p10227277153 : Nat.Prime 10227277153 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 5), (3, 2), (23, 1), (37, 1), (41729, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p37 (.cons p41729 .nil))))) (by decide +kernel)
private theorem row25281 : Covered 25281 25282 :=
  one (certified_pair (j:=25281) (d:=255) p10227276643 p10227277153 (by decide +kernel))
private theorem p246781 : Nat.Prime 246781 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 3), (5, 1), (457, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p457 .nil)))) (by decide +kernel)
private theorem p10228085327 : Nat.Prime 10228085327 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (17, 1), (23, 1), (53, 1), (246781, 1)]) (.cons p2 (.cons p17 (.cons p23 (.cons p53 (.cons p246781 .nil))))) (by decide +kernel)
private theorem p941 : Nat.Prime 941 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (47, 1)]) (.cons p2 (.cons p5 (.cons p47 .nil))) (by decide +kernel)
private theorem p2731 : Nat.Prime 2731 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 .nil))))) (by decide +kernel)
private theorem p10228086581 : Nat.Prime 10228086581 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 2), (5, 1), (199, 1), (941, 1), (2731, 1)]) (.cons p2 (.cons p5 (.cons p199 (.cons p941 (.cons p2731 .nil))))) (by decide +kernel)
private theorem row25282 : Covered 25282 25283 :=
  one (certified_pair (j:=25282) (d:=627) p10228085327 p10228086581 (by decide +kernel))
private theorem p709 : Nat.Prime 709 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p59 .nil))) (by decide +kernel)
private theorem p4951 : Nat.Prime 4951 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p10228894727 : Nat.Prime 10228894727 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (31, 1), (47, 1), (709, 1), (4951, 1)]) (.cons p2 (.cons p31 (.cons p47 (.cons p709 (.cons p4951 .nil))))) (by decide +kernel)
private theorem p3547 : Nat.Prime 3547 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (197, 1)]) (.cons p2 (.cons p3 (.cons p197 .nil))) (by decide +kernel)
private theorem p2557223839 : Nat.Prime 2557223839 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (13, 2), (79, 1), (3547, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p79 (.cons p3547 .nil))))) (by decide +kernel)
private theorem p10228895357 : Nat.Prime 10228895357 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (2557223839, 1)]) (.cons p2 (.cons p2557223839 .nil)) (by decide +kernel)
private theorem row25283 : Covered 25283 25284 :=
  one (certified_pair (j:=25283) (d:=315) p10228894727 p10228895357 (by decide +kernel))
private theorem p42083 : Nat.Prime 42083 :=
  certified_prime (a:=2) (f:=[(2, 1), (53, 1), (397, 1)]) (.cons p2 (.cons p53 (.cons p397 .nil))) (by decide +kernel)
private theorem p10229703973 : Nat.Prime 10229703973 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (47, 1), (431, 1), (42083, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p431 (.cons p42083 .nil))))) (by decide +kernel)
private theorem p821663 : Nat.Prime 821663 :=
  certified_prime (a:=5) (f:=[(2, 1), (311, 1), (1321, 1)]) (.cons p2 (.cons p311 (.cons p1321 .nil))) (by decide +kernel)
private theorem p10229704351 : Nat.Prime 10229704351 :=
  certified_prime_with_fuel (fuel:=34) (a:=21) (f:=[(2, 1), (3, 1), (5, 2), (83, 1), (821663, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p83 (.cons p821663 .nil))))) (by decide +kernel)
private theorem row25284 : Covered 25284 25285 :=
  one (certified_pair (j:=25284) (d:=189) p10229703973 p10229704351 (by decide +kernel))
private theorem p1454851 : Nat.Prime 1454851 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 2), (53, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p53 (.cons p61 .nil))))) (by decide +kernel)
private theorem p17458213 : Nat.Prime 17458213 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1454851, 1)]) (.cons p2 (.cons p3 (.cons p1454851 .nil))) (by decide +kernel)
private theorem p10230512819 : Nat.Prime 10230512819 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (293, 1), (17458213, 1)]) (.cons p2 (.cons p293 (.cons p17458213 .nil))) (by decide +kernel)
private theorem p2687 : Nat.Prime 2687 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (79, 1)]) (.cons p2 (.cons p17 (.cons p79 .nil))) (by decide +kernel)
private theorem p80611 : Nat.Prime 80611 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (2687, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2687 .nil)))) (by decide +kernel)
private theorem p967333 : Nat.Prime 967333 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (80611, 1)]) (.cons p2 (.cons p3 (.cons p80611 .nil))) (by decide +kernel)
private theorem p10230513809 : Nat.Prime 10230513809 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (661, 1), (967333, 1)]) (.cons p2 (.cons p661 (.cons p967333 .nil))) (by decide +kernel)
private theorem row25285 : Covered 25285 25286 :=
  one (certified_pair (j:=25285) (d:=495) p10230512819 p10230513809 (by decide +kernel))
private theorem p203309 : Nat.Prime 203309 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (53, 1), (137, 1)]) (.cons p2 (.cons p7 (.cons p53 (.cons p137 .nil)))) (by decide +kernel)
private theorem p10231322117 : Nat.Prime 10231322117 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (23, 1), (547, 1), (203309, 1)]) (.cons p2 (.cons p23 (.cons p547 (.cons p203309 .nil)))) (by decide +kernel)
private theorem p1571 : Nat.Prime 1571 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (157, 1)]) (.cons p2 (.cons p5 (.cons p157 .nil))) (by decide +kernel)
private theorem p465187 : Nat.Prime 465187 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (31, 1), (41, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p41 (.cons p61 .nil))))) (by decide +kernel)
private theorem p10231322879 : Nat.Prime 10231322879 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 1), (7, 1), (1571, 1), (465187, 1)]) (.cons p2 (.cons p7 (.cons p1571 (.cons p465187 .nil)))) (by decide +kernel)
private theorem row25286 : Covered 25286 25287 :=
  one (certified_pair (j:=25286) (d:=381) p10231322117 p10231322879 (by decide +kernel))
private theorem p58243 : Nat.Prime 58243 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (17, 1), (571, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p571 .nil)))) (by decide +kernel)
private theorem p10232130241 : Nat.Prime 10232130241 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 6), (3, 2), (5, 1), (61, 1), (58243, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p61 (.cons p58243 .nil))))) (by decide +kernel)
private theorem p155032321 : Nat.Prime 155032321 :=
  certified_prime (a:=7) (f:=[(2, 8), (3, 1), (5, 1), (47, 1), (859, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p47 (.cons p859 .nil))))) (by decide +kernel)
private theorem p10232133187 : Nat.Prime 10232133187 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (155032321, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p155032321 .nil)))) (by decide +kernel)
private theorem row25287 : Covered 25287 25288 :=
  one (certified_pair (j:=25287) (d:=1473) p10232130241 p10232133187 (by decide +kernel))
private theorem p384697 : Nat.Prime 384697 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (13, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p137 .nil)))) (by decide +kernel)
private theorem p38469701 : Nat.Prime 38469701 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (384697, 1)]) (.cons p2 (.cons p5 (.cons p384697 .nil))) (by decide +kernel)
private theorem p10232940467 : Nat.Prime 10232940467 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (19, 1), (38469701, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p38469701 .nil)))) (by decide +kernel)
private theorem p13669 : Nat.Prime 13669 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (17, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p67 .nil)))) (by decide +kernel)
private theorem p10232941457 : Nat.Prime 10232941457 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (71, 1), (659, 1), (13669, 1)]) (.cons p2 (.cons p71 (.cons p659 (.cons p13669 .nil)))) (by decide +kernel)
private theorem row25288 : Covered 25288 25289 :=
  one (certified_pair (j:=25288) (d:=495) p10232940467 p10232941457 (by decide +kernel))
private theorem p2855399 : Nat.Prime 2855399 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (13, 1), (29, 1), (541, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p29 (.cons p541 .nil))))) (by decide +kernel)
private theorem p10233750017 : Nat.Prime 10233750017 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 9), (7, 1), (2855399, 1)]) (.cons p2 (.cons p7 (.cons p2855399 .nil))) (by decide +kernel)
private theorem p22843193 : Nat.Prime 22843193 :=
  certified_prime (a:=3) (f:=[(2, 3), (2855399, 1)]) (.cons p2 (.cons p2855399 .nil)) (by decide +kernel)
private theorem p5116875233 : Nat.Prime 5116875233 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (7, 1), (22843193, 1)]) (.cons p2 (.cons p7 (.cons p22843193 .nil))) (by decide +kernel)
private theorem p10233750467 : Nat.Prime 10233750467 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5116875233, 1)]) (.cons p2 (.cons p5116875233 .nil)) (by decide +kernel)
private theorem row25289 : Covered 25289 25290 :=
  one (certified_pair (j:=25289) (d:=225) p10233750017 p10233750467 (by decide +kernel))
private theorem p757 : Nat.Prime 757 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p13627 : Nat.Prime 13627 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (757, 1)]) (.cons p2 (.cons p3 (.cons p757 .nil))) (by decide +kernel)
private theorem p10234558351 : Nat.Prime 10234558351 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (5, 2), (1669, 1), (13627, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1669 (.cons p13627 .nil))))) (by decide +kernel)
private theorem p267193 : Nat.Prime 267193 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (1237, 1)]) (.cons p2 (.cons p3 (.cons p1237 .nil))) (by decide +kernel)
private theorem p121840009 : Nat.Prime 121840009 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (19, 1), (267193, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p267193 .nil)))) (by decide +kernel)
private theorem p10234560757 : Nat.Prime 10234560757 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (121840009, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p121840009 .nil)))) (by decide +kernel)
private theorem row25290 : Covered 25290 25291 :=
  one (certified_pair (j:=25290) (d:=1203) p10234558351 p10234560757 (by decide +kernel))
private theorem p12697 : Nat.Prime 12697 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (23, 2)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p838003 : Nat.Prime 838003 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (12697, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p12697 .nil)))) (by decide +kernel)
private theorem p10235368643 : Nat.Prime 10235368643 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (31, 1), (197, 1), (838003, 1)]) (.cons p2 (.cons p31 (.cons p197 (.cons p838003 .nil)))) (by decide +kernel)
private theorem p8663 : Nat.Prime 8663 :=
  certified_prime (a:=5) (f:=[(2, 1), (61, 1), (71, 1)]) (.cons p2 (.cons p61 (.cons p71 .nil))) (by decide +kernel)
private theorem p18461 : Nat.Prime 18461 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (13, 1), (71, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p71 .nil)))) (by decide +kernel)
private theorem p10235369153 : Nat.Prime 10235369153 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 6), (8663, 1), (18461, 1)]) (.cons p2 (.cons p8663 (.cons p18461 .nil))) (by decide +kernel)
private theorem row25291 : Covered 25291 25292 :=
  one (certified_pair (j:=25291) (d:=255) p10235368643 p10235369153 (by decide +kernel))
private theorem p17837 : Nat.Prime 17837 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 3), (13, 1)]) (.cons p2 (.cons p7 (.cons p13 .nil))) (by decide +kernel)
private theorem p463763 : Nat.Prime 463763 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (17837, 1)]) (.cons p2 (.cons p13 (.cons p17837 .nil))) (by decide +kernel)
private theorem p165099629 : Nat.Prime 165099629 :=
  certified_prime (a:=2) (f:=[(2, 2), (89, 1), (463763, 1)]) (.cons p2 (.cons p89 (.cons p463763 .nil))) (by decide +kernel)
private theorem p10236176999 : Nat.Prime 10236176999 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (31, 1), (165099629, 1)]) (.cons p2 (.cons p31 (.cons p165099629 .nil))) (by decide +kernel)
private theorem p53299 : Nat.Prime 53299 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 4), (7, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p47 .nil)))) (by decide +kernel)
private theorem p10236179549 : Nat.Prime 10236179549 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (19, 3), (53299, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p53299 .nil)))) (by decide +kernel)
private theorem row25292 : Covered 25292 25293 :=
  one (certified_pair (j:=25292) (d:=1275) p10236176999 p10236179549 (by decide +kernel))
private theorem p10236987433 : Nat.Prime 10236987433 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (3, 2), (7, 1), (37, 1), (137, 1), (4007, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p37 (.cons p137 (.cons p4007 .nil)))))) (by decide +kernel)
private theorem p15889 : Nat.Prime 15889 :=
  certified_prime (a:=21) (f:=[(2, 4), (3, 1), (331, 1)]) (.cons p2 (.cons p3 (.cons p331 .nil))) (by decide +kernel)
private theorem p444893 : Nat.Prime 444893 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (15889, 1)]) (.cons p2 (.cons p7 (.cons p15889 .nil))) (by decide +kernel)
private theorem p10236987931 : Nat.Prime 10236987931 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (59, 1), (444893, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p59 (.cons p444893 .nil)))))) (by decide +kernel)
private theorem row25293 : Covered 25293 25294 :=
  one (certified_pair (j:=25293) (d:=249) p10236987433 p10236987931 (by decide +kernel))
private theorem p2131 : Nat.Prime 2131 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p71 .nil)))) (by decide +kernel)
private theorem p3517 : Nat.Prime 3517 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (293, 1)]) (.cons p2 (.cons p3 (.cons p293 .nil))) (by decide +kernel)
private theorem p10237797083 : Nat.Prime 10237797083 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (683, 1), (2131, 1), (3517, 1)]) (.cons p2 (.cons p683 (.cons p2131 (.cons p3517 .nil)))) (by decide +kernel)
private theorem p5059 : Nat.Prime 5059 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (281, 1)]) (.cons p2 (.cons p3 (.cons p281 .nil))) (by decide +kernel)
private theorem p255944929 : Nat.Prime 255944929 :=
  certified_prime (a:=19) (f:=[(2, 5), (3, 1), (17, 1), (31, 1), (5059, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p31 (.cons p5059 .nil))))) (by decide +kernel)
private theorem p10237797161 : Nat.Prime 10237797161 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 1), (255944929, 1)]) (.cons p2 (.cons p5 (.cons p255944929 .nil))) (by decide +kernel)
private theorem row25294 : Covered 25294 25295 :=
  one (certified_pair (j:=25294) (d:=39) p10237797083 p10237797161 (by decide +kernel))
private theorem p231779 : Nat.Prime 231779 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 2), (401, 1)]) (.cons p2 (.cons p17 (.cons p401 .nil))) (by decide +kernel)
private theorem p10238605547 : Nat.Prime 10238605547 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (13, 1), (1699, 1), (231779, 1)]) (.cons p2 (.cons p13 (.cons p1699 (.cons p231779 .nil)))) (by decide +kernel)
private theorem p944521 : Nat.Prime 944521 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (5, 1), (17, 1), (463, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p463 .nil))))) (by decide +kernel)
private theorem p10238607641 : Nat.Prime 10238607641 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 1), (271, 1), (944521, 1)]) (.cons p2 (.cons p5 (.cons p271 (.cons p944521 .nil)))) (by decide +kernel)
private theorem row25295 : Covered 25295 25296 :=
  one (certified_pair (j:=25295) (d:=1047) p10238605547 p10238607641 (by decide +kernel))
private theorem p35899 : Nat.Prime 35899 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (31, 1), (193, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p193 .nil)))) (by decide +kernel)
private theorem p646183 : Nat.Prime 646183 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (35899, 1)]) (.cons p2 (.cons p3 (.cons p35899 .nil))) (by decide +kernel)
private theorem p10239415819 : Nat.Prime 10239415819 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (19, 1), (139, 1), (646183, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p139 (.cons p646183 .nil))))) (by decide +kernel)
private theorem p6763 : Nat.Prime 6763 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 2), (23, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 .nil)))) (by decide +kernel)
private theorem p81157 : Nat.Prime 81157 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (6763, 1)]) (.cons p2 (.cons p3 (.cons p6763 .nil))) (by decide +kernel)
private theorem p10239416377 : Nat.Prime 10239416377 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 3), (3, 1), (7, 1), (751, 1), (81157, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p751 (.cons p81157 .nil))))) (by decide +kernel)
private theorem row25296 : Covered 25296 25297 :=
  one (certified_pair (j:=25296) (d:=279) p10239415819 p10239416377 (by decide +kernel))
private theorem p65851 : Nat.Prime 65851 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (439, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p439 .nil)))) (by decide +kernel)
private theorem p10240225607 : Nat.Prime 10240225607 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (13, 1), (5981, 1), (65851, 1)]) (.cons p2 (.cons p13 (.cons p5981 (.cons p65851 .nil)))) (by decide +kernel)
private theorem p2359499 : Nat.Prime 2359499 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (29, 1), (2393, 1)]) (.cons p2 (.cons p17 (.cons p29 (.cons p2393 .nil)))) (by decide +kernel)
private theorem p10240225661 : Nat.Prime 10240225661 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 2), (5, 1), (7, 1), (31, 1), (2359499, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p31 (.cons p2359499 .nil))))) (by decide +kernel)
private theorem row25297 : Covered 25297 25298 :=
  one (certified_pair (j:=25297) (d:=27) p10240225607 p10240225661 (by decide +kernel))
private theorem p93851 : Nat.Prime 93851 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (1877, 1)]) (.cons p2 (.cons p5 (.cons p1877 .nil))) (by decide +kernel)
private theorem p750809 : Nat.Prime 750809 :=
  certified_prime (a:=3) (f:=[(2, 3), (93851, 1)]) (.cons p2 (.cons p93851 .nil)) (by decide +kernel)
private theorem p10241034761 : Nat.Prime 10241034761 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 1), (11, 1), (31, 1), (750809, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p31 (.cons p750809 .nil))))) (by decide +kernel)
private theorem p63913 : Nat.Prime 63913 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (2663, 1)]) (.cons p2 (.cons p3 (.cons p2663 .nil))) (by decide +kernel)
private theorem p10241035643 : Nat.Prime 10241035643 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (113, 1), (709, 1), (63913, 1)]) (.cons p2 (.cons p113 (.cons p709 (.cons p63913 .nil)))) (by decide +kernel)
private theorem row25298 : Covered 25298 25299 :=
  one (certified_pair (j:=25298) (d:=441) p10241034761 p10241035643 (by decide +kernel))
private theorem p25913 : Nat.Prime 25913 :=
  certified_prime (a:=3) (f:=[(2, 3), (41, 1), (79, 1)]) (.cons p2 (.cons p41 (.cons p79 .nil))) (by decide +kernel)
private theorem p51827 : Nat.Prime 51827 :=
  certified_prime (a:=2) (f:=[(2, 1), (25913, 1)]) (.cons p2 (.cons p25913 .nil)) (by decide +kernel)
private theorem p10241844433 : Nat.Prime 10241844433 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 4), (3, 1), (23, 1), (179, 1), (51827, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p179 (.cons p51827 .nil))))) (by decide +kernel)
private theorem p10903 : Nat.Prime 10903 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (23, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p79 .nil)))) (by decide +kernel)
private theorem p3314513 : Nat.Prime 3314513 :=
  certified_prime (a:=3) (f:=[(2, 4), (19, 1), (10903, 1)]) (.cons p2 (.cons p19 (.cons p10903 .nil))) (by decide +kernel)
private theorem p10241845171 : Nat.Prime 10241845171 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (103, 1), (3314513, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p103 (.cons p3314513 .nil))))) (by decide +kernel)
private theorem row25299 : Covered 25299 25300 :=
  one (certified_pair (j:=25299) (d:=369) p10241844433 p10241845171 (by decide +kernel))
private theorem p54517 : Nat.Prime 54517 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (11, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p59 .nil))))) (by decide +kernel)
private theorem p33255371 : Nat.Prime 33255371 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (61, 1), (54517, 1)]) (.cons p2 (.cons p5 (.cons p61 (.cons p54517 .nil)))) (by decide +kernel)
private theorem p10242654269 : Nat.Prime 10242654269 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (11, 1), (33255371, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p33255371 .nil)))) (by decide +kernel)
private theorem p643 : Nat.Prime 643 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p107 .nil))) (by decide +kernel)
private theorem p226337 : Nat.Prime 226337 :=
  certified_prime (a:=3) (f:=[(2, 5), (11, 1), (643, 1)]) (.cons p2 (.cons p11 (.cons p643 .nil))) (by decide +kernel)
private theorem p10242654599 : Nat.Prime 10242654599 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (11, 3), (17, 1), (226337, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p226337 .nil)))) (by decide +kernel)
private theorem row25300 : Covered 25300 25301 :=
  one (certified_pair (j:=25300) (d:=165) p10242654269 p10242654599 (by decide +kernel))
private theorem p2927 : Nat.Prime 2927 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (11, 1), (19, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p19 .nil)))) (by decide +kernel)
private theorem p8293 : Nat.Prime 8293 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (691, 1)]) (.cons p2 (.cons p3 (.cons p691 .nil))) (by decide +kernel)
private theorem p10243463843 : Nat.Prime 10243463843 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (211, 1), (2927, 1), (8293, 1)]) (.cons p2 (.cons p211 (.cons p2927 (.cons p8293 .nil)))) (by decide +kernel)
private theorem p29100751 : Nat.Prime 29100751 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 3), (7, 1), (23, 1), (241, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p23 (.cons p241 .nil)))))) (by decide +kernel)
private theorem p10243464353 : Nat.Prime 10243464353 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (11, 1), (29100751, 1)]) (.cons p2 (.cons p11 (.cons p29100751 .nil))) (by decide +kernel)
private theorem row25301 : Covered 25301 25302 :=
  one (certified_pair (j:=25301) (d:=255) p10243463843 p10243464353 (by decide +kernel))
private theorem p98323 : Nat.Prime 98323 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (2341, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p2341 .nil)))) (by decide +kernel)
private theorem p10244273371 : Nat.Prime 10244273371 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (23, 1), (151, 1), (98323, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p151 (.cons p98323 .nil)))))) (by decide +kernel)
private theorem p2963 : Nat.Prime 2963 :=
  certified_prime (a:=2) (f:=[(2, 1), (1481, 1)]) (.cons p2 (.cons p1481 .nil)) (by decide +kernel)
private theorem p5927 : Nat.Prime 5927 :=
  certified_prime (a:=5) (f:=[(2, 1), (2963, 1)]) (.cons p2 (.cons p2963 .nil)) (by decide +kernel)
private theorem p1091 : Nat.Prime 1091 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (109, 1)]) (.cons p2 (.cons p5 (.cons p109 .nil))) (by decide +kernel)
private theorem p6547 : Nat.Prime 6547 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1091, 1)]) (.cons p2 (.cons p3 (.cons p1091 .nil))) (by decide +kernel)
private theorem p10244274217 : Nat.Prime 10244274217 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (3, 1), (11, 1), (5927, 1), (6547, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p5927 (.cons p6547 .nil))))) (by decide +kernel)
private theorem row25302 : Covered 25302 25303 :=
  one (certified_pair (j:=25302) (d:=423) p10244273371 p10244274217 (by decide +kernel))
private theorem p28145833 : Nat.Prime 28145833 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (11, 1), (13, 1), (59, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p59 (.cons p139 .nil)))))) (by decide +kernel)
private theorem p10245083213 : Nat.Prime 10245083213 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (13, 1), (28145833, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p28145833 .nil)))) (by decide +kernel)
private theorem p557 : Nat.Prime 557 :=
  certified_prime (a:=2) (f:=[(2, 2), (139, 1)]) (.cons p2 (.cons p139 .nil)) (by decide +kernel)
private theorem p26737 : Nat.Prime 26737 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 1), (557, 1)]) (.cons p2 (.cons p3 (.cons p557 .nil))) (by decide +kernel)
private theorem p60265199 : Nat.Prime 60265199 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 2), (23, 1), (26737, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p26737 .nil)))) (by decide +kernel)
private theorem p10245083831 : Nat.Prime 10245083831 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (5, 1), (17, 1), (60265199, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p60265199 .nil)))) (by decide +kernel)
private theorem row25303 : Covered 25303 25304 :=
  one (certified_pair (j:=25303) (d:=309) p10245083213 p10245083831 (by decide +kernel))
private theorem p354701 : Nat.Prime 354701 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (3547, 1)]) (.cons p2 (.cons p5 (.cons p3547 .nil))) (by decide +kernel)
private theorem p10245893087 : Nat.Prime 10245893087 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (11, 1), (13, 1), (101, 1), (354701, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p101 (.cons p354701 .nil))))) (by decide +kernel)
private theorem p29881 : Nat.Prime 29881 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (5, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p83 .nil)))) (by decide +kernel)
private theorem p179287 : Nat.Prime 179287 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (29881, 1)]) (.cons p2 (.cons p3 (.cons p29881 .nil))) (by decide +kernel)
private theorem p10245893477 : Nat.Prime 10245893477 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (13, 1), (157, 1), (179287, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p157 (.cons p179287 .nil))))) (by decide +kernel)
private theorem row25304 : Covered 25304 25305 :=
  one (certified_pair (j:=25304) (d:=195) p10245893087 p10245893477 (by decide +kernel))
private theorem p1787 : Nat.Prime 1787 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (47, 1)]) (.cons p2 (.cons p19 (.cons p47 .nil))) (by decide +kernel)
private theorem p64333 : Nat.Prime 64333 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (1787, 1)]) (.cons p2 (.cons p3 (.cons p1787 .nil))) (by decide +kernel)
private theorem p10246702909 : Nat.Prime 10246702909 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (1021, 1), (64333, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p1021 (.cons p64333 .nil))))) (by decide +kernel)
private theorem p569261291 : Nat.Prime 569261291 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (13, 2), (181, 1), (1861, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p181 (.cons p1861 .nil))))) (by decide +kernel)
private theorem p10246703239 : Nat.Prime 10246703239 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (3, 2), (569261291, 1)]) (.cons p2 (.cons p3 (.cons p569261291 .nil))) (by decide +kernel)
private theorem row25305 : Covered 25305 25306 :=
  one (certified_pair (j:=25305) (d:=165) p10246702909 p10246703239 (by decide +kernel))
private theorem p10957 : Nat.Prime 10957 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (11, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p83 .nil)))) (by decide +kernel)
private theorem p4871 : Nat.Prime 4871 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (487, 1)]) (.cons p2 (.cons p5 (.cons p487 .nil))) (by decide +kernel)
private theorem p58453 : Nat.Prime 58453 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (4871, 1)]) (.cons p2 (.cons p3 (.cons p4871 .nil))) (by decide +kernel)
private theorem p10247512337 : Nat.Prime 10247512337 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (10957, 1), (58453, 1)]) (.cons p2 (.cons p10957 (.cons p58453 .nil))) (by decide +kernel)
private theorem p2749 : Nat.Prime 2749 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (229, 1)]) (.cons p2 (.cons p3 (.cons p229 .nil))) (by decide +kernel)
private theorem p56305019 : Nat.Prime 56305019 :=
  certified_prime (a:=6) (f:=[(2, 1), (7, 2), (11, 1), (19, 1), (2749, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p19 (.cons p2749 .nil))))) (by decide +kernel)
private theorem p10247513459 : Nat.Prime 10247513459 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (7, 1), (13, 1), (56305019, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p56305019 .nil)))) (by decide +kernel)
private theorem row25306 : Covered 25306 25307 :=
  one (certified_pair (j:=25306) (d:=561) p10247512337 p10247513459 (by decide +kernel))
private theorem p103393 : Nat.Prime 103393 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 2), (359, 1)]) (.cons p2 (.cons p3 (.cons p359 .nil))) (by decide +kernel)
private theorem p1240717 : Nat.Prime 1240717 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (103393, 1)]) (.cons p2 (.cons p3 (.cons p103393 .nil))) (by decide +kernel)
private theorem p10248322421 : Nat.Prime 10248322421 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 2), (5, 1), (7, 1), (59, 1), (1240717, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p59 (.cons p1240717 .nil))))) (by decide +kernel)
private theorem p37402639 : Nat.Prime 37402639 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (13, 1), (61, 1), (1123, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p61 (.cons p1123 .nil)))))) (by decide +kernel)
private theorem p10248323087 : Nat.Prime 10248323087 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (137, 1), (37402639, 1)]) (.cons p2 (.cons p137 (.cons p37402639 .nil))) (by decide +kernel)
private theorem row25307 : Covered 25307 25308 :=
  one (certified_pair (j:=25307) (d:=333) p10248322421 p10248323087 (by decide +kernel))
private theorem p36793 : Nat.Prime 36793 :=
  certified_prime (a:=15) (f:=[(2, 3), (3, 2), (7, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p73 .nil)))) (by decide +kernel)
private theorem p10249131667 : Nat.Prime 10249131667 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (3, 1), (17, 1), (2731, 1), (36793, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p2731 (.cons p36793 .nil))))) (by decide +kernel)
private theorem p1987 : Nat.Prime 1987 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (331, 1)]) (.cons p2 (.cons p3 (.cons p331 .nil))) (by decide +kernel)
private theorem p357661 : Nat.Prime 357661 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 2), (5, 1), (1987, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1987 .nil)))) (by decide +kernel)
private theorem p10249133617 : Nat.Prime 10249133617 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 4), (3, 2), (199, 1), (357661, 1)]) (.cons p2 (.cons p3 (.cons p199 (.cons p357661 .nil)))) (by decide +kernel)
private theorem row25308 : Covered 25308 25309 :=
  one (certified_pair (j:=25308) (d:=975) p10249131667 p10249133617 (by decide +kernel))
private theorem p22571 : Nat.Prime 22571 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (37, 1), (61, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p61 .nil)))) (by decide +kernel)
private theorem p5124971261 : Nat.Prime 5124971261 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (11353, 1), (22571, 1)]) (.cons p2 (.cons p5 (.cons p11353 (.cons p22571 .nil)))) (by decide +kernel)
private theorem p10249942523 : Nat.Prime 10249942523 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5124971261, 1)]) (.cons p2 (.cons p5124971261 .nil)) (by decide +kernel)
private theorem p73529 : Nat.Prime 73529 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (13, 1), (101, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p101 .nil)))) (by decide +kernel)
private theorem p10249942601 : Nat.Prime 10249942601 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 3), (5, 2), (17, 1), (41, 1), (73529, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p41 (.cons p73529 .nil))))) (by decide +kernel)
private theorem row25309 : Covered 25309 25310 :=
  one (certified_pair (j:=25309) (d:=39) p10249942523 p10249942601 (by decide +kernel))
private theorem p17519 : Nat.Prime 17519 :=
  certified_prime (a:=13) (f:=[(2, 1), (19, 1), (461, 1)]) (.cons p2 (.cons p19 (.cons p461 .nil))) (by decide +kernel)
private theorem p292561 : Nat.Prime 292561 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 1), (23, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p53 .nil))))) (by decide +kernel)
private theorem p10250752319 : Nat.Prime 10250752319 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (17519, 1), (292561, 1)]) (.cons p2 (.cons p17519 (.cons p292561 .nil))) (by decide +kernel)
private theorem p20441 : Nat.Prime 20441 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (7, 1), (73, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p73 .nil)))) (by decide +kernel)
private theorem p366098311 : Nat.Prime 366098311 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (199, 1), (20441, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p199 (.cons p20441 .nil))))) (by decide +kernel)
private theorem p10250752709 : Nat.Prime 10250752709 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (366098311, 1)]) (.cons p2 (.cons p7 (.cons p366098311 .nil))) (by decide +kernel)
private theorem row25310 : Covered 25310 25311 :=
  one (certified_pair (j:=25310) (d:=195) p10250752319 p10250752709 (by decide +kernel))
private theorem p5381 : Nat.Prime 5381 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (269, 1)]) (.cons p2 (.cons p5 (.cons p269 .nil))) (by decide +kernel)
private theorem p107621 : Nat.Prime 107621 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (5381, 1)]) (.cons p2 (.cons p5 (.cons p5381 .nil))) (by decide +kernel)
private theorem p645727 : Nat.Prime 645727 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (107621, 1)]) (.cons p2 (.cons p3 (.cons p107621 .nil))) (by decide +kernel)
private theorem p189843739 : Nat.Prime 189843739 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 2), (645727, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p645727 .nil)))) (by decide +kernel)
private theorem p10251561907 : Nat.Prime 10251561907 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (3, 3), (189843739, 1)]) (.cons p2 (.cons p3 (.cons p189843739 .nil))) (by decide +kernel)
private theorem p9007 : Nat.Prime 9007 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (19, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p79 .nil)))) (by decide +kernel)
private theorem p864673 : Nat.Prime 864673 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (9007, 1)]) (.cons p2 (.cons p3 (.cons p9007 .nil))) (by decide +kernel)
private theorem p10251563089 : Nat.Prime 10251563089 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 4), (3, 1), (13, 1), (19, 1), (864673, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 (.cons p864673 .nil))))) (by decide +kernel)
private theorem row25311 : Covered 25311 25312 :=
  one (certified_pair (j:=25311) (d:=591) p10251561907 p10251563089 (by decide +kernel))
private theorem p35153 : Nat.Prime 35153 :=
  certified_prime (a:=3) (f:=[(2, 4), (13, 3)]) (.cons p2 (.cons p13 .nil)) (by decide +kernel)
private theorem p10252372451 : Nat.Prime 10252372451 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 2), (19, 1), (307, 1), (35153, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p307 (.cons p35153 .nil))))) (by decide +kernel)
private theorem p1789 : Nat.Prime 1789 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (149, 1)]) (.cons p2 (.cons p3 (.cons p149 .nil))) (by decide +kernel)
private theorem p10252372577 : Nat.Prime 10252372577 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (31, 1), (53, 1), (109, 1), (1789, 1)]) (.cons p2 (.cons p31 (.cons p53 (.cons p109 (.cons p1789 .nil))))) (by decide +kernel)
private theorem row25312 : Covered 25312 25313 :=
  one (certified_pair (j:=25312) (d:=63) p10252372451 p10252372577 (by decide +kernel))
private theorem p1979 : Nat.Prime 1979 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (43, 1)]) (.cons p2 (.cons p23 (.cons p43 .nil))) (by decide +kernel)
private theorem p455171 : Nat.Prime 455171 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (23, 1), (1979, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p1979 .nil)))) (by decide +kernel)
private theorem p10253181947 : Nat.Prime 10253181947 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (1609, 1), (455171, 1)]) (.cons p2 (.cons p7 (.cons p1609 (.cons p455171 .nil)))) (by decide +kernel)
private theorem p797 : Nat.Prime 797 :=
  certified_prime (a:=2) (f:=[(2, 2), (199, 1)]) (.cons p2 (.cons p199 .nil)) (by decide +kernel)
private theorem p4783 : Nat.Prime 4783 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (797, 1)]) (.cons p2 (.cons p3 (.cons p797 .nil))) (by decide +kernel)
private theorem p5153 : Nat.Prime 5153 :=
  certified_prime (a:=5) (f:=[(2, 5), (7, 1), (23, 1)]) (.cons p2 (.cons p7 (.cons p23 .nil))) (by decide +kernel)
private theorem p133979 : Nat.Prime 133979 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (5153, 1)]) (.cons p2 (.cons p13 (.cons p5153 .nil))) (by decide +kernel)
private theorem p267959 : Nat.Prime 267959 :=
  certified_prime (a:=17) (f:=[(2, 1), (133979, 1)]) (.cons p2 (.cons p133979 .nil)) (by decide +kernel)
private theorem p10253183177 : Nat.Prime 10253183177 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (4783, 1), (267959, 1)]) (.cons p2 (.cons p4783 (.cons p267959 .nil))) (by decide +kernel)
private theorem row25313 : Covered 25313 25314 :=
  one (certified_pair (j:=25313) (d:=615) p10253181947 p10253183177 (by decide +kernel))
private theorem p29683 : Nat.Prime 29683 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 2), (17, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p97 .nil)))) (by decide +kernel)
private theorem p10253992351 : Nat.Prime 10253992351 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (3, 1), (5, 2), (7, 2), (47, 1), (29683, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p47 (.cons p29683 .nil)))))) (by decide +kernel)
private theorem p6571 : Nat.Prime 6571 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p73 .nil)))) (by decide +kernel)
private theorem p14449 : Nat.Prime 14449 :=
  certified_prime (a:=22) (f:=[(2, 4), (3, 1), (7, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p43 .nil)))) (by decide +kernel)
private theorem p10253992933 : Nat.Prime 10253992933 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 3), (6571, 1), (14449, 1)]) (.cons p2 (.cons p3 (.cons p6571 (.cons p14449 .nil)))) (by decide +kernel)
private theorem row25314 : Covered 25314 25315 :=
  one (certified_pair (j:=25314) (d:=291) p10253992351 p10253992933 (by decide +kernel))
private theorem p9137 : Nat.Prime 9137 :=
  certified_prime (a:=3) (f:=[(2, 4), (571, 1)]) (.cons p2 (.cons p571 .nil)) (by decide +kernel)
private theorem p80167 : Nat.Prime 80167 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (31, 1), (431, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p431 .nil)))) (by decide +kernel)
private theorem p10254802307 : Nat.Prime 10254802307 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (9137, 1), (80167, 1)]) (.cons p2 (.cons p7 (.cons p9137 (.cons p80167 .nil)))) (by decide +kernel)
private theorem p10254803201 : Nat.Prime 10254803201 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 8), (5, 2), (229, 1), (6997, 1)]) (.cons p2 (.cons p5 (.cons p229 (.cons p6997 .nil)))) (by decide +kernel)
private theorem row25315 : Covered 25315 25316 :=
  one (certified_pair (j:=25315) (d:=447) p10254802307 p10254803201 (by decide +kernel))
private theorem p128195161 : Nat.Prime 128195161 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (61, 1), (83, 1), (211, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p61 (.cons p83 (.cons p211 .nil)))))) (by decide +kernel)
private theorem p1281951611 : Nat.Prime 1281951611 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (128195161, 1)]) (.cons p2 (.cons p5 (.cons p128195161 .nil))) (by decide +kernel)
private theorem p10255612889 : Nat.Prime 10255612889 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (1281951611, 1)]) (.cons p2 (.cons p1281951611 .nil)) (by decide +kernel)
private theorem p3613 : Nat.Prime 3613 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p43 .nil)))) (by decide +kernel)
private theorem p924929 : Nat.Prime 924929 :=
  certified_prime (a:=3) (f:=[(2, 8), (3613, 1)]) (.cons p2 (.cons p3613 .nil)) (by decide +kernel)
private theorem p66594889 : Nat.Prime 66594889 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 2), (924929, 1)]) (.cons p2 (.cons p3 (.cons p924929 .nil))) (by decide +kernel)
private theorem p10255612907 : Nat.Prime 10255612907 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (11, 1), (66594889, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p66594889 .nil)))) (by decide +kernel)
private theorem row25316 : Covered 25316 25317 :=
  one (certified_pair (j:=25316) (d:=9) p10255612889 p10255612907 (by decide +kernel))
private theorem p2897 : Nat.Prime 2897 :=
  certified_prime (a:=3) (f:=[(2, 4), (181, 1)]) (.cons p2 (.cons p181 .nil)) (by decide +kernel)
private theorem p10256422921 : Nat.Prime 10256422921 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (163, 1), (181, 1), (2897, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p163 (.cons p181 (.cons p2897 .nil)))))) (by decide +kernel)
private theorem p4153 : Nat.Prime 4153 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (173, 1)]) (.cons p2 (.cons p3 (.cons p173 .nil))) (by decide +kernel)
private theorem p10256423227 : Nat.Prime 10256423227 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (127, 1), (463, 1), (4153, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p127 (.cons p463 (.cons p4153 .nil)))))) (by decide +kernel)
private theorem row25317 : Covered 25317 25318 :=
  one (certified_pair (j:=25317) (d:=153) p10256422921 p10256423227 (by decide +kernel))
private theorem p1489 : Nat.Prime 1489 :=
  certified_prime (a:=14) (f:=[(2, 4), (3, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p366329737 : Nat.Prime 366329737 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (17, 1), (67, 1), (1489, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p67 (.cons p1489 .nil))))) (by decide +kernel)
private theorem p10257232637 : Nat.Prime 10257232637 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (366329737, 1)]) (.cons p2 (.cons p7 (.cons p366329737 .nil))) (by decide +kernel)
private theorem p1153 : Nat.Prime 1153 :=
  certified_prime (a:=5) (f:=[(2, 7), (3, 2)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p394327 : Nat.Prime 394327 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (19, 1), (1153, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p1153 .nil)))) (by decide +kernel)
private theorem p5128616963 : Nat.Prime 5128616963 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (929, 1), (394327, 1)]) (.cons p2 (.cons p7 (.cons p929 (.cons p394327 .nil)))) (by decide +kernel)
private theorem p10257233927 : Nat.Prime 10257233927 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (5128616963, 1)]) (.cons p2 (.cons p5128616963 .nil)) (by decide +kernel)
private theorem row25318 : Covered 25318 25319 :=
  one (certified_pair (j:=25318) (d:=645) p10257232637 p10257233927 (by decide +kernel))
private theorem p23041 : Nat.Prime 23041 :=
  certified_prime (a:=11) (f:=[(2, 9), (3, 2), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p1751117 : Nat.Prime 1751117 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (23041, 1)]) (.cons p2 (.cons p19 (.cons p23041 .nil))) (by decide +kernel)
private theorem p10258043387 : Nat.Prime 10258043387 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (29, 1), (101, 1), (1751117, 1)]) (.cons p2 (.cons p29 (.cons p101 (.cons p1751117 .nil)))) (by decide +kernel)
private theorem p9001 : Nat.Prime 9001 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (5, 3)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p10258043657 : Nat.Prime 10258043657 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 3), (7, 1), (47, 1), (433, 1), (9001, 1)]) (.cons p2 (.cons p7 (.cons p47 (.cons p433 (.cons p9001 .nil))))) (by decide +kernel)
private theorem row25319 : Covered 25319 25320 :=
  one (certified_pair (j:=25319) (d:=135) p10258043387 p10258043657 (by decide +kernel))
private theorem p1451 : Nat.Prime 1451 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (29, 1)]) (.cons p2 (.cons p5 (.cons p29 .nil))) (by decide +kernel)
private theorem p2903 : Nat.Prime 2903 :=
  certified_prime (a:=5) (f:=[(2, 1), (1451, 1)]) (.cons p2 (.cons p1451 .nil)) (by decide +kernel)
private theorem p10258853641 : Nat.Prime 10258853641 :=
  certified_prime_with_fuel (fuel:=34) (a:=43) (f:=[(2, 3), (3, 1), (5, 1), (7, 2), (601, 1), (2903, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p601 (.cons p2903 .nil)))))) (by decide +kernel)
private theorem p2932777 : Nat.Prime 2932777 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 2), (7, 1), (11, 1), (23, 2)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p23 .nil))))) (by decide +kernel)
private theorem p10258853947 : Nat.Prime 10258853947 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (53, 1), (2932777, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p53 (.cons p2932777 .nil))))) (by decide +kernel)
private theorem row25320 : Covered 25320 25321 :=
  one (certified_pair (j:=25320) (d:=153) p10258853641 p10258853947 (by decide +kernel))
private theorem p21197653 : Nat.Prime 21197653 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (409, 1), (617, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p409 (.cons p617 .nil))))) (by decide +kernel)
private theorem p10259664053 : Nat.Prime 10259664053 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 2), (11, 2), (21197653, 1)]) (.cons p2 (.cons p11 (.cons p21197653 .nil))) (by decide +kernel)
private theorem p40849 : Nat.Prime 40849 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (23, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p37 .nil)))) (by decide +kernel)
private theorem p408491 : Nat.Prime 408491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (40849, 1)]) (.cons p2 (.cons p5 (.cons p40849 .nil))) (by decide +kernel)
private theorem p2450947 : Nat.Prime 2450947 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (408491, 1)]) (.cons p2 (.cons p3 (.cons p408491 .nil))) (by decide +kernel)
private theorem p10259664143 : Nat.Prime 10259664143 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 1), (13, 1), (23, 1), (2450947, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p23 (.cons p2450947 .nil))))) (by decide +kernel)
private theorem row25321 : Covered 25321 25322 :=
  one (certified_pair (j:=25321) (d:=45) p10259664053 p10259664143 (by decide +kernel))
private theorem p732891017 : Nat.Prime 732891017 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (13, 1), (29, 1), (22091, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p29 (.cons p22091 .nil))))) (by decide +kernel)
private theorem p10260474239 : Nat.Prime 10260474239 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (7, 1), (732891017, 1)]) (.cons p2 (.cons p7 (.cons p732891017 .nil))) (by decide +kernel)
private theorem p2073661 : Nat.Prime 2073661 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (17, 1), (19, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p19 (.cons p107 .nil)))))) (by decide +kernel)
private theorem p10260474629 : Nat.Prime 10260474629 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (1237, 1), (2073661, 1)]) (.cons p2 (.cons p1237 (.cons p2073661 .nil))) (by decide +kernel)
private theorem row25322 : Covered 25322 25323 :=
  one (certified_pair (j:=25322) (d:=195) p10260474239 p10260474629 (by decide +kernel))
private theorem p787 : Nat.Prime 787 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p131 .nil))) (by decide +kernel)
private theorem p24431629 : Nat.Prime 24431629 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (13, 1), (199, 1), (787, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p199 (.cons p787 .nil))))) (by decide +kernel)
private theorem p10261284181 : Nat.Prime 10261284181 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (24431629, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p24431629 .nil))))) (by decide +kernel)
private theorem p7411 : Nat.Prime 7411 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p19 .nil))))) (by decide +kernel)
private theorem p38461 : Nat.Prime 38461 :=
  certified_prime (a:=13) (f:=[(2, 2), (3, 1), (5, 1), (641, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p641 .nil)))) (by decide +kernel)
private theorem p230767 : Nat.Prime 230767 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (38461, 1)]) (.cons p2 (.cons p3 (.cons p38461 .nil))) (by decide +kernel)
private theorem p10261285423 : Nat.Prime 10261285423 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (7411, 1), (230767, 1)]) (.cons p2 (.cons p3 (.cons p7411 (.cons p230767 .nil)))) (by decide +kernel)
private theorem row25323 : Covered 25323 25324 :=
  one (certified_pair (j:=25323) (d:=621) p10261284181 p10261285423 (by decide +kernel))
private theorem p50647 : Nat.Prime 50647 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (23, 1), (367, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p367 .nil)))) (by decide +kernel)
private theorem p466458871 : Nat.Prime 466458871 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (307, 1), (50647, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p307 (.cons p50647 .nil))))) (by decide +kernel)
private theorem p10262095163 : Nat.Prime 10262095163 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (11, 1), (466458871, 1)]) (.cons p2 (.cons p11 (.cons p466458871 .nil))) (by decide +kernel)
private theorem p1013 : Nat.Prime 1013 :=
  certified_prime (a:=3) (f:=[(2, 2), (11, 1), (23, 1)]) (.cons p2 (.cons p11 (.cons p23 .nil))) (by decide +kernel)
private theorem p256552381 : Nat.Prime 256552381 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (5, 1), (7, 1), (67, 1), (1013, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p67 (.cons p1013 .nil)))))) (by decide +kernel)
private theorem p10262095241 : Nat.Prime 10262095241 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 1), (256552381, 1)]) (.cons p2 (.cons p5 (.cons p256552381 .nil))) (by decide +kernel)
private theorem row25324 : Covered 25324 25325 :=
  one (certified_pair (j:=25324) (d:=39) p10262095163 p10262095241 (by decide +kernel))
private theorem p15597121 : Nat.Prime 15597121 :=
  certified_prime (a:=17) (f:=[(2, 6), (3, 1), (5, 1), (7, 1), (11, 1), (211, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p211 .nil)))))) (by decide +kernel)
private theorem p10262905619 : Nat.Prime 10262905619 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (47, 1), (15597121, 1)]) (.cons p2 (.cons p7 (.cons p47 (.cons p15597121 .nil)))) (by decide +kernel)
private theorem p641431603 : Nat.Prime 641431603 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 3), (7, 1), (19, 1), (31, 1), (43, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p31 (.cons p43 (.cons p67 .nil))))))) (by decide +kernel)
private theorem p10262905649 : Nat.Prime 10262905649 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (641431603, 1)]) (.cons p2 (.cons p641431603 .nil)) (by decide +kernel)
private theorem row25325 : Covered 25325 25326 :=
  one (certified_pair (j:=25325) (d:=15) p10262905619 p10262905649 (by decide +kernel))
private theorem p44281 : Nat.Prime 44281 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 3), (5, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 .nil)))) (by decide +kernel)
private theorem p10263715867 : Nat.Prime 10263715867 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (3, 2), (79, 1), (163, 1), (44281, 1)]) (.cons p2 (.cons p3 (.cons p79 (.cons p163 (.cons p44281 .nil))))) (by decide +kernel)
private theorem p146407 : Nat.Prime 146407 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (13, 1), (1877, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p1877 .nil)))) (by decide +kernel)
private theorem p10263716329 : Nat.Prime 10263716329 :=
  certified_prime_with_fuel (fuel:=34) (a:=14) (f:=[(2, 3), (3, 1), (23, 1), (127, 1), (146407, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p127 (.cons p146407 .nil))))) (by decide +kernel)
private theorem row25326 : Covered 25326 25327 :=
  one (certified_pair (j:=25326) (d:=231) p10263715867 p10263716329 (by decide +kernel))
private theorem p11161 : Nat.Prime 11161 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (5, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 .nil)))) (by decide +kernel)
private theorem p19993 : Nat.Prime 19993 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (7, 2), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p10264526159 : Nat.Prime 10264526159 :=
  certified_prime_with_fuel (fuel:=34) (a:=17) (f:=[(2, 1), (23, 1), (11161, 1), (19993, 1)]) (.cons p2 (.cons p23 (.cons p11161 (.cons p19993 .nil)))) (by decide +kernel)
private theorem p366590251 : Nat.Prime 366590251 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 3), (13, 1), (83, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p83 (.cons p151 .nil)))))) (by decide +kernel)
private theorem p10264527029 : Nat.Prime 10264527029 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (366590251, 1)]) (.cons p2 (.cons p7 (.cons p366590251 .nil))) (by decide +kernel)
private theorem row25327 : Covered 25327 25328 :=
  one (certified_pair (j:=25327) (d:=435) p10264526159 p10264527029 (by decide +kernel))
private theorem p6577 : Nat.Prime 6577 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p137 .nil))) (by decide +kernel)
private theorem p118387 : Nat.Prime 118387 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (6577, 1)]) (.cons p2 (.cons p3 (.cons p6577 .nil))) (by decide +kernel)
private theorem p10265336771 : Nat.Prime 10265336771 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (13, 1), (23, 1), (29, 1), (118387, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p23 (.cons p29 (.cons p118387 .nil)))))) (by decide +kernel)
private theorem p14149 : Nat.Prime 14149 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 3), (131, 1)]) (.cons p2 (.cons p3 (.cons p131 .nil))) (by decide +kernel)
private theorem p56597 : Nat.Prime 56597 :=
  certified_prime (a:=2) (f:=[(2, 2), (14149, 1)]) (.cons p2 (.cons p14149 .nil)) (by decide +kernel)
private theorem p10265337473 : Nat.Prime 10265337473 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 7), (13, 1), (109, 1), (56597, 1)]) (.cons p2 (.cons p13 (.cons p109 (.cons p56597 .nil)))) (by decide +kernel)
private theorem row25328 : Covered 25328 25329 :=
  one (certified_pair (j:=25328) (d:=351) p10265336771 p10265337473 (by decide +kernel))
private theorem p341863 : Nat.Prime 341863 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (227, 1), (251, 1)]) (.cons p2 (.cons p3 (.cons p227 (.cons p251 .nil)))) (by decide +kernel)
private theorem p10266145891 : Nat.Prime 10266145891 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (11, 1), (13, 1), (341863, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p13 (.cons p341863 .nil))))))) (by decide +kernel)
private theorem p5591 : Nat.Prime 5591 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (13, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p43 .nil)))) (by decide +kernel)
private theorem p10266149473 : Nat.Prime 10266149473 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 5), (3, 1), (31, 1), (617, 1), (5591, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p617 (.cons p5591 .nil))))) (by decide +kernel)
private theorem row25329 : Covered 25329 25330 :=
  one (certified_pair (j:=25329) (d:=1791) p10266145891 p10266149473 (by decide +kernel))
private theorem p169343 : Nat.Prime 169343 :=
  certified_prime (a:=5) (f:=[(2, 1), (227, 1), (373, 1)]) (.cons p2 (.cons p227 (.cons p373 .nil))) (by decide +kernel)
private theorem p338687 : Nat.Prime 338687 :=
  certified_prime (a:=5) (f:=[(2, 1), (169343, 1)]) (.cons p2 (.cons p169343 .nil)) (by decide +kernel)
private theorem p10266957719 : Nat.Prime 10266957719 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (23, 1), (659, 1), (338687, 1)]) (.cons p2 (.cons p23 (.cons p659 (.cons p338687 .nil)))) (by decide +kernel)
private theorem p3163 : Nat.Prime 3163 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p31 .nil)))) (by decide +kernel)
private theorem p16561 : Nat.Prime 16561 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 2), (5, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 .nil)))) (by decide +kernel)
private theorem p10266958829 : Nat.Prime 10266958829 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 2), (3163, 1), (16561, 1)]) (.cons p2 (.cons p7 (.cons p3163 (.cons p16561 .nil)))) (by decide +kernel)
private theorem row25330 : Covered 25330 25331 :=
  one (certified_pair (j:=25330) (d:=555) p10266957719 p10266958829 (by decide +kernel))
private theorem p25339 : Nat.Prime 25339 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (41, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p103 .nil)))) (by decide +kernel)
private theorem p91676503 : Nat.Prime 91676503 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (67, 1), (25339, 1)]) (.cons p2 (.cons p3 (.cons p67 (.cons p25339 .nil)))) (by decide +kernel)
private theorem p10267768337 : Nat.Prime 10267768337 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (7, 1), (91676503, 1)]) (.cons p2 (.cons p7 (.cons p91676503 .nil))) (by decide +kernel)
private theorem p26321 : Nat.Prime 26321 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (7, 1), (47, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p47 .nil)))) (by decide +kernel)
private theorem p195049 : Nat.Prime 195049 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 4), (7, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p43 .nil)))) (by decide +kernel)
private theorem p10267769459 : Nat.Prime 10267769459 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (26321, 1), (195049, 1)]) (.cons p2 (.cons p26321 (.cons p195049 .nil))) (by decide +kernel)
private theorem row25331 : Covered 25331 25332 :=
  one (certified_pair (j:=25331) (d:=561) p10267768337 p10267769459 (by decide +kernel))
private theorem p582119 : Nat.Prime 582119 :=
  certified_prime (a:=13) (f:=[(2, 1), (31, 1), (41, 1), (229, 1)]) (.cons p2 (.cons p31 (.cons p41 (.cons p229 .nil)))) (by decide +kernel)
private theorem p10268579161 : Nat.Prime 10268579161 :=
  certified_prime_with_fuel (fuel:=34) (a:=17) (f:=[(2, 3), (3, 2), (5, 1), (7, 2), (582119, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p582119 .nil))))) (by decide +kernel)
private theorem p2729 : Nat.Prime 2729 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (31, 1)]) (.cons p2 (.cons p11 (.cons p31 .nil))) (by decide +kernel)
private theorem p32749 : Nat.Prime 32749 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (2729, 1)]) (.cons p2 (.cons p3 (.cons p2729 .nil))) (by decide +kernel)
private theorem p52259 : Nat.Prime 52259 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (29, 1), (53, 1)]) (.cons p2 (.cons p17 (.cons p29 (.cons p53 .nil)))) (by decide +kernel)
private theorem p10268579947 : Nat.Prime 10268579947 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (32749, 1), (52259, 1)]) (.cons p2 (.cons p3 (.cons p32749 (.cons p52259 .nil)))) (by decide +kernel)
private theorem row25332 : Covered 25332 25333 :=
  one (certified_pair (j:=25332) (d:=393) p10268579161 p10268579947 (by decide +kernel))
private theorem p14831 : Nat.Prime 14831 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (1483, 1)]) (.cons p2 (.cons p5 (.cons p1483 .nil))) (by decide +kernel)
private theorem p29663 : Nat.Prime 29663 :=
  certified_prime (a:=5) (f:=[(2, 1), (14831, 1)]) (.cons p2 (.cons p14831 .nil)) (by decide +kernel)
private theorem p10269389927 : Nat.Prime 10269389927 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (29, 1), (47, 1), (127, 1), (29663, 1)]) (.cons p2 (.cons p29 (.cons p47 (.cons p127 (.cons p29663 .nil))))) (by decide +kernel)
private theorem p1811 : Nat.Prime 1811 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (181, 1)]) (.cons p2 (.cons p5 (.cons p181 .nil))) (by decide +kernel)
private theorem p3623 : Nat.Prime 3623 :=
  certified_prime (a:=5) (f:=[(2, 1), (1811, 1)]) (.cons p2 (.cons p1811 .nil)) (by decide +kernel)
private theorem p963719 : Nat.Prime 963719 :=
  certified_prime (a:=11) (f:=[(2, 1), (7, 1), (19, 1), (3623, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p3623 .nil)))) (by decide +kernel)
private theorem p11564629 : Nat.Prime 11564629 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (963719, 1)]) (.cons p2 (.cons p3 (.cons p963719 .nil))) (by decide +kernel)
private theorem p2567347639 : Nat.Prime 2567347639 :=
  certified_prime (a:=15) (f:=[(2, 1), (3, 1), (37, 1), (11564629, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p11564629 .nil)))) (by decide +kernel)
private theorem p10269390557 : Nat.Prime 10269390557 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (2567347639, 1)]) (.cons p2 (.cons p2567347639 .nil)) (by decide +kernel)
private theorem row25333 : Covered 25333 25334 :=
  one (certified_pair (j:=25333) (d:=315) p10269389927 p10269390557 (by decide +kernel))
private theorem p1301 : Nat.Prime 1301 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p10270200683 : Nat.Prime 10270200683 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (19, 1), (59, 1), (503, 1), (1301, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p59 (.cons p503 (.cons p1301 .nil)))))) (by decide +kernel)
private theorem p420221 : Nat.Prime 420221 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (21011, 1)]) (.cons p2 (.cons p5 (.cons p21011 .nil))) (by decide +kernel)
private theorem p10270201241 : Nat.Prime 10270201241 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 1), (13, 1), (47, 1), (420221, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p47 (.cons p420221 .nil))))) (by decide +kernel)
private theorem row25334 : Covered 25334 25335 :=
  one (certified_pair (j:=25334) (d:=279) p10270200683 p10270201241 (by decide +kernel))
private theorem p997573 : Nat.Prime 997573 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (59, 1), (1409, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p1409 .nil)))) (by decide +kernel)
private theorem p10271011609 : Nat.Prime 10271011609 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 3), (3, 2), (11, 1), (13, 1), (997573, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p997573 .nil))))) (by decide +kernel)
private theorem p23132909 : Nat.Prime 23132909 :=
  certified_prime (a:=2) (f:=[(2, 2), (61, 1), (113, 1), (839, 1)]) (.cons p2 (.cons p61 (.cons p113 (.cons p839 .nil)))) (by decide +kernel)
private theorem p46265819 : Nat.Prime 46265819 :=
  certified_prime (a:=2) (f:=[(2, 1), (23132909, 1)]) (.cons p2 (.cons p23132909 .nil)) (by decide +kernel)
private theorem p10271011819 : Nat.Prime 10271011819 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (37, 1), (46265819, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p46265819 .nil)))) (by decide +kernel)
private theorem row25335 : Covered 25335 25336 :=
  one (certified_pair (j:=25335) (d:=105) p10271011609 p10271011819 (by decide +kernel))
private theorem p12671 : Nat.Prime 12671 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (7, 1), (181, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p181 .nil)))) (by decide +kernel)
private theorem p10271822177 : Nat.Prime 10271822177 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (7, 2), (11, 1), (47, 1), (12671, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p47 (.cons p12671 .nil))))) (by decide +kernel)
private theorem p153641 : Nat.Prime 153641 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (23, 1), (167, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p167 .nil)))) (by decide +kernel)
private theorem p84195269 : Nat.Prime 84195269 :=
  certified_prime (a:=2) (f:=[(2, 2), (137, 1), (153641, 1)]) (.cons p2 (.cons p137 (.cons p153641 .nil))) (by decide +kernel)
private theorem p10271822819 : Nat.Prime 10271822819 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (61, 1), (84195269, 1)]) (.cons p2 (.cons p61 (.cons p84195269 .nil))) (by decide +kernel)
private theorem row25336 : Covered 25336 25337 :=
  one (certified_pair (j:=25336) (d:=321) p10271822177 p10271822819 (by decide +kernel))
private theorem p22111 : Nat.Prime 22111 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p67 .nil))))) (by decide +kernel)
private theorem p265333 : Nat.Prime 265333 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (22111, 1)]) (.cons p2 (.cons p3 (.cons p22111 .nil))) (by decide +kernel)
private theorem p10272632429 : Nat.Prime 10272632429 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (9679, 1), (265333, 1)]) (.cons p2 (.cons p9679 (.cons p265333 .nil))) (by decide +kernel)
private theorem p1019 : Nat.Prime 1019 :=
  certified_prime (a:=2) (f:=[(2, 1), (509, 1)]) (.cons p2 (.cons p509 .nil)) (by decide +kernel)
private theorem p2039 : Nat.Prime 2039 :=
  certified_prime (a:=7) (f:=[(2, 1), (1019, 1)]) (.cons p2 (.cons p1019 .nil)) (by decide +kernel)
private theorem p4079 : Nat.Prime 4079 :=
  certified_prime (a:=11) (f:=[(2, 1), (2039, 1)]) (.cons p2 (.cons p2039 .nil)) (by decide +kernel)
private theorem p32633 : Nat.Prime 32633 :=
  certified_prime (a:=3) (f:=[(2, 3), (4079, 1)]) (.cons p2 (.cons p4079 .nil)) (by decide +kernel)
private theorem p65267 : Nat.Prime 65267 :=
  certified_prime (a:=2) (f:=[(2, 1), (32633, 1)]) (.cons p2 (.cons p32633 .nil)) (by decide +kernel)
private theorem p1093 : Nat.Prime 1093 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p78697 : Nat.Prime 78697 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (1093, 1)]) (.cons p2 (.cons p3 (.cons p1093 .nil))) (by decide +kernel)
private theorem p10272634199 : Nat.Prime 10272634199 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (65267, 1), (78697, 1)]) (.cons p2 (.cons p65267 (.cons p78697 .nil))) (by decide +kernel)
private theorem row25337 : Covered 25337 25338 :=
  one (certified_pair (j:=25337) (d:=885) p10272632429 p10272634199 (by decide +kernel))
private theorem p92051 : Nat.Prime 92051 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 2), (7, 1), (263, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p263 .nil)))) (by decide +kernel)
private theorem p10273443907 : Nat.Prime 10273443907 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (19, 1), (89, 1), (92051, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p19 (.cons p89 (.cons p92051 .nil)))))) (by decide +kernel)
private theorem p7151 : Nat.Prime 7151 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (11, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p14303 : Nat.Prime 14303 :=
  certified_prime (a:=5) (f:=[(2, 1), (7151, 1)]) (.cons p2 (.cons p7151 .nil)) (by decide +kernel)
private theorem p10273444417 : Nat.Prime 10273444417 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 6), (3, 2), (29, 1), (43, 1), (14303, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p43 (.cons p14303 .nil))))) (by decide +kernel)
private theorem row25338 : Covered 25338 25339 :=
  one (certified_pair (j:=25338) (d:=255) p10273443907 p10273444417 (by decide +kernel))
private theorem p4561 : Nat.Prime 4561 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (5, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p281579 : Nat.Prime 281579 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (12799, 1)]) (.cons p2 (.cons p11 (.cons p12799 .nil))) (by decide +kernel)
private theorem p10274254553 : Nat.Prime 10274254553 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (4561, 1), (281579, 1)]) (.cons p2 (.cons p4561 (.cons p281579 .nil))) (by decide +kernel)
private theorem p1217 : Nat.Prime 1217 :=
  certified_prime (a:=3) (f:=[(2, 6), (19, 1)]) (.cons p2 (.cons p19 .nil)) (by decide +kernel)
private theorem p2741 : Nat.Prime 2741 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (137, 1)]) (.cons p2 (.cons p5 (.cons p137 .nil))) (by decide +kernel)
private theorem p13343189 : Nat.Prime 13343189 :=
  certified_prime (a:=2) (f:=[(2, 2), (1217, 1), (2741, 1)]) (.cons p2 (.cons p1217 (.cons p2741 .nil))) (by decide +kernel)
private theorem p10274255531 : Nat.Prime 10274255531 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (5, 1), (7, 1), (11, 1), (13343189, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p13343189 .nil))))) (by decide +kernel)
private theorem row25339 : Covered 25339 25340 :=
  one (certified_pair (j:=25339) (d:=489) p10274254553 p10274255531 (by decide +kernel))
private theorem p9851 : Nat.Prime 9851 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (197, 1)]) (.cons p2 (.cons p5 (.cons p197 .nil))) (by decide +kernel)
private theorem p10275065849 : Nat.Prime 10275065849 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (241, 1), (541, 1), (9851, 1)]) (.cons p2 (.cons p241 (.cons p541 (.cons p9851 .nil)))) (by decide +kernel)
private theorem p87076831 : Nat.Prime 87076831 :=
  certified_prime (a:=14) (f:=[(2, 1), (3, 1), (5, 1), (31, 1), (109, 1), (859, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 (.cons p109 (.cons p859 .nil)))))) (by decide +kernel)
private theorem p10275066059 : Nat.Prime 10275066059 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (59, 1), (87076831, 1)]) (.cons p2 (.cons p59 (.cons p87076831 .nil))) (by decide +kernel)
private theorem row25340 : Covered 25340 25341 :=
  one (certified_pair (j:=25340) (d:=105) p10275065849 p10275066059 (by decide +kernel))
private theorem p7193 : Nat.Prime 7193 :=
  certified_prime (a:=3) (f:=[(2, 3), (29, 1), (31, 1)]) (.cons p2 (.cons p29 (.cons p31 .nil))) (by decide +kernel)
private theorem p5669 : Nat.Prime 5669 :=
  certified_prime (a:=3) (f:=[(2, 2), (13, 1), (109, 1)]) (.cons p2 (.cons p13 (.cons p109 .nil))) (by decide +kernel)
private theorem p238099 : Nat.Prime 238099 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (5669, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p5669 .nil)))) (by decide +kernel)
private theorem p10275876643 : Nat.Prime 10275876643 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (7193, 1), (238099, 1)]) (.cons p2 (.cons p3 (.cons p7193 (.cons p238099 .nil)))) (by decide +kernel)
private theorem p8447 : Nat.Prime 8447 :=
  certified_prime (a:=5) (f:=[(2, 1), (41, 1), (103, 1)]) (.cons p2 (.cons p41 (.cons p103 .nil))) (by decide +kernel)
private theorem p35680129 : Nat.Prime 35680129 :=
  certified_prime (a:=19) (f:=[(2, 7), (3, 1), (11, 1), (8447, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p8447 .nil)))) (by decide +kernel)
private theorem p10275877153 : Nat.Prime 10275877153 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 5), (3, 2), (35680129, 1)]) (.cons p2 (.cons p3 (.cons p35680129 .nil))) (by decide +kernel)
private theorem row25341 : Covered 25341 25342 :=
  one (certified_pair (j:=25341) (d:=255) p10275876643 p10275877153 (by decide +kernel))
private theorem p32917 : Nat.Prime 32917 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (211, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p211 .nil)))) (by decide +kernel)
private theorem p205533749 : Nat.Prime 205533749 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (223, 1), (32917, 1)]) (.cons p2 (.cons p7 (.cons p223 (.cons p32917 .nil)))) (by decide +kernel)
private theorem p10276687451 : Nat.Prime 10276687451 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 2), (205533749, 1)]) (.cons p2 (.cons p5 (.cons p205533749 .nil))) (by decide +kernel)
private theorem p23063 : Nat.Prime 23063 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (887, 1)]) (.cons p2 (.cons p13 (.cons p887 .nil))) (by decide +kernel)
private theorem p10276688297 : Nat.Prime 10276688297 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (7, 1), (73, 1), (109, 1), (23063, 1)]) (.cons p2 (.cons p7 (.cons p73 (.cons p109 (.cons p23063 .nil))))) (by decide +kernel)
private theorem row25342 : Covered 25342 25343 :=
  one (certified_pair (j:=25342) (d:=423) p10276687451 p10276688297 (by decide +kernel))
private theorem p2713 : Nat.Prime 2713 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p113 .nil))) (by decide +kernel)
private theorem p287579 : Nat.Prime 287579 :=
  certified_prime (a:=2) (f:=[(2, 1), (53, 1), (2713, 1)]) (.cons p2 (.cons p53 (.cons p2713 .nil))) (by decide +kernel)
private theorem p10277498303 : Nat.Prime 10277498303 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (107, 1), (167, 1), (287579, 1)]) (.cons p2 (.cons p107 (.cons p167 (.cons p287579 .nil)))) (by decide +kernel)
private theorem p3273089 : Nat.Prime 3273089 :=
  certified_prime (a:=3) (f:=[(2, 7), (7, 1), (13, 1), (281, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p281 .nil)))) (by decide +kernel)
private theorem p10277499461 : Nat.Prime 10277499461 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (157, 1), (3273089, 1)]) (.cons p2 (.cons p5 (.cons p157 (.cons p3273089 .nil)))) (by decide +kernel)
private theorem row25343 : Covered 25343 25344 :=
  one (certified_pair (j:=25343) (d:=579) p10277498303 p10277499461 (by decide +kernel))
private theorem p2265941 : Nat.Prime 2265941 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (19, 1), (67, 1), (89, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p67 (.cons p89 .nil))))) (by decide +kernel)
private theorem p10278308377 : Nat.Prime 10278308377 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 3), (3, 4), (7, 1), (2265941, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p2265941 .nil)))) (by decide +kernel)
private theorem p36447913 : Nat.Prime 36447913 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (491, 1), (1031, 1)]) (.cons p2 (.cons p3 (.cons p491 (.cons p1031 .nil)))) (by decide +kernel)
private theorem p10278311467 : Nat.Prime 10278311467 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (47, 1), (36447913, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p36447913 .nil)))) (by decide +kernel)
private theorem row25344 : Covered 25344 25345 :=
  one (certified_pair (j:=25344) (d:=1545) p10278308377 p10278311467 (by decide +kernel))
private theorem p14249 : Nat.Prime 14249 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (137, 1)]) (.cons p2 (.cons p13 (.cons p137 .nil))) (by decide +kernel)
private theorem p1624387 : Nat.Prime 1624387 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (19, 1), (14249, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p14249 .nil)))) (by decide +kernel)
private theorem p10279120937 : Nat.Prime 10279120937 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 3), (7, 1), (113, 1), (1624387, 1)]) (.cons p2 (.cons p7 (.cons p113 (.cons p1624387 .nil)))) (by decide +kernel)
private theorem p20789 : Nat.Prime 20789 :=
  certified_prime (a:=2) (f:=[(2, 2), (5197, 1)]) (.cons p2 (.cons p5197 .nil)) (by decide +kernel)
private theorem p10279121051 : Nat.Prime 10279121051 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 2), (11, 1), (29, 1), (31, 1), (20789, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p29 (.cons p31 (.cons p20789 .nil)))))) (by decide +kernel)
private theorem row25345 : Covered 25345 25346 :=
  one (certified_pair (j:=25345) (d:=57) p10279120937 p10279121051 (by decide +kernel))
private theorem p17987 : Nat.Prime 17987 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (23, 2)]) (.cons p2 (.cons p17 (.cons p23 .nil))) (by decide +kernel)
private theorem p6835061 : Nat.Prime 6835061 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (19, 1), (17987, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p17987 .nil)))) (by decide +kernel)
private theorem p54680489 : Nat.Prime 54680489 :=
  certified_prime (a:=3) (f:=[(2, 3), (6835061, 1)]) (.cons p2 (.cons p6835061 .nil)) (by decide +kernel)
private theorem p10279931933 : Nat.Prime 10279931933 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (47, 1), (54680489, 1)]) (.cons p2 (.cons p47 (.cons p54680489 .nil))) (by decide +kernel)
private theorem p2099 : Nat.Prime 2099 :=
  certified_prime (a:=2) (f:=[(2, 1), (1049, 1)]) (.cons p2 (.cons p1049 .nil)) (by decide +kernel)
private theorem p2448769 : Nat.Prime 2448769 :=
  certified_prime (a:=13) (f:=[(2, 7), (3, 1), (7, 1), (911, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p911 .nil)))) (by decide +kernel)
private theorem p10279932263 : Nat.Prime 10279932263 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (2099, 1), (2448769, 1)]) (.cons p2 (.cons p2099 (.cons p2448769 .nil))) (by decide +kernel)
private theorem row25346 : Covered 25346 25347 :=
  one (certified_pair (j:=25346) (d:=165) p10279931933 p10279932263 (by decide +kernel))
private theorem p10280743201 : Nat.Prime 10280743201 :=
  certified_prime_with_fuel (fuel:=34) (a:=43) (f:=[(2, 5), (3, 2), (5, 2), (7, 1), (13, 2), (17, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 (.cons p17 (.cons p71 .nil))))))) (by decide +kernel)
private theorem p1297091 : Nat.Prime 1297091 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (151, 1), (859, 1)]) (.cons p2 (.cons p5 (.cons p151 (.cons p859 .nil)))) (by decide +kernel)
private theorem p10280743267 : Nat.Prime 10280743267 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (1321, 1), (1297091, 1)]) (.cons p2 (.cons p3 (.cons p1321 (.cons p1297091 .nil)))) (by decide +kernel)
private theorem row25347 : Covered 25347 25348 :=
  one (certified_pair (j:=25347) (d:=33) p10280743201 p10280743267 (by decide +kernel))
private theorem p12703 : Nat.Prime 12703 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (29, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p73 .nil)))) (by decide +kernel)
private theorem p10281554141 : Nat.Prime 10281554141 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (13, 1), (283, 1), (12703, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p13 (.cons p283 (.cons p12703 .nil)))))) (by decide +kernel)
private theorem p32371 : Nat.Prime 32371 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p83 .nil))))) (by decide +kernel)
private theorem p1683293 : Nat.Prime 1683293 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (32371, 1)]) (.cons p2 (.cons p13 (.cons p32371 .nil))) (by decide +kernel)
private theorem p10099759 : Nat.Prime 10099759 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1683293, 1)]) (.cons p2 (.cons p3 (.cons p1683293 .nil))) (by decide +kernel)
private theorem p10281554663 : Nat.Prime 10281554663 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (509, 1), (10099759, 1)]) (.cons p2 (.cons p509 (.cons p10099759 .nil))) (by decide +kernel)
private theorem row25348 : Covered 25348 25349 :=
  one (certified_pair (j:=25348) (d:=261) p10281554141 p10281554663 (by decide +kernel))
private theorem p3989 : Nat.Prime 3989 :=
  certified_prime (a:=2) (f:=[(2, 2), (997, 1)]) (.cons p2 (.cons p997 .nil)) (by decide +kernel)
private theorem p4603 : Nat.Prime 4603 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p59 .nil)))) (by decide +kernel)
private theorem p10282365521 : Nat.Prime 10282365521 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (5, 1), (7, 1), (3989, 1), (4603, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p3989 (.cons p4603 .nil))))) (by decide +kernel)
private theorem p3191 : Nat.Prime 3191 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (11, 1), (29, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p29 .nil)))) (by decide +kernel)
private theorem p1611151 : Nat.Prime 1611151 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 2), (23, 1), (467, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p467 .nil))))) (by decide +kernel)
private theorem p10282365683 : Nat.Prime 10282365683 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3191, 1), (1611151, 1)]) (.cons p2 (.cons p3191 (.cons p1611151 .nil))) (by decide +kernel)
private theorem row25349 : Covered 25349 25350 :=
  one (certified_pair (j:=25349) (d:=81) p10282365521 p10282365683 (by decide +kernel))
private theorem p285643781 : Nat.Prime 285643781 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (59, 1), (67, 1), (3613, 1)]) (.cons p2 (.cons p5 (.cons p59 (.cons p67 (.cons p3613 .nil))))) (by decide +kernel)
private theorem p10283176117 : Nat.Prime 10283176117 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 2), (3, 2), (285643781, 1)]) (.cons p2 (.cons p3 (.cons p285643781 .nil))) (by decide +kernel)
private theorem p5119 : Nat.Prime 5119 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (853, 1)]) (.cons p2 (.cons p3 (.cons p853 .nil))) (by decide +kernel)
private theorem p92143 : Nat.Prime 92143 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (5119, 1)]) (.cons p2 (.cons p3 (.cons p5119 .nil))) (by decide +kernel)
private theorem p552859 : Nat.Prime 552859 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (92143, 1)]) (.cons p2 (.cons p3 (.cons p92143 .nil))) (by decide +kernel)
private theorem p68554517 : Nat.Prime 68554517 :=
  certified_prime (a:=2) (f:=[(2, 2), (31, 1), (552859, 1)]) (.cons p2 (.cons p31 (.cons p552859 .nil))) (by decide +kernel)
private theorem p10283177551 : Nat.Prime 10283177551 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (3, 1), (5, 2), (68554517, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p68554517 .nil)))) (by decide +kernel)
private theorem row25350 : Covered 25350 25351 :=
  one (certified_pair (j:=25350) (d:=717) p10283176117 p10283177551 (by decide +kernel))
private theorem p10009 : Nat.Prime 10009 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (139, 1)]) (.cons p2 (.cons p3 (.cons p139 .nil))) (by decide +kernel)
private theorem p10283987267 : Nat.Prime 10283987267 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (79, 1), (929, 1), (10009, 1)]) (.cons p2 (.cons p7 (.cons p79 (.cons p929 (.cons p10009 .nil))))) (by decide +kernel)
private theorem p160687327 : Nat.Prime 160687327 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (59, 1), (199, 1), (2281, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p199 (.cons p2281 .nil))))) (by decide +kernel)
private theorem p10283988929 : Nat.Prime 10283988929 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 6), (160687327, 1)]) (.cons p2 (.cons p160687327 .nil)) (by decide +kernel)
private theorem row25351 : Covered 25351 25352 :=
  one (certified_pair (j:=25351) (d:=831) p10283987267 p10283988929 (by decide +kernel))
private theorem p1469257 : Nat.Prime 1469257 :=
  certified_prime (a:=15) (f:=[(2, 3), (3, 1), (29, 1), (2111, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p2111 .nil)))) (by decide +kernel)
private theorem p10284799001 : Nat.Prime 10284799001 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 3), (7, 1), (1469257, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p1469257 .nil)))) (by decide +kernel)
private theorem p25037 : Nat.Prime 25037 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (569, 1)]) (.cons p2 (.cons p11 (.cons p569 .nil))) (by decide +kernel)
private theorem p13219537 : Nat.Prime 13219537 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (11, 1), (25037, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p25037 .nil)))) (by decide +kernel)
private theorem p10284799787 : Nat.Prime 10284799787 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (389, 1), (13219537, 1)]) (.cons p2 (.cons p389 (.cons p13219537 .nil))) (by decide +kernel)
private theorem row25352 : Covered 25352 25353 :=
  one (certified_pair (j:=25352) (d:=393) p10284799001 p10284799787 (by decide +kernel))
private theorem p1231 : Nat.Prime 1231 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 .nil)))) (by decide +kernel)
private theorem p7487 : Nat.Prime 7487 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (197, 1)]) (.cons p2 (.cons p19 (.cons p197 .nil))) (by decide +kernel)
private theorem p10285610653 : Nat.Prime 10285610653 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 2), (3, 2), (31, 1), (1231, 1), (7487, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p1231 (.cons p7487 .nil))))) (by decide +kernel)
private theorem p3767623 : Nat.Prime 3767623 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (29, 1), (59, 1), (367, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p59 (.cons p367 .nil))))) (by decide +kernel)
private theorem p10285610791 : Nat.Prime 10285610791 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (13, 1), (3767623, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 (.cons p3767623 .nil)))))) (by decide +kernel)
private theorem row25353 : Covered 25353 25354 :=
  one (certified_pair (j:=25353) (d:=69) p10285610653 p10285610791 (by decide +kernel))
private theorem p338369 : Nat.Prime 338369 :=
  certified_prime (a:=3) (f:=[(2, 6), (17, 1), (311, 1)]) (.cons p2 (.cons p17 (.cons p311 .nil))) (by decide +kernel)
private theorem p2706953 : Nat.Prime 2706953 :=
  certified_prime (a:=3) (f:=[(2, 3), (338369, 1)]) (.cons p2 (.cons p338369 .nil)) (by decide +kernel)
private theorem p10286421401 : Nat.Prime 10286421401 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 2), (19, 1), (2706953, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p2706953 .nil)))) (by decide +kernel)
private theorem p41983 : Nat.Prime 41983 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (6997, 1)]) (.cons p2 (.cons p3 (.cons p6997 .nil))) (by decide +kernel)
private theorem p10286422763 : Nat.Prime 10286422763 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (11, 1), (37, 1), (43, 1), (41983, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p37 (.cons p43 (.cons p41983 .nil)))))) (by decide +kernel)
private theorem row25354 : Covered 25354 25355 :=
  one (certified_pair (j:=25354) (d:=681) p10286421401 p10286422763 (by decide +kernel))
private theorem p5023 : Nat.Prime 5023 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p80369 : Nat.Prime 80369 :=
  certified_prime (a:=3) (f:=[(2, 4), (5023, 1)]) (.cons p2 (.cons p5023 .nil)) (by decide +kernel)
private theorem p25718081 : Nat.Prime 25718081 :=
  certified_prime (a:=3) (f:=[(2, 6), (5, 1), (80369, 1)]) (.cons p2 (.cons p5 (.cons p80369 .nil))) (by decide +kernel)
private theorem p514361621 : Nat.Prime 514361621 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (25718081, 1)]) (.cons p2 (.cons p5 (.cons p25718081 .nil))) (by decide +kernel)
private theorem p10287232421 : Nat.Prime 10287232421 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (514361621, 1)]) (.cons p2 (.cons p5 (.cons p514361621 .nil))) (by decide +kernel)
private theorem p7253 : Nat.Prime 7253 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (37, 1)]) (.cons p2 (.cons p7 (.cons p37 .nil))) (by decide +kernel)
private theorem p10287234527 : Nat.Prime 10287234527 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (211, 1), (3361, 1), (7253, 1)]) (.cons p2 (.cons p211 (.cons p3361 (.cons p7253 .nil)))) (by decide +kernel)
private theorem row25355 : Covered 25355 25356 :=
  one (certified_pair (j:=25355) (d:=1053) p10287232421 p10287234527 (by decide +kernel))
private theorem p49957 : Nat.Prime 49957 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (23, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p181 .nil)))) (by decide +kernel)
private theorem p10288044667 : Nat.Prime 10288044667 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (17, 1), (673, 1), (49957, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p673 (.cons p49957 .nil))))) (by decide +kernel)
private theorem p2221 : Nat.Prime 2221 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 .nil)))) (by decide +kernel)
private theorem p10288045129 : Nat.Prime 10288045129 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 3), (3, 1), (257, 1), (751, 1), (2221, 1)]) (.cons p2 (.cons p3 (.cons p257 (.cons p751 (.cons p2221 .nil))))) (by decide +kernel)
private theorem row25356 : Covered 25356 25357 :=
  one (certified_pair (j:=25356) (d:=231) p10288044667 p10288045129 (by decide +kernel))
private theorem p4937 : Nat.Prime 4937 :=
  certified_prime (a:=3) (f:=[(2, 3), (617, 1)]) (.cons p2 (.cons p617 .nil)) (by decide +kernel)
private theorem p10288856111 : Nat.Prime 10288856111 :=
  certified_prime_with_fuel (fuel:=34) (a:=14) (f:=[(2, 1), (5, 1), (13, 1), (17, 1), (23, 1), (41, 1), (4937, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p17 (.cons p23 (.cons p41 (.cons p4937 .nil))))))) (by decide +kernel)
private theorem p26861 : Nat.Prime 26861 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (17, 1), (79, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p79 .nil)))) (by decide +kernel)
private theorem p537221 : Nat.Prime 537221 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (26861, 1)]) (.cons p2 (.cons p5 (.cons p26861 .nil))) (by decide +kernel)
private theorem p2572214149 : Nat.Prime 2572214149 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (7, 1), (19, 1), (537221, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p537221 .nil))))) (by decide +kernel)
private theorem p10288856597 : Nat.Prime 10288856597 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (2572214149, 1)]) (.cons p2 (.cons p2572214149 .nil)) (by decide +kernel)
private theorem row25357 : Covered 25357 25358 :=
  one (certified_pair (j:=25357) (d:=243) p10288856111 p10288856597 (by decide +kernel))
private theorem p28051 : Nat.Prime 28051 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 2), (11, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p17 .nil))))) (by decide +kernel)
private theorem p10289667821 : Nat.Prime 10289667821 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (18341, 1), (28051, 1)]) (.cons p2 (.cons p5 (.cons p18341 (.cons p28051 .nil)))) (by decide +kernel)
private theorem p16937 : Nat.Prime 16937 :=
  certified_prime (a:=3) (f:=[(2, 3), (29, 1), (73, 1)]) (.cons p2 (.cons p29 (.cons p73 .nil))) (by decide +kernel)
private theorem p10289667863 : Nat.Prime 10289667863 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (179, 1), (1697, 1), (16937, 1)]) (.cons p2 (.cons p179 (.cons p1697 (.cons p16937 .nil)))) (by decide +kernel)
private theorem row25358 : Covered 25358 25359 :=
  one (certified_pair (j:=25358) (d:=21) p10289667821 p10289667863 (by decide +kernel))
private theorem p2113 : Nat.Prime 2113 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p343015969 : Nat.Prime 343015969 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 1), (19, 1), (89, 1), (2113, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p89 (.cons p2113 .nil))))) (by decide +kernel)
private theorem p10290479071 : Nat.Prime 10290479071 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (343015969, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p343015969 .nil)))) (by decide +kernel)
private theorem p47641109 : Nat.Prime 47641109 :=
  certified_prime (a:=2) (f:=[(2, 2), (79, 1), (107, 1), (1409, 1)]) (.cons p2 (.cons p79 (.cons p107 (.cons p1409 .nil)))) (by decide +kernel)
private theorem p95282219 : Nat.Prime 95282219 :=
  certified_prime (a:=2) (f:=[(2, 1), (47641109, 1)]) (.cons p2 (.cons p47641109 .nil)) (by decide +kernel)
private theorem p10290479653 : Nat.Prime 10290479653 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 2), (3, 3), (95282219, 1)]) (.cons p2 (.cons p3 (.cons p95282219 .nil))) (by decide +kernel)
private theorem row25359 : Covered 25359 25360 :=
  one (certified_pair (j:=25359) (d:=291) p10290479071 p10290479653 (by decide +kernel))
private theorem p89783 : Nat.Prime 89783 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (11, 2), (53, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p53 .nil)))) (by decide +kernel)
private theorem p3232189 : Nat.Prime 3232189 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (89783, 1)]) (.cons p2 (.cons p3 (.cons p89783 .nil))) (by decide +kernel)
private theorem p10291289777 : Nat.Prime 10291289777 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (199, 1), (3232189, 1)]) (.cons p2 (.cons p199 (.cons p3232189 .nil))) (by decide +kernel)
private theorem p10291292051 : Nat.Prime 10291292051 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 2), (13, 1), (19, 1), (397, 1), (2099, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p19 (.cons p397 (.cons p2099 .nil)))))) (by decide +kernel)
private theorem row25360 : Covered 25360 25361 :=
  one (certified_pair (j:=25360) (d:=1137) p10291289777 p10291292051 (by decide +kernel))
private theorem p114377 : Nat.Prime 114377 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (29, 2)]) (.cons p2 (.cons p17 (.cons p29 .nil))) (by decide +kernel)
private theorem p4346327 : Nat.Prime 4346327 :=
  certified_prime (a:=10) (f:=[(2, 1), (19, 1), (114377, 1)]) (.cons p2 (.cons p19 (.cons p114377 .nil))) (by decide +kernel)
private theorem p321628199 : Nat.Prime 321628199 :=
  certified_prime (a:=7) (f:=[(2, 1), (37, 1), (4346327, 1)]) (.cons p2 (.cons p37 (.cons p4346327 .nil))) (by decide +kernel)
private theorem p10292102369 : Nat.Prime 10292102369 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (321628199, 1)]) (.cons p2 (.cons p321628199 .nil)) (by decide +kernel)
private theorem p232853 : Nat.Prime 232853 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 1), (2531, 1)]) (.cons p2 (.cons p23 (.cons p2531 .nil))) (by decide +kernel)
private theorem p395850101 : Nat.Prime 395850101 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (17, 1), (232853, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p232853 .nil)))) (by decide +kernel)
private theorem p10292102627 : Nat.Prime 10292102627 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (13, 1), (395850101, 1)]) (.cons p2 (.cons p13 (.cons p395850101 .nil))) (by decide +kernel)
private theorem row25361 : Covered 25361 25362 :=
  one (certified_pair (j:=25361) (d:=129) p10292102369 p10292102627 (by decide +kernel))
private theorem p159431 : Nat.Prime 159431 :=
  certified_prime (a:=23) (f:=[(2, 1), (5, 1), (107, 1), (149, 1)]) (.cons p2 (.cons p5 (.cons p107 (.cons p149 .nil)))) (by decide +kernel)
private theorem p318863 : Nat.Prime 318863 :=
  certified_prime (a:=5) (f:=[(2, 1), (159431, 1)]) (.cons p2 (.cons p159431 .nil)) (by decide +kernel)
private theorem p637727 : Nat.Prime 637727 :=
  certified_prime (a:=5) (f:=[(2, 1), (318863, 1)]) (.cons p2 (.cons p318863 .nil)) (by decide +kernel)
private theorem p10292913781 : Nat.Prime 10292913781 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (269, 1), (637727, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p269 (.cons p637727 .nil))))) (by decide +kernel)
private theorem p184441 : Nat.Prime 184441 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (29, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p53 .nil))))) (by decide +kernel)
private theorem p10292914447 : Nat.Prime 10292914447 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (71, 1), (131, 1), (184441, 1)]) (.cons p2 (.cons p3 (.cons p71 (.cons p131 (.cons p184441 .nil))))) (by decide +kernel)
private theorem row25362 : Covered 25362 25363 :=
  one (certified_pair (j:=25362) (d:=333) p10292913781 p10292914447 (by decide +kernel))
private theorem p2213 : Nat.Prime 2213 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (79, 1)]) (.cons p2 (.cons p7 (.cons p79 .nil))) (by decide +kernel)
private theorem p49969541 : Nat.Prime 49969541 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (1129, 1), (2213, 1)]) (.cons p2 (.cons p5 (.cons p1129 (.cons p2213 .nil)))) (by decide +kernel)
private theorem p10293725447 : Nat.Prime 10293725447 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (103, 1), (49969541, 1)]) (.cons p2 (.cons p103 (.cons p49969541 .nil))) (by decide +kernel)
private theorem p2347 : Nat.Prime 2347 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p23 .nil)))) (by decide +kernel)
private theorem p91373 : Nat.Prime 91373 :=
  certified_prime (a:=3) (f:=[(2, 2), (53, 1), (431, 1)]) (.cons p2 (.cons p53 (.cons p431 .nil))) (by decide +kernel)
private theorem p1096477 : Nat.Prime 1096477 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (91373, 1)]) (.cons p2 (.cons p3 (.cons p91373 .nil))) (by decide +kernel)
private theorem p10293726077 : Nat.Prime 10293726077 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (2347, 1), (1096477, 1)]) (.cons p2 (.cons p2347 (.cons p1096477 .nil))) (by decide +kernel)
private theorem row25363 : Covered 25363 25364 :=
  one (certified_pair (j:=25363) (d:=315) p10293725447 p10293726077 (by decide +kernel))
private theorem p7529 : Nat.Prime 7529 :=
  certified_prime (a:=3) (f:=[(2, 3), (941, 1)]) (.cons p2 (.cons p941 .nil)) (by decide +kernel)
private theorem p9629 : Nat.Prime 9629 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (83, 1)]) (.cons p2 (.cons p29 (.cons p83 .nil))) (by decide +kernel)
private theorem p10294537223 : Nat.Prime 10294537223 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (71, 1), (7529, 1), (9629, 1)]) (.cons p2 (.cons p71 (.cons p7529 (.cons p9629 .nil)))) (by decide +kernel)
private theorem p27953 : Nat.Prime 27953 :=
  certified_prime (a:=3) (f:=[(2, 4), (1747, 1)]) (.cons p2 (.cons p1747 .nil)) (by decide +kernel)
private theorem p1509463 : Nat.Prime 1509463 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (27953, 1)]) (.cons p2 (.cons p3 (.cons p27953 .nil))) (by decide +kernel)
private theorem p10294537661 : Nat.Prime 10294537661 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (31, 1), (1509463, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p31 (.cons p1509463 .nil))))) (by decide +kernel)
private theorem row25364 : Covered 25364 25365 :=
  one (certified_pair (j:=25364) (d:=219) p10294537223 p10294537661 (by decide +kernel))
private theorem p8461 : Nat.Prime 8461 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (5, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p47 .nil)))) (by decide +kernel)
private theorem p2538301 : Nat.Prime 2538301 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 2), (8461, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p8461 .nil)))) (by decide +kernel)
private theorem p10295348857 : Nat.Prime 10295348857 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 3), (3, 1), (13, 2), (2538301, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p2538301 .nil)))) (by decide +kernel)
private theorem p2237 : Nat.Prime 2237 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (43, 1)]) (.cons p2 (.cons p13 (.cons p43 .nil))) (by decide +kernel)
private theorem p2366747 : Nat.Prime 2366747 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 2), (2237, 1)]) (.cons p2 (.cons p23 (.cons p2237 .nil))) (by decide +kernel)
private theorem p10295349451 : Nat.Prime 10295349451 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (5, 2), (29, 1), (2366747, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p2366747 .nil))))) (by decide +kernel)
private theorem row25365 : Covered 25365 25366 :=
  one (certified_pair (j:=25365) (d:=297) p10295348857 p10295349451 (by decide +kernel))
private theorem p6343 : Nat.Prime 6343 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p151 .nil)))) (by decide +kernel)
private theorem p10296160577 : Nat.Prime 10296160577 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 6), (13, 1), (1951, 1), (6343, 1)]) (.cons p2 (.cons p13 (.cons p1951 (.cons p6343 .nil)))) (by decide +kernel)
private theorem p1334737 : Nat.Prime 1334737 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 2), (13, 1), (23, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p23 (.cons p31 .nil))))) (by decide +kernel)
private theorem p10296161219 : Nat.Prime 10296161219 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (19, 1), (29, 1), (1334737, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p29 (.cons p1334737 .nil))))) (by decide +kernel)
private theorem row25366 : Covered 25366 25367 :=
  one (certified_pair (j:=25366) (d:=321) p10296160577 p10296161219 (by decide +kernel))
private theorem p234022097 : Nat.Prime 234022097 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (11, 1), (41, 2), (113, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p41 (.cons p113 .nil))))) (by decide +kernel)
private theorem p10296972269 : Nat.Prime 10296972269 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (11, 1), (234022097, 1)]) (.cons p2 (.cons p11 (.cons p234022097 .nil))) (by decide +kernel)
private theorem p2141 : Nat.Prime 2141 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (107, 1)]) (.cons p2 (.cons p5 (.cons p107 .nil))) (by decide +kernel)
private theorem p2119591 : Nat.Prime 2119591 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (11, 1), (2141, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p2141 .nil))))) (by decide +kernel)
private theorem p10296973079 : Nat.Prime 10296973079 :=
  certified_prime_with_fuel (fuel:=34) (a:=14) (f:=[(2, 1), (7, 1), (347, 1), (2119591, 1)]) (.cons p2 (.cons p7 (.cons p347 (.cons p2119591 .nil)))) (by decide +kernel)
private theorem row25367 : Covered 25367 25368 :=
  one (certified_pair (j:=25367) (d:=405) p10296972269 p10296973079 (by decide +kernel))
private theorem p8419 : Nat.Prime 8419 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (23, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p61 .nil)))) (by decide +kernel)
private theorem p10193 : Nat.Prime 10193 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 2), (13, 1)]) (.cons p2 (.cons p7 (.cons p13 .nil))) (by decide +kernel)
private theorem p10297784041 : Nat.Prime 10297784041 :=
  certified_prime_with_fuel (fuel:=34) (a:=19) (f:=[(2, 3), (3, 1), (5, 1), (8419, 1), (10193, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p8419 (.cons p10193 .nil))))) (by decide +kernel)
private theorem p2389 : Nat.Prime 2389 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (199, 1)]) (.cons p2 (.cons p3 (.cons p199 .nil))) (by decide +kernel)
private theorem p1032049 : Nat.Prime 1032049 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 3), (2389, 1)]) (.cons p2 (.cons p3 (.cons p2389 .nil))) (by decide +kernel)
private theorem p10297784923 : Nat.Prime 10297784923 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (1663, 1), (1032049, 1)]) (.cons p2 (.cons p3 (.cons p1663 (.cons p1032049 .nil)))) (by decide +kernel)
private theorem row25368 : Covered 25368 25369 :=
  one (certified_pair (j:=25368) (d:=441) p10297784041 p10297784923 (by decide +kernel))
private theorem p1231889 : Nat.Prime 1231889 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (17, 1), (647, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p647 .nil)))) (by decide +kernel)
private theorem p2463779 : Nat.Prime 2463779 :=
  certified_prime (a:=2) (f:=[(2, 1), (1231889, 1)]) (.cons p2 (.cons p1231889 .nil)) (by decide +kernel)
private theorem p5149298111 : Nat.Prime 5149298111 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (5, 1), (11, 1), (19, 1), (2463779, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p19 (.cons p2463779 .nil))))) (by decide +kernel)
private theorem p10298596223 : Nat.Prime 10298596223 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (5149298111, 1)]) (.cons p2 (.cons p5149298111 .nil)) (by decide +kernel)
private theorem p17569 : Nat.Prime 17569 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 2), (61, 1)]) (.cons p2 (.cons p3 (.cons p61 .nil))) (by decide +kernel)
private theorem p10298596421 : Nat.Prime 10298596421 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (53, 1), (79, 1), (17569, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p53 (.cons p79 (.cons p17569 .nil)))))) (by decide +kernel)
private theorem row25369 : Covered 25369 25370 :=
  one (certified_pair (j:=25369) (d:=99) p10298596223 p10298596421 (by decide +kernel))
private theorem p1945487 : Nat.Prime 1945487 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (51197, 1)]) (.cons p2 (.cons p19 (.cons p51197 .nil))) (by decide +kernel)
private theorem p10299408179 : Nat.Prime 10299408179 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (2647, 1), (1945487, 1)]) (.cons p2 (.cons p2647 (.cons p1945487 .nil))) (by decide +kernel)
private theorem p120817 : Nat.Prime 120817 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 2), (839, 1)]) (.cons p2 (.cons p3 (.cons p839 .nil))) (by decide +kernel)
private theorem p17397649 : Nat.Prime 17397649 :=
  certified_prime (a:=21) (f:=[(2, 4), (3, 2), (120817, 1)]) (.cons p2 (.cons p3 (.cons p120817 .nil))) (by decide +kernel)
private theorem p10299408209 : Nat.Prime 10299408209 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (37, 1), (17397649, 1)]) (.cons p2 (.cons p37 (.cons p17397649 .nil))) (by decide +kernel)
private theorem row25370 : Covered 25370 25371 :=
  one (certified_pair (j:=25370) (d:=15) p10299408179 p10299408209 (by decide +kernel))
private theorem p683401 : Nat.Prime 683401 :=
  certified_prime (a:=21) (f:=[(2, 3), (3, 1), (5, 2), (17, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p67 .nil))))) (by decide +kernel)
private theorem p10300219873 : Nat.Prime 10300219873 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 5), (3, 1), (157, 1), (683401, 1)]) (.cons p2 (.cons p3 (.cons p157 (.cons p683401 .nil)))) (by decide +kernel)
private theorem p209789 : Nat.Prime 209789 :=
  certified_prime (a:=2) (f:=[(2, 2), (179, 1), (293, 1)]) (.cons p2 (.cons p179 (.cons p293 .nil))) (by decide +kernel)
private theorem p10300220323 : Nat.Prime 10300220323 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (7, 2), (167, 1), (209789, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p167 (.cons p209789 .nil))))) (by decide +kernel)
private theorem row25371 : Covered 25371 25372 :=
  one (certified_pair (j:=25371) (d:=225) p10300219873 p10300220323 (by decide +kernel))
private theorem p10301031857 : Nat.Prime 10301031857 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (179, 1), (571, 1), (6299, 1)]) (.cons p2 (.cons p179 (.cons p571 (.cons p6299 .nil)))) (by decide +kernel)
private theorem p18397 : Nat.Prime 18397 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (7, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p73 .nil)))) (by decide +kernel)
private theorem p10301032211 : Nat.Prime 10301032211 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (19, 1), (421, 1), (18397, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p19 (.cons p421 (.cons p18397 .nil)))))) (by decide +kernel)
private theorem row25372 : Covered 25372 25373 :=
  one (certified_pair (j:=25372) (d:=177) p10301031857 p10301032211 (by decide +kernel))
private theorem p10301843897 : Nat.Prime 10301843897 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (47, 1), (167, 1), (359, 1), (457, 1)]) (.cons p2 (.cons p47 (.cons p167 (.cons p359 (.cons p457 .nil))))) (by decide +kernel)
private theorem p45583381 : Nat.Prime 45583381 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (157, 1), (1613, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p157 (.cons p1613 .nil))))) (by decide +kernel)
private theorem p10301844107 : Nat.Prime 10301844107 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (113, 1), (45583381, 1)]) (.cons p2 (.cons p113 (.cons p45583381 .nil))) (by decide +kernel)
private theorem row25373 : Covered 25373 25374 :=
  one (certified_pair (j:=25373) (d:=105) p10301843897 p10301844107 (by decide +kernel))
private theorem p2063833 : Nat.Prime 2063833 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (113, 1), (761, 1)]) (.cons p2 (.cons p3 (.cons p113 (.cons p761 .nil)))) (by decide +kernel)
private theorem p1717109057 : Nat.Prime 1717109057 :=
  certified_prime (a:=3) (f:=[(2, 6), (13, 1), (2063833, 1)]) (.cons p2 (.cons p13 (.cons p2063833 .nil))) (by decide +kernel)
private theorem p10302654343 : Nat.Prime 10302654343 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (3, 1), (1717109057, 1)]) (.cons p2 (.cons p3 (.cons p1717109057 .nil))) (by decide +kernel)
private theorem p4231 : Nat.Prime 4231 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p47 .nil)))) (by decide +kernel)
private theorem p3012473 : Nat.Prime 3012473 :=
  certified_prime (a:=3) (f:=[(2, 3), (89, 1), (4231, 1)]) (.cons p2 (.cons p89 (.cons p4231 .nil))) (by decide +kernel)
private theorem p10302657661 : Nat.Prime 10302657661 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (19, 1), (3012473, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p3012473 .nil))))) (by decide +kernel)
private theorem row25374 : Covered 25374 25375 :=
  one (certified_pair (j:=25374) (d:=1659) p10302654343 p10302657661 (by decide +kernel))
private theorem p28789 : Nat.Prime 28789 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (2399, 1)]) (.cons p2 (.cons p3 (.cons p2399 .nil))) (by decide +kernel)
private theorem p5151733973 : Nat.Prime 5151733973 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 2), (7, 2), (11, 1), (83, 1), (28789, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p83 (.cons p28789 .nil))))) (by decide +kernel)
private theorem p10303467947 : Nat.Prime 10303467947 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5151733973, 1)]) (.cons p2 (.cons p5151733973 .nil)) (by decide +kernel)
private theorem p1377469 : Nat.Prime 1377469 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (83, 1), (461, 1)]) (.cons p2 (.cons p3 (.cons p83 (.cons p461 .nil)))) (by decide +kernel)
private theorem p10303468121 : Nat.Prime 10303468121 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 1), (11, 1), (17, 1), (1377469, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p17 (.cons p1377469 .nil))))) (by decide +kernel)
private theorem row25375 : Covered 25375 25376 :=
  one (certified_pair (j:=25375) (d:=87) p10303467947 p10303468121 (by decide +kernel))
private theorem p234188183 : Nat.Prime 234188183 :=
  certified_prime (a:=5) (f:=[(2, 1), (67, 1), (227, 1), (7699, 1)]) (.cons p2 (.cons p67 (.cons p227 (.cons p7699 .nil)))) (by decide +kernel)
private theorem p10304280053 : Nat.Prime 10304280053 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (11, 1), (234188183, 1)]) (.cons p2 (.cons p11 (.cons p234188183 .nil))) (by decide +kernel)
private theorem p10304280143 : Nat.Prime 10304280143 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (13, 1), (17, 1), (67, 1), (349, 1), (997, 1)]) (.cons p2 (.cons p13 (.cons p17 (.cons p67 (.cons p349 (.cons p997 .nil)))))) (by decide +kernel)
private theorem row25376 : Covered 25376 25377 :=
  one (certified_pair (j:=25376) (d:=45) p10304280053 p10304280143 (by decide +kernel))
private theorem p983 : Nat.Prime 983 :=
  certified_prime (a:=5) (f:=[(2, 1), (491, 1)]) (.cons p2 (.cons p491 .nil)) (by decide +kernel)
private theorem p102233 : Nat.Prime 102233 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (983, 1)]) (.cons p2 (.cons p13 (.cons p983 .nil))) (by decide +kernel)
private theorem p2044661 : Nat.Prime 2044661 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (102233, 1)]) (.cons p2 (.cons p5 (.cons p102233 .nil))) (by decide +kernel)
private theorem p286252541 : Nat.Prime 286252541 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (2044661, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p2044661 .nil)))) (by decide +kernel)
private theorem p10305091477 : Nat.Prime 10305091477 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 2), (3, 2), (286252541, 1)]) (.cons p2 (.cons p3 (.cons p286252541 .nil))) (by decide +kernel)
private theorem p28697 : Nat.Prime 28697 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (211, 1)]) (.cons p2 (.cons p17 (.cons p211 .nil))) (by decide +kernel)
private theorem p49071871 : Nat.Prime 49071871 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (19, 1), (28697, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p28697 .nil))))) (by decide +kernel)
private theorem p10305092911 : Nat.Prime 10305092911 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (49071871, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p49071871 .nil))))) (by decide +kernel)
private theorem row25377 : Covered 25377 25378 :=
  one (certified_pair (j:=25377) (d:=717) p10305091477 p10305092911 (by decide +kernel))
private theorem p396259 : Nat.Prime 396259 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (211, 1), (313, 1)]) (.cons p2 (.cons p3 (.cons p211 (.cons p313 .nil)))) (by decide +kernel)
private theorem p10305904073 : Nat.Prime 10305904073 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (3251, 1), (396259, 1)]) (.cons p2 (.cons p3251 (.cons p396259 .nil))) (by decide +kernel)
private theorem p6047 : Nat.Prime 6047 :=
  certified_prime (a:=5) (f:=[(2, 1), (3023, 1)]) (.cons p2 (.cons p3023 .nil)) (by decide +kernel)
private theorem p4172431 : Nat.Prime 4172431 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (23, 1), (6047, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p6047 .nil))))) (by decide +kernel)
private theorem p10305904571 : Nat.Prime 10305904571 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (13, 1), (19, 1), (4172431, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p19 (.cons p4172431 .nil))))) (by decide +kernel)
private theorem row25378 : Covered 25378 25379 :=
  one (certified_pair (j:=25378) (d:=249) p10305904073 p10305904571 (by decide +kernel))
private theorem p1301353 : Nat.Prime 1301353 :=
  certified_prime (a:=15) (f:=[(2, 3), (3, 1), (13, 1), (43, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p43 (.cons p97 .nil))))) (by decide +kernel)
private theorem p46848709 : Nat.Prime 46848709 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (1301353, 1)]) (.cons p2 (.cons p3 (.cons p1301353 .nil))) (by decide +kernel)
private theorem p10306715981 : Nat.Prime 10306715981 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 2), (5, 1), (11, 1), (46848709, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p46848709 .nil)))) (by decide +kernel)
private theorem p584281 : Nat.Prime 584281 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 3), (5, 1), (541, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p541 .nil)))) (by decide +kernel)
private theorem p73619407 : Nat.Prime 73619407 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (584281, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p584281 .nil)))) (by decide +kernel)
private theorem p5153358491 : Nat.Prime 5153358491 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (73619407, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p73619407 .nil)))) (by decide +kernel)
private theorem p10306716983 : Nat.Prime 10306716983 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (5153358491, 1)]) (.cons p2 (.cons p5153358491 .nil)) (by decide +kernel)
private theorem row25379 : Covered 25379 25380 :=
  one (certified_pair (j:=25379) (d:=501) p10306715981 p10306716983 (by decide +kernel))
private theorem p653 : Nat.Prime 653 :=
  certified_prime (a:=2) (f:=[(2, 2), (163, 1)]) (.cons p2 (.cons p163 .nil)) (by decide +kernel)
private theorem p1307 : Nat.Prime 1307 :=
  certified_prime (a:=2) (f:=[(2, 1), (653, 1)]) (.cons p2 (.cons p653 .nil)) (by decide +kernel)
private theorem p2770841 : Nat.Prime 2770841 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (53, 1), (1307, 1)]) (.cons p2 (.cons p5 (.cons p53 (.cons p1307 .nil)))) (by decide +kernel)
private theorem p10307528521 : Nat.Prime 10307528521 :=
  certified_prime_with_fuel (fuel:=34) (a:=14) (f:=[(2, 3), (3, 1), (5, 1), (31, 1), (2770841, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 (.cons p2770841 .nil))))) (by decide +kernel)
private theorem p784081 : Nat.Prime 784081 :=
  certified_prime (a:=17) (f:=[(2, 4), (3, 4), (5, 1), (11, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p10307528827 : Nat.Prime 10307528827 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (313, 1), (784081, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p313 (.cons p784081 .nil))))) (by decide +kernel)
private theorem row25380 : Covered 25380 25381 :=
  one (certified_pair (j:=25380) (d:=153) p10307528521 p10307528827 (by decide +kernel))
private theorem p4999 : Nat.Prime 4999 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 2), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p5368927 : Nat.Prime 5368927 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (179, 1), (4999, 1)]) (.cons p2 (.cons p3 (.cons p179 (.cons p4999 .nil)))) (by decide +kernel)
private theorem p53689271 : Nat.Prime 53689271 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (5368927, 1)]) (.cons p2 (.cons p5 (.cons p5368927 .nil))) (by decide +kernel)
private theorem p2577085009 : Nat.Prime 2577085009 :=
  certified_prime (a:=17) (f:=[(2, 4), (3, 1), (53689271, 1)]) (.cons p2 (.cons p3 (.cons p53689271 .nil))) (by decide +kernel)
private theorem p10308340037 : Nat.Prime 10308340037 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (2577085009, 1)]) (.cons p2 (.cons p2577085009 .nil)) (by decide +kernel)
private theorem p2011 : Nat.Prime 2011 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p67 .nil)))) (by decide +kernel)
private theorem p17923 : Nat.Prime 17923 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (29, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p103 .nil)))) (by decide +kernel)
private theorem p10308341759 : Nat.Prime 10308341759 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (11, 1), (13, 1), (2011, 1), (17923, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p2011 (.cons p17923 .nil))))) (by decide +kernel)
private theorem row25381 : Covered 25381 25382 :=
  one (certified_pair (j:=25381) (d:=861) p10308340037 p10308341759 (by decide +kernel))
private theorem p12272801 : Nat.Prime 12272801 :=
  certified_prime (a:=11) (f:=[(2, 5), (5, 2), (23, 2), (29, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p29 .nil)))) (by decide +kernel)
private theorem p147273613 : Nat.Prime 147273613 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (12272801, 1)]) (.cons p2 (.cons p3 (.cons p12272801 .nil))) (by decide +kernel)
private theorem p10309152911 : Nat.Prime 10309152911 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 1), (5, 1), (7, 1), (147273613, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p147273613 .nil)))) (by decide +kernel)
private theorem p1416871 : Nat.Prime 1416871 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 2), (5, 1), (7, 1), (13, 1), (173, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 (.cons p173 .nil)))))) (by decide +kernel)
private theorem p10309153397 : Nat.Prime 10309153397 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (17, 1), (107, 1), (1416871, 1)]) (.cons p2 (.cons p17 (.cons p107 (.cons p1416871 .nil)))) (by decide +kernel)
private theorem row25382 : Covered 25382 25383 :=
  one (certified_pair (j:=25382) (d:=243) p10309152911 p10309153397 (by decide +kernel))
private theorem p87719 : Nat.Prime 87719 :=
  certified_prime (a:=7) (f:=[(2, 1), (61, 1), (719, 1)]) (.cons p2 (.cons p61 (.cons p719 .nil))) (by decide +kernel)
private theorem p10309964947 : Nat.Prime 10309964947 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (3, 1), (19, 1), (1031, 1), (87719, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p1031 (.cons p87719 .nil))))) (by decide +kernel)
private theorem p8537 : Nat.Prime 8537 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (97, 1)]) (.cons p2 (.cons p11 (.cons p97 .nil))) (by decide +kernel)
private theorem p5805161 : Nat.Prime 5805161 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (17, 1), (8537, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p8537 .nil)))) (by decide +kernel)
private theorem p10309965937 : Nat.Prime 10309965937 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 4), (3, 1), (37, 1), (5805161, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p5805161 .nil)))) (by decide +kernel)
private theorem row25383 : Covered 25383 25384 :=
  one (certified_pair (j:=25383) (d:=495) p10309964947 p10309965937 (by decide +kernel))
private theorem p16921 : Nat.Prime 16921 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 2), (5, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p47 .nil)))) (by decide +kernel)
private theorem p177772027 : Nat.Prime 177772027 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (17, 1), (103, 1), (16921, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p103 (.cons p16921 .nil))))) (by decide +kernel)
private theorem p10310777567 : Nat.Prime 10310777567 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (29, 1), (177772027, 1)]) (.cons p2 (.cons p29 (.cons p177772027 .nil))) (by decide +kernel)
private theorem p4451 : Nat.Prime 4451 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (89, 1)]) (.cons p2 (.cons p5 (.cons p89 .nil))) (by decide +kernel)
private theorem p89021 : Nat.Prime 89021 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (4451, 1)]) (.cons p2 (.cons p5 (.cons p4451 .nil))) (by decide +kernel)
private theorem p1068253 : Nat.Prime 1068253 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (89021, 1)]) (.cons p2 (.cons p3 (.cons p89021 .nil))) (by decide +kernel)
private theorem p10310777957 : Nat.Prime 10310777957 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (19, 1), (127, 1), (1068253, 1)]) (.cons p2 (.cons p19 (.cons p127 (.cons p1068253 .nil)))) (by decide +kernel)
private theorem row25384 : Covered 25384 25385 :=
  one (certified_pair (j:=25384) (d:=195) p10310777567 p10310777957 (by decide +kernel))
private theorem p10311589817 : Nat.Prime 10311589817 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (11, 1), (23, 1), (47, 1), (61, 1), (1777, 1)]) (.cons p2 (.cons p11 (.cons p23 (.cons p47 (.cons p61 (.cons p1777 .nil)))))) (by decide +kernel)
private theorem p9374173 : Nat.Prime 9374173 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (37, 1), (43, 1), (491, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p43 (.cons p491 .nil))))) (by decide +kernel)
private theorem p93741731 : Nat.Prime 93741731 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (9374173, 1)]) (.cons p2 (.cons p5 (.cons p9374173 .nil))) (by decide +kernel)
private theorem p10311590411 : Nat.Prime 10311590411 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (93741731, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p93741731 .nil)))) (by decide +kernel)
private theorem row25385 : Covered 25385 25386 :=
  one (certified_pair (j:=25385) (d:=297) p10311589817 p10311590411 (by decide +kernel))
private theorem p1783 : Nat.Prime 1783 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 4), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p9934877 : Nat.Prime 9934877 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (199, 1), (1783, 1)]) (.cons p2 (.cons p7 (.cons p199 (.cons p1783 .nil)))) (by decide +kernel)
private theorem p10312402327 : Nat.Prime 10312402327 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (173, 1), (9934877, 1)]) (.cons p2 (.cons p3 (.cons p173 (.cons p9934877 .nil)))) (by decide +kernel)
private theorem p417371 : Nat.Prime 417371 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (41737, 1)]) (.cons p2 (.cons p5 (.cons p41737 .nil))) (by decide +kernel)
private theorem p10312402669 : Nat.Prime 10312402669 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (29, 1), (71, 1), (417371, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p71 (.cons p417371 .nil))))) (by decide +kernel)
private theorem row25386 : Covered 25386 25387 :=
  one (certified_pair (j:=25386) (d:=171) p10312402327 p10312402669 (by decide +kernel))
private theorem p50789 : Nat.Prime 50789 :=
  certified_prime (a:=2) (f:=[(2, 2), (12697, 1)]) (.cons p2 (.cons p12697 .nil)) (by decide +kernel)
private theorem p10313214341 : Nat.Prime 10313214341 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (13, 1), (71, 1), (50789, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p13 (.cons p71 (.cons p50789 .nil)))))) (by decide +kernel)
private theorem p92082281 : Nat.Prime 92082281 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (1237, 1), (1861, 1)]) (.cons p2 (.cons p5 (.cons p1237 (.cons p1861 .nil)))) (by decide +kernel)
private theorem p736658249 : Nat.Prime 736658249 :=
  certified_prime (a:=3) (f:=[(2, 3), (92082281, 1)]) (.cons p2 (.cons p92082281 .nil)) (by decide +kernel)
private theorem p10313215487 : Nat.Prime 10313215487 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 1), (736658249, 1)]) (.cons p2 (.cons p7 (.cons p736658249 .nil))) (by decide +kernel)
private theorem row25387 : Covered 25387 25388 :=
  one (certified_pair (j:=25387) (d:=573) p10313214341 p10313215487 (by decide +kernel))
private theorem p5157013541 : Nat.Prime 5157013541 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (23, 1), (101, 2), (157, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p23 (.cons p101 (.cons p157 .nil)))))) (by decide +kernel)
private theorem p10314027083 : Nat.Prime 10314027083 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5157013541, 1)]) (.cons p2 (.cons p5157013541 .nil)) (by decide +kernel)
private theorem p276961 : Nat.Prime 276961 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (5, 1), (577, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p577 .nil)))) (by decide +kernel)
private theorem p10314027641 : Nat.Prime 10314027641 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 1), (7, 2), (19, 1), (276961, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p19 (.cons p276961 .nil))))) (by decide +kernel)
private theorem row25388 : Covered 25388 25389 :=
  one (certified_pair (j:=25388) (d:=279) p10314027083 p10314027641 (by decide +kernel))
private theorem p6551 : Nat.Prime 6551 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 2), (131, 1)]) (.cons p2 (.cons p5 (.cons p131 .nil))) (by decide +kernel)
private theorem p13103 : Nat.Prime 13103 :=
  certified_prime (a:=5) (f:=[(2, 1), (6551, 1)]) (.cons p2 (.cons p6551 .nil)) (by decide +kernel)
private theorem p10314838837 : Nat.Prime 10314838837 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 3), (37, 1), (197, 1), (13103, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p197 (.cons p13103 .nil))))) (by decide +kernel)
private theorem p4524053 : Nat.Prime 4524053 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (19, 2), (241, 1)]) (.cons p2 (.cons p13 (.cons p19 (.cons p241 .nil)))) (by decide +kernel)
private theorem p1719140141 : Nat.Prime 1719140141 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (19, 1), (4524053, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p4524053 .nil)))) (by decide +kernel)
private theorem p10314840847 : Nat.Prime 10314840847 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (1719140141, 1)]) (.cons p2 (.cons p3 (.cons p1719140141 .nil))) (by decide +kernel)
private theorem row25389 : Covered 25389 25390 :=
  one (certified_pair (j:=25389) (d:=1005) p10314838837 p10314840847 (by decide +kernel))
private theorem p18043 : Nat.Prime 18043 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (31, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p97 .nil)))) (by decide +kernel)
private theorem p10315652219 : Nat.Prime 10315652219 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (179, 1), (1597, 1), (18043, 1)]) (.cons p2 (.cons p179 (.cons p1597 (.cons p18043 .nil)))) (by decide +kernel)
private theorem p1289456561 : Nat.Prime 1289456561 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (7, 2), (41, 1), (71, 1), (113, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p41 (.cons p71 (.cons p113 .nil)))))) (by decide +kernel)
private theorem p10315652489 : Nat.Prime 10315652489 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (1289456561, 1)]) (.cons p2 (.cons p1289456561 .nil)) (by decide +kernel)
private theorem row25390 : Covered 25390 25391 :=
  one (certified_pair (j:=25390) (d:=135) p10315652219 p10315652489 (by decide +kernel))
private theorem p10316464577 : Nat.Prime 10316464577 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 6), (11, 1), (109, 1), (233, 1), (577, 1)]) (.cons p2 (.cons p11 (.cons p109 (.cons p233 (.cons p577 .nil))))) (by decide +kernel)
private theorem p159737 : Nat.Prime 159737 :=
  certified_prime (a:=3) (f:=[(2, 3), (41, 1), (487, 1)]) (.cons p2 (.cons p41 (.cons p487 .nil))) (by decide +kernel)
private theorem p958423 : Nat.Prime 958423 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (159737, 1)]) (.cons p2 (.cons p3 (.cons p159737 .nil))) (by decide +kernel)
private theorem p224270983 : Nat.Prime 224270983 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (13, 1), (958423, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p958423 .nil)))) (by decide +kernel)
private theorem p10316465219 : Nat.Prime 10316465219 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (23, 1), (224270983, 1)]) (.cons p2 (.cons p23 (.cons p224270983 .nil))) (by decide +kernel)
private theorem row25391 : Covered 25391 25392 :=
  one (certified_pair (j:=25391) (d:=321) p10316464577 p10316465219 (by decide +kernel))
private theorem p40941577 : Nat.Prime 40941577 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 2), (13, 1), (17, 1), (31, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 (.cons p31 (.cons p83 .nil)))))) (by decide +kernel)
private theorem p245649463 : Nat.Prime 245649463 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (40941577, 1)]) (.cons p2 (.cons p3 (.cons p40941577 .nil))) (by decide +kernel)
private theorem p10317277447 : Nat.Prime 10317277447 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (245649463, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p245649463 .nil)))) (by decide +kernel)
private theorem p1375637 : Nat.Prime 1375637 :=
  certified_prime (a:=2) (f:=[(2, 2), (331, 1), (1039, 1)]) (.cons p2 (.cons p331 (.cons p1039 .nil))) (by decide +kernel)
private theorem p10317277501 : Nat.Prime 10317277501 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (5, 4), (1375637, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1375637 .nil)))) (by decide +kernel)
private theorem row25392 : Covered 25392 25393 :=
  one (certified_pair (j:=25392) (d:=27) p10317277447 p10317277501 (by decide +kernel))
private theorem p198424801 : Nat.Prime 198424801 :=
  certified_prime (a:=29) (f:=[(2, 5), (3, 2), (5, 2), (7, 1), (31, 1), (127, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p31 (.cons p127 .nil)))))) (by decide +kernel)
private theorem p10318089653 : Nat.Prime 10318089653 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (13, 1), (198424801, 1)]) (.cons p2 (.cons p13 (.cons p198424801 .nil))) (by decide +kernel)
private theorem p14783 : Nat.Prime 14783 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (389, 1)]) (.cons p2 (.cons p19 (.cons p389 .nil))) (by decide +kernel)
private theorem p10318090511 : Nat.Prime 10318090511 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (13, 2), (59, 1), (14783, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p59 (.cons p14783 .nil)))))) (by decide +kernel)
private theorem row25393 : Covered 25393 25394 :=
  one (certified_pair (j:=25393) (d:=429) p10318089653 p10318090511 (by decide +kernel))
private theorem p135775027 : Nat.Prime 135775027 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (19, 1), (23, 1), (41, 1), (421, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p23 (.cons p41 (.cons p421 .nil)))))) (by decide +kernel)
private theorem p10318902053 : Nat.Prime 10318902053 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (19, 1), (135775027, 1)]) (.cons p2 (.cons p19 (.cons p135775027 .nil))) (by decide +kernel)
private theorem p1493329 : Nat.Prime 1493329 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (53, 1), (587, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p587 .nil)))) (by decide +kernel)
private theorem p10318903391 : Nat.Prime 10318903391 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (5, 1), (691, 1), (1493329, 1)]) (.cons p2 (.cons p5 (.cons p691 (.cons p1493329 .nil)))) (by decide +kernel)
private theorem row25394 : Covered 25394 25395 :=
  one (certified_pair (j:=25394) (d:=669) p10318902053 p10318903391 (by decide +kernel))
private theorem p10319714707 : Nat.Prime 10319714707 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (47, 1), (1093, 1), (4783, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p47 (.cons p1093 (.cons p4783 .nil)))))) (by decide +kernel)
private theorem p1693 : Nat.Prime 1693 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p14332939 : Nat.Prime 14332939 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (83, 1), (1693, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p83 (.cons p1693 .nil))))) (by decide +kernel)
private theorem p10319716081 : Nat.Prime 10319716081 :=
  certified_prime_with_fuel (fuel:=34) (a:=14) (f:=[(2, 4), (3, 2), (5, 1), (14332939, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p14332939 .nil)))) (by decide +kernel)
private theorem row25395 : Covered 25395 25396 :=
  one (certified_pair (j:=25395) (d:=687) p10319714707 p10319716081 (by decide +kernel))
private theorem p32497 : Nat.Prime 32497 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (677, 1)]) (.cons p2 (.cons p3 (.cons p677 .nil))) (by decide +kernel)
private theorem p10320527249 : Nat.Prime 10320527249 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (23, 1), (863, 1), (32497, 1)]) (.cons p2 (.cons p23 (.cons p863 (.cons p32497 .nil)))) (by decide +kernel)
private theorem p10320528947 : Nat.Prime 10320528947 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (13, 1), (17, 1), (19, 1), (419, 2)]) (.cons p2 (.cons p7 (.cons p13 (.cons p17 (.cons p19 (.cons p419 .nil)))))) (by decide +kernel)
private theorem row25396 : Covered 25396 25397 :=
  one (certified_pair (j:=25396) (d:=849) p10320527249 p10320528947 (by decide +kernel))
private theorem p877 : Nat.Prime 877 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p73 .nil))) (by decide +kernel)
private theorem p31573 : Nat.Prime 31573 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (877, 1)]) (.cons p2 (.cons p3 (.cons p877 .nil))) (by decide +kernel)
private theorem p20080429 : Nat.Prime 20080429 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (53, 1), (31573, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p31573 .nil)))) (by decide +kernel)
private theorem p10321340507 : Nat.Prime 10321340507 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (257, 1), (20080429, 1)]) (.cons p2 (.cons p257 (.cons p20080429 .nil))) (by decide +kernel)
private theorem p19848733 : Nat.Prime 19848733 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (977, 1), (1693, 1)]) (.cons p2 (.cons p3 (.cons p977 (.cons p1693 .nil)))) (by decide +kernel)
private theorem p10321341161 : Nat.Prime 10321341161 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 3), (5, 1), (13, 1), (19848733, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p19848733 .nil)))) (by decide +kernel)
private theorem row25397 : Covered 25397 25398 :=
  one (certified_pair (j:=25397) (d:=327) p10321340507 p10321341161 (by decide +kernel))
private theorem p10322153227 : Nat.Prime 10322153227 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (3, 2), (7, 1), (11, 1), (2729, 2)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p2729 .nil))))) (by decide +kernel)
private theorem p109049 : Nat.Prime 109049 :=
  certified_prime (a:=3) (f:=[(2, 3), (43, 1), (317, 1)]) (.cons p2 (.cons p43 (.cons p317 .nil))) (by decide +kernel)
private theorem p872393 : Nat.Prime 872393 :=
  certified_prime (a:=3) (f:=[(2, 3), (109049, 1)]) (.cons p2 (.cons p109049 .nil)) (by decide +kernel)
private theorem p10322153977 : Nat.Prime 10322153977 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 3), (3, 1), (17, 1), (29, 1), (872393, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p29 (.cons p872393 .nil))))) (by decide +kernel)
private theorem row25398 : Covered 25398 25399 :=
  one (certified_pair (j:=25398) (d:=375) p10322153227 p10322153977 (by decide +kernel))
private theorem p2539 : Nat.Prime 2539 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p25391 : Nat.Prime 25391 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (2539, 1)]) (.cons p2 (.cons p5 (.cons p2539 .nil))) (by decide +kernel)
private theorem p16758061 : Nat.Prime 16758061 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (11, 1), (25391, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p25391 .nil))))) (by decide +kernel)
private theorem p10322965577 : Nat.Prime 10322965577 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (7, 1), (11, 1), (16758061, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p16758061 .nil)))) (by decide +kernel)
private theorem p1569317 : Nat.Prime 1569317 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (41, 1), (1367, 1)]) (.cons p2 (.cons p7 (.cons p41 (.cons p1367 .nil)))) (by decide +kernel)
private theorem p10322967227 : Nat.Prime 10322967227 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (11, 1), (13, 1), (23, 1), (1569317, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p23 (.cons p1569317 .nil))))) (by decide +kernel)
private theorem row25399 : Covered 25399 25400 :=
  one (certified_pair (j:=25399) (d:=825) p10322965577 p10322967227 (by decide +kernel))
private theorem p211319 : Nat.Prime 211319 :=
  certified_prime (a:=11) (f:=[(2, 1), (19, 1), (67, 1), (83, 1)]) (.cons p2 (.cons p19 (.cons p67 (.cons p83 .nil)))) (by decide +kernel)
private theorem p10323778427 : Nat.Prime 10323778427 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (13, 1), (1879, 1), (211319, 1)]) (.cons p2 (.cons p13 (.cons p1879 (.cons p211319 .nil)))) (by decide +kernel)
private theorem p466717 : Nat.Prime 466717 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (19, 1), (23, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p23 (.cons p89 .nil))))) (by decide +kernel)
private theorem p10323780041 : Nat.Prime 10323780041 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 1), (7, 1), (79, 1), (466717, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p79 (.cons p466717 .nil))))) (by decide +kernel)
private theorem row25400 : Covered 25400 25401 :=
  one (certified_pair (j:=25400) (d:=807) p10323778427 p10323780041 (by decide +kernel))
private theorem p7681 : Nat.Prime 7681 :=
  certified_prime (a:=17) (f:=[(2, 9), (3, 1), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p276517 : Nat.Prime 276517 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (7681, 1)]) (.cons p2 (.cons p3 (.cons p7681 .nil))) (by decide +kernel)
private theorem p10324591747 : Nat.Prime 10324591747 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (3, 1), (7, 2), (127, 1), (276517, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p127 (.cons p276517 .nil))))) (by decide +kernel)
private theorem p1311559 : Nat.Prime 1311559 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (79, 1), (2767, 1)]) (.cons p2 (.cons p3 (.cons p79 (.cons p2767 .nil)))) (by decide +kernel)
private theorem p10324592449 : Nat.Prime 10324592449 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 6), (3, 1), (41, 1), (1311559, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p1311559 .nil)))) (by decide +kernel)
private theorem row25401 : Covered 25401 25402 :=
  one (certified_pair (j:=25401) (d:=351) p10324591747 p10324592449 (by decide +kernel))
private theorem p10325404871 : Nat.Prime 10325404871 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (5, 1), (11, 1), (157, 1), (347, 1), (1723, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p157 (.cons p347 (.cons p1723 .nil)))))) (by decide +kernel)
private theorem p54521 : Nat.Prime 54521 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (29, 1), (47, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p47 .nil)))) (by decide +kernel)
private theorem p198565483 : Nat.Prime 198565483 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (607, 1), (54521, 1)]) (.cons p2 (.cons p3 (.cons p607 (.cons p54521 .nil)))) (by decide +kernel)
private theorem p10325405117 : Nat.Prime 10325405117 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (13, 1), (198565483, 1)]) (.cons p2 (.cons p13 (.cons p198565483 .nil))) (by decide +kernel)
private theorem row25402 : Covered 25402 25403 :=
  one (certified_pair (j:=25402) (d:=123) p10325404871 p10325405117 (by decide +kernel))
private theorem p727 : Nat.Prime 727 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (11, 2)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p4363 : Nat.Prime 4363 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (727, 1)]) (.cons p2 (.cons p3 (.cons p727 .nil))) (by decide +kernel)
private theorem p33811 : Nat.Prime 33811 :=
  certified_prime (a:=15) (f:=[(2, 1), (3, 1), (5, 1), (7, 2), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p23 .nil))))) (by decide +kernel)
private theorem p10326217511 : Nat.Prime 10326217511 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (4363, 1), (33811, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p4363 (.cons p33811 .nil))))) (by decide +kernel)
private theorem p83689 : Nat.Prime 83689 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (11, 1), (317, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p317 .nil)))) (by decide +kernel)
private theorem p10326218333 : Nat.Prime 10326218333 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (109, 1), (283, 1), (83689, 1)]) (.cons p2 (.cons p109 (.cons p283 (.cons p83689 .nil)))) (by decide +kernel)
private theorem row25403 : Covered 25403 25404 :=
  one (certified_pair (j:=25403) (d:=411) p10326217511 p10326218333 (by decide +kernel))
private theorem p8467 : Nat.Prime 8467 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (17, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p83 .nil)))) (by decide +kernel)
private theorem p71715491 : Nat.Prime 71715491 :=
  certified_prime (a:=10) (f:=[(2, 1), (5, 1), (7, 1), (11, 2), (8467, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p8467 .nil))))) (by decide +kernel)
private theorem p573723929 : Nat.Prime 573723929 :=
  certified_prime (a:=3) (f:=[(2, 3), (71715491, 1)]) (.cons p2 (.cons p71715491 .nil)) (by decide +kernel)
private theorem p10327030723 : Nat.Prime 10327030723 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (573723929, 1)]) (.cons p2 (.cons p3 (.cons p573723929 .nil))) (by decide +kernel)
private theorem p10327031041 : Nat.Prime 10327031041 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 8), (3, 1), (5, 1), (751, 1), (3581, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p751 (.cons p3581 .nil))))) (by decide +kernel)
private theorem row25404 : Covered 25404 25405 :=
  one (certified_pair (j:=25404) (d:=159) p10327030723 p10327031041 (by decide +kernel))
private theorem p3739 : Nat.Prime 3739 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (7, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p89 .nil)))) (by decide +kernel)
private theorem p10327843367 : Nat.Prime 10327843367 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (17, 1), (137, 1), (593, 1), (3739, 1)]) (.cons p2 (.cons p17 (.cons p137 (.cons p593 (.cons p3739 .nil))))) (by decide +kernel)
private theorem p888799 : Nat.Prime 888799 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (41, 1), (3613, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p3613 .nil)))) (by decide +kernel)
private theorem p10327844381 : Nat.Prime 10327844381 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (83, 1), (888799, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p83 (.cons p888799 .nil))))) (by decide +kernel)
private theorem row25405 : Covered 25405 25406 :=
  one (certified_pair (j:=25405) (d:=507) p10327843367 p10327844381 (by decide +kernel))
private theorem p160313 : Nat.Prime 160313 :=
  certified_prime (a:=3) (f:=[(2, 3), (29, 1), (691, 1)]) (.cons p2 (.cons p29 (.cons p691 .nil))) (by decide +kernel)
private theorem p961879 : Nat.Prime 961879 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (160313, 1)]) (.cons p2 (.cons p3 (.cons p160313 .nil))) (by decide +kernel)
private theorem p10328656703 : Nat.Prime 10328656703 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 1), (13, 1), (59, 1), (961879, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p59 (.cons p961879 .nil))))) (by decide +kernel)
private theorem p1103489 : Nat.Prime 1103489 :=
  certified_prime (a:=3) (f:=[(2, 7), (37, 1), (233, 1)]) (.cons p2 (.cons p37 (.cons p233 .nil))) (by decide +kernel)
private theorem p198628021 : Nat.Prime 198628021 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (5, 1), (1103489, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1103489 .nil)))) (by decide +kernel)
private theorem p10328657093 : Nat.Prime 10328657093 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (13, 1), (198628021, 1)]) (.cons p2 (.cons p13 (.cons p198628021 .nil))) (by decide +kernel)
private theorem row25406 : Covered 25406 25407 :=
  one (certified_pair (j:=25406) (d:=195) p10328656703 p10328657093 (by decide +kernel))
private theorem p5647 : Nat.Prime 5647 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (941, 1)]) (.cons p2 (.cons p3 (.cons p941 .nil))) (by decide +kernel)
private theorem p1721578303 : Nat.Prime 1721578303 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (5647, 1), (16937, 1)]) (.cons p2 (.cons p3 (.cons p5647 (.cons p16937 .nil)))) (by decide +kernel)
private theorem p10329469819 : Nat.Prime 10329469819 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (1721578303, 1)]) (.cons p2 (.cons p3 (.cons p1721578303 .nil))) (by decide +kernel)
private theorem p63649 : Nat.Prime 63649 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 2), (13, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 .nil)))) (by decide +kernel)
private theorem p8783563 : Nat.Prime 8783563 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 1), (63649, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p63649 .nil)))) (by decide +kernel)
private theorem p10329470089 : Nat.Prime 10329470089 :=
  certified_prime_with_fuel (fuel:=34) (a:=17) (f:=[(2, 3), (3, 1), (7, 2), (8783563, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p8783563 .nil)))) (by decide +kernel)
private theorem row25407 : Covered 25407 25408 :=
  one (certified_pair (j:=25407) (d:=135) p10329469819 p10329470089 (by decide +kernel))
private theorem p3217 : Nat.Prime 3217 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p67 .nil))) (by decide +kernel)
private theorem p1466953 : Nat.Prime 1466953 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (19, 1), (3217, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p3217 .nil)))) (by decide +kernel)
private theorem p10330283027 : Nat.Prime 10330283027 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (7, 1), (503, 1), (1466953, 1)]) (.cons p2 (.cons p7 (.cons p503 (.cons p1466953 .nil)))) (by decide +kernel)
private theorem p25409 : Nat.Prime 25409 :=
  certified_prime (a:=3) (f:=[(2, 6), (397, 1)]) (.cons p2 (.cons p397 .nil)) (by decide +kernel)
private theorem p645642691 : Nat.Prime 645642691 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (11, 2), (25409, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p25409 .nil)))))) (by decide +kernel)
private theorem p10330283057 : Nat.Prime 10330283057 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (645642691, 1)]) (.cons p2 (.cons p645642691 .nil)) (by decide +kernel)
private theorem row25408 : Covered 25408 25409 :=
  one (certified_pair (j:=25408) (d:=15) p10330283027 p10330283057 (by decide +kernel))
private theorem p704521 : Nat.Prime 704521 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 2), (5, 1), (19, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p103 .nil))))) (by decide +kernel)
private theorem p198674923 : Nat.Prime 198674923 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (47, 1), (704521, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p704521 .nil)))) (by decide +kernel)
private theorem p10331095997 : Nat.Prime 10331095997 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (13, 1), (198674923, 1)]) (.cons p2 (.cons p13 (.cons p198674923 .nil))) (by decide +kernel)
private theorem p417553 : Nat.Prime 417553 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (8699, 1)]) (.cons p2 (.cons p3 (.cons p8699 .nil))) (by decide +kernel)
private theorem p10331096327 : Nat.Prime 10331096327 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (89, 1), (139, 1), (417553, 1)]) (.cons p2 (.cons p89 (.cons p139 (.cons p417553 .nil)))) (by decide +kernel)
private theorem row25409 : Covered 25409 25410 :=
  one (certified_pair (j:=25409) (d:=165) p10331095997 p10331096327 (by decide +kernel))
private theorem p10331908441 : Nat.Prime 10331908441 :=
  certified_prime_with_fuel (fuel:=34) (a:=23) (f:=[(2, 3), (3, 1), (5, 1), (7, 1), (17, 1), (97, 1), (7459, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p17 (.cons p97 (.cons p7459 .nil))))))) (by decide +kernel)
private theorem p3793 : Nat.Prime 3793 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p79 .nil))) (by decide +kernel)
private theorem p15173 : Nat.Prime 15173 :=
  certified_prime (a:=2) (f:=[(2, 2), (3793, 1)]) (.cons p2 (.cons p3793 .nil)) (by decide +kernel)
private theorem p1365571 : Nat.Prime 1365571 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (15173, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p15173 .nil)))) (by decide +kernel)
private theorem p10331910187 : Nat.Prime 10331910187 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (97, 1), (1365571, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p97 (.cons p1365571 .nil))))) (by decide +kernel)
private theorem row25410 : Covered 25410 25411 :=
  one (certified_pair (j:=25410) (d:=873) p10331908441 p10331910187 (by decide +kernel))
private theorem p5075011 : Nat.Prime 5075011 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (17, 1), (31, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p31 (.cons p107 .nil)))))) (by decide +kernel)
private theorem p5166361199 : Nat.Prime 5166361199 :=
  certified_prime_with_fuel (fuel:=33) (a:=19) (f:=[(2, 1), (509, 1), (5075011, 1)]) (.cons p2 (.cons p509 (.cons p5075011 .nil))) (by decide +kernel)
private theorem p10332722399 : Nat.Prime 10332722399 :=
  certified_prime_with_fuel (fuel:=34) (a:=29) (f:=[(2, 1), (5166361199, 1)]) (.cons p2 (.cons p5166361199 .nil)) (by decide +kernel)
private theorem p5099 : Nat.Prime 5099 :=
  certified_prime (a:=2) (f:=[(2, 1), (2549, 1)]) (.cons p2 (.cons p2549 .nil)) (by decide +kernel)
private theorem p377327 : Nat.Prime 377327 :=
  certified_prime (a:=5) (f:=[(2, 1), (37, 1), (5099, 1)]) (.cons p2 (.cons p37 (.cons p5099 .nil))) (by decide +kernel)
private theorem p369025807 : Nat.Prime 369025807 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (163, 1), (377327, 1)]) (.cons p2 (.cons p3 (.cons p163 (.cons p377327 .nil)))) (by decide +kernel)
private theorem p10332722597 : Nat.Prime 10332722597 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (369025807, 1)]) (.cons p2 (.cons p7 (.cons p369025807 .nil))) (by decide +kernel)
private theorem row25411 : Covered 25411 25412 :=
  one (certified_pair (j:=25411) (d:=99) p10332722399 p10332722597 (by decide +kernel))
private theorem p782251 : Nat.Prime 782251 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 3), (7, 1), (149, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p149 .nil))))) (by decide +kernel)
private theorem p10333535711 : Nat.Prime 10333535711 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (1321, 1), (782251, 1)]) (.cons p2 (.cons p5 (.cons p1321 (.cons p782251 .nil)))) (by decide +kernel)
private theorem p10333535717 : Nat.Prime 10333535717 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 2), (53, 2), (137, 2)]) (.cons p2 (.cons p7 (.cons p53 (.cons p137 .nil)))) (by decide +kernel)
private theorem row25412 : Covered 25412 25413 :=
  one (certified_pair (j:=25412) (d:=3) p10333535711 p10333535717 (by decide +kernel))
private theorem p1163 : Nat.Prime 1163 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (83, 1)]) (.cons p2 (.cons p7 (.cons p83 .nil))) (by decide +kernel)
private theorem p21157 : Nat.Prime 21157 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (41, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p43 .nil)))) (by decide +kernel)
private theorem p10334348221 : Nat.Prime 10334348221 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (1163, 1), (21157, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p1163 (.cons p21157 .nil)))))) (by decide +kernel)
private theorem p14737 : Nat.Prime 14737 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 1), (307, 1)]) (.cons p2 (.cons p3 (.cons p307 .nil))) (by decide +kernel)
private theorem p88423 : Nat.Prime 88423 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (14737, 1)]) (.cons p2 (.cons p3 (.cons p14737 .nil))) (by decide +kernel)
private theorem p10334349703 : Nat.Prime 10334349703 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (3, 2), (43, 1), (151, 1), (88423, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p151 (.cons p88423 .nil))))) (by decide +kernel)
private theorem row25413 : Covered 25413 25414 :=
  one (certified_pair (j:=25413) (d:=741) p10334348221 p10334349703 (by decide +kernel))
private theorem p13487 : Nat.Prime 13487 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (613, 1)]) (.cons p2 (.cons p11 (.cons p613 .nil))) (by decide +kernel)
private theorem p80923 : Nat.Prime 80923 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13487, 1)]) (.cons p2 (.cons p3 (.cons p13487 .nil))) (by decide +kernel)
private theorem p178192447 : Nat.Prime 178192447 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (367, 1), (80923, 1)]) (.cons p2 (.cons p3 (.cons p367 (.cons p80923 .nil)))) (by decide +kernel)
private theorem p10335161927 : Nat.Prime 10335161927 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (29, 1), (178192447, 1)]) (.cons p2 (.cons p29 (.cons p178192447 .nil))) (by decide +kernel)
private theorem p4409 : Nat.Prime 4409 :=
  certified_prime (a:=3) (f:=[(2, 3), (19, 1), (29, 1)]) (.cons p2 (.cons p19 (.cons p29 .nil))) (by decide +kernel)
private theorem p8819 : Nat.Prime 8819 :=
  certified_prime (a:=2) (f:=[(2, 1), (4409, 1)]) (.cons p2 (.cons p4409 .nil)) (by decide +kernel)
private theorem p135988981 : Nat.Prime 135988981 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (257, 1), (8819, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p257 (.cons p8819 .nil))))) (by decide +kernel)
private theorem p10335162557 : Nat.Prime 10335162557 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (19, 1), (135988981, 1)]) (.cons p2 (.cons p19 (.cons p135988981 .nil))) (by decide +kernel)
private theorem row25414 : Covered 25414 25415 :=
  one (certified_pair (j:=25414) (d:=315) p10335161927 p10335162557 (by decide +kernel))
private theorem p10601 : Nat.Prime 10601 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (53, 1)]) (.cons p2 (.cons p5 (.cons p53 .nil))) (by decide +kernel)
private theorem p79507501 : Nat.Prime 79507501 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (5, 4), (10601, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p10601 .nil)))) (by decide +kernel)
private theorem p10335975131 : Nat.Prime 10335975131 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (13, 1), (79507501, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p79507501 .nil)))) (by decide +kernel)
private theorem p13327 : Nat.Prime 13327 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (2221, 1)]) (.cons p2 (.cons p3 (.cons p2221 .nil))) (by decide +kernel)
private theorem p53309 : Nat.Prime 53309 :=
  certified_prime (a:=2) (f:=[(2, 2), (13327, 1)]) (.cons p2 (.cons p13327 .nil)) (by decide +kernel)
private theorem p17698589 : Nat.Prime 17698589 :=
  certified_prime (a:=2) (f:=[(2, 2), (83, 1), (53309, 1)]) (.cons p2 (.cons p83 (.cons p53309 .nil))) (by decide +kernel)
private theorem p10335975977 : Nat.Prime 10335975977 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (73, 1), (17698589, 1)]) (.cons p2 (.cons p73 (.cons p17698589 .nil))) (by decide +kernel)
private theorem row25415 : Covered 25415 25416 :=
  one (certified_pair (j:=25415) (d:=423) p10335975131 p10335975977 (by decide +kernel))
private theorem p18329 : Nat.Prime 18329 :=
  certified_prime (a:=3) (f:=[(2, 3), (29, 1), (79, 1)]) (.cons p2 (.cons p29 (.cons p79 .nil))) (by decide +kernel)
private theorem p10336786183 : Nat.Prime 10336786183 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (3, 2), (17, 1), (19, 1), (97, 1), (18329, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p19 (.cons p97 (.cons p18329 .nil)))))) (by decide +kernel)
private theorem p10139 : Nat.Prime 10139 :=
  certified_prime (a:=2) (f:=[(2, 1), (37, 1), (137, 1)]) (.cons p2 (.cons p37 (.cons p137 .nil))) (by decide +kernel)
private theorem p10336791613 : Nat.Prime 10336791613 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (53, 1), (229, 1), (10139, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p53 (.cons p229 (.cons p10139 .nil)))))) (by decide +kernel)
private theorem row25416 : Covered 25416 25417 :=
  one (certified_pair (j:=25416) (d:=2715) p10336786183 p10336791613 (by decide +kernel))
private theorem p93529 : Nat.Prime 93529 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 3), (433, 1)]) (.cons p2 (.cons p3 (.cons p433 .nil))) (by decide +kernel)
private theorem p374117 : Nat.Prime 374117 :=
  certified_prime (a:=2) (f:=[(2, 2), (93529, 1)]) (.cons p2 (.cons p93529 .nil)) (by decide +kernel)
private theorem p16461149 : Nat.Prime 16461149 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (374117, 1)]) (.cons p2 (.cons p11 (.cons p374117 .nil))) (by decide +kernel)
private theorem p32922299 : Nat.Prime 32922299 :=
  certified_prime (a:=2) (f:=[(2, 1), (16461149, 1)]) (.cons p2 (.cons p16461149 .nil)) (by decide +kernel)
private theorem p10337601887 : Nat.Prime 10337601887 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (157, 1), (32922299, 1)]) (.cons p2 (.cons p157 (.cons p32922299 .nil))) (by decide +kernel)
private theorem p6712729 : Nat.Prime 6712729 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 1), (11, 1), (47, 1), (541, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p47 (.cons p541 .nil))))) (by decide +kernel)
private theorem p10337602661 : Nat.Prime 10337602661 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (11, 1), (6712729, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p6712729 .nil))))) (by decide +kernel)
private theorem row25417 : Covered 25417 25418 :=
  one (certified_pair (j:=25417) (d:=387) p10337601887 p10337602661 (by decide +kernel))
private theorem p192121 : Nat.Prime 192121 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (1601, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1601 .nil)))) (by decide +kernel)
private theorem p10338415253 : Nat.Prime 10338415253 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (11, 1), (1223, 1), (192121, 1)]) (.cons p2 (.cons p11 (.cons p1223 (.cons p192121 .nil)))) (by decide +kernel)
private theorem p58741 : Nat.Prime 58741 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (11, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p89 .nil))))) (by decide +kernel)
private theorem p93985601 : Nat.Prime 93985601 :=
  certified_prime (a:=6) (f:=[(2, 6), (5, 2), (58741, 1)]) (.cons p2 (.cons p5 (.cons p58741 .nil))) (by decide +kernel)
private theorem p10338416111 : Nat.Prime 10338416111 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (11, 1), (93985601, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p93985601 .nil)))) (by decide +kernel)
private theorem row25418 : Covered 25418 25419 :=
  one (certified_pair (j:=25418) (d:=429) p10338415253 p10338416111 (by decide +kernel))
private theorem p10339228573 : Nat.Prime 10339228573 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (17, 1), (109, 1), (491, 1), (947, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p109 (.cons p491 (.cons p947 .nil)))))) (by decide +kernel)
private theorem p95231 : Nat.Prime 95231 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (89, 1), (107, 1)]) (.cons p2 (.cons p5 (.cons p89 (.cons p107 .nil)))) (by decide +kernel)
private theorem p10339229671 : Nat.Prime 10339229671 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (11, 1), (47, 1), (95231, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p47 (.cons p95231 .nil))))))) (by decide +kernel)
private theorem row25419 : Covered 25419 25420 :=
  one (certified_pair (j:=25419) (d:=549) p10339228573 p10339229671 (by decide +kernel))
private theorem p1621 : Nat.Prime 1621 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 4), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p1397303 : Nat.Prime 1397303 :=
  certified_prime (a:=5) (f:=[(2, 1), (431, 1), (1621, 1)]) (.cons p2 (.cons p431 (.cons p1621 .nil))) (by decide +kernel)
private theorem p10340042201 : Nat.Prime 10340042201 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 2), (37, 1), (1397303, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p1397303 .nil)))) (by decide +kernel)
private theorem p202183 : Nat.Prime 202183 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (31, 1), (1087, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p1087 .nil)))) (by decide +kernel)
private theorem p10340042987 : Nat.Prime 10340042987 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 1), (13, 1), (281, 1), (202183, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p281 (.cons p202183 .nil))))) (by decide +kernel)
private theorem row25420 : Covered 25420 25421 :=
  one (certified_pair (j:=25420) (d:=393) p10340042201 p10340042987 (by decide +kernel))
private theorem p1733 : Nat.Prime 1733 :=
  certified_prime (a:=2) (f:=[(2, 2), (433, 1)]) (.cons p2 (.cons p433 .nil)) (by decide +kernel)
private theorem p10340856059 : Nat.Prime 10340856059 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (13, 1), (19, 1), (47, 1), (257, 1), (1733, 1)]) (.cons p2 (.cons p13 (.cons p19 (.cons p47 (.cons p257 (.cons p1733 .nil)))))) (by decide +kernel)
private theorem p1973 : Nat.Prime 1973 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (29, 1)]) (.cons p2 (.cons p17 (.cons p29 .nil))) (by decide +kernel)
private theorem p99431309 : Nat.Prime 99431309 :=
  certified_prime (a:=2) (f:=[(2, 2), (43, 1), (293, 1), (1973, 1)]) (.cons p2 (.cons p43 (.cons p293 (.cons p1973 .nil)))) (by decide +kernel)
private theorem p10340856137 : Nat.Prime 10340856137 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (13, 1), (99431309, 1)]) (.cons p2 (.cons p13 (.cons p99431309 .nil))) (by decide +kernel)
private theorem row25421 : Covered 25421 25422 :=
  one (certified_pair (j:=25421) (d:=39) p10340856059 p10340856137 (by decide +kernel))
private theorem p71817149 : Nat.Prime 71817149 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (37, 1), (163, 1), (229, 1)]) (.cons p2 (.cons p13 (.cons p37 (.cons p163 (.cons p229 .nil))))) (by decide +kernel)
private theorem p143634299 : Nat.Prime 143634299 :=
  certified_prime (a:=2) (f:=[(2, 1), (71817149, 1)]) (.cons p2 (.cons p71817149 .nil)) (by decide +kernel)
private theorem p10341669529 : Nat.Prime 10341669529 :=
  certified_prime_with_fuel (fuel:=34) (a:=17) (f:=[(2, 3), (3, 2), (143634299, 1)]) (.cons p2 (.cons p3 (.cons p143634299 .nil))) (by decide +kernel)
private theorem p8039 : Nat.Prime 8039 :=
  certified_prime (a:=11) (f:=[(2, 1), (4019, 1)]) (.cons p2 (.cons p4019 .nil)) (by decide +kernel)
private theorem p96469 : Nat.Prime 96469 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (8039, 1)]) (.cons p2 (.cons p3 (.cons p8039 .nil))) (by decide +kernel)
private theorem p10341669739 : Nat.Prime 10341669739 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (17, 1), (1051, 1), (96469, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p1051 (.cons p96469 .nil))))) (by decide +kernel)
private theorem row25422 : Covered 25422 25423 :=
  one (certified_pair (j:=25422) (d:=105) p10341669529 p10341669739 (by decide +kernel))
private theorem p136943 : Nat.Prime 136943 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (23, 1), (229, 1)]) (.cons p2 (.cons p13 (.cons p23 (.cons p229 .nil)))) (by decide +kernel)
private theorem p10342483133 : Nat.Prime 10342483133 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (79, 1), (239, 1), (136943, 1)]) (.cons p2 (.cons p79 (.cons p239 (.cons p136943 .nil)))) (by decide +kernel)
private theorem p147749761 : Nat.Prime 147749761 :=
  certified_prime (a:=7) (f:=[(2, 7), (3, 2), (5, 1), (113, 1), (227, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p113 (.cons p227 .nil))))) (by decide +kernel)
private theorem p10342483271 : Nat.Prime 10342483271 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (147749761, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p147749761 .nil)))) (by decide +kernel)
private theorem row25423 : Covered 25423 25424 :=
  one (certified_pair (j:=25423) (d:=69) p10342483133 p10342483271 (by decide +kernel))
private theorem p310423 : Nat.Prime 310423 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (19, 1), (389, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p389 .nil))))) (by decide +kernel)
private theorem p60842909 : Nat.Prime 60842909 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 2), (310423, 1)]) (.cons p2 (.cons p7 (.cons p310423 .nil))) (by decide +kernel)
private theorem p10343294531 : Nat.Prime 10343294531 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (5, 1), (17, 1), (60842909, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p60842909 .nil)))) (by decide +kernel)
private theorem p7879 : Nat.Prime 7879 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p101 .nil)))) (by decide +kernel)
private theorem p10343299073 : Nat.Prime 10343299073 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 11), (641, 1), (7879, 1)]) (.cons p2 (.cons p641 (.cons p7879 .nil))) (by decide +kernel)
private theorem row25424 : Covered 25424 25425 :=
  one (certified_pair (j:=25424) (d:=2271) p10343294531 p10343299073 (by decide +kernel))
private theorem p8369021 : Nat.Prime 8369021 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (109, 1), (349, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p109 (.cons p349 .nil))))) (by decide +kernel)
private theorem p10344109957 : Nat.Prime 10344109957 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (103, 1), (8369021, 1)]) (.cons p2 (.cons p3 (.cons p103 (.cons p8369021 .nil)))) (by decide +kernel)
private theorem p11321 : Nat.Prime 11321 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (283, 1)]) (.cons p2 (.cons p5 (.cons p283 .nil))) (by decide +kernel)
private theorem p10344110911 : Nat.Prime 10344110911 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (19, 1), (229, 1), (11321, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p19 (.cons p229 (.cons p11321 .nil))))))) (by decide +kernel)
private theorem row25425 : Covered 25425 25426 :=
  one (certified_pair (j:=25425) (d:=477) p10344109957 p10344110911 (by decide +kernel))
private theorem p4987 : Nat.Prime 4987 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (277, 1)]) (.cons p2 (.cons p3 (.cons p277 .nil))) (by decide +kernel)
private theorem p6961 : Nat.Prime 6961 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 1), (5, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 .nil)))) (by decide +kernel)
private theorem p10344923087 : Nat.Prime 10344923087 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (149, 1), (4987, 1), (6961, 1)]) (.cons p2 (.cons p149 (.cons p4987 (.cons p6961 .nil)))) (by decide +kernel)
private theorem p11329 : Nat.Prime 11329 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p59 .nil))) (by decide +kernel)
private theorem p1404797 : Nat.Prime 1404797 :=
  certified_prime (a:=2) (f:=[(2, 2), (31, 1), (11329, 1)]) (.cons p2 (.cons p31 (.cons p11329 .nil))) (by decide +kernel)
private theorem p10344925109 : Nat.Prime 10344925109 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (263, 1), (1404797, 1)]) (.cons p2 (.cons p7 (.cons p263 (.cons p1404797 .nil)))) (by decide +kernel)
private theorem row25426 : Covered 25426 25427 :=
  one (certified_pair (j:=25426) (d:=1011) p10344923087 p10344925109 (by decide +kernel))
private theorem p117833 : Nat.Prime 117833 :=
  certified_prime (a:=6) (f:=[(2, 3), (11, 1), (13, 1), (103, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p103 .nil)))) (by decide +kernel)
private theorem p2586434351 : Nat.Prime 2586434351 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 2), (439, 1), (117833, 1)]) (.cons p2 (.cons p5 (.cons p439 (.cons p117833 .nil)))) (by decide +kernel)
private theorem p5172868703 : Nat.Prime 5172868703 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (2586434351, 1)]) (.cons p2 (.cons p2586434351 .nil)) (by decide +kernel)
private theorem p10345737407 : Nat.Prime 10345737407 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (5172868703, 1)]) (.cons p2 (.cons p5172868703 .nil)) (by decide +kernel)
private theorem p28057 : Nat.Prime 28057 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (7, 1), (167, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p167 .nil)))) (by decide +kernel)
private theorem p10345738181 : Nat.Prime 10345738181 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 2), (5, 1), (103, 1), (179, 1), (28057, 1)]) (.cons p2 (.cons p5 (.cons p103 (.cons p179 (.cons p28057 .nil))))) (by decide +kernel)
private theorem row25427 : Covered 25427 25428 :=
  one (certified_pair (j:=25427) (d:=387) p10345737407 p10345738181 (by decide +kernel))
private theorem p43110631 : Nat.Prime 43110631 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 5), (5, 1), (113, 1), (157, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p113 (.cons p157 .nil))))) (by decide +kernel)
private theorem p431106311 : Nat.Prime 431106311 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 1), (43110631, 1)]) (.cons p2 (.cons p5 (.cons p43110631 .nil))) (by decide +kernel)
private theorem p862212623 : Nat.Prime 862212623 :=
  certified_prime (a:=5) (f:=[(2, 1), (431106311, 1)]) (.cons p2 (.cons p431106311 .nil)) (by decide +kernel)
private theorem p1724425247 : Nat.Prime 1724425247 :=
  certified_prime (a:=5) (f:=[(2, 1), (862212623, 1)]) (.cons p2 (.cons p862212623 .nil)) (by decide +kernel)
private theorem p10346551483 : Nat.Prime 10346551483 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (1724425247, 1)]) (.cons p2 (.cons p3 (.cons p1724425247 .nil))) (by decide +kernel)
private theorem p10346551561 : Nat.Prime 10346551561 :=
  certified_prime_with_fuel (fuel:=34) (a:=21) (f:=[(2, 3), (3, 2), (5, 1), (17, 1), (29, 1), (97, 1), (601, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p29 (.cons p97 (.cons p601 .nil))))))) (by decide +kernel)
private theorem row25428 : Covered 25428 25429 :=
  one (certified_pair (j:=25428) (d:=39) p10346551483 p10346551561 (by decide +kernel))
private theorem p1891657 : Nat.Prime 1891657 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (13, 1), (43, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p43 (.cons p47 .nil))))) (by decide +kernel)
private theorem p10347363791 : Nat.Prime 10347363791 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 1), (5, 1), (547, 1), (1891657, 1)]) (.cons p2 (.cons p5 (.cons p547 (.cons p1891657 .nil)))) (by decide +kernel)
private theorem p11777 : Nat.Prime 11777 :=
  certified_prime (a:=3) (f:=[(2, 9), (23, 1)]) (.cons p2 (.cons p23 .nil)) (by decide +kernel)
private theorem p29065637 : Nat.Prime 29065637 :=
  certified_prime (a:=2) (f:=[(2, 2), (617, 1), (11777, 1)]) (.cons p2 (.cons p617 (.cons p11777 .nil))) (by decide +kernel)
private theorem p10347366773 : Nat.Prime 10347366773 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (89, 1), (29065637, 1)]) (.cons p2 (.cons p89 (.cons p29065637 .nil))) (by decide +kernel)
private theorem row25429 : Covered 25429 25430 :=
  one (certified_pair (j:=25429) (d:=1491) p10347363791 p10347366773 (by decide +kernel))
private theorem p25423 : Nat.Prime 25423 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (19, 1), (223, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p223 .nil)))) (by decide +kernel)
private theorem p64676113 : Nat.Prime 64676113 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (53, 1), (25423, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p25423 .nil)))) (by decide +kernel)
private theorem p10348178081 : Nat.Prime 10348178081 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (5, 1), (64676113, 1)]) (.cons p2 (.cons p5 (.cons p64676113 .nil))) (by decide +kernel)
private theorem p71059 : Nat.Prime 71059 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (13, 1), (911, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p911 .nil)))) (by decide +kernel)
private theorem p739155719 : Nat.Prime 739155719 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (743, 1), (71059, 1)]) (.cons p2 (.cons p7 (.cons p743 (.cons p71059 .nil)))) (by decide +kernel)
private theorem p10348180067 : Nat.Prime 10348180067 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (739155719, 1)]) (.cons p2 (.cons p7 (.cons p739155719 .nil))) (by decide +kernel)
private theorem row25430 : Covered 25430 25431 :=
  one (certified_pair (j:=25430) (d:=993) p10348178081 p10348180067 (by decide +kernel))
private theorem p6449 : Nat.Prime 6449 :=
  certified_prime (a:=3) (f:=[(2, 4), (13, 1), (31, 1)]) (.cons p2 (.cons p13 (.cons p31 .nil))) (by decide +kernel)
private theorem p206369 : Nat.Prime 206369 :=
  certified_prime (a:=3) (f:=[(2, 5), (6449, 1)]) (.cons p2 (.cons p6449 .nil)) (by decide +kernel)
private theorem p10348992613 : Nat.Prime 10348992613 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 2), (3, 2), (7, 1), (199, 1), (206369, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p199 (.cons p206369 .nil))))) (by decide +kernel)
private theorem p20857 : Nat.Prime 20857 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (11, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p79 .nil)))) (by decide +kernel)
private theorem p156802927 : Nat.Prime 156802927 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (179, 1), (20857, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p179 (.cons p20857 .nil))))) (by decide +kernel)
private theorem p10348993183 : Nat.Prime 10348993183 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (156802927, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p156802927 .nil)))) (by decide +kernel)
private theorem row25431 : Covered 25431 25432 :=
  one (certified_pair (j:=25431) (d:=285) p10348992613 p10348993183 (by decide +kernel))
private theorem p18701 : Nat.Prime 18701 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (11, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p17 .nil)))) (by decide +kernel)
private theorem p10349806637 : Nat.Prime 10349806637 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (13, 1), (29, 1), (367, 1), (18701, 1)]) (.cons p2 (.cons p13 (.cons p29 (.cons p367 (.cons p18701 .nil))))) (by decide +kernel)
private theorem p9649 : Nat.Prime 9649 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 2), (67, 1)]) (.cons p2 (.cons p3 (.cons p67 .nil))) (by decide +kernel)
private theorem p10349806871 : Nat.Prime 10349806871 :=
  certified_prime_with_fuel (fuel:=34) (a:=23) (f:=[(2, 1), (5, 1), (13, 1), (37, 1), (223, 1), (9649, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p37 (.cons p223 (.cons p9649 .nil)))))) (by decide +kernel)
private theorem row25432 : Covered 25432 25433 :=
  one (certified_pair (j:=25432) (d:=117) p10349806637 p10349806871 (by decide +kernel))
private theorem p50047 : Nat.Prime 50047 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (19, 1), (439, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p439 .nil)))) (by decide +kernel)
private theorem p103409 : Nat.Prime 103409 :=
  certified_prime (a:=3) (f:=[(2, 4), (23, 1), (281, 1)]) (.cons p2 (.cons p23 (.cons p281 .nil))) (by decide +kernel)
private theorem p10350620447 : Nat.Prime 10350620447 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (50047, 1), (103409, 1)]) (.cons p2 (.cons p50047 (.cons p103409 .nil))) (by decide +kernel)
private theorem p3221 : Nat.Prime 3221 :=
  certified_prime (a:=10) (f:=[(2, 2), (5, 1), (7, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p23 .nil)))) (by decide +kernel)
private theorem p5894431 : Nat.Prime 5894431 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (61, 1), (3221, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p61 (.cons p3221 .nil))))) (by decide +kernel)
private theorem p10350620837 : Nat.Prime 10350620837 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (439, 1), (5894431, 1)]) (.cons p2 (.cons p439 (.cons p5894431 .nil))) (by decide +kernel)
private theorem row25433 : Covered 25433 25434 :=
  one (certified_pair (j:=25433) (d:=195) p10350620447 p10350620837 (by decide +kernel))
private theorem p21838469 : Nat.Prime 21838469 :=
  certified_prime (a:=2) (f:=[(2, 2), (263, 1), (20759, 1)]) (.cons p2 (.cons p263 (.cons p20759 .nil))) (by decide +kernel)
private theorem p10351434307 : Nat.Prime 10351434307 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (3, 1), (79, 1), (21838469, 1)]) (.cons p2 (.cons p3 (.cons p79 (.cons p21838469 .nil)))) (by decide +kernel)
private theorem p12037 : Nat.Prime 12037 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (17, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p59 .nil)))) (by decide +kernel)
private theorem p10351434817 : Nat.Prime 10351434817 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 6), (3, 2), (1493, 1), (12037, 1)]) (.cons p2 (.cons p3 (.cons p1493 (.cons p12037 .nil)))) (by decide +kernel)
private theorem row25434 : Covered 25434 25435 :=
  one (certified_pair (j:=25434) (d:=255) p10351434307 p10351434817 (by decide +kernel))
private theorem p164113 : Nat.Prime 164113 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (13, 1), (263, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p263 .nil)))) (by decide +kernel)
private theorem p27242759 : Nat.Prime 27242759 :=
  certified_prime (a:=11) (f:=[(2, 1), (83, 1), (164113, 1)]) (.cons p2 (.cons p83 (.cons p164113 .nil))) (by decide +kernel)
private theorem p10352248421 : Nat.Prime 10352248421 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (19, 1), (27242759, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p27242759 .nil)))) (by decide +kernel)
private theorem p8221 : Nat.Prime 8221 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p137 .nil)))) (by decide +kernel)
private theorem p2811583 : Nat.Prime 2811583 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (19, 1), (8221, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p8221 .nil)))) (by decide +kernel)
private theorem p10352248607 : Nat.Prime 10352248607 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 1), (263, 1), (2811583, 1)]) (.cons p2 (.cons p7 (.cons p263 (.cons p2811583 .nil)))) (by decide +kernel)
private theorem row25435 : Covered 25435 25436 :=
  one (certified_pair (j:=25435) (d:=93) p10352248421 p10352248607 (by decide +kernel))
private theorem p27617 : Nat.Prime 27617 :=
  certified_prime (a:=3) (f:=[(2, 5), (863, 1)]) (.cons p2 (.cons p863 .nil)) (by decide +kernel)
private theorem p7843229 : Nat.Prime 7843229 :=
  certified_prime (a:=2) (f:=[(2, 2), (71, 1), (27617, 1)]) (.cons p2 (.cons p71 (.cons p27617 .nil))) (by decide +kernel)
private theorem p470593741 : Nat.Prime 470593741 :=
  certified_prime (a:=11) (f:=[(2, 2), (3, 1), (5, 1), (7843229, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7843229 .nil)))) (by decide +kernel)
private theorem p10353062303 : Nat.Prime 10353062303 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (11, 1), (470593741, 1)]) (.cons p2 (.cons p11 (.cons p470593741 .nil))) (by decide +kernel)
private theorem p369752239 : Nat.Prime 369752239 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (71, 1), (349, 1), (829, 1)]) (.cons p2 (.cons p3 (.cons p71 (.cons p349 (.cons p829 .nil))))) (by decide +kernel)
private theorem p10353062693 : Nat.Prime 10353062693 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (369752239, 1)]) (.cons p2 (.cons p7 (.cons p369752239 .nil))) (by decide +kernel)
private theorem row25436 : Covered 25436 25437 :=
  one (certified_pair (j:=25436) (d:=195) p10353062303 p10353062693 (by decide +kernel))
private theorem p6163021 : Nat.Prime 6163021 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 3), (5, 1), (101, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p101 (.cons p113 .nil))))) (by decide +kernel)
private theorem p10353875281 : Nat.Prime 10353875281 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 4), (3, 1), (5, 1), (7, 1), (6163021, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p6163021 .nil))))) (by decide +kernel)
private theorem p499 : Nat.Prime 499 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p83 .nil))) (by decide +kernel)
private theorem p6067 : Nat.Prime 6067 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (337, 1)]) (.cons p2 (.cons p3 (.cons p337 .nil))) (by decide +kernel)
private theorem p182011 : Nat.Prime 182011 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (6067, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p6067 .nil)))) (by decide +kernel)
private theorem p10353877747 : Nat.Prime 10353877747 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (19, 1), (499, 1), (182011, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p499 (.cons p182011 .nil))))) (by decide +kernel)
private theorem row25437 : Covered 25437 25438 :=
  one (certified_pair (j:=25437) (d:=1233) p10353875281 p10353877747 (by decide +kernel))
private theorem p470667751 : Nat.Prime 470667751 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 3), (7, 1), (37, 1), (2423, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p37 (.cons p2423 .nil)))))) (by decide +kernel)
private theorem p10354690523 : Nat.Prime 10354690523 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (11, 1), (470667751, 1)]) (.cons p2 (.cons p11 (.cons p470667751 .nil))) (by decide +kernel)
private theorem p37087 : Nat.Prime 37087 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (883, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p883 .nil)))) (by decide +kernel)
private theorem p51773453 : Nat.Prime 51773453 :=
  certified_prime (a:=2) (f:=[(2, 2), (349, 1), (37087, 1)]) (.cons p2 (.cons p349 (.cons p37087 .nil))) (by decide +kernel)
private theorem p10354690601 : Nat.Prime 10354690601 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 2), (51773453, 1)]) (.cons p2 (.cons p5 (.cons p51773453 .nil))) (by decide +kernel)
private theorem row25438 : Covered 25438 25439 :=
  one (certified_pair (j:=25438) (d:=39) p10354690523 p10354690601 (by decide +kernel))
private theorem p6359 : Nat.Prime 6359 :=
  certified_prime (a:=13) (f:=[(2, 1), (11, 1), (17, 2)]) (.cons p2 (.cons p11 (.cons p17 .nil))) (by decide +kernel)
private theorem p369839441 : Nat.Prime 369839441 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (727, 1), (6359, 1)]) (.cons p2 (.cons p5 (.cons p727 (.cons p6359 .nil)))) (by decide +kernel)
private theorem p739678883 : Nat.Prime 739678883 :=
  certified_prime (a:=2) (f:=[(2, 1), (369839441, 1)]) (.cons p2 (.cons p369839441 .nil)) (by decide +kernel)
private theorem p10355504363 : Nat.Prime 10355504363 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (739678883, 1)]) (.cons p2 (.cons p7 (.cons p739678883 .nil))) (by decide +kernel)
private theorem p6163991 : Nat.Prime 6163991 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (7, 1), (173, 1), (509, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p173 (.cons p509 .nil))))) (by decide +kernel)
private theorem p258887623 : Nat.Prime 258887623 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (6163991, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p6163991 .nil)))) (by decide +kernel)
private theorem p10355504921 : Nat.Prime 10355504921 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 3), (5, 1), (258887623, 1)]) (.cons p2 (.cons p5 (.cons p258887623 .nil))) (by decide +kernel)
private theorem row25439 : Covered 25439 25440 :=
  one (certified_pair (j:=25439) (d:=279) p10355504363 p10355504921 (by decide +kernel))
private theorem p25183 : Nat.Prime 25183 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (1399, 1)]) (.cons p2 (.cons p3 (.cons p1399 .nil))) (by decide +kernel)
private theorem p251831 : Nat.Prime 251831 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (25183, 1)]) (.cons p2 (.cons p5 (.cons p25183 .nil))) (by decide +kernel)
private theorem p503663 : Nat.Prime 503663 :=
  certified_prime (a:=5) (f:=[(2, 1), (251831, 1)]) (.cons p2 (.cons p251831 .nil)) (by decide +kernel)
private theorem p10356318607 : Nat.Prime 10356318607 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 1), (3, 1), (23, 1), (149, 1), (503663, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p149 (.cons p503663 .nil))))) (by decide +kernel)
private theorem p10356318901 : Nat.Prime 10356318901 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 2), (3, 2), (5, 2), (109, 1), (229, 1), (461, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p109 (.cons p229 (.cons p461 .nil)))))) (by decide +kernel)
private theorem row25440 : Covered 25440 25441 :=
  one (certified_pair (j:=25440) (d:=147) p10356318607 p10356318901 (by decide +kernel))
private theorem p74149 : Nat.Prime 74149 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (37, 1), (167, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p167 .nil)))) (by decide +kernel)
private theorem p647320771 : Nat.Prime 647320771 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 2), (5, 1), (97, 1), (74149, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p97 (.cons p74149 .nil))))) (by decide +kernel)
private theorem p10357132337 : Nat.Prime 10357132337 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (647320771, 1)]) (.cons p2 (.cons p647320771 .nil)) (by decide +kernel)
private theorem p4639 : Nat.Prime 4639 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (773, 1)]) (.cons p2 (.cons p3 (.cons p773 .nil))) (by decide +kernel)
private theorem p9967 : Nat.Prime 9967 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p151 .nil)))) (by decide +kernel)
private theorem p159473 : Nat.Prime 159473 :=
  certified_prime (a:=3) (f:=[(2, 4), (9967, 1)]) (.cons p2 (.cons p9967 .nil)) (by decide +kernel)
private theorem p10357133459 : Nat.Prime 10357133459 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (4639, 1), (159473, 1)]) (.cons p2 (.cons p7 (.cons p4639 (.cons p159473 .nil)))) (by decide +kernel)
private theorem row25441 : Covered 25441 25442 :=
  one (certified_pair (j:=25441) (d:=561) p10357132337 p10357133459 (by decide +kernel))
private theorem p144341 : Nat.Prime 144341 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (1031, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p1031 .nil)))) (by decide +kernel)
private theorem p288683 : Nat.Prime 288683 :=
  certified_prime (a:=2) (f:=[(2, 1), (144341, 1)]) (.cons p2 (.cons p144341 .nil)) (by decide +kernel)
private theorem p225172741 : Nat.Prime 225172741 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (13, 1), (288683, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p288683 .nil))))) (by decide +kernel)
private theorem p10357946087 : Nat.Prime 10357946087 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (23, 1), (225172741, 1)]) (.cons p2 (.cons p23 (.cons p225172741 .nil))) (by decide +kernel)
private theorem p1238989 : Nat.Prime 1238989 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (223, 1), (463, 1)]) (.cons p2 (.cons p3 (.cons p223 (.cons p463 .nil)))) (by decide +kernel)
private theorem p517897403 : Nat.Prime 517897403 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (19, 1), (1238989, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p1238989 .nil)))) (by decide +kernel)
private theorem p10357948061 : Nat.Prime 10357948061 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 2), (5, 1), (517897403, 1)]) (.cons p2 (.cons p5 (.cons p517897403 .nil))) (by decide +kernel)
private theorem row25442 : Covered 25442 25443 :=
  one (certified_pair (j:=25442) (d:=987) p10357946087 p10357948061 (by decide +kernel))
private theorem p1166527 : Nat.Prime 1166527 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (229, 1), (283, 1)]) (.cons p2 (.cons p3 (.cons p229 (.cons p283 .nil)))) (by decide +kernel)
private theorem p1726459961 : Nat.Prime 1726459961 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (37, 1), (1166527, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p1166527 .nil)))) (by decide +kernel)
private theorem p10358759767 : Nat.Prime 10358759767 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (3, 1), (1726459961, 1)]) (.cons p2 (.cons p3 (.cons p1726459961 .nil))) (by decide +kernel)
private theorem p103841 : Nat.Prime 103841 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (11, 1), (59, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p59 .nil)))) (by decide +kernel)
private theorem p10358762797 : Nat.Prime 10358762797 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 2), (17, 1), (163, 1), (103841, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p163 (.cons p103841 .nil))))) (by decide +kernel)
private theorem row25443 : Covered 25443 25444 :=
  one (certified_pair (j:=25443) (d:=1515) p10358759767 p10358762797 (by decide +kernel))
private theorem p9631 : Nat.Prime 9631 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p107 .nil)))) (by decide +kernel)
private theorem p1078673 : Nat.Prime 1078673 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (9631, 1)]) (.cons p2 (.cons p7 (.cons p9631 .nil))) (by decide +kernel)
private theorem p739969679 : Nat.Prime 739969679 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 3), (1078673, 1)]) (.cons p2 (.cons p7 (.cons p1078673 .nil))) (by decide +kernel)
private theorem p10359575507 : Nat.Prime 10359575507 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (739969679, 1)]) (.cons p2 (.cons p7 (.cons p739969679 .nil))) (by decide +kernel)
private theorem p10359575537 : Nat.Prime 10359575537 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (31, 1), (37, 1), (271, 1), (2083, 1)]) (.cons p2 (.cons p31 (.cons p37 (.cons p271 (.cons p2083 .nil))))) (by decide +kernel)
private theorem row25444 : Covered 25444 25445 :=
  one (certified_pair (j:=25444) (d:=15) p10359575507 p10359575537 (by decide +kernel))
private theorem p2289083 : Nat.Prime 2289083 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (59, 1), (1021, 1)]) (.cons p2 (.cons p19 (.cons p59 (.cons p1021 .nil)))) (by decide +kernel)
private theorem p10360389659 : Nat.Prime 10360389659 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (31, 1), (73, 1), (2289083, 1)]) (.cons p2 (.cons p31 (.cons p73 (.cons p2289083 .nil)))) (by decide +kernel)
private theorem p8043781 : Nat.Prime 8043781 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (79, 1), (1697, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p79 (.cons p1697 .nil))))) (by decide +kernel)
private theorem p10360389929 : Nat.Prime 10360389929 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 3), (7, 1), (23, 1), (8043781, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p8043781 .nil)))) (by decide +kernel)
private theorem row25445 : Covered 25445 25446 :=
  one (certified_pair (j:=25445) (d:=135) p10360389659 p10360389929 (by decide +kernel))
private theorem p915139 : Nat.Prime 915139 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 5), (7, 1), (269, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p269 .nil)))) (by decide +kernel)
private theorem p10361203759 : Nat.Prime 10361203759 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (17, 1), (37, 1), (915139, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p37 (.cons p915139 .nil))))) (by decide +kernel)
private theorem p84221 : Nat.Prime 84221 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (4211, 1)]) (.cons p2 (.cons p5 (.cons p4211 .nil))) (by decide +kernel)
private theorem p78493973 : Nat.Prime 78493973 :=
  certified_prime (a:=2) (f:=[(2, 2), (233, 1), (84221, 1)]) (.cons p2 (.cons p233 (.cons p84221 .nil))) (by decide +kernel)
private theorem p10361204437 : Nat.Prime 10361204437 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (78493973, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p78493973 .nil)))) (by decide +kernel)
private theorem row25446 : Covered 25446 25447 :=
  one (certified_pair (j:=25446) (d:=339) p10361203759 p10361204437 (by decide +kernel))
private theorem p370072081 : Nat.Prime 370072081 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 2), (5, 1), (7, 1), (101, 1), (727, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p101 (.cons p727 .nil)))))) (by decide +kernel)
private theorem p10362018269 : Nat.Prime 10362018269 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (370072081, 1)]) (.cons p2 (.cons p7 (.cons p370072081 .nil))) (by decide +kernel)
private theorem p1993 : Nat.Prime 1993 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p83 .nil))) (by decide +kernel)
private theorem p797201 : Nat.Prime 797201 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 2), (1993, 1)]) (.cons p2 (.cons p5 (.cons p1993 .nil))) (by decide +kernel)
private theorem p10362018599 : Nat.Prime 10362018599 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (67, 1), (97, 1), (797201, 1)]) (.cons p2 (.cons p67 (.cons p97 (.cons p797201 .nil)))) (by decide +kernel)
private theorem row25447 : Covered 25447 25448 :=
  one (certified_pair (j:=25447) (d:=165) p10362018269 p10362018599 (by decide +kernel))
private theorem p4621 : Nat.Prime 4621 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 .nil))))) (by decide +kernel)
private theorem p10781 : Nat.Prime 10781 :=
  certified_prime (a:=10) (f:=[(2, 2), (5, 1), (7, 2), (11, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p21563 : Nat.Prime 21563 :=
  certified_prime (a:=2) (f:=[(2, 1), (10781, 1)]) (.cons p2 (.cons p10781 .nil)) (by decide +kernel)
private theorem p10362832793 : Nat.Prime 10362832793 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 3), (13, 1), (4621, 1), (21563, 1)]) (.cons p2 (.cons p13 (.cons p4621 (.cons p21563 .nil)))) (by decide +kernel)
private theorem p9420757 : Nat.Prime 9420757 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (829, 1), (947, 1)]) (.cons p2 (.cons p3 (.cons p829 (.cons p947 .nil)))) (by decide +kernel)
private theorem p94207571 : Nat.Prime 94207571 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (9420757, 1)]) (.cons p2 (.cons p5 (.cons p9420757 .nil))) (by decide +kernel)
private theorem p10362832811 : Nat.Prime 10362832811 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (94207571, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p94207571 .nil)))) (by decide +kernel)
private theorem row25448 : Covered 25448 25449 :=
  one (certified_pair (j:=25448) (d:=9) p10362832793 p10362832811 (by decide +kernel))
private theorem p3851 : Nat.Prime 3851 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (7, 1), (11, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p7703 : Nat.Prime 7703 :=
  certified_prime (a:=5) (f:=[(2, 1), (3851, 1)]) (.cons p2 (.cons p3851 .nil)) (by decide +kernel)
private theorem p10363647013 : Nat.Prime 10363647013 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (191, 1), (587, 1), (7703, 1)]) (.cons p2 (.cons p3 (.cons p191 (.cons p587 (.cons p7703 .nil))))) (by decide +kernel)
private theorem p4372847 : Nat.Prime 4372847 :=
  certified_prime (a:=5) (f:=[(2, 1), (61, 1), (73, 1), (491, 1)]) (.cons p2 (.cons p61 (.cons p73 (.cons p491 .nil)))) (by decide +kernel)
private theorem p10363647391 : Nat.Prime 10363647391 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (79, 1), (4372847, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p79 (.cons p4372847 .nil))))) (by decide +kernel)
private theorem row25449 : Covered 25449 25450 :=
  one (certified_pair (j:=25449) (d:=189) p10363647013 p10363647391 (by decide +kernel))
private theorem p12451 : Nat.Prime 12451 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (83, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p83 .nil)))) (by decide +kernel)
private theorem p10364461421 : Nat.Prime 10364461421 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (12451, 1), (41621, 1)]) (.cons p2 (.cons p5 (.cons p12451 (.cons p41621 .nil)))) (by decide +kernel)
private theorem p2087 : Nat.Prime 2087 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (149, 1)]) (.cons p2 (.cons p7 (.cons p149 .nil))) (by decide +kernel)
private theorem p580187 : Nat.Prime 580187 :=
  certified_prime (a:=2) (f:=[(2, 1), (139, 1), (2087, 1)]) (.cons p2 (.cons p139 (.cons p2087 .nil))) (by decide +kernel)
private theorem p8122619 : Nat.Prime 8122619 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (580187, 1)]) (.cons p2 (.cons p7 (.cons p580187 .nil))) (by decide +kernel)
private theorem p5182230923 : Nat.Prime 5182230923 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (11, 1), (29, 1), (8122619, 1)]) (.cons p2 (.cons p11 (.cons p29 (.cons p8122619 .nil)))) (by decide +kernel)
private theorem p10364461847 : Nat.Prime 10364461847 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (5182230923, 1)]) (.cons p2 (.cons p5182230923 .nil)) (by decide +kernel)
private theorem row25450 : Covered 25450 25451 :=
  one (certified_pair (j:=25450) (d:=213) p10364461421 p10364461847 (by decide +kernel))
private theorem p30391 : Nat.Prime 30391 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (1013, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1013 .nil)))) (by decide +kernel)
private theorem p2591319007 : Nat.Prime 2591319007 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 3), (1579, 1), (30391, 1)]) (.cons p2 (.cons p3 (.cons p1579 (.cons p30391 .nil)))) (by decide +kernel)
private theorem p10365276029 : Nat.Prime 10365276029 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (2591319007, 1)]) (.cons p2 (.cons p2591319007 .nil)) (by decide +kernel)
private theorem p8999 : Nat.Prime 8999 :=
  certified_prime (a:=7) (f:=[(2, 1), (11, 1), (409, 1)]) (.cons p2 (.cons p11 (.cons p409 .nil))) (by decide +kernel)
private theorem p71993 : Nat.Prime 71993 :=
  certified_prime (a:=3) (f:=[(2, 3), (8999, 1)]) (.cons p2 (.cons p8999 .nil)) (by decide +kernel)
private theorem p863917 : Nat.Prime 863917 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (71993, 1)]) (.cons p2 (.cons p3 (.cons p71993 .nil))) (by decide +kernel)
private theorem p10365276167 : Nat.Prime 10365276167 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 1), (857, 1), (863917, 1)]) (.cons p2 (.cons p7 (.cons p857 (.cons p863917 .nil)))) (by decide +kernel)
private theorem row25451 : Covered 25451 25452 :=
  one (certified_pair (j:=25451) (d:=69) p10365276029 p10365276167 (by decide +kernel))
private theorem p181957 : Nat.Prime 181957 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (59, 1), (257, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p257 .nil)))) (by decide +kernel)
private theorem p10366090291 : Nat.Prime 10366090291 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 3), (5, 1), (211, 1), (181957, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p211 (.cons p181957 .nil))))) (by decide +kernel)
private theorem p30851461 : Nat.Prime 30851461 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (5, 1), (101, 1), (1697, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p101 (.cons p1697 .nil))))) (by decide +kernel)
private theorem p10366090897 : Nat.Prime 10366090897 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 4), (3, 1), (7, 1), (30851461, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p30851461 .nil)))) (by decide +kernel)
private theorem row25452 : Covered 25452 25453 :=
  one (certified_pair (j:=25452) (d:=303) p10366090291 p10366090897 (by decide +kernel))
private theorem p23173 : Nat.Prime 23173 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (1931, 1)]) (.cons p2 (.cons p3 (.cons p1931 .nil))) (by decide +kernel)
private theorem p10366905011 : Nat.Prime 10366905011 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (5, 1), (7, 2), (11, 1), (83, 1), (23173, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p83 (.cons p23173 .nil)))))) (by decide +kernel)
private theorem p18229 : Nat.Prime 18229 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 2), (31, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 .nil)))) (by decide +kernel)
private theorem p647931577 : Nat.Prime 647931577 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (1481, 1), (18229, 1)]) (.cons p2 (.cons p3 (.cons p1481 (.cons p18229 .nil)))) (by decide +kernel)
private theorem p10366905233 : Nat.Prime 10366905233 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (647931577, 1)]) (.cons p2 (.cons p647931577 .nil)) (by decide +kernel)
private theorem row25453 : Covered 25453 25454 :=
  one (certified_pair (j:=25453) (d:=111) p10366905011 p10366905233 (by decide +kernel))
private theorem p2707 : Nat.Prime 2707 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p41 .nil)))) (by decide +kernel)
private theorem p273569 : Nat.Prime 273569 :=
  certified_prime (a:=3) (f:=[(2, 5), (83, 1), (103, 1)]) (.cons p2 (.cons p83 (.cons p103 .nil))) (by decide +kernel)
private theorem p10367717963 : Nat.Prime 10367717963 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (2707, 1), (273569, 1)]) (.cons p2 (.cons p7 (.cons p2707 (.cons p273569 .nil)))) (by decide +kernel)
private theorem p1205549 : Nat.Prime 1205549 :=
  certified_prime (a:=2) (f:=[(2, 2), (43, 2), (163, 1)]) (.cons p2 (.cons p43 (.cons p163 .nil))) (by decide +kernel)
private theorem p10367721401 : Nat.Prime 10367721401 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 2), (43, 1), (1205549, 1)]) (.cons p2 (.cons p5 (.cons p43 (.cons p1205549 .nil)))) (by decide +kernel)
private theorem row25454 : Covered 25454 25455 :=
  one (certified_pair (j:=25454) (d:=1719) p10367717963 p10367721401 (by decide +kernel))
private theorem p36001853 : Nat.Prime 36001853 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (499, 1), (1061, 1)]) (.cons p2 (.cons p17 (.cons p499 (.cons p1061 .nil)))) (by decide +kernel)
private theorem p72003707 : Nat.Prime 72003707 :=
  certified_prime (a:=2) (f:=[(2, 1), (36001853, 1)]) (.cons p2 (.cons p36001853 .nil)) (by decide +kernel)
private theorem p10368533809 : Nat.Prime 10368533809 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 4), (3, 2), (72003707, 1)]) (.cons p2 (.cons p3 (.cons p72003707 .nil))) (by decide +kernel)
private theorem p2293 : Nat.Prime 2293 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (191, 1)]) (.cons p2 (.cons p3 (.cons p191 .nil))) (by decide +kernel)
private theorem p13759 : Nat.Prime 13759 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (2293, 1)]) (.cons p2 (.cons p3 (.cons p2293 .nil))) (by decide +kernel)
private theorem p1847 : Nat.Prime 1847 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (71, 1)]) (.cons p2 (.cons p13 (.cons p71 .nil))) (by decide +kernel)
private theorem p125597 : Nat.Prime 125597 :=
  certified_prime (a:=3) (f:=[(2, 2), (17, 1), (1847, 1)]) (.cons p2 (.cons p17 (.cons p1847 .nil))) (by decide +kernel)
private theorem p10368534739 : Nat.Prime 10368534739 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (13759, 1), (125597, 1)]) (.cons p2 (.cons p3 (.cons p13759 (.cons p125597 .nil)))) (by decide +kernel)
private theorem row25455 : Covered 25455 25456 :=
  one (certified_pair (j:=25455) (d:=465) p10368533809 p10368534739 (by decide +kernel))
private theorem p5231 : Nat.Prime 5231 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (523, 1)]) (.cons p2 (.cons p5 (.cons p523 .nil))) (by decide +kernel)
private theorem p10369348529 : Nat.Prime 10369348529 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (7, 1), (11, 1), (1609, 1), (5231, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p1609 (.cons p5231 .nil))))) (by decide +kernel)
private theorem p35227 : Nat.Prime 35227 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (19, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p103 .nil)))) (by decide +kernel)
private theorem p73589 : Nat.Prime 73589 :=
  certified_prime (a:=2) (f:=[(2, 2), (18397, 1)]) (.cons p2 (.cons p18397 .nil)) (by decide +kernel)
private theorem p147179 : Nat.Prime 147179 :=
  certified_prime (a:=2) (f:=[(2, 1), (73589, 1)]) (.cons p2 (.cons p73589 .nil)) (by decide +kernel)
private theorem p10369349267 : Nat.Prime 10369349267 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (35227, 1), (147179, 1)]) (.cons p2 (.cons p35227 (.cons p147179 .nil))) (by decide +kernel)
private theorem row25456 : Covered 25456 25457 :=
  one (certified_pair (j:=25456) (d:=369) p10369348529 p10369349267 (by decide +kernel))
private theorem p19387 : Nat.Prime 19387 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (359, 1)]) (.cons p2 (.cons p3 (.cons p359 .nil))) (by decide +kernel)
private theorem p77549 : Nat.Prime 77549 :=
  certified_prime (a:=2) (f:=[(2, 2), (19387, 1)]) (.cons p2 (.cons p19387 .nil)) (by decide +kernel)
private theorem p10370162477 : Nat.Prime 10370162477 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (101, 1), (331, 1), (77549, 1)]) (.cons p2 (.cons p101 (.cons p331 (.cons p77549 .nil)))) (by decide +kernel)
private theorem p1438303 : Nat.Prime 1438303 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (17, 1), (59, 1), (239, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p59 (.cons p239 .nil))))) (by decide +kernel)
private theorem p10370164631 : Nat.Prime 10370164631 :=
  certified_prime_with_fuel (fuel:=34) (a:=14) (f:=[(2, 1), (5, 1), (7, 1), (103, 1), (1438303, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p103 (.cons p1438303 .nil))))) (by decide +kernel)
private theorem row25457 : Covered 25457 25458 :=
  one (certified_pair (j:=25457) (d:=1077) p10370162477 p10370164631 (by decide +kernel))
private theorem p132757 : Nat.Prime 132757 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (13, 1), (23, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p23 (.cons p37 .nil))))) (by decide +kernel)
private theorem p7965421 : Nat.Prime 7965421 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (132757, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p132757 .nil)))) (by decide +kernel)
private theorem p10370978143 : Nat.Prime 10370978143 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (31, 1), (7965421, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 (.cons p7965421 .nil))))) (by decide +kernel)
private theorem p545267 : Nat.Prime 545267 :=
  certified_prime (a:=2) (f:=[(2, 1), (337, 1), (809, 1)]) (.cons p2 (.cons p337 (.cons p809 .nil))) (by decide +kernel)
private theorem p10370978341 : Nat.Prime 10370978341 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (317, 1), (545267, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p317 (.cons p545267 .nil))))) (by decide +kernel)
private theorem row25458 : Covered 25458 25459 :=
  one (certified_pair (j:=25458) (d:=99) p10370978143 p10370978341 (by decide +kernel))
private theorem p4273 : Nat.Prime 4273 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p89 .nil))) (by decide +kernel)
private theorem p94007 : Nat.Prime 94007 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (4273, 1)]) (.cons p2 (.cons p11 (.cons p4273 .nil))) (by decide +kernel)
private theorem p10371792311 : Nat.Prime 10371792311 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (5, 1), (11, 1), (17, 1), (59, 1), (94007, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p17 (.cons p59 (.cons p94007 .nil)))))) (by decide +kernel)
private theorem p2592948403 : Nat.Prime 2592948403 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (11, 1), (59, 1), (241, 1), (307, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p59 (.cons p241 (.cons p307 .nil)))))) (by decide +kernel)
private theorem p10371793613 : Nat.Prime 10371793613 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (2592948403, 1)]) (.cons p2 (.cons p2592948403 .nil)) (by decide +kernel)
private theorem row25459 : Covered 25459 25460 :=
  one (certified_pair (j:=25459) (d:=651) p10371792311 p10371793613 (by decide +kernel))
private theorem p54541 : Nat.Prime 54541 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (5, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p101 .nil)))) (by decide +kernel)
private theorem p10372607381 : Nat.Prime 10372607381 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (37, 1), (257, 1), (54541, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p257 (.cons p54541 .nil))))) (by decide +kernel)
private theorem p5101 : Nat.Prime 5101 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 2), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p1249 : Nat.Prime 1249 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p27479 : Nat.Prime 27479 :=
  certified_prime (a:=7) (f:=[(2, 1), (11, 1), (1249, 1)]) (.cons p2 (.cons p11 (.cons p1249 .nil))) (by decide +kernel)
private theorem p10372608047 : Nat.Prime 10372608047 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (37, 1), (5101, 1), (27479, 1)]) (.cons p2 (.cons p37 (.cons p5101 (.cons p27479 .nil)))) (by decide +kernel)
private theorem row25460 : Covered 25460 25461 :=
  one (certified_pair (j:=25460) (d:=333) p10372607381 p10372608047 (by decide +kernel))
private theorem p30873277 : Nat.Prime 30873277 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (7, 1), (101, 1), (1213, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p101 (.cons p1213 .nil))))) (by decide +kernel)
private theorem p10373421073 : Nat.Prime 10373421073 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 4), (3, 1), (7, 1), (30873277, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p30873277 .nil)))) (by decide +kernel)
private theorem p1289 : Nat.Prime 1289 :=
  certified_prime (a:=6) (f:=[(2, 3), (7, 1), (23, 1)]) (.cons p2 (.cons p7 (.cons p23 .nil))) (by decide +kernel)
private theorem p2579 : Nat.Prime 2579 :=
  certified_prime (a:=2) (f:=[(2, 1), (1289, 1)]) (.cons p2 (.cons p1289 .nil)) (by decide +kernel)
private theorem p30949 : Nat.Prime 30949 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (2579, 1)]) (.cons p2 (.cons p3 (.cons p2579 .nil))) (by decide +kernel)
private theorem p10373423923 : Nat.Prime 10373423923 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 4), (2069, 1), (30949, 1)]) (.cons p2 (.cons p3 (.cons p2069 (.cons p30949 .nil)))) (by decide +kernel)
private theorem row25461 : Covered 25461 25462 :=
  one (certified_pair (j:=25461) (d:=1425) p10373421073 p10373423923 (by decide +kernel))
private theorem p131011 : Nat.Prime 131011 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (397, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p397 .nil))))) (by decide +kernel)
private theorem p10374237047 : Nat.Prime 10374237047 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (17, 2), (137, 1), (131011, 1)]) (.cons p2 (.cons p17 (.cons p137 (.cons p131011 .nil)))) (by decide +kernel)
private theorem p64661 : Nat.Prime 64661 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (53, 1), (61, 1)]) (.cons p2 (.cons p5 (.cons p53 (.cons p61 .nil)))) (by decide +kernel)
private theorem p387967 : Nat.Prime 387967 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (64661, 1)]) (.cons p2 (.cons p3 (.cons p64661 .nil))) (by decide +kernel)
private theorem p10374237581 : Nat.Prime 10374237581 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 2), (5, 1), (7, 1), (191, 1), (387967, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p191 (.cons p387967 .nil))))) (by decide +kernel)
private theorem row25462 : Covered 25462 25463 :=
  one (certified_pair (j:=25462) (d:=267) p10374237047 p10374237581 (by decide +kernel))
private theorem p15073 : Nat.Prime 15073 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (157, 1)]) (.cons p2 (.cons p3 (.cons p157 .nil))) (by decide +kernel)
private theorem p2170513 : Nat.Prime 2170513 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (15073, 1)]) (.cons p2 (.cons p3 (.cons p15073 .nil))) (by decide +kernel)
private theorem p10375052141 : Nat.Prime 10375052141 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 2), (5, 1), (239, 1), (2170513, 1)]) (.cons p2 (.cons p5 (.cons p239 (.cons p2170513 .nil)))) (by decide +kernel)
private theorem p6883 : Nat.Prime 6883 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (31, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p37 .nil)))) (by decide +kernel)
private theorem p41299 : Nat.Prime 41299 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (6883, 1)]) (.cons p2 (.cons p3 (.cons p6883 .nil))) (by decide +kernel)
private theorem p10375052183 : Nat.Prime 10375052183 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (11, 1), (19, 1), (601, 1), (41299, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p601 (.cons p41299 .nil))))) (by decide +kernel)
private theorem row25463 : Covered 25463 25464 :=
  one (certified_pair (j:=25463) (d:=21) p10375052141 p10375052183 (by decide +kernel))
private theorem p19483 : Nat.Prime 19483 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (17, 1), (191, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p191 .nil)))) (by decide +kernel)
private theorem p49408889 : Nat.Prime 49408889 :=
  certified_prime (a:=3) (f:=[(2, 3), (317, 1), (19483, 1)]) (.cons p2 (.cons p317 (.cons p19483 .nil))) (by decide +kernel)
private theorem p10375866691 : Nat.Prime 10375866691 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (49408889, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p49408889 .nil))))) (by decide +kernel)
private theorem p10375867393 : Nat.Prime 10375867393 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 10), (3, 1), (11, 1), (47, 2), (139, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p47 (.cons p139 .nil))))) (by decide +kernel)
private theorem row25464 : Covered 25464 25465 :=
  one (certified_pair (j:=25464) (d:=351) p10375866691 p10375867393 (by decide +kernel))
private theorem p823 : Nat.Prime 823 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p137 .nil))) (by decide +kernel)
private theorem p25523 : Nat.Prime 25523 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (1823, 1)]) (.cons p2 (.cons p7 (.cons p1823 .nil))) (by decide +kernel)
private theorem p10376681927 : Nat.Prime 10376681927 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (13, 1), (19, 1), (823, 1), (25523, 1)]) (.cons p2 (.cons p13 (.cons p19 (.cons p823 (.cons p25523 .nil))))) (by decide +kernel)
private theorem p365119 : Nat.Prime 365119 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (31, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p31 (.cons p151 .nil))))) (by decide +kernel)
private theorem p10376681981 : Nat.Prime 10376681981 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (7, 2), (29, 1), (365119, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p29 (.cons p365119 .nil))))) (by decide +kernel)
private theorem row25465 : Covered 25465 25466 :=
  one (certified_pair (j:=25465) (d:=27) p10376681927 p10376681981 (by decide +kernel))
private theorem p7098151 : Nat.Prime 7098151 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 1), (5, 2), (79, 1), (599, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p79 (.cons p599 .nil))))) (by decide +kernel)
private theorem p10377496763 : Nat.Prime 10377496763 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (17, 1), (43, 1), (7098151, 1)]) (.cons p2 (.cons p17 (.cons p43 (.cons p7098151 .nil)))) (by decide +kernel)
private theorem p9203 : Nat.Prime 9203 :=
  certified_prime (a:=2) (f:=[(2, 1), (43, 1), (107, 1)]) (.cons p2 (.cons p43 (.cons p107 .nil))) (by decide +kernel)
private theorem p220873 : Nat.Prime 220873 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (9203, 1)]) (.cons p2 (.cons p3 (.cons p9203 .nil))) (by decide +kernel)
private theorem p10377497033 : Nat.Prime 10377497033 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 3), (7, 1), (839, 1), (220873, 1)]) (.cons p2 (.cons p7 (.cons p839 (.cons p220873 .nil)))) (by decide +kernel)
private theorem row25466 : Covered 25466 25467 :=
  one (certified_pair (j:=25466) (d:=135) p10377496763 p10377497033 (by decide +kernel))
private theorem p9281 : Nat.Prime 9281 :=
  certified_prime (a:=3) (f:=[(2, 6), (5, 1), (29, 1)]) (.cons p2 (.cons p5 (.cons p29 .nil))) (by decide +kernel)
private theorem p55797373 : Nat.Prime 55797373 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (167, 1), (9281, 1)]) (.cons p2 (.cons p3 (.cons p167 (.cons p9281 .nil)))) (by decide +kernel)
private theorem p10378311379 : Nat.Prime 10378311379 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (31, 1), (55797373, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p55797373 .nil)))) (by decide +kernel)
private theorem p2140741 : Nat.Prime 2140741 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (7, 1), (1699, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p1699 .nil))))) (by decide +kernel)
private theorem p10378312369 : Nat.Prime 10378312369 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 4), (3, 1), (101, 1), (2140741, 1)]) (.cons p2 (.cons p3 (.cons p101 (.cons p2140741 .nil)))) (by decide +kernel)
private theorem row25467 : Covered 25467 25468 :=
  one (certified_pair (j:=25467) (d:=495) p10378311379 p10378312369 (by decide +kernel))
private theorem p10379126801 : Nat.Prime 10379126801 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (5, 2), (7, 1), (761, 1), (4871, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p761 (.cons p4871 .nil))))) (by decide +kernel)
private theorem p3373 : Nat.Prime 3373 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (281, 1)]) (.cons p2 (.cons p3 (.cons p281 .nil))) (by decide +kernel)
private theorem p8634881 : Nat.Prime 8634881 :=
  certified_prime (a:=6) (f:=[(2, 9), (5, 1), (3373, 1)]) (.cons p2 (.cons p5 (.cons p3373 .nil))) (by decide +kernel)
private theorem p10379126963 : Nat.Prime 10379126963 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (601, 1), (8634881, 1)]) (.cons p2 (.cons p601 (.cons p8634881 .nil))) (by decide +kernel)
private theorem row25468 : Covered 25468 25469 :=
  one (certified_pair (j:=25468) (d:=81) p10379126801 p10379126963 (by decide +kernel))
private theorem p780799 : Nat.Prime 780799 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (179, 1), (727, 1)]) (.cons p2 (.cons p3 (.cons p179 (.cons p727 .nil)))) (by decide +kernel)
private theorem p10379941907 : Nat.Prime 10379941907 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (17, 2), (23, 1), (780799, 1)]) (.cons p2 (.cons p17 (.cons p23 (.cons p780799 .nil)))) (by decide +kernel)
private theorem p7129081 : Nat.Prime 7129081 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 3), (5, 1), (7, 1), (23, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p23 (.cons p41 .nil)))))) (by decide +kernel)
private theorem p10379941937 : Nat.Prime 10379941937 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (7, 1), (13, 1), (7129081, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p7129081 .nil)))) (by decide +kernel)
private theorem row25469 : Covered 25469 25470 :=
  one (certified_pair (j:=25469) (d:=15) p10379941907 p10379941937 (by decide +kernel))
private theorem p432531529 : Nat.Prime 432531529 :=
  certified_prime (a:=23) (f:=[(2, 3), (3, 1), (11, 1), (13, 1), (193, 1), (653, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p193 (.cons p653 .nil)))))) (by decide +kernel)
private theorem p10380756697 : Nat.Prime 10380756697 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (3, 1), (432531529, 1)]) (.cons p2 (.cons p3 (.cons p432531529 .nil))) (by decide +kernel)
private theorem p848101 : Nat.Prime 848101 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 2), (11, 1), (257, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p257 .nil))))) (by decide +kernel)
private theorem p10177213 : Nat.Prime 10177213 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (848101, 1)]) (.cons p2 (.cons p3 (.cons p848101 .nil))) (by decide +kernel)
private theorem p346025243 : Nat.Prime 346025243 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (10177213, 1)]) (.cons p2 (.cons p17 (.cons p10177213 .nil))) (by decide +kernel)
private theorem p10380757291 : Nat.Prime 10380757291 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (346025243, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p346025243 .nil)))) (by decide +kernel)
private theorem row25470 : Covered 25470 25471 :=
  one (certified_pair (j:=25470) (d:=297) p10380756697 p10380757291 (by decide +kernel))
private theorem p4327 : Nat.Prime 4327 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p103 .nil)))) (by decide +kernel)
private theorem p8389 : Nat.Prime 8389 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (233, 1)]) (.cons p2 (.cons p3 (.cons p233 .nil))) (by decide +kernel)
private theorem p10381572059 : Nat.Prime 10381572059 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (11, 1), (13, 1), (4327, 1), (8389, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p4327 (.cons p8389 .nil))))) (by decide +kernel)
private theorem p11131 : Nat.Prime 11131 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p53 .nil))))) (by decide +kernel)
private theorem p99822809 : Nat.Prime 99822809 :=
  certified_prime (a:=3) (f:=[(2, 3), (19, 1), (59, 1), (11131, 1)]) (.cons p2 (.cons p19 (.cons p59 (.cons p11131 .nil)))) (by decide +kernel)
private theorem p10381572137 : Nat.Prime 10381572137 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (13, 1), (99822809, 1)]) (.cons p2 (.cons p13 (.cons p99822809 .nil))) (by decide +kernel)
private theorem row25471 : Covered 25471 25472 :=
  one (certified_pair (j:=25471) (d:=39) p10381572059 p10381572137 (by decide +kernel))
private theorem p2732207 : Nat.Prime 2732207 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 2), (29, 1), (163, 1)]) (.cons p2 (.cons p17 (.cons p29 (.cons p163 .nil)))) (by decide +kernel)
private theorem p10382386601 : Nat.Prime 10382386601 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 2), (19, 1), (2732207, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p2732207 .nil)))) (by decide +kernel)
private theorem p2657 : Nat.Prime 2657 :=
  certified_prime (a:=3) (f:=[(2, 5), (83, 1)]) (.cons p2 (.cons p83 .nil)) (by decide +kernel)
private theorem p467633 : Nat.Prime 467633 :=
  certified_prime (a:=3) (f:=[(2, 4), (11, 1), (2657, 1)]) (.cons p2 (.cons p11 (.cons p2657 .nil))) (by decide +kernel)
private theorem p10382387867 : Nat.Prime 10382387867 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (17, 1), (653, 1), (467633, 1)]) (.cons p2 (.cons p17 (.cons p653 (.cons p467633 .nil)))) (by decide +kernel)
private theorem row25472 : Covered 25472 25473 :=
  one (certified_pair (j:=25472) (d:=633) p10382386601 p10382387867 (by decide +kernel))
private theorem p7433 : Nat.Prime 7433 :=
  certified_prime (a:=3) (f:=[(2, 3), (929, 1)]) (.cons p2 (.cons p929 .nil)) (by decide +kernel)
private theorem p14867 : Nat.Prime 14867 :=
  certified_prime (a:=2) (f:=[(2, 1), (7433, 1)]) (.cons p2 (.cons p7433 .nil)) (by decide +kernel)
private theorem p10383202003 : Nat.Prime 10383202003 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (43, 1), (2707, 1), (14867, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p2707 (.cons p14867 .nil))))) (by decide +kernel)
private theorem p10383202801 : Nat.Prime 10383202801 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 4), (3, 2), (5, 2), (23, 1), (89, 1), (1409, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p89 (.cons p1409 .nil)))))) (by decide +kernel)
private theorem row25473 : Covered 25473 25474 :=
  one (certified_pair (j:=25473) (d:=399) p10383202003 p10383202801 (by decide +kernel))
private theorem p6761 : Nat.Prime 6761 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (13, 2)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p10384017071 : Nat.Prime 10384017071 :=
  certified_prime_with_fuel (fuel:=34) (a:=14) (f:=[(2, 1), (5, 1), (7, 1), (37, 1), (593, 1), (6761, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p37 (.cons p593 (.cons p6761 .nil)))))) (by decide +kernel)
private theorem p21517 : Nat.Prime 21517 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (11, 1), (163, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p163 .nil)))) (by decide +kernel)
private theorem p10384018133 : Nat.Prime 10384018133 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (17, 1), (47, 1), (151, 1), (21517, 1)]) (.cons p2 (.cons p17 (.cons p47 (.cons p151 (.cons p21517 .nil))))) (by decide +kernel)
private theorem row25474 : Covered 25474 25475 :=
  one (certified_pair (j:=25474) (d:=531) p10384017071 p10384018133 (by decide +kernel))
private theorem p8929 : Nat.Prime 8929 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 2), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p214297 : Nat.Prime 214297 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (8929, 1)]) (.cons p2 (.cons p3 (.cons p8929 .nil))) (by decide +kernel)
private theorem p10384832621 : Nat.Prime 10384832621 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (2423, 1), (214297, 1)]) (.cons p2 (.cons p5 (.cons p2423 (.cons p214297 .nil)))) (by decide +kernel)
private theorem p22963 : Nat.Prime 22963 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (43, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p89 .nil)))) (by decide +kernel)
private theorem p32303 : Nat.Prime 32303 :=
  certified_prime (a:=5) (f:=[(2, 1), (31, 1), (521, 1)]) (.cons p2 (.cons p31 (.cons p521 .nil))) (by decide +kernel)
private theorem p10384833047 : Nat.Prime 10384833047 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 1), (22963, 1), (32303, 1)]) (.cons p2 (.cons p7 (.cons p22963 (.cons p32303 .nil)))) (by decide +kernel)
private theorem row25475 : Covered 25475 25476 :=
  one (certified_pair (j:=25475) (d:=213) p10384832621 p10384833047 (by decide +kernel))
private theorem p9834893 : Nat.Prime 9834893 :=
  certified_prime (a:=3) (f:=[(2, 2), (23, 1), (53, 1), (2017, 1)]) (.cons p2 (.cons p23 (.cons p53 (.cons p2017 .nil)))) (by decide +kernel)
private theorem p10385647009 : Nat.Prime 10385647009 :=
  certified_prime_with_fuel (fuel:=34) (a:=21) (f:=[(2, 5), (3, 1), (11, 1), (9834893, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p9834893 .nil)))) (by decide +kernel)
private theorem p8209 : Nat.Prime 8209 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 3), (19, 1)]) (.cons p2 (.cons p3 (.cons p19 .nil))) (by decide +kernel)
private theorem p10385649187 : Nat.Prime 10385649187 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (29, 1), (661, 1), (8209, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p29 (.cons p661 (.cons p8209 .nil)))))) (by decide +kernel)
private theorem row25476 : Covered 25476 25477 :=
  one (certified_pair (j:=25476) (d:=1089) p10385647009 p10385649187 (by decide +kernel))
private theorem p2297 : Nat.Prime 2297 :=
  certified_prime (a:=5) (f:=[(2, 3), (7, 1), (41, 1)]) (.cons p2 (.cons p7 (.cons p41 .nil))) (by decide +kernel)
private theorem p1272539 : Nat.Prime 1272539 :=
  certified_prime (a:=2) (f:=[(2, 1), (277, 1), (2297, 1)]) (.cons p2 (.cons p277 (.cons p2297 .nil))) (by decide +kernel)
private theorem p10386463319 : Nat.Prime 10386463319 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (7, 1), (11, 1), (53, 1), (1272539, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p53 (.cons p1272539 .nil))))) (by decide +kernel)
private theorem p12739 : Nat.Prime 12739 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (193, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p193 .nil)))) (by decide +kernel)
private theorem p136663993 : Nat.Prime 136663993 :=
  certified_prime (a:=15) (f:=[(2, 3), (3, 2), (149, 1), (12739, 1)]) (.cons p2 (.cons p3 (.cons p149 (.cons p12739 .nil)))) (by decide +kernel)
private theorem p10386463469 : Nat.Prime 10386463469 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (19, 1), (136663993, 1)]) (.cons p2 (.cons p19 (.cons p136663993 .nil))) (by decide +kernel)
private theorem row25477 : Covered 25477 25478 :=
  one (certified_pair (j:=25477) (d:=75) p10386463319 p10386463469 (by decide +kernel))
private theorem p44772751 : Nat.Prime 44772751 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 5), (5, 3), (11, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p67 .nil))))) (by decide +kernel)
private theorem p10387278233 : Nat.Prime 10387278233 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (29, 1), (44772751, 1)]) (.cons p2 (.cons p29 (.cons p44772751 .nil))) (by decide +kernel)
private theorem p1927139 : Nat.Prime 1927139 :=
  certified_prime (a:=2) (f:=[(2, 1), (499, 1), (1931, 1)]) (.cons p2 (.cons p499 (.cons p1931 .nil))) (by decide +kernel)
private theorem p10387279211 : Nat.Prime 10387279211 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (5, 1), (7, 2), (11, 1), (1927139, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p1927139 .nil))))) (by decide +kernel)
private theorem row25478 : Covered 25478 25479 :=
  one (certified_pair (j:=25478) (d:=489) p10387278233 p10387279211 (by decide +kernel))
private theorem p608131 : Nat.Prime 608131 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (29, 1), (233, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p233 .nil))))) (by decide +kernel)
private theorem p10388093743 : Nat.Prime 10388093743 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (13, 1), (73, 1), (608131, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p73 (.cons p608131 .nil))))) (by decide +kernel)
private theorem p10388094421 : Nat.Prime 10388094421 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (11, 2), (31, 1), (101, 1), (457, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p31 (.cons p101 (.cons p457 .nil))))))) (by decide +kernel)
private theorem row25479 : Covered 25479 25480 :=
  one (certified_pair (j:=25479) (d:=339) p10388093743 p10388094421 (by decide +kernel))
private theorem p42043 : Nat.Prime 42043 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 2), (11, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p13 .nil))))) (by decide +kernel)
private theorem p123551 : Nat.Prime 123551 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (7, 1), (353, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p353 .nil)))) (by decide +kernel)
private theorem p10388909387 : Nat.Prime 10388909387 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (42043, 1), (123551, 1)]) (.cons p2 (.cons p42043 (.cons p123551 .nil))) (by decide +kernel)
private theorem p20873 : Nat.Prime 20873 :=
  certified_prime (a:=3) (f:=[(2, 3), (2609, 1)]) (.cons p2 (.cons p2609 .nil)) (by decide +kernel)
private theorem p10388909561 : Nat.Prime 10388909561 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 1), (23, 1), (541, 1), (20873, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p541 (.cons p20873 .nil))))) (by decide +kernel)
private theorem row25480 : Covered 25480 25481 :=
  one (certified_pair (j:=25480) (d:=87) p10388909387 p10388909561 (by decide +kernel))
private theorem p59359 : Nat.Prime 59359 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (13, 1), (761, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p761 .nil)))) (by decide +kernel)
private theorem p305580133 : Nat.Prime 305580133 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (11, 1), (13, 1), (59359, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p59359 .nil))))) (by decide +kernel)
private theorem p10389724523 : Nat.Prime 10389724523 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (17, 1), (305580133, 1)]) (.cons p2 (.cons p17 (.cons p305580133 .nil))) (by decide +kernel)
private theorem p1667 : Nat.Prime 1667 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (17, 1)]) (.cons p2 (.cons p7 (.cons p17 .nil))) (by decide +kernel)
private theorem p493433 : Nat.Prime 493433 :=
  certified_prime (a:=3) (f:=[(2, 3), (37, 1), (1667, 1)]) (.cons p2 (.cons p37 (.cons p1667 .nil))) (by decide +kernel)
private theorem p649357829 : Nat.Prime 649357829 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (47, 1), (493433, 1)]) (.cons p2 (.cons p7 (.cons p47 (.cons p493433 .nil)))) (by decide +kernel)
private theorem p1298715659 : Nat.Prime 1298715659 :=
  certified_prime (a:=2) (f:=[(2, 1), (649357829, 1)]) (.cons p2 (.cons p649357829 .nil)) (by decide +kernel)
private theorem p10389725273 : Nat.Prime 10389725273 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (1298715659, 1)]) (.cons p2 (.cons p1298715659 .nil)) (by decide +kernel)
private theorem row25481 : Covered 25481 25482 :=
  one (certified_pair (j:=25481) (d:=375) p10389724523 p10389725273 (by decide +kernel))
private theorem p6163 : Nat.Prime 6163 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p79 .nil)))) (by decide +kernel)
private theorem p591649 : Nat.Prime 591649 :=
  certified_prime (a:=13) (f:=[(2, 5), (3, 1), (6163, 1)]) (.cons p2 (.cons p3 (.cons p6163 .nil))) (by decide +kernel)
private theorem p10390539739 : Nat.Prime 10390539739 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (2927, 1), (591649, 1)]) (.cons p2 (.cons p3 (.cons p2927 (.cons p591649 .nil)))) (by decide +kernel)
private theorem p11597 : Nat.Prime 11597 :=
  certified_prime (a:=3) (f:=[(2, 2), (13, 1), (223, 1)]) (.cons p2 (.cons p13 (.cons p223 .nil))) (by decide +kernel)
private theorem p144313069 : Nat.Prime 144313069 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (17, 1), (61, 1), (11597, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p61 (.cons p11597 .nil))))) (by decide +kernel)
private theorem p10390540969 : Nat.Prime 10390540969 :=
  certified_prime_with_fuel (fuel:=34) (a:=17) (f:=[(2, 3), (3, 2), (144313069, 1)]) (.cons p2 (.cons p3 (.cons p144313069 .nil))) (by decide +kernel)
private theorem row25482 : Covered 25482 25483 :=
  one (certified_pair (j:=25482) (d:=615) p10390539739 p10390540969 (by decide +kernel))
private theorem p2467 : Nat.Prime 2467 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (137, 1)]) (.cons p2 (.cons p3 (.cons p137 .nil))) (by decide +kernel)
private theorem p291107 : Nat.Prime 291107 :=
  certified_prime (a:=2) (f:=[(2, 1), (59, 1), (2467, 1)]) (.cons p2 (.cons p59 (.cons p2467 .nil))) (by decide +kernel)
private theorem p10391355473 : Nat.Prime 10391355473 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (23, 1), (97, 1), (291107, 1)]) (.cons p2 (.cons p23 (.cons p97 (.cons p291107 .nil)))) (by decide +kernel)
private theorem p1007891 : Nat.Prime 1007891 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (13, 1), (7753, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p7753 .nil)))) (by decide +kernel)
private theorem p10391356211 : Nat.Prime 10391356211 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (1031, 1), (1007891, 1)]) (.cons p2 (.cons p5 (.cons p1031 (.cons p1007891 .nil)))) (by decide +kernel)
private theorem row25483 : Covered 25483 25484 :=
  one (certified_pair (j:=25483) (d:=369) p10391355473 p10391356211 (by decide +kernel))
private theorem p1181 : Nat.Prime 1181 :=
  certified_prime (a:=7) (f:=[(2, 2), (5, 1), (59, 1)]) (.cons p2 (.cons p5 (.cons p59 .nil))) (by decide +kernel)
private theorem p14173 : Nat.Prime 14173 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1181, 1)]) (.cons p2 (.cons p3 (.cons p1181 .nil))) (by decide +kernel)
private theorem p595267 : Nat.Prime 595267 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (14173, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p14173 .nil)))) (by decide +kernel)
private theorem p10392171287 : Nat.Prime 10392171287 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 1), (29, 1), (43, 1), (595267, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p43 (.cons p595267 .nil))))) (by decide +kernel)
private theorem p40829 : Nat.Prime 40829 :=
  certified_prime (a:=2) (f:=[(2, 2), (59, 1), (173, 1)]) (.cons p2 (.cons p59 (.cons p173 .nil))) (by decide +kernel)
private theorem p326633 : Nat.Prime 326633 :=
  certified_prime (a:=3) (f:=[(2, 3), (40829, 1)]) (.cons p2 (.cons p40829 .nil)) (by decide +kernel)
private theorem p653267 : Nat.Prime 653267 :=
  certified_prime (a:=2) (f:=[(2, 1), (326633, 1)]) (.cons p2 (.cons p326633 .nil)) (by decide +kernel)
private theorem p10392171437 : Nat.Prime 10392171437 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (41, 1), (97, 1), (653267, 1)]) (.cons p2 (.cons p41 (.cons p97 (.cons p653267 .nil)))) (by decide +kernel)
private theorem row25484 : Covered 25484 25485 :=
  one (certified_pair (j:=25484) (d:=75) p10392171287 p10392171437 (by decide +kernel))
private theorem p3491 : Nat.Prime 3491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (349, 1)]) (.cons p2 (.cons p5 (.cons p349 .nil))) (by decide +kernel)
private theorem p24809 : Nat.Prime 24809 :=
  certified_prime (a:=6) (f:=[(2, 3), (7, 1), (443, 1)]) (.cons p2 (.cons p7 (.cons p443 .nil))) (by decide +kernel)
private theorem p10392986281 : Nat.Prime 10392986281 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (3491, 1), (24809, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p3491 (.cons p24809 .nil))))) (by decide +kernel)
private theorem p69431 : Nat.Prime 69431 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (53, 1), (131, 1)]) (.cons p2 (.cons p5 (.cons p53 (.cons p131 .nil)))) (by decide +kernel)
private theorem p577388197 : Nat.Prime 577388197 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (7, 1), (11, 1), (69431, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p69431 .nil))))) (by decide +kernel)
private theorem p10392987547 : Nat.Prime 10392987547 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 2), (577388197, 1)]) (.cons p2 (.cons p3 (.cons p577388197 .nil))) (by decide +kernel)
private theorem row25485 : Covered 25485 25486 :=
  one (certified_pair (j:=25485) (d:=633) p10392986281 p10392987547 (by decide +kernel))
private theorem p10393802477 : Nat.Prime 10393802477 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (599, 1), (1223, 1), (3547, 1)]) (.cons p2 (.cons p599 (.cons p1223 (.cons p3547 .nil)))) (by decide +kernel)
private theorem p366521 : Nat.Prime 366521 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (7, 2), (11, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p17 .nil))))) (by decide +kernel)
private theorem p10393802519 : Nat.Prime 10393802519 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (11, 1), (1289, 1), (366521, 1)]) (.cons p2 (.cons p11 (.cons p1289 (.cons p366521 .nil)))) (by decide +kernel)
private theorem row25486 : Covered 25486 25487 :=
  one (certified_pair (j:=25486) (d:=21) p10393802477 p10393802519 (by decide +kernel))
private theorem p14389 : Nat.Prime 14389 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p109 .nil)))) (by decide +kernel)
private theorem p2474909 : Nat.Prime 2474909 :=
  certified_prime (a:=2) (f:=[(2, 2), (43, 1), (14389, 1)]) (.cons p2 (.cons p43 (.cons p14389 .nil))) (by decide +kernel)
private theorem p1039461781 : Nat.Prime 1039461781 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (2474909, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p2474909 .nil))))) (by decide +kernel)
private theorem p10394617811 : Nat.Prime 10394617811 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (5, 1), (1039461781, 1)]) (.cons p2 (.cons p5 (.cons p1039461781 .nil))) (by decide +kernel)
private theorem p166027 : Nat.Prime 166027 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (59, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p59 (.cons p67 .nil))))) (by decide +kernel)
private theorem p10394618417 : Nat.Prime 10394618417 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (7, 1), (13, 1), (43, 1), (166027, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p43 (.cons p166027 .nil))))) (by decide +kernel)
private theorem row25487 : Covered 25487 25488 :=
  one (certified_pair (j:=25487) (d:=303) p10394617811 p10394618417 (by decide +kernel))
private theorem p4513 : Nat.Prime 4513 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p10395433747 : Nat.Prime 10395433747 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 2), (73, 1), (1753, 1), (4513, 1)]) (.cons p2 (.cons p3 (.cons p73 (.cons p1753 (.cons p4513 .nil))))) (by decide +kernel)
private theorem p10395433777 : Nat.Prime 10395433777 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 4), (3, 1), (7, 1), (13, 1), (67, 1), (35521, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p67 (.cons p35521 .nil)))))) (by decide +kernel)
private theorem row25488 : Covered 25488 25489 :=
  one (certified_pair (j:=25488) (d:=15) p10395433747 p10395433777 (by decide +kernel))
private theorem p15823 : Nat.Prime 15823 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (293, 1)]) (.cons p2 (.cons p3 (.cons p293 .nil))) (by decide +kernel)
private theorem p10396248983 : Nat.Prime 10396248983 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 1), (71, 1), (661, 1), (15823, 1)]) (.cons p2 (.cons p7 (.cons p71 (.cons p661 (.cons p15823 .nil))))) (by decide +kernel)
private theorem p42451 : Nat.Prime 42451 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (283, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p283 .nil)))) (by decide +kernel)
private theorem p10396249901 : Nat.Prime 10396249901 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 2), (31, 1), (79, 1), (42451, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p79 (.cons p42451 .nil))))) (by decide +kernel)
private theorem row25489 : Covered 25489 25490 :=
  one (certified_pair (j:=25489) (d:=459) p10396248983 p10396249901 (by decide +kernel))
private theorem p7919 : Nat.Prime 7919 :=
  certified_prime (a:=7) (f:=[(2, 1), (37, 1), (107, 1)]) (.cons p2 (.cons p37 (.cons p107 .nil))) (by decide +kernel)
private theorem p237571 : Nat.Prime 237571 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (7919, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7919 .nil)))) (by decide +kernel)
private theorem p1425427 : Nat.Prime 1425427 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (237571, 1)]) (.cons p2 (.cons p3 (.cons p237571 .nil))) (by decide +kernel)
private theorem p10397064539 : Nat.Prime 10397064539 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (521, 1), (1425427, 1)]) (.cons p2 (.cons p7 (.cons p521 (.cons p1425427 .nil)))) (by decide +kernel)
private theorem p165833 : Nat.Prime 165833 :=
  certified_prime (a:=3) (f:=[(2, 3), (19, 1), (1091, 1)]) (.cons p2 (.cons p19 (.cons p1091 .nil))) (by decide +kernel)
private theorem p10397065769 : Nat.Prime 10397065769 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (17, 1), (461, 1), (165833, 1)]) (.cons p2 (.cons p17 (.cons p461 (.cons p165833 .nil)))) (by decide +kernel)
private theorem row25490 : Covered 25490 25491 :=
  one (certified_pair (j:=25490) (d:=615) p10397064539 p10397065769 (by decide +kernel))
private theorem p7649 : Nat.Prime 7649 :=
  certified_prime (a:=3) (f:=[(2, 5), (239, 1)]) (.cons p2 (.cons p239 .nil)) (by decide +kernel)
private theorem p15299 : Nat.Prime 15299 :=
  certified_prime (a:=2) (f:=[(2, 1), (7649, 1)]) (.cons p2 (.cons p7649 .nil)) (by decide +kernel)
private theorem p2662027 : Nat.Prime 2662027 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (29, 1), (15299, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p15299 .nil)))) (by decide +kernel)
private theorem p10397877463 : Nat.Prime 10397877463 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (3, 2), (7, 1), (31, 1), (2662027, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 (.cons p2662027 .nil))))) (by decide +kernel)
private theorem p6793 : Nat.Prime 6793 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (283, 1)]) (.cons p2 (.cons p3 (.cons p283 .nil))) (by decide +kernel)
private theorem p353237 : Nat.Prime 353237 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (6793, 1)]) (.cons p2 (.cons p13 (.cons p6793 .nil))) (by decide +kernel)
private theorem p10397884333 : Nat.Prime 10397884333 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 2), (3, 1), (11, 1), (223, 1), (353237, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p223 (.cons p353237 .nil))))) (by decide +kernel)
private theorem row25491 : Covered 25491 25492 :=
  one (certified_pair (j:=25491) (d:=3435) p10397877463 p10397884333 (by decide +kernel))
private theorem p2287 : Nat.Prime 2287 :=
  certified_prime (a:=19) (f:=[(2, 1), (3, 2), (127, 1)]) (.cons p2 (.cons p3 (.cons p127 .nil))) (by decide +kernel)
private theorem p5741 : Nat.Prime 5741 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (41, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p41 .nil)))) (by decide +kernel)
private theorem p78778003 : Nat.Prime 78778003 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (2287, 1), (5741, 1)]) (.cons p2 (.cons p3 (.cons p2287 (.cons p5741 .nil)))) (by decide +kernel)
private theorem p472668019 : Nat.Prime 472668019 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (78778003, 1)]) (.cons p2 (.cons p3 (.cons p78778003 .nil))) (by decide +kernel)
private theorem p10398696419 : Nat.Prime 10398696419 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (11, 1), (472668019, 1)]) (.cons p2 (.cons p11 (.cons p472668019 .nil))) (by decide +kernel)
private theorem p32561 : Nat.Prime 32561 :=
  certified_prime (a:=6) (f:=[(2, 4), (5, 1), (11, 1), (37, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p37 .nil)))) (by decide +kernel)
private theorem p651221 : Nat.Prime 651221 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (32561, 1)]) (.cons p2 (.cons p5 (.cons p32561 .nil))) (by decide +kernel)
private theorem p10398696929 : Nat.Prime 10398696929 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (499, 1), (651221, 1)]) (.cons p2 (.cons p499 (.cons p651221 .nil))) (by decide +kernel)
private theorem row25492 : Covered 25492 25493 :=
  one (certified_pair (j:=25492) (d:=255) p10398696419 p10398696929 (by decide +kernel))
private theorem p140477 : Nat.Prime 140477 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (29, 1), (173, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p173 .nil)))) (by decide +kernel)
private theorem p10399512311 : Nat.Prime 10399512311 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 1), (5, 1), (11, 1), (673, 1), (140477, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p673 (.cons p140477 .nil))))) (by decide +kernel)
private theorem p54163 : Nat.Prime 54163 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (17, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p59 .nil)))) (by decide +kernel)
private theorem p10399512653 : Nat.Prime 10399512653 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (23, 1), (2087, 1), (54163, 1)]) (.cons p2 (.cons p23 (.cons p2087 (.cons p54163 .nil)))) (by decide +kernel)
private theorem row25493 : Covered 25493 25494 :=
  one (certified_pair (j:=25493) (d:=171) p10399512311 p10399512653 (by decide +kernel))
private theorem p173338801 : Nat.Prime 173338801 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 2), (17, 1), (29, 1), (293, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p29 (.cons p293 .nil)))))) (by decide +kernel)
private theorem p10400328061 : Nat.Prime 10400328061 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (173338801, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p173338801 .nil)))) (by decide +kernel)
private theorem p4751 : Nat.Prime 4751 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 3), (19, 1)]) (.cons p2 (.cons p5 (.cons p19 .nil))) (by decide +kernel)
private theorem p1303 : Nat.Prime 1303 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (7, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 .nil)))) (by decide +kernel)
private theorem p52121 : Nat.Prime 52121 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (1303, 1)]) (.cons p2 (.cons p5 (.cons p1303 .nil))) (by decide +kernel)
private theorem p10400328583 : Nat.Prime 10400328583 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (4751, 1), (52121, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p4751 (.cons p52121 .nil))))) (by decide +kernel)
private theorem row25494 : Covered 25494 25495 :=
  one (certified_pair (j:=25494) (d:=261) p10400328061 p10400328583 (by decide +kernel))
private theorem p21061 : Nat.Prime 21061 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 4), (5, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p246929 : Nat.Prime 246929 :=
  certified_prime (a:=3) (f:=[(2, 4), (11, 1), (23, 1), (61, 1)]) (.cons p2 (.cons p11 (.cons p23 (.cons p61 .nil)))) (by decide +kernel)
private theorem p10401143339 : Nat.Prime 10401143339 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (21061, 1), (246929, 1)]) (.cons p2 (.cons p21061 (.cons p246929 .nil))) (by decide +kernel)
private theorem p5991443 : Nat.Prime 5991443 :=
  certified_prime (a:=2) (f:=[(2, 1), (1009, 1), (2969, 1)]) (.cons p2 (.cons p1009 (.cons p2969 .nil))) (by decide +kernel)
private theorem p10401145049 : Nat.Prime 10401145049 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (7, 1), (31, 1), (5991443, 1)]) (.cons p2 (.cons p7 (.cons p31 (.cons p5991443 .nil)))) (by decide +kernel)
private theorem row25495 : Covered 25495 25496 :=
  one (certified_pair (j:=25495) (d:=855) p10401143339 p10401145049 (by decide +kernel))
private theorem p18133 : Nat.Prime 18133 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (1511, 1)]) (.cons p2 (.cons p3 (.cons p1511 .nil))) (by decide +kernel)
private theorem p2600489797 : Nat.Prime 2600489797 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (17, 1), (19, 1), (37, 1), (18133, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p19 (.cons p37 (.cons p18133 .nil)))))) (by decide +kernel)
private theorem p10401959189 : Nat.Prime 10401959189 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (2600489797, 1)]) (.cons p2 (.cons p2600489797 .nil)) (by decide +kernel)
private theorem p10401961007 : Nat.Prime 10401961007 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (41, 1), (179, 1), (367, 1), (1931, 1)]) (.cons p2 (.cons p41 (.cons p179 (.cons p367 (.cons p1931 .nil))))) (by decide +kernel)
private theorem row25496 : Covered 25496 25497 :=
  one (certified_pair (j:=25496) (d:=909) p10401959189 p10401961007 (by decide +kernel))
private theorem p4129 : Nat.Prime 4129 :=
  certified_prime (a:=13) (f:=[(2, 5), (3, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p43 .nil))) (by decide +kernel)
private theorem p139969 : Nat.Prime 139969 :=
  certified_prime (a:=13) (f:=[(2, 6), (3, 7)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p10402776019 : Nat.Prime 10402776019 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 2), (4129, 1), (139969, 1)]) (.cons p2 (.cons p3 (.cons p4129 (.cons p139969 .nil)))) (by decide +kernel)
private theorem p14407 : Nat.Prime 14407 :=
  certified_prime (a:=19) (f:=[(2, 1), (3, 1), (7, 4)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p10402776049 : Nat.Prime 10402776049 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 4), (3, 1), (7, 2), (307, 1), (14407, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p307 (.cons p14407 .nil))))) (by decide +kernel)
private theorem row25497 : Covered 25497 25498 :=
  one (certified_pair (j:=25497) (d:=15) p10402776019 p10402776049 (by decide +kernel))
private theorem p1061591 : Nat.Prime 1061591 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (53, 1), (2003, 1)]) (.cons p2 (.cons p5 (.cons p53 (.cons p2003 .nil)))) (by decide +kernel)
private theorem p10403591801 : Nat.Prime 10403591801 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 3), (5, 2), (7, 2), (1061591, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p1061591 .nil)))) (by decide +kernel)
private theorem p4397 : Nat.Prime 4397 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (157, 1)]) (.cons p2 (.cons p7 (.cons p157 .nil))) (by decide +kernel)
private theorem p1183033 : Nat.Prime 1183033 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (5477, 1)]) (.cons p2 (.cons p3 (.cons p5477 .nil))) (by decide +kernel)
private theorem p10403592203 : Nat.Prime 10403592203 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (4397, 1), (1183033, 1)]) (.cons p2 (.cons p4397 (.cons p1183033 .nil))) (by decide +kernel)
private theorem row25498 : Covered 25498 25499 :=
  one (certified_pair (j:=25498) (d:=201) p10403591801 p10403592203 (by decide +kernel))
private theorem p108533 : Nat.Prime 108533 :=
  certified_prime (a:=2) (f:=[(2, 2), (43, 1), (631, 1)]) (.cons p2 (.cons p43 (.cons p631 .nil))) (by decide +kernel)
private theorem p10404407513 : Nat.Prime 10404407513 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (23, 1), (521, 1), (108533, 1)]) (.cons p2 (.cons p23 (.cons p521 (.cons p108533 .nil)))) (by decide +kernel)
private theorem p6841 : Nat.Prime 6841 :=
  certified_prime (a:=22) (f:=[(2, 3), (3, 2), (5, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p21727 : Nat.Prime 21727 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (17, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p71 .nil)))) (by decide +kernel)
private theorem p10404408491 : Nat.Prime 10404408491 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (6841, 1), (21727, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p6841 (.cons p21727 .nil))))) (by decide +kernel)
private theorem row25499 : Covered 25499 25500 :=
  one (certified_pair (j:=25499) (d:=489) p10404407513 p10404408491 (by decide +kernel))
private theorem p601319 : Nat.Prime 601319 :=
  certified_prime (a:=11) (f:=[(2, 1), (47, 1), (6397, 1)]) (.cons p2 (.cons p47 (.cons p6397 .nil))) (by decide +kernel)
private theorem p10405223977 : Nat.Prime 10405223977 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 3), (3, 1), (7, 1), (103, 1), (601319, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p103 (.cons p601319 .nil))))) (by decide +kernel)
private theorem p310789 : Nat.Prime 310789 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (89, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p89 (.cons p97 .nil)))) (by decide +kernel)
private theorem p1243157 : Nat.Prime 1243157 :=
  certified_prime (a:=2) (f:=[(2, 2), (310789, 1)]) (.cons p2 (.cons p310789 .nil)) (by decide +kernel)
private theorem p10405224091 : Nat.Prime 10405224091 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 3), (5, 1), (31, 1), (1243157, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 (.cons p1243157 .nil))))) (by decide +kernel)
private theorem row25500 : Covered 25500 25501 :=
  one (certified_pair (j:=25500) (d:=57) p10405223977 p10405224091 (by decide +kernel))
private theorem p65381 : Nat.Prime 65381 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (7, 1), (467, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p467 .nil)))) (by decide +kernel)
private theorem p113109131 : Nat.Prime 113109131 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (173, 1), (65381, 1)]) (.cons p2 (.cons p5 (.cons p173 (.cons p65381 .nil)))) (by decide +kernel)
private theorem p10406040053 : Nat.Prime 10406040053 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (23, 1), (113109131, 1)]) (.cons p2 (.cons p23 (.cons p113109131 .nil))) (by decide +kernel)
private theorem p203569 : Nat.Prime 203569 :=
  certified_prime (a:=17) (f:=[(2, 4), (3, 1), (4241, 1)]) (.cons p2 (.cons p3 (.cons p4241 .nil))) (by decide +kernel)
private theorem p10406040143 : Nat.Prime 10406040143 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (61, 1), (419, 1), (203569, 1)]) (.cons p2 (.cons p61 (.cons p419 (.cons p203569 .nil)))) (by decide +kernel)
private theorem row25501 : Covered 25501 25502 :=
  one (certified_pair (j:=25501) (d:=45) p10406040053 p10406040143 (by decide +kernel))
private theorem p18127 : Nat.Prime 18127 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (19, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p53 .nil)))) (by decide +kernel)
private theorem p143527 : Nat.Prime 143527 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (19, 1), (1259, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p1259 .nil)))) (by decide +kernel)
private theorem p10406855717 : Nat.Prime 10406855717 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (18127, 1), (143527, 1)]) (.cons p2 (.cons p18127 (.cons p143527 .nil))) (by decide +kernel)
private theorem p10993 : Nat.Prime 10993 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (229, 1)]) (.cons p2 (.cons p3 (.cons p229 .nil))) (by decide +kernel)
private theorem p3034069 : Nat.Prime 3034069 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (23, 1), (10993, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p10993 .nil)))) (by decide +kernel)
private theorem p10406856671 : Nat.Prime 10406856671 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (7, 3), (3034069, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p3034069 .nil)))) (by decide +kernel)
private theorem row25502 : Covered 25502 25503 :=
  one (certified_pair (j:=25502) (d:=477) p10406855717 p10406856671 (by decide +kernel))
private theorem p4133 : Nat.Prime 4133 :=
  certified_prime (a:=2) (f:=[(2, 2), (1033, 1)]) (.cons p2 (.cons p1033 .nil)) (by decide +kernel)
private theorem p10026659 : Nat.Prime 10026659 :=
  certified_prime (a:=2) (f:=[(2, 1), (1213, 1), (4133, 1)]) (.cons p2 (.cons p1213 (.cons p4133 .nil))) (by decide +kernel)
private theorem p10407672043 : Nat.Prime 10407672043 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (173, 1), (10026659, 1)]) (.cons p2 (.cons p3 (.cons p173 (.cons p10026659 .nil)))) (by decide +kernel)
private theorem p10407672601 : Nat.Prime 10407672601 :=
  certified_prime_with_fuel (fuel:=34) (a:=29) (f:=[(2, 3), (3, 1), (5, 2), (13, 1), (397, 1), (3361, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p397 (.cons p3361 .nil)))))) (by decide +kernel)
private theorem row25503 : Covered 25503 25504 :=
  one (certified_pair (j:=25503) (d:=279) p10407672043 p10407672601 (by decide +kernel))
private theorem p6257 : Nat.Prime 6257 :=
  certified_prime (a:=3) (f:=[(2, 4), (17, 1), (23, 1)]) (.cons p2 (.cons p17 (.cons p23 .nil))) (by decide +kernel)
private theorem p237767 : Nat.Prime 237767 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (6257, 1)]) (.cons p2 (.cons p19 (.cons p6257 .nil))) (by decide +kernel)
private theorem p325265257 : Nat.Prime 325265257 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (19, 1), (237767, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p237767 .nil)))) (by decide +kernel)
private theorem p5204244113 : Nat.Prime 5204244113 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (325265257, 1)]) (.cons p2 (.cons p325265257 .nil)) (by decide +kernel)
private theorem p10408488227 : Nat.Prime 10408488227 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5204244113, 1)]) (.cons p2 (.cons p5204244113 .nil)) (by decide +kernel)
private theorem p132437 : Nat.Prime 132437 :=
  certified_prime (a:=2) (f:=[(2, 2), (113, 1), (293, 1)]) (.cons p2 (.cons p113 (.cons p293 .nil))) (by decide +kernel)
private theorem p325265273 : Nat.Prime 325265273 :=
  certified_prime (a:=3) (f:=[(2, 3), (307, 1), (132437, 1)]) (.cons p2 (.cons p307 (.cons p132437 .nil))) (by decide +kernel)
private theorem p10408488737 : Nat.Prime 10408488737 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (325265273, 1)]) (.cons p2 (.cons p325265273 .nil)) (by decide +kernel)
private theorem row25504 : Covered 25504 25505 :=
  one (certified_pair (j:=25504) (d:=255) p10408488227 p10408488737 (by decide +kernel))
private theorem p361033 : Nat.Prime 361033 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (7, 2), (307, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p307 .nil)))) (by decide +kernel)
private theorem p49100489 : Nat.Prime 49100489 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (361033, 1)]) (.cons p2 (.cons p17 (.cons p361033 .nil))) (by decide +kernel)
private theorem p10409303669 : Nat.Prime 10409303669 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (53, 1), (49100489, 1)]) (.cons p2 (.cons p53 (.cons p49100489 .nil))) (by decide +kernel)
private theorem p5233 : Nat.Prime 5233 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p109 .nil))) (by decide +kernel)
private theorem p497291 : Nat.Prime 497291 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (223, 2)]) (.cons p2 (.cons p5 (.cons p223 .nil))) (by decide +kernel)
private theorem p994583 : Nat.Prime 994583 :=
  certified_prime (a:=5) (f:=[(2, 1), (497291, 1)]) (.cons p2 (.cons p497291 .nil)) (by decide +kernel)
private theorem p10409305679 : Nat.Prime 10409305679 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (5233, 1), (994583, 1)]) (.cons p2 (.cons p5233 (.cons p994583 .nil))) (by decide +kernel)
private theorem row25505 : Covered 25505 25506 :=
  one (certified_pair (j:=25505) (d:=1005) p10409303669 p10409305679 (by decide +kernel))
private theorem p1103 : Nat.Prime 1103 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (29, 1)]) (.cons p2 (.cons p19 (.cons p29 .nil))) (by decide +kernel)
private theorem p6869 : Nat.Prime 6869 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (101, 1)]) (.cons p2 (.cons p17 (.cons p101 .nil))) (by decide +kernel)
private theorem p10410120619 : Nat.Prime 10410120619 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (229, 1), (1103, 1), (6869, 1)]) (.cons p2 (.cons p3 (.cons p229 (.cons p1103 (.cons p6869 .nil))))) (by decide +kernel)
private theorem p4766539 : Nat.Prime 4766539 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (113489, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p113489 .nil)))) (by decide +kernel)
private theorem p10410121177 : Nat.Prime 10410121177 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (3, 1), (7, 1), (13, 1), (4766539, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p4766539 .nil))))) (by decide +kernel)
private theorem row25506 : Covered 25506 25507 :=
  one (certified_pair (j:=25506) (d:=279) p10410120619 p10410121177 (by decide +kernel))
private theorem p10410937001 : Nat.Prime 10410937001 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 3), (1783, 1), (5839, 1)]) (.cons p2 (.cons p5 (.cons p1783 (.cons p5839 .nil)))) (by decide +kernel)
private theorem p71387 : Nat.Prime 71387 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (5099, 1)]) (.cons p2 (.cons p7 (.cons p5099 .nil))) (by decide +kernel)
private theorem p10410937307 : Nat.Prime 10410937307 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (11, 1), (947, 1), (71387, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p947 (.cons p71387 .nil))))) (by decide +kernel)
private theorem row25507 : Covered 25507 25508 :=
  one (certified_pair (j:=25507) (d:=153) p10410937001 p10410937307 (by decide +kernel))
private theorem p3671281 : Nat.Prime 3671281 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 2), (5, 1), (5099, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p5099 .nil)))) (by decide +kernel)
private theorem p10411752917 : Nat.Prime 10411752917 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (709, 1), (3671281, 1)]) (.cons p2 (.cons p709 (.cons p3671281 .nil))) (by decide +kernel)
private theorem p1381 : Nat.Prime 1381 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 .nil)))) (by decide +kernel)
private theorem p47717 : Nat.Prime 47717 :=
  certified_prime (a:=2) (f:=[(2, 2), (79, 1), (151, 1)]) (.cons p2 (.cons p79 (.cons p151 .nil))) (by decide +kernel)
private theorem p10411753967 : Nat.Prime 10411753967 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (79, 1), (1381, 1), (47717, 1)]) (.cons p2 (.cons p79 (.cons p1381 (.cons p47717 .nil)))) (by decide +kernel)
private theorem row25508 : Covered 25508 25509 :=
  one (certified_pair (j:=25508) (d:=525) p10411752917 p10411753967 (by decide +kernel))
private theorem p14461901 : Nat.Prime 14461901 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (17, 1), (47, 1), (181, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p47 (.cons p181 .nil))))) (by decide +kernel)
private theorem p10412568721 : Nat.Prime 10412568721 :=
  certified_prime_with_fuel (fuel:=34) (a:=17) (f:=[(2, 4), (3, 2), (5, 1), (14461901, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p14461901 .nil)))) (by decide +kernel)
private theorem p1523 : Nat.Prime 1523 :=
  certified_prime (a:=2) (f:=[(2, 1), (761, 1)]) (.cons p2 (.cons p761 .nil)) (by decide +kernel)
private theorem p7112411 : Nat.Prime 7112411 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (467, 1), (1523, 1)]) (.cons p2 (.cons p5 (.cons p467 (.cons p1523 .nil)))) (by decide +kernel)
private theorem p14224823 : Nat.Prime 14224823 :=
  certified_prime (a:=5) (f:=[(2, 1), (7112411, 1)]) (.cons p2 (.cons p7112411 .nil)) (by decide +kernel)
private theorem p28449647 : Nat.Prime 28449647 :=
  certified_prime (a:=5) (f:=[(2, 1), (14224823, 1)]) (.cons p2 (.cons p14224823 .nil)) (by decide +kernel)
private theorem p10412570803 : Nat.Prime 10412570803 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (61, 1), (28449647, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p28449647 .nil)))) (by decide +kernel)
private theorem row25509 : Covered 25509 25510 :=
  one (certified_pair (j:=25509) (d:=1041) p10412568721 p10412570803 (by decide +kernel))
private theorem p333271 : Nat.Prime 333271 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (5, 1), (7, 1), (23, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p23 .nil))))) (by decide +kernel)
private theorem p10413385667 : Nat.Prime 10413385667 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (17, 1), (919, 1), (333271, 1)]) (.cons p2 (.cons p17 (.cons p919 (.cons p333271 .nil)))) (by decide +kernel)
private theorem p6563 : Nat.Prime 6563 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (193, 1)]) (.cons p2 (.cons p17 (.cons p193 .nil))) (by decide +kernel)
private theorem p13127 : Nat.Prime 13127 :=
  certified_prime (a:=5) (f:=[(2, 1), (6563, 1)]) (.cons p2 (.cons p6563 .nil)) (by decide +kernel)
private theorem p10413386561 : Nat.Prime 10413386561 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 6), (5, 1), (37, 1), (67, 1), (13127, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p67 (.cons p13127 .nil))))) (by decide +kernel)
private theorem row25510 : Covered 25510 25511 :=
  one (certified_pair (j:=25510) (d:=447) p10413385667 p10413386561 (by decide +kernel))
private theorem p3701 : Nat.Prime 3701 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (37, 1)]) (.cons p2 (.cons p5 (.cons p37 .nil))) (by decide +kernel)
private theorem p4226543 : Nat.Prime 4226543 :=
  certified_prime (a:=5) (f:=[(2, 1), (571, 1), (3701, 1)]) (.cons p2 (.cons p571 (.cons p3701 .nil))) (by decide +kernel)
private theorem p185967893 : Nat.Prime 185967893 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (4226543, 1)]) (.cons p2 (.cons p11 (.cons p4226543 .nil))) (by decide +kernel)
private theorem p10414202009 : Nat.Prime 10414202009 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (7, 1), (185967893, 1)]) (.cons p2 (.cons p7 (.cons p185967893 .nil))) (by decide +kernel)
private theorem p8353 : Nat.Prime 8353 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 2), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p56671 : Nat.Prime 56671 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (1889, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1889 .nil)))) (by decide +kernel)
private theorem p10414202987 : Nat.Prime 10414202987 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (11, 1), (8353, 1), (56671, 1)]) (.cons p2 (.cons p11 (.cons p8353 (.cons p56671 .nil)))) (by decide +kernel)
private theorem row25511 : Covered 25511 25512 :=
  one (certified_pair (j:=25511) (d:=489) p10414202009 p10414202987 (by decide +kernel))
private theorem p10415018041 : Nat.Prime 10415018041 :=
  certified_prime_with_fuel (fuel:=34) (a:=67) (f:=[(2, 3), (3, 1), (5, 1), (7, 1), (17, 1), (73, 1), (97, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p17 (.cons p73 (.cons p97 (.cons p103 .nil)))))))) (by decide +kernel)
private theorem p1171 : Nat.Prime 1171 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p17895223 : Nat.Prime 17895223 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (283, 1), (1171, 1)]) (.cons p2 (.cons p3 (.cons p283 (.cons p1171 .nil)))) (by decide +kernel)
private theorem p10415019787 : Nat.Prime 10415019787 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (97, 1), (17895223, 1)]) (.cons p2 (.cons p3 (.cons p97 (.cons p17895223 .nil)))) (by decide +kernel)
private theorem row25512 : Covered 25512 25513 :=
  one (certified_pair (j:=25512) (d:=873) p10415018041 p10415019787 (by decide +kernel))
private theorem p159361 : Nat.Prime 159361 :=
  certified_prime (a:=7) (f:=[(2, 7), (3, 1), (5, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p83 .nil)))) (by decide +kernel)
private theorem p520791749 : Nat.Prime 520791749 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (43, 1), (159361, 1)]) (.cons p2 (.cons p19 (.cons p43 (.cons p159361 .nil)))) (by decide +kernel)
private theorem p10415834981 : Nat.Prime 10415834981 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 2), (5, 1), (520791749, 1)]) (.cons p2 (.cons p5 (.cons p520791749 .nil))) (by decide +kernel)
private theorem p1263751 : Nat.Prime 1263751 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 4), (337, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p337 .nil)))) (by decide +kernel)
private theorem p10415835743 : Nat.Prime 10415835743 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (13, 1), (317, 1), (1263751, 1)]) (.cons p2 (.cons p13 (.cons p317 (.cons p1263751 .nil)))) (by decide +kernel)
private theorem row25513 : Covered 25513 25514 :=
  one (certified_pair (j:=25513) (d:=381) p10415834981 p10415835743 (by decide +kernel))
private theorem p10416651701 : Nat.Prime 10416651701 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 2), (7, 1), (13, 1), (23, 1), (157, 1), (317, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p23 (.cons p157 (.cons p317 .nil))))))) (by decide +kernel)
private theorem p2203 : Nat.Prime 2203 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (367, 1)]) (.cons p2 (.cons p3 (.cons p367 .nil))) (by decide +kernel)
private theorem p10416651983 : Nat.Prime 10416651983 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 1), (11, 1), (197, 1), (1091, 1), (2203, 1)]) (.cons p2 (.cons p11 (.cons p197 (.cons p1091 (.cons p2203 .nil))))) (by decide +kernel)
private theorem row25514 : Covered 25514 25515 :=
  one (certified_pair (j:=25514) (d:=141) p10416651701 p10416651983 (by decide +kernel))
private theorem p54979 : Nat.Prime 54979 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 2), (11, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p17 .nil))))) (by decide +kernel)
private theorem p219917 : Nat.Prime 219917 :=
  certified_prime (a:=2) (f:=[(2, 2), (54979, 1)]) (.cons p2 (.cons p54979 .nil)) (by decide +kernel)
private theorem p10417468291 : Nat.Prime 10417468291 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (1579, 1), (219917, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1579 (.cons p219917 .nil))))) (by decide +kernel)
private theorem p3391103 : Nat.Prime 3391103 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (13, 1), (71, 1), (167, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p71 (.cons p167 .nil))))) (by decide +kernel)
private theorem p10417468417 : Nat.Prime 10417468417 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 10), (3, 1), (3391103, 1)]) (.cons p2 (.cons p3 (.cons p3391103 .nil))) (by decide +kernel)
private theorem row25515 : Covered 25515 25516 :=
  one (certified_pair (j:=25515) (d:=63) p10417468291 p10417468417 (by decide +kernel))
private theorem p93020399 : Nat.Prime 93020399 :=
  certified_prime (a:=17) (f:=[(2, 1), (31, 1), (823, 1), (1823, 1)]) (.cons p2 (.cons p31 (.cons p823 (.cons p1823 .nil)))) (by decide +kernel)
private theorem p744163193 : Nat.Prime 744163193 :=
  certified_prime (a:=3) (f:=[(2, 3), (93020399, 1)]) (.cons p2 (.cons p93020399 .nil)) (by decide +kernel)
private theorem p10418284703 : Nat.Prime 10418284703 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 1), (744163193, 1)]) (.cons p2 (.cons p7 (.cons p744163193 .nil))) (by decide +kernel)
private theorem p36174601 : Nat.Prime 36174601 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 4), (5, 2), (7, 1), (11, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p29 .nil)))))) (by decide +kernel)
private theorem p2604571273 : Nat.Prime 2604571273 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (36174601, 1)]) (.cons p2 (.cons p3 (.cons p36174601 .nil))) (by decide +kernel)
private theorem p10418285093 : Nat.Prime 10418285093 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (2604571273, 1)]) (.cons p2 (.cons p2604571273 .nil)) (by decide +kernel)
private theorem row25516 : Covered 25516 25517 :=
  one (certified_pair (j:=25516) (d:=195) p10418284703 p10418285093 (by decide +kernel))
private theorem p1871 : Nat.Prime 1871 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (11, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p17 .nil)))) (by decide +kernel)
private theorem p89809 : Nat.Prime 89809 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (1871, 1)]) (.cons p2 (.cons p3 (.cons p1871 .nil))) (by decide +kernel)
private theorem p10419101327 : Nat.Prime 10419101327 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (19, 1), (43, 1), (71, 1), (89809, 1)]) (.cons p2 (.cons p19 (.cons p43 (.cons p71 (.cons p89809 .nil))))) (by decide +kernel)
private theorem p13023877 : Nat.Prime 13023877 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1021, 1), (1063, 1)]) (.cons p2 (.cons p3 (.cons p1021 (.cons p1063 .nil)))) (by decide +kernel)
private theorem p520955081 : Nat.Prime 520955081 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (13023877, 1)]) (.cons p2 (.cons p5 (.cons p13023877 .nil))) (by decide +kernel)
private theorem p10419101621 : Nat.Prime 10419101621 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 2), (5, 1), (520955081, 1)]) (.cons p2 (.cons p5 (.cons p520955081 .nil))) (by decide +kernel)
private theorem row25517 : Covered 25517 25518 :=
  one (certified_pair (j:=25517) (d:=147) p10419101327 p10419101621 (by decide +kernel))
private theorem p84521 : Nat.Prime 84521 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (2113, 1)]) (.cons p2 (.cons p5 (.cons p2113 .nil))) (by decide +kernel)
private theorem p10419917923 : Nat.Prime 10419917923 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 4), (761, 1), (84521, 1)]) (.cons p2 (.cons p3 (.cons p761 (.cons p84521 .nil)))) (by decide +kernel)
private theorem p10419918241 : Nat.Prime 10419918241 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 5), (3, 1), (5, 1), (43, 1), (167, 1), (3023, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43 (.cons p167 (.cons p3023 .nil)))))) (by decide +kernel)
private theorem row25518 : Covered 25518 25519 :=
  one (certified_pair (j:=25518) (d:=159) p10419917923 p10419918241 (by decide +kernel))
private theorem p4877 : Nat.Prime 4877 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 1), (53, 1)]) (.cons p2 (.cons p23 (.cons p53 .nil))) (by decide +kernel)
private theorem p10420734671 : Nat.Prime 10420734671 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (73, 1), (2927, 1), (4877, 1)]) (.cons p2 (.cons p5 (.cons p73 (.cons p2927 (.cons p4877 .nil))))) (by decide +kernel)
private theorem p3907 : Nat.Prime 3907 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 .nil)))) (by decide +kernel)
private theorem p95257 : Nat.Prime 95257 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 5), (7, 2)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p10420734773 : Nat.Prime 10420734773 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (3907, 1), (95257, 1)]) (.cons p2 (.cons p7 (.cons p3907 (.cons p95257 .nil)))) (by decide +kernel)
private theorem row25519 : Covered 25519 25520 :=
  one (certified_pair (j:=25519) (d:=51) p10420734671 p10420734773 (by decide +kernel))
private theorem p64489 : Nat.Prime 64489 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (2687, 1)]) (.cons p2 (.cons p3 (.cons p2687 .nil))) (by decide +kernel)
private theorem p10421551379 : Nat.Prime 10421551379 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 2), (17, 1), (97, 1), (64489, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p97 (.cons p64489 .nil))))) (by decide +kernel)
private theorem p651346963 : Nat.Prime 651346963 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (47, 1), (181, 1), (1823, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p47 (.cons p181 (.cons p1823 .nil)))))) (by decide +kernel)
private theorem p10421551409 : Nat.Prime 10421551409 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (651346963, 1)]) (.cons p2 (.cons p651346963 .nil)) (by decide +kernel)
private theorem row25520 : Covered 25520 25521 :=
  one (certified_pair (j:=25520) (d:=15) p10421551379 p10421551409 (by decide +kernel))
private theorem p5303 : Nat.Prime 5303 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (241, 1)]) (.cons p2 (.cons p11 (.cons p241 .nil))) (by decide +kernel)
private theorem p163781 : Nat.Prime 163781 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (19, 1), (431, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p431 .nil)))) (by decide +kernel)
private theorem p10422367717 : Nat.Prime 10422367717 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 2), (3, 1), (5303, 1), (163781, 1)]) (.cons p2 (.cons p3 (.cons p5303 (.cons p163781 .nil)))) (by decide +kernel)
private theorem p1826563 : Nat.Prime 1826563 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (293, 1), (1039, 1)]) (.cons p2 (.cons p3 (.cons p293 (.cons p1039 .nil)))) (by decide +kernel)
private theorem p10422368479 : Nat.Prime 10422368479 :=
  certified_prime_with_fuel (fuel:=34) (a:=15) (f:=[(2, 1), (3, 2), (317, 1), (1826563, 1)]) (.cons p2 (.cons p3 (.cons p317 (.cons p1826563 .nil)))) (by decide +kernel)
private theorem row25521 : Covered 25521 25522 :=
  one (certified_pair (j:=25521) (d:=381) p10422367717 p10422368479 (by decide +kernel))
private theorem p224977 : Nat.Prime 224977 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (43, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p109 .nil)))) (by decide +kernel)
private theorem p10423184411 : Nat.Prime 10423184411 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (41, 1), (113, 1), (224977, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p113 (.cons p224977 .nil))))) (by decide +kernel)
private theorem p118445287 : Nat.Prime 118445287 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (61, 1), (109, 1), (2969, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p109 (.cons p2969 .nil))))) (by decide +kernel)
private theorem p10423185257 : Nat.Prime 10423185257 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (11, 1), (118445287, 1)]) (.cons p2 (.cons p11 (.cons p118445287 .nil))) (by decide +kernel)
private theorem row25522 : Covered 25522 25523 :=
  one (certified_pair (j:=25522) (d:=423) p10423184411 p10423185257 (by decide +kernel))
private theorem p516193 : Nat.Prime 516193 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (19, 1), (283, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p283 .nil)))) (by decide +kernel)
private theorem p10424001443 : Nat.Prime 10424001443 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (23, 1), (439, 1), (516193, 1)]) (.cons p2 (.cons p23 (.cons p439 (.cons p516193 .nil)))) (by decide +kernel)
private theorem p208147 : Nat.Prime 208147 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (113, 1), (307, 1)]) (.cons p2 (.cons p3 (.cons p113 (.cons p307 .nil)))) (by decide +kernel)
private theorem p10424001761 : Nat.Prime 10424001761 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (5, 1), (313, 1), (208147, 1)]) (.cons p2 (.cons p5 (.cons p313 (.cons p208147 .nil)))) (by decide +kernel)
private theorem row25523 : Covered 25523 25524 :=
  one (certified_pair (j:=25523) (d:=159) p10424001443 p10424001761 (by decide +kernel))
private theorem p37771081 : Nat.Prime 37771081 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (37, 1), (47, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 (.cons p47 (.cons p181 .nil)))))) (by decide +kernel)
private theorem p10424818357 : Nat.Prime 10424818357 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (23, 1), (37771081, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p37771081 .nil)))) (by decide +kernel)
private theorem p258283 : Nat.Prime 258283 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (4783, 1)]) (.cons p2 (.cons p3 (.cons p4783 .nil))) (by decide +kernel)
private theorem p10424818447 : Nat.Prime 10424818447 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (31, 2), (258283, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 (.cons p258283 .nil))))) (by decide +kernel)
private theorem row25524 : Covered 25524 25525 :=
  one (certified_pair (j:=25524) (d:=45) p10424818357 p10424818447 (by decide +kernel))
private theorem p2837 : Nat.Prime 2837 :=
  certified_prime (a:=2) (f:=[(2, 2), (709, 1)]) (.cons p2 (.cons p709 .nil)) (by decide +kernel)
private theorem p173760577 : Nat.Prime 173760577 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1), (11, 1), (29, 1), (2837, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p29 (.cons p2837 .nil))))) (by decide +kernel)
private theorem p1042563463 : Nat.Prime 1042563463 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (173760577, 1)]) (.cons p2 (.cons p3 (.cons p173760577 .nil))) (by decide +kernel)
private theorem p10425634631 : Nat.Prime 10425634631 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (5, 1), (1042563463, 1)]) (.cons p2 (.cons p5 (.cons p1042563463 .nil))) (by decide +kernel)
private theorem p2521 : Nat.Prime 2521 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 2), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p10425635837 : Nat.Prime 10425635837 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 2), (7, 1), (11, 1), (29, 1), (463, 1), (2521, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p29 (.cons p463 (.cons p2521 .nil)))))) (by decide +kernel)
private theorem row25525 : Covered 25525 25526 :=
  one (certified_pair (j:=25525) (d:=603) p10425634631 p10425635837 (by decide +kernel))
private theorem p74413 : Nat.Prime 74413 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 3), (13, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p53 .nil)))) (by decide +kernel)
private theorem p10426451909 : Nat.Prime 10426451909 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (23, 1), (1523, 1), (74413, 1)]) (.cons p2 (.cons p23 (.cons p1523 (.cons p74413 .nil)))) (by decide +kernel)
private theorem p35993 : Nat.Prime 35993 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (409, 1)]) (.cons p2 (.cons p11 (.cons p409 .nil))) (by decide +kernel)
private theorem p260661307 : Nat.Prime 260661307 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (17, 1), (71, 1), (35993, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p71 (.cons p35993 .nil))))) (by decide +kernel)
private theorem p2606613071 : Nat.Prime 2606613071 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (260661307, 1)]) (.cons p2 (.cons p5 (.cons p260661307 .nil))) (by decide +kernel)
private theorem p5213226143 : Nat.Prime 5213226143 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (2606613071, 1)]) (.cons p2 (.cons p2606613071 .nil)) (by decide +kernel)
private theorem p10426452287 : Nat.Prime 10426452287 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (5213226143, 1)]) (.cons p2 (.cons p5213226143 .nil)) (by decide +kernel)
private theorem row25526 : Covered 25526 25527 :=
  one (certified_pair (j:=25526) (d:=189) p10426451909 p10426452287 (by decide +kernel))
private theorem p467171 : Nat.Prime 467171 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (31, 1), (137, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p31 (.cons p137 .nil))))) (by decide +kernel)
private theorem p934343 : Nat.Prime 934343 :=
  certified_prime (a:=5) (f:=[(2, 1), (467171, 1)]) (.cons p2 (.cons p467171 .nil)) (by decide +kernel)
private theorem p56060581 : Nat.Prime 56060581 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (934343, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p934343 .nil)))) (by decide +kernel)
private theorem p10427268067 : Nat.Prime 10427268067 :=
  certified_prime_with_fuel (fuel:=34) (a:=14) (f:=[(2, 1), (3, 1), (31, 1), (56060581, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p56060581 .nil)))) (by decide +kernel)
private theorem p1143341 : Nat.Prime 1143341 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (5197, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p5197 .nil)))) (by decide +kernel)
private theorem p10427269921 : Nat.Prime 10427269921 :=
  certified_prime_with_fuel (fuel:=34) (a:=21) (f:=[(2, 5), (3, 1), (5, 1), (19, 1), (1143341, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p1143341 .nil))))) (by decide +kernel)
private theorem row25527 : Covered 25527 25528 :=
  one (certified_pair (j:=25527) (d:=927) p10427268067 p10427269921 (by decide +kernel))
private theorem p521404277 : Nat.Prime 521404277 :=
  certified_prime (a:=2) (f:=[(2, 2), (47, 1), (1423, 1), (1949, 1)]) (.cons p2 (.cons p47 (.cons p1423 (.cons p1949 .nil)))) (by decide +kernel)
private theorem p10428085541 : Nat.Prime 10428085541 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (521404277, 1)]) (.cons p2 (.cons p5 (.cons p521404277 .nil))) (by decide +kernel)
private theorem p402691 : Nat.Prime 402691 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (31, 1), (433, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 (.cons p433 .nil))))) (by decide +kernel)
private theorem p62819797 : Nat.Prime 62819797 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (402691, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p402691 .nil)))) (by decide +kernel)
private theorem p10428086303 : Nat.Prime 10428086303 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (83, 1), (62819797, 1)]) (.cons p2 (.cons p83 (.cons p62819797 .nil))) (by decide +kernel)
private theorem row25528 : Covered 25528 25529 :=
  one (certified_pair (j:=25528) (d:=381) p10428085541 p10428086303 (by decide +kernel))
private theorem p15427 : Nat.Prime 15427 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (857, 1)]) (.cons p2 (.cons p3 (.cons p857 .nil))) (by decide +kernel)
private theorem p2838569 : Nat.Prime 2838569 :=
  certified_prime (a:=3) (f:=[(2, 3), (23, 1), (15427, 1)]) (.cons p2 (.cons p23 (.cons p15427 .nil))) (by decide +kernel)
private theorem p10428902507 : Nat.Prime 10428902507 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (11, 1), (167, 1), (2838569, 1)]) (.cons p2 (.cons p11 (.cons p167 (.cons p2838569 .nil)))) (by decide +kernel)
private theorem p60041 : Nat.Prime 60041 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (19, 1), (79, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p79 .nil)))) (by decide +kernel)
private theorem p480329 : Nat.Prime 480329 :=
  certified_prime (a:=3) (f:=[(2, 3), (60041, 1)]) (.cons p2 (.cons p60041 .nil)) (by decide +kernel)
private theorem p1303612907 : Nat.Prime 1303612907 :=
  certified_prime (a:=5) (f:=[(2, 1), (23, 1), (59, 1), (480329, 1)]) (.cons p2 (.cons p23 (.cons p59 (.cons p480329 .nil)))) (by decide +kernel)
private theorem p10428903257 : Nat.Prime 10428903257 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (1303612907, 1)]) (.cons p2 (.cons p1303612907 .nil)) (by decide +kernel)
private theorem row25529 : Covered 25529 25530 :=
  one (certified_pair (j:=25529) (d:=375) p10428902507 p10428903257 (by decide +kernel))
private theorem p13217 : Nat.Prime 13217 :=
  certified_prime (a:=3) (f:=[(2, 5), (7, 1), (59, 1)]) (.cons p2 (.cons p7 (.cons p59 .nil))) (by decide +kernel)
private theorem p3461 : Nat.Prime 3461 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (173, 1)]) (.cons p2 (.cons p5 (.cons p173 .nil))) (by decide +kernel)
private theorem p131519 : Nat.Prime 131519 :=
  certified_prime (a:=13) (f:=[(2, 1), (19, 1), (3461, 1)]) (.cons p2 (.cons p19 (.cons p3461 .nil))) (by decide +kernel)
private theorem p10429719739 : Nat.Prime 10429719739 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (13217, 1), (131519, 1)]) (.cons p2 (.cons p3 (.cons p13217 (.cons p131519 .nil)))) (by decide +kernel)
private theorem p22872193 : Nat.Prime 22872193 :=
  certified_prime (a:=10) (f:=[(2, 7), (3, 1), (7, 1), (67, 1), (127, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p67 (.cons p127 .nil))))) (by decide +kernel)
private theorem p10429720009 : Nat.Prime 10429720009 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 3), (3, 1), (19, 1), (22872193, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p22872193 .nil)))) (by decide +kernel)
private theorem row25530 : Covered 25530 25531 :=
  one (certified_pair (j:=25530) (d:=135) p10429719739 p10429720009 (by decide +kernel))
private theorem p3767 : Nat.Prime 3767 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (269, 1)]) (.cons p2 (.cons p7 (.cons p269 .nil))) (by decide +kernel)
private theorem p30137 : Nat.Prime 30137 :=
  certified_prime (a:=3) (f:=[(2, 3), (3767, 1)]) (.cons p2 (.cons p3767 .nil)) (by decide +kernel)
private theorem p24953437 : Nat.Prime 24953437 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (23, 1), (30137, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p30137 .nil)))) (by decide +kernel)
private theorem p10430536667 : Nat.Prime 10430536667 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (11, 1), (19, 1), (24953437, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p24953437 .nil)))) (by decide +kernel)
private theorem p4003 : Nat.Prime 4003 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p29 .nil)))) (by decide +kernel)
private theorem p118528831 : Nat.Prime 118528831 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (7, 1), (47, 1), (4003, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p47 (.cons p4003 .nil)))))) (by decide +kernel)
private theorem p10430537129 : Nat.Prime 10430537129 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (11, 1), (118528831, 1)]) (.cons p2 (.cons p11 (.cons p118528831 .nil))) (by decide +kernel)
private theorem row25531 : Covered 25531 25532 :=
  one (certified_pair (j:=25531) (d:=231) p10430536667 p10430537129 (by decide +kernel))
private theorem p9377 : Nat.Prime 9377 :=
  certified_prime (a:=3) (f:=[(2, 5), (293, 1)]) (.cons p2 (.cons p293 .nil)) (by decide +kernel)
private theorem p2719331 : Nat.Prime 2719331 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (29, 1), (9377, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p9377 .nil)))) (by decide +kernel)
private theorem p10431353717 : Nat.Prime 10431353717 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 2), (7, 1), (137, 1), (2719331, 1)]) (.cons p2 (.cons p7 (.cons p137 (.cons p2719331 .nil)))) (by decide +kernel)
private theorem p40529 : Nat.Prime 40529 :=
  certified_prime (a:=3) (f:=[(2, 4), (17, 1), (149, 1)]) (.cons p2 (.cons p17 (.cons p149 .nil))) (by decide +kernel)
private theorem p61360907 : Nat.Prime 61360907 :=
  certified_prime (a:=2) (f:=[(2, 1), (757, 1), (40529, 1)]) (.cons p2 (.cons p757 (.cons p40529 .nil))) (by decide +kernel)
private theorem p10431354191 : Nat.Prime 10431354191 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (5, 1), (17, 1), (61360907, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p61360907 .nil)))) (by decide +kernel)
private theorem row25532 : Covered 25532 25533 :=
  one (certified_pair (j:=25532) (d:=237) p10431353717 p10431354191 (by decide +kernel))
private theorem p40434769 : Nat.Prime 40434769 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 3), (11, 1), (67, 1), (127, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p67 (.cons p127 .nil))))) (by decide +kernel)
private theorem p10432170403 : Nat.Prime 10432170403 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (43, 1), (40434769, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p40434769 .nil)))) (by decide +kernel)
private theorem p45659 : Nat.Prime 45659 :=
  certified_prime (a:=2) (f:=[(2, 1), (37, 1), (617, 1)]) (.cons p2 (.cons p37 (.cons p617 .nil))) (by decide +kernel)
private theorem p3104813 : Nat.Prime 3104813 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (45659, 1)]) (.cons p2 (.cons p17 (.cons p45659 .nil))) (by decide +kernel)
private theorem p10432171681 : Nat.Prime 10432171681 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 5), (3, 1), (5, 1), (7, 1), (3104813, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p3104813 .nil))))) (by decide +kernel)
private theorem row25533 : Covered 25533 25534 :=
  one (certified_pair (j:=25533) (d:=639) p10432170403 p10432171681 (by decide +kernel))
private theorem p10432987853 : Nat.Prime 10432987853 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 2), (7, 1), (137, 1), (349, 1), (7793, 1)]) (.cons p2 (.cons p7 (.cons p137 (.cons p349 (.cons p7793 .nil))))) (by decide +kernel)
private theorem p2383 : Nat.Prime 2383 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (397, 1)]) (.cons p2 (.cons p3 (.cons p397 .nil))) (by decide +kernel)
private theorem p437809 : Nat.Prime 437809 :=
  certified_prime (a:=26) (f:=[(2, 4), (3, 1), (7, 1), (1303, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1303 .nil)))) (by decide +kernel)
private theorem p10432988471 : Nat.Prime 10432988471 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (5, 1), (2383, 1), (437809, 1)]) (.cons p2 (.cons p5 (.cons p2383 (.cons p437809 .nil)))) (by decide +kernel)
private theorem row25534 : Covered 25534 25535 :=
  one (certified_pair (j:=25534) (d:=309) p10432987853 p10432988471 (by decide +kernel))
private theorem p49681 : Nat.Prime 49681 :=
  certified_prime (a:=17) (f:=[(2, 4), (3, 3), (5, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 .nil)))) (by decide +kernel)
private theorem p10433804897 : Nat.Prime 10433804897 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (6563, 1), (49681, 1)]) (.cons p2 (.cons p6563 (.cons p49681 .nil))) (by decide +kernel)
private theorem p9152461 : Nat.Prime 9152461 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 3), (5, 1), (17, 1), (997, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p997 .nil))))) (by decide +kernel)
private theorem p54914767 : Nat.Prime 54914767 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (9152461, 1)]) (.cons p2 (.cons p3 (.cons p9152461 .nil))) (by decide +kernel)
private theorem p10433805731 : Nat.Prime 10433805731 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (19, 1), (54914767, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p54914767 .nil)))) (by decide +kernel)
private theorem row25535 : Covered 25535 25536 :=
  one (certified_pair (j:=25535) (d:=417) p10433804897 p10433805731 (by decide +kernel))
private theorem p5189 : Nat.Prime 5189 :=
  certified_prime (a:=2) (f:=[(2, 2), (1297, 1)]) (.cons p2 (.cons p1297 .nil)) (by decide +kernel)
private theorem p20947 : Nat.Prime 20947 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (3491, 1)]) (.cons p2 (.cons p3 (.cons p3491 .nil))) (by decide +kernel)
private theorem p217387967 : Nat.Prime 217387967 :=
  certified_prime (a:=5) (f:=[(2, 1), (5189, 1), (20947, 1)]) (.cons p2 (.cons p5189 (.cons p20947 .nil))) (by decide +kernel)
private theorem p10434622417 : Nat.Prime 10434622417 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 4), (3, 1), (217387967, 1)]) (.cons p2 (.cons p3 (.cons p217387967 .nil))) (by decide +kernel)
private theorem p2311 : Nat.Prime 2311 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 .nil))))) (by decide +kernel)
private theorem p39607 : Nat.Prime 39607 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (23, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 (.cons p41 .nil))))) (by decide +kernel)
private theorem p10434622579 : Nat.Prime 10434622579 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (19, 1), (2311, 1), (39607, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p2311 (.cons p39607 .nil))))) (by decide +kernel)
private theorem row25536 : Covered 25536 25537 :=
  one (certified_pair (j:=25536) (d:=81) p10434622417 p10434622579 (by decide +kernel))
private theorem p304631 : Nat.Prime 304631 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 1), (41, 1), (743, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p743 .nil)))) (by decide +kernel)
private theorem p10435439537 : Nat.Prime 10435439537 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (2141, 1), (304631, 1)]) (.cons p2 (.cons p2141 (.cons p304631 .nil))) (by decide +kernel)
private theorem p276949 : Nat.Prime 276949 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (7, 2), (157, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p157 .nil)))) (by decide +kernel)
private theorem p6646777 : Nat.Prime 6646777 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (276949, 1)]) (.cons p2 (.cons p3 (.cons p276949 .nil))) (by decide +kernel)
private theorem p10435439891 : Nat.Prime 10435439891 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (157, 1), (6646777, 1)]) (.cons p2 (.cons p5 (.cons p157 (.cons p6646777 .nil)))) (by decide +kernel)
private theorem row25537 : Covered 25537 25538 :=
  one (certified_pair (j:=25537) (d:=177) p10435439537 p10435439891 (by decide +kernel))
private theorem p30773 : Nat.Prime 30773 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 2), (157, 1)]) (.cons p2 (.cons p7 (.cons p157 .nil))) (by decide +kernel)
private theorem p430823 : Nat.Prime 430823 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (30773, 1)]) (.cons p2 (.cons p7 (.cons p30773 .nil))) (by decide +kernel)
private theorem p10436256353 : Nat.Prime 10436256353 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (757, 1), (430823, 1)]) (.cons p2 (.cons p757 (.cons p430823 .nil))) (by decide +kernel)
private theorem p10436257571 : Nat.Prime 10436257571 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (31, 1), (613, 1), (54919, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p613 (.cons p54919 .nil))))) (by decide +kernel)
private theorem row25538 : Covered 25538 25539 :=
  one (certified_pair (j:=25538) (d:=609) p10436256353 p10436257571 (by decide +kernel))
private theorem p1336031 : Nat.Prime 1336031 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (17, 1), (29, 1), (271, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p29 (.cons p271 .nil))))) (by decide +kernel)
private theorem p10437074173 : Nat.Prime 10437074173 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 2), (3, 2), (7, 1), (31, 1), (1336031, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 (.cons p1336031 .nil))))) (by decide +kernel)
private theorem p13859 : Nat.Prime 13859 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 2), (41, 1)]) (.cons p2 (.cons p13 (.cons p41 .nil))) (by decide +kernel)
private theorem p10437074311 : Nat.Prime 10437074311 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (1931, 1), (13859, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p1931 (.cons p13859 .nil)))))) (by decide +kernel)
private theorem row25539 : Covered 25539 25540 :=
  one (certified_pair (j:=25539) (d:=69) p10437074173 p10437074311 (by decide +kernel))
private theorem p1277 : Nat.Prime 1277 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (29, 1)]) (.cons p2 (.cons p11 (.cons p29 .nil))) (by decide +kernel)
private theorem p10437891521 : Nat.Prime 10437891521 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 6), (5, 1), (7, 1), (41, 1), (89, 1), (1277, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p41 (.cons p89 (.cons p1277 .nil)))))) (by decide +kernel)
private theorem p104021 : Nat.Prime 104021 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (743, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p743 .nil)))) (by decide +kernel)
private theorem p1248253 : Nat.Prime 1248253 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (104021, 1)]) (.cons p2 (.cons p3 (.cons p104021 .nil))) (by decide +kernel)
private theorem p10437891587 : Nat.Prime 10437891587 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (37, 1), (113, 1), (1248253, 1)]) (.cons p2 (.cons p37 (.cons p113 (.cons p1248253 .nil)))) (by decide +kernel)
private theorem row25540 : Covered 25540 25541 :=
  one (certified_pair (j:=25540) (d:=33) p10437891521 p10437891587 (by decide +kernel))
private theorem p8677 : Nat.Prime 8677 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (241, 1)]) (.cons p2 (.cons p3 (.cons p241 .nil))) (by decide +kernel)
private theorem p150379 : Nat.Prime 150379 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (71, 1), (353, 1)]) (.cons p2 (.cons p3 (.cons p71 (.cons p353 .nil)))) (by decide +kernel)
private theorem p5219354333 : Nat.Prime 5219354333 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (8677, 1), (150379, 1)]) (.cons p2 (.cons p8677 (.cons p150379 .nil))) (by decide +kernel)
private theorem p10438708667 : Nat.Prime 10438708667 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5219354333, 1)]) (.cons p2 (.cons p5219354333 .nil)) (by decide +kernel)
private theorem p8513 : Nat.Prime 8513 :=
  certified_prime (a:=5) (f:=[(2, 6), (7, 1), (19, 1)]) (.cons p2 (.cons p7 (.cons p19 .nil))) (by decide +kernel)
private theorem p24619597 : Nat.Prime 24619597 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (241, 1), (8513, 1)]) (.cons p2 (.cons p3 (.cons p241 (.cons p8513 .nil)))) (by decide +kernel)
private theorem p10438709129 : Nat.Prime 10438709129 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (53, 1), (24619597, 1)]) (.cons p2 (.cons p53 (.cons p24619597 .nil))) (by decide +kernel)
private theorem row25541 : Covered 25541 25542 :=
  one (certified_pair (j:=25541) (d:=231) p10438708667 p10438709129 (by decide +kernel))
private theorem p21589 : Nat.Prime 21589 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (257, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p257 .nil)))) (by decide +kernel)
private theorem p86357 : Nat.Prime 86357 :=
  certified_prime (a:=2) (f:=[(2, 2), (21589, 1)]) (.cons p2 (.cons p21589 .nil)) (by decide +kernel)
private theorem p869960419 : Nat.Prime 869960419 :=
  certified_prime (a:=17) (f:=[(2, 1), (3, 1), (23, 1), (73, 1), (86357, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p73 (.cons p86357 .nil))))) (by decide +kernel)
private theorem p10439525029 : Nat.Prime 10439525029 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (869960419, 1)]) (.cons p2 (.cons p3 (.cons p869960419 .nil))) (by decide +kernel)
private theorem p3911 : Nat.Prime 3911 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (17, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p23 .nil)))) (by decide +kernel)
private theorem p7823 : Nat.Prime 7823 :=
  certified_prime (a:=5) (f:=[(2, 1), (3911, 1)]) (.cons p2 (.cons p3911 .nil)) (by decide +kernel)
private theorem p10439527519 : Nat.Prime 10439527519 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (7, 2), (17, 1), (89, 1), (7823, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p89 (.cons p7823 .nil)))))) (by decide +kernel)
private theorem row25542 : Covered 25542 25543 :=
  one (certified_pair (j:=25542) (d:=1245) p10439525029 p10439527519 (by decide +kernel))
private theorem p94912211 : Nat.Prime 94912211 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (107, 2), (829, 1)]) (.cons p2 (.cons p5 (.cons p107 (.cons p829 .nil)))) (by decide +kernel)
private theorem p10440343211 : Nat.Prime 10440343211 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (11, 1), (94912211, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p94912211 .nil)))) (by decide +kernel)
private theorem p10440344153 : Nat.Prime 10440344153 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (7, 2), (151, 1), (233, 1), (757, 1)]) (.cons p2 (.cons p7 (.cons p151 (.cons p233 (.cons p757 .nil))))) (by decide +kernel)
private theorem row25543 : Covered 25543 25544 :=
  one (certified_pair (j:=25543) (d:=471) p10440343211 p10440344153 (by decide +kernel))
private theorem p16943 : Nat.Prime 16943 :=
  certified_prime (a:=5) (f:=[(2, 1), (43, 1), (197, 1)]) (.cons p2 (.cons p43 (.cons p197 .nil))) (by decide +kernel)
private theorem p3083627 : Nat.Prime 3083627 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (13, 1), (16943, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p16943 .nil)))) (by decide +kernel)
private theorem p10441161023 : Nat.Prime 10441161023 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (1693, 1), (3083627, 1)]) (.cons p2 (.cons p1693 (.cons p3083627 .nil))) (by decide +kernel)
private theorem p15091 : Nat.Prime 15091 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (503, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p503 .nil)))) (by decide +kernel)
private theorem p74579723 : Nat.Prime 74579723 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (353, 1), (15091, 1)]) (.cons p2 (.cons p7 (.cons p353 (.cons p15091 .nil)))) (by decide +kernel)
private theorem p10441161221 : Nat.Prime 10441161221 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 2), (5, 1), (7, 1), (74579723, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p74579723 .nil)))) (by decide +kernel)
private theorem row25544 : Covered 25544 25545 :=
  one (certified_pair (j:=25544) (d:=99) p10441161023 p10441161221 (by decide +kernel))
private theorem p149423 : Nat.Prime 149423 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (13, 1), (821, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p821 .nil)))) (by decide +kernel)
private theorem p10441978087 : Nat.Prime 10441978087 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (19, 1), (613, 1), (149423, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p613 (.cons p149423 .nil))))) (by decide +kernel)
private theorem p2207 : Nat.Prime 2207 :=
  certified_prime (a:=5) (f:=[(2, 1), (1103, 1)]) (.cons p2 (.cons p1103 .nil)) (by decide +kernel)
private theorem p10441979101 : Nat.Prime 10441979101 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 2), (5, 2), (7, 1), (751, 1), (2207, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p751 (.cons p2207 .nil)))))) (by decide +kernel)
private theorem row25545 : Covered 25545 25546 :=
  one (certified_pair (j:=25545) (d:=507) p10441978087 p10441979101 (by decide +kernel))
private theorem p103801 : Nat.Prime 103801 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 1), (5, 2), (173, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p173 .nil)))) (by decide +kernel)
private theorem p5221397903 : Nat.Prime 5221397903 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (3593, 1), (103801, 1)]) (.cons p2 (.cons p7 (.cons p3593 (.cons p103801 .nil)))) (by decide +kernel)
private theorem p10442795807 : Nat.Prime 10442795807 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (5221397903, 1)]) (.cons p2 (.cons p5221397903 .nil)) (by decide +kernel)
private theorem p1469161 : Nat.Prime 1469161 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 2), (5, 1), (7, 1), (11, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p53 .nil)))))) (by decide +kernel)
private theorem p10442796389 : Nat.Prime 10442796389 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (1777, 1), (1469161, 1)]) (.cons p2 (.cons p1777 (.cons p1469161 .nil))) (by decide +kernel)
private theorem row25546 : Covered 25546 25547 :=
  one (certified_pair (j:=25546) (d:=291) p10442795807 p10442796389 (by decide +kernel))
private theorem p10443613601 : Nat.Prime 10443613601 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (5, 2), (7, 1), (59, 1), (73, 1), (433, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p59 (.cons p73 (.cons p433 .nil)))))) (by decide +kernel)
private theorem p3463 : Nat.Prime 3463 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (577, 1)]) (.cons p2 (.cons p3 (.cons p577 .nil))) (by decide +kernel)
private theorem p34631 : Nat.Prime 34631 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (3463, 1)]) (.cons p2 (.cons p5 (.cons p3463 .nil))) (by decide +kernel)
private theorem p69263 : Nat.Prime 69263 :=
  certified_prime (a:=5) (f:=[(2, 1), (34631, 1)]) (.cons p2 (.cons p34631 .nil)) (by decide +kernel)
private theorem p75391 : Nat.Prime 75391 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (359, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p359 .nil))))) (by decide +kernel)
private theorem p10443613667 : Nat.Prime 10443613667 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (69263, 1), (75391, 1)]) (.cons p2 (.cons p69263 (.cons p75391 .nil))) (by decide +kernel)
private theorem row25547 : Covered 25547 25548 :=
  one (certified_pair (j:=25547) (d:=33) p10443613601 p10443613667 (by decide +kernel))
private theorem p11909 : Nat.Prime 11909 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (229, 1)]) (.cons p2 (.cons p13 (.cons p229 .nil))) (by decide +kernel)
private theorem p10444431181 : Nat.Prime 10444431181 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (47, 1), (311, 1), (11909, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p47 (.cons p311 (.cons p11909 .nil)))))) (by decide +kernel)
private theorem p3278227 : Nat.Prime 3278227 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (89, 1), (877, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p89 (.cons p877 .nil))))) (by decide +kernel)
private theorem p10444431223 : Nat.Prime 10444431223 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (3, 3), (59, 1), (3278227, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p3278227 .nil)))) (by decide +kernel)
private theorem row25548 : Covered 25548 25549 :=
  one (certified_pair (j:=25548) (d:=21) p10444431181 p10444431223 (by decide +kernel))
private theorem p1621933 : Nat.Prime 1621933 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (37, 1), (281, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p37 (.cons p281 .nil))))) (by decide +kernel)
private theorem p5222624261 : Nat.Prime 5222624261 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (23, 1), (1621933, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p23 (.cons p1621933 .nil))))) (by decide +kernel)
private theorem p10445248523 : Nat.Prime 10445248523 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5222624261, 1)]) (.cons p2 (.cons p5222624261 .nil)) (by decide +kernel)
private theorem p9437 : Nat.Prime 9437 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (337, 1)]) (.cons p2 (.cons p7 (.cons p337 .nil))) (by decide +kernel)
private theorem p10445249081 : Nat.Prime 10445249081 :=
  certified_prime_with_fuel (fuel:=34) (a:=12) (f:=[(2, 3), (5, 1), (7, 1), (59, 1), (67, 1), (9437, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p59 (.cons p67 (.cons p9437 .nil)))))) (by decide +kernel)
private theorem row25549 : Covered 25549 25550 :=
  one (certified_pair (j:=25549) (d:=279) p10445248523 p10445249081 (by decide +kernel))
private theorem p1777751 : Nat.Prime 1777751 :=
  certified_prime (a:=23) (f:=[(2, 1), (5, 3), (13, 1), (547, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p547 .nil)))) (by decide +kernel)
private theorem p10446064877 : Nat.Prime 10446064877 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 2), (13, 1), (113, 1), (1777751, 1)]) (.cons p2 (.cons p13 (.cons p113 (.cons p1777751 .nil)))) (by decide +kernel)
private theorem p7853 : Nat.Prime 7853 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (151, 1)]) (.cons p2 (.cons p13 (.cons p151 .nil))) (by decide +kernel)
private theorem p1413541 : Nat.Prime 1413541 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (7853, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7853 .nil)))) (by decide +kernel)
private theorem p10446067991 : Nat.Prime 10446067991 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (739, 1), (1413541, 1)]) (.cons p2 (.cons p5 (.cons p739 (.cons p1413541 .nil)))) (by decide +kernel)
private theorem row25550 : Covered 25550 25551 :=
  one (certified_pair (j:=25550) (d:=1557) p10446064877 p10446067991 (by decide +kernel))
private theorem p8329 : Nat.Prime 8329 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (347, 1)]) (.cons p2 (.cons p3 (.cons p347 .nil))) (by decide +kernel)
private theorem p33317 : Nat.Prime 33317 :=
  certified_prime (a:=2) (f:=[(2, 2), (8329, 1)]) (.cons p2 (.cons p8329 .nil)) (by decide +kernel)
private theorem p1999021 : Nat.Prime 1999021 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (5, 1), (33317, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p33317 .nil)))) (by decide +kernel)
private theorem p10446883747 : Nat.Prime 10446883747 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (3, 1), (13, 1), (67, 1), (1999021, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p67 (.cons p1999021 .nil))))) (by decide +kernel)
private theorem p9883 : Nat.Prime 9883 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 4), (61, 1)]) (.cons p2 (.cons p3 (.cons p61 .nil))) (by decide +kernel)
private theorem p10446884449 : Nat.Prime 10446884449 :=
  certified_prime_with_fuel (fuel:=34) (a:=19) (f:=[(2, 5), (3, 1), (7, 1), (11, 2), (13, 1), (9883, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p13 (.cons p9883 .nil)))))) (by decide +kernel)
private theorem row25551 : Covered 25551 25552 :=
  one (certified_pair (j:=25551) (d:=351) p10446883747 p10446884449 (by decide +kernel))
private theorem p9907 : Nat.Prime 9907 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (127, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p127 .nil)))) (by decide +kernel)
private theorem p59443 : Nat.Prime 59443 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (9907, 1)]) (.cons p2 (.cons p3 (.cons p9907 .nil))) (by decide +kernel)
private theorem p401834681 : Nat.Prime 401834681 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (13, 2), (59443, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p59443 .nil)))) (by decide +kernel)
private theorem p10447701707 : Nat.Prime 10447701707 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (13, 1), (401834681, 1)]) (.cons p2 (.cons p13 (.cons p401834681 .nil))) (by decide +kernel)
private theorem p3769 : Nat.Prime 3769 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (157, 1)]) (.cons p2 (.cons p3 (.cons p157 .nil))) (by decide +kernel)
private theorem p339211 : Nat.Prime 339211 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (3769, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p3769 .nil)))) (by decide +kernel)
private theorem p3392111 : Nat.Prime 3392111 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (339211, 1)]) (.cons p2 (.cons p5 (.cons p339211 .nil))) (by decide +kernel)
private theorem p10447701881 : Nat.Prime 10447701881 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 1), (7, 1), (11, 1), (3392111, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p3392111 .nil))))) (by decide +kernel)
private theorem row25552 : Covered 25552 25553 :=
  one (certified_pair (j:=25552) (d:=87) p10447701707 p10447701881 (by decide +kernel))
private theorem p971 : Nat.Prime 971 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (97, 1)]) (.cons p2 (.cons p5 (.cons p97 .nil))) (by decide +kernel)
private theorem p14011 : Nat.Prime 14011 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (467, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p467 .nil)))) (by decide +kernel)
private theorem p84067 : Nat.Prime 84067 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (14011, 1)]) (.cons p2 (.cons p3 (.cons p14011 .nil))) (by decide +kernel)
private theorem p10448519297 : Nat.Prime 10448519297 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 7), (971, 1), (84067, 1)]) (.cons p2 (.cons p971 (.cons p84067 .nil))) (by decide +kernel)
private theorem p71119 : Nat.Prime 71119 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (439, 1)]) (.cons p2 (.cons p3 (.cons p439 .nil))) (by decide +kernel)
private theorem p14081563 : Nat.Prime 14081563 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (11, 1), (71119, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p71119 .nil)))) (by decide +kernel)
private theorem p10448519747 : Nat.Prime 10448519747 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (53, 1), (14081563, 1)]) (.cons p2 (.cons p7 (.cons p53 (.cons p14081563 .nil)))) (by decide +kernel)
private theorem row25553 : Covered 25553 25554 :=
  one (certified_pair (j:=25553) (d:=225) p10448519297 p10448519747 (by decide +kernel))
private theorem p2591 : Nat.Prime 2591 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (37, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p37 .nil)))) (by decide +kernel)
private theorem p1867 : Nat.Prime 1867 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (311, 1)]) (.cons p2 (.cons p3 (.cons p311 .nil))) (by decide +kernel)
private theorem p18671 : Nat.Prime 18671 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (1867, 1)]) (.cons p2 (.cons p5 (.cons p1867 .nil))) (by decide +kernel)
private theorem p10449337177 : Nat.Prime 10449337177 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 3), (3, 3), (2591, 1), (18671, 1)]) (.cons p2 (.cons p3 (.cons p2591 (.cons p18671 .nil)))) (by decide +kernel)
private theorem p1151 : Nat.Prime 1151 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 2), (23, 1)]) (.cons p2 (.cons p5 (.cons p23 .nil))) (by decide +kernel)
private theorem p10449337387 : Nat.Prime 10449337387 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (71, 1), (101, 1), (211, 1), (1151, 1)]) (.cons p2 (.cons p3 (.cons p71 (.cons p101 (.cons p211 (.cons p1151 .nil)))))) (by decide +kernel)
private theorem row25554 : Covered 25554 25555 :=
  one (certified_pair (j:=25554) (d:=105) p10449337177 p10449337387 (by decide +kernel))
private theorem p23081 : Nat.Prime 23081 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (577, 1)]) (.cons p2 (.cons p5 (.cons p577 .nil))) (by decide +kernel)
private theorem p9694021 : Nat.Prime 9694021 :=
  certified_prime (a:=33) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (23081, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p23081 .nil))))) (by decide +kernel)
private theorem p10450154639 : Nat.Prime 10450154639 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (7, 2), (11, 1), (9694021, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p9694021 .nil)))) (by decide +kernel)
private theorem p24481 : Nat.Prime 24481 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 2), (5, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p10450155509 : Nat.Prime 10450155509 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (13, 1), (8209, 1), (24481, 1)]) (.cons p2 (.cons p13 (.cons p8209 (.cons p24481 .nil)))) (by decide +kernel)
private theorem row25555 : Covered 25555 25556 :=
  one (certified_pair (j:=25555) (d:=435) p10450154639 p10450155509 (by decide +kernel))
private theorem p8689 : Nat.Prime 8689 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p181 .nil))) (by decide +kernel)
private theorem p10450972799 : Nat.Prime 10450972799 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (7, 1), (53, 1), (1621, 1), (8689, 1)]) (.cons p2 (.cons p7 (.cons p53 (.cons p1621 (.cons p8689 .nil))))) (by decide +kernel)
private theorem p53861 : Nat.Prime 53861 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (2693, 1)]) (.cons p2 (.cons p5 (.cons p2693 .nil))) (by decide +kernel)
private theorem p10450972997 : Nat.Prime 10450972997 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (179, 1), (271, 1), (53861, 1)]) (.cons p2 (.cons p179 (.cons p271 (.cons p53861 .nil)))) (by decide +kernel)
private theorem row25556 : Covered 25556 25557 :=
  one (certified_pair (j:=25556) (d:=99) p10450972799 p10450972997 (by decide +kernel))
private theorem p1543 : Nat.Prime 1543 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (257, 1)]) (.cons p2 (.cons p3 (.cons p257 .nil))) (by decide +kernel)
private theorem p6173 : Nat.Prime 6173 :=
  certified_prime (a:=2) (f:=[(2, 2), (1543, 1)]) (.cons p2 (.cons p1543 .nil)) (by decide +kernel)
private theorem p10451790259 : Nat.Prime 10451790259 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (7, 2), (13, 1), (443, 1), (6173, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p443 (.cons p6173 .nil)))))) (by decide +kernel)
private theorem p4354913 : Nat.Prime 4354913 :=
  certified_prime (a:=3) (f:=[(2, 5), (23, 1), (61, 1), (97, 1)]) (.cons p2 (.cons p23 (.cons p61 (.cons p97 .nil)))) (by decide +kernel)
private theorem p217745651 : Nat.Prime 217745651 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 2), (4354913, 1)]) (.cons p2 (.cons p5 (.cons p4354913 .nil))) (by decide +kernel)
private theorem p10451791249 : Nat.Prime 10451791249 :=
  certified_prime_with_fuel (fuel:=34) (a:=43) (f:=[(2, 4), (3, 1), (217745651, 1)]) (.cons p2 (.cons p3 (.cons p217745651 .nil))) (by decide +kernel)
private theorem row25557 : Covered 25557 25558 :=
  one (certified_pair (j:=25557) (d:=495) p10451790259 p10451791249 (by decide +kernel))
private theorem p475118551 : Nat.Prime 475118551 :=
  certified_prime (a:=21) (f:=[(2, 1), (3, 2), (5, 2), (17, 1), (173, 1), (359, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p173 (.cons p359 .nil)))))) (by decide +kernel)
private theorem p10452608123 : Nat.Prime 10452608123 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (11, 1), (475118551, 1)]) (.cons p2 (.cons p11 (.cons p475118551 .nil))) (by decide +kernel)
private theorem p34217 : Nat.Prime 34217 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (13, 1), (47, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p47 .nil)))) (by decide +kernel)
private theorem p10452609161 : Nat.Prime 10452609161 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 3), (5, 1), (7, 1), (1091, 1), (34217, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p1091 (.cons p34217 .nil))))) (by decide +kernel)
private theorem row25558 : Covered 25558 25559 :=
  one (certified_pair (j:=25558) (d:=519) p10452608123 p10452609161 (by decide +kernel))
private theorem p36241 : Nat.Prime 36241 :=
  certified_prime (a:=19) (f:=[(2, 4), (3, 1), (5, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p151 .nil)))) (by decide +kernel)
private theorem p10453426523 : Nat.Prime 10453426523 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (11, 1), (1873, 1), (36241, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p1873 (.cons p36241 .nil))))) (by decide +kernel)
private theorem p462541 : Nat.Prime 462541 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (13, 1), (593, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p593 .nil))))) (by decide +kernel)
private theorem p10453426601 : Nat.Prime 10453426601 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 3), (5, 2), (113, 1), (462541, 1)]) (.cons p2 (.cons p5 (.cons p113 (.cons p462541 .nil)))) (by decide +kernel)
private theorem row25559 : Covered 25559 25560 :=
  one (certified_pair (j:=25559) (d:=39) p10453426523 p10453426601 (by decide +kernel))
private theorem p2301683 : Nat.Prime 2301683 :=
  certified_prime (a:=2) (f:=[(2, 1), (727, 1), (1583, 1)]) (.cons p2 (.cons p727 (.cons p1583 .nil))) (by decide +kernel)
private theorem p10454244187 : Nat.Prime 10454244187 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (757, 1), (2301683, 1)]) (.cons p2 (.cons p3 (.cons p757 (.cons p2301683 .nil)))) (by decide +kernel)
private theorem p23029 : Nat.Prime 23029 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (19, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p101 .nil)))) (by decide +kernel)
private theorem p10454244841 : Nat.Prime 10454244841 :=
  certified_prime_with_fuel (fuel:=34) (a:=14) (f:=[(2, 3), (3, 2), (5, 1), (13, 1), (97, 1), (23029, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p97 (.cons p23029 .nil)))))) (by decide +kernel)
private theorem row25560 : Covered 25560 25561 :=
  one (certified_pair (j:=25560) (d:=327) p10454244187 p10454244841 (by decide +kernel))
private theorem p61483 : Nat.Prime 61483 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (10247, 1)]) (.cons p2 (.cons p3 (.cons p10247 .nil))) (by decide +kernel)
private theorem p5227530593 : Nat.Prime 5227530593 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (2657, 1), (61483, 1)]) (.cons p2 (.cons p2657 (.cons p61483 .nil))) (by decide +kernel)
private theorem p10455061187 : Nat.Prime 10455061187 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5227530593, 1)]) (.cons p2 (.cons p5227530593 .nil)) (by decide +kernel)
private theorem p5834299 : Nat.Prime 5834299 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (17, 1), (47, 1), (1217, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p47 (.cons p1217 .nil))))) (by decide +kernel)
private theorem p10455063809 : Nat.Prime 10455063809 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 8), (7, 1), (5834299, 1)]) (.cons p2 (.cons p7 (.cons p5834299 .nil))) (by decide +kernel)
private theorem row25561 : Covered 25561 25562 :=
  one (certified_pair (j:=25561) (d:=1311) p10455061187 p10455063809 (by decide +kernel))
private theorem p10455880451 : Nat.Prime 10455880451 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 2), (317, 2), (2081, 1)]) (.cons p2 (.cons p5 (.cons p317 (.cons p2081 .nil)))) (by decide +kernel)
private theorem p23753 : Nat.Prime 23753 :=
  certified_prime (a:=3) (f:=[(2, 3), (2969, 1)]) (.cons p2 (.cons p2969 .nil)) (by decide +kernel)
private theorem p10455880577 : Nat.Prime 10455880577 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 7), (19, 1), (181, 1), (23753, 1)]) (.cons p2 (.cons p19 (.cons p181 (.cons p23753 .nil)))) (by decide +kernel)
private theorem row25562 : Covered 25562 25563 :=
  one (certified_pair (j:=25562) (d:=63) p10455880451 p10455880577 (by decide +kernel))
private theorem p10456698451 : Nat.Prime 10456698451 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (3, 1), (5, 2), (11, 1), (19, 1), (281, 1), (1187, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p19 (.cons p281 (.cons p1187 .nil))))))) (by decide +kernel)
private theorem p24877 : Nat.Prime 24877 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (691, 1)]) (.cons p2 (.cons p3 (.cons p691 .nil))) (by decide +kernel)
private theorem p10456698673 : Nat.Prime 10456698673 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 4), (3, 3), (7, 1), (139, 1), (24877, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p139 (.cons p24877 .nil))))) (by decide +kernel)
private theorem row25563 : Covered 25563 25564 :=
  one (certified_pair (j:=25563) (d:=111) p10456698451 p10456698673 (by decide +kernel))
private theorem p14401 : Nat.Prime 14401 :=
  certified_prime (a:=11) (f:=[(2, 6), (3, 2), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p2161 : Nat.Prime 2161 :=
  certified_prime (a:=23) (f:=[(2, 4), (3, 3), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p12967 : Nat.Prime 12967 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (2161, 1)]) (.cons p2 (.cons p3 (.cons p2161 .nil))) (by decide +kernel)
private theorem p51869 : Nat.Prime 51869 :=
  certified_prime (a:=2) (f:=[(2, 2), (12967, 1)]) (.cons p2 (.cons p12967 .nil)) (by decide +kernel)
private theorem p10457516567 : Nat.Prime 10457516567 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 1), (14401, 1), (51869, 1)]) (.cons p2 (.cons p7 (.cons p14401 (.cons p51869 .nil)))) (by decide +kernel)
private theorem p12763 : Nat.Prime 12763 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (709, 1)]) (.cons p2 (.cons p3 (.cons p709 .nil))) (by decide +kernel)
private theorem p459469 : Nat.Prime 459469 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (12763, 1)]) (.cons p2 (.cons p3 (.cons p12763 .nil))) (by decide +kernel)
private theorem p4594691 : Nat.Prime 4594691 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (459469, 1)]) (.cons p2 (.cons p5 (.cons p459469 .nil))) (by decide +kernel)
private theorem p10457516717 : Nat.Prime 10457516717 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (569, 1), (4594691, 1)]) (.cons p2 (.cons p569 (.cons p4594691 .nil))) (by decide +kernel)
private theorem row25564 : Covered 25564 25565 :=
  one (certified_pair (j:=25564) (d:=75) p10457516567 p10457516717 (by decide +kernel))
private theorem p6131 : Nat.Prime 6131 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (613, 1)]) (.cons p2 (.cons p5 (.cons p613 .nil))) (by decide +kernel)
private theorem p12263 : Nat.Prime 12263 :=
  certified_prime (a:=5) (f:=[(2, 1), (6131, 1)]) (.cons p2 (.cons p6131 .nil)) (by decide +kernel)
private theorem p24527 : Nat.Prime 24527 :=
  certified_prime (a:=5) (f:=[(2, 1), (12263, 1)]) (.cons p2 (.cons p12263 .nil)) (by decide +kernel)
private theorem p490541 : Nat.Prime 490541 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (24527, 1)]) (.cons p2 (.cons p5 (.cons p24527 .nil))) (by decide +kernel)
private theorem p10458334121 : Nat.Prime 10458334121 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 1), (13, 1), (41, 1), (490541, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p41 (.cons p490541 .nil))))) (by decide +kernel)
private theorem p15647 : Nat.Prime 15647 :=
  certified_prime (a:=5) (f:=[(2, 1), (7823, 1)]) (.cons p2 (.cons p7823 .nil)) (by decide +kernel)
private theorem p1815053 : Nat.Prime 1815053 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (15647, 1)]) (.cons p2 (.cons p29 (.cons p15647 .nil))) (by decide +kernel)
private theorem p10458335387 : Nat.Prime 10458335387 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (43, 1), (67, 1), (1815053, 1)]) (.cons p2 (.cons p43 (.cons p67 (.cons p1815053 .nil)))) (by decide +kernel)
private theorem row25565 : Covered 25565 25566 :=
  one (certified_pair (j:=25565) (d:=633) p10458334121 p10458335387 (by decide +kernel))
private theorem p35951 : Nat.Prime 35951 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 2), (719, 1)]) (.cons p2 (.cons p5 (.cons p719 .nil))) (by decide +kernel)
private theorem p30055037 : Nat.Prime 30055037 :=
  certified_prime (a:=3) (f:=[(2, 2), (11, 1), (19, 1), (35951, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p35951 .nil)))) (by decide +kernel)
private theorem p10459152877 : Nat.Prime 10459152877 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (29, 1), (30055037, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p30055037 .nil)))) (by decide +kernel)
private theorem p437219 : Nat.Prime 437219 :=
  certified_prime (a:=2) (f:=[(2, 1), (71, 1), (3079, 1)]) (.cons p2 (.cons p71 (.cons p3079 .nil))) (by decide +kernel)
private theorem p10459152919 : Nat.Prime 10459152919 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 3), (443, 1), (437219, 1)]) (.cons p2 (.cons p3 (.cons p443 (.cons p437219 .nil)))) (by decide +kernel)
private theorem row25566 : Covered 25566 25567 :=
  one (certified_pair (j:=25566) (d:=21) p10459152877 p10459152919 (by decide +kernel))
private theorem p7307 : Nat.Prime 7307 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (281, 1)]) (.cons p2 (.cons p13 (.cons p281 .nil))) (by decide +kernel)
private theorem p10459970501 : Nat.Prime 10459970501 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 3), (7, 1), (409, 1), (7307, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p409 (.cons p7307 .nil))))) (by decide +kernel)
private theorem p9539 : Nat.Prime 9539 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (251, 1)]) (.cons p2 (.cons p19 (.cons p251 .nil))) (by decide +kernel)
private theorem p38175079 : Nat.Prime 38175079 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (23, 1), (29, 1), (9539, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p29 (.cons p9539 .nil))))) (by decide +kernel)
private theorem p10459971647 : Nat.Prime 10459971647 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (137, 1), (38175079, 1)]) (.cons p2 (.cons p137 (.cons p38175079 .nil))) (by decide +kernel)
private theorem row25567 : Covered 25567 25568 :=
  one (certified_pair (j:=25567) (d:=573) p10459970501 p10459971647 (by decide +kernel))
private theorem p812173 : Nat.Prime 812173 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (53, 1), (1277, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p1277 .nil)))) (by decide +kernel)
private theorem p10460788241 : Nat.Prime 10460788241 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 4), (5, 1), (7, 1), (23, 1), (812173, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p23 (.cons p812173 .nil))))) (by decide +kernel)
private theorem p18882293 : Nat.Prime 18882293 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 2), (13, 1), (3001, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p3001 .nil)))) (by decide +kernel)
private theorem p10460790323 : Nat.Prime 10460790323 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (277, 1), (18882293, 1)]) (.cons p2 (.cons p277 (.cons p18882293 .nil))) (by decide +kernel)
private theorem row25568 : Covered 25568 25569 :=
  one (certified_pair (j:=25568) (d:=1041) p10460788241 p10460790323 (by decide +kernel))
private theorem p7369 : Nat.Prime 7369 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (307, 1)]) (.cons p2 (.cons p3 (.cons p307 .nil))) (by decide +kernel)
private theorem p10461607183 : Nat.Prime 10461607183 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (13, 1), (6067, 1), (7369, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p6067 (.cons p7369 .nil))))) (by decide +kernel)
private theorem p8179 : Nat.Prime 8179 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (29, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p47 .nil)))) (by decide +kernel)
private theorem p834259 : Nat.Prime 834259 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (17, 1), (8179, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p8179 .nil)))) (by decide +kernel)
private theorem p10461607861 : Nat.Prime 10461607861 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (11, 1), (19, 1), (834259, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p19 (.cons p834259 .nil)))))) (by decide +kernel)
private theorem row25569 : Covered 25569 25570 :=
  one (certified_pair (j:=25569) (d:=339) p10461607183 p10461607861 (by decide +kernel))
private theorem p9719 : Nat.Prime 9719 :=
  certified_prime (a:=17) (f:=[(2, 1), (43, 1), (113, 1)]) (.cons p2 (.cons p43 (.cons p113 .nil))) (by decide +kernel)
private theorem p11701 : Nat.Prime 11701 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (5, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p10462425749 : Nat.Prime 10462425749 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (23, 1), (9719, 1), (11701, 1)]) (.cons p2 (.cons p23 (.cons p9719 (.cons p11701 .nil)))) (by decide +kernel)
private theorem p22271 : Nat.Prime 22271 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (17, 1), (131, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p131 .nil)))) (by decide +kernel)
private theorem p10462425839 : Nat.Prime 10462425839 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 1), (17, 1), (41, 1), (337, 1), (22271, 1)]) (.cons p2 (.cons p17 (.cons p41 (.cons p337 (.cons p22271 .nil))))) (by decide +kernel)
private theorem row25570 : Covered 25570 25571 :=
  one (certified_pair (j:=25570) (d:=45) p10462425749 p10462425839 (by decide +kernel))
private theorem p16673 : Nat.Prime 16673 :=
  certified_prime (a:=3) (f:=[(2, 5), (521, 1)]) (.cons p2 (.cons p521 .nil)) (by decide +kernel)
private theorem p33347 : Nat.Prime 33347 :=
  certified_prime (a:=2) (f:=[(2, 1), (16673, 1)]) (.cons p2 (.cons p16673 .nil)) (by decide +kernel)
private theorem p466859 : Nat.Prime 466859 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (33347, 1)]) (.cons p2 (.cons p7 (.cons p33347 .nil))) (by decide +kernel)
private theorem p10463243909 : Nat.Prime 10463243909 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (13, 1), (431, 1), (466859, 1)]) (.cons p2 (.cons p13 (.cons p431 (.cons p466859 .nil)))) (by decide +kernel)
private theorem p4457 : Nat.Prime 4457 :=
  certified_prime (a:=3) (f:=[(2, 3), (557, 1)]) (.cons p2 (.cons p557 .nil)) (by decide +kernel)
private theorem p6277 : Nat.Prime 6277 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (523, 1)]) (.cons p2 (.cons p3 (.cons p523 .nil))) (by decide +kernel)
private theorem p10463244287 : Nat.Prime 10463244287 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (11, 1), (17, 1), (4457, 1), (6277, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p4457 (.cons p6277 .nil))))) (by decide +kernel)
private theorem row25571 : Covered 25571 25572 :=
  one (certified_pair (j:=25571) (d:=189) p10463243909 p10463244287 (by decide +kernel))
private theorem p4675631 : Nat.Prime 4675631 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (499, 1), (937, 1)]) (.cons p2 (.cons p5 (.cons p499 (.cons p937 .nil)))) (by decide +kernel)
private theorem p10464062179 : Nat.Prime 10464062179 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 1), (3, 1), (373, 1), (4675631, 1)]) (.cons p2 (.cons p3 (.cons p373 (.cons p4675631 .nil)))) (by decide +kernel)
private theorem p53197 : Nat.Prime 53197 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (13, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p31 .nil))))) (by decide +kernel)
private theorem p10464062689 : Nat.Prime 10464062689 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 5), (3, 2), (683, 1), (53197, 1)]) (.cons p2 (.cons p3 (.cons p683 (.cons p53197 .nil)))) (by decide +kernel)
private theorem row25572 : Covered 25572 25573 :=
  one (certified_pair (j:=25572) (d:=255) p10464062179 p10464062689 (by decide +kernel))
private theorem p32609 : Nat.Prime 32609 :=
  certified_prime (a:=3) (f:=[(2, 5), (1019, 1)]) (.cons p2 (.cons p1019 .nil)) (by decide +kernel)
private theorem p23152391 : Nat.Prime 23152391 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (71, 1), (32609, 1)]) (.cons p2 (.cons p5 (.cons p71 (.cons p32609 .nil)))) (by decide +kernel)
private theorem p10464880733 : Nat.Prime 10464880733 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (113, 1), (23152391, 1)]) (.cons p2 (.cons p113 (.cons p23152391 .nil))) (by decide +kernel)
private theorem p16981 : Nat.Prime 16981 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (283, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p283 .nil)))) (by decide +kernel)
private theorem p10271 : Nat.Prime 10271 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (13, 1), (79, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p79 .nil)))) (by decide +kernel)
private theorem p61627 : Nat.Prime 61627 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (10271, 1)]) (.cons p2 (.cons p3 (.cons p10271 .nil))) (by decide +kernel)
private theorem p10464880871 : Nat.Prime 10464880871 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (16981, 1), (61627, 1)]) (.cons p2 (.cons p5 (.cons p16981 (.cons p61627 .nil)))) (by decide +kernel)
private theorem row25573 : Covered 25573 25574 :=
  one (certified_pair (j:=25573) (d:=69) p10464880733 p10464880871 (by decide +kernel))
private theorem p34673 : Nat.Prime 34673 :=
  certified_prime (a:=3) (f:=[(2, 4), (11, 1), (197, 1)]) (.cons p2 (.cons p11 (.cons p197 .nil))) (by decide +kernel)
private theorem p13591817 : Nat.Prime 13591817 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 2), (34673, 1)]) (.cons p2 (.cons p7 (.cons p34673 .nil))) (by decide +kernel)
private theorem p10465699091 : Nat.Prime 10465699091 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (11, 1), (13591817, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p13591817 .nil))))) (by decide +kernel)
private theorem p1069 : Nat.Prime 1069 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p89 .nil))) (by decide +kernel)
private theorem p8960359 : Nat.Prime 8960359 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (127, 1), (1069, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p127 (.cons p1069 .nil))))) (by decide +kernel)
private theorem p10465699313 : Nat.Prime 10465699313 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (73, 1), (8960359, 1)]) (.cons p2 (.cons p73 (.cons p8960359 .nil))) (by decide +kernel)
private theorem row25574 : Covered 25574 25575 :=
  one (certified_pair (j:=25574) (d:=111) p10465699091 p10465699313 (by decide +kernel))
private theorem p10631 : Nat.Prime 10631 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (1063, 1)]) (.cons p2 (.cons p5 (.cons p1063 .nil))) (by decide +kernel)
private theorem p10466517169 : Nat.Prime 10466517169 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 4), (3, 3), (43, 1), (53, 1), (10631, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p53 (.cons p10631 .nil))))) (by decide +kernel)
private theorem p3529 : Nat.Prime 3529 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 2), (7, 2)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p84697 : Nat.Prime 84697 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (3529, 1)]) (.cons p2 (.cons p3 (.cons p3529 .nil))) (by decide +kernel)
private theorem p6436973 : Nat.Prime 6436973 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (84697, 1)]) (.cons p2 (.cons p19 (.cons p84697 .nil))) (by decide +kernel)
private theorem p10466518099 : Nat.Prime 10466518099 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (271, 1), (6436973, 1)]) (.cons p2 (.cons p3 (.cons p271 (.cons p6436973 .nil)))) (by decide +kernel)
private theorem row25575 : Covered 25575 25576 :=
  one (certified_pair (j:=25575) (d:=465) p10466517169 p10466518099 (by decide +kernel))
private theorem p2616833983 : Nat.Prime 2616833983 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (293, 1), (337, 1), (631, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p293 (.cons p337 (.cons p631 .nil)))))) (by decide +kernel)
private theorem p10467335933 : Nat.Prime 10467335933 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (2616833983, 1)]) (.cons p2 (.cons p2616833983 .nil)) (by decide +kernel)
private theorem p196459 : Nat.Prime 196459 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (137, 1), (239, 1)]) (.cons p2 (.cons p3 (.cons p137 (.cons p239 .nil)))) (by decide +kernel)
private theorem p14145049 : Nat.Prime 14145049 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (196459, 1)]) (.cons p2 (.cons p3 (.cons p196459 .nil))) (by decide +kernel)
private theorem p5233668131 : Nat.Prime 5233668131 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (37, 1), (14145049, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p14145049 .nil)))) (by decide +kernel)
private theorem p10467336263 : Nat.Prime 10467336263 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (5233668131, 1)]) (.cons p2 (.cons p5233668131 .nil)) (by decide +kernel)
private theorem row25576 : Covered 25576 25577 :=
  one (certified_pair (j:=25576) (d:=165) p10467335933 p10467336263 (by decide +kernel))
private theorem p3947 : Nat.Prime 3947 :=
  certified_prime (a:=2) (f:=[(2, 1), (1973, 1)]) (.cons p2 (.cons p1973 .nil)) (by decide +kernel)
private theorem p44203 : Nat.Prime 44203 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (53, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p139 .nil)))) (by decide +kernel)
private theorem p1046815447 : Nat.Prime 1046815447 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (3947, 1), (44203, 1)]) (.cons p2 (.cons p3 (.cons p3947 (.cons p44203 .nil)))) (by decide +kernel)
private theorem p10468154471 : Nat.Prime 10468154471 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (5, 1), (1046815447, 1)]) (.cons p2 (.cons p5 (.cons p1046815447 .nil))) (by decide +kernel)
private theorem p5227 : Nat.Prime 5227 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p67 .nil)))) (by decide +kernel)
private theorem p500677 : Nat.Prime 500677 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (3793, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p3793 .nil)))) (by decide +kernel)
private theorem p10468154717 : Nat.Prime 10468154717 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5227, 1), (500677, 1)]) (.cons p2 (.cons p5227 (.cons p500677 .nil))) (by decide +kernel)
private theorem row25577 : Covered 25577 25578 :=
  one (certified_pair (j:=25577) (d:=123) p10468154471 p10468154717 (by decide +kernel))
private theorem p968273 : Nat.Prime 968273 :=
  certified_prime (a:=5) (f:=[(2, 4), (73, 1), (829, 1)]) (.cons p2 (.cons p73 (.cons p829 .nil))) (by decide +kernel)
private theorem p1936547 : Nat.Prime 1936547 :=
  certified_prime (a:=2) (f:=[(2, 1), (968273, 1)]) (.cons p2 (.cons p968273 .nil)) (by decide +kernel)
private theorem p10468973083 : Nat.Prime 10468973083 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (3, 1), (17, 1), (53, 1), (1936547, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p53 (.cons p1936547 .nil))))) (by decide +kernel)
private theorem p126989 : Nat.Prime 126989 :=
  certified_prime (a:=2) (f:=[(2, 2), (53, 1), (599, 1)]) (.cons p2 (.cons p53 (.cons p599 .nil))) (by decide +kernel)
private theorem p10468973161 : Nat.Prime 10468973161 :=
  certified_prime_with_fuel (fuel:=34) (a:=14) (f:=[(2, 3), (3, 2), (5, 1), (229, 1), (126989, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p229 (.cons p126989 .nil))))) (by decide +kernel)
private theorem row25578 : Covered 25578 25579 :=
  one (certified_pair (j:=25578) (d:=39) p10468973083 p10468973161 (by decide +kernel))
private theorem p35449 : Nat.Prime 35449 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (7, 1), (211, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p211 .nil)))) (by decide +kernel)
private theorem p10469791253 : Nat.Prime 10469791253 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (47, 1), (1571, 1), (35449, 1)]) (.cons p2 (.cons p47 (.cons p1571 (.cons p35449 .nil)))) (by decide +kernel)
private theorem p2887 : Nat.Prime 2887 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (13, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p37 .nil)))) (by decide +kernel)
private theorem p19087 : Nat.Prime 19087 :=
  certified_prime (a:=19) (f:=[(2, 1), (3, 1), (3181, 1)]) (.cons p2 (.cons p3 (.cons p3181 .nil))) (by decide +kernel)
private theorem p10469792111 : Nat.Prime 10469792111 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (19, 1), (2887, 1), (19087, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p2887 (.cons p19087 .nil))))) (by decide +kernel)
private theorem row25579 : Covered 25579 25580 :=
  one (certified_pair (j:=25579) (d:=429) p10469791253 p10469792111 (by decide +kernel))
private theorem p2503 : Nat.Prime 2503 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (139, 1)]) (.cons p2 (.cons p3 (.cons p139 .nil))) (by decide +kernel)
private theorem p10253 : Nat.Prime 10253 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (233, 1)]) (.cons p2 (.cons p11 (.cons p233 .nil))) (by decide +kernel)
private theorem p307959109 : Nat.Prime 307959109 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (2503, 1), (10253, 1)]) (.cons p2 (.cons p3 (.cons p2503 (.cons p10253 .nil)))) (by decide +kernel)
private theorem p10470609707 : Nat.Prime 10470609707 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (17, 1), (307959109, 1)]) (.cons p2 (.cons p17 (.cons p307959109 .nil))) (by decide +kernel)
private theorem p8444041 : Nat.Prime 8444041 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 1), (11, 1), (6397, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p6397 .nil))))) (by decide +kernel)
private theorem p10470610841 : Nat.Prime 10470610841 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 1), (31, 1), (8444041, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p8444041 .nil)))) (by decide +kernel)
private theorem row25580 : Covered 25580 25581 :=
  one (certified_pair (j:=25580) (d:=567) p10470609707 p10470610841 (by decide +kernel))
private theorem p29917 : Nat.Prime 29917 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (277, 1)]) (.cons p2 (.cons p3 (.cons p277 .nil))) (by decide +kernel)
private theorem p109077383 : Nat.Prime 109077383 :=
  certified_prime (a:=5) (f:=[(2, 1), (1823, 1), (29917, 1)]) (.cons p2 (.cons p1823 (.cons p29917 .nil))) (by decide +kernel)
private theorem p10471428769 : Nat.Prime 10471428769 :=
  certified_prime_with_fuel (fuel:=34) (a:=33) (f:=[(2, 5), (3, 1), (109077383, 1)]) (.cons p2 (.cons p3 (.cons p109077383 .nil))) (by decide +kernel)
private theorem p2843 : Nat.Prime 2843 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (29, 1)]) (.cons p2 (.cons p7 (.cons p29 .nil))) (by decide +kernel)
private theorem p24239419 : Nat.Prime 24239419 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (7, 2), (29, 1), (2843, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 (.cons p2843 .nil))))) (by decide +kernel)
private theorem p581746057 : Nat.Prime 581746057 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (24239419, 1)]) (.cons p2 (.cons p3 (.cons p24239419 .nil))) (by decide +kernel)
private theorem p10471429027 : Nat.Prime 10471429027 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (3, 2), (581746057, 1)]) (.cons p2 (.cons p3 (.cons p581746057 .nil))) (by decide +kernel)
private theorem row25581 : Covered 25581 25582 :=
  one (certified_pair (j:=25581) (d:=129) p10471428769 p10471429027 (by decide +kernel))
private theorem p374008801 : Nat.Prime 374008801 :=
  certified_prime (a:=14) (f:=[(2, 5), (3, 1), (5, 2), (11, 1), (31, 1), (457, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p31 (.cons p457 .nil)))))) (by decide +kernel)
private theorem p10472246429 : Nat.Prime 10472246429 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (374008801, 1)]) (.cons p2 (.cons p7 (.cons p374008801 .nil))) (by decide +kernel)
private theorem p69371 : Nat.Prime 69371 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (991, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p991 .nil)))) (by decide +kernel)
private theorem p4162261 : Nat.Prime 4162261 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (69371, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p69371 .nil)))) (by decide +kernel)
private theorem p5236124339 : Nat.Prime 5236124339 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (17, 1), (37, 1), (4162261, 1)]) (.cons p2 (.cons p17 (.cons p37 (.cons p4162261 .nil)))) (by decide +kernel)
private theorem p10472248679 : Nat.Prime 10472248679 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5236124339, 1)]) (.cons p2 (.cons p5236124339 .nil)) (by decide +kernel)
private theorem row25582 : Covered 25582 25583 :=
  one (certified_pair (j:=25582) (d:=1125) p10472246429 p10472248679 (by decide +kernel))
private theorem p53653 : Nat.Prime 53653 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (17, 1), (263, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p263 .nil)))) (by decide +kernel)
private theorem p209461313 : Nat.Prime 209461313 :=
  certified_prime (a:=3) (f:=[(2, 6), (61, 1), (53653, 1)]) (.cons p2 (.cons p61 (.cons p53653 .nil))) (by decide +kernel)
private theorem p10473065651 : Nat.Prime 10473065651 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 2), (209461313, 1)]) (.cons p2 (.cons p5 (.cons p209461313 .nil))) (by decide +kernel)
private theorem p3433 : Nat.Prime 3433 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p190669 : Nat.Prime 190669 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (15889, 1)]) (.cons p2 (.cons p3 (.cons p15889 .nil))) (by decide +kernel)
private theorem p10473066833 : Nat.Prime 10473066833 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (3433, 1), (190669, 1)]) (.cons p2 (.cons p3433 (.cons p190669 .nil))) (by decide +kernel)
private theorem row25583 : Covered 25583 25584 :=
  one (certified_pair (j:=25583) (d:=591) p10473065651 p10473066833 (by decide +kernel))
private theorem p49393 : Nat.Prime 49393 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (7, 3)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p42576767 : Nat.Prime 42576767 :=
  certified_prime (a:=5) (f:=[(2, 1), (431, 1), (49393, 1)]) (.cons p2 (.cons p431 (.cons p49393 .nil))) (by decide +kernel)
private theorem p10473884683 : Nat.Prime 10473884683 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (41, 1), (42576767, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p42576767 .nil)))) (by decide +kernel)
private theorem p10473885241 : Nat.Prime 10473885241 :=
  certified_prime_with_fuel (fuel:=34) (a:=19) (f:=[(2, 3), (3, 1), (5, 1), (7, 2), (13, 1), (73, 1), (1877, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 (.cons p73 (.cons p1877 .nil))))))) (by decide +kernel)
private theorem row25584 : Covered 25584 25585 :=
  one (certified_pair (j:=25584) (d:=279) p10473884683 p10473885241 (by decide +kernel))
private theorem p11657 : Nat.Prime 11657 :=
  certified_prime (a:=3) (f:=[(2, 3), (31, 1), (47, 1)]) (.cons p2 (.cons p31 (.cons p47 .nil))) (by decide +kernel)
private theorem p3310589 : Nat.Prime 3310589 :=
  certified_prime (a:=2) (f:=[(2, 2), (71, 1), (11657, 1)]) (.cons p2 (.cons p71 (.cons p11657 .nil))) (by decide +kernel)
private theorem p10474703597 : Nat.Prime 10474703597 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (113, 1), (3310589, 1)]) (.cons p2 (.cons p7 (.cons p113 (.cons p3310589 .nil)))) (by decide +kernel)
private theorem p10477 : Nat.Prime 10477 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (97, 1)]) (.cons p2 (.cons p3 (.cons p97 .nil))) (by decide +kernel)
private theorem p1194379 : Nat.Prime 1194379 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (19, 1), (10477, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p10477 .nil)))) (by decide +kernel)
private theorem p10474703831 : Nat.Prime 10474703831 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (877, 1), (1194379, 1)]) (.cons p2 (.cons p5 (.cons p877 (.cons p1194379 .nil)))) (by decide +kernel)
private theorem row25585 : Covered 25585 25586 :=
  one (certified_pair (j:=25585) (d:=117) p10474703597 p10474703831 (by decide +kernel))
private theorem p61231 : Nat.Prime 61231 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (157, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p157 .nil))))) (by decide +kernel)
private theorem p10475521943 : Nat.Prime 10475521943 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (113, 1), (757, 1), (61231, 1)]) (.cons p2 (.cons p113 (.cons p757 (.cons p61231 .nil)))) (by decide +kernel)
private theorem p154079 : Nat.Prime 154079 :=
  certified_prime (a:=7) (f:=[(2, 1), (41, 1), (1879, 1)]) (.cons p2 (.cons p41 (.cons p1879 .nil))) (by decide +kernel)
private theorem p10475523053 : Nat.Prime 10475523053 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (23, 1), (739, 1), (154079, 1)]) (.cons p2 (.cons p23 (.cons p739 (.cons p154079 .nil)))) (by decide +kernel)
private theorem row25586 : Covered 25586 25587 :=
  one (certified_pair (j:=25586) (d:=555) p10475521943 p10475523053 (by decide +kernel))
private theorem p18679 : Nat.Prime 18679 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (11, 1), (283, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p283 .nil)))) (by decide +kernel)
private theorem p31159 : Nat.Prime 31159 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (577, 1)]) (.cons p2 (.cons p3 (.cons p577 .nil))) (by decide +kernel)
private theorem p10476341299 : Nat.Prime 10476341299 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 2), (18679, 1), (31159, 1)]) (.cons p2 (.cons p3 (.cons p18679 (.cons p31159 .nil)))) (by decide +kernel)
private theorem p437389 : Nat.Prime 437389 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (41, 1), (127, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p41 (.cons p127 .nil))))) (by decide +kernel)
private theorem p10476341329 : Nat.Prime 10476341329 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 4), (3, 1), (499, 1), (437389, 1)]) (.cons p2 (.cons p3 (.cons p499 (.cons p437389 .nil)))) (by decide +kernel)
private theorem row25587 : Covered 25587 25588 :=
  one (certified_pair (j:=25587) (d:=15) p10476341299 p10476341329 (by decide +kernel))
private theorem p4673131 : Nat.Prime 4673131 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 2), (11, 1), (17, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p17 .nil)))))) (by decide +kernel)
private theorem p10477159703 : Nat.Prime 10477159703 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (19, 1), (59, 1), (4673131, 1)]) (.cons p2 (.cons p19 (.cons p59 (.cons p4673131 .nil)))) (by decide +kernel)
private theorem p15731 : Nat.Prime 15731 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 2), (13, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p33301 : Nat.Prime 33301 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 2), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 .nil)))) (by decide +kernel)
private theorem p10477160621 : Nat.Prime 10477160621 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (15731, 1), (33301, 1)]) (.cons p2 (.cons p5 (.cons p15731 (.cons p33301 .nil)))) (by decide +kernel)
private theorem row25588 : Covered 25588 25589 :=
  one (certified_pair (j:=25588) (d:=459) p10477159703 p10477160621 (by decide +kernel))
private theorem p24367393 : Nat.Prime 24367393 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 4), (7, 1), (17, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p79 .nil))))) (by decide +kernel)
private theorem p10477978991 : Nat.Prime 10477978991 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (43, 1), (24367393, 1)]) (.cons p2 (.cons p5 (.cons p43 (.cons p24367393 .nil)))) (by decide +kernel)
private theorem p1319 : Nat.Prime 1319 :=
  certified_prime (a:=13) (f:=[(2, 1), (659, 1)]) (.cons p2 (.cons p659 .nil)) (by decide +kernel)
private theorem p7637011 : Nat.Prime 7637011 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (193, 1), (1319, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p193 (.cons p1319 .nil))))) (by decide +kernel)
private theorem p10477979093 : Nat.Prime 10477979093 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 3), (7637011, 1)]) (.cons p2 (.cons p7 (.cons p7637011 .nil))) (by decide +kernel)
private theorem row25589 : Covered 25589 25590 :=
  one (certified_pair (j:=25589) (d:=51) p10477978991 p10477979093 (by decide +kernel))
private theorem p26783 : Nat.Prime 26783 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (1913, 1)]) (.cons p2 (.cons p7 (.cons p1913 .nil))) (by decide +kernel)
private theorem p4071017 : Nat.Prime 4071017 :=
  certified_prime (a:=3) (f:=[(2, 3), (19, 1), (26783, 1)]) (.cons p2 (.cons p19 (.cons p26783 .nil))) (by decide +kernel)
private theorem p10478797759 : Nat.Prime 10478797759 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (3, 2), (11, 1), (13, 1), (4071017, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p4071017 .nil))))) (by decide +kernel)
private theorem p505051 : Nat.Prime 505051 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 2), (7, 1), (13, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 (.cons p37 .nil)))))) (by decide +kernel)
private theorem p10478798149 : Nat.Prime 10478798149 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (13, 1), (19, 1), (505051, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p19 (.cons p505051 .nil)))))) (by decide +kernel)
private theorem row25590 : Covered 25590 25591 :=
  one (certified_pair (j:=25590) (d:=195) p10478797759 p10478798149 (by decide +kernel))
private theorem p304039 : Nat.Prime 304039 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (19, 1), (127, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p127 .nil))))) (by decide +kernel)
private theorem p10479616253 : Nat.Prime 10479616253 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (1231, 1), (304039, 1)]) (.cons p2 (.cons p7 (.cons p1231 (.cons p304039 .nil)))) (by decide +kernel)
private theorem p12379 : Nat.Prime 12379 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (2063, 1)]) (.cons p2 (.cons p3 (.cons p2063 .nil))) (by decide +kernel)
private theorem p5867647 : Nat.Prime 5867647 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (79, 1), (12379, 1)]) (.cons p2 (.cons p3 (.cons p79 (.cons p12379 .nil)))) (by decide +kernel)
private theorem p10479617543 : Nat.Prime 10479617543 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (19, 1), (47, 1), (5867647, 1)]) (.cons p2 (.cons p19 (.cons p47 (.cons p5867647 .nil)))) (by decide +kernel)
private theorem row25591 : Covered 25591 25592 :=
  one (certified_pair (j:=25591) (d:=645) p10479616253 p10479617543 (by decide +kernel))
private theorem p10480435571 : Nat.Prime 10480435571 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (11, 2), (17, 1), (29, 1), (17569, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p17 (.cons p29 (.cons p17569 .nil)))))) (by decide +kernel)
private theorem p4925017 : Nat.Prime 4925017 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (151, 2)]) (.cons p2 (.cons p3 (.cons p151 .nil))) (by decide +kernel)
private theorem p10480436177 : Nat.Prime 10480436177 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (7, 1), (19, 1), (4925017, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p4925017 .nil)))) (by decide +kernel)
private theorem row25592 : Covered 25592 25593 :=
  one (certified_pair (j:=25592) (d:=303) p10480435571 p10480436177 (by decide +kernel))
private theorem p3413 : Nat.Prime 3413 :=
  certified_prime (a:=2) (f:=[(2, 2), (853, 1)]) (.cons p2 (.cons p853 .nil)) (by decide +kernel)
private theorem p116458387 : Nat.Prime 116458387 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 2), (47, 1), (3413, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p47 (.cons p3413 .nil))))) (by decide +kernel)
private theorem p10481254831 : Nat.Prime 10481254831 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 1), (3, 2), (5, 1), (116458387, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p116458387 .nil)))) (by decide +kernel)
private theorem p6469 : Nat.Prime 6469 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p135019 : Nat.Prime 135019 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (13, 1), (577, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p577 .nil)))) (by decide +kernel)
private theorem p10481254933 : Nat.Prime 10481254933 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 2), (3, 1), (6469, 1), (135019, 1)]) (.cons p2 (.cons p3 (.cons p6469 (.cons p135019 .nil)))) (by decide +kernel)
private theorem row25593 : Covered 25593 25594 :=
  one (certified_pair (j:=25593) (d:=51) p10481254831 p10481254933 (by decide +kernel))
private theorem p649769 : Nat.Prime 649769 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (41, 1), (283, 1)]) (.cons p2 (.cons p7 (.cons p41 (.cons p283 .nil)))) (by decide +kernel)
private theorem p48082907 : Nat.Prime 48082907 :=
  certified_prime (a:=2) (f:=[(2, 1), (37, 1), (649769, 1)]) (.cons p2 (.cons p37 (.cons p649769 .nil))) (by decide +kernel)
private theorem p10482073727 : Nat.Prime 10482073727 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (109, 1), (48082907, 1)]) (.cons p2 (.cons p109 (.cons p48082907 .nil))) (by decide +kernel)
private theorem p11261 : Nat.Prime 11261 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (563, 1)]) (.cons p2 (.cons p5 (.cons p563 .nil))) (by decide +kernel)
private theorem p67567 : Nat.Prime 67567 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11261, 1)]) (.cons p2 (.cons p3 (.cons p11261 .nil))) (by decide +kernel)
private theorem p2620518529 : Nat.Prime 2620518529 :=
  certified_prime (a:=7) (f:=[(2, 7), (3, 1), (101, 1), (67567, 1)]) (.cons p2 (.cons p3 (.cons p101 (.cons p67567 .nil)))) (by decide +kernel)
private theorem p10482074117 : Nat.Prime 10482074117 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (2620518529, 1)]) (.cons p2 (.cons p2620518529 .nil)) (by decide +kernel)
private theorem row25594 : Covered 25594 25595 :=
  one (certified_pair (j:=25594) (d:=195) p10482073727 p10482074117 (by decide +kernel))
private theorem p6133 : Nat.Prime 6133 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p73 .nil)))) (by decide +kernel)
private theorem p10482891581 : Nat.Prime 10482891581 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (29, 1), (421, 1), (6133, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p29 (.cons p421 (.cons p6133 .nil)))))) (by decide +kernel)
private theorem p19963 : Nat.Prime 19963 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (1109, 1)]) (.cons p2 (.cons p3 (.cons p1109 .nil))) (by decide +kernel)
private theorem p2834747 : Nat.Prime 2834747 :=
  certified_prime (a:=2) (f:=[(2, 1), (71, 1), (19963, 1)]) (.cons p2 (.cons p71 (.cons p19963 .nil))) (by decide +kernel)
private theorem p10482894407 : Nat.Prime 10482894407 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (43, 2), (2834747, 1)]) (.cons p2 (.cons p43 (.cons p2834747 .nil))) (by decide +kernel)
private theorem row25595 : Covered 25595 25596 :=
  one (certified_pair (j:=25595) (d:=1413) p10482891581 p10482894407 (by decide +kernel))
private theorem p74201 : Nat.Prime 74201 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 2), (7, 1), (53, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p53 .nil)))) (by decide +kernel)
private theorem p10483710889 : Nat.Prime 10483710889 :=
  certified_prime_with_fuel (fuel:=34) (a:=17) (f:=[(2, 3), (3, 1), (7, 1), (29, 2), (74201, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 (.cons p74201 .nil))))) (by decide +kernel)
private theorem p3761 : Nat.Prime 3761 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (47, 1)]) (.cons p2 (.cons p5 (.cons p47 .nil))) (by decide +kernel)
private theorem p7523 : Nat.Prime 7523 :=
  certified_prime (a:=2) (f:=[(2, 1), (3761, 1)]) (.cons p2 (.cons p3761 .nil)) (by decide +kernel)
private theorem p45139 : Nat.Prime 45139 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7523, 1)]) (.cons p2 (.cons p3 (.cons p7523 .nil))) (by decide +kernel)
private theorem p10483713307 : Nat.Prime 10483713307 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 3), (11, 1), (17, 1), (23, 1), (45139, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 (.cons p23 (.cons p45139 .nil)))))) (by decide +kernel)
private theorem row25596 : Covered 25596 25597 :=
  one (certified_pair (j:=25596) (d:=1209) p10483710889 p10483713307 (by decide +kernel))
private theorem p51199 : Nat.Prime 51199 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 1), (7, 1), (23, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 (.cons p53 .nil))))) (by decide +kernel)
private theorem p1048453123 : Nat.Prime 1048453123 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (3413, 1), (51199, 1)]) (.cons p2 (.cons p3 (.cons p3413 (.cons p51199 .nil)))) (by decide +kernel)
private theorem p10484531231 : Nat.Prime 10484531231 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (5, 1), (1048453123, 1)]) (.cons p2 (.cons p5 (.cons p1048453123 .nil))) (by decide +kernel)
private theorem p10484531237 : Nat.Prime 10484531237 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (51197, 2)]) (.cons p2 (.cons p51197 .nil)) (by decide +kernel)
private theorem row25597 : Covered 25597 25598 :=
  one (certified_pair (j:=25597) (d:=3) p10484531231 p10484531237 (by decide +kernel))
private theorem p3617 : Nat.Prime 3617 :=
  certified_prime (a:=3) (f:=[(2, 5), (113, 1)]) (.cons p2 (.cons p113 .nil)) (by decide +kernel)
private theorem p10485350237 : Nat.Prime 10485350237 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (17, 1), (89, 1), (479, 1), (3617, 1)]) (.cons p2 (.cons p17 (.cons p89 (.cons p479 (.cons p3617 .nil))))) (by decide +kernel)
private theorem p277097 : Nat.Prime 277097 :=
  certified_prime (a:=3) (f:=[(2, 3), (19, 1), (1823, 1)]) (.cons p2 (.cons p19 (.cons p1823 .nil))) (by decide +kernel)
private theorem p121922681 : Nat.Prime 121922681 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (11, 1), (277097, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p277097 .nil)))) (by decide +kernel)
private theorem p10485350567 : Nat.Prime 10485350567 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (43, 1), (121922681, 1)]) (.cons p2 (.cons p43 (.cons p121922681 .nil))) (by decide +kernel)
private theorem row25598 : Covered 25598 25599 :=
  one (certified_pair (j:=25598) (d:=165) p10485350237 p10485350567 (by decide +kernel))
private theorem p641827 : Nat.Prime 641827 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (181, 1), (197, 1)]) (.cons p2 (.cons p3 (.cons p181 (.cons p197 .nil)))) (by decide +kernel)
private theorem p10486169527 : Nat.Prime 10486169527 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (3, 1), (7, 1), (389, 1), (641827, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p389 (.cons p641827 .nil))))) (by decide +kernel)
private theorem p7104451 : Nat.Prime 7104451 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (47363, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p47363 .nil)))) (by decide +kernel)
private theorem p10486169677 : Nat.Prime 10486169677 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 2), (3, 2), (41, 1), (7104451, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p7104451 .nil)))) (by decide +kernel)
private theorem row25599 : Covered 25599 25600 :=
  one (certified_pair (j:=25599) (d:=75) p10486169527 p10486169677 (by decide +kernel))

theorem block25088 : Covered 25088 25600 :=
  (join (join (join (join (join (join (join (join (join row25088 row25089) (join row25090 row25091)) (join (join row25092 row25093) (join row25094 row25095))) (join (join (join row25096 row25097) (join row25098 row25099)) (join (join row25100 row25101) (join row25102 row25103)))) (join (join (join (join row25104 row25105) (join row25106 row25107)) (join (join row25108 row25109) (join row25110 row25111))) (join (join (join row25112 row25113) (join row25114 row25115)) (join (join row25116 row25117) (join row25118 row25119))))) (join (join (join (join (join row25120 row25121) (join row25122 row25123)) (join (join row25124 row25125) (join row25126 row25127))) (join (join (join row25128 row25129) (join row25130 row25131)) (join (join row25132 row25133) (join row25134 row25135)))) (join (join (join (join row25136 row25137) (join row25138 row25139)) (join (join row25140 row25141) (join row25142 row25143))) (join (join (join row25144 row25145) (join row25146 row25147)) (join (join row25148 row25149) (join row25150 row25151)))))) (join (join (join (join (join (join row25152 row25153) (join row25154 row25155)) (join (join row25156 row25157) (join row25158 row25159))) (join (join (join row25160 row25161) (join row25162 row25163)) (join (join row25164 row25165) (join row25166 row25167)))) (join (join (join (join row25168 row25169) (join row25170 row25171)) (join (join row25172 row25173) (join row25174 row25175))) (join (join (join row25176 row25177) (join row25178 row25179)) (join (join row25180 row25181) (join row25182 row25183))))) (join (join (join (join (join row25184 row25185) (join row25186 row25187)) (join (join row25188 row25189) (join row25190 row25191))) (join (join (join row25192 row25193) (join row25194 row25195)) (join (join row25196 row25197) (join row25198 row25199)))) (join (join (join (join row25200 row25201) (join row25202 row25203)) (join (join row25204 row25205) (join row25206 row25207))) (join (join (join row25208 row25209) (join row25210 row25211)) (join (join row25212 row25213) (join row25214 row25215))))))) (join (join (join (join (join (join (join row25216 row25217) (join row25218 row25219)) (join (join row25220 row25221) (join row25222 row25223))) (join (join (join row25224 row25225) (join row25226 row25227)) (join (join row25228 row25229) (join row25230 row25231)))) (join (join (join (join row25232 row25233) (join row25234 row25235)) (join (join row25236 row25237) (join row25238 row25239))) (join (join (join row25240 row25241) (join row25242 row25243)) (join (join row25244 row25245) (join row25246 row25247))))) (join (join (join (join (join row25248 row25249) (join row25250 row25251)) (join (join row25252 row25253) (join row25254 row25255))) (join (join (join row25256 row25257) (join row25258 row25259)) (join (join row25260 row25261) (join row25262 row25263)))) (join (join (join (join row25264 row25265) (join row25266 row25267)) (join (join row25268 row25269) (join row25270 row25271))) (join (join (join row25272 row25273) (join row25274 row25275)) (join (join row25276 row25277) (join row25278 row25279)))))) (join (join (join (join (join (join row25280 row25281) (join row25282 row25283)) (join (join row25284 row25285) (join row25286 row25287))) (join (join (join row25288 row25289) (join row25290 row25291)) (join (join row25292 row25293) (join row25294 row25295)))) (join (join (join (join row25296 row25297) (join row25298 row25299)) (join (join row25300 row25301) (join row25302 row25303))) (join (join (join row25304 row25305) (join row25306 row25307)) (join (join row25308 row25309) (join row25310 row25311))))) (join (join (join (join (join row25312 row25313) (join row25314 row25315)) (join (join row25316 row25317) (join row25318 row25319))) (join (join (join row25320 row25321) (join row25322 row25323)) (join (join row25324 row25325) (join row25326 row25327)))) (join (join (join (join row25328 row25329) (join row25330 row25331)) (join (join row25332 row25333) (join row25334 row25335))) (join (join (join row25336 row25337) (join row25338 row25339)) (join (join row25340 row25341) (join row25342 row25343)))))))) (join (join (join (join (join (join (join (join row25344 row25345) (join row25346 row25347)) (join (join row25348 row25349) (join row25350 row25351))) (join (join (join row25352 row25353) (join row25354 row25355)) (join (join row25356 row25357) (join row25358 row25359)))) (join (join (join (join row25360 row25361) (join row25362 row25363)) (join (join row25364 row25365) (join row25366 row25367))) (join (join (join row25368 row25369) (join row25370 row25371)) (join (join row25372 row25373) (join row25374 row25375))))) (join (join (join (join (join row25376 row25377) (join row25378 row25379)) (join (join row25380 row25381) (join row25382 row25383))) (join (join (join row25384 row25385) (join row25386 row25387)) (join (join row25388 row25389) (join row25390 row25391)))) (join (join (join (join row25392 row25393) (join row25394 row25395)) (join (join row25396 row25397) (join row25398 row25399))) (join (join (join row25400 row25401) (join row25402 row25403)) (join (join row25404 row25405) (join row25406 row25407)))))) (join (join (join (join (join (join row25408 row25409) (join row25410 row25411)) (join (join row25412 row25413) (join row25414 row25415))) (join (join (join row25416 row25417) (join row25418 row25419)) (join (join row25420 row25421) (join row25422 row25423)))) (join (join (join (join row25424 row25425) (join row25426 row25427)) (join (join row25428 row25429) (join row25430 row25431))) (join (join (join row25432 row25433) (join row25434 row25435)) (join (join row25436 row25437) (join row25438 row25439))))) (join (join (join (join (join row25440 row25441) (join row25442 row25443)) (join (join row25444 row25445) (join row25446 row25447))) (join (join (join row25448 row25449) (join row25450 row25451)) (join (join row25452 row25453) (join row25454 row25455)))) (join (join (join (join row25456 row25457) (join row25458 row25459)) (join (join row25460 row25461) (join row25462 row25463))) (join (join (join row25464 row25465) (join row25466 row25467)) (join (join row25468 row25469) (join row25470 row25471))))))) (join (join (join (join (join (join (join row25472 row25473) (join row25474 row25475)) (join (join row25476 row25477) (join row25478 row25479))) (join (join (join row25480 row25481) (join row25482 row25483)) (join (join row25484 row25485) (join row25486 row25487)))) (join (join (join (join row25488 row25489) (join row25490 row25491)) (join (join row25492 row25493) (join row25494 row25495))) (join (join (join row25496 row25497) (join row25498 row25499)) (join (join row25500 row25501) (join row25502 row25503))))) (join (join (join (join (join row25504 row25505) (join row25506 row25507)) (join (join row25508 row25509) (join row25510 row25511))) (join (join (join row25512 row25513) (join row25514 row25515)) (join (join row25516 row25517) (join row25518 row25519)))) (join (join (join (join row25520 row25521) (join row25522 row25523)) (join (join row25524 row25525) (join row25526 row25527))) (join (join (join row25528 row25529) (join row25530 row25531)) (join (join row25532 row25533) (join row25534 row25535)))))) (join (join (join (join (join (join row25536 row25537) (join row25538 row25539)) (join (join row25540 row25541) (join row25542 row25543))) (join (join (join row25544 row25545) (join row25546 row25547)) (join (join row25548 row25549) (join row25550 row25551)))) (join (join (join (join row25552 row25553) (join row25554 row25555)) (join (join row25556 row25557) (join row25558 row25559))) (join (join (join row25560 row25561) (join row25562 row25563)) (join (join row25564 row25565) (join row25566 row25567))))) (join (join (join (join (join row25568 row25569) (join row25570 row25571)) (join (join row25572 row25573) (join row25574 row25575))) (join (join (join row25576 row25577) (join row25578 row25579)) (join (join row25580 row25581) (join row25582 row25583)))) (join (join (join (join row25584 row25585) (join row25586 row25587)) (join (join row25588 row25589) (join row25590 row25591))) (join (join (join row25592 row25593) (join row25594 row25595)) (join (join row25596 row25597) (join row25598 row25599)))))))))

end Erdos470PrimePairs.Finite
