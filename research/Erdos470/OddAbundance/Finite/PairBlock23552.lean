module
public import PairLucas

public section
namespace Erdos470PrimePairs.Finite

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

private theorem p2 : Nat.Prime 2 := by norm_num
private theorem p5 : Nat.Prime 5 := by norm_num
private theorem p3 : Nat.Prime 3 := by norm_num
private theorem p13 : Nat.Prime 13 := by norm_num
private theorem p131 : Nat.Prime 131 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p3931 : Nat.Prime 3931 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p131 .nil)))) (by decide +kernel)
private theorem p47 : Nat.Prime 47 := by norm_num
private theorem p1129 : Nat.Prime 1129 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p112901 : Nat.Prime 112901 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (1129, 1)]) (.cons p2 (.cons p5 (.cons p1129 .nil))) (by decide +kernel)
private theorem p8876276621 : Nat.Prime 8876276621 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (3931, 1), (112901, 1)]) (.cons p2 (.cons p5 (.cons p3931 (.cons p112901 .nil)))) (by decide +kernel)
private theorem p7 : Nat.Prime 7 := by norm_num
private theorem p17 : Nat.Prime 17 := by norm_num
private theorem p137 : Nat.Prime 137 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1)]) (.cons p2 (.cons p17 .nil)) (by decide +kernel)
private theorem p1097 : Nat.Prime 1097 :=
  certified_prime (a:=3) (f:=[(2, 3), (137, 1)]) (.cons p2 (.cons p137 .nil)) (by decide +kernel)
private theorem p23 : Nat.Prime 23 := by norm_num
private theorem p29 : Nat.Prime 29 := by norm_num
private theorem p349 : Nat.Prime 349 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p48163 : Nat.Prime 48163 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (23, 1), (349, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p349 .nil)))) (by decide +kernel)
private theorem p288979 : Nat.Prime 288979 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (48163, 1)]) (.cons p2 (.cons p3 (.cons p48163 .nil))) (by decide +kernel)
private theorem p4438139483 : Nat.Prime 4438139483 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (1097, 1), (288979, 1)]) (.cons p2 (.cons p7 (.cons p1097 (.cons p288979 .nil)))) (by decide +kernel)
private theorem p8876278967 : Nat.Prime 8876278967 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (4438139483, 1)]) (.cons p2 (.cons p4438139483 .nil)) (by decide +kernel)
private theorem row23552 : Covered 23552 23553 :=
  one (certified_pair (j:=23552) (d:=1173) p8876276621 p8876278967 (by decide +kernel))
private theorem p2621 : Nat.Prime 2621 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (131, 1)]) (.cons p2 (.cons p5 (.cons p131 .nil))) (by decide +kernel)
private theorem p471781 : Nat.Prime 471781 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (5, 1), (2621, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2621 .nil)))) (by decide +kernel)
private theorem p92469077 : Nat.Prime 92469077 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 2), (471781, 1)]) (.cons p2 (.cons p7 (.cons p471781 .nil))) (by decide +kernel)
private theorem p8877031393 : Nat.Prime 8877031393 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 5), (3, 1), (92469077, 1)]) (.cons p2 (.cons p3 (.cons p92469077 .nil))) (by decide +kernel)
private theorem p53 : Nat.Prime 53 := by norm_num
private theorem p107 : Nat.Prime 107 :=
  certified_prime (a:=2) (f:=[(2, 1), (53, 1)]) (.cons p2 (.cons p53 .nil)) (by decide +kernel)
private theorem p71 : Nat.Prime 71 := by norm_num
private theorem p569 : Nat.Prime 569 :=
  certified_prime (a:=3) (f:=[(2, 3), (71, 1)]) (.cons p2 (.cons p71 .nil)) (by decide +kernel)
private theorem p30727 : Nat.Prime 30727 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (569, 1)]) (.cons p2 (.cons p3 (.cons p569 .nil))) (by decide +kernel)
private theorem p6575579 : Nat.Prime 6575579 :=
  certified_prime (a:=2) (f:=[(2, 1), (107, 1), (30727, 1)]) (.cons p2 (.cons p107 (.cons p30727 .nil))) (by decide +kernel)
private theorem p8877031651 : Nat.Prime 8877031651 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 3), (5, 2), (6575579, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p6575579 .nil)))) (by decide +kernel)
private theorem row23553 : Covered 23553 23554 :=
  one (certified_pair (j:=23553) (d:=129) p8877031393 p8877031651 (by decide +kernel))
private theorem p19 : Nat.Prime 19 := by norm_num
private theorem p11 : Nat.Prime 11 := by norm_num
private theorem p2003 : Nat.Prime 2003 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p67 : Nat.Prime 67 := by norm_num
private theorem p2011 : Nat.Prime 2011 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p67 .nil)))) (by decide +kernel)
private theorem p8877784733 : Nat.Prime 8877784733 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (19, 1), (29, 1), (2003, 1), (2011, 1)]) (.cons p2 (.cons p19 (.cons p29 (.cons p2003 (.cons p2011 .nil))))) (by decide +kernel)
private theorem p79 : Nat.Prime 79 := by norm_num
private theorem p199 : Nat.Prime 199 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p797 : Nat.Prime 797 :=
  certified_prime (a:=2) (f:=[(2, 2), (199, 1)]) (.cons p2 (.cons p199 .nil)) (by decide +kernel)
private theorem p3148151 : Nat.Prime 3148151 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 2), (79, 1), (797, 1)]) (.cons p2 (.cons p5 (.cons p79 (.cons p797 .nil)))) (by decide +kernel)
private theorem p887778583 : Nat.Prime 887778583 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (47, 1), (3148151, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p3148151 .nil)))) (by decide +kernel)
private theorem p8877785831 : Nat.Prime 8877785831 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 1), (5, 1), (887778583, 1)]) (.cons p2 (.cons p5 (.cons p887778583 .nil))) (by decide +kernel)
private theorem row23554 : Covered 23554 23555 :=
  one (certified_pair (j:=23554) (d:=549) p8877784733 p8877785831 (by decide +kernel))
private theorem p59 : Nat.Prime 59 := by norm_num
private theorem p83 : Nat.Prime 83 := by norm_num
private theorem p2781497 : Nat.Prime 2781497 :=
  certified_prime (a:=3) (f:=[(2, 3), (59, 1), (71, 1), (83, 1)]) (.cons p2 (.cons p59 (.cons p71 (.cons p83 .nil)))) (by decide +kernel)
private theorem p16688983 : Nat.Prime 16688983 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (2781497, 1)]) (.cons p2 (.cons p3 (.cons p2781497 .nil))) (by decide +kernel)
private theorem p8878538957 : Nat.Prime 8878538957 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (19, 1), (16688983, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p16688983 .nil)))) (by decide +kernel)
private theorem p31 : Nat.Prime 31 := by norm_num
private theorem p283 : Nat.Prime 283 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p101 : Nat.Prime 101 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p167 : Nat.Prime 167 :=
  certified_prime (a:=5) (f:=[(2, 1), (83, 1)]) (.cons p2 (.cons p83 .nil)) (by decide +kernel)
private theorem p101203 : Nat.Prime 101203 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (101, 1), (167, 1)]) (.cons p2 (.cons p3 (.cons p101 (.cons p167 .nil)))) (by decide +kernel)
private theorem p8878539191 : Nat.Prime 8878539191 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (5, 1), (31, 1), (283, 1), (101203, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p283 (.cons p101203 .nil))))) (by decide +kernel)
private theorem row23555 : Covered 23555 23556 :=
  one (certified_pair (j:=23555) (d:=117) p8878538957 p8878539191 (by decide +kernel))
private theorem p1601 : Nat.Prime 1601 :=
  certified_prime (a:=3) (f:=[(2, 6), (5, 2)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p3203 : Nat.Prime 3203 :=
  certified_prime (a:=2) (f:=[(2, 1), (1601, 1)]) (.cons p2 (.cons p1601 .nil)) (by decide +kernel)
private theorem p76873 : Nat.Prime 76873 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (3203, 1)]) (.cons p2 (.cons p3 (.cons p3203 .nil))) (by decide +kernel)
private theorem p8879292739 : Nat.Prime 8879292739 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 4), (23, 1), (31, 1), (76873, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p31 (.cons p76873 .nil))))) (by decide +kernel)
private theorem p73 : Nat.Prime 73 := by norm_num
private theorem p12119 : Nat.Prime 12119 :=
  certified_prime (a:=7) (f:=[(2, 1), (73, 1), (83, 1)]) (.cons p2 (.cons p73 (.cons p83 .nil))) (by decide +kernel)
private theorem p218143 : Nat.Prime 218143 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (12119, 1)]) (.cons p2 (.cons p3 (.cons p12119 .nil))) (by decide +kernel)
private theorem p23123159 : Nat.Prime 23123159 :=
  certified_prime (a:=11) (f:=[(2, 1), (53, 1), (218143, 1)]) (.cons p2 (.cons p53 (.cons p218143 .nil))) (by decide +kernel)
private theorem p8879293057 : Nat.Prime 8879293057 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 7), (3, 1), (23123159, 1)]) (.cons p2 (.cons p3 (.cons p23123159 .nil))) (by decide +kernel)
private theorem row23556 : Covered 23556 23557 :=
  one (certified_pair (j:=23556) (d:=159) p8879292739 p8879293057 (by decide +kernel))
private theorem p3163 : Nat.Prime 3163 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p31 .nil)))) (by decide +kernel)
private theorem p491 : Nat.Prime 491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 2)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p983 : Nat.Prime 983 :=
  certified_prime (a:=5) (f:=[(2, 1), (491, 1)]) (.cons p2 (.cons p491 .nil)) (by decide +kernel)
private theorem p100267 : Nat.Prime 100267 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (17, 1), (983, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p983 .nil)))) (by decide +kernel)
private theorem p8880046589 : Nat.Prime 8880046589 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (3163, 1), (100267, 1)]) (.cons p2 (.cons p7 (.cons p3163 (.cons p100267 .nil)))) (by decide +kernel)
private theorem p113 : Nat.Prime 113 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p139 : Nat.Prime 139 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p2141 : Nat.Prime 2141 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (107, 1)]) (.cons p2 (.cons p5 (.cons p107 .nil))) (by decide +kernel)
private theorem p4283 : Nat.Prime 4283 :=
  certified_prime (a:=2) (f:=[(2, 1), (2141, 1)]) (.cons p2 (.cons p2141 .nil)) (by decide +kernel)
private theorem p39292243 : Nat.Prime 39292243 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (139, 1), (4283, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p139 (.cons p4283 .nil))))) (by decide +kernel)
private theorem p8880046919 : Nat.Prime 8880046919 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (113, 1), (39292243, 1)]) (.cons p2 (.cons p113 (.cons p39292243 .nil))) (by decide +kernel)
private theorem row23557 : Covered 23557 23558 :=
  one (certified_pair (j:=23557) (d:=165) p8880046589 p8880046919 (by decide +kernel))
private theorem p151 : Nat.Prime 151 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p23557 : Nat.Prime 23557 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (13, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p151 .nil)))) (by decide +kernel)
private theorem p100918189 : Nat.Prime 100918189 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (7, 1), (17, 1), (23557, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p23557 .nil))))) (by decide +kernel)
private theorem p8880800633 : Nat.Prime 8880800633 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (11, 1), (100918189, 1)]) (.cons p2 (.cons p11 (.cons p100918189 .nil))) (by decide +kernel)
private theorem p37 : Nat.Prime 37 := by norm_num
private theorem p157 : Nat.Prime 157 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p6343429 : Nat.Prime 6343429 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (13, 1), (37, 1), (157, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p37 (.cons p157 .nil)))))) (by decide +kernel)
private theorem p177616013 : Nat.Prime 177616013 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (6343429, 1)]) (.cons p2 (.cons p7 (.cons p6343429 .nil))) (by decide +kernel)
private theorem p8880800651 : Nat.Prime 8880800651 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (5, 2), (177616013, 1)]) (.cons p2 (.cons p5 (.cons p177616013 .nil))) (by decide +kernel)
private theorem row23558 : Covered 23558 23559 :=
  one (certified_pair (j:=23558) (d:=9) p8880800633 p8880800651 (by decide +kernel))
private theorem p3637 : Nat.Prime 3637 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (101, 1)]) (.cons p2 (.cons p3 (.cons p101 .nil))) (by decide +kernel)
private theorem p29605181 : Nat.Prime 29605181 :=
  certified_prime (a:=10) (f:=[(2, 2), (5, 1), (11, 1), (37, 1), (3637, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p37 (.cons p3637 .nil))))) (by decide +kernel)
private theorem p8881554301 : Nat.Prime 8881554301 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 2), (3, 1), (5, 2), (29605181, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29605181 .nil)))) (by decide +kernel)
private theorem p307 : Nat.Prime 307 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p61 : Nat.Prime 61 := by norm_num
private theorem p941 : Nat.Prime 941 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (47, 1)]) (.cons p2 (.cons p5 (.cons p47 .nil))) (by decide +kernel)
private theorem p688813 : Nat.Prime 688813 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (61, 1), (941, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p941 .nil)))) (by decide +kernel)
private theorem p8881554823 : Nat.Prime 8881554823 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (307, 1), (688813, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p307 (.cons p688813 .nil))))) (by decide +kernel)
private theorem row23559 : Covered 23559 23560 :=
  one (certified_pair (j:=23559) (d:=261) p8881554301 p8881554823 (by decide +kernel))
private theorem p673 : Nat.Prime 673 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p39653161 : Nat.Prime 39653161 :=
  certified_prime (a:=23) (f:=[(2, 3), (3, 1), (5, 1), (491, 1), (673, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p491 (.cons p673 .nil))))) (by decide +kernel)
private theorem p634450577 : Nat.Prime 634450577 :=
  certified_prime (a:=3) (f:=[(2, 4), (39653161, 1)]) (.cons p2 (.cons p39653161 .nil)) (by decide +kernel)
private theorem p8882308079 : Nat.Prime 8882308079 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 1), (7, 1), (634450577, 1)]) (.cons p2 (.cons p7 (.cons p634450577 .nil))) (by decide +kernel)
private theorem p1213 : Nat.Prime 1213 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p101 .nil))) (by decide +kernel)
private theorem p49477 : Nat.Prime 49477 :=
  certified_prime (a:=11) (f:=[(2, 2), (3, 1), (7, 1), (19, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p31 .nil))))) (by decide +kernel)
private theorem p8882308949 : Nat.Prime 8882308949 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (37, 1), (1213, 1), (49477, 1)]) (.cons p2 (.cons p37 (.cons p1213 (.cons p49477 .nil)))) (by decide +kernel)
private theorem row23560 : Covered 23560 23561 :=
  one (certified_pair (j:=23560) (d:=435) p8882308079 p8882308949 (by decide +kernel))
private theorem p461 : Nat.Prime 461 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p23 .nil))) (by decide +kernel)
private theorem p3571 : Nat.Prime 3571 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p17 .nil))))) (by decide +kernel)
private theorem p8883062477 : Nat.Prime 8883062477 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 2), (19, 1), (71, 1), (461, 1), (3571, 1)]) (.cons p2 (.cons p19 (.cons p71 (.cons p461 (.cons p3571 .nil))))) (by decide +kernel)
private theorem p227 : Nat.Prime 227 :=
  certified_prime (a:=2) (f:=[(2, 1), (113, 1)]) (.cons p2 (.cons p113 .nil)) (by decide +kernel)
private theorem p41 : Nat.Prime 41 := by norm_num
private theorem p889373 : Nat.Prime 889373 :=
  certified_prime (a:=3) (f:=[(2, 2), (11, 1), (17, 1), (29, 1), (41, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p29 (.cons p41 .nil))))) (by decide +kernel)
private theorem p1778747 : Nat.Prime 1778747 :=
  certified_prime (a:=2) (f:=[(2, 1), (889373, 1)]) (.cons p2 (.cons p889373 .nil)) (by decide +kernel)
private theorem p8883062519 : Nat.Prime 8883062519 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (11, 1), (227, 1), (1778747, 1)]) (.cons p2 (.cons p11 (.cons p227 (.cons p1778747 .nil)))) (by decide +kernel)
private theorem row23561 : Covered 23561 23562 :=
  one (certified_pair (j:=23561) (d:=21) p8883062477 p8883062519 (by decide +kernel))
private theorem p97 : Nat.Prime 97 := by norm_num
private theorem p409 : Nat.Prime 409 :=
  certified_prime (a:=21) (f:=[(2, 3), (3, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p311 : Nat.Prime 311 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (31, 1)]) (.cons p2 (.cons p5 (.cons p31 .nil))) (by decide +kernel)
private theorem p37321 : Nat.Prime 37321 :=
  certified_prime (a:=23) (f:=[(2, 3), (3, 1), (5, 1), (311, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p311 .nil)))) (by decide +kernel)
private theorem p8883816199 : Nat.Prime 8883816199 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (97, 1), (409, 1), (37321, 1)]) (.cons p2 (.cons p3 (.cons p97 (.cons p409 (.cons p37321 .nil))))) (by decide +kernel)
private theorem p103 : Nat.Prime 103 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p7829 : Nat.Prime 7829 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (103, 1)]) (.cons p2 (.cons p19 (.cons p103 .nil))) (by decide +kernel)
private theorem p197 : Nat.Prime 197 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p94561 : Nat.Prime 94561 :=
  certified_prime (a:=14) (f:=[(2, 5), (3, 1), (5, 1), (197, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p197 .nil)))) (by decide +kernel)
private theorem p8883816829 : Nat.Prime 8883816829 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (7829, 1), (94561, 1)]) (.cons p2 (.cons p3 (.cons p7829 (.cons p94561 .nil)))) (by decide +kernel)
private theorem row23562 : Covered 23562 23563 :=
  one (certified_pair (j:=23562) (d:=315) p8883816199 p8883816829 (by decide +kernel))
private theorem p149 : Nat.Prime 149 :=
  certified_prime (a:=2) (f:=[(2, 2), (37, 1)]) (.cons p2 (.cons p37 .nil)) (by decide +kernel)
private theorem p1171 : Nat.Prime 1171 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p88997 : Nat.Prime 88997 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (1171, 1)]) (.cons p2 (.cons p19 (.cons p1171 .nil))) (by decide +kernel)
private theorem p8884570511 : Nat.Prime 8884570511 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (5, 1), (67, 1), (149, 1), (88997, 1)]) (.cons p2 (.cons p5 (.cons p67 (.cons p149 (.cons p88997 .nil))))) (by decide +kernel)
private theorem p89 : Nat.Prime 89 := by norm_num
private theorem p179 : Nat.Prime 179 :=
  certified_prime (a:=2) (f:=[(2, 1), (89, 1)]) (.cons p2 (.cons p89 .nil)) (by decide +kernel)
private theorem p269 : Nat.Prime 269 :=
  certified_prime (a:=2) (f:=[(2, 2), (67, 1)]) (.cons p2 (.cons p67 .nil)) (by decide +kernel)
private theorem p66713 : Nat.Prime 66713 :=
  certified_prime (a:=3) (f:=[(2, 3), (31, 1), (269, 1)]) (.cons p2 (.cons p31 (.cons p269 .nil))) (by decide +kernel)
private theorem p71649763 : Nat.Prime 71649763 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (179, 1), (66713, 1)]) (.cons p2 (.cons p3 (.cons p179 (.cons p66713 .nil)))) (by decide +kernel)
private theorem p8884570613 : Nat.Prime 8884570613 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (31, 1), (71649763, 1)]) (.cons p2 (.cons p31 (.cons p71649763 .nil))) (by decide +kernel)
private theorem row23563 : Covered 23563 23564 :=
  one (certified_pair (j:=23563) (d:=51) p8884570511 p8884570613 (by decide +kernel))
private theorem p127 : Nat.Prime 127 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p109 : Nat.Prime 109 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 3)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p557 : Nat.Prime 557 :=
  certified_prime (a:=2) (f:=[(2, 2), (139, 1)]) (.cons p2 (.cons p139 .nil)) (by decide +kernel)
private theorem p3343 : Nat.Prime 3343 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (557, 1)]) (.cons p2 (.cons p3 (.cons p557 .nil))) (by decide +kernel)
private theorem p80233 : Nat.Prime 80233 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (3343, 1)]) (.cons p2 (.cons p3 (.cons p3343 .nil))) (by decide +kernel)
private theorem p34981589 : Nat.Prime 34981589 :=
  certified_prime (a:=2) (f:=[(2, 2), (109, 1), (80233, 1)]) (.cons p2 (.cons p109 (.cons p80233 .nil))) (by decide +kernel)
private theorem p8885323607 : Nat.Prime 8885323607 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (127, 1), (34981589, 1)]) (.cons p2 (.cons p127 (.cons p34981589 .nil))) (by decide +kernel)
private theorem p277 : Nat.Prime 277 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p8513 : Nat.Prime 8513 :=
  certified_prime (a:=5) (f:=[(2, 6), (7, 1), (19, 1)]) (.cons p2 (.cons p7 (.cons p19 .nil))) (by decide +kernel)
private theorem p8019247 : Nat.Prime 8019247 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (157, 1), (8513, 1)]) (.cons p2 (.cons p3 (.cons p157 (.cons p8513 .nil)))) (by decide +kernel)
private theorem p8885325677 : Nat.Prime 8885325677 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (277, 1), (8019247, 1)]) (.cons p2 (.cons p277 (.cons p8019247 .nil))) (by decide +kernel)
private theorem row23564 : Covered 23564 23565 :=
  one (certified_pair (j:=23564) (d:=1035) p8885323607 p8885325677 (by decide +kernel))
private theorem p163 : Nat.Prime 163 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 4)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p43 : Nat.Prime 43 := by norm_num
private theorem p173 : Nat.Prime 173 :=
  certified_prime (a:=2) (f:=[(2, 2), (43, 1)]) (.cons p2 (.cons p43 .nil)) (by decide +kernel)
private theorem p908597 : Nat.Prime 908597 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (101, 1), (173, 1)]) (.cons p2 (.cons p13 (.cons p101 (.cons p173 .nil)))) (by decide +kernel)
private theorem p8886078661 : Nat.Prime 8886078661 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (163, 1), (908597, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p163 (.cons p908597 .nil))))) (by decide +kernel)
private theorem p593 : Nat.Prime 593 :=
  certified_prime (a:=3) (f:=[(2, 4), (37, 1)]) (.cons p2 (.cons p37 .nil)) (by decide +kernel)
private theorem p47441 : Nat.Prime 47441 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (593, 1)]) (.cons p2 (.cons p5 (.cons p593 .nil))) (by decide +kernel)
private theorem p493671047 : Nat.Prime 493671047 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 2), (43, 1), (47441, 1)]) (.cons p2 (.cons p11 (.cons p43 (.cons p47441 .nil)))) (by decide +kernel)
private theorem p8886078847 : Nat.Prime 8886078847 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (3, 2), (493671047, 1)]) (.cons p2 (.cons p3 (.cons p493671047 .nil))) (by decide +kernel)
private theorem row23565 : Covered 23565 23566 :=
  one (certified_pair (j:=23565) (d:=93) p8886078661 p8886078847 (by decide +kernel))
private theorem p293 : Nat.Prime 293 :=
  certified_prime (a:=2) (f:=[(2, 2), (73, 1)]) (.cons p2 (.cons p73 .nil)) (by decide +kernel)
private theorem p54499 : Nat.Prime 54499 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (31, 1), (293, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p293 .nil)))) (by decide +kernel)
private theorem p1198979 : Nat.Prime 1198979 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (54499, 1)]) (.cons p2 (.cons p11 (.cons p54499 .nil))) (by decide +kernel)
private theorem p8886832349 : Nat.Prime 8886832349 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (17, 1), (109, 1), (1198979, 1)]) (.cons p2 (.cons p17 (.cons p109 (.cons p1198979 .nil)))) (by decide +kernel)
private theorem p271 : Nat.Prime 271 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p1627 : Nat.Prime 1627 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (271, 1)]) (.cons p2 (.cons p3 (.cons p271 .nil))) (by decide +kernel)
private theorem p337 : Nat.Prime 337 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p1013 : Nat.Prime 1013 :=
  certified_prime (a:=3) (f:=[(2, 2), (11, 1), (23, 1)]) (.cons p2 (.cons p11 (.cons p23 .nil))) (by decide +kernel)
private theorem p2731049 : Nat.Prime 2731049 :=
  certified_prime (a:=3) (f:=[(2, 3), (337, 1), (1013, 1)]) (.cons p2 (.cons p337 (.cons p1013 .nil))) (by decide +kernel)
private theorem p8886833447 : Nat.Prime 8886833447 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (1627, 1), (2731049, 1)]) (.cons p2 (.cons p1627 (.cons p2731049 .nil))) (by decide +kernel)
private theorem row23566 : Covered 23566 23567 :=
  one (certified_pair (j:=23566) (d:=549) p8886832349 p8886833447 (by decide +kernel))
private theorem p419 : Nat.Prime 419 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (19, 1)]) (.cons p2 (.cons p11 (.cons p19 .nil))) (by decide +kernel)
private theorem p607 : Nat.Prime 607 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p101 .nil))) (by decide +kernel)
private theorem p50989 : Nat.Prime 50989 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (607, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p607 .nil)))) (by decide +kernel)
private theorem p8887586657 : Nat.Prime 8887586657 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (13, 1), (419, 1), (50989, 1)]) (.cons p2 (.cons p13 (.cons p419 (.cons p50989 .nil)))) (by decide +kernel)
private theorem p299447 : Nat.Prime 299447 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (73, 1), (293, 1)]) (.cons p2 (.cons p7 (.cons p73 (.cons p293 .nil)))) (by decide +kernel)
private theorem p16769033 : Nat.Prime 16769033 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (299447, 1)]) (.cons p2 (.cons p7 (.cons p299447 .nil))) (by decide +kernel)
private theorem p8887587491 : Nat.Prime 8887587491 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (53, 1), (16769033, 1)]) (.cons p2 (.cons p5 (.cons p53 (.cons p16769033 .nil)))) (by decide +kernel)
private theorem row23567 : Covered 23567 23568 :=
  one (certified_pair (j:=23567) (d:=417) p8887586657 p8887587491 (by decide +kernel))
private theorem p631 : Nat.Prime 631 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p13883 : Nat.Prime 13883 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (631, 1)]) (.cons p2 (.cons p11 (.cons p631 .nil))) (by decide +kernel)
private theorem p83299 : Nat.Prime 83299 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13883, 1)]) (.cons p2 (.cons p3 (.cons p13883 .nil))) (by decide +kernel)
private theorem p1999177 : Nat.Prime 1999177 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (83299, 1)]) (.cons p2 (.cons p3 (.cons p83299 .nil))) (by decide +kernel)
private theorem p8888340943 : Nat.Prime 8888340943 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (13, 1), (19, 1), (1999177, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 (.cons p1999177 .nil))))) (by decide +kernel)
private theorem p191 : Nat.Prime 191 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 1), (19, 1)]) (.cons p2 (.cons p5 (.cons p19 .nil))) (by decide +kernel)
private theorem p4729 : Nat.Prime 4729 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 1), (197, 1)]) (.cons p2 (.cons p3 (.cons p197 .nil))) (by decide +kernel)
private theorem p18917 : Nat.Prime 18917 :=
  certified_prime (a:=2) (f:=[(2, 2), (4729, 1)]) (.cons p2 (.cons p4729 .nil)) (by decide +kernel)
private theorem p8888341621 : Nat.Prime 8888341621 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (41, 1), (191, 1), (18917, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 (.cons p191 (.cons p18917 .nil)))))) (by decide +kernel)
private theorem row23568 : Covered 23568 23569 :=
  one (certified_pair (j:=23568) (d:=339) p8888340943 p8888341621 (by decide +kernel))
private theorem p13721 : Nat.Prime 13721 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (7, 3)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p241 : Nat.Prime 241 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p26993 : Nat.Prime 26993 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (241, 1)]) (.cons p2 (.cons p7 (.cons p241 .nil))) (by decide +kernel)
private theorem p53987 : Nat.Prime 53987 :=
  certified_prime (a:=2) (f:=[(2, 1), (26993, 1)]) (.cons p2 (.cons p26993 .nil)) (by decide +kernel)
private theorem p323923 : Nat.Prime 323923 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (53987, 1)]) (.cons p2 (.cons p3 (.cons p53987 .nil))) (by decide +kernel)
private theorem p8889094967 : Nat.Prime 8889094967 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (13721, 1), (323923, 1)]) (.cons p2 (.cons p13721 (.cons p323923 .nil))) (by decide +kernel)
private theorem p18199 : Nat.Prime 18199 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 3), (337, 1)]) (.cons p2 (.cons p3 (.cons p337 .nil))) (by decide +kernel)
private theorem p72797 : Nat.Prime 72797 :=
  certified_prime (a:=2) (f:=[(2, 2), (18199, 1)]) (.cons p2 (.cons p18199 .nil)) (by decide +kernel)
private theorem p8889096077 : Nat.Prime 8889096077 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 3), (89, 1), (72797, 1)]) (.cons p2 (.cons p7 (.cons p89 (.cons p72797 .nil)))) (by decide +kernel)
private theorem row23569 : Covered 23569 23570 :=
  one (certified_pair (j:=23569) (d:=555) p8889094967 p8889096077 (by decide +kernel))
private theorem p48781 : Nat.Prime 48781 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (5, 1), (271, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p271 .nil)))) (by decide +kernel)
private theorem p52293233 : Nat.Prime 52293233 :=
  certified_prime (a:=3) (f:=[(2, 4), (67, 1), (48781, 1)]) (.cons p2 (.cons p67 (.cons p48781 .nil))) (by decide +kernel)
private theorem p8889849611 : Nat.Prime 8889849611 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (17, 1), (52293233, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p52293233 .nil)))) (by decide +kernel)
private theorem p971 : Nat.Prime 971 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (97, 1)]) (.cons p2 (.cons p5 (.cons p97 .nil))) (by decide +kernel)
private theorem p19421 : Nat.Prime 19421 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (971, 1)]) (.cons p2 (.cons p5 (.cons p971 .nil))) (by decide +kernel)
private theorem p2369363 : Nat.Prime 2369363 :=
  certified_prime (a:=2) (f:=[(2, 1), (61, 1), (19421, 1)]) (.cons p2 (.cons p61 (.cons p19421 .nil))) (by decide +kernel)
private theorem p8889849977 : Nat.Prime 8889849977 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (7, 1), (67, 1), (2369363, 1)]) (.cons p2 (.cons p7 (.cons p67 (.cons p2369363 .nil)))) (by decide +kernel)
private theorem row23570 : Covered 23570 23571 :=
  one (certified_pair (j:=23570) (d:=183) p8889849611 p8889849977 (by decide +kernel))
private theorem p599 : Nat.Prime 599 :=
  certified_prime (a:=7) (f:=[(2, 1), (13, 1), (23, 1)]) (.cons p2 (.cons p13 (.cons p23 .nil))) (by decide +kernel)
private theorem p4793 : Nat.Prime 4793 :=
  certified_prime (a:=3) (f:=[(2, 3), (599, 1)]) (.cons p2 (.cons p599 .nil)) (by decide +kernel)
private theorem p9587 : Nat.Prime 9587 :=
  certified_prime (a:=2) (f:=[(2, 1), (4793, 1)]) (.cons p2 (.cons p4793 .nil)) (by decide +kernel)
private theorem p2646013 : Nat.Prime 2646013 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (23, 1), (9587, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p9587 .nil)))) (by decide +kernel)
private theorem p740883641 : Nat.Prime 740883641 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (7, 1), (2646013, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p2646013 .nil)))) (by decide +kernel)
private theorem p1481767283 : Nat.Prime 1481767283 :=
  certified_prime (a:=2) (f:=[(2, 1), (740883641, 1)]) (.cons p2 (.cons p740883641 .nil)) (by decide +kernel)
private theorem p8890603699 : Nat.Prime 8890603699 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (1481767283, 1)]) (.cons p2 (.cons p3 (.cons p1481767283 .nil))) (by decide +kernel)
private theorem p2377 : Nat.Prime 2377 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p556219 : Nat.Prime 556219 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (13, 1), (2377, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p2377 .nil)))) (by decide +kernel)
private theorem p8890604497 : Nat.Prime 8890604497 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 4), (3, 3), (37, 1), (556219, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p556219 .nil)))) (by decide +kernel)
private theorem row23571 : Covered 23571 23572 :=
  one (certified_pair (j:=23571) (d:=399) p8890603699 p8890604497 (by decide +kernel))
private theorem p263 : Nat.Prime 263 :=
  certified_prime (a:=5) (f:=[(2, 1), (131, 1)]) (.cons p2 (.cons p131 .nil)) (by decide +kernel)
private theorem p3643 : Nat.Prime 3643 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (607, 1)]) (.cons p2 (.cons p3 (.cons p607 .nil))) (by decide +kernel)
private theorem p145721 : Nat.Prime 145721 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (3643, 1)]) (.cons p2 (.cons p5 (.cons p3643 .nil))) (by decide +kernel)
private theorem p291443 : Nat.Prime 291443 :=
  certified_prime (a:=2) (f:=[(2, 1), (145721, 1)]) (.cons p2 (.cons p145721 .nil)) (by decide +kernel)
private theorem p582887 : Nat.Prime 582887 :=
  certified_prime (a:=5) (f:=[(2, 1), (291443, 1)]) (.cons p2 (.cons p291443 .nil)) (by decide +kernel)
private theorem p8891358299 : Nat.Prime 8891358299 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (29, 1), (263, 1), (582887, 1)]) (.cons p2 (.cons p29 (.cons p263 (.cons p582887 .nil)))) (by decide +kernel)
private theorem p181 : Nat.Prime 181 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p153511 : Nat.Prime 153511 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (17, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p17 (.cons p43 .nil)))))) (by decide +kernel)
private theorem p6140441 : Nat.Prime 6140441 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (153511, 1)]) (.cons p2 (.cons p5 (.cons p153511 .nil))) (by decide +kernel)
private theorem p8891358569 : Nat.Prime 8891358569 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (181, 1), (6140441, 1)]) (.cons p2 (.cons p181 (.cons p6140441 .nil))) (by decide +kernel)
private theorem row23572 : Covered 23572 23573 :=
  one (certified_pair (j:=23572) (d:=135) p8891358299 p8891358569 (by decide +kernel))
private theorem p449 : Nat.Prime 449 :=
  certified_prime (a:=3) (f:=[(2, 6), (7, 1)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p14369 : Nat.Prime 14369 :=
  certified_prime (a:=3) (f:=[(2, 5), (449, 1)]) (.cons p2 (.cons p449 .nil)) (by decide +kernel)
private theorem p23277781 : Nat.Prime 23277781 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 4), (5, 1), (14369, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p14369 .nil)))) (by decide +kernel)
private theorem p8892112343 : Nat.Prime 8892112343 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (191, 1), (23277781, 1)]) (.cons p2 (.cons p191 (.cons p23277781 .nil))) (by decide +kernel)
private theorem p3929 : Nat.Prime 3929 :=
  certified_prime (a:=3) (f:=[(2, 3), (491, 1)]) (.cons p2 (.cons p491 .nil)) (by decide +kernel)
private theorem p19330681 : Nat.Prime 19330681 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (41, 1), (3929, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 (.cons p3929 .nil))))) (by decide +kernel)
private theorem p8892113261 : Nat.Prime 8892113261 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (23, 1), (19330681, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p19330681 .nil)))) (by decide +kernel)
private theorem row23573 : Covered 23573 23574 :=
  one (certified_pair (j:=23573) (d:=459) p8892112343 p8892113261 (by decide +kernel))
private theorem p1571 : Nat.Prime 1571 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (157, 1)]) (.cons p2 (.cons p5 (.cons p157 .nil))) (by decide +kernel)
private theorem p12351203 : Nat.Prime 12351203 :=
  certified_prime (a:=2) (f:=[(2, 1), (1571, 1), (3931, 1)]) (.cons p2 (.cons p1571 (.cons p3931 .nil))) (by decide +kernel)
private theorem p24702407 : Nat.Prime 24702407 :=
  certified_prime (a:=5) (f:=[(2, 1), (12351203, 1)]) (.cons p2 (.cons p12351203 .nil)) (by decide +kernel)
private theorem p1482144421 : Nat.Prime 1482144421 :=
  certified_prime (a:=11) (f:=[(2, 2), (3, 1), (5, 1), (24702407, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p24702407 .nil)))) (by decide +kernel)
private theorem p8892866527 : Nat.Prime 8892866527 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (1482144421, 1)]) (.cons p2 (.cons p3 (.cons p1482144421 .nil))) (by decide +kernel)
private theorem p1489 : Nat.Prime 1489 :=
  certified_prime (a:=14) (f:=[(2, 4), (3, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p8581 : Nat.Prime 8581 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p13 .nil))))) (by decide +kernel)
private theorem p741072323 : Nat.Prime 741072323 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (1489, 1), (8581, 1)]) (.cons p2 (.cons p29 (.cons p1489 (.cons p8581 .nil)))) (by decide +kernel)
private theorem p8892867877 : Nat.Prime 8892867877 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (741072323, 1)]) (.cons p2 (.cons p3 (.cons p741072323 .nil))) (by decide +kernel)
private theorem row23574 : Covered 23574 23575 :=
  one (certified_pair (j:=23574) (d:=675) p8892866527 p8892867877 (by decide +kernel))
private theorem p2633 : Nat.Prime 2633 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (47, 1)]) (.cons p2 (.cons p7 (.cons p47 .nil))) (by decide +kernel)
private theorem p443 : Nat.Prime 443 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (17, 1)]) (.cons p2 (.cons p13 (.cons p17 .nil))) (by decide +kernel)
private theorem p887 : Nat.Prime 887 :=
  certified_prime (a:=5) (f:=[(2, 1), (443, 1)]) (.cons p2 (.cons p443 .nil)) (by decide +kernel)
private theorem p60317 : Nat.Prime 60317 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (887, 1)]) (.cons p2 (.cons p17 (.cons p887 .nil))) (by decide +kernel)
private theorem p4446810509 : Nat.Prime 4446810509 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (7, 1), (2633, 1), (60317, 1)]) (.cons p2 (.cons p7 (.cons p2633 (.cons p60317 .nil)))) (by decide +kernel)
private theorem p8893621019 : Nat.Prime 8893621019 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (4446810509, 1)]) (.cons p2 (.cons p4446810509 .nil)) (by decide +kernel)
private theorem p193 : Nat.Prime 193 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p31649 : Nat.Prime 31649 :=
  certified_prime (a:=3) (f:=[(2, 5), (23, 1), (43, 1)]) (.cons p2 (.cons p23 (.cons p43 .nil))) (by decide +kernel)
private theorem p158814683 : Nat.Prime 158814683 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (193, 1), (31649, 1)]) (.cons p2 (.cons p13 (.cons p193 (.cons p31649 .nil)))) (by decide +kernel)
private theorem p8893622249 : Nat.Prime 8893622249 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (7, 1), (158814683, 1)]) (.cons p2 (.cons p7 (.cons p158814683 .nil))) (by decide +kernel)
private theorem row23575 : Covered 23575 23576 :=
  one (certified_pair (j:=23575) (d:=615) p8893621019 p8893622249 (by decide +kernel))
private theorem p383 : Nat.Prime 383 :=
  certified_prime (a:=5) (f:=[(2, 1), (191, 1)]) (.cons p2 (.cons p191 .nil)) (by decide +kernel)
private theorem p397 : Nat.Prime 397 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p457 : Nat.Prime 457 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p19 .nil))) (by decide +kernel)
private theorem p8894375297 : Nat.Prime 8894375297 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 7), (383, 1), (397, 1), (457, 1)]) (.cons p2 (.cons p383 (.cons p397 (.cons p457 .nil)))) (by decide +kernel)
private theorem p6034177 : Nat.Prime 6034177 :=
  certified_prime (a:=5) (f:=[(2, 8), (3, 5), (97, 1)]) (.cons p2 (.cons p3 (.cons p97 .nil))) (by decide +kernel)
private theorem p8894376899 : Nat.Prime 8894376899 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (11, 1), (67, 1), (6034177, 1)]) (.cons p2 (.cons p11 (.cons p67 (.cons p6034177 .nil)))) (by decide +kernel)
private theorem row23576 : Covered 23576 23577 :=
  one (certified_pair (j:=23576) (d:=801) p8894375297 p8894376899 (by decide +kernel))
private theorem p239 : Nat.Prime 239 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p7 (.cons p17 .nil))) (by decide +kernel)
private theorem p479 : Nat.Prime 479 :=
  certified_prime (a:=13) (f:=[(2, 1), (239, 1)]) (.cons p2 (.cons p239 .nil)) (by decide +kernel)
private theorem p9103 : Nat.Prime 9103 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (37, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p41 .nil)))) (by decide +kernel)
private theorem p309503 : Nat.Prime 309503 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (9103, 1)]) (.cons p2 (.cons p17 (.cons p9103 .nil))) (by decide +kernel)
private theorem p619007 : Nat.Prime 619007 :=
  certified_prime (a:=5) (f:=[(2, 1), (309503, 1)]) (.cons p2 (.cons p309503 .nil)) (by decide +kernel)
private theorem p8895130591 : Nat.Prime 8895130591 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (479, 1), (619007, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p479 (.cons p619007 .nil))))) (by decide +kernel)
private theorem p1429 : Nat.Prime 1429 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p8895130597 : Nat.Prime 8895130597 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 2), (11, 2), (1429, 2)]) (.cons p2 (.cons p3 (.cons p11 (.cons p1429 .nil)))) (by decide +kernel)
private theorem row23577 : Covered 23577 23578 :=
  one (certified_pair (j:=23577) (d:=3) p8895130591 p8895130597 (by decide +kernel))
private theorem p653 : Nat.Prime 653 :=
  certified_prime (a:=2) (f:=[(2, 2), (163, 1)]) (.cons p2 (.cons p163 .nil)) (by decide +kernel)
private theorem p577 : Nat.Prime 577 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 2)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p2309 : Nat.Prime 2309 :=
  certified_prime (a:=2) (f:=[(2, 2), (577, 1)]) (.cons p2 (.cons p577 .nil)) (by decide +kernel)
private theorem p15077771 : Nat.Prime 15077771 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (653, 1), (2309, 1)]) (.cons p2 (.cons p5 (.cons p653 (.cons p2309 .nil)))) (by decide +kernel)
private theorem p8895884891 : Nat.Prime 8895884891 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (59, 1), (15077771, 1)]) (.cons p2 (.cons p5 (.cons p59 (.cons p15077771 .nil)))) (by decide +kernel)
private theorem p5779 : Nat.Prime 5779 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (107, 1)]) (.cons p2 (.cons p3 (.cons p107 .nil))) (by decide +kernel)
private theorem p543227 : Nat.Prime 543227 :=
  certified_prime (a:=2) (f:=[(2, 1), (47, 1), (5779, 1)]) (.cons p2 (.cons p47 (.cons p5779 .nil))) (by decide +kernel)
private theorem p8895885353 : Nat.Prime 8895885353 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (23, 1), (89, 1), (543227, 1)]) (.cons p2 (.cons p23 (.cons p89 (.cons p543227 .nil)))) (by decide +kernel)
private theorem row23578 : Covered 23578 23579 :=
  one (certified_pair (j:=23578) (d:=231) p8895884891 p8895885353 (by decide +kernel))
private theorem p267713 : Nat.Prime 267713 :=
  certified_prime (a:=3) (f:=[(2, 6), (47, 1), (89, 1)]) (.cons p2 (.cons p47 (.cons p89 .nil))) (by decide +kernel)
private theorem p16598207 : Nat.Prime 16598207 :=
  certified_prime (a:=5) (f:=[(2, 1), (31, 1), (267713, 1)]) (.cons p2 (.cons p31 (.cons p267713 .nil))) (by decide +kernel)
private theorem p8896638953 : Nat.Prime 8896638953 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (67, 1), (16598207, 1)]) (.cons p2 (.cons p67 (.cons p16598207 .nil))) (by decide +kernel)
private theorem p44501 : Nat.Prime 44501 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 3), (89, 1)]) (.cons p2 (.cons p5 (.cons p89 .nil))) (by decide +kernel)
private theorem p18156409 : Nat.Prime 18156409 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (17, 1), (44501, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p44501 .nil)))) (by decide +kernel)
private theorem p8896640411 : Nat.Prime 8896640411 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (7, 2), (18156409, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p18156409 .nil)))) (by decide +kernel)
private theorem row23579 : Covered 23579 23580 :=
  one (certified_pair (j:=23579) (d:=729) p8896638953 p8896640411 (by decide +kernel))
private theorem p523 : Nat.Prime 523 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p8897394199 : Nat.Prime 8897394199 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (23, 1), (523, 1), (1601, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p23 (.cons p523 (.cons p1601 .nil))))))) (by decide +kernel)
private theorem p2467 : Nat.Prime 2467 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (137, 1)]) (.cons p2 (.cons p3 (.cons p137 .nil))) (by decide +kernel)
private theorem p291107 : Nat.Prime 291107 :=
  certified_prime (a:=2) (f:=[(2, 1), (59, 1), (2467, 1)]) (.cons p2 (.cons p59 (.cons p2467 .nil))) (by decide +kernel)
private theorem p8897394349 : Nat.Prime 8897394349 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 2), (3, 3), (283, 1), (291107, 1)]) (.cons p2 (.cons p3 (.cons p283 (.cons p291107 .nil)))) (by decide +kernel)
private theorem row23580 : Covered 23580 23581 :=
  one (certified_pair (j:=23580) (d:=75) p8897394199 p8897394349 (by decide +kernel))
private theorem p56911 : Nat.Prime 56911 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (271, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p271 .nil))))) (by decide +kernel)
private theorem p8898148673 : Nat.Prime 8898148673 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 6), (7, 1), (349, 1), (56911, 1)]) (.cons p2 (.cons p7 (.cons p349 (.cons p56911 .nil)))) (by decide +kernel)
private theorem p223 : Nat.Prime 223 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p37 .nil))) (by decide +kernel)
private theorem p911 : Nat.Prime 911 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p1823 : Nat.Prime 1823 :=
  certified_prime (a:=5) (f:=[(2, 1), (911, 1)]) (.cons p2 (.cons p911 .nil)) (by decide +kernel)
private theorem p262513 : Nat.Prime 262513 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (1823, 1)]) (.cons p2 (.cons p3 (.cons p1823 .nil))) (by decide +kernel)
private theorem p1050053 : Nat.Prime 1050053 :=
  certified_prime (a:=2) (f:=[(2, 2), (262513, 1)]) (.cons p2 (.cons p262513 .nil)) (by decide +kernel)
private theorem p8898149123 : Nat.Prime 8898149123 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (19, 1), (223, 1), (1050053, 1)]) (.cons p2 (.cons p19 (.cons p223 (.cons p1050053 .nil)))) (by decide +kernel)
private theorem row23581 : Covered 23581 23582 :=
  one (certified_pair (j:=23581) (d:=225) p8898148673 p8898149123 (by decide +kernel))
private theorem p1223 : Nat.Prime 1223 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (47, 1)]) (.cons p2 (.cons p13 (.cons p47 .nil))) (by decide +kernel)
private theorem p2447 : Nat.Prime 2447 :=
  certified_prime (a:=5) (f:=[(2, 1), (1223, 1)]) (.cons p2 (.cons p1223 .nil)) (by decide +kernel)
private theorem p195761 : Nat.Prime 195761 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (2447, 1)]) (.cons p2 (.cons p5 (.cons p2447 .nil))) (by decide +kernel)
private theorem p8898903539 : Nat.Prime 8898903539 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (17, 1), (191, 1), (195761, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p191 (.cons p195761 .nil))))) (by decide +kernel)
private theorem p2917 : Nat.Prime 2917 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 6)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p331 : Nat.Prime 331 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p15889 : Nat.Prime 15889 :=
  certified_prime (a:=21) (f:=[(2, 4), (3, 1), (331, 1)]) (.cons p2 (.cons p3 (.cons p331 .nil))) (by decide +kernel)
private theorem p190669 : Nat.Prime 190669 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (15889, 1)]) (.cons p2 (.cons p3 (.cons p15889 .nil))) (by decide +kernel)
private theorem p8898903569 : Nat.Prime 8898903569 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (2917, 1), (190669, 1)]) (.cons p2 (.cons p2917 (.cons p190669 .nil))) (by decide +kernel)
private theorem row23582 : Covered 23582 23583 :=
  one (certified_pair (j:=23582) (d:=15) p8898903539 p8898903569 (by decide +kernel))
private theorem p727 : Nat.Prime 727 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (11, 2)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p1447 : Nat.Prime 1447 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (241, 1)]) (.cons p2 (.cons p3 (.cons p241 .nil))) (by decide +kernel)
private theorem p31559071 : Nat.Prime 31559071 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (727, 1), (1447, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p727 (.cons p1447 .nil))))) (by decide +kernel)
private theorem p8899658023 : Nat.Prime 8899658023 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (47, 1), (31559071, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p31559071 .nil)))) (by decide +kernel)
private theorem p1109 : Nat.Prime 1109 :=
  certified_prime (a:=2) (f:=[(2, 2), (277, 1)]) (.cons p2 (.cons p277 .nil)) (by decide +kernel)
private theorem p8899658461 : Nat.Prime 8899658461 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 2), (3, 3), (5, 1), (7, 1), (11, 1), (193, 1), (1109, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p193 (.cons p1109 .nil))))))) (by decide +kernel)
private theorem row23583 : Covered 23583 23584 :=
  one (certified_pair (j:=23583) (d:=219) p8899658023 p8899658461 (by decide +kernel))
private theorem p401 : Nat.Prime 401 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 2)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p6612491 : Nat.Prime 6612491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (17, 1), (97, 1), (401, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p97 (.cons p401 .nil))))) (by decide +kernel)
private theorem p8900412887 : Nat.Prime 8900412887 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (673, 1), (6612491, 1)]) (.cons p2 (.cons p673 (.cons p6612491 .nil))) (by decide +kernel)
private theorem p6947 : Nat.Prime 6947 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (151, 1)]) (.cons p2 (.cons p23 (.cons p151 .nil))) (by decide +kernel)
private theorem p8900413037 : Nat.Prime 8900413037 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (17, 1), (83, 1), (227, 1), (6947, 1)]) (.cons p2 (.cons p17 (.cons p83 (.cons p227 (.cons p6947 .nil))))) (by decide +kernel)
private theorem row23584 : Covered 23584 23585 :=
  one (certified_pair (j:=23584) (d:=75) p8900412887 p8900413037 (by decide +kernel))
private theorem p1153 : Nat.Prime 1153 :=
  certified_prime (a:=5) (f:=[(2, 7), (3, 2)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p8901166919 : Nat.Prime 8901166919 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (7, 1), (17, 1), (163, 1), (199, 1), (1153, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p163 (.cons p199 (.cons p1153 .nil)))))) (by decide +kernel)
private theorem p937 : Nat.Prime 937 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p1527311 : Nat.Prime 1527311 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (163, 1), (937, 1)]) (.cons p2 (.cons p5 (.cons p163 (.cons p937 .nil)))) (by decide +kernel)
private theorem p8901168509 : Nat.Prime 8901168509 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (31, 1), (47, 1), (1527311, 1)]) (.cons p2 (.cons p31 (.cons p47 (.cons p1527311 .nil)))) (by decide +kernel)
private theorem row23585 : Covered 23585 23586 :=
  one (certified_pair (j:=23585) (d:=795) p8901166919 p8901168509 (by decide +kernel))
private theorem p72671 : Nat.Prime 72671 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (13, 2), (43, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p43 .nil)))) (by decide +kernel)
private theorem p581369 : Nat.Prime 581369 :=
  certified_prime (a:=3) (f:=[(2, 3), (72671, 1)]) (.cons p2 (.cons p72671 .nil)) (by decide +kernel)
private theorem p8901922129 : Nat.Prime 8901922129 :=
  certified_prime_with_fuel (fuel:=34) (a:=17) (f:=[(2, 4), (3, 1), (11, 1), (29, 1), (581369, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p29 (.cons p581369 .nil))))) (by decide +kernel)
private theorem p367 : Nat.Prime 367 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p61 .nil))) (by decide +kernel)
private theorem p2203 : Nat.Prime 2203 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (367, 1)]) (.cons p2 (.cons p3 (.cons p367 .nil))) (by decide +kernel)
private theorem p180647 : Nat.Prime 180647 :=
  certified_prime (a:=5) (f:=[(2, 1), (41, 1), (2203, 1)]) (.cons p2 (.cons p41 (.cons p2203 .nil))) (by decide +kernel)
private theorem p8901922867 : Nat.Prime 8901922867 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (43, 1), (191, 1), (180647, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p191 (.cons p180647 .nil))))) (by decide +kernel)
private theorem row23586 : Covered 23586 23587 :=
  one (certified_pair (j:=23586) (d:=369) p8901922129 p8901922867 (by decide +kernel))
private theorem p22303 : Nat.Prime 22303 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (7, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p59 .nil)))) (by decide +kernel)
private theorem p267637 : Nat.Prime 267637 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (22303, 1)]) (.cons p2 (.cons p3 (.cons p22303 .nil))) (by decide +kernel)
private theorem p317952757 : Nat.Prime 317952757 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (11, 1), (267637, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p267637 .nil)))) (by decide +kernel)
private theorem p8902677197 : Nat.Prime 8902677197 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (317952757, 1)]) (.cons p2 (.cons p7 (.cons p317952757 .nil))) (by decide +kernel)
private theorem p1089679 : Nat.Prime 1089679 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (193, 1), (941, 1)]) (.cons p2 (.cons p3 (.cons p193 (.cons p941 .nil)))) (by decide +kernel)
private theorem p8902677431 : Nat.Prime 8902677431 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (19, 1), (43, 1), (1089679, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p43 (.cons p1089679 .nil))))) (by decide +kernel)
private theorem row23587 : Covered 23587 23588 :=
  one (certified_pair (j:=23587) (d:=117) p8902677197 p8902677431 (by decide +kernel))
private theorem p6701 : Nat.Prime 6701 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (67, 1)]) (.cons p2 (.cons p5 (.cons p67 .nil))) (by decide +kernel)
private theorem p41521 : Nat.Prime 41521 :=
  certified_prime (a:=22) (f:=[(2, 4), (3, 1), (5, 1), (173, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p173 .nil)))) (by decide +kernel)
private theorem p8903431073 : Nat.Prime 8903431073 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (6701, 1), (41521, 1)]) (.cons p2 (.cons p6701 (.cons p41521 .nil))) (by decide +kernel)
private theorem p1049 : Nat.Prime 1049 :=
  certified_prime (a:=3) (f:=[(2, 3), (131, 1)]) (.cons p2 (.cons p131 .nil)) (by decide +kernel)
private theorem p2099 : Nat.Prime 2099 :=
  certified_prime (a:=2) (f:=[(2, 1), (1049, 1)]) (.cons p2 (.cons p1049 .nil)) (by decide +kernel)
private theorem p8903433251 : Nat.Prime 8903433251 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 3), (19, 2), (47, 1), (2099, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p47 (.cons p2099 .nil))))) (by decide +kernel)
private theorem row23588 : Covered 23588 23589 :=
  one (certified_pair (j:=23588) (d:=1089) p8903431073 p8903433251 (by decide +kernel))
private theorem p643 : Nat.Prime 643 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p107 .nil))) (by decide +kernel)
private theorem p2137 : Nat.Prime 2137 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p89 .nil))) (by decide +kernel)
private theorem p115399 : Nat.Prime 115399 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (2137, 1)]) (.cons p2 (.cons p3 (.cons p2137 .nil))) (by decide +kernel)
private theorem p296806229 : Nat.Prime 296806229 :=
  certified_prime (a:=2) (f:=[(2, 2), (643, 1), (115399, 1)]) (.cons p2 (.cons p643 (.cons p115399 .nil))) (by decide +kernel)
private theorem p8904186871 : Nat.Prime 8904186871 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (296806229, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p296806229 .nil)))) (by decide +kernel)
private theorem p8939947 : Nat.Prime 8939947 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (29, 1), (191, 1), (269, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p191 (.cons p269 .nil))))) (by decide +kernel)
private theorem p8904187213 : Nat.Prime 8904187213 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 2), (3, 1), (83, 1), (8939947, 1)]) (.cons p2 (.cons p3 (.cons p83 (.cons p8939947 .nil)))) (by decide +kernel)
private theorem row23589 : Covered 23589 23590 :=
  one (certified_pair (j:=23589) (d:=171) p8904186871 p8904187213 (by decide +kernel))
private theorem p1231 : Nat.Prime 1231 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 .nil)))) (by decide +kernel)
private theorem p162493 : Nat.Prime 162493 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (11, 1), (1231, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p1231 .nil)))) (by decide +kernel)
private theorem p8904941387 : Nat.Prime 8904941387 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (11, 1), (47, 1), (53, 1), (162493, 1)]) (.cons p2 (.cons p11 (.cons p47 (.cons p53 (.cons p162493 .nil))))) (by decide +kernel)
private theorem p499 : Nat.Prime 499 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p83 .nil))) (by decide +kernel)
private theorem p1997 : Nat.Prime 1997 :=
  certified_prime (a:=2) (f:=[(2, 2), (499, 1)]) (.cons p2 (.cons p499 .nil)) (by decide +kernel)
private theorem p2719 : Nat.Prime 2719 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (151, 1)]) (.cons p2 (.cons p3 (.cons p151 .nil))) (by decide +kernel)
private theorem p8904942521 : Nat.Prime 8904942521 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 1), (41, 1), (1997, 1), (2719, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p1997 (.cons p2719 .nil))))) (by decide +kernel)
private theorem row23590 : Covered 23590 23591 :=
  one (certified_pair (j:=23590) (d:=567) p8904941387 p8904942521 (by decide +kernel))
private theorem p1009 : Nat.Prime 1009 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p23227 : Nat.Prime 23227 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 2), (79, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p79 .nil)))) (by decide +kernel)
private theorem p234360431 : Nat.Prime 234360431 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (1009, 1), (23227, 1)]) (.cons p2 (.cons p5 (.cons p1009 (.cons p23227 .nil)))) (by decide +kernel)
private theorem p8905696379 : Nat.Prime 8905696379 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (19, 1), (234360431, 1)]) (.cons p2 (.cons p19 (.cons p234360431 .nil))) (by decide +kernel)
private theorem p1201 : Nat.Prime 1201 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p7207 : Nat.Prime 7207 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1201, 1)]) (.cons p2 (.cons p3 (.cons p1201 .nil))) (by decide +kernel)
private theorem p245039 : Nat.Prime 245039 :=
  certified_prime (a:=7) (f:=[(2, 1), (17, 1), (7207, 1)]) (.cons p2 (.cons p17 (.cons p7207 .nil))) (by decide +kernel)
private theorem p8905697417 : Nat.Prime 8905697417 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (7, 1), (11, 1), (59, 1), (245039, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p59 (.cons p245039 .nil))))) (by decide +kernel)
private theorem row23591 : Covered 23591 23592 :=
  one (certified_pair (j:=23591) (d:=519) p8905696379 p8905697417 (by decide +kernel))
private theorem p2693 : Nat.Prime 2693 :=
  certified_prime (a:=2) (f:=[(2, 2), (673, 1)]) (.cons p2 (.cons p673 .nil)) (by decide +kernel)
private theorem p5011 : Nat.Prime 5011 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (167, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p167 .nil)))) (by decide +kernel)
private theorem p26989247 : Nat.Prime 26989247 :=
  certified_prime (a:=5) (f:=[(2, 1), (2693, 1), (5011, 1)]) (.cons p2 (.cons p2693 (.cons p5011 .nil))) (by decide +kernel)
private theorem p8906451511 : Nat.Prime 8906451511 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (26989247, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p26989247 .nil))))) (by decide +kernel)
private theorem p31151 : Nat.Prime 31151 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (7, 1), (89, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p89 .nil)))) (by decide +kernel)
private theorem p1183739 : Nat.Prime 1183739 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (31151, 1)]) (.cons p2 (.cons p19 (.cons p31151 .nil))) (by decide +kernel)
private theorem p8906452237 : Nat.Prime 8906452237 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 2), (11, 1), (19, 1), (1183739, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p19 (.cons p1183739 .nil))))) (by decide +kernel)
private theorem row23592 : Covered 23592 23593 :=
  one (certified_pair (j:=23592) (d:=363) p8906451511 p8906452237 (by decide +kernel))
private theorem p953 : Nat.Prime 953 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (17, 1)]) (.cons p2 (.cons p7 (.cons p17 .nil))) (by decide +kernel)
private theorem p796709 : Nat.Prime 796709 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (19, 1), (953, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p953 .nil)))) (by decide +kernel)
private theorem p8907206621 : Nat.Prime 8907206621 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 2), (5, 1), (13, 1), (43, 1), (796709, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p43 (.cons p796709 .nil))))) (by decide +kernel)
private theorem p251 : Nat.Prime 251 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 3)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p34258489 : Nat.Prime 34258489 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (11, 2), (47, 1), (251, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p47 (.cons p251 .nil))))) (by decide +kernel)
private theorem p4453603571 : Nat.Prime 4453603571 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (5, 1), (13, 1), (34258489, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p34258489 .nil)))) (by decide +kernel)
private theorem p8907207143 : Nat.Prime 8907207143 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (4453603571, 1)]) (.cons p2 (.cons p4453603571 .nil)) (by decide +kernel)
private theorem row23593 : Covered 23593 23594 :=
  one (certified_pair (j:=23593) (d:=261) p8907206621 p8907207143 (by decide +kernel))
private theorem p1151 : Nat.Prime 1151 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 2), (23, 1)]) (.cons p2 (.cons p5 (.cons p23 .nil))) (by decide +kernel)
private theorem p2198411 : Nat.Prime 2198411 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (191, 1), (1151, 1)]) (.cons p2 (.cons p5 (.cons p191 (.cons p1151 .nil)))) (by decide +kernel)
private theorem p8907961373 : Nat.Prime 8907961373 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (1013, 1), (2198411, 1)]) (.cons p2 (.cons p1013 (.cons p2198411 .nil))) (by decide +kernel)
private theorem p2677 : Nat.Prime 2677 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (223, 1)]) (.cons p2 (.cons p3 (.cons p223 .nil))) (by decide +kernel)
private theorem p10709 : Nat.Prime 10709 :=
  certified_prime (a:=2) (f:=[(2, 2), (2677, 1)]) (.cons p2 (.cons p2677 .nil)) (by decide +kernel)
private theorem p4262183 : Nat.Prime 4262183 :=
  certified_prime (a:=5) (f:=[(2, 1), (199, 1), (10709, 1)]) (.cons p2 (.cons p199 (.cons p10709 .nil))) (by decide +kernel)
private theorem p8907962471 : Nat.Prime 8907962471 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (5, 1), (11, 1), (19, 1), (4262183, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p19 (.cons p4262183 .nil))))) (by decide +kernel)
private theorem row23594 : Covered 23594 23595 :=
  one (certified_pair (j:=23594) (d:=549) p8907961373 p8907962471 (by decide +kernel))
private theorem p947 : Nat.Prime 947 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (43, 1)]) (.cons p2 (.cons p11 (.cons p43 .nil))) (by decide +kernel)
private theorem p1361 : Nat.Prime 1361 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p17 .nil))) (by decide +kernel)
private theorem p130657 : Nat.Prime 130657 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (1361, 1)]) (.cons p2 (.cons p3 (.cons p1361 .nil))) (by decide +kernel)
private theorem p8908716889 : Nat.Prime 8908716889 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 3), (3, 2), (947, 1), (130657, 1)]) (.cons p2 (.cons p3 (.cons p947 (.cons p130657 .nil)))) (by decide +kernel)
private theorem p3323 : Nat.Prime 3323 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (151, 1)]) (.cons p2 (.cons p11 (.cons p151 .nil))) (by decide +kernel)
private theorem p883 : Nat.Prime 883 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 2)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p19427 : Nat.Prime 19427 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (883, 1)]) (.cons p2 (.cons p11 (.cons p883 .nil))) (by decide +kernel)
private theorem p8908717099 : Nat.Prime 8908717099 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (23, 1), (3323, 1), (19427, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p3323 (.cons p19427 .nil))))) (by decide +kernel)
private theorem row23595 : Covered 23595 23596 :=
  one (certified_pair (j:=23595) (d:=105) p8908716889 p8908717099 (by decide +kernel))
private theorem p23761 : Nat.Prime 23761 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 3), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p1913 : Nat.Prime 1913 :=
  certified_prime (a:=3) (f:=[(2, 3), (239, 1)]) (.cons p2 (.cons p239 .nil)) (by decide +kernel)
private theorem p26783 : Nat.Prime 26783 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (1913, 1)]) (.cons p2 (.cons p7 (.cons p1913 .nil))) (by decide +kernel)
private theorem p8909472083 : Nat.Prime 8909472083 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (23761, 1), (26783, 1)]) (.cons p2 (.cons p7 (.cons p23761 (.cons p26783 .nil)))) (by decide +kernel)
private theorem p509 : Nat.Prime 509 :=
  certified_prime (a:=2) (f:=[(2, 2), (127, 1)]) (.cons p2 (.cons p127 .nil)) (by decide +kernel)
private theorem p7048633 : Nat.Prime 7048633 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (509, 1), (577, 1)]) (.cons p2 (.cons p3 (.cons p509 (.cons p577 .nil)))) (by decide +kernel)
private theorem p8909472113 : Nat.Prime 8909472113 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (79, 1), (7048633, 1)]) (.cons p2 (.cons p79 (.cons p7048633 .nil))) (by decide +kernel)
private theorem row23596 : Covered 23596 23597 :=
  one (certified_pair (j:=23596) (d:=15) p8909472083 p8909472113 (by decide +kernel))
private theorem p3361 : Nat.Prime 3361 :=
  certified_prime (a:=22) (f:=[(2, 5), (3, 1), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p11817277 : Nat.Prime 11817277 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (293, 1), (3361, 1)]) (.cons p2 (.cons p3 (.cons p293 (.cons p3361 .nil)))) (by decide +kernel)
private theorem p8910226859 : Nat.Prime 8910226859 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (13, 1), (29, 1), (11817277, 1)]) (.cons p2 (.cons p13 (.cons p29 (.cons p11817277 .nil)))) (by decide +kernel)
private theorem p4906513 : Nat.Prime 4906513 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 2), (13, 1), (2621, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p2621 .nil)))) (by decide +kernel)
private theorem p8910227609 : Nat.Prime 8910227609 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (227, 1), (4906513, 1)]) (.cons p2 (.cons p227 (.cons p4906513 .nil))) (by decide +kernel)
private theorem row23597 : Covered 23597 23598 :=
  one (certified_pair (j:=23597) (d:=375) p8910226859 p8910227609 (by decide +kernel))
private theorem p1307 : Nat.Prime 1307 :=
  certified_prime (a:=2) (f:=[(2, 1), (653, 1)]) (.cons p2 (.cons p653 .nil)) (by decide +kernel)
private theorem p8910982231 : Nat.Prime 8910982231 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (23, 1), (41, 1), (241, 1), (1307, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p41 (.cons p241 (.cons p1307 .nil))))))) (by decide +kernel)
private theorem p13807 : Nat.Prime 13807 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (13, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p59 .nil)))) (by decide +kernel)
private theorem p2689 : Nat.Prime 2689 :=
  certified_prime (a:=19) (f:=[(2, 7), (3, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p26891 : Nat.Prime 26891 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (2689, 1)]) (.cons p2 (.cons p5 (.cons p2689 .nil))) (by decide +kernel)
private theorem p53783 : Nat.Prime 53783 :=
  certified_prime (a:=5) (f:=[(2, 1), (26891, 1)]) (.cons p2 (.cons p26891 .nil)) (by decide +kernel)
private theorem p8910982573 : Nat.Prime 8910982573 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (13807, 1), (53783, 1)]) (.cons p2 (.cons p3 (.cons p13807 (.cons p53783 .nil)))) (by decide +kernel)
private theorem row23598 : Covered 23598 23599 :=
  one (certified_pair (j:=23598) (d:=171) p8910982231 p8910982573 (by decide +kernel))
private theorem p1889 : Nat.Prime 1889 :=
  certified_prime (a:=3) (f:=[(2, 5), (59, 1)]) (.cons p2 (.cons p59 .nil)) (by decide +kernel)
private theorem p22669 : Nat.Prime 22669 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1889, 1)]) (.cons p2 (.cons p3 (.cons p1889 .nil))) (by decide +kernel)
private theorem p90677 : Nat.Prime 90677 :=
  certified_prime (a:=2) (f:=[(2, 2), (22669, 1)]) (.cons p2 (.cons p22669 .nil)) (by decide +kernel)
private theorem p4896559 : Nat.Prime 4896559 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (90677, 1)]) (.cons p2 (.cons p3 (.cons p90677 .nil))) (by decide +kernel)
private theorem p48965591 : Nat.Prime 48965591 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (4896559, 1)]) (.cons p2 (.cons p5 (.cons p4896559 .nil))) (by decide +kernel)
private theorem p8911737563 : Nat.Prime 8911737563 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 1), (13, 1), (48965591, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p48965591 .nil)))) (by decide +kernel)
private theorem p37501 : Nat.Prime 37501 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 5)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p8911737641 : Nat.Prime 8911737641 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 1), (13, 1), (457, 1), (37501, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p457 (.cons p37501 .nil))))) (by decide +kernel)
private theorem row23599 : Covered 23599 23600 :=
  one (certified_pair (j:=23599) (d:=39) p8911737563 p8911737641 (by decide +kernel))
private theorem p829069 : Nat.Prime 829069 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (59, 1), (1171, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p1171 .nil)))) (by decide +kernel)
private theorem p8912491751 : Nat.Prime 8912491751 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 3), (43, 1), (829069, 1)]) (.cons p2 (.cons p5 (.cons p43 (.cons p829069 .nil)))) (by decide +kernel)
private theorem p6883 : Nat.Prime 6883 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (31, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p37 .nil)))) (by decide +kernel)
private theorem p9521 : Nat.Prime 9521 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p131066087 : Nat.Prime 131066087 :=
  certified_prime (a:=5) (f:=[(2, 1), (6883, 1), (9521, 1)]) (.cons p2 (.cons p6883 (.cons p9521 .nil))) (by decide +kernel)
private theorem p8912493917 : Nat.Prime 8912493917 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (17, 1), (131066087, 1)]) (.cons p2 (.cons p17 (.cons p131066087 .nil))) (by decide +kernel)
private theorem row23600 : Covered 23600 23601 :=
  one (certified_pair (j:=23600) (d:=1083) p8912491751 p8912493917 (by decide +kernel))
private theorem p281 : Nat.Prime 281 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (7, 1)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p83177 : Nat.Prime 83177 :=
  certified_prime (a:=3) (f:=[(2, 3), (37, 1), (281, 1)]) (.cons p2 (.cons p37 (.cons p281 .nil))) (by decide +kernel)
private theorem p39093191 : Nat.Prime 39093191 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (47, 1), (83177, 1)]) (.cons p2 (.cons p5 (.cons p47 (.cons p83177 .nil)))) (by decide +kernel)
private theorem p8913247549 : Nat.Prime 8913247549 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 2), (3, 1), (19, 1), (39093191, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p39093191 .nil)))) (by decide +kernel)
private theorem p22279 : Nat.Prime 22279 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (47, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p79 .nil)))) (by decide +kernel)
private theorem p8913248647 : Nat.Prime 8913248647 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (131, 1), (509, 1), (22279, 1)]) (.cons p2 (.cons p3 (.cons p131 (.cons p509 (.cons p22279 .nil))))) (by decide +kernel)
private theorem row23601 : Covered 23601 23602 :=
  one (certified_pair (j:=23601) (d:=549) p8913247549 p8913248647 (by decide +kernel))
private theorem p257 : Nat.Prime 257 :=
  certified_prime (a:=3) (f:=[(2, 8)]) (.cons p2 .nil) (by decide +kernel)
private theorem p1229 : Nat.Prime 1229 :=
  certified_prime (a:=2) (f:=[(2, 2), (307, 1)]) (.cons p2 (.cons p307 .nil)) (by decide +kernel)
private theorem p8914003367 : Nat.Prime 8914003367 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (103, 1), (137, 1), (257, 1), (1229, 1)]) (.cons p2 (.cons p103 (.cons p137 (.cons p257 (.cons p1229 .nil))))) (by decide +kernel)
private theorem p63671453 : Nat.Prime 63671453 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (23, 1), (139, 1), (383, 1)]) (.cons p2 (.cons p13 (.cons p23 (.cons p139 (.cons p383 .nil))))) (by decide +kernel)
private theorem p8914003421 : Nat.Prime 8914003421 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (63671453, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p63671453 .nil)))) (by decide +kernel)
private theorem row23602 : Covered 23602 23603 :=
  one (certified_pair (j:=23602) (d:=27) p8914003367 p8914003421 (by decide +kernel))
private theorem p2909 : Nat.Prime 2909 :=
  certified_prime (a:=2) (f:=[(2, 2), (727, 1)]) (.cons p2 (.cons p727 .nil)) (by decide +kernel)
private theorem p13681 : Nat.Prime 13681 :=
  certified_prime (a:=22) (f:=[(2, 4), (3, 2), (5, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p318384233 : Nat.Prime 318384233 :=
  certified_prime (a:=3) (f:=[(2, 3), (2909, 1), (13681, 1)]) (.cons p2 (.cons p2909 (.cons p13681 .nil))) (by decide +kernel)
private theorem p4457379263 : Nat.Prime 4457379263 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (7, 1), (318384233, 1)]) (.cons p2 (.cons p7 (.cons p318384233 .nil))) (by decide +kernel)
private theorem p8914758527 : Nat.Prime 8914758527 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (4457379263, 1)]) (.cons p2 (.cons p4457379263 .nil)) (by decide +kernel)
private theorem p524521 : Nat.Prime 524521 :=
  certified_prime (a:=22) (f:=[(2, 3), (3, 2), (5, 1), (31, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 (.cons p47 .nil))))) (by decide +kernel)
private theorem p8914758917 : Nat.Prime 8914758917 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (607, 1), (524521, 1)]) (.cons p2 (.cons p7 (.cons p607 (.cons p524521 .nil)))) (by decide +kernel)
private theorem row23603 : Covered 23603 23604 :=
  one (certified_pair (j:=23603) (d:=195) p8914758527 p8914758917 (by decide +kernel))
private theorem p313 : Nat.Prime 313 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p8915513911 : Nat.Prime 8915513911 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (313, 1), (941, 1), (1009, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p313 (.cons p941 (.cons p1009 .nil)))))) (by decide +kernel)
private theorem p4643497 : Nat.Prime 4643497 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (11, 2), (13, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p41 .nil))))) (by decide +kernel)
private theorem p742959521 : Nat.Prime 742959521 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (4643497, 1)]) (.cons p2 (.cons p5 (.cons p4643497 .nil))) (by decide +kernel)
private theorem p8915514253 : Nat.Prime 8915514253 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (742959521, 1)]) (.cons p2 (.cons p3 (.cons p742959521 .nil))) (by decide +kernel)
private theorem row23604 : Covered 23604 23605 :=
  one (certified_pair (j:=23604) (d:=171) p8915513911 p8915514253 (by decide +kernel))
private theorem p117119 : Nat.Prime 117119 :=
  certified_prime (a:=7) (f:=[(2, 1), (31, 1), (1889, 1)]) (.cons p2 (.cons p31 (.cons p1889 .nil))) (by decide +kernel)
private theorem p8916269471 : Nat.Prime 8916269471 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (23, 1), (331, 1), (117119, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p331 (.cons p117119 .nil))))) (by decide +kernel)
private theorem p761 : Nat.Prime 761 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (19, 1)]) (.cons p2 (.cons p5 (.cons p19 .nil))) (by decide +kernel)
private theorem p1523 : Nat.Prime 1523 :=
  certified_prime (a:=2) (f:=[(2, 1), (761, 1)]) (.cons p2 (.cons p761 .nil)) (by decide +kernel)
private theorem p8916269477 : Nat.Prime 8916269477 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (31, 2), (1523, 2)]) (.cons p2 (.cons p31 (.cons p1523 .nil))) (by decide +kernel)
private theorem row23605 : Covered 23605 23606 :=
  one (certified_pair (j:=23605) (d:=3) p8916269471 p8916269477 (by decide +kernel))
private theorem p389 : Nat.Prime 389 :=
  certified_prime (a:=2) (f:=[(2, 2), (97, 1)]) (.cons p2 (.cons p97 .nil)) (by decide +kernel)
private theorem p65353 : Nat.Prime 65353 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (7, 1), (389, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p389 .nil)))) (by decide +kernel)
private theorem p8917024733 : Nat.Prime 8917024733 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (11, 1), (443, 1), (65353, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p443 (.cons p65353 .nil))))) (by decide +kernel)
private theorem p2161 : Nat.Prime 2161 :=
  certified_prime (a:=23) (f:=[(2, 4), (3, 3), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p8917025063 : Nat.Prime 8917025063 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (11, 2), (17, 2), (59, 1), (2161, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p59 (.cons p2161 .nil))))) (by decide +kernel)
private theorem row23606 : Covered 23606 23607 :=
  one (certified_pair (j:=23606) (d:=165) p8917024733 p8917025063 (by decide +kernel))
private theorem p205063 : Nat.Prime 205063 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (13, 1), (239, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p239 .nil))))) (by decide +kernel)
private theorem p743148313 : Nat.Prime 743148313 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (151, 1), (205063, 1)]) (.cons p2 (.cons p3 (.cons p151 (.cons p205063 .nil)))) (by decide +kernel)
private theorem p8917779757 : Nat.Prime 8917779757 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (743148313, 1)]) (.cons p2 (.cons p3 (.cons p743148313 .nil))) (by decide +kernel)
private theorem p89671 : Nat.Prime 89671 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (7, 2), (61, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p61 .nil))))) (by decide +kernel)
private theorem p8917780951 : Nat.Prime 8917780951 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (5, 2), (13, 1), (17, 1), (89671, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p17 (.cons p89671 .nil)))))) (by decide +kernel)
private theorem row23607 : Covered 23607 23608 :=
  one (certified_pair (j:=23607) (d:=597) p8917779757 p8917780951 (by decide +kernel))
private theorem p211 : Nat.Prime 211 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p646927 : Nat.Prime 646927 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (73, 1), (211, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p73 (.cons p211 .nil))))) (by decide +kernel)
private theorem p8918535623 : Nat.Prime 8918535623 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (61, 1), (113, 1), (646927, 1)]) (.cons p2 (.cons p61 (.cons p113 (.cons p646927 .nil)))) (by decide +kernel)
private theorem p1613 : Nat.Prime 1613 :=
  certified_prime (a:=3) (f:=[(2, 2), (13, 1), (31, 1)]) (.cons p2 (.cons p13 (.cons p31 .nil))) (by decide +kernel)
private theorem p9100547 : Nat.Prime 9100547 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (13, 1), (31, 1), (1613, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p31 (.cons p1613 .nil))))) (by decide +kernel)
private theorem p8918536061 : Nat.Prime 8918536061 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 2), (5, 1), (7, 2), (9100547, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p9100547 .nil)))) (by decide +kernel)
private theorem row23608 : Covered 23608 23609 :=
  one (certified_pair (j:=23608) (d:=219) p8918535623 p8918536061 (by decide +kernel))
private theorem p8919291221 : Nat.Prime 8919291221 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (19, 1), (71, 1), (83, 1), (569, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p19 (.cons p71 (.cons p83 (.cons p569 .nil))))))) (by decide +kernel)
private theorem p12421 : Nat.Prime 12421 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 3), (5, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 .nil)))) (by decide +kernel)
private theorem p496841 : Nat.Prime 496841 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (12421, 1)]) (.cons p2 (.cons p5 (.cons p12421 .nil))) (by decide +kernel)
private theorem p5962093 : Nat.Prime 5962093 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (496841, 1)]) (.cons p2 (.cons p3 (.cons p496841 .nil))) (by decide +kernel)
private theorem p23848373 : Nat.Prime 23848373 :=
  certified_prime (a:=2) (f:=[(2, 2), (5962093, 1)]) (.cons p2 (.cons p5962093 .nil)) (by decide +kernel)
private theorem p8919291503 : Nat.Prime 8919291503 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (11, 1), (17, 1), (23848373, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p23848373 .nil)))) (by decide +kernel)
private theorem row23609 : Covered 23609 23610 :=
  one (certified_pair (j:=23609) (d:=141) p8919291221 p8919291503 (by decide +kernel))
private theorem p2543 : Nat.Prime 2543 :=
  certified_prime (a:=5) (f:=[(2, 1), (31, 1), (41, 1)]) (.cons p2 (.cons p31 (.cons p41 .nil))) (by decide +kernel)
private theorem p35603 : Nat.Prime 35603 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (2543, 1)]) (.cons p2 (.cons p7 (.cons p2543 .nil))) (by decide +kernel)
private theorem p8920046827 : Nat.Prime 8920046827 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (31, 1), (449, 1), (35603, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p449 (.cons p35603 .nil))))) (by decide +kernel)
private theorem p21391 : Nat.Prime 21391 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (23, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p31 .nil))))) (by decide +kernel)
private theorem p8920047001 : Nat.Prime 8920047001 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 3), (3, 1), (5, 3), (139, 1), (21391, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p139 (.cons p21391 .nil))))) (by decide +kernel)
private theorem row23610 : Covered 23610 23611 :=
  one (certified_pair (j:=23610) (d:=87) p8920046827 p8920047001 (by decide +kernel))
private theorem p96799 : Nat.Prime 96799 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (13, 1), (17, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 (.cons p73 .nil))))) (by decide +kernel)
private theorem p8920802243 : Nat.Prime 8920802243 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (11, 1), (59, 1), (71, 1), (96799, 1)]) (.cons p2 (.cons p11 (.cons p59 (.cons p71 (.cons p96799 .nil))))) (by decide +kernel)
private theorem p743 : Nat.Prime 743 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (53, 1)]) (.cons p2 (.cons p7 (.cons p53 .nil))) (by decide +kernel)
private theorem p6469 : Nat.Prime 6469 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p8920802753 : Nat.Prime 8920802753 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 6), (29, 1), (743, 1), (6469, 1)]) (.cons p2 (.cons p29 (.cons p743 (.cons p6469 .nil)))) (by decide +kernel)
private theorem row23611 : Covered 23611 23612 :=
  one (certified_pair (j:=23611) (d:=255) p8920802243 p8920802753 (by decide +kernel))
private theorem p1103 : Nat.Prime 1103 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (29, 1)]) (.cons p2 (.cons p19 (.cons p29 .nil))) (by decide +kernel)
private theorem p6619 : Nat.Prime 6619 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1103, 1)]) (.cons p2 (.cons p3 (.cons p1103 .nil))) (by decide +kernel)
private theorem p66191 : Nat.Prime 66191 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (6619, 1)]) (.cons p2 (.cons p5 (.cons p6619 .nil))) (by decide +kernel)
private theorem p132383 : Nat.Prime 132383 :=
  certified_prime (a:=5) (f:=[(2, 1), (66191, 1)]) (.cons p2 (.cons p66191 .nil)) (by decide +kernel)
private theorem p3177193 : Nat.Prime 3177193 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (132383, 1)]) (.cons p2 (.cons p3 (.cons p132383 .nil))) (by decide +kernel)
private theorem p2230389487 : Nat.Prime 2230389487 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (13, 1), (3177193, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p3177193 .nil)))) (by decide +kernel)
private theorem p8921557949 : Nat.Prime 8921557949 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (2230389487, 1)]) (.cons p2 (.cons p2230389487 .nil)) (by decide +kernel)
private theorem p1289 : Nat.Prime 1289 :=
  certified_prime (a:=6) (f:=[(2, 3), (7, 1), (23, 1)]) (.cons p2 (.cons p7 (.cons p23 .nil))) (by decide +kernel)
private theorem p3299 : Nat.Prime 3299 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (97, 1)]) (.cons p2 (.cons p17 (.cons p97 .nil))) (by decide +kernel)
private theorem p8921558279 : Nat.Prime 8921558279 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (1049, 1), (1289, 1), (3299, 1)]) (.cons p2 (.cons p1049 (.cons p1289 (.cons p3299 .nil)))) (by decide +kernel)
private theorem row23612 : Covered 23612 23613 :=
  one (certified_pair (j:=23612) (d:=165) p8921557949 p8921558279 (by decide +kernel))
private theorem p5167 : Nat.Prime 5167 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (7, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p41 .nil)))) (by decide +kernel)
private theorem p8922313597 : Nat.Prime 8922313597 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (61, 1), (337, 1), (5167, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p61 (.cons p337 (.cons p5167 .nil)))))) (by decide +kernel)
private theorem p2441 : Nat.Prime 2441 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (61, 1)]) (.cons p2 (.cons p5 (.cons p61 .nil))) (by decide +kernel)
private theorem p8461 : Nat.Prime 8461 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (5, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p47 .nil)))) (by decide +kernel)
private theorem p101533 : Nat.Prime 101533 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (8461, 1)]) (.cons p2 (.cons p3 (.cons p8461 .nil))) (by decide +kernel)
private theorem p495684107 : Nat.Prime 495684107 :=
  certified_prime (a:=2) (f:=[(2, 1), (2441, 1), (101533, 1)]) (.cons p2 (.cons p2441 (.cons p101533 .nil))) (by decide +kernel)
private theorem p8922313927 : Nat.Prime 8922313927 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (495684107, 1)]) (.cons p2 (.cons p3 (.cons p495684107 .nil))) (by decide +kernel)
private theorem row23613 : Covered 23613 23614 :=
  one (certified_pair (j:=23613) (d:=165) p8922313597 p8922313927 (by decide +kernel))
private theorem p1259 : Nat.Prime 1259 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (37, 1)]) (.cons p2 (.cons p17 (.cons p37 .nil))) (by decide +kernel)
private theorem p17627 : Nat.Prime 17627 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (1259, 1)]) (.cons p2 (.cons p7 (.cons p1259 .nil))) (by decide +kernel)
private theorem p659 : Nat.Prime 659 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (47, 1)]) (.cons p2 (.cons p7 (.cons p47 .nil))) (by decide +kernel)
private theorem p5273 : Nat.Prime 5273 :=
  certified_prime (a:=3) (f:=[(2, 3), (659, 1)]) (.cons p2 (.cons p659 .nil)) (by decide +kernel)
private theorem p63277 : Nat.Prime 63277 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5273, 1)]) (.cons p2 (.cons p3 (.cons p5273 .nil))) (by decide +kernel)
private theorem p8923069433 : Nat.Prime 8923069433 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (17627, 1), (63277, 1)]) (.cons p2 (.cons p17627 (.cons p63277 .nil))) (by decide +kernel)
private theorem p8923069451 : Nat.Prime 8923069451 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 2), (29, 1), (31, 1), (179, 1), (1109, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p31 (.cons p179 (.cons p1109 .nil)))))) (by decide +kernel)
private theorem row23614 : Covered 23614 23615 :=
  one (certified_pair (j:=23614) (d:=9) p8923069433 p8923069451 (by decide +kernel))
private theorem p421 : Nat.Prime 421 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p630659 : Nat.Prime 630659 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (107, 1), (421, 1)]) (.cons p2 (.cons p7 (.cons p107 (.cons p421 .nil)))) (by decide +kernel)
private theorem p8923824851 : Nat.Prime 8923824851 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 2), (283, 1), (630659, 1)]) (.cons p2 (.cons p5 (.cons p283 (.cons p630659 .nil)))) (by decide +kernel)
private theorem p1621 : Nat.Prime 1621 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 4), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p8923825457 : Nat.Prime 8923825457 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (7, 1), (13, 1), (19, 1), (199, 1), (1621, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p19 (.cons p199 (.cons p1621 .nil)))))) (by decide +kernel)
private theorem row23615 : Covered 23615 23616 :=
  one (certified_pair (j:=23615) (d:=303) p8923824851 p8923825457 (by decide +kernel))
private theorem p1087 : Nat.Prime 1087 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p181 .nil))) (by decide +kernel)
private theorem p3833 : Nat.Prime 3833 :=
  certified_prime (a:=3) (f:=[(2, 3), (479, 1)]) (.cons p2 (.cons p479 .nil)) (by decide +kernel)
private theorem p8924580883 : Nat.Prime 8924580883 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (3, 2), (7, 1), (17, 1), (1087, 1), (3833, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p1087 (.cons p3833 .nil)))))) (by decide +kernel)
private theorem p67783 : Nat.Prime 67783 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (13, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p79 .nil))))) (by decide +kernel)
private theorem p8924580913 : Nat.Prime 8924580913 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 4), (3, 1), (13, 1), (211, 1), (67783, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p211 (.cons p67783 .nil))))) (by decide +kernel)
private theorem row23616 : Covered 23616 23617 :=
  one (certified_pair (j:=23616) (d:=15) p8924580883 p8924580913 (by decide +kernel))
private theorem p386713 : Nat.Prime 386713 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (41, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p131 .nil)))) (by decide +kernel)
private theorem p8925336041 : Nat.Prime 8925336041 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 1), (577, 1), (386713, 1)]) (.cons p2 (.cons p5 (.cons p577 (.cons p386713 .nil)))) (by decide +kernel)
private theorem p316681 : Nat.Prime 316681 :=
  certified_prime (a:=33) (f:=[(2, 3), (3, 1), (5, 1), (7, 1), (13, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 (.cons p29 .nil)))))) (by decide +kernel)
private theorem p4462668653 : Nat.Prime 4462668653 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (13, 1), (271, 1), (316681, 1)]) (.cons p2 (.cons p13 (.cons p271 (.cons p316681 .nil)))) (by decide +kernel)
private theorem p8925337307 : Nat.Prime 8925337307 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (4462668653, 1)]) (.cons p2 (.cons p4462668653 .nil)) (by decide +kernel)
private theorem row23617 : Covered 23617 23618 :=
  one (certified_pair (j:=23617) (d:=633) p8925336041 p8925337307 (by decide +kernel))
private theorem p7177 : Nat.Prime 7177 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (13, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p23 .nil)))) (by decide +kernel)
private theorem p310927 : Nat.Prime 310927 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (673, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p673 .nil))))) (by decide +kernel)
private theorem p8926092317 : Nat.Prime 8926092317 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7177, 1), (310927, 1)]) (.cons p2 (.cons p7177 (.cons p310927 .nil))) (by decide +kernel)
private theorem p36637 : Nat.Prime 36637 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (43, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p71 .nil)))) (by decide +kernel)
private theorem p17365939 : Nat.Prime 17365939 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (79, 1), (36637, 1)]) (.cons p2 (.cons p3 (.cons p79 (.cons p36637 .nil)))) (by decide +kernel)
private theorem p8926092647 : Nat.Prime 8926092647 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (257, 1), (17365939, 1)]) (.cons p2 (.cons p257 (.cons p17365939 .nil))) (by decide +kernel)
private theorem row23618 : Covered 23618 23619 :=
  one (certified_pair (j:=23618) (d:=165) p8926092317 p8926092647 (by decide +kernel))
private theorem p26357 : Nat.Prime 26357 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (599, 1)]) (.cons p2 (.cons p11 (.cons p599 .nil))) (by decide +kernel)
private theorem p210857 : Nat.Prime 210857 :=
  certified_prime (a:=3) (f:=[(2, 3), (26357, 1)]) (.cons p2 (.cons p26357 .nil)) (by decide +kernel)
private theorem p1686857 : Nat.Prime 1686857 :=
  certified_prime (a:=3) (f:=[(2, 3), (210857, 1)]) (.cons p2 (.cons p210857 .nil)) (by decide +kernel)
private theorem p10121143 : Nat.Prime 10121143 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (1686857, 1)]) (.cons p2 (.cons p3 (.cons p1686857 .nil))) (by decide +kernel)
private theorem p8926848127 : Nat.Prime 8926848127 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (3, 2), (7, 2), (10121143, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p10121143 .nil)))) (by decide +kernel)
private theorem p17909 : Nat.Prime 17909 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 2), (37, 1)]) (.cons p2 (.cons p11 (.cons p37 .nil))) (by decide +kernel)
private theorem p743904043 : Nat.Prime 743904043 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (23, 1), (43, 1), (17909, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 (.cons p43 (.cons p17909 .nil)))))) (by decide +kernel)
private theorem p8926848517 : Nat.Prime 8926848517 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (743904043, 1)]) (.cons p2 (.cons p3 (.cons p743904043 .nil))) (by decide +kernel)
private theorem row23619 : Covered 23619 23620 :=
  one (certified_pair (j:=23619) (d:=195) p8926848127 p8926848517 (by decide +kernel))
private theorem p29863 : Nat.Prime 29863 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 3), (7, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p79 .nil)))) (by decide +kernel)
private theorem p37369 : Nat.Prime 37369 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 3), (173, 1)]) (.cons p2 (.cons p3 (.cons p173 .nil))) (by decide +kernel)
private theorem p4463801789 : Nat.Prime 4463801789 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (29863, 1), (37369, 1)]) (.cons p2 (.cons p29863 (.cons p37369 .nil))) (by decide +kernel)
private theorem p8927603579 : Nat.Prime 8927603579 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (4463801789, 1)]) (.cons p2 (.cons p4463801789 .nil)) (by decide +kernel)
private theorem p32561 : Nat.Prime 32561 :=
  certified_prime (a:=6) (f:=[(2, 4), (5, 1), (11, 1), (37, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p37 .nil)))) (by decide +kernel)
private theorem p65123 : Nat.Prime 65123 :=
  certified_prime (a:=2) (f:=[(2, 1), (32561, 1)]) (.cons p2 (.cons p32561 .nil)) (by decide +kernel)
private theorem p390739 : Nat.Prime 390739 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (65123, 1)]) (.cons p2 (.cons p3 (.cons p65123 .nil))) (by decide +kernel)
private theorem p65644153 : Nat.Prime 65644153 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (7, 1), (390739, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p390739 .nil)))) (by decide +kernel)
private theorem p8927604809 : Nat.Prime 8927604809 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (17, 1), (65644153, 1)]) (.cons p2 (.cons p17 (.cons p65644153 .nil))) (by decide +kernel)
private theorem row23620 : Covered 23620 23621 :=
  one (certified_pair (j:=23620) (d:=615) p8927603579 p8927604809 (by decide +kernel))
private theorem p845809 : Nat.Prime 845809 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (67, 1), (263, 1)]) (.cons p2 (.cons p3 (.cons p67 (.cons p263 .nil)))) (by decide +kernel)
private theorem p637739987 : Nat.Prime 637739987 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (29, 1), (845809, 1)]) (.cons p2 (.cons p13 (.cons p29 (.cons p845809 .nil)))) (by decide +kernel)
private theorem p8928359819 : Nat.Prime 8928359819 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (637739987, 1)]) (.cons p2 (.cons p7 (.cons p637739987 .nil))) (by decide +kernel)
private theorem p353 : Nat.Prime 353 :=
  certified_prime (a:=3) (f:=[(2, 5), (11, 1)]) (.cons p2 (.cons p11 .nil)) (by decide +kernel)
private theorem p4518401 : Nat.Prime 4518401 :=
  certified_prime (a:=6) (f:=[(2, 9), (5, 2), (353, 1)]) (.cons p2 (.cons p5 (.cons p353 .nil))) (by decide +kernel)
private theorem p8928360377 : Nat.Prime 8928360377 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (13, 1), (19, 1), (4518401, 1)]) (.cons p2 (.cons p13 (.cons p19 (.cons p4518401 .nil)))) (by decide +kernel)
private theorem row23621 : Covered 23621 23622 :=
  one (certified_pair (j:=23621) (d:=279) p8928359819 p8928360377 (by decide +kernel))
private theorem p521 : Nat.Prime 521 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p8929115779 : Nat.Prime 8929115779 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (19, 1), (79, 1), (173, 1), (521, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p19 (.cons p79 (.cons p173 (.cons p521 .nil))))))) (by decide +kernel)
private theorem p7877 : Nat.Prime 7877 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (179, 1)]) (.cons p2 (.cons p11 (.cons p179 .nil))) (by decide +kernel)
private theorem p7750969 : Nat.Prime 7750969 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (41, 1), (7877, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p7877 .nil)))) (by decide +kernel)
private theorem p8929116289 : Nat.Prime 8929116289 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 7), (3, 2), (7750969, 1)]) (.cons p2 (.cons p3 (.cons p7750969 .nil))) (by decide +kernel)
private theorem row23622 : Covered 23622 23623 :=
  one (certified_pair (j:=23622) (d:=255) p8929115779 p8929116289 (by decide +kernel))
private theorem p1973 : Nat.Prime 1973 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (29, 1)]) (.cons p2 (.cons p17 (.cons p29 .nil))) (by decide +kernel)
private theorem p122327 : Nat.Prime 122327 :=
  certified_prime (a:=5) (f:=[(2, 1), (31, 1), (1973, 1)]) (.cons p2 (.cons p31 (.cons p1973 .nil))) (by decide +kernel)
private theorem p178597421 : Nat.Prime 178597421 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (73, 1), (122327, 1)]) (.cons p2 (.cons p5 (.cons p73 (.cons p122327 .nil)))) (by decide +kernel)
private theorem p8929871051 : Nat.Prime 8929871051 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 2), (178597421, 1)]) (.cons p2 (.cons p5 (.cons p178597421 .nil))) (by decide +kernel)
private theorem p25933 : Nat.Prime 25933 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (2161, 1)]) (.cons p2 (.cons p3 (.cons p2161 .nil))) (by decide +kernel)
private theorem p8929872953 : Nat.Prime 8929872953 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (7, 1), (11, 1), (13, 1), (43, 1), (25933, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p13 (.cons p43 (.cons p25933 .nil)))))) (by decide +kernel)
private theorem row23623 : Covered 23623 23624 :=
  one (certified_pair (j:=23623) (d:=951) p8929871051 p8929872953 (by decide +kernel))
private theorem p613 : Nat.Prime 613 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p877 : Nat.Prime 877 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p73 .nil))) (by decide +kernel)
private theorem p4153 : Nat.Prime 4153 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (173, 1)]) (.cons p2 (.cons p3 (.cons p173 .nil))) (by decide +kernel)
private theorem p8930627813 : Nat.Prime 8930627813 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (613, 1), (877, 1), (4153, 1)]) (.cons p2 (.cons p613 (.cons p877 (.cons p4153 .nil)))) (by decide +kernel)
private theorem p8930628191 : Nat.Prime 8930628191 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (11, 1), (17, 1), (83, 1), (163, 1), (353, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p17 (.cons p83 (.cons p163 (.cons p353 .nil))))))) (by decide +kernel)
private theorem row23624 : Covered 23624 23625 :=
  one (certified_pair (j:=23624) (d:=189) p8930627813 p8930628191 (by decide +kernel))
private theorem p739 : Nat.Prime 739 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (41, 1)]) (.cons p2 (.cons p3 (.cons p41 .nil))) (by decide +kernel)
private theorem p373 : Nat.Prime 373 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p22381 : Nat.Prime 22381 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (373, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p373 .nil)))) (by decide +kernel)
private theorem p402859 : Nat.Prime 402859 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (22381, 1)]) (.cons p2 (.cons p3 (.cons p22381 .nil))) (by decide +kernel)
private theorem p8931384031 : Nat.Prime 8931384031 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (3, 1), (5, 1), (739, 1), (402859, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p739 (.cons p402859 .nil))))) (by decide +kernel)
private theorem p829 : Nat.Prime 829 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p8931384037 : Nat.Prime 8931384037 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 2), (19, 2), (829, 2)]) (.cons p2 (.cons p3 (.cons p19 (.cons p829 .nil)))) (by decide +kernel)
private theorem row23625 : Covered 23625 23626 :=
  one (certified_pair (j:=23625) (d:=3) p8931384031 p8931384037 (by decide +kernel))
private theorem p229 : Nat.Prime 229 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p19 .nil))) (by decide +kernel)
private theorem p587 : Nat.Prime 587 :=
  certified_prime (a:=2) (f:=[(2, 1), (293, 1)]) (.cons p2 (.cons p293 .nil)) (by decide +kernel)
private theorem p19502489 : Nat.Prime 19502489 :=
  certified_prime (a:=3) (f:=[(2, 3), (587, 1), (4153, 1)]) (.cons p2 (.cons p587 (.cons p4153 .nil))) (by decide +kernel)
private theorem p8932139963 : Nat.Prime 8932139963 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (229, 1), (19502489, 1)]) (.cons p2 (.cons p229 (.cons p19502489 .nil))) (by decide +kernel)
private theorem p77849 : Nat.Prime 77849 :=
  certified_prime (a:=3) (f:=[(2, 3), (37, 1), (263, 1)]) (.cons p2 (.cons p37 (.cons p263 .nil))) (by decide +kernel)
private theorem p155699 : Nat.Prime 155699 :=
  certified_prime (a:=2) (f:=[(2, 1), (77849, 1)]) (.cons p2 (.cons p77849 .nil)) (by decide +kernel)
private theorem p8932140233 : Nat.Prime 8932140233 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (71, 1), (101, 1), (155699, 1)]) (.cons p2 (.cons p71 (.cons p101 (.cons p155699 .nil)))) (by decide +kernel)
private theorem row23626 : Covered 23626 23627 :=
  one (certified_pair (j:=23626) (d:=135) p8932139963 p8932140233 (by decide +kernel))
private theorem p142789 : Nat.Prime 142789 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (73, 1), (163, 1)]) (.cons p2 (.cons p3 (.cons p73 (.cons p163 .nil)))) (by decide +kernel)
private theorem p571157 : Nat.Prime 571157 :=
  certified_prime (a:=2) (f:=[(2, 2), (142789, 1)]) (.cons p2 (.cons p142789 .nil)) (by decide +kernel)
private theorem p38838677 : Nat.Prime 38838677 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (571157, 1)]) (.cons p2 (.cons p17 (.cons p571157 .nil))) (by decide +kernel)
private theorem p8932895711 : Nat.Prime 8932895711 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (5, 1), (23, 1), (38838677, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p38838677 .nil)))) (by decide +kernel)
private theorem p439 : Nat.Prime 439 :=
  certified_prime (a:=15) (f:=[(2, 1), (3, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p73 .nil))) (by decide +kernel)
private theorem p1117 : Nat.Prime 1117 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p20107 : Nat.Prime 20107 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (1117, 1)]) (.cons p2 (.cons p3 (.cons p1117 .nil))) (by decide +kernel)
private theorem p8932896677 : Nat.Prime 8932896677 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (11, 1), (23, 1), (439, 1), (20107, 1)]) (.cons p2 (.cons p11 (.cons p23 (.cons p439 (.cons p20107 .nil))))) (by decide +kernel)
private theorem row23627 : Covered 23627 23628 :=
  one (certified_pair (j:=23627) (d:=483) p8932895711 p8932896677 (by decide +kernel))
private theorem p17539 : Nat.Prime 17539 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (37, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p79 .nil)))) (by decide +kernel)
private theorem p70157 : Nat.Prime 70157 :=
  certified_prime (a:=2) (f:=[(2, 2), (17539, 1)]) (.cons p2 (.cons p17539 .nil)) (by decide +kernel)
private theorem p8933652067 : Nat.Prime 8933652067 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (3, 1), (19, 1), (1117, 1), (70157, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p1117 (.cons p70157 .nil))))) (by decide +kernel)
private theorem p31019627 : Nat.Prime 31019627 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (179, 1), (7877, 1)]) (.cons p2 (.cons p11 (.cons p179 (.cons p7877 .nil)))) (by decide +kernel)
private theorem p8933652577 : Nat.Prime 8933652577 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 5), (3, 2), (31019627, 1)]) (.cons p2 (.cons p3 (.cons p31019627 .nil))) (by decide +kernel)
private theorem row23628 : Covered 23628 23629 :=
  one (certified_pair (j:=23628) (d:=255) p8933652067 p8933652577 (by decide +kernel))
private theorem p27653 : Nat.Prime 27653 :=
  certified_prime (a:=2) (f:=[(2, 2), (31, 1), (223, 1)]) (.cons p2 (.cons p31 (.cons p223 .nil))) (by decide +kernel)
private theorem p32309 : Nat.Prime 32309 :=
  certified_prime (a:=2) (f:=[(2, 2), (41, 1), (197, 1)]) (.cons p2 (.cons p41 (.cons p197 .nil))) (by decide +kernel)
private theorem p8934407771 : Nat.Prime 8934407771 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (27653, 1), (32309, 1)]) (.cons p2 (.cons p5 (.cons p27653 (.cons p32309 .nil)))) (by decide +kernel)
private theorem p28697 : Nat.Prime 28697 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (211, 1)]) (.cons p2 (.cons p17 (.cons p211 .nil))) (by decide +kernel)
private theorem p38917 : Nat.Prime 38917 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (23, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p47 .nil)))) (by decide +kernel)
private theorem p8934409193 : Nat.Prime 8934409193 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (28697, 1), (38917, 1)]) (.cons p2 (.cons p28697 (.cons p38917 .nil))) (by decide +kernel)
private theorem row23629 : Covered 23629 23630 :=
  one (certified_pair (j:=23629) (d:=711) p8934407771 p8934409193 (by decide +kernel))
private theorem p18289 : Nat.Prime 18289 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 2), (127, 1)]) (.cons p2 (.cons p3 (.cons p127 .nil))) (by decide +kernel)
private theorem p8935164107 : Nat.Prime 8935164107 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (11, 1), (53, 1), (419, 1), (18289, 1)]) (.cons p2 (.cons p11 (.cons p53 (.cons p419 (.cons p18289 .nil))))) (by decide +kernel)
private theorem p7621 : Nat.Prime 7621 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (127, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p127 .nil)))) (by decide +kernel)
private theorem p977 : Nat.Prime 977 :=
  certified_prime (a:=3) (f:=[(2, 4), (61, 1)]) (.cons p2 (.cons p61 .nil)) (by decide +kernel)
private theorem p29311 : Nat.Prime 29311 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (977, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p977 .nil)))) (by decide +kernel)
private theorem p8935165241 : Nat.Prime 8935165241 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 1), (7621, 1), (29311, 1)]) (.cons p2 (.cons p5 (.cons p7621 (.cons p29311 .nil)))) (by decide +kernel)
private theorem row23630 : Covered 23630 23631 :=
  one (certified_pair (j:=23630) (d:=567) p8935164107 p8935165241 (by decide +kernel))
private theorem p1987 : Nat.Prime 1987 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (331, 1)]) (.cons p2 (.cons p3 (.cons p331 .nil))) (by decide +kernel)
private theorem p1487 : Nat.Prime 1487 :=
  certified_prime (a:=5) (f:=[(2, 1), (743, 1)]) (.cons p2 (.cons p743 .nil)) (by decide +kernel)
private theorem p8923 : Nat.Prime 8923 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1487, 1)]) (.cons p2 (.cons p3 (.cons p1487 .nil))) (by decide +kernel)
private theorem p106380007 : Nat.Prime 106380007 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1987, 1), (8923, 1)]) (.cons p2 (.cons p3 (.cons p1987 (.cons p8923 .nil)))) (by decide +kernel)
private theorem p8935920589 : Nat.Prime 8935920589 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (106380007, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p106380007 .nil)))) (by decide +kernel)
private theorem p13597 : Nat.Prime 13597 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (11, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p103 .nil)))) (by decide +kernel)
private theorem p8935921207 : Nat.Prime 8935921207 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (29, 1), (1259, 1), (13597, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p1259 (.cons p13597 .nil))))) (by decide +kernel)
private theorem row23631 : Covered 23631 23632 :=
  one (certified_pair (j:=23631) (d:=309) p8935920589 p8935921207 (by decide +kernel))
private theorem p1543 : Nat.Prime 1543 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (257, 1)]) (.cons p2 (.cons p3 (.cons p257 .nil))) (by decide +kernel)
private theorem p6173 : Nat.Prime 6173 :=
  certified_prime (a:=2) (f:=[(2, 2), (1543, 1)]) (.cons p2 (.cons p1543 .nil)) (by decide +kernel)
private theorem p2234169199 : Nat.Prime 2234169199 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (6173, 1), (20107, 1)]) (.cons p2 (.cons p3 (.cons p6173 (.cons p20107 .nil)))) (by decide +kernel)
private theorem p8936676797 : Nat.Prime 8936676797 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (2234169199, 1)]) (.cons p2 (.cons p2234169199 .nil)) (by decide +kernel)
private theorem p14650291 : Nat.Prime 14650291 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (31, 1), (59, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 (.cons p59 (.cons p89 .nil)))))) (by decide +kernel)
private theorem p8936677511 : Nat.Prime 8936677511 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (5, 1), (61, 1), (14650291, 1)]) (.cons p2 (.cons p5 (.cons p61 (.cons p14650291 .nil)))) (by decide +kernel)
private theorem row23632 : Covered 23632 23633 :=
  one (certified_pair (j:=23632) (d:=357) p8936676797 p8936677511 (by decide +kernel))
private theorem p3919 : Nat.Prime 3919 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (653, 1)]) (.cons p2 (.cons p3 (.cons p653 .nil))) (by decide +kernel)
private theorem p697583 : Nat.Prime 697583 :=
  certified_prime (a:=5) (f:=[(2, 1), (89, 1), (3919, 1)]) (.cons p2 (.cons p89 (.cons p3919 .nil))) (by decide +kernel)
private theorem p8937433397 : Nat.Prime 8937433397 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3203, 1), (697583, 1)]) (.cons p2 (.cons p3203 (.cons p697583 .nil))) (by decide +kernel)
private theorem p21149 : Nat.Prime 21149 :=
  certified_prime (a:=3) (f:=[(2, 2), (17, 1), (311, 1)]) (.cons p2 (.cons p17 (.cons p311 .nil))) (by decide +kernel)
private theorem p253789 : Nat.Prime 253789 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (21149, 1)]) (.cons p2 (.cons p3 (.cons p21149 .nil))) (by decide +kernel)
private theorem p144152153 : Nat.Prime 144152153 :=
  certified_prime (a:=3) (f:=[(2, 3), (71, 1), (253789, 1)]) (.cons p2 (.cons p71 (.cons p253789 .nil))) (by decide +kernel)
private theorem p8937433487 : Nat.Prime 8937433487 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (31, 1), (144152153, 1)]) (.cons p2 (.cons p31 (.cons p144152153 .nil))) (by decide +kernel)
private theorem row23633 : Covered 23633 23634 :=
  one (certified_pair (j:=23633) (d:=45) p8937433397 p8937433487 (by decide +kernel))
private theorem p1093 : Nat.Prime 1093 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p570547 : Nat.Prime 570547 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (29, 1), (1093, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p1093 .nil)))) (by decide +kernel)
private theorem p8938189303 : Nat.Prime 8938189303 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (3, 1), (7, 1), (373, 1), (570547, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p373 (.cons p570547 .nil))))) (by decide +kernel)
private theorem p4289 : Nat.Prime 4289 :=
  certified_prime (a:=3) (f:=[(2, 6), (67, 1)]) (.cons p2 (.cons p67 .nil)) (by decide +kernel)
private theorem p8938190221 : Nat.Prime 8938190221 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (47, 1), (739, 1), (4289, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p47 (.cons p739 (.cons p4289 .nil)))))) (by decide +kernel)
private theorem row23634 : Covered 23634 23635 :=
  one (certified_pair (j:=23634) (d:=459) p8938189303 p8938190221 (by decide +kernel))
private theorem p811 : Nat.Prime 811 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p2789 : Nat.Prime 2789 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (41, 1)]) (.cons p2 (.cons p17 (.cons p41 .nil))) (by decide +kernel)
private theorem p1117368227 : Nat.Prime 1117368227 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (19, 1), (811, 1), (2789, 1)]) (.cons p2 (.cons p13 (.cons p19 (.cons p811 (.cons p2789 .nil))))) (by decide +kernel)
private theorem p8938945817 : Nat.Prime 8938945817 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (1117368227, 1)]) (.cons p2 (.cons p1117368227 .nil)) (by decide +kernel)
private theorem p2251 : Nat.Prime 2251 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (5, 3)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p28835311 : Nat.Prime 28835311 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (61, 1), (2251, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p61 (.cons p2251 .nil)))))) (by decide +kernel)
private theorem p8938946411 : Nat.Prime 8938946411 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (31, 1), (28835311, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p28835311 .nil)))) (by decide +kernel)
private theorem row23635 : Covered 23635 23636 :=
  one (certified_pair (j:=23635) (d:=297) p8938945817 p8938946411 (by decide +kernel))
private theorem p1471 : Nat.Prime 1471 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (7, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p11171 : Nat.Prime 11171 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (1117, 1)]) (.cons p2 (.cons p5 (.cons p1117 .nil))) (by decide +kernel)
private theorem p22343 : Nat.Prime 22343 :=
  certified_prime (a:=5) (f:=[(2, 1), (11171, 1)]) (.cons p2 (.cons p11171 .nil)) (by decide +kernel)
private theorem p8939702417 : Nat.Prime 8939702417 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (17, 1), (1471, 1), (22343, 1)]) (.cons p2 (.cons p17 (.cons p1471 (.cons p22343 .nil)))) (by decide +kernel)
private theorem p5521 : Nat.Prime 5521 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (5, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 .nil)))) (by decide +kernel)
private theorem p4261 : Nat.Prime 4261 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p71 .nil)))) (by decide +kernel)
private theorem p42611 : Nat.Prime 42611 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (4261, 1)]) (.cons p2 (.cons p5 (.cons p4261 .nil))) (by decide +kernel)
private theorem p8939702579 : Nat.Prime 8939702579 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (19, 1), (5521, 1), (42611, 1)]) (.cons p2 (.cons p19 (.cons p5521 (.cons p42611 .nil)))) (by decide +kernel)
private theorem row23636 : Covered 23636 23637 :=
  one (certified_pair (j:=23636) (d:=81) p8939702417 p8939702579 (by decide +kernel))
private theorem p1531 : Nat.Prime 1531 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p5407 : Nat.Prime 5407 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p53 .nil)))) (by decide +kernel)
private theorem p97327 : Nat.Prime 97327 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (5407, 1)]) (.cons p2 (.cons p3 (.cons p5407 .nil))) (by decide +kernel)
private theorem p8940458221 : Nat.Prime 8940458221 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (1531, 1), (97327, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1531 (.cons p97327 .nil))))) (by decide +kernel)
private theorem p6581 : Nat.Prime 6581 :=
  certified_prime (a:=14) (f:=[(2, 2), (5, 1), (7, 1), (47, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p47 .nil)))) (by decide +kernel)
private theorem p17417 : Nat.Prime 17417 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (311, 1)]) (.cons p2 (.cons p7 (.cons p311 .nil))) (by decide +kernel)
private theorem p8940459607 : Nat.Prime 8940459607 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (6581, 1), (17417, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p6581 (.cons p17417 .nil))))) (by decide +kernel)
private theorem row23637 : Covered 23637 23638 :=
  one (certified_pair (j:=23637) (d:=693) p8940458221 p8940459607 (by decide +kernel))
private theorem p701 : Nat.Prime 701 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (7, 1)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p657539 : Nat.Prime 657539 :=
  certified_prime (a:=6) (f:=[(2, 1), (7, 1), (67, 1), (701, 1)]) (.cons p2 (.cons p7 (.cons p67 (.cons p701 .nil)))) (by decide +kernel)
private theorem p8941215323 : Nat.Prime 8941215323 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (13, 1), (523, 1), (657539, 1)]) (.cons p2 (.cons p13 (.cons p523 (.cons p657539 .nil)))) (by decide +kernel)
private theorem p2341 : Nat.Prime 2341 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 2), (5, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p8941215401 : Nat.Prime 8941215401 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 3), (5, 2), (13, 2), (113, 1), (2341, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p113 (.cons p2341 .nil))))) (by decide +kernel)
private theorem row23638 : Covered 23638 23639 :=
  one (certified_pair (j:=23638) (d:=39) p8941215323 p8941215401 (by decide +kernel))
private theorem p208457 : Nat.Prime 208457 :=
  certified_prime (a:=3) (f:=[(2, 3), (71, 1), (367, 1)]) (.cons p2 (.cons p71 (.cons p367 .nil))) (by decide +kernel)
private theorem p8941971473 : Nat.Prime 8941971473 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (7, 1), (383, 1), (208457, 1)]) (.cons p2 (.cons p7 (.cons p383 (.cons p208457 .nil)))) (by decide +kernel)
private theorem p96451 : Nat.Prime 96451 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 2), (643, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p643 .nil)))) (by decide +kernel)
private theorem p8941972211 : Nat.Prime 8941972211 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (73, 1), (127, 1), (96451, 1)]) (.cons p2 (.cons p5 (.cons p73 (.cons p127 (.cons p96451 .nil))))) (by decide +kernel)
private theorem row23639 : Covered 23639 23640 :=
  one (certified_pair (j:=23639) (d:=369) p8941971473 p8941972211 (by decide +kernel))
private theorem p547 : Nat.Prime 547 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p11353 : Nat.Prime 11353 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (11, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p43 .nil)))) (by decide +kernel)
private theorem p45413 : Nat.Prime 45413 :=
  certified_prime (a:=2) (f:=[(2, 2), (11353, 1)]) (.cons p2 (.cons p11353 .nil)) (by decide +kernel)
private theorem p149045467 : Nat.Prime 149045467 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (547, 1), (45413, 1)]) (.cons p2 (.cons p3 (.cons p547 (.cons p45413 .nil)))) (by decide +kernel)
private theorem p8942728021 : Nat.Prime 8942728021 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (149045467, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p149045467 .nil)))) (by decide +kernel)
private theorem p24840913 : Nat.Prime 24840913 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 1), (37, 1), (71, 1), (197, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p71 (.cons p197 .nil))))) (by decide +kernel)
private theorem p1490454781 : Nat.Prime 1490454781 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (24840913, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p24840913 .nil)))) (by decide +kernel)
private theorem p8942728687 : Nat.Prime 8942728687 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (1490454781, 1)]) (.cons p2 (.cons p3 (.cons p1490454781 .nil))) (by decide +kernel)
private theorem row23640 : Covered 23640 23641 :=
  one (certified_pair (j:=23640) (d:=333) p8942728021 p8942728687 (by decide +kernel))
private theorem p9371 : Nat.Prime 9371 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (937, 1)]) (.cons p2 (.cons p5 (.cons p937 .nil))) (by decide +kernel)
private theorem p18743 : Nat.Prime 18743 :=
  certified_prime (a:=5) (f:=[(2, 1), (9371, 1)]) (.cons p2 (.cons p9371 .nil)) (by decide +kernel)
private theorem p119291 : Nat.Prime 119291 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (79, 1), (151, 1)]) (.cons p2 (.cons p5 (.cons p79 (.cons p151 .nil)))) (by decide +kernel)
private theorem p8943484853 : Nat.Prime 8943484853 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (18743, 1), (119291, 1)]) (.cons p2 (.cons p18743 (.cons p119291 .nil))) (by decide +kernel)
private theorem p638820353 : Nat.Prime 638820353 :=
  certified_prime (a:=3) (f:=[(2, 13), (29, 1), (2689, 1)]) (.cons p2 (.cons p29 (.cons p2689 .nil))) (by decide +kernel)
private theorem p8943484943 : Nat.Prime 8943484943 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 1), (638820353, 1)]) (.cons p2 (.cons p7 (.cons p638820353 .nil))) (by decide +kernel)
private theorem row23641 : Covered 23641 23642 :=
  one (certified_pair (j:=23641) (d:=45) p8943484853 p8943484943 (by decide +kernel))
private theorem p278741 : Nat.Prime 278741 :=
  certified_prime (a:=10) (f:=[(2, 2), (5, 1), (7, 1), (11, 1), (181, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p181 .nil))))) (by decide +kernel)
private theorem p319437187 : Nat.Prime 319437187 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (191, 1), (278741, 1)]) (.cons p2 (.cons p3 (.cons p191 (.cons p278741 .nil)))) (by decide +kernel)
private theorem p8944241237 : Nat.Prime 8944241237 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (319437187, 1)]) (.cons p2 (.cons p7 (.cons p319437187 .nil))) (by decide +kernel)
private theorem p1297 : Nat.Prime 1297 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 4)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p894424171 : Nat.Prime 894424171 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (5, 1), (127, 1), (181, 1), (1297, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p127 (.cons p181 (.cons p1297 .nil)))))) (by decide +kernel)
private theorem p8944241711 : Nat.Prime 8944241711 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 1), (5, 1), (894424171, 1)]) (.cons p2 (.cons p5 (.cons p894424171 .nil))) (by decide +kernel)
private theorem row23642 : Covered 23642 23643 :=
  one (certified_pair (j:=23642) (d:=237) p8944241237 p8944241711 (by decide +kernel))
private theorem p563 : Nat.Prime 563 :=
  certified_prime (a:=2) (f:=[(2, 1), (281, 1)]) (.cons p2 (.cons p281 .nil)) (by decide +kernel)
private theorem p7883 : Nat.Prime 7883 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (563, 1)]) (.cons p2 (.cons p7 (.cons p563 .nil))) (by decide +kernel)
private theorem p1490832961 : Nat.Prime 1490832961 :=
  certified_prime (a:=11) (f:=[(2, 6), (3, 1), (5, 1), (197, 1), (7883, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p197 (.cons p7883 .nil))))) (by decide +kernel)
private theorem p8944997767 : Nat.Prime 8944997767 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (1490832961, 1)]) (.cons p2 (.cons p3 (.cons p1490832961 .nil))) (by decide +kernel)
private theorem p169567 : Nat.Prime 169567 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (59, 1), (479, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p479 .nil)))) (by decide +kernel)
private theorem p745416533 : Nat.Prime 745416533 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (157, 1), (169567, 1)]) (.cons p2 (.cons p7 (.cons p157 (.cons p169567 .nil)))) (by decide +kernel)
private theorem p8944998397 : Nat.Prime 8944998397 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (745416533, 1)]) (.cons p2 (.cons p3 (.cons p745416533 .nil))) (by decide +kernel)
private theorem row23643 : Covered 23643 23644 :=
  one (certified_pair (j:=23643) (d:=315) p8944997767 p8944998397 (by decide +kernel))
private theorem p1123 : Nat.Prime 1123 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 .nil)))) (by decide +kernel)
private theorem p4493 : Nat.Prime 4493 :=
  certified_prime (a:=2) (f:=[(2, 2), (1123, 1)]) (.cons p2 (.cons p1123 .nil)) (by decide +kernel)
private theorem p763811 : Nat.Prime 763811 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (17, 1), (4493, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p4493 .nil)))) (by decide +kernel)
private theorem p36662929 : Nat.Prime 36662929 :=
  certified_prime (a:=33) (f:=[(2, 4), (3, 1), (763811, 1)]) (.cons p2 (.cons p3 (.cons p763811 .nil))) (by decide +kernel)
private theorem p8945754677 : Nat.Prime 8945754677 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (61, 1), (36662929, 1)]) (.cons p2 (.cons p61 (.cons p36662929 .nil))) (by decide +kernel)
private theorem p4751 : Nat.Prime 4751 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 3), (19, 1)]) (.cons p2 (.cons p5 (.cons p19 .nil))) (by decide +kernel)
private theorem p4846021 : Nat.Prime 4846021 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (17, 1), (4751, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p4751 .nil))))) (by decide +kernel)
private theorem p8945754767 : Nat.Prime 8945754767 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (13, 1), (71, 1), (4846021, 1)]) (.cons p2 (.cons p13 (.cons p71 (.cons p4846021 .nil)))) (by decide +kernel)
private theorem row23644 : Covered 23644 23645 :=
  one (certified_pair (j:=23644) (d:=45) p8945754677 p8945754767 (by decide +kernel))
private theorem p379 : Nat.Prime 379 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p76147 : Nat.Prime 76147 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 3), (37, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p37 .nil)))) (by decide +kernel)
private theorem p8946511031 : Nat.Prime 8946511031 :=
  certified_prime_with_fuel (fuel:=34) (a:=29) (f:=[(2, 1), (5, 1), (31, 1), (379, 1), (76147, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p379 (.cons p76147 .nil))))) (by decide +kernel)
private theorem p12007 : Nat.Prime 12007 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 2), (23, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p29 .nil)))) (by decide +kernel)
private theorem p8946511757 : Nat.Prime 8946511757 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (13, 1), (23, 1), (89, 1), (12007, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p23 (.cons p89 (.cons p12007 .nil)))))) (by decide +kernel)
private theorem row23645 : Covered 23645 23646 :=
  one (certified_pair (j:=23645) (d:=363) p8946511031 p8946511757 (by decide +kernel))
private theorem p2579 : Nat.Prime 2579 :=
  certified_prime (a:=2) (f:=[(2, 1), (1289, 1)]) (.cons p2 (.cons p1289 .nil)) (by decide +kernel)
private theorem p4663 : Nat.Prime 4663 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p37 .nil)))) (by decide +kernel)
private theorem p578213 : Nat.Prime 578213 :=
  certified_prime (a:=2) (f:=[(2, 2), (31, 1), (4663, 1)]) (.cons p2 (.cons p31 (.cons p4663 .nil))) (by decide +kernel)
private theorem p8947267963 : Nat.Prime 8947267963 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (2579, 1), (578213, 1)]) (.cons p2 (.cons p3 (.cons p2579 (.cons p578213 .nil)))) (by decide +kernel)
private theorem p20747 : Nat.Prime 20747 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (23, 1), (41, 1)]) (.cons p2 (.cons p11 (.cons p23 (.cons p41 .nil)))) (by decide +kernel)
private theorem p8947268233 : Nat.Prime 8947268233 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 3), (3, 1), (7, 1), (17, 1), (151, 1), (20747, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p151 (.cons p20747 .nil)))))) (by decide +kernel)
private theorem row23646 : Covered 23646 23647 :=
  one (certified_pair (j:=23646) (d:=135) p8947267963 p8947268233 (by decide +kernel))
private theorem p3617 : Nat.Prime 3617 :=
  certified_prime (a:=3) (f:=[(2, 5), (113, 1)]) (.cons p2 (.cons p113 .nil)) (by decide +kernel)
private theorem p8948023961 : Nat.Prime 8948023961 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 1), (23, 1), (2689, 1), (3617, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p2689 (.cons p3617 .nil))))) (by decide +kernel)
private theorem p17041 : Nat.Prime 17041 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p71 .nil)))) (by decide +kernel)
private theorem p9168059 : Nat.Prime 9168059 :=
  certified_prime (a:=2) (f:=[(2, 1), (269, 1), (17041, 1)]) (.cons p2 (.cons p269 (.cons p17041 .nil))) (by decide +kernel)
private theorem p73344473 : Nat.Prime 73344473 :=
  certified_prime (a:=3) (f:=[(2, 3), (9168059, 1)]) (.cons p2 (.cons p9168059 .nil)) (by decide +kernel)
private theorem p8948025707 : Nat.Prime 8948025707 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (61, 1), (73344473, 1)]) (.cons p2 (.cons p61 (.cons p73344473 .nil))) (by decide +kernel)
private theorem row23647 : Covered 23647 23648 :=
  one (certified_pair (j:=23647) (d:=873) p8948023961 p8948025707 (by decide +kernel))
private theorem p441697 : Nat.Prime 441697 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (43, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p107 .nil)))) (by decide +kernel)
private theorem p8948781221 : Nat.Prime 8948781221 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 2), (5, 1), (1013, 1), (441697, 1)]) (.cons p2 (.cons p5 (.cons p1013 (.cons p441697 .nil)))) (by decide +kernel)
private theorem p1607 : Nat.Prime 1607 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (73, 1)]) (.cons p2 (.cons p11 (.cons p73 .nil))) (by decide +kernel)
private theorem p1381 : Nat.Prime 1381 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 .nil)))) (by decide +kernel)
private theorem p16573 : Nat.Prime 16573 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1381, 1)]) (.cons p2 (.cons p3 (.cons p1381 .nil))) (by decide +kernel)
private theorem p66293 : Nat.Prime 66293 :=
  certified_prime (a:=2) (f:=[(2, 2), (16573, 1)]) (.cons p2 (.cons p16573 .nil)) (by decide +kernel)
private theorem p397759 : Nat.Prime 397759 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (66293, 1)]) (.cons p2 (.cons p3 (.cons p66293 .nil))) (by decide +kernel)
private theorem p8948781983 : Nat.Prime 8948781983 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 1), (1607, 1), (397759, 1)]) (.cons p2 (.cons p7 (.cons p1607 (.cons p397759 .nil)))) (by decide +kernel)
private theorem row23648 : Covered 23648 23649 :=
  one (certified_pair (j:=23648) (d:=381) p8948781221 p8948781983 (by decide +kernel))
private theorem p2741 : Nat.Prime 2741 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (137, 1)]) (.cons p2 (.cons p5 (.cons p137 .nil))) (by decide +kernel)
private theorem p169943 : Nat.Prime 169943 :=
  certified_prime (a:=5) (f:=[(2, 1), (31, 1), (2741, 1)]) (.cons p2 (.cons p31 (.cons p2741 .nil))) (by decide +kernel)
private theorem p8949538267 : Nat.Prime 8949538267 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (67, 1), (131, 1), (169943, 1)]) (.cons p2 (.cons p3 (.cons p67 (.cons p131 (.cons p169943 .nil))))) (by decide +kernel)
private theorem p19626181 : Nat.Prime 19626181 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (83, 1), (563, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p83 (.cons p563 .nil)))))) (by decide +kernel)
private theorem p8949538537 : Nat.Prime 8949538537 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (3, 1), (19, 1), (19626181, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p19626181 .nil)))) (by decide +kernel)
private theorem row23649 : Covered 23649 23650 :=
  one (certified_pair (j:=23649) (d:=135) p8949538267 p8949538537 (by decide +kernel))
private theorem p4909 : Nat.Prime 4909 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (409, 1)]) (.cons p2 (.cons p3 (.cons p409 .nil))) (by decide +kernel)
private theorem p2399 : Nat.Prime 2399 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 1), (109, 1)]) (.cons p2 (.cons p11 (.cons p109 .nil))) (by decide +kernel)
private theorem p911621 : Nat.Prime 911621 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (19, 1), (2399, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p2399 .nil)))) (by decide +kernel)
private theorem p8950294979 : Nat.Prime 8950294979 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (4909, 1), (911621, 1)]) (.cons p2 (.cons p4909 (.cons p911621 .nil))) (by decide +kernel)
private theorem p1549 : Nat.Prime 1549 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (43, 1)]) (.cons p2 (.cons p3 (.cons p43 .nil))) (by decide +kernel)
private theorem p8950295489 : Nat.Prime 8950295489 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 6), (137, 1), (659, 1), (1549, 1)]) (.cons p2 (.cons p137 (.cons p659 (.cons p1549 .nil)))) (by decide +kernel)
private theorem row23650 : Covered 23650 23651 :=
  one (certified_pair (j:=23650) (d:=255) p8950294979 p8950295489 (by decide +kernel))
private theorem p16843 : Nat.Prime 16843 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (401, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p401 .nil)))) (by decide +kernel)
private theorem p1179011 : Nat.Prime 1179011 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (16843, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p16843 .nil)))) (by decide +kernel)
private theorem p8951051513 : Nat.Prime 8951051513 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (13, 1), (73, 1), (1179011, 1)]) (.cons p2 (.cons p13 (.cons p73 (.cons p1179011 .nil)))) (by decide +kernel)
private theorem p709 : Nat.Prime 709 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p59 .nil))) (by decide +kernel)
private theorem p4013 : Nat.Prime 4013 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (59, 1)]) (.cons p2 (.cons p17 (.cons p59 .nil))) (by decide +kernel)
private theorem p8951052683 : Nat.Prime 8951052683 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (11, 2), (13, 1), (709, 1), (4013, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p709 (.cons p4013 .nil))))) (by decide +kernel)
private theorem row23651 : Covered 23651 23652 :=
  one (certified_pair (j:=23651) (d:=585) p8951051513 p8951052683 (by decide +kernel))
private theorem p691 : Nat.Prime 691 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 .nil)))) (by decide +kernel)
private theorem p298513 : Nat.Prime 298513 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 3), (691, 1)]) (.cons p2 (.cons p3 (.cons p691 .nil))) (by decide +kernel)
private theorem p10149443 : Nat.Prime 10149443 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (298513, 1)]) (.cons p2 (.cons p17 (.cons p298513 .nil))) (by decide +kernel)
private theorem p8951808727 : Nat.Prime 8951808727 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (7, 2), (10149443, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p10149443 .nil)))) (by decide +kernel)
private theorem p4391 : Nat.Prime 4391 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (439, 1)]) (.cons p2 (.cons p5 (.cons p439 .nil))) (by decide +kernel)
private theorem p8783 : Nat.Prime 8783 :=
  certified_prime (a:=5) (f:=[(2, 1), (4391, 1)]) (.cons p2 (.cons p4391 .nil)) (by decide +kernel)
private theorem p16987 : Nat.Prime 16987 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (19, 1), (149, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p149 .nil)))) (by decide +kernel)
private theorem p8951809261 : Nat.Prime 8951809261 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (8783, 1), (16987, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p8783 (.cons p16987 .nil))))) (by decide +kernel)
private theorem row23652 : Covered 23652 23653 :=
  one (certified_pair (j:=23652) (d:=267) p8951808727 p8951809261 (by decide +kernel))
private theorem p8228461 : Nat.Prime 8228461 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (29, 1), (4729, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p4729 .nil))))) (by decide +kernel)
private theorem p1119070697 : Nat.Prime 1119070697 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (8228461, 1)]) (.cons p2 (.cons p17 (.cons p8228461 .nil))) (by decide +kernel)
private theorem p8952565577 : Nat.Prime 8952565577 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (1119070697, 1)]) (.cons p2 (.cons p1119070697 .nil)) (by decide +kernel)
private theorem p10457 : Nat.Prime 10457 :=
  certified_prime (a:=3) (f:=[(2, 3), (1307, 1)]) (.cons p2 (.cons p1307 .nil)) (by decide +kernel)
private theorem p250969 : Nat.Prime 250969 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (10457, 1)]) (.cons p2 (.cons p3 (.cons p10457 .nil))) (by decide +kernel)
private theorem p91352717 : Nat.Prime 91352717 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (13, 1), (250969, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p250969 .nil)))) (by decide +kernel)
private theorem p8952566267 : Nat.Prime 8952566267 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 2), (91352717, 1)]) (.cons p2 (.cons p7 (.cons p91352717 .nil))) (by decide +kernel)
private theorem row23653 : Covered 23653 23654 :=
  one (certified_pair (j:=23653) (d:=345) p8952565577 p8952566267 (by decide +kernel))
private theorem p179497 : Nat.Prime 179497 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 4), (277, 1)]) (.cons p2 (.cons p3 (.cons p277 .nil))) (by decide +kernel)
private theorem p717989 : Nat.Prime 717989 :=
  certified_prime (a:=2) (f:=[(2, 2), (179497, 1)]) (.cons p2 (.cons p179497 .nil)) (by decide +kernel)
private theorem p8953322831 : Nat.Prime 8953322831 :=
  certified_prime_with_fuel (fuel:=34) (a:=26) (f:=[(2, 1), (5, 1), (29, 1), (43, 1), (717989, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p43 (.cons p717989 .nil))))) (by decide +kernel)
private theorem p11953 : Nat.Prime 11953 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (83, 1)]) (.cons p2 (.cons p3 (.cons p83 .nil))) (by decide +kernel)
private theorem p8953322933 : Nat.Prime 8953322933 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (271, 1), (691, 1), (11953, 1)]) (.cons p2 (.cons p271 (.cons p691 (.cons p11953 .nil)))) (by decide +kernel)
private theorem row23654 : Covered 23654 23655 :=
  one (certified_pair (j:=23654) (d:=51) p8953322831 p8953322933 (by decide +kernel))
private theorem p839 : Nat.Prime 839 :=
  certified_prime (a:=11) (f:=[(2, 1), (419, 1)]) (.cons p2 (.cons p419 .nil)) (by decide +kernel)
private theorem p10069 : Nat.Prime 10069 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (839, 1)]) (.cons p2 (.cons p3 (.cons p839 .nil))) (by decide +kernel)
private theorem p497448877 : Nat.Prime 497448877 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (23, 1), (179, 1), (10069, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p179 (.cons p10069 .nil))))) (by decide +kernel)
private theorem p8954079787 : Nat.Prime 8954079787 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 2), (497448877, 1)]) (.cons p2 (.cons p3 (.cons p497448877 .nil))) (by decide +kernel)
private theorem p119771 : Nat.Prime 119771 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (7, 1), (29, 1), (59, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p29 (.cons p59 .nil))))) (by decide +kernel)
private theorem p8954079961 : Nat.Prime 8954079961 :=
  certified_prime_with_fuel (fuel:=34) (a:=33) (f:=[(2, 3), (3, 1), (5, 1), (7, 1), (89, 1), (119771, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p89 (.cons p119771 .nil)))))) (by decide +kernel)
private theorem row23655 : Covered 23655 23656 :=
  one (certified_pair (j:=23655) (d:=87) p8954079787 p8954079961 (by decide +kernel))
private theorem p2969 : Nat.Prime 2969 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (53, 1)]) (.cons p2 (.cons p7 (.cons p53 .nil))) (by decide +kernel)
private theorem p17137 : Nat.Prime 17137 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (7, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p8954836529 : Nat.Prime 8954836529 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (11, 1), (2969, 1), (17137, 1)]) (.cons p2 (.cons p11 (.cons p2969 (.cons p17137 .nil)))) (by decide +kernel)
private theorem p317 : Nat.Prime 317 :=
  certified_prime (a:=2) (f:=[(2, 2), (79, 1)]) (.cons p2 (.cons p79 .nil)) (by decide +kernel)
private theorem p14124349 : Nat.Prime 14124349 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 3), (7, 2), (17, 1), (157, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p157 .nil))))) (by decide +kernel)
private theorem p8954837267 : Nat.Prime 8954837267 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (317, 1), (14124349, 1)]) (.cons p2 (.cons p317 (.cons p14124349 .nil))) (by decide +kernel)
private theorem row23656 : Covered 23656 23657 :=
  one (certified_pair (j:=23656) (d:=369) p8954836529 p8954837267 (by decide +kernel))
private theorem p68311 : Nat.Prime 68311 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (5, 1), (11, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p23 .nil))))) (by decide +kernel)
private theorem p409867 : Nat.Prime 409867 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (68311, 1)]) (.cons p2 (.cons p3 (.cons p68311 .nil))) (by decide +kernel)
private theorem p8955593951 : Nat.Prime 8955593951 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 1), (5, 2), (19, 1), (23, 1), (409867, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p23 (.cons p409867 .nil))))) (by decide +kernel)
private theorem p3943 : Nat.Prime 3943 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (73, 1)]) (.cons p2 (.cons p3 (.cons p73 .nil))) (by decide +kernel)
private theorem p47317 : Nat.Prime 47317 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (3943, 1)]) (.cons p2 (.cons p3 (.cons p3943 .nil))) (by decide +kernel)
private theorem p8955593957 : Nat.Prime 8955593957 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (47317, 2)]) (.cons p2 (.cons p47317 .nil)) (by decide +kernel)
private theorem row23657 : Covered 23657 23658 :=
  one (certified_pair (j:=23657) (d:=3) p8955593951 p8955593957 (by decide +kernel))
private theorem p9283 : Nat.Prime 9283 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (13, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p17 .nil))))) (by decide +kernel)
private theorem p92831 : Nat.Prime 92831 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (9283, 1)]) (.cons p2 (.cons p5 (.cons p9283 .nil))) (by decide +kernel)
private theorem p556987 : Nat.Prime 556987 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (92831, 1)]) (.cons p2 (.cons p3 (.cons p92831 .nil))) (by decide +kernel)
private theorem p8956350961 : Nat.Prime 8956350961 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 4), (3, 1), (5, 1), (67, 1), (556987, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p67 (.cons p556987 .nil))))) (by decide +kernel)
private theorem p8737 : Nat.Prime 8737 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p170851 : Nat.Prime 170851 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 2), (17, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p67 .nil))))) (by decide +kernel)
private theorem p8956351123 : Nat.Prime 8956351123 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (8737, 1), (170851, 1)]) (.cons p2 (.cons p3 (.cons p8737 (.cons p170851 .nil)))) (by decide +kernel)
private theorem row23658 : Covered 23658 23659 :=
  one (certified_pair (j:=23658) (d:=81) p8956350961 p8956351123 (by decide +kernel))
private theorem p8957107721 : Nat.Prime 8957107721 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 1), (11, 1), (47, 1), (113, 1), (3833, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p47 (.cons p113 (.cons p3833 .nil)))))) (by decide +kernel)
private theorem p1249 : Nat.Prime 1249 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p17239 : Nat.Prime 17239 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (13, 2), (17, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 .nil)))) (by decide +kernel)
private theorem p344504177 : Nat.Prime 344504177 :=
  certified_prime (a:=3) (f:=[(2, 4), (1249, 1), (17239, 1)]) (.cons p2 (.cons p1249 (.cons p17239 .nil))) (by decide +kernel)
private theorem p8957108603 : Nat.Prime 8957108603 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (13, 1), (344504177, 1)]) (.cons p2 (.cons p13 (.cons p344504177 .nil))) (by decide +kernel)
private theorem row23659 : Covered 23659 23660 :=
  one (certified_pair (j:=23659) (d:=441) p8957107721 p8957108603 (by decide +kernel))
private theorem p8356217 : Nat.Prime 8356217 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (269, 1), (353, 1)]) (.cons p2 (.cons p11 (.cons p269 (.cons p353 .nil)))) (by decide +kernel)
private theorem p66849737 : Nat.Prime 66849737 :=
  certified_prime (a:=3) (f:=[(2, 3), (8356217, 1)]) (.cons p2 (.cons p8356217 .nil)) (by decide +kernel)
private theorem p8957864759 : Nat.Prime 8957864759 :=
  certified_prime_with_fuel (fuel:=34) (a:=14) (f:=[(2, 1), (67, 1), (66849737, 1)]) (.cons p2 (.cons p67 (.cons p66849737 .nil))) (by decide +kernel)
private theorem p677 : Nat.Prime 677 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 2)]) (.cons p2 (.cons p13 .nil)) (by decide +kernel)
private theorem p484733 : Nat.Prime 484733 :=
  certified_prime (a:=2) (f:=[(2, 2), (179, 1), (677, 1)]) (.cons p2 (.cons p179 (.cons p677 .nil))) (by decide +kernel)
private theorem p319923781 : Nat.Prime 319923781 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (11, 1), (484733, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p484733 .nil))))) (by decide +kernel)
private theorem p8957865869 : Nat.Prime 8957865869 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (319923781, 1)]) (.cons p2 (.cons p7 (.cons p319923781 .nil))) (by decide +kernel)
private theorem row23660 : Covered 23660 23661 :=
  one (certified_pair (j:=23660) (d:=555) p8957864759 p8957865869 (by decide +kernel))
private theorem p123397 : Nat.Prime 123397 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (13, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p113 .nil))))) (by decide +kernel)
private theorem p67868351 : Nat.Prime 67868351 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 2), (11, 1), (123397, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p123397 .nil)))) (by decide +kernel)
private theorem p8958622333 : Nat.Prime 8958622333 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (67868351, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p67868351 .nil)))) (by decide +kernel)
private theorem p3499 : Nat.Prime 3499 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p53 .nil)))) (by decide +kernel)
private theorem p8958622663 : Nat.Prime 8958622663 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (3, 2), (11, 1), (67, 1), (193, 1), (3499, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p67 (.cons p193 (.cons p3499 .nil)))))) (by decide +kernel)
private theorem row23661 : Covered 23661 23662 :=
  one (certified_pair (j:=23661) (d:=165) p8958622333 p8958622663 (by decide +kernel))
private theorem p8959378247 : Nat.Prime 8959378247 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 2), (13, 1), (37, 1), (71, 1), (2677, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p37 (.cons p71 (.cons p2677 .nil)))))) (by decide +kernel)
private theorem p36551 : Nat.Prime 36551 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (17, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p43 .nil)))) (by decide +kernel)
private theorem p223984529 : Nat.Prime 223984529 :=
  certified_prime (a:=3) (f:=[(2, 4), (383, 1), (36551, 1)]) (.cons p2 (.cons p383 (.cons p36551 .nil))) (by decide +kernel)
private theorem p447969059 : Nat.Prime 447969059 :=
  certified_prime (a:=2) (f:=[(2, 1), (223984529, 1)]) (.cons p2 (.cons p223984529 .nil)) (by decide +kernel)
private theorem p8959381181 : Nat.Prime 8959381181 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (447969059, 1)]) (.cons p2 (.cons p5 (.cons p447969059 .nil))) (by decide +kernel)
private theorem row23662 : Covered 23662 23663 :=
  one (certified_pair (j:=23662) (d:=1467) p8959378247 p8959381181 (by decide +kernel))
private theorem p5231 : Nat.Prime 5231 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (523, 1)]) (.cons p2 (.cons p5 (.cons p523 .nil))) (by decide +kernel)
private theorem p10463 : Nat.Prime 10463 :=
  certified_prime (a:=5) (f:=[(2, 1), (5231, 1)]) (.cons p2 (.cons p5231 .nil)) (by decide +kernel)
private theorem p214091 : Nat.Prime 214091 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (79, 1), (271, 1)]) (.cons p2 (.cons p5 (.cons p79 (.cons p271 .nil)))) (by decide +kernel)
private theorem p8960136533 : Nat.Prime 8960136533 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (10463, 1), (214091, 1)]) (.cons p2 (.cons p10463 (.cons p214091 .nil))) (by decide +kernel)
private theorem p4783 : Nat.Prime 4783 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (797, 1)]) (.cons p2 (.cons p3 (.cons p797 .nil))) (by decide +kernel)
private theorem p6043 : Nat.Prime 6043 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (19, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p53 .nil)))) (by decide +kernel)
private theorem p8960137391 : Nat.Prime 8960137391 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (31, 1), (4783, 1), (6043, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p4783 (.cons p6043 .nil))))) (by decide +kernel)
private theorem row23663 : Covered 23663 23664 :=
  one (certified_pair (j:=23663) (d:=429) p8960136533 p8960137391 (by decide +kernel))
private theorem p5051 : Nat.Prime 5051 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (101, 1)]) (.cons p2 (.cons p5 (.cons p101 .nil))) (by decide +kernel)
private theorem p606121 : Nat.Prime 606121 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (5051, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p5051 .nil)))) (by decide +kernel)
private theorem p13334663 : Nat.Prime 13334663 :=
  certified_prime (a:=10) (f:=[(2, 1), (11, 1), (606121, 1)]) (.cons p2 (.cons p11 (.cons p606121 .nil))) (by decide +kernel)
private theorem p26669327 : Nat.Prime 26669327 :=
  certified_prime (a:=5) (f:=[(2, 1), (13334663, 1)]) (.cons p2 (.cons p13334663 .nil)) (by decide +kernel)
private theorem p8960893873 : Nat.Prime 8960893873 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 4), (3, 1), (7, 1), (26669327, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p26669327 .nil)))) (by decide +kernel)
private theorem p617 : Nat.Prime 617 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (11, 1)]) (.cons p2 (.cons p7 (.cons p11 .nil))) (by decide +kernel)
private theorem p484111 : Nat.Prime 484111 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (5, 1), (11, 1), (163, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p163 .nil))))) (by decide +kernel)
private theorem p8960894611 : Nat.Prime 8960894611 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (617, 1), (484111, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p617 (.cons p484111 .nil))))) (by decide +kernel)
private theorem row23664 : Covered 23664 23665 :=
  one (certified_pair (j:=23664) (d:=369) p8960893873 p8960894611 (by decide +kernel))
private theorem p859 : Nat.Prime 859 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p5573 : Nat.Prime 5573 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (199, 1)]) (.cons p2 (.cons p7 (.cons p199 .nil))) (by decide +kernel)
private theorem p2240412877 : Nat.Prime 2240412877 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (13, 1), (859, 1), (5573, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p859 (.cons p5573 .nil))))) (by decide +kernel)
private theorem p8961651509 : Nat.Prime 8961651509 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (2240412877, 1)]) (.cons p2 (.cons p2240412877 .nil)) (by decide +kernel)
private theorem p661 : Nat.Prime 661 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p8961651599 : Nat.Prime 8961651599 :=
  certified_prime_with_fuel (fuel:=34) (a:=17) (f:=[(2, 1), (23, 1), (53, 1), (67, 1), (83, 1), (661, 1)]) (.cons p2 (.cons p23 (.cons p53 (.cons p67 (.cons p83 (.cons p661 .nil)))))) (by decide +kernel)
private theorem row23665 : Covered 23665 23666 :=
  one (certified_pair (j:=23665) (d:=45) p8961651509 p8961651599 (by decide +kernel))
private theorem p1783 : Nat.Prime 1783 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 4), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p171169 : Nat.Prime 171169 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (1783, 1)]) (.cons p2 (.cons p3 (.cons p1783 .nil))) (by decide +kernel)
private theorem p320086031 : Nat.Prime 320086031 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (11, 1), (17, 1), (171169, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p17 (.cons p171169 .nil))))) (by decide +kernel)
private theorem p640172063 : Nat.Prime 640172063 :=
  certified_prime (a:=5) (f:=[(2, 1), (320086031, 1)]) (.cons p2 (.cons p320086031 .nil)) (by decide +kernel)
private theorem p8962408883 : Nat.Prime 8962408883 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 1), (640172063, 1)]) (.cons p2 (.cons p7 (.cons p640172063 .nil))) (by decide +kernel)
private theorem p560150557 : Nat.Prime 560150557 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 3), (23, 1), (61, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 (.cons p61 (.cons p97 .nil)))))) (by decide +kernel)
private theorem p8962408913 : Nat.Prime 8962408913 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (560150557, 1)]) (.cons p2 (.cons p560150557 .nil)) (by decide +kernel)
private theorem row23666 : Covered 23666 23667 :=
  one (certified_pair (j:=23666) (d:=15) p8962408883 p8962408913 (by decide +kernel))
private theorem p19319 : Nat.Prime 19319 :=
  certified_prime (a:=11) (f:=[(2, 1), (13, 1), (743, 1)]) (.cons p2 (.cons p13 (.cons p743 .nil))) (by decide +kernel)
private theorem p38639 : Nat.Prime 38639 :=
  certified_prime (a:=29) (f:=[(2, 1), (19319, 1)]) (.cons p2 (.cons p19319 .nil)) (by decide +kernel)
private theorem p8963166109 : Nat.Prime 8963166109 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 2), (3, 1), (13, 1), (1487, 1), (38639, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p1487 (.cons p38639 .nil))))) (by decide +kernel)
private theorem p101977 : Nat.Prime 101977 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (7, 1), (607, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p607 .nil)))) (by decide +kernel)
private theorem p8963166439 : Nat.Prime 8963166439 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (3, 2), (19, 1), (257, 1), (101977, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p257 (.cons p101977 .nil))))) (by decide +kernel)
private theorem row23667 : Covered 23667 23668 :=
  one (certified_pair (j:=23667) (d:=165) p8963166109 p8963166439 (by decide +kernel))
private theorem p1871 : Nat.Prime 1871 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (11, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p17 .nil)))) (by decide +kernel)
private theorem p4481961791 : Nat.Prime 4481961791 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 1), (5, 1), (421, 1), (569, 1), (1871, 1)]) (.cons p2 (.cons p5 (.cons p421 (.cons p569 (.cons p1871 .nil))))) (by decide +kernel)
private theorem p8963923583 : Nat.Prime 8963923583 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (4481961791, 1)]) (.cons p2 (.cons p4481961791 .nil)) (by decide +kernel)
private theorem p6571 : Nat.Prime 6571 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p73 .nil)))) (by decide +kernel)
private theorem p315409 : Nat.Prime 315409 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (6571, 1)]) (.cons p2 (.cons p3 (.cons p6571 .nil))) (by decide +kernel)
private theorem p8963923781 : Nat.Prime 8963923781 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (7, 2), (29, 1), (315409, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p29 (.cons p315409 .nil))))) (by decide +kernel)
private theorem row23668 : Covered 23668 23669 :=
  one (certified_pair (j:=23668) (d:=99) p8963923583 p8963923781 (by decide +kernel))
private theorem p3011 : Nat.Prime 3011 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p43 .nil)))) (by decide +kernel)
private theorem p42533 : Nat.Prime 42533 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 3), (31, 1)]) (.cons p2 (.cons p7 (.cons p31 .nil))) (by decide +kernel)
private theorem p8964680411 : Nat.Prime 8964680411 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (3011, 1), (42533, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p3011 (.cons p42533 .nil))))) (by decide +kernel)
private theorem p1933 : Nat.Prime 1933 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 .nil)))) (by decide +kernel)
private theorem p647 : Nat.Prime 647 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (19, 1)]) (.cons p2 (.cons p17 (.cons p19 .nil))) (by decide +kernel)
private theorem p579713 : Nat.Prime 579713 :=
  certified_prime (a:=5) (f:=[(2, 7), (7, 1), (647, 1)]) (.cons p2 (.cons p7 (.cons p647 .nil))) (by decide +kernel)
private theorem p8964681833 : Nat.Prime 8964681833 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (1933, 1), (579713, 1)]) (.cons p2 (.cons p1933 (.cons p579713 .nil))) (by decide +kernel)
private theorem row23669 : Covered 23669 23670 :=
  one (certified_pair (j:=23669) (d:=711) p8964680411 p8964681833 (by decide +kernel))
private theorem p5433599 : Nat.Prime 5433599 :=
  certified_prime (a:=13) (f:=[(2, 1), (37, 1), (101, 1), (727, 1)]) (.cons p2 (.cons p37 (.cons p101 (.cons p727 .nil)))) (by decide +kernel)
private theorem p8965438351 : Nat.Prime 8965438351 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (11, 1), (5433599, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p5433599 .nil))))) (by decide +kernel)
private theorem p581869 : Nat.Prime 581869 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (7, 1), (2309, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p2309 .nil)))) (by decide +kernel)
private theorem p6982429 : Nat.Prime 6982429 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (581869, 1)]) (.cons p2 (.cons p3 (.cons p581869 .nil))) (by decide +kernel)
private theorem p8965438837 : Nat.Prime 8965438837 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (107, 1), (6982429, 1)]) (.cons p2 (.cons p3 (.cons p107 (.cons p6982429 .nil)))) (by decide +kernel)
private theorem row23670 : Covered 23670 23671 :=
  one (certified_pair (j:=23670) (d:=243) p8965438351 p8965438837 (by decide +kernel))
private theorem p1559 : Nat.Prime 1559 :=
  certified_prime (a:=19) (f:=[(2, 1), (19, 1), (41, 1)]) (.cons p2 (.cons p19 (.cons p41 .nil))) (by decide +kernel)
private theorem p3181 : Nat.Prime 3181 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (5, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p53 .nil)))) (by decide +kernel)
private theorem p8966195633 : Nat.Prime 8966195633 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (113, 1), (1559, 1), (3181, 1)]) (.cons p2 (.cons p113 (.cons p1559 (.cons p3181 .nil)))) (by decide +kernel)
private theorem p787 : Nat.Prime 787 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p131 .nil))) (by decide +kernel)
private theorem p2687 : Nat.Prime 2687 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (79, 1)]) (.cons p2 (.cons p17 (.cons p79 .nil))) (by decide +kernel)
private theorem p4483098281 : Nat.Prime 4483098281 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (53, 1), (787, 1), (2687, 1)]) (.cons p2 (.cons p5 (.cons p53 (.cons p787 (.cons p2687 .nil))))) (by decide +kernel)
private theorem p8966196563 : Nat.Prime 8966196563 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (4483098281, 1)]) (.cons p2 (.cons p4483098281 .nil)) (by decide +kernel)
private theorem row23671 : Covered 23671 23672 :=
  one (certified_pair (j:=23671) (d:=465) p8966195633 p8966196563 (by decide +kernel))
private theorem p1217 : Nat.Prime 1217 :=
  certified_prime (a:=3) (f:=[(2, 6), (19, 1)]) (.cons p2 (.cons p19 .nil)) (by decide +kernel)
private theorem p2971 : Nat.Prime 2971 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 3), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p8966953361 : Nat.Prime 8966953361 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 4), (5, 1), (31, 1), (1217, 1), (2971, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p1217 (.cons p2971 .nil))))) (by decide +kernel)
private theorem p6427 : Nat.Prime 6427 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (7, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p2570801 : Nat.Prime 2570801 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 2), (6427, 1)]) (.cons p2 (.cons p5 (.cons p6427 .nil))) (by decide +kernel)
private theorem p560434619 : Nat.Prime 560434619 :=
  certified_prime (a:=2) (f:=[(2, 1), (109, 1), (2570801, 1)]) (.cons p2 (.cons p109 (.cons p2570801 .nil))) (by decide +kernel)
private theorem p4483476953 : Nat.Prime 4483476953 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (560434619, 1)]) (.cons p2 (.cons p560434619 .nil)) (by decide +kernel)
private theorem p8966953907 : Nat.Prime 8966953907 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (4483476953, 1)]) (.cons p2 (.cons p4483476953 .nil)) (by decide +kernel)
private theorem row23672 : Covered 23672 23673 :=
  one (certified_pair (j:=23672) (d:=273) p8966953361 p8966953907 (by decide +kernel))
private theorem p4591 : Nat.Prime 4591 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 3), (5, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p17179523 : Nat.Prime 17179523 :=
  certified_prime (a:=2) (f:=[(2, 1), (1871, 1), (4591, 1)]) (.cons p2 (.cons p1871 (.cons p4591 .nil))) (by decide +kernel)
private theorem p8967711007 : Nat.Prime 8967711007 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (3, 2), (29, 1), (17179523, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p17179523 .nil)))) (by decide +kernel)
private theorem p6679 : Nat.Prime 6679 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (7, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p53 .nil)))) (by decide +kernel)
private theorem p80149 : Nat.Prime 80149 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (6679, 1)]) (.cons p2 (.cons p3 (.cons p6679 .nil))) (by decide +kernel)
private theorem p106758469 : Nat.Prime 106758469 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (37, 1), (80149, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p80149 .nil)))) (by decide +kernel)
private theorem p8967711397 : Nat.Prime 8967711397 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (106758469, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p106758469 .nil)))) (by decide +kernel)
private theorem row23673 : Covered 23673 23674 :=
  one (certified_pair (j:=23673) (d:=195) p8967711007 p8967711397 (by decide +kernel))
private theorem p88853 : Nat.Prime 88853 :=
  certified_prime (a:=2) (f:=[(2, 2), (97, 1), (229, 1)]) (.cons p2 (.cons p97 (.cons p229 .nil))) (by decide +kernel)
private theorem p5508887 : Nat.Prime 5508887 :=
  certified_prime (a:=5) (f:=[(2, 1), (31, 1), (88853, 1)]) (.cons p2 (.cons p31 (.cons p88853 .nil))) (by decide +kernel)
private theorem p8968468037 : Nat.Prime 8968468037 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (11, 1), (37, 1), (5508887, 1)]) (.cons p2 (.cons p11 (.cons p37 (.cons p5508887 .nil)))) (by decide +kernel)
private theorem p233 : Nat.Prime 233 :=
  certified_prime (a:=3) (f:=[(2, 3), (29, 1)]) (.cons p2 (.cons p29 .nil)) (by decide +kernel)
private theorem p1774529 : Nat.Prime 1774529 :=
  certified_prime (a:=3) (f:=[(2, 6), (7, 1), (17, 1), (233, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p233 .nil)))) (by decide +kernel)
private theorem p8968469567 : Nat.Prime 8968469567 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 1), (19, 2), (1774529, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p1774529 .nil)))) (by decide +kernel)
private theorem row23674 : Covered 23674 23675 :=
  one (certified_pair (j:=23674) (d:=765) p8968468037 p8968469567 (by decide +kernel))
private theorem p51031 : Nat.Prime 51031 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 6), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p510311 : Nat.Prime 510311 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (51031, 1)]) (.cons p2 (.cons p5 (.cons p51031 .nil))) (by decide +kernel)
private theorem p8969226137 : Nat.Prime 8969226137 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (13, 3), (510311, 1)]) (.cons p2 (.cons p13 (.cons p510311 .nil))) (by decide +kernel)
private theorem p10739 : Nat.Prime 10739 :=
  certified_prime (a:=6) (f:=[(2, 1), (7, 1), (13, 1), (59, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p59 .nil)))) (by decide +kernel)
private theorem p644341 : Nat.Prime 644341 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (10739, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p10739 .nil)))) (by decide +kernel)
private theorem p896922673 : Nat.Prime 896922673 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 1), (29, 1), (644341, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p644341 .nil)))) (by decide +kernel)
private theorem p8969226731 : Nat.Prime 8969226731 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (896922673, 1)]) (.cons p2 (.cons p5 (.cons p896922673 .nil))) (by decide +kernel)
private theorem row23675 : Covered 23675 23676 :=
  one (certified_pair (j:=23675) (d:=297) p8969226137 p8969226731 (by decide +kernel))
private theorem p5881 : Nat.Prime 5881 :=
  certified_prime (a:=31) (f:=[(2, 3), (3, 1), (5, 1), (7, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p8969983489 : Nat.Prime 8969983489 :=
  certified_prime_with_fuel (fuel:=34) (a:=17) (f:=[(2, 9), (3, 2), (331, 1), (5881, 1)]) (.cons p2 (.cons p3 (.cons p331 (.cons p5881 .nil)))) (by decide +kernel)
private theorem p1409 : Nat.Prime 1409 :=
  certified_prime (a:=3) (f:=[(2, 7), (11, 1)]) (.cons p2 (.cons p11 .nil)) (by decide +kernel)
private theorem p2819 : Nat.Prime 2819 :=
  certified_prime (a:=2) (f:=[(2, 1), (1409, 1)]) (.cons p2 (.cons p1409 .nil)) (by decide +kernel)
private theorem p1163 : Nat.Prime 1163 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (83, 1)]) (.cons p2 (.cons p7 (.cons p83 .nil))) (by decide +kernel)
private theorem p530329 : Nat.Prime 530329 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (19, 1), (1163, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p1163 .nil)))) (by decide +kernel)
private theorem p8969984707 : Nat.Prime 8969984707 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (2819, 1), (530329, 1)]) (.cons p2 (.cons p3 (.cons p2819 (.cons p530329 .nil)))) (by decide +kernel)
private theorem row23676 : Covered 23676 23677 :=
  one (certified_pair (j:=23676) (d:=609) p8969983489 p8969984707 (by decide +kernel))
private theorem p19081 : Nat.Prime 19081 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 2), (5, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p53 .nil)))) (by decide +kernel)
private theorem p8970741341 : Nat.Prime 8970741341 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (2137, 1), (19081, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p2137 (.cons p19081 .nil))))) (by decide +kernel)
private theorem p359 : Nat.Prime 359 :=
  certified_prime (a:=7) (f:=[(2, 1), (179, 1)]) (.cons p2 (.cons p179 .nil)) (by decide +kernel)
private theorem p719 : Nat.Prime 719 :=
  certified_prime (a:=11) (f:=[(2, 1), (359, 1)]) (.cons p2 (.cons p359 .nil)) (by decide +kernel)
private theorem p237271 : Nat.Prime 237271 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (719, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p719 .nil))))) (by decide +kernel)
private theorem p32268857 : Nat.Prime 32268857 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (237271, 1)]) (.cons p2 (.cons p17 (.cons p237271 .nil))) (by decide +kernel)
private theorem p8970742247 : Nat.Prime 8970742247 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (139, 1), (32268857, 1)]) (.cons p2 (.cons p139 (.cons p32268857 .nil))) (by decide +kernel)
private theorem row23677 : Covered 23677 23678 :=
  one (certified_pair (j:=23677) (d:=453) p8970741341 p8970742247 (by decide +kernel))
private theorem p239521 : Nat.Prime 239521 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 1), (5, 1), (499, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p499 .nil)))) (by decide +kernel)
private theorem p8971498577 : Nat.Prime 8971498577 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (2341, 1), (239521, 1)]) (.cons p2 (.cons p2341 (.cons p239521 .nil))) (by decide +kernel)
private theorem p2609 : Nat.Prime 2609 :=
  certified_prime (a:=3) (f:=[(2, 4), (163, 1)]) (.cons p2 (.cons p163 .nil)) (by decide +kernel)
private theorem p1719337 : Nat.Prime 1719337 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (71, 1), (1009, 1)]) (.cons p2 (.cons p3 (.cons p71 (.cons p1009 .nil)))) (by decide +kernel)
private theorem p8971500467 : Nat.Prime 8971500467 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (2609, 1), (1719337, 1)]) (.cons p2 (.cons p2609 (.cons p1719337 .nil))) (by decide +kernel)
private theorem row23678 : Covered 23678 23679 :=
  one (certified_pair (j:=23678) (d:=945) p8971498577 p8971500467 (by decide +kernel))
private theorem p331937 : Nat.Prime 331937 :=
  certified_prime (a:=3) (f:=[(2, 5), (11, 1), (23, 1), (41, 1)]) (.cons p2 (.cons p11 (.cons p23 (.cons p41 .nil)))) (by decide +kernel)
private theorem p8972257111 : Nat.Prime 8972257111 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (17, 1), (53, 1), (331937, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p53 (.cons p331937 .nil)))))) (by decide +kernel)
private theorem p2148529 : Nat.Prime 2148529 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 1), (17, 1), (2633, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p2633 .nil)))) (by decide +kernel)
private theorem p25782349 : Nat.Prime 25782349 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (2148529, 1)]) (.cons p2 (.cons p3 (.cons p2148529 .nil))) (by decide +kernel)
private theorem p8972257453 : Nat.Prime 8972257453 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (29, 1), (25782349, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p25782349 .nil)))) (by decide +kernel)
private theorem row23679 : Covered 23679 23680 :=
  one (certified_pair (j:=23679) (d:=171) p8972257111 p8972257453 (by decide +kernel))
private theorem p20231 : Nat.Prime 20231 :=
  certified_prime (a:=29) (f:=[(2, 1), (5, 1), (7, 1), (17, 2)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p55441 : Nat.Prime 55441 :=
  certified_prime (a:=38) (f:=[(2, 4), (3, 2), (5, 1), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 .nil))))) (by decide +kernel)
private theorem p8973014969 : Nat.Prime 8973014969 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (20231, 1), (55441, 1)]) (.cons p2 (.cons p20231 (.cons p55441 .nil))) (by decide +kernel)
private theorem p24623 : Nat.Prime 24623 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (947, 1)]) (.cons p2 (.cons p13 (.cons p947 .nil))) (by decide +kernel)
private theorem p1121626897 : Nat.Prime 1121626897 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (13, 1), (73, 1), (24623, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p73 (.cons p24623 .nil))))) (by decide +kernel)
private theorem p4486507589 : Nat.Prime 4486507589 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1121626897, 1)]) (.cons p2 (.cons p1121626897 .nil)) (by decide +kernel)
private theorem p8973015179 : Nat.Prime 8973015179 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (4486507589, 1)]) (.cons p2 (.cons p4486507589 .nil)) (by decide +kernel)
private theorem row23680 : Covered 23680 23681 :=
  one (certified_pair (j:=23680) (d:=105) p8973014969 p8973015179 (by decide +kernel))
private theorem p8273 : Nat.Prime 8273 :=
  certified_prime (a:=3) (f:=[(2, 4), (11, 1), (47, 1)]) (.cons p2 (.cons p11 (.cons p47 .nil))) (by decide +kernel)
private theorem p77479 : Nat.Prime 77479 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (37, 1), (349, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p349 .nil)))) (by decide +kernel)
private theorem p8973772739 : Nat.Prime 8973772739 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (8273, 1), (77479, 1)]) (.cons p2 (.cons p7 (.cons p8273 (.cons p77479 .nil)))) (by decide +kernel)
private theorem p2657 : Nat.Prime 2657 :=
  certified_prime (a:=3) (f:=[(2, 5), (83, 1)]) (.cons p2 (.cons p83 .nil)) (by decide +kernel)
private theorem p8973773057 : Nat.Prime 8973773057 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 8), (79, 1), (167, 1), (2657, 1)]) (.cons p2 (.cons p79 (.cons p167 (.cons p2657 .nil)))) (by decide +kernel)
private theorem row23681 : Covered 23681 23682 :=
  one (certified_pair (j:=23681) (d:=159) p8973772739 p8973773057 (by decide +kernel))
private theorem p4129 : Nat.Prime 4129 :=
  certified_prime (a:=13) (f:=[(2, 5), (3, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p43 .nil))) (by decide +kernel)
private theorem p7547 : Nat.Prime 7547 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 3), (11, 1)]) (.cons p2 (.cons p7 (.cons p11 .nil))) (by decide +kernel)
private theorem p747877513 : Nat.Prime 747877513 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (4129, 1), (7547, 1)]) (.cons p2 (.cons p3 (.cons p4129 (.cons p7547 .nil)))) (by decide +kernel)
private theorem p8974530157 : Nat.Prime 8974530157 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 2), (3, 1), (747877513, 1)]) (.cons p2 (.cons p3 (.cons p747877513 .nil))) (by decide +kernel)
private theorem p8974531351 : Nat.Prime 8974531351 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 3), (5, 2), (71, 1), (109, 1), (859, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p71 (.cons p109 (.cons p859 .nil)))))) (by decide +kernel)
private theorem row23682 : Covered 23682 23683 :=
  one (certified_pair (j:=23682) (d:=597) p8974530157 p8974531351 (by decide +kernel))
private theorem p8975288081 : Nat.Prime 8975288081 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (5, 1), (11, 1), (157, 1), (167, 1), (389, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p157 (.cons p167 (.cons p389 .nil)))))) (by decide +kernel)
private theorem p6451 : Nat.Prime 6451 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (43, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43 .nil)))) (by decide +kernel)
private theorem p63241 : Nat.Prime 63241 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (17, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p31 .nil))))) (by decide +kernel)
private theorem p8975289203 : Nat.Prime 8975289203 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (11, 1), (6451, 1), (63241, 1)]) (.cons p2 (.cons p11 (.cons p6451 (.cons p63241 .nil)))) (by decide +kernel)
private theorem row23683 : Covered 23683 23684 :=
  one (certified_pair (j:=23683) (d:=561) p8975288081 p8975289203 (by decide +kernel))
private theorem p1303 : Nat.Prime 1303 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (7, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 .nil)))) (by decide +kernel)
private theorem p90641 : Nat.Prime 90641 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (11, 1), (103, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p103 .nil)))) (by decide +kernel)
private theorem p181283 : Nat.Prime 181283 :=
  certified_prime (a:=2) (f:=[(2, 1), (90641, 1)]) (.cons p2 (.cons p90641 .nil)) (by decide +kernel)
private theorem p8976046463 : Nat.Prime 8976046463 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (19, 1), (1303, 1), (181283, 1)]) (.cons p2 (.cons p19 (.cons p1303 (.cons p181283 .nil)))) (by decide +kernel)
private theorem p1187 : Nat.Prime 1187 :=
  certified_prime (a:=2) (f:=[(2, 1), (593, 1)]) (.cons p2 (.cons p593 .nil)) (by decide +kernel)
private theorem p64114619 : Nat.Prime 64114619 :=
  certified_prime (a:=2) (f:=[(2, 1), (113, 1), (239, 1), (1187, 1)]) (.cons p2 (.cons p113 (.cons p239 (.cons p1187 .nil)))) (by decide +kernel)
private theorem p8976046661 : Nat.Prime 8976046661 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 2), (5, 1), (7, 1), (64114619, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p64114619 .nil)))) (by decide +kernel)
private theorem row23684 : Covered 23684 23685 :=
  one (certified_pair (j:=23684) (d:=99) p8976046463 p8976046661 (by decide +kernel))
private theorem p3415831 : Nat.Prime 3415831 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (11, 2), (941, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p941 .nil))))) (by decide +kernel)
private theorem p20494987 : Nat.Prime 20494987 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (3415831, 1)]) (.cons p2 (.cons p3 (.cons p3415831 .nil))) (by decide +kernel)
private theorem p8976804307 : Nat.Prime 8976804307 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (73, 1), (20494987, 1)]) (.cons p2 (.cons p3 (.cons p73 (.cons p20494987 .nil)))) (by decide +kernel)
private theorem p42943 : Nat.Prime 42943 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (421, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p421 .nil)))) (by decide +kernel)
private theorem p8976804721 : Nat.Prime 8976804721 :=
  certified_prime_with_fuel (fuel:=34) (a:=14) (f:=[(2, 4), (3, 1), (5, 1), (13, 1), (67, 1), (42943, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p67 (.cons p42943 .nil)))))) (by decide +kernel)
private theorem row23685 : Covered 23685 23686 :=
  one (certified_pair (j:=23685) (d:=207) p8976804307 p8976804721 (by decide +kernel))
private theorem p857 : Nat.Prime 857 :=
  certified_prime (a:=3) (f:=[(2, 3), (107, 1)]) (.cons p2 (.cons p107 .nil)) (by decide +kernel)
private theorem p16382413 : Nat.Prime 16382413 :=
  certified_prime (a:=13) (f:=[(2, 2), (3, 4), (59, 1), (857, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p857 .nil)))) (by decide +kernel)
private theorem p4488781163 : Nat.Prime 4488781163 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (137, 1), (16382413, 1)]) (.cons p2 (.cons p137 (.cons p16382413 .nil))) (by decide +kernel)
private theorem p8977562327 : Nat.Prime 8977562327 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (4488781163, 1)]) (.cons p2 (.cons p4488781163 .nil)) (by decide +kernel)
private theorem p1439 : Nat.Prime 1439 :=
  certified_prime (a:=7) (f:=[(2, 1), (719, 1)]) (.cons p2 (.cons p719 .nil)) (by decide +kernel)
private theorem p2879 : Nat.Prime 2879 :=
  certified_prime (a:=7) (f:=[(2, 1), (1439, 1)]) (.cons p2 (.cons p1439 .nil)) (by decide +kernel)
private theorem p779573 : Nat.Prime 779573 :=
  certified_prime (a:=2) (f:=[(2, 2), (79, 1), (2467, 1)]) (.cons p2 (.cons p79 (.cons p2467 .nil))) (by decide +kernel)
private theorem p8977562669 : Nat.Prime 8977562669 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (2879, 1), (779573, 1)]) (.cons p2 (.cons p2879 (.cons p779573 .nil))) (by decide +kernel)
private theorem row23686 : Covered 23686 23687 :=
  one (certified_pair (j:=23686) (d:=171) p8977562327 p8977562669 (by decide +kernel))
private theorem p6459223 : Nat.Prime 6459223 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (11, 2), (31, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p31 (.cons p41 .nil)))))) (by decide +kernel)
private theorem p8978319971 : Nat.Prime 8978319971 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (139, 1), (6459223, 1)]) (.cons p2 (.cons p5 (.cons p139 (.cons p6459223 .nil)))) (by decide +kernel)
private theorem p1035323 : Nat.Prime 1035323 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (71, 1), (317, 1)]) (.cons p2 (.cons p23 (.cons p71 (.cons p317 .nil)))) (by decide +kernel)
private theorem p8978321057 : Nat.Prime 8978321057 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (271, 1), (1035323, 1)]) (.cons p2 (.cons p271 (.cons p1035323 .nil))) (by decide +kernel)
private theorem row23687 : Covered 23687 23688 :=
  one (certified_pair (j:=23687) (d:=543) p8978319971 p8978321057 (by decide +kernel))
private theorem p4219 : Nat.Prime 4219 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (19, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p37 .nil)))) (by decide +kernel)
private theorem p8979078313 : Nat.Prime 8979078313 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (3, 3), (59, 1), (167, 1), (4219, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p167 (.cons p4219 .nil))))) (by decide +kernel)
private theorem p1279 : Nat.Prime 1279 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (71, 1)]) (.cons p2 (.cons p3 (.cons p71 .nil))) (by decide +kernel)
private theorem p8979078811 : Nat.Prime 8979078811 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (47, 1), (383, 1), (1279, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p47 (.cons p383 (.cons p1279 .nil))))))) (by decide +kernel)
private theorem row23688 : Covered 23688 23689 :=
  one (certified_pair (j:=23688) (d:=249) p8979078313 p8979078811 (by decide +kernel))
private theorem p5281 : Nat.Prime 5281 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p411919 : Nat.Prime 411919 :=
  certified_prime (a:=23) (f:=[(2, 1), (3, 1), (13, 1), (5281, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p5281 .nil)))) (by decide +kernel)
private theorem p4119191 : Nat.Prime 4119191 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (411919, 1)]) (.cons p2 (.cons p5 (.cons p411919 .nil))) (by decide +kernel)
private theorem p8979836381 : Nat.Prime 8979836381 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (109, 1), (4119191, 1)]) (.cons p2 (.cons p5 (.cons p109 (.cons p4119191 .nil)))) (by decide +kernel)
private theorem p310721 : Nat.Prime 310721 :=
  certified_prime (a:=6) (f:=[(2, 6), (5, 1), (971, 1)]) (.cons p2 (.cons p5 (.cons p971 .nil))) (by decide +kernel)
private theorem p4489918451 : Nat.Prime 4489918451 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 2), (17, 2), (310721, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p310721 .nil)))) (by decide +kernel)
private theorem p8979836903 : Nat.Prime 8979836903 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (4489918451, 1)]) (.cons p2 (.cons p4489918451 .nil)) (by decide +kernel)
private theorem row23689 : Covered 23689 23690 :=
  one (certified_pair (j:=23689) (d:=261) p8979836381 p8979836903 (by decide +kernel))
private theorem p10903 : Nat.Prime 10903 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (23, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p79 .nil)))) (by decide +kernel)
private theorem p785017 : Nat.Prime 785017 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (10903, 1)]) (.cons p2 (.cons p3 (.cons p10903 .nil))) (by decide +kernel)
private theorem p8980594481 : Nat.Prime 8980594481 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (5, 1), (11, 1), (13, 1), (785017, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p13 (.cons p785017 .nil))))) (by decide +kernel)
private theorem p23027 : Nat.Prime 23027 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (397, 1)]) (.cons p2 (.cons p29 (.cons p397 .nil))) (by decide +kernel)
private theorem p138163 : Nat.Prime 138163 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23027, 1)]) (.cons p2 (.cons p3 (.cons p23027 .nil))) (by decide +kernel)
private theorem p345407501 : Nat.Prime 345407501 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 4), (138163, 1)]) (.cons p2 (.cons p5 (.cons p138163 .nil))) (by decide +kernel)
private theorem p8980595027 : Nat.Prime 8980595027 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (13, 1), (345407501, 1)]) (.cons p2 (.cons p13 (.cons p345407501 .nil))) (by decide +kernel)
private theorem row23690 : Covered 23690 23691 :=
  one (certified_pair (j:=23690) (d:=273) p8980594481 p8980595027 (by decide +kernel))
private theorem p126001 : Nat.Prime 126001 :=
  certified_prime (a:=22) (f:=[(2, 4), (3, 2), (5, 3), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p7560061 : Nat.Prime 7560061 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (126001, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p126001 .nil)))) (by decide +kernel)
private theorem p8981352469 : Nat.Prime 8981352469 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 2), (3, 3), (11, 1), (7560061, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p7560061 .nil)))) (by decide +kernel)
private theorem p347 : Nat.Prime 347 :=
  certified_prime (a:=2) (f:=[(2, 1), (173, 1)]) (.cons p2 (.cons p173 .nil)) (by decide +kernel)
private theorem p131861 : Nat.Prime 131861 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (19, 1), (347, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p347 .nil)))) (by decide +kernel)
private theorem p263723 : Nat.Prime 263723 :=
  certified_prime (a:=2) (f:=[(2, 1), (131861, 1)]) (.cons p2 (.cons p131861 .nil)) (by decide +kernel)
private theorem p3164677 : Nat.Prime 3164677 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (263723, 1)]) (.cons p2 (.cons p3 (.cons p263723 .nil))) (by decide +kernel)
private theorem p8981353327 : Nat.Prime 8981353327 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (3, 1), (11, 1), (43, 1), (3164677, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p43 (.cons p3164677 .nil))))) (by decide +kernel)
private theorem row23691 : Covered 23691 23692 :=
  one (certified_pair (j:=23691) (d:=429) p8981352469 p8981353327 (by decide +kernel))
private theorem p6917 : Nat.Prime 6917 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (13, 1), (19, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p19 .nil)))) (by decide +kernel)
private theorem p511859 : Nat.Prime 511859 :=
  certified_prime (a:=2) (f:=[(2, 1), (37, 1), (6917, 1)]) (.cons p2 (.cons p37 (.cons p6917 .nil))) (by decide +kernel)
private theorem p1023719 : Nat.Prime 1023719 :=
  certified_prime (a:=7) (f:=[(2, 1), (511859, 1)]) (.cons p2 (.cons p511859 .nil)) (by decide +kernel)
private theorem p8982110507 : Nat.Prime 8982110507 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (41, 1), (107, 1), (1023719, 1)]) (.cons p2 (.cons p41 (.cons p107 (.cons p1023719 .nil)))) (by decide +kernel)
private theorem p12653 : Nat.Prime 12653 :=
  certified_prime (a:=2) (f:=[(2, 2), (3163, 1)]) (.cons p2 (.cons p3163 .nil)) (by decide +kernel)
private theorem p467 : Nat.Prime 467 :=
  certified_prime (a:=2) (f:=[(2, 1), (233, 1)]) (.cons p2 (.cons p233 .nil)) (by decide +kernel)
private theorem p17747 : Nat.Prime 17747 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (467, 1)]) (.cons p2 (.cons p19 (.cons p467 .nil))) (by decide +kernel)
private theorem p8982111641 : Nat.Prime 8982111641 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 3), (5, 1), (12653, 1), (17747, 1)]) (.cons p2 (.cons p5 (.cons p12653 (.cons p17747 .nil)))) (by decide +kernel)
private theorem row23692 : Covered 23692 23693 :=
  one (certified_pair (j:=23692) (d:=567) p8982110507 p8982111641 (by decide +kernel))
private theorem p25609 : Nat.Prime 25609 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (11, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p97 .nil)))) (by decide +kernel)
private theorem p8982868931 : Nat.Prime 8982868931 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (5011, 1), (25609, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p5011 (.cons p25609 .nil))))) (by decide +kernel)
private theorem p8982869633 : Nat.Prime 8982869633 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 7), (11, 2), (17, 1), (109, 1), (313, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p109 (.cons p313 .nil))))) (by decide +kernel)
private theorem row23693 : Covered 23693 23694 :=
  one (certified_pair (j:=23693) (d:=351) p8982868931 p8982869633 (by decide +kernel))
private theorem p1777 : Nat.Prime 1777 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p37 .nil))) (by decide +kernel)
private theorem p10663 : Nat.Prime 10663 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1777, 1)]) (.cons p2 (.cons p3 (.cons p1777 .nil))) (by decide +kernel)
private theorem p170609 : Nat.Prime 170609 :=
  certified_prime (a:=3) (f:=[(2, 4), (10663, 1)]) (.cons p2 (.cons p10663 .nil)) (by decide +kernel)
private theorem p341219 : Nat.Prime 341219 :=
  certified_prime (a:=2) (f:=[(2, 1), (170609, 1)]) (.cons p2 (.cons p170609 .nil)) (by decide +kernel)
private theorem p682439 : Nat.Prime 682439 :=
  certified_prime (a:=7) (f:=[(2, 1), (341219, 1)]) (.cons p2 (.cons p341219 .nil)) (by decide +kernel)
private theorem p8983626997 : Nat.Prime 8983626997 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (1097, 1), (682439, 1)]) (.cons p2 (.cons p3 (.cons p1097 (.cons p682439 .nil)))) (by decide +kernel)
private theorem p38873 : Nat.Prime 38873 :=
  certified_prime (a:=3) (f:=[(2, 3), (43, 1), (113, 1)]) (.cons p2 (.cons p43 (.cons p113 .nil))) (by decide +kernel)
private theorem p8983628047 : Nat.Prime 8983628047 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (37, 1), (347, 1), (38873, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p347 (.cons p38873 .nil))))) (by decide +kernel)
private theorem row23694 : Covered 23694 23695 :=
  one (certified_pair (j:=23694) (d:=525) p8983626997 p8983628047 (by decide +kernel))
private theorem p13009 : Nat.Prime 13009 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (271, 1)]) (.cons p2 (.cons p3 (.cons p271 .nil))) (by decide +kernel)
private theorem p156109 : Nat.Prime 156109 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13009, 1)]) (.cons p2 (.cons p3 (.cons p13009 .nil))) (by decide +kernel)
private theorem p374349383 : Nat.Prime 374349383 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (109, 1), (156109, 1)]) (.cons p2 (.cons p11 (.cons p109 (.cons p156109 .nil)))) (by decide +kernel)
private theorem p2246096299 : Nat.Prime 2246096299 :=
  certified_prime (a:=17) (f:=[(2, 1), (3, 1), (374349383, 1)]) (.cons p2 (.cons p3 (.cons p374349383 .nil))) (by decide +kernel)
private theorem p8984385197 : Nat.Prime 8984385197 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (2246096299, 1)]) (.cons p2 (.cons p2246096299 .nil)) (by decide +kernel)
private theorem p1624663 : Nat.Prime 1624663 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (13, 1), (53, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p53 (.cons p131 .nil))))) (by decide +kernel)
private theorem p8984386391 : Nat.Prime 8984386391 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (79, 1), (1624663, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p79 (.cons p1624663 .nil))))) (by decide +kernel)
private theorem row23695 : Covered 23695 23696 :=
  one (certified_pair (j:=23695) (d:=597) p8984385197 p8984386391 (by decide +kernel))
private theorem p3583 : Nat.Prime 3583 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (199, 1)]) (.cons p2 (.cons p3 (.cons p199 .nil))) (by decide +kernel)
private theorem p795427 : Nat.Prime 795427 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (37, 1), (3583, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p3583 .nil)))) (by decide +kernel)
private theorem p8985143393 : Nat.Prime 8985143393 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (353, 1), (795427, 1)]) (.cons p2 (.cons p353 (.cons p795427 .nil))) (by decide +kernel)
private theorem p503 : Nat.Prime 503 :=
  certified_prime (a:=5) (f:=[(2, 1), (251, 1)]) (.cons p2 (.cons p251 .nil)) (by decide +kernel)
private theorem p6037 : Nat.Prime 6037 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (503, 1)]) (.cons p2 (.cons p3 (.cons p503 .nil))) (by decide +kernel)
private theorem p8985144803 : Nat.Prime 8985144803 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (19, 1), (53, 1), (739, 1), (6037, 1)]) (.cons p2 (.cons p19 (.cons p53 (.cons p739 (.cons p6037 .nil))))) (by decide +kernel)
private theorem row23696 : Covered 23696 23697 :=
  one (certified_pair (j:=23696) (d:=705) p8985143393 p8985144803 (by decide +kernel))
private theorem p8985901537 : Nat.Prime 8985901537 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 5), (3, 4), (53, 1), (149, 1), (439, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p149 (.cons p439 .nil))))) (by decide +kernel)
private theorem p714869 : Nat.Prime 714869 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (11, 2), (211, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p211 .nil)))) (by decide +kernel)
private theorem p8985903331 : Nat.Prime 8985903331 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 1), (3, 1), (5, 1), (419, 1), (714869, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p419 (.cons p714869 .nil))))) (by decide +kernel)
private theorem row23697 : Covered 23697 23698 :=
  one (certified_pair (j:=23697) (d:=897) p8985901537 p8985903331 (by decide +kernel))
private theorem p35069 : Nat.Prime 35069 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (797, 1)]) (.cons p2 (.cons p11 (.cons p797 .nil))) (by decide +kernel)
private theorem p490967 : Nat.Prime 490967 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (35069, 1)]) (.cons p2 (.cons p7 (.cons p35069 .nil))) (by decide +kernel)
private theorem p12765143 : Nat.Prime 12765143 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (490967, 1)]) (.cons p2 (.cons p13 (.cons p490967 .nil))) (by decide +kernel)
private theorem p8986660673 : Nat.Prime 8986660673 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 6), (11, 1), (12765143, 1)]) (.cons p2 (.cons p11 (.cons p12765143 .nil))) (by decide +kernel)
private theorem p1427 : Nat.Prime 1427 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (31, 1)]) (.cons p2 (.cons p23 (.cons p31 .nil))) (by decide +kernel)
private theorem p8986660931 : Nat.Prime 8986660931 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (13, 1), (193, 1), (251, 1), (1427, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p193 (.cons p251 (.cons p1427 .nil)))))) (by decide +kernel)
private theorem row23698 : Covered 23698 23699 :=
  one (certified_pair (j:=23698) (d:=129) p8986660673 p8986660931 (by decide +kernel))
private theorem p117883 : Nat.Prime 117883 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (37, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p59 .nil)))) (by decide +kernel)
private theorem p471533 : Nat.Prime 471533 :=
  certified_prime (a:=2) (f:=[(2, 2), (117883, 1)]) (.cons p2 (.cons p117883 .nil)) (by decide +kernel)
private theorem p4493709491 : Nat.Prime 4493709491 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (953, 1), (471533, 1)]) (.cons p2 (.cons p5 (.cons p953 (.cons p471533 .nil)))) (by decide +kernel)
private theorem p8987418983 : Nat.Prime 8987418983 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (4493709491, 1)]) (.cons p2 (.cons p4493709491 .nil)) (by decide +kernel)
private theorem p487 : Nat.Prime 487 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 5)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p683 : Nat.Prime 683 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (31, 1)]) (.cons p2 (.cons p11 (.cons p31 .nil))) (by decide +kernel)
private theorem p8987419421 : Nat.Prime 8987419421 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 2), (5, 1), (7, 1), (193, 1), (487, 1), (683, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p193 (.cons p487 (.cons p683 .nil)))))) (by decide +kernel)
private theorem row23699 : Covered 23699 23700 :=
  one (certified_pair (j:=23699) (d:=219) p8987418983 p8987419421 (by decide +kernel))
private theorem p823 : Nat.Prime 823 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p137 .nil))) (by decide +kernel)
private theorem p4027 : Nat.Prime 4027 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p61 .nil)))) (by decide +kernel)
private theorem p910103 : Nat.Prime 910103 :=
  certified_prime (a:=5) (f:=[(2, 1), (113, 1), (4027, 1)]) (.cons p2 (.cons p113 (.cons p4027 .nil))) (by decide +kernel)
private theorem p8988177229 : Nat.Prime 8988177229 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (823, 1), (910103, 1)]) (.cons p2 (.cons p3 (.cons p823 (.cons p910103 .nil)))) (by decide +kernel)
private theorem p1433 : Nat.Prime 1433 :=
  certified_prime (a:=3) (f:=[(2, 3), (179, 1)]) (.cons p2 (.cons p179 .nil)) (by decide +kernel)
private theorem p11263381 : Nat.Prime 11263381 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (131, 1), (1433, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p131 (.cons p1433 .nil))))) (by decide +kernel)
private theorem p8988178039 : Nat.Prime 8988178039 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (19, 1), (11263381, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p11263381 .nil))))) (by decide +kernel)
private theorem row23700 : Covered 23700 23701 :=
  one (certified_pair (j:=23700) (d:=405) p8988177229 p8988178039 (by decide +kernel))
private theorem p37768639 : Nat.Prime 37768639 :=
  certified_prime (a:=15) (f:=[(2, 1), (3, 1), (37, 1), (61, 1), (2789, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p61 (.cons p2789 .nil))))) (by decide +kernel)
private theorem p8988936083 : Nat.Prime 8988936083 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (17, 1), (37768639, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p37768639 .nil)))) (by decide +kernel)
private theorem p43216039 : Nat.Prime 43216039 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (439, 1), (1823, 1)]) (.cons p2 (.cons p3 (.cons p439 (.cons p1823 .nil)))) (by decide +kernel)
private theorem p8988936113 : Nat.Prime 8988936113 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (13, 1), (43216039, 1)]) (.cons p2 (.cons p13 (.cons p43216039 .nil))) (by decide +kernel)
private theorem row23701 : Covered 23701 23702 :=
  one (certified_pair (j:=23701) (d:=15) p8988936083 p8988936113 (by decide +kernel))
private theorem p5923 : Nat.Prime 5923 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p47 .nil)))) (by decide +kernel)
private theorem p4406713 : Nat.Prime 4406713 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (31, 1), (5923, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p5923 .nil)))) (by decide +kernel)
private theorem p898969453 : Nat.Prime 898969453 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (17, 1), (4406713, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p4406713 .nil)))) (by decide +kernel)
private theorem p8989694531 : Nat.Prime 8989694531 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (898969453, 1)]) (.cons p2 (.cons p5 (.cons p898969453 .nil))) (by decide +kernel)
private theorem p2861 : Nat.Prime 2861 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p434873 : Nat.Prime 434873 :=
  certified_prime (a:=3) (f:=[(2, 3), (19, 1), (2861, 1)]) (.cons p2 (.cons p19 (.cons p2861 .nil))) (by decide +kernel)
private theorem p8989694657 : Nat.Prime 8989694657 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 6), (17, 1), (19, 1), (434873, 1)]) (.cons p2 (.cons p17 (.cons p19 (.cons p434873 .nil)))) (by decide +kernel)
private theorem row23702 : Covered 23702 23703 :=
  one (certified_pair (j:=23702) (d:=63) p8989694531 p8989694657 (by decide +kernel))
private theorem p2663 : Nat.Prime 2663 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 3)]) (.cons p2 (.cons p11 .nil)) (by decide +kernel)
private theorem p13397 : Nat.Prime 13397 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (197, 1)]) (.cons p2 (.cons p17 (.cons p197 .nil))) (by decide +kernel)
private theorem p187559 : Nat.Prime 187559 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (13397, 1)]) (.cons p2 (.cons p7 (.cons p13397 .nil))) (by decide +kernel)
private theorem p8990453107 : Nat.Prime 8990453107 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (3, 2), (2663, 1), (187559, 1)]) (.cons p2 (.cons p3 (.cons p2663 (.cons p187559 .nil)))) (by decide +kernel)
private theorem p14669 : Nat.Prime 14669 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (193, 1)]) (.cons p2 (.cons p19 (.cons p193 .nil))) (by decide +kernel)
private theorem p29339 : Nat.Prime 29339 :=
  certified_prime (a:=2) (f:=[(2, 1), (14669, 1)]) (.cons p2 (.cons p14669 .nil)) (by decide +kernel)
private theorem p234713 : Nat.Prime 234713 :=
  certified_prime (a:=3) (f:=[(2, 3), (29339, 1)]) (.cons p2 (.cons p29339 .nil)) (by decide +kernel)
private theorem p1408279 : Nat.Prime 1408279 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (234713, 1)]) (.cons p2 (.cons p3 (.cons p234713 .nil))) (by decide +kernel)
private theorem p8990453137 : Nat.Prime 8990453137 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 4), (3, 1), (7, 1), (19, 1), (1408279, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p1408279 .nil))))) (by decide +kernel)
private theorem row23703 : Covered 23703 23704 :=
  one (certified_pair (j:=23703) (d:=15) p8990453107 p8990453137 (by decide +kernel))
private theorem p276823 : Nat.Prime 276823 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (13, 3)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p77510441 : Nat.Prime 77510441 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (7, 1), (276823, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p276823 .nil)))) (by decide +kernel)
private theorem p8991211157 : Nat.Prime 8991211157 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (29, 1), (77510441, 1)]) (.cons p2 (.cons p29 (.cons p77510441 .nil))) (by decide +kernel)
private theorem p35201 : Nat.Prime 35201 :=
  certified_prime (a:=3) (f:=[(2, 7), (5, 2), (11, 1)]) (.cons p2 (.cons p5 (.cons p11 .nil))) (by decide +kernel)
private theorem p281609 : Nat.Prime 281609 :=
  certified_prime (a:=3) (f:=[(2, 3), (35201, 1)]) (.cons p2 (.cons p35201 .nil)) (by decide +kernel)
private theorem p172907927 : Nat.Prime 172907927 :=
  certified_prime (a:=5) (f:=[(2, 1), (307, 1), (281609, 1)]) (.cons p2 (.cons p307 (.cons p281609 .nil))) (by decide +kernel)
private theorem p4495606103 : Nat.Prime 4495606103 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (13, 1), (172907927, 1)]) (.cons p2 (.cons p13 (.cons p172907927 .nil))) (by decide +kernel)
private theorem p8991212207 : Nat.Prime 8991212207 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (4495606103, 1)]) (.cons p2 (.cons p4495606103 .nil)) (by decide +kernel)
private theorem row23704 : Covered 23704 23705 :=
  one (certified_pair (j:=23704) (d:=525) p8991211157 p8991212207 (by decide +kernel))
private theorem p1327 : Nat.Prime 1327 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 .nil)))) (by decide +kernel)
private theorem p16447 : Nat.Prime 16447 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (2741, 1)]) (.cons p2 (.cons p3 (.cons p2741 .nil))) (by decide +kernel)
private theorem p8991969629 : Nat.Prime 8991969629 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (103, 1), (1327, 1), (16447, 1)]) (.cons p2 (.cons p103 (.cons p1327 (.cons p16447 .nil)))) (by decide +kernel)
private theorem p34939 : Nat.Prime 34939 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (647, 1)]) (.cons p2 (.cons p3 (.cons p647 .nil))) (by decide +kernel)
private theorem p8991970919 : Nat.Prime 8991970919 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (7, 1), (31, 1), (593, 1), (34939, 1)]) (.cons p2 (.cons p7 (.cons p31 (.cons p593 (.cons p34939 .nil))))) (by decide +kernel)
private theorem row23705 : Covered 23705 23706 :=
  one (certified_pair (j:=23705) (d:=645) p8991969629 p8991970919 (by decide +kernel))
private theorem p7573 : Nat.Prime 7573 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (631, 1)]) (.cons p2 (.cons p3 (.cons p631 .nil))) (by decide +kernel)
private theorem p2620259 : Nat.Prime 2620259 :=
  certified_prime (a:=2) (f:=[(2, 1), (173, 1), (7573, 1)]) (.cons p2 (.cons p173 (.cons p7573 .nil))) (by decide +kernel)
private theorem p8992728889 : Nat.Prime 8992728889 :=
  certified_prime_with_fuel (fuel:=34) (a:=29) (f:=[(2, 3), (3, 1), (11, 1), (13, 1), (2620259, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p2620259 .nil))))) (by decide +kernel)
private theorem p2069 : Nat.Prime 2069 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (47, 1)]) (.cons p2 (.cons p11 (.cons p47 .nil))) (by decide +kernel)
private theorem p3629027 : Nat.Prime 3629027 :=
  certified_prime (a:=2) (f:=[(2, 1), (877, 1), (2069, 1)]) (.cons p2 (.cons p877 (.cons p2069 .nil))) (by decide +kernel)
private theorem p8992728907 : Nat.Prime 8992728907 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (59, 1), (3629027, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p59 (.cons p3629027 .nil))))) (by decide +kernel)
private theorem row23706 : Covered 23706 23707 :=
  one (certified_pair (j:=23706) (d:=9) p8992728889 p8992728907 (by decide +kernel))
private theorem p5657 : Nat.Prime 5657 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (101, 1)]) (.cons p2 (.cons p7 (.cons p101 .nil))) (by decide +kernel)
private theorem p9463 : Nat.Prime 9463 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (19, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p83 .nil)))) (by decide +kernel)
private theorem p113557 : Nat.Prime 113557 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (9463, 1)]) (.cons p2 (.cons p3 (.cons p9463 .nil))) (by decide +kernel)
private theorem p8993487287 : Nat.Prime 8993487287 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 1), (5657, 1), (113557, 1)]) (.cons p2 (.cons p7 (.cons p5657 (.cons p113557 .nil)))) (by decide +kernel)
private theorem p217339 : Nat.Prime 217339 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (37, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p37 (.cons p89 .nil))))) (by decide +kernel)
private theorem p8993487821 : Nat.Prime 8993487821 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (2069, 1), (217339, 1)]) (.cons p2 (.cons p5 (.cons p2069 (.cons p217339 .nil)))) (by decide +kernel)
private theorem row23707 : Covered 23707 23708 :=
  one (certified_pair (j:=23707) (d:=267) p8993487287 p8993487821 (by decide +kernel))
private theorem p109579 : Nat.Prime 109579 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (2609, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p2609 .nil)))) (by decide +kernel)
private theorem p5917267 : Nat.Prime 5917267 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (109579, 1)]) (.cons p2 (.cons p3 (.cons p109579 .nil))) (by decide +kernel)
private theorem p23669069 : Nat.Prime 23669069 :=
  certified_prime (a:=2) (f:=[(2, 2), (5917267, 1)]) (.cons p2 (.cons p5917267 .nil)) (by decide +kernel)
private theorem p8994246221 : Nat.Prime 8994246221 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (19, 1), (23669069, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p23669069 .nil)))) (by decide +kernel)
private theorem p1873 : Nat.Prime 1873 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p44953 : Nat.Prime 44953 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (1873, 1)]) (.cons p2 (.cons p3 (.cons p1873 .nil))) (by decide +kernel)
private theorem p179813 : Nat.Prime 179813 :=
  certified_prime (a:=2) (f:=[(2, 2), (44953, 1)]) (.cons p2 (.cons p44953 .nil)) (by decide +kernel)
private theorem p4497123131 : Nat.Prime 4497123131 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (41, 1), (61, 1), (179813, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p61 (.cons p179813 .nil))))) (by decide +kernel)
private theorem p8994246263 : Nat.Prime 8994246263 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (4497123131, 1)]) (.cons p2 (.cons p4497123131 .nil)) (by decide +kernel)
private theorem row23708 : Covered 23708 23709 :=
  one (certified_pair (j:=23708) (d:=21) p8994246221 p8994246263 (by decide +kernel))
private theorem p624133 : Nat.Prime 624133 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (5779, 1)]) (.cons p2 (.cons p3 (.cons p5779 .nil))) (by decide +kernel)
private theorem p8995004797 : Nat.Prime 8995004797 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 2), (3, 1), (1201, 1), (624133, 1)]) (.cons p2 (.cons p3 (.cons p1201 (.cons p624133 .nil)))) (by decide +kernel)
private theorem p313699 : Nat.Prime 313699 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 2), (11, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p97 .nil))))) (by decide +kernel)
private theorem p8995005127 : Nat.Prime 8995005127 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (3, 5), (59, 1), (313699, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p313699 .nil)))) (by decide +kernel)
private theorem row23709 : Covered 23709 23710 :=
  one (certified_pair (j:=23709) (d:=165) p8995004797 p8995005127 (by decide +kernel))
private theorem p1690933 : Nat.Prime 1690933 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (29, 1), (43, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p43 (.cons p113 .nil))))) (by decide +kernel)
private theorem p8995763561 : Nat.Prime 8995763561 :=
  certified_prime_with_fuel (fuel:=34) (a:=12) (f:=[(2, 3), (5, 1), (7, 1), (19, 1), (1690933, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p19 (.cons p1690933 .nil))))) (by decide +kernel)
private theorem p36011 : Nat.Prime 36011 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (13, 1), (277, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p277 .nil)))) (by decide +kernel)
private theorem p8995763867 : Nat.Prime 8995763867 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (29, 1), (59, 1), (73, 1), (36011, 1)]) (.cons p2 (.cons p29 (.cons p59 (.cons p73 (.cons p36011 .nil))))) (by decide +kernel)
private theorem row23710 : Covered 23710 23711 :=
  one (certified_pair (j:=23710) (d:=153) p8995763561 p8995763867 (by decide +kernel))
private theorem p60919 : Nat.Prime 60919 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (13, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p71 .nil))))) (by decide +kernel)
private theorem p2436761 : Nat.Prime 2436761 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (60919, 1)]) (.cons p2 (.cons p5 (.cons p60919 .nil))) (by decide +kernel)
private theorem p8996521613 : Nat.Prime 8996521613 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (13, 1), (71, 1), (2436761, 1)]) (.cons p2 (.cons p13 (.cons p71 (.cons p2436761 .nil)))) (by decide +kernel)
private theorem p4621 : Nat.Prime 4621 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 .nil))))) (by decide +kernel)
private theorem p194083 : Nat.Prime 194083 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (7, 1), (4621, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p4621 .nil)))) (by decide +kernel)
private theorem p8996523383 : Nat.Prime 8996523383 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (7, 2), (11, 1), (43, 1), (194083, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p43 (.cons p194083 .nil))))) (by decide +kernel)
private theorem row23711 : Covered 23711 23712 :=
  one (certified_pair (j:=23711) (d:=885) p8996521613 p8996523383 (by decide +kernel))
private theorem p3400333 : Nat.Prime 3400333 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (13, 1), (71, 1), (307, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p71 (.cons p307 .nil))))) (by decide +kernel)
private theorem p8997281119 : Nat.Prime 8997281119 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (3, 3), (7, 2), (3400333, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p3400333 .nil)))) (by decide +kernel)
private theorem p1567 : Nat.Prime 1567 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p1399 : Nat.Prime 1399 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 1), (233, 1)]) (.cons p2 (.cons p3 (.cons p233 .nil))) (by decide +kernel)
private theorem p25183 : Nat.Prime 25183 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (1399, 1)]) (.cons p2 (.cons p3 (.cons p1399 .nil))) (by decide +kernel)
private theorem p8997281509 : Nat.Prime 8997281509 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (19, 1), (1567, 1), (25183, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p1567 (.cons p25183 .nil))))) (by decide +kernel)
private theorem row23712 : Covered 23712 23713 :=
  one (certified_pair (j:=23712) (d:=195) p8997281119 p8997281509 (by decide +kernel))
private theorem p22453 : Nat.Prime 22453 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (1871, 1)]) (.cons p2 (.cons p3 (.cons p1871 .nil))) (by decide +kernel)
private theorem p8998039751 : Nat.Prime 8998039751 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 3), (7, 1), (229, 1), (22453, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p229 (.cons p22453 .nil))))) (by decide +kernel)
private theorem p5077901 : Nat.Prime 5077901 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (17, 1), (29, 1), (103, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p29 (.cons p103 .nil))))) (by decide +kernel)
private theorem p8998040573 : Nat.Prime 8998040573 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (443, 1), (5077901, 1)]) (.cons p2 (.cons p443 (.cons p5077901 .nil))) (by decide +kernel)
private theorem row23713 : Covered 23713 23714 :=
  one (certified_pair (j:=23713) (d:=411) p8998039751 p8998040573 (by decide +kernel))
private theorem p2617 : Nat.Prime 2617 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p109 .nil))) (by decide +kernel)
private theorem p3056657 : Nat.Prime 3056657 :=
  certified_prime (a:=3) (f:=[(2, 4), (73, 1), (2617, 1)]) (.cons p2 (.cons p73 (.cons p2617 .nil))) (by decide +kernel)
private theorem p24453257 : Nat.Prime 24453257 :=
  certified_prime (a:=3) (f:=[(2, 3), (3056657, 1)]) (.cons p2 (.cons p3056657 .nil)) (by decide +kernel)
private theorem p8998798577 : Nat.Prime 8998798577 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (23, 1), (24453257, 1)]) (.cons p2 (.cons p23 (.cons p24453257 .nil))) (by decide +kernel)
private theorem p5903 : Nat.Prime 5903 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (227, 1)]) (.cons p2 (.cons p13 (.cons p227 .nil))) (by decide +kernel)
private theorem p11807 : Nat.Prime 11807 :=
  certified_prime (a:=5) (f:=[(2, 1), (5903, 1)]) (.cons p2 (.cons p5903 .nil)) (by decide +kernel)
private theorem p8998799507 : Nat.Prime 8998799507 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (131, 1), (2909, 1), (11807, 1)]) (.cons p2 (.cons p131 (.cons p2909 (.cons p11807 .nil)))) (by decide +kernel)
private theorem row23714 : Covered 23714 23715 :=
  one (certified_pair (j:=23714) (d:=465) p8998798577 p8998799507 (by decide +kernel))
private theorem p7937 : Nat.Prime 7937 :=
  certified_prime (a:=3) (f:=[(2, 8), (31, 1)]) (.cons p2 (.cons p31 .nil)) (by decide +kernel)
private theorem p8999 : Nat.Prime 8999 :=
  certified_prime (a:=7) (f:=[(2, 1), (11, 1), (409, 1)]) (.cons p2 (.cons p11 (.cons p409 .nil))) (by decide +kernel)
private theorem p8999557939 : Nat.Prime 8999557939 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (7937, 1), (8999, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p7937 (.cons p8999 .nil))))) (by decide +kernel)
private theorem p23563 : Nat.Prime 23563 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (11, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p17 .nil))))) (by decide +kernel)
private theorem p8999557969 : Nat.Prime 8999557969 :=
  certified_prime_with_fuel (fuel:=34) (a:=37) (f:=[(2, 4), (3, 1), (73, 1), (109, 1), (23563, 1)]) (.cons p2 (.cons p3 (.cons p73 (.cons p109 (.cons p23563 .nil))))) (by decide +kernel)
private theorem row23715 : Covered 23715 23716 :=
  one (certified_pair (j:=23715) (d:=15) p8999557939 p8999557969 (by decide +kernel))
private theorem p1002709 : Nat.Prime 1002709 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (7, 1), (23, 1), (173, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 (.cons p173 .nil))))) (by decide +kernel)
private theorem p409105273 : Nat.Prime 409105273 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (17, 1), (1002709, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p1002709 .nil)))) (by decide +kernel)
private theorem p9000316007 : Nat.Prime 9000316007 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (11, 1), (409105273, 1)]) (.cons p2 (.cons p11 (.cons p409105273 .nil))) (by decide +kernel)
private theorem p5351 : Nat.Prime 5351 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 2), (107, 1)]) (.cons p2 (.cons p5 (.cons p107 .nil))) (by decide +kernel)
private theorem p9000317789 : Nat.Prime 9000317789 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 2), (7, 1), (11, 1), (43, 1), (127, 1), (5351, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p43 (.cons p127 (.cons p5351 .nil)))))) (by decide +kernel)
private theorem row23716 : Covered 23716 23717 :=
  one (certified_pair (j:=23716) (d:=891) p9000316007 p9000317789 (by decide +kernel))
private theorem p10301 : Nat.Prime 10301 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (103, 1)]) (.cons p2 (.cons p5 (.cons p103 .nil))) (by decide +kernel)
private theorem p9001075607 : Nat.Prime 9001075607 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (359, 1), (1217, 1), (10301, 1)]) (.cons p2 (.cons p359 (.cons p1217 (.cons p10301 .nil)))) (by decide +kernel)
private theorem p68543 : Nat.Prime 68543 :=
  certified_prime (a:=5) (f:=[(2, 1), (43, 1), (797, 1)]) (.cons p2 (.cons p43 (.cons p797 .nil))) (by decide +kernel)
private theorem p959603 : Nat.Prime 959603 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (68543, 1)]) (.cons p2 (.cons p7 (.cons p68543 .nil))) (by decide +kernel)
private theorem p9001076141 : Nat.Prime 9001076141 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (67, 1), (959603, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p67 (.cons p959603 .nil))))) (by decide +kernel)
private theorem row23717 : Covered 23717 23718 :=
  one (certified_pair (j:=23717) (d:=267) p9001075607 p9001076141 (by decide +kernel))
private theorem p919 : Nat.Prime 919 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 3), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p1003549 : Nat.Prime 1003549 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (7, 1), (13, 1), (919, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p919 .nil))))) (by decide +kernel)
private theorem p9001834531 : Nat.Prime 9001834531 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (23, 1), (1003549, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p23 (.cons p1003549 .nil)))))) (by decide +kernel)
private theorem p7213009 : Nat.Prime 7213009 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (11, 1), (19, 1), (719, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p19 (.cons p719 .nil))))) (by decide +kernel)
private theorem p9001835233 : Nat.Prime 9001835233 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 5), (3, 1), (13, 1), (7213009, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p7213009 .nil)))) (by decide +kernel)
private theorem row23718 : Covered 23718 23719 :=
  one (certified_pair (j:=23718) (d:=351) p9001834531 p9001835233 (by decide +kernel))
private theorem p1907 : Nat.Prime 1907 :=
  certified_prime (a:=2) (f:=[(2, 1), (953, 1)]) (.cons p2 (.cons p953 .nil)) (by decide +kernel)
private theorem p320377 : Nat.Prime 320377 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (7, 1), (1907, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1907 .nil)))) (by decide +kernel)
private theorem p4501296851 : Nat.Prime 4501296851 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (5, 2), (281, 1), (320377, 1)]) (.cons p2 (.cons p5 (.cons p281 (.cons p320377 .nil)))) (by decide +kernel)
private theorem p9002593703 : Nat.Prime 9002593703 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (4501296851, 1)]) (.cons p2 (.cons p4501296851 .nil)) (by decide +kernel)
private theorem p8779 : Nat.Prime 8779 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p19 .nil))))) (by decide +kernel)
private theorem p35117 : Nat.Prime 35117 :=
  certified_prime (a:=2) (f:=[(2, 2), (8779, 1)]) (.cons p2 (.cons p8779 .nil)) (by decide +kernel)
private theorem p450129707 : Nat.Prime 450129707 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (17, 1), (29, 1), (35117, 1)]) (.cons p2 (.cons p13 (.cons p17 (.cons p29 (.cons p35117 .nil))))) (by decide +kernel)
private theorem p9002594141 : Nat.Prime 9002594141 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (450129707, 1)]) (.cons p2 (.cons p5 (.cons p450129707 .nil))) (by decide +kernel)
private theorem row23719 : Covered 23719 23720 :=
  one (certified_pair (j:=23719) (d:=219) p9002593703 p9002594141 (by decide +kernel))
private theorem p337457 : Nat.Prime 337457 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (23, 1), (131, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p131 .nil)))) (by decide +kernel)
private theorem p450167639 : Nat.Prime 450167639 :=
  certified_prime (a:=11) (f:=[(2, 1), (23, 1), (29, 1), (337457, 1)]) (.cons p2 (.cons p23 (.cons p29 (.cons p337457 .nil)))) (by decide +kernel)
private theorem p9003352781 : Nat.Prime 9003352781 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (450167639, 1)]) (.cons p2 (.cons p5 (.cons p450167639 .nil))) (by decide +kernel)
private theorem p7243 : Nat.Prime 7243 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (17, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p71 .nil)))) (by decide +kernel)
private theorem p621521 : Nat.Prime 621521 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (17, 1), (457, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p457 .nil)))) (by decide +kernel)
private theorem p9003353207 : Nat.Prime 9003353207 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7243, 1), (621521, 1)]) (.cons p2 (.cons p7243 (.cons p621521 .nil))) (by decide +kernel)
private theorem row23720 : Covered 23720 23721 :=
  one (certified_pair (j:=23720) (d:=213) p9003352781 p9003353207 (by decide +kernel))
private theorem p35730601 : Nat.Prime 35730601 :=
  certified_prime (a:=19) (f:=[(2, 3), (3, 1), (5, 2), (17, 1), (31, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p31 (.cons p113 .nil)))))) (by decide +kernel)
private theorem p9004111453 : Nat.Prime 9004111453 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 2), (7, 1), (35730601, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p35730601 .nil)))) (by decide +kernel)
private theorem p1061 : Nat.Prime 1061 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (53, 1)]) (.cons p2 (.cons p5 (.cons p53 .nil))) (by decide +kernel)
private theorem p21221 : Nat.Prime 21221 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (1061, 1)]) (.cons p2 (.cons p5 (.cons p1061 .nil))) (by decide +kernel)
private theorem p70717 : Nat.Prime 70717 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (71, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p71 (.cons p83 .nil)))) (by decide +kernel)
private theorem p9004112743 : Nat.Prime 9004112743 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (21221, 1), (70717, 1)]) (.cons p2 (.cons p3 (.cons p21221 (.cons p70717 .nil)))) (by decide +kernel)
private theorem row23721 : Covered 23721 23722 :=
  one (certified_pair (j:=23721) (d:=645) p9004111453 p9004112743 (by decide +kernel))
private theorem p1451 : Nat.Prime 1451 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (29, 1)]) (.cons p2 (.cons p5 (.cons p29 .nil))) (by decide +kernel)
private theorem p1847 : Nat.Prime 1847 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (71, 1)]) (.cons p2 (.cons p13 (.cons p71 .nil))) (by decide +kernel)
private theorem p110821 : Nat.Prime 110821 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (1847, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1847 .nil)))) (by decide +kernel)
private theorem p321602543 : Nat.Prime 321602543 :=
  certified_prime (a:=5) (f:=[(2, 1), (1451, 1), (110821, 1)]) (.cons p2 (.cons p1451 (.cons p110821 .nil))) (by decide +kernel)
private theorem p4502435603 : Nat.Prime 4502435603 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (321602543, 1)]) (.cons p2 (.cons p7 (.cons p321602543 .nil))) (by decide +kernel)
private theorem p9004871207 : Nat.Prime 9004871207 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (4502435603, 1)]) (.cons p2 (.cons p4502435603 .nil)) (by decide +kernel)
private theorem p11909 : Nat.Prime 11909 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (229, 1)]) (.cons p2 (.cons p13 (.cons p229 .nil))) (by decide +kernel)
private theorem p9004871261 : Nat.Prime 9004871261 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (11, 1), (491, 1), (11909, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p491 (.cons p11909 .nil)))))) (by decide +kernel)
private theorem row23722 : Covered 23722 23723 :=
  one (certified_pair (j:=23722) (d:=27) p9004871207 p9004871261 (by decide +kernel))
private theorem p18439 : Nat.Prime 18439 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (439, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p439 .nil)))) (by decide +kernel)
private theorem p405659 : Nat.Prime 405659 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (18439, 1)]) (.cons p2 (.cons p11 (.cons p18439 .nil))) (by decide +kernel)
private theorem p24339541 : Nat.Prime 24339541 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (405659, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p405659 .nil)))) (by decide +kernel)
private theorem p9005630171 : Nat.Prime 9005630171 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (37, 1), (24339541, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p24339541 .nil)))) (by decide +kernel)
private theorem p7307 : Nat.Prime 7307 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (281, 1)]) (.cons p2 (.cons p13 (.cons p281 .nil))) (by decide +kernel)
private theorem p102299 : Nat.Prime 102299 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (7307, 1)]) (.cons p2 (.cons p7 (.cons p7307 .nil))) (by decide +kernel)
private theorem p204599 : Nat.Prime 204599 :=
  certified_prime (a:=13) (f:=[(2, 1), (102299, 1)]) (.cons p2 (.cons p102299 .nil)) (by decide +kernel)
private theorem p8593159 : Nat.Prime 8593159 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (7, 1), (204599, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p204599 .nil)))) (by decide +kernel)
private theorem p9005630633 : Nat.Prime 9005630633 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (131, 1), (8593159, 1)]) (.cons p2 (.cons p131 (.cons p8593159 .nil))) (by decide +kernel)
private theorem row23723 : Covered 23723 23724 :=
  one (certified_pair (j:=23723) (d:=231) p9005630171 p9005630633 (by decide +kernel))
private theorem p4357 : Nat.Prime 4357 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (11, 2)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p172259 : Nat.Prime 172259 :=
  certified_prime (a:=2) (f:=[(2, 1), (43, 1), (2003, 1)]) (.cons p2 (.cons p43 (.cons p2003 .nil))) (by decide +kernel)
private theorem p1501064927 : Nat.Prime 1501064927 :=
  certified_prime (a:=5) (f:=[(2, 1), (4357, 1), (172259, 1)]) (.cons p2 (.cons p4357 (.cons p172259 .nil))) (by decide +kernel)
private theorem p9006389563 : Nat.Prime 9006389563 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (1501064927, 1)]) (.cons p2 (.cons p3 (.cons p1501064927 .nil))) (by decide +kernel)
private theorem p9006389641 : Nat.Prime 9006389641 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 3), (3, 2), (5, 1), (29, 1), (41, 1), (53, 1), (397, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p41 (.cons p53 (.cons p397 .nil))))))) (by decide +kernel)
private theorem row23724 : Covered 23724 23725 :=
  one (certified_pair (j:=23724) (d:=39) p9006389563 p9006389641 (by decide +kernel))
private theorem p2688701 : Nat.Prime 2688701 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (7, 1), (23, 1), (167, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p23 (.cons p167 .nil))))) (by decide +kernel)
private theorem p9007148351 : Nat.Prime 9007148351 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 1), (5, 2), (67, 1), (2688701, 1)]) (.cons p2 (.cons p5 (.cons p67 (.cons p2688701 .nil)))) (by decide +kernel)
private theorem p149531 : Nat.Prime 149531 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (19, 1), (787, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p787 .nil)))) (by decide +kernel)
private theorem p9007149317 : Nat.Prime 9007149317 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (11, 1), (37, 2), (149531, 1)]) (.cons p2 (.cons p11 (.cons p37 (.cons p149531 .nil)))) (by decide +kernel)
private theorem row23725 : Covered 23725 23726 :=
  one (certified_pair (j:=23725) (d:=483) p9007148351 p9007149317 (by decide +kernel))
private theorem p3162889 : Nat.Prime 3162889 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 5), (1627, 1)]) (.cons p2 (.cons p3 (.cons p1627 .nil))) (by decide +kernel)
private theorem p9007907873 : Nat.Prime 9007907873 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (89, 1), (3162889, 1)]) (.cons p2 (.cons p89 (.cons p3162889 .nil))) (by decide +kernel)
private theorem p224267 : Nat.Prime 224267 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (83, 1), (193, 1)]) (.cons p2 (.cons p7 (.cons p83 (.cons p193 .nil)))) (by decide +kernel)
private theorem p9007908323 : Nat.Prime 9007908323 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (7, 1), (19, 1), (151, 1), (224267, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p151 (.cons p224267 .nil))))) (by decide +kernel)
private theorem row23726 : Covered 23726 23727 :=
  one (certified_pair (j:=23726) (d:=225) p9007907873 p9007908323 (by decide +kernel))
private theorem p31741 : Nat.Prime 31741 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (23, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 .nil)))) (by decide +kernel)
private theorem p47303 : Nat.Prime 47303 :=
  certified_prime (a:=5) (f:=[(2, 1), (67, 1), (353, 1)]) (.cons p2 (.cons p67 (.cons p353 .nil))) (by decide +kernel)
private theorem p9008667139 : Nat.Prime 9008667139 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (31741, 1), (47303, 1)]) (.cons p2 (.cons p3 (.cons p31741 (.cons p47303 .nil)))) (by decide +kernel)
private theorem p9008667649 : Nat.Prime 9008667649 :=
  certified_prime_with_fuel (fuel:=34) (a:=17) (f:=[(2, 10), (3, 2), (29, 1), (37, 1), (911, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p37 (.cons p911 .nil))))) (by decide +kernel)
private theorem row23727 : Covered 23727 23728 :=
  one (certified_pair (j:=23727) (d:=255) p9008667139 p9008667649 (by decide +kernel))
private theorem p2153 : Nat.Prime 2153 :=
  certified_prime (a:=3) (f:=[(2, 3), (269, 1)]) (.cons p2 (.cons p269 .nil)) (by decide +kernel)
private theorem p12919 : Nat.Prime 12919 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (2153, 1)]) (.cons p2 (.cons p3 (.cons p2153 .nil))) (by decide +kernel)
private theorem p31699 : Nat.Prime 31699 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (587, 1)]) (.cons p2 (.cons p3 (.cons p587 .nil))) (by decide +kernel)
private theorem p9009426383 : Nat.Prime 9009426383 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (11, 1), (12919, 1), (31699, 1)]) (.cons p2 (.cons p11 (.cons p12919 (.cons p31699 .nil)))) (by decide +kernel)
private theorem p2053 : Nat.Prime 2053 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (19, 1)]) (.cons p2 (.cons p3 (.cons p19 .nil))) (by decide +kernel)
private theorem p217619 : Nat.Prime 217619 :=
  certified_prime (a:=2) (f:=[(2, 1), (53, 1), (2053, 1)]) (.cons p2 (.cons p53 (.cons p2053 .nil))) (by decide +kernel)
private theorem p19585711 : Nat.Prime 19585711 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (217619, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p217619 .nil)))) (by decide +kernel)
private theorem p9009427061 : Nat.Prime 9009427061 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (23, 1), (19585711, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p19585711 .nil)))) (by decide +kernel)
private theorem row23728 : Covered 23728 23729 :=
  one (certified_pair (j:=23728) (d:=339) p9009426383 p9009427061 (by decide +kernel))
private theorem p49537 : Nat.Prime 49537 :=
  certified_prime (a:=10) (f:=[(2, 7), (3, 2), (43, 1)]) (.cons p2 (.cons p3 (.cons p43 .nil))) (by decide +kernel)
private theorem p9010185857 : Nat.Prime 9010185857 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 7), (7, 2), (29, 1), (49537, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p49537 .nil)))) (by decide +kernel)
private theorem p6143 : Nat.Prime 6143 :=
  certified_prime (a:=5) (f:=[(2, 1), (37, 1), (83, 1)]) (.cons p2 (.cons p37 (.cons p83 .nil))) (by decide +kernel)
private theorem p3624371 : Nat.Prime 3624371 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (59, 1), (6143, 1)]) (.cons p2 (.cons p5 (.cons p59 (.cons p6143 .nil)))) (by decide +kernel)
private theorem p9010186307 : Nat.Prime 9010186307 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (11, 1), (113, 1), (3624371, 1)]) (.cons p2 (.cons p11 (.cons p113 (.cons p3624371 .nil)))) (by decide +kernel)
private theorem row23729 : Covered 23729 23730 :=
  one (certified_pair (j:=23729) (d:=225) p9010185857 p9010186307 (by decide +kernel))
private theorem p1901 : Nat.Prime 1901 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (19, 1)]) (.cons p2 (.cons p5 (.cons p19 .nil))) (by decide +kernel)
private theorem p9010945309 : Nat.Prime 9010945309 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (29, 1), (53, 1), (257, 1), (1901, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p53 (.cons p257 (.cons p1901 .nil)))))) (by decide +kernel)
private theorem p1747 : Nat.Prime 1747 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (97, 1)]) (.cons p2 (.cons p3 (.cons p97 .nil))) (by decide +kernel)
private theorem p286553 : Nat.Prime 286553 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 2), (17, 1), (43, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p43 .nil)))) (by decide +kernel)
private theorem p9010945639 : Nat.Prime 9010945639 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (1747, 1), (286553, 1)]) (.cons p2 (.cons p3 (.cons p1747 (.cons p286553 .nil)))) (by decide +kernel)
private theorem row23730 : Covered 23730 23731 :=
  one (certified_pair (j:=23730) (d:=165) p9010945309 p9010945639 (by decide +kernel))
private theorem p5611273 : Nat.Prime 5611273 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (37, 1), (71, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p71 (.cons p89 .nil))))) (by decide +kernel)
private theorem p9011704439 : Nat.Prime 9011704439 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (11, 1), (73, 1), (5611273, 1)]) (.cons p2 (.cons p11 (.cons p73 (.cons p5611273 .nil)))) (by decide +kernel)
private theorem p14251 : Nat.Prime 14251 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 3), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p9011705357 : Nat.Prime 9011705357 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (149, 1), (1061, 1), (14251, 1)]) (.cons p2 (.cons p149 (.cons p1061 (.cons p14251 .nil)))) (by decide +kernel)
private theorem row23731 : Covered 23731 23732 :=
  one (certified_pair (j:=23731) (d:=459) p9011704439 p9011705357 (by decide +kernel))
private theorem p286001 : Nat.Prime 286001 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 3), (11, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p22308079 : Nat.Prime 22308079 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (13, 1), (286001, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p286001 .nil)))) (by decide +kernel)
private theorem p4506231959 : Nat.Prime 4506231959 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (101, 1), (22308079, 1)]) (.cons p2 (.cons p101 (.cons p22308079 .nil))) (by decide +kernel)
private theorem p9012463919 : Nat.Prime 9012463919 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (4506231959, 1)]) (.cons p2 (.cons p4506231959 .nil)) (by decide +kernel)
private theorem p431 : Nat.Prime 431 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p43 .nil))) (by decide +kernel)
private theorem p863 : Nat.Prime 863 :=
  certified_prime (a:=5) (f:=[(2, 1), (431, 1)]) (.cons p2 (.cons p431 .nil)) (by decide +kernel)
private theorem p5179 : Nat.Prime 5179 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (863, 1)]) (.cons p2 (.cons p3 (.cons p863 .nil))) (by decide +kernel)
private theorem p20717 : Nat.Prime 20717 :=
  certified_prime (a:=2) (f:=[(2, 2), (5179, 1)]) (.cons p2 (.cons p5179 .nil)) (by decide +kernel)
private theorem p124303 : Nat.Prime 124303 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (20717, 1)]) (.cons p2 (.cons p3 (.cons p20717 .nil))) (by decide +kernel)
private theorem p118585063 : Nat.Prime 118585063 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (53, 1), (124303, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p124303 .nil)))) (by decide +kernel)
private theorem p9012464789 : Nat.Prime 9012464789 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (19, 1), (118585063, 1)]) (.cons p2 (.cons p19 (.cons p118585063 .nil))) (by decide +kernel)
private theorem row23732 : Covered 23732 23733 :=
  one (certified_pair (j:=23732) (d:=435) p9012463919 p9012464789 (by decide +kernel))
private theorem p57529 : Nat.Prime 57529 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (17, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p47 .nil)))) (by decide +kernel)
private theorem p230117 : Nat.Prime 230117 :=
  certified_prime (a:=2) (f:=[(2, 2), (57529, 1)]) (.cons p2 (.cons p57529 .nil)) (by decide +kernel)
private theorem p29454977 : Nat.Prime 29454977 :=
  certified_prime (a:=3) (f:=[(2, 7), (230117, 1)]) (.cons p2 (.cons p230117 .nil)) (by decide +kernel)
private theorem p9013222963 : Nat.Prime 9013222963 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 2), (17, 1), (29454977, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p29454977 .nil)))) (by decide +kernel)
private theorem p14891 : Nat.Prime 14891 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (1489, 1)]) (.cons p2 (.cons p5 (.cons p1489 .nil))) (by decide +kernel)
private theorem p37555103 : Nat.Prime 37555103 :=
  certified_prime (a:=10) (f:=[(2, 1), (13, 1), (97, 1), (14891, 1)]) (.cons p2 (.cons p13 (.cons p97 (.cons p14891 .nil)))) (by decide +kernel)
private theorem p9013224721 : Nat.Prime 9013224721 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 4), (3, 1), (5, 1), (37555103, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37555103 .nil)))) (by decide +kernel)
private theorem row23733 : Covered 23733 23734 :=
  one (certified_pair (j:=23733) (d:=879) p9013222963 p9013224721 (by decide +kernel))
private theorem p929 : Nat.Prime 929 :=
  certified_prime (a:=3) (f:=[(2, 5), (29, 1)]) (.cons p2 (.cons p29 .nil)) (by decide +kernel)
private theorem p32897749 : Nat.Prime 32897749 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (227, 1), (929, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p227 (.cons p929 .nil))))) (by decide +kernel)
private theorem p9013983227 : Nat.Prime 9013983227 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (137, 1), (32897749, 1)]) (.cons p2 (.cons p137 (.cons p32897749 .nil))) (by decide +kernel)
private theorem p9013983497 : Nat.Prime 9013983497 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (7, 1), (19, 1), (41, 1), (127, 1), (1627, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p41 (.cons p127 (.cons p1627 .nil)))))) (by decide +kernel)
private theorem row23734 : Covered 23734 23735 :=
  one (certified_pair (j:=23734) (d:=135) p9013983227 p9013983497 (by decide +kernel))
private theorem p3617473 : Nat.Prime 3617473 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1), (83, 1), (227, 1)]) (.cons p2 (.cons p3 (.cons p83 (.cons p227 .nil)))) (by decide +kernel)
private theorem p4507371359 : Nat.Prime 4507371359 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (7, 1), (89, 1), (3617473, 1)]) (.cons p2 (.cons p7 (.cons p89 (.cons p3617473 .nil)))) (by decide +kernel)
private theorem p9014742719 : Nat.Prime 9014742719 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (4507371359, 1)]) (.cons p2 (.cons p4507371359 .nil)) (by decide +kernel)
private theorem p5431 : Nat.Prime 5431 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p181 .nil)))) (by decide +kernel)
private theorem p59281 : Nat.Prime 59281 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 1), (13, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p19 .nil))))) (by decide +kernel)
private theorem p9014743109 : Nat.Prime 9014743109 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (5431, 1), (59281, 1)]) (.cons p2 (.cons p7 (.cons p5431 (.cons p59281 .nil)))) (by decide +kernel)
private theorem row23735 : Covered 23735 23736 :=
  one (certified_pair (j:=23735) (d:=195) p9014742719 p9014743109 (by decide +kernel))
private theorem p751291873 : Nat.Prime 751291873 :=
  certified_prime (a:=10) (f:=[(2, 5), (3, 1), (23, 1), (41, 1), (43, 1), (193, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p41 (.cons p43 (.cons p193 .nil)))))) (by decide +kernel)
private theorem p9015502477 : Nat.Prime 9015502477 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 2), (3, 1), (751291873, 1)]) (.cons p2 (.cons p3 (.cons p751291873 .nil))) (by decide +kernel)
private theorem p6211 : Nat.Prime 6211 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (5, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 .nil)))) (by decide +kernel)
private theorem p733 : Nat.Prime 733 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p61 .nil))) (by decide +kernel)
private theorem p7331 : Nat.Prime 7331 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (733, 1)]) (.cons p2 (.cons p5 (.cons p733 .nil))) (by decide +kernel)
private theorem p9015502519 : Nat.Prime 9015502519 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (11, 1), (6211, 1), (7331, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p6211 (.cons p7331 .nil))))) (by decide +kernel)
private theorem row23736 : Covered 23736 23737 :=
  one (certified_pair (j:=23736) (d:=21) p9015502477 p9015502519 (by decide +kernel))
private theorem p1867 : Nat.Prime 1867 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (311, 1)]) (.cons p2 (.cons p3 (.cons p311 .nil))) (by decide +kernel)
private theorem p9016262027 : Nat.Prime 9016262027 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (71, 2), (479, 1), (1867, 1)]) (.cons p2 (.cons p71 (.cons p479 (.cons p1867 .nil)))) (by decide +kernel)
private theorem p178187 : Nat.Prime 178187 :=
  certified_prime (a:=2) (f:=[(2, 1), (41, 2), (53, 1)]) (.cons p2 (.cons p41 (.cons p53 .nil))) (by decide +kernel)
private theorem p9016262201 : Nat.Prime 9016262201 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 2), (11, 1), (23, 1), (178187, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p23 (.cons p178187 .nil))))) (by decide +kernel)
private theorem row23737 : Covered 23737 23738 :=
  one (certified_pair (j:=23737) (d:=87) p9016262027 p9016262201 (by decide +kernel))
private theorem p23741 : Nat.Prime 23741 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (1187, 1)]) (.cons p2 (.cons p5 (.cons p1187 .nil))) (by decide +kernel)
private theorem p563563859 : Nat.Prime 563563859 :=
  certified_prime (a:=6) (f:=[(2, 1), (11, 1), (13, 1), (83, 1), (23741, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p83 (.cons p23741 .nil))))) (by decide +kernel)
private theorem p4508510873 : Nat.Prime 4508510873 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (563563859, 1)]) (.cons p2 (.cons p563563859 .nil)) (by decide +kernel)
private theorem p9017021747 : Nat.Prime 9017021747 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (4508510873, 1)]) (.cons p2 (.cons p4508510873 .nil)) (by decide +kernel)
private theorem p3271 : Nat.Prime 3271 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p109 .nil)))) (by decide +kernel)
private theorem p9017021777 : Nat.Prime 9017021777 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (7, 1), (151, 1), (163, 1), (3271, 1)]) (.cons p2 (.cons p7 (.cons p151 (.cons p163 (.cons p3271 .nil))))) (by decide +kernel)
private theorem row23738 : Covered 23738 23739 :=
  one (certified_pair (j:=23738) (d:=15) p9017021747 p9017021777 (by decide +kernel))
private theorem p747743 : Nat.Prime 747743 :=
  certified_prime (a:=5) (f:=[(2, 1), (461, 1), (811, 1)]) (.cons p2 (.cons p461 (.cons p811 .nil))) (by decide +kernel)
private theorem p9017780581 : Nat.Prime 9017780581 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (67, 1), (747743, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p67 (.cons p747743 .nil))))) (by decide +kernel)
private theorem p3851 : Nat.Prime 3851 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (7, 1), (11, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p138637 : Nat.Prime 138637 :=
  certified_prime (a:=13) (f:=[(2, 2), (3, 2), (3851, 1)]) (.cons p2 (.cons p3 (.cons p3851 .nil))) (by decide +kernel)
private theorem p9017782303 : Nat.Prime 9017782303 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (3, 1), (37, 1), (293, 1), (138637, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p293 (.cons p138637 .nil))))) (by decide +kernel)
private theorem row23739 : Covered 23739 23740 :=
  one (certified_pair (j:=23739) (d:=861) p9017780581 p9017782303 (by decide +kernel))
private theorem p9049 : Nat.Prime 9049 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (13, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p29 .nil)))) (by decide +kernel)
private theorem p9018541067 : Nat.Prime 9018541067 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (547, 1), (911, 1), (9049, 1)]) (.cons p2 (.cons p547 (.cons p911 (.cons p9049 .nil)))) (by decide +kernel)
private theorem p14621 : Nat.Prime 14621 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (17, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p43 .nil)))) (by decide +kernel)
private theorem p29243 : Nat.Prime 29243 :=
  certified_prime (a:=2) (f:=[(2, 1), (14621, 1)]) (.cons p2 (.cons p14621 .nil)) (by decide +kernel)
private theorem p225463531 : Nat.Prime 225463531 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (257, 1), (29243, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p257 (.cons p29243 .nil))))) (by decide +kernel)
private theorem p9018541241 : Nat.Prime 9018541241 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 1), (225463531, 1)]) (.cons p2 (.cons p5 (.cons p225463531 .nil))) (by decide +kernel)
private theorem row23740 : Covered 23740 23741 :=
  one (certified_pair (j:=23740) (d:=87) p9018541067 p9018541241 (by decide +kernel))
private theorem p23633 : Nat.Prime 23633 :=
  certified_prime (a:=5) (f:=[(2, 4), (7, 1), (211, 1)]) (.cons p2 (.cons p7 (.cons p211 .nil))) (by decide +kernel)
private theorem p3308621 : Nat.Prime 3308621 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (23633, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p23633 .nil)))) (by decide +kernel)
private theorem p9019300847 : Nat.Prime 9019300847 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (29, 1), (47, 1), (3308621, 1)]) (.cons p2 (.cons p29 (.cons p47 (.cons p3308621 .nil)))) (by decide +kernel)
private theorem p7687 : Nat.Prime 7687 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (7, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p61 .nil)))) (by decide +kernel)
private theorem p184489 : Nat.Prime 184489 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (7687, 1)]) (.cons p2 (.cons p3 (.cons p7687 .nil))) (by decide +kernel)
private theorem p3320803 : Nat.Prime 3320803 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (184489, 1)]) (.cons p2 (.cons p3 (.cons p184489 .nil))) (by decide +kernel)
private theorem p9019300949 : Nat.Prime 9019300949 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (97, 1), (3320803, 1)]) (.cons p2 (.cons p7 (.cons p97 (.cons p3320803 .nil)))) (by decide +kernel)
private theorem row23741 : Covered 23741 23742 :=
  one (certified_pair (j:=23741) (d:=51) p9019300847 p9019300949 (by decide +kernel))
private theorem p20117 : Nat.Prime 20117 :=
  certified_prime (a:=2) (f:=[(2, 2), (47, 1), (107, 1)]) (.cons p2 (.cons p47 (.cons p107 .nil))) (by decide +kernel)
private theorem p9020060461 : Nat.Prime 9020060461 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (47, 1), (53, 1), (20117, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p47 (.cons p53 (.cons p20117 .nil)))))) (by decide +kernel)
private theorem p54673 : Nat.Prime 54673 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (17, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p67 .nil)))) (by decide +kernel)
private theorem p9020060887 : Nat.Prime 9020060887 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (31, 1), (887, 1), (54673, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p887 (.cons p54673 .nil))))) (by decide +kernel)
private theorem row23742 : Covered 23742 23743 :=
  one (certified_pair (j:=23742) (d:=213) p9020060461 p9020060887 (by decide +kernel))
private theorem p77101 : Nat.Prime 77101 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (5, 2), (257, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p257 .nil)))) (by decide +kernel)
private theorem p2775637 : Nat.Prime 2775637 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (77101, 1)]) (.cons p2 (.cons p3 (.cons p77101 .nil))) (by decide +kernel)
private theorem p9020820251 : Nat.Prime 9020820251 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 3), (13, 1), (2775637, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p2775637 .nil)))) (by decide +kernel)
private theorem p5939 : Nat.Prime 5939 :=
  certified_prime (a:=2) (f:=[(2, 1), (2969, 1)]) (.cons p2 (.cons p2969 .nil)) (by decide +kernel)
private theorem p3848473 : Nat.Prime 3848473 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 4), (5939, 1)]) (.cons p2 (.cons p3 (.cons p5939 .nil))) (by decide +kernel)
private theorem p9020820713 : Nat.Prime 9020820713 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (293, 1), (3848473, 1)]) (.cons p2 (.cons p293 (.cons p3848473 .nil))) (by decide +kernel)
private theorem row23743 : Covered 23743 23744 :=
  one (certified_pair (j:=23743) (d:=231) p9020820251 p9020820713 (by decide +kernel))
private theorem p870977 : Nat.Prime 870977 :=
  certified_prime (a:=3) (f:=[(2, 6), (31, 1), (439, 1)]) (.cons p2 (.cons p31 (.cons p439 .nil))) (by decide +kernel)
private theorem p9021579767 : Nat.Prime 9021579767 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (5179, 1), (870977, 1)]) (.cons p2 (.cons p5179 (.cons p870977 .nil))) (by decide +kernel)
private theorem p1722991 : Nat.Prime 1722991 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (79, 1), (727, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p79 (.cons p727 .nil))))) (by decide +kernel)
private theorem p9021580877 : Nat.Prime 9021580877 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (11, 1), (17, 1), (1722991, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p17 (.cons p1722991 .nil))))) (by decide +kernel)
private theorem row23744 : Covered 23744 23745 :=
  one (certified_pair (j:=23744) (d:=555) p9021579767 p9021580877 (by decide +kernel))
private theorem p9022339351 : Nat.Prime 9022339351 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (5, 2), (29, 1), (521, 1), (1327, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p521 (.cons p1327 .nil)))))) (by decide +kernel)
private theorem p4637 : Nat.Prime 4637 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (61, 1)]) (.cons p2 (.cons p19 (.cons p61 .nil))) (by decide +kernel)
private theorem p31327573 : Nat.Prime 31327573 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (563, 1), (4637, 1)]) (.cons p2 (.cons p3 (.cons p563 (.cons p4637 .nil)))) (by decide +kernel)
private theorem p751861753 : Nat.Prime 751861753 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (31327573, 1)]) (.cons p2 (.cons p3 (.cons p31327573 .nil))) (by decide +kernel)
private theorem p9022341037 : Nat.Prime 9022341037 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (751861753, 1)]) (.cons p2 (.cons p3 (.cons p751861753 .nil))) (by decide +kernel)
private theorem row23745 : Covered 23745 23746 :=
  one (certified_pair (j:=23745) (d:=843) p9022339351 p9022341037 (by decide +kernel))
private theorem p3229 : Nat.Prime 3229 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (269, 1)]) (.cons p2 (.cons p3 (.cons p269 .nil))) (by decide +kernel)
private theorem p12917 : Nat.Prime 12917 :=
  certified_prime (a:=2) (f:=[(2, 2), (3229, 1)]) (.cons p2 (.cons p3229 .nil)) (by decide +kernel)
private theorem p1265867 : Nat.Prime 1265867 :=
  certified_prime (a:=6) (f:=[(2, 1), (7, 2), (12917, 1)]) (.cons p2 (.cons p7 (.cons p12917 .nil))) (by decide +kernel)
private theorem p410140909 : Nat.Prime 410140909 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 4), (1265867, 1)]) (.cons p2 (.cons p3 (.cons p1265867 .nil))) (by decide +kernel)
private theorem p9023099999 : Nat.Prime 9023099999 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (11, 1), (410140909, 1)]) (.cons p2 (.cons p11 (.cons p410140909 .nil))) (by decide +kernel)
private theorem p42083 : Nat.Prime 42083 :=
  certified_prime (a:=2) (f:=[(2, 1), (53, 1), (397, 1)]) (.cons p2 (.cons p53 (.cons p397 .nil))) (by decide +kernel)
private theorem p9023100197 : Nat.Prime 9023100197 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 2), (11, 2), (443, 1), (42083, 1)]) (.cons p2 (.cons p11 (.cons p443 (.cons p42083 .nil)))) (by decide +kernel)
private theorem row23746 : Covered 23746 23747 :=
  one (certified_pair (j:=23746) (d:=99) p9023099999 p9023100197 (by decide +kernel))
private theorem p10979 : Nat.Prime 10979 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (499, 1)]) (.cons p2 (.cons p11 (.cons p499 .nil))) (by decide +kernel)
private theorem p51271931 : Nat.Prime 51271931 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (467, 1), (10979, 1)]) (.cons p2 (.cons p5 (.cons p467 (.cons p10979 .nil)))) (by decide +kernel)
private theorem p9023859857 : Nat.Prime 9023859857 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (11, 1), (51271931, 1)]) (.cons p2 (.cons p11 (.cons p51271931 .nil))) (by decide +kernel)
private theorem p37847 : Nat.Prime 37847 :=
  certified_prime (a:=5) (f:=[(2, 1), (127, 1), (149, 1)]) (.cons p2 (.cons p127 (.cons p149 .nil))) (by decide +kernel)
private theorem p9023860211 : Nat.Prime 9023860211 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (113, 1), (211, 1), (37847, 1)]) (.cons p2 (.cons p5 (.cons p113 (.cons p211 (.cons p37847 .nil))))) (by decide +kernel)
private theorem row23747 : Covered 23747 23748 :=
  one (certified_pair (j:=23747) (d:=177) p9023859857 p9023860211 (by decide +kernel))
private theorem p4003 : Nat.Prime 4003 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p29 .nil)))) (by decide +kernel)
private theorem p9024619393 : Nat.Prime 9024619393 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 7), (3, 2), (19, 1), (103, 1), (4003, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p103 (.cons p4003 .nil))))) (by decide +kernel)
private theorem p1069 : Nat.Prime 1069 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p89 .nil))) (by decide +kernel)
private theorem p74831 : Nat.Prime 74831 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (1069, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p1069 .nil)))) (by decide +kernel)
private theorem p4489861 : Nat.Prime 4489861 :=
  certified_prime (a:=11) (f:=[(2, 2), (3, 1), (5, 1), (74831, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p74831 .nil)))) (by decide +kernel)
private theorem p9024620611 : Nat.Prime 9024620611 :=
  certified_prime_with_fuel (fuel:=34) (a:=12) (f:=[(2, 1), (3, 1), (5, 1), (67, 1), (4489861, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p67 (.cons p4489861 .nil))))) (by decide +kernel)
private theorem row23748 : Covered 23748 23749 :=
  one (certified_pair (j:=23748) (d:=609) p9024619393 p9024620611 (by decide +kernel))
private theorem p1033 : Nat.Prime 1033 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p43 .nil))) (by decide +kernel)
private theorem p1319 : Nat.Prime 1319 :=
  certified_prime (a:=13) (f:=[(2, 1), (659, 1)]) (.cons p2 (.cons p659 .nil)) (by decide +kernel)
private theorem p10900217 : Nat.Prime 10900217 :=
  certified_prime (a:=3) (f:=[(2, 3), (1033, 1), (1319, 1)]) (.cons p2 (.cons p1033 (.cons p1319 .nil))) (by decide +kernel)
private theorem p196203907 : Nat.Prime 196203907 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (10900217, 1)]) (.cons p2 (.cons p3 (.cons p10900217 .nil))) (by decide +kernel)
private theorem p9025379723 : Nat.Prime 9025379723 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (23, 1), (196203907, 1)]) (.cons p2 (.cons p23 (.cons p196203907 .nil))) (by decide +kernel)
private theorem p408019 : Nat.Prime 408019 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (13, 1), (5231, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p5231 .nil)))) (by decide +kernel)
private theorem p9025380281 : Nat.Prime 9025380281 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 3), (5, 1), (7, 1), (79, 1), (408019, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p79 (.cons p408019 .nil))))) (by decide +kernel)
private theorem row23749 : Covered 23749 23750 :=
  one (certified_pair (j:=23749) (d:=279) p9025379723 p9025380281 (by decide +kernel))
private theorem p28051 : Nat.Prime 28051 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 2), (11, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p17 .nil))))) (by decide +kernel)
private theorem p6676139 : Nat.Prime 6676139 :=
  certified_prime (a:=6) (f:=[(2, 1), (7, 1), (17, 1), (28051, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p28051 .nil)))) (by decide +kernel)
private theorem p9026139929 : Nat.Prime 9026139929 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 3), (13, 2), (6676139, 1)]) (.cons p2 (.cons p13 (.cons p6676139 .nil))) (by decide +kernel)
private theorem p1801 : Nat.Prime 1801 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p5581 : Nat.Prime 5581 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (5, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 .nil)))) (by decide +kernel)
private theorem p9026140139 : Nat.Prime 9026140139 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (449, 1), (1801, 1), (5581, 1)]) (.cons p2 (.cons p449 (.cons p1801 (.cons p5581 .nil)))) (by decide +kernel)
private theorem row23750 : Covered 23750 23751 :=
  one (certified_pair (j:=23750) (d:=105) p9026139929 p9026140139 (by decide +kernel))
private theorem p13633 : Nat.Prime 13633 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p71 .nil))) (by decide +kernel)
private theorem p9026900089 : Nat.Prime 9026900089 :=
  certified_prime_with_fuel (fuel:=34) (a:=23) (f:=[(2, 3), (3, 1), (47, 1), (587, 1), (13633, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p587 (.cons p13633 .nil))))) (by decide +kernel)
private theorem p4349 : Nat.Prime 4349 :=
  certified_prime (a:=2) (f:=[(2, 2), (1087, 1)]) (.cons p2 (.cons p1087 .nil)) (by decide +kernel)
private theorem p8699 : Nat.Prime 8699 :=
  certified_prime (a:=2) (f:=[(2, 1), (4349, 1)]) (.cons p2 (.cons p4349 .nil)) (by decide +kernel)
private theorem p9026900107 : Nat.Prime 9026900107 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (31, 1), (797, 1), (8699, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 (.cons p797 (.cons p8699 .nil)))))) (by decide +kernel)
private theorem row23751 : Covered 23751 23752 :=
  one (certified_pair (j:=23751) (d:=9) p9026900089 p9026900107 (by decide +kernel))
private theorem p3821 : Nat.Prime 3821 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (191, 1)]) (.cons p2 (.cons p5 (.cons p191 .nil))) (by decide +kernel)
private theorem p122273 : Nat.Prime 122273 :=
  certified_prime (a:=3) (f:=[(2, 5), (3821, 1)]) (.cons p2 (.cons p3821 .nil)) (by decide +kernel)
private theorem p9027660137 : Nat.Prime 9027660137 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (11, 1), (839, 1), (122273, 1)]) (.cons p2 (.cons p11 (.cons p839 (.cons p122273 .nil)))) (by decide +kernel)
private theorem p1723 : Nat.Prime 1723 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p41 .nil)))) (by decide +kernel)
private theorem p5158663 : Nat.Prime 5158663 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (499, 1), (1723, 1)]) (.cons p2 (.cons p3 (.cons p499 (.cons p1723 .nil)))) (by decide +kernel)
private theorem p9027660251 : Nat.Prime 9027660251 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 3), (7, 1), (5158663, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p5158663 .nil)))) (by decide +kernel)
private theorem row23752 : Covered 23752 23753 :=
  one (certified_pair (j:=23752) (d:=57) p9027660137 p9027660251 (by decide +kernel))
private theorem p52490813 : Nat.Prime 52490813 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (29, 1), (31, 1), (1327, 1)]) (.cons p2 (.cons p11 (.cons p29 (.cons p31 (.cons p1327 .nil))))) (by decide +kernel)
private theorem p104981627 : Nat.Prime 104981627 :=
  certified_prime (a:=2) (f:=[(2, 1), (52490813, 1)]) (.cons p2 (.cons p52490813 .nil)) (by decide +kernel)
private theorem p9028419923 : Nat.Prime 9028419923 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (43, 1), (104981627, 1)]) (.cons p2 (.cons p43 (.cons p104981627 .nil))) (by decide +kernel)
private theorem p17389 : Nat.Prime 17389 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (7, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 .nil)))) (by decide +kernel)
private theorem p173891 : Nat.Prime 173891 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (17389, 1)]) (.cons p2 (.cons p5 (.cons p17389 .nil))) (by decide +kernel)
private theorem p9028420721 : Nat.Prime 9028420721 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (5, 1), (11, 1), (59, 1), (173891, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p59 (.cons p173891 .nil))))) (by decide +kernel)
private theorem row23753 : Covered 23753 23754 :=
  one (certified_pair (j:=23753) (d:=399) p9028419923 p9028420721 (by decide +kernel))
private theorem p8369 : Nat.Prime 8369 :=
  certified_prime (a:=3) (f:=[(2, 4), (523, 1)]) (.cons p2 (.cons p523 .nil)) (by decide +kernel)
private theorem p9029180197 : Nat.Prime 9029180197 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 2), (3, 2), (23, 1), (1303, 1), (8369, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p1303 (.cons p8369 .nil))))) (by decide +kernel)
private theorem p9631 : Nat.Prime 9631 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p107 .nil)))) (by decide +kernel)
private theorem p3351589 : Nat.Prime 3351589 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (29, 1), (9631, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p9631 .nil)))) (by decide +kernel)
private theorem p9029180767 : Nat.Prime 9029180767 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (449, 1), (3351589, 1)]) (.cons p2 (.cons p3 (.cons p449 (.cons p3351589 .nil)))) (by decide +kernel)
private theorem row23754 : Covered 23754 23755 :=
  one (certified_pair (j:=23754) (d:=285) p9029180197 p9029180767 (by decide +kernel))
private theorem p23763001 : Nat.Prime 23763001 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 3), (89, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p89 .nil)))) (by decide +kernel)
private theorem p237630011 : Nat.Prime 237630011 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (23763001, 1)]) (.cons p2 (.cons p5 (.cons p23763001 .nil))) (by decide +kernel)
private theorem p9029940419 : Nat.Prime 9029940419 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (19, 1), (237630011, 1)]) (.cons p2 (.cons p19 (.cons p237630011 .nil))) (by decide +kernel)
private theorem p1453 : Nat.Prime 1453 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 2)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p197609 : Nat.Prime 197609 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (1453, 1)]) (.cons p2 (.cons p17 (.cons p1453 .nil))) (by decide +kernel)
private theorem p141092827 : Nat.Prime 141092827 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (17, 1), (197609, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p197609 .nil))))) (by decide +kernel)
private theorem p9029940929 : Nat.Prime 9029940929 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 6), (141092827, 1)]) (.cons p2 (.cons p141092827 .nil)) (by decide +kernel)
private theorem row23755 : Covered 23755 23756 :=
  one (certified_pair (j:=23755) (d:=255) p9029940419 p9029940929 (by decide +kernel))
private theorem p28351 : Nat.Prime 28351 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 4), (5, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p79633 : Nat.Prime 79633 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 2), (7, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p79 .nil)))) (by decide +kernel)
private theorem p9030700733 : Nat.Prime 9030700733 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (28351, 1), (79633, 1)]) (.cons p2 (.cons p28351 (.cons p79633 .nil))) (by decide +kernel)
private theorem p202201 : Nat.Prime 202201 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 2), (337, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p337 .nil)))) (by decide +kernel)
private theorem p9030701063 : Nat.Prime 9030701063 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (137, 1), (163, 1), (202201, 1)]) (.cons p2 (.cons p137 (.cons p163 (.cons p202201 .nil)))) (by decide +kernel)
private theorem row23756 : Covered 23756 23757 :=
  one (certified_pair (j:=23756) (d:=165) p9030700733 p9030701063 (by decide +kernel))
private theorem p48889 : Nat.Prime 48889 :=
  certified_prime (a:=34) (f:=[(2, 3), (3, 2), (7, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p97 .nil)))) (by decide +kernel)
private theorem p9031460527 : Nat.Prime 9031460527 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 3), (11, 1), (311, 1), (48889, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p311 (.cons p48889 .nil))))) (by decide +kernel)
private theorem p1244003 : Nat.Prime 1244003 :=
  certified_prime (a:=2) (f:=[(2, 1), (661, 1), (941, 1)]) (.cons p2 (.cons p661 (.cons p941 .nil))) (by decide +kernel)
private theorem p9031461781 : Nat.Prime 9031461781 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (11, 2), (1244003, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p1244003 .nil))))) (by decide +kernel)
private theorem row23757 : Covered 23757 23758 :=
  one (certified_pair (j:=23757) (d:=627) p9031460527 p9031461781 (by decide +kernel))
private theorem p224069 : Nat.Prime 224069 :=
  certified_prime (a:=3) (f:=[(2, 2), (13, 1), (31, 1), (139, 1)]) (.cons p2 (.cons p13 (.cons p31 (.cons p139 .nil)))) (by decide +kernel)
private theorem p9032221391 : Nat.Prime 9032221391 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (29, 1), (139, 1), (224069, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p139 (.cons p224069 .nil))))) (by decide +kernel)
private theorem p6269 : Nat.Prime 6269 :=
  certified_prime (a:=2) (f:=[(2, 2), (1567, 1)]) (.cons p2 (.cons p1567 .nil)) (by decide +kernel)
private theorem p200609 : Nat.Prime 200609 :=
  certified_prime (a:=3) (f:=[(2, 5), (6269, 1)]) (.cons p2 (.cons p6269 .nil)) (by decide +kernel)
private theorem p4814617 : Nat.Prime 4814617 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (200609, 1)]) (.cons p2 (.cons p3 (.cons p200609 .nil))) (by decide +kernel)
private theorem p9032221493 : Nat.Prime 9032221493 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (67, 1), (4814617, 1)]) (.cons p2 (.cons p7 (.cons p67 (.cons p4814617 .nil)))) (by decide +kernel)
private theorem row23758 : Covered 23758 23759 :=
  one (certified_pair (j:=23758) (d:=51) p9032221391 p9032221493 (by decide +kernel))
private theorem p619 : Nat.Prime 619 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p103 .nil))) (by decide +kernel)
private theorem p99041 : Nat.Prime 99041 :=
  certified_prime (a:=6) (f:=[(2, 5), (5, 1), (619, 1)]) (.cons p2 (.cons p5 (.cons p619 .nil))) (by decide +kernel)
private theorem p198083 : Nat.Prime 198083 :=
  certified_prime (a:=2) (f:=[(2, 1), (99041, 1)]) (.cons p2 (.cons p99041 .nil)) (by decide +kernel)
private theorem p9032980967 : Nat.Prime 9032980967 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (151, 2), (198083, 1)]) (.cons p2 (.cons p151 (.cons p198083 .nil))) (by decide +kernel)
private theorem p9032982557 : Nat.Prime 9032982557 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (13, 1), (23, 1), (149, 1), (173, 1), (293, 1)]) (.cons p2 (.cons p13 (.cons p23 (.cons p149 (.cons p173 (.cons p293 .nil)))))) (by decide +kernel)
private theorem row23759 : Covered 23759 23760 :=
  one (certified_pair (j:=23759) (d:=795) p9032980967 p9032982557 (by decide +kernel))
private theorem p8831 : Nat.Prime 8831 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (883, 1)]) (.cons p2 (.cons p5 (.cons p883 .nil))) (by decide +kernel)
private theorem p9033742099 : Nat.Prime 9033742099 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 2), (17, 1), (3343, 1), (8831, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p3343 (.cons p8831 .nil))))) (by decide +kernel)
private theorem p9905419 : Nat.Prime 9905419 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (37, 1), (107, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p107 (.cons p139 .nil))))) (by decide +kernel)
private theorem p9033742129 : Nat.Prime 9033742129 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 4), (3, 1), (19, 1), (9905419, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p9905419 .nil)))) (by decide +kernel)
private theorem row23760 : Covered 23760 23761 :=
  one (certified_pair (j:=23760) (d:=15) p9033742099 p9033742129 (by decide +kernel))
private theorem p111049 : Nat.Prime 111049 :=
  certified_prime (a:=19) (f:=[(2, 3), (3, 1), (7, 1), (661, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p661 .nil)))) (by decide +kernel)
private theorem p4517251223 : Nat.Prime 4517251223 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (11, 1), (43, 2), (111049, 1)]) (.cons p2 (.cons p11 (.cons p43 (.cons p111049 .nil)))) (by decide +kernel)
private theorem p9034502447 : Nat.Prime 9034502447 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (4517251223, 1)]) (.cons p2 (.cons p4517251223 .nil)) (by decide +kernel)
private theorem p2293 : Nat.Prime 2293 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (191, 1)]) (.cons p2 (.cons p3 (.cons p191 .nil))) (by decide +kernel)
private theorem p9034502549 : Nat.Prime 9034502549 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (163, 1), (2293, 1), (6043, 1)]) (.cons p2 (.cons p163 (.cons p2293 (.cons p6043 .nil)))) (by decide +kernel)
private theorem row23761 : Covered 23761 23762 :=
  one (certified_pair (j:=23761) (d:=51) p9034502447 p9034502549 (by decide +kernel))
private theorem p1539227 : Nat.Prime 1539227 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (53, 1), (1117, 1)]) (.cons p2 (.cons p13 (.cons p53 (.cons p1117 .nil)))) (by decide +kernel)
private theorem p9035262491 : Nat.Prime 9035262491 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (587, 1), (1539227, 1)]) (.cons p2 (.cons p5 (.cons p587 (.cons p1539227 .nil)))) (by decide +kernel)
private theorem p1031 : Nat.Prime 1031 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (103, 1)]) (.cons p2 (.cons p5 (.cons p103 .nil))) (by decide +kernel)
private theorem p2063 : Nat.Prime 2063 :=
  certified_prime (a:=5) (f:=[(2, 1), (1031, 1)]) (.cons p2 (.cons p1031 .nil)) (by decide +kernel)
private theorem p9035263337 : Nat.Prime 9035263337 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (11, 1), (157, 1), (317, 1), (2063, 1)]) (.cons p2 (.cons p11 (.cons p157 (.cons p317 (.cons p2063 .nil))))) (by decide +kernel)
private theorem row23762 : Covered 23762 23763 :=
  one (certified_pair (j:=23762) (d:=423) p9035262491 p9035263337 (by decide +kernel))
private theorem p2711 : Nat.Prime 2711 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (271, 1)]) (.cons p2 (.cons p5 (.cons p271 .nil))) (by decide +kernel)
private theorem p9036023257 : Nat.Prime 9036023257 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 3), (3, 3), (13, 1), (1187, 1), (2711, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p1187 (.cons p2711 .nil))))) (by decide +kernel)
private theorem p9419 : Nat.Prime 9419 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (277, 1)]) (.cons p2 (.cons p17 (.cons p277 .nil))) (by decide +kernel)
private theorem p1506003911 : Nat.Prime 1506003911 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (59, 1), (271, 1), (9419, 1)]) (.cons p2 (.cons p5 (.cons p59 (.cons p271 (.cons p9419 .nil))))) (by decide +kernel)
private theorem p9036023467 : Nat.Prime 9036023467 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (1506003911, 1)]) (.cons p2 (.cons p3 (.cons p1506003911 .nil))) (by decide +kernel)
private theorem row23763 : Covered 23763 23764 :=
  one (certified_pair (j:=23763) (d:=105) p9036023257 p9036023467 (by decide +kernel))
private theorem p11677 : Nat.Prime 11677 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p139 .nil)))) (by decide +kernel)
private theorem p1511 : Nat.Prime 1511 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (151, 1)]) (.cons p2 (.cons p5 (.cons p151 .nil))) (by decide +kernel)
private theorem p3023 : Nat.Prime 3023 :=
  certified_prime (a:=5) (f:=[(2, 1), (1511, 1)]) (.cons p2 (.cons p1511 .nil)) (by decide +kernel)
private theorem p96737 : Nat.Prime 96737 :=
  certified_prime (a:=3) (f:=[(2, 5), (3023, 1)]) (.cons p2 (.cons p3023 .nil)) (by decide +kernel)
private theorem p9036783593 : Nat.Prime 9036783593 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (11677, 1), (96737, 1)]) (.cons p2 (.cons p11677 (.cons p96737 .nil))) (by decide +kernel)
private theorem p80671 : Nat.Prime 80671 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (2689, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2689 .nil)))) (by decide +kernel)
private theorem p484027 : Nat.Prime 484027 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (80671, 1)]) (.cons p2 (.cons p3 (.cons p80671 .nil))) (by decide +kernel)
private theorem p9036784091 : Nat.Prime 9036784091 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (1867, 1), (484027, 1)]) (.cons p2 (.cons p5 (.cons p1867 (.cons p484027 .nil)))) (by decide +kernel)
private theorem row23764 : Covered 23764 23765 :=
  one (certified_pair (j:=23764) (d:=249) p9036783593 p9036784091 (by decide +kernel))
private theorem p3753133 : Nat.Prime 3753133 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (37, 1), (79, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p79 (.cons p107 .nil))))) (by decide +kernel)
private theorem p645538877 : Nat.Prime 645538877 :=
  certified_prime (a:=2) (f:=[(2, 2), (43, 1), (3753133, 1)]) (.cons p2 (.cons p43 (.cons p3753133 .nil))) (by decide +kernel)
private theorem p9037544279 : Nat.Prime 9037544279 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (7, 1), (645538877, 1)]) (.cons p2 (.cons p7 (.cons p645538877 .nil))) (by decide +kernel)
private theorem p162499 : Nat.Prime 162499 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (53, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p53 (.cons p73 .nil))))) (by decide +kernel)
private theorem p205398737 : Nat.Prime 205398737 :=
  certified_prime (a:=5) (f:=[(2, 4), (79, 1), (162499, 1)]) (.cons p2 (.cons p79 (.cons p162499 .nil))) (by decide +kernel)
private theorem p9037544429 : Nat.Prime 9037544429 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (11, 1), (205398737, 1)]) (.cons p2 (.cons p11 (.cons p205398737 .nil))) (by decide +kernel)
private theorem row23765 : Covered 23765 23766 :=
  one (certified_pair (j:=23765) (d:=75) p9037544279 p9037544429 (by decide +kernel))
private theorem p2179 : Nat.Prime 2179 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (11, 2)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p7127 : Nat.Prime 7127 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (509, 1)]) (.cons p2 (.cons p7 (.cons p509 .nil))) (by decide +kernel)
private theorem p9038304607 : Nat.Prime 9038304607 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (3, 1), (97, 1), (2179, 1), (7127, 1)]) (.cons p2 (.cons p3 (.cons p97 (.cons p2179 (.cons p7127 .nil))))) (by decide +kernel)
private theorem p9038305189 : Nat.Prime 9038305189 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 2), (3, 3), (11, 1), (41, 1), (97, 1), (1913, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p41 (.cons p97 (.cons p1913 .nil)))))) (by decide +kernel)
private theorem row23766 : Covered 23766 23767 :=
  one (certified_pair (j:=23766) (d:=291) p9038304607 p9038305189 (by decide +kernel))
private theorem p36191 : Nat.Prime 36191 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (11, 1), (47, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p47 .nil))))) (by decide +kernel)
private theorem p16141187 : Nat.Prime 16141187 :=
  certified_prime (a:=2) (f:=[(2, 1), (223, 1), (36191, 1)]) (.cons p2 (.cons p223 (.cons p36191 .nil))) (by decide +kernel)
private theorem p9039064721 : Nat.Prime 9039064721 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (5, 1), (7, 1), (16141187, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p16141187 .nil)))) (by decide +kernel)
private theorem p37963 : Nat.Prime 37963 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (19, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p37 .nil)))) (by decide +kernel)
private theorem p9039066227 : Nat.Prime 9039066227 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (17, 1), (47, 1), (149, 1), (37963, 1)]) (.cons p2 (.cons p17 (.cons p47 (.cons p149 (.cons p37963 .nil))))) (by decide +kernel)
private theorem row23767 : Covered 23767 23768 :=
  one (certified_pair (j:=23767) (d:=753) p9039064721 p9039066227 (by decide +kernel))
private theorem p5801 : Nat.Prime 5801 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (29, 1)]) (.cons p2 (.cons p5 (.cons p29 .nil))) (by decide +kernel)
private theorem p45833 : Nat.Prime 45833 :=
  certified_prime (a:=5) (f:=[(2, 3), (17, 1), (337, 1)]) (.cons p2 (.cons p17 (.cons p337 .nil))) (by decide +kernel)
private theorem p9039825923 : Nat.Prime 9039825923 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (17, 1), (5801, 1), (45833, 1)]) (.cons p2 (.cons p17 (.cons p5801 (.cons p45833 .nil)))) (by decide +kernel)
private theorem p10729 : Nat.Prime 10729 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (149, 1)]) (.cons p2 (.cons p3 (.cons p149 .nil))) (by decide +kernel)
private theorem p9039826241 : Nat.Prime 9039826241 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 6), (5, 1), (2633, 1), (10729, 1)]) (.cons p2 (.cons p5 (.cons p2633 (.cons p10729 .nil)))) (by decide +kernel)
private theorem row23768 : Covered 23768 23769 :=
  one (certified_pair (j:=23768) (d:=159) p9039825923 p9039826241 (by decide +kernel))
private theorem p12479 : Nat.Prime 12479 :=
  certified_prime (a:=23) (f:=[(2, 1), (17, 1), (367, 1)]) (.cons p2 (.cons p17 (.cons p367 .nil))) (by decide +kernel)
private theorem p9040586257 : Nat.Prime 9040586257 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 4), (3, 4), (13, 1), (43, 1), (12479, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p43 (.cons p12479 .nil))))) (by decide +kernel)
private theorem p507499 : Nat.Prime 507499 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (41, 1), (2063, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p2063 .nil)))) (by decide +kernel)
private theorem p9040587187 : Nat.Prime 9040587187 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (2969, 1), (507499, 1)]) (.cons p2 (.cons p3 (.cons p2969 (.cons p507499 .nil)))) (by decide +kernel)
private theorem row23769 : Covered 23769 23770 :=
  one (certified_pair (j:=23769) (d:=465) p9040586257 p9040587187 (by decide +kernel))
private theorem p2771719 : Nat.Prime 2771719 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (61, 1), (7573, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p7573 .nil)))) (by decide +kernel)
private theorem p9041347379 : Nat.Prime 9041347379 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (233, 1), (2771719, 1)]) (.cons p2 (.cons p7 (.cons p233 (.cons p2771719 .nil)))) (by decide +kernel)
private theorem p4139 : Nat.Prime 4139 :=
  certified_prime (a:=2) (f:=[(2, 1), (2069, 1)]) (.cons p2 (.cons p2069 .nil)) (by decide +kernel)
private theorem p49669 : Nat.Prime 49669 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (4139, 1)]) (.cons p2 (.cons p3 (.cons p4139 .nil))) (by decide +kernel)
private theorem p9041347409 : Nat.Prime 9041347409 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (31, 1), (367, 1), (49669, 1)]) (.cons p2 (.cons p31 (.cons p367 (.cons p49669 .nil)))) (by decide +kernel)
private theorem row23770 : Covered 23770 23771 :=
  one (certified_pair (j:=23770) (d:=15) p9041347379 p9041347409 (by decide +kernel))
private theorem p7741 : Nat.Prime 7741 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 2), (5, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43 .nil)))) (by decide +kernel)
private theorem p12153371 : Nat.Prime 12153371 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (157, 1), (7741, 1)]) (.cons p2 (.cons p5 (.cons p157 (.cons p7741 .nil)))) (by decide +kernel)
private theorem p2260527007 : Nat.Prime 2260527007 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (31, 1), (12153371, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p12153371 .nil)))) (by decide +kernel)
private theorem p9042108029 : Nat.Prime 9042108029 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (2260527007, 1)]) (.cons p2 (.cons p2260527007 .nil)) (by decide +kernel)
private theorem p127717 : Nat.Prime 127717 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (29, 1), (367, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p367 .nil)))) (by decide +kernel)
private theorem p9042108167 : Nat.Prime 9042108167 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 1), (13, 1), (389, 1), (127717, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p389 (.cons p127717 .nil))))) (by decide +kernel)
private theorem row23771 : Covered 23771 23772 :=
  one (certified_pair (j:=23771) (d:=69) p9042108029 p9042108167 (by decide +kernel))
private theorem p2267 : Nat.Prime 2267 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (103, 1)]) (.cons p2 (.cons p11 (.cons p103 .nil))) (by decide +kernel)
private theorem p19553 : Nat.Prime 19553 :=
  certified_prime (a:=3) (f:=[(2, 5), (13, 1), (47, 1)]) (.cons p2 (.cons p13 (.cons p47 .nil))) (by decide +kernel)
private theorem p39107 : Nat.Prime 39107 :=
  certified_prime (a:=2) (f:=[(2, 1), (19553, 1)]) (.cons p2 (.cons p19553 .nil)) (by decide +kernel)
private theorem p9042868039 : Nat.Prime 9042868039 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (2267, 1), (39107, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p2267 (.cons p39107 .nil))))) (by decide +kernel)
private theorem p10837 : Nat.Prime 10837 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (7, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p43 .nil)))) (by decide +kernel)
private theorem p9042869629 : Nat.Prime 9042869629 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 2), (13, 1), (1783, 1), (10837, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p1783 (.cons p10837 .nil))))) (by decide +kernel)
private theorem row23772 : Covered 23772 23773 :=
  one (certified_pair (j:=23772) (d:=795) p9042868039 p9042869629 (by decide +kernel))
private theorem p155924647 : Nat.Prime 155924647 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (653, 1), (2341, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p653 (.cons p2341 .nil))))) (by decide +kernel)
private theorem p9043629527 : Nat.Prime 9043629527 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (29, 1), (155924647, 1)]) (.cons p2 (.cons p29 (.cons p155924647 .nil))) (by decide +kernel)
private theorem p1657 : Nat.Prime 1657 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p39769 : Nat.Prime 39769 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (1657, 1)]) (.cons p2 (.cons p3 (.cons p1657 .nil))) (by decide +kernel)
private theorem p9043629677 : Nat.Prime 9043629677 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (139, 1), (409, 1), (39769, 1)]) (.cons p2 (.cons p139 (.cons p409 (.cons p39769 .nil)))) (by decide +kernel)
private theorem row23773 : Covered 23773 23774 :=
  one (certified_pair (j:=23773) (d:=75) p9043629527 p9043629677 (by decide +kernel))
private theorem p323013937 : Nat.Prime 323013937 :=
  certified_prime (a:=15) (f:=[(2, 4), (3, 1), (7, 1), (43, 1), (79, 1), (283, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p43 (.cons p79 (.cons p283 .nil)))))) (by decide +kernel)
private theorem p9044390237 : Nat.Prime 9044390237 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (323013937, 1)]) (.cons p2 (.cons p7 (.cons p323013937 .nil))) (by decide +kernel)
private theorem p13729 : Nat.Prime 13729 :=
  certified_prime (a:=23) (f:=[(2, 5), (3, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p54917 : Nat.Prime 54917 :=
  certified_prime (a:=2) (f:=[(2, 2), (13729, 1)]) (.cons p2 (.cons p13729 .nil)) (by decide +kernel)
private theorem p4522195283 : Nat.Prime 4522195283 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (11, 1), (19, 1), (197, 1), (54917, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p197 (.cons p54917 .nil))))) (by decide +kernel)
private theorem p9044390567 : Nat.Prime 9044390567 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (4522195283, 1)]) (.cons p2 (.cons p4522195283 .nil)) (by decide +kernel)
private theorem row23774 : Covered 23774 23775 :=
  one (certified_pair (j:=23774) (d:=165) p9044390237 p9044390567 (by decide +kernel))
private theorem p601 : Nat.Prime 601 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p70919 : Nat.Prime 70919 :=
  certified_prime (a:=7) (f:=[(2, 1), (59, 1), (601, 1)]) (.cons p2 (.cons p59 (.cons p601 .nil))) (by decide +kernel)
private theorem p9045151099 : Nat.Prime 9045151099 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (29, 1), (733, 1), (70919, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p733 (.cons p70919 .nil))))) (by decide +kernel)
private theorem p9045151369 : Nat.Prime 9045151369 :=
  certified_prime_with_fuel (fuel:=34) (a:=17) (f:=[(2, 3), (3, 1), (11, 1), (41, 1), (311, 1), (2687, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p41 (.cons p311 (.cons p2687 .nil)))))) (by decide +kernel)
private theorem row23775 : Covered 23775 23776 :=
  one (certified_pair (j:=23775) (d:=135) p9045151099 p9045151369 (by decide +kernel))
private theorem p3389 : Nat.Prime 3389 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (11, 2)]) (.cons p2 (.cons p7 (.cons p11 .nil))) (by decide +kernel)
private theorem p190657 : Nat.Prime 190657 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 2), (331, 1)]) (.cons p2 (.cons p3 (.cons p331 .nil))) (by decide +kernel)
private theorem p9045912023 : Nat.Prime 9045912023 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 1), (3389, 1), (190657, 1)]) (.cons p2 (.cons p7 (.cons p3389 (.cons p190657 .nil)))) (by decide +kernel)
private theorem p2017 : Nat.Prime 2017 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p1500649 : Nat.Prime 1500649 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (31, 1), (2017, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p2017 .nil)))) (by decide +kernel)
private theorem p9045912173 : Nat.Prime 9045912173 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (11, 1), (137, 1), (1500649, 1)]) (.cons p2 (.cons p11 (.cons p137 (.cons p1500649 .nil)))) (by decide +kernel)
private theorem row23776 : Covered 23776 23777 :=
  one (certified_pair (j:=23776) (d:=75) p9045912023 p9045912173 (by decide +kernel))
private theorem p154681 : Nat.Prime 154681 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (5, 1), (1289, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1289 .nil)))) (by decide +kernel)
private theorem p9046672967 : Nat.Prime 9046672967 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (29243, 1), (154681, 1)]) (.cons p2 (.cons p29243 (.cons p154681 .nil))) (by decide +kernel)
private theorem p9046673021 : Nat.Prime 9046673021 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (7, 3), (11, 1), (101, 1), (1187, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p101 (.cons p1187 .nil)))))) (by decide +kernel)
private theorem row23777 : Covered 23777 23778 :=
  one (certified_pair (j:=23777) (d:=27) p9046672967 p9046673021 (by decide +kernel))
private theorem p9047433781 : Nat.Prime 9047433781 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 2), (3, 3), (5, 1), (7, 1), (11, 2), (131, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p131 (.cons p151 .nil))))))) (by decide +kernel)
private theorem p827 : Nat.Prime 827 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (59, 1)]) (.cons p2 (.cons p7 (.cons p59 .nil))) (by decide +kernel)
private theorem p14887 : Nat.Prime 14887 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (827, 1)]) (.cons p2 (.cons p3 (.cons p827 .nil))) (by decide +kernel)
private theorem p1042091 : Nat.Prime 1042091 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (14887, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p14887 .nil)))) (by decide +kernel)
private theorem p9047434063 : Nat.Prime 9047434063 :=
  certified_prime_with_fuel (fuel:=34) (a:=21) (f:=[(2, 1), (3, 1), (1447, 1), (1042091, 1)]) (.cons p2 (.cons p3 (.cons p1447 (.cons p1042091 .nil)))) (by decide +kernel)
private theorem row23778 : Covered 23778 23779 :=
  one (certified_pair (j:=23778) (d:=141) p9047433781 p9047434063 (by decide +kernel))
private theorem p991 : Nat.Prime 991 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p2262048673 : Nat.Prime 2262048673 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (13, 1), (31, 1), (59, 1), (991, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p31 (.cons p59 (.cons p991 .nil)))))) (by decide +kernel)
private theorem p9048194693 : Nat.Prime 9048194693 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (2262048673, 1)]) (.cons p2 (.cons p2262048673 .nil)) (by decide +kernel)
private theorem p3001 : Nat.Prime 3001 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 1), (5, 3)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p904819507 : Nat.Prime 904819507 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (31, 1), (1621, 1), (3001, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p1621 (.cons p3001 .nil))))) (by decide +kernel)
private theorem p9048195071 : Nat.Prime 9048195071 :=
  certified_prime_with_fuel (fuel:=34) (a:=22) (f:=[(2, 1), (5, 1), (904819507, 1)]) (.cons p2 (.cons p5 (.cons p904819507 .nil))) (by decide +kernel)
private theorem row23779 : Covered 23779 23780 :=
  one (certified_pair (j:=23779) (d:=189) p9048194693 p9048195071 (by decide +kernel))
private theorem p29537 : Nat.Prime 29537 :=
  certified_prime (a:=3) (f:=[(2, 5), (13, 1), (71, 1)]) (.cons p2 (.cons p13 (.cons p71 .nil))) (by decide +kernel)
private theorem p19671643 : Nat.Prime 19671643 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (37, 1), (29537, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p29537 .nil)))) (by decide +kernel)
private theorem p9048955781 : Nat.Prime 9048955781 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (23, 1), (19671643, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p19671643 .nil)))) (by decide +kernel)
private theorem p1063 : Nat.Prime 1063 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (59, 1)]) (.cons p2 (.cons p3 (.cons p59 .nil))) (by decide +kernel)
private theorem p6379 : Nat.Prime 6379 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1063, 1)]) (.cons p2 (.cons p3 (.cons p1063 .nil))) (by decide +kernel)
private theorem p15091 : Nat.Prime 15091 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (503, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p503 .nil)))) (by decide +kernel)
private theorem p9048955967 : Nat.Prime 9048955967 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (47, 1), (6379, 1), (15091, 1)]) (.cons p2 (.cons p47 (.cons p6379 (.cons p15091 .nil)))) (by decide +kernel)
private theorem row23780 : Covered 23780 23781 :=
  one (certified_pair (j:=23780) (d:=93) p9048955781 p9048955967 (by decide +kernel))
private theorem p1663 : Nat.Prime 1663 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (277, 1)]) (.cons p2 (.cons p3 (.cons p277 .nil))) (by decide +kernel)
private theorem p1721 : Nat.Prime 1721 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p43 .nil))) (by decide +kernel)
private theorem p9049716727 : Nat.Prime 9049716727 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (31, 1), (1663, 1), (1721, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p31 (.cons p1663 (.cons p1721 .nil)))))) (by decide +kernel)
private theorem p7309 : Nat.Prime 7309 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (7, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 .nil)))) (by decide +kernel)
private theorem p1607981 : Nat.Prime 1607981 :=
  certified_prime (a:=10) (f:=[(2, 2), (5, 1), (11, 1), (7309, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p7309 .nil)))) (by decide +kernel)
private theorem p9049717069 : Nat.Prime 9049717069 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (67, 1), (1607981, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p67 (.cons p1607981 .nil))))) (by decide +kernel)
private theorem row23781 : Covered 23781 23782 :=
  one (certified_pair (j:=23781) (d:=171) p9049716727 p9049717069 (by decide +kernel))
private theorem p2287 : Nat.Prime 2287 :=
  certified_prime (a:=19) (f:=[(2, 1), (3, 2), (127, 1)]) (.cons p2 (.cons p3 (.cons p127 .nil))) (by decide +kernel)
private theorem p9050477747 : Nat.Prime 9050477747 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (19, 1), (223, 1), (467, 1), (2287, 1)]) (.cons p2 (.cons p19 (.cons p223 (.cons p467 (.cons p2287 .nil))))) (by decide +kernel)
private theorem p6577 : Nat.Prime 6577 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p137 .nil))) (by decide +kernel)
private theorem p9050478161 : Nat.Prime 9050478161 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (5, 1), (103, 1), (167, 1), (6577, 1)]) (.cons p2 (.cons p5 (.cons p103 (.cons p167 (.cons p6577 .nil))))) (by decide +kernel)
private theorem row23782 : Covered 23782 23783 :=
  one (certified_pair (j:=23782) (d:=207) p9050477747 p9050478161 (by decide +kernel))
private theorem p2549 : Nat.Prime 2549 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (13, 1)]) (.cons p2 (.cons p7 (.cons p13 .nil))) (by decide +kernel)
private theorem p136573 : Nat.Prime 136573 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (19, 1), (599, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p599 .nil)))) (by decide +kernel)
private theorem p9051239003 : Nat.Prime 9051239003 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (13, 1), (2549, 1), (136573, 1)]) (.cons p2 (.cons p13 (.cons p2549 (.cons p136573 .nil)))) (by decide +kernel)
private theorem p17406229 : Nat.Prime 17406229 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (7, 1), (43, 1), (61, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p43 (.cons p61 (.cons p79 .nil)))))) (by decide +kernel)
private theorem p9051239081 : Nat.Prime 9051239081 :=
  certified_prime_with_fuel (fuel:=34) (a:=17) (f:=[(2, 3), (5, 1), (13, 1), (17406229, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p17406229 .nil)))) (by decide +kernel)
private theorem row23783 : Covered 23783 23784 :=
  one (certified_pair (j:=23783) (d:=39) p9051239003 p9051239081 (by decide +kernel))
private theorem p809 : Nat.Prime 809 :=
  certified_prime (a:=3) (f:=[(2, 3), (101, 1)]) (.cons p2 (.cons p101 .nil)) (by decide +kernel)
private theorem p63103 : Nat.Prime 63103 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (809, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p809 .nil)))) (by decide +kernel)
private theorem p35085269 : Nat.Prime 35085269 :=
  certified_prime (a:=2) (f:=[(2, 2), (139, 1), (63103, 1)]) (.cons p2 (.cons p139 (.cons p63103 .nil))) (by decide +kernel)
private theorem p9051999403 : Nat.Prime 9051999403 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (43, 1), (35085269, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p35085269 .nil)))) (by decide +kernel)
private theorem p38447 : Nat.Prime 38447 :=
  certified_prime (a:=5) (f:=[(2, 1), (47, 1), (409, 1)]) (.cons p2 (.cons p47 (.cons p409 .nil))) (by decide +kernel)
private theorem p230683 : Nat.Prime 230683 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (38447, 1)]) (.cons p2 (.cons p3 (.cons p38447 .nil))) (by decide +kernel)
private theorem p9052000921 : Nat.Prime 9052000921 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 3), (3, 2), (5, 1), (109, 1), (230683, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p109 (.cons p230683 .nil))))) (by decide +kernel)
private theorem row23784 : Covered 23784 23785 :=
  one (certified_pair (j:=23784) (d:=759) p9051999403 p9052000921 (by decide +kernel))
private theorem p202577 : Nat.Prime 202577 :=
  certified_prime (a:=3) (f:=[(2, 4), (11, 1), (1151, 1)]) (.cons p2 (.cons p11 (.cons p1151 .nil))) (by decide +kernel)
private theorem p59557639 : Nat.Prime 59557639 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (7, 2), (202577, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p202577 .nil)))) (by decide +kernel)
private theorem p238230557 : Nat.Prime 238230557 :=
  certified_prime (a:=2) (f:=[(2, 2), (59557639, 1)]) (.cons p2 (.cons p59557639 .nil)) (by decide +kernel)
private theorem p9052761167 : Nat.Prime 9052761167 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (19, 1), (238230557, 1)]) (.cons p2 (.cons p19 (.cons p238230557 .nil))) (by decide +kernel)
private theorem p1021 : Nat.Prime 1021 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p12253 : Nat.Prime 12253 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1021, 1)]) (.cons p2 (.cons p3 (.cons p1021 .nil))) (by decide +kernel)
private theorem p9052761461 : Nat.Prime 9052761461 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (17, 1), (41, 1), (53, 1), (12253, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p41 (.cons p53 (.cons p12253 .nil)))))) (by decide +kernel)
private theorem row23785 : Covered 23785 23786 :=
  one (certified_pair (j:=23785) (d:=147) p9052761167 p9052761461 (by decide +kernel))
private theorem p24078517 : Nat.Prime 24078517 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (11, 2), (23, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p23 (.cons p103 .nil)))))) (by decide +kernel)
private theorem p9053522393 : Nat.Prime 9053522393 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (47, 1), (24078517, 1)]) (.cons p2 (.cons p47 (.cons p24078517 .nil))) (by decide +kernel)
private theorem p2683 : Nat.Prime 2683 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (149, 1)]) (.cons p2 (.cons p3 (.cons p149 .nil))) (by decide +kernel)
private theorem p1223449 : Nat.Prime 1223449 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (19, 1), (2683, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p2683 .nil)))) (by decide +kernel)
private theorem p4526761301 : Nat.Prime 4526761301 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 2), (5, 2), (37, 1), (1223449, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p1223449 .nil)))) (by decide +kernel)
private theorem p9053522603 : Nat.Prime 9053522603 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (4526761301, 1)]) (.cons p2 (.cons p4526761301 .nil)) (by decide +kernel)
private theorem row23786 : Covered 23786 23787 :=
  one (certified_pair (j:=23786) (d:=105) p9053522393 p9053522603 (by decide +kernel))
private theorem p881 : Nat.Prime 881 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (11, 1)]) (.cons p2 (.cons p5 (.cons p11 .nil))) (by decide +kernel)
private theorem p9054283681 : Nat.Prime 9054283681 :=
  certified_prime_with_fuel (fuel:=34) (a:=17) (f:=[(2, 5), (3, 4), (5, 1), (13, 1), (61, 1), (881, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p61 (.cons p881 .nil)))))) (by decide +kernel)
private theorem p1019 : Nat.Prime 1019 :=
  certified_prime (a:=2) (f:=[(2, 1), (509, 1)]) (.cons p2 (.cons p509 .nil)) (by decide +kernel)
private theorem p148091 : Nat.Prime 148091 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (59, 1), (251, 1)]) (.cons p2 (.cons p5 (.cons p59 (.cons p251 .nil)))) (by decide +kernel)
private theorem p1509047291 : Nat.Prime 1509047291 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (1019, 1), (148091, 1)]) (.cons p2 (.cons p5 (.cons p1019 (.cons p148091 .nil)))) (by decide +kernel)
private theorem p9054283747 : Nat.Prime 9054283747 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (1509047291, 1)]) (.cons p2 (.cons p3 (.cons p1509047291 .nil))) (by decide +kernel)
private theorem row23787 : Covered 23787 23788 :=
  one (certified_pair (j:=23787) (d:=33) p9054283681 p9054283747 (by decide +kernel))
private theorem p1787 : Nat.Prime 1787 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (47, 1)]) (.cons p2 (.cons p19 (.cons p47 .nil))) (by decide +kernel)
private theorem p27539 : Nat.Prime 27539 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (281, 1)]) (.cons p2 (.cons p7 (.cons p281 .nil))) (by decide +kernel)
private theorem p9055043513 : Nat.Prime 9055043513 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (23, 1), (1787, 1), (27539, 1)]) (.cons p2 (.cons p23 (.cons p1787 (.cons p27539 .nil)))) (by decide +kernel)
private theorem p3917 : Nat.Prime 3917 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (89, 1)]) (.cons p2 (.cons p11 (.cons p89 .nil))) (by decide +kernel)
private theorem p9055046411 : Nat.Prime 9055046411 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (19, 1), (23, 3), (3917, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p23 (.cons p3917 .nil))))) (by decide +kernel)
private theorem row23788 : Covered 23788 23789 :=
  one (certified_pair (j:=23788) (d:=1449) p9055043513 p9055046411 (by decide +kernel))
private theorem p2269 : Nat.Prime 2269 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 4), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p181116119 : Nat.Prime 181116119 :=
  certified_prime (a:=7) (f:=[(2, 1), (107, 1), (373, 1), (2269, 1)]) (.cons p2 (.cons p107 (.cons p373 (.cons p2269 .nil)))) (by decide +kernel)
private theorem p9055805951 : Nat.Prime 9055805951 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (5, 2), (181116119, 1)]) (.cons p2 (.cons p5 (.cons p181116119 .nil))) (by decide +kernel)
private theorem p5077 : Nat.Prime 5077 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p152311 : Nat.Prime 152311 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 1), (5, 1), (5077, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p5077 .nil)))) (by decide +kernel)
private theorem p2436977 : Nat.Prime 2436977 :=
  certified_prime (a:=3) (f:=[(2, 4), (152311, 1)]) (.cons p2 (.cons p152311 .nil)) (by decide +kernel)
private theorem p9055806533 : Nat.Prime 9055806533 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (929, 1), (2436977, 1)]) (.cons p2 (.cons p929 (.cons p2436977 .nil))) (by decide +kernel)
private theorem row23789 : Covered 23789 23790 :=
  one (certified_pair (j:=23789) (d:=291) p9055805951 p9055806533 (by decide +kernel))
private theorem p10781 : Nat.Prime 10781 :=
  certified_prime (a:=10) (f:=[(2, 2), (5, 1), (7, 2), (11, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p927167 : Nat.Prime 927167 :=
  certified_prime (a:=10) (f:=[(2, 1), (43, 1), (10781, 1)]) (.cons p2 (.cons p43 (.cons p10781 .nil))) (by decide +kernel)
private theorem p68610359 : Nat.Prime 68610359 :=
  certified_prime (a:=11) (f:=[(2, 1), (37, 1), (927167, 1)]) (.cons p2 (.cons p37 (.cons p927167 .nil))) (by decide +kernel)
private theorem p9056567389 : Nat.Prime 9056567389 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 2), (3, 1), (11, 1), (68610359, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p68610359 .nil)))) (by decide +kernel)
private theorem p1694083 : Nat.Prime 1694083 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (37, 1), (587, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p37 (.cons p587 .nil))))) (by decide +kernel)
private theorem p9056567719 : Nat.Prime 9056567719 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (3, 5), (11, 1), (1694083, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p1694083 .nil)))) (by decide +kernel)
private theorem row23790 : Covered 23790 23791 :=
  one (certified_pair (j:=23790) (d:=165) p9056567389 p9056567719 (by decide +kernel))
private theorem p3526997 : Nat.Prime 3526997 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (71, 1), (1129, 1)]) (.cons p2 (.cons p11 (.cons p71 (.cons p1129 .nil)))) (by decide +kernel)
private theorem p21161983 : Nat.Prime 21161983 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (3526997, 1)]) (.cons p2 (.cons p3 (.cons p3526997 .nil))) (by decide +kernel)
private theorem p4528664363 : Nat.Prime 4528664363 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (107, 1), (21161983, 1)]) (.cons p2 (.cons p107 (.cons p21161983 .nil))) (by decide +kernel)
private theorem p9057328727 : Nat.Prime 9057328727 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (4528664363, 1)]) (.cons p2 (.cons p4528664363 .nil)) (by decide +kernel)
private theorem p9057329069 : Nat.Prime 9057329069 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (23, 1), (29, 1), (59, 1), (163, 1), (353, 1)]) (.cons p2 (.cons p23 (.cons p29 (.cons p59 (.cons p163 (.cons p353 .nil)))))) (by decide +kernel)
private theorem row23791 : Covered 23791 23792 :=
  one (certified_pair (j:=23791) (d:=171) p9057328727 p9057329069 (by decide +kernel))
private theorem p226452253 : Nat.Prime 226452253 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (53, 1), (61, 1), (449, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p53 (.cons p61 (.cons p449 .nil)))))) (by decide +kernel)
private theorem p9058090121 : Nat.Prime 9058090121 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 1), (226452253, 1)]) (.cons p2 (.cons p5 (.cons p226452253 .nil))) (by decide +kernel)
private theorem p11897 : Nat.Prime 11897 :=
  certified_prime (a:=3) (f:=[(2, 3), (1487, 1)]) (.cons p2 (.cons p1487 .nil)) (by decide +kernel)
private theorem p58818769 : Nat.Prime 58818769 :=
  certified_prime (a:=19) (f:=[(2, 4), (3, 1), (103, 1), (11897, 1)]) (.cons p2 (.cons p3 (.cons p103 (.cons p11897 .nil)))) (by decide +kernel)
private theorem p9058090427 : Nat.Prime 9058090427 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (11, 1), (58818769, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p58818769 .nil)))) (by decide +kernel)
private theorem row23792 : Covered 23792 23793 :=
  one (certified_pair (j:=23792) (d:=153) p9058090121 p9058090427 (by decide +kernel))
private theorem p61979 : Nat.Prime 61979 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (19, 1), (233, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p233 .nil)))) (by decide +kernel)
private theorem p71895641 : Nat.Prime 71895641 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (29, 1), (61979, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p61979 .nil)))) (by decide +kernel)
private theorem p9058850767 : Nat.Prime 9058850767 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (71895641, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p71895641 .nil)))) (by decide +kernel)
private theorem p5944129 : Nat.Prime 5944129 :=
  certified_prime (a:=31) (f:=[(2, 6), (3, 1), (83, 1), (373, 1)]) (.cons p2 (.cons p3 (.cons p83 (.cons p373 .nil)))) (by decide +kernel)
private theorem p9058852597 : Nat.Prime 9058852597 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 2), (3, 1), (127, 1), (5944129, 1)]) (.cons p2 (.cons p3 (.cons p127 (.cons p5944129 .nil)))) (by decide +kernel)
private theorem row23793 : Covered 23793 23794 :=
  one (certified_pair (j:=23793) (d:=915) p9058850767 p9058852597 (by decide +kernel))
private theorem p1753 : Nat.Prime 1753 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p73 .nil))) (by decide +kernel)
private theorem p43067 : Nat.Prime 43067 :=
  certified_prime (a:=2) (f:=[(2, 1), (61, 1), (353, 1)]) (.cons p2 (.cons p61 (.cons p353 .nil))) (by decide +kernel)
private theorem p258403 : Nat.Prime 258403 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (43067, 1)]) (.cons p2 (.cons p3 (.cons p43067 .nil))) (by decide +kernel)
private theorem p2584031 : Nat.Prime 2584031 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (258403, 1)]) (.cons p2 (.cons p5 (.cons p258403 .nil))) (by decide +kernel)
private theorem p9059612687 : Nat.Prime 9059612687 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (1753, 1), (2584031, 1)]) (.cons p2 (.cons p1753 (.cons p2584031 .nil))) (by decide +kernel)
private theorem p1579 : Nat.Prime 1579 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (263, 1)]) (.cons p2 (.cons p3 (.cons p263 .nil))) (by decide +kernel)
private theorem p1423 : Nat.Prime 1423 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (79, 1)]) (.cons p2 (.cons p3 (.cons p79 .nil))) (by decide +kernel)
private theorem p204913 : Nat.Prime 204913 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 2), (1423, 1)]) (.cons p2 (.cons p3 (.cons p1423 .nil))) (by decide +kernel)
private theorem p9059613557 : Nat.Prime 9059613557 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (1579, 1), (204913, 1)]) (.cons p2 (.cons p7 (.cons p1579 (.cons p204913 .nil)))) (by decide +kernel)
private theorem row23794 : Covered 23794 23795 :=
  one (certified_pair (j:=23794) (d:=435) p9059612687 p9059613557 (by decide +kernel))
private theorem p4021 : Nat.Prime 4021 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p67 .nil)))) (by decide +kernel)
private theorem p2265093637 : Nat.Prime 2265093637 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (23, 1), (157, 1), (4021, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p23 (.cons p157 (.cons p4021 .nil)))))) (by decide +kernel)
private theorem p9060374549 : Nat.Prime 9060374549 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (2265093637, 1)]) (.cons p2 (.cons p2265093637 .nil)) (by decide +kernel)
private theorem p1697 : Nat.Prime 1697 :=
  certified_prime (a:=3) (f:=[(2, 5), (53, 1)]) (.cons p2 (.cons p53 .nil)) (by decide +kernel)
private theorem p22433 : Nat.Prime 22433 :=
  certified_prime (a:=3) (f:=[(2, 5), (701, 1)]) (.cons p2 (.cons p701 .nil)) (by decide +kernel)
private theorem p9060374639 : Nat.Prime 9060374639 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (7, 1), (17, 1), (1697, 1), (22433, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p1697 (.cons p22433 .nil))))) (by decide +kernel)
private theorem row23795 : Covered 23795 23796 :=
  one (certified_pair (j:=23795) (d:=45) p9060374549 p9060374639 (by decide +kernel))
private theorem p283763 : Nat.Prime 283763 :=
  certified_prime (a:=2) (f:=[(2, 1), (53, 1), (2677, 1)]) (.cons p2 (.cons p53 (.cons p2677 .nil))) (by decide +kernel)
private theorem p567527 : Nat.Prime 567527 :=
  certified_prime (a:=5) (f:=[(2, 1), (283763, 1)]) (.cons p2 (.cons p283763 .nil)) (by decide +kernel)
private theorem p9061136083 : Nat.Prime 9061136083 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (3, 2), (887, 1), (567527, 1)]) (.cons p2 (.cons p3 (.cons p887 (.cons p567527 .nil)))) (by decide +kernel)
private theorem p3967 : Nat.Prime 3967 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (661, 1)]) (.cons p2 (.cons p3 (.cons p661 .nil))) (by decide +kernel)
private theorem p26967667 : Nat.Prime 26967667 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (103, 1), (3967, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p103 (.cons p3967 .nil))))) (by decide +kernel)
private theorem p9061136113 : Nat.Prime 9061136113 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 4), (3, 1), (7, 1), (26967667, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p26967667 .nil)))) (by decide +kernel)
private theorem row23796 : Covered 23796 23797 :=
  one (certified_pair (j:=23796) (d:=15) p9061136083 p9061136113 (by decide +kernel))
private theorem p769 : Nat.Prime 769 :=
  certified_prime (a:=11) (f:=[(2, 8), (3, 1)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p7551581 : Nat.Prime 7551581 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (491, 1), (769, 1)]) (.cons p2 (.cons p5 (.cons p491 (.cons p769 .nil)))) (by decide +kernel)
private theorem p90618973 : Nat.Prime 90618973 :=
  certified_prime (a:=14) (f:=[(2, 2), (3, 1), (7551581, 1)]) (.cons p2 (.cons p3 (.cons p7551581 .nil))) (by decide +kernel)
private theorem p9061897301 : Nat.Prime 9061897301 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 2), (90618973, 1)]) (.cons p2 (.cons p5 (.cons p90618973 .nil))) (by decide +kernel)
private theorem p18757 : Nat.Prime 18757 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (521, 1)]) (.cons p2 (.cons p3 (.cons p521 .nil))) (by decide +kernel)
private theorem p562711 : Nat.Prime 562711 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (18757, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p18757 .nil)))) (by decide +kernel)
private theorem p411904453 : Nat.Prime 411904453 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (61, 1), (562711, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p562711 .nil)))) (by decide +kernel)
private theorem p9061897967 : Nat.Prime 9061897967 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 1), (11, 1), (411904453, 1)]) (.cons p2 (.cons p11 (.cons p411904453 .nil))) (by decide +kernel)
private theorem row23797 : Covered 23797 23798 :=
  one (certified_pair (j:=23797) (d:=333) p9061897301 p9061897967 (by decide +kernel))
private theorem p156059 : Nat.Prime 156059 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (71, 1), (157, 1)]) (.cons p2 (.cons p7 (.cons p71 (.cons p157 .nil)))) (by decide +kernel)
private theorem p647332733 : Nat.Prime 647332733 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (61, 1), (156059, 1)]) (.cons p2 (.cons p17 (.cons p61 (.cons p156059 .nil)))) (by decide +kernel)
private theorem p9062658263 : Nat.Prime 9062658263 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 1), (647332733, 1)]) (.cons p2 (.cons p7 (.cons p647332733 .nil))) (by decide +kernel)
private theorem p463 : Nat.Prime 463 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p3823 : Nat.Prime 3823 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p978689 : Nat.Prime 978689 :=
  certified_prime (a:=3) (f:=[(2, 8), (3823, 1)]) (.cons p2 (.cons p3823 .nil)) (by decide +kernel)
private theorem p9062660141 : Nat.Prime 9062660141 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (463, 1), (978689, 1)]) (.cons p2 (.cons p5 (.cons p463 (.cons p978689 .nil)))) (by decide +kernel)
private theorem row23798 : Covered 23798 23799 :=
  one (certified_pair (j:=23798) (d:=939) p9062658263 p9062660141 (by decide +kernel))
private theorem p2237 : Nat.Prime 2237 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (43, 1)]) (.cons p2 (.cons p13 (.cons p43 .nil))) (by decide +kernel)
private theorem p3517 : Nat.Prime 3517 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (293, 1)]) (.cons p2 (.cons p3 (.cons p293 .nil))) (by decide +kernel)
private theorem p337633 : Nat.Prime 337633 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (3517, 1)]) (.cons p2 (.cons p3 (.cons p3517 .nil))) (by decide +kernel)
private theorem p9063420253 : Nat.Prime 9063420253 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (2237, 1), (337633, 1)]) (.cons p2 (.cons p3 (.cons p2237 (.cons p337633 .nil)))) (by decide +kernel)
private theorem p2473 : Nat.Prime 2473 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p103 .nil))) (by decide +kernel)
private theorem p9063421351 : Nat.Prime 9063421351 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (53, 1), (461, 1), (2473, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p53 (.cons p461 (.cons p2473 .nil)))))) (by decide +kernel)
private theorem row23799 : Covered 23799 23800 :=
  one (certified_pair (j:=23799) (d:=549) p9063420253 p9063421351 (by decide +kernel))
private theorem p45691 : Nat.Prime 45691 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (1523, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1523 .nil)))) (by decide +kernel)
private theorem p5939831 : Nat.Prime 5939831 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (13, 1), (45691, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p45691 .nil)))) (by decide +kernel)
private theorem p9064182107 : Nat.Prime 9064182107 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (109, 1), (5939831, 1)]) (.cons p2 (.cons p7 (.cons p109 (.cons p5939831 .nil)))) (by decide +kernel)
private theorem p9064182761 : Nat.Prime 9064182761 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 1), (61, 1), (109, 1), (173, 1), (197, 1)]) (.cons p2 (.cons p5 (.cons p61 (.cons p109 (.cons p173 (.cons p197 .nil)))))) (by decide +kernel)
private theorem row23800 : Covered 23800 23801 :=
  one (certified_pair (j:=23800) (d:=327) p9064182107 p9064182761 (by decide +kernel))
private theorem p5689 : Nat.Prime 5689 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (79, 1)]) (.cons p2 (.cons p3 (.cons p79 .nil))) (by decide +kernel)
private theorem p238551149 : Nat.Prime 238551149 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (953, 1), (5689, 1)]) (.cons p2 (.cons p11 (.cons p953 (.cons p5689 .nil)))) (by decide +kernel)
private theorem p9064943663 : Nat.Prime 9064943663 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (19, 1), (238551149, 1)]) (.cons p2 (.cons p19 (.cons p238551149 .nil))) (by decide +kernel)
private theorem p364171 : Nat.Prime 364171 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (61, 1), (199, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p61 (.cons p199 .nil))))) (by decide +kernel)
private theorem p9064944533 : Nat.Prime 9064944533 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 2), (127, 1), (364171, 1)]) (.cons p2 (.cons p7 (.cons p127 (.cons p364171 .nil)))) (by decide +kernel)
private theorem row23801 : Covered 23801 23802 :=
  one (certified_pair (j:=23801) (d:=435) p9064943663 p9064944533 (by decide +kernel))
private theorem p7013 : Nat.Prime 7013 :=
  certified_prime (a:=2) (f:=[(2, 2), (1753, 1)]) (.cons p2 (.cons p1753 .nil)) (by decide +kernel)
private theorem p9065705101 : Nat.Prime 9065705101 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (5, 2), (31, 1), (139, 1), (7013, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 (.cons p139 (.cons p7013 .nil)))))) (by decide +kernel)
private theorem p180779 : Nat.Prime 180779 :=
  certified_prime (a:=6) (f:=[(2, 1), (13, 1), (17, 1), (409, 1)]) (.cons p2 (.cons p13 (.cons p17 (.cons p409 .nil)))) (by decide +kernel)
private theorem p7592719 : Nat.Prime 7592719 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (180779, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p180779 .nil)))) (by decide +kernel)
private theorem p9065706487 : Nat.Prime 9065706487 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (199, 1), (7592719, 1)]) (.cons p2 (.cons p3 (.cons p199 (.cons p7592719 .nil)))) (by decide +kernel)
private theorem row23802 : Covered 23802 23803 :=
  one (certified_pair (j:=23802) (d:=693) p9065705101 p9065706487 (by decide +kernel))
private theorem p13333039 : Nat.Prime 13333039 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (31, 1), (97, 1), (739, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p97 (.cons p739 .nil))))) (by decide +kernel)
private theorem p53332157 : Nat.Prime 53332157 :=
  certified_prime (a:=2) (f:=[(2, 2), (13333039, 1)]) (.cons p2 (.cons p13333039 .nil)) (by decide +kernel)
private theorem p9066466691 : Nat.Prime 9066466691 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (17, 1), (53332157, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p53332157 .nil)))) (by decide +kernel)
private theorem p23801 : Nat.Prime 23801 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (7, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p8853973 : Nat.Prime 8853973 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (31, 1), (23801, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p23801 .nil)))) (by decide +kernel)
private theorem p9066468353 : Nat.Prime 9066468353 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 10), (8853973, 1)]) (.cons p2 (.cons p8853973 .nil)) (by decide +kernel)
private theorem row23803 : Covered 23803 23804 :=
  one (certified_pair (j:=23803) (d:=831) p9066466691 p9066468353 (by decide +kernel))
private theorem p250753 : Nat.Prime 250753 :=
  certified_prime (a:=5) (f:=[(2, 7), (3, 1), (653, 1)]) (.cons p2 (.cons p3 (.cons p653 .nil))) (by decide +kernel)
private theorem p2266807121 : Nat.Prime 2266807121 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (113, 1), (250753, 1)]) (.cons p2 (.cons p5 (.cons p113 (.cons p250753 .nil)))) (by decide +kernel)
private theorem p4533614243 : Nat.Prime 4533614243 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (2266807121, 1)]) (.cons p2 (.cons p2266807121 .nil)) (by decide +kernel)
private theorem p9067228487 : Nat.Prime 9067228487 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (4533614243, 1)]) (.cons p2 (.cons p4533614243 .nil)) (by decide +kernel)
private theorem p2713 : Nat.Prime 2713 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p113 .nil))) (by decide +kernel)
private theorem p10853 : Nat.Prime 10853 :=
  certified_prime (a:=2) (f:=[(2, 2), (2713, 1)]) (.cons p2 (.cons p2713 .nil)) (by decide +kernel)
private theorem p347297 : Nat.Prime 347297 :=
  certified_prime (a:=3) (f:=[(2, 5), (10853, 1)]) (.cons p2 (.cons p10853 .nil)) (by decide +kernel)
private theorem p9067230077 : Nat.Prime 9067230077 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (61, 1), (107, 1), (347297, 1)]) (.cons p2 (.cons p61 (.cons p107 (.cons p347297 .nil)))) (by decide +kernel)
private theorem row23804 : Covered 23804 23805 :=
  one (certified_pair (j:=23804) (d:=795) p9067228487 p9067230077 (by decide +kernel))
private theorem p9067991011 : Nat.Prime 9067991011 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (53, 1), (307, 1), (1429, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p53 (.cons p307 (.cons p1429 .nil))))))) (by decide +kernel)
private theorem p127819 : Nat.Prime 127819 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 5), (263, 1)]) (.cons p2 (.cons p3 (.cons p263 .nil))) (by decide +kernel)
private theorem p9067991137 : Nat.Prime 9067991137 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 5), (3, 1), (739, 1), (127819, 1)]) (.cons p2 (.cons p3 (.cons p739 (.cons p127819 .nil)))) (by decide +kernel)
private theorem row23805 : Covered 23805 23806 :=
  one (certified_pair (j:=23805) (d:=63) p9067991011 p9067991137 (by decide +kernel))
private theorem p2477 : Nat.Prime 2477 :=
  certified_prime (a:=2) (f:=[(2, 2), (619, 1)]) (.cons p2 (.cons p619 .nil)) (by decide +kernel)
private theorem p28603 : Nat.Prime 28603 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (227, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p227 .nil)))) (by decide +kernel)
private theorem p9068752769 : Nat.Prime 9068752769 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 7), (2477, 1), (28603, 1)]) (.cons p2 (.cons p2477 (.cons p28603 .nil))) (by decide +kernel)
private theorem p14543 : Nat.Prime 14543 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (661, 1)]) (.cons p2 (.cons p11 (.cons p661 .nil))) (by decide +kernel)
private theorem p311791 : Nat.Prime 311791 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (19, 1), (547, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p547 .nil))))) (by decide +kernel)
private theorem p9068753027 : Nat.Prime 9068753027 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (14543, 1), (311791, 1)]) (.cons p2 (.cons p14543 (.cons p311791 .nil))) (by decide +kernel)
private theorem row23806 : Covered 23806 23807 :=
  one (certified_pair (j:=23806) (d:=129) p9068752769 p9068753027 (by decide +kernel))
private theorem p3542779 : Nat.Prime 3542779 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (19, 1), (1151, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p1151 .nil)))) (by decide +kernel)
private theorem p9069514241 : Nat.Prime 9069514241 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 9), (5, 1), (3542779, 1)]) (.cons p2 (.cons p5 (.cons p3542779 .nil))) (by decide +kernel)
private theorem p140617 : Nat.Prime 140617 :=
  certified_prime (a:=43) (f:=[(2, 3), (3, 4), (7, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 .nil)))) (by decide +kernel)
private theorem p9069515267 : Nat.Prime 9069515267 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (17, 1), (271, 1), (140617, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p271 (.cons p140617 .nil))))) (by decide +kernel)
private theorem row23807 : Covered 23807 23808 :=
  one (certified_pair (j:=23807) (d:=513) p9069514241 p9069515267 (by decide +kernel))
private theorem p32173 : Nat.Prime 32173 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (383, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p383 .nil)))) (by decide +kernel)
private theorem p9070276507 : Nat.Prime 9070276507 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (19, 1), (2473, 1), (32173, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p2473 (.cons p32173 .nil))))) (by decide +kernel)
private theorem p9070276777 : Nat.Prime 9070276777 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (3, 1), (11, 1), (97, 1), (271, 1), (1307, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p97 (.cons p271 (.cons p1307 .nil)))))) (by decide +kernel)
private theorem row23808 : Covered 23808 23809 :=
  one (certified_pair (j:=23808) (d:=135) p9070276507 p9070276777 (by decide +kernel))
private theorem p2671 : Nat.Prime 2671 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p89 .nil)))) (by decide +kernel)
private theorem p9968173 : Nat.Prime 9968173 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (311, 1), (2671, 1)]) (.cons p2 (.cons p3 (.cons p311 (.cons p2671 .nil)))) (by decide +kernel)
private theorem p9071037431 : Nat.Prime 9071037431 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (13, 1), (9968173, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p9968173 .nil))))) (by decide +kernel)
private theorem p10037 : Nat.Prime 10037 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (193, 1)]) (.cons p2 (.cons p13 (.cons p193 .nil))) (by decide +kernel)
private theorem p15858461 : Nat.Prime 15858461 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (79, 1), (10037, 1)]) (.cons p2 (.cons p5 (.cons p79 (.cons p10037 .nil)))) (by decide +kernel)
private theorem p9071039693 : Nat.Prime 9071039693 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (11, 1), (13, 1), (15858461, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p15858461 .nil)))) (by decide +kernel)
private theorem row23809 : Covered 23809 23810 :=
  one (certified_pair (j:=23809) (d:=1131) p9071037431 p9071039693 (by decide +kernel))
private theorem p2381 : Nat.Prime 2381 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p5953 : Nat.Prime 5953 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p23813 : Nat.Prime 23813 :=
  certified_prime (a:=2) (f:=[(2, 2), (5953, 1)]) (.cons p2 (.cons p5953 .nil)) (by decide +kernel)
private theorem p9071800481 : Nat.Prime 9071800481 :=
  certified_prime_with_fuel (fuel:=34) (a:=17) (f:=[(2, 5), (5, 1), (2381, 1), (23813, 1)]) (.cons p2 (.cons p5 (.cons p2381 (.cons p23813 .nil)))) (by decide +kernel)
private theorem p11789 : Nat.Prime 11789 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (421, 1)]) (.cons p2 (.cons p7 (.cons p421 .nil))) (by decide +kernel)
private theorem p32063 : Nat.Prime 32063 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (23, 1), (41, 1)]) (.cons p2 (.cons p17 (.cons p23 (.cons p41 .nil)))) (by decide +kernel)
private theorem p384757 : Nat.Prime 384757 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (32063, 1)]) (.cons p2 (.cons p3 (.cons p32063 .nil))) (by decide +kernel)
private theorem p9071800547 : Nat.Prime 9071800547 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (11789, 1), (384757, 1)]) (.cons p2 (.cons p11789 (.cons p384757 .nil))) (by decide +kernel)
private theorem row23810 : Covered 23810 23811 :=
  one (certified_pair (j:=23810) (d:=33) p9071800481 p9071800547 (by decide +kernel))
private theorem p1512093697 : Nat.Prime 1512093697 :=
  certified_prime (a:=5) (f:=[(2, 11), (3, 1), (17, 1), (31, 1), (467, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p31 (.cons p467 .nil))))) (by decide +kernel)
private theorem p9072562183 : Nat.Prime 9072562183 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (3, 1), (1512093697, 1)]) (.cons p2 (.cons p3 (.cons p1512093697 .nil))) (by decide +kernel)
private theorem p8494909 : Nat.Prime 8494909 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (43, 1), (101, 1), (163, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p101 (.cons p163 .nil))))) (by decide +kernel)
private theorem p9072562813 : Nat.Prime 9072562813 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (89, 1), (8494909, 1)]) (.cons p2 (.cons p3 (.cons p89 (.cons p8494909 .nil)))) (by decide +kernel)
private theorem row23811 : Covered 23811 23812 :=
  one (certified_pair (j:=23811) (d:=315) p9072562183 p9072562813 (by decide +kernel))
private theorem p3677 : Nat.Prime 3677 :=
  certified_prime (a:=2) (f:=[(2, 2), (919, 1)]) (.cons p2 (.cons p919 .nil)) (by decide +kernel)
private theorem p529489 : Nat.Prime 529489 :=
  certified_prime (a:=37) (f:=[(2, 4), (3, 2), (3677, 1)]) (.cons p2 (.cons p3 (.cons p3677 .nil))) (by decide +kernel)
private theorem p9530803 : Nat.Prime 9530803 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (529489, 1)]) (.cons p2 (.cons p3 (.cons p529489 .nil))) (by decide +kernel)
private theorem p9073324457 : Nat.Prime 9073324457 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (7, 1), (17, 1), (9530803, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p9530803 .nil)))) (by decide +kernel)
private theorem p37805519 : Nat.Prime 37805519 :=
  certified_prime (a:=11) (f:=[(2, 1), (17, 1), (467, 1), (2381, 1)]) (.cons p2 (.cons p17 (.cons p467 (.cons p2381 .nil)))) (by decide +kernel)
private theorem p907332457 : Nat.Prime 907332457 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (37805519, 1)]) (.cons p2 (.cons p3 (.cons p37805519 .nil))) (by decide +kernel)
private theorem p9073324571 : Nat.Prime 9073324571 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (907332457, 1)]) (.cons p2 (.cons p5 (.cons p907332457 .nil))) (by decide +kernel)
private theorem row23812 : Covered 23812 23813 :=
  one (certified_pair (j:=23812) (d:=57) p9073324457 p9073324571 (by decide +kernel))
private theorem p1553 : Nat.Prime 1553 :=
  certified_prime (a:=3) (f:=[(2, 4), (97, 1)]) (.cons p2 (.cons p97 .nil)) (by decide +kernel)
private theorem p292147 : Nat.Prime 292147 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 1), (29, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p29 (.cons p73 .nil))))) (by decide +kernel)
private theorem p9074085821 : Nat.Prime 9074085821 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (1553, 1), (292147, 1)]) (.cons p2 (.cons p5 (.cons p1553 (.cons p292147 .nil)))) (by decide +kernel)
private theorem p1301 : Nat.Prime 1301 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p3803 : Nat.Prime 3803 :=
  certified_prime (a:=2) (f:=[(2, 1), (1901, 1)]) (.cons p2 (.cons p1901 .nil)) (by decide +kernel)
private theorem p9074087303 : Nat.Prime 9074087303 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 1), (131, 1), (1301, 1), (3803, 1)]) (.cons p2 (.cons p7 (.cons p131 (.cons p1301 (.cons p3803 .nil))))) (by decide +kernel)
private theorem row23813 : Covered 23813 23814 :=
  one (certified_pair (j:=23813) (d:=741) p9074085821 p9074087303 (by decide +kernel))
private theorem p2647 : Nat.Prime 2647 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (7, 2)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p21006593 : Nat.Prime 21006593 :=
  certified_prime (a:=3) (f:=[(2, 8), (31, 1), (2647, 1)]) (.cons p2 (.cons p31 (.cons p2647 .nil))) (by decide +kernel)
private theorem p9074848177 : Nat.Prime 9074848177 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 4), (3, 3), (21006593, 1)]) (.cons p2 (.cons p3 (.cons p21006593 .nil))) (by decide +kernel)
private theorem p3391 : Nat.Prime 3391 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p113 .nil)))) (by decide +kernel)
private theorem p20347 : Nat.Prime 20347 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (3391, 1)]) (.cons p2 (.cons p3 (.cons p3391 .nil))) (by decide +kernel)
private theorem p1587067 : Nat.Prime 1587067 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (13, 1), (20347, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p20347 .nil)))) (by decide +kernel)
private theorem p9074849107 : Nat.Prime 9074849107 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (953, 1), (1587067, 1)]) (.cons p2 (.cons p3 (.cons p953 (.cons p1587067 .nil)))) (by decide +kernel)
private theorem row23814 : Covered 23814 23815 :=
  one (certified_pair (j:=23814) (d:=465) p9074848177 p9074849107 (by decide +kernel))
private theorem p31481 : Nat.Prime 31481 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (787, 1)]) (.cons p2 (.cons p5 (.cons p787 .nil))) (by decide +kernel)
private theorem p566659 : Nat.Prime 566659 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (31481, 1)]) (.cons p2 (.cons p3 (.cons p31481 .nil))) (by decide +kernel)
private theorem p206263877 : Nat.Prime 206263877 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (13, 1), (566659, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p566659 .nil)))) (by decide +kernel)
private theorem p9075610589 : Nat.Prime 9075610589 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (11, 1), (206263877, 1)]) (.cons p2 (.cons p11 (.cons p206263877 .nil))) (by decide +kernel)
private theorem p1181 : Nat.Prime 1181 :=
  certified_prime (a:=7) (f:=[(2, 2), (5, 1), (59, 1)]) (.cons p2 (.cons p5 (.cons p59 .nil))) (by decide +kernel)
private theorem p44879 : Nat.Prime 44879 :=
  certified_prime (a:=7) (f:=[(2, 1), (19, 1), (1181, 1)]) (.cons p2 (.cons p19 (.cons p1181 .nil))) (by decide +kernel)
private theorem p412527769 : Nat.Prime 412527769 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (383, 1), (44879, 1)]) (.cons p2 (.cons p3 (.cons p383 (.cons p44879 .nil)))) (by decide +kernel)
private theorem p9075610919 : Nat.Prime 9075610919 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (11, 1), (412527769, 1)]) (.cons p2 (.cons p11 (.cons p412527769 .nil))) (by decide +kernel)
private theorem row23815 : Covered 23815 23816 :=
  one (certified_pair (j:=23815) (d:=165) p9075610589 p9075610919 (by decide +kernel))
private theorem p5693 : Nat.Prime 5693 :=
  certified_prime (a:=2) (f:=[(2, 2), (1423, 1)]) (.cons p2 (.cons p1423 .nil)) (by decide +kernel)
private theorem p9076372673 : Nat.Prime 9076372673 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 6), (29, 1), (859, 1), (5693, 1)]) (.cons p2 (.cons p29 (.cons p859 (.cons p5693 .nil)))) (by decide +kernel)
private theorem p148793 : Nat.Prime 148793 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (2657, 1)]) (.cons p2 (.cons p7 (.cons p2657 .nil))) (by decide +kernel)
private theorem p74396501 : Nat.Prime 74396501 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 3), (148793, 1)]) (.cons p2 (.cons p5 (.cons p148793 .nil))) (by decide +kernel)
private theorem p9076373123 : Nat.Prime 9076373123 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (61, 1), (74396501, 1)]) (.cons p2 (.cons p61 (.cons p74396501 .nil))) (by decide +kernel)
private theorem row23816 : Covered 23816 23817 :=
  one (certified_pair (j:=23816) (d:=225) p9076372673 p9076373123 (by decide +kernel))
private theorem p252142633 : Nat.Prime 252142633 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 5), (7, 2), (2647, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p2647 .nil)))) (by decide +kernel)
private theorem p9077134789 : Nat.Prime 9077134789 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 2), (252142633, 1)]) (.cons p2 (.cons p3 (.cons p252142633 .nil))) (by decide +kernel)
private theorem p12539 : Nat.Prime 12539 :=
  certified_prime (a:=2) (f:=[(2, 1), (6269, 1)]) (.cons p2 (.cons p6269 .nil)) (by decide +kernel)
private theorem p3485843 : Nat.Prime 3485843 :=
  certified_prime (a:=2) (f:=[(2, 1), (139, 1), (12539, 1)]) (.cons p2 (.cons p139 (.cons p12539 .nil))) (by decide +kernel)
private theorem p48801803 : Nat.Prime 48801803 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (3485843, 1)]) (.cons p2 (.cons p7 (.cons p3485843 .nil))) (by decide +kernel)
private theorem p9077135359 : Nat.Prime 9077135359 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (3, 1), (31, 1), (48801803, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p48801803 .nil)))) (by decide +kernel)
private theorem row23817 : Covered 23817 23818 :=
  one (certified_pair (j:=23817) (d:=285) p9077134789 p9077135359 (by decide +kernel))
private theorem p9077896277 : Nat.Prime 9077896277 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (37, 1), (193, 1), (283, 1), (1123, 1)]) (.cons p2 (.cons p37 (.cons p193 (.cons p283 (.cons p1123 .nil))))) (by decide +kernel)
private theorem p1811 : Nat.Prime 1811 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (181, 1)]) (.cons p2 (.cons p5 (.cons p181 .nil))) (by decide +kernel)
private theorem p4538949143 : Nat.Prime 4538949143 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (7, 1), (13, 1), (47, 1), (293, 1), (1811, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p47 (.cons p293 (.cons p1811 .nil)))))) (by decide +kernel)
private theorem p9077898287 : Nat.Prime 9077898287 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (4538949143, 1)]) (.cons p2 (.cons p4538949143 .nil)) (by decide +kernel)
private theorem row23818 : Covered 23818 23819 :=
  one (certified_pair (j:=23818) (d:=1005) p9077896277 p9077898287 (by decide +kernel))
private theorem p40529729 : Nat.Prime 40529729 :=
  certified_prime (a:=3) (f:=[(2, 6), (503, 1), (1259, 1)]) (.cons p2 (.cons p503 (.cons p1259 .nil))) (by decide +kernel)
private theorem p9078659297 : Nat.Prime 9078659297 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (7, 1), (40529729, 1)]) (.cons p2 (.cons p7 (.cons p40529729 .nil))) (by decide +kernel)
private theorem p9078659747 : Nat.Prime 9078659747 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (13, 1), (43, 1), (73, 1), (173, 1), (643, 1)]) (.cons p2 (.cons p13 (.cons p43 (.cons p73 (.cons p173 (.cons p643 .nil)))))) (by decide +kernel)
private theorem row23819 : Covered 23819 23820 :=
  one (certified_pair (j:=23819) (d:=225) p9078659297 p9078659747 (by decide +kernel))
private theorem p641 : Nat.Prime 641 :=
  certified_prime (a:=3) (f:=[(2, 7), (5, 1)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p1283 : Nat.Prime 1283 :=
  certified_prime (a:=2) (f:=[(2, 1), (641, 1)]) (.cons p2 (.cons p641 .nil)) (by decide +kernel)
private theorem p9079421497 : Nat.Prime 9079421497 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (3, 1), (71, 1), (1283, 1), (4153, 1)]) (.cons p2 (.cons p3 (.cons p71 (.cons p1283 (.cons p4153 .nil))))) (by decide +kernel)
private theorem p1979 : Nat.Prime 1979 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (43, 1)]) (.cons p2 (.cons p23 (.cons p43 .nil))) (by decide +kernel)
private theorem p106867 : Nat.Prime 106867 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (1979, 1)]) (.cons p2 (.cons p3 (.cons p1979 .nil))) (by decide +kernel)
private theorem p5129617 : Nat.Prime 5129617 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (106867, 1)]) (.cons p2 (.cons p3 (.cons p106867 .nil))) (by decide +kernel)
private theorem p9079422091 : Nat.Prime 9079422091 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (59, 1), (5129617, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p59 (.cons p5129617 .nil))))) (by decide +kernel)
private theorem row23820 : Covered 23820 23821 :=
  one (certified_pair (j:=23820) (d:=297) p9079421497 p9079422091 (by decide +kernel))
private theorem p7481 : Nat.Prime 7481 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (11, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p17 .nil)))) (by decide +kernel)
private theorem p9080183447 : Nat.Prime 9080183447 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (17, 1), (29, 1), (1231, 1), (7481, 1)]) (.cons p2 (.cons p17 (.cons p29 (.cons p1231 (.cons p7481 .nil))))) (by decide +kernel)
private theorem p1300141 : Nat.Prime 1300141 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (5, 1), (31, 1), (233, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 (.cons p233 .nil))))) (by decide +kernel)
private theorem p2270046187 : Nat.Prime 2270046187 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (97, 1), (1300141, 1)]) (.cons p2 (.cons p3 (.cons p97 (.cons p1300141 .nil)))) (by decide +kernel)
private theorem p9080184749 : Nat.Prime 9080184749 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (2270046187, 1)]) (.cons p2 (.cons p2270046187 .nil)) (by decide +kernel)
private theorem row23821 : Covered 23821 23822 :=
  one (certified_pair (j:=23821) (d:=651) p9080183447 p9080184749 (by decide +kernel))
private theorem p2753 : Nat.Prime 2753 :=
  certified_prime (a:=3) (f:=[(2, 6), (43, 1)]) (.cons p2 (.cons p43 .nil)) (by decide +kernel)
private theorem p33037 : Nat.Prime 33037 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (2753, 1)]) (.cons p2 (.cons p3 (.cons p2753 .nil))) (by decide +kernel)
private theorem p2270236567 : Nat.Prime 2270236567 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (881, 1), (33037, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p881 (.cons p33037 .nil))))) (by decide +kernel)
private theorem p9080946269 : Nat.Prime 9080946269 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (2270236567, 1)]) (.cons p2 (.cons p2270236567 .nil)) (by decide +kernel)
private theorem p3539 : Nat.Prime 3539 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (61, 1)]) (.cons p2 (.cons p29 (.cons p61 .nil))) (by decide +kernel)
private theorem p10691 : Nat.Prime 10691 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (1069, 1)]) (.cons p2 (.cons p5 (.cons p1069 .nil))) (by decide +kernel)
private theorem p21383 : Nat.Prime 21383 :=
  certified_prime (a:=5) (f:=[(2, 1), (10691, 1)]) (.cons p2 (.cons p10691 .nil)) (by decide +kernel)
private theorem p641491 : Nat.Prime 641491 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (21383, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p21383 .nil)))) (by decide +kernel)
private theorem p4540473299 : Nat.Prime 4540473299 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3539, 1), (641491, 1)]) (.cons p2 (.cons p3539 (.cons p641491 .nil))) (by decide +kernel)
private theorem p9080946599 : Nat.Prime 9080946599 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (4540473299, 1)]) (.cons p2 (.cons p4540473299 .nil)) (by decide +kernel)
private theorem row23822 : Covered 23822 23823 :=
  one (certified_pair (j:=23822) (d:=165) p9080946269 p9080946599 (by decide +kernel))
private theorem p6006421 : Nat.Prime 6006421 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (5, 1), (7, 2), (227, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p227 .nil))))) (by decide +kernel)
private theorem p9081708553 : Nat.Prime 9081708553 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (3, 3), (7, 1), (6006421, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p6006421 .nil)))) (by decide +kernel)
private theorem p2767 : Nat.Prime 2767 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (461, 1)]) (.cons p2 (.cons p3 (.cons p461 .nil))) (by decide +kernel)
private theorem p21881 : Nat.Prime 21881 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (547, 1)]) (.cons p2 (.cons p5 (.cons p547 .nil))) (by decide +kernel)
private theorem p9081709051 : Nat.Prime 9081709051 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (2767, 1), (21881, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2767 (.cons p21881 .nil))))) (by decide +kernel)
private theorem row23823 : Covered 23823 23824 :=
  one (certified_pair (j:=23823) (d:=249) p9081708553 p9081709051 (by decide +kernel))
private theorem p176051 : Nat.Prime 176051 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (7, 1), (503, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p503 .nil)))) (by decide +kernel)
private theorem p9082471091 : Nat.Prime 9082471091 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (11, 1), (67, 1), (176051, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p67 (.cons p176051 .nil)))))) (by decide +kernel)
private theorem p10831 : Nat.Prime 10831 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (19, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p324931 : Nat.Prime 324931 :=
  certified_prime (a:=14) (f:=[(2, 1), (3, 1), (5, 1), (10831, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p10831 .nil)))) (by decide +kernel)
private theorem p9082471313 : Nat.Prime 9082471313 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (1747, 1), (324931, 1)]) (.cons p2 (.cons p1747 (.cons p324931 .nil))) (by decide +kernel)
private theorem row23824 : Covered 23824 23825 :=
  one (certified_pair (j:=23824) (d:=111) p9082471091 p9082471313 (by decide +kernel))
private theorem p12037 : Nat.Prime 12037 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (17, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p59 .nil)))) (by decide +kernel)
private theorem p120371 : Nat.Prime 120371 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (12037, 1)]) (.cons p2 (.cons p5 (.cons p12037 .nil))) (by decide +kernel)
private theorem p240743 : Nat.Prime 240743 :=
  certified_prime (a:=5) (f:=[(2, 1), (120371, 1)]) (.cons p2 (.cons p120371 .nil)) (by decide +kernel)
private theorem p9083233391 : Nat.Prime 9083233391 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (7, 3), (11, 1), (240743, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p240743 .nil))))) (by decide +kernel)
private theorem p1249757 : Nat.Prime 1249757 :=
  certified_prime (a:=2) (f:=[(2, 2), (397, 1), (787, 1)]) (.cons p2 (.cons p397 (.cons p787 .nil))) (by decide +kernel)
private theorem p9083233877 : Nat.Prime 9083233877 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (23, 1), (79, 1), (1249757, 1)]) (.cons p2 (.cons p23 (.cons p79 (.cons p1249757 .nil)))) (by decide +kernel)
private theorem row23825 : Covered 23825 23826 :=
  one (certified_pair (j:=23825) (d:=243) p9083233391 p9083233877 (by decide +kernel))
private theorem p897983 : Nat.Prime 897983 :=
  certified_prime (a:=5) (f:=[(2, 1), (41, 1), (47, 1), (233, 1)]) (.cons p2 (.cons p41 (.cons p47 (.cons p233 .nil)))) (by decide +kernel)
private theorem p9083996029 : Nat.Prime 9083996029 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 2), (281, 1), (897983, 1)]) (.cons p2 (.cons p3 (.cons p281 (.cons p897983 .nil)))) (by decide +kernel)
private theorem p261847 : Nat.Prime 261847 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (13, 1), (373, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p373 .nil)))) (by decide +kernel)
private theorem p216285623 : Nat.Prime 216285623 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (59, 1), (261847, 1)]) (.cons p2 (.cons p7 (.cons p59 (.cons p261847 .nil)))) (by decide +kernel)
private theorem p9083996167 : Nat.Prime 9083996167 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (3, 1), (7, 1), (216285623, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p216285623 .nil)))) (by decide +kernel)
private theorem row23826 : Covered 23826 23827 :=
  one (certified_pair (j:=23826) (d:=69) p9083996029 p9083996167 (by decide +kernel))
private theorem p2242043 : Nat.Prime 2242043 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (223, 1), (457, 1)]) (.cons p2 (.cons p11 (.cons p223 (.cons p457 .nil)))) (by decide +kernel)
private theorem p9084758237 : Nat.Prime 9084758237 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (1013, 1), (2242043, 1)]) (.cons p2 (.cons p1013 (.cons p2242043 .nil))) (by decide +kernel)
private theorem p6265351 : Nat.Prime 6265351 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 4), (5, 2), (7, 1), (13, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 (.cons p17 .nil)))))) (by decide +kernel)
private theorem p9084758951 : Nat.Prime 9084758951 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 2), (29, 1), (6265351, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p6265351 .nil)))) (by decide +kernel)
private theorem row23827 : Covered 23827 23828 :=
  one (certified_pair (j:=23827) (d:=357) p9084758237 p9084758951 (by decide +kernel))
private theorem p24571 : Nat.Prime 24571 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 3), (5, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 .nil))))) (by decide +kernel)
private theorem p9085520387 : Nat.Prime 9085520387 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (293, 1), (631, 1), (24571, 1)]) (.cons p2 (.cons p293 (.cons p631 (.cons p24571 .nil)))) (by decide +kernel)
private theorem p541 : Nat.Prime 541 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p15149 : Nat.Prime 15149 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (541, 1)]) (.cons p2 (.cons p7 (.cons p541 .nil))) (by decide +kernel)
private theorem p9085521857 : Nat.Prime 9085521857 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 6), (9371, 1), (15149, 1)]) (.cons p2 (.cons p9371 (.cons p15149 .nil))) (by decide +kernel)
private theorem row23828 : Covered 23828 23829 :=
  one (certified_pair (j:=23828) (d:=735) p9085520387 p9085521857 (by decide +kernel))
private theorem p252396757 : Nat.Prime 252396757 :=
  certified_prime (a:=11) (f:=[(2, 2), (3, 3), (17, 1), (23, 1), (43, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p23 (.cons p43 (.cons p139 .nil)))))) (by decide +kernel)
private theorem p9086283253 : Nat.Prime 9086283253 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 2), (252396757, 1)]) (.cons p2 (.cons p3 (.cons p252396757 .nil))) (by decide +kernel)
private theorem p4206613 : Nat.Prime 4206613 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (397, 1), (883, 1)]) (.cons p2 (.cons p3 (.cons p397 (.cons p883 .nil)))) (by decide +kernel)
private theorem p302876137 : Nat.Prime 302876137 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (4206613, 1)]) (.cons p2 (.cons p3 (.cons p4206613 .nil))) (by decide +kernel)
private theorem p9086284111 : Nat.Prime 9086284111 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (302876137, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p302876137 .nil)))) (by decide +kernel)
private theorem row23829 : Covered 23829 23830 :=
  one (certified_pair (j:=23829) (d:=429) p9086283253 p9086284111 (by decide +kernel))
private theorem p3476299 : Nat.Prime 3476299 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 1), (7, 1), (37, 1), (2237, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p37 (.cons p2237 .nil))))) (by decide +kernel)
private theorem p9087045587 : Nat.Prime 9087045587 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (1307, 1), (3476299, 1)]) (.cons p2 (.cons p1307 (.cons p3476299 .nil))) (by decide +kernel)
private theorem p723491 : Nat.Prime 723491 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (71, 1), (1019, 1)]) (.cons p2 (.cons p5 (.cons p71 (.cons p1019 .nil)))) (by decide +kernel)
private theorem p9087046961 : Nat.Prime 9087046961 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (5, 1), (157, 1), (723491, 1)]) (.cons p2 (.cons p5 (.cons p157 (.cons p723491 .nil)))) (by decide +kernel)
private theorem row23830 : Covered 23830 23831 :=
  one (certified_pair (j:=23830) (d:=687) p9087045587 p9087046961 (by decide +kernel))
private theorem p2383 : Nat.Prime 2383 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (397, 1)]) (.cons p2 (.cons p3 (.cons p397 .nil))) (by decide +kernel)
private theorem p567988051 : Nat.Prime 567988051 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (7, 1), (227, 1), (2383, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p227 (.cons p2383 .nil)))))) (by decide +kernel)
private theorem p9087808817 : Nat.Prime 9087808817 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (567988051, 1)]) (.cons p2 (.cons p567988051 .nil)) (by decide +kernel)
private theorem p381937 : Nat.Prime 381937 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (73, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p73 (.cons p109 .nil)))) (by decide +kernel)
private theorem p9087808979 : Nat.Prime 9087808979 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (11897, 1), (381937, 1)]) (.cons p2 (.cons p11897 (.cons p381937 .nil))) (by decide +kernel)
private theorem row23831 : Covered 23831 23832 :=
  one (certified_pair (j:=23831) (d:=81) p9087808817 p9087808979 (by decide +kernel))
private theorem p9088571431 : Nat.Prime 9088571431 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (3, 2), (5, 1), (157, 1), (499, 1), (1289, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p157 (.cons p499 (.cons p1289 .nil)))))) (by decide +kernel)
private theorem p57373 : Nat.Prime 57373 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (683, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p683 .nil)))) (by decide +kernel)
private theorem p9088571677 : Nat.Prime 9088571677 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (43, 1), (307, 1), (57373, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p307 (.cons p57373 .nil))))) (by decide +kernel)
private theorem row23832 : Covered 23832 23833 :=
  one (certified_pair (j:=23832) (d:=123) p9088571431 p9088571677 (by decide +kernel))
private theorem p8009 : Nat.Prime 8009 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p113489 : Nat.Prime 113489 :=
  certified_prime (a:=3) (f:=[(2, 4), (41, 1), (173, 1)]) (.cons p2 (.cons p41 (.cons p173 .nil))) (by decide +kernel)
private theorem p9089334011 : Nat.Prime 9089334011 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (8009, 1), (113489, 1)]) (.cons p2 (.cons p5 (.cons p8009 (.cons p113489 .nil)))) (by decide +kernel)
private theorem p22573 : Nat.Prime 22573 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 3), (11, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p19 .nil)))) (by decide +kernel)
private theorem p12583 : Nat.Prime 12583 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 3), (233, 1)]) (.cons p2 (.cons p3 (.cons p233 .nil))) (by decide +kernel)
private theorem p50333 : Nat.Prime 50333 :=
  certified_prime (a:=2) (f:=[(2, 2), (12583, 1)]) (.cons p2 (.cons p12583 .nil)) (by decide +kernel)
private theorem p9089334473 : Nat.Prime 9089334473 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (22573, 1), (50333, 1)]) (.cons p2 (.cons p22573 (.cons p50333 .nil))) (by decide +kernel)
private theorem row23833 : Covered 23833 23834 :=
  one (certified_pair (j:=23833) (d:=231) p9089334011 p9089334473 (by decide +kernel))
private theorem p15569 : Nat.Prime 15569 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (139, 1)]) (.cons p2 (.cons p7 (.cons p139 .nil))) (by decide +kernel)
private theorem p31139 : Nat.Prime 31139 :=
  certified_prime (a:=2) (f:=[(2, 1), (15569, 1)]) (.cons p2 (.cons p15569 .nil)) (by decide +kernel)
private theorem p9090096881 : Nat.Prime 9090096881 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (5, 1), (41, 1), (89, 1), (31139, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p89 (.cons p31139 .nil))))) (by decide +kernel)
private theorem p349619117 : Nat.Prime 349619117 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (11, 1), (31, 1), (5231, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p31 (.cons p5231 .nil))))) (by decide +kernel)
private theorem p9090097043 : Nat.Prime 9090097043 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (13, 1), (349619117, 1)]) (.cons p2 (.cons p13 (.cons p349619117 .nil))) (by decide +kernel)
private theorem row23834 : Covered 23834 23835 :=
  one (certified_pair (j:=23834) (d:=81) p9090096881 p9090097043 (by decide +kernel))
private theorem p4091 : Nat.Prime 4091 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (409, 1)]) (.cons p2 (.cons p5 (.cons p409 .nil))) (by decide +kernel)
private theorem p3223709 : Nat.Prime 3223709 :=
  certified_prime (a:=2) (f:=[(2, 2), (197, 1), (4091, 1)]) (.cons p2 (.cons p197 (.cons p4091 .nil))) (by decide +kernel)
private theorem p9090859381 : Nat.Prime 9090859381 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 2), (3, 1), (5, 1), (47, 1), (3223709, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p47 (.cons p3223709 .nil))))) (by decide +kernel)
private theorem p9479 : Nat.Prime 9479 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (677, 1)]) (.cons p2 (.cons p7 (.cons p677 .nil))) (by decide +kernel)
private theorem p75833 : Nat.Prime 75833 :=
  certified_prime (a:=3) (f:=[(2, 3), (9479, 1)]) (.cons p2 (.cons p9479 .nil)) (by decide +kernel)
private theorem p1515143341 : Nat.Prime 1515143341 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (5, 1), (37, 1), (75833, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 (.cons p75833 .nil))))) (by decide +kernel)
private theorem p9090860047 : Nat.Prime 9090860047 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (1515143341, 1)]) (.cons p2 (.cons p3 (.cons p1515143341 .nil))) (by decide +kernel)
private theorem row23835 : Covered 23835 23836 :=
  one (certified_pair (j:=23835) (d:=333) p9090859381 p9090860047 (by decide +kernel))
private theorem p25693 : Nat.Prime 25693 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (2141, 1)]) (.cons p2 (.cons p3 (.cons p2141 .nil))) (by decide +kernel)
private theorem p2272905553 : Nat.Prime 2272905553 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (19, 1), (97, 1), (25693, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p97 (.cons p25693 .nil))))) (by decide +kernel)
private theorem p9091622213 : Nat.Prime 9091622213 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (2272905553, 1)]) (.cons p2 (.cons p2272905553 .nil)) (by decide +kernel)
private theorem p38053 : Nat.Prime 38053 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (7, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p151 .nil)))) (by decide +kernel)
private theorem p413255581 : Nat.Prime 413255581 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (181, 1), (38053, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p181 (.cons p38053 .nil))))) (by decide +kernel)
private theorem p9091622783 : Nat.Prime 9091622783 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (11, 1), (413255581, 1)]) (.cons p2 (.cons p11 (.cons p413255581 .nil))) (by decide +kernel)
private theorem row23836 : Covered 23836 23837 :=
  one (certified_pair (j:=23836) (d:=285) p9091622213 p9091622783 (by decide +kernel))
private theorem p8243 : Nat.Prime 8243 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (317, 1)]) (.cons p2 (.cons p13 (.cons p317 .nil))) (by decide +kernel)
private theorem p16487 : Nat.Prime 16487 :=
  certified_prime (a:=5) (f:=[(2, 1), (8243, 1)]) (.cons p2 (.cons p8243 .nil)) (by decide +kernel)
private theorem p3693089 : Nat.Prime 3693089 :=
  certified_prime (a:=3) (f:=[(2, 5), (7, 1), (16487, 1)]) (.cons p2 (.cons p7 (.cons p16487 .nil))) (by decide +kernel)
private theorem p9092385119 : Nat.Prime 9092385119 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (1231, 1), (3693089, 1)]) (.cons p2 (.cons p1231 (.cons p3693089 .nil))) (by decide +kernel)
private theorem p120041 : Nat.Prime 120041 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (3001, 1)]) (.cons p2 (.cons p5 (.cons p3001 .nil))) (by decide +kernel)
private theorem p2273096377 : Nat.Prime 2273096377 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (263, 1), (120041, 1)]) (.cons p2 (.cons p3 (.cons p263 (.cons p120041 .nil)))) (by decide +kernel)
private theorem p9092385509 : Nat.Prime 9092385509 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (2273096377, 1)]) (.cons p2 (.cons p2273096377 .nil)) (by decide +kernel)
private theorem row23837 : Covered 23837 23838 :=
  one (certified_pair (j:=23837) (d:=195) p9092385119 p9092385509 (by decide +kernel))
private theorem p41617 : Nat.Prime 41617 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (17, 2)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p9093148033 : Nat.Prime 9093148033 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 7), (3, 1), (569, 1), (41617, 1)]) (.cons p2 (.cons p3 (.cons p569 (.cons p41617 .nil)))) (by decide +kernel)
private theorem p2131 : Nat.Prime 2131 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p71 .nil)))) (by decide +kernel)
private theorem p11226109 : Nat.Prime 11226109 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (439, 1), (2131, 1)]) (.cons p2 (.cons p3 (.cons p439 (.cons p2131 .nil)))) (by decide +kernel)
private theorem p9093148291 : Nat.Prime 9093148291 :=
  certified_prime_with_fuel (fuel:=34) (a:=12) (f:=[(2, 1), (3, 4), (5, 1), (11226109, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11226109 .nil)))) (by decide +kernel)
private theorem row23838 : Covered 23838 23839 :=
  one (certified_pair (j:=23838) (d:=129) p9093148033 p9093148291 (by decide +kernel))
private theorem p52951 : Nat.Prime 52951 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (353, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p353 .nil)))) (by decide +kernel)
private theorem p9093910643 : Nat.Prime 9093910643 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (43, 1), (1997, 1), (52951, 1)]) (.cons p2 (.cons p43 (.cons p1997 (.cons p52951 .nil)))) (by decide +kernel)
private theorem p80677 : Nat.Prime 80677 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 5), (83, 1)]) (.cons p2 (.cons p3 (.cons p83 .nil))) (by decide +kernel)
private theorem p9093911441 : Nat.Prime 9093911441 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 4), (5, 1), (1409, 1), (80677, 1)]) (.cons p2 (.cons p5 (.cons p1409 (.cons p80677 .nil)))) (by decide +kernel)
private theorem row23839 : Covered 23839 23840 :=
  one (certified_pair (j:=23839) (d:=399) p9093910643 p9093911441 (by decide +kernel))
private theorem p47903 : Nat.Prime 47903 :=
  certified_prime (a:=7) (f:=[(2, 1), (43, 1), (557, 1)]) (.cons p2 (.cons p43 (.cons p557 .nil))) (by decide +kernel)
private theorem p13029617 : Nat.Prime 13029617 :=
  certified_prime (a:=3) (f:=[(2, 4), (17, 1), (47903, 1)]) (.cons p2 (.cons p17 (.cons p47903 .nil))) (by decide +kernel)
private theorem p9094672667 : Nat.Prime 9094672667 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (349, 1), (13029617, 1)]) (.cons p2 (.cons p349 (.cons p13029617 .nil))) (by decide +kernel)
private theorem p32480983 : Nat.Prime 32480983 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (17, 1), (179, 1), (593, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p179 (.cons p593 .nil))))) (by decide +kernel)
private theorem p9094675241 : Nat.Prime 9094675241 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 1), (7, 1), (32480983, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p32480983 .nil)))) (by decide +kernel)
private theorem row23840 : Covered 23840 23841 :=
  one (certified_pair (j:=23840) (d:=1287) p9094672667 p9094675241 (by decide +kernel))
private theorem p9095436793 : Nat.Prime 9095436793 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 3), (3, 2), (13, 1), (37, 1), (181, 1), (1451, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p37 (.cons p181 (.cons p1451 .nil)))))) (by decide +kernel)
private theorem p198599 : Nat.Prime 198599 :=
  certified_prime (a:=7) (f:=[(2, 1), (109, 1), (911, 1)]) (.cons p2 (.cons p109 (.cons p911 .nil))) (by decide +kernel)
private theorem p9095437003 : Nat.Prime 9095437003 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (449, 1), (198599, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p449 (.cons p198599 .nil))))) (by decide +kernel)
private theorem row23841 : Covered 23841 23842 :=
  one (certified_pair (j:=23841) (d:=105) p9095436793 p9095437003 (by decide +kernel))
private theorem p41413 : Nat.Prime 41413 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (17, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p29 .nil))))) (by decide +kernel)
private theorem p9096199799 : Nat.Prime 9096199799 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (7, 1), (29, 1), (541, 1), (41413, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p541 (.cons p41413 .nil))))) (by decide +kernel)
private theorem p6329 : Nat.Prime 6329 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (113, 1)]) (.cons p2 (.cons p7 (.cons p113 .nil))) (by decide +kernel)
private theorem p151897 : Nat.Prime 151897 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (6329, 1)]) (.cons p2 (.cons p3 (.cons p6329 .nil))) (by decide +kernel)
private theorem p9096199949 : Nat.Prime 9096199949 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (11, 1), (1361, 1), (151897, 1)]) (.cons p2 (.cons p11 (.cons p1361 (.cons p151897 .nil)))) (by decide +kernel)
private theorem row23842 : Covered 23842 23843 :=
  one (certified_pair (j:=23842) (d:=75) p9096199799 p9096199949 (by decide +kernel))
private theorem p2837 : Nat.Prime 2837 :=
  certified_prime (a:=2) (f:=[(2, 2), (709, 1)]) (.cons p2 (.cons p709 .nil)) (by decide +kernel)
private theorem p22697 : Nat.Prime 22697 :=
  certified_prime (a:=3) (f:=[(2, 3), (2837, 1)]) (.cons p2 (.cons p2837 .nil)) (by decide +kernel)
private theorem p2723641 : Nat.Prime 2723641 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 1), (22697, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p22697 .nil)))) (by decide +kernel)
private theorem p9096960941 : Nat.Prime 9096960941 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (167, 1), (2723641, 1)]) (.cons p2 (.cons p5 (.cons p167 (.cons p2723641 .nil)))) (by decide +kernel)
private theorem p1715761 : Nat.Prime 1715761 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 2), (5, 1), (2383, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2383 .nil)))) (by decide +kernel)
private theorem p9096964823 : Nat.Prime 9096964823 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (11, 1), (241, 1), (1715761, 1)]) (.cons p2 (.cons p11 (.cons p241 (.cons p1715761 .nil)))) (by decide +kernel)
private theorem row23843 : Covered 23843 23844 :=
  one (certified_pair (j:=23843) (d:=1941) p9096960941 p9096964823 (by decide +kernel))
private theorem p32119 : Nat.Prime 32119 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (53, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p101 .nil)))) (by decide +kernel)
private theorem p128477 : Nat.Prime 128477 :=
  certified_prime (a:=2) (f:=[(2, 2), (32119, 1)]) (.cons p2 (.cons p32119 .nil)) (by decide +kernel)
private theorem p770863 : Nat.Prime 770863 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (128477, 1)]) (.cons p2 (.cons p3 (.cons p128477 .nil))) (by decide +kernel)
private theorem p9097725127 : Nat.Prime 9097725127 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (281, 1), (770863, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p281 (.cons p770863 .nil))))) (by decide +kernel)
private theorem p68449 : Nat.Prime 68449 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (23, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p31 .nil)))) (by decide +kernel)
private theorem p273797 : Nat.Prime 273797 :=
  certified_prime (a:=2) (f:=[(2, 2), (68449, 1)]) (.cons p2 (.cons p68449 .nil)) (by decide +kernel)
private theorem p9097726717 : Nat.Prime 9097726717 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 2), (13, 1), (71, 1), (273797, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p71 (.cons p273797 .nil))))) (by decide +kernel)
private theorem row23844 : Covered 23844 23845 :=
  one (certified_pair (j:=23844) (d:=795) p9097725127 p9097726717 (by decide +kernel))
private theorem p1999 : Nat.Prime 1999 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (37, 1)]) (.cons p2 (.cons p3 (.cons p37 .nil))) (by decide +kernel)
private theorem p28447 : Nat.Prime 28447 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (431, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p431 .nil)))) (by decide +kernel)
private theorem p9098488481 : Nat.Prime 9098488481 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (5, 1), (1999, 1), (28447, 1)]) (.cons p2 (.cons p5 (.cons p1999 (.cons p28447 .nil)))) (by decide +kernel)
private theorem p22159 : Nat.Prime 22159 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (1231, 1)]) (.cons p2 (.cons p3 (.cons p1231 .nil))) (by decide +kernel)
private theorem p2215901 : Nat.Prime 2215901 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (22159, 1)]) (.cons p2 (.cons p5 (.cons p22159 .nil))) (by decide +kernel)
private theorem p9098489507 : Nat.Prime 9098489507 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (2053, 1), (2215901, 1)]) (.cons p2 (.cons p2053 (.cons p2215901 .nil))) (by decide +kernel)
private theorem row23845 : Covered 23845 23846 :=
  one (certified_pair (j:=23845) (d:=513) p9098488481 p9098489507 (by decide +kernel))
private theorem p3079 : Nat.Prime 3079 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 4), (19, 1)]) (.cons p2 (.cons p3 (.cons p19 .nil))) (by decide +kernel)
private theorem p1477631 : Nat.Prime 1477631 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (7, 1), (11, 1), (19, 1), (101, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p19 (.cons p101 .nil)))))) (by decide +kernel)
private theorem p9099251699 : Nat.Prime 9099251699 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3079, 1), (1477631, 1)]) (.cons p2 (.cons p3079 (.cons p1477631 .nil))) (by decide +kernel)
private theorem p1091561 : Nat.Prime 1091561 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (29, 1), (941, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p941 .nil)))) (by decide +kernel)
private theorem p9099252497 : Nat.Prime 9099252497 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (521, 1), (1091561, 1)]) (.cons p2 (.cons p521 (.cons p1091561 .nil))) (by decide +kernel)
private theorem row23846 : Covered 23846 23847 :=
  one (certified_pair (j:=23846) (d:=399) p9099251699 p9099252497 (by decide +kernel))
private theorem p9100014457 : Nat.Prime 9100014457 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (3, 1), (13, 1), (17, 1), (631, 1), (2719, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 (.cons p631 (.cons p2719 .nil)))))) (by decide +kernel)
private theorem p9100016011 : Nat.Prime 9100016011 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 3), (5, 1), (23, 1), (41, 1), (103, 1), (347, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p41 (.cons p103 (.cons p347 .nil))))))) (by decide +kernel)
private theorem row23847 : Covered 23847 23848 :=
  one (certified_pair (j:=23847) (d:=777) p9100014457 p9100016011 (by decide +kernel))
private theorem p568798621 : Nat.Prime 568798621 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (13, 1), (367, 1), (1987, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p367 (.cons p1987 .nil)))))) (by decide +kernel)
private theorem p9100777937 : Nat.Prime 9100777937 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (568798621, 1)]) (.cons p2 (.cons p568798621 .nil)) (by decide +kernel)
private theorem p4241 : Nat.Prime 4241 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (53, 1)]) (.cons p2 (.cons p5 (.cons p53 .nil))) (by decide +kernel)
private theorem p4550389433 : Nat.Prime 4550389433 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (71, 1), (1889, 1), (4241, 1)]) (.cons p2 (.cons p71 (.cons p1889 (.cons p4241 .nil)))) (by decide +kernel)
private theorem p9100778867 : Nat.Prime 9100778867 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (4550389433, 1)]) (.cons p2 (.cons p4550389433 .nil)) (by decide +kernel)
private theorem row23848 : Covered 23848 23849 :=
  one (certified_pair (j:=23848) (d:=465) p9100777937 p9100778867 (by decide +kernel))
private theorem p65011 : Nat.Prime 65011 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (197, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p197 .nil))))) (by decide +kernel)
private theorem p16252751 : Nat.Prime 16252751 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 3), (65011, 1)]) (.cons p2 (.cons p5 (.cons p65011 .nil))) (by decide +kernel)
private theorem p32505503 : Nat.Prime 32505503 :=
  certified_prime (a:=5) (f:=[(2, 1), (16252751, 1)]) (.cons p2 (.cons p16252751 .nil)) (by decide +kernel)
private theorem p4550770421 : Nat.Prime 4550770421 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (32505503, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p32505503 .nil)))) (by decide +kernel)
private theorem p9101540843 : Nat.Prime 9101540843 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (4550770421, 1)]) (.cons p2 (.cons p4550770421 .nil)) (by decide +kernel)
private theorem p8311 : Nat.Prime 8311 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (277, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p277 .nil)))) (by decide +kernel)
private theorem p227538559 : Nat.Prime 227538559 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 4), (13, 2), (8311, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p8311 .nil)))) (by decide +kernel)
private theorem p9101542361 : Nat.Prime 9101542361 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 3), (5, 1), (227538559, 1)]) (.cons p2 (.cons p5 (.cons p227538559 .nil))) (by decide +kernel)
private theorem row23849 : Covered 23849 23850 :=
  one (certified_pair (j:=23849) (d:=759) p9101540843 p9101542361 (by decide +kernel))
private theorem p336823 : Nat.Prime 336823 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (73, 1), (769, 1)]) (.cons p2 (.cons p3 (.cons p73 (.cons p769 .nil)))) (by decide +kernel)
private theorem p379262699 : Nat.Prime 379262699 :=
  certified_prime (a:=2) (f:=[(2, 1), (563, 1), (336823, 1)]) (.cons p2 (.cons p563 (.cons p336823 .nil))) (by decide +kernel)
private theorem p758525399 : Nat.Prime 758525399 :=
  certified_prime (a:=7) (f:=[(2, 1), (379262699, 1)]) (.cons p2 (.cons p379262699 .nil)) (by decide +kernel)
private theorem p9102304789 : Nat.Prime 9102304789 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (758525399, 1)]) (.cons p2 (.cons p3 (.cons p758525399 .nil))) (by decide +kernel)
private theorem p73369 : Nat.Prime 73369 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (1019, 1)]) (.cons p2 (.cons p3 (.cons p1019 .nil))) (by decide +kernel)
private theorem p9102304879 : Nat.Prime 9102304879 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (3, 1), (23, 1), (29, 1), (31, 1), (73369, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p29 (.cons p31 (.cons p73369 .nil)))))) (by decide +kernel)
private theorem row23850 : Covered 23850 23851 :=
  one (certified_pair (j:=23850) (d:=45) p9102304789 p9102304879 (by decide +kernel))
private theorem p10159673 : Nat.Prime 10159673 :=
  certified_prime (a:=3) (f:=[(2, 3), (61, 1), (109, 1), (191, 1)]) (.cons p2 (.cons p61 (.cons p109 (.cons p191 .nil)))) (by decide +kernel)
private theorem p9103067009 : Nat.Prime 9103067009 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 7), (7, 1), (10159673, 1)]) (.cons p2 (.cons p7 (.cons p10159673 .nil))) (by decide +kernel)
private theorem p267737329 : Nat.Prime 267737329 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 2), (31, 1), (37, 1), (1621, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p37 (.cons p1621 .nil))))) (by decide +kernel)
private theorem p9103069187 : Nat.Prime 9103069187 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (17, 1), (267737329, 1)]) (.cons p2 (.cons p17 (.cons p267737329 .nil))) (by decide +kernel)
private theorem row23851 : Covered 23851 23852 :=
  one (certified_pair (j:=23851) (d:=1089) p9103067009 p9103069187 (by decide +kernel))
private theorem p1142549 : Nat.Prime 1142549 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (23, 1), (1129, 1)]) (.cons p2 (.cons p11 (.cons p23 (.cons p1129 .nil)))) (by decide +kernel)
private theorem p13710589 : Nat.Prime 13710589 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1142549, 1)]) (.cons p2 (.cons p3 (.cons p1142549 .nil))) (by decide +kernel)
private theorem p9103831097 : Nat.Prime 9103831097 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (83, 1), (13710589, 1)]) (.cons p2 (.cons p83 (.cons p13710589 .nil))) (by decide +kernel)
private theorem p30559 : Nat.Prime 30559 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (11, 1), (463, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p463 .nil)))) (by decide +kernel)
private theorem p9103831691 : Nat.Prime 9103831691 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 1), (5, 1), (31, 3), (30559, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p30559 .nil)))) (by decide +kernel)
private theorem row23852 : Covered 23852 23853 :=
  one (certified_pair (j:=23852) (d:=297) p9103831097 p9103831691 (by decide +kernel))
private theorem p205837 : Nat.Prime 205837 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (17, 1), (1009, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p1009 .nil)))) (by decide +kernel)
private theorem p823349 : Nat.Prime 823349 :=
  certified_prime (a:=2) (f:=[(2, 2), (205837, 1)]) (.cons p2 (.cons p205837 .nil)) (by decide +kernel)
private theorem p9104593243 : Nat.Prime 9104593243 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (3, 1), (19, 1), (97, 1), (823349, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p97 (.cons p823349 .nil))))) (by decide +kernel)
private theorem p1321 : Nat.Prime 1321 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p9104596201 : Nat.Prime 9104596201 :=
  certified_prime_with_fuel (fuel:=34) (a:=17) (f:=[(2, 3), (3, 2), (5, 2), (7, 1), (547, 1), (1321, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p547 (.cons p1321 .nil)))))) (by decide +kernel)
private theorem row23853 : Covered 23853 23854 :=
  one (certified_pair (j:=23853) (d:=1479) p9104593243 p9104596201 (by decide +kernel))
private theorem p30150191 : Nat.Prime 30150191 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 2), (37, 1), (1663, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p37 (.cons p1663 .nil))))) (by decide +kernel)
private theorem p9105357683 : Nat.Prime 9105357683 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (151, 1), (30150191, 1)]) (.cons p2 (.cons p151 (.cons p30150191 .nil))) (by decide +kernel)
private theorem p9105358481 : Nat.Prime 9105358481 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 4), (5, 1), (311, 1), (509, 1), (719, 1)]) (.cons p2 (.cons p5 (.cons p311 (.cons p509 (.cons p719 .nil))))) (by decide +kernel)
private theorem row23854 : Covered 23854 23855 :=
  one (certified_pair (j:=23854) (d:=399) p9105357683 p9105358481 (by decide +kernel))
private theorem p68227 : Nat.Prime 68227 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (83, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p83 (.cons p137 .nil)))) (by decide +kernel)
private theorem p9106121237 : Nat.Prime 9106121237 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (61, 1), (547, 1), (68227, 1)]) (.cons p2 (.cons p61 (.cons p547 (.cons p68227 .nil)))) (by decide +kernel)
private theorem p12967 : Nat.Prime 12967 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (2161, 1)]) (.cons p2 (.cons p3 (.cons p2161 .nil))) (by decide +kernel)
private theorem p51869 : Nat.Prime 51869 :=
  certified_prime (a:=2) (f:=[(2, 2), (12967, 1)]) (.cons p2 (.cons p12967 .nil)) (by decide +kernel)
private theorem p130087453 : Nat.Prime 130087453 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (19, 1), (51869, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p19 (.cons p51869 .nil))))) (by decide +kernel)
private theorem p9106121711 : Nat.Prime 9106121711 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 1), (5, 1), (7, 1), (130087453, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p130087453 .nil)))) (by decide +kernel)
private theorem row23855 : Covered 23855 23856 :=
  one (certified_pair (j:=23855) (d:=237) p9106121237 p9106121711 (by decide +kernel))
private theorem p9106884667 : Nat.Prime 9106884667 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (11, 1), (17, 1), (37, 1), (83, 1), (881, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 (.cons p37 (.cons p83 (.cons p881 .nil))))))) (by decide +kernel)
private theorem p12503 : Nat.Prime 12503 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (19, 1), (47, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p47 .nil)))) (by decide +kernel)
private theorem p9106885129 : Nat.Prime 9106885129 :=
  certified_prime_with_fuel (fuel:=34) (a:=14) (f:=[(2, 3), (3, 1), (11, 1), (31, 1), (89, 1), (12503, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p31 (.cons p89 (.cons p12503 .nil)))))) (by decide +kernel)
private theorem row23856 : Covered 23856 23857 :=
  one (certified_pair (j:=23856) (d:=231) p9106884667 p9106885129 (by decide +kernel))
private theorem p7949 : Nat.Prime 7949 :=
  certified_prime (a:=2) (f:=[(2, 2), (1987, 1)]) (.cons p2 (.cons p1987 .nil)) (by decide +kernel)
private theorem p4928381 : Nat.Prime 4928381 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (31, 1), (7949, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p7949 .nil)))) (by decide +kernel)
private theorem p325273147 : Nat.Prime 325273147 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (4928381, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p4928381 .nil)))) (by decide +kernel)
private theorem p9107648117 : Nat.Prime 9107648117 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 2), (7, 1), (325273147, 1)]) (.cons p2 (.cons p7 (.cons p325273147 .nil))) (by decide +kernel)
private theorem p44777 : Nat.Prime 44777 :=
  certified_prime (a:=3) (f:=[(2, 3), (29, 1), (193, 1)]) (.cons p2 (.cons p29 (.cons p193 .nil))) (by decide +kernel)
private theorem p1343311 : Nat.Prime 1343311 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (44777, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p44777 .nil)))) (by decide +kernel)
private theorem p910764859 : Nat.Prime 910764859 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (113, 1), (1343311, 1)]) (.cons p2 (.cons p3 (.cons p113 (.cons p1343311 .nil)))) (by decide +kernel)
private theorem p9107648591 : Nat.Prime 9107648591 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 1), (5, 1), (910764859, 1)]) (.cons p2 (.cons p5 (.cons p910764859 .nil))) (by decide +kernel)
private theorem row23857 : Covered 23857 23858 :=
  one (certified_pair (j:=23857) (d:=237) p9107648117 p9107648591 (by decide +kernel))
private theorem p910841149 : Nat.Prime 910841149 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (7, 1), (67, 1), (73, 1), (739, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p67 (.cons p73 (.cons p739 .nil)))))) (by decide +kernel)
private theorem p9108411491 : Nat.Prime 9108411491 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (910841149, 1)]) (.cons p2 (.cons p5 (.cons p910841149 .nil))) (by decide +kernel)
private theorem p1193 : Nat.Prime 1193 :=
  certified_prime (a:=3) (f:=[(2, 3), (149, 1)]) (.cons p2 (.cons p149 .nil)) (by decide +kernel)
private theorem p25876171 : Nat.Prime 25876171 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (241, 1), (1193, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p241 (.cons p1193 .nil))))) (by decide +kernel)
private theorem p9108412193 : Nat.Prime 9108412193 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (11, 1), (25876171, 1)]) (.cons p2 (.cons p11 (.cons p25876171 .nil))) (by decide +kernel)
private theorem row23858 : Covered 23858 23859 :=
  one (certified_pair (j:=23858) (d:=351) p9108411491 p9108412193 (by decide +kernel))
private theorem p2351 : Nat.Prime 2351 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 2), (47, 1)]) (.cons p2 (.cons p5 (.cons p47 .nil))) (by decide +kernel)
private theorem p9109175197 : Nat.Prime 9109175197 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (149, 1), (197, 1), (2351, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p149 (.cons p197 (.cons p2351 .nil)))))) (by decide +kernel)
private theorem p74323 : Nat.Prime 74323 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (4129, 1)]) (.cons p2 (.cons p3 (.cons p4129 .nil))) (by decide +kernel)
private theorem p9109175527 : Nat.Prime 9109175527 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (3, 2), (11, 1), (619, 1), (74323, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p619 (.cons p74323 .nil))))) (by decide +kernel)
private theorem row23859 : Covered 23859 23860 :=
  one (certified_pair (j:=23859) (d:=165) p9109175197 p9109175527 (by decide +kernel))
private theorem p78533951 : Nat.Prime 78533951 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 2), (11, 1), (142789, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p142789 .nil)))) (by decide +kernel)
private theorem p9109938317 : Nat.Prime 9109938317 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (29, 1), (78533951, 1)]) (.cons p2 (.cons p29 (.cons p78533951 .nil))) (by decide +kernel)
private theorem p5297 : Nat.Prime 5297 :=
  certified_prime (a:=3) (f:=[(2, 4), (331, 1)]) (.cons p2 (.cons p331 .nil)) (by decide +kernel)
private theorem p9109939511 : Nat.Prime 9109939511 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (79, 1), (311, 1), (5297, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p79 (.cons p311 (.cons p5297 .nil)))))) (by decide +kernel)
private theorem row23860 : Covered 23860 23861 :=
  one (certified_pair (j:=23860) (d:=597) p9109938317 p9109939511 (by decide +kernel))
private theorem p5791 : Nat.Prime 5791 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (193, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p193 .nil)))) (by decide +kernel)
private theorem p9110702333 : Nat.Prime 9110702333 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (41, 1), (53, 1), (181, 1), (5791, 1)]) (.cons p2 (.cons p41 (.cons p53 (.cons p181 (.cons p5791 .nil))))) (by decide +kernel)
private theorem p1699 : Nat.Prime 1699 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (283, 1)]) (.cons p2 (.cons p3 (.cons p283 .nil))) (by decide +kernel)
private theorem p132523 : Nat.Prime 132523 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (1699, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p1699 .nil)))) (by decide +kernel)
private theorem p795139 : Nat.Prime 795139 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (132523, 1)]) (.cons p2 (.cons p3 (.cons p132523 .nil))) (by decide +kernel)
private theorem p9110702663 : Nat.Prime 9110702663 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (17, 1), (337, 1), (795139, 1)]) (.cons p2 (.cons p17 (.cons p337 (.cons p795139 .nil)))) (by decide +kernel)
private theorem row23861 : Covered 23861 23862 :=
  one (certified_pair (j:=23861) (d:=165) p9110702333 p9110702663 (by decide +kernel))
private theorem p4218271 : Nat.Prime 4218271 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (53, 1), (379, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p53 (.cons p379 .nil)))))) (by decide +kernel)
private theorem p9111465361 : Nat.Prime 9111465361 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 4), (3, 3), (5, 1), (4218271, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p4218271 .nil)))) (by decide +kernel)
private theorem p125929 : Nat.Prime 125929 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 3), (11, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p53 .nil)))) (by decide +kernel)
private theorem p9111466867 : Nat.Prime 9111466867 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (31, 1), (389, 1), (125929, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p389 (.cons p125929 .nil))))) (by decide +kernel)
private theorem row23862 : Covered 23862 23863 :=
  one (certified_pair (j:=23862) (d:=753) p9111465361 p9111466867 (by decide +kernel))
private theorem p29394289 : Nat.Prime 29394289 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 2), (7, 1), (11, 2), (241, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p241 .nil))))) (by decide +kernel)
private theorem p9112229591 : Nat.Prime 9112229591 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (5, 1), (31, 1), (29394289, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p29394289 .nil)))) (by decide +kernel)
private theorem p9112229933 : Nat.Prime 9112229933 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (13, 1), (43, 1), (439, 1), (9283, 1)]) (.cons p2 (.cons p13 (.cons p43 (.cons p439 (.cons p9283 .nil))))) (by decide +kernel)
private theorem row23863 : Covered 23863 23864 :=
  one (certified_pair (j:=23863) (d:=171) p9112229591 p9112229933 (by decide +kernel))
private theorem p13693 : Nat.Prime 13693 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (163, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p163 .nil)))) (by decide +kernel)
private theorem p328633 : Nat.Prime 328633 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (13693, 1)]) (.cons p2 (.cons p3 (.cons p13693 .nil))) (by decide +kernel)
private theorem p9112993091 : Nat.Prime 9112993091 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (47, 1), (59, 1), (328633, 1)]) (.cons p2 (.cons p5 (.cons p47 (.cons p59 (.cons p328633 .nil))))) (by decide +kernel)
private theorem p9112993793 : Nat.Prime 9112993793 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 14), (7, 1), (181, 1), (439, 1)]) (.cons p2 (.cons p7 (.cons p181 (.cons p439 .nil)))) (by decide +kernel)
private theorem row23864 : Covered 23864 23865 :=
  one (certified_pair (j:=23864) (d:=351) p9112993091 p9112993793 (by decide +kernel))
private theorem p108497107 : Nat.Prime 108497107 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (19, 2), (59, 1), (283, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p59 (.cons p283 .nil))))) (by decide +kernel)
private theorem p9113756989 : Nat.Prime 9113756989 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (108497107, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p108497107 .nil)))) (by decide +kernel)
private theorem p3907 : Nat.Prime 3907 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 .nil)))) (by decide +kernel)
private theorem p129593 : Nat.Prime 129593 :=
  certified_prime (a:=3) (f:=[(2, 3), (97, 1), (167, 1)]) (.cons p2 (.cons p97 (.cons p167 .nil))) (by decide +kernel)
private theorem p9113757319 : Nat.Prime 9113757319 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (3907, 1), (129593, 1)]) (.cons p2 (.cons p3 (.cons p3907 (.cons p129593 .nil)))) (by decide +kernel)
private theorem row23865 : Covered 23865 23866 :=
  one (certified_pair (j:=23865) (d:=165) p9113756989 p9113757319 (by decide +kernel))
private theorem p5857661 : Nat.Prime 5857661 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (109, 1), (2687, 1)]) (.cons p2 (.cons p5 (.cons p109 (.cons p2687 .nil)))) (by decide +kernel)
private theorem p9114520517 : Nat.Prime 9114520517 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (389, 1), (5857661, 1)]) (.cons p2 (.cons p389 (.cons p5857661 .nil))) (by decide +kernel)
private theorem p865741 : Nat.Prime 865741 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (47, 1), (307, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p47 (.cons p307 .nil))))) (by decide +kernel)
private theorem p325518617 : Nat.Prime 325518617 :=
  certified_prime (a:=3) (f:=[(2, 3), (47, 1), (865741, 1)]) (.cons p2 (.cons p47 (.cons p865741 .nil))) (by decide +kernel)
private theorem p4557260639 : Nat.Prime 4557260639 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (7, 1), (325518617, 1)]) (.cons p2 (.cons p7 (.cons p325518617 .nil))) (by decide +kernel)
private theorem p9114521279 : Nat.Prime 9114521279 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 1), (4557260639, 1)]) (.cons p2 (.cons p4557260639 .nil)) (by decide +kernel)
private theorem row23866 : Covered 23866 23867 :=
  one (certified_pair (j:=23866) (d:=381) p9114520517 p9114521279 (by decide +kernel))
private theorem p14479 : Nat.Prime 14479 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (19, 1), (127, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p127 .nil)))) (by decide +kernel)
private theorem p29595077 : Nat.Prime 29595077 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (73, 1), (14479, 1)]) (.cons p2 (.cons p7 (.cons p73 (.cons p14479 .nil)))) (by decide +kernel)
private theorem p9115283717 : Nat.Prime 9115283717 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (11, 1), (29595077, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p29595077 .nil)))) (by decide +kernel)
private theorem p21107 : Nat.Prime 21107 :=
  certified_prime (a:=2) (f:=[(2, 1), (61, 1), (173, 1)]) (.cons p2 (.cons p61 (.cons p173 .nil))) (by decide +kernel)
private theorem p548783 : Nat.Prime 548783 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (21107, 1)]) (.cons p2 (.cons p13 (.cons p21107 .nil))) (by decide +kernel)
private theorem p9115285631 : Nat.Prime 9115285631 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (11, 1), (151, 1), (548783, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p151 (.cons p548783 .nil))))) (by decide +kernel)
private theorem row23867 : Covered 23867 23868 :=
  one (certified_pair (j:=23867) (d:=957) p9115283717 p9115285631 (by decide +kernel))
private theorem p265619 : Nat.Prime 265619 :=
  certified_prime (a:=2) (f:=[(2, 1), (59, 1), (2251, 1)]) (.cons p2 (.cons p59 (.cons p2251 .nil))) (by decide +kernel)
private theorem p2124953 : Nat.Prime 2124953 :=
  certified_prime (a:=3) (f:=[(2, 3), (265619, 1)]) (.cons p2 (.cons p265619 .nil)) (by decide +kernel)
private theorem p9116048371 : Nat.Prime 9116048371 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (13, 1), (2124953, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p13 (.cons p2124953 .nil)))))) (by decide +kernel)
private theorem p1291957 : Nat.Prime 1291957 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (23, 1), (31, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p31 (.cons p151 .nil))))) (by decide +kernel)
private theorem p9116048593 : Nat.Prime 9116048593 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 4), (3, 2), (7, 2), (1291957, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1291957 .nil)))) (by decide +kernel)
private theorem row23868 : Covered 23868 23869 :=
  one (certified_pair (j:=23868) (d:=111) p9116048371 p9116048593 (by decide +kernel))
private theorem p4558405853 : Nat.Prime 4558405853 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (11, 1), (13, 1), (197, 1), (5779, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p13 (.cons p197 (.cons p5779 .nil)))))) (by decide +kernel)
private theorem p9116811707 : Nat.Prime 9116811707 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (4558405853, 1)]) (.cons p2 (.cons p4558405853 .nil)) (by decide +kernel)
private theorem p9116812937 : Nat.Prime 9116812937 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (7, 1), (11, 1), (71, 1), (149, 1), (1399, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p71 (.cons p149 (.cons p1399 .nil)))))) (by decide +kernel)
private theorem row23869 : Covered 23869 23870 :=
  one (certified_pair (j:=23869) (d:=615) p9116811707 p9116812937 (by decide +kernel))
private theorem p7333 : Nat.Prime 7333 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (13, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p47 .nil)))) (by decide +kernel)
private theorem p557309 : Nat.Prime 557309 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (7333, 1)]) (.cons p2 (.cons p19 (.cons p7333 .nil))) (by decide +kernel)
private theorem p11146181 : Nat.Prime 11146181 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (557309, 1)]) (.cons p2 (.cons p5 (.cons p557309 .nil))) (by decide +kernel)
private theorem p9117576059 : Nat.Prime 9117576059 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (409, 1), (11146181, 1)]) (.cons p2 (.cons p409 (.cons p11146181 .nil))) (by decide +kernel)
private theorem p19433 : Nat.Prime 19433 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (347, 1)]) (.cons p2 (.cons p7 (.cons p347 .nil))) (by decide +kernel)
private theorem p38867 : Nat.Prime 38867 :=
  certified_prime (a:=2) (f:=[(2, 1), (19433, 1)]) (.cons p2 (.cons p19433 .nil)) (by decide +kernel)
private theorem p9117576329 : Nat.Prime 9117576329 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (7, 1), (59, 1), (71, 1), (38867, 1)]) (.cons p2 (.cons p7 (.cons p59 (.cons p71 (.cons p38867 .nil))))) (by decide +kernel)
private theorem row23870 : Covered 23870 23871 :=
  one (certified_pair (j:=23870) (d:=135) p9117576059 p9117576329 (by decide +kernel))
private theorem p2056459 : Nat.Prime 2056459 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (233, 1), (1471, 1)]) (.cons p2 (.cons p3 (.cons p233 (.cons p1471 .nil)))) (by decide +kernel)
private theorem p9118339207 : Nat.Prime 9118339207 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (739, 1), (2056459, 1)]) (.cons p2 (.cons p3 (.cons p739 (.cons p2056459 .nil)))) (by decide +kernel)
private theorem p5849 : Nat.Prime 5849 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (43, 1)]) (.cons p2 (.cons p17 (.cons p43 .nil))) (by decide +kernel)
private theorem p11699 : Nat.Prime 11699 :=
  certified_prime (a:=2) (f:=[(2, 1), (5849, 1)]) (.cons p2 (.cons p5849 .nil)) (by decide +kernel)
private theorem p433 : Nat.Prime 433 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 3)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p64951 : Nat.Prime 64951 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (433, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p433 .nil)))) (by decide +kernel)
private theorem p9118340989 : Nat.Prime 9118340989 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 2), (3, 1), (11699, 1), (64951, 1)]) (.cons p2 (.cons p3 (.cons p11699 (.cons p64951 .nil)))) (by decide +kernel)
private theorem row23871 : Covered 23871 23872 :=
  one (certified_pair (j:=23871) (d:=891) p9118339207 p9118340989 (by decide +kernel))
private theorem p9119103761 : Nat.Prime 9119103761 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 4), (5, 1), (13, 1), (83, 1), (89, 1), (1187, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p83 (.cons p89 (.cons p1187 .nil)))))) (by decide +kernel)
private theorem p1594249 : Nat.Prime 1594249 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (181, 1), (367, 1)]) (.cons p2 (.cons p3 (.cons p181 (.cons p367 .nil)))) (by decide +kernel)
private theorem p350734781 : Nat.Prime 350734781 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (11, 1), (1594249, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p1594249 .nil)))) (by decide +kernel)
private theorem p9119104307 : Nat.Prime 9119104307 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (13, 1), (350734781, 1)]) (.cons p2 (.cons p13 (.cons p350734781 .nil))) (by decide +kernel)
private theorem row23872 : Covered 23872 23873 :=
  one (certified_pair (j:=23872) (d:=273) p9119103761 p9119104307 (by decide +kernel))
private theorem p1039 : Nat.Prime 1039 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (173, 1)]) (.cons p2 (.cons p3 (.cons p173 .nil))) (by decide +kernel)
private theorem p374041 : Nat.Prime 374041 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (5, 1), (1039, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1039 .nil)))) (by decide +kernel)
private theorem p9119867663 : Nat.Prime 9119867663 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (73, 1), (167, 1), (374041, 1)]) (.cons p2 (.cons p73 (.cons p167 (.cons p374041 .nil)))) (by decide +kernel)
private theorem p48371 : Nat.Prime 48371 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (691, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p691 .nil)))) (by decide +kernel)
private theorem p9119868341 : Nat.Prime 9119868341 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (857, 1), (48371, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p857 (.cons p48371 .nil))))) (by decide +kernel)
private theorem row23873 : Covered 23873 23874 :=
  one (certified_pair (j:=23873) (d:=339) p9119867663 p9119868341 (by decide +kernel))
private theorem p72385967 : Nat.Prime 72385967 :=
  certified_prime (a:=10) (f:=[(2, 1), (17, 1), (1409, 1), (1511, 1)]) (.cons p2 (.cons p17 (.cons p1409 (.cons p1511 .nil)))) (by decide +kernel)
private theorem p9120631843 : Nat.Prime 9120631843 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (72385967, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p72385967 .nil)))) (by decide +kernel)
private theorem p9120632161 : Nat.Prime 9120632161 :=
  certified_prime_with_fuel (fuel:=34) (a:=19) (f:=[(2, 5), (3, 1), (5, 1), (61, 1), (79, 1), (3943, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p61 (.cons p79 (.cons p3943 .nil)))))) (by decide +kernel)
private theorem row23874 : Covered 23874 23875 :=
  one (certified_pair (j:=23874) (d:=159) p9120631843 p9120632161 (by decide +kernel))
private theorem p8713 : Nat.Prime 8713 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (11, 2)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p130859 : Nat.Prime 130859 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (13, 1), (719, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p719 .nil)))) (by decide +kernel)
private theorem p9121395737 : Nat.Prime 9121395737 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (8713, 1), (130859, 1)]) (.cons p2 (.cons p8713 (.cons p130859 .nil))) (by decide +kernel)
private theorem p49177 : Nat.Prime 49177 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (683, 1)]) (.cons p2 (.cons p3 (.cons p683 .nil))) (by decide +kernel)
private theorem p196709 : Nat.Prime 196709 :=
  certified_prime (a:=2) (f:=[(2, 2), (49177, 1)]) (.cons p2 (.cons p49177 .nil)) (by decide +kernel)
private theorem p9121396331 : Nat.Prime 9121396331 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (5, 1), (4637, 1), (196709, 1)]) (.cons p2 (.cons p5 (.cons p4637 (.cons p196709 .nil)))) (by decide +kernel)
private theorem row23875 : Covered 23875 23876 :=
  one (certified_pair (j:=23875) (d:=297) p9121395737 p9121396331 (by decide +kernel))
private theorem p16553 : Nat.Prime 16553 :=
  certified_prime (a:=3) (f:=[(2, 3), (2069, 1)]) (.cons p2 (.cons p2069 .nil)) (by decide +kernel)
private theorem p51248089 : Nat.Prime 51248089 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (43, 1), (16553, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p16553 .nil)))) (by decide +kernel)
private theorem p9122159843 : Nat.Prime 9122159843 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (89, 1), (51248089, 1)]) (.cons p2 (.cons p89 (.cons p51248089 .nil))) (by decide +kernel)
private theorem p6629477 : Nat.Prime 6629477 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (59, 1), (4013, 1)]) (.cons p2 (.cons p7 (.cons p59 (.cons p4013 .nil)))) (by decide +kernel)
private theorem p9122160353 : Nat.Prime 9122160353 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (43, 1), (6629477, 1)]) (.cons p2 (.cons p43 (.cons p6629477 .nil))) (by decide +kernel)
private theorem row23876 : Covered 23876 23877 :=
  one (certified_pair (j:=23876) (d:=255) p9122159843 p9122160353 (by decide +kernel))
private theorem p571 : Nat.Prime 571 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p2803 : Nat.Prime 2803 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (467, 1)]) (.cons p2 (.cons p3 (.cons p467 .nil))) (by decide +kernel)
private theorem p9122924101 : Nat.Prime 9122924101 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (5, 2), (19, 1), (571, 1), (2803, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p571 (.cons p2803 .nil)))))) (by decide +kernel)
private theorem p20051 : Nat.Prime 20051 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (401, 1)]) (.cons p2 (.cons p5 (.cons p401 .nil))) (by decide +kernel)
private theorem p9122924287 : Nat.Prime 9122924287 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (23, 1), (157, 1), (20051, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 (.cons p157 (.cons p20051 .nil)))))) (by decide +kernel)
private theorem row23877 : Covered 23877 23878 :=
  one (certified_pair (j:=23877) (d:=93) p9122924101 p9122924287 (by decide +kernel))
private theorem p63113 : Nat.Prime 63113 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 3), (23, 1)]) (.cons p2 (.cons p7 (.cons p23 .nil))) (by decide +kernel)
private theorem p126227 : Nat.Prime 126227 :=
  certified_prime (a:=2) (f:=[(2, 1), (63113, 1)]) (.cons p2 (.cons p63113 .nil)) (by decide +kernel)
private theorem p35091107 : Nat.Prime 35091107 :=
  certified_prime (a:=2) (f:=[(2, 1), (139, 1), (126227, 1)]) (.cons p2 (.cons p139 (.cons p126227 .nil))) (by decide +kernel)
private theorem p9123687821 : Nat.Prime 9123687821 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (13, 1), (35091107, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p35091107 .nil)))) (by decide +kernel)
private theorem p5743 : Nat.Prime 5743 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 2), (11, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p29 .nil)))) (by decide +kernel)
private theorem p264179 : Nat.Prime 264179 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (5743, 1)]) (.cons p2 (.cons p23 (.cons p5743 .nil))) (by decide +kernel)
private theorem p3170149 : Nat.Prime 3170149 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (264179, 1)]) (.cons p2 (.cons p3 (.cons p264179 .nil))) (by decide +kernel)
private theorem p9123688823 : Nat.Prime 9123688823 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (1439, 1), (3170149, 1)]) (.cons p2 (.cons p1439 (.cons p3170149 .nil))) (by decide +kernel)
private theorem row23878 : Covered 23878 23879 :=
  one (certified_pair (j:=23878) (d:=501) p9123687821 p9123688823 (by decide +kernel))
private theorem p6491 : Nat.Prime 6491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (59, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p59 .nil)))) (by decide +kernel)
private theorem p12983 : Nat.Prime 12983 :=
  certified_prime (a:=5) (f:=[(2, 1), (6491, 1)]) (.cons p2 (.cons p6491 .nil)) (by decide +kernel)
private theorem p9124452401 : Nat.Prime 9124452401 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 4), (5, 2), (7, 1), (251, 1), (12983, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p251 (.cons p12983 .nil))))) (by decide +kernel)
private theorem p458377 : Nat.Prime 458377 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (71, 1), (269, 1)]) (.cons p2 (.cons p3 (.cons p71 (.cons p269 .nil)))) (by decide +kernel)
private theorem p9124452563 : Nat.Prime 9124452563 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (37, 1), (269, 1), (458377, 1)]) (.cons p2 (.cons p37 (.cons p269 (.cons p458377 .nil)))) (by decide +kernel)
private theorem row23879 : Covered 23879 23880 :=
  one (certified_pair (j:=23879) (d:=81) p9124452401 p9124452563 (by decide +kernel))
private theorem p41903 : Nat.Prime 41903 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (41, 1), (73, 1)]) (.cons p2 (.cons p7 (.cons p41 (.cons p73 .nil)))) (by decide +kernel)
private theorem p9125216311 : Nat.Prime 9125216311 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (17, 1), (61, 1), (41903, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p17 (.cons p61 (.cons p41903 .nil))))))) (by decide +kernel)
private theorem p69143 : Nat.Prime 69143 :=
  certified_prime (a:=5) (f:=[(2, 1), (181, 1), (191, 1)]) (.cons p2 (.cons p181 (.cons p191 .nil))) (by decide +kernel)
private theorem p19498327 : Nat.Prime 19498327 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (47, 1), (69143, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p69143 .nil)))) (by decide +kernel)
private theorem p9125217037 : Nat.Prime 9125217037 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 2), (13, 1), (19498327, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19498327 .nil)))) (by decide +kernel)
private theorem row23880 : Covered 23880 23881 :=
  one (certified_pair (j:=23880) (d:=363) p9125216311 p9125217037 (by decide +kernel))
private theorem p2129 : Nat.Prime 2129 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (19, 1)]) (.cons p2 (.cons p7 (.cons p19 .nil))) (by decide +kernel)
private theorem p4259 : Nat.Prime 4259 :=
  certified_prime (a:=2) (f:=[(2, 1), (2129, 1)]) (.cons p2 (.cons p2129 .nil)) (by decide +kernel)
private theorem p9125980769 : Nat.Prime 9125980769 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (29, 1), (2309, 1), (4259, 1)]) (.cons p2 (.cons p29 (.cons p2309 (.cons p4259 .nil)))) (by decide +kernel)
private theorem p59951 : Nat.Prime 59951 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 2), (11, 1), (109, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p109 .nil)))) (by decide +kernel)
private theorem p4562990513 : Nat.Prime 4562990513 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (67, 1), (71, 1), (59951, 1)]) (.cons p2 (.cons p67 (.cons p71 (.cons p59951 .nil)))) (by decide +kernel)
private theorem p9125981027 : Nat.Prime 9125981027 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (4562990513, 1)]) (.cons p2 (.cons p4562990513 .nil)) (by decide +kernel)
private theorem row23881 : Covered 23881 23882 :=
  one (certified_pair (j:=23881) (d:=129) p9125980769 p9125981027 (by decide +kernel))
private theorem p23789 : Nat.Prime 23789 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (313, 1)]) (.cons p2 (.cons p19 (.cons p313 .nil))) (by decide +kernel)
private theorem p10657 : Nat.Prime 10657 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 2), (37, 1)]) (.cons p2 (.cons p3 (.cons p37 .nil))) (by decide +kernel)
private theorem p191827 : Nat.Prime 191827 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (10657, 1)]) (.cons p2 (.cons p3 (.cons p10657 .nil))) (by decide +kernel)
private theorem p9126745007 : Nat.Prime 9126745007 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (23789, 1), (191827, 1)]) (.cons p2 (.cons p23789 (.cons p191827 .nil))) (by decide +kernel)
private theorem p256369 : Nat.Prime 256369 :=
  certified_prime (a:=31) (f:=[(2, 4), (3, 1), (7, 2), (109, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p109 .nil)))) (by decide +kernel)
private theorem p1025477 : Nat.Prime 1025477 :=
  certified_prime (a:=2) (f:=[(2, 2), (256369, 1)]) (.cons p2 (.cons p256369 .nil)) (by decide +kernel)
private theorem p9126745301 : Nat.Prime 9126745301 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 2), (89, 1), (1025477, 1)]) (.cons p2 (.cons p5 (.cons p89 (.cons p1025477 .nil)))) (by decide +kernel)
private theorem row23882 : Covered 23882 23883 :=
  one (certified_pair (j:=23882) (d:=147) p9126745007 p9126745301 (by decide +kernel))
private theorem p3527 : Nat.Prime 3527 :=
  certified_prime (a:=5) (f:=[(2, 1), (41, 1), (43, 1)]) (.cons p2 (.cons p41 (.cons p43 .nil))) (by decide +kernel)
private theorem p11981 : Nat.Prime 11981 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (599, 1)]) (.cons p2 (.cons p5 (.cons p599 .nil))) (by decide +kernel)
private theorem p169027949 : Nat.Prime 169027949 :=
  certified_prime (a:=2) (f:=[(2, 2), (3527, 1), (11981, 1)]) (.cons p2 (.cons p3527 (.cons p11981 .nil))) (by decide +kernel)
private theorem p9127509247 : Nat.Prime 9127509247 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 3), (169027949, 1)]) (.cons p2 (.cons p3 (.cons p169027949 .nil))) (by decide +kernel)
private theorem p190633 : Nat.Prime 190633 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (13, 2), (47, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p47 .nil)))) (by decide +kernel)
private theorem p5718991 : Nat.Prime 5718991 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (190633, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p190633 .nil)))) (by decide +kernel)
private theorem p9127509637 : Nat.Prime 9127509637 :=
  certified_prime_with_fuel (fuel:=34) (a:=14) (f:=[(2, 2), (3, 1), (7, 1), (19, 1), (5718991, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p5718991 .nil))))) (by decide +kernel)
private theorem row23883 : Covered 23883 23884 :=
  one (certified_pair (j:=23883) (d:=195) p9127509247 p9127509637 (by decide +kernel))
private theorem p9128273591 : Nat.Prime 9128273591 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 1), (5, 1), (17, 1), (127, 1), (157, 1), (2693, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p127 (.cons p157 (.cons p2693 .nil)))))) (by decide +kernel)
private theorem p13099 : Nat.Prime 13099 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (37, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p59 .nil)))) (by decide +kernel)
private theorem p9128273933 : Nat.Prime 9128273933 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (83, 1), (2099, 1), (13099, 1)]) (.cons p2 (.cons p83 (.cons p2099 (.cons p13099 .nil)))) (by decide +kernel)
private theorem row23884 : Covered 23884 23885 :=
  one (certified_pair (j:=23884) (d:=171) p9128273591 p9128273933 (by decide +kernel))
private theorem p3359 : Nat.Prime 3359 :=
  certified_prime (a:=11) (f:=[(2, 1), (23, 1), (73, 1)]) (.cons p2 (.cons p23 (.cons p73 .nil))) (by decide +kernel)
private theorem p6719 : Nat.Prime 6719 :=
  certified_prime (a:=11) (f:=[(2, 1), (3359, 1)]) (.cons p2 (.cons p3359 .nil)) (by decide +kernel)
private theorem p7151 : Nat.Prime 7151 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (11, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p9129038111 : Nat.Prime 9129038111 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (19, 1), (6719, 1), (7151, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p6719 (.cons p7151 .nil))))) (by decide +kernel)
private theorem p9129038117 : Nat.Prime 9129038117 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (11, 2), (43, 2), (101, 2)]) (.cons p2 (.cons p11 (.cons p43 (.cons p101 .nil)))) (by decide +kernel)
private theorem row23885 : Covered 23885 23886 :=
  one (certified_pair (j:=23885) (d:=3) p9129038111 p9129038117 (by decide +kernel))
private theorem p757 : Nat.Prime 757 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p9129801529 : Nat.Prime 9129801529 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 3), (3, 2), (191, 1), (757, 1), (877, 1)]) (.cons p2 (.cons p3 (.cons p191 (.cons p757 (.cons p877 .nil))))) (by decide +kernel)
private theorem p4583 : Nat.Prime 4583 :=
  certified_prime (a:=5) (f:=[(2, 1), (29, 1), (79, 1)]) (.cons p2 (.cons p29 (.cons p79 .nil))) (by decide +kernel)
private theorem p47431 : Nat.Prime 47431 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 2), (5, 1), (17, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p31 .nil))))) (by decide +kernel)
private theorem p9129803467 : Nat.Prime 9129803467 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (4583, 1), (47431, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p4583 (.cons p47431 .nil))))) (by decide +kernel)
private theorem row23886 : Covered 23886 23887 :=
  one (certified_pair (j:=23886) (d:=969) p9129801529 p9129803467 (by decide +kernel))
private theorem p2423 : Nat.Prime 2423 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (173, 1)]) (.cons p2 (.cons p7 (.cons p173 .nil))) (by decide +kernel)
private theorem p9130566671 : Nat.Prime 9130566671 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (139, 1), (2423, 1), (2711, 1)]) (.cons p2 (.cons p5 (.cons p139 (.cons p2423 (.cons p2711 .nil))))) (by decide +kernel)
private theorem p26701 : Nat.Prime 26701 :=
  certified_prime (a:=22) (f:=[(2, 2), (3, 1), (5, 2), (89, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p89 .nil)))) (by decide +kernel)
private theorem p9130567157 : Nat.Prime 9130567157 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (53, 1), (1613, 1), (26701, 1)]) (.cons p2 (.cons p53 (.cons p1613 (.cons p26701 .nil)))) (by decide +kernel)
private theorem row23887 : Covered 23887 23888 :=
  one (certified_pair (j:=23887) (d:=243) p9130566671 p9130567157 (by decide +kernel))
private theorem p739379 : Nat.Prime 739379 :=
  certified_prime (a:=2) (f:=[(2, 1), (337, 1), (1097, 1)]) (.cons p2 (.cons p337 (.cons p1097 .nil))) (by decide +kernel)
private theorem p9131330651 : Nat.Prime 9131330651 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 2), (13, 1), (19, 1), (739379, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p19 (.cons p739379 .nil))))) (by decide +kernel)
private theorem p2666861 : Nat.Prime 2666861 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (43, 1), (443, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p43 (.cons p443 .nil))))) (by decide +kernel)
private theorem p1141416509 : Nat.Prime 1141416509 :=
  certified_prime (a:=2) (f:=[(2, 2), (107, 1), (2666861, 1)]) (.cons p2 (.cons p107 (.cons p2666861 .nil))) (by decide +kernel)
private theorem p9131332073 : Nat.Prime 9131332073 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (1141416509, 1)]) (.cons p2 (.cons p1141416509 .nil)) (by decide +kernel)
private theorem row23888 : Covered 23888 23889 :=
  one (certified_pair (j:=23888) (d:=711) p9131330651 p9131332073 (by decide +kernel))
private theorem p106019 : Nat.Prime 106019 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (61, 1), (79, 1)]) (.cons p2 (.cons p11 (.cons p61 (.cons p79 .nil)))) (by decide +kernel)
private theorem p212039 : Nat.Prime 212039 :=
  certified_prime (a:=7) (f:=[(2, 1), (106019, 1)]) (.cons p2 (.cons p106019 .nil)) (by decide +kernel)
private theorem p9132095653 : Nat.Prime 9132095653 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (37, 1), (97, 1), (212039, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p97 (.cons p212039 .nil))))) (by decide +kernel)
private theorem p7927 : Nat.Prime 7927 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1321, 1)]) (.cons p2 (.cons p3 (.cons p1321 .nil))) (by decide +kernel)
private theorem p47563 : Nat.Prime 47563 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7927, 1)]) (.cons p2 (.cons p3 (.cons p7927 .nil))) (by decide +kernel)
private theorem p304403201 : Nat.Prime 304403201 :=
  certified_prime (a:=3) (f:=[(2, 8), (5, 2), (47563, 1)]) (.cons p2 (.cons p5 (.cons p47563 .nil))) (by decide +kernel)
private theorem p9132096031 : Nat.Prime 9132096031 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 1), (3, 1), (5, 1), (304403201, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p304403201 .nil)))) (by decide +kernel)
private theorem row23889 : Covered 23889 23890 :=
  one (certified_pair (j:=23889) (d:=189) p9132095653 p9132096031 (by decide +kernel))
private theorem p21841 : Nat.Prime 21841 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (5, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 .nil))))) (by decide +kernel)
private theorem p4979749 : Nat.Prime 4979749 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (19, 1), (21841, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p21841 .nil)))) (by decide +kernel)
private theorem p9132859667 : Nat.Prime 9132859667 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (131, 1), (4979749, 1)]) (.cons p2 (.cons p7 (.cons p131 (.cons p4979749 .nil)))) (by decide +kernel)
private theorem p6715339 : Nat.Prime 6715339 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (281, 1), (569, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p281 (.cons p569 .nil))))) (by decide +kernel)
private theorem p9132861041 : Nat.Prime 9132861041 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (5, 1), (17, 1), (6715339, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p6715339 .nil)))) (by decide +kernel)
private theorem row23890 : Covered 23890 23891 :=
  one (certified_pair (j:=23890) (d:=687) p9132859667 p9132861041 (by decide +kernel))
private theorem p7963 : Nat.Prime 7963 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (1327, 1)]) (.cons p2 (.cons p3 (.cons p1327 .nil))) (by decide +kernel)
private theorem p142712887 : Nat.Prime 142712887 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (29, 1), (103, 1), (7963, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p103 (.cons p7963 .nil))))) (by decide +kernel)
private theorem p9133624769 : Nat.Prime 9133624769 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 6), (142712887, 1)]) (.cons p2 (.cons p142712887 .nil)) (by decide +kernel)
private theorem p333271 : Nat.Prime 333271 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (5, 1), (7, 1), (23, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p23 .nil))))) (by decide +kernel)
private theorem p9133625027 : Nat.Prime 9133625027 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (71, 1), (193, 1), (333271, 1)]) (.cons p2 (.cons p71 (.cons p193 (.cons p333271 .nil)))) (by decide +kernel)
private theorem row23891 : Covered 23891 23892 :=
  one (certified_pair (j:=23891) (d:=129) p9133624769 p9133625027 (by decide +kernel))
private theorem p23421511 : Nat.Prime 23421511 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (7, 2), (47, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p47 (.cons p113 .nil)))))) (by decide +kernel)
private theorem p9134389291 : Nat.Prime 9134389291 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (23421511, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p23421511 .nil))))) (by decide +kernel)
private theorem p47569 : Nat.Prime 47569 :=
  certified_prime (a:=17) (f:=[(2, 4), (3, 1), (991, 1)]) (.cons p2 (.cons p3 (.cons p991 .nil))) (by decide +kernel)
private theorem p9134389657 : Nat.Prime 9134389657 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 3), (3, 3), (7, 1), (127, 1), (47569, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p127 (.cons p47569 .nil))))) (by decide +kernel)
private theorem row23892 : Covered 23892 23893 :=
  one (certified_pair (j:=23892) (d:=183) p9134389291 p9134389657 (by decide +kernel))
private theorem p157502629 : Nat.Prime 157502629 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (19, 1), (409, 1), (563, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p409 (.cons p563 .nil))))) (by decide +kernel)
private theorem p9135152483 : Nat.Prime 9135152483 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (29, 1), (157502629, 1)]) (.cons p2 (.cons p29 (.cons p157502629 .nil))) (by decide +kernel)
private theorem p679699 : Nat.Prime 679699 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (41, 1), (307, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p307 .nil)))) (by decide +kernel)
private theorem p8156389 : Nat.Prime 8156389 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (679699, 1)]) (.cons p2 (.cons p3 (.cons p679699 .nil))) (by decide +kernel)
private theorem p9135155681 : Nat.Prime 9135155681 :=
  certified_prime_with_fuel (fuel:=34) (a:=15) (f:=[(2, 5), (5, 1), (7, 1), (8156389, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p8156389 .nil)))) (by decide +kernel)
private theorem row23893 : Covered 23893 23894 :=
  one (certified_pair (j:=23893) (d:=1599) p9135152483 p9135155681 (by decide +kernel))
private theorem p35227 : Nat.Prime 35227 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (19, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p103 .nil)))) (by decide +kernel)
private theorem p1268173 : Nat.Prime 1268173 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (35227, 1)]) (.cons p2 (.cons p3 (.cons p35227 .nil))) (by decide +kernel)
private theorem p9135918293 : Nat.Prime 9135918293 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (1801, 1), (1268173, 1)]) (.cons p2 (.cons p1801 (.cons p1268173 .nil))) (by decide +kernel)
private theorem p12637 : Nat.Prime 12637 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 5), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p9135919151 : Nat.Prime 9135919151 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 2), (19, 1), (761, 1), (12637, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p761 (.cons p12637 .nil))))) (by decide +kernel)
private theorem row23894 : Covered 23894 23895 :=
  one (certified_pair (j:=23894) (d:=429) p9135918293 p9135919151 (by decide +kernel))
private theorem p981173 : Nat.Prime 981173 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (47, 1), (307, 1)]) (.cons p2 (.cons p17 (.cons p47 (.cons p307 .nil)))) (by decide +kernel)
private theorem p9136682977 : Nat.Prime 9136682977 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 5), (3, 1), (97, 1), (981173, 1)]) (.cons p2 (.cons p3 (.cons p97 (.cons p981173 .nil)))) (by decide +kernel)
private theorem p23819 : Nat.Prime 23819 :=
  certified_prime (a:=2) (f:=[(2, 1), (11909, 1)]) (.cons p2 (.cons p11909 .nil)) (by decide +kernel)
private theorem p47639 : Nat.Prime 47639 :=
  certified_prime (a:=7) (f:=[(2, 1), (23819, 1)]) (.cons p2 (.cons p23819 .nil)) (by decide +kernel)
private theorem p9136683811 : Nat.Prime 9136683811 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (2131, 1), (47639, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2131 (.cons p47639 .nil))))) (by decide +kernel)
private theorem row23895 : Covered 23895 23896 :=
  one (certified_pair (j:=23895) (d:=417) p9136682977 p9136683811 (by decide +kernel))
private theorem p111432289 : Nat.Prime 111432289 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (11, 2), (53, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p53 (.cons p181 .nil))))) (by decide +kernel)
private theorem p9137447699 : Nat.Prime 9137447699 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (41, 1), (111432289, 1)]) (.cons p2 (.cons p41 (.cons p111432289 .nil))) (by decide +kernel)
private theorem p16823 : Nat.Prime 16823 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (647, 1)]) (.cons p2 (.cons p13 (.cons p647 .nil))) (by decide +kernel)
private theorem p33647 : Nat.Prime 33647 :=
  certified_prime (a:=5) (f:=[(2, 1), (16823, 1)]) (.cons p2 (.cons p16823 .nil)) (by decide +kernel)
private theorem p9137448497 : Nat.Prime 9137448497 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (11, 1), (1543, 1), (33647, 1)]) (.cons p2 (.cons p11 (.cons p1543 (.cons p33647 .nil)))) (by decide +kernel)
private theorem row23896 : Covered 23896 23897 :=
  one (certified_pair (j:=23896) (d:=399) p9137447699 p9137448497 (by decide +kernel))
private theorem p5669 : Nat.Prime 5669 :=
  certified_prime (a:=3) (f:=[(2, 2), (13, 1), (109, 1)]) (.cons p2 (.cons p13 (.cons p109 .nil))) (by decide +kernel)
private theorem p6661 : Nat.Prime 6661 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (5, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 .nil)))) (by decide +kernel)
private theorem p9138212579 : Nat.Prime 9138212579 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (11, 2), (5669, 1), (6661, 1)]) (.cons p2 (.cons p11 (.cons p5669 (.cons p6661 .nil)))) (by decide +kernel)
private theorem p285569159 : Nat.Prime 285569159 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 2), (971, 1), (3001, 1)]) (.cons p2 (.cons p7 (.cons p971 (.cons p3001 .nil)))) (by decide +kernel)
private theorem p9138213089 : Nat.Prime 9138213089 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (285569159, 1)]) (.cons p2 (.cons p285569159 .nil)) (by decide +kernel)
private theorem row23897 : Covered 23897 23898 :=
  one (certified_pair (j:=23897) (d:=255) p9138212579 p9138213089 (by decide +kernel))
private theorem p57251 : Nat.Prime 57251 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 3), (229, 1)]) (.cons p2 (.cons p5 (.cons p229 .nil))) (by decide +kernel)
private theorem p9138977131 : Nat.Prime 9138977131 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (17, 1), (313, 1), (57251, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p313 (.cons p57251 .nil)))))) (by decide +kernel)
private theorem p8231 : Nat.Prime 8231 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (823, 1)]) (.cons p2 (.cons p5 (.cons p823 .nil))) (by decide +kernel)
private theorem p9138978073 : Nat.Prime 9138978073 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (3, 2), (7, 1), (2203, 1), (8231, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p2203 (.cons p8231 .nil))))) (by decide +kernel)
private theorem row23898 : Covered 23898 23899 :=
  one (certified_pair (j:=23898) (d:=471) p9138977131 p9138978073 (by decide +kernel))
private theorem p24443 : Nat.Prime 24443 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 2), (101, 1)]) (.cons p2 (.cons p11 (.cons p101 .nil))) (by decide +kernel)
private theorem p586633 : Nat.Prime 586633 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (24443, 1)]) (.cons p2 (.cons p3 (.cons p24443 .nil))) (by decide +kernel)
private theorem p9139742141 : Nat.Prime 9139742141 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (19, 1), (41, 1), (586633, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p41 (.cons p586633 .nil))))) (by decide +kernel)
private theorem p7639 : Nat.Prime 7639 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (19, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p67 .nil)))) (by decide +kernel)
private theorem p598229 : Nat.Prime 598229 :=
  certified_prime (a:=2) (f:=[(2, 2), (347, 1), (431, 1)]) (.cons p2 (.cons p347 (.cons p431 .nil))) (by decide +kernel)
private theorem p9139742663 : Nat.Prime 9139742663 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7639, 1), (598229, 1)]) (.cons p2 (.cons p7639 (.cons p598229 .nil))) (by decide +kernel)
private theorem row23899 : Covered 23899 23900 :=
  one (certified_pair (j:=23899) (d:=261) p9139742141 p9139742663 (by decide +kernel))
private theorem p3253 : Nat.Prime 3253 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (271, 1)]) (.cons p2 (.cons p3 (.cons p271 .nil))) (by decide +kernel)
private theorem p9140507111 : Nat.Prime 9140507111 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (137, 1), (293, 1), (3253, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p137 (.cons p293 (.cons p3253 .nil)))))) (by decide +kernel)
private theorem p967 : Nat.Prime 967 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 .nil)))) (by decide +kernel)
private theorem p15473 : Nat.Prime 15473 :=
  certified_prime (a:=3) (f:=[(2, 4), (967, 1)]) (.cons p2 (.cons p967 .nil)) (by decide +kernel)
private theorem p185677 : Nat.Prime 185677 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (15473, 1)]) (.cons p2 (.cons p3 (.cons p15473 .nil))) (by decide +kernel)
private theorem p9140507357 : Nat.Prime 9140507357 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (31, 1), (397, 1), (185677, 1)]) (.cons p2 (.cons p31 (.cons p397 (.cons p185677 .nil)))) (by decide +kernel)
private theorem row23900 : Covered 23900 23901 :=
  one (certified_pair (j:=23900) (d:=123) p9140507111 p9140507357 (by decide +kernel))
private theorem p346891 : Nat.Prime 346891 :=
  certified_prime (a:=14) (f:=[(2, 1), (3, 1), (5, 1), (31, 1), (373, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 (.cons p373 .nil))))) (by decide +kernel)
private theorem p24976153 : Nat.Prime 24976153 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (346891, 1)]) (.cons p2 (.cons p3 (.cons p346891 .nil))) (by decide +kernel)
private theorem p9141271999 : Nat.Prime 9141271999 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (3, 1), (61, 1), (24976153, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p24976153 .nil)))) (by decide +kernel)
private theorem p488003 : Nat.Prime 488003 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (31, 1), (463, 1)]) (.cons p2 (.cons p17 (.cons p31 (.cons p463 .nil)))) (by decide +kernel)
private theorem p9141272197 : Nat.Prime 9141272197 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (223, 1), (488003, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p223 (.cons p488003 .nil))))) (by decide +kernel)
private theorem row23901 : Covered 23901 23902 :=
  one (certified_pair (j:=23901) (d:=99) p9141271999 p9141272197 (by decide +kernel))
private theorem p74311 : Nat.Prime 74311 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 1), (5, 1), (2477, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2477 .nil)))) (by decide +kernel)
private theorem p415547113 : Nat.Prime 415547113 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (233, 1), (74311, 1)]) (.cons p2 (.cons p3 (.cons p233 (.cons p74311 .nil)))) (by decide +kernel)
private theorem p9142036487 : Nat.Prime 9142036487 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (11, 1), (415547113, 1)]) (.cons p2 (.cons p11 (.cons p415547113 .nil))) (by decide +kernel)
private theorem p731363 : Nat.Prime 731363 :=
  certified_prime (a:=2) (f:=[(2, 1), (503, 1), (727, 1)]) (.cons p2 (.cons p503 (.cons p727 .nil))) (by decide +kernel)
private theorem p9142037501 : Nat.Prime 9142037501 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 5), (731363, 1)]) (.cons p2 (.cons p5 (.cons p731363 .nil))) (by decide +kernel)
private theorem row23902 : Covered 23902 23903 :=
  one (certified_pair (j:=23902) (d:=507) p9142036487 p9142037501 (by decide +kernel))
private theorem p9142801757 : Nat.Prime 9142801757 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (11, 1), (17, 1), (61, 1), (151, 1), (1327, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p61 (.cons p151 (.cons p1327 .nil)))))) (by decide +kernel)
private theorem p29453 : Nat.Prime 29453 :=
  certified_prime (a:=2) (f:=[(2, 2), (37, 1), (199, 1)]) (.cons p2 (.cons p37 (.cons p199 .nil))) (by decide +kernel)
private theorem p5007011 : Nat.Prime 5007011 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (17, 1), (29453, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p29453 .nil)))) (by decide +kernel)
private theorem p9142802087 : Nat.Prime 9142802087 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (11, 1), (83, 1), (5007011, 1)]) (.cons p2 (.cons p11 (.cons p83 (.cons p5007011 .nil)))) (by decide +kernel)
private theorem row23903 : Covered 23903 23904 :=
  one (certified_pair (j:=23903) (d:=165) p9142801757 p9142802087 (by decide +kernel))
private theorem p415013 : Nat.Prime 415013 :=
  certified_prime (a:=5) (f:=[(2, 2), (13, 1), (23, 1), (347, 1)]) (.cons p2 (.cons p13 (.cons p23 (.cons p347 .nil)))) (by decide +kernel)
private theorem p9143566417 : Nat.Prime 9143566417 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 4), (3, 4), (17, 1), (415013, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p415013 .nil)))) (by decide +kernel)
private theorem p18360577 : Nat.Prime 18360577 :=
  certified_prime (a:=5) (f:=[(2, 8), (3, 2), (13, 1), (613, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p613 .nil)))) (by decide +kernel)
private theorem p9143567347 : Nat.Prime 9143567347 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (83, 1), (18360577, 1)]) (.cons p2 (.cons p3 (.cons p83 (.cons p18360577 .nil)))) (by decide +kernel)
private theorem row23904 : Covered 23904 23905 :=
  one (certified_pair (j:=23904) (d:=465) p9143566417 p9143567347 (by decide +kernel))
private theorem p3157573 : Nat.Prime 3157573 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (11, 1), (19, 1), (1259, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p19 (.cons p1259 .nil))))) (by decide +kernel)
private theorem p9144331409 : Nat.Prime 9144331409 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (181, 1), (3157573, 1)]) (.cons p2 (.cons p181 (.cons p3157573 .nil))) (by decide +kernel)
private theorem p14627 : Nat.Prime 14627 :=
  certified_prime (a:=2) (f:=[(2, 1), (71, 1), (103, 1)]) (.cons p2 (.cons p71 (.cons p103 .nil))) (by decide +kernel)
private theorem p4572166169 : Nat.Prime 4572166169 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (41, 1), (953, 1), (14627, 1)]) (.cons p2 (.cons p41 (.cons p953 (.cons p14627 .nil)))) (by decide +kernel)
private theorem p9144332339 : Nat.Prime 9144332339 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (4572166169, 1)]) (.cons p2 (.cons p4572166169 .nil)) (by decide +kernel)
private theorem row23905 : Covered 23905 23906 :=
  one (certified_pair (j:=23905) (d:=465) p9144331409 p9144332339 (by decide +kernel))
private theorem p23911 : Nat.Prime 23911 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (797, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p797 .nil)))) (by decide +kernel)
private theorem p381045697 : Nat.Prime 381045697 :=
  certified_prime (a:=13) (f:=[(2, 6), (3, 1), (83, 1), (23911, 1)]) (.cons p2 (.cons p3 (.cons p83 (.cons p23911 .nil)))) (by decide +kernel)
private theorem p2286274183 : Nat.Prime 2286274183 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (381045697, 1)]) (.cons p2 (.cons p3 (.cons p381045697 .nil))) (by decide +kernel)
private theorem p9145096733 : Nat.Prime 9145096733 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (2286274183, 1)]) (.cons p2 (.cons p2286274183 .nil)) (by decide +kernel)
private theorem p7043 : Nat.Prime 7043 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (503, 1)]) (.cons p2 (.cons p7 (.cons p503 .nil))) (by decide +kernel)
private theorem p211291 : Nat.Prime 211291 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (7043, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7043 .nil)))) (by decide +kernel)
private theorem p9145097063 : Nat.Prime 9145097063 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (17, 1), (19, 1), (67, 1), (211291, 1)]) (.cons p2 (.cons p17 (.cons p19 (.cons p67 (.cons p211291 .nil))))) (by decide +kernel)
private theorem row23906 : Covered 23906 23907 :=
  one (certified_pair (j:=23906) (d:=165) p9145096733 p9145097063 (by decide +kernel))
private theorem p2102497 : Nat.Prime 2102497 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (11, 2), (181, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p181 .nil)))) (by decide +kernel)
private theorem p9145861951 : Nat.Prime 9145861951 :=
  certified_prime_with_fuel (fuel:=34) (a:=12) (f:=[(2, 1), (3, 1), (5, 2), (29, 1), (2102497, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p2102497 .nil))))) (by decide +kernel)
private theorem p9145861957 : Nat.Prime 9145861957 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 2), (3, 6), (7, 2), (11, 2), (23, 2)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p23 .nil))))) (by decide +kernel)
private theorem row23907 : Covered 23907 23908 :=
  one (certified_pair (j:=23907) (d:=3) p9145861951 p9145861957 (by decide +kernel))
private theorem p1499447 : Nat.Prime 1499447 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (101, 1), (571, 1)]) (.cons p2 (.cons p13 (.cons p101 (.cons p571 .nil)))) (by decide +kernel)
private theorem p74972351 : Nat.Prime 74972351 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 2), (1499447, 1)]) (.cons p2 (.cons p5 (.cons p1499447 .nil))) (by decide +kernel)
private theorem p9146626823 : Nat.Prime 9146626823 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (61, 1), (74972351, 1)]) (.cons p2 (.cons p61 (.cons p74972351 .nil))) (by decide +kernel)
private theorem p80051 : Nat.Prime 80051 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (1601, 1)]) (.cons p2 (.cons p5 (.cons p1601 .nil))) (by decide +kernel)
private theorem p9146627261 : Nat.Prime 9146627261 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (29, 1), (197, 1), (80051, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p197 (.cons p80051 .nil))))) (by decide +kernel)
private theorem row23908 : Covered 23908 23909 :=
  one (certified_pair (j:=23908) (d:=219) p9146626823 p9146627261 (by decide +kernel))
private theorem p9147391427 : Nat.Prime 9147391427 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (19, 1), (211, 1), (431, 1), (2647, 1)]) (.cons p2 (.cons p19 (.cons p211 (.cons p431 (.cons p2647 .nil))))) (by decide +kernel)
private theorem p1879 : Nat.Prime 1879 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (313, 1)]) (.cons p2 (.cons p3 (.cons p313 .nil))) (by decide +kernel)
private theorem p9147392897 : Nat.Prime 9147392897 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 7), (73, 1), (521, 1), (1879, 1)]) (.cons p2 (.cons p73 (.cons p521 (.cons p1879 .nil)))) (by decide +kernel)
private theorem row23909 : Covered 23909 23910 :=
  one (certified_pair (j:=23909) (d:=735) p9147391427 p9147392897 (by decide +kernel))
private theorem p5647 : Nat.Prime 5647 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (941, 1)]) (.cons p2 (.cons p3 (.cons p941 .nil))) (by decide +kernel)
private theorem p564701 : Nat.Prime 564701 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (5647, 1)]) (.cons p2 (.cons p5 (.cons p5647 .nil))) (by decide +kernel)
private theorem p10164619 : Nat.Prime 10164619 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (564701, 1)]) (.cons p2 (.cons p3 (.cons p564701 .nil))) (by decide +kernel)
private theorem p9148157101 : Nat.Prime 9148157101 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 2), (5, 2), (10164619, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p10164619 .nil)))) (by decide +kernel)
private theorem p38117323 : Nat.Prime 38117323 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (797, 1), (2657, 1)]) (.cons p2 (.cons p3 (.cons p797 (.cons p2657 .nil)))) (by decide +kernel)
private theorem p1524692921 : Nat.Prime 1524692921 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (38117323, 1)]) (.cons p2 (.cons p5 (.cons p38117323 .nil))) (by decide +kernel)
private theorem p9148157527 : Nat.Prime 9148157527 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (1524692921, 1)]) (.cons p2 (.cons p3 (.cons p1524692921 .nil))) (by decide +kernel)
private theorem row23910 : Covered 23910 23911 :=
  one (certified_pair (j:=23910) (d:=213) p9148157101 p9148157527 (by decide +kernel))
private theorem p1861 : Nat.Prime 1861 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 .nil)))) (by decide +kernel)
private theorem p94541 : Nat.Prime 94541 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (29, 1), (163, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p163 .nil)))) (by decide +kernel)
private theorem p351881603 : Nat.Prime 351881603 :=
  certified_prime (a:=2) (f:=[(2, 1), (1861, 1), (94541, 1)]) (.cons p2 (.cons p1861 (.cons p94541 .nil))) (by decide +kernel)
private theorem p9148921679 : Nat.Prime 9148921679 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (13, 1), (351881603, 1)]) (.cons p2 (.cons p13 (.cons p351881603 .nil))) (by decide +kernel)
private theorem p2939 : Nat.Prime 2939 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (113, 1)]) (.cons p2 (.cons p13 (.cons p113 .nil))) (by decide +kernel)
private theorem p5879 : Nat.Prime 5879 :=
  certified_prime (a:=11) (f:=[(2, 1), (2939, 1)]) (.cons p2 (.cons p2939 .nil)) (by decide +kernel)
private theorem p29927 : Nat.Prime 29927 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (1151, 1)]) (.cons p2 (.cons p13 (.cons p1151 .nil))) (by decide +kernel)
private theorem p9148923317 : Nat.Prime 9148923317 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (13, 1), (5879, 1), (29927, 1)]) (.cons p2 (.cons p13 (.cons p5879 (.cons p29927 .nil)))) (by decide +kernel)
private theorem row23911 : Covered 23911 23912 :=
  one (certified_pair (j:=23911) (d:=819) p9148921679 p9148923317 (by decide +kernel))
private theorem p71473 : Nat.Prime 71473 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (1489, 1)]) (.cons p2 (.cons p3 (.cons p1489 .nil))) (by decide +kernel)
private theorem p326774557 : Nat.Prime 326774557 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (127, 1), (71473, 1)]) (.cons p2 (.cons p3 (.cons p127 (.cons p71473 .nil)))) (by decide +kernel)
private theorem p9149687597 : Nat.Prime 9149687597 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (326774557, 1)]) (.cons p2 (.cons p7 (.cons p326774557 .nil))) (by decide +kernel)
private theorem p914968783 : Nat.Prime 914968783 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (7, 1), (13, 1), (31, 1), (37, 1), (487, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p31 (.cons p37 (.cons p487 .nil))))))) (by decide +kernel)
private theorem p9149687831 : Nat.Prime 9149687831 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (914968783, 1)]) (.cons p2 (.cons p5 (.cons p914968783 .nil))) (by decide +kernel)
private theorem row23912 : Covered 23912 23913 :=
  one (certified_pair (j:=23912) (d:=117) p9149687597 p9149687831 (by decide +kernel))
private theorem p3407 : Nat.Prime 3407 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (131, 1)]) (.cons p2 (.cons p13 (.cons p131 .nil))) (by decide +kernel)
private theorem p9150452461 : Nat.Prime 9150452461 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (43, 1), (347, 1), (3407, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43 (.cons p347 (.cons p3407 .nil)))))) (by decide +kernel)
private theorem p4957 : Nat.Prime 4957 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p59 .nil)))) (by decide +kernel)
private theorem p9150453463 : Nat.Prime 9150453463 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (29, 1), (103, 2), (4957, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p103 (.cons p4957 .nil))))) (by decide +kernel)
private theorem row23913 : Covered 23913 23914 :=
  one (certified_pair (j:=23913) (d:=501) p9150452461 p9150453463 (by decide +kernel))
private theorem p2459 : Nat.Prime 2459 :=
  certified_prime (a:=2) (f:=[(2, 1), (1229, 1)]) (.cons p2 (.cons p1229 .nil)) (by decide +kernel)
private theorem p4229 : Nat.Prime 4229 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (151, 1)]) (.cons p2 (.cons p7 (.cons p151 .nil))) (by decide +kernel)
private theorem p9151217681 : Nat.Prime 9151217681 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (5, 1), (11, 1), (2459, 1), (4229, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p2459 (.cons p4229 .nil))))) (by decide +kernel)
private theorem p227303 : Nat.Prime 227303 :=
  certified_prime (a:=5) (f:=[(2, 1), (29, 1), (3919, 1)]) (.cons p2 (.cons p29 (.cons p3919 .nil))) (by decide +kernel)
private theorem p415964491 : Nat.Prime 415964491 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (61, 1), (227303, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p61 (.cons p227303 .nil))))) (by decide +kernel)
private theorem p9151218803 : Nat.Prime 9151218803 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (11, 1), (415964491, 1)]) (.cons p2 (.cons p11 (.cons p415964491 .nil))) (by decide +kernel)
private theorem row23914 : Covered 23914 23915 :=
  one (certified_pair (j:=23914) (d:=561) p9151217681 p9151218803 (by decide +kernel))
private theorem p3593 : Nat.Prime 3593 :=
  certified_prime (a:=3) (f:=[(2, 3), (449, 1)]) (.cons p2 (.cons p449 .nil)) (by decide +kernel)
private theorem p1121017 : Nat.Prime 1121017 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (13, 1), (3593, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p3593 .nil)))) (by decide +kernel)
private theorem p9151982789 : Nat.Prime 9151982789 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (13, 1), (157, 1), (1121017, 1)]) (.cons p2 (.cons p13 (.cons p157 (.cons p1121017 .nil)))) (by decide +kernel)
private theorem p12782101 : Nat.Prime 12782101 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 2), (137, 1), (311, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p137 (.cons p311 .nil))))) (by decide +kernel)
private theorem p4575992159 : Nat.Prime 4575992159 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (179, 1), (12782101, 1)]) (.cons p2 (.cons p179 (.cons p12782101 .nil))) (by decide +kernel)
private theorem p9151984319 : Nat.Prime 9151984319 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (4575992159, 1)]) (.cons p2 (.cons p4575992159 .nil)) (by decide +kernel)
private theorem row23915 : Covered 23915 23916 :=
  one (certified_pair (j:=23915) (d:=765) p9151982789 p9151984319 (by decide +kernel))
private theorem p106363 : Nat.Prime 106363 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (19, 1), (311, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p311 .nil)))) (by decide +kernel)
private theorem p9152748877 : Nat.Prime 9152748877 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (71, 1), (101, 1), (106363, 1)]) (.cons p2 (.cons p3 (.cons p71 (.cons p101 (.cons p106363 .nil))))) (by decide +kernel)
private theorem p492719 : Nat.Prime 492719 :=
  certified_prime (a:=13) (f:=[(2, 1), (67, 1), (3677, 1)]) (.cons p2 (.cons p67 (.cons p3677 .nil))) (by decide +kernel)
private theorem p11825257 : Nat.Prime 11825257 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (492719, 1)]) (.cons p2 (.cons p3 (.cons p492719 .nil))) (by decide +kernel)
private theorem p9152748919 : Nat.Prime 9152748919 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (43, 1), (11825257, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p11825257 .nil)))) (by decide +kernel)
private theorem row23916 : Covered 23916 23917 :=
  one (certified_pair (j:=23916) (d:=21) p9152748877 p9152748919 (by decide +kernel))
private theorem p228837853 : Nat.Prime 228837853 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (443, 1), (4783, 1)]) (.cons p2 (.cons p3 (.cons p443 (.cons p4783 .nil)))) (by decide +kernel)
private theorem p9153514121 : Nat.Prime 9153514121 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 3), (5, 1), (228837853, 1)]) (.cons p2 (.cons p5 (.cons p228837853 .nil))) (by decide +kernel)
private theorem p10223 : Nat.Prime 10223 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (269, 1)]) (.cons p2 (.cons p19 (.cons p269 .nil))) (by decide +kernel)
private theorem p2412629 : Nat.Prime 2412629 :=
  certified_prime (a:=2) (f:=[(2, 2), (59, 1), (10223, 1)]) (.cons p2 (.cons p59 (.cons p10223 .nil))) (by decide +kernel)
private theorem p9153514427 : Nat.Prime 9153514427 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (271, 1), (2412629, 1)]) (.cons p2 (.cons p7 (.cons p271 (.cons p2412629 .nil)))) (by decide +kernel)
private theorem row23917 : Covered 23917 23918 :=
  one (certified_pair (j:=23917) (d:=153) p9153514121 p9153514427 (by decide +kernel))
private theorem p95989 : Nat.Prime 95989 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (19, 1), (421, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p421 .nil)))) (by decide +kernel)
private theorem p176043827 : Nat.Prime 176043827 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (131, 1), (95989, 1)]) (.cons p2 (.cons p7 (.cons p131 (.cons p95989 .nil)))) (by decide +kernel)
private theorem p4577139503 : Nat.Prime 4577139503 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (13, 1), (176043827, 1)]) (.cons p2 (.cons p13 (.cons p176043827 .nil))) (by decide +kernel)
private theorem p9154279007 : Nat.Prime 9154279007 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (4577139503, 1)]) (.cons p2 (.cons p4577139503 .nil)) (by decide +kernel)
private theorem p4099 : Nat.Prime 4099 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (683, 1)]) (.cons p2 (.cons p3 (.cons p683 .nil))) (by decide +kernel)
private theorem p176043853 : Nat.Prime 176043853 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (1193, 1), (4099, 1)]) (.cons p2 (.cons p3 (.cons p1193 (.cons p4099 .nil)))) (by decide +kernel)
private theorem p9154280357 : Nat.Prime 9154280357 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 2), (13, 1), (176043853, 1)]) (.cons p2 (.cons p13 (.cons p176043853 .nil))) (by decide +kernel)
private theorem row23918 : Covered 23918 23919 :=
  one (certified_pair (j:=23918) (d:=675) p9154279007 p9154280357 (by decide +kernel))
private theorem p291191 : Nat.Prime 291191 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 1), (37, 1), (787, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p787 .nil)))) (by decide +kernel)
private theorem p9155045041 : Nat.Prime 9155045041 :=
  certified_prime_with_fuel (fuel:=34) (a:=22) (f:=[(2, 4), (3, 1), (5, 1), (131, 1), (291191, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p131 (.cons p291191 .nil))))) (by decide +kernel)
private theorem p44089 : Nat.Prime 44089 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (11, 1), (167, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p167 .nil)))) (by decide +kernel)
private theorem p176357 : Nat.Prime 176357 :=
  certified_prime (a:=2) (f:=[(2, 2), (44089, 1)]) (.cons p2 (.cons p44089 .nil)) (by decide +kernel)
private theorem p14813989 : Nat.Prime 14813989 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (176357, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p176357 .nil)))) (by decide +kernel)
private theorem p9155045203 : Nat.Prime 9155045203 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (103, 1), (14813989, 1)]) (.cons p2 (.cons p3 (.cons p103 (.cons p14813989 .nil)))) (by decide +kernel)
private theorem row23919 : Covered 23919 23920 :=
  one (certified_pair (j:=23919) (d:=81) p9155045041 p9155045203 (by decide +kernel))
private theorem p419491 : Nat.Prime 419491 :=
  certified_prime (a:=19) (f:=[(2, 1), (3, 2), (5, 1), (59, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p59 (.cons p79 .nil))))) (by decide +kernel)
private theorem p9155810567 : Nat.Prime 9155810567 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (7, 1), (1559, 1), (419491, 1)]) (.cons p2 (.cons p7 (.cons p1559 (.cons p419491 .nil)))) (by decide +kernel)
private theorem p16607 : Nat.Prime 16607 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 2), (23, 1)]) (.cons p2 (.cons p19 (.cons p23 .nil))) (by decide +kernel)
private theorem p232499 : Nat.Prime 232499 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (16607, 1)]) (.cons p2 (.cons p7 (.cons p16607 .nil))) (by decide +kernel)
private theorem p9155810621 : Nat.Prime 9155810621 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (179, 1), (232499, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p179 (.cons p232499 .nil))))) (by decide +kernel)
private theorem row23920 : Covered 23920 23921 :=
  one (certified_pair (j:=23920) (d:=27) p9155810567 p9155810621 (by decide +kernel))
private theorem p15809 : Nat.Prime 15809 :=
  certified_prime (a:=3) (f:=[(2, 6), (13, 1), (19, 1)]) (.cons p2 (.cons p13 (.cons p19 .nil))) (by decide +kernel)
private theorem p3161801 : Nat.Prime 3161801 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (15809, 1)]) (.cons p2 (.cons p5 (.cons p15809 .nil))) (by decide +kernel)
private theorem p4578287849 : Nat.Prime 4578287849 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (181, 1), (3161801, 1)]) (.cons p2 (.cons p181 (.cons p3161801 .nil))) (by decide +kernel)
private theorem p9156575699 : Nat.Prime 9156575699 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (4578287849, 1)]) (.cons p2 (.cons p4578287849 .nil)) (by decide +kernel)
private theorem p572286031 : Nat.Prime 572286031 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (5, 1), (37, 1), (541, 1), (953, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 (.cons p541 (.cons p953 .nil)))))) (by decide +kernel)
private theorem p9156576497 : Nat.Prime 9156576497 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (572286031, 1)]) (.cons p2 (.cons p572286031 .nil)) (by decide +kernel)
private theorem row23921 : Covered 23921 23922 :=
  one (certified_pair (j:=23921) (d:=399) p9156575699 p9156576497 (by decide +kernel))
private theorem p2411 : Nat.Prime 2411 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (241, 1)]) (.cons p2 (.cons p5 (.cons p241 .nil))) (by decide +kernel)
private theorem p607573 : Nat.Prime 607573 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (7, 1), (2411, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p2411 .nil)))) (by decide +kernel)
private theorem p9721169 : Nat.Prime 9721169 :=
  certified_prime (a:=3) (f:=[(2, 4), (607573, 1)]) (.cons p2 (.cons p607573 .nil)) (by decide +kernel)
private theorem p9157341199 : Nat.Prime 9157341199 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (3, 1), (157, 1), (9721169, 1)]) (.cons p2 (.cons p3 (.cons p157 (.cons p9721169 .nil)))) (by decide +kernel)
private theorem p9157342069 : Nat.Prime 9157342069 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 2), (3, 2), (7, 2), (19, 1), (433, 1), (631, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p433 (.cons p631 .nil)))))) (by decide +kernel)
private theorem row23922 : Covered 23922 23923 :=
  one (certified_pair (j:=23922) (d:=435) p9157341199 p9157342069 (by decide +kernel))
private theorem p6163 : Nat.Prime 6163 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p79 .nil)))) (by decide +kernel)
private theorem p742991 : Nat.Prime 742991 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (191, 1), (389, 1)]) (.cons p2 (.cons p5 (.cons p191 (.cons p389 .nil)))) (by decide +kernel)
private theorem p9158107067 : Nat.Prime 9158107067 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (6163, 1), (742991, 1)]) (.cons p2 (.cons p6163 (.cons p742991 .nil))) (by decide +kernel)
private theorem p47129 : Nat.Prime 47129 :=
  certified_prime (a:=3) (f:=[(2, 3), (43, 1), (137, 1)]) (.cons p2 (.cons p43 (.cons p137 .nil))) (by decide +kernel)
private theorem p163537631 : Nat.Prime 163537631 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (347, 1), (47129, 1)]) (.cons p2 (.cons p5 (.cons p347 (.cons p47129 .nil)))) (by decide +kernel)
private theorem p9158107337 : Nat.Prime 9158107337 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (7, 1), (163537631, 1)]) (.cons p2 (.cons p7 (.cons p163537631 .nil))) (by decide +kernel)
private theorem row23923 : Covered 23923 23924 :=
  one (certified_pair (j:=23923) (d:=135) p9158107067 p9158107337 (by decide +kernel))
private theorem p12251 : Nat.Prime 12251 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 3), (7, 2)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p367531 : Nat.Prime 367531 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (5, 1), (12251, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p12251 .nil)))) (by decide +kernel)
private theorem p4579436261 : Nat.Prime 4579436261 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (89, 1), (367531, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p89 (.cons p367531 .nil))))) (by decide +kernel)
private theorem p9158872523 : Nat.Prime 9158872523 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (4579436261, 1)]) (.cons p2 (.cons p4579436261 .nil)) (by decide +kernel)
private theorem p6823 : Nat.Prime 6823 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (379, 1)]) (.cons p2 (.cons p3 (.cons p379 .nil))) (by decide +kernel)
private theorem p40939 : Nat.Prime 40939 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (6823, 1)]) (.cons p2 (.cons p3 (.cons p6823 .nil))) (by decide +kernel)
private theorem p9158873081 : Nat.Prime 9158873081 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 3), (5, 1), (7, 1), (17, 1), (47, 1), (40939, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 (.cons p47 (.cons p40939 .nil)))))) (by decide +kernel)
private theorem row23924 : Covered 23924 23925 :=
  one (certified_pair (j:=23924) (d:=279) p9158872523 p9158873081 (by decide +kernel))
private theorem p152660633 : Nat.Prime 152660633 :=
  certified_prime (a:=3) (f:=[(2, 3), (89, 1), (149, 1), (1439, 1)]) (.cons p2 (.cons p89 (.cons p149 (.cons p1439 .nil)))) (by decide +kernel)
private theorem p305321267 : Nat.Prime 305321267 :=
  certified_prime (a:=2) (f:=[(2, 1), (152660633, 1)]) (.cons p2 (.cons p152660633 .nil)) (by decide +kernel)
private theorem p9159638011 : Nat.Prime 9159638011 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (305321267, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p305321267 .nil)))) (by decide +kernel)
private theorem p3501391 : Nat.Prime 3501391 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (127, 1), (919, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p127 (.cons p919 .nil))))) (by decide +kernel)
private theorem p9159638857 : Nat.Prime 9159638857 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (3, 1), (109, 1), (3501391, 1)]) (.cons p2 (.cons p3 (.cons p109 (.cons p3501391 .nil)))) (by decide +kernel)
private theorem row23925 : Covered 23925 23926 :=
  one (certified_pair (j:=23925) (d:=423) p9159638011 p9159638857 (by decide +kernel))
private theorem p3061 : Nat.Prime 3061 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (5, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p1496309 : Nat.Prime 1496309 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (31, 1), (1097, 1)]) (.cons p2 (.cons p11 (.cons p31 (.cons p1097 .nil)))) (by decide +kernel)
private theorem p9160403699 : Nat.Prime 9160403699 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3061, 1), (1496309, 1)]) (.cons p2 (.cons p3061 (.cons p1496309 .nil))) (by decide +kernel)
private theorem p132529 : Nat.Prime 132529 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 1), (11, 1), (251, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p251 .nil)))) (by decide +kernel)
private theorem p572525281 : Nat.Prime 572525281 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 3), (5, 1), (132529, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p132529 .nil)))) (by decide +kernel)
private theorem p9160404497 : Nat.Prime 9160404497 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (572525281, 1)]) (.cons p2 (.cons p572525281 .nil)) (by decide +kernel)
private theorem row23926 : Covered 23926 23927 :=
  one (certified_pair (j:=23926) (d:=399) p9160403699 p9160404497 (by decide +kernel))
private theorem p821 : Nat.Prime 821 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (41, 1)]) (.cons p2 (.cons p5 (.cons p41 .nil))) (by decide +kernel)
private theorem p17167 : Nat.Prime 17167 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (2861, 1)]) (.cons p2 (.cons p3 (.cons p2861 .nil))) (by decide +kernel)
private theorem p9161169551 : Nat.Prime 9161169551 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 2), (13, 1), (821, 1), (17167, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p821 (.cons p17167 .nil))))) (by decide +kernel)
private theorem p59971 : Nat.Prime 59971 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (1999, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1999 .nil)))) (by decide +kernel)
private theorem p120541711 : Nat.Prime 120541711 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (67, 1), (59971, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p67 (.cons p59971 .nil))))) (by decide +kernel)
private theorem p9161170037 : Nat.Prime 9161170037 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (19, 1), (120541711, 1)]) (.cons p2 (.cons p19 (.cons p120541711 .nil))) (by decide +kernel)
private theorem row23927 : Covered 23927 23928 :=
  one (certified_pair (j:=23927) (d:=243) p9161169551 p9161170037 (by decide +kernel))
private theorem p3191 : Nat.Prime 3191 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (11, 1), (29, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p29 .nil)))) (by decide +kernel)
private theorem p9161935381 : Nat.Prime 9161935381 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 2), (3, 3), (5, 1), (13, 1), (409, 1), (3191, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p409 (.cons p3191 .nil)))))) (by decide +kernel)
private theorem p67289 : Nat.Prime 67289 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (647, 1)]) (.cons p2 (.cons p13 (.cons p647 .nil))) (by decide +kernel)
private theorem p9161935663 : Nat.Prime 9161935663 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (3, 1), (11, 1), (2063, 1), (67289, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p2063 (.cons p67289 .nil))))) (by decide +kernel)
private theorem row23928 : Covered 23928 23929 :=
  one (certified_pair (j:=23928) (d:=141) p9161935381 p9161935663 (by decide +kernel))
private theorem p11961751 : Nat.Prime 11961751 :=
  certified_prime (a:=23) (f:=[(2, 1), (3, 1), (5, 3), (41, 1), (389, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 (.cons p389 .nil))))) (by decide +kernel)
private theorem p9162701267 : Nat.Prime 9162701267 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (383, 1), (11961751, 1)]) (.cons p2 (.cons p383 (.cons p11961751 .nil))) (by decide +kernel)
private theorem p1947853 : Nat.Prime 1947853 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (61, 1), (887, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p887 .nil)))) (by decide +kernel)
private theorem p11687119 : Nat.Prime 11687119 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1947853, 1)]) (.cons p2 (.cons p3 (.cons p1947853 .nil))) (by decide +kernel)
private theorem p9162701297 : Nat.Prime 9162701297 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (7, 2), (11687119, 1)]) (.cons p2 (.cons p7 (.cons p11687119 .nil))) (by decide +kernel)
private theorem row23929 : Covered 23929 23930 :=
  one (certified_pair (j:=23929) (d:=15) p9162701267 p9162701297 (by decide +kernel))
private theorem p134401 : Nat.Prime 134401 :=
  certified_prime (a:=19) (f:=[(2, 8), (3, 1), (5, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p1344011 : Nat.Prime 1344011 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (134401, 1)]) (.cons p2 (.cons p5 (.cons p134401 .nil))) (by decide +kernel)
private theorem p9163466999 : Nat.Prime 9163466999 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (7, 1), (487, 1), (1344011, 1)]) (.cons p2 (.cons p7 (.cons p487 (.cons p1344011 .nil)))) (by decide +kernel)
private theorem p26032577 : Nat.Prime 26032577 :=
  certified_prime (a:=3) (f:=[(2, 6), (17, 1), (71, 1), (337, 1)]) (.cons p2 (.cons p17 (.cons p71 (.cons p337 .nil)))) (by decide +kernel)
private theorem p208260617 : Nat.Prime 208260617 :=
  certified_prime (a:=3) (f:=[(2, 3), (26032577, 1)]) (.cons p2 (.cons p26032577 .nil)) (by decide +kernel)
private theorem p9163467149 : Nat.Prime 9163467149 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (11, 1), (208260617, 1)]) (.cons p2 (.cons p11 (.cons p208260617 .nil))) (by decide +kernel)
private theorem row23930 : Covered 23930 23931 :=
  one (certified_pair (j:=23930) (d:=75) p9163466999 p9163467149 (by decide +kernel))
private theorem p4603 : Nat.Prime 4603 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p59 .nil)))) (by decide +kernel)
private theorem p9164232379 : Nat.Prime 9164232379 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (3, 3), (7, 1), (23, 1), (229, 1), (4603, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 (.cons p229 (.cons p4603 .nil)))))) (by decide +kernel)
private theorem p1091 : Nat.Prime 1091 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (109, 1)]) (.cons p2 (.cons p5 (.cons p109 .nil))) (by decide +kernel)
private theorem p45823 : Nat.Prime 45823 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (1091, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1091 .nil)))) (by decide +kernel)
private theorem p9164233417 : Nat.Prime 9164233417 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 3), (3, 1), (13, 1), (641, 1), (45823, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p641 (.cons p45823 .nil))))) (by decide +kernel)
private theorem row23931 : Covered 23931 23932 :=
  one (certified_pair (j:=23931) (d:=519) p9164232379 p9164233417 (by decide +kernel))
private theorem p28409 : Nat.Prime 28409 :=
  certified_prime (a:=3) (f:=[(2, 3), (53, 1), (67, 1)]) (.cons p2 (.cons p53 (.cons p67 .nil))) (by decide +kernel)
private theorem p340909 : Nat.Prime 340909 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (28409, 1)]) (.cons p2 (.cons p3 (.cons p28409 .nil))) (by decide +kernel)
private theorem p9164997557 : Nat.Prime 9164997557 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (11, 1), (13, 1), (47, 1), (340909, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p47 (.cons p340909 .nil))))) (by decide +kernel)
private theorem p9164999951 : Nat.Prime 9164999951 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 2), (313, 2), (1871, 1)]) (.cons p2 (.cons p5 (.cons p313 (.cons p1871 .nil)))) (by decide +kernel)
private theorem row23932 : Covered 23932 23933 :=
  one (certified_pair (j:=23932) (d:=1197) p9164997557 p9164999951 (by decide +kernel))
private theorem p26713 : Nat.Prime 26713 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 2), (7, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p53 .nil)))) (by decide +kernel)
private theorem p9165764561 : Nat.Prime 9165764561 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (5, 1), (4289, 1), (26713, 1)]) (.cons p2 (.cons p5 (.cons p4289 (.cons p26713 .nil)))) (by decide +kernel)
private theorem p68483 : Nat.Prime 68483 :=
  certified_prime (a:=2) (f:=[(2, 1), (97, 1), (353, 1)]) (.cons p2 (.cons p97 (.cons p353 .nil))) (by decide +kernel)
private theorem p4582882361 : Nat.Prime 4582882361 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (7, 1), (239, 1), (68483, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p239 (.cons p68483 .nil))))) (by decide +kernel)
private theorem p9165764723 : Nat.Prime 9165764723 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (4582882361, 1)]) (.cons p2 (.cons p4582882361 .nil)) (by decide +kernel)
private theorem row23933 : Covered 23933 23934 :=
  one (certified_pair (j:=23933) (d:=81) p9165764561 p9165764723 (by decide +kernel))
private theorem p5081 : Nat.Prime 5081 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (127, 1)]) (.cons p2 (.cons p5 (.cons p127 .nil))) (by decide +kernel)
private theorem p7517 : Nat.Prime 7517 :=
  certified_prime (a:=2) (f:=[(2, 2), (1879, 1)]) (.cons p2 (.cons p1879 .nil)) (by decide +kernel)
private theorem p9166530481 : Nat.Prime 9166530481 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 4), (3, 1), (5, 1), (5081, 1), (7517, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p5081 (.cons p7517 .nil))))) (by decide +kernel)
private theorem p4976401 : Nat.Prime 4976401 :=
  certified_prime (a:=14) (f:=[(2, 4), (3, 1), (5, 2), (11, 1), (13, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p13 (.cons p29 .nil)))))) (by decide +kernel)
private theorem p9166530643 : Nat.Prime 9166530643 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (307, 1), (4976401, 1)]) (.cons p2 (.cons p3 (.cons p307 (.cons p4976401 .nil)))) (by decide +kernel)
private theorem row23934 : Covered 23934 23935 :=
  one (certified_pair (j:=23934) (d:=81) p9166530481 p9166530643 (by decide +kernel))
private theorem p51501661 : Nat.Prime 51501661 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (47, 1), (2609, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p47 (.cons p2609 .nil)))))) (by decide +kernel)
private theorem p9167295659 : Nat.Prime 9167295659 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (89, 1), (51501661, 1)]) (.cons p2 (.cons p89 (.cons p51501661 .nil))) (by decide +kernel)
private theorem p19237 : Nat.Prime 19237 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (229, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p229 .nil)))) (by decide +kernel)
private theorem p461689 : Nat.Prime 461689 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (19237, 1)]) (.cons p2 (.cons p3 (.cons p19237 .nil))) (by decide +kernel)
private theorem p15697427 : Nat.Prime 15697427 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (461689, 1)]) (.cons p2 (.cons p17 (.cons p461689 .nil))) (by decide +kernel)
private theorem p9167297369 : Nat.Prime 9167297369 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (73, 1), (15697427, 1)]) (.cons p2 (.cons p73 (.cons p15697427 .nil))) (by decide +kernel)
private theorem row23935 : Covered 23935 23936 :=
  one (certified_pair (j:=23935) (d:=855) p9167295659 p9167297369 (by decide +kernel))
private theorem p2851 : Nat.Prime 2851 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 2), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p136849 : Nat.Prime 136849 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (2851, 1)]) (.cons p2 (.cons p3 (.cons p2851 .nil))) (by decide +kernel)
private theorem p9168061907 : Nat.Prime 9168061907 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (19, 1), (41, 1), (43, 1), (136849, 1)]) (.cons p2 (.cons p19 (.cons p41 (.cons p43 (.cons p136849 .nil))))) (by decide +kernel)
private theorem p12841 : Nat.Prime 12841 :=
  certified_prime (a:=21) (f:=[(2, 3), (3, 1), (5, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p107 .nil)))) (by decide +kernel)
private theorem p44623 : Nat.Prime 44623 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (37, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p67 .nil)))) (by decide +kernel)
private theorem p9168063089 : Nat.Prime 9168063089 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (12841, 1), (44623, 1)]) (.cons p2 (.cons p12841 (.cons p44623 .nil))) (by decide +kernel)
private theorem row23936 : Covered 23936 23937 :=
  one (certified_pair (j:=23936) (d:=591) p9168061907 p9168063089 (by decide +kernel))
private theorem p9168828481 : Nat.Prime 9168828481 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 6), (3, 3), (5, 1), (7, 1), (19, 1), (79, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p19 (.cons p79 (.cons p101 .nil))))))) (by decide +kernel)
private theorem p2476723 : Nat.Prime 2476723 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (61, 1), (67, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p67 (.cons p101 .nil))))) (by decide +kernel)
private theorem p9168828547 : Nat.Prime 9168828547 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (617, 1), (2476723, 1)]) (.cons p2 (.cons p3 (.cons p617 (.cons p2476723 .nil)))) (by decide +kernel)
private theorem row23937 : Covered 23937 23938 :=
  one (certified_pair (j:=23937) (d:=33) p9168828481 p9168828547 (by decide +kernel))
private theorem p2087 : Nat.Prime 2087 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (149, 1)]) (.cons p2 (.cons p7 (.cons p149 .nil))) (by decide +kernel)
private theorem p8919839 : Nat.Prime 8919839 :=
  certified_prime (a:=11) (f:=[(2, 1), (2087, 1), (2137, 1)]) (.cons p2 (.cons p2087 (.cons p2137 .nil))) (by decide +kernel)
private theorem p9169594493 : Nat.Prime 9169594493 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (257, 1), (8919839, 1)]) (.cons p2 (.cons p257 (.cons p8919839 .nil))) (by decide +kernel)
private theorem p577067 : Nat.Prime 577067 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (47, 1), (877, 1)]) (.cons p2 (.cons p7 (.cons p47 (.cons p877 .nil)))) (by decide +kernel)
private theorem p9169594631 : Nat.Prime 9169594631 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (227, 1), (577067, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p227 (.cons p577067 .nil))))) (by decide +kernel)
private theorem row23938 : Covered 23938 23939 :=
  one (certified_pair (j:=23938) (d:=69) p9169594493 p9169594631 (by decide +kernel))
private theorem p4019 : Nat.Prime 4019 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (41, 1)]) (.cons p2 (.cons p7 (.cons p41 .nil))) (by decide +kernel)
private theorem p96457 : Nat.Prime 96457 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (4019, 1)]) (.cons p2 (.cons p3 (.cons p4019 .nil))) (by decide +kernel)
private theorem p4585179953 : Nat.Prime 4585179953 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (2971, 1), (96457, 1)]) (.cons p2 (.cons p2971 (.cons p96457 .nil))) (by decide +kernel)
private theorem p9170359907 : Nat.Prime 9170359907 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (4585179953, 1)]) (.cons p2 (.cons p4585179953 .nil)) (by decide +kernel)
private theorem p9170361377 : Nat.Prime 9170361377 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (11, 1), (97, 1), (419, 1), (641, 1)]) (.cons p2 (.cons p11 (.cons p97 (.cons p419 (.cons p641 .nil))))) (by decide +kernel)
private theorem row23939 : Covered 23939 23940 :=
  one (certified_pair (j:=23939) (d:=735) p9170359907 p9170361377 (by decide +kernel))
private theorem p9171126649 : Nat.Prime 9171126649 :=
  certified_prime_with_fuel (fuel:=34) (a:=14) (f:=[(2, 3), (3, 2), (107, 1), (181, 1), (6577, 1)]) (.cons p2 (.cons p3 (.cons p107 (.cons p181 (.cons p6577 .nil))))) (by decide +kernel)
private theorem p66457441 : Nat.Prime 66457441 :=
  certified_prime (a:=13) (f:=[(2, 5), (3, 2), (5, 1), (7, 1), (19, 1), (347, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p19 (.cons p347 .nil)))))) (by decide +kernel)
private theorem p9171126859 : Nat.Prime 9171126859 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (23, 1), (66457441, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p66457441 .nil)))) (by decide +kernel)
private theorem row23940 : Covered 23940 23941 :=
  one (certified_pair (j:=23940) (d:=105) p9171126649 p9171126859 (by decide +kernel))
private theorem p3187 : Nat.Prime 3187 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (59, 1)]) (.cons p2 (.cons p3 (.cons p59 .nil))) (by decide +kernel)
private theorem p65407 : Nat.Prime 65407 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (991, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p991 .nil)))) (by decide +kernel)
private theorem p4585946399 : Nat.Prime 4585946399 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (11, 1), (3187, 1), (65407, 1)]) (.cons p2 (.cons p11 (.cons p3187 (.cons p65407 .nil)))) (by decide +kernel)
private theorem p9171892799 : Nat.Prime 9171892799 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (4585946399, 1)]) (.cons p2 (.cons p4585946399 .nil)) (by decide +kernel)
private theorem p9171892997 : Nat.Prime 9171892997 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 2), (7, 1), (31, 1), (3203, 1), (3299, 1)]) (.cons p2 (.cons p7 (.cons p31 (.cons p3203 (.cons p3299 .nil))))) (by decide +kernel)
private theorem row23941 : Covered 23941 23942 :=
  one (certified_pair (j:=23941) (d:=99) p9171892799 p9171892997 (by decide +kernel))
private theorem p55243 : Nat.Prime 55243 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 4), (11, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p31 .nil)))) (by decide +kernel)
private theorem p9172658207 : Nat.Prime 9172658207 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (61, 1), (1361, 1), (55243, 1)]) (.cons p2 (.cons p61 (.cons p1361 (.cons p55243 .nil)))) (by decide +kernel)
private theorem p6311 : Nat.Prime 6311 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (631, 1)]) (.cons p2 (.cons p5 (.cons p631 .nil))) (by decide +kernel)
private theorem p114658249 : Nat.Prime 114658249 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (757, 1), (6311, 1)]) (.cons p2 (.cons p3 (.cons p757 (.cons p6311 .nil)))) (by decide +kernel)
private theorem p458632997 : Nat.Prime 458632997 :=
  certified_prime (a:=2) (f:=[(2, 2), (114658249, 1)]) (.cons p2 (.cons p114658249 .nil)) (by decide +kernel)
private theorem p9172659941 : Nat.Prime 9172659941 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 2), (5, 1), (458632997, 1)]) (.cons p2 (.cons p5 (.cons p458632997 .nil))) (by decide +kernel)
private theorem row23942 : Covered 23942 23943 :=
  one (certified_pair (j:=23942) (d:=867) p9172658207 p9172659941 (by decide +kernel))
private theorem p12011 : Nat.Prime 12011 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (1201, 1)]) (.cons p2 (.cons p5 (.cons p1201 .nil))) (by decide +kernel)
private theorem p9173425273 : Nat.Prime 9173425273 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 3), (3, 1), (11, 2), (263, 1), (12011, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p263 (.cons p12011 .nil))))) (by decide +kernel)
private theorem p6367 : Nat.Prime 6367 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1061, 1)]) (.cons p2 (.cons p3 (.cons p1061 .nil))) (by decide +kernel)
private theorem p25469 : Nat.Prime 25469 :=
  certified_prime (a:=2) (f:=[(2, 2), (6367, 1)]) (.cons p2 (.cons p6367 .nil)) (by decide +kernel)
private theorem p10544167 : Nat.Prime 10544167 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (23, 1), (25469, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p25469 .nil)))) (by decide +kernel)
private theorem p9173425291 : Nat.Prime 9173425291 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 1), (3, 1), (5, 1), (29, 1), (10544167, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p10544167 .nil))))) (by decide +kernel)
private theorem row23943 : Covered 23943 23944 :=
  one (certified_pair (j:=23943) (d:=9) p9173425273 p9173425291 (by decide +kernel))
private theorem p3329 : Nat.Prime 3329 :=
  certified_prime (a:=3) (f:=[(2, 8), (13, 1)]) (.cons p2 (.cons p13 .nil)) (by decide +kernel)
private theorem p286693481 : Nat.Prime 286693481 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (2153, 1), (3329, 1)]) (.cons p2 (.cons p5 (.cons p2153 (.cons p3329 .nil)))) (by decide +kernel)
private theorem p9174191393 : Nat.Prime 9174191393 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (286693481, 1)]) (.cons p2 (.cons p286693481 .nil)) (by decide +kernel)
private theorem p30223 : Nat.Prime 30223 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (23, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p73 .nil)))) (by decide +kernel)
private theorem p9174191651 : Nat.Prime 9174191651 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 2), (13, 1), (467, 1), (30223, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p467 (.cons p30223 .nil))))) (by decide +kernel)
private theorem row23944 : Covered 23944 23945 :=
  one (certified_pair (j:=23944) (d:=129) p9174191393 p9174191651 (by decide +kernel))
private theorem p8761 : Nat.Prime 8761 :=
  certified_prime (a:=23) (f:=[(2, 3), (3, 1), (5, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p73 .nil)))) (by decide +kernel)
private theorem p9174957251 : Nat.Prime 9174957251 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 3), (59, 1), (71, 1), (8761, 1)]) (.cons p2 (.cons p5 (.cons p59 (.cons p71 (.cons p8761 .nil))))) (by decide +kernel)
private theorem p82013 : Nat.Prime 82013 :=
  certified_prime (a:=11) (f:=[(2, 2), (7, 1), (29, 1), (101, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p101 .nil)))) (by decide +kernel)
private theorem p9174958337 : Nat.Prime 9174958337 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 8), (19, 1), (23, 1), (82013, 1)]) (.cons p2 (.cons p19 (.cons p23 (.cons p82013 .nil)))) (by decide +kernel)
private theorem row23945 : Covered 23945 23946 :=
  one (certified_pair (j:=23945) (d:=543) p9174957251 p9174958337 (by decide +kernel))
private theorem p2281 : Nat.Prime 2281 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p89958079 : Nat.Prime 89958079 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (313, 1), (2281, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p313 (.cons p2281 .nil))))) (by decide +kernel)
private theorem p9175724059 : Nat.Prime 9175724059 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 1), (3, 1), (17, 1), (89958079, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p89958079 .nil)))) (by decide +kernel)
private theorem p1431917 : Nat.Prime 1431917 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (83, 1), (227, 1)]) (.cons p2 (.cons p19 (.cons p83 (.cons p227 .nil)))) (by decide +kernel)
private theorem p9175724137 : Nat.Prime 9175724137 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 3), (3, 2), (89, 1), (1431917, 1)]) (.cons p2 (.cons p3 (.cons p89 (.cons p1431917 .nil)))) (by decide +kernel)
private theorem row23946 : Covered 23946 23947 :=
  one (certified_pair (j:=23946) (d:=39) p9175724059 p9175724137 (by decide +kernel))
private theorem p7433 : Nat.Prime 7433 :=
  certified_prime (a:=3) (f:=[(2, 3), (929, 1)]) (.cons p2 (.cons p929 .nil)) (by decide +kernel)
private theorem p1783921 : Nat.Prime 1783921 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 1), (7433, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7433 .nil)))) (by decide +kernel)
private theorem p4588244813 : Nat.Prime 4588244813 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (643, 1), (1783921, 1)]) (.cons p2 (.cons p643 (.cons p1783921 .nil))) (by decide +kernel)
private theorem p9176489627 : Nat.Prime 9176489627 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (4588244813, 1)]) (.cons p2 (.cons p4588244813 .nil)) (by decide +kernel)
private theorem p9176491241 : Nat.Prime 9176491241 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 3), (5, 1), (7, 1), (23, 1), (827, 1), (1723, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p23 (.cons p827 (.cons p1723 .nil)))))) (by decide +kernel)
private theorem row23947 : Covered 23947 23948 :=
  one (certified_pair (j:=23947) (d:=807) p9176489627 p9176491241 (by decide +kernel))
private theorem p32983 : Nat.Prime 32983 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (23, 1), (239, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p239 .nil)))) (by decide +kernel)
private theorem p139121 : Nat.Prime 139121 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (37, 1), (47, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p47 .nil)))) (by decide +kernel)
private theorem p9177255887 : Nat.Prime 9177255887 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (32983, 1), (139121, 1)]) (.cons p2 (.cons p32983 (.cons p139121 .nil))) (by decide +kernel)
private theorem p10977581 : Nat.Prime 10977581 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (17, 1), (83, 1), (389, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p83 (.cons p389 .nil))))) (by decide +kernel)
private theorem p9177257717 : Nat.Prime 9177257717 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (11, 1), (19, 1), (10977581, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p10977581 .nil)))) (by decide +kernel)
private theorem row23948 : Covered 23948 23949 :=
  one (certified_pair (j:=23948) (d:=915) p9177255887 p9177257717 (by decide +kernel))
private theorem p88069 : Nat.Prime 88069 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (41, 1), (179, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p179 .nil)))) (by decide +kernel)
private theorem p9178022767 : Nat.Prime 9178022767 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (1579, 1), (88069, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p1579 (.cons p88069 .nil))))) (by decide +kernel)
private theorem p254945101 : Nat.Prime 254945101 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 2), (97, 1), (8761, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p97 (.cons p8761 .nil))))) (by decide +kernel)
private theorem p9178023637 : Nat.Prime 9178023637 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 2), (254945101, 1)]) (.cons p2 (.cons p3 (.cons p254945101 .nil))) (by decide +kernel)
private theorem row23949 : Covered 23949 23950 :=
  one (certified_pair (j:=23949) (d:=435) p9178022767 p9178023637 (by decide +kernel))
private theorem p118589 : Nat.Prime 118589 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 1), (1289, 1)]) (.cons p2 (.cons p23 (.cons p1289 .nil))) (by decide +kernel)
private theorem p91787887 : Nat.Prime 91787887 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (43, 1), (118589, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p118589 .nil)))) (by decide +kernel)
private theorem p9178788701 : Nat.Prime 9178788701 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 2), (91787887, 1)]) (.cons p2 (.cons p5 (.cons p91787887 .nil))) (by decide +kernel)
private theorem p8447 : Nat.Prime 8447 :=
  certified_prime (a:=5) (f:=[(2, 1), (41, 1), (103, 1)]) (.cons p2 (.cons p41 (.cons p103 .nil))) (by decide +kernel)
private theorem p118259 : Nat.Prime 118259 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (8447, 1)]) (.cons p2 (.cons p7 (.cons p8447 .nil))) (by decide +kernel)
private theorem p417217753 : Nat.Prime 417217753 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (7, 2), (118259, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p118259 .nil)))) (by decide +kernel)
private theorem p9178790567 : Nat.Prime 9178790567 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (11, 1), (417217753, 1)]) (.cons p2 (.cons p11 (.cons p417217753 .nil))) (by decide +kernel)
private theorem row23950 : Covered 23950 23951 :=
  one (certified_pair (j:=23950) (d:=933) p9178788701 p9178790567 (by decide +kernel))
private theorem p47093 : Nat.Prime 47093 :=
  certified_prime (a:=2) (f:=[(2, 2), (61, 1), (193, 1)]) (.cons p2 (.cons p61 (.cons p193 .nil))) (by decide +kernel)
private theorem p48731 : Nat.Prime 48731 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (11, 1), (443, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p443 .nil)))) (by decide +kernel)
private theorem p9179555933 : Nat.Prime 9179555933 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (47093, 1), (48731, 1)]) (.cons p2 (.cons p47093 (.cons p48731 .nil))) (by decide +kernel)
private theorem p4519 : Nat.Prime 4519 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (251, 1)]) (.cons p2 (.cons p3 (.cons p251 .nil))) (by decide +kernel)
private theorem p2955427 : Nat.Prime 2955427 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (109, 1), (4519, 1)]) (.cons p2 (.cons p3 (.cons p109 (.cons p4519 .nil)))) (by decide +kernel)
private theorem p9179556263 : Nat.Prime 9179556263 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (1553, 1), (2955427, 1)]) (.cons p2 (.cons p1553 (.cons p2955427 .nil))) (by decide +kernel)
private theorem row23951 : Covered 23951 23952 :=
  one (certified_pair (j:=23951) (d:=165) p9179555933 p9179556263 (by decide +kernel))
private theorem p2333 : Nat.Prime 2333 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (53, 1)]) (.cons p2 (.cons p11 (.cons p53 .nil))) (by decide +kernel)
private theorem p59621 : Nat.Prime 59621 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (11, 1), (271, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p271 .nil)))) (by decide +kernel)
private theorem p9180322339 : Nat.Prime 9180322339 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (2333, 1), (59621, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p2333 (.cons p59621 .nil))))) (by decide +kernel)
private theorem p475763 : Nat.Prime 475763 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (17, 1), (1999, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p1999 .nil)))) (by decide +kernel)
private theorem p9180322849 : Nat.Prime 9180322849 :=
  certified_prime_with_fuel (fuel:=34) (a:=14) (f:=[(2, 5), (3, 2), (67, 1), (475763, 1)]) (.cons p2 (.cons p3 (.cons p67 (.cons p475763 .nil)))) (by decide +kernel)
private theorem row23952 : Covered 23952 23953 :=
  one (certified_pair (j:=23952) (d:=255) p9180322339 p9180322849 (by decide +kernel))
private theorem p89213 : Nat.Prime 89213 :=
  certified_prime (a:=2) (f:=[(2, 2), (22303, 1)]) (.cons p2 (.cons p22303 .nil)) (by decide +kernel)
private theorem p17128897 : Nat.Prime 17128897 :=
  certified_prime (a:=10) (f:=[(2, 6), (3, 1), (89213, 1)]) (.cons p2 (.cons p3 (.cons p89213 .nil))) (by decide +kernel)
private theorem p68515589 : Nat.Prime 68515589 :=
  certified_prime (a:=2) (f:=[(2, 2), (17128897, 1)]) (.cons p2 (.cons p17128897 .nil)) (by decide +kernel)
private theorem p9181088927 : Nat.Prime 9181088927 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (67, 1), (68515589, 1)]) (.cons p2 (.cons p67 (.cons p68515589 .nil))) (by decide +kernel)
private theorem p2171497 : Nat.Prime 2171497 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (173, 1), (523, 1)]) (.cons p2 (.cons p3 (.cons p173 (.cons p523 .nil)))) (by decide +kernel)
private theorem p9181089317 : Nat.Prime 9181089317 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (151, 1), (2171497, 1)]) (.cons p2 (.cons p7 (.cons p151 (.cons p2171497 .nil)))) (by decide +kernel)
private theorem row23953 : Covered 23953 23954 :=
  one (certified_pair (j:=23953) (d:=195) p9181088927 p9181089317 (by decide +kernel))
private theorem p3433753 : Nat.Prime 3433753 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 4), (7, 1), (757, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p757 .nil)))) (by decide +kernel)
private theorem p9181855523 : Nat.Prime 9181855523 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (191, 1), (3433753, 1)]) (.cons p2 (.cons p7 (.cons p191 (.cons p3433753 .nil)))) (by decide +kernel)
private theorem p1597 : Nat.Prime 1597 :=
  certified_prime (a:=11) (f:=[(2, 2), (3, 1), (7, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 .nil)))) (by decide +kernel)
private theorem p57386599 : Nat.Prime 57386599 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (53, 1), (113, 1), (1597, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p113 (.cons p1597 .nil))))) (by decide +kernel)
private theorem p9181855841 : Nat.Prime 9181855841 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (5, 1), (57386599, 1)]) (.cons p2 (.cons p5 (.cons p57386599 .nil))) (by decide +kernel)
private theorem row23954 : Covered 23954 23955 :=
  one (certified_pair (j:=23954) (d:=159) p9181855523 p9181855841 (by decide +kernel))
private theorem p3256249 : Nat.Prime 3256249 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (17, 1), (23, 1), (347, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p23 (.cons p347 .nil))))) (by decide +kernel)
private theorem p9182622181 : Nat.Prime 9182622181 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (47, 1), (3256249, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p47 (.cons p3256249 .nil))))) (by decide +kernel)
private theorem p155201 : Nat.Prime 155201 :=
  certified_prime (a:=3) (f:=[(2, 6), (5, 2), (97, 1)]) (.cons p2 (.cons p5 (.cons p97 .nil))) (by decide +kernel)
private theorem p9182622367 : Nat.Prime 9182622367 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (19, 1), (173, 1), (155201, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p173 (.cons p155201 .nil))))) (by decide +kernel)
private theorem row23955 : Covered 23955 23956 :=
  one (certified_pair (j:=23955) (d:=93) p9182622181 p9182622367 (by decide +kernel))
private theorem p52837 : Nat.Prime 52837 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (17, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p37 .nil))))) (by decide +kernel)
private theorem p9183387623 : Nat.Prime 9183387623 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (43, 2), (47, 1), (52837, 1)]) (.cons p2 (.cons p43 (.cons p47 (.cons p52837 .nil)))) (by decide +kernel)
private theorem p3947 : Nat.Prime 3947 :=
  certified_prime (a:=2) (f:=[(2, 1), (1973, 1)]) (.cons p2 (.cons p1973 .nil)) (by decide +kernel)
private theorem p52879 : Nat.Prime 52879 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (1259, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1259 .nil)))) (by decide +kernel)
private theorem p9183390173 : Nat.Prime 9183390173 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (11, 1), (3947, 1), (52879, 1)]) (.cons p2 (.cons p11 (.cons p3947 (.cons p52879 .nil)))) (by decide +kernel)
private theorem row23956 : Covered 23956 23957 :=
  one (certified_pair (j:=23956) (d:=1275) p9183387623 p9183390173 (by decide +kernel))
private theorem p3041111 : Nat.Prime 3041111 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (101, 1), (3011, 1)]) (.cons p2 (.cons p5 (.cons p101 (.cons p3011 .nil)))) (by decide +kernel)
private theorem p9184155221 : Nat.Prime 9184155221 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (151, 1), (3041111, 1)]) (.cons p2 (.cons p5 (.cons p151 (.cons p3041111 .nil)))) (by decide +kernel)
private theorem p8377 : Nat.Prime 8377 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (349, 1)]) (.cons p2 (.cons p3 (.cons p349 .nil))) (by decide +kernel)
private theorem p50263 : Nat.Prime 50263 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (8377, 1)]) (.cons p2 (.cons p3 (.cons p8377 .nil))) (by decide +kernel)
private theorem p9184155887 : Nat.Prime 9184155887 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (103, 1), (887, 1), (50263, 1)]) (.cons p2 (.cons p103 (.cons p887 (.cons p50263 .nil)))) (by decide +kernel)
private theorem row23957 : Covered 23957 23958 :=
  one (certified_pair (j:=23957) (d:=333) p9184155221 p9184155887 (by decide +kernel))
private theorem p15971 : Nat.Prime 15971 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (1597, 1)]) (.cons p2 (.cons p5 (.cons p1597 .nil))) (by decide +kernel)
private theorem p102054691 : Nat.Prime 102054691 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (71, 1), (15971, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p71 (.cons p15971 .nil))))) (by decide +kernel)
private theorem p9184922191 : Nat.Prime 9184922191 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (3, 2), (5, 1), (102054691, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p102054691 .nil)))) (by decide +kernel)
private theorem p4549 : Nat.Prime 4549 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (379, 1)]) (.cons p2 (.cons p3 (.cons p379 .nil))) (by decide +kernel)
private theorem p9184922293 : Nat.Prime 9184922293 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (13, 1), (43, 2), (4549, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p43 (.cons p4549 .nil)))))) (by decide +kernel)
private theorem row23958 : Covered 23958 23959 :=
  one (certified_pair (j:=23958) (d:=51) p9184922191 p9184922293 (by decide +kernel))
private theorem p9185688821 : Nat.Prime 9185688821 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (11, 1), (37, 2), (4357, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p37 (.cons p4357 .nil)))))) (by decide +kernel)
private theorem p54377 : Nat.Prime 54377 :=
  certified_prime (a:=5) (f:=[(2, 3), (7, 1), (971, 1)]) (.cons p2 (.cons p7 (.cons p971 .nil))) (by decide +kernel)
private theorem p84463 : Nat.Prime 84463 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (2011, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p2011 .nil)))) (by decide +kernel)
private theorem p9185689103 : Nat.Prime 9185689103 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (54377, 1), (84463, 1)]) (.cons p2 (.cons p54377 (.cons p84463 .nil))) (by decide +kernel)
private theorem row23959 : Covered 23959 23960 :=
  one (certified_pair (j:=23959) (d:=141) p9185688821 p9185689103 (by decide +kernel))
private theorem p16903 : Nat.Prime 16903 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (313, 1)]) (.cons p2 (.cons p3 (.cons p313 .nil))) (by decide +kernel)
private theorem p709927 : Nat.Prime 709927 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (16903, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p16903 .nil)))) (by decide +kernel)
private theorem p9186455381 : Nat.Prime 9186455381 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (647, 1), (709927, 1)]) (.cons p2 (.cons p5 (.cons p647 (.cons p709927 .nil)))) (by decide +kernel)
private theorem p40289 : Nat.Prime 40289 :=
  certified_prime (a:=3) (f:=[(2, 5), (1259, 1)]) (.cons p2 (.cons p1259 .nil)) (by decide +kernel)
private theorem p9186456047 : Nat.Prime 9186456047 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (173, 1), (659, 1), (40289, 1)]) (.cons p2 (.cons p173 (.cons p659 (.cons p40289 .nil)))) (by decide +kernel)
private theorem row23960 : Covered 23960 23961 :=
  one (certified_pair (j:=23960) (d:=333) p9186455381 p9186456047 (by decide +kernel))
private theorem p5323 : Nat.Prime 5323 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (887, 1)]) (.cons p2 (.cons p3 (.cons p887 .nil))) (by decide +kernel)
private theorem p56711243 : Nat.Prime 56711243 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (761, 1), (5323, 1)]) (.cons p2 (.cons p7 (.cons p761 (.cons p5323 .nil)))) (by decide +kernel)
private theorem p9187221367 : Nat.Prime 9187221367 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (3, 4), (56711243, 1)]) (.cons p2 (.cons p3 (.cons p56711243 .nil))) (by decide +kernel)
private theorem p4649 : Nat.Prime 4649 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (83, 1)]) (.cons p2 (.cons p7 (.cons p83 .nil))) (by decide +kernel)
private theorem p9187223629 : Nat.Prime 9187223629 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (11, 2), (1361, 1), (4649, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p1361 (.cons p4649 .nil))))) (by decide +kernel)
private theorem row23961 : Covered 23961 23962 :=
  one (certified_pair (j:=23961) (d:=1131) p9187221367 p9187223629 (by decide +kernel))
private theorem p918798913 : Nat.Prime 918798913 :=
  certified_prime (a:=10) (f:=[(2, 6), (3, 2), (599, 1), (2663, 1)]) (.cons p2 (.cons p3 (.cons p599 (.cons p2663 .nil)))) (by decide +kernel)
private theorem p9187989131 : Nat.Prime 9187989131 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (918798913, 1)]) (.cons p2 (.cons p5 (.cons p918798913 .nil))) (by decide +kernel)
private theorem p5657629 : Nat.Prime 5657629 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (59, 1), (61, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p61 (.cons p131 .nil))))) (by decide +kernel)
private theorem p9187989497 : Nat.Prime 9187989497 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (7, 1), (29, 1), (5657629, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p5657629 .nil)))) (by decide +kernel)
private theorem row23962 : Covered 23962 23963 :=
  one (certified_pair (j:=23962) (d:=183) p9187989131 p9187989497 (by decide +kernel))
private theorem p23201 : Nat.Prime 23201 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 2), (29, 1)]) (.cons p2 (.cons p5 (.cons p29 .nil))) (by decide +kernel)
private theorem p9188756051 : Nat.Prime 9188756051 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 2), (89, 2), (23201, 1)]) (.cons p2 (.cons p5 (.cons p89 (.cons p23201 .nil)))) (by decide +kernel)
private theorem p8571601 : Nat.Prime 8571601 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 2), (5, 2), (2381, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2381 .nil)))) (by decide +kernel)
private theorem p9188756273 : Nat.Prime 9188756273 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (67, 1), (8571601, 1)]) (.cons p2 (.cons p67 (.cons p8571601 .nil))) (by decide +kernel)
private theorem row23963 : Covered 23963 23964 :=
  one (certified_pair (j:=23963) (d:=111) p9188756051 p9188756273 (by decide +kernel))
private theorem p2962451 : Nat.Prime 2962451 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (179, 1), (331, 1)]) (.cons p2 (.cons p5 (.cons p179 (.cons p331 .nil)))) (by decide +kernel)
private theorem p9189523003 : Nat.Prime 9189523003 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (47, 1), (2962451, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p47 (.cons p2962451 .nil))))) (by decide +kernel)
private theorem p87121 : Nat.Prime 87121 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 2), (5, 1), (11, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p9189523081 : Nat.Prime 9189523081 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 3), (3, 2), (5, 1), (293, 1), (87121, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p293 (.cons p87121 .nil))))) (by decide +kernel)
private theorem row23964 : Covered 23964 23965 :=
  one (certified_pair (j:=23964) (d:=39) p9189523003 p9189523081 (by decide +kernel))
private theorem p3313 : Nat.Prime 3313 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 2), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p331301 : Nat.Prime 331301 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (3313, 1)]) (.cons p2 (.cons p5 (.cons p3313 .nil))) (by decide +kernel)
private theorem p9190289741 : Nat.Prime 9190289741 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (19, 1), (73, 1), (331301, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p73 (.cons p331301 .nil))))) (by decide +kernel)
private theorem p7457 : Nat.Prime 7457 :=
  certified_prime (a:=3) (f:=[(2, 5), (233, 1)]) (.cons p2 (.cons p233 .nil)) (by decide +kernel)
private theorem p616219 : Nat.Prime 616219 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (31, 1), (3313, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p3313 .nil)))) (by decide +kernel)
private theorem p9190290167 : Nat.Prime 9190290167 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7457, 1), (616219, 1)]) (.cons p2 (.cons p7457 (.cons p616219 .nil))) (by decide +kernel)
private theorem row23965 : Covered 23965 23966 :=
  one (certified_pair (j:=23965) (d:=213) p9190289741 p9190290167 (by decide +kernel))
private theorem p2476039 : Nat.Prime 2476039 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (499, 1), (827, 1)]) (.cons p2 (.cons p3 (.cons p499 (.cons p827 .nil)))) (by decide +kernel)
private theorem p9191056769 : Nat.Prime 9191056769 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 7), (29, 1), (2476039, 1)]) (.cons p2 (.cons p29 (.cons p2476039 .nil))) (by decide +kernel)
private theorem p4201 : Nat.Prime 4201 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (5, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p9191057027 : Nat.Prime 9191057027 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (61, 1), (79, 1), (227, 1), (4201, 1)]) (.cons p2 (.cons p61 (.cons p79 (.cons p227 (.cons p4201 .nil))))) (by decide +kernel)
private theorem row23966 : Covered 23966 23967 :=
  one (certified_pair (j:=23966) (d:=129) p9191056769 p9191057027 (by decide +kernel))
private theorem p10421569 : Nat.Prime 10421569 :=
  certified_prime (a:=19) (f:=[(2, 6), (3, 3), (37, 1), (163, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p163 .nil)))) (by decide +kernel)
private theorem p9191823859 : Nat.Prime 9191823859 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 2), (7, 2), (10421569, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p10421569 .nil)))) (by decide +kernel)
private theorem p9191823889 : Nat.Prime 9191823889 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 4), (3, 1), (13, 1), (31, 1), (643, 1), (739, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p31 (.cons p643 (.cons p739 .nil)))))) (by decide +kernel)
private theorem row23967 : Covered 23967 23968 :=
  one (certified_pair (j:=23967) (d:=15) p9191823859 p9191823889 (by decide +kernel))
private theorem p7691 : Nat.Prime 7691 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (769, 1)]) (.cons p2 (.cons p5 (.cons p769 .nil))) (by decide +kernel)
private theorem p29881 : Nat.Prime 29881 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (5, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p83 .nil)))) (by decide +kernel)
private theorem p459629543 : Nat.Prime 459629543 :=
  certified_prime (a:=5) (f:=[(2, 1), (7691, 1), (29881, 1)]) (.cons p2 (.cons p7691 (.cons p29881 .nil))) (by decide +kernel)
private theorem p9192590861 : Nat.Prime 9192590861 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (459629543, 1)]) (.cons p2 (.cons p5 (.cons p459629543 .nil))) (by decide +kernel)
private theorem p1183697 : Nat.Prime 1183697 :=
  certified_prime (a:=3) (f:=[(2, 4), (167, 1), (443, 1)]) (.cons p2 (.cons p167 (.cons p443 .nil))) (by decide +kernel)
private theorem p9192590903 : Nat.Prime 9192590903 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 1), (11, 1), (353, 1), (1183697, 1)]) (.cons p2 (.cons p11 (.cons p353 (.cons p1183697 .nil)))) (by decide +kernel)
private theorem row23968 : Covered 23968 23969 :=
  one (certified_pair (j:=23968) (d:=21) p9192590861 p9192590903 (by decide +kernel))
private theorem p9781 : Nat.Prime 9781 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (163, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p163 .nil)))) (by decide +kernel)
private theorem p148279961 : Nat.Prime 148279961 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (379, 1), (9781, 1)]) (.cons p2 (.cons p5 (.cons p379 (.cons p9781 .nil)))) (by decide +kernel)
private theorem p9193357583 : Nat.Prime 9193357583 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (31, 1), (148279961, 1)]) (.cons p2 (.cons p31 (.cons p148279961 .nil))) (by decide +kernel)
private theorem p2111 : Nat.Prime 2111 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (211, 1)]) (.cons p2 (.cons p5 (.cons p211 .nil))) (by decide +kernel)
private theorem p16889 : Nat.Prime 16889 :=
  certified_prime (a:=3) (f:=[(2, 3), (2111, 1)]) (.cons p2 (.cons p2111 .nil)) (by decide +kernel)
private theorem p9193358261 : Nat.Prime 9193358261 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (17, 1), (1601, 1), (16889, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p1601 (.cons p16889 .nil))))) (by decide +kernel)
private theorem row23969 : Covered 23969 23970 :=
  one (certified_pair (j:=23969) (d:=339) p9193357583 p9193358261 (by decide +kernel))
private theorem p80897 : Nat.Prime 80897 :=
  certified_prime (a:=3) (f:=[(2, 10), (79, 1)]) (.cons p2 (.cons p79 .nil)) (by decide +kernel)
private theorem p485383 : Nat.Prime 485383 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (80897, 1)]) (.cons p2 (.cons p3 (.cons p80897 .nil))) (by decide +kernel)
private theorem p9194124787 : Nat.Prime 9194124787 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (41, 1), (485383, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p41 (.cons p485383 .nil)))))) (by decide +kernel)
private theorem p20323 : Nat.Prime 20323 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (1129, 1)]) (.cons p2 (.cons p3 (.cons p1129 .nil))) (by decide +kernel)
private theorem p9194125201 : Nat.Prime 9194125201 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 4), (3, 1), (5, 2), (13, 1), (29, 1), (20323, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p29 (.cons p20323 .nil)))))) (by decide +kernel)
private theorem row23970 : Covered 23970 23971 :=
  one (certified_pair (j:=23970) (d:=207) p9194124787 p9194125201 (by decide +kernel))
private theorem p45119 : Nat.Prime 45119 :=
  certified_prime (a:=7) (f:=[(2, 1), (17, 1), (1327, 1)]) (.cons p2 (.cons p17 (.cons p1327 .nil))) (by decide +kernel)
private theorem p9194891249 : Nat.Prime 9194891249 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (47, 1), (271, 1), (45119, 1)]) (.cons p2 (.cons p47 (.cons p271 (.cons p45119 .nil)))) (by decide +kernel)
private theorem p10163 : Nat.Prime 10163 :=
  certified_prime (a:=2) (f:=[(2, 1), (5081, 1)]) (.cons p2 (.cons p5081 .nil)) (by decide +kernel)
private theorem p9194892947 : Nat.Prime 9194892947 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (19, 1), (29, 1), (821, 1), (10163, 1)]) (.cons p2 (.cons p19 (.cons p29 (.cons p821 (.cons p10163 .nil))))) (by decide +kernel)
private theorem row23971 : Covered 23971 23972 :=
  one (certified_pair (j:=23971) (d:=849) p9194891249 p9194892947 (by decide +kernel))
private theorem p853 : Nat.Prime 853 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p71 .nil))) (by decide +kernel)
private theorem p5119 : Nat.Prime 5119 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (853, 1)]) (.cons p2 (.cons p3 (.cons p853 .nil))) (by decide +kernel)
private theorem p890707 : Nat.Prime 890707 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (29, 1), (5119, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p5119 .nil)))) (by decide +kernel)
private theorem p9195659069 : Nat.Prime 9195659069 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (29, 1), (89, 1), (890707, 1)]) (.cons p2 (.cons p29 (.cons p89 (.cons p890707 .nil)))) (by decide +kernel)
private theorem p19417 : Nat.Prime 19417 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (809, 1)]) (.cons p2 (.cons p3 (.cons p809 .nil))) (by decide +kernel)
private theorem p7650299 : Nat.Prime 7650299 :=
  certified_prime (a:=2) (f:=[(2, 1), (197, 1), (19417, 1)]) (.cons p2 (.cons p197 (.cons p19417 .nil))) (by decide +kernel)
private theorem p9195659399 : Nat.Prime 9195659399 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (601, 1), (7650299, 1)]) (.cons p2 (.cons p601 (.cons p7650299 .nil))) (by decide +kernel)
private theorem row23972 : Covered 23972 23973 :=
  one (certified_pair (j:=23972) (d:=165) p9195659069 p9195659399 (by decide +kernel))
private theorem p9196425457 : Nat.Prime 9196425457 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 4), (3, 1), (359, 1), (503, 1), (1061, 1)]) (.cons p2 (.cons p3 (.cons p359 (.cons p503 (.cons p1061 .nil))))) (by decide +kernel)
private theorem p37383851 : Nat.Prime 37383851 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (7, 1), (17, 1), (61, 1), (103, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 (.cons p61 (.cons p103 .nil)))))) (by decide +kernel)
private theorem p9196427347 : Nat.Prime 9196427347 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (41, 1), (37383851, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p37383851 .nil)))) (by decide +kernel)
private theorem row23973 : Covered 23973 23974 :=
  one (certified_pair (j:=23973) (d:=945) p9196425457 p9196427347 (by decide +kernel))
private theorem p9197193461 : Nat.Prime 9197193461 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (13, 1), (17, 1), (31, 1), (43, 1), (223, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p17 (.cons p31 (.cons p43 (.cons p223 .nil)))))))) (by decide +kernel)
private theorem p3671 : Nat.Prime 3671 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (367, 1)]) (.cons p2 (.cons p5 (.cons p367 .nil))) (by decide +kernel)
private theorem p535967 : Nat.Prime 535967 :=
  certified_prime (a:=5) (f:=[(2, 1), (73, 1), (3671, 1)]) (.cons p2 (.cons p73 (.cons p3671 .nil))) (by decide +kernel)
private theorem p418054261 : Nat.Prime 418054261 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (13, 1), (535967, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p535967 .nil))))) (by decide +kernel)
private theorem p9197193743 : Nat.Prime 9197193743 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (11, 1), (418054261, 1)]) (.cons p2 (.cons p11 (.cons p418054261 .nil))) (by decide +kernel)
private theorem row23974 : Covered 23974 23975 :=
  one (certified_pair (j:=23974) (d:=141) p9197193461 p9197193743 (by decide +kernel))
private theorem p9197960417 : Nat.Prime 9197960417 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (317, 1), (853, 1), (1063, 1)]) (.cons p2 (.cons p317 (.cons p853 (.cons p1063 .nil)))) (by decide +kernel)
private theorem p9197961251 : Nat.Prime 9197961251 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (5, 4), (61, 1), (71, 1), (1699, 1)]) (.cons p2 (.cons p5 (.cons p61 (.cons p71 (.cons p1699 .nil))))) (by decide +kernel)
private theorem row23975 : Covered 23975 23976 :=
  one (certified_pair (j:=23975) (d:=417) p9197960417 p9197961251 (by decide +kernel))
private theorem p34127 : Nat.Prime 34127 :=
  certified_prime (a:=5) (f:=[(2, 1), (113, 1), (151, 1)]) (.cons p2 (.cons p113 (.cons p151 .nil))) (by decide +kernel)
private theorem p9198728089 : Nat.Prime 9198728089 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 3), (3, 1), (11, 1), (1021, 1), (34127, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p1021 (.cons p34127 .nil))))) (by decide +kernel)
private theorem p13757 : Nat.Prime 13757 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (181, 1)]) (.cons p2 (.cons p19 (.cons p181 .nil))) (by decide +kernel)
private theorem p55721 : Nat.Prime 55721 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (7, 1), (199, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p199 .nil)))) (by decide +kernel)
private theorem p111443 : Nat.Prime 111443 :=
  certified_prime (a:=2) (f:=[(2, 1), (55721, 1)]) (.cons p2 (.cons p55721 .nil)) (by decide +kernel)
private theorem p9198728107 : Nat.Prime 9198728107 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (3, 1), (13757, 1), (111443, 1)]) (.cons p2 (.cons p3 (.cons p13757 (.cons p111443 .nil)))) (by decide +kernel)
private theorem row23976 : Covered 23976 23977 :=
  one (certified_pair (j:=23976) (d:=9) p9198728089 p9198728107 (by decide +kernel))
private theorem p2843 : Nat.Prime 2843 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (29, 1)]) (.cons p2 (.cons p7 (.cons p29 .nil))) (by decide +kernel)
private theorem p4491941 : Nat.Prime 4491941 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (79, 1), (2843, 1)]) (.cons p2 (.cons p5 (.cons p79 (.cons p2843 .nil)))) (by decide +kernel)
private theorem p9199495169 : Nat.Prime 9199495169 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 11), (4491941, 1)]) (.cons p2 (.cons p4491941 .nil)) (by decide +kernel)
private theorem p6203 : Nat.Prime 6203 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (443, 1)]) (.cons p2 (.cons p7 (.cons p443 .nil))) (by decide +kernel)
private theorem p1931 : Nat.Prime 1931 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (193, 1)]) (.cons p2 (.cons p5 (.cons p193 .nil))) (by decide +kernel)
private theorem p23173 : Nat.Prime 23173 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (1931, 1)]) (.cons p2 (.cons p3 (.cons p1931 .nil))) (by decide +kernel)
private theorem p4599747809 : Nat.Prime 4599747809 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (6203, 1), (23173, 1)]) (.cons p2 (.cons p6203 (.cons p23173 .nil))) (by decide +kernel)
private theorem p9199495619 : Nat.Prime 9199495619 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (4599747809, 1)]) (.cons p2 (.cons p4599747809 .nil)) (by decide +kernel)
private theorem row23977 : Covered 23977 23978 :=
  one (certified_pair (j:=23977) (d:=225) p9199495169 p9199495619 (by decide +kernel))
private theorem p6323 : Nat.Prime 6323 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (109, 1)]) (.cons p2 (.cons p29 (.cons p109 .nil))) (by decide +kernel)
private theorem p12647 : Nat.Prime 12647 :=
  certified_prime (a:=5) (f:=[(2, 1), (6323, 1)]) (.cons p2 (.cons p6323 .nil)) (by decide +kernel)
private theorem p9200262503 : Nat.Prime 9200262503 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 1), (47, 1), (71, 1), (109, 1), (12647, 1)]) (.cons p2 (.cons p47 (.cons p71 (.cons p109 (.cons p12647 .nil))))) (by decide +kernel)
private theorem p354401 : Nat.Prime 354401 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 2), (443, 1)]) (.cons p2 (.cons p5 (.cons p443 .nil))) (by decide +kernel)
private theorem p708803 : Nat.Prime 708803 :=
  certified_prime (a:=2) (f:=[(2, 1), (354401, 1)]) (.cons p2 (.cons p354401 .nil)) (by decide +kernel)
private theorem p9200262941 : Nat.Prime 9200262941 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 2), (5, 1), (11, 1), (59, 1), (708803, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p59 (.cons p708803 .nil))))) (by decide +kernel)
private theorem row23978 : Covered 23978 23979 :=
  one (certified_pair (j:=23978) (d:=219) p9200262503 p9200262941 (by decide +kernel))
private theorem p270937 : Nat.Prime 270937 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 2), (53, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p71 .nil)))) (by decide +kernel)
private theorem p1083749 : Nat.Prime 1083749 :=
  certified_prime (a:=2) (f:=[(2, 2), (270937, 1)]) (.cons p2 (.cons p270937 .nil)) (by decide +kernel)
private theorem p9201029011 : Nat.Prime 9201029011 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (283, 1), (1083749, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p283 (.cons p1083749 .nil))))) (by decide +kernel)
private theorem p137707 : Nat.Prime 137707 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (59, 1), (389, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p389 .nil)))) (by decide +kernel)
private theorem p47922037 : Nat.Prime 47922037 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (29, 1), (137707, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p137707 .nil)))) (by decide +kernel)
private theorem p191688149 : Nat.Prime 191688149 :=
  certified_prime (a:=2) (f:=[(2, 2), (47922037, 1)]) (.cons p2 (.cons p47922037 .nil)) (by decide +kernel)
private theorem p9201031153 : Nat.Prime 9201031153 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 4), (3, 1), (191688149, 1)]) (.cons p2 (.cons p3 (.cons p191688149 .nil))) (by decide +kernel)
private theorem row23979 : Covered 23979 23980 :=
  one (certified_pair (j:=23979) (d:=1071) p9201029011 p9201031153 (by decide +kernel))
private theorem p9201796931 : Nat.Prime 9201796931 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (53, 1), (61, 1), (241, 1), (1181, 1)]) (.cons p2 (.cons p5 (.cons p53 (.cons p61 (.cons p241 (.cons p1181 .nil)))))) (by decide +kernel)
private theorem p4051 : Nat.Prime 4051 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 4), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p71889047 : Nat.Prime 71889047 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (467, 1), (4051, 1)]) (.cons p2 (.cons p19 (.cons p467 (.cons p4051 .nil)))) (by decide +kernel)
private theorem p9201798017 : Nat.Prime 9201798017 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 7), (71889047, 1)]) (.cons p2 (.cons p71889047 .nil)) (by decide +kernel)
private theorem row23980 : Covered 23980 23981 :=
  one (certified_pair (j:=23980) (d:=543) p9201796931 p9201798017 (by decide +kernel))
private theorem p9461 : Nat.Prime 9461 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (11, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p43 .nil)))) (by decide +kernel)
private theorem p6982219 : Nat.Prime 6982219 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (41, 1), (9461, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p9461 .nil)))) (by decide +kernel)
private theorem p9202564643 : Nat.Prime 9202564643 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (659, 1), (6982219, 1)]) (.cons p2 (.cons p659 (.cons p6982219 .nil))) (by decide +kernel)
private theorem p26143651 : Nat.Prime 26143651 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 2), (5, 2), (13, 1), (41, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p41 (.cons p109 .nil)))))) (by decide +kernel)
private theorem p9202565153 : Nat.Prime 9202565153 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 5), (11, 1), (26143651, 1)]) (.cons p2 (.cons p11 (.cons p26143651 .nil))) (by decide +kernel)
private theorem row23981 : Covered 23981 23982 :=
  one (certified_pair (j:=23981) (d:=255) p9202564643 p9202565153 (by decide +kernel))
private theorem p14431 : Nat.Prime 14431 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p37 .nil))))) (by decide +kernel)
private theorem p86587 : Nat.Prime 86587 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (14431, 1)]) (.cons p2 (.cons p3 (.cons p14431 .nil))) (by decide +kernel)
private theorem p9203332231 : Nat.Prime 9203332231 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (1181, 1), (86587, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1181 (.cons p86587 .nil))))) (by decide +kernel)
private theorem p9203332477 : Nat.Prime 9203332477 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (7433, 1), (7937, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p7433 (.cons p7937 .nil))))) (by decide +kernel)
private theorem row23982 : Covered 23982 23983 :=
  one (certified_pair (j:=23982) (d:=123) p9203332231 p9203332477 (by decide +kernel))
private theorem p5857 : Nat.Prime 5857 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p61 .nil))) (by decide +kernel)
private theorem p9204099791 : Nat.Prime 9204099791 :=
  certified_prime_with_fuel (fuel:=34) (a:=23) (f:=[(2, 1), (5, 1), (167, 1), (941, 1), (5857, 1)]) (.cons p2 (.cons p5 (.cons p167 (.cons p941 (.cons p5857 .nil))))) (by decide +kernel)
private theorem p8803 : Nat.Prime 8803 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (163, 1)]) (.cons p2 (.cons p3 (.cons p163 .nil))) (by decide +kernel)
private theorem p9204099893 : Nat.Prime 9204099893 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (13, 1), (8803, 1), (20107, 1)]) (.cons p2 (.cons p13 (.cons p8803 (.cons p20107 .nil)))) (by decide +kernel)
private theorem row23983 : Covered 23983 23984 :=
  one (certified_pair (j:=23983) (d:=51) p9204099791 p9204099893 (by decide +kernel))
private theorem p36819469 : Nat.Prime 36819469 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 3), (7, 1), (113, 1), (431, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p113 (.cons p431 .nil))))) (by decide +kernel)
private theorem p9204867251 : Nat.Prime 9204867251 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (5, 3), (36819469, 1)]) (.cons p2 (.cons p5 (.cons p36819469 .nil))) (by decide +kernel)
private theorem p23971009 : Nat.Prime 23971009 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 1), (19, 1), (6571, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p6571 .nil)))) (by decide +kernel)
private theorem p575304217 : Nat.Prime 575304217 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (23971009, 1)]) (.cons p2 (.cons p3 (.cons p23971009 .nil))) (by decide +kernel)
private theorem p9204867473 : Nat.Prime 9204867473 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (575304217, 1)]) (.cons p2 (.cons p575304217 .nil)) (by decide +kernel)
private theorem row23984 : Covered 23984 23985 :=
  one (certified_pair (j:=23984) (d:=111) p9204867251 p9204867473 (by decide +kernel))
private theorem p64901 : Nat.Prime 64901 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (11, 1), (59, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p59 .nil)))) (by decide +kernel)
private theorem p129803 : Nat.Prime 129803 :=
  certified_prime (a:=2) (f:=[(2, 1), (64901, 1)]) (.cons p2 (.cons p64901 .nil)) (by decide +kernel)
private theorem p1557637 : Nat.Prime 1557637 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (129803, 1)]) (.cons p2 (.cons p3 (.cons p129803 .nil))) (by decide +kernel)
private theorem p9205634671 : Nat.Prime 9205634671 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (197, 1), (1557637, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p197 (.cons p1557637 .nil))))) (by decide +kernel)
private theorem p11393 : Nat.Prime 11393 :=
  certified_prime (a:=3) (f:=[(2, 7), (89, 1)]) (.cons p2 (.cons p89 .nil)) (by decide +kernel)
private theorem p767136263 : Nat.Prime 767136263 :=
  certified_prime (a:=5) (f:=[(2, 1), (131, 1), (257, 1), (11393, 1)]) (.cons p2 (.cons p131 (.cons p257 (.cons p11393 .nil)))) (by decide +kernel)
private theorem p9205635157 : Nat.Prime 9205635157 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 2), (3, 1), (767136263, 1)]) (.cons p2 (.cons p3 (.cons p767136263 .nil))) (by decide +kernel)
private theorem row23985 : Covered 23985 23986 :=
  one (certified_pair (j:=23985) (d:=243) p9205634671 p9205635157 (by decide +kernel))
private theorem p30047 : Nat.Prime 30047 :=
  certified_prime (a:=5) (f:=[(2, 1), (83, 1), (181, 1)]) (.cons p2 (.cons p83 (.cons p181 .nil))) (by decide +kernel)
private theorem p6009401 : Nat.Prime 6009401 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (30047, 1)]) (.cons p2 (.cons p5 (.cons p30047 .nil))) (by decide +kernel)
private theorem p9206402333 : Nat.Prime 9206402333 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (383, 1), (6009401, 1)]) (.cons p2 (.cons p383 (.cons p6009401 .nil))) (by decide +kernel)
private theorem p4513 : Nat.Prime 4513 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p12289 : Nat.Prime 12289 :=
  certified_prime (a:=11) (f:=[(2, 12), (3, 1)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p9206402663 : Nat.Prime 9206402663 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (83, 1), (4513, 1), (12289, 1)]) (.cons p2 (.cons p83 (.cons p4513 (.cons p12289 .nil)))) (by decide +kernel)
private theorem row23986 : Covered 23986 23987 :=
  one (certified_pair (j:=23986) (d:=165) p9206402333 p9206402663 (by decide +kernel))
private theorem p9207169841 : Nat.Prime 9207169841 :=
  certified_prime_with_fuel (fuel:=34) (a:=12) (f:=[(2, 4), (5, 1), (11, 1), (977, 1), (10709, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p977 (.cons p10709 .nil))))) (by decide +kernel)
private theorem p9337901 : Nat.Prime 9337901 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 2), (11, 1), (13, 1), (653, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p13 (.cons p653 .nil))))) (by decide +kernel)
private theorem p9207170387 : Nat.Prime 9207170387 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (17, 1), (29, 1), (9337901, 1)]) (.cons p2 (.cons p17 (.cons p29 (.cons p9337901 .nil)))) (by decide +kernel)
private theorem row23987 : Covered 23987 23988 :=
  one (certified_pair (j:=23987) (d:=273) p9207169841 p9207170387 (by decide +kernel))
private theorem p65899 : Nat.Prime 65899 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (523, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p523 .nil)))) (by decide +kernel)
private theorem p5403719 : Nat.Prime 5403719 :=
  certified_prime (a:=17) (f:=[(2, 1), (41, 1), (65899, 1)]) (.cons p2 (.cons p41 (.cons p65899 .nil))) (by decide +kernel)
private theorem p9207937177 : Nat.Prime 9207937177 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 3), (3, 1), (71, 1), (5403719, 1)]) (.cons p2 (.cons p3 (.cons p71 (.cons p5403719 .nil)))) (by decide +kernel)
private theorem p6730949 : Nat.Prime 6730949 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (421, 1), (571, 1)]) (.cons p2 (.cons p7 (.cons p421 (.cons p571 .nil)))) (by decide +kernel)
private theorem p80771389 : Nat.Prime 80771389 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (6730949, 1)]) (.cons p2 (.cons p3 (.cons p6730949 .nil))) (by decide +kernel)
private theorem p9207938347 : Nat.Prime 9207938347 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (19, 1), (80771389, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p80771389 .nil)))) (by decide +kernel)
private theorem row23988 : Covered 23988 23989 :=
  one (certified_pair (j:=23988) (d:=585) p9207937177 p9207938347 (by decide +kernel))
private theorem p2947729 : Nat.Prime 2947729 :=
  certified_prime (a:=37) (f:=[(2, 4), (3, 1), (7, 1), (31, 1), (283, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 (.cons p283 .nil))))) (by decide +kernel)
private theorem p9208705397 : Nat.Prime 9208705397 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (11, 1), (71, 1), (2947729, 1)]) (.cons p2 (.cons p11 (.cons p71 (.cons p2947729 .nil)))) (by decide +kernel)
private theorem p10651 : Nat.Prime 10651 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 2), (71, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p71 .nil)))) (by decide +kernel)
private theorem p9208705487 : Nat.Prime 9208705487 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (17, 1), (59, 1), (431, 1), (10651, 1)]) (.cons p2 (.cons p17 (.cons p59 (.cons p431 (.cons p10651 .nil))))) (by decide +kernel)
private theorem row23989 : Covered 23989 23990 :=
  one (certified_pair (j:=23989) (d:=45) p9208705397 p9208705487 (by decide +kernel))
private theorem p22091 : Nat.Prime 22091 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (47, 2)]) (.cons p2 (.cons p5 (.cons p47 .nil))) (by decide +kernel)
private theorem p9209472809 : Nat.Prime 9209472809 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (31, 1), (41, 2), (22091, 1)]) (.cons p2 (.cons p31 (.cons p41 (.cons p22091 .nil)))) (by decide +kernel)
private theorem p10169 : Nat.Prime 10169 :=
  certified_prime (a:=3) (f:=[(2, 3), (31, 1), (41, 1)]) (.cons p2 (.cons p31 (.cons p41 .nil))) (by decide +kernel)
private theorem p452821 : Nat.Prime 452821 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7547, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7547 .nil)))) (by decide +kernel)
private theorem p9209473499 : Nat.Prime 9209473499 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (10169, 1), (452821, 1)]) (.cons p2 (.cons p10169 (.cons p452821 .nil))) (by decide +kernel)
private theorem row23990 : Covered 23990 23991 :=
  one (certified_pair (j:=23990) (d:=345) p9209472809 p9209473499 (by decide +kernel))
private theorem p751 : Nat.Prime 751 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 3)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p9013 : Nat.Prime 9013 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (751, 1)]) (.cons p2 (.cons p3 (.cons p751 .nil))) (by decide +kernel)
private theorem p9210240493 : Nat.Prime 9210240493 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 2), (3, 1), (31, 1), (41, 1), (67, 1), (9013, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p41 (.cons p67 (.cons p9013 .nil)))))) (by decide +kernel)
private theorem p217397 : Nat.Prime 217397 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (23, 1), (139, 1)]) (.cons p2 (.cons p17 (.cons p23 (.cons p139 .nil)))) (by decide +kernel)
private theorem p9210241303 : Nat.Prime 9210241303 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (23, 1), (307, 1), (217397, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p307 (.cons p217397 .nil))))) (by decide +kernel)
private theorem row23991 : Covered 23991 23992 :=
  one (certified_pair (j:=23991) (d:=405) p9210240493 p9210241303 (by decide +kernel))
private theorem p9211008341 : Nat.Prime 9211008341 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (17, 1), (41, 1), (719, 1), (919, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p41 (.cons p719 (.cons p919 .nil)))))) (by decide +kernel)
private theorem p8419 : Nat.Prime 8419 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (23, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p61 .nil)))) (by decide +kernel)
private theorem p2791 : Nat.Prime 2791 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 .nil)))) (by decide +kernel)
private theorem p547037 : Nat.Prime 547037 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (2791, 1)]) (.cons p2 (.cons p7 (.cons p2791 .nil))) (by decide +kernel)
private theorem p9211009007 : Nat.Prime 9211009007 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (8419, 1), (547037, 1)]) (.cons p2 (.cons p8419 (.cons p547037 .nil))) (by decide +kernel)
private theorem row23992 : Covered 23992 23993 :=
  one (certified_pair (j:=23992) (d:=333) p9211008341 p9211009007 (by decide +kernel))
private theorem p51769 : Nat.Prime 51769 :=
  certified_prime (a:=19) (f:=[(2, 3), (3, 2), (719, 1)]) (.cons p2 (.cons p3 (.cons p719 .nil))) (by decide +kernel)
private theorem p9211775861 : Nat.Prime 9211775861 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 2), (5, 1), (7, 1), (31, 1), (41, 1), (51769, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p31 (.cons p41 (.cons p51769 .nil)))))) (by decide +kernel)
private theorem p12457 : Nat.Prime 12457 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 2), (173, 1)]) (.cons p2 (.cons p3 (.cons p173 .nil))) (by decide +kernel)
private theorem p2801 : Nat.Prime 2801 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 2), (7, 1)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p33613 : Nat.Prime 33613 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (2801, 1)]) (.cons p2 (.cons p3 (.cons p2801 .nil))) (by decide +kernel)
private theorem p9211777103 : Nat.Prime 9211777103 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (11, 1), (12457, 1), (33613, 1)]) (.cons p2 (.cons p11 (.cons p12457 (.cons p33613 .nil)))) (by decide +kernel)
private theorem row23993 : Covered 23993 23994 :=
  one (certified_pair (j:=23993) (d:=621) p9211775861 p9211777103 (by decide +kernel))
private theorem p9212543803 : Nat.Prime 9212543803 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 3), (7, 2), (11, 1), (307, 1), (1031, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p307 (.cons p1031 .nil)))))) (by decide +kernel)
private theorem p9212544841 : Nat.Prime 9212544841 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (29, 1), (109, 1), (149, 1), (163, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p109 (.cons p149 (.cons p163 .nil))))))) (by decide +kernel)
private theorem row23994 : Covered 23994 23995 :=
  one (certified_pair (j:=23994) (d:=519) p9212543803 p9212544841 (by decide +kernel))
private theorem p9213311801 : Nat.Prime 9213311801 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 3), (5, 2), (7, 1), (11, 1), (79, 1), (7573, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p79 (.cons p7573 .nil)))))) (by decide +kernel)
private theorem p2237327 : Nat.Prime 2237327 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (13, 1), (19, 1), (647, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p19 (.cons p647 .nil))))) (by decide +kernel)
private theorem p9213312587 : Nat.Prime 9213312587 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (29, 1), (71, 1), (2237327, 1)]) (.cons p2 (.cons p29 (.cons p71 (.cons p2237327 .nil)))) (by decide +kernel)
private theorem row23995 : Covered 23995 23996 :=
  one (certified_pair (j:=23995) (d:=393) p9213311801 p9213312587 (by decide +kernel))
private theorem p291253 : Nat.Prime 291253 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (13, 1), (1867, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p1867 .nil)))) (by decide +kernel)
private theorem p9214079909 : Nat.Prime 9214079909 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (11, 1), (719, 1), (291253, 1)]) (.cons p2 (.cons p11 (.cons p719 (.cons p291253 .nil)))) (by decide +kernel)
private theorem p3463 : Nat.Prime 3463 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (577, 1)]) (.cons p2 (.cons p3 (.cons p577 .nil))) (by decide +kernel)
private theorem p70019 : Nat.Prime 70019 :=
  certified_prime (a:=6) (f:=[(2, 1), (13, 1), (2693, 1)]) (.cons p2 (.cons p13 (.cons p2693 .nil))) (by decide +kernel)
private theorem p9214080287 : Nat.Prime 9214080287 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (19, 1), (3463, 1), (70019, 1)]) (.cons p2 (.cons p19 (.cons p3463 (.cons p70019 .nil)))) (by decide +kernel)
private theorem row23996 : Covered 23996 23997 :=
  one (certified_pair (j:=23996) (d:=189) p9214079909 p9214080287 (by decide +kernel))
private theorem p10753 : Nat.Prime 10753 :=
  certified_prime (a:=11) (f:=[(2, 9), (3, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p71413 : Nat.Prime 71413 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (541, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p541 .nil)))) (by decide +kernel)
private theorem p9214847869 : Nat.Prime 9214847869 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (10753, 1), (71413, 1)]) (.cons p2 (.cons p3 (.cons p10753 (.cons p71413 .nil)))) (by decide +kernel)
private theorem p1115329 : Nat.Prime 1115329 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 1), (37, 1), (157, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p157 .nil)))) (by decide +kernel)
private theorem p9214848199 : Nat.Prime 9214848199 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 5), (17, 1), (1115329, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p1115329 .nil)))) (by decide +kernel)
private theorem row23997 : Covered 23997 23998 :=
  one (certified_pair (j:=23997) (d:=165) p9214847869 p9214848199 (by decide +kernel))
private theorem p9221 : Nat.Prime 9221 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (461, 1)]) (.cons p2 (.cons p5 (.cons p461 .nil))) (by decide +kernel)
private theorem p9215614937 : Nat.Prime 9215614937 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (11, 1), (41, 1), (277, 1), (9221, 1)]) (.cons p2 (.cons p11 (.cons p41 (.cons p277 (.cons p9221 .nil))))) (by decide +kernel)
private theorem p17881 : Nat.Prime 17881 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (149, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p149 .nil)))) (by decide +kernel)
private theorem p9215617067 : Nat.Prime 9215617067 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (439, 1), (587, 1), (17881, 1)]) (.cons p2 (.cons p439 (.cons p587 (.cons p17881 .nil)))) (by decide +kernel)
private theorem row23998 : Covered 23998 23999 :=
  one (certified_pair (j:=23998) (d:=1065) p9215614937 p9215617067 (by decide +kernel))
private theorem p13759 : Nat.Prime 13759 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (2293, 1)]) (.cons p2 (.cons p3 (.cons p2293 .nil))) (by decide +kernel)
private theorem p9216383597 : Nat.Prime 9216383597 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (47, 1), (509, 1), (13759, 1)]) (.cons p2 (.cons p7 (.cons p47 (.cons p509 (.cons p13759 .nil))))) (by decide +kernel)
private theorem p4073 : Nat.Prime 4073 :=
  certified_prime (a:=3) (f:=[(2, 3), (509, 1)]) (.cons p2 (.cons p509 .nil)) (by decide +kernel)
private theorem p2304096101 : Nat.Prime 2304096101 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 2), (4073, 1), (5657, 1)]) (.cons p2 (.cons p5 (.cons p4073 (.cons p5657 .nil)))) (by decide +kernel)
private theorem p4608192203 : Nat.Prime 4608192203 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (2304096101, 1)]) (.cons p2 (.cons p2304096101 .nil)) (by decide +kernel)
private theorem p9216384407 : Nat.Prime 9216384407 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (4608192203, 1)]) (.cons p2 (.cons p4608192203 .nil)) (by decide +kernel)
private theorem row23999 : Covered 23999 24000 :=
  one (certified_pair (j:=23999) (d:=405) p9216383597 p9216384407 (by decide +kernel))
private theorem p20641 : Nat.Prime 20641 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (5, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43 .nil)))) (by decide +kernel)
private theorem p247693 : Nat.Prime 247693 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (20641, 1)]) (.cons p2 (.cons p3 (.cons p20641 .nil))) (by decide +kernel)
private theorem p9217151917 : Nat.Prime 9217151917 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 2), (3, 1), (7, 1), (443, 1), (247693, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p443 (.cons p247693 .nil))))) (by decide +kernel)
private theorem p61447681 : Nat.Prime 61447681 :=
  certified_prime (a:=23) (f:=[(2, 9), (3, 3), (5, 1), (7, 1), (127, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p127 .nil))))) (by decide +kernel)
private theorem p9217152151 : Nat.Prime 9217152151 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (61447681, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p61447681 .nil)))) (by decide +kernel)
private theorem row24000 : Covered 24000 24001 :=
  one (certified_pair (j:=24000) (d:=117) p9217151917 p9217152151 (by decide +kernel))
private theorem p14448149 : Nat.Prime 14448149 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (13, 2), (29, 1), (67, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p29 (.cons p67 .nil))))) (by decide +kernel)
private theorem p9217919063 : Nat.Prime 9217919063 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (11, 1), (29, 1), (14448149, 1)]) (.cons p2 (.cons p11 (.cons p29 (.cons p14448149 .nil)))) (by decide +kernel)
private theorem p1237 : Nat.Prime 1237 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p103 .nil))) (by decide +kernel)
private theorem p266137 : Nat.Prime 266137 :=
  certified_prime (a:=41) (f:=[(2, 3), (3, 1), (13, 1), (853, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p853 .nil)))) (by decide +kernel)
private theorem p9217921133 : Nat.Prime 9217921133 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (1237, 1), (266137, 1)]) (.cons p2 (.cons p7 (.cons p1237 (.cons p266137 .nil)))) (by decide +kernel)
private theorem row24001 : Covered 24001 24002 :=
  one (certified_pair (j:=24001) (d:=1035) p9217919063 p9217921133 (by decide +kernel))
private theorem p14411 : Nat.Prime 14411 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (131, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p131 .nil)))) (by decide +kernel)
private theorem p2221 : Nat.Prime 2221 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 .nil)))) (by decide +kernel)
private theorem p13327 : Nat.Prime 13327 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (2221, 1)]) (.cons p2 (.cons p3 (.cons p2221 .nil))) (by decide +kernel)
private theorem p319849 : Nat.Prime 319849 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (13327, 1)]) (.cons p2 (.cons p3 (.cons p13327 .nil))) (by decide +kernel)
private theorem p9218687879 : Nat.Prime 9218687879 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (14411, 1), (319849, 1)]) (.cons p2 (.cons p14411 (.cons p319849 .nil))) (by decide +kernel)
private theorem p925943 : Nat.Prime 925943 :=
  certified_prime (a:=5) (f:=[(2, 1), (233, 1), (1987, 1)]) (.cons p2 (.cons p233 (.cons p1987 .nil))) (by decide +kernel)
private theorem p9218688509 : Nat.Prime 9218688509 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (19, 1), (131, 1), (925943, 1)]) (.cons p2 (.cons p19 (.cons p131 (.cons p925943 .nil)))) (by decide +kernel)
private theorem row24002 : Covered 24002 24003 :=
  one (certified_pair (j:=24002) (d:=315) p9218687879 p9218688509 (by decide +kernel))
private theorem p14563 : Nat.Prime 14563 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (809, 1)]) (.cons p2 (.cons p3 (.cons p809 .nil))) (by decide +kernel)
private theorem p320387 : Nat.Prime 320387 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (14563, 1)]) (.cons p2 (.cons p11 (.cons p14563 .nil))) (by decide +kernel)
private theorem p9219456313 : Nat.Prime 9219456313 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (3, 1), (11, 1), (109, 1), (320387, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p109 (.cons p320387 .nil))))) (by decide +kernel)
private theorem p47513 : Nat.Prime 47513 :=
  certified_prime (a:=3) (f:=[(2, 3), (5939, 1)]) (.cons p2 (.cons p5939 .nil)) (by decide +kernel)
private theorem p285079 : Nat.Prime 285079 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (47513, 1)]) (.cons p2 (.cons p3 (.cons p47513 .nil))) (by decide +kernel)
private theorem p6271739 : Nat.Prime 6271739 :=
  certified_prime (a:=10) (f:=[(2, 1), (11, 1), (285079, 1)]) (.cons p2 (.cons p11 (.cons p285079 .nil))) (by decide +kernel)
private theorem p9219456331 : Nat.Prime 9219456331 :=
  certified_prime_with_fuel (fuel:=34) (a:=17) (f:=[(2, 1), (3, 1), (5, 1), (7, 2), (6271739, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p6271739 .nil))))) (by decide +kernel)
private theorem row24003 : Covered 24003 24004 :=
  one (certified_pair (j:=24003) (d:=9) p9219456313 p9219456331 (by decide +kernel))
private theorem p2311 : Nat.Prime 2311 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 .nil))))) (by decide +kernel)
private theorem p27733 : Nat.Prime 27733 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (2311, 1)]) (.cons p2 (.cons p3 (.cons p2311 .nil))) (by decide +kernel)
private theorem p9220224113 : Nat.Prime 9220224113 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (11, 1), (1889, 1), (27733, 1)]) (.cons p2 (.cons p11 (.cons p1889 (.cons p27733 .nil)))) (by decide +kernel)
private theorem p16619 : Nat.Prime 16619 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (1187, 1)]) (.cons p2 (.cons p7 (.cons p1187 .nil))) (by decide +kernel)
private theorem p2526089 : Nat.Prime 2526089 :=
  certified_prime (a:=3) (f:=[(2, 3), (19, 1), (16619, 1)]) (.cons p2 (.cons p19 (.cons p16619 .nil))) (by decide +kernel)
private theorem p9220224851 : Nat.Prime 9220224851 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 2), (73, 1), (2526089, 1)]) (.cons p2 (.cons p5 (.cons p73 (.cons p2526089 .nil)))) (by decide +kernel)
private theorem row24004 : Covered 24004 24005 :=
  one (certified_pair (j:=24004) (d:=369) p9220224113 p9220224851 (by decide +kernel))
private theorem p17464001 : Nat.Prime 17464001 :=
  certified_prime (a:=3) (f:=[(2, 6), (5, 3), (37, 1), (59, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p59 .nil)))) (by decide +kernel)
private theorem p104784007 : Nat.Prime 104784007 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17464001, 1)]) (.cons p2 (.cons p3 (.cons p17464001 .nil))) (by decide +kernel)
private theorem p9220992617 : Nat.Prime 9220992617 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (11, 1), (104784007, 1)]) (.cons p2 (.cons p11 (.cons p104784007 .nil))) (by decide +kernel)
private theorem p38420803 : Nat.Prime 38420803 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (7, 5), (127, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p127 .nil)))) (by decide +kernel)
private theorem p922099273 : Nat.Prime 922099273 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (38420803, 1)]) (.cons p2 (.cons p3 (.cons p38420803 .nil))) (by decide +kernel)
private theorem p9220992731 : Nat.Prime 9220992731 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (922099273, 1)]) (.cons p2 (.cons p5 (.cons p922099273 .nil))) (by decide +kernel)
private theorem row24005 : Covered 24005 24006 :=
  one (certified_pair (j:=24005) (d:=57) p9220992617 p9220992731 (by decide +kernel))
private theorem p2428057 : Nat.Prime 2428057 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 5), (1249, 1)]) (.cons p2 (.cons p3 (.cons p1249 .nil))) (by decide +kernel)
private theorem p9221760487 : Nat.Prime 9221760487 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (3, 2), (211, 1), (2428057, 1)]) (.cons p2 (.cons p3 (.cons p211 (.cons p2428057 .nil)))) (by decide +kernel)
private theorem p3449 : Nat.Prime 3449 :=
  certified_prime (a:=3) (f:=[(2, 3), (431, 1)]) (.cons p2 (.cons p431 .nil)) (by decide +kernel)
private theorem p6899 : Nat.Prime 6899 :=
  certified_prime (a:=2) (f:=[(2, 1), (3449, 1)]) (.cons p2 (.cons p3449 .nil)) (by decide +kernel)
private theorem p13799 : Nat.Prime 13799 :=
  certified_prime (a:=7) (f:=[(2, 1), (6899, 1)]) (.cons p2 (.cons p6899 .nil)) (by decide +kernel)
private theorem p5569 : Nat.Prime 5569 :=
  certified_prime (a:=13) (f:=[(2, 6), (3, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p55691 : Nat.Prime 55691 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (5569, 1)]) (.cons p2 (.cons p5 (.cons p5569 .nil))) (by decide +kernel)
private theorem p9221761309 : Nat.Prime 9221761309 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (13799, 1), (55691, 1)]) (.cons p2 (.cons p3 (.cons p13799 (.cons p55691 .nil)))) (by decide +kernel)
private theorem row24006 : Covered 24006 24007 :=
  one (certified_pair (j:=24006) (d:=411) p9221760487 p9221761309 (by decide +kernel))
private theorem p9222528701 : Nat.Prime 9222528701 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 2), (7, 1), (11, 1), (389, 1), (3079, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p389 (.cons p3079 .nil)))))) (by decide +kernel)
private theorem p6316801 : Nat.Prime 6316801 :=
  certified_prime (a:=22) (f:=[(2, 8), (3, 1), (5, 2), (7, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p47 .nil))))) (by decide +kernel)
private theorem p63168011 : Nat.Prime 63168011 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (6316801, 1)]) (.cons p2 (.cons p5 (.cons p6316801 .nil))) (by decide +kernel)
private theorem p9222529607 : Nat.Prime 9222529607 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (73, 1), (63168011, 1)]) (.cons p2 (.cons p73 (.cons p63168011 .nil))) (by decide +kernel)
private theorem row24007 : Covered 24007 24008 :=
  one (certified_pair (j:=24007) (d:=453) p9222528701 p9222529607 (by decide +kernel))
private theorem p20173 : Nat.Prime 20173 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (41, 2)]) (.cons p2 (.cons p3 (.cons p41 .nil))) (by decide +kernel)
private theorem p9223297331 : Nat.Prime 9223297331 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (13, 1), (3517, 1), (20173, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p3517 (.cons p20173 .nil))))) (by decide +kernel)
private theorem p82350871 : Nat.Prime 82350871 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 3), (53, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p53 (.cons p151 .nil)))))) (by decide +kernel)
private theorem p9223297553 : Nat.Prime 9223297553 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (7, 1), (82350871, 1)]) (.cons p2 (.cons p7 (.cons p82350871 .nil))) (by decide +kernel)
private theorem row24008 : Covered 24008 24009 :=
  one (certified_pair (j:=24008) (d:=111) p9223297331 p9223297553 (by decide +kernel))
private theorem p9224065243 : Nat.Prime 9224065243 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (3, 3), (7, 1), (19, 1), (827, 1), (1553, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p827 (.cons p1553 .nil)))))) (by decide +kernel)
private theorem p23371 : Nat.Prime 23371 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (19, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p41 .nil))))) (by decide +kernel)
private theorem p9224066281 : Nat.Prime 9224066281 :=
  certified_prime_with_fuel (fuel:=34) (a:=19) (f:=[(2, 3), (3, 1), (5, 1), (11, 1), (13, 1), (23, 1), (23371, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p13 (.cons p23 (.cons p23371 .nil))))))) (by decide +kernel)
private theorem row24009 : Covered 24009 24010 :=
  one (certified_pair (j:=24009) (d:=519) p9224065243 p9224066281 (by decide +kernel))
private theorem p285457 : Nat.Prime 285457 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 1), (19, 1), (313, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p313 .nil)))) (by decide +kernel)
private theorem p1712743 : Nat.Prime 1712743 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (285457, 1)]) (.cons p2 (.cons p3 (.cons p285457 .nil))) (by decide +kernel)
private theorem p9224833799 : Nat.Prime 9224833799 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (2693, 1), (1712743, 1)]) (.cons p2 (.cons p2693 (.cons p1712743 .nil))) (by decide +kernel)
private theorem p12073 : Nat.Prime 12073 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (503, 1)]) (.cons p2 (.cons p3 (.cons p503 .nil))) (by decide +kernel)
private theorem p2306208607 : Nat.Prime 2306208607 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (31, 1), (79, 1), (12073, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p31 (.cons p79 (.cons p12073 .nil)))))) (by decide +kernel)
private theorem p9224834429 : Nat.Prime 9224834429 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (2306208607, 1)]) (.cons p2 (.cons p2306208607 .nil)) (by decide +kernel)
private theorem row24010 : Covered 24010 24011 :=
  one (certified_pair (j:=24010) (d:=315) p9224833799 p9224834429 (by decide +kernel))
private theorem p16481 : Nat.Prime 16481 :=
  certified_prime (a:=6) (f:=[(2, 5), (5, 1), (103, 1)]) (.cons p2 (.cons p5 (.cons p103 .nil))) (by decide +kernel)
private theorem p6361 : Nat.Prime 6361 :=
  certified_prime (a:=19) (f:=[(2, 3), (3, 1), (5, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p53 .nil)))) (by decide +kernel)
private theorem p139943 : Nat.Prime 139943 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (6361, 1)]) (.cons p2 (.cons p11 (.cons p6361 .nil))) (by decide +kernel)
private theorem p9225602333 : Nat.Prime 9225602333 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (16481, 1), (139943, 1)]) (.cons p2 (.cons p16481 (.cons p139943 .nil))) (by decide +kernel)
private theorem p37717 : Nat.Prime 37717 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (449, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p449 .nil)))) (by decide +kernel)
private theorem p377171 : Nat.Prime 377171 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (37717, 1)]) (.cons p2 (.cons p5 (.cons p37717 .nil))) (by decide +kernel)
private theorem p4612801331 : Nat.Prime 4612801331 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (1223, 1), (377171, 1)]) (.cons p2 (.cons p5 (.cons p1223 (.cons p377171 .nil)))) (by decide +kernel)
private theorem p9225602663 : Nat.Prime 9225602663 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (4612801331, 1)]) (.cons p2 (.cons p4612801331 .nil)) (by decide +kernel)
private theorem row24011 : Covered 24011 24012 :=
  one (certified_pair (j:=24011) (d:=165) p9225602333 p9225602663 (by decide +kernel))
private theorem p403391 : Nat.Prime 403391 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (13, 1), (29, 1), (107, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p29 (.cons p107 .nil))))) (by decide +kernel)
private theorem p806783 : Nat.Prime 806783 :=
  certified_prime (a:=5) (f:=[(2, 1), (403391, 1)]) (.cons p2 (.cons p403391 .nil)) (by decide +kernel)
private theorem p9226370389 : Nat.Prime 9226370389 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 2), (3, 1), (953, 1), (806783, 1)]) (.cons p2 (.cons p3 (.cons p953 (.cons p806783 .nil)))) (by decide +kernel)
private theorem p4036033 : Nat.Prime 4036033 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 2), (7, 2), (11, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p13 .nil))))) (by decide +kernel)
private theorem p9226371439 : Nat.Prime 9226371439 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (127, 1), (4036033, 1)]) (.cons p2 (.cons p3 (.cons p127 (.cons p4036033 .nil)))) (by decide +kernel)
private theorem row24012 : Covered 24012 24013 :=
  one (certified_pair (j:=24012) (d:=525) p9226370389 p9226371439 (by decide +kernel))
private theorem p4801 : Nat.Prime 4801 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 1), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p7489561 : Nat.Prime 7489561 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 1), (5, 1), (13, 1), (4801, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p4801 .nil))))) (by decide +kernel)
private theorem p659081369 : Nat.Prime 659081369 :=
  certified_prime (a:=6) (f:=[(2, 3), (11, 1), (7489561, 1)]) (.cons p2 (.cons p11 (.cons p7489561 .nil))) (by decide +kernel)
private theorem p9227139167 : Nat.Prime 9227139167 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 1), (659081369, 1)]) (.cons p2 (.cons p7 (.cons p659081369 .nil))) (by decide +kernel)
private theorem p1663147 : Nat.Prime 1663147 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (19, 1), (1621, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p1621 .nil)))) (by decide +kernel)
private theorem p9227139557 : Nat.Prime 9227139557 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (19, 1), (73, 1), (1663147, 1)]) (.cons p2 (.cons p19 (.cons p73 (.cons p1663147 .nil)))) (by decide +kernel)
private theorem row24013 : Covered 24013 24014 :=
  one (certified_pair (j:=24013) (d:=195) p9227139167 p9227139557 (by decide +kernel))
private theorem p6131 : Nat.Prime 6131 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (613, 1)]) (.cons p2 (.cons p5 (.cons p613 .nil))) (by decide +kernel)
private theorem p12263 : Nat.Prime 12263 :=
  certified_prime (a:=5) (f:=[(2, 1), (6131, 1)]) (.cons p2 (.cons p6131 .nil)) (by decide +kernel)
private theorem p184558151 : Nat.Prime 184558151 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (7, 1), (43, 1), (12263, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p43 (.cons p12263 .nil))))) (by decide +kernel)
private theorem p9227907551 : Nat.Prime 9227907551 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 2), (184558151, 1)]) (.cons p2 (.cons p5 (.cons p184558151 .nil))) (by decide +kernel)
private theorem p177337 : Nat.Prime 177337 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (821, 1)]) (.cons p2 (.cons p3 (.cons p821 .nil))) (by decide +kernel)
private theorem p9227908133 : Nat.Prime 9227908133 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (13009, 1), (177337, 1)]) (.cons p2 (.cons p13009 (.cons p177337 .nil))) (by decide +kernel)
private theorem row24014 : Covered 24014 24015 :=
  one (certified_pair (j:=24014) (d:=291) p9227907551 p9227908133 (by decide +kernel))
private theorem p384528169 : Nat.Prime 384528169 :=
  certified_prime (a:=19) (f:=[(2, 3), (3, 3), (17, 1), (23, 1), (29, 1), (157, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p23 (.cons p29 (.cons p157 .nil)))))) (by decide +kernel)
private theorem p9228676057 : Nat.Prime 9228676057 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 3), (3, 1), (384528169, 1)]) (.cons p2 (.cons p3 (.cons p384528169 .nil))) (by decide +kernel)
private theorem p8011 : Nat.Prime 8011 :=
  certified_prime (a:=14) (f:=[(2, 1), (3, 2), (5, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p89 .nil)))) (by decide +kernel)
private theorem p2050817 : Nat.Prime 2050817 :=
  certified_prime (a:=3) (f:=[(2, 8), (8011, 1)]) (.cons p2 (.cons p8011 .nil)) (by decide +kernel)
private theorem p61524511 : Nat.Prime 61524511 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (2050817, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2050817 .nil)))) (by decide +kernel)
private theorem p9228676651 : Nat.Prime 9228676651 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (61524511, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p61524511 .nil)))) (by decide +kernel)
private theorem row24015 : Covered 24015 24016 :=
  one (certified_pair (j:=24015) (d:=297) p9228676057 p9228676651 (by decide +kernel))
private theorem p6113 : Nat.Prime 6113 :=
  certified_prime (a:=3) (f:=[(2, 5), (191, 1)]) (.cons p2 (.cons p191 .nil)) (by decide +kernel)
private theorem p754903 : Nat.Prime 754903 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (17, 1), (2467, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p2467 .nil)))) (by decide +kernel)
private theorem p9229444079 : Nat.Prime 9229444079 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (6113, 1), (754903, 1)]) (.cons p2 (.cons p6113 (.cons p754903 .nil))) (by decide +kernel)
private theorem p5419 : Nat.Prime 5419 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p43 .nil)))) (by decide +kernel)
private theorem p425791 : Nat.Prime 425791 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (5, 1), (19, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p83 .nil))))) (by decide +kernel)
private theorem p9229445717 : Nat.Prime 9229445717 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5419, 1), (425791, 1)]) (.cons p2 (.cons p5419 (.cons p425791 .nil))) (by decide +kernel)
private theorem row24016 : Covered 24016 24017 :=
  one (certified_pair (j:=24016) (d:=819) p9229444079 p9229445717 (by decide +kernel))
private theorem p9230213441 : Nat.Prime 9230213441 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 6), (5, 1), (7, 1), (47, 1), (73, 1), (1201, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p47 (.cons p73 (.cons p1201 .nil)))))) (by decide +kernel)
private theorem p1677001 : Nat.Prime 1677001 :=
  certified_prime (a:=37) (f:=[(2, 3), (3, 1), (5, 3), (13, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p43 .nil))))) (by decide +kernel)
private theorem p4615106753 : Nat.Prime 4615106753 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 6), (43, 1), (1677001, 1)]) (.cons p2 (.cons p43 (.cons p1677001 .nil))) (by decide +kernel)
private theorem p9230213507 : Nat.Prime 9230213507 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (4615106753, 1)]) (.cons p2 (.cons p4615106753 .nil)) (by decide +kernel)
private theorem row24017 : Covered 24017 24018 :=
  one (certified_pair (j:=24017) (d:=33) p9230213441 p9230213507 (by decide +kernel))
private theorem p2039 : Nat.Prime 2039 :=
  certified_prime (a:=7) (f:=[(2, 1), (1019, 1)]) (.cons p2 (.cons p1019 .nil)) (by decide +kernel)
private theorem p150907 : Nat.Prime 150907 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (3593, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p3593 .nil)))) (by decide +kernel)
private theorem p9230981191 : Nat.Prime 9230981191 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (2039, 1), (150907, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2039 (.cons p150907 .nil))))) (by decide +kernel)
private theorem p5441 : Nat.Prime 5441 :=
  certified_prime (a:=3) (f:=[(2, 6), (5, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p17 .nil))) (by decide +kernel)
private theorem p7069 : Nat.Prime 7069 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (19, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p31 .nil)))) (by decide +kernel)
private theorem p769248581 : Nat.Prime 769248581 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (5441, 1), (7069, 1)]) (.cons p2 (.cons p5 (.cons p5441 (.cons p7069 .nil)))) (by decide +kernel)
private theorem p9230982973 : Nat.Prime 9230982973 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (769248581, 1)]) (.cons p2 (.cons p3 (.cons p769248581 .nil))) (by decide +kernel)
private theorem row24018 : Covered 24018 24019 :=
  one (certified_pair (j:=24018) (d:=891) p9230981191 p9230982973 (by decide +kernel))
private theorem p13001 : Nat.Prime 13001 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 3), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p115396877 : Nat.Prime 115396877 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (317, 1), (13001, 1)]) (.cons p2 (.cons p7 (.cons p317 (.cons p13001 .nil)))) (by decide +kernel)
private theorem p9231750161 : Nat.Prime 9231750161 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 4), (5, 1), (115396877, 1)]) (.cons p2 (.cons p5 (.cons p115396877 .nil))) (by decide +kernel)
private theorem p11681 : Nat.Prime 11681 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (73, 1)]) (.cons p2 (.cons p5 (.cons p73 .nil))) (by decide +kernel)
private theorem p9231751283 : Nat.Prime 9231751283 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (13, 1), (113, 1), (269, 1), (11681, 1)]) (.cons p2 (.cons p13 (.cons p113 (.cons p269 (.cons p11681 .nil))))) (by decide +kernel)
private theorem row24019 : Covered 24019 24020 :=
  one (certified_pair (j:=24019) (d:=561) p9231750161 p9231751283 (by decide +kernel))
private theorem p6089 : Nat.Prime 6089 :=
  certified_prime (a:=3) (f:=[(2, 3), (761, 1)]) (.cons p2 (.cons p761 .nil)) (by decide +kernel)
private theorem p9232519319 : Nat.Prime 9232519319 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (11, 1), (41, 3), (6089, 1)]) (.cons p2 (.cons p11 (.cons p41 (.cons p6089 .nil)))) (by decide +kernel)
private theorem p1667 : Nat.Prime 1667 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (17, 1)]) (.cons p2 (.cons p7 (.cons p17 .nil))) (by decide +kernel)
private theorem p1384601 : Nat.Prime 1384601 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (7, 1), (23, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p23 (.cons p43 .nil))))) (by decide +kernel)
private theorem p9232519469 : Nat.Prime 9232519469 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (1667, 1), (1384601, 1)]) (.cons p2 (.cons p1667 (.cons p1384601 .nil))) (by decide +kernel)
private theorem row24020 : Covered 24020 24021 :=
  one (certified_pair (j:=24020) (d:=75) p9232519319 p9232519469 (by decide +kernel))
private theorem p69949151 : Nat.Prime 69949151 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 2), (421, 1), (3323, 1)]) (.cons p2 (.cons p5 (.cons p421 (.cons p3323 .nil)))) (by decide +kernel)
private theorem p9233287933 : Nat.Prime 9233287933 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 2), (3, 1), (11, 1), (69949151, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p69949151 .nil)))) (by decide +kernel)
private theorem p1084483 : Nat.Prime 1084483 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (7, 1), (19, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p151 .nil))))) (by decide +kernel)
private theorem p9233288263 : Nat.Prime 9233288263 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (11, 1), (43, 1), (1084483, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p43 (.cons p1084483 .nil))))) (by decide +kernel)
private theorem row24021 : Covered 24021 24022 :=
  one (certified_pair (j:=24021) (d:=165) p9233287933 p9233288263 (by decide +kernel))
private theorem p6229 : Nat.Prime 6229 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (173, 1)]) (.cons p2 (.cons p3 (.cons p173 .nil))) (by decide +kernel)
private theorem p148243 : Nat.Prime 148243 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (31, 1), (797, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p797 .nil)))) (by decide +kernel)
private theorem p9234056471 : Nat.Prime 9234056471 :=
  certified_prime_with_fuel (fuel:=34) (a:=17) (f:=[(2, 1), (5, 1), (6229, 1), (148243, 1)]) (.cons p2 (.cons p5 (.cons p6229 (.cons p148243 .nil)))) (by decide +kernel)
private theorem p429971 : Nat.Prime 429971 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (19, 1), (31, 1), (73, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p31 (.cons p73 .nil))))) (by decide +kernel)
private theorem p9234057197 : Nat.Prime 9234057197 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (13, 1), (59, 1), (429971, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p59 (.cons p429971 .nil))))) (by decide +kernel)
private theorem row24022 : Covered 24022 24023 :=
  one (certified_pair (j:=24022) (d:=363) p9234056471 p9234057197 (by decide +kernel))
private theorem p142733 : Nat.Prime 142733 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (2099, 1)]) (.cons p2 (.cons p17 (.cons p2099 .nil))) (by decide +kernel)
private theorem p9234825101 : Nat.Prime 9234825101 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 2), (647, 1), (142733, 1)]) (.cons p2 (.cons p5 (.cons p647 (.cons p142733 .nil)))) (by decide +kernel)
private theorem p43153393 : Nat.Prime 43153393 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (29, 2), (1069, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p1069 .nil)))) (by decide +kernel)
private theorem p9234826103 : Nat.Prime 9234826103 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (107, 1), (43153393, 1)]) (.cons p2 (.cons p107 (.cons p43153393 .nil))) (by decide +kernel)
private theorem row24023 : Covered 24023 24024 :=
  one (certified_pair (j:=24023) (d:=501) p9234825101 p9234826103 (by decide +kernel))
private theorem p63313 : Nat.Prime 63313 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (1319, 1)]) (.cons p2 (.cons p3 (.cons p1319 .nil))) (by decide +kernel)
private theorem p9235593937 : Nat.Prime 9235593937 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 4), (3, 2), (1013, 1), (63313, 1)]) (.cons p2 (.cons p3 (.cons p1013 (.cons p63313 .nil)))) (by decide +kernel)
private theorem p8504231 : Nat.Prime 8504231 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (7, 1), (31, 1), (3919, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p31 (.cons p3919 .nil))))) (by decide +kernel)
private theorem p9235594867 : Nat.Prime 9235594867 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (181, 1), (8504231, 1)]) (.cons p2 (.cons p3 (.cons p181 (.cons p8504231 .nil)))) (by decide +kernel)
private theorem row24024 : Covered 24024 24025 :=
  one (certified_pair (j:=24024) (d:=465) p9235593937 p9235594867 (by decide +kernel))
private theorem p7451 : Nat.Prime 7451 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (149, 1)]) (.cons p2 (.cons p5 (.cons p149 .nil))) (by decide +kernel)
private theorem p89413 : Nat.Prime 89413 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7451, 1)]) (.cons p2 (.cons p3 (.cons p7451 .nil))) (by decide +kernel)
private theorem p9236362901 : Nat.Prime 9236362901 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 2), (1033, 1), (89413, 1)]) (.cons p2 (.cons p5 (.cons p1033 (.cons p89413 .nil)))) (by decide +kernel)
private theorem p6547 : Nat.Prime 6547 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1091, 1)]) (.cons p2 (.cons p3 (.cons p1091 .nil))) (by decide +kernel)
private theorem p176347 : Nat.Prime 176347 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (97, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p97 (.cons p101 .nil)))) (by decide +kernel)
private theorem p705389 : Nat.Prime 705389 :=
  certified_prime (a:=2) (f:=[(2, 2), (176347, 1)]) (.cons p2 (.cons p176347 .nil)) (by decide +kernel)
private theorem p9236363567 : Nat.Prime 9236363567 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (6547, 1), (705389, 1)]) (.cons p2 (.cons p6547 (.cons p705389 .nil))) (by decide +kernel)
private theorem row24025 : Covered 24025 24026 :=
  one (certified_pair (j:=24025) (d:=333) p9236362901 p9236363567 (by decide +kernel))
private theorem p8663 : Nat.Prime 8663 :=
  certified_prime (a:=5) (f:=[(2, 1), (61, 1), (71, 1)]) (.cons p2 (.cons p61 (.cons p71 .nil))) (by decide +kernel)
private theorem p9237131663 : Nat.Prime 9237131663 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (11, 1), (17, 1), (2851, 1), (8663, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p2851 (.cons p8663 .nil))))) (by decide +kernel)
private theorem p16183 : Nat.Prime 16183 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (29, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p31 .nil)))) (by decide +kernel)
private theorem p1650667 : Nat.Prime 1650667 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (16183, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p16183 .nil)))) (by decide +kernel)
private theorem p9237132533 : Nat.Prime 9237132533 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (1399, 1), (1650667, 1)]) (.cons p2 (.cons p1399 (.cons p1650667 .nil))) (by decide +kernel)
private theorem row24026 : Covered 24026 24027 :=
  one (certified_pair (j:=24026) (d:=435) p9237131663 p9237132533 (by decide +kernel))
private theorem p29191 : Nat.Prime 29191 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p139 .nil))))) (by decide +kernel)
private theorem p384912527 : Nat.Prime 384912527 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (347, 1), (29191, 1)]) (.cons p2 (.cons p19 (.cons p347 (.cons p29191 .nil)))) (by decide +kernel)
private theorem p9237900649 : Nat.Prime 9237900649 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 3), (3, 1), (384912527, 1)]) (.cons p2 (.cons p3 (.cons p384912527 .nil))) (by decide +kernel)
private theorem p2949521 : Nat.Prime 2949521 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (7, 1), (23, 1), (229, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p23 (.cons p229 .nil))))) (by decide +kernel)
private theorem p5899043 : Nat.Prime 5899043 :=
  certified_prime (a:=2) (f:=[(2, 1), (2949521, 1)]) (.cons p2 (.cons p2949521 .nil)) (by decide +kernel)
private theorem p9237901339 : Nat.Prime 9237901339 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 3), (29, 1), (5899043, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p5899043 .nil)))) (by decide +kernel)
private theorem row24027 : Covered 24027 24028 :=
  one (certified_pair (j:=24027) (d:=345) p9237900649 p9237901339 (by decide +kernel))
private theorem p9238669721 : Nat.Prime 9238669721 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 1), (7, 2), (17, 1), (179, 1), (1549, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 (.cons p179 (.cons p1549 .nil)))))) (by decide +kernel)
private theorem p9238670123 : Nat.Prime 9238670123 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (11, 1), (199, 1), (223, 1), (9463, 1)]) (.cons p2 (.cons p11 (.cons p199 (.cons p223 (.cons p9463 .nil))))) (by decide +kernel)
private theorem row24028 : Covered 24028 24029 :=
  one (certified_pair (j:=24028) (d:=201) p9238669721 p9238670123 (by decide +kernel))
private theorem p1358741 : Nat.Prime 1358741 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (41, 1), (1657, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p1657 .nil)))) (by decide +kernel)
private theorem p9239438801 : Nat.Prime 9239438801 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (5, 2), (17, 1), (1358741, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p1358741 .nil)))) (by decide +kernel)
private theorem p9239438963 : Nat.Prime 9239438963 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (13, 1), (397, 1), (439, 1), (2039, 1)]) (.cons p2 (.cons p13 (.cons p397 (.cons p439 (.cons p2039 .nil))))) (by decide +kernel)
private theorem row24029 : Covered 24029 24030 :=
  one (certified_pair (j:=24029) (d:=81) p9239438801 p9239438963 (by decide +kernel))
private theorem p592321 : Nat.Prime 592321 :=
  certified_prime (a:=13) (f:=[(2, 6), (3, 1), (5, 1), (617, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p617 .nil)))) (by decide +kernel)
private theorem p770017301 : Nat.Prime 770017301 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (13, 1), (592321, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p592321 .nil)))) (by decide +kernel)
private theorem p1540034603 : Nat.Prime 1540034603 :=
  certified_prime (a:=2) (f:=[(2, 1), (770017301, 1)]) (.cons p2 (.cons p770017301 .nil)) (by decide +kernel)
private theorem p9240207619 : Nat.Prime 9240207619 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (3, 1), (1540034603, 1)]) (.cons p2 (.cons p3 (.cons p1540034603 .nil))) (by decide +kernel)
private theorem p4010507 : Nat.Prime 4010507 :=
  certified_prime (a:=2) (f:=[(2, 1), (61, 1), (71, 1), (463, 1)]) (.cons p2 (.cons p61 (.cons p71 (.cons p463 .nil)))) (by decide +kernel)
private theorem p9240208129 : Nat.Prime 9240208129 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 8), (3, 2), (4010507, 1)]) (.cons p2 (.cons p3 (.cons p4010507 .nil))) (by decide +kernel)
private theorem row24030 : Covered 24030 24031 :=
  one (certified_pair (j:=24030) (d:=255) p9240207619 p9240208129 (by decide +kernel))
private theorem p2027 : Nat.Prime 2027 :=
  certified_prime (a:=2) (f:=[(2, 1), (1013, 1)]) (.cons p2 (.cons p1013 .nil)) (by decide +kernel)
private theorem p721613 : Nat.Prime 721613 :=
  certified_prime (a:=2) (f:=[(2, 2), (89, 1), (2027, 1)]) (.cons p2 (.cons p89 (.cons p2027 .nil))) (by decide +kernel)
private theorem p9240976079 : Nat.Prime 9240976079 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (19, 1), (337, 1), (721613, 1)]) (.cons p2 (.cons p19 (.cons p337 (.cons p721613 .nil)))) (by decide +kernel)
private theorem p2521 : Nat.Prime 2521 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 2), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p79663601 : Nat.Prime 79663601 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 2), (79, 1), (2521, 1)]) (.cons p2 (.cons p5 (.cons p79 (.cons p2521 .nil)))) (by decide +kernel)
private theorem p9240977717 : Nat.Prime 9240977717 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (29, 1), (79663601, 1)]) (.cons p2 (.cons p29 (.cons p79663601 .nil))) (by decide +kernel)
private theorem row24031 : Covered 24031 24032 :=
  one (certified_pair (j:=24031) (d:=819) p9240976079 p9240977717 (by decide +kernel))
private theorem p3101257 : Nat.Prime 3101257 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (19, 1), (2267, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p2267 .nil)))) (by decide +kernel)
private theorem p9241745861 : Nat.Prime 9241745861 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (149, 1), (3101257, 1)]) (.cons p2 (.cons p5 (.cons p149 (.cons p3101257 .nil)))) (by decide +kernel)
private theorem p355451771 : Nat.Prime 355451771 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (3313, 1), (10729, 1)]) (.cons p2 (.cons p5 (.cons p3313 (.cons p10729 .nil)))) (by decide +kernel)
private theorem p9241746047 : Nat.Prime 9241746047 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (13, 1), (355451771, 1)]) (.cons p2 (.cons p13 (.cons p355451771 .nil))) (by decide +kernel)
private theorem row24032 : Covered 24032 24033 :=
  one (certified_pair (j:=24032) (d:=93) p9241745861 p9241746047 (by decide +kernel))
private theorem p19861 : Nat.Prime 19861 :=
  certified_prime (a:=11) (f:=[(2, 2), (3, 1), (5, 1), (331, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p331 .nil)))) (by decide +kernel)
private theorem p9242514961 : Nat.Prime 9242514961 :=
  certified_prime_with_fuel (fuel:=34) (a:=17) (f:=[(2, 4), (3, 1), (5, 1), (7, 1), (277, 1), (19861, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p277 (.cons p19861 .nil)))))) (by decide +kernel)
private theorem p13417 : Nat.Prime 13417 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (13, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p43 .nil)))) (by decide +kernel)
private theorem p9242515123 : Nat.Prime 9242515123 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (3, 1), (29, 1), (37, 1), (107, 1), (13417, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p37 (.cons p107 (.cons p13417 .nil)))))) (by decide +kernel)
private theorem row24033 : Covered 24033 24034 :=
  one (certified_pair (j:=24033) (d:=81) p9242514961 p9242515123 (by decide +kernel))
private theorem p267611 : Nat.Prime 267611 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (3823, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p3823 .nil)))) (by decide +kernel)
private theorem p4621641971 : Nat.Prime 4621641971 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (157, 1), (267611, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p157 (.cons p267611 .nil))))) (by decide +kernel)
private theorem p9243283943 : Nat.Prime 9243283943 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (4621641971, 1)]) (.cons p2 (.cons p4621641971 .nil)) (by decide +kernel)
private theorem p6101 : Nat.Prime 6101 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (61, 1)]) (.cons p2 (.cons p5 (.cons p61 .nil))) (by decide +kernel)
private theorem p12203 : Nat.Prime 12203 :=
  certified_prime (a:=2) (f:=[(2, 1), (6101, 1)]) (.cons p2 (.cons p6101 .nil)) (by decide +kernel)
private theorem p9243284381 : Nat.Prime 9243284381 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 2), (5, 1), (11, 2), (313, 1), (12203, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p313 (.cons p12203 .nil))))) (by decide +kernel)
private theorem row24034 : Covered 24034 24035 :=
  one (certified_pair (j:=24034) (d:=219) p9243283943 p9243284381 (by decide +kernel))
private theorem p24049 : Nat.Prime 24049 :=
  certified_prime (a:=19) (f:=[(2, 4), (3, 2), (167, 1)]) (.cons p2 (.cons p3 (.cons p167 .nil))) (by decide +kernel)
private theorem p4040233 : Nat.Prime 4040233 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (7, 1), (24049, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p24049 .nil)))) (by decide +kernel)
private theorem p88885127 : Nat.Prime 88885127 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (4040233, 1)]) (.cons p2 (.cons p11 (.cons p4040233 .nil))) (by decide +kernel)
private theorem p9244053209 : Nat.Prime 9244053209 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (13, 1), (88885127, 1)]) (.cons p2 (.cons p13 (.cons p88885127 .nil))) (by decide +kernel)
private theorem p725479 : Nat.Prime 725479 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (71, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p71 (.cons p131 .nil))))) (by decide +kernel)
private theorem p9244053419 : Nat.Prime 9244053419 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (23, 1), (277, 1), (725479, 1)]) (.cons p2 (.cons p23 (.cons p277 (.cons p725479 .nil)))) (by decide +kernel)
private theorem row24035 : Covered 24035 24036 :=
  one (certified_pair (j:=24035) (d:=105) p9244053209 p9244053419 (by decide +kernel))
private theorem p571939 : Nat.Prime 571939 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (19, 1), (29, 1), (173, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p29 (.cons p173 .nil))))) (by decide +kernel)
private theorem p9244821997 : Nat.Prime 9244821997 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 2), (449, 1), (571939, 1)]) (.cons p2 (.cons p3 (.cons p449 (.cons p571939 .nil)))) (by decide +kernel)
private theorem p247201 : Nat.Prime 247201 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (5, 2), (103, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p103 .nil)))) (by decide +kernel)
private theorem p9244822999 : Nat.Prime 9244822999 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (23, 1), (271, 1), (247201, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p271 (.cons p247201 .nil))))) (by decide +kernel)
private theorem row24036 : Covered 24036 24037 :=
  one (certified_pair (j:=24036) (d:=501) p9244821997 p9244822999 (by decide +kernel))
private theorem p203809 : Nat.Prime 203809 :=
  certified_prime (a:=13) (f:=[(2, 5), (3, 1), (11, 1), (193, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p193 .nil)))) (by decide +kernel)
private theorem p9245591477 : Nat.Prime 9245591477 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (11, 1), (1031, 1), (203809, 1)]) (.cons p2 (.cons p11 (.cons p1031 (.cons p203809 .nil)))) (by decide +kernel)
private theorem p9245591951 : Nat.Prime 9245591951 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 1), (5, 2), (7, 2), (17, 1), (139, 1), (1597, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 (.cons p139 (.cons p1597 .nil)))))) (by decide +kernel)
private theorem row24037 : Covered 24037 24038 :=
  one (certified_pair (j:=24037) (d:=237) p9245591477 p9245591951 (by decide +kernel))
private theorem p11557951 : Nat.Prime 11557951 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (29, 1), (2657, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p2657 .nil))))) (by decide +kernel)
private theorem p115579511 : Nat.Prime 115579511 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (11557951, 1)]) (.cons p2 (.cons p5 (.cons p11557951 .nil))) (by decide +kernel)
private theorem p9246360881 : Nat.Prime 9246360881 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (5, 1), (115579511, 1)]) (.cons p2 (.cons p5 (.cons p115579511 .nil))) (by decide +kernel)
private theorem p98365543 : Nat.Prime 98365543 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (11, 1), (31, 1), (131, 1), (367, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p31 (.cons p131 (.cons p367 .nil)))))) (by decide +kernel)
private theorem p9246361043 : Nat.Prime 9246361043 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (47, 1), (98365543, 1)]) (.cons p2 (.cons p47 (.cons p98365543 .nil))) (by decide +kernel)
private theorem row24038 : Covered 24038 24039 :=
  one (certified_pair (j:=24038) (d:=81) p9246360881 p9246361043 (by decide +kernel))
private theorem p2848777 : Nat.Prime 2848777 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (7, 1), (31, 1), (547, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 (.cons p547 .nil))))) (by decide +kernel)
private theorem p9247130143 : Nat.Prime 9247130143 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (541, 1), (2848777, 1)]) (.cons p2 (.cons p3 (.cons p541 (.cons p2848777 .nil)))) (by decide +kernel)
private theorem p19853 : Nat.Prime 19853 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (709, 1)]) (.cons p2 (.cons p7 (.cons p709 .nil))) (by decide +kernel)
private theorem p9247130341 : Nat.Prime 9247130341 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (1109, 1), (19853, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p1109 (.cons p19853 .nil)))))) (by decide +kernel)
private theorem row24039 : Covered 24039 24040 :=
  one (certified_pair (j:=24039) (d:=99) p9247130143 p9247130341 (by decide +kernel))
private theorem p11321 : Nat.Prime 11321 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (283, 1)]) (.cons p2 (.cons p5 (.cons p283 .nil))) (by decide +kernel)
private theorem p22643 : Nat.Prime 22643 :=
  certified_prime (a:=2) (f:=[(2, 1), (11321, 1)]) (.cons p2 (.cons p11321 .nil)) (by decide +kernel)
private theorem p29173 : Nat.Prime 29173 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (13, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p17 .nil))))) (by decide +kernel)
private theorem p9247899347 : Nat.Prime 9247899347 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (22643, 1), (29173, 1)]) (.cons p2 (.cons p7 (.cons p22643 (.cons p29173 .nil)))) (by decide +kernel)
private theorem p10508977 : Nat.Prime 10508977 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 2), (19, 1), (23, 1), (167, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p23 (.cons p167 .nil))))) (by decide +kernel)
private theorem p9247899761 : Nat.Prime 9247899761 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 4), (5, 1), (11, 1), (10508977, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p10508977 .nil)))) (by decide +kernel)
private theorem row24040 : Covered 24040 24041 :=
  one (certified_pair (j:=24040) (d:=207) p9247899347 p9247899761 (by decide +kernel))
private theorem p462433441 : Nat.Prime 462433441 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 1), (5, 1), (7, 1), (229, 1), (601, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p229 (.cons p601 .nil)))))) (by decide +kernel)
private theorem p4624334411 : Nat.Prime 4624334411 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (462433441, 1)]) (.cons p2 (.cons p5 (.cons p462433441 .nil))) (by decide +kernel)
private theorem p9248668823 : Nat.Prime 9248668823 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (4624334411, 1)]) (.cons p2 (.cons p4624334411 .nil)) (by decide +kernel)
private theorem p2857 : Nat.Prime 2857 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p19739 : Nat.Prime 19739 :=
  certified_prime (a:=2) (f:=[(2, 1), (71, 1), (139, 1)]) (.cons p2 (.cons p71 (.cons p139 .nil))) (by decide +kernel)
private theorem p9248668973 : Nat.Prime 9248668973 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (41, 1), (2857, 1), (19739, 1)]) (.cons p2 (.cons p41 (.cons p2857 (.cons p19739 .nil)))) (by decide +kernel)
private theorem row24041 : Covered 24041 24042 :=
  one (certified_pair (j:=24041) (d:=75) p9248668823 p9248668973 (by decide +kernel))
private theorem p9249438157 : Nat.Prime 9249438157 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (7, 3), (1447, 1), (1553, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1447 (.cons p1553 .nil))))) (by decide +kernel)
private theorem p91733 : Nat.Prime 91733 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (19, 1), (71, 1)]) (.cons p2 (.cons p17 (.cons p19 (.cons p71 .nil)))) (by decide +kernel)
private theorem p9249438391 : Nat.Prime 9249438391 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 1), (3, 1), (5, 1), (3361, 1), (91733, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p3361 (.cons p91733 .nil))))) (by decide +kernel)
private theorem row24042 : Covered 24042 24043 :=
  one (certified_pair (j:=24042) (d:=117) p9249438157 p9249438391 (by decide +kernel))
private theorem p10054573 : Nat.Prime 10054573 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (19, 2), (211, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p19 (.cons p211 .nil))))) (by decide +kernel)
private theorem p40218293 : Nat.Prime 40218293 :=
  certified_prime (a:=2) (f:=[(2, 2), (10054573, 1)]) (.cons p2 (.cons p10054573 .nil)) (by decide +kernel)
private theorem p9250207391 : Nat.Prime 9250207391 :=
  certified_prime_with_fuel (fuel:=34) (a:=19) (f:=[(2, 1), (5, 1), (23, 1), (40218293, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p40218293 .nil)))) (by decide +kernel)
private theorem p7193 : Nat.Prime 7193 :=
  certified_prime (a:=3) (f:=[(2, 3), (29, 1), (31, 1)]) (.cons p2 (.cons p29 (.cons p31 .nil))) (by decide +kernel)
private theorem p14387 : Nat.Prime 14387 :=
  certified_prime (a:=2) (f:=[(2, 1), (7193, 1)]) (.cons p2 (.cons p7193 .nil)) (by decide +kernel)
private theorem p5023 : Nat.Prime 5023 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p80369 : Nat.Prime 80369 :=
  certified_prime (a:=3) (f:=[(2, 4), (5023, 1)]) (.cons p2 (.cons p5023 .nil)) (by decide +kernel)
private theorem p160739 : Nat.Prime 160739 :=
  certified_prime (a:=2) (f:=[(2, 1), (80369, 1)]) (.cons p2 (.cons p80369 .nil)) (by decide +kernel)
private theorem p9250207973 : Nat.Prime 9250207973 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (14387, 1), (160739, 1)]) (.cons p2 (.cons p14387 (.cons p160739 .nil))) (by decide +kernel)
private theorem row24043 : Covered 24043 24044 :=
  one (certified_pair (j:=24043) (d:=291) p9250207391 p9250207973 (by decide +kernel))
private theorem p68963 : Nat.Prime 68963 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 2), (41, 1)]) (.cons p2 (.cons p29 (.cons p41 .nil))) (by decide +kernel)
private theorem p2206817 : Nat.Prime 2206817 :=
  certified_prime (a:=3) (f:=[(2, 5), (68963, 1)]) (.cons p2 (.cons p68963 .nil)) (by decide +kernel)
private theorem p1156372109 : Nat.Prime 1156372109 :=
  certified_prime (a:=2) (f:=[(2, 2), (131, 1), (2206817, 1)]) (.cons p2 (.cons p131 (.cons p2206817 .nil))) (by decide +kernel)
private theorem p9250976873 : Nat.Prime 9250976873 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (1156372109, 1)]) (.cons p2 (.cons p1156372109 .nil)) (by decide +kernel)
private theorem p2330221 : Nat.Prime 2330221 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (71, 1), (547, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p71 (.cons p547 .nil))))) (by decide +kernel)
private theorem p9250977371 : Nat.Prime 9250977371 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (397, 1), (2330221, 1)]) (.cons p2 (.cons p5 (.cons p397 (.cons p2330221 .nil)))) (by decide +kernel)
private theorem row24044 : Covered 24044 24045 :=
  one (certified_pair (j:=24044) (d:=249) p9250976873 p9250977371 (by decide +kernel))
private theorem p17107 : Nat.Prime 17107 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (2851, 1)]) (.cons p2 (.cons p3 (.cons p2851 .nil))) (by decide +kernel)
private theorem p1300133 : Nat.Prime 1300133 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (17107, 1)]) (.cons p2 (.cons p19 (.cons p17107 .nil))) (by decide +kernel)
private theorem p9251746429 : Nat.Prime 9251746429 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (593, 1), (1300133, 1)]) (.cons p2 (.cons p3 (.cons p593 (.cons p1300133 .nil)))) (by decide +kernel)
private theorem p86239 : Nat.Prime 86239 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (1597, 1)]) (.cons p2 (.cons p3 (.cons p1597 .nil))) (by decide +kernel)
private theorem p344957 : Nat.Prime 344957 :=
  certified_prime (a:=2) (f:=[(2, 2), (86239, 1)]) (.cons p2 (.cons p86239 .nil)) (by decide +kernel)
private theorem p513985931 : Nat.Prime 513985931 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (149, 1), (344957, 1)]) (.cons p2 (.cons p5 (.cons p149 (.cons p344957 .nil)))) (by decide +kernel)
private theorem p9251746759 : Nat.Prime 9251746759 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (513985931, 1)]) (.cons p2 (.cons p3 (.cons p513985931 .nil))) (by decide +kernel)
private theorem row24045 : Covered 24045 24046 :=
  one (certified_pair (j:=24045) (d:=165) p9251746429 p9251746759 (by decide +kernel))
private theorem p4626257969 : Nat.Prime 4626257969 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (31, 1), (59, 1), (113, 1), (1399, 1)]) (.cons p2 (.cons p31 (.cons p59 (.cons p113 (.cons p1399 .nil))))) (by decide +kernel)
private theorem p9252515939 : Nat.Prime 9252515939 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (4626257969, 1)]) (.cons p2 (.cons p4626257969 .nil)) (by decide +kernel)
private theorem p6067 : Nat.Prime 6067 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (337, 1)]) (.cons p2 (.cons p3 (.cons p337 .nil))) (by decide +kernel)
private theorem p6151939 : Nat.Prime 6151939 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (13, 2), (6067, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p6067 .nil)))) (by decide +kernel)
private theorem p9252516257 : Nat.Prime 9252516257 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (47, 1), (6151939, 1)]) (.cons p2 (.cons p47 (.cons p6151939 .nil))) (by decide +kernel)
private theorem row24046 : Covered 24046 24047 :=
  one (certified_pair (j:=24046) (d:=159) p9252515939 p9252516257 (by decide +kernel))
private theorem p55009 : Nat.Prime 55009 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 2), (191, 1)]) (.cons p2 (.cons p3 (.cons p191 .nil))) (by decide +kernel)
private theorem p9253283927 : Nat.Prime 9253283927 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (151, 1), (557, 1), (55009, 1)]) (.cons p2 (.cons p151 (.cons p557 (.cons p55009 .nil)))) (by decide +kernel)
private theorem p79811 : Nat.Prime 79811 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (23, 1), (347, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p347 .nil)))) (by decide +kernel)
private theorem p9253287341 : Nat.Prime 9253287341 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 2), (5, 1), (11, 1), (17, 1), (31, 1), (79811, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p17 (.cons p31 (.cons p79811 .nil)))))) (by decide +kernel)
private theorem row24047 : Covered 24047 24048 :=
  one (certified_pair (j:=24047) (d:=1707) p9253283927 p9253287341 (by decide +kernel))
private theorem p1006751 : Nat.Prime 1006751 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 3), (4027, 1)]) (.cons p2 (.cons p5 (.cons p4027 .nil))) (by decide +kernel)
private theorem p9254055193 : Nat.Prime 9254055193 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 3), (3, 1), (383, 1), (1006751, 1)]) (.cons p2 (.cons p3 (.cons p383 (.cons p1006751 .nil)))) (by decide +kernel)
private theorem p9254055211 : Nat.Prime 9254055211 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (31, 2), (199, 1), (1613, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 (.cons p199 (.cons p1613 .nil)))))) (by decide +kernel)
private theorem row24048 : Covered 24048 24049 :=
  one (certified_pair (j:=24048) (d:=9) p9254055193 p9254055211 (by decide +kernel))
private theorem p21611 : Nat.Prime 21611 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (2161, 1)]) (.cons p2 (.cons p5 (.cons p2161 .nil))) (by decide +kernel)
private theorem p9254824307 : Nat.Prime 9254824307 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (13, 2), (181, 1), (21611, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p181 (.cons p21611 .nil))))) (by decide +kernel)
private theorem p500369 : Nat.Prime 500369 :=
  certified_prime (a:=3) (f:=[(2, 4), (11, 1), (2843, 1)]) (.cons p2 (.cons p11 (.cons p2843 .nil))) (by decide +kernel)
private theorem p34025093 : Nat.Prime 34025093 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (500369, 1)]) (.cons p2 (.cons p17 (.cons p500369 .nil))) (by decide +kernel)
private theorem p9254825297 : Nat.Prime 9254825297 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (17, 1), (34025093, 1)]) (.cons p2 (.cons p17 (.cons p34025093 .nil))) (by decide +kernel)
private theorem row24049 : Covered 24049 24050 :=
  one (certified_pair (j:=24049) (d:=495) p9254824307 p9254825297 (by decide +kernel))
private theorem p91249 : Nat.Prime 91249 :=
  certified_prime (a:=17) (f:=[(2, 4), (3, 1), (1901, 1)]) (.cons p2 (.cons p3 (.cons p1901 .nil))) (by decide +kernel)
private theorem p364997 : Nat.Prime 364997 :=
  certified_prime (a:=2) (f:=[(2, 2), (91249, 1)]) (.cons p2 (.cons p91249 .nil)) (by decide +kernel)
private theorem p9255593927 : Nat.Prime 9255593927 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (31, 1), (409, 1), (364997, 1)]) (.cons p2 (.cons p31 (.cons p409 (.cons p364997 .nil)))) (by decide +kernel)
private theorem p16193 : Nat.Prime 16193 :=
  certified_prime (a:=5) (f:=[(2, 6), (11, 1), (23, 1)]) (.cons p2 (.cons p11 (.cons p23 .nil))) (by decide +kernel)
private theorem p28579 : Nat.Prime 28579 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (433, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p433 .nil)))) (by decide +kernel)
private theorem p9255594941 : Nat.Prime 9255594941 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (16193, 1), (28579, 1)]) (.cons p2 (.cons p5 (.cons p16193 (.cons p28579 .nil)))) (by decide +kernel)
private theorem row24050 : Covered 24050 24051 :=
  one (certified_pair (j:=24050) (d:=507) p9255593927 p9255594941 (by decide +kernel))
private theorem p5653 : Nat.Prime 5653 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (157, 1)]) (.cons p2 (.cons p3 (.cons p157 .nil))) (by decide +kernel)
private theorem p1548923 : Nat.Prime 1548923 :=
  certified_prime (a:=2) (f:=[(2, 1), (137, 1), (5653, 1)]) (.cons p2 (.cons p137 (.cons p5653 .nil))) (by decide +kernel)
private theorem p9256363849 : Nat.Prime 9256363849 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 3), (3, 2), (83, 1), (1548923, 1)]) (.cons p2 (.cons p3 (.cons p83 (.cons p1548923 .nil)))) (by decide +kernel)
private theorem p9256364347 : Nat.Prime 9256364347 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (3, 1), (83, 1), (107, 1), (271, 1), (641, 1)]) (.cons p2 (.cons p3 (.cons p83 (.cons p107 (.cons p271 (.cons p641 .nil)))))) (by decide +kernel)
private theorem row24051 : Covered 24051 24052 :=
  one (certified_pair (j:=24051) (d:=249) p9256363849 p9256364347 (by decide +kernel))
private theorem p3822103 : Nat.Prime 3822103 :=
  certified_prime (a:=17) (f:=[(2, 1), (3, 2), (41, 1), (5179, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p5179 .nil)))) (by decide +kernel)
private theorem p9257133467 : Nat.Prime 9257133467 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (173, 1), (3822103, 1)]) (.cons p2 (.cons p7 (.cons p173 (.cons p3822103 .nil)))) (by decide +kernel)
private theorem p30853 : Nat.Prime 30853 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (857, 1)]) (.cons p2 (.cons p3 (.cons p857 .nil))) (by decide +kernel)
private theorem p9257134121 : Nat.Prime 9257134121 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 1), (13, 1), (577, 1), (30853, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p577 (.cons p30853 .nil))))) (by decide +kernel)
private theorem row24052 : Covered 24052 24053 :=
  one (certified_pair (j:=24052) (d:=327) p9257133467 p9257134121 (by decide +kernel))
private theorem p29672767 : Nat.Prime 29672767 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (31, 1), (41, 1), (1297, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p41 (.cons p1297 .nil))))) (by decide +kernel)
private theorem p178036603 : Nat.Prime 178036603 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (29672767, 1)]) (.cons p2 (.cons p3 (.cons p29672767 .nil))) (by decide +kernel)
private theorem p9257903357 : Nat.Prime 9257903357 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (13, 1), (178036603, 1)]) (.cons p2 (.cons p13 (.cons p178036603 .nil))) (by decide +kernel)
private theorem p14009 : Nat.Prime 14009 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (103, 1)]) (.cons p2 (.cons p17 (.cons p103 .nil))) (by decide +kernel)
private theorem p330427 : Nat.Prime 330427 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (29, 1), (211, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p211 .nil)))) (by decide +kernel)
private theorem p9257903687 : Nat.Prime 9257903687 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (14009, 1), (330427, 1)]) (.cons p2 (.cons p14009 (.cons p330427 .nil))) (by decide +kernel)
private theorem row24053 : Covered 24053 24054 :=
  one (certified_pair (j:=24053) (d:=165) p9257903357 p9257903687 (by decide +kernel))
private theorem p626009 : Nat.Prime 626009 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (4603, 1)]) (.cons p2 (.cons p17 (.cons p4603 .nil))) (by decide +kernel)
private theorem p9258673111 : Nat.Prime 9258673111 :=
  certified_prime_with_fuel (fuel:=34) (a:=15) (f:=[(2, 1), (3, 1), (5, 1), (17, 1), (29, 1), (626009, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p29 (.cons p626009 .nil)))))) (by decide +kernel)
private theorem p9258673453 : Nat.Prime 9258673453 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (61, 1), (67, 1), (149, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p61 (.cons p67 (.cons p149 (.cons p181 .nil))))))) (by decide +kernel)
private theorem row24054 : Covered 24054 24055 :=
  one (certified_pair (j:=24054) (d:=171) p9258673111 p9258673453 (by decide +kernel))
private theorem p2207 : Nat.Prime 2207 :=
  certified_prime (a:=5) (f:=[(2, 1), (1103, 1)]) (.cons p2 (.cons p1103 .nil)) (by decide +kernel)
private theorem p172147 : Nat.Prime 172147 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (2207, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p2207 .nil)))) (by decide +kernel)
private theorem p9259442837 : Nat.Prime 9259442837 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (17, 1), (113, 1), (172147, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p113 (.cons p172147 .nil))))) (by decide +kernel)
private theorem p12101 : Nat.Prime 12101 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 2), (11, 2)]) (.cons p2 (.cons p5 (.cons p11 .nil))) (by decide +kernel)
private theorem p71226487 : Nat.Prime 71226487 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (109, 1), (12101, 1)]) (.cons p2 (.cons p3 (.cons p109 (.cons p12101 .nil)))) (by decide +kernel)
private theorem p9259443311 : Nat.Prime 9259443311 :=
  certified_prime_with_fuel (fuel:=34) (a:=29) (f:=[(2, 1), (5, 1), (13, 1), (71226487, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p71226487 .nil)))) (by decide +kernel)
private theorem row24055 : Covered 24055 24056 :=
  one (certified_pair (j:=24055) (d:=237) p9259442837 p9259443311 (by decide +kernel))
private theorem p121844893 : Nat.Prime 121844893 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (23, 1), (29, 1), (1171, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p23 (.cons p29 (.cons p1171 .nil)))))) (by decide +kernel)
private theorem p9260211869 : Nat.Prime 9260211869 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (19, 1), (121844893, 1)]) (.cons p2 (.cons p19 (.cons p121844893 .nil))) (by decide +kernel)
private theorem p52631 : Nat.Prime 52631 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (19, 1), (277, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p277 .nil)))) (by decide +kernel)
private theorem p87973 : Nat.Prime 87973 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7331, 1)]) (.cons p2 (.cons p3 (.cons p7331 .nil))) (by decide +kernel)
private theorem p9260213927 : Nat.Prime 9260213927 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (52631, 1), (87973, 1)]) (.cons p2 (.cons p52631 (.cons p87973 .nil))) (by decide +kernel)
private theorem row24056 : Covered 24056 24057 :=
  one (certified_pair (j:=24056) (d:=1029) p9260211869 p9260213927 (by decide +kernel))
private theorem p2243 : Nat.Prime 2243 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (59, 1)]) (.cons p2 (.cons p19 (.cons p59 .nil))) (by decide +kernel)
private theorem p71777 : Nat.Prime 71777 :=
  certified_prime (a:=3) (f:=[(2, 5), (2243, 1)]) (.cons p2 (.cons p2243 .nil)) (by decide +kernel)
private theorem p430663 : Nat.Prime 430663 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (71777, 1)]) (.cons p2 (.cons p3 (.cons p71777 .nil))) (by decide +kernel)
private theorem p1722653 : Nat.Prime 1722653 :=
  certified_prime (a:=2) (f:=[(2, 2), (430663, 1)]) (.cons p2 (.cons p430663 .nil)) (by decide +kernel)
private theorem p9260982529 : Nat.Prime 9260982529 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 8), (3, 1), (7, 1), (1722653, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1722653 .nil)))) (by decide +kernel)
private theorem p118730551 : Nat.Prime 118730551 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (17, 1), (101, 1), (461, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p101 (.cons p461 .nil)))))) (by decide +kernel)
private theorem p9260982979 : Nat.Prime 9260982979 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 1), (3, 1), (13, 1), (118730551, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p118730551 .nil)))) (by decide +kernel)
private theorem row24057 : Covered 24057 24058 :=
  one (certified_pair (j:=24057) (d:=225) p9260982529 p9260982979 (by decide +kernel))
private theorem p313979 : Nat.Prime 313979 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (41, 1), (547, 1)]) (.cons p2 (.cons p7 (.cons p41 (.cons p547 .nil)))) (by decide +kernel)
private theorem p9261752543 : Nat.Prime 9261752543 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 3), (43, 1), (313979, 1)]) (.cons p2 (.cons p7 (.cons p43 (.cons p313979 .nil)))) (by decide +kernel)
private theorem p27253 : Nat.Prime 27253 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (757, 1)]) (.cons p2 (.cons p3 (.cons p757 .nil))) (by decide +kernel)
private theorem p109013 : Nat.Prime 109013 :=
  certified_prime (a:=2) (f:=[(2, 2), (27253, 1)]) (.cons p2 (.cons p27253 .nil)) (by decide +kernel)
private theorem p1308157 : Nat.Prime 1308157 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (109013, 1)]) (.cons p2 (.cons p3 (.cons p109013 .nil))) (by decide +kernel)
private theorem p7848943 : Nat.Prime 7848943 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1308157, 1)]) (.cons p2 (.cons p3 (.cons p1308157 .nil))) (by decide +kernel)
private theorem p9261752741 : Nat.Prime 9261752741 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (59, 1), (7848943, 1)]) (.cons p2 (.cons p5 (.cons p59 (.cons p7848943 .nil)))) (by decide +kernel)
private theorem row24058 : Covered 24058 24059 :=
  one (certified_pair (j:=24058) (d:=99) p9261752543 p9261752741 (by decide +kernel))
private theorem p11149 : Nat.Prime 11149 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (929, 1)]) (.cons p2 (.cons p3 (.cons p929 .nil))) (by decide +kernel)
private theorem p21863 : Nat.Prime 21863 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (643, 1)]) (.cons p2 (.cons p17 (.cons p643 .nil))) (by decide +kernel)
private theorem p9262522307 : Nat.Prime 9262522307 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (19, 1), (11149, 1), (21863, 1)]) (.cons p2 (.cons p19 (.cons p11149 (.cons p21863 .nil)))) (by decide +kernel)
private theorem p144726919 : Nat.Prime 144726919 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (977, 1), (3527, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p977 (.cons p3527 .nil))))) (by decide +kernel)
private theorem p9262522817 : Nat.Prime 9262522817 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 6), (144726919, 1)]) (.cons p2 (.cons p144726919 .nil)) (by decide +kernel)
private theorem row24059 : Covered 24059 24060 :=
  one (certified_pair (j:=24059) (d:=255) p9262522307 p9262522817 (by decide +kernel))
private theorem p34603 : Nat.Prime 34603 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (73, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p73 (.cons p79 .nil)))) (by decide +kernel)
private theorem p44617 : Nat.Prime 44617 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (11, 1), (13, 2)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p9263292307 : Nat.Prime 9263292307 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (34603, 1), (44617, 1)]) (.cons p2 (.cons p3 (.cons p34603 (.cons p44617 .nil)))) (by decide +kernel)
private theorem p1754411 : Nat.Prime 1754411 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (7, 1), (71, 1), (353, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p71 (.cons p353 .nil))))) (by decide +kernel)
private theorem p3508823 : Nat.Prime 3508823 :=
  certified_prime (a:=5) (f:=[(2, 1), (1754411, 1)]) (.cons p2 (.cons p1754411 .nil)) (by decide +kernel)
private theorem p9263292721 : Nat.Prime 9263292721 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 4), (3, 1), (5, 1), (11, 1), (3508823, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p3508823 .nil))))) (by decide +kernel)
private theorem row24060 : Covered 24060 24061 :=
  one (certified_pair (j:=24060) (d:=207) p9263292307 p9263292721 (by decide +kernel))
private theorem p97829 : Nat.Prime 97829 :=
  certified_prime (a:=2) (f:=[(2, 2), (37, 1), (661, 1)]) (.cons p2 (.cons p37 (.cons p661 .nil))) (by decide +kernel)
private theorem p195659 : Nat.Prime 195659 :=
  certified_prime (a:=2) (f:=[(2, 1), (97829, 1)]) (.cons p2 (.cons p97829 .nil)) (by decide +kernel)
private theorem p9264062333 : Nat.Prime 9264062333 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (19, 1), (89, 1), (195659, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p89 (.cons p195659 .nil))))) (by decide +kernel)
private theorem p27529 : Nat.Prime 27529 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (31, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p37 .nil)))) (by decide +kernel)
private theorem p2587727 : Nat.Prime 2587727 :=
  certified_prime (a:=5) (f:=[(2, 1), (47, 1), (27529, 1)]) (.cons p2 (.cons p47 (.cons p27529 .nil))) (by decide +kernel)
private theorem p4632031331 : Nat.Prime 4632031331 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (179, 1), (2587727, 1)]) (.cons p2 (.cons p5 (.cons p179 (.cons p2587727 .nil)))) (by decide +kernel)
private theorem p9264062663 : Nat.Prime 9264062663 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (4632031331, 1)]) (.cons p2 (.cons p4632031331 .nil)) (by decide +kernel)
private theorem row24061 : Covered 24061 24062 :=
  one (certified_pair (j:=24061) (d:=165) p9264062333 p9264062663 (by decide +kernel))
private theorem p5701 : Nat.Prime 5701 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 2), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p399071 : Nat.Prime 399071 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (5701, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p5701 .nil)))) (by decide +kernel)
private theorem p9264832337 : Nat.Prime 9264832337 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (1451, 1), (399071, 1)]) (.cons p2 (.cons p1451 (.cons p399071 .nil))) (by decide +kernel)
private theorem p926483269 : Nat.Prime 926483269 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (167, 1), (643, 1), (719, 1)]) (.cons p2 (.cons p3 (.cons p167 (.cons p643 (.cons p719 .nil))))) (by decide +kernel)
private theorem p9264832691 : Nat.Prime 9264832691 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (926483269, 1)]) (.cons p2 (.cons p5 (.cons p926483269 .nil))) (by decide +kernel)
private theorem row24062 : Covered 24062 24063 :=
  one (certified_pair (j:=24062) (d:=177) p9264832337 p9264832691 (by decide +kernel))
private theorem p330749 : Nat.Prime 330749 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (7517, 1)]) (.cons p2 (.cons p11 (.cons p7517 .nil))) (by decide +kernel)
private theorem p9265602487 : Nat.Prime 9265602487 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (23, 1), (29, 1), (330749, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 (.cons p29 (.cons p330749 .nil)))))) (by decide +kernel)
private theorem p9532513 : Nat.Prime 9532513 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 3), (11, 1), (17, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 (.cons p59 .nil))))) (by decide +kernel)
private theorem p9265602637 : Nat.Prime 9265602637 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 5), (9532513, 1)]) (.cons p2 (.cons p3 (.cons p9532513 .nil))) (by decide +kernel)
private theorem row24063 : Covered 24063 24064 :=
  one (certified_pair (j:=24063) (d:=75) p9265602487 p9265602637 (by decide +kernel))

theorem block23552 : Covered 23552 24064 :=
  (join (join (join (join (join (join (join (join (join row23552 row23553) (join row23554 row23555)) (join (join row23556 row23557) (join row23558 row23559))) (join (join (join row23560 row23561) (join row23562 row23563)) (join (join row23564 row23565) (join row23566 row23567)))) (join (join (join (join row23568 row23569) (join row23570 row23571)) (join (join row23572 row23573) (join row23574 row23575))) (join (join (join row23576 row23577) (join row23578 row23579)) (join (join row23580 row23581) (join row23582 row23583))))) (join (join (join (join (join row23584 row23585) (join row23586 row23587)) (join (join row23588 row23589) (join row23590 row23591))) (join (join (join row23592 row23593) (join row23594 row23595)) (join (join row23596 row23597) (join row23598 row23599)))) (join (join (join (join row23600 row23601) (join row23602 row23603)) (join (join row23604 row23605) (join row23606 row23607))) (join (join (join row23608 row23609) (join row23610 row23611)) (join (join row23612 row23613) (join row23614 row23615)))))) (join (join (join (join (join (join row23616 row23617) (join row23618 row23619)) (join (join row23620 row23621) (join row23622 row23623))) (join (join (join row23624 row23625) (join row23626 row23627)) (join (join row23628 row23629) (join row23630 row23631)))) (join (join (join (join row23632 row23633) (join row23634 row23635)) (join (join row23636 row23637) (join row23638 row23639))) (join (join (join row23640 row23641) (join row23642 row23643)) (join (join row23644 row23645) (join row23646 row23647))))) (join (join (join (join (join row23648 row23649) (join row23650 row23651)) (join (join row23652 row23653) (join row23654 row23655))) (join (join (join row23656 row23657) (join row23658 row23659)) (join (join row23660 row23661) (join row23662 row23663)))) (join (join (join (join row23664 row23665) (join row23666 row23667)) (join (join row23668 row23669) (join row23670 row23671))) (join (join (join row23672 row23673) (join row23674 row23675)) (join (join row23676 row23677) (join row23678 row23679))))))) (join (join (join (join (join (join (join row23680 row23681) (join row23682 row23683)) (join (join row23684 row23685) (join row23686 row23687))) (join (join (join row23688 row23689) (join row23690 row23691)) (join (join row23692 row23693) (join row23694 row23695)))) (join (join (join (join row23696 row23697) (join row23698 row23699)) (join (join row23700 row23701) (join row23702 row23703))) (join (join (join row23704 row23705) (join row23706 row23707)) (join (join row23708 row23709) (join row23710 row23711))))) (join (join (join (join (join row23712 row23713) (join row23714 row23715)) (join (join row23716 row23717) (join row23718 row23719))) (join (join (join row23720 row23721) (join row23722 row23723)) (join (join row23724 row23725) (join row23726 row23727)))) (join (join (join (join row23728 row23729) (join row23730 row23731)) (join (join row23732 row23733) (join row23734 row23735))) (join (join (join row23736 row23737) (join row23738 row23739)) (join (join row23740 row23741) (join row23742 row23743)))))) (join (join (join (join (join (join row23744 row23745) (join row23746 row23747)) (join (join row23748 row23749) (join row23750 row23751))) (join (join (join row23752 row23753) (join row23754 row23755)) (join (join row23756 row23757) (join row23758 row23759)))) (join (join (join (join row23760 row23761) (join row23762 row23763)) (join (join row23764 row23765) (join row23766 row23767))) (join (join (join row23768 row23769) (join row23770 row23771)) (join (join row23772 row23773) (join row23774 row23775))))) (join (join (join (join (join row23776 row23777) (join row23778 row23779)) (join (join row23780 row23781) (join row23782 row23783))) (join (join (join row23784 row23785) (join row23786 row23787)) (join (join row23788 row23789) (join row23790 row23791)))) (join (join (join (join row23792 row23793) (join row23794 row23795)) (join (join row23796 row23797) (join row23798 row23799))) (join (join (join row23800 row23801) (join row23802 row23803)) (join (join row23804 row23805) (join row23806 row23807)))))))) (join (join (join (join (join (join (join (join row23808 row23809) (join row23810 row23811)) (join (join row23812 row23813) (join row23814 row23815))) (join (join (join row23816 row23817) (join row23818 row23819)) (join (join row23820 row23821) (join row23822 row23823)))) (join (join (join (join row23824 row23825) (join row23826 row23827)) (join (join row23828 row23829) (join row23830 row23831))) (join (join (join row23832 row23833) (join row23834 row23835)) (join (join row23836 row23837) (join row23838 row23839))))) (join (join (join (join (join row23840 row23841) (join row23842 row23843)) (join (join row23844 row23845) (join row23846 row23847))) (join (join (join row23848 row23849) (join row23850 row23851)) (join (join row23852 row23853) (join row23854 row23855)))) (join (join (join (join row23856 row23857) (join row23858 row23859)) (join (join row23860 row23861) (join row23862 row23863))) (join (join (join row23864 row23865) (join row23866 row23867)) (join (join row23868 row23869) (join row23870 row23871)))))) (join (join (join (join (join (join row23872 row23873) (join row23874 row23875)) (join (join row23876 row23877) (join row23878 row23879))) (join (join (join row23880 row23881) (join row23882 row23883)) (join (join row23884 row23885) (join row23886 row23887)))) (join (join (join (join row23888 row23889) (join row23890 row23891)) (join (join row23892 row23893) (join row23894 row23895))) (join (join (join row23896 row23897) (join row23898 row23899)) (join (join row23900 row23901) (join row23902 row23903))))) (join (join (join (join (join row23904 row23905) (join row23906 row23907)) (join (join row23908 row23909) (join row23910 row23911))) (join (join (join row23912 row23913) (join row23914 row23915)) (join (join row23916 row23917) (join row23918 row23919)))) (join (join (join (join row23920 row23921) (join row23922 row23923)) (join (join row23924 row23925) (join row23926 row23927))) (join (join (join row23928 row23929) (join row23930 row23931)) (join (join row23932 row23933) (join row23934 row23935))))))) (join (join (join (join (join (join (join row23936 row23937) (join row23938 row23939)) (join (join row23940 row23941) (join row23942 row23943))) (join (join (join row23944 row23945) (join row23946 row23947)) (join (join row23948 row23949) (join row23950 row23951)))) (join (join (join (join row23952 row23953) (join row23954 row23955)) (join (join row23956 row23957) (join row23958 row23959))) (join (join (join row23960 row23961) (join row23962 row23963)) (join (join row23964 row23965) (join row23966 row23967))))) (join (join (join (join (join row23968 row23969) (join row23970 row23971)) (join (join row23972 row23973) (join row23974 row23975))) (join (join (join row23976 row23977) (join row23978 row23979)) (join (join row23980 row23981) (join row23982 row23983)))) (join (join (join (join row23984 row23985) (join row23986 row23987)) (join (join row23988 row23989) (join row23990 row23991))) (join (join (join row23992 row23993) (join row23994 row23995)) (join (join row23996 row23997) (join row23998 row23999)))))) (join (join (join (join (join (join row24000 row24001) (join row24002 row24003)) (join (join row24004 row24005) (join row24006 row24007))) (join (join (join row24008 row24009) (join row24010 row24011)) (join (join row24012 row24013) (join row24014 row24015)))) (join (join (join (join row24016 row24017) (join row24018 row24019)) (join (join row24020 row24021) (join row24022 row24023))) (join (join (join row24024 row24025) (join row24026 row24027)) (join (join row24028 row24029) (join row24030 row24031))))) (join (join (join (join (join row24032 row24033) (join row24034 row24035)) (join (join row24036 row24037) (join row24038 row24039))) (join (join (join row24040 row24041) (join row24042 row24043)) (join (join row24044 row24045) (join row24046 row24047)))) (join (join (join (join row24048 row24049) (join row24050 row24051)) (join (join row24052 row24053) (join row24054 row24055))) (join (join (join row24056 row24057) (join row24058 row24059)) (join (join row24060 row24061) (join row24062 row24063)))))))))

end Erdos470PrimePairs.Finite
